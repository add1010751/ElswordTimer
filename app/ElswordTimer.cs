// 艾爾之光計時器：增益與冷卻計時，不使用網路
using System;
using System.Collections.Generic;
using System.ComponentModel;
using System.Diagnostics;
using System.Drawing;
using System.Drawing.Drawing2D;
using System.Drawing.Imaging;
using System.Globalization;
using System.IO;
using System.IO.Compression;
using System.Linq;
using System.Runtime.InteropServices;
using System.Text;
using System.Text.RegularExpressions;
using System.Threading;
using System.Web.Script.Serialization;
using System.Windows.Forms;

// 擷取畫面的像素（依 B,G,R,A 順序）
class Shot
{
    public readonly byte[] D;
    public readonly int W, H, Stride;
    public Shot(Bitmap b)
    {
        W = b.Width; H = b.Height;
        BitmapData bd = b.LockBits(new Rectangle(0, 0, W, H), ImageLockMode.ReadOnly, PixelFormat.Format32bppArgb);
        Stride = bd.Stride;
        D = new byte[Stride * H];
        Marshal.Copy(bd.Scan0, D, 0, D.Length);
        b.UnlockBits(bd);
    }
    // 切出一塊並在四周補黑邊；超出畫面的部分也是黑色
    public Shot Cut(Rectangle r, int margin)
    {
        var part = new Shot(r.Width + margin * 2, r.Height + margin * 2);
        for (int y = Math.Max(0, r.Y); y < Math.Min(H, r.Bottom); y++)
        {
            int from = Math.Max(0, r.X), to = Math.Min(W, r.Right);
            if (to > from) Buffer.BlockCopy(D, y * Stride + from * 4, part.D, (y - r.Y + margin) * part.Stride + (from - r.X + margin) * 4, (to - from) * 4);
        }
        return part;
    }
    Shot(int w, int h) { W = w; H = h; Stride = w * 4; D = new byte[Stride * h]; }
    public int White(int x, int y) { int p = y * Stride + x * 4; return Math.Min(D[p], Math.Min(D[p + 1], D[p + 2])); }
    public double Brightness()
    {
        long sum = 0;
        for (int i = 0; i < D.Length; i += 4) sum += D[i] + D[i + 1] + D[i + 2];
        return sum / (D.Length / 4 * 3.0);
    }
    public void Save(string path)
    {
        using (var b = new Bitmap(W, H, PixelFormat.Format32bppArgb))
        {
            BitmapData bd = b.LockBits(new Rectangle(0, 0, W, H), ImageLockMode.WriteOnly, PixelFormat.Format32bppArgb);
            Marshal.Copy(D, 0, bd.Scan0, D.Length);
            b.UnlockBits(bd);
            try { b.Save(path, ImageFormat.Png); }
            catch (ExternalException e) { Log.Write("save_failed", "error=" + e.Message); }
        }
    }
    // 偏黃程度：黃色圖案的紅、綠值高，藍值低
    public int Yellow(int x, int y) { int p = y * Stride + x * 4; return Math.Min(D[p + 1], D[p + 2]) - D[p]; }
    // 天藍程度：天藍色圖案的藍、綠值高，紅值低
    public int Cyan(int x, int y) { int p = y * Stride + x * 4; return Math.Min(D[p], D[p + 1]) - D[p + 2]; }
}

// 尋找增益圖示與其上方的數字。座標是在 44x44 基準圖片上量得的值。
class IconFinder
{
    const int Size = 44;
    readonly int size;
    readonly double scale;
    public double Scale { get { return scale; } }
    readonly bool yellow;           // 是黃色圖示（超越欄），還是天藍色圖示
    readonly int[] gx, gy, dx, dy;  // 圖案中顏色最濃與最暗的點（用於快速篩選候選位置）
    readonly int[] px, py;          // 不會被數字遮住的圖案部分
    readonly double[] pt;
    readonly double pNorm;
    readonly int[] nx, ny;          // 有數字的部分
    readonly double[] nt;
    readonly double nNorm;
    Point last;
    public bool CheckOne = true; // 是否檢查超越欄「1」筆畫（只適用內建字型）
    public Rectangle Found { get { return new Rectangle(last.X, last.Y, size, size); } }

    public IconFinder(Bitmap icon, double scale, bool yellow, bool skipCorner = false)
    {
        this.yellow = yellow;
        this.scale = scale;
        size = (int)Math.Round(Size * scale);
        Shot s;
        using (var b = new Bitmap(size, size, PixelFormat.Format32bppArgb))
        {
            using (Graphics g = Graphics.FromImage(b))
            {
                g.InterpolationMode = InterpolationMode.HighQualityBicubic;
                g.PixelOffsetMode = PixelOffsetMode.HighQuality;
                g.DrawImage(icon, new Rectangle(0, 0, size, size));
            }
            s = new Shot(b);
        }
        var p = new List<Point>(); var n = new List<Point>();
        for (int y = 0; y < size; y++)
            for (int x = 0; x < size; x++)
            {
                double ox = x / scale, oy = y / scale;
                if (ox >= 22 && ox < 41 && oy >= 23 && oy < 38) n.Add(new Point(x, y));
                else if (ox >= 5 && ox < 39 && oy >= 5 && oy < 38 && (oy < 22 || ox < 21) && !(skipCorner && ox < 26 && oy < 21) && (x + y) % 2 == 0) p.Add(new Point(x, y));
            }
        Split(p, out px, out py); Split(n, out nx, out ny);
        Func<int, int, int> tint = Tint(s);
        pt = Center(p, tint, out pNorm);
        nt = Center(n, s.White, out nNorm);
        p.Sort((a, b) => tint(b.X, b.Y).CompareTo(tint(a.X, a.Y)));
        Split(Spread(p), out gx, out gy);
        p.Reverse();
        Split(Spread(p), out dx, out dy);
    }

    Func<int, int, int> Tint(Shot s) { if (yellow) return s.Yellow; return s.Cyan; }

    // 從前面開始挑出 6 個彼此分散的點
    List<Point> Spread(List<Point> p)
    {
        var picked = new List<Point>();
        foreach (Point c in p)
            if (picked.Count < 6 && picked.TrueForAll(o => Math.Abs(o.X - c.X) + Math.Abs(o.Y - c.Y) > size / 7)) picked.Add(c);
        return picked;
    }

    static void Split(List<Point> p, out int[] x, out int[] y)
    {
        x = p.ConvertAll(a => a.X).ToArray(); y = p.ConvertAll(a => a.Y).ToArray();
    }
    static double[] Center(List<Point> p, Func<int, int, int> value, out double norm)
    {
        double sum = 0; norm = 0;
        var t = new double[p.Count];
        for (int i = 0; i < t.Length; i++) { t[i] = value(p[i].X, p[i].Y); sum += t[i]; }
        for (int i = 0; i < t.Length; i++) { t[i] -= sum / t.Length; norm += t[i] * t[i]; }
        return t;
    }

    static double Match(Func<int, int, int> value, int ox, int oy, int[] x, int[] y, double[] t, double norm)
    {
        double sum = 0, sq = 0, dot = 0;
        for (int i = 0; i < t.Length; i++) { double v = value(ox + x[i], oy + y[i]); sum += v; sq += v * v; dot += v * t[i]; }
        double var = sq - sum * sum / t.Length;
        return var < t.Length * 100 ? 0 : dot / Math.Sqrt(var * norm);
    }

    double Icon(Shot s, int x, int y) { return Match(Tint(s), x, y, px, py, pt, pNorm); }

    bool Candidate(Shot s, int x, int y)
    {
        for (int i = 0; i < gx.Length; i++)
        {
            int bright = yellow ? s.Yellow(x + gx[i], y + gy[i]) : s.Cyan(x + gx[i], y + gy[i]);
            if (bright <= 60) return false;
            int dark = yellow ? s.Yellow(x + dx[i], y + dy[i]) : s.Cyan(x + dx[i], y + dy[i]);
            if (dark >= 50) return false;
        }
        return true;
    }

    // 圖示吻合率。找到的位置會在 Digits 中繼續使用
    public double Find(Shot s, double enough) { return Find(s, enough, new Rectangle(0, 0, s.W, s.H)); }

    public double Find(Shot s, double enough, Rectangle within)
    {
        int mx = Math.Min(s.W, within.Right) - size, my = Math.Min(s.H, within.Bottom) - size;
        if (mx < 0 || my < 0) return 0;
        if (last.X <= mx && last.Y <= my)
        {
            double v = Icon(s, last.X, last.Y);
            if (v >= Math.Max(enough, 0.95)) return v;
        }
        double best = 0;
        for (int y = Math.Max(0, within.Y); y <= my; y++)
            for (int x = Math.Max(0, within.X); x <= mx; x++)
            {
                if (!Candidate(s, x, y)) continue;
                double v = Icon(s, x, y);
                if (v > best) { best = v; last = new Point(x, y); }
            }
        return best;
    }

    // 範圍內所有吻合的圖示位置（可能同時有好幾個相同圖示）
    public List<Rectangle> FindAll(Shot s, double enough)
    {
        var found = new List<Rectangle>();
        for (int y = 0; y <= s.H - size; y++)
            for (int x = 0; x <= s.W - size; x++)
            {
                if (!Candidate(s, x, y) || Icon(s, x, y) < enough) continue;
                var r = new Rectangle(x, y, size, size);
                // 同一個圖示相鄰幾個像素都會吻合，全部保留讓數字取最高分
                found.Add(r);
            }
        return found;
    }

    // 每個圖示各回傳一個最吻合的位置
    public List<Rectangle> FindEach(Shot s, double enough)
    {
        var best = new List<KeyValuePair<Rectangle, double>>();
        foreach (Rectangle r in FindAll(s, enough))
        {
            double v = Icon(s, r.X, r.Y);
            int i = best.FindIndex(k => Math.Abs(k.Key.X - r.X) < size / 2 && Math.Abs(k.Key.Y - r.Y) < size / 2);
            if (i < 0) best.Add(new KeyValuePair<Rectangle, double>(r, v));
            else if (v > best[i].Value) best[i] = new KeyValuePair<Rectangle, double>(r, v);
        }
        return best.Select(k => k.Key).ToList();
    }

    // 左上角是否有黃色的「x2」字樣
    public bool HasStackMark(Shot s) { return HasStackMark(s, last); }
    public bool HasStackMark(Shot s, Point last)
    {
        int marked = 0, total = 0;
        for (int y = last.Y; y < last.Y + (int)(18 * scale) && y < s.H; y++)
            for (int x = last.X; x < last.X + (int)(24 * scale) && x < s.W; x++)
            {
                total++;
                if (s.Yellow(x, y) > 100) marked++;
            }
        return marked * 10 > total;
    }

    // 超越欄「10」中「1」的直筆亮度。個位數時此處是空的，所以較暗
    double OneBrightness(Shot s, int x, int y)
    {
        double sum = 0;
        for (int i = 27; i <= 36; i++) sum += s.White(x + (int)(27.8 * scale), y + (int)(i * scale));
        return sum / 10;
    }

    // 十位數的位置是否也有白色筆畫（剩餘時間 10 秒以上）
    public bool HasTens(Shot s, Point last)
    {
        int white = 0, total = 0;
        for (double oy = 25; oy < 38; oy += 1 / scale)
            for (double ox = 22; ox < 30; ox += 1 / scale)
            {
                int x = last.X + (int)(ox * scale), y = last.Y + (int)(oy * scale);
                if (x >= s.W || y >= s.H) continue;
                total++;
                if (s.White(x, y) > 130) white++;
            }
        return white * 8 > total;
    }

    // 是否顯示著剩餘時間數字。任何數字的末位都會以白色出現在同一位置
    public bool HasNumber(Shot s) { return HasNumber(s, last); }
    public bool HasNumber(Shot s, Point last)
    {
        int white = 0, total = 0;
        for (double oy = 24; oy < 37; oy += 1 / scale)
            for (double ox = 31; ox < 40; ox += 1 / scale)
            {
                int x = last.X + (int)(ox * scale), y = last.Y + (int)(oy * scale);
                if (x >= s.W || y >= s.H) continue;
                total++;
                if (s.White(x, y) > 130) white++;
            }
        return white * 8 > total;
    }

    // 數字與基準圖片是否相同的吻合率
    public double Digits(Shot s)
    {
        double best = 0;
        for (int my = -1; my <= 1; my++)
            for (int mx = -1; mx <= 1; mx++)
            {
                int x = last.X + mx, y = last.Y + my;
                if (x < 0 || y < 0 || x + size > s.W || y + size > s.H) continue;
                if (!yellow || !CheckOne || OneBrightness(s, x, y) > 110) best = Math.Max(best, Match(s.White, x, y, nx, ny, nt, nNorm));
            }
        return best;
    }
}

// BOSS Debuff 圖示比對：彩色正規化相關。右下角是會變動的倒數數字，不列入比對
class DebuffFinder
{
    const int Base = 44, MinSide = 24, MaxSide = 72, SideStep = 2;
    const int ProbesSearching = 3, LockedProbeEvery = 5; // 大小未知時每次多試幾種；已知後偶爾試一種
    const int Tolerance = 80, Keys = 6;
    const double Sure = 0.85; // 分數達此值才認定大小正確
    class Template
    {
        public int Side;
        public int[] X, Y;          // 取樣點
        public double[] T;          // 每點 B、G、R 三個值（各通道已減平均）
        public double Norm;
        public List<int[]> Key;     // 快速篩選點：x、y、B、G、R
    }
    readonly Bitmap icon;
    readonly Dictionary<int, Template> templates = new Dictionary<int, Template>();
    int side, probe = MinSide, calls;
    bool locked; // 已高分找到過，圖示大小確定
    public Rectangle Found { get; private set; }
    public double Scale { get { return side / (double)Base; } }

    public int LearnedSide { get { return locked ? side : 0; } }
    // 另一個圖示已確認大小時直接沿用（同一個遊戲介面，大小相同）
    public void Adopt(int learned)
    {
        if (locked || learned < MinSide || learned > MaxSide) return;
        side = learned; locked = true;
    }

    public DebuffFinder(Bitmap icon, int preferredSide, bool known)
    {
        this.icon = new Bitmap(icon); // 自己留一份，避免與另一條辨識執行緒同時存取
        side = Math.Max(MinSide, Math.Min(MaxSide, preferredSide));
        locked = known;
    }

    // 先用目前的大小；找不到時每次只多試少數幾種大小，把 CPU 用量攤平到多次偵測
    public double Find(Shot s, double enough)
    {
        Template current = Get(side);
        // 上次的位置仍然吻合就不必整區搜尋
        if (locked && Found.Width == side && Found.Right <= s.W && Found.Bottom <= s.H)
        {
            double again = Match(s, current, Found.X, Found.Y);
            if (again >= Math.Max(enough, Sure)) return again;
        }
        Rectangle at;
        double best = Search(s, current, out at);
        int probes = !locked ? ProbesSearching : ++calls % LockedProbeEvery == 0 ? 1 : 0;
        for (int i = 0; best < Sure && i < probes; i++)
        {
            Rectangle r;
            double score = Search(s, Get(probe), out r);
            if (score > best)
            {
                best = score; at = r;
                if (score >= enough) side = probe; // 分數偏低的大小先記下，之後繼續找更準的
            }
            probe = probe + SideStep > MaxSide ? MinSide : probe + SideStep;
        }
        locked |= best >= Sure;
        if (best >= enough) Found = at;
        return best;
    }

    Template Get(int size)
    {
        Template t;
        if (templates.TryGetValue(size, out t)) return t;
        Shot s;
        using (var b = new Bitmap(size, size, PixelFormat.Format32bppArgb))
        {
            using (Graphics g = Graphics.FromImage(b))
            using (var a = new ImageAttributes())
            {
                g.InterpolationMode = InterpolationMode.HighQualityBicubic;
                g.PixelOffsetMode = PixelOffsetMode.HighQuality;
                a.SetWrapMode(WrapMode.TileFlipXY);
                g.DrawImage(icon, new Rectangle(0, 0, size, size), 0, 0, icon.Width, icon.Height, GraphicsUnit.Pixel, a);
            }
            s = new Shot(b);
        }
        double k = size / (double)Base;
        var points = new List<Point>();
        for (int y = (int)(4 * k); y < (int)(40 * k); y++)
            for (int x = (int)(4 * k); x < (int)(40 * k); x++)
                if (!(x >= 27 * k && y >= 28 * k) && (x + y) % 2 == 0) points.Add(new Point(x, y));
        t = new Template { Side = size, X = points.Select(p => p.X).ToArray(), Y = points.Select(p => p.Y).ToArray(), T = new double[points.Count * 3], Key = KeyPoints(s, points) };
        for (int c = 0; c < 3; c++)
        {
            double mean = points.Average(p => (double)s.D[p.Y * s.Stride + p.X * 4 + c]);
            for (int i = 0; i < points.Count; i++)
            {
                double v = s.D[points[i].Y * s.Stride + points[i].X * 4 + c] - mean;
                t.T[i * 3 + c] = v;
                t.Norm += v * v;
            }
        }
        return templates[size] = t;
    }

    // 挑出周圍顏色一致的亮點與暗點各幾個，縮放誤差對它們影響最小
    static List<int[]> KeyPoints(Shot s, List<Point> points)
    {
        var flat = points.Where(p => Flat(s, p)).Select(p => { int i = p.Y * s.Stride + p.X * 4; return new int[] { p.X, p.Y, s.D[i], s.D[i + 1], s.D[i + 2] }; }).ToList();
        var ordered = flat.OrderByDescending(v => Math.Max(v[2], Math.Max(v[3], v[4]))).ToList();
        var bright = Spread(ordered, s.W);
        ordered.Reverse();
        var dark = Spread(ordered, s.W);
        return bright.Concat(dark).ToList(); // 亮點先比：遊戲背景多半偏暗，能更早淘汰
    }
    static List<int[]> Spread(List<int[]> from, int size)
    {
        var picked = new List<int[]>();
        foreach (int[] c in from)
            if (picked.Count < Keys && picked.TrueForAll(o => Math.Abs(o[0] - c[0]) + Math.Abs(o[1] - c[1]) > size / 7)) picked.Add(c);
        return picked;
    }
    static bool Flat(Shot s, Point p)
    {
        int center = p.Y * s.Stride + p.X * 4;
        for (int y = p.Y - 1; y <= p.Y + 1; y++)
            for (int x = p.X - 1; x <= p.X + 1; x++)
                for (int c = 0; c < 3; c++)
                    if (Math.Abs(s.D[y * s.Stride + x * 4 + c] - s.D[center + c]) > 40) return false;
        return true;
    }

    static double Search(Shot s, Template t, out Rectangle at)
    {
        at = Rectangle.Empty;
        double best = 0;
        for (int y = 0; y <= s.H - t.Side; y++)
            for (int x = 0; x <= s.W - t.Side; x++)
            {
                if (!Candidate(s, t, x, y)) continue;
                double v = Match(s, t, x, y);
                if (v > best) { best = v; at = new Rectangle(x, y, t.Side, t.Side); }
            }
        return best;
    }

    // 容許兩個快速篩選點不符（特效或閃爍遮到）
    static bool Candidate(Shot s, Template t, int x, int y)
    {
        int misses = 0;
        foreach (int[] k in t.Key)
        {
            int i = (y + k[1]) * s.Stride + (x + k[0]) * 4;
            if (Math.Abs(s.D[i] - k[2]) <= Tolerance && Math.Abs(s.D[i + 1] - k[3]) <= Tolerance && Math.Abs(s.D[i + 2] - k[4]) <= Tolerance) continue;
            if (++misses > 2) return false;
        }
        return true;
    }

    static double Match(Shot s, Template t, int ox, int oy)
    {
        double dot = 0, variance = 0, b = 0, g = 0, r = 0, bb = 0, gg = 0, rr = 0;
        int n = t.X.Length;
        for (int j = 0; j < n; j++)
        {
            int i = (oy + t.Y[j]) * s.Stride + (ox + t.X[j]) * 4;
            double vb = s.D[i], vg = s.D[i + 1], vr = s.D[i + 2];
            b += vb; g += vg; r += vr; bb += vb * vb; gg += vg * vg; rr += vr * vr;
            dot += vb * t.T[j * 3] + vg * t.T[j * 3 + 1] + vr * t.T[j * 3 + 2];
        }
        variance = bb - b * b / n + gg - g * g / n + rr - r * r / n;
        return variance < n * 100 ? 0 : dot / Math.Sqrt(variance * t.Norm);
    }
}

// 起始數字（例如 60、10）的比對。遊戲放大圖示時數字大小不變，所以數字用原始像素大小比對；
// 十位和個位分開計分取較低者，避免 40 和 60 因為個位相同而混淆
class StartNumber
{
    public const double NativeScale = 28 / 44.0; // 內建辨識圖擷取時的比例
    const int Reach = 4;                         // 圖示縮放造成的位置誤差（像素）
    readonly List<Face> faces = new List<Face>();
    readonly int size;

    // 同一組數字的一種畫法（不同的半像素偏移與些微大小差異）
    class Face
    {
        public readonly int[][] X = new int[2][], Y = new int[2][];
        public readonly double[][] T = new double[2][];
        public readonly double[] Norm = new double[2];
    }

    public StartNumber(Bitmap icon, double scale)
    {
        size = (int)Math.Round(44 * scale);
        foreach (double grow in new[] { 1, 0.94, 1.06 })
            foreach (float dx in new[] { 0f, 0.5f })
                foreach (float dy in new[] { 0f, 0.5f }) faces.Add(Draw(icon, scale, grow, dx, dy));
    }

    // 直接取自目前畫面的圖示：大小和畫法完全相同，不必嘗試其他縮放
    StartNumber(Bitmap seen)
    {
        size = seen.Width;
        faces.Add(Draw(seen, size / 44.0, 1, 0, 0));
    }
    public static StartNumber From(Shot s, Rectangle icon)
    {
        icon = Rectangle.Intersect(icon, new Rectangle(0, 0, s.W, s.H));
        int side = Math.Min(icon.Width, icon.Height);
        if (side < 16) return null;
        using (var b = new Bitmap(side, side, PixelFormat.Format32bppArgb))
        {
            BitmapData bd = b.LockBits(new Rectangle(0, 0, side, side), ImageLockMode.WriteOnly, PixelFormat.Format32bppArgb);
            for (int y = 0; y < side; y++) Marshal.Copy(s.D, (icon.Bottom - side + y) * s.Stride + (icon.Right - side) * 4, bd.Scan0 + y * bd.Stride, side * 4);
            b.UnlockBits(bd);
            return new StartNumber(b);
        }
    }

    Face Draw(Bitmap icon, double scale, double grow, float dx, float dy)
    {
        Shot s;
        float side = (float)(size * grow), shift = size - side; // 以右下角為基準縮放
        using (var b = new Bitmap(size, size, PixelFormat.Format32bppArgb))
        {
            using (Graphics g = Graphics.FromImage(b))
            {
                g.InterpolationMode = InterpolationMode.HighQualityBicubic;
                g.PixelOffsetMode = PixelOffsetMode.HighQuality;
                g.DrawImage(icon, new RectangleF(shift + dx, shift + dy, side, side));
            }
            s = new Shot(b);
        }
        int left = Math.Max(0, (int)Math.Round(22 * scale * grow + shift)), top = Math.Max(0, (int)Math.Round(25 * scale * grow + shift)),
            right = Math.Min(size, (int)Math.Round(43.5 * scale * grow + shift + dx)), bottom = Math.Min(size, (int)Math.Round(41 * scale * grow + shift + dy));
        int first = right, last = left;
        for (int j = top; j < bottom; j++)
            for (int i = left; i < right; i++)
                if (s.White(i, j) > 170) { first = Math.Min(first, i); last = Math.Max(last, i); }
        int middle = (first + last + 1) / 2;
        var f = new Face();
        for (int half = 0; half < 2; half++)
        {
            var xs = new List<int>(); var ys = new List<int>();
            for (int j = top; j < bottom; j++)
                for (int i = half == 0 ? Math.Max(left, first - 1) : middle; i < (half == 0 ? middle : right); i++) { xs.Add(i); ys.Add(j); }
            f.X[half] = xs.ToArray(); f.Y[half] = ys.ToArray();
            f.T[half] = new double[xs.Count];
            double sum = 0;
            for (int i = 0; i < xs.Count; i++) { f.T[half][i] = s.White(xs[i], ys[i]); sum += f.T[half][i]; }
            for (int i = 0; i < xs.Count; i++) { f.T[half][i] -= sum / xs.Count; f.Norm[half] += f.T[half][i] * f.T[half][i]; }
        }
        return f;
    }

    // found：圖示在畫面中的位置。數字靠圖示右下角對齊
    public double Score(Shot s, Rectangle found)
    {
        double best = 0;
        foreach (Face f in faces)
            for (int dy = -Reach; dy <= Reach; dy++)
                for (int dx = -Reach; dx <= Reach; dx++)
                {
                    int ox = found.Right - size + dx, oy = found.Bottom - size + dy;
                    if (ox < 1 || oy < 0 || ox + size + 1 > s.W || oy + size > s.H) continue;
                    double tens = Half(s, f, ox, oy, 0);
                    if (tens <= best) continue;
                    // 個位允許左右差 1 像素（字距的細微差異）
                    double ones = Math.Max(Half(s, f, ox, oy, 1), Math.Max(Half(s, f, ox - 1, oy, 1), Half(s, f, ox + 1, oy, 1)));
                    best = Math.Max(best, Math.Min(tens, ones));
                }
        return best;
    }

    static double Half(Shot s, Face f, int ox, int oy, int half)
    {
        int[] xs = f.X[half], ys = f.Y[half];
        double[] t = f.T[half];
        double sum = 0, sq = 0, dot = 0;
        int n = t.Length;
        if (n == 0 || f.Norm[half] <= 0) return 0;
        for (int i = 0; i < n; i++) { double v = s.White(ox + xs[i], oy + ys[i]); sum += v; sq += v * v; dot += v * t[i]; }
        double var = sq - sum * sum / n;
        return var < n * 100 ? 0 : dot / Math.Sqrt(var * f.Norm[half]);
    }
}

// 找出所有黃色數字「27」的位置（寵物使用消耗品的瞬間，道具欄上出現的冷卻時間）
class NumberFinder
{
    readonly int w, h;
    readonly int[] on, off;   // 筆畫上的點與筆畫之間的空白點（x、y 交替存放）
    readonly int[] px, py;    // 比對用的點：筆畫與緊鄰的黑色外框線。不比對背後透出的道具圖案
    readonly double[] t;
    readonly double norm;

    public NumberFinder(Bitmap image, double scale)
    {
        w = (int)Math.Round(image.Width * scale); h = (int)Math.Round(image.Height * scale);
        Shot s;
        using (var b = new Bitmap(w, h, PixelFormat.Format32bppArgb))
        {
            using (Graphics g = Graphics.FromImage(b))
            {
                g.InterpolationMode = InterpolationMode.HighQualityBicubic;
                g.PixelOffsetMode = PixelOffsetMode.HighQuality;
                g.DrawImage(image, new Rectangle(0, 0, w, h));
            }
            s = new Shot(b);
        }
        var xs = new List<int>(); var ys = new List<int>();
        for (int y = 0; y < h; y++) for (int x = 0; x < w; x++) if (NearStroke(s, x, y)) { xs.Add(x); ys.Add(y); }
        px = xs.ToArray(); py = ys.ToArray();
        t = new double[px.Length];
        double sum = 0;
        var bright = new List<int>(); var dark = new List<int>();
        for (int i = 0; i < t.Length; i++)
        {
            int v = s.Yellow(px[i], py[i]);
            t[i] = v; sum += v;
            if (v > 170) { bright.Add(px[i]); bright.Add(py[i]); }
            if (v < 15 && i % 3 == 0) { dark.Add(px[i]); dark.Add(py[i]); }
        }
        on = bright.ToArray(); off = dark.ToArray();
        for (int i = 0; i < t.Length; i++) { t[i] -= sum / t.Length; norm += t[i] * t[i]; }
    }

    bool NearStroke(Shot s, int x, int y)
    {
        for (int b = Math.Max(0, y - 1); b <= Math.Min(h - 1, y + 1); b++)
            for (int a = Math.Max(0, x - 1); a <= Math.Min(w - 1, x + 1); a++)
                if (s.Yellow(a, b) > 60) return true;
        return false;
    }

    public double Score(Shot s, int x, int y)
    {
        int flat = 0;
        for (int i = 0; i < off.Length && i < on.Length; i += 2)
            if (s.Yellow(x + on[i], y + on[i + 1]) - s.Yellow(x + off[i], y + off[i + 1]) < 50 && ++flat > off.Length / 16) return 0;
        for (int i = 0; i < on.Length; i += 2) if (s.Yellow(x + on[i], y + on[i + 1]) < 60) return 0;
        int lit = 0;
        for (int i = 0; i < off.Length; i += 2) if (s.Yellow(x + off[i], y + off[i + 1]) > 110 && ++lit > off.Length / 16) return 0;
        double sum = 0, sq = 0, dot = 0;
        for (int i = 0; i < t.Length; i++) { double v = s.Yellow(x + px[i], y + py[i]); sum += v; sq += v * v; dot += v * t[i]; }
        double var = sq - sum * sum / t.Length;
        return var <= 0 ? 0 : dot / Math.Sqrt(var * norm);
    }

    public List<Point> FindAll(Shot s, double enough)
    {
        var found = new List<Point>();
        for (int y = 0; y <= s.H - h; y++)
            for (int x = 0; x <= s.W - w; x++)
                if (Score(s, x, y) >= enough && !found.Exists(p => Math.Abs(p.X - x) < w && Math.Abs(p.Y - y) < h)) found.Add(new Point(x, y));
        return found;
    }
}

// key=value 格式的設定檔
class Ini
{
    readonly Dictionary<string, string> v = new Dictionary<string, string>();
    readonly string path;
    public Ini(string path)
    {
        this.path = path;
        if (!File.Exists(path)) return;
        try { foreach (var kv in Parse(File.ReadAllText(path))) v[kv.Key] = kv.Value; }
        catch (InvalidDataException e)
        {
            // 手動改壞或分享來的壞檔：改名保留，用預設值啟動
            Log.Write("config_bad", "file=" + Path.GetFileName(path) + " error=" + e.Message);
            File.Delete(path + ".bad");
            File.Move(path, path + ".bad");
        }
    }
    // 格式：單層 JSON 物件，鍵為「項目.設定」
    public static Dictionary<string, string> Parse(string json)
    {
        Dictionary<string, object> raw;
        try { raw = new JavaScriptSerializer().Deserialize<Dictionary<string, object>>(json); }
        catch (ArgumentException e) { throw new InvalidDataException("設定檔不是有效的 JSON：" + e.Message); }
        catch (InvalidOperationException e) { throw new InvalidDataException("設定檔不是有效的 JSON：" + e.Message); }
        if (raw == null) throw new InvalidDataException("設定檔是空的。");
        return raw.ToDictionary(kv => kv.Key, kv => Convert.ToString(kv.Value, CultureInfo.InvariantCulture) ?? "");
    }
    // 介面與各辨識執行緒都會讀寫，一律鎖 v
    public bool Has(string key) { lock (v) return v.ContainsKey(key); }
    public IEnumerable<string> Keys { get { lock (v) return v.Keys.ToList(); } }
    public void Remove(string key) { lock (v) v.Remove(key); }
    public string this[string key, string def] { get { string s; lock (v) return v.TryGetValue(key, out s) && s != "" ? s : def; } }
    public double Num(string key, double def)
    {
        double d;
        return double.TryParse(this[key, ""], NumberStyles.Float, CultureInfo.InvariantCulture, out d) ? d : def;
    }
    public void Set(string key, object value) { lock (v) v[key] = Convert.ToString(value, CultureInfo.InvariantCulture); }
    public void RemoveAll(string prefix)
    {
        lock (v) foreach (string key in new List<string>(v.Keys)) if (key.StartsWith(prefix, StringComparison.Ordinal)) v.Remove(key);
    }
    public void Save()
    {
        var json = new JavaScriptSerializer();
        lock (v)
        {
            string[] lines = v.OrderBy(kv => kv.Key, StringComparer.Ordinal).Select(kv => "  " + json.Serialize(kv.Key) + ": " + json.Serialize(kv.Value)).ToArray();
            File.WriteAllText(path, "{\r\n" + string.Join(",\r\n", lines) + "\r\n}\r\n");
        }
    }
}

// 在靜止畫面上以拖曳選取範圍。若為 square 則只能選正方形（用於裁切圖示）
class Picker : Form
{
    readonly Bitmap shot;
    readonly string guide;
    readonly bool square;
    Point start;
    public Rectangle Picked;
    public int Least = 60;
    readonly Rectangle area;      // 視窗涵蓋的範圍（所有螢幕）
    readonly Rectangle[] screens; // 每台螢幕在視窗內的位置
    Rectangle limit;              // 這次拖曳所在的螢幕

    public Picker(Bitmap shot, Rectangle screen, string guide, bool square)
    {
        this.shot = shot; this.guide = guide; this.square = square;
        area = screen;
        // 截圖前登記目前接著的每一台螢幕
        screens = Screen.AllScreens.Select(s => { Log.Write("screen", "name=" + s.DeviceName + " primary=" + s.Primary + " bounds=" + s.Bounds); return new Rectangle(s.Bounds.X - area.X, s.Bounds.Y - area.Y, s.Bounds.Width, s.Bounds.Height); }).ToArray();
        FormBorderStyle = FormBorderStyle.None;
        StartPosition = FormStartPosition.Manual;
        Bounds = screen;
        TopMost = true; DoubleBuffered = true; KeyPreview = true;
        Cursor = Cursors.Cross;
    }
    protected override void OnShown(EventArgs e)
    {
        base.OnShown(e);
        Bounds = area; // 跨螢幕時系統可能調整過大小，必須和截圖一比一
        Activate();
    }
    protected override void OnKeyDown(KeyEventArgs e) { if (e.KeyCode == Keys.Escape) DialogResult = DialogResult.Cancel; }
    protected override void OnMouseDown(MouseEventArgs e)
    {
        start = e.Location; Picked = Rectangle.Empty;
        limit = screens.FirstOrDefault(s => s.Contains(start));
        if (limit.IsEmpty) limit = new Rectangle(Point.Empty, shot.Size);
    }
    protected override void OnMouseMove(MouseEventArgs e)
    {
        if (e.Button != MouseButtons.Left || limit.IsEmpty) return;
        // 只能框在開始拖曳的那台螢幕內
        var end = new Point(Math.Max(limit.Left, Math.Min(limit.Right, e.X)), Math.Max(limit.Top, Math.Min(limit.Bottom, e.Y)));
        if (square)
        {
            int side = Math.Max(Math.Abs(end.X - start.X), Math.Abs(end.Y - start.Y));
            end = new Point(end.X < start.X ? start.X - side : start.X + side, end.Y < start.Y ? start.Y - side : start.Y + side);
            if (!limit.Contains(end)) return;
        }
        Picked = Rectangle.FromLTRB(Math.Min(start.X, end.X), Math.Min(start.Y, end.Y), Math.Max(start.X, end.X), Math.Max(start.Y, end.Y));
        Invalidate();
    }
    protected override void OnMouseUp(MouseEventArgs e) { int least = square ? 12 : Least; if (Picked.Width >= least && Picked.Height >= least) DialogResult = DialogResult.OK; }
    protected override void OnPaint(PaintEventArgs e)
    {
        e.Graphics.DrawImage(shot, new Rectangle(0, 0, shot.Width, shot.Height));
        using (var f = new Font("Microsoft JhengHei UI", 16, FontStyle.Bold))
        {
            SizeF s = e.Graphics.MeasureString(guide, f);
            foreach (Rectangle p in screens)
            {
                float x = p.X + (p.Width - s.Width) / 2, y = p.Y + p.Height / 3;
                e.Graphics.FillRectangle(Brushes.Black, x - 10, y - 10, s.Width + 20, s.Height + 20);
                e.Graphics.DrawString(guide, f, Brushes.Yellow, x, y);
            }
        }
        e.Graphics.DrawRectangle(Pens.Red, Picked);
    }
}

class Countdown
{
    double duration;
    public double Duration { get { return duration; } set { duration = value; Remaining = Math.Min(Remaining, value); } }
    public double Remaining;
    public Countdown(double duration) { this.duration = duration; }
    public bool Running { get { return Remaining > 0; } }
    public double Elapsed { get { return 1 - Remaining / duration; } }
    public void Start() { Remaining = duration; }
    public void Stop() { Remaining = 0; }
    public void Update(double dt) { Remaining = Math.Max(0, Remaining - dt); }
}

class KeySlot
{
    readonly Ini cfg;
    readonly string name;
    public readonly string Label;
    public int Key;
    public KeySlot(Ini cfg, string name, string label, int defaultKey = 0)
    {
        this.cfg = cfg; this.name = name; Label = label;
        Key = (int)cfg.Num(name, defaultKey);
    }
    public string KeyName { get { return KeyListener.Name(Key); } }
    public void Assign(int key) { Key = key; cfg.Set(name, key); cfg.Save(); }
}

class TimerWindow : Form
{
    public const int Side = 73;
    public float Zoom = 1;
    public const int MaxRadius = Side / 2;
    // 外觀設定（全部懸浮框共用）
    public virtual bool CanWiden { get { return true; } }
    // 形狀：overlay.shape 為 custom 時，各計時器用自己的設定
    public const double MaxRatio = 4;
    public virtual double Ratio { get { string all = cfg["overlay.shape", "square"]; return !CanWiden ? 1 : all == "custom" ? OwnRatio : all == "wide" ? 2 : 1; } } // 寬是高的幾倍
    public double OwnRatio
    {
        get
        {
            string own = cfg[Id + ".shape", "square"];
            return own == "wide" ? 2 : Math.Max(1, Math.Min(MaxRatio, cfg.Num(Id + ".shape", 1)));
        }
    }
    public void SetOwnRatio(double ratio) { cfg.Set(Id + ".shape", ratio); cfg.Save(); ApplyLook(); }
    protected int BoxWidth { get { return (int)Math.Round(Side * Ratio); } }
    protected virtual float MaxZoom { get { return 2; } }
    protected virtual float RoundPixels { get { return Radius * Zoom; } } // 圓角的實際像素
    protected int Radius { get { return (int)Math.Max(0, Math.Min(MaxRadius, cfg.Num("overlay.radius", 0))); } }
    bool Gradient { get { return cfg.Num("overlay.gradient", 0) != 0; } }

    public void ApplyZoom()
    {
        ClientSize = new Size((int)Math.Round(BoxWidth * Zoom), (int)Math.Round(Side * Zoom));
        ApplyShape();
        Invalidate();
    }

    // 逐像素透明視窗由畫面本身裁圓角；不支援時改用視窗區域裁切
    void ApplyShape()
    {
        Region old = Region;
        if (Radius == 0 || !layerFailed) Region = null;
        else
            using (GraphicsPath p = Ui.Round(new RectangleF(0, 0, ClientSize.Width, ClientSize.Height), RoundPixels))
                Region = new Region(p);
        if (old != null) old.Dispose();
    }
    protected const int Frame = 5;
    protected static readonly Color Warning = ColorTranslator.FromHtml("#FF3333");
    public readonly string Id;
    public string Title;
    public bool Unverified;      // 預設秒數未經確認，介面會提醒使用者自行調整
    public static bool Locked, Paused, KeysLocked; // 鎖定位置、暫停計時、暫停快捷鍵
    public readonly KeySlot[] Slots;
    public readonly KeySlot ResetSlot;
    public KeySlot Direction;
    public bool Equipped;
    public bool On { get; private set; }
    public readonly Countdown Clock;
    protected Image icon;
    Color tint;
    public Color Tint { get { return tint; } set { tint = value; cfg.Set(Id + ".color", ColorTranslator.ToHtml(value)); cfg.Save(); } }
    public virtual void ReloadArt()
    {
        bool label;
        icon = Artwork.Load(cfg, Id, Title, out label);
        wideArt = Artwork.LoadWide(Id, Math.Max(2, Ratio));
        fill = CustomFill != "" ? ColorTranslator.FromHtml(CustomFill)
            : label ? ColorTranslator.FromHtml(cfg[Id + ".back", "#2F5D8C"]) : Color.Black;
        face = label && (CustomFill != "" || BackAlpha < 100 || TextPercent != 100) ? Artwork.Label(Title, fill, true, (float)(TextPercent / 100)) : icon;
    }
    protected virtual bool Showing { get { return Clock.Running; } } // 是否顯示倒數大字
    protected virtual double ShownRemaining { get { return Clock.Remaining; } }
    protected virtual double ShownElapsed { get { return Clock.Elapsed; } }
    protected Image face;   // 懸浮視窗實際畫的圖（文字標籤在自訂底色時不含底色）
    protected Image wideArt; // 長方形時使用的寬圖；不是寬圖時為 null
    protected Color fill;   // 底色
    protected string CustomFill { get { string own = cfg[Id + ".fill", ""]; return own != "" ? own : cfg["overlay.back", ""]; } }
    public int BackAlpha { get { return (int)Math.Max(0, Math.Min(100, cfg.Num(Id + ".fillalpha", 100))); } }
    public Color Fill { get { return fill; } }
    public void SetFill(Color color) { cfg.Set(Id + ".fill", ColorTranslator.ToHtml(color)); cfg.Save(); ApplyLook(); }
    public void SetFillAlpha(double percent) { cfg.Set(Id + ".fillalpha", percent); cfg.Save(); ApplyLook(); }
    public bool Bordered { get { return cfg.Num(Id + ".border", 1) != 0; } set { cfg.Set(Id + ".border", value ? 1 : 0); cfg.Save(); ApplyLook(); } }
    // 外框佔用的寬度；裝備中的稱號一律顯示藍框
    protected int Edge { get { return Bordered || Equipped ? Frame : 0; } }
    public double TextPercent { get { return Math.Max(50, Math.Min(130, cfg.Num(Id + ".textsize", 100))); } }
    public void SetTextPercent(double percent) { cfg.Set(Id + ".textsize", percent); cfg.Save(); ApplyLook(); }
    protected virtual bool MaskByDefault { get { return true; } }
    public bool Masked { get { return cfg.Num(Id + ".mask", MaskByDefault ? 1 : 0) != 0; } set { cfg.Set(Id + ".mask", value ? 1 : 0); cfg.Save(); Invalidate(); } }
    public void ClearFill() { cfg.Set(Id + ".fill", ""); cfg.Set(Id + ".fillalpha", ""); cfg.Save(); ApplyLook(); }

    // 底色要半透明時改用逐像素透明視窗；系統不支援就退回不透明
    static bool layerFailed;
    bool layered;
    bool Translucent { get { return (BackAlpha < 100 || Radius > 0) && !layerFailed; } } // 圓角需要逐像素透明
    double Dim { get { return Math.Max(0.2, Math.Min(1, cfg.Num("overlay.opacity", 100) / 100)); } }

    // 底色、透明度或整體不透明度變更後套用（透明度只有各計時器自己的設定，預設不透明）
    public void ApplyLook()
    {
        ReloadArt();
        Opacity = Translucent ? 1 : Dim;
        if (IsHandleCreated && layered != Translucent) RecreateHandle();
        ApplyZoom();
        Invalidate();
    }
    public virtual Image Art { get { return icon; } }
    protected readonly Ini cfg;
    Point grab;
    public IList<TimerWindow> Group;
    public static bool Hidden; // 隱藏鍵：暫時隱藏所有懸浮圖示，計時照常進行
    public virtual void UpdateVisible() { Visible = On && !Hidden; }

    public TimerWindow(Ini cfg, string id, string title, double seconds, int order, string[] labels)
    {
        this.cfg = cfg; Id = id; Title = title;
        ReloadArt();
        tint = ColorTranslator.FromHtml(cfg[id + ".color", "#81D742"]);
        Opacity = Translucent ? 1 : Dim;
        Clock = new Countdown(Math.Max(1, cfg.Num(id + ".seconds", seconds)));
        Slots = new KeySlot[labels.Length];
        for (int i = 0; i < labels.Length; i++) Slots[i] = new KeySlot(cfg, id + ".key" + i, labels[i]);

        ResetSlot = new KeySlot(cfg, id + ".reset", "重設鍵");
        Group = new[] { this };
        On = cfg.Num(id + ".on", 1) != 0;
        Text = title;
        FormBorderStyle = FormBorderStyle.None;
        StartPosition = FormStartPosition.Manual;
        Location = new Point((int)cfg.Num(id + ".x", 600 + order % 7 * (Side + 6)), (int)cfg.Num(id + ".y", 100 + order / 7 * (Side + 6)));
        MinimumSize = new Size(1, 1);
        Zoom = (float)Math.Max(0.5, Math.Min(MaxZoom, cfg.Num(id + ".zoom", 1)));
        ApplyZoom();
        Recenter(order);
        TopMost = true; ShowInTaskbar = false; DoubleBuffered = true; BackColor = Color.Black;
    }

    // 記錄的位置超出螢幕時拉回主螢幕中央，依順序排成格狀避免全部重疊
    void Recenter(int order)
    {
        if (Program.OnScreen(Bounds)) return;
        Rectangle area = Screen.PrimaryScreen.WorkingArea;
        Point was = Location;
        Location = new Point(area.X + (area.Width - Width) / 2 + (order % 7 - 3) * (Width + 6), area.Y + (area.Height - Height) / 2 + (order / 7 - 1) * (Height + 6));
        Log.Write("window_recentered", "id=" + Id + " from=" + was + " to=" + Location);
    }

    protected override CreateParams CreateParams
    {
        get
        {
            var p = base.CreateParams;
            p.ExStyle |= 0x08000000 | 0x80;
            if (cfg == null) return p; // 基底類別建構時就會讀取，這時欄位還沒設定
            layered = Translucent;
            if (layered) p.ExStyle |= 0x80000;
            return p;
        }
    }
    protected override bool ShowWithoutActivation { get { return true; } }

    // 讓懸浮圖示不出現在擷取畫面中，畫面辨識直接看到下方的遊戲。無法使用時 Unseen 為 false，改用塗黑
    public static bool SeeThrough = true;
    public volatile bool Unseen;
    protected override void OnHandleCreated(EventArgs e) { base.OnHandleCreated(e); ApplyUnseen(); }
    public void ApplyUnseen()
    {
        if (IsHandleCreated) Unseen = CaptureGuard.Apply(Handle, SeeThrough) && SeeThrough;
    }

    public virtual void KeyPressed(int key)
    {
        if (Clock.Running || (Direction != null && !Equipped)) return;
        if (!HasKey(key)) return;
        if (Ready != null && !Ready()) { Log.Write("key_ignored", "id=" + Id + " reason=not_on_screen"); return; }
        Clock.Start();
    }
    public Func<bool> Ready; // 有設定時，按觸發鍵還要符合這個條件才開始（月像：畫面上正顯示著）

    public void SetSeconds(double seconds) { Clock.Duration = seconds; cfg.Set(Id + ".seconds", seconds); cfg.Save(); }
    protected bool HasKey(int key) { return Array.Exists(Slots, k => k.Key == key); }
    public void SetOn(bool on)
    {
        On = on;
        cfg.Set(Id + ".on", on ? 1 : 0); cfg.Save();
        if (!on) Reset();
        UpdateVisible();
    }
    public virtual void Advance(double dt)
    {
        bool was = Clock.Running;
        Clock.Update(dt);
        if (was && !Clock.Running) Sound.Play(Id);
    }
    public virtual void Reset() { Clock.Stop(); awakenLeft = -1; } // 重設全部狀態
    public virtual void ResetCountdown() { if (Clock.Running) Clock.Start(); } // 倒數秒數從頭開始
    public virtual void ResetByKey() { Reset(); }                // 連按兩下重設鍵
    // 覺醒觸發：按覺醒鍵後經過覺醒延遲才開始倒數，藥水鍵立即開始
    // 只靠覺醒啟動的項目（沒有觸發鍵），覺醒觸發預設開啟
    static readonly string[] AwakenOnly = { "artifact", "dusk", "overpower", "guardian", "focus", "IceQueen", "BookofFate" };
    // 不提供覺醒觸發的項目
    static readonly string[] NoAwaken = { "baekgwi", "dogma", "steel", "enc", "dilation", "wind", "boss", "horary", "chowall", MemoWindow.TextId, MemoWindow.ImageId };
    bool AwakenByDefault { get { return Array.IndexOf(AwakenOnly, Id) >= 0 || Id.StartsWith("moon_", StringComparison.Ordinal); } }
    public bool CanUseAwaken { get { return Array.IndexOf(NoAwaken, Id) < 0; } }
    public bool AwakenTrigger { get { return CanUseAwaken && cfg.Num(Id + ".awaken", AwakenByDefault ? 1 : 0) != 0; } set { cfg.Set(Id + ".awaken", value ? 1 : 0); cfg.Save(); if (!value) awakenLeft = -1; } }
    double awakenLeft = -1; // 延遲剩餘秒數；負值表示沒有等待中的覺醒
    public virtual bool Active { get { return Clock.Running || Waiting; } } // 倒數中或等待覺醒延遲
    protected bool Waiting { get { return awakenLeft >= 0; } }
    protected void CancelAwaken() { awakenLeft = -1; }
    protected virtual void AwakenFired() { Clock.Start(); }
    protected virtual bool CanAwaken() { return !Clock.Running; }
    public bool Awaken(double delay)
    {
        if (awakenLeft >= 0) return true;
        if (Direction != null && !Equipped) return false;
        if (Ready != null && !Ready()) { Log.Write("awaken_ignored", "id=" + Id + " reason=not_on_screen"); return false; }
        if (!CanAwaken()) return false;
        awakenLeft = delay;
        TickAwaken(0);
        return true;
    }
    public void TickAwaken(double dt)
    {
        if (awakenLeft < 0) return;
        awakenLeft -= dt;
        if (awakenLeft > 0) return;
        awakenLeft = -1;
        AwakenFired();
        Log.Write("awaken_start", "id=" + Id);
    }
    protected virtual int NumberHeight { get { return Side; } }
    protected virtual void DrawExtra(Graphics g) { }

    protected override void OnMouseDown(MouseEventArgs e) { grab = e.Location; }
    protected override void OnMouseMove(MouseEventArgs e)
    {
        if (e.Button != MouseButtons.Left || Locked) return;
        int dx = e.X - grab.X, dy = e.Y - grab.Y;
        foreach (TimerWindow t in Group) t.Location = new Point(t.Left + dx, t.Top + dy);
    }
    protected override void OnMouseUp(MouseEventArgs e)
    {
        if (e.Button == MouseButtons.Left)
        {
            foreach (TimerWindow t in Group) { cfg.Set(t.Id + ".x", t.Left); cfg.Set(t.Id + ".y", t.Top); }
            cfg.Save();
        }
        base.OnMouseUp(e);
    }

    void DrawIcon(Graphics g, float brightness)
    {
        using (var a = new ImageAttributes())
        {
            a.SetColorMatrix(new ColorMatrix { Matrix00 = brightness, Matrix11 = brightness, Matrix22 = brightness });
            var inner = new Rectangle(Edge, Edge, BoxWidth - Edge * 2, Side - Edge * 2);
            // 底色直接覆蓋（不疊加透明度）；至少保留 1，完全透明時仍可拖曳
            var color = Color.FromArgb(Math.Max(1, BackAlpha * 255 / 100), (int)(fill.R * brightness), (int)(fill.G * brightness), (int)(fill.B * brightness));
            g.CompositingMode = CompositingMode.SourceCopy;
            using (var brush = new SolidBrush(color)) g.FillRectangle(brush, inner);
            g.CompositingMode = CompositingMode.SourceOver;
            // 圖片完整顯示並置中，不拉伸
            // 框太窄、寬圖會縮得太小時，改用方形圖
            bool roomy = wideArt != null && Ratio > 1 && Ratio * wideArt.Height / wideArt.Width >= 0.75;
            Image shown = roomy ? wideArt : face;
            float scale = Math.Min((float)inner.Width / shown.Width, (float)inner.Height / shown.Height);
            int width = (int)Math.Round(shown.Width * scale), height = (int)Math.Round(shown.Height * scale);
            var art = new Rectangle(inner.X + (inner.Width - width) / 2, inner.Y + (inner.Height - height) / 2, width, height);
            g.DrawImage(shown, art, 0, 0, shown.Width, shown.Height, GraphicsUnit.Pixel, a);
        }
    }

    protected override void OnPaint(PaintEventArgs e) { if (!layered) Compose(e.Graphics); }

    protected virtual void Compose(Graphics g)
    {
        g.ScaleTransform(Zoom, Zoom);
        DrawTimer(g);
        DrawExtra(g);
        if (Paused || KeysLocked) DrawBadge(g, Paused ? "暫停" : "鎖鍵");
        DrawFrame(g);
    }

    // 底部的深色長條與其中的數字（流水、風之水晶球的第二段倒數，強者排熱的血量）
    protected Rectangle DrawStrip(Graphics g)
    {
        var bar = new Rectangle(Edge, Side - Edge - 17, BoxWidth - Edge * 2, Edge == 0 ? 18 : 17); // 無外框時多蓋 1 像素，避免下緣露底色
        using (var back = new SolidBrush(Color.FromArgb(215, 8, 12, 20))) g.FillRectangle(back, bar);
        return bar;
    }
    protected static void DrawBar(Graphics g, Rectangle bar, Countdown count) { DrawBar(g, bar, 1 - count.Elapsed, Math.Ceiling(count.Remaining).ToString(), count.Remaining <= 5); }
    protected static void DrawBar(Graphics g, Rectangle bar, double part, string text, bool soon)
    {
        using (var fill = new SolidBrush(soon ? Color.FromArgb(150, 30, 30) : Color.FromArgb(0, 105, 150)))
            g.FillRectangle(fill, bar.X, bar.Y, (float)(bar.Width * part), bar.Height);
        using (var sf = new StringFormat { Alignment = StringAlignment.Center, LineAlignment = StringAlignment.Center })
        using (var path = new GraphicsPath())
        using (var pen = new Pen(Color.Black, 2.5f) { LineJoin = LineJoin.Round })
        {
            path.AddString(text, FontFamily.GenericSansSerif, (int)FontStyle.Bold, 15, new RectangleF(bar.X, bar.Y + 1, bar.Width, bar.Height), sf);
            g.DrawPath(pen, path); g.FillPath(Brushes.White, path);
        }
    }

    void DrawFrame(Graphics g)
    {
        if (Edge == 0) return;
        Color edge = Equipped ? Color.FromArgb(60, 220, 255) : Color.FromArgb(214, 184, 40);
        bool gradient = Gradient && !Equipped; // 裝備中的稱號維持藍框方便辨認
        int w = BoxWidth, radius = Radius;
        if (!gradient && radius == 0)
        {
            g.SmoothingMode = SmoothingMode.None;
            g.PixelOffsetMode = PixelOffsetMode.Default;
            using (var pen = new Pen(edge))
                for (int i = 0; i < Frame; i++)
                    g.DrawRectangle(i == 0 || i == Frame - 1 ? Pens.Black : pen, i, i, w - 1 - i * 2, Side - 1 - i * 2);
            return;
        }
        g.SmoothingMode = SmoothingMode.AntiAlias;
        g.PixelOffsetMode = PixelOffsetMode.Half;
        var area = new Rectangle(-1, -1, w + 2, Side + 2);
        using (Brush brush = gradient
            ? (Brush)new LinearGradientBrush(area, Setting("overlay.border1", "#D6B828"), Setting("overlay.border2", "#3CDCFF"), (float)cfg.Num("overlay.angle", 45), true)
            : new SolidBrush(edge))
        using (var ring = new GraphicsPath(FillMode.Alternate))
        using (GraphicsPath outer = Ui.Round(new RectangleF(0.5f, 0.5f, w - 1, Side - 1), Math.Max(0.1f, radius)))
        using (GraphicsPath inner = Ui.Round(new RectangleF(Frame, Frame, w - Frame * 2, Side - Frame * 2), Math.Max(0.1f, radius - Frame)))
        {
            ring.AddPath(outer, false);
            ring.AddPath(inner, false);
            g.FillPath(brush, ring);
            g.DrawPath(Pens.Black, outer);
            g.DrawPath(Pens.Black, inner);
        }
    }

    Color Setting(string key, string fallback) { return ColorTranslator.FromHtml(cfg[key, fallback]); }

    // 逐像素透明視窗不走 OnPaint，要求重繪時自行把畫面送給系統
    protected override void OnInvalidated(InvalidateEventArgs e) { base.OnInvalidated(e); Push(); }
    protected override void OnVisibleChanged(EventArgs e) { base.OnVisibleChanged(e); Push(); }

    [StructLayout(LayoutKind.Sequential, Pack = 1)] struct Blend { public byte Op, Flags, Alpha, Format; }
    [DllImport("user32.dll")] static extern bool UpdateLayeredWindow(IntPtr window, IntPtr screen, IntPtr position, ref Size size, IntPtr source, ref Point origin, int key, ref Blend blend, int flags);
    [DllImport("user32.dll")] static extern IntPtr GetDC(IntPtr window);
    [DllImport("user32.dll")] static extern int ReleaseDC(IntPtr window, IntPtr dc);
    [DllImport("gdi32.dll")] static extern IntPtr CreateCompatibleDC(IntPtr dc);
    [DllImport("gdi32.dll")] static extern IntPtr SelectObject(IntPtr dc, IntPtr item);
    [DllImport("gdi32.dll")] static extern bool DeleteDC(IntPtr dc);
    [DllImport("gdi32.dll")] static extern bool DeleteObject(IntPtr item);

    void Push()
    {
        if (!layered || layerFailed || !IsHandleCreated || !Visible || face == null) return;
        using (var b = new Bitmap(ClientSize.Width, ClientSize.Height, PixelFormat.Format32bppArgb))
        {
            using (Graphics g = Graphics.FromImage(b)) Compose(g);
            try { if (Radius == 0) Show(b); else ShowRounded(b); }
            catch (EntryPointNotFoundException e) { GiveUp(e.Message); }
            catch (DllNotFoundException e) { GiveUp(e.Message); }
        }
    }

    // 以反鋸齒的圓角路徑裁切後再送出
    void ShowRounded(Bitmap square)
    {
        using (var round = new Bitmap(square.Width, square.Height, PixelFormat.Format32bppArgb))
        {
            using (Graphics g = Graphics.FromImage(round))
            using (var brush = new TextureBrush(square))
            using (GraphicsPath p = Ui.Round(new RectangleF(0, 0, square.Width, square.Height), RoundPixels))
            {
                g.SmoothingMode = SmoothingMode.AntiAlias;
                g.PixelOffsetMode = PixelOffsetMode.Half;
                g.FillPath(brush, p);
            }
            Show(round);
        }
    }

    void Show(Bitmap b)
    {
        IntPtr screen = GetDC(IntPtr.Zero), memory = CreateCompatibleDC(screen), handle = b.GetHbitmap(Color.FromArgb(0));
        IntPtr old = SelectObject(memory, handle);
        try
        {
            var size = b.Size; var origin = Point.Empty;
            var blend = new Blend { Alpha = (byte)(Dim * 255), Format = 1 };
            if (!UpdateLayeredWindow(Handle, screen, IntPtr.Zero, ref size, memory, ref origin, 0, ref blend, 2)) GiveUp("update_failed");
        }
        finally
        {
            SelectObject(memory, old); DeleteObject(handle); DeleteDC(memory); ReleaseDC(IntPtr.Zero, screen);
        }
    }

    // 下一次 ApplyLook 或重新啟動前都用不透明底色
    void GiveUp(string reason)
    {
        layerFailed = true;
        Log.Write("translucent_unavailable", "id=" + Id + " reason=" + reason);
        BeginInvoke(new Action(ApplyLook));
    }

    protected static void DrawBadge(Graphics g, string text)
    {
        using (var back = new SolidBrush(Color.FromArgb(200, 180, 40, 30)))
        using (var f = new Font("Microsoft JhengHei UI", 11, FontStyle.Bold, GraphicsUnit.Pixel))
        {
            g.FillRectangle(back, Frame, Frame, 28, 15);
            g.DrawString(text, f, Brushes.White, Frame, Frame);
        }
    }

    protected virtual void BeforeDraw() { }
    protected virtual bool Shaded { get { return true; } } // 倒數時圖示是否蓋上暗色扇形

    void DrawTimer(Graphics g)
    {
        BeforeDraw();
        g.SmoothingMode = SmoothingMode.AntiAlias;
        g.InterpolationMode = InterpolationMode.HighQualityBicubic;
        if (!Showing) { DrawIcon(g, 1); return; }
        bool mask = Shaded && Masked;
        DrawIcon(g, mask ? 0.22f : 1);
        float sweep = (float)(ShownElapsed * 360);
        if (mask && sweep > 0.5f)
            using (var pie = new GraphicsPath())
            {
                float reach = Math.Max(Side * 1.5f, BoxWidth); // 扇形要蓋到最遠的角落
                pie.AddPie(BoxWidth / 2f - reach, Side / 2f - reach, reach * 2, reach * 2, -90, sweep);
                g.SetClip(pie);
                g.SetClip(new Rectangle(0, 0, BoxWidth, Side), CombineMode.Intersect);
                DrawIcon(g, 0.5f);
                g.ResetClip();
            }
        using (var sf = new StringFormat { Alignment = StringAlignment.Center, LineAlignment = StringAlignment.Center })
        using (var path = new GraphicsPath())
        using (var brush = new SolidBrush(ShownRemaining <= 5 ? Warning : tint))
        using (var pen = new Pen(Color.Black, Side / 14f) { LineJoin = LineJoin.Round })
        {
            string number = Math.Ceiling(ShownRemaining).ToString();
            float size = number.Length <= 2 ? 0.55f : number.Length == 3 ? 0.42f : 0.32f;
            sf.FormatFlags = StringFormatFlags.NoWrap;
            path.AddString(number, FontFamily.GenericSansSerif, (int)FontStyle.Bold, Side * size * (float)(TextPercent / 100), new Rectangle(BoxWidth / 2 - Side, 0, Side * 2, NumberHeight), sf);
            g.DrawPath(pen, path); g.FillPath(brush, path);
        }
    }
}

// 流水：15 秒冷卻保留原本觸發；60 秒增益改為純畫面辨識（偵測到新的 60 秒即重新倒數）
// 超越欄：開始倒數後（畫面辨識；ADD 模式由覺醒鍵控制）持續自動重複，直到連按兩下重設鍵、全域重設或停用
class RepeatWindow : TimerWindow
{
    public RepeatWindow(Ini cfg, string id, string title, double seconds, int order, string[] labels) : base(cfg, id, title, seconds, order, labels)
    {
        Clock.Duration = seconds; // 遊戲固定的冷卻，不讀設定檔
    }

    // 畫面上出現新圖示：重新倒數
    public void ScreenTrigger() { paused = false; Clock.Start(); }
    protected override bool CanAwaken() { return true; }

    // ADD 模式停止：數字停在原地；再次覺醒時從停住的秒數繼續
    bool paused;
    public override bool Active { get { return paused ? Waiting : base.Active; } }
    public void Pause()
    {
        CancelAwaken();
        paused = Clock.Running;
        Log.Write("pause", "id=" + Id + " left=" + Clock.Remaining.ToString("0.0", CultureInfo.InvariantCulture));
    }
    protected override void AwakenFired()
    {
        if (!paused) { Clock.Start(); return; }
        paused = false;
    }
    public override void Reset() { base.Reset(); paused = false; }
    public void DropPaused() { if (paused) Reset(); } // ADD 停用時，停住的倒數一併清掉

    public override void Advance(double dt)
    {
        bool was = Clock.Running;
        if (paused) return;
        base.Advance(dt);
        if (!On || !was || Clock.Running) return;
        Clock.Start();
        Log.Write("repeat", "id=" + Id);
    }

    // 第一下：秒數回到起點繼續重複（停止用 Reset）
    public override void ResetCountdown() { if (Clock.Running) Clock.Start(); }
}

// ADD 專用：圖示本身不倒數，只顯示超越欄目前是開（彩色）還是關（灰階）
class AddWindow : TimerWindow
{
    readonly RepeatWindow chowall;
    Image off;
    bool engaged; // 超越欄未啟用時自己記住開關狀態
    bool again;   // 重設後是否已覺醒過；之後的覺醒要加再覺醒補正
    double lastStop = -1000;
    public AddWindow(Ini cfg, string id, string title, int order, RepeatWindow chowall)
        : base(cfg, id, title, 1, order, new string[0]) { this.chowall = chowall; }

    public bool Engaged { get { return chowall.On ? chowall.Active : engaged; } }

    // 按一下覺醒鍵：關 → 開始超越欄；開 → 停止。回傳這一下是否開始覺醒
    public bool Toggle(double now, double delay, double offset, double cooldown)
    {
        bool start = !Engaged;
        if (start && now - lastStop < cooldown) { Log.Write("add_cooldown", "left=" + (cooldown - now + lastStop).ToString("0.0", CultureInfo.InvariantCulture)); return false; }
        if (start) { if (again) delay += offset; again = true; }
        else lastStop = now;
        engaged = start;
        if (chowall.On)
        {
            if (start) chowall.Awaken(delay);
            else chowall.Pause();
        }
        Log.Write("add_toggle", "on=" + start);
        return start;
    }

    public override void Reset() { base.Reset(); engaged = again = false; lastStop = -1000; chowall.DropPaused(); }
    public override void ResetByKey() { Reset(); chowall.Reset(); }

    public override void ReloadArt()
    {
        base.ReloadArt();
        color = face;
        // 內建圖示有對應的灰階版；自訂圖示則即時轉灰階
        off = (File.Exists(Program.UserIcon(Id)) ? null : Artwork.LoadSquare(Program.PathOf(Path.Combine("images", Id + "_off.png")))) ?? Gray(face);
    }
    static Image Gray(Image source)
    {
        var b = new Bitmap(source.Width, source.Height, PixelFormat.Format32bppArgb);
        var m = new ColorMatrix(new[] {
            new[] { 0.21f, 0.21f, 0.21f, 0, 0 }, new[] { 0.5f, 0.5f, 0.5f, 0, 0 }, new[] { 0.09f, 0.09f, 0.09f, 0, 0 },
            new[] { 0f, 0, 0, 1, 0 }, new[] { 0f, 0, 0, 0, 1 } });
        using (Graphics g = Graphics.FromImage(b))
        using (var a = new ImageAttributes())
        {
            a.SetColorMatrix(m);
            g.DrawImage(source, new Rectangle(0, 0, b.Width, b.Height), 0, 0, source.Width, source.Height, GraphicsUnit.Pixel, a);
        }
        return b;
    }
    Image color;
    public override Image Art { get { return Engaged ? color : off; } }
    protected override void BeforeDraw() { face = Art; }
}

// 星辰預言：快捷鍵開始後每 60 秒循環，藍 → 紫 → 黃 → 白各自倒數並換圖
class CycleWindow : TimerWindow
{
    static readonly string[] Names = { "Blue", "Purple", "Huang", "White" };
    static readonly string[] Titles = { "藍", "紫", "黃", "白" };
    static readonly Color[] Colors = { Color.FromArgb(40, 90, 200), Color.FromArgb(120, 60, 170), Color.FromArgb(190, 150, 20), Color.FromArgb(200, 200, 205) };
    static readonly double[] Seconds = { 20, 20, 15, 5 };
    public const double Cycle = 60;
    Image[] frames;

    public CycleWindow(Ini cfg, string id, string title, int order, string[] labels) : base(cfg, id, title, Cycle, order, labels)
    {
        Clock.Duration = Cycle; // 週期固定，不讀設定檔
    }

    public override void ReloadArt()
    {
        base.ReloadArt();
        bool missing = false;
        frames = new Image[Names.Length];
        for (int i = 0; i < Names.Length; i++)
        {
            string path = Program.PathOf(Path.Combine(Path.Combine("images", "Horary"), Names[i] + ".png"));
            frames[i] = Artwork.LoadSquare(path);
            if (frames[i] != null) continue;
            missing = true;
            frames[i] = Artwork.Label(Titles[i], Colors[i], false);
            Log.Write("horary_image_missing", "path=" + path);
        }
        face = frames[0];
        wideArt = null;
        icon = frames[3]; // 設定介面固定用白色圖
        if (!missing && cfg[Id + ".fill", cfg["overlay.back", ""]] == "") fill = Color.Black;
    }

    // 目前在第幾段，以及這一段已經過了幾秒
    int Phase(out double into)
    {
        into = Clock.Running ? Cycle - Clock.Remaining : 0;
        int i = 0;
        while (i < Seconds.Length - 1 && into >= Seconds[i]) into -= Seconds[i++];
        return i;
    }
    protected override double ShownRemaining { get { double into; int i = Phase(out into); return Seconds[i] - into; } }
    protected override double ShownElapsed { get { double into; int i = Phase(out into); return into / Seconds[i]; } }
    protected override bool Shaded { get { return false; } }
    protected override void BeforeDraw() { double into; face = frames[Phase(out into)]; }

    public override void Advance(double dt)
    {
        double left = Clock.Remaining;
        base.Advance(dt);
        if (left <= 0 || Clock.Running) return;
        Clock.Start();
        Clock.Remaining -= Math.Min(dt - left, 1); // 扣掉超過的時間，長時間循環才不會越走越慢
    }

    // 第一下回到藍色重新開始；連按兩下（Reset）停止
    public override void ResetCountdown() { if (Clock.Running) Clock.Start(); else Clock.Stop(); }
}

// 血條層數辨識：把亮字切成一個個字元，和內建字型比對。有任何一個認不得就整次作廢，避免把 350 讀成 50
class DigitReader
{
    const int GridW = 12, GridH = 18;
    class Glyph { public byte[] Grid; public double Aspect; public string Name; }

    // 遊戲血條層數的內建字型，依序為 0–9：前 4 字是寬高比，其餘每字是一格的亮度（a–q）
    static readonly string[] Font = {
        "0.97aaaaaamqqoaaaaaaimpqqqkcaaaioqqqqqqkaaaoqqmeoqqmabkqqocalqqpadnqqiaakqqqagpqobaalqqpblqqjaaanqqnfpqpeaaaoqqjhqqocaaboqqfkqqmaaagqqocmqqkaaalqqncqqqgaaeoqqiaqqqgaamqqpcaqqqgacqqqiaakqqqqqqqmaaaeqqqqqqobaaabkqqqqkaaaaa",
        "0.65aaaaaaafqqqoaaaaaaenqqqqaaaahmnqqqqpaaahoqqqqqqoajmoqqqqqqpeioqqqqqqqqoaqqqqqqqqqqoaqpkmqqqqqpgaihcemqqqqoaaaaaclqqqokaaaaajqqqqlaaaaackqqqpiaaaaalpqqqlaaaaaamqqqqlaaaaaamqqqqkaaaaamqqqqlaaaaaamqqqqlaaaaaamqqqhaaaaaa",
        "0.95aaaaaapqqqiaaaaagmqqqqolaaaloqqqqqqqaaaoqqnenqqqaahqqqeadqqqaafoqobabpqqaaagigbbhqqqaaaaaacioqqkaaaaaajpqqmcaaaabepqqpgaaaabiqqqqjaaaabgqqqolaaaabgqqqmgaaaaafpqqqbaaaaadoqqqqcaaaaanqqqqqqqqodaoqqqqqqqqmaaqqqqqqqqqmaa",
        "0.94aaaaaaqqqqiaaaaagmqqqqokaaamoqqqqqqpaaaqqqnenqqqaaajqmdadqqqaaadifaagqqqaaaaaaaeoqqkaaaaaaimqqmcaaaaagqqqoeaaaaaajqqqndaaaaaaanqqqiaaaaaaaeqqqiaaccaaaeqqqiaahhaaaeqqqiaqqqkaaqqqpgaqqqqppqqqkaaqqqqqqqqoaaaeqqqqqqiaaaa",
        "1.06aaaaaaaaaiqqaaaaaaaamoqqaaaaaaagqqqkaaaaaadoqqqiaaaaaenqqqoeaaaaclqqqqnbaaaekqqqqqmaaaaiqqimqqgaaaimqmaiqqaaacqqpgbkqqaabkqqmaeqqqaaeqqqnehqqqdahqqqqqqqqqmaqqqqqqqqqqmaqqqqqqqqqqaaaaaaeqqqmaaaaaaaaiqqaaaaaaaaaiqiaaaa",
        "1.00aaaamqqqqqqqaaadpqqqqqqqaaajqqqqqqqqaaapqqqlqqqkaaaqqneceeecaagqqoeaaaaaaamqqqmiiiaaaeoqqqqqqqgaaiqqqomqqqmaagmonjgpqqmaaaahdaamqqmaaaaaaaamqqmaaceaaacnqqjaahoaaaiqqqaaqqqmacmqqqaaqqqqjqqqqeaaqqqqqqqqiaaaeqqqqqqeaaaa",
        "0.93aaaaaaeqqqodaaaahmnqqqqnaaaeoqqqqqqqaabnqqnenqqqaakqqqdadeeeaeoqqqaaaaaaaiqqqqiiiaaacmqqqqqqqieaeqqqqqqqqqjbfqqqomnqqqmciqqpfadoqqqeqqqlaaaiqqodqqqlaabkqqiaqqqlaaeqqqiaqqqlaaqqqmaafqqqhmqqqmaafqqqqqqqqaaaajqqqqqiaaaa",
        "1.00aaaqqqqqqqqqaajqqqqqqqqqaamqqqqqqqqqaadqhhqqqqqkaaaebbkqqqncaaaaacmqqkgaaaaaakqqmcaaaaaagqqqeaaaaaacoqqkaaaaaaahqqqeaaaaaaaqqqodaaaaaadqqpgaaaaaacnqqjaaaaaaaiqqqaaaaaaaeqqqeaaaaaaaeqqqeaaaaaaaeqqmaaaaaaaaqqqmaaaaaaaa",
        "0.94aaaaabqqqoeaaaaagmqqqqndaaamoqqqqqqnaaaqqqnenqqqaajqqqdadqqqaamqqqaaaqqqaamqqqaeiqqkaamqqqimqqmcaamqqqqqqqiaacnqqqqqqqiabkqqomnqqqiagqqpgadoqqiamqqkaabkqqiaqqqgaaeqqqiaqqqmaakqqqiaqqqqopqqqmaaqqqqqqqqqaaaajqqqqqiaaaa",
        "0.94aaaaacqqqmaaaaacjmqqqpmdaaanpqqqqqqlaajqqqmenqqpagpqqhdalqqqaiqqqeaalqqqaiqqmcaamqqqaiqqmcaeoqqqaiqqpkimqqqpaiqqqqqqqqqlagpqqqqqqqqeaajmmmpqqqodaaaaaalqqqiaaaaaaapqqqhafqqeaaqqqmaaqqqqqqqqqaaaqqqqqqqqeaaadpqqqqlaaaaa"
    };
    static readonly Glyph[] Known = Font.Select((f, i) => new Glyph
        {
            Name = i.ToString(CultureInfo.InvariantCulture), Aspect = double.Parse(f.Substring(0, 4), CultureInfo.InvariantCulture),
            Grid = f.Substring(4).Select(c => (byte)((c - 'a') * 255 / 16)).ToArray()
        }).ToArray();

    public static bool[,] Mask(Shot s, int threshold)
    {
        var mask = new bool[s.W, s.H];
        for (int y = 0; y < s.H; y++)
            for (int x = 0; x < s.W; x++)
            {
                mask[x, y] = s.White(x, y) >= threshold;
            }
        return mask;
    }

    // 一行高度相近、彼此相鄰的字元，由左到右。Prefix：左邊有較矮的符號（x）
    public class Line { public List<bool[,]> Glyphs; public bool Prefix; }

    // 背景的光條、斜線也會很亮，所以列出每一行，由比對結果決定哪一行是數字
    public static List<Line> Lines(bool[,] mask)
    {
        int w = mask.GetLength(0), h = mask.GetLength(1);
        var seen = new bool[w, h];
        var boxes = new List<Tuple<Rectangle, List<Point>>>();
        for (int x = 0; x < w; x++)
            for (int y = 0; y < h; y++)
            {
                if (!mask[x, y] || seen[x, y]) continue;
                var pixels = new List<Point> { new Point(x, y) };
                seen[x, y] = true;
                int left = x, right = x, top = y, bottom = y;
                for (int i = 0; i < pixels.Count; i++)
                    for (int dx = -1; dx <= 1; dx++)
                        for (int dy = -1; dy <= 1; dy++)
                        {
                            int nx = pixels[i].X + dx, ny = pixels[i].Y + dy;
                            if (nx < 0 || ny < 0 || nx >= w || ny >= h || seen[nx, ny] || !mask[nx, ny]) continue;
                            seen[nx, ny] = true;
                            pixels.Add(new Point(nx, ny));
                            left = Math.Min(left, nx); right = Math.Max(right, nx); top = Math.Min(top, ny); bottom = Math.Max(bottom, ny);
                        }
                var box = Rectangle.FromLTRB(left, top, right + 1, bottom + 1);
                // 太小是雜點；橫跨整個高度或特別扁長的是邊框、血條
                if (box.Height < 8 || box.Height >= h || box.Width > box.Height * 4) continue;
                boxes.Add(Tuple.Create(box, pixels));
            }
        var lines = new List<Line>();
        boxes = boxes.OrderByDescending(b => b.Item1.Height).ThenByDescending(b => b.Item1.Right).ToList();
        while (boxes.Count > 0)
        {
            Rectangle tall = boxes[0].Item1;
            var line = boxes.Where(b => b.Item1.Height >= tall.Height * 0.85
                && Math.Abs(b.Item1.Top + b.Item1.Bottom - tall.Top - tall.Bottom) <= tall.Height * 0.5).OrderBy(b => b.Item1.Left).ToList();
            // 只留下和最高的那個連續相鄰的字元
            int at = line.FindIndex(b => b.Item1 == tall), from = at, to = at;
            while (from > 0 && line[from].Item1.Left - line[from - 1].Item1.Right <= tall.Height * 0.8) from--;
            while (to < line.Count - 1 && line[to + 1].Item1.Left - line[to].Item1.Right <= tall.Height * 0.8) to++;
            line = line.GetRange(from, to - from + 1);
            Rectangle left = line[0].Item1;
            bool prefix = boxes.Any(b => b.Item1.Height >= tall.Height * 0.55 && b.Item1.Height < tall.Height * 0.85 && b.Item1.Right <= left.Left + 2
                && left.Left - b.Item1.Right <= tall.Height * 3 && b.Item1.Top >= tall.Top && b.Item1.Bottom <= tall.Bottom + 2);
            boxes = boxes.Except(line).ToList();
            if (line.Any(b => b.Item1.Width > b.Item1.Height * 1.2)) continue; // 光條、斜線，或黏在一起的字
            lines.Add(new Line { Prefix = prefix, Glyphs = line.Select(b =>
            {
                var glyph = new bool[b.Item1.Width, b.Item1.Height];
                foreach (Point p in b.Item2) glyph[p.X - b.Item1.X, p.Y - b.Item1.Y] = true;
                return glyph;
            }).ToList() });
        }
        return lines;
    }

    int lastValue = int.MaxValue, lastHeight; // 上次讀到的層數與字高
    const int NearlyDead = 30;

    // 整張畫面的層數。只有一位數時容易和背景雜訊混淆：左邊要有 x，或血量本來就快見底且字高相同
    public int Read(bool[,] mask)
    {
        foreach (Line line in Lines(mask).OrderByDescending(l => l.Glyphs.Count))
        {
            int height = line.Glyphs.Max(g => g.GetLength(1));
            bool expected = lastValue < NearlyDead && Math.Abs(height - lastHeight) <= Math.Max(2, lastHeight / 6);
            if (line.Glyphs.Count == 1 && !line.Prefix && !expected) continue;
            int value = Read(line.Glyphs);
            if (value < 0) continue;
            lastValue = value; lastHeight = height;
            return value;
        }
        return -1;
    }

    static Glyph Make(bool[,] mask, string name)
    {
        int w = mask.GetLength(0), h = mask.GetLength(1);
        var grid = new byte[GridW * GridH];
        for (int gx = 0; gx < GridW; gx++)
            for (int gy = 0; gy < GridH; gy++)
            {
                int on = 0;
                for (int i = 0; i < 4; i++)
                    for (int j = 0; j < 4; j++)
                        if (mask[(gx * 4 + i) * w / (GridW * 4), (gy * 4 + j) * h / (GridH * 4)]) on++;
                grid[gy * GridW + gx] = (byte)(on * 255 / 16);
            }
        return new Glyph { Grid = grid, Aspect = (double)w / h, Name = name };
    }

    // 回傳讀到的數值；任何一個字元沒把握就回傳 -1
    public int Read(List<bool[,]> glyphs)
    {
        if (glyphs == null) return -1;
        string text = "";
        foreach (bool[,] mask in glyphs)
        {
            Glyph g = Make(mask, null);
            var best = Known.Where(k => Math.Abs(k.Aspect - g.Aspect) <= 0.18)
                .Select(k => new { k.Name, Score = 1 - Enumerable.Range(0, GridW * GridH).Sum(i => Math.Abs(k.Grid[i] - g.Grid[i])) / (255.0 * GridW * GridH) })
                .OrderByDescending(m => m.Score).FirstOrDefault();
            if (best == null || best.Score < 0.86) return -1;
            text += best.Name;
        }
        int value;
        return int.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out value) ? value : -1;
    }

}

// 強者 → 排熱：連續 3 次都讀到才採用，單次誤讀不算。層數掉得快時每次數值都不同，所以只要求沒有回升
class BossState
{
    const int Stable = 3;
    public const int NextBoss = 31; // 比上次的層數多出最大血量的百分之幾，才算下一隻 BOSS；較少的視為回血
    readonly Queue<int> recent = new Queue<int>();
    public int Max { get; private set; }
    public int Value { get; private set; }
    public int Live { get; private set; } // 最新讀到的層數，只供顯示；讀不到時保留上一個
    public bool Vent { get; private set; }
    public int Lead; // 比 50% 提前幾條切換成排熱
    public const int CounterPercent = 30; // 反擊魔法石：剩餘血量到最大值的百分之幾時提示，每隻 BOSS 一次
    bool counterUsed, counterHit;
    public bool Low { get { return Max > 0 && Value * 100L <= Max * (long)CounterPercent; } }
    public bool TakeCounter() { bool hit = counterHit; counterHit = false; return hit; }

    public void Clear() { recent.Clear(); Max = Value = Live = 0; Vent = counterUsed = counterHit = false; }

    // 回傳 true 表示這一下切換成排熱
    public bool Feed(int value)
    {
        if (value < 0 || (recent.Count > 0 && value > recent.Last())) recent.Clear();
        if (value >= 0) Live = value;
        if (value < 0 || (Max == 0 && value == 0)) return false;
        recent.Enqueue(value);
        if (recent.Count > Stable) recent.Dequeue();
        if (recent.Count < Stable) return false;
        int first = recent.Peek(), rise = first - Value; // 採用最早的一筆：後面的偏低誤讀不會拉低基準，造成假的回升
        Value = first;
        if (Max == 0 || rise * 100L > Max * (long)NextBoss) { Max = first; Vent = counterUsed = false; return false; }
        if (!Vent && first > Max) Max = first; // 開場血條還在填滿時讀到的最大值偏低
        if (!counterUsed && Low) counterUsed = counterHit = true;
        if (Vent || first > Math.Min(Max / 2 + Lead, Max - 1)) return false; // 提前再多也要先掉過血才切換
        Vent = true;
        return true;
    }
}

// 高熵便條：不計時、不觸發，只顯示文字或一張圖片
class MemoWindow : TimerWindow
{
    public const string TextId = "memo_text", ImageId = "memo_214";
    public const double LeastRatio = 0.2, MostRatio = 15;
    public const int MostZoom = 12;
    static readonly string ImagePath = Path.Combine("images", "Demonstration", "10.png");
    static readonly string PreviewPath = Path.Combine("images", "Demonstration", "11.png"); // 設定介面清單的小圖
    Bitmap picture; // 沒有圖片時為 null

    public MemoWindow(Ini cfg, string id, string title, int order) : base(cfg, id, title, 1, order, new string[0]) { }
    public bool IsText { get { return Id == TextId; } }
    public string Content { get { return cfg[Id + ".text", ""]; } set { cfg.Set(Id + ".text", value); cfg.Save(); Invalidate(); } }
    public double DefaultRatio { get { return IsText ? 8 : 5.5; } }
    public static double DefaultZoom(string id) { return id == TextId ? 0.8 : 1; }
    static double Clamp(double ratio) { return Math.Max(LeastRatio, Math.Min(MostRatio, ratio)); }
    public override double Ratio { get { return Clamp(cfg.Num(Id + ".ratio", DefaultRatio)); } }
    public void SetRatio(double? ratio) { cfg.Set(Id + ".ratio", ratio.HasValue ? (object)ratio.Value : ""); cfg.Save(); ApplyZoom(); }
    public override bool CanWiden { get { return false; } }
    protected override float MaxZoom { get { return MostZoom; } }
    protected override float RoundPixels { get { return Radius; } } // 便條可以放很大，圓角不跟著放大

    public override void ReloadArt()
    {
        if (!IsText && picture == null) picture = Artwork.LoadWhole(Program.PathOf(ImagePath));
        // 沒有預覽圖時用機制圖的中間部分，再沒有就用文字
        Image preview = IsText ? null : Artwork.LoadSquare(Program.PathOf(PreviewPath)) ?? Artwork.LoadSquare(Program.PathOf(ImagePath));
        icon = face = preview ?? Artwork.Label(IsText ? "便條" : "214", Color.FromArgb(90, 70, 130), false);
        wideArt = null;
        fill = CustomFill != "" ? ColorTranslator.FromHtml(CustomFill) : Color.Black;
    }

    // 任何按鍵、覺醒、暫停都不影響便條
    public override void KeyPressed(int key) { }
    public override void Advance(double dt) { }

    // 不使用計時器的縮放繪圖：直接以實際像素繪製，外框和文字才不會跟著變粗、變糊
    protected override void Compose(Graphics g)
    {
        int w = ClientSize.Width, h = ClientSize.Height, edge = Bordered ? 2 : 0;
        g.CompositingMode = CompositingMode.SourceCopy;
        // 至少保留 1，完全透明時仍可拖曳
        using (var back = new SolidBrush(Color.FromArgb(Math.Max(1, BackAlpha * 255 / 100), fill))) g.FillRectangle(back, 0, 0, w, h);
        g.CompositingMode = CompositingMode.SourceOver;
        g.SmoothingMode = SmoothingMode.AntiAlias;
        var inner = new RectangleF(edge, edge, w - edge * 2, h - edge * 2);
        if (picture != null)
        {
            g.InterpolationMode = InterpolationMode.HighQualityBicubic;
            g.PixelOffsetMode = PixelOffsetMode.HighQuality;
            float scale = Math.Min(inner.Width / picture.Width, inner.Height / picture.Height), pw = picture.Width * scale, ph = picture.Height * scale;
            g.DrawImage(picture, new RectangleF(inner.X + (inner.Width - pw) / 2, inner.Y + (inner.Height - ph) / 2, pw, ph));
        }
        else DrawText(g, IsText ? Content.Trim() == "" ? "（尚未輸入文字）" : Content.Trim() : "缺少 app\\" + ImagePath, RectangleF.Inflate(inner, -6, -4));
        if (edge > 0)
            using (GraphicsPath p = Ui.Round(new RectangleF(1, 1, w - 2, h - 2), Math.Max(0.1f, RoundPixels)))
            using (var pen = new Pen(Color.FromArgb(214, 184, 40), edge)) g.DrawPath(pen, p);
    }

    // 自動換行，並用放得下的最大字級；「文字大小」再依比例縮小
    void DrawText(Graphics g, string text, RectangleF box)
    {
        if (box.Width < 8 || box.Height < 8) return;
        using (var family = new FontFamily("Microsoft JhengHei UI"))
        using (var sf = new StringFormat { Alignment = StringAlignment.Center, LineAlignment = StringAlignment.Center })
        {
            float low = 6, high = Math.Max(7, box.Height);
            while (high - low > 0.5f)
            {
                float size = (low + high) / 2;
                if (Fits(g, family, sf, text, size, box)) low = size; else high = size;
            }
            float em = Math.Max(6, low * (float)Math.Min(1, TextPercent / 100));
            using (var path = new GraphicsPath())
            using (var pen = new Pen(Color.Black, Math.Max(2, em / 7)) { LineJoin = LineJoin.Round })
            using (var ink = new SolidBrush(Tint))
            {
                path.AddString(text, family, (int)FontStyle.Bold, em, box, sf);
                g.DrawPath(pen, path); g.FillPath(ink, path);
            }
        }
    }
    static bool Fits(Graphics g, FontFamily family, StringFormat sf, string text, float size, RectangleF box)
    {
        using (var font = new Font(family, size, FontStyle.Bold, GraphicsUnit.Pixel))
        {
            // 英數字串不從中間斷開，最長的一段也要放得下；中文可以在任何地方換行
            if (Regex.Matches(text, "[!-~]+").Cast<Match>().Any(word => g.MeasureString(word.Value, font).Width > box.Width)) return false;
            return g.MeasureString(text, font, (int)box.Width, sf).Height <= box.Height;
        }
    }
}

// 強者排熱：不倒數，只依血條層數顯示「強者」或「排熱」
class BossWindow : TimerWindow
{
    public readonly BossState State = new BossState();
    Image strong, vent, counter;
    public BossWindow(Ini cfg, string id, string title, int order) : base(cfg, id, title, 1, order, new string[0]) { State.Lead = Math.Max(0, (int)cfg.Num(id + ".lead", 0)); }
    public void SetLead(double layers) { State.Lead = (int)layers; cfg.Set(Id + ".lead", State.Lead); cfg.Save(); }

    public override void ReloadArt()
    {
        base.ReloadArt();
        strong = Picture("CodeofHonor", "強者", Color.FromArgb(150, 40, 40));
        vent = Picture("EngineCoolingSystem", "排熱", Color.FromArgb(0, 105, 150));
        counter = Picture("StoneofRetaliation", "反擊", Color.FromArgb(95, 60, 140));
        face = icon = strong;
        wideArt = null;
    }
    static Image Picture(string file, string text, Color back)
    {
        return Artwork.LoadSquare(Program.PathOf(Path.Combine("images", file + ".png"))) ?? Artwork.Label(text, back, false);
    }

    protected override bool Showing { get { return false; } }
    // 反擊魔法石的總開關；提示音另有自己的開關
    public bool CounterOn { get { return cfg.Num(Id + ".counter.on", 0) != 0; } set { cfg.Set(Id + ".counter.on", value ? 1 : 0); cfg.Save(); } }
    public override Image Art { get { return CounterOn && State.Low ? counter : State.Vent ? vent : strong; } }
    protected override void BeforeDraw() { face = Art; }
    // 下方顯示即時血量，長條是剩餘比例；還沒讀到時只有空的長條
    protected override void DrawExtra(Graphics g)
    {
        Rectangle bar = DrawStrip(g);
        if (State.Live > 0) DrawBar(g, bar, State.Max == 0 ? 1 : Math.Min(1, (double)State.Live / State.Max), State.Live.ToString(CultureInfo.InvariantCulture), false);
    }

    public void Feed(int value)
    {
        if (!On) return;
        bool vented = State.Feed(value);
        if (State.TakeCounter())
        {
            if (CounterOn) Sound.Play(Id + ".counter");
            Log.Write("boss_counter", "value=" + State.Value + " max=" + State.Max);
        }
        if (!vented) return;
        Sound.Play(Id);
        Log.Write("boss_vent", "value=" + State.Value + " max=" + State.Max);
    }
    // 重設鍵按一下就重新讀取最大血量
    public override void Reset() { base.Reset(); if (State != null) State.Clear(); }
    public override void ResetCountdown() { Reset(); }
}

class FlowWindow : TimerWindow
{
    static readonly Color Accent = Color.FromArgb(60, 220, 255);
    readonly Countdown buff;
    public double BuffDuration { get { return buff.Duration; } }
    public void SetBuffSeconds(double seconds) { buff.Duration = seconds; cfg.Set(Id + ".buffseconds", seconds); cfg.Save(); }
    public int Count;
    double age, lastUse = -10;
    int seenStack;
    int staleStack; // 60 秒結束時畫面上殘留的層數，變動前不再計入
    public readonly KeySlot BuffResetSlot; // 60 秒與計數器的重設鍵；原本的重設鍵只管 15 秒

    public FlowWindow(Ini cfg, string id, string title, int order)
        : base(cfg, id, title, 15, order, new[] { "消耗品 1", "消耗品 2", "消耗品 3", "消耗品 4", "消耗品 5", "消耗品 6" })
    {
        for (int i = 0; i < Slots.Length; i++) Slots[i] = new KeySlot(cfg, id + ".key" + i, "消耗品 " + (i + 1), '1' + i);
        BuffResetSlot = new KeySlot(cfg, id + ".reset60", "增益重設鍵");
        buff = new Countdown(Math.Max(1, cfg.Num(id + ".buffseconds", 60)));
    }

    public override void KeyPressed(int key) { if (HasKey(key)) Use("key:" + KeyListener.Name(key)); }

    // 只處理 15 秒冷卻；60 秒不靠按鍵或寵物啟動
    public void Use(string source)
    {
        if (Clock.Running) return; // 冷卻還沒結束，這次喝水不會觸發水套；也不能擋住冷卻結束後的下一次
        if (age - lastUse < 2) return;
        lastUse = age;
        Log.Write("flow_use", "source=" + source);
        Clock.Start();
    }

    // 圓點只同步畫面層數，不啟動 60 秒
    public void ScreenStack(int stack)
    {
        if (stack > seenStack)
        {
            Log.Write("flow_use", "source=screen stack=" + stack + " previous=" + seenStack + " count=" + Count + " started=" + (Clock.Remaining < 1));
            Consume();
            if (stack > Count) lastUse = age;
        }
        seenStack = stack;
        if (stack != staleStack) staleStack = 0;
        if (!buff.Running && stack > 0 && stack != staleStack && (stack > Count || age - lastUse >= 0.5)) Count = stack;
    }

    void StartBuff() { buff.Start(); Count = 0; }

    // 畫面層數增加代表水套真的觸發了；辨識會慢一點，所以保留 1 秒誤差
    void Consume() { if (Clock.Remaining < 1) Clock.Start(); }

    // 純畫面辨識：只重設 60 秒倒數，不碰 Count 以外的狀態
    public void BuffSeen()
    {
        buff.Start();
    }

    // x2 之後出現數字，但沒有確認是 60：只有在沒有倒數時才開始，不會重設進行中的倒數
    public void BuffGuessed()
    {
        if (!buff.Running) buff.Start();
    }

    public override void Advance(double dt)
    {
        base.Advance(dt);
        bool was = buff.Running;
        buff.Update(dt);
        if (was && !buff.Running)
        {
            Sound.Play(Id + ".buff");
            Count = 0; staleStack = seenStack;
        }
        age += dt;
    }

    public override void Reset() { base.Reset(); buff.Stop(); Count = 0; staleStack = 0; } // 全域重設與停用
    public override void ResetByKey() { base.Reset(); }
    // 第一下：倒數中的秒數回到起點繼續倒數（連按第二下才停止）
    public override void ResetCountdown() { if (Clock.Running) Clock.Start(); }
    public void RestartBuff()
    {
        if (!buff.Running) { ResetBuff(); return; } // 沒在倒數時只清空計數器
        buff.Start();
        Log.Write("flow_restart_buff", "");
    }
    // 停掉 60 秒並清空計數器；畫面上殘留的層數變動前不再計入
    public void ResetBuff()
    {
        buff.Stop(); Count = 0; staleStack = seenStack;
        Log.Write("flow_reset_buff", "stack=" + seenStack);
    }

    protected override int NumberHeight { get { return Side - 14; } }

    protected override void DrawExtra(Graphics g)
    {
        Rectangle bar = DrawStrip(g);
        if (buff.Running) { DrawBar(g, bar, buff); return; }
        for (int i = 0; i < 3; i++)
        {
            var dot = new RectangleF(BoxWidth / 2f - 5 + (i - 1) * 16, bar.Y + 3.5f, 10, 10);
            if (i < Count) using (var fill = new SolidBrush(Accent)) g.FillEllipse(fill, dot);
            else using (var pen = new Pen(Color.FromArgb(130, 140, 150), 1.5f)) g.DrawEllipse(pen, dot);
        }
    }
}

// 風之水晶球：開啟畫面辨識時兩段倒數，上方大字是辨識倒數、下方長條是按鍵倒數；關閉時只有按鍵倒數
class WindWindow : TimerWindow
{
    readonly Countdown seen;
    public readonly double Standard; // 預設秒數
    public WindWindow(Ini cfg, string id, string title, double seconds, int order)
        : base(cfg, id, title, seconds, order, new[] { "快捷鍵 1", "快捷鍵 2" })
    {
        Standard = seconds;
        seen = new Countdown(Math.Max(1, cfg.Num(id + ".scanseconds", seconds)));
    }

    public bool Scan { get { return cfg.Num(Id + ".scan", 1) != 0; } set { cfg.Set(Id + ".scan", value ? 1 : 0); cfg.Save(); seen.Stop(); Invalidate(); } }
    public double ScanSeconds { get { return seen.Duration; } }
    public void SetScanSeconds(double seconds) { seen.Duration = seconds; cfg.Set(Id + ".scanseconds", seconds); cfg.Save(); }
    public override void KeyPressed(int key) { if (HasKey(key)) Clock.Start(); } // 倒數中再按就重新開始
    // 倒數中只有看到起始數字才重新開始；圖示被特效遮住一下再出現不算
    public void ScreenSeen(bool atStart) { if (Scan && (atStart || !seen.Running)) seen.Start(); }

    protected override bool Showing { get { return Scan ? seen.Running : Clock.Running; } }
    protected override double ShownRemaining { get { return Scan ? seen.Remaining : Clock.Remaining; } }
    protected override double ShownElapsed { get { return Scan ? seen.Elapsed : Clock.Elapsed; } }
    protected override int NumberHeight { get { return Scan ? Side - 14 : base.NumberHeight; } }
    public override bool Active { get { return base.Active || seen.Running; } }

    public override void Advance(double dt)
    {
        base.Advance(dt);
        bool was = seen.Running;
        seen.Update(dt);
        if (was && !seen.Running) Sound.Play(Id + ".scan");
    }
    public override void Reset() { base.Reset(); seen.Stop(); }
    public override void ResetCountdown() { base.ResetCountdown(); if (seen.Running) seen.Start(); }

    protected override void DrawExtra(Graphics g)
    {
        if (Scan && Clock.Running) DrawBar(g, DrawStrip(g), Clock);
    }
}

class TitleSwitch
{
    const double WaitSeconds = 10;
    public readonly KeySlot Slot;
    readonly List<TimerWindow> titles;
    double waitUntil;

    public TitleSwitch(Ini cfg, List<TimerWindow> titles)
    {
        this.titles = titles;
        Slot = new KeySlot(cfg, "title.key", "稱號鍵");
    }

    public bool KeyPressed(int key, double now)
    {
        if (key == Slot.Key) { waitUntil = now + WaitSeconds; return true; }
        bool direction = (key >= 0x25 && key <= 0x28) || titles.Exists(t => t.Direction.Key == key);
        if (now >= waitUntil || !direction) return false;
        waitUntil = 0;
        foreach (TimerWindow t in titles) t.Equipped = t.Direction.Key == key;
        return true;
    }
}

class ScreenTarget
{
    public readonly string Id;
    public readonly Action OnSeen;
    public volatile bool On = true;
    Bitmap icon;
    bool yellow;
    public double DigitMatch;
    readonly double baseMatch;
    bool custom;
    public IconFinder Finder;
    public DebuffFinder Debuff; // 只有框選區域目標使用
    public double LastDigits = -1;
    public double LastBuffSeen = -10;
    public bool Gone = true;
    public volatile bool Seen;

    public readonly bool Stacks;
    public volatile int Stack;
    public double StackTime;
    public int NumberReads;

    // 兩種觸發：倒數數字「從無到有」（與遊戲字型無關），或增益未結束就重新出現起始數字（中途刷新）
    public readonly bool AnyNumber;
    const double AbsentSeconds = 0.5; // 消失多久才算結束
    readonly double buffSeconds;      // 增益持續時間：觸發後這段期間不因圖示閃爍而重複觸發
    readonly bool canRefresh;         // 增益未結束時，起始數字重新出現是否算再次觸發
    public readonly bool IconOnly;    // 不需要數字，圖示出現即觸發（自訂計時器、風之水晶球、命運的預言書）
    public readonly string AreaId;    // 有值時只在該框選區域辨識；null 表示在 BUFF 欄
    const double RefreshSeconds = 3;  // 距上次觸發至少多久才算刷新
    public static Ini Cfg;
    public const int DefaultIconLevel = 70, DefaultNumberLevel = 75;
    public const int MinIconSide = 20, MaxIconSide = 132;
    public static bool ValidScale(double scale) { return scale >= MinIconSide / 44.0 && scale <= MaxIconSide / 44.0; }
    public static int NumberDefault(string id) { return id == "flow" ? 90 : DefaultNumberLevel; }
    public static double Level(string id, string kind, int def) { return Math.Max(50, Math.Min(99, Cfg.Num(id + "." + kind, def))) / 100; }
    public double IconLevel, NumberLevel;   // 辨識率：圖示、起始數字達到多少才算相符
    public double IconScore, NumberScore;   // 最近一次的吻合率（設定畫面顯示用）
    public volatile int Reading = -1;       // 圖示上讀到的秒數（設定畫面顯示用），-1 表示沒有數字或讀不出來
    public volatile bool Watched;           // 設定畫面正在看這個項目時才讀數字
    public void ReadNumber(Shot s, Rectangle icon) { if (Watched) Reading = BuffNumber.Read(s, icon); }
    public Action OnWeak;                   // 只看出「出現了數字」、沒有確認是起始數字時的動作
    public volatile bool Weak;
    StartNumber start;
    public void ApplyLevels() { IconLevel = Level(Id, "iconlevel", DefaultIconLevel); NumberLevel = Level(Id, "numberlevel", NumberDefault(Id)); }
    // 增益剛出現時，把畫面上的數字記成範本；增益未結束又看到同一個數字就是被刷新。
    // 內建圖的字型和大小與畫面不完全相同，分不清 36 和 26、35，所以只在還沒有範本時使用，並提高門檻
    const double SameNumber = 0.92, BuiltInRefresh = 0.85, SecondLook = 0.4;
    readonly StartNumber[] own = new StartNumber[2]; // 剛出現、以及稍後各一張：第一張可能還在淡入
    public void SeeRefreshable(double now, Shot s)
    {
        bool number = Finder.HasNumber(s);
        bool start = false;
        if (number)
        {
            double level = own[0] == null ? BuiltInRefresh : SameNumber;
            NumberScore = own[0] == null ? BuiltInScore(s) : own.Where(n => n != null).Max(n => n.Score(s, Finder.Found));
            start = NumberScore >= level;
        }
        double before = triggerTime;
        bool first = armed;
        UpdateNumber(now, number || !armed, start ? 1 : 0); // 圖示還在就不算消失，只是數字一時讀不到
        if (triggerTime != before && first) { own[0] = StartNumber.From(s, Finder.Found); own[1] = null; freshTime = now; }
        else if (number && own[1] == null && own[0] != null && now - freshTime >= SecondLook && now - freshTime < 1) own[1] = StartNumber.From(s, Finder.Found);
    }
    double BuiltInScore(Shot s) { return start.Score(s, Finder.Found); }
    double freshTime = -100;

    public double ReadStart(Shot s) { return NumberScore = start.Score(s, Finder.Found); }
    StartNumber sized;

    // Boss血條區域的 Debuff（風之水晶球、命運的預言書）。圖示可能一直被補上而從不消失，所以除了「消失後再出現」，
    // 看到起始數字也算觸發。AtStart：這次是看到起始數字，倒數中也要重新開始
    const double DebuffNumber = 0.85, StartShown = 1.3; // 起始數字會停留約 1 秒，期間不重複觸發
    public volatile bool AtStart;
    public void SeeDebuff(double now, Shot s, bool found)
    {
        bool first = false;
        NumberScore = 0;
        if (found)
        {
            if (sized == null || sizedSide != Debuff.Found.Width) { sizedSide = Debuff.Found.Width; sized = new StartNumber(icon, sizedSide / 44.0); }
            // 圖示常貼著框選範圍的邊緣，四周補黑邊才能微調對齊
            const int Margin = 6;
            NumberScore = sized.Score(s.Cut(Debuff.Found, Margin), new Rectangle(Margin, Margin, Debuff.Found.Width, Debuff.Found.Height));
            first = NumberScore >= DebuffNumber;
        }
        double before = triggerTime;
        UpdateNumber(now, found);
        bool fresh = triggerTime != before;
        if (!fresh && first && now - triggerTime >= StartShown)
        {
            triggerTime = now; armed = false;
            Seen = true;
            fresh = true;
            Log.Write("trigger", "id=" + Id + " start=" + (int)Math.Round(NumberScore * 100));
        }
        if (fresh) AtStart = first;
    }
    int sizedSide;

    // 流水：層數（沒有數字的圖示）和 60 秒倒數（有數字的圖示）可能同時存在，逐一判斷、互不影響
    const int NumberConfirm = 3;       // 連續讀到幾次才算，避免背景亮光造成的瞬間誤認
    const int FreshLeast = 55;         // 流水從 60 秒開始，讀到的秒數低於這個就不是剛出現
    const double NumberGone = 0.6;     // 倒數圖示消失多久後再出現才算新的；層數圖示還看得到時用這個
    const double AllGone = 2;          // 所有流水圖示都看不到時要更久，避免只是被遮住
    bool numbered = true;              // 目前的倒數已處理過；開程式時正在倒數的不算新的
    double numberGoneFrom = -1;
    int steady;
    string flowLog = "";
    // 所有流水圖示都看不到
    public void FlowGone(double now)
    {
        ForgetStack();
        NoNumber(now, AllGone);
        LogFlow("none");
    }
    void NoNumber(double now, double least)
    {
        steady = 0;
        if (numberGoneFrom < 0) numberGoneFrom = now;
        if (now - numberGoneFrom >= least) numbered = false;
    }
    void LogFlow(string seen)
    {
        if (seen == flowLog) return;
        flowLog = seen;
        Log.Write("flow_icons", "seen=" + seen);
    }
    public void SeeFlow(double now, Shot s)
    {
        if (now - StackTime > 2) Stack = 0;
        if (sized == null) sized = new StartNumber(icon, Finder.Scale); // 內建圖和畫面大小不同，用相同大小再比一次
        int stack = 0;
        bool counting = false;
        double best = 0;
        Rectangle number = Rectangle.Empty;
        var seen = new List<string>();
        foreach (Rectangle r in Finder.FindEach(s, IconLevel))
        {
            bool mark = Finder.HasStackMark(s, r.Location);
            if (!mark && Finder.HasNumber(s, r.Location))
            {
                best = Math.Max(best, Math.Max(start.Score(s, r), sized.Score(s, r)));
                number = r;
                counting |= Finder.HasTens(s, r.Location);
                seen.Add("number");
                continue;
            }
            stack = Math.Max(stack, mark ? 2 : 1);
            seen.Add(mark ? "x2" : "x1");
        }
        seen.Sort(StringComparer.Ordinal);
        LogFlow(string.Join("+", seen.ToArray()));

        // 指示球
        if (stack > 0) SeeStack(stack, now);
        else { ForgetStack(); Stack = 0; }

        // 60 秒倒數
        NumberScore = best;
        if (!number.IsEmpty) ReadNumber(s, number);
        if (best >= NumberLevel)
        {
            numbered = true; steady = 0; numberGoneFrom = -1;
            if (now - LastBuffSeen >= 1.5)
            {
                Seen = true;
                Log.Write("trigger", string.Format(CultureInfo.InvariantCulture, "id={0} number={1:0.00} read={2}", Id, best, BuffNumber.Read(s, number)));
            }
            LastBuffSeen = now;
            return;
        }
        if (!counting) { NoNumber(now, stack > 0 ? NumberGone : AllGone); return; }
        numberGoneFrom = -1;
        if (numbered || ++steady < NumberConfirm) return;
        numbered = true; steady = 0;
        double sure;
        int left = BuffNumber.Read(s, number, out sure);
        // 已經倒數一陣子才看到，不是剛觸發。要確實讀到兩位數才擋，讀錯不能害真正的 60 漏掉
        bool late = left >= 10 && left < FreshLeast && sure >= 0.85;
        Log.Write("flow_number", "id=" + Id + " start=" + (int)Math.Round(best * 100) + " read=" + left + " ignored=" + late + " sure=" + (int)Math.Round(sure * 100));
        if (!late) Weak = true;
    }

    // 超越欄的一個圖示。超越只會從 10 秒開始；其他職業有圖示相同但超過 10 秒的增益，倒數經過 10 時不算。
    // Counted：現在的 10 是從更大的數字倒數下來的
    class Seen10 { public Rectangle At; public double Time, AboveFrom = -100, Above = -100, TenFrom = -100, Ten = -100; public bool Counted, Taken; }
    readonly List<Seen10> tracks = new List<Seen10>();
    const double AboveGap = 1.5, AboveLeast = 0.5, TenGone = 0.3;
    const double TenShown = 1; // 10 只會顯示約 1 秒：過了 1 秒又重新出現才是下一次
    public static bool SkipEleven { get { return Cfg.Num("chowall.skip11", 1) != 0; } }

    // 任一個圖示新出現起始數字就回傳 true。每個圖示各自判斷；從 11 以上倒數到 10 的不算
    // origin：擷取範圍在螢幕上的位置。範圍會移動，圖示要用螢幕座標才分得清是哪一個
    public bool ReadStartAny(Shot s, double now, Point origin)
    {
        double best = 0;
        bool found = false;
        tracks.RemoveAll(t => now - t.Time > AboveGap);
        foreach (Seen10 t in tracks) t.Taken = false;
        // 同一個圖示相鄰幾個像素都會吻合，合併成一組
        var icons = new List<List<Rectangle>>();
        foreach (Rectangle r in Finder.FindAll(s, IconLevel))
        {
            List<Rectangle> near = icons.Find(g => Near(g[0], r));
            if (near == null) icons.Add(new List<Rectangle> { r }); else near.Add(r);
        }
        var scores = icons.Select(g => g.Max(r => start.Score(s, r))).ToArray();
        var tens = scores.Select(v => v >= NumberLevel).ToArray();
        var aboves = icons.Select((g, n) => !tens[n] && Finder.HasTens(s, g[g.Count / 2].Location)).ToArray();
        Seen10[] pairs = Pair(icons.Select(g => OnScreen(g[0], origin)).ToArray(), tens, aboves, now);
        for (int i = 0; i < icons.Count; i++)
        {
            List<Rectangle> icon = icons[i];
            bool ten = tens[i], above = aboves[i];
            best = Math.Max(best, scores[i]);
            Seen10 t = pairs[i];
            if (t == null) tracks.Add(t = new Seen10());
            t.At = OnScreen(icon[0], origin); t.Time = now;
            if (t.Counted && now - t.Ten > AbsentSeconds) { t.Counted = false; t.Above = -100; } // 消失過再出現的是新的增益
            if (above)
            {
                if (now - t.Above > AboveGap) t.AboveFrom = now;
                t.Above = now; t.Counted = false;
            }
            else if (ten)
            {
                // 兩位數要持續看到一段時間才算，避免圖示淡入時把 10 誤認成別的數字
                if (!t.Counted && now - t.Ten > TenGone && now - t.Above <= AboveGap && t.Above - t.AboveFrom >= AboveLeast)
                {
                    t.Counted = true; t.TenFrom = now;
                    if (SkipEleven) Log.Write("above10_skip", "id=" + Id);
                    else found = true;
                }
                if (now - t.Ten > TenGone && now - t.TenFrom >= TenShown)
                {
                    t.TenFrom = now;
                    if (t.Counted) { t.Counted = false; t.Above = -100; }
                    found = true;
                }
                t.Ten = now;
            }
            else if (now - t.Ten > TenGone && t.Counted) { t.Counted = false; t.Above = -100; } // 已經低於 10，之後再出現 10 就是刷新
        }
        NumberScore = best;
        return found;
    }
    // 每個圖示對應到上一次的哪一個。增益出現或消失時其他圖示會移位，所以先看數字能不能接續，再看位置
    Seen10[] Pair(Rectangle[] at, bool[] tens, bool[] aboves, double now)
    {
        var pairs = new Seen10[at.Length];
        Func<Seen10, bool> wasAbove = x => x.Above > x.Ten && now - x.Above <= AboveGap, wasTen = x => x.Ten >= x.Above && now - x.Ten <= TenGone;
        Action<bool[], Func<Seen10, bool>, bool> match = (which, fits, moved) =>
        {
            for (int i = 0; i < at.Length; i++)
            {
                if (pairs[i] != null || (which != null && !which[i])) continue;
                Seen10 t = tracks.Find(x => !x.Taken && fits(x) && (moved ? now - x.Time <= AbsentSeconds : Near(x.At, at[i])));
                if (t == null) continue;
                t.Taken = true; pairs[i] = t;
            }
        };
        match(aboves, wasAbove, false); match(aboves, wasAbove, true); // 還在兩位數
        match(tens, wasTen, false); match(tens, wasAbove, false); match(tens, wasAbove, true); match(tens, wasTen, true); // 停在 10，或剛從 11 降到 10
        match(null, x => !wasAbove(x), false);
        return pairs;
    }
    static Rectangle OnScreen(Rectangle r, Point origin) { r.Offset(origin); return r; }
    static bool Near(Rectangle a, Rectangle b) { return Math.Abs(a.X - b.X) < a.Width / 2 && Math.Abs(a.Y - b.Y) < a.Height / 2; }

    // 超越欄：有圖示新出現起始數字就觸發
    public void UpdateStart(bool present, bool skip)
    {
        if (!present) return;
        if (skip) { Log.Write("except_skip", "id=" + Id); return; } // 排除鍵剛按下：這次出現不算觸發
        Seen = true;
        Log.Write("trigger", "id=" + Id + " start=" + (int)Math.Round(NumberScore * 100));
    }
    bool armed, counted;
    double numberTime = -10, startTime = -10, triggerTime = -100;

    const int StackConfirm = 3;              // 層數要連續讀到幾次才採用，避免瞬間誤認讓計數增加
    int candidate, repeats;
    public void SeeStack(int stack, double now)
    {
        if (stack != candidate) { candidate = stack; repeats = 0; }
        if (++repeats < StackConfirm) return;
        Stack = stack; StackTime = now; NumberReads = 0;
    }
    public void ForgetStack() { candidate = repeats = 0; }
    public void Disarm() { armed = counted = false; }
    public void UpdateNumber(double now, bool visible, double startMatch = 0)
    {
        bool start = visible && startMatch >= NumberLevel;
        bool refreshed = canRefresh && start && counted && now - startTime >= AbsentSeconds && now - triggerTime >= RefreshSeconds;
        if (start) startTime = now;
        if (visible) counted = !start; // 上一次看到的是起始數字以外的數字
        if (!visible)
        {
            if (now - numberTime >= AbsentSeconds && now - triggerTime >= buffSeconds) armed = true;
            return;
        }
        numberTime = now;
        if (!armed && !refreshed) return;
        bool fresh = armed;
        armed = false;
        triggerTime = now;
        Seen = true;
        Log.Write("trigger", "id=" + Id + (fresh ? "" : " refresh=true"));
    }

    bool visible;
    public void LogVisible(bool now, double score, Point at, double scale)
    {
        if (now == visible) return;
        visible = now;
        Log.Write(now ? "icon_found" : "icon_lost", string.Format(CultureInfo.InvariantCulture, "id={0} score={1:0.00} x={2} y={3} scale={4:0.000}", Id, score, at.X, at.Y, scale));
    }

    public ScreenTarget(string id, bool yellow, double digitMatch, Action onSeen, bool stacks = false, bool anyNumber = false,
        double buffSeconds = 11, bool canRefresh = false, bool iconOnly = false, string areaId = null)
    {
        AnyNumber = anyNumber || iconOnly; IconOnly = iconOnly; AreaId = areaId;
        this.buffSeconds = buffSeconds; this.canRefresh = canRefresh;
        Id = id; OnSeen = onSeen; this.yellow = yellow; DigitMatch = digitMatch; Stacks = stacks;
        baseMatch = digitMatch;
        Load();
    }
    public void Load()
    {
        custom = Program.HasUserMatch(Id);
        icon = Program.LoadMatch(Id);
        if (IconOnly) yellow = MostlyYellow(icon);
        double refscale = custom ? Cfg.Num(Id + ".refscale", StartNumber.NativeScale) : StartNumber.NativeScale;
        start = new StartNumber(icon, ValidScale(refscale) ? refscale : StartNumber.NativeScale);
        ApplyLevels();
        DigitMatch = custom ? Math.Max(baseMatch, 0.65) : baseMatch;
        if (AreaId != null)
        {
            // 只有 Boss血條 會記住圖示大小；月像區域的 .side 是月像自己的設定
            int learned = AreaId == ScreenWatcher.EffectAreaId ? (int)Cfg.Num(AreaId + ".side", 0) : 0;
            Debuff = new DebuffFinder(icon, learned > 0 ? learned : (int)Math.Round(44 * (custom ? Cfg.Num(Id + ".refscale", 1) : 1)), learned > 0 || (custom && Cfg.Num(Id + ".refscale", 0) > 0));
        }
        OwnScale = custom && ValidScale(refscale) ? refscale : 0; // 自行擷取時已知道大小
        probes.Clear();
        if (Finder != null) Finder = NewFinder(Finder.Scale); // 辨識圖可能換了，大小相同也要重做
        sized = null;
        Log.Write("image", "id=" + Id + " custom=" + custom);
    }
    static bool MostlyYellow(Bitmap b)
    {
        var s = new Shot(b);
        long y = 0, c = 0;
        for (int j = 5; j < s.H - 5; j++)
            for (int i = 5; i < s.W - 5; i++) { y += Math.Max(0, s.Yellow(i, j)); c += Math.Max(0, s.Cyan(i, j)); }
        return y > c;
    }
    public void UseScale(double scale)
    {
        // 獨立區域固定用擷取時的比例，不受 BUFF 欄的縮放偵測影響
        if (AreaId != null)
        {
            double own = Cfg.Num(Id + ".refscale", StartNumber.NativeScale);
            if (ValidScale(own)) scale = own;
        }
        if (Finder != null && Finder.Scale == scale) return;
        Finder = NewFinder(scale);
        sized = null;
    }

    // 每張辨識圖裁切的鬆緊不同，在同一個畫面上最吻合的大小也不同，所以各自記住；0 表示還不知道，先用共用的大小
    public double OwnScale;
    public double LastFound = -100;
    public const double SureMatch = 0.85; // 分數達此值才記住大小
    const int ProbeRange = 8;
    int probe;
    readonly Dictionary<int, IconFinder> probes = new Dictionary<int, IconFinder>();
    // 用目前的大小找不到時，每次在附近多試一種大小；回傳找到的大小，沒有則為 0
    public double Probe(Shot s, double around, double enough)
    {
        int side = (int)Math.Round(44 * around) + probe - ProbeRange;
        probe = (probe + 1) % (ProbeRange * 2 + 1);
        if (!ValidScale(side / 44.0)) return 0;
        IconFinder f;
        if (!probes.TryGetValue(side, out f)) probes[side] = f = NewFinder(side / 44.0);
        return f.Find(s, enough) >= Math.Max(SureMatch, IconLevel) ? side / 44.0 : 0;
    }
    public IconFinder NewFinder(double scale) { return new IconFinder(icon, scale, yellow, Stacks) { CheckOne = !custom && !AnyNumber }; }
}

// 讀出增益圖示右下角的剩餘秒數，只供設定頁顯示，不影響觸發
static class BuffNumber
{
    const int W = 7, H = 13, Gap = 7;      // 字樣大小（含上下與右側各 1 像素黑邊）；個位與十位的距離
    const double Side = 32;                // 字樣取自 32 像素的圖示
    const double OnesLevel = 0.8, TensLevel = 0.75;
    const int TensColumns = 5;             // 十位數的右緣會被個位數的黑邊蓋住，只比對左邊幾欄
    // 遊戲增益圖示的數字 0–9，每格是亮度（a–q）
    static readonly double[][] Font = new[] {
        "aaaaaaaanqpgaaqqqqqeaqkajqnaqaaaqqaqaaapqanaaanqapaaapqaqaaaqqaqjajqnaqqqqqeaanqpeaaaaaaaaa",
        "aaaaaaaaaaaaaaakqqaaaaqqqaaaaaqqaaaaaqqaaaaaqqaaaaaqqaaaaaqqaaaaaqqaaaqqqqqqaqqqqqqaaaaaaaa",
        "aaaaaaaakqqkaapqqqqkalhaeqpaaaaapqaaaaapnaaaaeqgaaaaqnaaaapqaaaanqeaaapqqqqqeqqqqqqeaaaaaaa",
        "aaaaaaakqqkaaaqqqqkaahaaqqaaaaapqaaaahqnaaeqqqgaaaaakqkaaaaapqanaaeqqaqqqqqnagpqpkaaaaaaaaa",
        "aaaaaaaaaaaaaaaapqqaaahqqqaaaqnqqaakqaqqaaqkaqqaapaaqqaaqqqqqqaqqqqqqaaaaqqaaaaaqqaaaaaaaaa",
        "aaaaaaalqqqqkanqqqqkapqaaaaapqaaaaapqaaaaaqqqqlaaaeaeqlaaaaanqalaaeqqaqqqqqkalnqpjaaaaaaaaa",
        "aaaaaaaakqpjaapqqqqhaqnaahaaqaaaaaapaaaaaaplqqnaaqhaaqpaqaaanqaqkaaqqapqqqqnaalqqkaaaaaaaaa",
        "aaaaaaaqqqqqqaqqqqqnaaaakqaaaaaqjahaalqaaeaaqlaaeagqgaaaakqeaaaanqaaaaapqaaaaaqqaaaaaaaaaaa",
        "aaaaaaaaaaaaaaakqqlaanqeaqnaqqaanqanqkaqnaanqqpaaapnqqhanqaaqqaqnaanqalqaaqpaakpqlaaaaaaaaa",
        "aaaaaaaepqneaaqqqqqaaqeanqlapaaeqqanaaaqqaqeakqqakpqkpqaaaaaqqahaakqkaqqqqpaajpqlaaaaaaaaaa"
    }.Select(f => f.Select(c => (double)(c - 'a')).ToArray()).ToArray();

    struct Hit { public int Digit; public double Score, X, Y; }

    // 讀不出來回傳 -1
    public static int Read(Shot s, Rectangle icon) { double sure; return Read(s, icon, out sure); }

    // sure：兩個數字中較低的吻合率
    public static int Read(Shot s, Rectangle icon, out double sure)
    {
        int value = -1;
        sure = 0;
        double top = 0;
        foreach (double fit in new[] { 0.92, 1, 1.08, 1.16, 1.24 }) // 辨識圖裁切的鬆緊不同，實際字級可能比圖示大一些
        {
            double k = icon.Width / Side * fit;
            var ones = new Hit();
            for (int gx = -2; gx <= 7; gx++)
                for (int gy = -2; gy <= 7; gy++)
                {
                    Hit h = Best(s, icon.Right - (gx + W - 1) * k, icon.Bottom - (gy + H - 1) * k, k, W);
                    if (h.Score > ones.Score) ones = h;
                }
            if (ones.Score < OnesLevel || ones.Score <= top) continue;
            Hit right = Beside(s, ones, k, 1, W);
            if (right.Score >= OnesLevel) ones = right; // 剛才認到的是十位數
            Hit tens = Beside(s, ones, k, -1, TensColumns);
            top = ones.Score;
            value = ones.Digit + (tens.Score >= TensLevel ? tens.Digit * 10 : 0);
            sure = tens.Score >= TensLevel ? Math.Min(ones.Score, tens.Score) : ones.Score;
        }
        return value;
    }

    static Hit Beside(Shot s, Hit from, double k, int way, int columns)
    {
        var best = new Hit();
        for (double gap = Gap - 1; gap <= Gap + 1; gap += 0.5)
        {
            Hit h = Best(s, from.X + way * gap * k, from.Y, k, columns);
            if (h.Score > best.Score) best = h;
        }
        return best;
    }

    // 左上角在 (x, y) 時最像哪個數字
    static Hit Best(Shot s, double x, double y, double k, int columns)
    {
        var seen = new double[W * H];
        double mean = 0, peak = 0;
        for (int j = 0; j < H; j++)
            for (int i = 0; i < columns; i++)
            {
                double v = Sample(s, x + i * k, y + j * k);
                seen[j * W + i] = v; mean += v; peak = Math.Max(peak, v);
            }
        var best = new Hit { X = x, Y = y };
        if (peak < 170) return best; // 沒有白字
        mean /= columns * H;
        for (int d = 0; d < Font.Length; d++)
        {
            double[] f = Font[d];
            double fm = 0, a = 0, b = 0, c = 0;
            for (int j = 0; j < H; j++) for (int i = 0; i < columns; i++) fm += f[j * W + i];
            fm /= columns * H;
            for (int j = 0; j < H; j++)
                for (int i = 0; i < columns; i++)
                {
                    double u = seen[j * W + i] - mean, v = f[j * W + i] - fm;
                    a += u * v; b += u * u; c += v * v;
                }
            double score = b > 0 ? a / Math.Sqrt(b * c) : 0;
            if (score > best.Score) { best.Score = score; best.Digit = d; }
        }
        return best;
    }

    static double Sample(Shot s, double x, double y)
    {
        int ix = (int)Math.Floor(x), iy = (int)Math.Floor(y);
        if (ix < 0 || iy < 0 || ix + 1 >= s.W || iy + 1 >= s.H) return 0;
        double fx = x - ix, fy = y - iy;
        return (s.White(ix, iy) * (1 - fx) + s.White(ix + 1, iy) * fx) * (1 - fy) + (s.White(ix, iy + 1) * (1 - fx) + s.White(ix + 1, iy + 1) * fx) * fy;
    }
}

// 月像辨識：在月像區域內找出目前最像的一張月像圖。畫面上顯示著某個月像時，覺醒才開始計時
class MoonDetector
{
    public class Phase
    {
        public string Id;
        public volatile bool On;
        public double Score, Level;
    }
    class Template { public Phase Owner; public Bitmap Image; } // Owner 為 null：灰階圖，認到也不觸發
    // 某個大小下的取樣點（圓形範圍，含外框；四角是透明背景不取）與各圖在這些點上的顏色
    class Sized { public int[] X, Y; public double[][] Color; public double[] Norm; public double[][] Mean; }

    public const int DefaultLevel = 80;
    const int MinSide = 24, MaxSide = 112, SideStep = 3, SidesPerPass = 4;
    const double Gone = 0.5; // 消失多久才算結束
    public readonly List<Phase> Phases = new List<Phase>();
    readonly List<Template> templates = new List<Template>();
    readonly Dictionary<int, Sized> sizes = new Dictionary<int, Sized>();
    Ini cfg;
    int side, hint, cycle, count; // side：確定的圖示大小；hint：上一輪最像的大小
    Phase pending;
    volatile Phase active; // 目前畫面上顯示的月像（介面執行緒會讀取）
    public bool Showing(Phase p) { return active == p; }
    public void Clear() { active = pending = null; }
    double lastSeen = -10;

    public MoonDetector()
    {
        foreach (string id in new[] { "moon_half", "moon_new", "moon_full" }) Phases.Add(new Phase { Id = id });
    }
    public bool Wanted { get { return Phases.Exists(p => p.On); } }
    public Phase Find(string id) { return Phases.Find(p => p.Id == id); }
    public void ApplyLevels() { foreach (Phase p in Phases) p.Level = ScreenTarget.Level(p.Id, "iconlevel", DefaultLevel); }

    public static IEnumerable<Bitmap> BuiltIn(string id)
    {
        foreach (string[] item in Data)
            if (item[0] == id) yield return Picture(item[1], item[2]);
    }

    // 優先使用 match\Noah_Moonlight_System 裡的圖；沒有或讀不了才用程式內建的
    static Bitmap Picture(string name, string fallback)
    {
        string path = Program.PathOf(Path.Combine(Path.Combine("match", "Noah_Moonlight_System"), name + ".png"));
        if (File.Exists(path))
        {
            try { using (var file = new Bitmap(path)) return new Bitmap(file); }
            catch (ArgumentException e) { Log.Write("moon_image_bad", "name=" + name + " error=" + e.Message); }
        }
        using (var stream = new MemoryStream(Convert.FromBase64String(fallback)))
        using (var image = new Bitmap(stream))
            return new Bitmap(image);
    }

    // 自行擷取過的月像改用自己的圖，其他用內建圖。known 是剛擷取的圖示大小
    public void Load(Ini cfg, int known)
    {
        this.cfg = cfg;
        foreach (Template t in templates) t.Image.Dispose();
        templates.Clear(); sizes.Clear(); hint = 0;
        foreach (Bitmap b in BuiltIn("")) templates.Add(new Template { Image = b });
        foreach (Phase p in Phases)
        {
            if (Program.HasUserMatch(p.Id)) templates.Add(new Template { Owner = p, Image = Program.LoadMatch(p.Id) });
            else foreach (Bitmap b in BuiltIn(p.Id)) templates.Add(new Template { Owner = p, Image = b });
        }
        if (known > 0) { cfg.Set("moon.side", known); cfg.Save(); }
        side = (int)cfg.Num("moon.side", 0);
        if (side < MinSide || side > ScreenTarget.MaxIconSide) side = 0;
        ApplyLevels();
    }
    public void Forget(Ini cfg) { cfg.Set("moon.side", 0); cfg.Save(); side = hint = 0; }

    public void Search(double now, Shot s)
    {
        Template best = null; double score = 0; var at = Point.Empty; int found = 0;
        if (side > 0) Scan(s, side, ref best, ref score, ref at, ref found);
        if (hint > 0 && hint != side) Scan(s, hint, ref best, ref score, ref at, ref found);
        if (score < 0.95) // 大小未知或不夠像：輪流嘗試其他大小
        {
            int total = (MaxSide - MinSide) / SideStep + 1;
            for (int i = 0; i < SidesPerPass; i++) Scan(s, MinSide + SideStep * (cycle++ % total), ref best, ref score, ref at, ref found);
            if (best != null && found != side) // 在相鄰大小中找出最吻合的
                for (int center = 0; center != found; ) // 一路往更吻合的大小靠近
                {
                    center = found;
                    for (int v = Math.Max(MinSide, center - 4); v <= Math.Min(MaxSide, center + 4); v++)
                        if (v != center) Near(s, v, ref best, ref score, ref at, ref found);
                }
        }
        hint = score >= 0.6 ? found : 0;
        foreach (Phase p in Phases) p.Score = best != null && best.Owner == p ? score : 0;
        Phase seen = best != null && best.Owner != null && score >= best.Owner.Level ? best.Owner : null;
        if (seen != null && score >= 0.95 && found != side) { side = found; cfg.Set("moon.side", side); cfg.Save(); }
        Update(now, seen, score, at);
    }

    void Update(double now, Phase seen, double score, Point at)
    {
        if (seen == null)
        {
            pending = null;
            if (active != null && now - lastSeen >= Gone) { Log.Write("moon_lost", "id=" + active.Id); active = null; }
            return;
        }
        lastSeen = now;
        if (seen == active) { pending = null; return; }
        if (seen != pending) { pending = seen; count = 0; }
        if (++count < 2) return; // 連續兩次都認到同一個月像才算數，避免切換動畫誤觸
        active = seen; pending = null;
        Log.Write("moon_seen", string.Format(CultureInfo.InvariantCulture, "id={0} score={1:0.00} x={2} y={3} side={4}", seen.Id, score, at.X, at.Y, side));
    }

    Sized For(int v)
    {
        Sized z;
        if (sizes.TryGetValue(v, out z)) return z;
        var xs = new List<int>(); var ys = new List<int>();
        const int Grid = 16;
        for (int j = 0; j < Grid; j++)
            for (int i = 0; i < Grid; i++)
            {
                double dx = (i + 0.5) / Grid * 0.84 - 0.42, dy = (j + 0.5) / Grid * 0.84 - 0.42;
                if (dx * dx + dy * dy > 0.42 * 0.42) continue;
                xs.Add((int)((0.5 + dx) * v)); ys.Add((int)((0.5 + dy) * v));
            }
        z = new Sized { X = xs.ToArray(), Y = ys.ToArray(), Color = new double[templates.Count][], Norm = new double[templates.Count], Mean = new double[templates.Count][] };
        for (int t = 0; t < templates.Count; t++)
            using (var b = new Bitmap(v, v, PixelFormat.Format32bppArgb))
            {
                using (Graphics g = Graphics.FromImage(b))
                {
                    g.Clear(Color.Black);
                    g.InterpolationMode = InterpolationMode.HighQualityBicubic;
                    g.PixelOffsetMode = PixelOffsetMode.HighQuality;
                    g.DrawImage(templates[t].Image, new Rectangle(0, 0, v, v));
                }
                var shot = new Shot(b);
                var c = new double[z.X.Length * 3];
                var mean = new double[3];
                for (int i = 0; i < c.Length; i++) { c[i] = shot.D[z.Y[i / 3] * shot.Stride + z.X[i / 3] * 4 + i % 3]; mean[i % 3] += c[i] / z.X.Length; }
                double all = (mean[0] + mean[1] + mean[2]) / 3, norm = 0;
                for (int i = 0; i < c.Length; i++) { c[i] -= all; norm += c[i] * c[i]; }
                z.Color[t] = c; z.Norm[t] = norm; z.Mean[t] = mean;
            }
        return sizes[v] = z;
    }

    // 先隔點粗找，再在最好的位置周圍逐點比對
    void Scan(Shot s, int v, ref Template best, ref double score, ref Point at, ref int found)
    {
        if (v > s.W || v > s.H) return;
        Sized z = For(v);
        var window = new double[z.X.Length * 3];
        double top = 0; var where = Point.Empty; int which = -1;
        int step = v < 48 ? 1 : 2; // 小圖示差 1 像素分數就掉很多，逐點找
        for (int y = 0; y <= s.H - v; y += step)
            for (int x = 0; x <= s.W - v; x += step) Compare(s, z, window, x, y, ref top, ref where, ref which);
        if (which < 0 || top < 0.4) return;
        Point coarse = where;
        for (int y = Math.Max(0, coarse.Y - 1); y <= Math.Min(s.H - v, coarse.Y + 1); y++)
            for (int x = Math.Max(0, coarse.X - 1); x <= Math.Min(s.W - v, coarse.X + 1); x++) Compare(s, z, window, x, y, ref top, ref where, ref which);
        if (top > score) { score = top; best = templates[which]; at = where; found = v; }
    }

    // 在目前最好的位置周圍逐點比對另一個大小（以圖示中心對齊）
    void Near(Shot s, int v, ref Template best, ref double score, ref Point at, ref int found)
    {
        if (v > s.W || v > s.H) return;
        Sized z = For(v);
        var window = new double[z.X.Length * 3];
        int cx = at.X + (found - v) / 2, cy = at.Y + (found - v) / 2;
        double top = score; var where = at; int which = -1;
        for (int y = Math.Max(0, cy - 2); y <= Math.Min(s.H - v, cy + 2); y++)
            for (int x = Math.Max(0, cx - 2); x <= Math.Min(s.W - v, cx + 2); x++) Compare(s, z, window, x, y, ref top, ref where, ref which);
        if (which >= 0) { score = top; best = templates[which]; at = where; found = v; }
    }

    void Compare(Shot s, Sized z, double[] window, int ox, int oy, ref double top, ref Point where, ref int which)
    {
        double r0 = 0, r1 = 0, r2 = 0, sq = 0;
        int n = z.X.Length;
        for (int i = 0; i < n; i++)
        {
            int p = (oy + z.Y[i]) * s.Stride + (ox + z.X[i]) * 4;
            double a = s.D[p], b = s.D[p + 1], c = s.D[p + 2];
            window[i * 3] = a; window[i * 3 + 1] = b; window[i * 3 + 2] = c;
            r0 += a; r1 += b; r2 += c; sq += a * a + b * b + c * c;
        }
        double sum = r0 + r1 + r2, var = sq - sum * sum / window.Length;
        if (var < window.Length * 25) return; // 單色背景
        for (int t = 0; t < z.Norm.Length; t++)
        {
            double[] mean = z.Mean[t];
            if (Math.Abs(r0 / n - mean[0]) > 45 || Math.Abs(r1 / n - mean[1]) > 45 || Math.Abs(r2 / n - mean[2]) > 45) continue; // 顏色差太多
            double[] color = z.Color[t];
            double dot = 0;
            for (int i = 0; i < color.Length; i++) dot += window[i] * color[i];
            double match = dot / Math.Sqrt(var * z.Norm[t]);
            if (match > top) { top = match; where = new Point(ox, oy); which = t; }
        }
    }

    // 內建月像圖（灰階的一張 id 為空字串，只用來避免誤認）
    static readonly string[][] Data = {
        new[] { "moon_new", "Blue_Moon",
            "iVBORw0KGgoAAAANSUhEUgAAAEYAAABGCAYAAABxLuKEAAAACXBIWXMAADXUAAA11AFeZeUIAAAgAElEQVR4AcVbh3ccx3mfbXd7" +
            "/Q6HDhzagQTEInaJImXLVi+25chJ/F5e/JKXl/xteXlpjmPFlknJRSwiRdIiRRCEQAJEB67329vbkt83e3s6gCDFJmvuze3u7NTf" +
            "fG2+mWXsiUPosUsGgyjifexi30kB8Ttp9f5GBSQRZL2tKz1/p0F68tZpHPpjFfd4UMJCEXNbMQIhIMvyUVzfkyTJsCyrgHujlYve" +
            "u7GV9O1f5G+/iYe2QBQbAijHLMv+K8sSkpbFEozJKnD5Au9KiASlG3ZSku2+eNbX74piaIA0KV3goBOCJL/f1RU/MjU13ac1GtFm" +
            "U4/ZtlxhzA/K0RutQe9GNW7aTsCeGqe/FDDUcS9YKQ5WGgYrTeB5iknScUkW3+jt7T381tvvDLz73o+6FI/Hm0qlQ5pWj9q2Bn6V" +
            "IOVlRA+ANIgJXUbcCYYL0lODQhV8W6zkdlJBG3HEPrTUW2+wIQxrkD+LLIZrNBAKxl849VLPB3/ztz0T4xO+/uEhb71etz790++P" +
            "FgvaEBOELeRLiczeEARpzRTFDVWStjRNyyKdqMllNZetqG33HrdPFp41MNQpokIfYjfiKOIUE8Vp9DXBBCnk9ciqKEpeQZJkWfFK" +
            "/UMJz6GjJ0KJ0aQvEovLI2NJ375DR4O3Zm81mmbTa9vmoG3aumlZDaNplZlpruumOQe5dFsUxWVd9wG4Yg3tkLB2QaJ+UHhigJ4l" +
            "MC4gPejQJBPZEXTziKRIvYrq9XsQumI93v6BYSUe75Z8/oDg8frECNIi4X6PYYrMsBQeg+Eez8s/fDNcq2QNTavZuVzW3NrYbKZT" +
            "mbiuNQaNpr7PsMwcJPcNJmnXPJJnXvf7N1mh4ALkAvLE1OMiy+F9wj+qw2WZPaCOF5hgvyCJ4qCieLzxvm5vYmzcOzQ4qkxNHwjs" +
            "33coMDaeVEKRsAgtJGgaY03dErxeGc8iCMK0mWDaXtCKrFh2pZxjyytL+uzMTO32rdnq5tpGc3lpSU9n0pqhNxpNXU/ZtnWVidIl" +
            "ZghzjGlp9KeTxWhYLlB0/0jhaYGh8mAbz4gkmS+atvmKIMpTkLLeWHe3d2rvtHr05LHgiydfiUw/d9CjeoOiVrOEcrnByuU6K5aq" +
            "LJ+vslKxwvRmgzWbBgOLMFX1sHBE4TES8bFIJMjCoYAtAIE7d+42P798sXztyrXSV7M3GxtrKw29oYG77AWw1qfg0IvBoGcxTxU7" +
            "rOWC4l6/bWBoSaCEGasfgKJ4G/N+UpSlrkhXXH5u3yH/y9/7fvS9H70fGx5Nyk1dZJlUiS0v5dnycoatLK+zpeUltrq+wjK5FCsW" +
            "isy2bWYYTSYKELP4SbLJumJ+Njzcx5IT42zP1CSbntrDEoODrLc3wrKpTevjj39d+MMnn+Sv//lqPZPJAhyrJAjCFQD0kWGIf2as" +
            "nG+h4ILiXr8RnKegmBCEa+O0KHregoB8zqvKoT3TU4E33no38uprb0X37j2oFku2cPdOhm1sFNninTW2tpZmqVSWpTMpli+kWaWW" +
            "hwJuAAZoYHQZ2CA4fRchQCRJYJKIKImgIpUNDQ2xwwcPsoP797KjR0bZ0HDU3lhbapz53ZnSb37zYeHWrdlavVqpmrYxD2P5DGr4" +
            "IyZus1WpC4p7fSg4T2rH9IN13gRlvyuKwnS8uzv6yquvR/7hH/+558233otFIgnP3FxOuHxpkV258hW7M7/ClpZWQSkrbG19jWWz" +
            "GabVq8yyoEhsCyJJgM3vzBG/4plAsgwb7GUxHcZPQzPAclW2trrJbs3cZgt3l1i5VBHGxiakA/sP+sYnkrRGETL5tFCvlYKYrH5Q" +
            "MdLUDBQWWdBueCRieBJgerGeeRNC8i1BYMmh4UT03R/9pOtvfv6L+L4DJwK5HJOvXFkRLl9eBCCbLJcrs3Rqi61vLLPNzWVWruRA" +
            "JToGTnYaaVeaQDAPn8fWZLbueRoHjfADQI0mACXZVGbr6xvszp1FlsrkBH8gJO6dnlIm90xC0akSAZ8v5LCsELpFRVS8ntCmYWhl" +
            "FxlcvxGcxwGGKiOj7Ifg43fAxxPj48nY+3/1s6733v/rrv7+pO/OQkG6cPEOuzmzATBqrFrTWT6XZRsAJF/YYvV6wQGlxS4OGg4Y" +
            "JGN4wLV1xx8BPobhUBAolFl4b+Kq6wYAqoA9N9nq2hoTQLoTyTF5cs+YJxAISLlcjtS8R5BE9FmwLK+yDvKroza3+oeC86jAUCXk" +
            "TTmG+FNRkvYmxiaiP/3pz+Jvv/NBNBJNqLfn0uLFz+bY/EIGGsdgDb3JSpB96fQKwNlkGibMspq8X3yw/A5/rdAGpk09hMeOvtMz" +
            "gYQyhCMWnqwOfb+VTrOtVIrBVBKSyXFpbGKMVhZiKpO2C7ms12w2Y7bRLIWCwZSOQMXddh90fRRgqHcgS7YX8Wfo7OGBwcHIj3/8" +
            "Qdd7P/5ZNBweU2/NZoTLn9+BpskxTbfhWsBsVrLo7ALkwgbslBrXOLwT0Do7B9z5zAGibjsY8CL0B11NkPF0egcOw70NCoIkMQxW" +
            "KJZYLl8GOH5hdGRMHB4ZViRFFNaWV8xCIedDq2GT2ZuWYeRQ0pkhpzaq/r7wKMCQ8TaE+A5G9MNwJBJ+8+13Yx988Hdd8XjSd3s2" +
            "D1AW2cpKEZQqsqZpsnI1xza3Flgus4S0MmbXQqSRkJcBXeSjxi0PeHIpg8iAQKHAgaEyFCgRsAAISt8WnYzMgsgql2qwi2pMUXzC" +
            "+PioODo2LINA7Hv3Fsy6VouCxCxFllchH0kYP2gxilfOuobfPOCPRhKVJPYiWPgniqL2Hj1xMvj3v/innvHxQ/652ZL42WcL7B7s" +
            "Ex22Chmt1VqJpcA+2dQK08E+JDRdUAQODGqkQVODrT8XF2ITHra9d5L4PwcNhjHycXhJpyMNKfxH4BRhLOYLJah3n7BnKiklRobk" +
            "jc3N5srSomWbRgw0lrVVH8i4ScsHXmNHC+3bb6IYUoFJ2BE/VhTv/t7+Qd/P/+4fek6ffi28vNQQz5+/y0HhZj3Uaq1OM7bFspk1" +
            "1qgXebOwQlAFDdgZtPPv9qeDWlpdImw4Pk7GVqpTGgIfdo3MjUCCAlYuouJQHKokmWOArfKFAsvm8iwWjQjHj+2XgkG/dPv2La1c" +
            "LimWaSmSKSzDVIAa3+YlbLdFNw8DhrpGK+TTgiC+HghGwqdf/kHkr//2F93NZki+cOEuu3M3DU1DWkIAC+msVILxll5ldRhuWAy3" +
            "CICIzhkl/W8bLxBosxHe7R4cECkfhCuLRiPM7w9AtlhEFSwej/M6jWaTC2TiWJI5pXKZNRo1lkwmhOefn/asrW8aSwvzDa2h+0HD" +
            "BdtSVlr2jTtL25p/GDAkW0jg/kRWlLFkcir49//4L3379h1Tr15bFa5dW4Qpr6ODAqKJztQBDCza/AasE6wMwcIkLGlm3XAfMPwF" +
            "9cuJbcHbYd84ZZ2+0zoqHA6ziYkJ1tPdw3p6evAcgmwpsVqtxuCacGpEQ5bZxASVIW8UdvDgAaEnHldmZ2drmXTKMvWGV5LsRYgc" +
            "sopd37LTVOufpvNBIYoX+wRJmPCHg+pzzx/yv/jSK8HV9aIwcwsquKDBRYDhk21h6ehYHnZFCnYKWbQNDhYNmAZLPz6dHS211TO9" +
            "AgtQJCqg6MDkwNX+Rz2NRoOvqww48qanp9jIyAhPq9aqtCrnrARWYTaihedctsDOffo5m/nyLjt+4qR6/PhL4Vis14eF7jBY7iC6" +
            "Qy4Sd+bcK+/lw4AZgIR7HtQSGhmZUL//g9e6ZCUgzMxswayHBjJEzKuMgdhQ0VWAgrVPNYNZ0/hs4UXLsKWRu8PDlYBCpODe05Xq" +
            "oTL8HjOP2XRiKz/P2/GehkNrKKcerO+9HrCYH+ymQAaRcMZiFNSc2sqxixeus2q5yl55+bVIcnTS61E8AWhHAoa8idsA4RXi70HA" +
            "+CF94HETxrw+v3csOek9dOS4urlZYrO31wGCwXRDwCxR500Yb1VWhanfbFTQGXKFkCZ0Bu82hBd80PRMbwgIN+7I2S7C8+IlgUJB" +
            "VmTm8/s4e3x540tGEWtMzk4w6ACU1BLMThminiLWV59fus5uz66xPXunPROTk2ooEAIriQBFGke1EV75jr8HAKN2M1uclGQJbpUe" +
            "dd+BQ8FgMCrdnttgq6tZGGxY3IGPdFi3Opz4NfByvV4BSLQopJHsaKUjgV65A92Zi08eSU97e7d4mVZmmoyle4tsbhYLyYUFGJVY" +
            "f5UrmBwNfajDr9N0KA35DB2yD4vP1ZVNdvXKLeqaePD5g+G+/l4vzA+4TMw9qLYPEY1uD9t74LwTFMXshWoch2r09Q8MKgf2Px9A" +
            "u8LiQhqUocMEcCiFhK7WqMMsr0K2kAxDdRZ5S6najrZaQIFmvgYFaXxVDSC2XykdQttCOsXWe5LHpHnKxSLb2tpilUqFVatVyJEc" +
            "+lTBZOnMNKAM0A8+NwDXRl8sS0LeOlb5X8AyLrGpfQdUmB0yPM5kzY8i0u6ni0O7024C3rWDDP7ugZnZp3hUT2/fkDQ8lFTSW3W4" +
            "DSBcYUyTveCQhQWQGqAayBWwlCDIIHcf+NzXUsMtRNyq3UfqeWdwq3PT3Gf32kon1iABrDdodQ6QIYcILBPq2Sbrjtfr1k1DI6Ur" +
            "84n88uYMqGuTxbv7xZ6BQQ9UvQcmQBxZCBhy3m8LuwEDwcS6sSoNBUNRT/9AAj6isLCxVsCKueC0TVVQxxCpU02wFGkFLC4hAwIM" +
            "bgAYYrtVjU7zzjvl+b07Dqpzt0D53bjb+x1p7Snn6fRE5gSDD6jA5ueXYW/Z4uho0h/r7vFAVPhFWyRgyB25LezsPdUUN227H1Sv" +
            "dsW6lZHh8YBp2GIqVYQvBEYUyJv3k9gC9E0sxI0rAEOFSVPIAIh3sHNATqFtg3ReOwBzCkCCW+Sbrmj8EQJ6wWUWwIGj/e7CCisX" +
            "NHE4MaF2x/tlqG2y7AkYcqfwLruVdm6f0IsIRjaN6d8riLY/HIpIYCWvpllCLksaR+IdJ0uD/zAV3H4g+ULqtWmyGvgeHklQEoQC" +
            "dZ5q5ayHK42Wgjso9+qkdvx3vsC9W64jB7/dNpTOl60X7Wow/5A1m+sZVik3WSTYLfvVsIhJVuE/HIc224NxrKMGrGOc3rnAUE1B" +
            "uOgPy4Lwhi8U2qt6fL5gICyp3pCIjUEIMPhmIdDI0m3BwutwFolO50nO6LRwaluulKXdu68BQTJ/4K92jq4jP8/Xytu+d254rt2y" +
            "8tf0gup1r9RnkRXy0F51A0uJgOjzh8VYLK7C1BivVSuvIT9AMa6gUIUKEjBUgx/xsCRIH8RiXUdOvnSyPzEyplpCQFKUoNDAekjT" +
            "IHVJjfK2UATXzjE7L3YmUmaE9tjbN052Xlkrj5Oz9d+Z1nm/LdNDHjrL4J40G36lQoU1arT7EBGmp55X4ZZQVlcWApcvXQBHwDg1" +
            "yQAzrqLiGgGj4HeAWeLPQ6HIoVdffXPgJ+//tGegP6Fi6wdaplvGYhXAkCZAG8Qh5DQibOiZR4eG8OR0li5tDCiDk+z8uy+2JXZm" +
            "eEb3rU7gwtU/OlGD9as3DBYNxaU33/hR3OezyQ+t+VW/8NGZ/wNwWRCCAlOoeY2ACcF8PmWZ9uTw4HDkhROnw3smDvh8/ojsAwvp" +
            "hlcoFOGrhfEGiQJWkjg70cBJfaISLANali4nIfTERYyzFFpoY7EDDDd/GwpXF1C+HXnbeb7pptWYgBlEHUQp5LvBBjAz4UkUYXt5" +
            "Parg9w0osoJ7xSucOH46NDNzs3arkEliv/wlFJwnYCpW0zqH6/jy8j3/+XPn/YMDY57+/jG1XDWY4o96yCiRoW1InvBB8yahk6ht" +
            "GnV7HLjhg6V0N1Aa7l1w3GR+pRedwX12r53vnvyetvBI7ilYR9kYR6VRs6vlvK56sJZKrWgXL14sraysYHMOW7yWTVhUCBhyDt9C" +
            "/LdKrW6dO/8pnD22lRhJqqatyqe+/1aPrMSw4ocXglMCcrYCPZIjimaEC1y6tPI4LmvK6LDd/YDthtQzBIT6xmUL9QGUjn54Aj5m" +
            "KiJLFXLmHz/+DRZ3FXNj/Z526dK5jXq9ek2Wvf9uGHXCQidgqDc1xBuW0ZRzuS3z03MfH1PVS9G9z50IHTx8yorGY9xJRBnJdnHX" +
            "MhwYGHIi9DN53ci36wDjDtop4egxFN4W6B3lc/O2XlLy04SO6twWsLfC+6YG4eCSJZarluy5+Rlt9vqlst6oYpuqcBWujF9Bkn6J" +
            "pgkLrpWoG1QH1JRx3TCkULGYipTLxX39g2P+UrlkRbtEvqQnV4BriLm2DK1oyb3oIENV7RIeOFh64XafpMEzCJgtUgwccNGpm1bx" +
            "NKFheP9wrI0VyzmrWMpYmcyKZhj6PeT9FKBcRyGuqqm0K+3onmqBLm/gKIV5F+tnrVItWNlsWsdGu431AReybiPUFAWY1UwC7woi" +
            "rUuQRmTUDnTv5nTunWZ25oGZdR8q9yW0a/2mG14S/RJxaoKBdWCfAyyL9fb1cqscm4AWtnExx3S+T1/GeO+gzrZxR/V3AkPP1OO8" +
            "JVhbWDlrxWKuubGxAqVt2bFYmG+wu+Yd19tQ2+SQlj0qE+F27AydQ3eq7Xzr3Lv+XpywAqt6Sca3MrnX+8s8UgqcNLKqMC/cniRX" +
            "bFAO/NZseCjBfIrXzm2ltHKpaEAINZho4TyNTqciSJW0u70TGGqXyCmN1SpW9QWcYrpXN62yFevyswgaotMHRAPk0iTiEAEMraYV" +
            "jx9U44JD9bfboDofGAgMApdOM2Cb1WHJZ8BUNDCZTktAC1G9wUCEjQyNMFWWrfTGSq1SKeDMia2B4mm3oHPTn/d1N2Dg3mcZuAcz" +
            "pqHpxfK6kS+sGMGQhyVGBmDwYYGIUgQO/YiFVDWIFXWMKV4szPmsu6DQFWyC/+000JlCCzwQO7kOkItHvOYGJDck0crjXjFpRh2O" +
            "q2yeYc8E4xfYRHIv6433sVqpaOVS6w2tWtJNwyyYuokzfIwOGW0LuwFjeyVvGo6qZZxK0LY2l5tzX92oq15mj472Q6YQ+9BMoPcA" +
            "gUwn8vkEMCMwCkFBtLngwODC41DP10/UA8KPyJtqcNyjdXBny1AEPLwMAAG5P16kylGEjE/sBjAL/hvsPrJDOFcTDgfZytJdPZ/Z" +
            "MMwmOZHsVeROIVLD28JuwJAzKI0ZvAMVVk6n043bszfLlt2wJ5L9cPSEMSCygJ1B0AyTM0iR4YfxReCUpr1/YikHHKc1GmhnABWQ" +
            "piD1zi1UDIJb1i6bt8DoLPKo9+1mHdMBnjrW3d3NpqaT6Jtlz96+UUpnthqQO1VoVBK6RDEUtnVyV2CQCTynLGE+N5o437a1tqLN" +
            "z8/qwbCfjY4PQtCSa5O8Zhgcbx/sJajM68VmGFhK4m4O6mFnW3Tf+UwyyuBsRLKKC16iDsrjXvH0ZMGZLtq5DPpD7MTxE9iLSsBf" +
            "fcdYWJiplcppHf1PC4p0F/Vnd2vjQcDYzCevgUu+aDYa1fW15cb1G5dzotRk4+MDrLsnBhDIdiF9RQDQtqkKIRxmoUCc+XxhHN4k" +
            "Z1V7+lpt08CJKlzKoGQnzSZHOqU/A1CoDgIajl2spOMMhyRZKOhlN258Vlxfn8dJz0rdauozOCtLrOTyL3WmHcj42D2Al2xL9KDf" +
            "k9isj8FiEYZHJn3DIxNyA46rdKaI3QF45E0MHwtLAS4JMsHppJRlNOCoqoM9aCuFQHBDiyI4GDvvkacNCr1zw05w3fSHX0mGhcMR" +
            "9sKJk+z06VNwhK/qZ87+V3ppaaaq63UAYn6EGmYRaUl0X3gwMHxEHvh3hAiB02josqR4xPGxPUHVFxTI/1uEfwPwoVJHiPLZJ97C" +
            "JMB4gssTws9ZabYa7hzwfX3BLBMRcr3UekkE/TjAfF2/F+p/MjnJXnv1NZzy7LJ//4f/zV25crZYKacr2Po/h2bOoXISvJ0z12oX" +
            "ZNC+u/8GrUCHSgq0pTXcNLWeCtYY3V093uTohMfvDQglHPWizXOIeD4gmnH6SWAjWYbViXtySXAvH57cQUMP8XfOoL8eOK2ChTbV" +
            "UIfo3dfvKcUJnWktMLigckD1YldyMrmHvf7a6xC6k/b83ZvV3330n+n19bk6jszewaz9BvXcRiR3467hYcBQAUhZQ7dlwYNjYpN1" +
            "reLFvo09nsBJ74EEtCB8NeUStmZps81lVbCW5IEAVrnhhk7AM4ZqwGKkiZwJcidp+8C/tnyRjcinDQqVcyNutwUnnWwrMuhoi3ag" +
            "vw/s8zJ76aWTdqWWa3z8ya9yN7+8WG40KgUIv98xW7mISaeTVdTpXcM3AUOtNjH9GkbXBXASVVCIR/bJg/0JDzauJNpNKuK0Ae1K" +
            "8gNCkDfkFKRIFq0Ia5jwoJMI7ZOapKLb43ZvcBWoLD23WIhu24C4wNx/5SWggeiYSG9PL9dCp19+iY7cGxcvni2du/DbXKm4VcP0" +
            "XAE5/5ZZ9SVUTALwgeGbgKGCMDJMWF92HZJkqKHrERxxt2HMKX2Dw55od48IrS1UsdvXxHFT+E0RAAbJHcw62RG0oqXFJ47UoxoC" +
            "hQaHwAcOEDh1UH4ChLrkpiEf5aH8/Noq02I3Yk3awKdyqtfLerv72NHDR9jL3zvNYvGA+cWfz5XPnPnv7PrqfBkybxELyV8yQ7uB" +
            "Wtzj9LjdPTwKMFSSdGkZdgHOCEnDxUJJrVTKthoISX1Dw0p3Xw9Oy8tCHR8k1WpEXFjkYyw0fBFrFdqIw2c4iBg8ZtbmAGDwjt1P" +
            "9SMQGM74qRxG7DzQPU+gGxcdAhA2N+qRwLZ+n58lhhPsxInjxD44TBQ2ZmavVM6c+Y/M/NyNgmk2twDM/zG7+ScUfCgLUSsUHhUY" +
            "6loDMiJDezFgjL5sdkPOl0q21x+QhhNDSmJ0WPTh3Fu1Vucb7HSGhVvHND6AQatviU4kKFgsyrSFC48psR2PzkD5uAkFTiFkBaEw" +
            "gYdNPn7l4IECud2E1TMWr+FwlI2Pj7NTp15EPGEHw6o5M3OlfPbsL7M3bl4swCuNdZ91Dsbk/2IMdFDogXIF79rhUYGhAgRODdu1" +
            "aUsw/Giop1DMyoV81rRgxHR1x+ThxLAUj3fhtDGOtDZp87/Bneg0PjL48N0BZpiOcQSxhAjxSM8MIBHF0LrLYStqjsAgwLC8EODv" +
            "AWWIIoCFVY1TmdyIHOgdZgf2H2Df+94pduTIfii/WvPKtXOls2d/lZmd/byATwczOEV0EfbYL4HHIip7JFCo9ccBhvJDgWtlb0jZ" +
            "MnQDlGN0FwspJbW52qxWy2Y0GpUnx8eUxNCAEI4EsOaq4VARzvhCnROqAgQyWciSAHDkIORCmPkQPSr8JliZS/DrgKSAB4Q3QBCQ" +
            "T5L8WNH7mRcr+EAoik90ulhXVw8bH0uy13/4OkA5jfthe2trqfGHP/02//s//jq7eO9myTRwiskyz0OoEShfoflHBoXGiWl5oiDi" +
            "fMAgbMa3MYI38K3imD/Q451MHg2cOvVO7OTJV7FvNyCm8gU2d3cVh40W2OLiOquWSHNhwDYGD/YgwSlBQwmIpqnhSEkV525AZThS" +
            "Qe9laCky62WFhLjJVJ/MxsaH2MED02w8McyGoZZr1Yx98bNPihcvn83fvXujUqps1g2rtsEE4/de0ftrLIiXMEKSkY8VnhQYaoSo" +
            "rRf/L2KK34S8OIC1UqC3d1Q9sO/F4IkXvh+bev5YwBA9YqXaxFcjOBS9ge+V7m3hmoOQhtsHg5dII0GmmNj/JlvIWXWToQdQoOpx" +
            "oAuWa5QlRvvgD+rBpzgxuDhUgGZat7+8pn1++Y/5mzcvl7fS9+q6UazZdvMrVHwW/HYewm4NfXxsUGhwTwMMlSdwsI5iz4FyXhYE" +
            "7wvwzfT7/RHfwMC4mpiY9u89eDg2uWe/1+eNQmB4xEbdErS6icM+Df6ZjQaHEh0jwUd8AIMWfhK8gTJ3vuMQOq5epvoBkA/uT5VZ" +
            "tXrWmrt9U5+9ebW4ujhb2Vhfqper+TrWZmmAgu1V/VP0Zwax8xwvHh8vPC0w1BpJSDpTMwCcDuLxFGZ7P5YEUa8/hNNLo2pPX8Iz" +
            "MDjqGx3fGxwZnlCi4W7IYo9gNgUoZQlKC8IVPxmmq7OziQUYjBT4s23Dalj4WMNOba0a95a/qq0szpc3N1eMVGoZ+/HZOtZj5NWe" +
            "g+PsAizsLwAMUQm5Zx9LpiD/tvAsgKEKqR6oD4ZzbQq+j7QOwZ47DuU0Jsu+MKgIZ4mi3q54vxKLdUvBUEwOheL4qrZPjUZ7lUio" +
            "Wx4cHFF68HXtyuo9Y33jnp4tbDUL+bSWy8NxXS6Y5ULWxJ6XUSimNTi16qbdLAuWtoxjq1dxxANGW5O0Djm13Q8ocPvkgQbzLAIp" +
            "HeoQjKdmGdYvzdpNxD1GszZtNOsTDa3UVcit+QVRUUEtHmgZJRyMy9HIoPLc3mO+0cFE3KdIole2jbnZq/mZW5dr+KRHr9ULTZza" +
            "0uEUa8Ckr8JMyMOaXIaxOQvb6CtLUZYhsMhoI/eBuwjD7dOFZwWM2wsCiDpIy3ni8bvo63Vch7BOSsCeGIQF2m+Y9VhTrwYrhXyk" +
            "UqyGDu076omEfILPJwuxaFDAd1hWPrdeLeTX88gPD5uNKG6BadchiFbQ6TVdkdc/ePvd/L9/+OFTsQz6tmt41sB0NkKzR6RNcR4x" +
            "oigWFqKsC16/iGgbAzgOd8i0qoczudXwGjxrsqKLdMVGe8OytTzkxueGbV+BtAAFWvhAgddVwOeyOlyINAnfWvg2gensNLEZUVAG" +
            "p0YgjwysylkUwvqepuXZtWufwM6vsRPHjoYvXDpf/PL6lc1yJX8N+T8EKERx9D3jtwoE6t8W/lLAdDZKAyTbAuyhXcVJ0ma5vCVf" +
            "OP/h4a/mP6+m05ulRl37M9jmf+BdpZXwXxwU6ux3AQy1S4EAquDYxRfQ01ZT04T1dW0PVO9tfNjxr1DbJLzJPfAXpRS0x8N3CQx1" +
            "gAZdI6ELvT8AAAAaSURBVMrAARwB19ex1/NRCxR+HIP38jv4+3/axumG+JJXTwAAAABJRU5ErkJggg==" },
        new[] { "moon_full", "Blue_Moon_3",
            "iVBORw0KGgoAAAANSUhEUgAAAEYAAABGCAYAAABxLuKEAAAACXBIWXMAADXUAAA11AFeZeUIAAAgAElEQVR4Ac2bB7Mdx5mev5k5" +
            "OYebc0IGCIAAc5JIUSIpiQqU7a1db62r7B/if2O7tmpLsuSVRBKiBJJiQhByuAg3x5Nzmhk/31yAppYECZDgyg30nXPOzPR0v/1+" +
            "sXtEHqgkH+jqh3Hx/v3/nWa0Rqh3Svjuh2/vaH57TT9QywZXB6kDd476/W9a/n8ARkGI+ny+Y9R/pD6q36l/U3B8f9Np2Rl8XHxy" +
            "zDXcn4srs4ZjjNMnZc9ZaoXqUv/dy98SGIvRpsXnO2pZ7uvpRObo1OR06tbCQqxSrrriJsxs9umLXFOi9qgO9d+taOceoIS4tv0A" +
            "1//VpQG+ZajKiBnqHupxy7Je7usbPPzaD18ffu2HP80EAqHg1lYx2mxZSbvtRCvFxYSYf47YdpVJ7NrcY4ufvwrVt1i+LcaoftCq" +
            "Q8hSB2DGgPR6Y3we8b6bgORIKhKOZJ544vn+N37xD32TU7ORwdHpYKPt2O/96SOzUshNGK6z5Upl0xR7Dcqscu86dZOap+osqag9" +
            "dHF72MAoGMpCNah91Akxzb1o+L2ObY9bli/u81kh0zIDhmX6TNPyDQ6OBo4cPZ4YG5uNxGJp3+TkTPjw4Ufj1y5dbffaq2G71xlx" +
            "HKfT6xlt1zaqhuGuWY7/ale6V2h/ibpFbVCVQw8NoIcJzF1A+ungHPWomHLUZ5kDPr8/EvAHAtlMNjA4PBzoy/aZ4WjEsPwhK5Ec" +
            "CKSSwwHHtsSm9rqmxGNp//PPP5+oVnK9ZqPhFgo5Z319pbud22h3O+0R23H2w8c8MJznOaep81RlkQKk4vaNAXoYJvGzIrMLMB43" +
            "DONxy7RG/P5AMNuXDU1NTQdHRsZ9u+b2RvbvOxidnJwNJBIZ07X8RrttSq9jGUFfwIRd4lIMyBEI9FzDdNxKtSgrywvdq1cv1K9c" +
            "u1BbX1vpLtxe7GxubrR63W671+1tccspwPiIeo26Tb0rYnz8euWbAqP3q9hMoESfoIMvMKo9QUp/f39w1579oWNHH409/cyzqb27" +
            "D/ktM2bWq8hDpSXVakvKlQ5HV1pNWxzbpYpiI6GwI4mkKZFEQOKpoKTSQUkkArCg49y+da178o/vVE99/En55u3b7bXVlXa71erY" +
            "rnsLZE/6fMYHnU7nNn2qUb82cx4QGA0JytRPS4JPBxnOK/ThSdNnZbLZrO/AwUcizz33QuqVH7yeHh/b5QMMWVosyY2bNbl1qyCL" +
            "ixuytrohpSJtgYZpuhIJhsRBuzZbdWnbDTFMA1DiMjLaL9OzgzI9k5Xp6YxMjqcknQpJPrdpnzjxZuntt/5QPH/+fLNQyHccp1tx" +
            "XecUOul3qBz1g4qf9vQBP3wTYFS5PmOa/h+4ruzzB/3xPfv2RF997UfJH7z8Wmp25lAon+sZF85tyJWLm3L5CmBst6WB6AQCAUnF" +
            "I5JNhiSdQKfEXenrC0nPtqVQakqx0pNiuS3lUh1G1cTutjBqLekfsGT//mHZt3dUDh6c4XvCXV5ear/zzjuVN9/8TfHypTONerNa" +
            "M8S4bljG23an8yf6qFbsgcvXBWYITfs91zRfQoPOJjPZxJNPPRV//SdvZI4deypmOhnr/NmCce70mly4uCA4bBJOxGR0elSGdMbT" +
            "IelLx2WoLwEwfonFMGEDBrx3JZ93pVxzpVjqwIqy5LYLkt+qwLBtWV9ZlVajJqGgT+Z2Dcvho5PyxFN73FDYdS5fOlv/P7/9l+LJ" +
            "P52obKyvV+xebxFLqMD8nqrW64HE6utYJeZNXkYdfN8yzemxqcnUiy+/mnrl1Z8kJycOhFeWO9ZH71+S82e2mfGeJFL98uyjMzI+" +
            "m5TxuQHpH4lKJAprLENCKBQ/R9NyJZVCuRiG+IiS0j1XhttB6XSiWKlBqVe7srlWkZWFTWpBzp1dk09OrcjyGmBtFYzHHttl7dt/" +
            "JJbOJHwDfdnA7377G2t+/jpImzo+C9H6NccV6n0XNbH3W2BXKG1Z5ncZwKtMwMzU3J70j372H7Kv/PCNdCoxG75wvmq9/eZtuXB+" +
            "TUy/KY89PSXPfGdWHnt2THYf7JPBsagk0n6JxC0JRVCuqO0oNUC1MEqGYoNLaAUAKGhIIASAsCMY8qF8wzI8mpHR8QHJDmQkGg/K" +
            "+mZRbi+uy9LSFtbbMibGxnyzM5P+WDxi5YsFyeW2Ay6OpJo3zJ06hy3qfTHnfoFRkYuh8Y+haH+KYtw9OjGR+vHP38j+4JWfpMKR" +
            "idDp0xvmOyfmZX2tJRPTA/LcizPyzHcnZHYfojMQklDMJyaDNWAHxPCsT8AHAJYpForWhDkuvzsoLJu+a2Ck1cZa9WzGxTk/IIUB" +
            "ZGAYpTzRJ7F4QuoNB2C2ZWMlj2fpMybHx63pmQl/JBywNrc2nGK+EHR6Tho8NCBVZ/C+TPn9AKOghPx+/26694ZhWkeGxkaSP/rp" +
            "zzOv/vhnqUhsInT2zLbx3rs30QsN2X9oTF56ZY8ceXxYsoNh2AATAEAHplPFuMW9M2oiaUQFADj6Ib2eb7R70qR2EaduF1A4KjiO" +
            "3kcbaq18MCiO8h4a7pNMNiXtti1ri3nZXC2LycPGx4etyclRn+UzTMy5XS6XwrgSakE3qBpK8NQvL/cDjMY7o9RXcdy+G4snEy+9" +
            "8sP0z37x95lobCJ85uyWcebUKgOx5NDRcfnOyzOy/3C/JDMwxM9IEA84ssMAAFEQ3DtVQWm3gZvvAeJTPkm11pF6sycdzhEGiE11" +
            "kAdPzmhnR94AG9oFACjTF8fPiYuNtVtfLsrGeg72mcbk9Kg1OTXq63Y7srCw2Gs0Gqk7U6K6Rn0O9ZDvWb4KGHokNChPMGGvY5IH" +
            "Hj32eOwf/vG/9g2PHox88tG2+e57txh8AH2yS555YUamd6c95RoiE6ki44HCzeqjOEz7XcYoA5AQ6cAIV1mAmHX5Xq3b0u4CiEPY" +
            "SIjgcHRci/u0K3jGgMOtHns8nBDFTCYufdkEk9NFrNZldW1T/H6fsWvXpDUyOujbWN/qLi8vY6hsRMqX48lrNNHUZqhfWL4KGE0Y" +
            "zVJ/bPn9BwYGh8N/9/f/1P/kU99LXr3SMt9+64bU6q4cfWxann5hXEbGo2L6XHwOBYWZVjCYFxsEsAxehdKeWHi6hM89eOJoL1DW" +
            "Pa6vNfU8gACKqyc8UADjXkNQUgJsOhuBpRF0Tkdu3lyT1dVNvOewceDAbisej5nXr11v4VDCfsdvWbJMfwDo3iL1ZcDwSC9CfsYw" +
            "rO/FE6nEc8+9mPzFf/zPfbVq0vfW72/IylpZDh0Zk+e+NyUjk9hZrzUGBh1UBHqAsqMnbBhwBxBlDf/AgN8cKhcpY7BKyqJmg2uJ" +
            "kxVULA1XaTfulDvg7LSwM9138dL24skIuieG39SRxdurUirkZWJyyDh8aHdge3urd/vWrXan1YryoJLj+pcR1iq33W3i7lO845cB" +
            "o7plN71+neTR9K5de2P/9F/+2+CuuWOhP51YNT75eFUmZvrkO9+flcld6DWLQboqtgxQgVFQ1KIoIPRaB73TAxWJO+IADRQwtUih" +
            "IF3he7NF3KSj5GJslXetQqP37ihwYOGHnbbuwqZQ2Z5ijkaiEg7FpJCvolsWJBQy5MiRXUZ/f8Z/9eqVxvbmFjmMdtB17Vv0SpXx" +
            "F6a89Mn3KugWaz85lJloLBl85NDx8JOPvRi9NV81zp5exFtNyrHjczI+SVKOVrpOh4o1gQEdBktU5+kPZY3NSOg2LPlMZWQ9z9qo" +
            "5eEiAxFkKhQyB7O1I3IMV8UNoBRoz3Qry6DUp1W/a+UefbbAvDFiq0eOH5RApE8+/OSqXJ5flqOPHgsdP/ZoPJFMhnkWCbPeIQau" +
            "Yc0Xli8DZph5eYTUQXxmejr04ovfzfjMmHHuVE62t6py8JGM7N6XlFCU6TN2Bqaz2MPC9Gz0hYLBD15VxujgtOpAGcSOaO0AwOx9" +
            "6tuokBEIAo4CBBM8xu18VgBUV+m9qrds0CL1ALA9nosIqsbydSWUsGSOeGr/wd2SK7bkzx9ewtq15Nlnv5OamZ0JMibk3nyE7mo2" +
            "8TOy+v8wuhcwEYg9bhnuVCgcCs7N7Q4ePPBoaHmhKpfPb0lff5oH96HsAnccM51nlCXVxno4HkM4qlhRlS0YH0+slCXqsPV0kIqk" +
            "FsWWqjYHJD4DjAJ5h2WcAlfvHr1N6873HYYpyxQY20UycCKTfTHZfWBGBgZH5fSZ2wSxa7J37/7A7t17Qol4MohxUFCmqZoy+Fy5" +
            "FzB9PHjOtKx0f7YvRHIpFoskrfMXN2RjuyqTxDwTM0kJRy3P+jBN9NRPZ30eKAoMk01VwHRCNAGlTFIRszGrAAM4LuCodtD/O4ZY" +
            "MWK4DFIb8NiDiCkAyjwu94BRQD2zvXPrDkA8ZoedO8CGwn488CEZn5qUja22nDlzg5ss8+jhRxNDwyNB1q/U4UOHyiD1c+WLgNGR" +
            "DNCHaZ/PHx4ZGfMfOnA0WqvZxqVrxEC49iMoXXXNScB5rr36GGpeHXXGoIYOQPWwgqGaUoFSx27nqH3QR+h3rkUMXMRB+abQmugp" +
            "p9fh3i6g8/1OD++Klip2T7mrOClYHpSwEtNuM0Hq9+g9fr8lERTxyNgUPlJWzl24LflCXfbsPxgaHh71Awy5Z2uSo65+fg6Hz/3A" +
            "RT7EqJ8Tg+RNAv39Q9bQ8LR/Y71NwLYpfWMxTHMKUOgAHce/YvB00GagXuWrdp7f9HedfGIVjyE7/gxzDS4RhDUe9av7QvinXDMk" +
            "zIkADw8RRMb0fMzEJ1JQVexoSAtg7ugX1TfKIAX4DjA9eAcwPtrxI05MLMCMSv/gMEmyVVlZLZHkGrCGhsb80Wg0CDBZ0zQVGMLY" +
            "vy6fAwZThGKSPmQwHovGA0PDY8RJcWNpuS2lSkOGRhOebvExInXktCoCXjwDS3bAUKQQBZV7REerio0OihwJfkrPE51k1CcDmbAk" +
            "IgEJYrJ9+DPJaFCGMlHpJ6UZBBQbNnWpnoJWiw6o6vt4bQImnOKcMlYnAB7yGB9tBWFzKGzh+MXQMymp11ty++YG15nmxMRUNJ3u" +
            "J+NhagylwMR1FJ8t/xYYAz85y3OGDNMMpTL9/tGxmWi7Y5ir60Tspt+LTfyYREsHQsc1Lam0uAuAfvZ0h84yZlhBUDBcHQwuO8sh" +
            "QqZfWrUmSfAuzKBNMnlhBqK5mUw8LP2JkPhhUaPalGa9Ib1207sXSOg7fo4+j/bB2WONjZjyCO+7CVuU8iQJveqHfal0DNEKyuLC" +
            "Gs5fyxwbnQyl01k/TYTot+oYXQhU+f60ePN955ueSBIL7uXDbsMwI7F4ypftHwvWGq6xnWvgLIUlxWwSpHnioLLsMngduCf7Op10" +
            "TH0Q+syTdEZVdJhXplKrOrOqT0x0SKfBOZRkIuLzREpnyUKWNKLutrriAGAA4E3N1dBTCOVpA50UtXZ63c4/ZRF6hX4pW7xUBs/R" +
            "/iEqkkxhKHD6tjAclYqND9bnC4ejBowOcdsUszwHsho/aXCpXUe0d4o+kgSj7whxx8uRaHR3wB+JRGJZyx+Mm62OIxX8gCCUT6YA" +
            "hocRb3gP9oaOiWQS6ewdKwU4qn98XKRerc5eEOctGHAQFzXqAAB4Aa6LMGgmdec3fvc4we9JlHuQ/Itn5vnehRVNlHsHcel0iMpb" +
            "jjQIH9Q31KGoEnYVRK4lmXYHFHrE8/v6NLGVlHqtK60W/fJHzEgkYaYz2RArMDO1Rv0l8s2ar9E1Km91QYFRUCJo5yOG4f95Ot13" +
            "9LEnnxoaHZsmERD1+QMRgLEJ7hoShvYEZlzOQHQ2uFMDOGWEWg1iKioigf7xqxerAHI+5NEaqwNQO96OzogCw5HzXju0qYzRosCp" +
            "WBHuwSz9vnONQTs+JR2pJpZrvIlo1AGNFIWyFGH17vcjSz6CWYswRfuWSqUkGo1JNbfu5XrSLPbNzu0PT86OBdZWF6MffvC+kS/m" +
            "DIOYBmfxDI00FBhyUP6DHP9TKpU+/P0fvDb849ff6M/2j4bK1bb4A2mrVCR51GxiJQJ8h7xuByDoPkDowBiDxwAm1XPcWuRTevXe" +
            "DlA6KAUNILzAADtuoSUDOGNRkBkdSEmWtKVJc1y2w2NEc2u7Ihu5prQ6AAAiONPSY6DgwnVqmjUC91MZAkqRNW6OavYZENZIdR+u" +
            "JNf2JIwSVmPRbLTRb47EE33WS997NRNCkLa2l9v+gN84ceIto1otYxz9qu3PKDBxFNDTpumbGxsbTz722OOJmdm5cCiS9iVSLkkj" +
            "Mba2WOuBwwkj6M2EGB0A8LwOCTA78YBPOlxYRkk2UNBAQofUdO4oR80reM6e/oZs+OGL3hNVB5FBdDDnwLfj+6hQQEcL+auTZCrV" +
            "fYASgH20wexrTMVfCkjp5KDXuFP8PCzsdwEbVvGzKuMumyMc6RC5kzQjbOnZ6CwmFs/XiEZDAZ/fBqSk+eRTm4lr1y43r1wuzdLj" +
            "p2h8XoGpQcv3HMeeXli4FXn//ZORgaGxQP/AeKjGrPuDqQAPZ5mGDkLZLjQOheicZ36V0jgBUF5rVRWx+hWa0VZ+qFNHVd9Ci6P5" +
            "FYYR4HQkbkosaUkbUKqkRLOpsJCQk+1CTcwQaSBfSKKcrzDD7S6jxYFUTeJpIcTVKx5CCpQtAVgcjVkSCwc8FmMM6YGFOASkQ8Te" +
            "67U9sVL/qtnsuJVKqRMIOpIvrbQ+/viTysrKatG1nWt0+j3arikwHfyEyxz/V7VadE6+ewK3veMMD8+Ger2g75nnf9hvuIO6SQGz" +
            "SaM1x5vpHU+Xu5Aj3Ej0SFD8bR6Ok2fADA0TVD/oWHZCA0SJ7zhVZP5dMv+mVOqObLCoFrSwFJhstTKruZpUWTuKZTJICDqGHjpt" +
            "QNa2PDz0j9o7/atMU34SOJJeiMf9KPidSdCzJkxjgVxqrH+rKlCnVCerVCrbJ/7wu0K7Xeqtrc23Pj71zkatXDrjGM4/06xi0VFg" +
            "9JEN6nkUjy+3vWH/6Y9vHwsEP0zt2fN4/MiR55xwaBhzF0Jx1aTOenMSEnU6SDDJapcWVPPrIlgYJe1jsA62U823oUxhRKpb9DHq" +
            "5nvkJnW5mefXFkEfie9oqCP9XB/EWy1xf7lqShVq+mBOtwtTaUMjchdxUH4YDFb5ox6zAuOzuug/GIYnrVbQGxGj0gnqkijf3igD" +
            "TIvYLgRYptRqVffG/OXmmTPvVdudUrlWzZ1m7L9SDKiKhQ7LKwqOmqlzPacXLxbzScus7R8ZzEcrlaoTw0NNpUj+LG5JkQRQ/0Aa" +
            "54z50mnkv5rIUAhdQyBZYUAdEtqCaTX5zm4ExKuDLoE6DMyGFXWAqXnaFF2CvnG4p87vDoq81rWkhdg0SZkKplXVrZpqTVfYujyk" +
            "TFCJojBGdE8PUHySZEUzAFvUwmlRL7iNT6rtbK2XMO0s64wkPdbU6iWnXCk4+fx6y3GatzFHJ7nlHNUz1Xr/Xd7pZwWnzJReQync" +
            "pOVWvV628/ntLubXzeLY1WsVlksLgMKVd/SF3khfhaUKieKopehgBFHBTYMtmupn3dnqoPBYuA/vsEdXBphAgTCM3ZAG4kcOXOoA" +
            "0ACUFpamCZkbDZOdEOg1FH/X7pAAIwmm7PEqXYCZYTJ/2UwQtvg8F0LNtjK5oczDmuqGgnyu6gGTziQB0yC7l7Mbddb/4ROwL6Oo" +
            "bzKKT507HdJdxuhnLQpOkUnaRN5apXK+u7Gx2jAtO5rt8xs9u8laconOGtKmdhEnh8F69AUc9V3SJInECcg2XlgbtnRdKIw3m2GH" +
            "Qq0NE5ptOs69MEp1qHojinFLdRPgNGFSm+qqslVdpV1SpqGHVCD1u8216g+p8sxkdYsIdk6XavQcItlCF5bKXSkWelKrOFLM1XHs" +
            "OjI0NEgfLXd1baVdKm2R2+JKt7dNh3VXhI790/JvgdETSqdthlyv1crd9fXbTcepOumsZUaYlQ3ktZBroVOIhsM9jgHPTzDQtAiF" +
            "xGFOkH0tRqMnOVz6Dh2yW/gQ6Pk2Pkm3owEfg2DQDj6Nph0UIWWGKmtvgU1NB9Oo60384bzGX6S71BKaXWjeRedZeLRBlk6wQjqK" +
            "O6ZcgamhtwqVppQ8trRheRHPOwQww6pjnLW1xXqpUoDONrz1VgvU6/2r8kXAgLfkeFCuZ7fGy5XN3lZ+0Y7FZ33DI1lvQWuJxfV4" +
            "YowOObjtiI0PiwRb1CD4cfrCaqmImk1MsW7hqMKSjWVbmm4Q8UHvAAyEZ9AAg69hIU61El1kLcpVJjE49rp4oKnTxxkxEctAgA2b" +
            "OHmahBrsi8roMFE5TqIqd89CISaqpyrEWYVqB6un+3KWpbC5LVNjU5JJ9yNiJTuXW2WxoEpo7Jbo6iZzU/8rVPjyWR1z95x2BXqZ" +
            "SzbI5HLr3fmblxrRuOnu3jtG+M6WjPVNZLeD3LJlo2x7R/VVvIoSxbX2xGeMNeYptn30Z0JerKSzrvnZDmC12SCkUbatuRr23VXL" +
            "jtTKDLGLw6e+S5tcLmBouoGZxZG0pS9hyMRgUHaxfjU+GMN3ImjkLMaMSYBd5GPIBKCfEFn0VKnWlvX1VdyMshzYO4uCjsji0s1u" +
            "PrdK07jBrruCAtf17B0p5cPd8kWM0XPb0PsG8c/Thdxmcn7+cvX5F15LzswOGulsFHHakK2tUWKnLGE8qYO4j8QTyg+R8HIi0F85" +
            "EWbdejzKWg+OWmS7LkYe9tZw0xEztmF63qlqCzgjDX63GZQnaoAM11CmiCc0DAdZbUwGZHKYfTUwMYjCtdFTnlZQUBBLlSRwZ/8M" +
            "ih1d1sK6rW1ss3vrBn3rydzcEENqu9evXqjk2OTIykQdqbqBKty8C8Znj/cCpgJ3F2HAerPVHFhZmm9dvfqXzt59z4X275+SU59c" +
            "kJvzt70ZsKwwWh5fJArd2d7BiOgkJhWFyd5CLxjMJtVqhEgYsSGI3VJ5vNsCtY5nrYTQYM8fIJVJz9LoLVXmbHVFPElqc2+WyfB2" +
            "XrE3T8VMLY9Fz7uAo2CoA8nPKFib7Ws9qRTYmYUlYrcV1q8gjx6dIZOXkrW1W735GxdUv7Rdw9m6Y410kf9z5V7AYMnYbGzKX3q9" +
            "ztzm2lL43IWPCgcPPzGye8+43Lh+k3oD/yHOYCZolPCeloxR2IFPQUzAZFrSQQnaLEjrAINc0M+emCzMmiFwbLUSBHUYS0yrOnBq" +
            "yLUaBIzqoQbQHargda1JEdtJTO0kqFR5u2q5cPTAw/OKG2iJ5eWmLK438aZbcv3ydbk9f5EwwZSZveNeeHH2xAfl1Y1bLHu1m5jt" +
            "S+jyFb2d+rnCFN+zMJ1EcoYzR+YtTTrRGB6bDM9O7/XVql1j4fY6tO3iu8Rx74N0jrgK2icSQc/x8oI7ADKpBvLvMLtKfw0uvVQE" +
            "g49gWXR3VVjzu7AtTqyj8Y7+pi6++kYae2kOBsvvbZjv0FYXYLoqbihaTkud3MzaRouVx7psbrRlGeNw/fI5gN9k/WtGnnrmmBSK" +
            "q5233vzV1tKty/Vut7HKdPyOzlxh9OqVfa58GTAIBUkNw006bm+u022TGPOZM7N7Y/FoxshvlmVtZQudQJzDerGPILKLstRYKEQC" +
            "xodaV53jAXNHMfcABYJ4M9xDHHQppUPgqfrGW8pl/ttMYxPl22zjpGlsRpykCrWjYFB7tKXt9Nh+xYFrXVlYLsutm2VA6WD9inLj" +
            "0mX2ylyXURj87PPHpX8o4/7x7V8XTn1wolSrbNcdu/suluI90FDFq6T7XPkyYLiBHmusz5ImjOmv1+tuf99AcHpqNhD0h42tjS3Z" +
            "3s5hWm3MZsCTd7UoIT6HCZXVgUMtev/UoOrUMA48WNx1lEIbUFqYa42wOwDVojY5RzrHc/jU0dsJB5BO7lP2eCudsJBbAEVgSlNu" +
            "3irK9npXcqsVuX31Kvv1bshAn0+eefqg7Nkz5i7culL7/W/+Z25t7Waj12veBJTf0pWrVPyYLy5fBozeweOdDru8Awx+rtmoBUk3" +
            "uBMTk+z0HmMLSsAo5POytQlz0CdBfwQLQeAHi1SRBslnagLKAdseFsYDhjPYJo8hWHZmn0Hqb6BIROUB1/V+0xVMrQoIf2hQj5CM" +
            "9on00E9ryzVZuF2WLcDJr7B58caibK3exBp25Pjx3XL06G63Ulpv/+HtXxXOn3u/igiVecybjOEDWixo09QvLF8FjHap6/rZZGv3" +
            "MiS9x2skpPyBsMWiVXBkeMzqdrrGxuoqVqAAhDh5VgQnTWOcnpdsCoRJYiKR5PwYPJKtA6TRnYoOYfAEFR4IKl7eujQn1ev1Fum4" +
            "4bOAdKBUpdSV9aW6LNwoAkQdphRlaf6mbC7fJgXSlQPsAT52fB97Ehu9Dz58q/zeyX8tlErbpNycU9iA3zpdZ5Eu6Dzds3wVMHoj" +
            "poAgyXWbRNGjZPKS5VIZcYn4RkZG/f1Z3glAq+pelGK+KC3Wbywsi6Y+DfIhFqxBIjx94ql/1Q1M/6cZPdjh7ZoCCM/yqIVCwXpW" +
            "R0Gh6n6ZDpF2FVO/ud6QlYWKrN6uyvYK+4DX8rJ04wY65SZmvyn79k3LE08cUWtknzl7svLHP/46v7Jyowrjb7EQ+Ev2gGhqQT1d" +
            "nfR7lvsBRm+ma1LFomj0P0ZuNFQuFd1YNGJNTY4FRkYGTR/J33K5wDavFd4RIEhn1i1/GMVKQoo0RLncwkSrKOhgQZuj1zUFhu8q" +
            "IuocaoDZQ+FqWkODc2VIvdyTUp6wYqWGCS7KGnt98+sFFC17fW9fk8L2AhbNkUewQApKKhXtXbr8SfXNt/8lNz9/vkR4oUr2X3nI" +
            "SY4aMCphv7TcLzCKbhvbnMP1DrlOd7BU3PJXayV2ZQes8bFR39jEmImXauQKbEreXJNN4pMaOZAyL1QUyMptrFekyJaMKomueoVl" +
            "DAasJlwjdP3c5kWLNscGGcIGaz81rqnkiebXa7CBMGRRWYLorBRke43t90u3ZGnhMrpmXQaHwvLEkwflyScPu3jg9sWLp6sn3v5V" +
            "7vLljw9PHVkAAAXxSURBVIqO28wZrv0uekU3QetGIY+4X4oKJ/HG7rswdfUtXkpDo9dZWrG/c+PGBcN2Om6jXnWOHf9uYu/BuQCL" +
            "wsa5v1ySG/OLcu78R7xUMS+DA6MSSyRJV1LTCWgeIz8TZeErjPOHnBE9wx9ESv0VfEvMlr6R0qi3STS1AQwwWZUs5UvolwKpyTU2" +
            "MW5LkJTH7r3DcvzYIdm7e85tNSvdDz/+c/W9d9/OXbv+l7LtdninyfgAUP43zd/TmfsiBLQ/D1oYiUzhxf2Eh75gmf6h/oGp2JFH" +
            "n08+/uz305PT+yMsUxjXr1yTs6fPYznYA+iEMN1BCcTwjMnlJlnniccSmPQweoEYy1sgQ6+gZfVFC91h1cbKtdho2EBnNWsNAswK" +
            "TCNJxra5YLgrmYGIHD6+T/Yd2E3qIeUuLyy0T3/0bun0qZPFtdXrVZv4lyWV99kQ8EsE8hp9vi+m3AXj6wCj95rhcHiEBPMrAPSy" +
            "YfimIuG+4NSuR6KPP/tS+qmnXkj3pfvMjdW8XLuyiBe6iFldQbRqKGRNnmsaklQFx7uLdLpQp0pHFbCC00XjKkC6s8FVhUwNkNuY" +
            "5kWNQ4fnZGrXEFvwM+yUyjunTn1U/uiDk8Vb8xdJIW21XKe5zlrWO6xKID6tRRp+IFB0gF8XGL1X9dMA0/0EFPq+a/oPsoOLTN9I" +
            "aPfew7Gjx59JH33k8Qjb08wmOcsN3h5ZWVmWW1iQ9dU13HWsJ2DoP90mpls9tGj+2DMXChRMCoVZ5O9no9LEpExOTsnY2DCiyApE" +
            "oOdcuXa28fEnJ0uXL55ikXGx2enWySu610hovW3bnfdpbo2qhuOByzcBRh+m4Oi70/s4PsuIeOXPNxSOJsP9wzOhiak94YP7jqX2" +
            "7X0kFA2nLFYNzUa9Y/CeIyJSZbYr6BJ2NFA75GYUEd6fhE3kjcPooUSKlAF5lzC7IYjOednCaTbL9tXrF9qXL58uLa3M19c3llr1" +
            "ar7V66B03O5pGHwSql2iPxo1fy1QuO8bMUbv16I6J0odBqZDyMrTxMQHyOqlgsFIqH9gIjg8OO4fGZuNTk7tjY2PzvgT8ZS35E2+" +
            "hyOry5hsZYpu/te9MKQ8lTQur9m6rJI6Fd4P3Npa6y4u3agtLl6vr28udTc3V9vtTq3Z67Wqrt2+RqT6vlj2X3DbVrlX/ZQHFh/u" +
            "+bR8U8bcbUjbUQuXYP11AiIdZnS8bO6fMlxfQresJVN9oUx20J9KZq1YNOWLx1KBDK+lpFL9/lg0s+Ms9vVbyytLvbX1pU6+sN4t" +
            "lrZb5XKuheLQFyXsQqHAKlCBF0Txq3sschm9Jeb2NI4QSx/d2zyfBKkXcXjSyOevXR7EXH/ZQ7QjGgIV+Mtua3sVgC4y6bscu7m3" +
            "ZTdnuluNTD63HGHfTcjHwnQwmPDHo32+ZHLQv2fPkfDE+Eg2GPCZSFHv6tWzxYuXTjfyhaVOAxPMnjy8HZYbDKvBpsYi4TmA2JcR" +
            "vXmyzHxuqdioi/+NAaENrzwsYO62px3TDhJVSo6Ewk0+n4NLo+ykGqfbIwjvEIox3Wx1Y+VSLVmu1uL7Dx4OxNn3H46YBhuTWHAP" +
            "ODiQ9VIxVySZq2uW+o71pmFZqyzarmDMVVy0whBW5r+F8rCB+WwX1cyo+11EBTKz7KdlVxnOeIb0QRIfaBjjfNhxWkcKxeXE+uZN" +
            "tmPY5tr6rfbW1goZiXYRdn3CboJTmPBVNAbrXY5GxLow9lDZQXufK/cbEnzuxi/4QfXMvXSWgtSAOXlPOTrOAnsmEAG32HNaqWJh" +
            "PdFuswOIZPU77/yucObM+xvEXbwm3PkNAeqfAfMW9+MpfpFS9fOzSvHDLfcayNd5yt227i3n+pIPVvlO0etj6OxHMD5/x57cI319" +
            "ffHt3HYFH+es4/T+mfMaCd/zDZGddliM8tbhd749rL8PkzFf3ScV3L/WCEy1kyfrv4UfM1AqFYPs9bpIiuB/cKWC8uki+70b/3YY" +
            "87cGRserTpjqDhb5iBJ8vl/iBWPRdrZjcPyK8u0A838ByB6vfs4Z7CEAAAAASUVORK5CYII=" },
        new[] { "moon_half", "Blue_Moon_Left",
            "iVBORw0KGgoAAAANSUhEUgAAAEYAAABGCAYAAABxLuKEAAAACXBIWXMAADXUAAA11AFeZeUIAAAgAElEQVR4Ae17Z5Mcx5nmW669" +
            "H+8NMBj4wQAgQMLQLEWKFCmKK0Vo98PFxUbcf7r7CRe3F3EnaamjqAUgEgABgiC8t4PB+Onpmfa2zD5P1gxFA5IgCYkXF5cz2VVd" +
            "VZmV75Ovz2yR/1+eiIDxxKt//4saXhlEbUO1UV3Un7T83wAMQYmapjmp6/pbqLbrumu41vopkfmpgSEocZHQflfTfuu53j7DMHoC" +
            "rla0xc3jXhPV+ykA+imB4bszkKD9hmW9m0ylJ7dt39HVrDdTraadEtcruz44jf/XgQn4QMgAjqNimuOiafsN03gt09E18errP+95" +
            "6+23M0EzEFxeXo7Va9WUeE4A7JLA8zFUC9VBpQ4ip/1Ni/k36p0DZyUxVKid67Ufx17R8d11M+JpqUgsnjl46FDHr3/72/bNo6OR" +
            "vu6eYK1acU+dOrF3ba3ZB0laQptl1AXUufUjr62gUtSoqJ+5uD1rYAgGRSSM2g6uGBTX3oqhb8X3AcM041CyISjYgIYvuhEwO3v6" +
            "Arv37k8MDI9FUpmMOTJqh3ftnohdv3GtUW+2QuCaPsd1mrZt1x3HLgOCefR1C/3cxrXHOCdoFVRy0jMD6FkCswFIBwa4WXR9Umx7" +
            "Esq00wpZkWAoFGjv6Ap09/QG0uk2PRyJanowYsRT7YFosiPgSkAcNwDKQhKOtlmHj/4sXqnkI41WzSusrjgLC/OtlZVss1Fv9LZa" +
            "9nbbcVdEN68C+It43z1UchEBorj9aICehax+UWTGICYHMKwDYIjegGkF29rbgyMjI8H+gUFz2/Zd0S1bd0cHBkcCsURSdzRdazm6" +
            "iG5oYCLdbXliuLbnNGpeMKh5orU8gCOLC4+b129eq965fbMyOzPXmn443VzOrtRsp9mwG81lz3MuAIxPUO+gUsSosH+UL/RjgWF7" +
            "is0g6kGA8pKmaePBQCjY0d0dHN+yJbRnz2TsxRdfSW7fvj1gGAG9ULa1YrklpUpNKtW6QEakZWuoupQKZSELhwO6xGMBicYsiceD" +
            "kkqFJRYLewDCfXD/QevjM6dK5z89X3x4/15jYX6+0axXG57rPkTTU65hnJVWawrnZdQfDM6PBYYWYyfqGwDkecMwM6lU2ty+Y1fk" +
            "H/7h1dQv3v5luqdn0CyX6rK4mJMHDx/L9OyiLGVzMr+4JAuLy1Kp1cXzLAlYKeCqQ6XUxbHrYhiuJBJh6e5pk9Hhftm0aUj6+rul" +
            "t7db0m1RWVlZdo7/+YP8iWPH8leuXKitrq40XdsugnvOA40/QeNcxrjoKP4gsfoxwLRDfxyGQP8cL98WCoXiY+Nbo6+/9mbyZ6++" +
            "kRrbvCVUrTS0q1cfyO3bU3Lv3rQCQwxPoomIxOJRiUQjEopEoKMj0NghuXljXhYWpgFMFSrKE9PQcISnEzAlEg4CkKSMbhqULVuG" +
            "ZPfuMenIpL2F+anGsePvF99//738zZs3qpVqpezZ3l2M6Ri0zUc40pp9b3B+KDDdMD4/0w39VU83NqUzbYlDhw/Ff/XOu5m9ew7G" +
            "dC1kXLt2S7t6+abcuz8l9YYtbZ3d0t3bAw5ol/aOFIhMSTKVlFA4LJYZFLdRk//2X/8sV69dk1q9CFpc0TxKggtwNICni2npYqHG" +
            "42EZGe2XvXu2y4H9Oz3TtN0rVy5W3vvjH/KnTn5UXJyfLzqt1jQafgS34E/oZEZ1hI+nLT/EKnXCU33Nc7XXoR1HBvqHkz9/883U" +
            "W2+9kxocHA0vzeeMCxfOyOXLV6VcLsvIyLCMjW+WweFh6YIYxOIRCQRNMcEFJBQiKIZmSK2kSTBogTMS0mw4cHwZKoEfPQQHriPN" +
            "pivNloPnRaqVpqyuFmV2el4eT81pk5Pbja1b98Xa23rM3p5B670//MF4cP8u2A14mrreqFbfQ2ezqE/NOTSxT1vIXWmIzyuerr2p" +
            "acboyMhY+lfv/jrzy3d+neno6AvfuH7fOHHiY7lz576kU2l54dBB1AOya2Kb9A30gEOiEo4EJBgyAY6BqksIijYY0KReb8q5T6ak" +
            "VQ9AhOLgoig8REMcxxUoVughBAggCxMCoDyA15JKsSIL81lZRDWNoDY6MmxuGh22QqGosZLLSS63Ah+glUFQStajc1hHfSpwnhYY" +
            "ghID/Psc8d6FCG0ZGBxNvfPubzJv/OKdVDzRFrp65Y5+6uQ5zGRexsfH5OVXXpS9+yehLLskCtY3AYAO/cIZ16A3YKnVOXUIuaZZ" +
            "b8m5s1MgVoOO0cUGdzSbTbhCTQWKoscjMvhXRw2KGna51pT8WknW1opgD0sbGOg3hkeGAE7IWFpa8nK5ZfhIXhqNKJ/0dZ4qMH0a" +
            "YAhKCHUL6m8gt3u6enqSb7/9buYXv/xVOhpNh65cvq198slFzLot+57bKy++dEjGt26SCMTGgG4QKFIoDEQA6AEgeJ6uZt9xHBDu" +
            "ogKMVks+Pn1HZmG1SqW8VGtFmPAauOOL6RlONiafwGxMPE5dx5NCEeCsFsQKhrWh4QFjYLDPMi1Dm52bcYuFtYimuXHPADCu5ND4" +
            "O1MaTwMM450+yOubcOVfiSeSidffeDv97m9+m0mlO8KXLt7UPjl3EcPUZf+B5+ToSy9AnyAcstC1Rg72xCUoOMMFVJhkfKGIwHsF" +
            "d+DY0sRutuTDE5dlehpcU8vjHkDx/FCIrRQW7IV9oj/2xT8W8CHAdaRYKksB1bIC2tBQnz441G/WGg1v+tEDp9qopKGyXERvsziS" +
            "e+ghf2P5LmAw3ZJCPQjWf8cKWp0Te5+P/ad/+S/tw8PjkUsX7+inT30KWnV5Hvrk+UP7pbM7IwaUqgICrXkkPD5EPoEeWEdJA/QF" +
            "zx0wBUXpLycuytLSMjilAVCgaNkYVfWlPvBdYeEDrEAG0OoIBe6DUwJARShy6JxNQ0ZPT5e5tLzYmpl55DgtO214Vs7zwoi3WjW/" +
            "d3w+oXwXMEw3bkL9pWmYO3p6+sL/9M//ueP5F15O3r03r//7n09Lo+koJXvghUlp60iIBj3CGSQdnwMCFPj9cwLV9JMgA2KA5wBQ" +
            "HZbmow8vwHHLq2tUvD5HEDy2R2sqKIWMD4ZAJP13rR9xm0q6Wq1IsViEbotqO3aNG9Fo1Lh162a9sFo0oYdNz7Nn8FaGDpTTJxa+" +
            "4ZsKR0FumYBy3BWNxgIHnjsUO3r0lUSh0NTPnLkoxXJV9kxOQIQmJQO/xAObg0YlOj6HQIzQgbImoIt4QBGSRHWu8CGIeKhpe/Dk" +
            "bVwnHKboGj0JwyccgMCrQT+knEPm0NCOQPmaXB01nNNi1WDhph/Pypkz52G1cvqhQ0fiRw+/nIyn2gKeZozj4Ul0wHQIO3pi+TZg" +
            "OLJ+sOnzphlMDA5uDr3x87czbZlu87PPrsr9+w9k8+ZNyvK0tbdByVqYUBCyAQBOHFTOoLeueNW845q7XnkPlCKqpp6BCQb30fnQ" +
            "dRNHcgwZer2ib190CDRBIrx/LRvMxHdSpBhqTE3NyMUL19FfUH/jrX9Mj23eFg5awRhaHYA9GcaRybMnlm8DBtxibNc0azQWbwtN" +
            "7D4YOXr4tdjsTFY7f/6yJNNpcMqE9A92I/rXFXHkDBgada7YHxfI6jRH9D8+rxg8/0icA3B4JDP4s2+BOyBiVNIAA+8HYQFwEGhY" +
            "B558x+IDvHH0gYIrgXZUxi5ch5J8eu6K3Ln1WPZNHgztP3AwkW5vDyPyH7AsbXc4nGlXHT3h41uACfSImLutYCQOjzZ05OjLGcyk" +
            "duXyHZjTmuzcsV1gFpUXS4FRxK2zOR0y+lQOgHFhecjeBIrAfU4MaFPt1okkMJpO0SHXARiXRzJtANAGxSA44CSSr0BHf/4Xheh6" +
            "/+uCCmDoEtgwyosLa3L+01vCQPall15JjiAFYllWBFZxd61W60N3T8TgiRfxcARSP6BpznA4FA6Ojm4LTk4+F5qbzcrVq7ckk+mU" +
            "4ZERFQQq/wTEcZxK/skdqPQ1SYAaPG6tU+Sf8DLu+ffJO2y8fovtqaioWFX1dQsVNDHUQbT6U+/7Qj9+D/57yKUA2IF/VMjX5Mql" +
            "2/JoaknGt2wLINANxRKJIMS7xzCcEZFkEhXPf7l+EzDtwHEzWC7d0dkVmpjYib5CxtXrd5EyWEEANyC9SAEEEO+o0fpUK0J9rtgY" +
            "MO+SU8gbPgC+qSZV5DJ1F+fgFvUHPaKA5bA2dApBYn8+QJ7iJIgYuRPXWHggbgoPdcHnNqgaFV8tLGQFTig4TvSJPbvjPcgVIa+a" +
            "QLuxQKDWJVJAqy/XJwHDVyB5rY+YViDc09drbdu5I5qv1LTr9+9KCImj0bEhiSN1oIJAuPaKTBJPLlCc4nONT6R/vkEYnyEBhMSG" +
            "V2tDKSnY2IlBUYK4QJQ0HbrFWFfo4BIFLCjhPUH+RiBmiqPQzAXFWgDX0J6SQbEztDDuow9YqnqjKleuXoUrUJTtW3eGunp64RWb" +
            "fGDIdXUm6tnwS+VJwJANmLftAscE2to7jJ6+fmsJnd6ZeiCpjiScuDYFimnCbkDZqaJmFSRSn6zrFIoKv/t6xT/SApF3LHjGARBj" +
            "mgABeRdrwz6AEwKBCBy0CJ4JQvlSpEC86oeTQGBIBy0X7hEI05RwLCaBMDQA9JShh1QQqkNx0/ehs/ho+hFyPVnp6Og2erp7kWMM" +
            "I3TV2mAZCQxDni+VJwETxRPtmqfFo5FooLOrOxQKR7T5hRUEagXp6u4Bt8TwYgwA1oi5EhZOOCs/v6hb1HV8+Pf9ewwHCFYohDRD" +
            "NKwSUYj/FIGIjCWVbJNolMlBKGE03ABF+TKAw3fq1mWHHQMcHYBQeWvwf+BeoM+w4hzqJnJrsViWmcdzxEkfGhzBikQ7zVwEzh6B" +
            "4cu+VL4KDN9Gx6cbBIfS6XZrYGAw0mi29Lm5JcxgRHp6+jG7QUwMZgpVwQLxAa8rTvG5A18VQXyXT4CvW3gdjhyEn5FzC/leph+Y" +
            "2w0EkMMLhQF6EmmJMMCA044I20aASL9FgUFnDmLjgcM2gCY7uQhAa3A2G1XkwF1flLBKw1QE3g8BgNjZcCBnZualVKzrAwOj4fb2" +
            "HhMghnxRCmBF1CeFI2ah2GwUUkDVjDUgYwv8h0gymTE6OnuD5VJTW0DONh5PS1sbpQxMiKcpRcqJAwcoHQI06JcoRw/32SH4Ct/x" +
            "PAggMRoibdCJ513l6VIBB8NMWlEKDCVi9ZqDSL2FZ4x14pi4gi7S4MEbfgzlIZYAVytWdAFgAwEX+7SgX6inNPg9cOxwn1xHTjUk" +
            "i3CjWGoKgl+ECQnMKlhLvBEMazPU9ByO1MCKBzeAIQ0xDG+PmNpr0VhySyAYC8fjGSMcTumVCsJRZPAj4RjYPKPYliJEgqncCJKL" +
            "gTmYXfyDeNzDzLJQrBCVK6IJpPJHEE8xpwvOVxzD6ywOOMnBjFMkwpG44hywOq61wDkNabl1BDfkCjzM/vGsOlek4APXNXrNdAYR" +
            "RmsECYDQr6JzWCrWALgDUYvo0UhST6faw/VGbaRaKb7qOCZAsbkMw9UF5UERlAiSUHuQYvx1pq1z8uALL3b3DYyGbBcJDQnoDBRr" +
            "1SaSTSHohDg4waeEgCDnoUQK4T3iHfirBuMc3NjgEMVdaIEm9OopDVS2BA80qCMHwIImmC7/QXIWFa/APOuMtHGdgEFQwAE2iDPF" +
            "wbg4vxrDcPzzJVTY1DE6rJoBq0Z/SOGIHgqFkgo7EsmwtmlsR6h/cMian30YOXv2I201t0DxRYfCBbwqOQaOoLWz1Wr9UzydmHj5" +
            "lVd73n33nzs6OgdCa8W6Z4XjRrlcl3rTljAUJAlXbj4a4l0AhkoT41e5WYgRBkeWVjoBlLrNhngN6gkMD5UmXk02zyE6iSTSncgB" +
            "k+3gWGNwmASIUaVSRvoSmUiAwhwMjDsYBOKitfAMJomihfQEyfaNOTkYZporDkYI46BsIqWBPx3vYk6oXAXHIHfcn+gwXn31F220" +
            "8EtLj+umoWvHj/9Rq9RKMCfQWK3WRQITRybtEI6b+/r6kvv3H0wMDY6Fw5GMGY66Um95Wi43h8E2EMYjgoZcU7GyYOJhnbC8YUGq" +
            "QRTeKTYHAaVKEWPx5RvAcEoZTOIeOYTK2wwzv4s8Sgt3MV3NRhMzCuKxOqkRaCSqKKIQULSgv7N+BCi2ylDiGV7nBICTQhYskRkH" +
            "eEGIH7ODSIsCSNUOr7fRL9OmhhHXOjpiVggGOxGPaQcPHkrcvn25dvfurU2O57yAl90jMGUkuE9DX4zMzy9EsMIX6evdinVmL1Sq" +
            "1AXryxb8EkiH708w4+ZSbtfBIQ8z688kdxMzCbqha0CoEgVAgAeV+caLeMQCrBI1OI8YoIkUJvRXvir1MhQugCmVSso5s5Ajpr5p" +
            "4nmmNzdAoRL3lQn1BgAhI5LbDIAMYHQDfhuUr6OcRwRL5CwobTZTJh101GsNr7CWb4bgvawsP6qfPXumODPzeA2bBu6g79PEhMA0" +
            "wTo3IbP/A4NyPzr5oTQamtvTRx1jGkdefLUDbKlbYA0SBtMtEYe+gRoXXgxxgk8TiYSkBpbBDgQl8zCDlA4UPEAu4im+U9SUuEHh" +
            "lLFUWwN7tyBqWCRTJrxeR2INSydIT6p+fEPN1kRg/ai4h9qIDh67hTXDqkLAigJsKl5E1/CoyTXkJdUWn1zg47JNoZR3/nz8/dVW" +
            "veDMz92pf/bZyYVqtQrdov9PPHsTjzYJDPuugqCrAMdcWVlxTn50bF8gFE1t3rI7vmv3HjeW7JRQEBwB3wMrfZJImRAXEEsTBHmi" +
            "1QlCYCPhkDTqFeWnKPamOVXdr4sSvhEUznKrRe7yxceAboDhQQGXKOvmcwkJ8nCDlsnvAaKkOIAgAUwllFT2XLSj0xnBWDA23OME" +
            "tQAOYQHzqhIMhpR+K5VWvfv3rjWuXT5TbDby+WIxdxG67fcQtqt4sIqqrBIbsWnZtkNXsPQVz60tJoH89o6unkg+v+JGE22QxYTM" +
            "zi9LHssj7e1RmD1m3GCzqMFQqFOCAC8YgHltVv0ZAxewKHeD+sX/pjjPA0dB4pQ+wf47EMK7dPUpHiAKXEOl6s82dQu1lK9n/BVK" +
            "iigULtISQSsuATMBMYJbgr781YeWAplv5R9eL7EonXoNnLrqVUrLzmpurm7btUcA5CTqFdxUphpHTNFfC5rmC3CVIGeNB+CmeqWa" +
            "d3Oryy2s5nkdyNJVKlVZRrK6Ua9LpVzBkWs+nDdaBPgkMN3xWBAeLNkZJK7rBypQl6wNJPzlEuohCAnddXIJ6P9cN5EMcsVX67ri" +
            "3VDCfC+BDMAbDwWTSowQcSkudtCZzXdClFTBo3w6hSVhtltbW3Eq1TWcwseQ5gxugd6/Onds80Vg+J3t1/C+JWj7eqm42lpenq1B" +
            "v3idXZ3QPdi1sDAvtRqUJawULZWyKGhFcGD1JBy24OKHwD2MjEkkZpoV8qMqB4lKy0ZJJNtDvpSpVmtQNM2Ku4AWl0rINZxuNTQe" +
            "eY0FXjEC5EgEIQSylTTVwBJWByMnMMhSKWDwIrbi+Do7uyBupje/MNssFnKYDwCj21mAs4pHNjpm518KCdQFfJThsmXRD1yJfGtp" +
            "ca7mOi03lU7pASjghYU5eMF5iYcS1O6KaxDCKykALsoMUxFTT9KTrSP3qoJGAMP582jd+IfvBIXigpUOtScmhj0xuk6/hA7dBhjo" +
            "iOCpVjgQRDpvWgT+TxpLvNg+giiaUTtbUhfRS7axY4LbSSCkcAmgeMNR6e7qxeRZ7vzcXKVQWG3i2RoeyGLvKNeZvlSofL9aGo4T" +
            "WNENdwVxz0ChWLCzK1k7lug1+/t6JbuMfS1zc9KWDGJxnZaljtW/ICpccfAffRsELBIFOJyDIi5UsUnIhtipgJAPoTL2oRYmCC6A" +
            "5eJbo1ECBtTChBBQ4P4GKOoC2tGbDQQQLlgZVATF2J7m+1XcFQGRpJluQcdhu57r0QGke2BKf1+ftCHFWyqW3dxyFtoArrzn5fHA" +
            "kqyqLWrqFRsfXxUlXvdAZhZT+xiavb6Wy7awkldLxCLe1q2b0XEBUeoMgrGKij2KBYhVjWzLWQXN5Br0Sj8khjXrTCYF7zYGvQNX" +
            "HU6dAsJpYkmWYliHAsfOKuyKWFwoIZGUBUBcfSQwvggqjxnf6PMwT0MuCQcBSiCJ92AzF+0H3H4/oARXklucKkCBDwbuo5vBOr51" +
            "DEFwVB49etDKrcxB0qAoXXcWDMXNjf5M4GSjgIQ0zr9cGxAlzdTue45bWllZbNy5fa0Ew+pxsT6RiMvD+1MyjzXmBtaqa1W67wju" +
            "4L2S+8kwrAwMkYkHOEHIdka6ejoQ1cYkikg6YGJ2lUfqcweWCJViZ5pBSQ04g0pZg1dMRzCANASDymi0DSLBzaDgFADiUUnxbXA4" +
            "qS49cItjV3wxgrNJ00/9lkwkZGRkEH253p07V0rLSzNNx21WoKbuoyEX+r9WAPfa1y7iQhETN413LVTLa53Tj+/VH9y/2Rwb3xva" +
            "unWbXPjsHJLLs9INZYZdBQjOqtgAFJI4ciAMDgkQx6tOcU5OSYNrEljkL0OsisUqVgvryllswNuF5w4g6aQFJQDRc6FDqCzpbTNk" +
            "CFjI9FkhuPth6GOIDqwZxZKJULXyqXQVcjwQn3pzDfcq4CAwAd5tQfS2jI3J4GCvLGcfO9NTNyuVSrGGlst4xUOMlIr3a+VJOoYP" +
            "kbQ5kHbZ9uzNC/MPw5+dP7k6vmV37/jYFnDMfdRp6WrvxOzR/XbA6oxs25EqgMlcB0b1go4oXiy0WjTn0Qhm202hHffFtKRatiUS" +
            "qEkilsGKMpSoC/1EeWRRRAMs+D1uk9f8zv10BzuGjoID6ACMSi0r1foKmjQADIBDH+lURgETg6U8cfx0cX7hTsPx6jXd825g2DTV" +
            "CGK+XsiD31Rs7Jdj1mczzF8aWTStt2dzeNPouIlAT5uaeqTWiLEuDDBghfDHHI0Fhw+xFxlGFXXEh7K4uKIhbmElN3EnFTkiiFll" +
            "Fu7MqZsgjnwAP0itIfkiorQ62Jds+Nd+ITpK7pivqUmtkZNGKwuQiniGzqGGCYjJxMRuOXLkeSyjLNp/+uBfl6YeXi/DQ5uDn/QB" +
            "OlTuvxroVz6+iWP4WAPG/JHu6ReQaxvCXtvAJ2dO5AcGNoe2je/Q7t97KNOPZtTLI9hgSA84q6/BXJvYY5cG268TQVDYm/qg58ro" +
            "mroOFyD/KsMCXQRGwxXqFqhdiBC/KQ+EjymuwR34NUp88El3mn6Sg+0iNbghtcYKLBIdVypvTlBA+vsHZGL3LoCveWcx9qn7N6oA" +
            "peZpzmV0fg8PcsfDE8u3cQxpsLE1GZ63199qNjsqpZLX0dEfHB7chiWlsLa0mJXl5RxY1sQ+XCwJQ2ZszDwLcjwAhz6HTwD9C3gY" +
            "IGidc2lJQCDBoFmvYKXw+LHrUijTEyajAhhgwVZsy3AAm3+U7oBQ4Q0OLFoJ0XlOAdMCKGo/DdpYiLIH+kfkyKEXZPPogHfn7qXq" +
            "B+//a3Zu/kEVVu8BHnwfHcDDV1vPcPh6+TZg+DS3r0GytQDSi5urlVIQG5W9/r7NAGcUTmRAyy7loNSwSQkDiiJ6pddahyXkbDM0" +
            "YOStbpI4cIhy3ACK8i1hWahgES1Agdfl2LFrUiIwat3I5xiCsmG+qVDpsHFDFE1yrQFOAbfYbgVv8yfExNJJe6YLOzonZf/eCa9Q" +
            "WmydOPa71WtXPi42mpUC+vozBnIWnXBnFTt/YvkuYEAu4jkLToHrZRDvDJSLebBm0BgYGAr29Q4Y2Fmgzc7OItEM+YbWpRdM36MJ" +
            "b5tEMwcCalCUYOBAUHCN/gfukzMITJEcc+IqzDZuM2VB8VmvinUIKrnNg7MIk9yor8EC5QFiFZMBX02jAbCkPd0pu3ftlsk9u/C9" +
            "6Zw/d7x45vQfc/n8QgXm/DOYdmxvdR/hLZS5byzfBQwb0pevgRYmSvqazVqymM9B4UbM3t4Bq62tDTnhhra4sCCLS0tYPId7AHAY" +
            "/jewv5chQRP7XigytBLc+6IRFILjIwZgPCSo6nICW82q+PmWBmvF1/q6iGYXnMLUA5PhThGg5xGn5ZFWQIYAihy/OVBim0qkZOfO" +
            "nXIA+wBjMdO+fOnj0ocf/n5lbuZm0XW5jd79HSpTC59H0Th/YnkaYNiQOcQSaKPW7C+X8qFiueCFw2Gjt7c30N3VrXPHJHI58vjx" +
            "jPJVVFAHDipgoYsxFbefkjOYtlQVyhNMoCqDYGbwTxy7JNUSFDQZHKEBza4H5eo7bWXoL4DSAiDKiauB2wAYvFu6Coz+90xMyHMA" +
            "JZkIODdunKscP/6/cw/vXcw7TnUJFvb/oMFJ9Py1gBHXvlaeFhiKFEaJX3ZoHpwMrWutuGox4cNto0NDI+boyKgOsw1wVmUOeZvs" +
            "8ip0jZ/DxW9EwBFVKNiG2rzMDcy1KnIu8JZVRbaf6U3uwStC19hIYtEE2w4S4gCjAZEhIDx33CpE1PdomTwPYfGvr7dHDmBj5MHn" +
            "9yHnYjo3rp8rf3ji97lbN86teXYFATHSlQH5N0zvIujg5H5neVpg2BHBqUKG8CIDqTK3Y3Vt2SysLTuQEL29o9Mc6B82MpkujdtT" +
            "l5dXsDV1HvHPquTzBWT/WphpikxNVnJFtbM7X6jgXhH7dLmReQ1bwy7IWn4VAJTwrF9tHG2AwdgH6XaIqO9RU3dlMmnZtGmLvHj0" +
            "JZmc3OPByXMuXvyo9Jd//1+52zc/zYvXzCKtcBah+++k6kCUng4UEvt9gOHzzCiVJBDFftlmCLW9UMha84uzLUStTiLeZm7atNUa" +
            "3bRFS2KplXkb6p3FhSVluVZg2ldW1rAftwhlW1UblwlaudyQubmcXLhwEW18rnDBMS50irI2dAohyyqFitgJSxjYad4vR48clcNH" +
            "DsvI6LC3nJ1rnD75fv70yX/LTU/dKLh2BcGh8zHE/3dSc+5i5E/FKYpGfCh7sfHlexx1/EqpF+r4Dbz4Nc2whiORTHBkcHf08JE3" +
            "0y8cfu+tKA0AAARRSURBVD2dSmX0LHTOrVt3sQXjOvbsPYTuqcB8g/3xSxIu3tPfoEkPIvKuYO15HgrcUQmmjaQ6HDWEHASEBTpN" +
            "RkdHYXV2yPad49LemULcteqd//TjwrlPPspDn0D9zdfgz8zD5/mLq7vvQQFMo+m686S6eaqPHwoMOye3deITP+DSX4ezthOZ+mh7" +
            "x1BofMtk7LnnDqf37ns+AvdeLxYaGjcFPJ6ZlUePp5DsWlSBpAtFzE2NtCz8UUULaQiGE2q+ILjKrY/GpKe7R4aGBhEI9uPXK52S" +
            "RpQeDGnu1Wuf1j49+5f8rVtXSivZmXqzVqp4TvMuujgGB/Nj+FOI974/KGjzgzmGbVlIRRpssA1m8Ah8lAOmbnWHgolwV+9gaHTT" +
            "jvDWrXtT4+O7Q0gZGFie0mHCNaYpGGHzV270d7iObUNsciuQUPg5MSwDJ5MJlS6Iw6Nmkp2OIn6U4VaqOWdm5n7jxvULhakHNyuL" +
            "C4/qlfJq3XYRKIl7ATDA8tg3MK6n2hpPIp5UfgzHbPRHPmf6vQd1F1TjITh2O7D4lQqFE6H2jp5gd9eINTC4KTo0PBbr6x2x4gnu" +
            "cwxoSJcgSNa0MESJHi5A0piTgeggA8roWEP2s+WVSgV3dnamNTV1uzL7+E45l1uwF7Jz2ChVrLtOtYisE937s2C3y9Dyszinm/i9" +
            "xQdtPi/PAhh2xn7otSGDxN9HGhOgbj+2gwwjz5KALsHOiRT227RZagtGPG0msRk5leoIxWMZK5VqM7u7BiwobCO3mnXm52db2ZX5" +
            "5tpqtlbI5/Bzo6KdL2TdXHaxWSiuYMcHNopoWgmL/TNQzp/B6F9FRECrk0elR0sL+qMKiXkWhQNhsELnqQQDMAe3/joGPWZ7za34" +
            "2fRovZbP5FYe4Vcg+N01Ql9AZUVjACjeYe3Yvi88gB8/xiNhvVTw7Lu3L61euXK+kl2Za9ZrxRasUxOc00BIUkWkjcyaMy1W+JZm" +
            "GveCWnW6WlXvJSDfGPvg3vcqzwqYjZcSIA4QprLFvfqIZOUKIuQ+nA/A8+3F2LvhwaWb9XqssJZLVhKF+L6JyUAmHdWS8aBmN1MS" +
            "CVlOfi1bKeazAAGJFmmhOkxBzkOrzcDwzklLn7cP78sHPv3wR4kM+nxiedbAfPElnD3mTVnvoSZRsaXLQNWx8uVCJzkTjlPfs5yd" +
            "SSwuPmxg94G+uPiosbj4mOKCdu551M/w3DzakhvXAMozExf0943lbwnMF19KMSMHoWJd17dmKailR3X8MPTipdP4cQs2+O8/kDhz" +
            "9mzh4qXzi8VS/iKe/SMWVrF0ir3vz0BvoI+nLn8vYL44IIob2R/iobZ2tbD4ZZ469ac9t25dqGSz2SI2D1xCguv30C2IhOt/d1A4" +
            "2J8CGL6XhQBhI4F9Gc6tWy6XNNQxXLsN5+y/wwRfxznNLp/7u5efEhgSS6I3tqAg+LR/BlA+wH4dgqK2Y/Chn6L8BzlO40TvjbYz" +
            "AAAAAElFTkSuQmCC" },
        new[] { "moon_half", "Blue_Moon_Right",
            "iVBORw0KGgoAAAANSUhEUgAAAEYAAABGCAYAAABxLuKEAAAACXBIWXMAADXUAAA11AFeZeUIAAAgAElEQVR4AcWcB5MdVZbnb7rn" +
            "672qV94blUreYSRA0AM00Aa6hzazPRG7ExuxH2Bjv9XExsRGMDPd0wyuATXQjbwpSSVVlcp787zPzP2dm1VCqEUjCQ2dxVXmy5d5" +
            "zf+e8z/m3odSj3s0Pe6LSjnOo78bU7FHf+k7vGF+h3ef5KsGlYUpHTtn+fw3PazHbl2GUXu8ty1a9by77woIcdu2TyhTvembVoMv" +
            "t7lXv/sEFw5/9a/fuvfrJ35tP/EaH61CAUWU8mnP835pO86ehuf1e7YdVo3GJe7nKF9ByIfv6/hbSoy0naY8Y1rW28nm9IkDh450" +
            "Viu15lq53AxQBb7LUKqU711ivk9gQoxPgOhHlUZMU+1DnZ6xLOf1trbOY6+98Wb3W2+9nQ6HIuG1tdVEtVptNjwV8pWf5J0EquSg" +
            "Si7XDcp/OQf9V6mSdFyK2J9WipBqh2VZfYbh97iufPYAyWiOxZPpUy+83P7rf/yfbcODe2LdvYPhYiHv/fHMH57a3t7oVb5a5d21" +
            "iqosc16kyFnubVCE5UTVfMoTPZ40MAKGSGGU0gahDqAS+6Uow+g3LKPJcUIRw7BCyjds03Lsjs6+0PETzyWHhw/Ekslmu7/Pix48" +
            "/HRi/Po4QlOLeF6j1/Pdmus2Kn7DK/iGWlLKvKG80E3wmEPT1mirSBFJemIAPUlgdgFpp4OjlBMQ6QnLMjsi4VAsHImE0unWUHd3" +
            "Tyjd0maGownDCcetRLIt1NTcEXJ9C2NkKNe3Vawp7bz4d683FfOZWLVa9Le3Ntzl5YX65uZ6DbB66jXvYMP3NkzDu+J51gWl3Nu0" +
            "J1IkAIm6fWeAnoSufqUytr2X0Z1Uvn8StekJhcPhdHtreGhgMNw30G+P7t0XP3zwaHygfzQUS6RM33SMcsVXdd8wIuGwaYiw+T4Q" +
            "1XzL8n3T9/xiKaMWF2dq4+OXSxM3x4vLy4v16enZ2vrKRrleK1cbrrumDP887f4JQCYoomJC2N/Jmn1XYOT9qAqpAeVapxjV3xmG" +
            "sS8MIu1t7eHR/Qcix48fTZw+/VLqwIGDIdsJmYVCzSjk6qpYqqtcsaK2cyVVLDMOw1CmFOY6Go6oWCyk4lFHJZsiKtUcValkxPeN" +
            "hndnerL+yccf5y+cu5C7fetmdXlpqVqrVaqu503TlzMA9AXnOxSxao8NzuMDI95HXiWVrQ7T/I8R3udM2043N7fYhw4fi7388qvN" +
            "P/7xmy19/YN2IV9VS0tranJqRk1PL6rFhXW1uraltrIZVcbQ+L6jYvGY8hol1ahVwUhA8lQiHlE93e1qaKhXDQ71qZGRfjU83KOa" +
            "muJqbX3Nff8/f5f56L13M5cvXixvbm3XGg03p3z3LD17l55dwgsSR/Gx1Oq7ANOmSuo0zf6IciAUjTbtHR2Nv/7jn6Z+9MZbzXtH" +
            "D0Zy2bJx5fJtNTExq25PzqtFwCmXa8pnHl3PhS1d/mxlmnHV19ejjh/p4n5D1es1niuqUqmosFAqB4A1AGtvb1X79+9Vo3sH1aFD" +
            "o6qtNekvLc5UP3r//dy7776XuX79WqmYzxeU4d5ShvWBct1PAEas2COD87jAdCnLeo2Gf2hY1p7Wto7kCy+92PTzn/08fezYUwnD" +
            "iFvXr00b49duq+vXJ9XaWlbV6iaDtniFXgKKL6AY/Gs4KuSk1LFjY+r//O8f4a2EAMEDlIrKFwoqs72t1ldX1SplZWVFbWxuUoGL" +
            "9Aypw4f3q2efOe6HHOWNX71c/I/f/Vvmk48/yMFDOc/zZz3f/wTVehdg5imPpFaPY5XwQazXGdcbhuEM9w8MpX70k7ea3/zZ3zcP" +
            "Do5EV5fXrS+//FJdvnBTLS9vqHKppipVJswMKcMMAwpzobtoKh8vD9pV0UgTvGKrlpaoikQc1dAAJpXntim30Q9QNVXI5wF4Td25" +
            "M6cmbk6qqal5NT+3phZm141nnz5iHT50ItHZ0WF3dXc5//av71hTU7dFIW2K6YX93yKCC48iOWJiH/YQ6WqhvMIof2JY9sjwyFjL" +
            "3//i1+mf/fwX6fa2vuj4+LT1wQefq/Pnx+GUTVUs1lTDNeAQQCBChD11sUwHAJJwRTulQzWn2lRrS0y99INRSDasHECyHQvpsVWI" +
            "62gkpJqSMdWGKvX29lC6VbolrfLZsrozNacW5pfxJm2jv7/fHh4ZcmKxiLW5sa22NrdDNJ32G3WPGRHnsEJ5KLV6WGAElISy7aex" +
            "HG+btjPWPzja/PYvfpX+yU/fak40tUUuXrxlfvjBF+rmjRmVy1SYZZx5Zl5hfBEVDY52hgHHhFcsCwBCTSoMQGEnrpIpR7344oi2" +
            "Qh7DdD0fLaAOX8bhU4WhHNtWkWhENbekVHd3l2ptbSfW9NT8/JImd9NwjL7+XmtgcNBBJa2NzXV8oK2Q5zZacCgJSH3xdcRb/lZw" +
            "HgYYASWCcz/G+VfKto539w6kfvbWr9M/ffPnLdFYc+Ts2XHjo4/+pKanllStIoMyUQN5TaqXImkfwEG45S7uiaozIF1cAcCFWKPq" +
            "+dMjykK5K3CM8Iwr38nz8haAynDk2jQtJC4CMGktRXjYWLl1VHeV732jp6fbGhjoBxvbWJyf8/LFbIxGm3wLYDwFSX17/uJhgJF4" +
            "pxc6+An9eiWZSiXfeP3Nlrd/+RtMc2f03Llrxoeoz/T0kmpAsD4IaoLVEAgMQRFQ5NCf+McX4uWvhgVquDXV2dmkTj0/iucLYGRi" +
            "xAvWoCJtGtTdegQgAVrcQUBMJhOqs6sNYbaRmiW1sLgAcIYxNDRoAo5NXOHPzc+4hWK+RXlU7qgFmkV6+PevHN8GjPSqmUk/ZdnW" +
            "zx0n3HH8qVOJ//5P/6utv39v7OKl2+ZHH34OIS4i0kiDYdM2g94R//tBkX4IPiYomxYXfJC+yr3mNBLzwkH93V1JE1A0oHATwOwI" +
            "DdfC39AGvo5FPQJOuhVt4d4iwAjn2FbEGBneYyE99ur6cn1uZtp166iUQmJ8ibdUmSJVPfD4NmDCvLXHtMyfWSH7UFdXb/Q3v/mn" +
            "9udPv5q6NbFivvvuGTV5e44ZFjSER6QdEWZO9xb9QcYYgCEPBE/KwGEcy1SpVFidfvEYZBtGGMRY7j5zf++pf+dtQgFlCci2CfeE" +
            "AahJc84ME7Uwv6ESibRx8NCYFYtHrJs3xiuZzLaN2tq8Pk8DEjpI4PnA468BI0NrI+Y5zYBeSzQlk6dfeiX1q//2P9ryBcP+z3f/" +
            "qMbHb2l/Q6zN15DY/fi1JkWi+EI/K4IoTQfAGADThOv//OnjcEdIc4iWlJ169LTerTOANMBaf6MnRKqOEErQT1WpNDDnc2p7O6f6" +
            "B3qM/QdGQssrS42ZO1NoVjXOo9tMooCTpwSVcHHvIT38pkOmrQ8CxNV3kgP9w5GfvvXLdGtbt33u3BV1/cZNVSiWIFpIEnVAsIOi" +
            "pearKvUwdprWJCpgCDhImLZYnIVPajU34Ba+0+pIfVKVLnJNlbttSHvSrlit4BovGmITy9XZ1aGePnlC7d03ouYXZ9Wfz17gfth8" +
            "4ydvtYyM7Y860WiC5k5S3RBFkmcPPBh84oFfcLPZUtWDnuGPxBOpyMGjT8dOPf+DxNSdVePCpWtqczuDI+bqzga2hkHo7nPGlGhq" +
            "0OoQoCKWSO7h0vGHtAgwnLWPgxUzSdEIX8i7WiV3wAw6J0ByA9XRbch391zzLd8HMiskPDjQp557/in8mHV8qgvqwMFRdfzEs5Ej" +
            "J55Kzs5M1urVSr9vW0c9057ecfyCZu75l95JEPqgUuumraPYvKaBwZHI6RdfTruuYZz98qqanV1W5WpdgyLWQcYoMoMLjjB8JTm6" +
            "/3CIqIppWwzeZvYAxbAAiTkRH4ci4Jgm38mzSIwGByB9LgQkEl2apPWZ+9IOt4Iz16583i30ww5ZamCgVx06vA+1qqrLV25q8//q" +
            "K6+nRvaMhUN2KAaYRzG3vQxeZugvjgfe5KkYXe+HE4ai0Vh4z8je8FMnTkUWFzfVlcu3VC5foiM8dddqyIQFoOizXNNR+ZP/BDmR" +
            "koB8g2sNiEiMVq0AIOldoG5yFRxaeri7W5/UeRcEDV7QxG6kIeqmsFbxRFTtGR1WXd3d6tKlq/hYc2rf2IHQ3rH9kUQiEfZcr7te" +
            "qw3TSmq3rXvP3wRMGy7YKNaopb2jPXL0yJFEMhmzxq/eVnNzmGaxQqIOO0WPXTokA5A/DQozv8MXMrtug5kV/wSzLs6fpKN8snWS" +
            "chDfR+oK1C9gEi191MMDSNBOnXIt9+4eUg+PiPrpZ4R3ZFnK1WFFV0+X2rNnROVzBXXlyg0esswjh483dXT1hi3LThKM7qWqzrvV" +
            "3XPxIGBEZTuQ7WEn5ES7e/qcAwePxAvFsnH95k2VK+TwWOvaiTOMMJJAYMggRV0s4hs5dN+1SggIgMF0euIN6+AQQDyb98U7FnAI" +
            "LqnDJH4SLfPNKvVLqUGwEoVzj79ASkR9KPJZ7oOkLtQgDBM8i26gtqxRITUJNQww5IiwoLcJRCvq6JHjke6eXsexrCiVDPKiJOqD" +
            "jnOxezwIGKpV7ZZhdDqhUDjd1mF39/Q7q6QOJqcmsRxVbQEU8Y5txSDMKB5oWDUlksQ5SfwK4Q7pqAxafBtqAxQl0uE5SDlcgpSE" +
            "bBJ/oRgeK3lzPmtgSN+RpdMeLT3XgaSMWUsgaGtwNEzcExjkP30KJCm4pml4T8Bx8Il6CDo7OjvU9OSMWlneUul0l9XR0c3ISBEq" +
            "Y3cFI7ILyO75QcDEWQBrgw+aEvEmp6e7NxKNxo2F+dUgFmHQQpwSBJLj1meCN85BEd4JImk9/fRczgLWV2Srw0g7hAOWInhsVqFI" +
            "FGlB4rBKMCOZO9IPURYSGKmLGf5Krei2BiNARIOzA1AwIAEPeQJMTfaAk2iSkKET8q2pmZklUWmzr3co1tzcFmKxgp0CpkiMrF19" +
            "7bgfGJnqVnyXLkgw0tLS6gwOjMTwMcylpVVVrbpMBgCQV7FN4ko7oiwjpDmnUCirPKSs4yTNH4GUaOujPVmAwRr5ACfq4LqBFRNP" +
            "N5GI61jHZiBN8ThRNzkZgsxqjWxeQziDwQISr+lDgL2rOsItlMBiBc8hMEgdTwG0BJwd7e0aoIWFRfpYMfuxsq1tXTYeNpKigZGF" +
            "QBn73YPe3j3kCxja2o/+jmE7Yk1NzVZ7R09IEthr5GgNTZbwifABiScFKOJPCH9UKnVtdXzhEm2FAhMsQIraBb4L7zIoiz+Rgmq1" +
            "oqxQBG8XoOmJhAYhQJHomvytaITmLulzAAZ1wisEiTsOHtIEwHSANgQ2aBxwWbLR0mfpCgwSYC0qihSub2zAkRXCjw47Hk/xLRyg" +
            "3GHAGSUbsUgF2Z2K6HFwCCji6R23bfP1eDQx5oRjURw7KxyJm0WycJub4j0TJEKaJrMuAxZwZEDCMT5RciDnQIpkaDD43qJo/tjx" +
            "Wyy+YxWB98hHck/qCg4Gz6UUx5HYKUJbgA4kLhGNHj9jF29X1EXOrFshLZrdeSpwIIXjHIAhhBI8taVLEEOFQiGVJQtYYiymETaj" +
            "kaTZ3NwarVYLw6VS/odIdrbRaJznLXHqRPHldb0r5zhR7y/b0m0nTj13uqureyhimBEr5MRMSYAVURNRC8I2XqNhnDUbXhEQQkhk" +
            "o16iGomUceQokqWz8WYdigAYBIYAIRLDe+LQ+TyncZEe7BxaXZhLaqFngVcj1spk/AIOTiaA8TAj184gl6Jk4liKgIj6WAArVYo0" +
            "CSHHYnHuhVU2u6nraEm1GKNjRyN9vRiVpbnY2fNnjM3NFekBNTdYwFMlAYZsl3O4Xq//JplMHnv51Ve63377H9o7OgYihaLrh2Mt" +
            "1tp6gQoDcWbtmW4EYi76a6JODpZJJMjzWQHwyf3TcwHTtZhVExUjoygWSgOqh8xIBRSxZpCvpDIFIFEIBEFVyg2VZb2pIQPjXuC7" +
            "iEQJWGLpJIlFNseTuiXCBhDOAoxwizyn4yh5H6kKE1yKJBWLVQVtwWkt1quvvNEahgk2NxYrkVjI+PDD3xqZzCZW3gGK+gUBpomL" +
            "FziP9vT1pU49dyq5Z8+eaDTaaqeqFq6/afh+UbE9g87UkAhplIw/1w0yShbg2ABjm1HIkpSqgajyp1XArTBrdBReMAQYhoHDzugD" +
            "3yUkksNdD59FUqGVikfiPAgGxTkUR1KDtUO+euQ8HxxatqibWrmUevDaSJOKVDLvvCiA7vo/4gTWZQ0L9ZTl886uHsc2G5JKNU6d" +
            "ej45MXGlDDB7wPt5Xr8twIhO/ZEyvLAwF/vjZ5/FOjp7Q52dw5FiEfMZaXXw5+A8ZpjOaqcLqRDv0hWCZPJtrJTjxNikUWCWK0Fn" +
            "ccsDIRc4OGQEMr90VtRI8rfCNbJeVKqUVFNzXJUh8K2tPMnvGCmEMG0hPdWann2pQouTlqEdNLgOpEmkmOQcLgTLnbod4aGgfYna" +
            "mVTateQ7JrZCVi+b2ajFoN7NjYXK2bOf55YWF7YBdMLz6oJFQYAR1rxO+b+lQsk7c+YMJtL3entHI8qPWS/94K12QGGRUWaZdSHA" +
            "EFXSJhS51z4DHBJyEohpnsGU6ayGQLpNtXRPg8I1D8sKIwSvLVC1Wla1QgOtks4LSB5rSRVNkCFyuprk0Q+ZdV3Pbo2CCzdEUvR9" +
            "EAyFhdTFvwpA25kH3RfxYcT7dpwI/TMwJFvuJx+/t+W7eXdp4Xbl7J8/XS4XshfCduhfyo2yYFETYKR6Yc4rsLK9tbHhfnbmzNPh" +
            "8MXmffufaTp24rTvOGk9uwFPiEcrBNjQ+huIN1yj/ZoEZrai1UxmcqffzKWQKKBwQ64bqE6jXqSzNteINoMSTpJcr+nIIn+DXHBJ" +
            "m13hC6knKFInV7Qv3LL7jZhvSY6HIA0BTD8tPIQPJFxUqlSou64TWYQCcE3en5wYr1y7+nm+Ws1k8rmtC4j7vzZU4wovCxbaKu3U" +
            "pFXqMo5V0/bWeso0cwe7ujbj2cyW19beguOVpBE6Lr4LzTfqVEPDjswQkmRw33Ywix4LbJUcMyNr0DIcWglOenCgqRpC0ki6RygA" +
            "91OdEKrwVmCaZXTaYYMPDJMHNZHwKGeRUJ+VSCFaUR+8NFSPTQBReE7SGvo+Mk3fygAi0pIhd1QulckSppBWiyXfTS+b2/A21hYq" +
            "Da80w5Lup9R+maJNNWfNU3KWQ7qPg+NOgPUUjVbyhay7trpWhw/8tjbZ9iI+ihTIDb0VB00cMR1EkgyT2EnWimxEVg9CJldq1kcw" +
            "2zIYGRhyw5did3e4gAcF+CDg5CnUVLJ0Ur9k58RCSdk1wWJtqAj/JAghoqxg2jJJ3JNnqrW6YjONzscsL63oCLuNdSiZRJZ5vVIh" +
            "y5MEfsqd59YUX9x17qS7QuD3HjKObZR+le5XstlsnW0WJccO+Z0dncySkGcwEDGVtVoZEa3q2ZUZR4uZEUIFB/ONH6OFnSkWRQoi" +
            "YQGKJjQxSz27RSwFgWUoUA5ZTxIw6roEgATgcA+gyPZLRahGiJXLOH5KOOAWucmhwwmIXNKlsolAFuRkrb+js134zV9ZXqxk89sY" +
            "Llf20azDslucpTN3j/uBkS8QJ3ed2Syy06DOal4ZC4TEpBFFcY7FiZOZRpWwQNVakc5Wd6RABEUsThzfIQVACc09uN48H5BoIDF8" +
            "lDFQj4GfY9ke20DYD5MAXMxcQ7xaZl1AqFE0GICl4ysBBbMbRW3SxFhJXH2RFG0MdoARs1zGF6qyKSm7XVLL7LIQSW9vT2NFXW9l" +
            "bbaUL2zV4MEy3VqnJ7LO9LXjQcBUMTobEOwGOZHaVmazsbG16qbTKTW2bw8zIzMOMKQHPHik3igyiCLAwBuAJpJjolLxWAdRcif6" +
            "36zB0bkYrR6BmgQAQ+AGaQy/BNkWiZEkaBQJEWCCosEBDJEeUR8HTmlmmbYDN7+FLF1IyBml0GlQvhfwymxKKmHtykXWSWZX1frK" +
            "turt6VOt6SRWb9Xb3prHILJ7yfcyjHV3i9q3AiNzuQ4zzmF5KpsbKw12MZXjyah/iG0XsTjJqR2JIQxkAHioHqlO5FG8XnkZxeCZ" +
            "GCY8CUCtSA95GpxACTpZItt5RniGvvl1uKpEgLfJhqIiyaQy/CX3A5U1NEszEVjBCM5ba0uT6mLmW5JIClIgXMTDelByWSrXWewv" +
            "qXKBXVu5CjsillGjotq3bx8RdkzNzN6sbazNYTcgSI9VSXaEUkQFvnaIjD/oQLzMSXyWFzbW15pvTlzOvfSDV5sGBrqNjs60Ks7m" +
            "lQ/riwvkCigUX/8UQHIoMoMSPQdxkUTF0QjKBPdUMcH1Gs/XJURg8NKySBhgiZUrFYqYXLiJ78QJFK+ajZ2aYOPsrmpOISWco6gO" +
            "nEvbATFoDkMnZCNAPldW25sFznW1tLiqZtg2EqIO2U+DpfavX72aW11bw79mI6NjTapwTCTmL45vAgad82fp4DJ2vmNpfqIycety" +
            "Y+/+o6H9B/appeVlSFfAEClhsHi8tifpSalfUp28ramMG3o2iacwkw67GrxITYMjW8pE7LVPgjGxkaYwz0QgYImExdoISPFYVK8w" +
            "kpOnDqZLwKAID4nXbYpPRXsSplQh2lymiLpUNbdMT91Ra6sr6uCB/WqErWqrK3caSwuzpXK5VCVMWSPZNt0oFIR4/+L4JmBoqr7I" +
            "SC+5jdLo4vJM7NLFP20fOnK0c9/YGPnTG6oyMws4AIOvUq4h0uh+OIpkSMQNZKIK0mECLf4RawZIYufZyyjhAyscHBJDCS9VVYw9" +
            "4P09adXZE1VRso4CjHjIOs6S5+RxEVLaEy6rCzpMuwSyQqyMlYFv4bOUAMhFLVfV5MQk6hdShw/uY6OjrS6e+yK7tDRfbeDUeG59" +
            "HMKe36lVav/aoef4a3e++rCFfR7H51jI57cq4zcuZtlSWh7s7/NPnDihWtpamGYGT9DoEQZUqnksQR5pEPONCyv8wUh8+EgGIiML" +
            "RF6a5IOIF/EXITafZLuZmF4sDTFTE9IRRTwcBiww24CBclKwYoIOxK9RweyLr1Ni16ck0jY2MqpASLEAKLJksr6+qcaYyLFRViXn" +
            "pmvXLp/LbW+s4dSxBdbzr+5snv5qxPdc/TVgYFY145mN8/VGpbS4OFn58xd/2K7Xiv6hQ/sV+3ZZ2ELgxOQagOAS91TypAzwerlW" +
            "3JOigdGzLHMeNCe7FDRoMuV8J7sfxGsVCZFF+iCNgHergaB+rZeAu/M5YBYB2kRqMaGbGYDZxqMtA0aGzZCTam5+AfPcro4fOwLo" +
            "hv/nLz7OzM7eLNWq5GB9j1+26E3TsuPhgYcW6Ad+I+3iKtFrZNfra9Qq7cV8zm/v7AgPDu8lNRcyttg4WMhDR0Taesj4HJ4kPAjU" +
            "9GoB8ytxlc7mMd+GToyL6MggkZ8dayJgJJpM9coPD6hEUpJaImECmvhMNA+xBN5yIHmGJLmoT1IV6+s5tn5saBVaX8+q6+OTADOt" +
            "YpGEeu7USRbZBv2JiYvF3//+n9eXVqZLDbc6Rf9+Tycn6IRsPXvg8deAkRckhyi5QNmuNVoq58Ooid83uCfc3TfsRCIxQzYNApi2" +
            "UobkIMFSm1CBSjgFYCQXI9vLxELpz4K5BkcERiJugEkY6uUfHgQgrJmOj3hGwNupRqcRqI+FMlwESyezVlfZNc6e4a3tgpaU69dv" +
            "q2tXJ1BnTx07ckSdOH6QrWaL1fff/39bV698kavVSlnm+T3SoV9Queyskhl64PFtwEjv6rAl9tVLM2/9Bfbdsupg9fUPhwf6Byzi" +
            "EmOLjYBldj7IKqAWMGa6ISuC+DUy4xLwidwITlqypD8aMKSImRdg4k1KvfIaEpMCQMyxBpF/gzyQ+Cu8wjsSaGayFfYM4/csrqNG" +
            "WUDZVjcBZXz8JimLKlKyj22ux9gUWm58/vl7uc8/e28rl1krIb/ncAHehXRn6I6kW77x+DZg5EVxJ8tMlSRaevmRQypL3EGq3Mab" +
            "dNIt7SadNsSJqpBfARJGL6/g45CCYChBASzJ6wVxkqgRKO1sXrQs1pqbPPXy64dQJZEYuEvUDnKWVQecXh3/FBn0+noeULYoG5Dt" +
            "tppfWFbj12+qmxO3CBhramzvGKA8TfjiuJcvfZb/+A+/3VxenMozaXdIT7yDZyephbtR9Dch8zDAyLuiH3l6zCjNvkIuH8llMj6q" +
            "ZPX3D4W6unvYQuMYkonLFbIMBNIlcsYkAgpyBgfxyxokSMIGIWVGCr8IxYjFMs0akgIwrx1WUcyqLNPIaoSsd1fZBCRLq9vbeczx" +
            "NnvsNllRzLDFI6+m7syyJn2NXV2T1GGyW/ygOnnyWRzBeGN8/Gz+w/ff2Zy6fTnjuTVx4v6DPn3K+S8CRhng/cc3+TH3Pye6uM2I" +
            "P4UJW32j8sb0ratCsCiBbRx76rnksyefsuPJmPH55wabkudVg+hW0gomYPBrI5At0nkW6/CALTvGNSECzqBOYyBhDdfROZN8DiWC" +
            "f+okriSXInmUbKZAhj+L4ybOmyzlFAFnTd2anFAbW+ssu6bU8ePHKEfwV0KNG5fPFT764N83b9y4tA3CG8zMZ+zU+rBSITjWdv7+" +
            "4f3l54eVGHlT+AZ311tnKSTGbLdnsxl7fXPdxS8w2zo77cGRUSvd0mEYqEiDxHYDCyUGRrhGe8k6hMAL8MioEZlLAFpzSYf6pEKs" +
            "khoe6SVuaiAZWdx5iZ3WNLkuL6/rfbxz88tsIVtQN8an9LYOSUUMDQ6ql158kY1BR/Ep641L5z7L/+HDf9+YmLhEwsXfQNK/wJN+" +
            "h3jsDv1HVB/ueBRgdmvMh8OJVVKS/E7GbctmN5y1lcV6rpR3k6m0vXfPPmfP4F4j3cR2d2a9UtnJ2WhwBCC0EgfNxduV/LAurELI" +
            "6kI7+RJZBl7G/MoPMhaJdeaQvqmpaXULdZmcnNHOWx7ylc3Pzz1/Sp0+/bwaHu7z19eWqp+d+SD7x49/t3FnejxHvmgd5/EzxPMd" +
            "t5a9RQDdyAMAAASZSURBVOcfGhQZqBiLxzkwLtEeqOfHyMPrhuUMxRKt4cHRQ/Hnnns1/cLJN5pTqV5zY31L3b49oS5eOsegbpFr" +
            "LWixw83BKEmeGKKVVUNSGcJJ8guUOGvXjaoAWiU1Cah40vhQpCWqevfC0MAYpvik2r9vjMRTCq930z9//kz2T3/6KDN1+0ohn1kt" +
            "YyuWaOAPyon9VlWzswxQXOVHOh4XGGlEpK2Dcgoz9Aa/Qjns2NF4a3tPZHTfqcSxp19tOXb0mRiBoJndzhiya3tudk7dmZkhCF1h" +
            "QGLkAIQ/6YRc78Y9gl6QTnBJcjuqq6sdqRhUQ8NDgDcIubZj4XzvxvULlS+//HB74sbZ/OrqbKVWLxR9r3ELUf2AKj+jLFIeGRTe" +
            "eWyJkXflEHAkaDqAU/YiRHqSBf+ucLwl2tE1FOkdGIseP/5s8/59h/gJQMpik7SJn2EQ3bLjM09qIM9ZFvPIzZKflerCLKXySziS" +
            "XPL7giaiaxb9WamUPBCL/16lVnQnb9+qXbt6PrNw53ZpeWmqXCxmKm6juE74cV6ZjU+BYpzKHmprPM898PguErNbofhscUo3e4KP" +
            "sH/xBZY8DuGhNofCiUhX50C4s2PY6eoZjg8N70sw404qleIHtJbhNTztA4nvK0lwrVrYOVlHwlGUX+1g8av+dmbTW1qeaywuzRUX" +
            "5qcL62tz9dW1+Uopm6k03HoOaZuA5b+AsIiBagv0BdJ6PEnhPX08CWCkIqlHTH+ScHgAMTrGDy2e4faQbceS7KWJwkERsvROc0sr" +
            "v5xtsdlpEGL/TYStJqFkMm21t3WHmpPN5jbLNcsrc42NzZVaJrtZzmxvlFmMd7OZTZfrei63Uak3ymW3Uc+jNvPkO87RNE6bidUp" +
            "yi/7xaMVC/qdjof1Y76tEekIjgvOE5lF6H9ROd41rvc2/Op+0uYj1Uopnd2aj5Esj7CnNwRSTiLRbPNbJefQgadi/a+/2ZpKREO5" +
            "TL1x/eqXW+PXzxe3ttaqxXKuhtSQuHarnl8vcWYVw51FHm6wp/d2w6vP0rQ4bQKI+FtP5HhSwOx2RgCSDq4BygZnItnaZfbn9PoN" +
            "v5+MHZbM68LMtNSqxUR2eyNVzOWajh8+EepoS6mWVJzgsNmPhK369uZKHmD4sae3CX/xwwh/FVO/hMrMw7xCqku49yIhj0WuvPdX" +
            "jycNzL2NBd6yeMyN6m02Vch+2jTjoHhcG90Y6mO+Vzu+tjafXFq+U3VsHxM/X93aWq2ytIpkqLPIwDmCzCWcOaRC/+9TJLP/RNTl" +
            "3s7ef/04Dt79dTzMZ0AKy5owlqLIbLszADRn2aFt8hXN61vLSSwLBFz2P/n0va2LF79cIWt4jmzdbz2v8jkB4BQWCwlkneYRHbWH" +
            "6dyDnnlS5Puguu+7R15BH7JlTR+03Zaw7eJRUj7/GIlEj5Nxa9ra3Mxhui/6dfdfdhbZ5QVUVNbMRVC+n+P7khhGw2YUfdw7uBI5" +
            "7cYm5naNxHoHuZ5wpVq5xsrnP5Mhuy89IF19JK9+p73HO/2NgdGdFvLcwsKswysO1+9QrlH0dgzOO8f3C8z/B9uIJiVWvfKzAAAA" +
            "AElFTkSuQmCC" },
        new[] { "", "Blue_Moon_Left_GrayScale",
            "iVBORw0KGgoAAAANSUhEUgAAAEYAAABGCAYAAABxLuKEAAAZVElEQVR4nO1c+XMUR5bOrKMv9albQOtAgJDAIAlbxmDw2MYY2xMQ" +
            "MxET89P+Y/MP7GysIyZmZxyeDePxgAEZZAlJHBKWAAGiJSGp1d3qu6syN75yPSZd0zLnGO/sZkRGH6quyvzyve8d+VKM/X/7WTfO" +
            "GPMzxlrdV3x+pU171QNg34PQYBjGIcMw/s0wjGF8ftXgGK/y4ez7yUc454eklL8WQvQahpHUdd1v2/YkYyzHGBP/14DRGWMJzvmQ" +
            "YRino9HoUE9PT/zevXvhbDbLpZSGEOIqY2yDMSbd/i8JjI8xFmOMNTLGorquR6WUO3RdP9zc3Pzae++913H48OHIpUuXgn/729/4" +
            "2tqaJqVskVLed8HJuL3k3k/+bwSGu91kjDW5pIq+gzG2jXPeKoQAQPFQKNT41ltvtfzmN79p7u3tDXV0dPiLxaL4+uuvh9Pp9HbG" +
            "2Apj7BFjbIkx9tB9xXdrjLGqq2ry5w4Md1UkyBhr1nW9UwixV0q5lzGWNAwjYhhGQNM0n6Zphq7rRkdHh29oaCja3d0damxsNHbu" +
            "3Bk8cOBA+MaNG5VKpRKQUm4XQlQtyyrbtp2XUqYYYzOGYcxalnXfBa3AGLNeJkAvExjdBaSFMbYL3GHb9pCu662maYYCgYCvpaXF" +
            "197e7mtsbNSCwSD3+Xx6PB73xWIxqBkTQjDOOWtoaDCPHTsWyefzoWq1Kjc2NuylpaXa2tpatVwub6vVagO2ba9pmjYthJhgjM25" +
            "UgSA7JcB0MswiVxRmd2c8xHG2Iiu69tM0/Q3Nzf7e3p6/Mlk0hgYGGjYu3dvQ2dnpy8SicBV4LZtM03TuKZpmmVh0ZkEGD6fzyHc" +
            "fD7PlpaWqjdu3CjOzs4WFhcXa3fv3q2urq6WLMuqVKvVR1LKccbYN4yxW66KVV7Umr0oMNyVkk7G2Juc83c4531+v9/f1tbm37Nn" +
            "T2BwcDD8zjvvxAYGBny6rmv5fJ5jsoVCgRWLRVar1RgAAUC5XM6RGJ/Px8LhMCTHeY3FYniVlmWJ27dv1y5evLg5NjaWm5+fr6RS" +
            "KahcRQhxhzH2taZpo5Zl3WWM5V8EnBcFJsoY288YO8U5P6zremM8Hjf27dsXeu+99+K//OUvEx0dHQaAWFlZYXfu3GGLi4vs0aNH" +
            "bHl52ekABw1gABQABKA0TWPRaJS1t7ez7u5u1tvby7Zv3862bdvGEokEW1tbs7/44ovM2bNnM1NTU6V0Og0eykkpx6SUfxFCTCqm" +
            "/icFplnX9aNSyg8ZY/2BQCDS19fX8MEHH8ROnDgR3717d6BYLPJr166xW7dusbm5OQcITD4SiTg9FAo53TAMB4iZmRmojSNF+Kzr" +
            "uvMK0ILBIGtsbGQ7d+5ku3fvZq+99hpramqSDx8+rJw9ezb3+eefZ27evFksFot527a/Y4ydFUKcc62Y/KmAaWeMndB1/X3OeW9j" +
            "Y2P06NGjkdOnTzcODQ2FdV3Xr127xqemptj8/DyrVCqstbWVdXR0OBLQ3NzsTDIejzsTBjAA43e/+x0DkKVSiUn597kQSKZpOtcC" +
            "1J6eHjY4OMhef/11qeu6mJycLHz22WeZ8+fP51KpVM6yrHuc83OQHsbYg2dVq+exSq2GYXwgpTzJGOtJJpOxU6dOQW3inZ2dweXl" +
            "ZX1iYoJNTk4yqBAmsGfPHtbV1eUAA87w+/2PJwkJwsTBOfgeEgQgAQx1WCt0gIfroX7pdJrdv3+fLSws8KGhIX1gYCDc3NwM82/+" +
            "6U9/0ufn5znn3DAMQyuVSn9mjC0+i+QYzyhdcV3Xj3POT3DOe7q7uxOnT59OfPTRR/FEIuGfnp7WLl++7KgDJOLIkSOsr6/P4QUA" +
            "AjBo9dWOyUJK8B5SBMAADnq5XHZ4R5UggER/29jYADjs7bff1gYHB4OnT5+GK6D/4Q9/4FBhy7J+wRgrM8Y+Y4ytu+b8pQHDGWNh" +
            "wzCGhBAfQn2SyWT8zJkzDiiRSCQwNTXFR0dH2ebmJtu7dy974403HMIkQDB5dLWRRJDU4BWgoFer1ceSQqDQK75DgwQBGIAKoKrV" +
            "Kj906JD/5MmTMbgAn376qcNvnPP3pZRpWC3GWPZpwHkaYDhjLACnTQjxMed8b2tra/Sjjz5KQIUaGhoCk5OT/MqVK87gRkZGHFCg" +
            "OgDEuUEdQFyf5TFg+A6SgYlCrXAvXEMgqL/1fsa1t2/fdq6XUvKRkRHf+++/H7MsS/7+978XCwsLO4UQpxhjadda5Z+kVk8DjMEY" +
            "6+Ccv6tp2uuRSCSMh37yySfxWCwWGB8fd0DB5A4fPuyoDwiWwCCpeIwy548lQZ00JASAZDKZH5DvVvepB87du3dJ8vgbb7xhnjx5" +
            "MrqxsWF9+umn9vr6+gHbtpcNw1i3LOu26wQ+NzCa66sc5JwfM00zcuDAgYYzZ87Ed+zYERgbG3PUB9wAUCApsD74TO69d0IqqVKH" +
            "pGBiAATqoaqPKlFbNfob7gFfyRm4pvE333zT//HHH8cXFxcrX375pVUsFg9LKe9wztNSytUfU6knZfB8CP4YY29rmrattbXVf+rU" +
            "qcY9e/aE5+fntQsXLjgTASDoMMNoJAk0wXrdHfzjz5AY4hWvtKj3+bGG6zEeWKvz58+z6elp3tPTEzhz5kxjV1dX0DCMZiklfK9e" +
            "lx748wDDYYVcaXmtoaHBNzIyEj5+/Hg0l8tpRLRDQ0MOKE1NCJX+3n5MStTv6D34weWIx2TsvV89YEiiqANEWCuAc+nSJTiV2pEj" +
            "RyJvv/12DMEqQhYEuG5s91zAGG7+5LBhGNGurq4ApKWpqckYHx93HLddu3axQ4cOOZJCPonX/6hHll4JoDAAEqNaKJW0VZWqB5L6" +
            "d9wLagkzDp8KAeonn3yS2L17d9Dn84UR5HLOu12NeGZg4oyxAU3Tdkaj0cDBgwdDx44dCy8uLvKxsTHH34CkJJNJh1PI18Ck6b1X" +
            "Krzm1/tZBUP9jkIDL9d4F8GZkHsdwIETCMMAkz08PBwYGRmJNjU1BXVdR27oQCgUan5mYDjnsEQHfD5fpLOzM3Ds2LFGEBrcfHi0" +
            "+/btc0wy4pgfA0GdfL2JeF1/dcIqWATO06gmgQtwEJ99++23zpgR5SMFgvyQEOJAqVTavhUGWwETklKCdLuDwaC/t7fXD8QfPnzo" +
            "xDLwauHqIy2grp46QK+6bGWd1LbVZNX7ec13vftSg+Rms1mGxbx37x68cB9SIdFoFHtXHZqm9WiaBmeQ/UPfAphmzvkuwzASra2t" +
            "UKNwJBLRr1+/7qQMAApSAOTA1ZuYd4L1AHmSGm113yc11Q2AlUKIAnDANYODg5H29na/pmlRzvluwzDavNKNXg8Y7iaue0zTDG7b" +
            "ts3ct29fAxJM3333nSMlIF1EuBT71JOSH+s0eAxc5SPVElFM5SVdFTgVVBoLqR063QdWanp6Gjkc1t/fH2hvbzcxNylllxACc/3+" +
            "YqVpW1ijFsZYm2EYvubmZh3grK6uOm43zDKcOAxEHYAKjgpQvdVAw+/BT5SLUaUP3yPSpuRVPWlRJQz3wIIhhUHAUHxGY4OFAt+0" +
            "tLToSMAjBw2TLaVsdX2aJwLTAFXCDmEoFPK1tbUFkLjGTRHHwN1HZo2CPa+/oa5kvUaSAoACgYCTZiCAMCF8B4uH4JOu90piPalR" +
            "TTxAAbC4H/0GaVP4NpxzraurK5RIJHwul7a63v2PAsNdx6dd07RAIpEwk8kkMvUaiBcPRE4FEyFR30pavLGQeg35LHjFvbDalKUD" +
            "6ACH8i+qqpGP410M3AdxFlSGVJIWjhrug7Tq5uamlkwmgy0tLQbmCFXinDd6nT01VuLuTuFextgeTdNC8XhcRxgAfoHEYNDk9tMg" +
            "1RUlMOo5Z9TUVcTEAQK6qlKYILozQHdyBLIaJhDglEzHd3S9CiA9DxwDs51IJPSGhgaNc+5HXgmZA3czDykJqQLj5FtA2pqmfRAO" +
            "h/f4/f4gLFEoFNKQMYMoQuyRsaeHql4qEanD6J5Bqflbb4fI07Xq7/EsAEaqp06ervHmalSpUheBAEUIA8BN09QATCKRCJbL5Z5C" +
            "ofC+ZVkAZZxSEoYLSsgwDIDy66ampqG33nqrPZlMQsx06CTEHi42VhNiT6tGiSUMAA/E4MmSeIlSBYOuoTBCVTf1epIMNRYiKaU8" +
            "8Q94wOUXGpOq6mjwafCbaDTKkaxPJpPm4uJiaHR0FHvleBaibWzgFQEMTNf+Wq3220QicfDdd9/t+NWvftUC/yWXy8lAIKBT4oge" +
            "qE6arBOpEg2cBgRQ1RwuqQyJPdQTUkPWhIJAiDx+W88XIjWCBKnqpXJLvRCC5hGNRvUTJ040YezLy8tlwzD42bNnebHo4FGr1WoT" +
            "eBOxbfsI9Gz79u2x119/HQFjMBQKGbAMtVqNI+bAYOG7qJaBBkLgUMZtKw+VYhgSc+/vKM9LE1bjLhWcrbxdkDeZaVI/VQrpfqZp" +
            "8tbWVhOEH4lEkLeJzszMlG7dutUrpXwLW74AJq/r+gWQUCqVCo2NjYV27Njhg8Rg1Xw+nymlBFE91nfvwPAAcALxjLvt+g+OmQoa" +
            "gQLAIeLgMYACHiDQiFPqgeAlYXWB6Hs1jaFyX6lUkplMpgpJXVlZKY+OjuYePHiwYds2tngvABMAU63VajcNw/iPzc1Nce7cOQxQ" +
            "IEMHjjl+/HgLeAYPxUMweICgrh4GhdWiLJzKDfWIkUBTt2kBAlSHrFG9BHo9j1flFvKHSM28gSrGjetyuRx2MdPlctleXFwsj42N" +
            "LRWLRXDLfzLGbgIT3AW/KlqWNY1NGGx9njt37lAgEIjv2bMHqUwBSwR0MXBMBLxAkuHdLSRV2ErciV8IDFyP70jFVOvmde62AofM" +
            "vBqiqIkvasRlm5ubcm5urnL16tVcpVLJZLPZCdu2/8gYmwYWZJWc50B8hBBTQohIOp2O6bo+0NbWFtrY2BDgFoCRSqUc7xdhAVYW" +
            "k6OVJdMLgGjSxBU0AS9Q6qpiEqp6qBanHgHTZ/yGnkvWjoJH9flo4Ez8HUYFUrO+vl6u1WoLjLHzjLEpdfdAdSGlECIrhLglpbwt" +
            "pSwXCgWxvr5eMwxDwrGD6GNzHqAQw3sDOTwc/gcNnPwOlX/IJ1G5xxtQ1gtMVbWkzwAEz/MWBXhVCR2hBl5Rb1MoFDDfipQS27e3" +
            "VefO4awfQPr9HzY0TUMRTjmbzdYePXpUMk0z3NbWxgEEQnjwCHQZrwCCfA68Qp0wMFqxrdKb6oDV3UmVl1QOqRd/YSHIESSCJelT" +
            "LSTdA8EvFjmVSlWz2awtpaxwzlfdzTjxpO2TPC7mnBfy+XxteXm5ZNu2iMfjDgEDGFgRAADJAViqOmEgRM4ABuCpMVS9fSKsNtXE" +
            "eDfnvECiEa9hDADF6wXTwhDH4Hpc29bWhvfi4cOHhWw2W5VSljDXUCiEsln2JGAqQgiUca0hi5fNZq21tTUrGo0aSE4hUQWugViC" +
            "iF2T/liUiQgJHAyKAjziEa8ZJzWiIFA1sV4PGvcDp1BHU0EnfqH9Kfodxg5uzOVyYnV1tVIqlQBMhnO+UsAAnyLtIHVdx2bUfRQE" +
            "ptPp2sLCQikSiUjsScPPePDggfOK+AkdE1IHofINinxg1bCy5GOog4elo8IiuOVknbxShd+S5UOntIJXoohjyF0g/wbFBTAiCwsL" +
            "qOWzarVaWUq5KIR4VG/jTasX2AkhVjVNm7dtexPozszMbEopJco5cHMkrJCGIL8FgHu9TPKKAU5LS4uTxwFIVA+j8gYmg3sAKFp5" +
            "4h5MivI2VH5GSS2v1aGIXbWK+A4WFelY8Mvs7Ozm8vJyVQhRwBzdosZ/aKi+rvd9TgiBwpulfD7feu/evfLc3Fx17969gf7+fifr" +
            "jowYyAyDhtRgwqT7qjOH++N7SA1ABQC4HmpIcRSVlpEvQr8n1YGkUHBIqkPetSoxVBqiSh1+gwXt7OyEVNp37tyB5pSklJAU7Oem" +
            "6wJT70v2vXVCfmJSCLErlUoFr1y5ku7r69uGMi9stkFqIAl4ME2eMmdeC6JKAKUgyRRjIgAJAAM4VWpo0vR78m3UaJvuQ8kq3ItU" +
            "EGOClGLMeO4XX3yRQ2maEALu+Q0hBEz131F8yg23NOccP17M5XJQp/zs7Gyxq6tLHjhwwOEF7BogXQgrBX5AXthbJuZtJEkYNIUS" +
            "EHWAAlApMlZTlV5Lpfo/BAqeCwlUnwP1Ay9CypeXl61r165l1tfXS5VK5ZEQ4ppbPM2eFZiKrusLuq6PSymLS0tL5YsXL2bK5bJD" +
            "wmB47NWgoJAyY7BYKONQnTfVF/E2NaAkq+a91mvBvH8HKJA6AEM8h4577tixg2ERdV2Xly5dyszPzxfL5TKkZdItmqZzCc9UBiJq" +
            "tdqaYRjjQoh9uVxucGJiItvf398wPDwcGR4eRs2uo1ZUeUmA4BWbcl7L4fVgVXXx7iTUA8TboFpUTaUWGQFkgPLmm2+izE2iePrC" +
            "hQsb6XQanu49lLy6pGs/b31MGUU2uq5ftCyrM5VKGefPn0+3trYau3btCpVKJWcfe3Z21hF9iCwGRyUdcKhoS4MAUF/R1I14b+6l" +
            "XiCqpj/AJ94aPSwQFgVbyP39/UgvoGA6c+fOnVKtVoN1HXUryOG7yOcFxna55luQcK1We+/69es6dvI+/PBDlMD7UMuL6gfwDSYH" +
            "ogPhUa0LVI6S3QSEt9WTJu+rChCe401qoRHZ7t+/3wGmWq3a4+Pjm1NTU9lSqVRCmRnn/LLLLfaLlppVccpD07SzUsptuVyuf3R0" +
            "1IjFYubRo0dj/f39JnYRbty44WyDItsHDkKlJkQdxAwvGeYaKqduzqvAeN/Xkxx164UkRTXreMbAwAAqGyCp1sTExObXX3+9vrKy" +
            "gswByugxBwSMSPrIFwVGQuyEENc1TfuLlDKcSqX4uXPnNL/fz4eHh2PDw8MG3mPD/+bNmw4REzggZqwiJAciDieN/BKyPGoE7t1c" +
            "IzDo76RyahyE+yD6R7U4QIlEIvb169cLf/3rX9Pz8/NZ27ZXNE37Qggx7kbR4mWVswpE3UKI85xzbMidRK3bV1995RzYGhkZiRw9" +
            "etSMxWL84sWLjvOHvA28TfAMBg2AIDno5MtQRg3gkARAPbx7Rt78jro9AoKHVw1AUN1lmqY9NTWV//LLL9dnZmY2LMtCeHNR1/Uv" +
            "4dG/7DpfNIz2kWmanwshkHD5xdzcHI7V4BiNQEJ5//79vlAoxK9eveo4gHgFEPCQEcRhAuTSAxi8pxgKQNKpFBUYdUeTnESKgSCJ" +
            "KFxCAVNfX58sFov2lStXNiEps7OzGQDBOR/1+Xz/VS6XF58WlOcpmZfVavUBHiSEACjvAIBCoWCvrKxUjh49moC1SiaTHCqFsnk4" +
            "gPBv8Ap1wmTgzBHnEEDgJoCjJr+8jVKokBKAjTI3qGxzczNyLJVLly7lLl++vHH//v1N27ZBsBc1TftjuVyeexZQXuSQhWaaJk6a" +
            "4TjOB7qudzc0NPi7u7sbjh8/ngBAiURCgycMUw5SBoCQCPJ2ISkUIKK7B7Ye8wmlKNTCAfwOp0/AJbA6CEmQprx8+XL2m2++yXz3" +
            "3Xf5TCYD65PinH/FGPszDlts5fb/M4BBg+fWqmkaDnCd5JzvN02zAdsufX194ZGRkcShQ4dC2GHI5XIc0TjSFfCWAQDSFhRjEQHD" +
            "2nh3MkHWUEGUtSEQxHuop9/vF9PT06XR0VEcx0EWoFwqlQo4kqPr+lnTNC+Wy+WHzwPKyzjIpePstK7r/agFllLiyF97IBBAwVGg" +
            "t7c3ODAwEO/r6wuEw2Ed+1Oo96cIm/LGkAgQKwgagEC1oGreGMrn84l8Pm8/ePCgcu3atezt27cLqVSqnM/ncZAUxDpu2zYS2zfc" +
            "AxU/3MP9CYFB09yamg7G2GuMsSOc832maeLocKClpcWPCqaurq6G7u7u8Pbt281oNKphW9S2bWzkcUqeVyoV7h7ikm4gKYQQEvtd" +
            "OAuJlMH9+/fzSDRho6xUKsEzx9kkeLKjmqZNWpa1qJyqfe72sv5/AneJPOqejzyIcweopUWtm8/nQ+WEU2/T2Nioh8NhA6dnE4lE" +
            "IBKJmDguCPBisZi+vr5up1Kp2urqajWdTpcymUylUChYmUxG4BRtNput1Go1BH+bOKAlpfxWSjlt2/Zd98A6QuwnF+r9RMeLpSu2" +
            "aXfAD6WU14UQu3Hu2rbtncVisXF1dRWcEzBN0xcMBk0ABA963759UL0mlGYgxzwzM5OempoqAJxisVjDuWtsdQghilLKDQSChmHg" +
            "7PUc5/xeqVRKK4fTf5YH0qU7QBz5xTFf7E9N4VA5ziTYtr0N1VqWZSXK5XJ4Y2Mjtrm5GRkcHIT08HA4zGHSg8GgvbGxUchkMgBh" +
            "Hd2NhlOapkFKHtq2nerv70cq4YVU5lX8bwfhnmJFn6P/6+CWdcVcTjpoWdbgo0ePovBDfD6ftrS0VEGv1WobbnrgWwDiSiO875em" +
            "Lj+Hf3pRcw+KY0uG/s0BSvIXkE+ZmJjAvzOABxsdHR3Njo+PL+dyOWyyf8Y5h8Rt/rOB+Dn8mxTpWgyoB4K6WiaTQZ5n8ObNm+CV" +
            "XLVavco5/yNI9VWA8qr/f4zErqdlWZOGYQj3BP9uxtisaZr/blnW9Sclk/6V/+OQVEpQuGVZJ0zT/O9arQZQnHKMVzWy/wEA5e24" +
            "1ZuSjQAAAABJRU5ErkJggg==" },
        new[] { "moon_new", "Red_Moon_1",
            "iVBORw0KGgoAAAANSUhEUgAAAEYAAABGCAYAAABxLuKEAAAACXBIWXMAADXUAAA11AFeZeUIAAAftElEQVR4Ae1895cVR5bmTfe8" +
            "L+8NVUUBonACZEAOkNTdMjOtmd6ZM3/gnj1z9pze7p5uaRBCBgkEBRIIAQVlKG+e9++l3e9mvixeFQXCtXp/2CjipY2IG19cFzci" +
            "Ifr/aUcEpB3v/vo3BTTpRW5B1pFN5H9o+n8BGAYlSDIdxvF3JAEYk3I4Z4A48XM32zd+jZ9/NDAiOhkhWT4qWvSvlkBHREHsskyr" +
            "iPsMjopsIbvJBcg9uvdf+PEfBQx3TEZO4HBUkpSPo/HEofE9+zpqlXpMU7W4ZYklSBSDU2/0eicw3Ht8fKHp1wKGCXd1SC/Oh5F3" +
            "SyS9LCvKmbb23oOn3/+g63e/+yjh8/m9qdW1cL1aiwkWefEv7CFf2CAJQOoGynHmtB0MFyTn6XP+8qj9PZJLpILKoVCVDiKtHec9" +
            "yN3IHZChOI6xUCDUcvz1E23/8of/aBseGvL39w5464WyeeHr84cz+VyPSNa6LuobommtmuRdJpJWwUnrRLU0yjM3uYraFTlu2z3H" +
            "6bOlFw0ME8Vc6EduReUDOom7RZHGTVPqEyQhLImyT5REryxIsldRpM6uXs/Bgy+H+waG/eFoQu7vG/YfPHA4dPfOnbpqWF7N1LoN" +
            "Q1d13aoLplkUBGPFNM0pmbx3ANqCSn6AlK+gvWZrxnRwemaAXiQwNiA+ojaL5BFDNA9ZJh2SBLFdlJWAT1E8oXDcm2hpV1piLVI0" +
            "HBGikYjY2tHhjUTiHk3TSVU1CItJwXDM8/qJdyIbmbSeL+asTDplpDMprVjItdTr1W5NU/fqppUhy7whUema5PHcCwQCa7lczgXI" +
            "BeSZucdF1sH32X65jobI0KhM4jFZEI5ZktgtiLI3HI16u7r6kHuV3v6R4PDgWHCgb0DpaGsTw9GwIHpk0gVLEARRFFATylpAx9I1" +
            "wyqUCtbGxhotLSyoC4v3K8srC+XlpUVtcfG+Wijma2q9WjcMa0MU5auiKH0vy8ZUrVZLgp5mEeNeuUDx+ROl5wWGy0NsPP0kGcfJ" +
            "sN6UBGG34vV4o7GEd2Bg2Ld3777Q4YMvRyf2HvC0hlpFs2YIlUKZCpUi5dQSpcsZyuVzVFdVgqiQ4vFQwB8kX8BHfuRgMEDRSJRC" +
            "oZCFTpu3bt3Srl6dLN65c6cwOztVz2SyddMwVPR81rL0byTJvKhpoTmibBm0sf5xQXGPvwowEYzxSySK75NlvSJKQiIYCsnDw6OB" +
            "46+9Fjv99qn4S+N7ZbFiUH5xg1bu3qel6XmavjtNU/PTNJtfplQ1RzWtRoZpwMw442ShL7JXpkg8Qt29vTQ6Okbj4xO0Z3w/dXf1" +
            "UyAQotmZWfPc52dzk1cvZWdn71ULpQz0UK0AHCaJxM+gcn4AAtkGCi4o7vEXwXkejmmFnn0dbPyeJYh7fB5vuK+3L3ji9RPRk2++" +
            "FXtpfI+PKnVh/uZduv/zFN396RYt3p+ncqVCRQCRrhcob5bA8waG1QSzmSQ2AcM9sGC6IGMEP4f8/jD19g7SxP5DNDFxiI4dOUYw" +
            "7dbM7N36hQvnC19fOJ+bm5uuqFq9jCL3kM8ahvEVqlnjqhoZh00O4vNHpmcFphPic1qS5FNoZ1coFIkcnjgS/u277ydeOXo85Fe8" +
            "0p3rN4T5azdp5toNSm9sULFeoZxWBhhV5BqVzDppAMWh+OGBtOAGP+iCAKYUyaN4yePxUSLRQgcnDtPLR16mEydOgMFM88rk5fKn" +
            "Z/+a++GHa4VCMVewLHPBsuSvTLMO7qEF5KcC51kcPPgj0rsYy/dEUdnVkuiIvXXyncQfPvqXliN7DwTrqYJ86exXwsW/naO567ep" +
            "kExTjvWJUaasWQFvV6kk1kkVmFNALWtcN9scw2O103hZZJoaaeC2ciVPK2tLtLAwS5lsRohEw+Lo2IgyMDjoQV1SMpmiSrnmgx5v" +
            "tSyDDQNzDU8z3LRTA+4z+/g0wHBl7JS9DcJ/IwjycEdnX/zd0x8k/un9jxODrT3+xVv3pO8+PU+3vr9KG/NLVIPYlPSaAwg4JWdV" +
            "qYLpjy6YAITb5x/IC8sMn9s3+Z79EEc3YbBhrDjbf1DSmlanQqFAS0uLtLK8DE7yCiMjo3Jf/4BHlBQpnc1ZpVLZg6rjkgT30DRX" +
            "UFsV2WXP7Y24jdnHJwWGKwkhH0H+J0HyjLW398bOnPmg5XfvfhjrCSZ8c5M/iZc/O09z0CXVTI4MEF4W6pSCHslaFSpAfKoWCw/4" +
            "xCUNQMBSOxkVu5BsHsFJLjO5ihmv2RhZlkUGZggVgL+2sU4b4BKf3y8MDe+Senr7FFGSxVQmC3BKmIoYcTRZICu0gXnp9okpV/lQ" +
            "ehJgmE74bTSG/AnIOtjS1hl95+3fJD5876NYd6jVN3flhvDj2a9oZWqatGKRYD2pJmiUphKlqGzrk7qlbwOFO+h0V0An2X2xmQKN" +
            "uMA4jLN5BcPH/MVlnD+8SiZuqppK2WyOsrkcTLwNjtjd06fAQxZWlpeMSq3itwwjQpYOkTIzKKYh8/Bw5TumJwGGZbQHyu83YPi3" +
            "fYFg5NXX3or/8we/T/RHO/z3J28KP577htan58iq1kjX6xAXiI9VpgxyAUpWBSgW97opud3demwAhfdcim2O4XK2mPF9FxSnJP9y" +
            "zbqhU76Qpxwyc87wyIjY3d0tFwp5a3Vl2VDr9RgJMhwlcQkjB7OOcXKS21Tj0jn8EjAs/DEPScdFkj8SZE/77j0vhf7w+39v29M/" +
            "GliYvClehZJdvTtDZr0OAjWqQWQYlKRVAu/WqG6x8DBHbGnX7viDrrnPtr7kPHdBcoBlgrYneM32SxrAyWazUMhZOIRBYff4bqm1" +
            "NSGvrq5p6WQKesaKiyalLcuDiajG04eto9VU8S8B41VI2SWS9KEseffFYm3+Dz/6pO2dE29HMjNL4uU//zet3pwio1IG/BrUqkpF" +
            "6JMUQMlAz4F/nGHZ2l+7+Qed3uFhE4HuKb+FSQMpskISTDdMNAm49sBTZlNuK2UMAuablGdwchlKtLQI+/bvl2Dmpbm5hVqlVFYM" +
            "w1TYlIPHUqiyOUroNmUfHwcMaAm2ChK9Dj/0dMAfiUxMHIt+8sm/t/p1Uf7+z2dp/up1sqBTMLmhOnRKUagBkAqGpArNotutPmpI" +
            "nhoYsByDEIvFKBIMEaYBcPr81NbaYgtXHcrehPfMrGgYoAUWq1ZXaffYHmH32F7P6vKGvra6Vtd1LWBZWg5mfBEIsEjtSOLjgAGz" +
            "0Jhlih9hcjzY37cr9PHHn3Ts3zPhu/HlReHW+QtU30iRCCIM0aCaZFBOrNEGxCgPf1Zl08q937FZRzwccPj3CRJekyWJ4gBmZNcI" +
            "AGmlzo5OCgGkQj5PlWrV9p7Z+hM4iRU1z9ZDoSgdOnBUUGSfMj19r5LNrgPTmleSpDkoZ/ZvXK7ZQoSIkjDEO+YYImx7wafDnoDf" +
            "NzI2Hjjz9plQbnld+PniFaoks/akjyPXLDCaqFPV5hqV6hBk2zXZ0tTTXTCezTNABljVNMryhBP6bGx0lHoATAViXCqXwEG6bdXs" +
            "QiZP0HVKJtfoqy+/oLt379LJk2/4RkbGI5hG+OFU9uq6uR9NtCG7I+MebUJFKiG0unPuQoBoAgGlcHdXt+/oq0cTAUyd576/QqmZ" +
            "WdJVsC6oZa4wwR2aCWBgkTSws2U7bWDGhiWxW9r2wx23O2+X5zq2Zi7anLm4bdjQacw4EQ0TyQvR8kLniDabOBEyDwopyHDpSAOA" +
            "K8v36fvvvyFNNejkiVPRwcExr8/rD0ItMTAcTURLDydmvJ1SADf7QPmgF9UMDAx6Dx2c8KUWFun+jzeIylW7Nkwe8YoAOk2qQ6RU" +
            "jBKPGLx9cBPg4Z49JjEwj00uOI2XwP4UwcwaE1a6c/s23b5zh2QR4hWOkBcTTUVAXA9HjwgFDbDg7WLMC3Tx4jc0OztDByYOeYYG" +
            "R3xej98LB5FBGUKO7kTDo4DBzFkcASHxlpZW397x8VDMH5Kmb/5MKzPwV3T4R2iULQNbAxWiVDFhk+DZcoV+S8JCEasoxy/ZqeEn" +
            "ucccYmd+GSAhJIpmTZq7P0dT0/fo3uw0zS8uQL+w5cUr0C0C3kHMC+4BuAbZ0HVanL9P165exiqNII6NjkXa2jq8suxDyEQcRTHE" +
            "o+1x5io2007A8DBjokhDmCT629rbld27xoJUUYW5W1OkVqpkaTCL4A4eEfY82VepwlxrYBf2TAOSlxIKRlbEnK7xt9li0wkT35yb" +
            "Htmnm8A0AOIpADtxq8l1yhbzlIduSWczVIKe0WCldIgxcy2LNUucCJPK8sh66MrVS/BxUjS6e8zX2toBPS6zNz+AzH11ceC+22mn" +
            "mC/fY6XUoSiyB9pfGsDco5LK08LUDEBhcXHEhGthaVEBSA3co4F7DHTWo3gorASowhxkqXiHrYTDXXarjR8GZUuyL9GjBhBMrfuG" +
            "LbLofAX6hbnUTTVwBCf3Hptxuz27JNrFMw6C/XzrOuZUSwS1ILa3d3lkGUSShRUMGxgO3kPZPkguUg/u8HIpIvwYyrA/EPS0t3f6" +
            "Qr6gkF3ZoOwqwqk6uAJoQA/bVLPiBe/YoPAExAAlPGpVzF+YKB411g0IaNm809zQw+cPOsyAMHFu5i7anUR7zYrawDVn956BgmzN" +
            "7IwCXAZPKZNZp/n5GdAjit1dPYFIJOqBx8y6lDkmjLwlbQeG6WkBNZ2QV184GlFa2zqClmqI6aU1smoqtL1D7ANCgZUNDhMDmQYZ" +
            "ZYQa0vUiqWBp5igbQ26Ja29KPENuzk2PGuP9UBH7Faezbqd3Pm5CygTYyaD789OI05TFjs5uXyyWgN4WMfO2geFwivui/XazKPED" +
            "1tDj6OGYKAuBYCgiJRJtXqNuCPm1JKbYMkkIFjEoPCKcGAiejXFmGpho1jUmJo4mRM7k2AuG0wUAj+1zPm5PzZLldp7f4baar7d2" +
            "YXst7jVKsJe3WVKgldVlqsLNaEm0y3D8MMOQfZZoDEGhsxLmeE2+UcBeP8a53VQIavsgGP5MMBgc83j8/lg0IaESEaqCiqkcKeg9" +
            "Ft/RFEs8Jx5xx8FziAdbAAhWyAwVH+13G8DYRfDDuoWBeig13WKQWSzdZLfoNOr01T1/8IJ7hqPTvn3Dfg/twWKtIcRaRgQgEouL" +
            "8UQrcsJXq5aHyuXiKcSHGZRJZNY1FnMMFw0AooOSIP2+va3j0KuvnejEOpBP1WUpHG4RwCRUK1RI0F1AuCgLDgiAGDEZdh/sH5zb" +
            "irZxj5/tAMLO4DzorV3ng0vU8iDxbbvKpudNp86LoIuT84unGIxiuUx1WLZYLCqM7d7nGxruU1YW7wcvXboopDNJWFqYV9KvoliF" +
            "gWGH4yUM8P8IRsIHTpw83fV7hBU6O3t9uUKV/J6ArC9swORVwQFYWufWkLjBTWJw8ViPpUGkXdD9cSh2r37xuB1Iu+2nqQMFyuxq" +
            "wKol4m3S6dMftPgUgTbWl2teT1Q4d+5TzMiTkqIomHlo1xiYMJTCa4ghjwwMjESPHz8ZGegf9QeDMTkQ0BG3rQo5VMZLqI5P0ugD" +
            "U9YAhOMhHNVnfmLu4DOH5gZ0bgcal3YN7rn7rFGte3C57CGT7r7wDEcsrdim2+f3CeFgn+IFMFjME44d2wjfvn2zksmld8Hav4qq" +
            "7zEwLFMX0LmhtZWVwOVL3wd6Ogc9HZ39vkKpQjD4sPfsUELx4s+xOw2IwJ62l8kzRruD/GMLGI6OfmkghOuHucp+s9kuNkByQbEL" +
            "cbmGVnYGwL37qCNXgsxKqplTMWDsCescJy5XrVIxqQawqJfaWKld/v5SYXllJQu/egorERdQQYmB4eDwLViQ/5XNps0vzn8GliuZ" +
            "fX3DPsOS5Tdfe6stiiWBAGIfFSawQTx30+mqK0QNgnDXAcU++Qf8bGfFxjX0nt/nxy4bCbHhtPH1l19k1FrRWF6er01eubRaLOWu" +
            "wX7+Jwi+hawyMNyjCpTODTiRcjq9ZHz77dkjPn84NjZ+MHz4wEEzriSwAyFMKcaFtV6jLecAYJhzUMmzJrusiysu+NRNLvc4Osa9" +
            "+7RHrtRE7CYICVCoXCha9+7erN348btipVbOl0rFqwhg/QkY/ISagYVjlbgVpgUipV/H9CeczSajcqmwt72rN5DN582+9lYKIUCk" +
            "MwA2e7qWyAFFgihhfmabctfn4Eo5bQGsgSlzuZ1w5FN2AThzsv0j1IUArXOj8WtbIZw3D8yWF5ounOpZ3/EZN8qVCxSJxjEbl6lc" +
            "KprFQtZMZtZrmlq7j1a/wQvXkW1TjePm5InPuTTb8im8OGOYeq1YLJgbqaQqeGQr2tkO/hJIQ1vszNkAACieNHrRWEBAbAQ231EZ" +
            "Dml4zU58tSUzre49nCNqS0FMXYJYguWJA+sCV684NfAvk8e5cbA5lyt6ODtvgTJb93FL7F/JiPh1IwooUya1YUJdYHSxhCFy/Jem" +
            "kTedO5xvOnh8zonr5B0C64io1/K5nLa+tlpFBDoU6ekQdITGJaMOZBzR4ZdhzciPWXTE8mEiiY0/MOlYone7gDceJCaRk3vkEeVz" +
            "Dzgk6uFpi2BH4mx3gl9sJOaSpxElHiyOyCigjT1vZzAlGugbIr/XZ61vbNQK+Ry8MgudId5Pw33ewuysY7YnZqck+BCgFrTk+hJ2" +
            "59RMf1tC9CbipCO2yvjZwoReMRE+xF/C4JiKoAAcLMHaPPUAgO0N2NdA1anF4Q5HlBygHFSdcXfLuqLkXj/uyL5WCLTEEfowwSwZ" +
            "rJQI2HMz0DPIM39zbX2pki9kNATEayCfVws4KL4lOZy/5Za9GwkvWylDr6vZzLq+vLqoWyE/dQwPQSvJoBuIYJR5tLlDHE7kHcwM" +
            "jh9HjsIw4vz8UcntNoNTh2LL1bAbQq3Y51sDC24NXMIt5d579JGXWMAd2IQUwOxeRgB9D7W39fCKpbm+vlSvVPIIAmC7rEHYw4dF" +
            "jW1pJ2C4dWavBdNQa+n0mnZ39m5VCgesof37beRN6BRM38GsyJgo8hyKo3YhiFQIYUWv/YSBsaFDVdzMTk05/Iv4Phb8NeyIqGMt" +
            "igXx+RIDW0Jdq9UsrVfQd5jo/YePUizeSjMz99TkxroOh7WG1pfQEtazH25yZ2ptYMxpw1SLmWyyPrswU9Ql0RrYvZvi3T3Y7eQD" +
            "MIAFnCKDVzlzADqAqVcY/MJcw67gkyYUBRw8Ywf/PHmxR1bPyoKXhfMQoaJepSB2Zg3t2g0m91gzM7OFdDqFvXvYl+IoXeYYTlvY" +
            "8VHAsMzNQ+mtVqtldX5+tnbv3pQaammhwX37SPQF7JCCgMgYDCuyRRJ65AMcEYQ4Arbqe5LAlE2QQ5IrKVvIazx/7KG54INzuxpY" +
            "Nw9onZg4goW3cWwZWdNn789WiuWciv16LBUzyOmdqn8UMFzvMpY+f8TqXnll+X79+o+TGcErUf/Efor2dpHoBRy8HGBzIUf1sF4J" +
            "cDxQegHJT0HBB3gc882NuJkZwuYQnLjcwfeaMy6fK/EGAq5bQuy5JdFNE/tega6J0uTklfzS4v069tawBfkZmUWJO2HjiONmcifL" +
            "mzeaTnSEJD3YqjGiG9hfgjlkZ8+Af2DXqFwv5oXC2jJpiM5DszeEBg4VRsiSmCIGTbTZmRfkcHez40wBW4pGoabmnuTUhY/fRU18" +
            "+agEUQ+FEnTs2Ck69fYHlEyl1LNn/09yfmGmrGkVAGJ9hnwbxXlK9FB6HDAIbEGzWlbUNKwRVa3CuVXEodHRUCQUEVLrScqn02Ri" +
            "GdRRsg7R9vSAlzGQVYDGSyqsPVwngWOzj+3QQyQ233ALNwZ4R2D4JtaXlAgs0X5698wH2OnZbZ0791+ZK5Nf5yuVTAmDeQFePrKt" +
            "eJm0h9LjgOHW2QkCV1q9mq62leAtJto7vENDY5hy+IV8Jk/VAhb1EZZwfGD8ohQbct6ZwG69xk6fDYwTDm0Wn4cZ+CH6tt1wkdgO" +
            "DN8HG8Iy8nqkxxOiXYN76czpD2n/S/ut6Znb5b99+r+Ta2vzVd3UpkHw38C3d/AyLNPO6XHAcAlbwYuS5cESxAjWZ7wGNHJP/7C3" +
            "p3dY8Xt82MxcImgznqPZgPDuKNY3wAXuNwBChoQBXo4NA2abDke0dibpcXddYBpH93ITFBlt+qijvY9Ovn6GTrz+loUdnPXPz/05" +
            "c/Pna0VVq+RA339jt8NFtMI7qx7pGfwSMNwPTYFDi/hrwjTMPsxEMXUPyH19Q56+nj72uYV8Lk81xFIFRHkYFAntsaWSZZhxOITY" +
            "EId7AAc4c9jT1Tm41QCKz54kMRKbaDw4tXcQSDYora3d0Cuv0xtvnLKwYVH/7rtzhW++/TxTKGagEI1JUTQ/hYqYR0U8HXhk+iVg" +
            "uCCvYVXRM2hyoaderUbzhYIV9IeUnu5+T3tHJ7AQBN6PUuelUqxhi+i8xBmsgo8sbGvFS+9stRgwBoZ75eqdR1L30IOdgOF7AAUL" +
            "iwzK0ZdfozffPMX7aIwffrhc/OLLv6aXlqeLpqnPgbg/6rqOxXfb091Rt7hNPgkw/C6rCSgTbIQhs7dULPhK+bzlD4Sk7v4hpb2r" +
            "GztIFaFawx5ccBRhcyIDw7NkdgJ5LUo2sIEZHjN2TwCcrR10OYjvusl9wz0695uucGpHD+EUeKFTujuH6JVjb9Cbb7xDWG/Xf/rp" +
            "h9JnZ/+Uujf9Uw5b6TEpNv4Kcf4a9TxWhNz2nxQYHmKwnpVCp7Dma3Zg47GcxQZsyeuV2nr7la7hYVEKBoVcETuZsKYs8tIpq22e" +
            "NbFSRJbh43gwbfA2QhTs5TB4iGbgjBUaN4MO25wGbsO5bdkbeNgWj2Hl9wEw65OAL0HDQy/Rmyfeo7feOG2FIxHjpxs/FM+d/zT9" +
            "862rOcOopzAOFyDDf0Z1vFHokXoFzzbTkwLDBZjqCnaFJAXdQIxAaMvmkvJGJmmomLFFurpkgCNFEy2CgcC5DjOuYb6vm/jsxgaI" +
            "JwmSHbMJAKAgAApyxyQGCpyEZ9wAdx6f5iBkAGcRJXjLqC2OEEne5uEBqB44bswlLYke2rfnKL17+mN65fhJMISpXb58sfD55/+V" +
            "un3nOmL4agqAXMSg/BF4zKGqJwIF79mDwscnTpDRogef4wEnH/Y8tJZKWWUjvaqVaiUj1pKQR8fHld6BYSEYa6eSZlENwWd8FmKL" +
            "FG8LsS0WxExBR4Oyl8IAJyg4njKDFRAwpeAMqHjuFWQQAWcYdyJShGLeBLWEO6mvb5xOAZC333mPt55Zq2uL9fNf/S375dd/Sc/N" +
            "TxVMowZOMb7FR6cARb2LDj4xKAwGM+mzJBEbA7vVavV9SxTPCJI06A8nvCPD+4KvHH0n/srL78Q7o11ieX2Dlm/doqlr12htepqM" +
            "Uh4Lldj2yit4AMdRxrzuACUGN16DE6RCdnhLPUCHJMKrBudwEMME/3gCUeobGaPRiQnqGd1NHYODVChnrUuXv85/d+lc9u7M9VKx" +
            "mKnCWqxC/5w3TfEv0ADzXP3TdvJZgeF2WAzb8XscMvAuvmZ7yeMJBNtb+3y7x46EDu57NX704LGgT5DFGvROenmFkovztDo3S+mV" +
            "ZVKzBRKx/UuB/LBu4cgfb0ASYN5toAAcZIZ80SjFu7qptX/QBqJ7eBjx5zh/S2BCXGpXrnyV/enW5eJ6crGq69UKxOkuwjufYx3x" +
            "W/hvy6DxqUHhzj0PMFyewYkj70E+gdE9BoXYGfDH/K2t/b6hgb2B8b3743vG93hbolFR0HTRwjdMZqlmA1NLY0cE1q4QKqRqDd4A" +
            "gksy9tXJXi9hVZT8yL54lMQYInEBD5lej1msVczpuWn11o+T+eX5qdLa2my1Uk5XNaOeBChX4aN8A1p4gsiRuWcCBeWeGxiugw1H" +
            "ELkLeT8szWtQlvtgrmIeX8SHHVm+DnwpO9Az5B/Glti+7gGlJdoi+iV8NVPHxIE1M5gDHSJRFvH1Hy5EGHkF2gg7DFVLNbMQl4X1" +
            "JX1mYbqysDxfXFlf1JPrKzVMYquwOgUskk0Bg+8QY/kRNDCXcHj2qXQK3t+Snpdj3Mq4HthlisCK9MPPPQDn/2VdEgYVnxKBPQmE" +
            "AlCbiU4lHm2Xwlj+jUXbPIl4hy/qjyuRUFzu6OhS2trapKXlRX09tapmshtaLp+sZQupWr6YNrL5JL6kXcFXtVksedQBiI5PjYUF" +
            "RACwCG/cwHozWx0OavP+JQjo8yXuzItITAgTlMFP0UvGMsb9Jvh4VNescUtXh7F3L5HNpAKCoPgQzfB4fSElGAjLsXCnMj522P/b" +
            "gY9a/NGgKOVE/ealyezNm1cqqUxSrdURJdCrqmXqiLrVyxAXdN5e8riN2Qf0ibbA7SJz+ADNvpj0ooBxqWGAmMANTA5SYOYZrKJf" +
            "RyM9mAj0YQNfNzYUdRpmLV5TC6F8XopWKoXwoUNHPO2dCSEc9wsdWkxAVMPM5BfL4BaAYKXhJqbhj6wDFGzuMRdRP4sLb/RhDnku" +
            "kUH5HdOLBqa5ER49JjwLzrkH+qMYzwRELQGuikJvd8GHPWCa6sFsbj2STC7W8bmjuLaxWOcoPsIDWcEyrmCP3yTM9jK6b9eF+vg/" +
            "wmDwn1tcUMcjE1uVF554ewRT3pQYJF4TTuOER/s++rWApbqsbpmxdCYdKZfxPZxasb744rPM1WvfrRXymUl8LPEXcMp3AHQWZdjK" +
            "cAD778IhqHdLelHKd0ulIVyxWfiFhLZbQ7Jcn8Ds/N/8/tDBlnginMpuFOq18g/4IOw/YWl4JoxZ6d+XO3ai89fimJ3axr2KBlHC" +
            "h1XihqrX26u1ohef8d00dOl/4rtOBoXx/buKzCMIe/q50qMqar6/gyg1P95+DhWkZ2TJSmLNWjF1HXOb6k28ZG/H2P7yr3X9fwHR" +
            "6nP717UqNAAAAABJRU5ErkJggg==" },
        new[] { "moon_half", "Red_Moon_2",
            "iVBORw0KGgoAAAANSUhEUgAAAEYAAABGCAYAAABxLuKEAAAACXBIWXMAADXUAAA11AFeZeUIAAAgAElEQVR4Ae2c95dU17Xn9723" +
            "bsXu6qrqTNNNQ5ODAAkhCRkl7CdZsiz8/PyC17xZ8+P8J/M3zJo/YNasN2PLtizLsmVFhBEgkaGJnatj5Vw3zGffAtlIYKFgaX6Y" +
            "0+yu2zecu8/37HxOIfL/2z0RsO559ts/afDKCNQLOZAHfaft/wVgFJSEhGQ/cLwkoZAjnpfnXPu7ROa7BkZB6YYOiGf9sxjWI6Zp" +
            "DPueV+JcAWpBPvStt+8SGH13RkKRA6ZhHu3u7t2/fceewUa9nmq5zZRvehXxugGn1fzWUeGF3yYw4QAIkVE+N0HbeP0By7J/0Jse" +
            "2Pv88z8afvlHP8nYkXBkZSXbpQD5Xptn/CT3dkE25EJqg1TS/q4t9HfqXRlX0sGoQR1Qsixrveu767AlA2KaGZQkFY/GMo8d/F7/" +
            "v/zs3/smNm+Nj4ysj9RrZe+DD/70cKGQH+GeJZ5dhrIAOW/bZrbdbuu5VUhVTQ31N65u3zQwCoZKYQzqg8ag7UqGYYwaltUdMUNR" +
            "VCdshkIhi199fUPh3Xv2J9ePbYwnu1OhsdGJ2K6dD3ddunix2Wo5Ud93R3zPaTmO23Bdv+K6skB/l6Er0AykoFUhlaRvDKBvEpg7" +
            "gPQz5s2e5+1XQkoGwuFwHAqnUqnw0NBQuK+v30wkuoyQHbfiyUw4zvmG05Z2m7ExtJ5k2j58+Eh3rVqMNxtVv1BYcRez8+2V1bUW" +
            "aK1rtf2dvuOsGqac8z35mEFcwxCpFClAqm5fG6BvQlf/WmW2iJgHLcs4aJrmOgCKZFKZyKZNmyIj60ZCm7ZsSuzYvjMxsXFTOJXM" +
            "mIYVNmo45VrLNWwzYib8iIQNE6fU9EMh3/cFEankZXb2VuvC5XO1a1cnqwvL2faN6anWyvJS3Wm3m47jLHuGnHZM+TMyMwkoqmJq" +
            "sL9WLPR1gdHnVW3GkIzHEPWnDcPcFo2GI729fZEtW7ZF9+59qOupJw/37NmxKxwJ22Y1XzbKuaJUSiUplstSrjWkXHfEKYqMhAak" +
            "xwScsC+RuCWRZFRi6bjEMt0STcd913K8a1PX2u8df6988tTJ0pUrk835pWyz0Wo1XXFvMhnvW+Idb7flFjxVvg44XxcY9Ri7kZIX" +
            "AORxywplUsl0aOeuXfHDTx1OvfjSS+mx0bFQo1CVhZszMnX5qty6PCm3Jq/K/MyU5ItLgvGQkNktKa9fHut9TKI1ekMjmpDRE5bu" +
            "0QHp2zIqg1vHZHjrBulb3yfdA12yUlh1f/vGa4Xf//HNwpnzZ+v5Yq7luk7J9/yTnilvID1n4E0Dxa+kVl8HmD6k5Enk/XnfM3bY" +
            "4XD31i2bE//w/A97nv/BC6ktW7ZEi6t549ypT+TymfMyefaiLE7PSbOMGWi3xPcho4G8+2KbcVmfnpD/8rP/KgmvS3y3Jc1WTQrl" +
            "oqzkVmVlbU3qzYYke3tkFJDGdo7Ltkd3Sddw2r82f6P5xp9+X3rrrd8XLl6+VCtXyhXfN65i7P/ouu67AIM3+/LgfFVghgDl+75v" +
            "HjHN0EQ6lUo+8cTj3UePHs3s3/dwF6O1zpz62Pj42Am5fPqc5BZXpFWrixsYV09MH/toKLXx6Z5EQhHZuGWn/Lf//j+kOzkkrhsS" +
            "r+lIY60opfkVKcytSCWbl9z8kmSzgGs2JLNxQLY+tkt2Htrrt2K+d+bKmeqvX/914Z133yktLS2X8GLTGH8F5g1oFvpSNuerBHga" +
            "j/wDpvF51GdieGgw9eKLL2Z+/vN/692zZ08iOzcf+t2vfmP8/pe/lksffwIoi9Ku15ACQMCF6NwZ/FhQiGON+hIAk+7rlRf+8z9L" +
            "vL9H3KgtRjwi0RQqNtQng+OjMjSxQfo3rJMU94UIj5Zuzkr+1pzUlteMhB0yN2/daG/cNhEOx6Lmysqqkc/ncfXSZ5piR6OyiMaW" +
            "edUDty8DjEpXGnoWUf2haZmbNm7clH7llVcyR3/840x/b1/szOmPrdd+8ap89M57sjY9L+1aTVynFUgFqASfpgEgZlgipi1R/G3M" +
            "sAAmKslMRp776VHpTvWQMpkSjppihi1xOHZiwJeKid2fktTwoAwNDstgmmyi1pK5K5Myd+2aGKZnjGwaDW2Y2GTH4glrLZeTtbW1" +
            "MOBk2m2dEZmHGtAD2ZwHBUZB6QpJ6BExjaOAsnV0bEPqlVeOZn704kupnlgieuqD4+Zvf/ErOX/ytFRXcmiJc1tCPADphMH6GcgL" +
            "4PBPLPhVqbEtW+LptBz5mQKTYpCw5RvSdjxpQm113BZKF4KDSFTiPUnpXTeElKVRuYasTk/JCipm0u26sVFr/caNdigStlZWlv1y" +
            "qRQ2PC9t+X4J5dVY54ES0wcBRseDcNtbsfY/xajt6x8a7HkZKXn5pZfTiXAk+tF7x4w/vvaGXD9/SVqlmlgeo/VggwF1FIcuOFQV" +
            "Uslx+cML1Oo2eMh7d29fAEw4lpQWrNfrnjQarjht7nZ9wdsEpP34Vkh8pCjWl5RMOonUiZSWl2V5nqDYNwBnzBodH8cf2MbC3KxX" +
            "KhbjvLHbtQDGkzWY+sKSxoMAo/nOCLnNDwHl2UQikXzuuefS//TTf8pkuntiJ94/Zvz+N6/LjUuT4jZaYiK0BoDoT6cpHIot51VM" +
            "+Ne54mNnVMLxSyaa0jcoz/3kFfGMOIB45NSeOC2uOdyttwGO2mtuUGQ6TyJu0WRcUqhYJGRLfmFZFrE7lmsaGzZuMkc2joeq1Yp/" +
            "a/qWW67X0rzYg7U5etGyhvZ23/ZFwMCypBD6x/j8sW3bA488/HDXv//8P/VtHBmLnzp23HzjN6/J9UtXpFVvqDAw7jvD1nd2AFG9" +
            "UUw6f3YO9D4TCu5AYpKpPvn+j4/CeQTvhdrAtgEIBioVfCKumBGk0ZSQa3KOURqAh/mxumOSTqUl6oWkOL0kyzcBxwgZoxMbrYGR" +
            "odDcUrY9PTNNmOOm0dI1wEG0pA51mOXgs+2LgKHcaE8wTS9blrlraGg49vN//Xn/4ccO9Vw7f8n89f/+hUxeuCTObUlR1emAcxuQ" +
            "228LJEWPb59WCQrg0Zv5Zxoh6erplR+8fJRRRpnLEAPHbyEZBuJ0h0xAUWA6UhnImrj04WHEw3ZE+pIZ6hNhWb21ILM3pyXSFTe2" +
            "7dtj2d0x6/KVy41SqRhyPI9kI3Dfmjpo4nnPphJxv6a8Iy3eXrzEHpK+8MEDB7sOH34qWVjNm++9+Sei2Gvi1EhLMJA+aS9xQ2A7" +
            "1H6oLHSoMy06NYGCdQ6Cd+pdLm/BLHRIbRN9GZw0SH7M9t1kONynpkuVQFWLYZkt7m2Z6EVErHSfbNi7X3buf1SMui/n3/5I1m4t" +
            "mocOfq/78JPP9JCchi3D2maLuZ8etBxye6oCdu769beA0cx7PWw8HrJCybGxsegPX3wpM9A/EDpx7EM5dxrvky/CHAGbDoh237cE" +
            "Vzu/Pr2HRwKgmPHO523vhT3x1bZAHoa3Q3qMZChx3m3r39zfAhzmxQcYr2VJG0mTVEZG9++V7Tv3SGuhIFeOnZGEGTdfeeFoevvE" +
            "9ljUjnTByUHuHOcTRbx3+1vApCyxdiItm+LxeHTn9t3xpw4f7roxec14/513ZDm7iGHsBG06sC/TFBx9cQckVYWOWgRn+MMHAJ9B" +
            "6+A7pAA5nMNDKWjqqbgmHKt/MZAagdy2xUdIov39snXPXlmfGZHJY5/I3LmrcujAY9FH9j+a7OkhILKMUZ58CBa0ZnTPdl9gKJ8M" +
            "G6bxkG2FusfHxqPPPftMxnA948S778v09Zt4DQ0HaChsxy3zEQDEK4NPBesOYJzDUKq30hdq7KJk3TGuAUQAgvFwW4BN10o+0uh6" +
            "7YD02OScBRAhgLMAxgKMUAO7A5lNzCWqJ+2QWGZCMoMbZXzzHolgYqfe/UjcXFm+/4Pneya2bo9EI9G4YZoKzAh0TwzueZKb427L" +
            "HSXsH4/HYpGJiYnI/n37o9PXb8knJ05KtVgmptD5NT6d+TswdKC48xc9faYpOOpsiUSCtMDEuDK0wJX7JlKCrVJpUCA84njP7ZA4" +
            "bsemBBLSASkACnAUoI6tAVzA8/TvSLesn9ghE8MTkj19RZYmp2Ri06bwxOaJaCyRiDCZw7C2Eer5DIvBn/cDpo/6xmbDMtKZ3kx0" +
            "+7btXYl43Dp75qzcvHFTKA592ldHHTq/9aQe3YsY8+3zHej0XvwNkKinYbZvRxXqgn2chZLmViZG1sLoKpmAoqRG1yC+CfJQPk1A" +
            "NLhPDbL2o5NGpUu6+vpkfMMEqYMnt85eFq2p7t/9UPfg4CAV1pCWTCisyaDy8tl2L2B0XAPM40YqcLGhoXX2bpLDcrlinDt3VkoU" +
            "lzyCDHXBvIdbO6D8ZbiffcXdf3fuY1A8r6Ag+CovwW+N6QN1Ql/MkEuqYIgNaCFUxMLAmgoIg1ewTADogKMAKXXA0fjGDHF/mFQz" +
            "EpH1w2PS39Uv1z85L82lNXl4167o6Lp1ts3Y4GwDpIX6z4Ut9wImBKv9vHYwHIpEhtetC42TeyyvrsrlS5cDaVGzoqCEQ2EWDtV5" +
            "6XA7FHgYju/64ZIWKn2mEmXB2MI8z2uOFMJYghJ2AfmBvVCMQcV8SaRs6emJkmgS09QYeINnVGJUUlTVqNkJn0agYvqpwHT6N4jV" +
            "rQh9WpYke/qkNzUs2clbUqIetL633xrqGwxTZAwzpXdWMAie7m73AibB3PRRkO2OJeJ2/8AgtipmzM7OyfzCAi4RG8BA1b6EeHEg" +
            "NbzhDix3ju5+jcLUaXrkEYgoQMQUZNlRCZNph0xkx7akC6eRHuoidwJ0FUbyJRNQLDW8xDcqNQqI2pyAODYBREMGtV+Ggm7DG8O2" +
            "CHMtBKOvf0QigFq4NQW4rrlhdDRODYmYxohTDlWJUbW6q30WGGWlF+aH8EjRVDpjD61bF6/Va+YUnVZr1c7M3xmmhut3dXc3LHrt" +
            "r+nTWznpqvQwPtsgGbRiATAhVCDZl5Du/ph46EqlWJFGBbeiA9fJIIDUh1C4DggAYSpx2oICr6dqFAWQCJOGBAKl9PcPyVAyLQVK" +
            "Ic1CEWA2RHv7BkIs51DcEF3FyNxm9VMWVQ/uNB2DWujtCPtWyzDjPT1pa3BwXbhWbRqL89kOA4i8GrmgroIK6IvVVrSRANi901dw" +
            "dAd1NbKdK2qXtJSJbSHcV8njMewI5QTuwMRIJIG/Qjoa7UZQqfOTnCdwI4SDgARgPNSGWkQnSlaXTzeda0gifZuqJICiXs5FkhLJ" +
            "HknGElKjHKL153RPX6irO8kQzAhcb8QDb6YLrddQku/M+h1gtG+NCPdhM36AO9saicRjia4eKxZNme2qK0U6VdeqXKg6EN+gBgwC" +
            "xlp4kgZlDtilxtJhVH9r2VI7DgemFYZ5Tq1cCPtCSRTVgLg/xINKSKmOUMj/JDEQp4JHqqbqo6lBA1Aglt0okwJOqUNCFq4qpTbM" +
            "s9GzbjqANxikyAV+TEQ4GpNomDLempZYXYklU2YinjF7ejKxZrOxEU04wnsAxTkNe7q64Cswynsc2oex+sd0OrP/wOOHhobXbYh6" +
            "XgSb2GVWym2pgLTqsQ8I2gKJCRI8BhXMV3CaoSscwfiCE9o5eiw2EqLAqMQgjRwjNdioEH0oWFZghPRu7scbWVTvguRTPQ5/649K" +
            "GIEZtijckTbSAZeFKZ/6sCZQarcM7JaqJExR3PKZLkoTKkVId41CfAtgrUzM2Di+PTowNGIvLs3FT548QSl0FWMdcxuN8sewUFNg" +
            "tN7CEoj8C7WWvc888+zw0Z/8W//A0MZosdj2I3bCymeprVbgQgcdyL8eMUjOqO7fiWR1bB2F6oDDnzSfSW0TleCCg2d4TuMSOEce" +
            "YFgzYySPznTWNQ5xCfXzU2VsQlH8MsXytk0cww3qotWg8FKbc+EaRruF1GkcxGWPeVbQQmE76E+BIZvmWLlltPU6q51t6e5OWy+8" +
            "8NNeC/+7kJ1phEJx4+23Xzfq9XLItmPcUtfVzWB/yiE+N5Mo9jz++OPJLZu3UjYdCvWgXI2GYxQoaBO5BJIA8DrWYBCdKFZVxZAI" +
            "FxQ0Dc3gX+euIwl83mnKXGfsHckLM0gfVNsW4aSijHR4ZMUWpbaoT124HBZ3kRluYIO0BkNXBjrnq2vSqJgKrqofwVqQbwXHNveh" +
            "imqLglnjhSpt+uIW6YZWAGw7bPTFUzbFR4nHu41HH3kyeeXS+frktbMTSPcTcHJNgVGd+gDaODMzEz/24fH48LqJ8MCAIDEOupkA" +
            "fsIuXuSiRmo4VUpcGPPxHGHijCRVfpcXttw6C2UKoaqB8tIBU6VI1UUNpMKE2UUl6QNgWvw0CftTnoNa+FKZrkgEhqPESL3Uf+tr" +
            "rD0hNRZY6LwbGN0AAK3NAJZ6pbbfxJY4YnexisnqggZ+nfIF0kiQF4I3BYRNSagLjqLZ8BdXiy2bGs7i0kLjxPE/lwhFdHFu0vPa" +
            "ikVFgcEHyCXof9VqNe+D99/XWqu3bmRzVPyE9czT3+/HuJgRqr5qdBX/jjrp/OukGBJGD2KIcQSQGtzBGDrAMHj4CVrnSUDhnMYX" +
            "Hsg1XEw2qwimFUbdAIagrbpalQIJX0+CciWuXOMbx+MexFANtdoKtUEqAaqabVwYaSY1YM6nsXZEYdzEdUBT8LBjwaQCPnELNtmi" +
            "nlxx33rrD7lSqezOLcw0zp49mW03Wx+HQuH/cJy6YoGC0gVUg86RA4VyuRX3w2PvPBIOf5TavuNA94ED+/xuUI93xbgRUefuABje" +
            "rRIQSAEMUyaiKG3TkTKLjChvdGqqy2QQKjU6u8E5GAyOfKIuztkMQgNHj5l28iCZxdPxE4ozOK250J+WN4PqHe/kcZAHDD4d1MqN" +
            "4GkGuiWcxmqpwcPAByVRpMttsouiUg12UsTicaRNbU3Jvzl9sfHRyRPlZqNWqNbLH/PUrxwncY6Kp2IReCU+A35Vpc4CTnehsNZj" +
            "WaWd5fJqolTKe6lhFrrSPTCCu4QbtSP4gmDAahoUnDC/E6wXNRiowyw28BLKvw5cu1coGFtnMhEjVadgwFzVa3cCPreCsa3TGxFt" +
            "u1rncfrRRBEDqw4xmAxUCKtETRwVQR3DpA6RTJyMmhdosRg/YbC8ZrNg4lZaUiiWiIscSWR6xcCN1xtVr1Yve8XCSqPlNqYY1nuu" +
            "2zqLBgWuWtnWcd1pOgINcCahGwymUamU3NWVlXY0GvUHh4dBm+EoOFCTwbQCF9lxv2GuJRhuCogS6jIVEAAIAjIdOJ3qc21IXWiT" +
            "68hLoHaY0cBG+cQkPisELCghzBhKLZuyEyKwGSqFCgbP+cQ1HgVz9TihRFiivd1iUUlQ1H3VY8A1VlpiLzclXGlLlbXvEsX6xMAQ" +
            "niIi+ULBYyubjrcJrrPYfsb7l+CO47uA0b/1ZjVCS7DXKBbL7exCthaybH/dyPrAKKIbgX3QcK4GF03AUUnQvEcTvi7UqQfb0BW4" +
            "446qqcyrzKin8jhWgJw7xMvogTCEq3iZEGix2+M2cQyiQelU38P72KqGqhLk8YxDwhnu501p1DyssTHv0Yi4hkznsXa5mhjVmuSX" +
            "5mSlWpKu9exci8X8hexCo5DLOUijTgUQWjnYYMh/aWpjPttUnFa4jSWZSnsxu1Cv12o+qYH09g/IwvxsAISqUh2DWWXOiR7wTlo+" +
            "AByYS2Jx1IYQTmFzNILpSAwf+g9SJVMv1/FSqm4mKmCyESJCvGJDgXvWe7EXqkP6qVk59hQDALCoTXiA7cGokMtxYLOwU1rZ81i6" +
            "dVn481kibpZzkludlQYxTdfomDi27d2cmaqt5VZajuuwrGesIJa6znRX+2tVunMB+ZVVRHYVv9/CGDsg7KbTvTK+cSKQMeaN4XpS" +
            "xwBWoTpi7gTZLVYfcFhlZgMQWTLbO3oAKcHfUSLfIMpFYtTda1Nt0wEFPwxKqrhcjK2WLoPik7o0pESdukd67dlNceKoU8aS+FhS" +
            "EkNsESYvUq+jxTN1CoGqN9iIVKlRfq1KLjcnucqKpMbWSXhwQAqs5i0uZ5vVapmVX6/ABN3ZotZh6vbvewEDuxFQNGY8r9XI5Zed" +
            "6elb9a5kyt+1+yFhN0Egzi1mWF1zFSVtMKPEZh3PgXay81DiVkRSANPPpqBeoEpie6LIlqYPCowWlBQZHYxaD12CdYpVcqEm3gkQ" +
            "cNGe30Dl6uKEyLDjCHwvwI+yy2pTj8TGusWM46l4d4hnNQm1CSmsaDiwv06ziZEtyHxuRharyzK0bbOEWJSbnLrVWl5ZBUdiBTHm" +
            "sHK6uVFN4F3tXqrEDU2ACV/3POcQOUSKJU5SNqt75+6HjCEW0yu1UuBam4ywguzEmdUEDi6qg1a3qkYQv6gxiI3NUVWzATKCUmmy" +
            "2QwIr3NbWlSxEDwEusRqYkTMGGUHlUoqeR6uONTN870AMpwSszeJN2M+8VQ+EqalCHXjmmIYfPokvDaRsvr0ldqqTK3NSJNta+u3" +
            "bxPfDvsfnzlbml9caFITqlqWfx22VGI+1+4DjK7t+tMYp2ytVh64cfN649Kly87evTvCjxw4KMsrS1KmIN5itivkQXEYSsJYTIHB" +
            "1qi+qVvVyFcLR2H21YUQ9wRhPn4CFawHgVMQ8wBBCI+myaGjMQiBtkvuZEQYfIytBElT4n3sw6NOY3SxDKReRzNr1AUXG0TBPM36" +
            "EufwQN4KlmC5Ko1yQZbWpmWhuioDD++Q9Tu2yPnsvHNz6katWM6xiaK9zGrnTVygGt7PtfsBA4fteczgGULpzfPZufip0yfz+/bt" +
            "G9y390m5cOGKTNYusGOMmgldsmbAxn+YYywJZkplRCNPNbJaltBlEs2tkQXSeEAEvJYRlSZhPAV9ch1bktGUZLauo9qGLSCYNCg2" +
            "GVEuaopLvwaeyNdtELhiKVviYjYdLmg0q4GjV8bQLhQBhtiHSVueuyFT2evS7Lalb+9OabGJ5b3X3i7OzF1rOm4LX+1exL/N0rtC" +
            "/bl2P2D0xhxDu4jUPF4uF7svXrxQPH/ucnLnzgPRRw/cMLLZLJJDbQc1YhOZ5IBBgzTCC8BBEVGtwKEgNdq0rNCRJf5AwiKoWAL3" +
            "7oCm53aqePZIQsLjRENkvehiR/NVZSgruHVsj66RN/B97KS3kD4N7rSi5xPd1rNFabPyaORrUoKv6zcuyXxpRTIHd8ngnh1yce5q" +
            "65OLx0qr+YUG+dAyJY3zcKL25Z7tbwEDO84U7uC0125tIKcIf/jhB/nx8YmhvfsfM85fvijkGqxdF1AG9ssBEBGK8qkTjMxgYwBD" +
            "HbICxAg+JYUqyHs0n0F6XABS9+xTRHJKTCA2Siv/wfoS7tdvEZdo0qpZnQZN9In+oaZICya0tdiQxjxRRg4LVszJ9PwNubGSFR8v" +
            "tOnAAXHDlv/OB38oTM/eqLXbjTopyhms+zU6wqrfu+kk3q/pSOBSh2WuJ5vur9Xqfl//QGTTlu1hOxw38iurUoMREpIAFA3UNF3Q" +
            "wWrWrUZY2+3QLujqDjx6hTuDqwbSE+tOyveefg4TkxSrxtUKvSlRrQv0VVcZKUfgs+EIaeQWlaTmckWa86hQnqipVJDZ7DWZhCpJ" +
            "Njw+8yTSstU/e+NC9dXf/p+VpeVszXFaN9hh/TtePAkB673b3wJGn4CraMuyvLDvuZvJLyJkw/7I6AZ2e2+145GIUWS7aQWGNK3H" +
            "9AW5UhDQgafOqE2az15vIEAC8GLqUHTCA/sT8MTMazrR1SOHnz0iXWTVpgKgdUmkqPOAsqkmVm0XpEUrUoUm6lOZy0k7X8GjLcns" +
            "wmW5Mn9Jloyq9D68SzYcOuhPl5aav3nzl7kzF06Vms16EXP0JvHLcTrUnVWM797ti4BhgtttvvHRIIjKOG59tAgIlh2xWOGLbGBL" +
            "V7vVMlZW1nDhdamT2hNzYlTZOxcEZppIai4FFgoGB52VRo6xISo9gaohYYlugHnuCIXrFNduL+DiqbTUT9Ga+xRg7iZl8PE+zmIJ" +
            "m5KTFjsuioVFuTV7Ti7PnZFlssf0ni0y9vijfiFiOG9+8IfSOx+8kStWCjVSilOeZ7wBHlO8WhXzvu2LgNEHWU5265ZFFUq8Eafd" +
            "7CmXiTci0dD6kVEbL2Ii0cZqocjWd9J7XKhLUKL5jAM4+qmbe4LJBwqNUjW8V2kK0FJoiHcSCYA5ckTiAOQBiILGJeAAEg0GdbcD" +
            "iaBfIKIFEG9xTVyK20Vc8o3Z83Jx4YIs+WVJ7dkqmw4/IU6my3334+PlN9/97dr8wq0ysnoLUF4FD0oLnYK3vuJ+7UGA0Wc1kS3D" +
            "LzV7f321UogWCznysS5rZHxzeHj9uGmzKFclNykV88QXqlT6o+aB1AHLE9R91eUCioftwTHhkdTxKEAkn6jS0899H5VKdnjVtSRd" +
            "XaRGa/B9AydP6WBxFZfMNnvdO7zGlrLF6zJ58zSGdlKKEV969+4KQJH+lHP8wqny63/89dq1mxcKeKEl1Od1QHmPzj+XMHZeePfv" +
            "BwVGJ1ArBauW4UexN4O53LKdL5X8SDhqjbOEu33bNjMRixl59tdWyWgdBqYFTYWoheQ0KEqp52oiTapqdYjv9pFoch9VtXgiIU8f" +
            "ekq6bNLQOlaqQkmTlQl3tQQQq9Jg42GFXZmV7IxUyX+m5y7JxemLcj0/I25fl4w+/qhMPHlIvHTMOXHxo8rv3npt7cLF03lc2Soi" +
            "9wG26TdMxSLj+Fz4fzcknb8eFBi9W8GpUc5YQdXjjLs/n18LrSwvIkWuOTw4GJoY32T19Q7oFl9pUldxSAZVbpSTwDAjOTUAqpGV" +
            "l6ECUXMJH9wiHmFbrjy5dY8kcNnuSoEFeMDILkttIStVYqZydkHyi7MyO3dVrmYvyoXspCybdYltHZetR56W0ccO+qvo29sn3ym/" +
            "/tarq1cmzxWRFNZE5DhG7lU85y3YeCBQuI/HvmQjnCiHw7LEJ1vSvT6KWfZidrFdLBTd3nRvaPeeffbmid1GumdQGiRyfKVILUuQ" +
            "LGqiqQYHakkAAAT/SURBVC5afZRyqGrWIPpteHWK3548tX5CUkSwzvKS1BYXpLQ0KysLN2Vq+rLcnLkoU0s35RoSMuOToQ33yeYj" +
            "z8iO549IaucW//LidPO1t18rvvXu66tTM9dKrt9eoax6jO9BvUqge5XXPTAoCsmXBoZnNNbSSt8shBnxe6uVamJ+fq41MzvfbDXb" +
            "xoYNmyIHDjxq7N6zm+3t/cwjdRvUS79VpB5H3a56GXXZGq/5gJPAiA0Rs9SmZ/kKD1/fga7NXJXJ+WtybXlapspLshpqSWzLmEwc" +
            "eVYeevFFGTnwMN/acvw/fPRB8dU3f7H6548/yK+sZat4nwU6fSscsn7ZatVvwOc9w37O37fB1lduCqp+4eIxbA9furB3h+1Yor9v" +
            "KLpt246ugwefSB964lDccw0zlysYU9MzcvXqpFy+ckmIoqUWZOjkNXhNLXL1I02HIkPs/aJgjWV2MMhNtol4iS6JDg5J79gGGd48" +
            "If0T4ySUbCYlIzh+8v3Ghyfez1+4dr68tJJttNp8T1C8q9Q9/4gHOAZ/5CxfHhRF5OsAo88rOGloB471e8TpB/kK6FAsGo0NDQ5F" +
            "N2/eHduxbV9q+7bd0VSqz6LuZRYrJaMIKKVyXsprq1ItEIugciE8z1a7h/UlmxIqa809bGjO9FHk7hOTRXlPSxHhqFdqV9yLV861" +
            "Ll44Ubh542wtuzhTr1TLDcdtY/uM02Sk77Hx+CI8PdDWeO67Z/u6wGinOF6KdCLD4LSHlbxD6PYu4pRUJJKIDvePRXSNeHR0U2Ji" +
            "YmvX0MiI3Z1J65doDbflmL7jGm3UTyt8w1FWIihLaozDN098M2x7LVLnVVYqbsxOO1dv3ajOZqcrC4tT7eWl2Ua1mgeQVonMe5JH" +
            "jlMEPAMfcxBF0q8mKTwXtG8CGO1I+9GENMm2+jHSg70EhQc4Pc7XQJIhO0IqlIr2ZgbsnnSfxbaMEBXBcLonE012ZdjdlLDWDYyE" +
            "N6/fbM5N3/Jm5245hcJyq1It1UvVfD1XXnVXWe9ayy23y5Viw3Ea9ZbTLvu+o3buFHJ7DrenXodSZRDRophfr+lgvommjBCsS44V" +
            "cVZ0At2+gFnd0nZa29tee1NjtZpZW1uKE95HERdWTmN2It4dSvYM2FsnHoqvHxrrtSKU2MKmc/riidzk1XPVYnGt2WhWWm2+vUHF" +
            "DSfm18hQ8+zNm/Zd5zLv0Qx5GhegQVuQe/P5jbRvCpg7zChAyqDWOVYhPIJ3FsZHuDDKWvU6zvHdPkljJ7tq5VxPrVLpfmjHQ+Hh" +
            "gbTEqNj1DST9RI/VzpcXKBLmWcrx+VKEq/ZCS5ALVGNmLTs6zwq9flFCJeRLexye+cL2TQPz1y/UjEDXqJR0ZrGgXoatBvzXBe0e" +
            "07eG2QKyl/+/Yd/aWja5uDzbtPn68Xx2ponK6NeF8zirk2QQp7AdCoJKRR4VLVSrVQX/a6sLfdy3qVf5NpqCpGvCa4AzjwRNsTwz" +
            "w+6DPPWRVD6fS1aqVVZs2/477/0hd+bsicVqtXiKbSavAcSHPKexiEqgGtUvFahx/1dq35Tx/Sov13ezA0ceMk3rX9n6tS+VSnfn" +
            "8rlSs1X9xPHb/8FikWbCarP+rtJB/59r35bEfO7Ft0+owcaG+MuO0xzA2Eba7dYFz/L/521QdFX0WwdFefuugVEe1HjmWONZQd/Y" +
            "hOO9irrh0QLV+05AUab+L8jog0Mi2sQ4AAAAAElFTkSuQmCC" },
        new[] { "moon_full", "Red_Moon_3",
            "iVBORw0KGgoAAAANSUhEUgAAAEYAAABGCAYAAABxLuKEAAAACXBIWXMAADXUAAA11AFeZeUIAAAgAElEQVR4Ac2cCZNc1ZXnz1ty" +
            "3yoza81aJZV2kJCFESC7Dcbgdrd3T0/3xIQjuqNjvsd8m4mJ7ojxGHeDbbywGDCITZSEpJJUe2VVZWblvr9lfueVYEwjsFhs95Uv" +
            "ub133z3/e5b/OfeWRf6Tt1On/icz1P7ZWvSz3SbmZ7zvi77NYMAIffzOq37+i7b/DMAoCAn6efqP6V+68/kvCo7NJP6STYVP0c+b" +
            "lvVDzzOOiOHNiuep9rxFb9B9+p+9/SWBsZA2a9v2OcMwvjuSHT03e+jwyOrt5WSzVvV9P2Lm84eXuKZGd+ge/c/WdHJ/rhbmQTn6" +
            "LP0w/bhlWQ8CzJPZfP7sU3/9ralv/c33crFoNFIqFROdbj8zcLxEtfFu2pTn4q470EV073Re7q3pTYrqp21/Ko1RE9Eeoufp4wAw" +
            "7jjODO8L+pme8zxvJB6P5x5+6MLYj374X0YXDp+Kz88uRLrNhvvbF140a63WnGF4e57T2+X6bfoWvUjXzxV6n66m9oWb2xcNjIKh" +
            "WhgjTI72ROZ4f0I7tjEbtu2UadlR0zTDmI9th0L2xMRk+Pz5h9ILC0fiuZFxW2at2JkzD6WWrrzXHwy3Y54YBd8ODdyB9B3HbTLO" +
            "NhHjGv09NGGdsffoHboqxhcG0BcJTAAIkxtj0EVPzHMhMc5ZljkOAPFIJBKeyI+HpyYnwyO5rBmOxY1QOGplR0fD+dxk2DLCYqih" +
            "4Emy6dHQ4489kW62qk6v1/UbtX1vZ3d3uFPc7fd6vYI7HJxynGGF51wGiTe4bZk7VYsUIB3lA4BYnM/UdIU/b/tDkznKSj5ki/FQ" +
            "xA4XoqFoJJ8bi87NH4rMTBfs+4+fjt936nRiZnYuHE/hOoyQ0R94MnQ9IxKJmSaguO7Q9w3Xt8Omb4bEb7Xqsrm5Prx640p76erV" +
            "VnFre7i6cmtQLG72+s6wP3CcPdf3LyHE7+nX6SX6+ybG28/WPi8wen+MriZzAVC+ZhnG8UQkGpmdmIwcO3oqev/955N/9cjXR04c" +
            "Px4KScTs1/tGr9GVQaMv/eZQWvWetFt9orQnNirjG0MJJ2yJpEMSToUllk1KLJ+U6Ejcd23PW1ldGb740vPNV3//cv3Gjff6m9tb" +
            "/c4AeF33NnT1BduTVwYiK8ynRf9Ac3j/qdrnBSbN0+6j/zU+4+GIZeVGR7L22ZOn4k88/vWRJ//mO9nCxFG7X3Fkf31fNq/vyM5y" +
            "UUq3i9Lc2he3PhSv6wOKKbEIsCFVp1eWtlMTJzwUOxuR9PykjC8uyMTRaSksTkluZkySY2npdOvuz5/5We3nv3ym+ublt7ulcnkw" +
            "cIYN35dLLNCzOBzlQVVNCT6LOX0eYEYJtxdxpN/EIZ6MhCOpU8dPJL771LcyT3z1yZFjC6eivYpnrL5blNUrW7JyfU1qlarggCWX" +
            "GZHRXF4yyYSEQpaEQ6ZE4rbYYU+6jaa0m00ZDAeA1JH9ek1K1X3pDpuSyEVkamFSjp05KccfPCXpibS/ubPVf+7F3zSefvZn1XeW" +
            "LnfqrVYL7bmBYM/hbJ4HmOKfE5jJcDj8DQB5AmCO5PP59KMXHk398Ns/yD1y5pFkeBi3bl7aNFZeXZXS6r54Q0Nyk3kZn88gTELS" +
            "UzlJTuQkNBKTUMKQSMwQG4M0LPxNYyCDJu/xEk6tI42dilS396S+uyt7W2tS3FoR13ekcGxOjnz5pJx45JwvyZB36epb7Z8Czq+e" +
            "/01jY2OjAThrKMvzkKefA4xGr09lVp8lKo2jKU/CSZ4ClEOzs7Mj33zqmyPfefL7mePjp2PdmwPr8quX5cabNzATVxZPnpD80XEZ" +
            "OzohqZmk2EkeGbHFRVM8WI4ZMcVkWW0ksE1fvKjJNcS0oSWx8bhk5nNS6BySbr0ttWJRyiursnP9pqwt35DObkUaazvG4oX7rS+d" +
            "uj+ZH8/bY5Pj4Z/+9KfW9Rs3DBbORmt4kPc0wGzS77l9GuarZpcFlMd5/RY+5fCxI8eyP/r+3+V/8Dc/zM4k52Mbl8rWO89ck118" +
            "ydRoXu7/ykk59tWTMn6+IKHDafHGIzLMAEqMgISWhCKGhKN0MiM8s9iWPgJJbH4DIAPQnIglwxjhKRWT6OiIjM0UpFCYlmwqK1Zr" +
            "INvLK7J+85a4nmNMzRXshUMLoXgiYdX2K1Ipl8K+7+UM8EZdlByqVd2T5twrMDpjXevzYhjfNyzz2KGFQyM/+t7f5b/zje+OTNkz" +
            "0bWXd8ylX1+T7n5PDt83J2efuk8KDy9IeA7/PBIWV4VEeMfUyANtY7YWGmLiKU0+q59Rruz5Br8bhHBX+q4vPUTqB9+hWZYt8B8i" +
            "VUZyUzjikZw4fU9217Zkd3VFbGx2em7Wmjt8JBSPxqxaqeSVKvsRx5MsTyIh9ZUM3lMovxdgFJQoMh3j9UcI8sDszEzmh9/9Qe47" +
            "T/wArlqIbvx+17j1yqpYqP+p80fl1BPHJXN2TByo3gDt0CUCBzqAwL8MDwUnPPsuHcE9XiOYFhFF2t2hDOA2XcxwQNwdOoZ4hBii" +
            "uFiuKZ6ChhYZcOt4NivZ3JhEzbC0dnakvLkOqILmzFlz83M2ftDc3Nxy9xuNGIOnLbF2PPE0lWC0T273AgyYyDRL+y1AeTybzqS/" +
            "8+1vZ//r9/5bbsKaja2+umOsXN6QeCImpx8mWlw8IumjGfGyhjhRhEYRfITzHaRGCxQUAyDwoHc6GPFZoxWKI/UaHAdQfAcQFBRE" +
            "8OmGguMyDtAq9x9yO95aUhrhsqOSiEakVtqVrfVVHuMYhfl5a/rwog0JlNW1Fafdbo2oanq+p76mTleG/LHtjwGDWDJCv8D0vgub" +
            "HX/0wS8n//G///Po4tSp+MrLu+YykSeVjsv9Xzsh8w/NSWgqKl4Sn5GwxMRXKMX3kMIdqoYwlwAUvgyAQkydHj1ikUCgPR2Inzvw" +
            "74AJEES0ABTvYCxVPz+4B9C53rItiSTjkh0bDcAtb2xIcXVVDDtiTB8/YU3OF+zdnc3h+saqO3SdrOf7ZZ6oCWmXrvDetf0xYHCL" +
            "coT+HbLj07OF6dg//f0/jn3l3GOZ7aV64FNifljuR1Pmzs+KPxqSboiQC7e3cKS4kEAwRwVFQ3AvHwChyx5oQiAkIRtgsBPptfkC" +
            "MDzMSLXGxHxMD9PhN8IMX/IKICQMTIvrkADFEisSlpF0VmJ8v79WlK2NLRYnahx/4KRFpmZeu36tV65WQ67rqgVs0BWgjzWpTwJG" +
            "fcso/SIR6BuZVDr91GPfyPz4Rz8elXLEfvPflsStDeX+c8fl0Ll5MfMh6cND1LmirgiGliCci6vzBgyFgIZ2lUJBCTqC6ncoUNgO" +
            "BWl5r+0EvAd0g99UcjUh1Ty9jjQqeDUVIG7HVaGEB/4KjZZMNC1mz5WtmytS3tmWqdmCsXDqaLhYLju3V1Y0CU0QxrX4peDAmO6u" +
            "NZ8EjCJ7DK7y3WgkeujokWPJf/rxP0+cnj0TvfLsNaO0VJRjxw/J4oOLEoW0uZiNAiIOErPo/oAo1MfV9qERKqQCgiao5mjwVJ/j" +
            "q8AIqD0SDuEC0O8236vG4Jx8uqYLgbaoligwgdaop1GgVAt9CfFIk4Ww0JZwLCaRREKcRgPacD1w9ofOnDTyUxMhktDO7t6uBwdT" +
            "S7hN36Fz90fbJwGjBaZHAeZrI5lM5rGvPJ76p3/4H6Olpapx5ZdXZDYzIfddOC2pQ1lCMQKj6qb6DSKKCua7Fn6FSAMoqiWBpigo" +
            "ATCMrCak96AnuvoxSF+IiEMWwG+Irb+hLaZ/8LupnwHFYghG41V/h/swXpjxLYzC5fl9C4IYj8kI2jPcKcnK7VsytjAtZy6ct9fw" +
            "NbdWVob9bh9Xb1bCvrcBKlpX/khTQ/24NsWPZwijqfm5uejX/+rxXKQXNVYvbaMNlkydnJXkDNEndKAFBs7VwHTMoS0Wv5s9JtvF" +
            "1/Tdgz5wWVUi0lC7rrRei5Q9hzDsSxTma4Uwv95AnM5AvI4jPqHb7yAx7w3Mw0YrbD6GAcDmebaOxZhun2sxV5/qp2rokFp6LD9H" +
            "0vkl5hKTmy++LUPSi8e+9tjI4pEjETtkJzxxzwBKAeFV+T7S4Gx3bXG+ncW3LMQi8cjRhcXImRNno5WbZdle2pIZmGdhsSBWMix9" +
            "DN1XQ+d/akmIC3FTPeArVJ1aSfADDBRjPvinVwUNQChvBtGL4II74TPhNeAtqi2MF3RMRNkQZU4iNKByrRJEfZ4+W1/V5PSp+ly1" +
            "zlAsK1OH75M5wvfm0jWp3NqUxWOHw8cWj0VvvHc9Uu4PC8zuEHp2g1vU53yofZzGjPLDIlsa2cmJqehDD1xIZiNZa2NpTfxaWyYn" +
            "cxImAUQ5sAgcrQoMCB6C+tBMDcUHTlI1A2GCjpCYyPtdw3TgLw7uPlg3hHVNVp/4HBBBQFVgrOA+LmEcHy3x0RAPTQne33memqhq" +
            "YZjXCM8Pg156JC+zUwti1B1Zfu2yRIa+eeGBL6ULhamIYRppR1wlrRMfQuTOh7sBo6qlxepD6FxsZnI6dPbkmYTb9IytG5uSp1Qw" +
            "PpEXP4xzJQopvdclC7SGSQWAOMwQAUwmbQGYpWajwuELTEKwgQZYeFqDpwMn4GIyxHbcCVqDxkBzDW6y0A4KXwdao2OoZiB0AD6+" +
            "THiOocAEz9UFwCzRuBAqh8uHTdsyNzUrE+kJWX7jinR39+XM4vHozMRkKByytFQzf0fWj+DwkS+4UM1rDL2cwBbD4/kxa258LtTa" +
            "7crO6p6MjGYkRUWNcjYRAJXFNwSMlglqhAgmCigKjDpKsDv4Hp/gkde4PcBC1+OJkCTS4SCz7vs9AEEwfIwVxXfAmOMpS5JpHLLO" +
            "cIgGBUAfjO/1AY/u478C7bwDFpVO0gi8t+0wBuDjiJOpnGTS47J9fVVqq9sylslbhfECRdd4hJxMA4wqgVYhP9TuBoxul44ahpWC" +
            "uoSnpwrRqJky9jc60oeqZ6ayYjKMhSBhwNFSgYWdW0zORHgJVPuO+fBegfIRTLtBtBIctIsj1bAdI9POTsckRpKpQJtoYXo0LrlC" +
            "StL52EG2fUf78KiBqajG6Hs1I32P5QVaSv2FRztoMWPr/GDeTA6wo+RTBYKBL+VbG2L2XXNhdj6RH82FcBUxUh0FRndDP9T+IzBq" +
            "RnkunjRMOzqWHw/Nzx1ODHu+WdlsSTSRlnQhR/4zhHOgEZiDOkWNKiE6lUnUnVW90z3AcAZDcajGuUPCSeAoyZi7fanVW+yH9CWe" +
            "D8voTIpCFY6TVc6Mp+isDdrTbreFXQJuw6eoR8ZkiT08U8kdz74TstXENN1Qp2vGCMRaB4gzM4AWAvPY5LSMjYxKdWOHIljbPDQ/" +
            "Hx0bmwiZtpqTpz5GNwJV9g/aH0Yl/SGDcZ7gwccMy4qnMln2faYjbtcz2qW2pGIpUv44XG3AYrDKPFeRDTQGuXWC0I07DplV5UeN" +
            "NOo/dOvNB1DCCRc6MggNpIk5sIkSaIwO5ON8sX3hedJze9I3e2IgoBEBbAVBcy/FB/J4kGsxHN9zWwC6QRpihYlmgIxzAhiu5TWZ" +
            "TUk+TZ24XAWYnqRTOTueSKv3iuLoFiRiLFLj2GYUTS51tMCf6KuCQuonD5h26MlUKnMsQmaWTI9ZsVjedNpQ/f2uZOwIWSxP07qj" +
            "1sZsJswcXQ2xmJnuDVnUTNSZoisSwoeE8SWWrqKWCjAXCQNUKCIe6qWfLQRX0EjuiGo4TfyCCRDJcUwsEgnMLxBeSSJcxcMk3Bbc" +
            "pQG4VeySzx6mpVFMZQocvFJodeQEBq7C3+DTqAcVqR23AUayCTMUSZuZ7Gi012sf7naaTzi22+DiNxgk2F1QjVFQ4qjcA5Zh/TDL" +
            "5vojX3lscn52MWq46CHVjl6L1WeLI0YVLUIYHOoSIY8+3EJdTa7SKWjSh9eRGF45xmTMBJ/pZhyhAEE1CPsTn+t9TAVlIfrwJTMg" +
            "fwkmoiCogEE0UnKjhqPf6VtegiHIr3yHrLoXJmw70h9ibqTcWsg0YNzKkpkQwYolctltQGND9F6nJeyHA3zKmD9yKjY5Px/e2V5P" +
            "/P7V541KeQ/noFFD3qR3FJgQ7T7G+ft0Jn/2a49/e+r73/+7senCbLTDng+4Wk4FsfEVth5jQZUPKDuvStPJcVQjfMKs1l20ZKDj" +
            "e2TJLtsmPuRCVVxVa8DKuneEHJLgGKOGTJzOSZySp6/hO7AnU4ZNR2rLNencZr+pge/xKUkoaQRE5T4Bc2YetoZ/rFN9lxI/Ay20" +
            "0EwLc1SDULBVmwLqh+H0+z2+MySTGbWeeur7uUjUltLeVj8WSRq//MXTRr2+Z+PEdcQ3FRj1yI+yKovThbnMQw9dTB85cjKWiKXs" +
            "dLTPqlgEk1pgLspRNFH30WAtGQT8ARU1qNKpibiEY629KNnT32yAMyAnKgybjQh0Z9k1oo2EJDkdpy4eEreDGTKO6oNPOA/xLxnD" +
            "shXopgrP9q1m2QdXHDBgtMFTGdBeH+cWlL3RQFPryZqm6ALxP11EA2BNFsbRAEALh2PGaCQeDpOfpeJJ88L5i+n3lt7uNuqlI+SG" +
            "j8DGlxUYtamXQPfQ5sZm/NVXXolPTy2EJyemo71WV3JWJmwNPcMNCkw8GDUOsmTlDlqR4184wYon2HVvKWqsEKuppcigloJyavRQ" +
            "su5hS7qybnggoQwZ9YgtQ0y0u9lmW2UErSCJ3OsQpsMSNfCLsIxWsyNOHT/hRsh70Bo1E42G6ou4zvXgLtQ23JAL90lJNBkLNFQX" +
            "x3JtiVpxApyalpJKE8rlEul6/m6zOdA9rfJesfe7l19ubG5uVlGn64DykmKiwAyGw+FVfMz/brUa3ksv/VqGQ8ebmZ6Nmp5t/+3F" +
            "b42NGWk7jMNUu1UHqJ4/KPHwQBVGK8KhDGXVpi8OSaH6GW0apYIMWYVhxXDBCIKDhbXF4/iHylCqtyqYCJGDqKFjNVfqjEN4pGSp" +
            "pqouyKMc6lMANhzGVSGVaTMZ7UHGzX0wNjbtIvg7bgj8lXIsEloLB97rB5ocDkeJpKbUG/vuL5/7xb7DZIvba73XX31pB9nfRKv/" +
            "hWlfpQeHcVThWBbnsoPPqZY23ZdefOZ8JJIYOXPyS6n2A496E1ZGoqTymgupuRiEQ82MgzDJpAyAstJRsck+fLQM6VFvJshvGm2U" +
            "eTDbACj2M7iXkLw5lO6gjdD4piQm1GAaqk0lWHDZl9YuPoQIaDNF9SNKCH0ijIMTDYrqaq56C/fA1NiLQjMS0BLFDb+ihS7VWp/5" +
            "DupdyOlQotEE2mhLt9PyV29f7b7x9ivNQb9Vb9arb3B64v9iu5cDLLjtYGmDR6hJOe84np+q1UsZ26idas3MJ7pokXBKJTKSkE4J" +
            "UtbuBZvuAYvl+UFjxQ024q3RiAzafRg8pqKOkQlr9jxQ1cGUfEzJI3K5dXyHMlWuY0GDiGPA5DVsB5XYNnIBGJaAlmESQQWQBVFH" +
            "rqaqmChQgCDkQxambKcwvTBX871qtklINxrQCPaempWWtChdREaz/BCifNrxWq2qV6kWexxKWqHA9gKr+Q6jBaGa12Ap9VUbI0Jw" +
            "bPc6o9/yuaPdqrmVUnHoUQ0KjcWl3KlKo1qDxjA5HLCog9MApxMkPEsOJzkVEydJwYh/+l/PQ4PCELUcApL/KO/xNMchLbAAT1dV" +
            "o4uhW2F8HVTuADCorwCW1yGSwaC1FmEBpk23eG9qbRT6b0D97XwctgvCDB4UzrlHqj0xqzwbYGqVmuyzYNHRCXyxLbVq3e11OU3g" +
            "46AMfyNsubd4+gfkjvcfAkY/qyxVWOUuZKtXrZSH65srnT5834Rwlfo1qVb2EYbo02ZFOcYReH9uDBgunMWejEp4ErOL+/hoJXpo" +
            "D6YXG+c4RzZBbRdBMAOb5Q7iDDJ4mk9B1DTSOTh1XXR1ljZcRdMNEx+j3cJENeVQ4saRECgpv+cwYU5FQLAOWISOh3Y4+zjkKkS0" +
            "25VqdUf2eg0hqogXDvmlvV0MiFqEQ1nL8UrWAJkPFIOXg/a+Kb3/WV9RJ7eEnnLooDpc21nrtg1i6HjMHGLCuvXpdWbEj5K/1PE1" +
            "aIkZZwsVh+OpqidhmbNpTXBlsN4iorC6TNZCQ0zmacFufXWmAKNdtcRBg3xW2cfTOpQTdGNNM3Abf2RhOnoRhhhkEy7P0aK7D2NO" +
            "oMWhEZwrTFmTR095DsD5XWSu4axZuEGrJpX6unSjrlBvICIa3sbmarteLQ8phUBs7LKe1vlDAPT93YBh+lLmEWWi0+x+s+IUmztu" +
            "PnPEzs6PS61ckc5+TaLkTUOKVladiMQenzJZTkJhwgg0Smpg5yBcONkNdhdrGNZWBYtCC9BuC23QmnCAC8JrOcJH5TW5CcBTK8E3" +
            "aRkDqPhAx7H4jKeBSVIcGclHJZLDhNSEFSj17/obl7KBRHkU9aNMWq3vSbm9Ldn5CQlRMtnv1tyt4uqg22oOmEQNr4ebF7zah5sO" +
            "9x+bKnKJ/6y73qC3u18c3tpc7oQylj9JObNYK0lxp4iK4j+qLXgH5A+GHKRPhFfVcAMVMXOYz4msxI/lxGZlXSY/9LusPVFH/Q8s" +
            "0Qz8BoROC+gNnAy5Twi/ZSoRI//yXaX6dIuegAaw5WvNxCRJAX7k0Bh5ljK6g8in6qSHAWx6oDX4ogH379S3pdzdk9mThyWcScnN" +
            "9VvDYnmDQI0AnIBgprqfjd5+uCkVvVvTbIRdO+8kHCdBQmmdP/tIOh/OGNtXblLcHlLwSVPA1tuZMCmBRVTQ+geS8BhMSlWfzxot" +
            "YiOwWDTJIOn0AK0PYx1gUkO0wiH66HeaMzk42W6nG7zqXH0KVgEvZ7vXxKnHj45KZEHP1RCB0LRg50EdNYam/MXU1AOSaVTwqfWO" +
            "1Ha3ZOnWJdlju/roYxcx8YL/yxd+Xnlr6bVmu9XaJ2l5EaPTk1cf0Zi7mZIC1UDENThIcdDrjhc3V3uba8uDL889GE0fKcjty8tS" +
            "2ErL0dgM51pCELUGu5CodTgZ5EIGdN3CfA04A6cOxZq2JT0+Jn41J/1iUzrbDRnuE2Wo6FvUbh22HfscLVOnamXDkEUVFE2IITKn" +
            "qBIT+BIKV0LxXUOxCi/4LvZt+IALBw+jj59pd2VYaZKj8YzGnqyXrslGc1PG7j/CoaU5Wdvdc1ZWbrUbrUZ/4A9UUzQa6Sb/R9rH" +
            "AaMBYgtw3h66g8Wt4mrstbde2D934lxh9OwR2V1Zllvby5LP2ZKPj+GqSfyS2LzNSqI9yhWCuix2bvSxYmTCrYiZMvFNGYnMcDQE" +
            "XyMaMXG8DgUrdIl/SIhXCbFda5LH6Bka5TaG1mG4gjMhwVaKwE/Ul/iaUYNK4J+JRP0ygBOah/WqbG68J0sbb0olNpCZ+09AJRLy" +
            "8s+era9u3OKs3qALyboCN9hk4I+YEd8B98c3LSKGefKi6w2zTNsozB2OTc0dtvvNulFav4kqOyRhCeo8qLGWMalSWFFMSlkvJxFM" +
            "wq3mVQ7hfaj7P5iOOkmDlMCgWmfoidYs91LFs+g22mIT5SycuaGlCg1nGsWU95BoGnRfiZtyHkWaZ6h7dntQh72WeMU6rLnOsbR1" +
            "ee/WG3KztirZc6fk8ON/JTu9yuDpZ/91b3nlWrs/6G8xx2dB9j1GUkb2kfZJwKjSYsl+hj2hRU5E2qFwxDxx9EQyk0gaexvbUtko" +
            "slXhyYiaC2GU4xcIDThBToJwGjoZBTzoAISAWgxXdcTvBvmLhmctVbiYgqYbml0rjfcBQcmZ36ZjOvrZx10G++Ae2oRWGnpCooPG" +
            "lPvibNXE26tIq7Iuy2tvydXidXFJTE8+/nWJTE36z734i/2XX/l1rdFqtpnUi+xqvIR8ak6s/0fbJwGjNzB9bvSNGXKJsX6n4xfG" +
            "xyPzs4fDYTthNDgD1y2V0Biq+hwHMxUFJWE4UjMMC9Z4DCCelh5YYUNPL2gxS7dwg2ocoGBOeqRVGa5HSdPXvesOjpXvAs1Q7QjI" +
            "H/cQ4jWLCcoIlCH04Ji7g7PeJvHEhHr7Rbm98Y68t3NV2uRuC49+VaZOn/Kvr11vPf3Mv5bXtm53qB3fYiPxGVKVazoy/a7tk4DR" +
            "G1RrBggapkK22G03I5iPPz1zKDJZWAhZhIE9PH+tsgPx9CWFI1bK7lAQUlBMNCdYVezHBBibVyVvByCBuyaiunOgNRO61l+CjX7N" +
            "s7ju4PiHgkoPAMF/6Xt+V3/T32lKbxPfWWtIv7Yjq1tLcnXrilTsgYyf+5LMP/yIv9er9Z997if7l95+udntd+oA8gvytFeQa/+O" +
            "fLx8tP0xYFRrhlT4SLacnOMOZ1vNOvtJCWti9lAkNzVhtQdtY3d7XTrVEhyGRA1eoVzGY7fQJEM0OX2gZ+cOKvoAwD9NAvEQCHvQ" +
            "A2VW7dJfeQ3+6auCqK+qceQ4ulGnhwZcajj9/Yb0irsygHD24VYKytLGZdkzqCHddyoApZsIO799/bn6r154en+/Xurq0XoOV6q2" +
            "rPGwu/oWvg/aHwNGL6LapwofxJHpbq+XqXFAOZpM2WOFQig7ljeHTs/Y3dmQamkHQPqS4KQBbhTCBZOlgH6wxYjgmBqGpble4J81" +
            "JOt71ARnBpp4NAUQuhOkEcGRNPaVNMJpKcEhrejXWtLBl3T3dgBnTxqlLVldvypXNt+VIgcX0qeOydwjF8XPJ91Xrr7S+Pdf/5/K" +
            "2ubNJhp/m/3unziOp6UF5S085ePbvQCjd6uvoQwFTbH8mVqjFq029v1YIm5x1i08OjlK2uFQUC5JeRtwoOK4Y7ZIAQZz8TgM5HRg" +
            "vJQZfAhdABCAKKkzUR9DS5Q4bg1Cqm26rRtEOQWly56U7i/VG9Is7wNKCVCK0qlsS6l4W66vvivXdm5ILTaUkfsWZfbhh9lHHXVe" +
            "W36r+W/P/Uv5+vLbNUDZw/X9O7i/gByaMPKUT273CoyiiypIGQ4WZXUnypXdULPV9EOxsDU1O2VPL8yZ/JmNUa3UpbSzK41KiQSu" +
            "TnmiS3kICQYAAAZfSURBVEWuQbGoTpG7KQ6FLK8Db+mjyRqKKbJTpcZgiWiEdEOPasLWfRiw22hDBOukHRx0Jg2p725It7ot9dJt" +
            "2dy6LldWl2R5f1McNummH35ADl98yJf8iPvm8tXms7/6WfnNd1+p4pDKLMCLFNmeRoYd+l15y3+ECW92z81DAffwp88wMrm1/9i1" +
            "5XcMh1g7HLS8rz74aHruwXPhVCJvrLx2SVY4ub31xpYc3rot02OTkh8rSChJ3pRIUYKk/BCnXMCRVN1lCFIJQq+juxdoiZY1TD3R" +
            "AIDDZpfCUlvaHUoeTRLCOiczy5QRmkQhqvyJU/Oy+PAFmTx51K85/eFrl19t/ur5X5WX3nuHUGVUOMCJo/V+ipQfS+buhoB6vE/b" +
            "zEwmutDs9L7HdsnX2GCbLEzNJS8+eDHzjQtfz54sHIkP6h3j9rtX5Nbrb8hguyh5iMwopVG2Hjh+mpERDi5nUhlJxFPsPFJ9o6jN" +
            "XjmpAbQe0uiyOe/zyl9x8Wc7danVKgBSkt12VcqYY43VsSen5PiFL8v8yeOSzI/4q7tb/ecvvVx74eXfVNc2VpqcrqJAOvidLd5P" +
            "+OuE6wh5T5ryPhifBRi9V4NNgRrQX/P2SYttzkxyJHL6yKnEN776ZPbRi1/PxmJZc38NEnj1upTeeUtK19+VYafC7iJnczndnaFs" +
            "kSa3ihiRYLuE8lVQoIKusy0FKGTfQ1KFTr8tzW5Lmvo9dd3MsRNS+PJFGTt1H3+sMSFaonz99y/UX3n9d9Wry1dbpepuz3G9Iqbw" +
            "G3jx0z3paQT6VKCogJ8VGL1X/ZOeFLhABvAUK34fO5CJqYlC9PTJc8lHzj+WJbeKU740+7WmUd5YlcrmLdlZu0nWu4MP6QVHxSJM" +
            "WaOQTl1PX/mEKY8B1dt7lkX1PyppzvCOLx7mjzWOSG5hTiLsIHghy7uyfLXz0msv1i5ffr25u7fd7fY5V+4414l7z7Fgv4Ps6H60" +
            "DvWp2+cBRh+m4FBhlpMQk6/AKB8iAZzMxEdi81OL0cOzx2L3nX1w5NDi6WiUTRzb6Zleu2G4nQ5chO1SzMTBIfdh6QP8ial/aUEB" +
            "3YpQqkilJcmJKH0NJZNiZJL4FMtr9tvu1tqt/jtvv167sXatvba12qu3aj32z0scYnoDjqKR5wpds+bPBAr3fS6N0fu1KRPRMzVT" +
            "9PvZt3nUNkKnbSsykoynouMTM5HR8enQ3PzhxLFDh5LTo+OhkXjCjNshg0OGJjVXQ7dclVWE+MMlzZYdSv34GwrDlhb9vVa/5xdr" +
            "5eHS6vXWe8tL7Up5a1gqbvXrnf1ufzhQjoKWCBoib9O36MpTPrX5cM8H7fNqzPsD6Tga4agnhOZQo7PI8yDmtUA6kbZD0Zj+0Wg+" +
            "NxoaSaasTDxjT4xOhKdyE/ypYyaUSeTsiTHIYn7cqtf3nbXN24O9/d1hZb/UK+2Xe412062yY1GsFPl+hzqXxnKvBXzrVHrfABTd" +
            "+lih6yFD4v8nkzd+/6NNhfkimnoJnRD5x7DJUumqLcFoj+JHT7DPdLi408nt7K5rMSGKURHWM6FseszOpsZDp4+fjT311Hw+k8iY" +
            "zXrNefXqW9V33nu1UyptD1qdzpCyBczQ71Ht63j+oIonWkevdMdwGVDWeVWzUYqv8/hC2hcFzPuT0YnpBDWd17P6t+ispjfN/wXB" +
            "LO8L9EnXM7P9ei9ZrtYy2UwjdfTUmXAkkzRCqbgRyaY5DW14m6W1drmyU6WSWyH9rADoLmq5RQ6+iRfaItHYYidXNeRzmQz337V9" +
            "0cD84UOUdiv91r5Mz9Bz2vFDGZLCKbzI2aHbf2C3UkxvFtf7bKGau6XN/k6p2Cfk6n2vU6W5BOVDA00+DzQjrlPVGWgGxvs/WbvX" +
            "lOBeJqB+5uN8loKkm7Cq8ltEjtVEIrYOya0OB8ORyn413W5z3oPK1m9/+4v9S2/+bqfR2L9E7eRnXP8yGnebAIgGuh84VYD55PSY" +
            "3z9P+zhBPsuY7491ryvJ9aNsH/TPsMf9D9Fo7IHCxFRqt1xs9HrNt4bDHicPgk12LEa1g0L4H0CR4pP+8KdqX6TGfIY56q7YoMKO" +
            "5N5w2Bqv1ysRdk2XOKb6vzgKoOWBDzbZDyjT/3cnf2qN+QsDE2AJCXPwHR6bfPBZS34y9PpL/KKm9wfap1P98wHz/wDC4VtAl8it" +
            "SQAAAABJRU5ErkJggg==" },
        new[] { "moon_half", "Red_Moon_4",
            "iVBORw0KGgoAAAANSUhEUgAAAEYAAABGCAYAAABxLuKEAAAACXBIWXMAADXUAAA11AFeZeUIAAAgAElEQVR4AdWbZ5ccVZrnn4hI" +
            "7yozy3srL2RASCBM44QZGrqbnjk7Z/bFvt5z9hvsl9l3u3t6pk/PDIunG2EaGi+BTCFbKl+ZVel9mP09kRIgJGgk1MzuLV1FZGTE" +
            "jXv/93n+j7k3RW6jxOO38dD/Z4+Y/4/016AfYerA1aN+/g8t1u28PRQS6XRu58mbPqMgqAwepD5LtakF6p17A43dagnc6gN3+H4F" +
            "JUm9xzTNF1zXmxXxxvms0vM5tUx1qT97+Y+UGH13lnrIsqxfZ9O9B3fu2jPYarXSnU477bpule+K1Bb1Zy8/JzAooA+ESsQMdYeI" +
            "BSihY319A/uffvrZ4ed/+etsJBoJr6+vJRqNZtrzXH0mRU1Qg1SHqqr2N+egv5Uqace16mB6qUqqWseoI/65KVnLM9KpRDp79L5H" +
            "+v/h7/+pb3Z2JjYxORau12ru8bffurtQ2Br1PG+d+zfQqFWOy1Q96rU8tU1VVfOod7TcaWAUDJXCKLWPOkHdCX/sZPbHUZmkZQUi" +
            "pmWGTCsQCFrBwODAcOjAgXtSY6MzsWQyExgdnYjuO7A/cers6Var3Y6gUqOuY7dtu9N0HAf1MlbA4gztnqVeoQKa1KgqSXcMoDsJ" +
            "zDVA+gOB8Jy4zkHXtQ+aljUQCgZj4VAolEmnQ0MjI6HegQEzFosbphWxelJ9oUQyE7KxQa5jSMt2JBSLB+9/6KFkvVaNNesNb3Mz" +
            "76ytrHQ28/k2ZQQO2u3Ybt4T5yRgfEo9R1UpUoBU3X4yQHdCV7+tMtuQjsPwxmHLNEZMwwhn05nw7NRMeGJ0LDA3MxPftfuu+PS2" +
            "HaFUOmuKZxkdlMFuuUbQQIjCnjSMmtcxW14wGPACpuVVy2VZvHKlffrUl/X5M2drq6srnUuXL7fzuVyj3Wm1XNvZQN0+ccX9AEDm" +
            "qapiStg/yZr9VGD0+Sh+zYTnWUcQ9V9w3BGJRMK9vX3hubnZyKG9dycefejRnn3b94VCZtRsVTpGfaspjVJTWvWW1KsNaTYa0nbb" +
            "stnMSytal1A6KPFkVKKxqPSkUpLtzUpPusez0asLly52jr/zduXTTz4unz9/vrW6stJqthot3n3RFPMdAHqfPl2iqlW7bXBuCxgN" +
            "CWoqtF2Lsdc05WnPk/ssI5BNp9OBXTv2xB5+5BfpZ556NrNzemegtdmR4kJJVudzsn5uQzYurMnWlZw0SxUxAEQCtjjhtpzdOC3r" +
            "xobUjboYIUOSPSkZGR+T2e1zsm3ndpnaMSdj22YkwfV8Pu+8+spLxeN/eqv4+YnPG6gbPGSXPfE+ol+vUNUPUkfxttTqpwDTJ5b1" +
            "gDjOU7x8F5yR3Dm3K37ssad6jj3yZHrH3L5IbaNprJ5ckqWTC7J2cV1qpYZYniWpVFLSfT0S6wkjFaZYAFNrFeR//e5/yKXyojSN" +
            "tniG64/IClgSCgUlFAlL/8iw7Dpwl8zt2Sl333tI+of6vcWlxdbrf3qz/PKrrxRPnzqDQatWUa2vIOk3oJvj9E2t2C2Dc7vADNWa" +
            "8oTpmY97njmbyfSmHjz6SPK3z7+QPbznUCLcjlmnPrpsXPpiSRpISLjpycDQgPRN9kliOCHJsbTERnvEzAQlEHYlhlEvrufkv//X" +
            "/yZnLp+TpgMTA4yBGJqe4Zs5w+AYDEo4GZOebEZ27Nst+4/cI4cfPuqZ0bB74tQXtX/9t38rHv/j8XJufb0MsAsi5nHXtZCe5iLg" +
            "3JJa3Y5VGgCUY0HTetLzjOnh4Ymep479Mv3LZ15I7xjdEa1drFon3jkh8ycviAvsO3bNyvh0v/RPDkpqJCXBbFC8uCntiCE2kmIZ" +
            "tkRMQ8LtsJghRwIeVsn91gQrOIzKYNI9tyWNdgsVLEsxtyEX5ufl/Nl5475HHrT2796dGPwvfYGR/qHgSy+/bC1cvmx0HDdgmo7p" +
            "uvIiTSzdiuTciuer0pWxLHmUk2dMw5yZmJjK/Orv/j77wrP/kJ3IzkYXTqxZn758QjbnN2RscEgOHt0tsw/vkP4joxKa6RF7ICzt" +
            "HlM6CV6LCoWjpsQjAQlZptTLVXnjX34vtWJFAoYpAA8ghg/IdZrgoWKOIxCulEslWVtapq4IFsyYnp4OzMzOBiORqJXf2pKtrc0Q" +
            "/lOWqtKizmHzx4LzYyVGQVG3/KB45lOmacyOj0+mf/XcbzPPPf6b9EB4MrL0wYZx7v2vpI2VmTowIXsP75HBHX1i94Wlk0RCLE86" +
            "qIdjIAGoRRiuCboWXIKMu7geHD39T+nAFxgkxP/DznQv+N91r3EL99jNthQ2NuVk5VMpF8sYhLpx5JGHwseeeKLHoJP4UTL/1Vlo" +
            "0Hyct2zRwDvUElV9nR8sP0ZitLcR6nbqb6HKA8ODoz3PP/dC9jdPv5AZjExEFj/eNBY+WJSYHZA9h+dk5xM7pG/PoBi9IenwZAcw" +
            "FBD98xVddcxGOdpU6MRsu9KsVuS1f/mDbG1uSQeJcJAMrS4IfA3G1ed93JAqH0a+t9tYvUJRtgoFsUJBY3Jm2pqamgqiR8bi4qJb" +
            "qVZi9D15NbzY5Jy3/nD5McBovDNKfYZpfTRFeeaZ5zL/9Jv/nB2JT0SXPsoZK5+tSzqaQEq2ybajU5Kag1hTlrg8aeuwGKBfdJo5" +
            "9fBwDQWEinPCuS2dalVe+ud/llKx6APCIADlmrT4UHSb6LZEVxQWVbXunw2YW+WSbBa3JByOGDMzM+bE5HgAT9m7fOWK06jVM/RE" +
            "O6Jco+mMH5Sav6ZKynsa3e7HKjwUDAaTe/bviz/3q1+nJ7LTkcvvrRiXPrgsA8le2XcULtlDvNhniosPEiAuDliGuHWepjtoEVYG" +
            "IPxzlAap8SBZB7JVCXGbrrTJfqmUdPuvYGjls18UiBuLSpNf0MlWvSHnz8xzBbD47+HHHwk//9zz6eXVldbrb7xuN5rN+8D7Ipio" +
            "WuWo3wvOXwNGw/5x6oMEgCODg0Php596Nrtr7q7E6keb5rm3zkvEiMjc/gkZ2tsrbgYSNXXQrgQ7poSAVV/gUwiD1zHqQRx8VAai" +
            "QBlQrKcgtZAOjr7qAE53wDrEr4fOg1eLLy16nT/a8I9c01nsNFpy/vS8vMr1ZCpl/OKJRyO/+uXz2fPnzre+unC+z+l0HnAlADh2" +
            "hdt12q4ie7Xtq4cfAkanKA0g+znelUgkQvfcfSjxi6OPpTp5Mc/9+YIE65bsvm+bDO4dFhtrYwdc6SABbtuRto31adFVh/d2QMO2" +
            "xeBgQbgGxGso61I83GafgfkuYHS7o0zUJdxun/VOHbwW9We8a3zFpWvX9TuTdgN878I5ly9ckjdfeV0mJyfNo4fvS370wAP1XD7X" +
            "3iqUdjA7B5mjRR5pULsNawPfKgry95UAqjNGv+8jME5NTExEnn/2+ex0ejpw6b3LUlopyeTuUZk4OCLBvqC0zK5KeFgCB85ot/A5" +
            "cHjaxENuoy1Gy4FkPbHgFQvSVX7RbIrddAgideYBy8DH4TKd/sHS5R9u8Yek/1FVdDiqFJo00Gk08XO+kvfeekdMxzCfe+qXme2z" +
            "24jrrAQXDnPzFFU14qblh4AhvdjZjcjPpBOpyMG77ok9fvRYojBfMq785YoM9vbKDGY5jG/SguTJlwBIW5w2wCAxPu8DhFANLJAF" +
            "4QaoFuqC5eYz1eY7QMHHQ2XwWwzA8RXipn31L+rwv6+oZOEror60AqmXNwvy4Xvvy9kvv5R7Dh6M3H3g7hRBaZTofzwYDO8j/tWc" +
            "0U3LDwEzjFbsI42QHBwcizxw98PZuJMwFj67LEEGP7t9RLKjKTGRfhMgTGbegEBNXKhAM0ANch2z1A5glgOAZUk3xQBwSJNHtVp4" +
            "vahcAMkxlJt87qCfevTPdajdqrZHQfH55OpQuiDpEK5VwOZTCFOu3rND1L60uCgffvCRtPB5jj3+RM/c7DZNDcUcxwUYe/Tqw1db" +
            "/ObwfcDEeME4HZ2KRGLhbZNz4SP7j0QKC1uy8MVFGR3ok+HRLJYH1UDwg0iCqobRQSo6OG6dIINGAlrMnQLDNVcrIHiaZ+swJHgH" +
            "nx3V6h5VBRSMa1B808Ubz3xAuqjoQ1drFzT9FKKdCNIH5Um9UgaY9+Xy+Yuye/ee0La5bZFYNBomnBnm2Wlu76HeUL4PmD5IcS4Y" +
            "CGQG+wcid+09kOhN9llLJ3PwhUsqYEhS2aQvLeqjKKmavrpgbdTiAJCCpL6KryaqKnxvAoxlA5j6MXTaQyRtuwlgcBAjsphpddsQ" +
            "Hr9eG7IeFYevK3zybdL95rpDmy6qqsAEJAw4DkS8uLAgn3z4ob7P3L1nT3Kgvz9sWR5uiL2NZgdvQIULNwNG+zFATmjasKzo0OBI" +
            "8MDeg3G7bBtXiJbT8bQMDg0S6fIofgqut8+WBoAYDFwB8AHxJagLmILmA6cS1SYOciwhw8eXaqJJMWhOBqRojqpS2FWJbxjn2tBv" +
            "NoRr33XB0ohcOYZ8IMEp0TitaZjy0QcfysbqhuzZvTcyPDKGXQlqXnpSx3r1ddc1fjNgYA2rn14PmmYw1N83ZM1MzAXruabkLual" +
            "L5mVVBpix0mxogwwyDA8AGHQHkQqpBhUrSykRGvQhUNUQiBhr47a1D0fmHgiJDHSDkGibPWz1AQbAKXmNsgl5YkgoGsHlV0M1TWq" +
            "b6oRKf/I567HcxWUqyNEkXme4BRwYDrUtyNfnjwpSwuLgi9mjY6OhSIROkDQwiMKjIY815UbgEkjEwh7n2GYyUQiHhoaGonEQ3Gj" +
            "sFQVk6zdUGaQqDgkVoROh5lTZt7E0viSghlWa2SotfGruvtaeSfxkIJjAJxWVadYT0jS43GJZkMADSAMJMosR2H0MOfq1ZgKyHVF" +
            "AWIutH7rTz/pYAL8H1RQqapS/gBRrxLR9sULF1Fb1xwdHY+l05kQPprGUAoManV9+S4wRkMavbxwiMmKZLN9wYnxyVi7aZu5paKk" +
            "AkkZ7keNVIUQFEOPdNBEfNV3UBNs+uSqjgRSgD+jAZ5WzwEY9TWodrMjjUKLI1aJ6Ds5lZJAPMBglBfI1lF1gFeFRHG4rvjXuaLX" +
            "r3137VzVj4mlT9fq1Xt476WL+F/lijk8MhLNZHsRTgtJCSgwuiJ6rSlOFeBvin7R05LWToa3PWBYsVQqYw0MjIZbDccoblYkESU5" +
            "nSDhixPnkUNRR9UDEY8QWQFRqSGM1n/+a9yrLOoGAeSqOTaZPXX7O6BYb5B+MBMSzCDVxLwuXrKB6llewL9HB9j1hgGeNonCaKbr" +
            "FascaT6LKUBWujWgKsSQNH3qA6MAMV7tDtMkK+trUqnVJZ3OWvEEuRDDDOOOTLtGaA6WXuY2TUloc18Do89qvuVAIBA4Fo0ntkfC" +
            "4WgimbLC4aTZhBfqlYakydoHUSHXw4oE0F3E36132PlQxjyrA8cE4PKTxOU7vg+zOt/DHEbpXBixZvxaVRRcKmEW6ojQMljtjjKG" +
            "er9qnQxQNzyVnG4Ox2YCNOB04AtbrRnXkcPuKBQ1tUReRBJenFxPyJc238qRWXNR6w7wrOZyUqnWJRCJmbF4j5nNDEQ7ndZ0tV5+" +
            "nGwfoNif0DtdXWBquiKkunYAnXshk+0/eP/9Dw6NjU9FHBulMaJmExPdbHUkEEBaFEI/IUan0CMWhAAJqUGKfFMNGiTTyIvQNLez" +
            "YtJdl1RAuKQqqObHDIAE15Sj/NEpPgoYAzRQA0/F0Vd0JWYFTDmEieDxa1LAKZ/1GbVkykkQLn9BANUo3SBMoTWkhTQqzxdJbTRx" +
            "Rgd7M8bO7Qci0xM7gisrl2IffHDcyG+uaLALGfgLeHUFBvdUWAIx/1OqJ7P/0UefGn7++X/sHxwcj1TKDS9ppq0Wa35NPEeLmVeO" +
            "UB9EfRc9BlhUssN4tprZx3tTs+0QF9lNsnMsXtj4/5qkcrlZgdQB6PtbVksC/ab07c5KiBywFvJKQnZJOoDccNpMXYtwilBDszq0" +
            "odZJ71S1UGnpAAvD74LlKwB9UtjUSvot+vaMMz3SD3jOVtKPZq1Hf/Fcb5h+b+QWmsFwwHjzjReNYmkLAXXVVHyqwOj+lKP4LXOj" +
            "I6M99x15MDU3tzsaiaQD6ZSaV8vYJIPfhkD9FWmAQZapXWCMACIfCZGUavgxEkpEx+g6lkdv9TPiAMjeF51ecZWTgpjlVECSobjO" +
            "rzh1Bk6bOvs2/XK06vBVdXhRm1nQ73SwKnAYQQ3B+Eav6Pu615V49e+bwrnfie4V1sL9tEcsljGS8Yh6AxJPRI0jh4+m5s9+1iiW" +
            "N2cRkPvB4pwCozr1LnV6eXk59sFfPogNDs2F+vvHIvVyQ3qCOBuskZD8RtQQE1A3qX5wyEMGjl6kB2zLpBoqNeIhVkdx4DyXpv0U" +
            "A2QKoZpU9UptMv1eqCPhTFhCgNNmVbJeKKMOijQLeQ6ZACQGbvf9mTbPdAFSVeN5QFCIbPrj6yXfKyFHjZDEIS1lJb8h/u+CwgMK" +
            "KwAFyZ6xlUAajYZXrRTaKp2ra5ea7//5z+XlpZUCL5gHFMWiqq3gdspp6v+uVEru28ffhE8cd2R4MuK2DeuJB57pT5tZUz1djaC7" +
            "uRUA0nhHTTMEa8InoURMvCgzjMr5qoaEaHLeT0LprFFV8F2kIEBbsXBYnDy52pUtOgsiGcQdfmnTqK1LzzzfVSKVFv1TZVBIVCJU" +
            "oVRlUBwlXcBIAIyGAeq76Lv0lf5t/ol+8Fi4w1/i0a3CuvOnN9/e6nQaztLKxebHn7yzWqmUP0Wsf8eNigURnj7RzWSdZOCB/Oaa" +
            "8867r91DI+ndc3cljxw84qZj8EAEka8BCJF1N0+L1Cg4HNRCWUlmqwfhLkPCeMAWA2M92R+Q8oDPDsysZlwsgktnocMEMCcIiA2g" +
            "Hgv6DjsdWkiOMosqkT5NLA5H6Uv4x6CVQ3wa9s+77n+C2UlS1f1XD0GxUf3yyZy7ffIGoHAYlYdhy5W8N3/+k9apk5+Vm51asVwu" +
            "fkof/5WndPdEnepbJY483VWpE8QtyVJhjeUHa3dpcDRWqZZcI2WylBqTdg4qbHQAgDcrZzBQX8GB10gATn9IvEqYHEsHZ4/ZReV0" +
            "eB6kalMVIMRA7BIAl7rcEFILwkUba9EBdDXFXYbpAtOVFt7D6wy6q6Co3OgF5Zso0pI0WepVp9BHRIHgHSDUANYqroVaJKWCbCYt" +
            "IUKYeqPo1SrrTn7zShNOu0wzb0OQJzj6ppqjL2x61KLglJjlecT9AtA2q9WKu7mZ6xACeJlsmgWumhQ2y+DBy0lVetfWg+iEG2XY" +
            "fYjyKJYfV9/FGqmhVL7Au5dADx1PYcrVkSE3owps4RB2Uxa8WmMpf/zfVhztUhdAlRb9pOByG/97vuokrajEAQYl8YEykC4XslZr" +
            "VnabUqKq/GmrxEkSCUekUi6QqqlAOxCiZy8CygUdu/8y/tOiyvrtou8u0MY6VqRZLhU66xurDStoeL3DWSm367LG0mgHl94mbelU" +
            "NOGERPCQBxD4VmINMfixqDg9WJgg4NHBIBwSzcQklsYKWbj84BUEXEvJ3M8FcyQZroDroGnJ/1O5UMN7rXb5RU0+7SEpKTMiKbz6" +
            "MNzSNdC0ATAOwDR5bw2iV9W0QVxdhpHRUWGPn7e8stwuFjcdlmfIu7o5XrNF1Vd/XZRjvluq+Bo53lBjLQZgVhrNTsVNDsRNF5Va" +
            "K+dkqtkroTKYrtPpuAaAqI+2pAqOp21NQKxOGJ8B8AoaJ0HIZO81MWVC4Cbm2B8AfenAK6TbAKaN1VPvFq7xYel2S8G4BkjXwWdp" +
            "F1B6INserFCM82sqpN60mvIOwDQYc1tdElRIJy6ZTMv4+BRnhru8uFIrlioYPFeT4QqMrjNdV24GDM69kdfKlq7x/NaavbKxZG9P" +
            "bQskJ9OSqxQgr7L0RpCKPDyQjYjZgwrhJvpSE8D3IQwITSf9mWsbRWlWSEatt0lHMChNfTIALeqxYh6pSIj6GHxW1x3o+LbLJnr2" +
            "jcSgjgCiFkiBiQNKSPNA/tD1CVUjbcNGYlSZ1AWgBdztqeltMjY2KZVSzc3nc+yaZSYMs8isXduipl36uuh7v1tU+HIM+QqOVhNV" +
            "6pyZ/6JhpAyvb8eQrFdzsra+igPHEGotJKIqXg3CwMHQ9STfAUdXzExAYjv6JbKzr6taCRbULHZPWXWpU6v81ViNU6plAtS3gGbU" +
            "BuE5I364gFR1yjWjoo4+lseIstUzLmkTXgEYP9eDiASoGuErSXUdQoBR6+Y7iFiucEx27zsovWQGFhYud/K5DZuIn9nylnjBBhWx" +
            "vb7cDBi9IwfFncd8V/K5ldbp+ROVmlP1BnYNi4H7vnLlipTzUBEWys4XpZMDeFIIeG9U3qH76SFdAxOcmM5KZu+g9OzpQ4ri4gyY" +
            "0kh2pBpqSI2dU7pJiAVaLEVNWqieb9hx6TWy1oRTFEhSAJIxEpIxAQX1iWOB9DtVLRUW1WBdeVBa7qA+NZsJ8NUV0AIRSWf72ZG1" +
            "F/U1PBb5K7ncettxbLJL7nnGqhJzQ7mZKulNMEhwgeNqu90aWFy51Pzi/In2fbuORoZmhmX9ozOyvJiSWGoGFcJlX877+RRrKEHn" +
            "6CxJKajX5xEjiLfJEktymAHNZqS+UpbqKgZgs45pJ51Z19QChNrYIhWJowaZRshsqQTojog4EBDTQ7C6OwLAuKYQfFNAhLcpoPrW" +
            "Jua5CnWoqbZ5JoCO79q7T7bt2CmXFxacr87N19h11SAlu0GgehHyV+K9oXwfMGRYOpqf+Nzr1OcWVy5GP/z83a1D+/ePDO2ZlNPn" +
            "luXC2oZksgkZMrOoMDNFptBKkEfAA/YlB7FW/0GUbMnHaApUM35xeCo+3AOnwCtV7ilAOpBua9WWvmgvlq6JRqCmarV4XDP9Sq7+" +
            "epTKiO+r6DhgQXwjdeLU6qifVMIibfDspkqg3kEIMDA0JvceekiSiYy89NLLZaLpFnnmBi85hUe5yG2I+o1F4f++og+ovZjrOJ2M" +
            "7bSNsfHh6I4d+wOFQstYvXhJgs2aZHHto5r3RVAM4hAT0RWNk9AoB913NDjUljTwUDD0HEI0NTVKEtXC5zHSAWkC4NsvvSYdNg6F" +
            "eCYEAAEkJKCZOAWBPx+Mq+ddDkB5OGkBSBkpW0dO1qDdmvr9+DfJZL/cf+RhOfbkM7K2sW6/8tLv1y8tnK22WvVlMgGv0qDv/nO8" +
            "oXyfxOiNBCxymVF+QjJncnH5Yuit994sTo7ujgwemDHyF8/LxcVlyZKQioanJIJUYJBJORA+se4k7JQyiYnU9Do4cuqZaJjgpzc1" +
            "j0MYYRApar4Y+wqRY4WwWgqG7oToFlWRb4oqjZ/g4kRvUadNpaXKGk3Oa0jeq7HjEwKHg6KRlMzM7pF7Dz+guRzv3eNvFC8tnK/b" +
            "dqvB58/R1HM0p+b6puWHJEb7ofPL0Rgjl9Ffrde8TP9QeGJ6NhQhh1VcZSfm1gac4EgcydG51RyWocEauyw1JcHU0QIDZySaAO/m" +
            "hBmUSg9aZGit2FLfKMk7r70hrao6oGrdrgeFi9zoN8VmCawPjNtGz+p0cdMHpS5ljzwySbBQKCnTkztZeXxW9uzd650+e6L+0iu/" +
            "z62uL9Rtz76AZ/wyr5inRd5+8/JDwOgTDBMry95//Oc5TGq43Xa8oeFhwJkKknIwNtaWhG2SECX0gllU112dNlYZMJP4OKoISApj" +
            "gTOUPLlyFSgfLM0Ts7xbR4Xe++Ob0vCB0efBwa+ASUzB7w8AmrZpqA2nNQGlAso5lzAFsq0CShuVMgNse+0fl/vve1QefOBhr1wp" +
            "dl577V+3Tnz5YbnVrJdIfbzmOd77jIsssz8+DjeWvwaMSk2HxakmUWkWR2y8XCxoJ62Rmclw/8SI1eo0jbWlRamwPKFEGbEgYaRD" +
            "Vwg092ES0araMCwfHEODSxolIeSTp+9/AGS9UpE///ENqVUx/V+7FXon0gaxarpU874NiLXGwlUZM58DEAWmidT42sfSSzo7IPcc" +
            "OioPPfiYBEMB57333ioff+/1zWJxowZRf0z69hWcyss0rKz3veWvAaMPkp9yGkgMuimj+EU9xVKRH0KEA0MTo8EsP5ho2R1jgwx8" +
            "KZ9nUa2NidW8HKYSDgyQ3dPFeibTj7YhHE744OeKdeCaxmj7a8zvvvU6GwxL+F18r/B1cQEotTy4+YylCJNtcbZJQqsEoTVgdlUr" +
            "fs2ClRyUu+++Xx599Em22ffaH3/8fuXNP76UX1q6WLa9ziWybX9g97imFr6Oojm/afkxwOiDyjWEo7rTxBur1CqRUmnLi8cT1tDE" +
            "ZKhvZNREKowCAebGlSXSCg1WAfFXIV/Nvzhk9mwq+VE/bvIl+KpqqMnygUGF/vTWG1KslZGJLodo4KcpCN1mUsc/KcIlOa8qW4BS" +
            "waHQ7J6yUTAUkb7+Ebn3yAPy2ONPct7vnPzik9qrr//75lfnThaxQOtETC+xyvA247ghYNQBfrf8WGBUpbA3Xt4L4Hp6zmBhazNY" +
            "Llc9eMQaGZsMjE/NmFYoZORyedaIV9lemiebV2U3A4RY2AIsPORKVWz2yTnqJRNQamSt6QunRXqAjYWvIjErtS2pYHqrqEsVdSmh" +
            "KGRPCPlrkEIdPsFbBg4MGdaH9elYj8zN7pUHH3pCHnnkMVQp5Zw4+Un11ddf3Dx95vOC7bbx4r13SbT9O9KyxjhucP+/C4p+/rHA" +
            "6L0KTj0S8nIMK0bz/YXNQiCX28RgGWZmYCgwPDVrxTNZo87m5NX1ZVldviLVPN4FoLRqFSGPIW1+WOGwJ9dm+2lniwCTTczlQl5W" +
            "N5bl/7z/mlyurV8lVAVBiRUJ8YEhNwxgHYjYxUM2g7j6LBfvu+uwPPXkr+XBBx9RJ8l5/8PjldeQlDOnTxYVFPTxfRQNFWpdov8/" +
            "ChQd7K0Ao/frJFeYMI0vIiDVV6nUgitra51ypeqkevsC0zt3BwdnZo1AT1qKBLBX1lZkDZO+nluSwtaKVAsb0izmkKC82EhVp5Bj" +
            "+/uyLH+sytwAAAULSURBVK1dlLe+fFtWCA3KSEUDW95CXQhTYRYNDtUqkXvBPwlHMkTK2+VpAHn6medl584d5FgWWm+++XLxT8df" +
            "2bx0eb5kOx0NDt8Diz9Qv+L8R4PCvT696fFWC7QaHQGmp7HkxyCYqUg0GZ6d3Rl/6OhjmQcPP5wZ7x82WwSaVz7/VK589rGszZ/A" +
            "XykQAJL3ZrZ7IwmWfDHvWC31WpexMC9e+lQu461DZj53qDuNW0gFFJy2eLxHts/twercLwcOHAKccanXy95fPnqv9O67rxfPnT9V" +
            "rVaLDZaGVjAYf2JQL1IXqMqRt1SU92+3qLQNWBI7QsefxJvcGwgG4v0DA5Ht23cn7r//kcx9hx6KJQkNOxtFo3Dpkmycn5f85XNS" +
            "Q4o8fjuge/BsLFQTc7xFquLTyhVZI9Zpwh0KhElqIQaHjI1OyNzcTjzZ7TI1NSuZ3gwbC2z39JmTjY8+fLf45akTlY2NtWa73ayx" +
            "1PKVYThvAAzS4v9+4JZBUUB+CjD6POAkM3jWuzh/EHAOszQyFEvEowOsS41N7oru23k4fe+eQ5HheNYKNNnbWS0YHpanXShJBYkq" +
            "s1W+irneIjd7qZaXGuvhEX7V1pMmXZHpk3RPVhLxpMTiCQmFw26t3nAuXDjT+vL0h6ULF07V1laXm/yGQH9ImoPsWHt2sTz2Kfqj" +
            "Dhz5j9srPxUYfStqpavUMky9CyvND4iMPQEzmA6GYhEW7sITw7PB6eGZ+OzYbGJqfCI4kM6YEYs8XquNE2yylQbXHv+mHSSfqpE1" +
            "OWZ+YCv8LtIlue2VSgX3ypWFDmmDGsfqOhnFjbUFACk1bdsp4ybNs6XjfVLI/KqtvUQ/8A1uXX145utyJ4DRxrQdDYx0A85Ed9O0" +
            "eYhff0zheKWCgUg0FctGejNDwWxm2Eol04GeZDLEzwQj2UxvMB5LB3p7h4IDo4PWysayQ/6ns1nYaJfLhUalnG+Vy3l7ayvnbm1u" +
            "tkmrtjpep+E5nQpbZxeZlo8hJHXa1OroL/vVo8Uu/LTyQ9H1rbSsHVGxVeepEo1Gl/l965eO09nGto2d1BlyrNnNUj5mLJyN6Ba2" +
            "ML85ZsdWIJMZDO7ZdW/02GO/6Y3Fs+TVc/bZs6e2vvjy09rW1mq70SyR9Wi24Q7yKG4dt56YxFxgG8YZ3nUOUBauvlcBUZf5jpQ7" +
            "Bcy1zihA2sGNTqeuP/O9QD1B5Rf3zjjGZgQvdMi265l2207gDPfUG6Xk3QfvDfX29RqJZNLIZHskGg86pVKuVirmC9DzJrEEfOGu" +
            "IwcrSMgiibBlbO8K7aqE3Ba58twPljsNzLdfprPHRhC/kvtweuCMrNsys3gl7K31SCDLfhLuB9Y3llNr64uteCJsrq8utnLrK6ye" +
            "dwrkaz5iPftjYqsVhq/SWMAbuWPq8u3Ofvf8lh287zZws8+6eM7vhL79lYJUZ7fWZttpkjL1o9srSAAuu5Pe2iym2LlN4N323nrr" +
            "ta3PPv9wrVwpfUwg/qI40T+TdVfJUwlUUr0lR437b6vcKfK97uX8UkXwtK67ph/CJLPgmmvX9d0JchP7TDf4j/grB/r6+pP5zTx5" +
            "k8ZnqN7vbDsIqW7pz2d+Mplee+mPPf4tVemv9UEHS1Rpf444udVqzmi2i9vYanaWz/9T7MaXfK8S8rODoh3/uVRJ34VwsP1D16uv" +
            "L5Cn/pDTY1nYDZKN+IPbaSko/naM62/9+T79X8XmSA5626YTAAAAAElFTkSuQmCC" },
    };
}

// 把視窗從所有擷取畫面中排除。Windows 10 2004 以前沒有這個功能（只會變成黑框），維持原本的塗黑做法
static class CaptureGuard
{
    const uint Normal = 0, Excluded = 0x11;
    const int FirstBuild = 19041;
    [DllImport("user32.dll", SetLastError = true)] static extern bool SetWindowDisplayAffinity(IntPtr window, uint affinity);
    public static readonly bool Supported = Build() >= FirstBuild;

    static int Build()
    {
        int build;
        object value = Microsoft.Win32.Registry.GetValue(@"HKEY_LOCAL_MACHINE\SOFTWARE\Microsoft\Windows NT\CurrentVersion", "CurrentBuildNumber", "");
        return int.TryParse(value as string, out build) ? build : 0;
    }

    public static bool Apply(IntPtr window, bool exclude)
    {
        if (!Supported) return false;
        if (SetWindowDisplayAffinity(window, exclude ? Excluded : Normal)) return true;
        Log.Write("capture_guard_failed", "error=" + Marshal.GetLastWin32Error());
        return false;
    }
}

class ScreenWatcher
{
    const double IconMatch = 0.7;
    static readonly double[] Scales = { 1, 0.95, 0.9, 0.85, 0.8, 0.75, 0.7, 0.65, 0.6, 0.55, 0.5, 1.05, 1.1, 1.2, 1.3, 1.4, 1.5 };
    readonly Ini cfg;
    readonly List<ScreenTarget> targets;
    double knownScale;
    int cycle;
    bool locked, tryKnown;
    double lastSeen;
    Rectangle area, scan;
    bool tracking, wide; // 上一次是否找到圖示；目前是否搜尋整個螢幕（而非框選範圍）
    Rectangle near;      // 最近 60 秒內找到圖示的位置附近
    const int WideEvery = 10, SweepEvery = 5, SweepPixels = 600000;
    const int LookEvery = 4;
    int idle, looks;
    double reported, bestScore;
    static Rectangle WholeScreen { get { return SystemInformation.VirtualScreen; } }
    double petLevel;
    // 四種辨識各有自己的執行緒與鎖，互不等待：BUFF 欄用 this，其餘如下。需要同時持有時一律先鎖 this
    readonly object petLock = new object(), moonLock = new object();
    public void ApplyLevels()
    {
        lock (this)
        {
            foreach (ScreenTarget t in targets) t.ApplyLevels();
            lock (petLock) petLevel = ScreenTarget.Level("pet27", "numberlevel", 80);
            lock (moonLock) Moons.ApplyLevels();
        }
    }
    public ScreenTarget Target(string id) { lock (this) return targets.Find(t => t.Id == id); }
    Bitmap number = Program.LoadMatch("pet27");
    NumberFinder[] numbers;
    double numberScale;
    Rectangle petArea, petScan;
    double petLast;
    readonly List<KeyValuePair<Point, double>> petSeen = new List<KeyValuePair<Point, double>>();
    readonly List<Point> petUsed = new List<Point>();
    public volatile bool PetWanted;
    public bool AreaSet { get { return cfg.Num("area.w", 0) > 0; } }
    public bool PetAreaSet { get { return cfg.Num("pet.w", 0) > 0; } }
    public bool MoonAreaSet { get { return cfg.Num("moon.w", 0) > 0; } }
    // 風之水晶球、命運的預言書共用的辨識區域。不能用計時器 id：id.x / id.y 是懸浮圖示位置
    public const string EffectAreaId = "windarea";
    public static readonly string[] EffectIds = { "wind", "BookofFate" };
    public bool EffectAreaSet { get { return cfg.Num(EffectAreaId + ".w", 0) > 0; } }
    Rectangle moonArea; // 沒框選月像區域時是空的，不辨識月像

    public volatile bool Halted; // 框選畫面時暫停辨識
    public double KnownScale { get { lock (this) return knownScale; } }

    // 例外：按下指定鍵後，超越欄暫停偵測一小段時間
    public const int PauseKeyCount = 10;
    public const double PauseSeconds = 0.8;
    public readonly KeySlot[] PauseKeys = new KeySlot[PauseKeyCount];
    double skipUntil; // UI 執行緒寫、偵測執行緒讀
    public void ExceptKey(int key, double now)
    {
        if (key == 0 || cfg.Num("except.on", 0) == 0 || !Array.Exists(PauseKeys, k => k.Key == key)) return;
        Interlocked.Exchange(ref skipUntil, now + PauseSeconds);
        Log.Write("except_key", "key=" + KeyListener.Name(key));
    }
    bool Skipping(double now) { return cfg.Num("except.on", 0) != 0 && now < Interlocked.CompareExchange(ref skipUntil, 0, 0); }

    public ScreenWatcher(Ini cfg, List<ScreenTarget> targets)
    {
        this.cfg = cfg; this.targets = targets;
        RefreshOwn();
        for (int i = 0; i < PauseKeys.Length; i++) PauseKeys[i] = new KeySlot(cfg, "except.key" + i, "排除鍵 " + (i + 1));
        double saved = cfg.Num("chowall.scale", 0);
        locked = ScreenTarget.ValidScale(saved);
        knownScale = locked ? saved : 1;
        UseKnown();
        ApplyLevels();
        ApplyArea();
        ApplyPet();
        ApplyMoon();
        Moons.Load(cfg, 0);
    }

    void ApplyMoon() { moonArea = MoonAreaSet ? Area("moon") : Rectangle.Empty; }
    public void SetMoon(Rectangle r)
    {
        SaveArea("moon", r);
        lock (moonLock) { ApplyMoon(); Moons.Forget(cfg); }
    }

    void UseScale(double scale) { foreach (ScreenTarget t in targets) t.UseScale(scale); }
    void UseKnown() { foreach (ScreenTarget t in targets) t.UseScale(t.OwnScale > 0 ? t.OwnScale : knownScale); }

    void ApplyArea()
    {
        area = Area("area");
        scan = area;
        tracking = wide = false;
        near = Rectangle.Empty;
        Log.Write("area", "area=" + area + " screen=" + WholeScreen + " scale=" + knownScale.ToString("0.000", CultureInfo.InvariantCulture));
    }

    void ApplyPet()
    {
        petArea = Area("pet");
        petScan = petArea;
        petSeen.Clear();
    }

    public Rectangle Area(string id)
    {
        if (cfg.Num(id + ".w", 0) <= 0) return Screen.PrimaryScreen.Bounds;
        return new Rectangle((int)cfg.Num(id + ".x", 0), (int)cfg.Num(id + ".y", 0), (int)cfg.Num(id + ".w", 0), (int)cfg.Num(id + ".h", 0));
    }

    void SaveArea(string id, Rectangle r)
    {
        cfg.Set(id + ".x", r.X); cfg.Set(id + ".y", r.Y); cfg.Set(id + ".w", r.Width); cfg.Set(id + ".h", r.Height);
        cfg.Save();
    }

    public void SetEffectArea(Rectangle r)
    {
        lock (this)
        {
            // 重新框選代表畫面可能改過，圖示大小重新偵測
            cfg.Set(EffectAreaId + ".side", ""); LearnedSide = 0;
            SaveArea(EffectAreaId, r);
            lock (ownLock) foreach (ScreenTarget t in ownTargets) t.Load();
        }
    }

    public void SetPet(Rectangle r)
    {
        SaveArea("pet", r);
        lock (petLock) ApplyPet();
    }

    public void SetArea(Rectangle r)
    {
        SaveArea("area", r);
        lock (this) ApplyArea();
    }

    public void Reload(double scale)
    {
        lock (this)
        {
            lock (ownLock) foreach (ScreenTarget t in targets) t.Load();
            lock (petLock) { number = Program.LoadMatch("pet27"); numbers = null; }
            if (scale > 0) { knownScale = scale; locked = true; cfg.Set("chowall.scale", scale); cfg.Save(); }
            UseKnown();
            ApplyArea();
            lock (petLock) petScan = petArea;
        }
    }

    public void SetTarget(string id, ScreenTarget made)
    {
        lock (this)
        {
            targets.RemoveAll(t => t.Id == id);
            if (made != null) { made.UseScale(made.OwnScale > 0 ? made.OwnScale : knownScale); targets.Add(made); }
            RefreshOwn();
        }
    }

    public static Bitmap Grab(Rectangle r)
    {
        var b = new Bitmap(r.Width, r.Height, PixelFormat.Format32bppArgb);
        using (Graphics g = Graphics.FromImage(b)) g.CopyFromScreen(r.Location, Point.Empty, r.Size);
        return b;
    }

    // 以下三個 Check 方法各由一條執行緒呼叫。擷取畫面時不可持有鎖：Cover 會查詢介面執行緒的視窗，介面若同時在等這把鎖可能互相卡死
    public void CheckBuffs(double now, IEnumerable<Form> own)
    {
        Rectangle buffs, pets;
        bool wanted;
        lock (this) { buffs = scan; wanted = targets.Exists(t => t.On && t.AreaId == null); }
        Shot s = wanted ? Capture(buffs, own) : null;
        if (s != null) lock (this) if (scan == buffs) Search(now, s);
        if (!PetWanted) return;
        lock (petLock) pets = petScan;
        if (s == null || pets != buffs) s = Capture(pets, own);
        if (s != null) lock (petLock) if (petScan == pets) SearchPet(now, s);
    }

    // 月像只在框選的月像區域內辨識
    public readonly MoonDetector Moons = new MoonDetector();
    public void CheckMoon(double now, IEnumerable<Form> own)
    {
        Rectangle area;
        lock (moonLock) area = Moons.Wanted ? moonArea : Rectangle.Empty;
        if (area.IsEmpty) { lock (moonLock) Moons.Clear(); return; }
        Shot s = Capture(area, own);
        if (s != null) lock (moonLock) if (moonArea == area) Moons.Search(now, s);
    }
    public void ReloadMoons(int side) { lock (moonLock) Moons.Load(cfg, side); }

    // Debuff 區域由自己的執行緒辨識，不必等 BUFF 欄、寵物、月像辨識完成
    readonly object ownLock = new object();
    ScreenTarget[] ownTargets = new ScreenTarget[0];
    public volatile int LearnedSide; // 介面執行緒讀取後存檔
    void RefreshOwn() { lock (ownLock) ownTargets = targets.Where(t => t.AreaId != null).ToArray(); }

    // 強者排熱：讀血條右上角的層數
    public readonly DigitReader Digits = new DigitReader();
    public volatile bool BossWanted;
    readonly Queue<int> bossReads = new Queue<int>();
    const int BossThreshold = 200; // 層數是白字；低於這個亮度視為背景
    // 層數在 Boss血條區域的右半邊
    public Rectangle BossNumberArea()
    {
        if (!EffectAreaSet) return Rectangle.Empty;
        Rectangle bar = Area(EffectAreaId);
        return new Rectangle(bar.X + bar.Width / 2, bar.Y, bar.Width - bar.Width / 2, bar.Height);
    }
    public void CheckBoss(double now, IEnumerable<Form> own)
    {
        Rectangle r = BossWanted ? BossNumberArea() : Rectangle.Empty;
        if (r.IsEmpty) return;
        Shot s = Capture(r, own);
        if (s == null) return;
        int value = Digits.Read(DigitReader.Mask(s, BossThreshold));
        lock (bossReads) bossReads.Enqueue(value);
    }
    public int[] TakeBossReads()
    {
        lock (bossReads) { int[] reads = bossReads.ToArray(); bossReads.Clear(); return reads; }
    }

    // 有獨立框選區域的目標（風之水晶球、命運的預言書）：只在該區域辨識，沒框選就不辨識
    public void CheckOwnAreas(double now, IEnumerable<Form> own)
    {
        ScreenTarget[] mine;
        lock (ownLock) mine = ownTargets;
        Shot s = null;
        Rectangle r = Rectangle.Empty;
        foreach (ScreenTarget t in mine)
        {
            Rectangle wanted = t.On && cfg.Num(t.AreaId + ".w", 0) > 0 ? Area(t.AreaId) : Rectangle.Empty;
            if (wanted != r) { r = wanted; s = r.IsEmpty ? null : Capture(r, own); } // 共用區域只擷取一次
            lock (ownLock)
            {
                if (s == null) { t.Disarm(); continue; }
                SearchOwn(now, s, t, r.Location);
                int learned = t.Debuff.LearnedSide;
                if (learned == 0 || !EffectIds.Contains(t.Id)) continue;
                LearnedSide = learned;
                foreach (ScreenTarget other in mine) if (other.AreaId == t.AreaId) other.Debuff.Adopt(learned);
            }
        }
    }

    void SearchOwn(double now, Shot s, ScreenTarget t, Point origin)
    {
        double score = t.Debuff.Find(s, t.IconLevel);
        bool found = score >= t.IconLevel;
        t.IconScore = score;
        t.LogVisible(found, score, new Point(origin.X + t.Debuff.Found.X, origin.Y + t.Debuff.Found.Y), t.Debuff.Scale);
        if (found) t.ReadNumber(s, t.Debuff.Found); else t.Reading = -1;
        if (EffectIds.Contains(t.Id)) t.SeeDebuff(now, s, found); else t.UpdateNumber(now, found);
    }

    static Shot Capture(Rectangle r, IEnumerable<Form> own)
    {
        using (Bitmap b = Masked(r, own)) return b == null ? null : new Shot(b);
    }

    // 擷取指定範圍並塗黑自己的視窗；無法擷取（例如電腦鎖定中）時回傳 null
    public static Bitmap Masked(Rectangle r, IEnumerable<Form> own)
    {
        Bitmap b = null;
        try
        {
            b = Grab(r);
            using (Graphics g = Graphics.FromImage(b))
                foreach (Form w in own)
                {
                    var overlay = w as TimerWindow;
                    if (w.Visible && (overlay == null || !overlay.Unseen)) Cover(g, w, r); // 已排除的懸浮圖示不會出現在擷取畫面中
                }
            return b;
        }
        catch (Win32Exception e)
        {
            if (b != null) b.Dispose();
            Log.Write("capture_failed", "error=" + e.Message);
            return null;
        }
    }

    [DllImport("user32.dll")] static extern IntPtr WindowFromPoint(Point p);
    [DllImport("user32.dll")] static extern IntPtr GetAncestor(IntPtr window, uint flags);

    // 把自己的視窗塗黑，避免把自己的圖示當成增益。設定視窗被遊戲蓋住的部分不可塗黑，否則會遮掉遊戲畫面
    static void Cover(Graphics g, Form w, Rectangle r)
    {
        const int Cell = 16;
        const uint Root = 2;
        Rectangle part = Rectangle.Intersect(w.Bounds, r);
        if (part.IsEmpty) return;
        if (w.TopMost) { g.FillRectangle(Brushes.Black, part.X - r.X, part.Y - r.Y, part.Width, part.Height); return; }
        IntPtr self = w.Handle;
        // 不對標題列做命中測試：WindowFromPoint 打到最小化/關閉鈕會讓按鈕反覆反白閃爍。標題列改用下方內容區的判斷結果
        int clientTop = w.RectangleToScreen(w.ClientRectangle).Top;
        for (int y = part.Y; y < part.Bottom; y += Cell)
            for (int x = part.X; x < part.Right; x += Cell)
            {
                Rectangle c = Rectangle.Intersect(new Rectangle(x, y, Cell, Cell), part);
                if (GetAncestor(WindowFromPoint(new Point(c.X + c.Width / 2, Math.Max(c.Y + c.Height / 2, clientTop + 1))), Root) != self) continue;
                g.FillRectangle(Brushes.Black, c.X - r.X, c.Y - r.Y, c.Width, c.Height);
            }
    }

    // 剛使用的寵物道具：框選範圍左半為 1，右半為 2
    public int[] TakePets()
    {
        lock (petUsed)
        {
            int middle = petArea.X + petArea.Width / 2;
            int[] used = petUsed.Select(p => p.X < middle ? 1 : 2).ToArray();
            petUsed.Clear();
            return used;
        }
    }

    void SearchPet(double now, Shot s)
    {
        double shared = Interlocked.CompareExchange(ref knownScale, 0, 0);
        if (numbers == null || numberScale != shared)
        {
            numberScale = shared;
            numbers = new[] { StartNumber.NativeScale, StartNumber.NativeScale + 0.05, StartNumber.NativeScale - 0.05, shared }.Distinct().Select(v => new NumberFinder(number, v)).ToArray();
        }
        Rectangle from = petScan;
        foreach (Point p in numbers.SelectMany(f => f.FindAll(s, petLevel)))
        {
            petLast = now;
            petScan = Rectangle.Intersect(new Rectangle(from.X + p.X - 130, from.Y + p.Y - 80, 280, 180), petArea);

            var q = new Point(from.X + p.X, from.Y + p.Y);
            int i = petSeen.FindIndex(k => Math.Abs(k.Key.X - q.X) < 10 && Math.Abs(k.Key.Y - q.Y) < 10);
            if (i < 0 || now - petSeen[i].Value >= 5) lock (petUsed) petUsed.Add(q);
            if (i >= 0) petSeen.RemoveAt(i);
            petSeen.Add(new KeyValuePair<Point, double>(q, now));
        }
        if (now - petLast > 60) petScan = petArea;
    }

    void Search(double now, Shot s)
    {
        if (!locked && !wide)
        {
            tryKnown = !tryKnown;
            if (!tryKnown) cycle = (cycle + 1) % Scales.Length;
            if (tryKnown) UseKnown(); else UseScale(Scales[cycle]);
        }
        if (!tracking && !wide)
        {
            if (idle % SweepEvery == 0 && s.W * s.H <= SweepPixels) Sweep(s);
            Report(now, s);
        }
        Rectangle found = Rectangle.Empty;
        turn++;
        foreach (ScreenTarget t in targets)
        {
            if (t.AreaId != null) continue;
            if (!t.On) { t.Gone = true; t.Stack = 0; t.Disarm(); continue; }
            double score = t.Finder.Find(s, IconMatch);
            if (score < t.IconLevel && locked && ProbeNow(t, s, now))
            {
                double own = t.Probe(s, knownScale, IconMatch);
                if (own > 0) score = Refine(t, s, own);
            }
            if (score >= t.IconLevel) t.LastFound = now;
            t.IconScore = score; t.NumberScore = 0;
            t.LogVisible(score >= t.IconLevel, score, new Point(scan.X + t.Finder.Found.X, scan.Y + t.Finder.Found.Y), t.Finder.Scale);
            if (t.Stacks && now - t.StackTime > 2) t.Stack = 0;
            if (score < t.IconLevel) { t.Gone = true; t.Reading = -1; if (t.Stacks && locked) t.FlowGone(now); else t.ForgetStack(); t.UpdateNumber(now, false); continue; }
            if (!locked) LockScale(t, s, score);
            t.ReadNumber(s, t.Finder.Found);

            found = Around(found, t.Finder.Found);

            if (t.Stacks) { t.SeeFlow(now, s); continue; }
            if (t.Id == "chowall") { t.UpdateStart(t.ReadStartAny(s, now, scan.Location), Skipping(now)); continue; }
            if (t.Id == "enc") { t.SeeRefreshable(now, s); continue; }
            if (t.AnyNumber) { t.UpdateNumber(now, t.IconOnly || t.Finder.HasNumber(s), t.IconOnly ? 0 : t.ReadStart(s)); continue; }

            if (t.ReadStart(s) < t.NumberLevel) { t.Gone = true; continue; }
            if (t.Gone && (t.LastDigits < 0 || now - t.LastDigits >= 0.4)) t.Seen = true;
            t.Gone = false;
            t.LastDigits = now;
        }
        if (!found.IsEmpty)
        {
            lastSeen = now;
            tracking = true;
            found.Offset(scan.Location);
            near = Rectangle.Intersect(found, AreaSet ? area : WholeScreen);
            // 框選範圍一律一起看：離已找到的圖示太遠的新圖示才不會漏掉
            // 範圍太大時每幾次看一次，避免占用太多效能
            looks++;
            scan = area.Width * area.Height <= SweepPixels || looks % LookEvery == 0 ? Rectangle.Union(near, area) : near;
            wide = false;
            return;
        }
        tracking = false;
        if (now - lastSeen > 60) { locked = false; near = Rectangle.Empty; }
        scan = NextScan();
    }

    // 沒找到圖示時，輪流搜尋框選範圍與上次找到的位置；沒有框選才搜尋整個螢幕。
    // 有框選就不看範圍外：瀏覽器、聊天視窗裡的同款圖片會造成誤觸發
    Rectangle NextScan()
    {
        idle++;
        bool small = area.Width * area.Height <= SweepPixels;
        wide = !AreaSet && idle % WideEvery == 0 && (small || near.IsEmpty);
        if (wide) return WholeScreen;
        if (near.IsEmpty || (small && (idle % 2 == 0 || idle % SweepEvery == 0))) return area;
        return near;
    }

    // 目前的縮放比例找不到任何圖示時，在框選範圍內逐一嘗試其他比例
    void Sweep(Shot s)
    {
        double best = 0, scale = knownScale;
        foreach (double v in new[] { knownScale }.Concat(Scales))
        {
            foreach (ScreenTarget t in targets)
            {
                if (!t.On || t.AreaId != null) continue;
                double m = t.NewFinder(v).Find(s, IconMatch);
                if (m > best) { best = m; scale = v; }
            }
            if (v == knownScale && best >= IconMatch) break;
        }
        if (best > bestScore) { bestScore = best; s.Save(Program.PathOf("recognition_best.png")); }
        if (best < IconMatch) return;
        knownScale = scale; locked = true;
        UseKnown();
    }

    // 找不到圖示時，每 10 秒記錄一次目前看到的狀況
    void Report(double now, Shot s)
    {
        if (now - reported < 10) return;
        reported = now;
        Log.Write("searching", string.Format(CultureInfo.InvariantCulture, "best={0:0.00} brightness={1:0.0} scale={2:0.000}", bestScore, s.Brightness(), knownScale));
    }

    static Rectangle Around(Rectangle found, Rectangle near)
    {
        near.Inflate(near.Width * 11, near.Height * 5);
        return found.IsEmpty ? near : Rectangle.Union(found, near);
    }

    // 範圍小時每個找不到的圖示都試；範圍大時輪流，避免占用太多效能
    int turn;
    bool ProbeNow(ScreenTarget t, Shot s, double now)
    {
        if (t.OwnScale > 0 && now - t.LastFound < 60) return false; // 太久沒看到就重新確認，遊戲介面大小可能改過
        return s.W * s.H <= SweepPixels || targets[turn % targets.Count] == t;
    }

    // 以剛找到的大小為中心，逐一像素找出最吻合的大小並記住
    double Refine(ScreenTarget t, Shot s, double from)
    {
        t.UseScale(from);
        double best = t.Finder.Find(s, IconMatch), scale = from;
        Rectangle near = t.Finder.Found;
        near.Inflate(near.Width / 2, near.Height / 2);
        int side = (int)Math.Round(44 * from);
        for (int v = side - 4; v <= side + 4; v++)
        {
            if (v == side || !ScreenTarget.ValidScale(v / 44.0)) continue;
            double m = t.NewFinder(v / 44.0).Find(s, IconMatch, near);
            if (m > best) { best = m; scale = v / 44.0; }
        }
        t.OwnScale = scale;
        t.UseScale(scale);
        Log.Write("icon_size", string.Format(CultureInfo.InvariantCulture, "id={0} side={1} score={2:0.00}", t.Id, (int)Math.Round(44 * scale), best));
        return t.Finder.Find(s, IconMatch, near);
    }

    void LockScale(ScreenTarget t, Shot s, double score)
    {
        Rectangle near = t.Finder.Found;
        near.Inflate(near.Width, near.Height);
        double best = t.Finder.Scale;
        foreach (double v in Scales.Concat(new[] { knownScale }))
        {
            double m = t.NewFinder(v).Find(s, IconMatch, near);
            if (m > score) { score = m; best = v; }
        }
        locked = true;
        knownScale = best;
        if (score >= ScreenTarget.SureMatch) t.OwnScale = best;
        UseKnown();
        t.Finder.Find(s, IconMatch, near);
    }
}

class KeyListener : NativeWindow
{
    [StructLayout(LayoutKind.Sequential)]
    struct Device { public ushort Page, Usage; public uint Flags; public IntPtr Target; }
    [DllImport("user32.dll", SetLastError = true)]
    static extern bool RegisterRawInputDevices(Device[] d, uint count, uint size);
    [DllImport("user32.dll")]
    static extern uint GetRawInputData(IntPtr raw, uint command, byte[] data, ref uint size, uint headerSize);

    readonly HashSet<int> down = new HashSet<int>();
    readonly Action<int> pressed;

    public KeyListener(Action<int> pressed)
    {
        this.pressed = pressed;
        CreateHandle(new CreateParams());
        var d = new[] { new Device { Page = 1, Usage = 6, Flags = 0x100, Target = Handle } };
        if (!RegisterRawInputDevices(d, 1, (uint)Marshal.SizeOf(typeof(Device)))) throw new Win32Exception();
    }

    protected override void WndProc(ref Message m)
    {
        if (m.Msg == 0xFF) Read(m.LParam);
        base.WndProc(ref m);
    }

    void Read(IntPtr raw)
    {
        int header = 8 + IntPtr.Size * 2;
        var b = new byte[header + 24];
        uint size = (uint)b.Length;
        if (GetRawInputData(raw, 0x10000003, b, ref size, (uint)header) == uint.MaxValue || BitConverter.ToInt32(b, 0) != 1) return;
        int scan = BitConverter.ToUInt16(b, header), flags = BitConverter.ToUInt16(b, header + 2), key = BitConverter.ToUInt16(b, header + 6);
        if (key == 0 || key >= 255) return;
        bool right = (flags & 2) != 0;
        if (key == 0x10) key = scan == 0x36 ? 0xA1 : 0xA0;
        else if (key == 0x11) key = right ? 0xA3 : 0xA2;
        else if (key == 0x12) key = right ? 0xA5 : 0xA4;
        if ((flags & 1) != 0) down.Remove(key);
        else if (down.Add(key)) pressed(key);
    }

    public static string Name(int key)
    {
        if (key == 0) return "無";
        if (key >= 0x30 && key <= 0x39) return ((char)key).ToString();
        if (key >= 0x60 && key <= 0x69) return "數字鍵 " + (key - 0x60);
        switch (key)
        {
            case 0xA0: return "左 Shift"; case 0xA1: return "右 Shift";
            case 0xA2: return "左 Ctrl"; case 0xA3: return "右 Ctrl";
            case 0xA4: return "左 Alt"; case 0xA5: return "右 Alt";
            case 0x25: return "←"; case 0x26: return "↑"; case 0x27: return "→"; case 0x28: return "↓";
            case 0x15: return "韓/英"; case 0x19: return "漢字"; case 0x0D: return "Enter";
            case 0x14: return "CapsLock"; case 0x1B: return "Esc"; case 0x09: return "Tab"; case 0x08: return "Backspace";
            case 0x6A: return "數字鍵 *"; case 0x6B: return "數字鍵 +"; case 0x6D: return "數字鍵 -"; case 0x6E: return "數字鍵 ."; case 0x6F: return "數字鍵 /";
            case 0x20: return "Space"; case 0x21: return "PageUp"; case 0x22: return "PageDown";
            case 0xC0: return "`"; case 0xBD: return "-"; case 0xBB: return "="; case 0xDB: return "["; case 0xDD: return "]";
            case 0xDC: return "\\"; case 0xBA: return ";"; case 0xDE: return "'"; case 0xBC: return ","; case 0xBE: return "."; case 0xBF: return "/";
        }
        return ((Keys)key).ToString();
    }
}

// 辨識紀錄（offlinetimer.log，每次啟動重新建立），用來查辨識不到的原因
static class Log
{
    static readonly object gate = new object();
    static readonly string path = Program.PathOf("offlinetimer.log");
    static bool enabled = true;

    public static void Start() { lock (gate) Try(() => File.Delete(path)); }
    public static void Write(string name, string fields)
    {
        string line = DateTime.Now.ToString("HH:mm:ss.fff", CultureInfo.InvariantCulture) + " event=" + name + " " + fields + Environment.NewLine;
        lock (gate) if (enabled) Try(() => File.AppendAllText(path, line));
    }
    static void Try(Action write)
    {
        try { write(); }
        catch (IOException) { enabled = false; }
        catch (UnauthorizedAccessException) { enabled = false; }
    }
}

static class Sound
{
    public static Ini Cfg;
    [DllImport("winmm.dll", CharSet = CharSet.Unicode)]
    static extern int mciSendString(string command, System.Text.StringBuilder result, int length, IntPtr callback);

    public static bool On(string id) { return Cfg.Num(id + ".snd", 0) != 0; }
    public static string FileOf(string id)
    {
        return Cfg[id + ".sndfile", Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.Windows), "Media\\Windows Ding.wav")];
    }
    public static void Play(string id) { if (On(id)) Play(id, FileOf(id), (int)Cfg.Num(id + ".sndvol", 70)); }
    public static bool Play(string id, string file, int volume)
    {
        string alias = "snd_" + id.Replace('.', '_');
        mciSendString("close " + alias, null, 0, IntPtr.Zero);
        if (mciSendString("open \"" + file + "\" type mpegvideo alias " + alias, null, 0, IntPtr.Zero) != 0) return false;
        mciSendString("setaudio " + alias + " volume to " + volume * 10, null, 0, IntPtr.Zero);
        return mciSendString("play " + alias, null, 0, IntPtr.Zero) == 0;
    }
}

// 目前開啟的一個視窗
class OpenWindow
{
    public IntPtr Handle;
    public string Process, Title;
    public static string Short(string text) { return text.Length <= 40 ? text : text.Substring(0, 40) + "…"; }
    public override string ToString() { return Short(Title) + "（" + Process + "）"; }
}

// 存在設定檔裡的視窗座標，一個軟體一筆（gamewin.編號.*）
class SavedWindow
{
    readonly Ini cfg;
    readonly string key;
    SavedWindow(Ini cfg, int n) { this.cfg = cfg; key = "gamewin." + n.ToString(CultureInfo.InvariantCulture) + "."; }
    public string Process { get { return cfg[key + "process", ""]; } }
    public string Title { get { return cfg[key + "title", ""]; } }
    public int X { get { return (int)cfg.Num(key + "x", 0); } }
    public int Y { get { return (int)cfg.Num(key + "y", 0); } }
    public void SetX(int x) { cfg.Set(key + "x", x); cfg.Save(); }
    public void SetY(int y) { cfg.Set(key + "y", y); cfg.Save(); }
    public void Remove() { cfg.RemoveAll(key); cfg.Save(); }

    const int Most = 20;
    public static List<SavedWindow> All(Ini cfg) { return Enumerable.Range(1, Most).Select(n => new SavedWindow(cfg, n)).Where(w => w.Process != "").ToList(); }

    // 同一個程式、同一個標題再存一次就是更新座標；存滿時覆蓋最後一筆
    public static void Add(Ini cfg, OpenWindow w, Point place)
    {
        SavedWindow to = All(cfg).Find(x => x.Process == w.Process && x.Title == w.Title)
            ?? Enumerable.Range(1, Most).Select(n => new SavedWindow(cfg, n)).FirstOrDefault(x => x.Process == "") ?? new SavedWindow(cfg, Most);
        cfg.Set(to.key + "process", w.Process); cfg.Set(to.key + "title", w.Title);
        cfg.Set(to.key + "x", place.X); cfg.Set(to.key + "y", place.Y);
        cfg.Save();
    }
}

// 列出其他軟體的視窗、讀取與移動位置。只呼叫 Windows 的視窗管理功能，不碰遊戲程式本身
static class GameWindows
{
    delegate bool Visit(IntPtr window, IntPtr data);
    struct Edges { public int Left, Top, Right, Bottom; }
    [DllImport("user32.dll")] static extern bool EnumWindows(Visit visit, IntPtr data);
    [DllImport("user32.dll")] static extern bool IsWindowVisible(IntPtr window);
    [DllImport("user32.dll")] static extern bool IsIconic(IntPtr window);
    [DllImport("user32.dll")] static extern bool IsZoomed(IntPtr window);
    [DllImport("user32.dll")] static extern bool ShowWindowAsync(IntPtr window, int command);
    [DllImport("user32.dll")] static extern int GetWindowLong(IntPtr window, int index);
    [DllImport("user32.dll", CharSet = CharSet.Unicode)] static extern int GetWindowText(IntPtr window, System.Text.StringBuilder text, int length);
    [DllImport("user32.dll")] static extern uint GetWindowThreadProcessId(IntPtr window, out uint process);
    [DllImport("user32.dll")] static extern bool GetWindowRect(IntPtr window, out Edges edges);
    [DllImport("user32.dll", SetLastError = true)] static extern bool SetWindowPos(IntPtr window, IntPtr after, int x, int y, int w, int h, uint flags);
    [DllImport("dwmapi.dll")] static extern int DwmGetWindowAttribute(IntPtr window, int attribute, out int value, int size);

    public static List<OpenWindow> List()
    {
        var found = new List<OpenWindow>();
        uint self = (uint)Process.GetCurrentProcess().Id;
        EnumWindows((window, data) =>
        {
            const int ExStyle = -20, ToolWindow = 0x80, Cloaked = 14;
            if (!IsWindowVisible(window) || (GetWindowLong(window, ExStyle) & ToolWindow) != 0) return true;
            int cloaked; // 在背景暫停、畫面上看不到的市集程式
            if (DwmGetWindowAttribute(window, Cloaked, out cloaked, 4) == 0 && cloaked != 0) return true;
            var title = new System.Text.StringBuilder(256);
            if (GetWindowText(window, title, title.Capacity) == 0) return true;
            uint id;
            GetWindowThreadProcessId(window, out id);
            string process = id == self ? null : NameOf(id);
            if (process != null) found.Add(new OpenWindow { Handle = window, Process = process, Title = title.ToString() });
            return true;
        }, IntPtr.Zero);
        return found;
    }

    static string NameOf(uint id)
    {
        try { using (Process p = Process.GetProcessById((int)id)) return p.ProcessName; }
        catch (ArgumentException) { return null; } // 剛好在列出時關閉
        catch (InvalidOperationException) { return null; }
    }

    // 讀取左上角座標；不能讀時回傳原因
    public static string Locate(IntPtr window, out Point place)
    {
        place = Point.Empty;
        if (IsIconic(window)) return "這個視窗目前最小化，請先還原再儲存。";
        if (IsZoomed(window)) return "這個視窗目前最大化，請先改成視窗模式再儲存。";
        Edges r;
        if (!GetWindowRect(window, out r)) return "找不到這個視窗，可能已經關閉。請按「重新整理」。";
        place = new Point(r.Left, r.Top);
        return null;
    }

    // 標題可能會變（例如瀏覽器），所以同程式中標題相同的優先，沒有才用第一個
    public static OpenWindow Match(List<OpenWindow> open, string process, string title)
    {
        List<OpenWindow> same = open.FindAll(w => string.Equals(w.Process, process, StringComparison.OrdinalIgnoreCase));
        return same.Find(w => w.Title == title) ?? same.FirstOrDefault();
    }

    // 移到儲存的座標；失敗時回傳原因
    public static string Move(SavedWindow saved)
    {
        const uint NoSize = 1, NoOrder = 4, NoActivate = 0x10, Async = 0x4000; // Async：對方沒有回應時不會卡住本程式
        const int Restore = 9, Grip = 40;
        OpenWindow w = Match(List(), saved.Process, saved.Title);
        if (w == null) return "找不到「" + saved.Process + "」的視窗，請先開啟它。";
        // 座標不在任何螢幕上（例如拔掉了副螢幕）就不移動，避免視窗消失
        var bar = new Rectangle(saved.X, saved.Y, Grip * 4, Grip);
        if (!Screen.AllScreens.Any(s => s.Bounds.IntersectsWith(bar))) return "座標 " + saved.X + ", " + saved.Y + " 不在目前的螢幕範圍內，沒有移動。";
        if (IsZoomed(w.Handle)) return "這個視窗目前最大化，請先改成視窗模式再移動。";
        if (IsIconic(w.Handle))
        {
            ShowWindowAsync(w.Handle, Restore);
            for (int i = 0; i < 20 && IsIconic(w.Handle); i++) Thread.Sleep(25);
        }
        bool asked = SetWindowPos(w.Handle, IntPtr.Zero, saved.X, saved.Y, 0, 0, NoSize | NoOrder | NoActivate | Async);
        int code = Marshal.GetLastWin32Error();
        if (!asked)
        {
            Log.Write("window_move_failed", "process=" + w.Process + " code=" + code);
            return "Windows 不允許移動這個視窗（錯誤 " + code + "）。";
        }
        var place = new Point();
        for (int i = 0; i < 20; i++)
        {
            if (Locate(w.Handle, out place) == null && place.X == saved.X && place.Y == saved.Y) { Log.Write("window_moved", "process=" + w.Process + " to=" + place); return null; }
            Thread.Sleep(25);
        }
        Log.Write("window_move_ignored", "process=" + w.Process + " at=" + place);
        return "視窗沒有移到指定位置（目前在 " + place.X + ", " + place.Y + "）。全螢幕模式的遊戲無法移動，請改用視窗模式。";
    }
}

// 放大顯示範例圖片；點一下或按 Esc 關閉
class ExampleWindow : Form
{
    public ExampleWindow(string title, Image image)
    {
        Text = title;
        FormBorderStyle = FormBorderStyle.FixedDialog; MaximizeBox = MinimizeBox = false; ShowInTaskbar = false;
        StartPosition = FormStartPosition.CenterScreen; KeyPreview = true; BackColor = Ui.Back;
        TopMost = true; // 不被懸浮圖示蓋住
        // 圖片大於螢幕時縮小，太小時最多放大 2 倍
        Rectangle area = Screen.FromPoint(Cursor.Position).WorkingArea;
        double scale = Math.Min(2, Math.Min(area.Width * 0.85 / image.Width, area.Height * 0.8 / image.Height));
        ClientSize = new Size(Math.Max(Ui.S(240), (int)(image.Width * scale)), Math.Max(Ui.S(60), (int)(image.Height * scale)));
        var view = new PictureBox { Image = image, SizeMode = PictureBoxSizeMode.Zoom, Dock = DockStyle.Fill, Cursor = Cursors.Hand };
        view.Click += delegate { Close(); };
        Controls.Add(view);
    }
    protected override void OnHandleCreated(EventArgs e) { base.OnHandleCreated(e); Ui.DarkTitle(this); }
    protected override void OnKeyDown(KeyEventArgs e) { base.OnKeyDown(e); if (e.KeyCode == Keys.Escape) Close(); }
}

// 逐一設定每個計時器的懸浮框形狀：方形、長方形或自訂比例，改了立即套用
class ShapeWindow : Form
{
    const int Columns = 2;
    public ShapeWindow(IList<TimerWindow> timers, Action changed)
    {
        Text = "自訂懸浮框形狀";
        Font = Ui.Normal; BackColor = Ui.Back; ForeColor = Ui.Bright;
        if (AppIcon.Current != null) Icon = AppIcon.Current;
        FormBorderStyle = FormBorderStyle.FixedDialog; MaximizeBox = MinimizeBox = false; ShowInTaskbar = false;
        StartPosition = FormStartPosition.CenterParent; KeyPreview = true;
        int cell = Ui.S(444), line = Ui.S(46), lines = (timers.Count + Columns - 1) / Columns, top = Ui.S(56);
        int body = Math.Min(lines * line, Screen.FromPoint(Cursor.Position).WorkingArea.Height * 7 / 10);
        ClientSize = new Size(cell * Columns + Ui.S(44), top + body + Ui.S(16));
        var list = new Panel { AutoScroll = true, BackColor = Ui.Card, Bounds = new Rectangle(Ui.S(12), top, ClientSize.Width - Ui.S(24), body) };
        Ui.NativeTheme(list);
        var setters = new List<Action<double>>(); // 每列一個，供「全部」按鈕使用
        for (int i = 0; i < timers.Count; i++)
        {
            TimerWindow t = timers[i];
            int x = i % Columns * cell, y = i / Columns * line;
            var image = new Bitmap(t.Art, Ui.S(32), Ui.S(32));
            var icon = new PictureBox { Image = image, Bounds = new Rectangle(x + Ui.S(12), y + Ui.S(7), Ui.S(32), Ui.S(32)) };
            icon.Disposed += delegate { image.Dispose(); };
            list.Controls.Add(icon);
            list.Controls.Add(Ui.Text(t.Title, Ui.Normal, t.On ? Ui.Bright : Ui.Dim, x + Ui.S(52), y, Ui.S(138), line));
            if (!t.CanWiden) { list.Controls.Add(Ui.Text("固定方形", Ui.Small, Ui.Dim, x + Ui.S(194), y, Ui.S(150), line)); continue; }
            var square = new FlatButton { Text = "方形", Bounds = new Rectangle(x + Ui.S(194), y + Ui.S(7), Ui.S(62), Ui.S(32)) };
            var wide = new FlatButton { Text = "長方形", Bounds = new Rectangle(x + Ui.S(262), y + Ui.S(7), Ui.S(74), Ui.S(32)) };
            var ratio = new NumericUpDown { Minimum = 1, Maximum = (decimal)TimerWindow.MaxRatio, DecimalPlaces = 2, Increment = 0.1m, Width = Ui.S(62), BorderStyle = BorderStyle.None, Value = (decimal)t.OwnRatio };
            Control framed = SettingsWindow.Framed(ratio);
            framed.Location = new Point(x + Ui.S(344), y + Ui.S(7));
            Action mark = () =>
            {
                square.Selected = ratio.Value == 1; wide.Selected = ratio.Value == 2;
                square.Invalidate(); wide.Invalidate();
            };
            ratio.ValueChanged += delegate { t.SetOwnRatio((double)ratio.Value); mark(); changed(); };
            mark();
            Action<double> set = value => ratio.Value = (decimal)value; // 值沒變時不會觸發套用
            square.Click += delegate { set(1); };
            wide.Click += delegate { set(2); };
            setters.Add(set);
            list.Controls.AddRange(new Control[] { square, wide, framed });
        }
        var allSquare = new FlatButton { Text = "全部方形", Bounds = new Rectangle(Ui.S(12), Ui.S(12), Ui.S(110), Ui.S(32)) };
        var allWide = new FlatButton { Text = "全部長方形", Bounds = new Rectangle(Ui.S(130), Ui.S(12), Ui.S(120), Ui.S(32)) };
        allSquare.Click += delegate { foreach (Action<double> set in setters) set(1); };
        allWide.Click += delegate { foreach (Action<double> set in setters) set(2); };
        var close = new FlatButton { Text = "關閉", Bounds = new Rectangle(ClientSize.Width - Ui.S(102), Ui.S(12), Ui.S(90), Ui.S(32)) };
        close.Click += delegate { Close(); };
        Controls.AddRange(new Control[] { allSquare, allWide, close, Ui.Text("數字是比例：寬為高的幾倍（1～4）。未啟用的文字較淡", Ui.Small, Ui.Dim, Ui.S(262), Ui.S(12), Ui.S(440), Ui.S(32)), list });
    }
    protected override void OnHandleCreated(EventArgs e) { base.OnHandleCreated(e); Ui.DarkTitle(this); }
    protected override void OnKeyDown(KeyEventArgs e) { base.OnKeyDown(e); if (e.KeyCode == Keys.Escape) Close(); }
}

// 備份命名視窗
class NameDialog : Form
{
    readonly TextBox input;
    public string Value { get { return input.Text.Trim(); } }
    public NameDialog(string suggested)
    {
        Text = "儲存備份";
        Font = Ui.Normal; BackColor = Ui.Back; ForeColor = Ui.Bright;
        if (AppIcon.Current != null) Icon = AppIcon.Current;
        FormBorderStyle = FormBorderStyle.FixedDialog; MaximizeBox = MinimizeBox = false; ShowInTaskbar = false;
        StartPosition = FormStartPosition.CenterParent;
        ClientSize = new Size(Ui.S(340), Ui.S(126));
        input = new TextBox { Text = suggested, MaxLength = 30, BorderStyle = BorderStyle.None, Width = Ui.S(284) };
        Control framed = SettingsWindow.Framed(input);
        framed.Location = new Point(Ui.S(20), Ui.S(40));
        var ok = new FlatButton { Text = "儲存", DialogResult = DialogResult.OK, Bounds = new Rectangle(Ui.S(130), Ui.S(80), Ui.S(90), Ui.S(32)) };
        var cancel = new FlatButton { Text = "取消", DialogResult = DialogResult.Cancel, Bounds = new Rectangle(Ui.S(230), Ui.S(80), Ui.S(90), Ui.S(32)) };
        Controls.AddRange(new Control[] { Ui.Text("備份名稱", Ui.Normal, Ui.Bright, Ui.S(20), Ui.S(10), Ui.S(300), Ui.S(26)), framed, ok, cancel });
        AcceptButton = ok; CancelButton = cancel;
    }
    protected override void OnHandleCreated(EventArgs e) { base.OnHandleCreated(e); Ui.DarkTitle(this); }
    protected override void OnShown(EventArgs e) { base.OnShown(e); input.Focus(); input.SelectAll(); }
}


// 計時器圖示：有圖片檔就用圖片，沒有就畫成文字標籤（便箋）
static class Artwork
{
    public static Image Load(Ini cfg, string id, string title)
    {
        bool label;
        return Load(cfg, id, title, out label);
    }

    public static Image Load(Ini cfg, string id, string title, out bool label)
    {
        label = false;
        string path = IconPath(id);
        if (File.Exists(path)) using (Image file = Image.FromFile(path)) return Square(file);
        foreach (Bitmap moon in MoonDetector.BuiltIn(id)) return moon; // 月像預設用內建的月像圖
        label = true;
        return Label(title, ColorTranslator.FromHtml(cfg[id + ".back", "#2F5D8C"]), false);
    }

    static string IconPath(string id)
    {
        string path = Program.UserIcon(id);
        return File.Exists(path) ? path : Program.PathOf(Path.Combine("images", (id == "addps" ? "Add_PS" : id) + ".png"));
    }

    // 寬圖（寬最多是高的 most 倍，超過的部分置中裁掉）；沒有檔案或不是寬圖時回傳 null
    public static Image LoadWide(string id, double most)
    {
        string path = IconPath(id);
        if (!File.Exists(path)) return null;
        using (Image file = Image.FromFile(path))
        {
            if (file.Width <= file.Height) return null;
            int width = Math.Min(file.Width, (int)(file.Height * most));
            var b = new Bitmap(width, file.Height, PixelFormat.Format32bppArgb);
            using (Graphics g = Graphics.FromImage(b))
                g.DrawImage(file, new Rectangle(0, 0, width, file.Height), new Rectangle((file.Width - width) / 2, 0, width, file.Height), GraphicsUnit.Pixel);
            return b;
        }
    }

    // 讀取圖片並置中裁成正方形；沒有檔案或讀不了時回傳 null
    // 原比例載入整張圖；不存在或損壞時回傳 null。複製一份，避免鎖住檔案
    public static Bitmap LoadWhole(string path)
    {
        if (!File.Exists(path)) return null;
        try { using (var file = new Bitmap(path)) return new Bitmap(file); }
        catch (ArgumentException e) { Log.Write("image_bad", "path=" + path + " error=" + e.Message); return null; }
    }

    public static Image LoadSquare(string path)
    {
        if (!File.Exists(path)) return null;
        try { using (var file = new Bitmap(path)) return Square(file); }
        catch (ArgumentException e) { Log.Write("image_bad", "path=" + path + " error=" + e.Message); return null; }
    }

    // 取正中間的正方形（寬圖保留完整高度、裁左右），維持原比例
    static Bitmap Square(Image source)
    {
        int side = Math.Min(source.Width, source.Height);
        var b = new Bitmap(side, side, PixelFormat.Format32bppArgb);
        using (Graphics g = Graphics.FromImage(b))
            g.DrawImage(source, new Rectangle(0, 0, side, side), new Rectangle((source.Width - side) / 2, (source.Height - side) / 2, side, side), GraphicsUnit.Pixel);
        return b;
    }

    // clear：底色由懸浮視窗另外畫，這裡只畫文字
    public static Bitmap Label(string title, Color back, bool clear, float scale = 1)
    {
        var b = new Bitmap(126, 126, PixelFormat.Format32bppArgb);
        using (Graphics g = Graphics.FromImage(b))
        using (var f = new Font("Microsoft JhengHei UI", title.Length <= 2 ? Math.Min(44 * scale, 50) : (title.Length <= 4 ? 30 : 22) * scale, FontStyle.Bold, GraphicsUnit.Pixel))
        using (var sf = new StringFormat { Alignment = StringAlignment.Center, LineAlignment = StringAlignment.Center })
        {
            g.Clear(clear ? Color.Transparent : back);
            g.TextRenderingHint = System.Drawing.Text.TextRenderingHint.AntiAlias;
            g.DrawString(title, f, back.GetBrightness() > 0.6 ? Brushes.Black : Brushes.White, new RectangleF(4, 4, 118, 118), sf);
        }
        return b;
    }

    // 縮放成高 126，寬圖保留到高的 most 倍，超出的部分置中裁掉
    public static Bitmap Fit(Bitmap source, Rectangle r, double most = 2)
    {
        int cropWidth = Math.Max(1, Math.Min(r.Width, (int)(r.Height * most)));
        int cropHeight = Math.Min(r.Height, cropWidth);
        r = new Rectangle(r.X + (r.Width - cropWidth) / 2, r.Y + (r.Height - cropHeight) / 2, cropWidth, cropHeight);
        int width = Math.Max(126, (int)Math.Round(126.0 * cropWidth / cropHeight));
        var b = new Bitmap(width, 126, PixelFormat.Format32bppArgb);
        using (Graphics g = Graphics.FromImage(b))
        using (var a = new ImageAttributes())
        {
            g.InterpolationMode = InterpolationMode.HighQualityBicubic;
            g.PixelOffsetMode = PixelOffsetMode.HighQuality;
            a.SetWrapMode(WrapMode.TileFlipXY);
            g.DrawImage(source, new Rectangle(0, 0, width, 126), r.X, r.Y, r.Width, r.Height, GraphicsUnit.Pixel, a);
        }
        return b;
    }
}

// 使用者自己新增的計時器。Kind：custom 自訂、photo 圖示、note 便箋、screen 畫面辨識
class CustomWindow : TimerWindow
{
    // 自動循環中：秒數回到起點繼續循環
    public readonly string Kind;
    public override bool CanWiden { get { return Kind == "custom"; } }
    public CustomWindow(Ini cfg, string id, int order)
        : base(cfg, id, cfg[id + ".title", "新計時器"], 30, order, Enumerable.Range(1, 5).Select(n => "快捷鍵 " + n).ToArray())
    {
        Kind = cfg[id + ".kind", "custom"];
        ApplyLook(); // 基底建構時還不知道種類，形狀要重算
    }

    // 畫面辨識使用的框選區域：""＝BUFF欄，其餘是框選區域的設定鍵
    public string ScanArea { get { return cfg[Id + ".area", ""]; } set { cfg.Set(Id + ".area", value); cfg.Save(); } }
    public bool Repeat { get { return cfg.Num(Id + ".repeat", 1) != 0; } set { cfg.Set(Id + ".repeat", value ? 1 : 0); cfg.Save(); } }
    public bool Loop { get { return cfg.Num(Id + ".loop", 0) != 0; } set { cfg.Set(Id + ".loop", value ? 1 : 0); cfg.Save(); } }
    public Color Back { get { return ColorTranslator.FromHtml(cfg[Id + ".back", "#2F5D8C"]); } set { cfg.Set(Id + ".back", ColorTranslator.ToHtml(value)); cfg.Save(); ReloadArt(); } }
    public void Rename(string title) { Title = title; cfg.Set(Id + ".title", title); cfg.Save(); ReloadArt(); }

    public override void KeyPressed(int key)
    {
        if (Repeat && HasKey(key)) Clock.Start();
        else base.KeyPressed(key);
    }
    protected override bool CanAwaken() { return Repeat || base.CanAwaken(); }
    public override void Advance(double dt)
    {
        bool was = Clock.Running;
        base.Advance(dt);
        if (was && !Clock.Running && Loop) Clock.Start();
    }
}

// 介面配色，建立後不可變更
class Palette
{
    public readonly bool Dark;
    public readonly Color Back, Card, Box, Hover, Line, Bright, Dim, Blue, Red, Amber;
    public Palette(bool dark, string back, string card, string box, string hover, string line, string bright, string dim, string blue, string red, string amber)
    {
        Dark = dark;
        Func<string, Color> c = ColorTranslator.FromHtml;
        Back = c(back); Card = c(card); Box = c(box); Hover = c(hover); Line = c(line);
        Bright = c(bright); Dim = c(dim); Blue = c(blue); Red = c(red); Amber = c(amber);
    }
}

static class Ui
{
    static readonly Palette Light = new Palette(false, "#F2F2F2", "#FFFFFF", "#FAFAFA", "#E6E6E6", "#D4D4D4", "#111111", "#454545", "#2F6096", "#B3261E", "#8A5A00");
    static readonly Palette Night = new Palette(true, "#1B1B1B", "#242424", "#303030", "#3F3F3F", "#505050", "#FFFFFF", "#CFCFCF", "#9CC4F0", "#FF9A92", "#F2C265");
    static Palette theme = Light;
    public static void Use(bool dark) { theme = dark ? Night : Light; }
    public static bool Dark { get { return theme.Dark; } }
    public static Color Back { get { return theme.Back; } }
    public static Color Card { get { return theme.Card; } }
    public static Color Box { get { return theme.Box; } }
    public static Color Hover { get { return theme.Hover; } }
    public static Color Line { get { return theme.Line; } }
    public static Color Bright { get { return theme.Bright; } }
    public static Color Dim { get { return theme.Dim; } }
    public static Color Blue { get { return theme.Blue; } }
    public static Color Red { get { return theme.Red; } }
    public static Color Amber { get { return theme.Amber; } }
    const string Face = "Microsoft JhengHei UI";
    const float Enlarge = 1.12f; // 版面跟著字級等比放大，避免文字被裁切
    public static readonly Font Normal = new Font(Face, 11.5f), Small = new Font(Face, 11),
        Bold = new Font(Face, 11.5f, FontStyle.Bold), Title = new Font(Face, 14.5f, FontStyle.Bold);
    static readonly float scale = ScreenScale() * Enlarge;

    static float ScreenScale() { using (Graphics g = Graphics.FromHwnd(IntPtr.Zero)) return g.DpiX / 96; }
    public static int S(int px) { return (int)Math.Round(px * scale); }

    [DllImport("uxtheme.dll", CharSet = CharSet.Unicode)] static extern int SetWindowTheme(IntPtr window, string app, string ids);
    [DllImport("dwmapi.dll")] static extern int DwmSetWindowAttribute(IntPtr window, int attribute, ref int value, int size);
    [DllImport("user32.dll")] static extern bool SetWindowPos(IntPtr window, IntPtr after, int x, int y, int w, int h, uint flags);

    public static void Fill(Graphics g, Color color, Rectangle r, int radius)
    {
        g.SmoothingMode = SmoothingMode.AntiAlias;
        using (GraphicsPath p = Round(r, S(radius)))
        using (var fill = new SolidBrush(color)) g.FillPath(fill, p);
    }
    // 把原生控制項（圖片框、色塊）裁成圓角
    public static void Clip(Control c, int radius)
    {
        using (GraphicsPath p = Round(new RectangleF(0, 0, c.Width, c.Height), S(radius))) c.Region = new Region(p);
    }

    // 深色模式時，讓原生控制項與捲軸也使用深色樣式
    public static void NativeTheme(Control c)
    {
        if (!Dark) return;
        c.HandleCreated += delegate { SetWindowTheme(c.Handle, "DarkMode_Explorer", null); };
    }
    public static void Field(Control c)
    {
        c.BackColor = Box; c.ForeColor = Bright;
        NativeTheme(c);
        foreach (Control child in c.Controls) NativeTheme(child);
    }

    public static GraphicsPath Round(RectangleF r, float radius)
    {
        var p = new GraphicsPath();
        float d = Math.Min(radius * 2, Math.Min(r.Width, r.Height));
        p.AddArc(r.X, r.Y, d, d, 180, 90); p.AddArc(r.Right - d, r.Y, d, d, 270, 90);
        p.AddArc(r.Right - d, r.Bottom - d, d, d, 0, 90); p.AddArc(r.X, r.Bottom - d, d, d, 90, 90);
        p.CloseFigure();
        return p;
    }

    public static Label Text(string text, Font font, Color color, int x, int y, int w, int h)
    {
        return new Label { Text = text, Font = font, ForeColor = color, BackColor = Color.Transparent, AutoSize = false, UseMnemonic = false,
            TextAlign = ContentAlignment.MiddleLeft, Bounds = new Rectangle(x, y, w, h) };
    }
    // 標題列跟隨配色（Windows 10 舊版的屬性編號是 19，新版是 20；更舊的系統不支援）
    public static void DarkTitle(Form f)
    {
        int on = Dark ? 1 : 0;
        if (DwmSetWindowAttribute(f.Handle, 20, ref on, 4) != 0) DwmSetWindowAttribute(f.Handle, 19, ref on, 4);
        SetWindowPos(f.Handle, IntPtr.Zero, 0, 0, 0, 0, 0x37); // 只重繪外框
    }
}

class FlatButton : Button
{
    public string Caption = "";
    public bool Active, Muted, Tab, Nav, Selected;
    bool hover;

    public FlatButton() { SetStyle(ControlStyles.AllPaintingInWmPaint | ControlStyles.UserPaint | ControlStyles.OptimizedDoubleBuffer, true); Font = Ui.Normal; ForeColor = Ui.Bright; }
    protected override void OnMouseEnter(EventArgs e) { hover = true; Invalidate(); base.OnMouseEnter(e); }
    protected override void OnMouseLeave(EventArgs e) { hover = false; Invalidate(); base.OnMouseLeave(e); }

    protected override void OnPaint(PaintEventArgs e)
    {
        Graphics g = e.Graphics;
        g.Clear(Parent.BackColor);
        g.SmoothingMode = SmoothingMode.AntiAlias;
        const TextFormatFlags flags = TextFormatFlags.VerticalCenter | TextFormatFlags.SingleLine | TextFormatFlags.NoPrefix | TextFormatFlags.NoPadding | TextFormatFlags.EndEllipsis;
        if (Tab)
        {
            if (Selected || hover) Ui.Fill(g, Ui.Hover, new Rectangle(0, Ui.S(4), Width - 1, Height - Ui.S(8)), 16);
            TextRenderer.DrawText(g, Text, Selected ? Ui.Bold : Ui.Normal, ClientRectangle, Selected ? Ui.Bright : Ui.Dim, flags | TextFormatFlags.HorizontalCenter);
            return;
        }
        if (Nav)
        {
            if (Selected || hover) Ui.Fill(g, Ui.Hover, new Rectangle(0, 0, Width - 1, Height - 1), 10);
            TextRenderer.DrawText(g, Text, Selected ? Ui.Bold : Ui.Normal, new Rectangle(Ui.S(10), 0, Width - Ui.S(10), Height), Ui.Bright, flags);
            return;
        }
        Color back = Selected || (hover && Enabled) ? Ui.Hover : Ui.Box;
        using (GraphicsPath p = Ui.Round(new RectangleF(0.5f, 0.5f, Width - 1.5f, Height - 1.5f), Ui.S(10)))
        using (var fill = new SolidBrush(back))
        using (var pen = new Pen(Active || Selected ? Ui.Blue : Ui.Line)) { g.FillPath(fill, p); g.DrawPath(pen, p); }
        var r = new Rectangle(Ui.S(10), 0, Width - Ui.S(20), Height);
        if (Active || Caption == "")
        {
            Color ink = Active ? Ui.Blue : Enabled ? ForeColor : Ui.Line;
            TextRenderer.DrawText(g, Active ? "請按下按鍵" : Text, Selected ? Ui.Bold : Font, r, ink, flags | TextFormatFlags.HorizontalCenter);
            return;
        }
        TextRenderer.DrawText(g, Caption, Ui.Small, r, Ui.Dim, flags);
        TextRenderer.DrawText(g, Text, Muted ? Ui.Small : Ui.Bold, r, Muted ? Ui.Dim : Ui.Bright, flags | TextFormatFlags.Right);
    }
}

class Toggle : CheckBox
{
    public Toggle() { SetStyle(ControlStyles.AllPaintingInWmPaint | ControlStyles.UserPaint | ControlStyles.OptimizedDoubleBuffer, true); AutoSize = false; }
    protected override void OnPaint(PaintEventArgs e) { e.Graphics.Clear(Parent.BackColor); Draw(e.Graphics, new Rectangle(0, 0, Width, Height), Checked); }
    public static void Draw(Graphics g, Rectangle at, bool on)
    {
        g.SmoothingMode = SmoothingMode.AntiAlias;
        float h = at.Height - 1.5f, knob = h - Ui.S(6);
        using (GraphicsPath p = Ui.Round(new RectangleF(at.X + 0.5f, at.Y + 0.5f, at.Width - 1.5f, h), h / 2))
        using (var fill = new SolidBrush(on ? Ui.Blue : Ui.Line)) g.FillPath(fill, p);
        g.FillEllipse(Brushes.White, on ? at.Right - 1 - Ui.S(3) - knob : at.X + Ui.S(3) + 0.5f, at.Y + Ui.S(3) + 0.5f, knob, knob);
    }
}

// 圓角外框面板
class RoundPanel : Panel
{
    readonly int radius;
    public RoundPanel(int radius, Color fill)
    {
        this.radius = radius;
        BackColor = fill;
        DoubleBuffered = true;
        SetStyle(ControlStyles.ResizeRedraw, true);
    }
    protected override void OnPaint(PaintEventArgs e)
    {
        Graphics g = e.Graphics;
        g.Clear(Parent.BackColor);
        g.SmoothingMode = SmoothingMode.AntiAlias;
        using (GraphicsPath p = Ui.Round(new RectangleF(0.5f, 0.5f, Width - 1.5f, Height - 1.5f), Ui.S(radius)))
        using (var fill = new SolidBrush(BackColor))
        using (var pen = new Pen(Ui.Line)) { g.FillPath(fill, p); g.DrawPath(pen, p); }
    }
}

// 設定分組卡片：標題、各項之間的分隔線
class Card : RoundPanel
{
    readonly string title;
    public readonly List<int> Dividers = new List<int>();
    public static int HeadHeight { get { return Ui.S(38); } }
    public Card(string title) : base(12, Ui.Card) { this.title = title; }
    protected override void OnPaint(PaintEventArgs e)
    {
        base.OnPaint(e);
        Graphics g = e.Graphics;
        TextRenderer.DrawText(g, title, Ui.Bold, new Rectangle(Ui.S(18), 0, Width - Ui.S(36), HeadHeight), Ui.Bright,
            TextFormatFlags.VerticalCenter | TextFormatFlags.SingleLine | TextFormatFlags.NoPrefix | TextFormatFlags.NoPadding);
        using (var line = new Pen(Ui.Line))
        {
            g.DrawLine(line, Ui.S(16), HeadHeight, Width - Ui.S(16), HeadHeight);
            foreach (int at in Dividers) g.DrawLine(line, Ui.S(16), at, Width - Ui.S(16), at);
        }
    }
}

// 清單中的一格：點左側選取並顯示設定，點右側開關直接啟用或停用
class Tile : Control
{
    readonly TimerWindow timer;
    readonly bool selected;
    readonly Action select;
    readonly Action<bool> toggle;
    public Tile(TimerWindow timer, bool selected, Action select, Action<bool> toggle)
    {
        this.timer = timer; this.selected = selected; this.select = select; this.toggle = toggle;
        SetStyle(ControlStyles.AllPaintingInWmPaint | ControlStyles.UserPaint | ControlStyles.OptimizedDoubleBuffer, true);
        Cursor = Cursors.Hand;
    }
    protected override void OnMouseDown(MouseEventArgs e)
    {
        base.OnMouseDown(e);
        if (e.Button != MouseButtons.Left) return;
        if (e.X > Width - Ui.S(54)) { toggle(!timer.On); Invalidate(); return; }
        select();
    }
    protected override void OnPaint(PaintEventArgs e)
    {
        Graphics g = e.Graphics;
        g.Clear(Parent.BackColor);
        g.SmoothingMode = SmoothingMode.AntiAlias;
        if (selected) Ui.Fill(g, Ui.Hover, new Rectangle(0, 0, Width - 1, Height - 1), 12);
        int size = Ui.S(30), top = (Height - size) / 2;
        g.InterpolationMode = InterpolationMode.HighQualityBicubic;
        using (GraphicsPath round = Ui.Round(new RectangleF(Ui.S(8), top, size, size), Ui.S(8)))
        {
            g.SetClip(round);
            g.DrawImage(timer.Art, new Rectangle(Ui.S(8), top, size, size));
            g.ResetClip();
        }
        var r = new Rectangle(Ui.S(46), 0, Width - Ui.S(102), Height);
        TextRenderer.DrawText(g, timer.Title, selected ? Ui.Bold : Ui.Normal, r, timer.On ? Ui.Bright : Ui.Dim,
            TextFormatFlags.VerticalCenter | TextFormatFlags.SingleLine | TextFormatFlags.NoPrefix | TextFormatFlags.NoPadding | TextFormatFlags.EndEllipsis);
        Toggle.Draw(g, new Rectangle(Width - Ui.S(46), (Height - Ui.S(20)) / 2, Ui.S(36), Ui.S(20)), timer.On);
    }
}

// 設定視窗需要的操作，由 App 提供
class Actions
{
    public Action<TimerWindow, bool> Toggle;
    public Action<TimerWindow> Resized;
    public Func<string, CustomWindow> Add;
    public Action<CustomWindow> Remove;
    public Action<CustomWindow> RecognitionChanged;
    public Action<string> EffectChanged;
    public Func<bool> PetOn;
    public Action<bool> SetPet;
    public Action<bool> SetAlign;
    public Action<bool> SetTray;
    public Action<double> SetOpacity;
    public Action LookChanged;
    public Action Restart;
}

// 內布隆（244·245·246 副本）招式計時的純邏輯，移植自 elsword_345_timer.py。內部鍵值 "3"/"4"/"5" 對應 244/245/246
class NebronEngine
{
    public static readonly string[] Dungeons = { "3", "4", "5" };
    static readonly Dictionary<string, string[]> FireOrder = new Dictionary<string, string[]> {
        { "3", new[] { "reverse_pattern", "gap", "instant", "damage" } },
        { "4", new[] { "recovery", "laser", "mark" } },
        { "5", new[] { "quake", "dud", "sphere" } } };

    readonly Func<double> clock;
    public string Dungeon = "3";
    public bool Running, Special, FirstLaserUsed;
    public bool Reverse;   // 244 是否進入二階
    public double? BlockUntil;
    public readonly Dictionary<string, double> NextDue = new Dictionary<string, double>();
    public readonly HashSet<string> Pending = new HashSet<string>();
    public readonly Dictionary<string, double> Delayed = new Dictionary<string, double>();
    public readonly List<KeyValuePair<string, double>> Notices = new List<KeyValuePair<string, double>>();
    double startAt, pausedElapsed;
    bool reverseIntro;
    double? introEnd;
    string blockKind;

    public NebronEngine(Func<double> clock) { this.clock = clock; }

    public string Phase { get { return Reverse ? "二階" : "一階"; } }
    public double Elapsed { get { return Running ? clock() - startAt : pausedElapsed; } }

    public void Reset()
    {
        Running = Special = FirstLaserUsed = Reverse = reverseIntro = false;
        startAt = pausedElapsed = 0;
        BlockUntil = introEnd = null;
        blockKind = null;
        NextDue.Clear(); Pending.Clear(); Delayed.Clear(); Notices.Clear();
    }

    void Notice(string text, double seconds)
    {
        var item = new KeyValuePair<string, double>(text, clock() + seconds);
        int i = Notices.FindIndex(n => n.Key == text);
        if (i < 0) Notices.Add(item); else Notices[i] = item;
    }

    void StartPause()
    {
        if (Running) { pausedElapsed = Elapsed; Running = false; return; }
        Running = true;
        startAt = clock() - pausedElapsed;
        if (NextDue.Count > 0) return;
        double now = Elapsed;
        if (Dungeon == "3") { NextDue["damage"] = now + 35; NextDue["gap"] = now + 85; }
        else if (Dungeon == "4") { NextDue["mark"] = now + 35; NextDue["laser"] = now + 40; NextDue["recovery"] = now + 200; }
        else { NextDue["dud"] = now + 35; NextDue["sphere"] = now + 40; NextDue["quake"] = now + 120; }
    }

    public void Act(string action)
    {
        if (action == "start") { StartPause(); return; }
        if (action == "reset") { Reset(); return; }
        if (action == "reverse") { if (Dungeon == "3") EnterReverse(); return; }
        if (!Running) return;
        double now = Elapsed;
        if (Dungeon == "3")
        {
            if (action == "damage") Damage(now);
            else if (action == "gap") Gap(now);
            else if (action == "instant") Instant(now);
        }
        else if (Dungeon == "4")
        {
            if (action == "first_laser") FirstLaser(now); else Fire4(action, now);
        }
        else if (action == "special")
        {
            Special = !Special;
            Notice(Special ? "特殊機制" : "特殊機制結束", 5);
        }
        else Fire5(action, now);
    }

    // ---- 244 ----
    void Damage(double now)
    {
        Notice("集氣", 10);
        Delayed.Remove("damage"); Pending.Remove("damage");
        NextDue["damage"] = now + 50;
        BlockUntil = now + 15;
        blockKind = "damage";
    }

    void Gap(double now)
    {
        Notice(Reverse ? "安全區+連擊" : "安全區", 10);
        Delayed.Remove("gap"); Pending.Remove("gap");
        BlockUntil = now + (Reverse ? 55 : 15);
        blockKind = Reverse ? "gap_reverse" : "gap_strong";
        NextDue["gap"] = now + 110;
    }

    void Instant(double now)
    {
        if (!Reverse) return;
        Notice("劍落", 10);
        NextDue["instant"] = now + 180;
    }

    void EnterReverse()
    {
        if (!Running || Reverse) return;
        double now = Elapsed;
        Reverse = true;
        foreach (string k in new[] { "damage", "gap" })
        {
            if (NextDue.ContainsKey(k)) NextDue[k] += 5;
            if (Delayed.ContainsKey(k)) Delayed[k] += 5;
        }
        // 轉場演出 5 秒，不與既有阻擋互相縮短
        BlockUntil = BlockUntil.HasValue ? Math.Max(BlockUntil.Value, now + 5) : now + 5;
        blockKind = "reverse_scene";
        reverseIntro = true;
        introEnd = null;
        NextDue["reverse_pattern"] = now + 30;
        Pending.Remove("instant"); Delayed.Remove("instant");
        NextDue["instant"] = now + 60;
        Notice("二階轉換", 3);
    }

    void ReversePattern(double now)
    {
        Notice("二階首招", 10);
        NextDue.Remove("reverse_pattern"); Pending.Remove("reverse_pattern");
        double gap;
        if (NextDue.TryGetValue("gap", out gap) && now < gap)
        {
            NextDue["gap"] = now + 110;
            Pending.Remove("gap"); Delayed.Remove("gap");
        }
        BlockUntil = now + 21;
        blockKind = "reverse_pattern";
        introEnd = BlockUntil;
    }

    // ---- 245 ----
    void FirstLaser(double now)
    {
        if (FirstLaserUsed) return;
        FirstLaserUsed = true;
        Pending.Remove("laser"); Pending.Remove("mark");
        NextDue["laser"] = now + 80;
        NextDue["mark"] = now + 15;
        Notice("首招雷射", 10);
        BlockUntil = now + 10;
    }

    void Fire4(string k, double now)
    {
        if (k == "mark") { Notice("標記", 10); NextDue[k] = now + 55; }
        else if (k == "laser") { Notice("雷射", 10); NextDue[k] = now + 80; BlockUntil = now + 10; }
        else if (k == "recovery") { Notice("跑酷", 10); NextDue[k] = now + 225; BlockUntil = now + 22; }
    }

    // ---- 246 ----
    void Fire5(string k, double now)
    {
        if (k == "dud") { Notice("未爆彈", 10); NextDue[k] = now + 60; }
        else if (k == "sphere") { Notice("推球", 10); NextDue[k] = now + 80; BlockUntil = now + 15; }
        else if (k == "quake") { Notice("敲地板", 10); NextDue[k] = now + 240; BlockUntil = now + 40; }
    }

    // ---- 週期更新 ----
    public void Tick()
    {
        double mono = clock();
        Notices.RemoveAll(n => mono >= n.Value);
        if (!Running) return;
        double now = Elapsed;

        // 阻擋結束：244 阻擋期間被擋下的招式 5 秒後釋放；二階安全區+連擊擋下的集氣則 40 秒後再來
        if (BlockUntil.HasValue && now >= BlockUntil.Value)
        {
            double ended = BlockUntil.Value;
            BlockUntil = null;
            string kind = blockKind;
            if (Dungeon == "3")
            {
                blockKind = null;
                foreach (string k in Pending.Where(p => FireOrder["3"].Contains(p)).ToList())
                {
                    Pending.Remove(k);
                    if (Reverse && kind == "gap_reverse" && k == "damage") { NextDue["damage"] = ended + 40; Delayed.Remove("damage"); }
                    else Delayed[k] = ended + 5;
                }
                if (reverseIntro && introEnd.HasValue && ended >= introEnd.Value) { reverseIntro = false; introEnd = null; }
            }
        }

        foreach (var due in NextDue) if (now >= due.Value && !Delayed.ContainsKey(due.Key)) Pending.Add(due.Key);

        if (Dungeon == "3")
            foreach (string k in Delayed.Where(d => now >= d.Value).Select(d => d.Key).ToList()) { Pending.Add(k); Delayed.Remove(k); }

        if ((BlockUntil.HasValue && now < BlockUntil.Value) || (Dungeon == "5" && Special)) return;
        foreach (string k in FireOrder[Dungeon])
        {
            if (!Pending.Remove(k)) continue;
            if (Dungeon == "4") Fire4(k, now);
            else if (Dungeon == "5") Fire5(k, now);
            else if (k == "damage") Damage(now);
            else if (k == "gap") Gap(now);
            else if (k == "instant") Instant(now);
            else ReversePattern(now);
            if (BlockUntil.HasValue && now < BlockUntil.Value) break; // 發動後進入阻擋，其餘招式等待
        }
    }

    public bool IsReady(string key) { return Pending.Contains(key) || Delayed.ContainsKey(key); }
}

// 內布隆的一個招式：外觀與其他計時器相同，倒數內容由 NebronEngine 決定
class PatternWindow : TimerWindow
{
    protected override bool MaskByDefault { get { return false; } } // 內布隆預設不蓋遮罩
    protected override int NumberHeight { get { return Side - 28; } } // 倒數數字上移，招式名留在下方
    bool textOnly; // 沒有圖片檔：招式名由這裡畫大字

    public override void ReloadArt()
    {
        base.ReloadArt();
        textOnly = !File.Exists(Program.UserIcon(Id)) && !File.Exists(Program.PathOf(Path.Combine("images", Id + ".png")));
        if (textOnly) icon = NameArt();
    }
    // 靜止時（含設定介面的清單）招式名置中放大
    Bitmap NameArt()
    {
        const int Canvas = 252;
        var b = new Bitmap(Canvas, Canvas, PixelFormat.Format32bppArgb);
        using (Graphics g = Graphics.FromImage(b))
        {
            g.Clear(fill);
            DrawName(g, new Rectangle(0, 0, Canvas, Canvas), (Title.Length <= 2 ? 108 : 78) * (float)(TextPercent / 100));
        }
        return b;
    }
    void DrawName(Graphics g, Rectangle at, float size)
    {
        g.SmoothingMode = SmoothingMode.AntiAlias;
        using (var family = new FontFamily("Microsoft JhengHei UI"))
        using (var sf = new StringFormat { Alignment = StringAlignment.Center, LineAlignment = StringAlignment.Center, FormatFlags = StringFormatFlags.NoWrap })
        using (var path = new GraphicsPath())
        using (var pen = new Pen(Color.Black, size / 8) { LineJoin = LineJoin.Round })
        {
            path.AddString(Title, family, (int)FontStyle.Bold, size, at, sf);
            g.DrawPath(pen, path); g.FillPath(Brushes.White, path);
        }
    }
    // 倒數中底圖只留底色，招式名改畫在下方，避免和數字重疊
    protected override void BeforeDraw()
    {
        face = textOnly && Clock.Running ? blank : icon;
    }
    static readonly Bitmap blank = new Bitmap(1, 1);
    public readonly string Dungeon, Pattern;
    readonly NebronEngine engine;
    public static bool Master = true; // 內布隆總開關
    double? due;    // 目前顯示中的到期時間（引擎時間軸）
    bool alerted;

    public PatternWindow(Ini cfg, NebronEngine engine, string dungeon, string pattern, string title, int order)
        : base(cfg, "nb_" + pattern, title, 1, order, new[] { "校正鍵" })
    {
        this.engine = engine; Dungeon = dungeon; Pattern = pattern;
        Clock.Stop();
    }

    public override void UpdateVisible() { Visible = Master && On && !Hidden && engine != null && engine.Dungeon == Dungeon; }
    public override void KeyPressed(int key) { } // 按鍵由 NebronControl 統一分派
    public override void Reset() { }             // 只由副本的「全部重置」鍵重置
    public override void ResetCountdown() { }

    public override void Advance(double dt)
    {
        double now = engine.Elapsed, next;
        if (engine.Dungeon != Dungeon || !engine.NextDue.TryGetValue(Pattern, out next)) { due = null; Clock.Stop(); return; }
        if (due.HasValue && !alerted && now >= due.Value) { alerted = true; if (On) Sound.Play(Id); }
        if (due != next)
        {
            due = next; alerted = now >= next;
            Clock.Duration = Math.Max(0.1, next - now); // 扇形進度以這一輪的長度計算
        }
        Clock.Remaining = Math.Max(0, Math.Min(Clock.Duration, next - now));
    }

    protected override void DrawExtra(Graphics g)
    {
        if (textOnly && Clock.Running) DrawName(g, new Rectangle(-Side / 2, Side - 32, BoxWidth + Side, 28), Title.Length <= 2 ? 27 : 21);
        if (engine.Dungeon != Dungeon) return;
        if (engine.IsReady(Pattern)) DrawBadge(g, "待發");
        else if (engine.Special) DrawBadge(g, "特殊");
        else if (engine.Reverse && Pattern == "gap") DrawBadge(g, "連擊");
    }
}

// 內布隆三個副本的招式清單、共用快捷鍵與目前副本
class NebronControl
{
    public static readonly string[] Names = { "244 副本", "245 副本", "246 副本" };
    static readonly string[][][] Patterns = {
        new[] { new[] { "damage", "集氣" }, new[] { "gap", "安全區" }, new[] { "instant", "劍落" } },
        new[] { new[] { "mark", "標記" }, new[] { "laser", "雷射" }, new[] { "recovery", "跑酷" } },
        new[] { new[] { "dud", "未爆彈" }, new[] { "sphere", "推球" }, new[] { "quake", "敲地板" } } };
    static readonly string[][] Extras = { new[] { "reverse", "進入二階" }, new[] { "first_laser", "首招雷射" }, new[] { "special", "特殊機制" } };

    readonly Ini cfg;
    public readonly NebronEngine Engine;
    public readonly List<PatternWindow> Windows = new List<PatternWindow>();
    readonly Dictionary<string, KeySlot[]> shared = new Dictionary<string, KeySlot[]>(); // 開始/暫停、全部重置、副本專屬

    public NebronControl(Ini cfg, Func<double> clock, List<TimerWindow> timers)
    {
        this.cfg = cfg;
        Engine = new NebronEngine(clock);
        PatternWindow.Master = cfg.Num("nebron.enabled", 1) != 0;
        string saved = cfg["nebron.dungeon", "3"];
        if (Array.IndexOf(NebronEngine.Dungeons, saved) >= 0) Engine.Dungeon = saved;
        for (int i = 0; i < NebronEngine.Dungeons.Length; i++)
        {
            string d = NebronEngine.Dungeons[i], prefix = "nebron." + d + ".";
            shared[d] = new[] { new KeySlot(cfg, prefix + "start", "開始 / 暫停", 0x74), new KeySlot(cfg, prefix + "reset", "全部重置", 0x78),
                new KeySlot(cfg, prefix + Extras[i][0], Extras[i][1], 0x79) };
            for (int n = 0; n < Patterns[i].Length; n++)
            {
                string id = "nb_" + Patterns[i][n][0];
                if (cfg[id + ".on", ""] == "") cfg.Set(id + ".on", 0);
                if (cfg[id + ".key0", ""] == "") cfg.Set(id + ".key0", (int)cfg.Num(prefix + Patterns[i][n][0], 0x75 + n)); // 預設 F6–F8
                var window = new PatternWindow(cfg, Engine, d, Patterns[i][n][0], Patterns[i][n][1], timers.Count);
                Windows.Add(window);
                timers.Add(window);
            }
        }
    }

    public KeySlot[] Shared { get { return shared[Engine.Dungeon]; } }
    public string ExtraAction { get { return Extras[Array.IndexOf(NebronEngine.Dungeons, Engine.Dungeon)][0]; } }

    // 切換副本會重置計時，懸浮圖示只顯示目前副本的招式
    public void SetDungeon(string d)
    {
        if (d == Engine.Dungeon) return;
        Engine.Reset();
        Engine.Dungeon = d;
        cfg.Set("nebron.dungeon", d); cfg.Save();
        foreach (PatternWindow w in Windows) { w.Advance(0); w.UpdateVisible(); }
    }

    // 總開關：關閉時重置計時、隱藏懸浮圖示，快捷鍵與手動按鈕都不動作
    public void SetMaster(bool on)
    {
        PatternWindow.Master = on;
        cfg.Set("nebron.enabled", on ? 1 : 0); cfg.Save();
        if (!on) Engine.Reset();
        foreach (PatternWindow w in Windows) { w.Advance(0); w.UpdateVisible(); }
    }

    // 目前副本有任一招式啟用時快捷鍵才有效；同一顆鍵只觸發第一個符合的動作
    public void KeyPressed(int key)
    {
        List<PatternWindow> current = Windows.FindAll(w => w.Dungeon == Engine.Dungeon);
        if (!PatternWindow.Master || key == 0 || !current.Exists(w => w.On)) return;
        if (Shared[0].Key == key) { Run("start"); return; }
        PatternWindow hit = current.Find(w => w.Slots[0].Key == key);
        if (hit != null) Run(hit.Pattern);
        else if (Shared[1].Key == key) Run("reset");
        else if (Shared[2].Key == key) Run(ExtraAction);
    }

    public void Run(string action)
    {
        if (!PatternWindow.Master) return;
        Engine.Act(action);
        Log.Write("nebron_action", "dungeon=" + Engine.Dungeon + " action=" + action);
        foreach (PatternWindow w in Windows) w.Advance(0);
    }
}

// 軟體圖示：用 images\icon.png 當視窗/工作列圖示，並另存 app.ico 供編譯時嵌入 exe
// 開機啟動：程式需要系統管理員權限，登錄檔 Run 機碼無法啟動，改用工作排程器
static class Startup
{
    const string TaskName = "ElswordTimer";
    public static bool Enabled() { return Run("/query /tn " + TaskName); }
    public static bool Set(bool on)
    {
        return on
            ? Run("/create /f /sc onlogon /rl highest /tn " + TaskName + " /tr \"\\\"" + Application.ExecutablePath + "\\\" --overlay-only\"")
            : Run("/delete /f /tn " + TaskName);
    }
    static bool Run(string arguments)
    {
        var info = new ProcessStartInfo(Path.Combine(Environment.SystemDirectory, "schtasks.exe"), arguments) { UseShellExecute = false, CreateNoWindow = true };
        try
        {
            using (Process p = Process.Start(info))
            {
                if (!p.WaitForExit(10000)) { Log.Write("startup_timeout", "args=" + arguments); return false; }
                if (p.ExitCode != 0) Log.Write("startup_exit", "code=" + p.ExitCode + " args=" + arguments);
                return p.ExitCode == 0;
            }
        }
        catch (Win32Exception e) { Log.Write("startup_failed", "error=" + e.Message); return false; }
    }
}

static class AppIcon
{
    static readonly int[] Sizes = { 16, 32, 48, 64, 256 };
    static Icon current;
    static bool loaded;

    public static Icon Current
    {
        get
        {
            if (!loaded) { loaded = true; current = Load(); }
            return current;
        }
    }

    static Icon Load()
    {
        string png = Program.PathOf(Path.Combine("images", "icon.png"));
        // 沒有 icon.png 時沿用 exe 本身的圖示
        if (!File.Exists(png)) return Icon.ExtractAssociatedIcon(Application.ExecutablePath);
        using (Image source = Artwork.LoadSquare(png))
        {
            if (source == null) return null;
            Export(source, Program.PathOf("app.ico"));
            using (Bitmap small = Resize(source, 64)) return Icon.FromHandle(small.GetHicon());
        }
    }

    static Bitmap Resize(Image source, int side)
    {
        var result = new Bitmap(side, side, PixelFormat.Format32bppArgb);
        using (Graphics g = Graphics.FromImage(result))
        {
            g.InterpolationMode = InterpolationMode.HighQualityBicubic;
            g.DrawImage(source, 0, 0, side, side);
        }
        return result;
    }

    // ICO 格式：檔頭、每個尺寸一筆目錄，後面接各尺寸的 PNG 資料
    static void Export(Image source, string path)
    {
        var images = new List<byte[]>();
        foreach (int side in Sizes)
            using (Bitmap bitmap = Resize(source, side))
            using (var memory = new MemoryStream()) { bitmap.Save(memory, ImageFormat.Png); images.Add(memory.ToArray()); }
        try
        {
            using (var w = new BinaryWriter(File.Create(path)))
            {
                w.Write((short)0); w.Write((short)1); w.Write((short)Sizes.Length);
                int offset = 6 + 16 * Sizes.Length;
                for (int i = 0; i < Sizes.Length; i++)
                {
                    w.Write((byte)(Sizes[i] % 256)); w.Write((byte)(Sizes[i] % 256)); // 256 以 0 表示
                    w.Write((byte)0); w.Write((byte)0); w.Write((short)1); w.Write((short)32);
                    w.Write(images[i].Length); w.Write(offset);
                    offset += images[i].Length;
                }
                foreach (byte[] data in images) w.Write(data);
            }
        }
        catch (IOException e) { Log.Write("icon_export_failed", "path=" + path + " error=" + e.Message); }
        catch (UnauthorizedAccessException e) { Log.Write("icon_export_failed", "path=" + path + " error=" + e.Message); }
    }
}

// 調色盤：色相條、飽和度與明度方塊、常用色、色碼輸入
class ColorPicker : Form
{
    class Canvas : Control
    {
        public Canvas() { SetStyle(ControlStyles.AllPaintingInWmPaint | ControlStyles.OptimizedDoubleBuffer | ControlStyles.UserPaint | ControlStyles.ResizeRedraw, true); Cursor = Cursors.Cross; }
    }

    static readonly string[] Presets = {
        "#1F2933", "#334E68", "#2F5D8C", "#3E7CB1", "#2C7A7B", "#3F7D58", "#6B8E4E", "#B7950B",
        "#C9A227", "#C0703C", "#A8453B", "#8E3B5F", "#6B4C9A", "#4B4E91", "#8A8F98", "#F2F2F2" };

    readonly Canvas field = new Canvas(), strip = new Canvas(), preview = new Canvas();
    readonly TextBox hex = new TextBox { MaxLength = 7, CharacterCasing = CharacterCasing.Upper };
    readonly Color original;
    float hue, saturation, brightness;
    bool syncing;

    public Color Value { get { return FromHsv(hue, saturation, brightness); } }

    public ColorPicker(Color color)
    {
        original = color;
        Text = "選擇顏色";
        Font = Ui.Normal; BackColor = Ui.Card; ForeColor = Ui.Bright;
        FormBorderStyle = FormBorderStyle.FixedDialog; MaximizeBox = false; MinimizeBox = false; ShowInTaskbar = false;
        StartPosition = FormStartPosition.CenterParent;
        int pad = Ui.S(16), width = Ui.S(296);
        ClientSize = new Size(width + pad * 2, Ui.S(392));

        field.Bounds = new Rectangle(pad, pad, width, Ui.S(176));
        strip.Bounds = new Rectangle(pad, field.Bottom + Ui.S(12), width, Ui.S(18));
        field.Paint += PaintField;
        strip.Paint += PaintStrip;
        field.MouseDown += PickField; field.MouseMove += PickField;
        strip.MouseDown += PickHue; strip.MouseMove += PickHue;
        Controls.Add(field); Controls.Add(strip);

        int cell = width / 8, top = strip.Bottom + Ui.S(14);
        for (int i = 0; i < Presets.Length; i++)
        {
            Color preset = ColorTranslator.FromHtml(Presets[i]);
            var swatch = new Button { BackColor = preset, FlatStyle = FlatStyle.Flat, Bounds = new Rectangle(pad + i % 8 * cell, top + i / 8 * Ui.S(34), cell - Ui.S(6), Ui.S(28)) };
            swatch.FlatAppearance.BorderSize = 0;
            Ui.Clip(swatch, 8);
            swatch.Click += delegate { Set(preset); };
            Controls.Add(swatch);
        }

        preview.Bounds = new Rectangle(pad, top + Ui.S(78), Ui.S(96), Ui.S(30));
        preview.Cursor = Cursors.Hand;
        preview.Paint += PaintPreview;
        preview.MouseDown += delegate(object sender, MouseEventArgs e) { if (e.X < preview.Width / 2) Set(original); };
        Controls.Add(preview);
        Controls.Add(Ui.Text("色碼", Ui.Normal, Ui.Dim, pad + Ui.S(112), preview.Top, Ui.S(44), preview.Height));
        hex.Bounds = new Rectangle(pad + Ui.S(160), preview.Top + Ui.S(3), width - Ui.S(160), Ui.S(26));
        Ui.Field(hex);
        hex.TextChanged += delegate { Typed(); };
        Controls.Add(hex);

        var ok = new FlatButton { Text = "確定", DialogResult = DialogResult.OK, Bounds = new Rectangle(pad + width - Ui.S(192), preview.Bottom + Ui.S(16), Ui.S(90), Ui.S(32)) };
        var cancel = new FlatButton { Text = "取消", DialogResult = DialogResult.Cancel, Bounds = new Rectangle(pad + width - Ui.S(90), ok.Top, Ui.S(90), Ui.S(32)) };
        Controls.Add(ok); Controls.Add(cancel);
        AcceptButton = ok; CancelButton = cancel;
        Set(color);
    }

    protected override void OnHandleCreated(EventArgs e) { base.OnHandleCreated(e); Ui.DarkTitle(this); }

    void Set(Color c)
    {
        hue = c.GetHue();
        int max = Math.Max(c.R, Math.Max(c.G, c.B)), min = Math.Min(c.R, Math.Min(c.G, c.B));
        saturation = max == 0 ? 0 : (max - min) / (float)max;
        brightness = max / 255f;
        Sync(true);
    }

    void Sync(bool writeHex)
    {
        if (writeHex)
        {
            syncing = true;
            Color v = Value;
            hex.Text = "#" + v.R.ToString("X2") + v.G.ToString("X2") + v.B.ToString("X2");
            syncing = false;
        }
        field.Invalidate(); strip.Invalidate(); preview.Invalidate();
    }

    void Typed()
    {
        if (syncing) return;
        string text = hex.Text.TrimStart('#');
        int rgb;
        if (text.Length != 6 || !int.TryParse(text, NumberStyles.HexNumber, CultureInfo.InvariantCulture, out rgb)) return;
        Color c = Color.FromArgb(255, Color.FromArgb(rgb));
        hue = c.GetHue();
        int max = Math.Max(c.R, Math.Max(c.G, c.B)), min = Math.Min(c.R, Math.Min(c.G, c.B));
        saturation = max == 0 ? 0 : (max - min) / (float)max;
        brightness = max / 255f;
        Sync(false);
    }

    static float Clamp(float v) { return Math.Max(0, Math.Min(1, v)); }

    void PickField(object sender, MouseEventArgs e)
    {
        if (e.Button != MouseButtons.Left) return;
        saturation = Clamp(e.X / (float)(field.Width - 1));
        brightness = 1 - Clamp(e.Y / (float)(field.Height - 1));
        Sync(true);
    }

    void PickHue(object sender, MouseEventArgs e)
    {
        if (e.Button != MouseButtons.Left) return;
        hue = Clamp(e.X / (float)(strip.Width - 1)) * 359.9f;
        Sync(true);
    }

    void PaintField(object sender, PaintEventArgs e)
    {
        Rectangle r = field.ClientRectangle, wide = Rectangle.Inflate(r, 1, 1);
        using (var pure = new SolidBrush(FromHsv(hue, 1, 1))) e.Graphics.FillRectangle(pure, r);
        using (var white = new LinearGradientBrush(wide, Color.White, Color.FromArgb(0, Color.White), LinearGradientMode.Horizontal)) e.Graphics.FillRectangle(white, r);
        using (var black = new LinearGradientBrush(wide, Color.FromArgb(0, Color.Black), Color.Black, LinearGradientMode.Vertical)) e.Graphics.FillRectangle(black, r);
        Marker(e.Graphics, saturation * (r.Width - 1), (1 - brightness) * (r.Height - 1));
    }

    void PaintStrip(object sender, PaintEventArgs e)
    {
        Rectangle r = strip.ClientRectangle;
        for (int x = 0; x < r.Width; x++)
            using (var pen = new Pen(FromHsv(x * 359.9f / r.Width, 1, 1))) e.Graphics.DrawLine(pen, x, 0, x, r.Height);
        Marker(e.Graphics, hue / 359.9f * (r.Width - 1), r.Height / 2f);
    }

    // 左半原本的顏色（點一下還原），右半新顏色
    void PaintPreview(object sender, PaintEventArgs e)
    {
        int half = preview.Width / 2;
        using (var before = new SolidBrush(original)) e.Graphics.FillRectangle(before, 0, 0, half, preview.Height);
        using (var after = new SolidBrush(Value)) e.Graphics.FillRectangle(after, half, 0, preview.Width - half, preview.Height);
    }

    static void Marker(Graphics g, float x, float y)
    {
        float radius = Ui.S(7);
        g.SmoothingMode = SmoothingMode.AntiAlias;
        using (var outer = new Pen(Color.FromArgb(150, 0, 0, 0), 4)) g.DrawEllipse(outer, x - radius, y - radius, radius * 2, radius * 2);
        using (var inner = new Pen(Color.White, 2)) g.DrawEllipse(inner, x - radius, y - radius, radius * 2, radius * 2);
    }

    static Color FromHsv(float h, float s, float v)
    {
        int sector = (int)(h / 60) % 6;
        float f = h / 60 - (int)(h / 60);
        int hi = (int)Math.Round(v * 255), p = (int)Math.Round(v * (1 - s) * 255);
        int q = (int)Math.Round(v * (1 - f * s) * 255), t = (int)Math.Round(v * (1 - (1 - f) * s) * 255);
        if (sector == 0) return Color.FromArgb(hi, t, p);
        if (sector == 1) return Color.FromArgb(q, hi, p);
        if (sector == 2) return Color.FromArgb(p, hi, t);
        if (sector == 3) return Color.FromArgb(p, q, hi);
        if (sector == 4) return Color.FromArgb(t, p, hi);
        return Color.FromArgb(hi, p, q);
    }
}

class SettingsWindow : Form, IMessageFilter
{
    static readonly string[][] Tabs = {
        new[] { "general", "一般" }, new[] { "custom", "自訂" }, new[] { "nebron", "內布隆" }, new[] { "options", "設定" }, new[] { "save", "儲存 / 備份" }, new[] { "window", "遊戲視窗" }, new[] { "about", "關於" } };
    static readonly string[][] Groups = {
        new[] { "area", "辨識區域" }, new[] { "titles", "輸出稱號" }, new[] { "synergy", "輔助稱號" }, new[] { "other", "其他功能" },
        new[] { "awakening", "覺醒" }, new[] { "moon", "諾亞" }, new[] { "memo", "高熵便條" }, new[] { "reset", "重設 / 全域鍵" } };
    // 「自訂」分頁左側的四種計時器，對應 CustomWindow.Kind
    static readonly string[][] Kinds = {
        new[] { "custom", "自訂" }, new[] { "photo", "圖示" }, new[] { "note", "便箋" }, new[] { "screen", "畫面辨識" } };
    static readonly Dictionary<string, string[]> Members = new Dictionary<string, string[]> {
        { "titles", new[] { "baekgwi", "overpower", "dusk", "dogma" } },
        { "synergy", new[] { "steel", "guardian", "focus" } },
        { "other", new[] { "flow", "enc", "dilation", "wind", "boss" } },
        { "awakening", new[] { "chowall", "artifact", "IceQueen", "BookofFate", "addps" } },
        { "moon", new[] { "moon_new", "moon_half", "moon_full", "horary" } },
        { "memo", new[] { MemoWindow.TextId, MemoWindow.ImageId } } };

    readonly IList<TimerWindow> timers;
    readonly ScreenWatcher watcher;
    readonly TitleSwitch titleSwitch;
    readonly Dictionary<string, KeySlot> global;
    readonly Ini cfg;
    readonly Actions act;
    readonly NebronControl nebron;
    readonly Dictionary<string, string> picked = new Dictionary<string, string>();
    string tab = "general", group = "titles", kind = "custom";
    FlatButton waiting;
    KeySlot waitSlot;
    bool editing;

    Action refresh;  // 更新即時吻合率
    readonly System.Windows.Forms.Timer live = new System.Windows.Forms.Timer { Interval = 300 };
    Panel rows;  // 目前正在填入的設定欄
    Card box;    // 目前正在填入的分組卡片
    int y, pageY; // 卡片內、頁面上的下一個位置

    public SettingsWindow(Ini cfg, IList<TimerWindow> timers, ScreenWatcher watcher, TitleSwitch titleSwitch, Dictionary<string, KeySlot> global, Actions act, NebronControl nebron)
    {
        Application.AddMessageFilter(this);
        Disposed += delegate { Application.RemoveMessageFilter(this); };
        this.nebron = nebron;
        this.cfg = cfg; this.timers = timers; this.watcher = watcher; this.titleSwitch = titleSwitch; this.global = global; this.act = act;
        Text = "艾爾之光計時器 v1.0.2";
        if (AppIcon.Current != null) Icon = AppIcon.Current;
        Font = Ui.Normal;
        FormBorderStyle = FormBorderStyle.FixedSingle;
        MaximizeBox = false;
        StartPosition = FormStartPosition.CenterScreen;
        Rectangle usable = Screen.PrimaryScreen.WorkingArea; // 低解析度時縮小視窗，避免超出畫面
        ClientSize = new Size(Math.Min(Ui.S(1000), usable.Width - Ui.S(16)), Math.Min(Ui.S(640), usable.Height - Ui.S(48)));
        live.Tick += delegate { if (Visible && refresh != null) refresh(); };
        live.Start();
        Build();
    }

    public void KeepOnScreen() { if (WindowState == FormWindowState.Normal && !Program.OnScreen(Bounds)) CenterToScreen(); }
    protected override void OnHandleCreated(EventArgs e) { base.OnHandleCreated(e); Ui.DarkTitle(this); }

    TimerWindow Find(string id) { return timers.First(t => t.Id == id); }
    void Later(Action change) { BeginInvoke((MethodInvoker)delegate { change(); Build(); }); }
    void Go(Action change) { Cancel(); Later(change); }

    [DllImport("user32.dll")] static extern IntPtr SendMessage(IntPtr window, int message, IntPtr w, IntPtr l);
    [DllImport("user32.dll")] static extern bool RedrawWindow(IntPtr window, IntPtr area, IntPtr region, uint flags);

    // 換頁時先凍結畫面，新內容全部排好再一次畫出來，避免閃爍
    public void Build()
    {
        const int SetRedraw = 0x0B;
        const uint Invalidate = 1, Erase = 4, AllChildren = 0x80, UpdateNow = 0x100, Frame = 0x400;
        // 隱藏中的視窗不能用：恢復重繪時 Windows 會把它變成顯示
        bool freeze = IsHandleCreated && Visible;
        if (freeze) SendMessage(Handle, SetRedraw, IntPtr.Zero, IntPtr.Zero);
        try { Rebuild(); }
        finally
        {
            if (freeze)
            {
                SendMessage(Handle, SetRedraw, new IntPtr(1), IntPtr.Zero);
                RedrawWindow(Handle, IntPtr.Zero, IntPtr.Zero, Invalidate | Erase | AllChildren | UpdateNow | Frame);
            }
        }
    }

    // 滾輪只捲動頁面：停在數字框、滑桿、下拉選單上時不改變設定值（展開中的下拉選單除外）
    public bool PreFilterMessage(ref Message m)
    {
        const int MouseWheel = 0x20A;
        if (m.Msg != MouseWheel) return false;
        Control c = Control.FromChildHandle(m.HWnd);
        while (c != null && !(c is NumericUpDown || c is TrackBar || c is ComboBox)) c = c.Parent;
        if (c == null) return false;
        var list = c as ComboBox;
        if (list != null && list.DroppedDown) return false;
        Control page = c.Parent; // 所在的捲動頁面（設定頁、自訂形狀視窗）
        while (page != null && !(page is Panel && ((Panel)page).AutoScroll)) page = page.Parent;
        if (page == null) return false;
        var scroll = (Panel)page;
        int delta = (short)((long)m.WParam >> 16); // 高 16 位元是滾動量，往下為負
        scroll.AutoScrollPosition = new Point(0, Math.Max(0, -scroll.AutoScrollPosition.Y - delta));
        return true;
    }

    bool? titleDark; // 標題列目前的配色；沒變就不重設
    void Rebuild()
    {
        Cancel();
        refresh = null;
        SuspendLayout();
        foreach (Control old in Controls.OfType<Control>().ToList()) old.Dispose();
        rows = null; box = null; inset = 0;
        BackColor = Ui.Back; ForeColor = Ui.Bright;
        if (IsHandleCreated && titleDark != Ui.Dark) { Ui.DarkTitle(this); titleDark = Ui.Dark; }
        int x = Ui.S(16);
        foreach (string[] t in Tabs)
        {
            string id = t[0];
            int w = TextRenderer.MeasureText(t[1], Ui.Bold).Width + Ui.S(22);
            var b = new FlatButton { Text = t[1], Tab = true, Selected = tab == id, Bounds = new Rectangle(x, Ui.S(6), w, Ui.S(40)) };
            b.Click += delegate { Go(() => tab = id); };
            Controls.Add(b);
            x += w + Ui.S(4);
        }
        var quit = new FlatButton { Text = "關閉程式", ForeColor = Ui.Red, Bounds = new Rectangle(ClientSize.Width - Ui.S(112), Ui.S(8), Ui.S(96), Ui.S(30)) };
        quit.Click += delegate { Application.Exit(); };
        Controls.Add(quit);
        Controls.Add(new Panel { BackColor = Ui.Line, Bounds = new Rectangle(0, Ui.S(46), ClientSize.Width, 1) });

        if (tab == "general") General();
        else if (tab == "nebron") NebronPage();
        else if (tab == "options") { Editor(Ui.S(16), ClientSize.Width - Ui.S(32)); Options(); }
        else if (tab == "save") { Editor(Ui.S(16), ClientSize.Width - Ui.S(32)); Save(); }
        else if (tab == "window") { Editor(Ui.S(16), ClientSize.Width - Ui.S(32)); WindowPage(); }
        else if (tab == "about") { Editor(Ui.S(16), ClientSize.Width - Ui.S(32)); About(); }
        else Customs();
        EndEditor();
        ResumeLayout();
        ActiveControl = null;
    }

    // ---- 版面 ----
    int inset; // 分頁上方另有內容時，欄位往下讓出的高度
    int Top0 { get { return Ui.S(60) + inset; } }
    int BodyH { get { return ClientSize.Height - Top0 - Ui.S(14); } }

    Panel Column(int x, int w)
    {
        var frame = new RoundPanel(12, Ui.Card) { Bounds = new Rectangle(x, Top0, w, BodyH) };
        var p = new Panel { AutoScroll = true, BackColor = Ui.Card, Bounds = new Rectangle(Ui.S(1), Ui.S(8), w - Ui.S(2), BodyH - Ui.S(16)) };
        Ui.NativeTheme(p);
        frame.Controls.Add(p);
        Controls.Add(frame);
        return p;
    }

    void Editor(int x, int w)
    {
        rows = new Panel { AutoScroll = true, BackColor = Ui.Back, Bounds = new Rectangle(x, Top0, w, BodyH) };
        Ui.NativeTheme(rows);
        pageY = 0;
        Controls.Add(rows);
    }
    void EndEditor()
    {
        if (rows == null) return;
        CloseCard();
        rows.Controls.Add(new Panel { BackColor = Ui.Back, Bounds = new Rectangle(0, pageY, 1, 1) });
    }
    int PageW { get { return rows.Width - SystemInformation.VerticalScrollBarWidth - Ui.S(2); } }
    void CloseCard()
    {
        if (box == null) return;
        box.Height = y + Ui.S(8);
        pageY += box.Height + Ui.S(14);
        box = null;
    }

    // 左側的分類清單
    void Nav(string[][] entries, string current, Action<string> choose)
    {
        Panel nav = Column(Ui.S(16), Ui.S(150));
        for (int i = 0; i < entries.Length; i++)
        {
            string id = entries[i][0];
            var b = new FlatButton { Text = entries[i][1], Nav = true, Selected = current == id, Bounds = new Rectangle(Ui.S(6), Ui.S(6) + i * Ui.S(44), Ui.S(138), Ui.S(38)) };
            b.Click += delegate { Go(() => choose(id)); };
            nav.Controls.Add(b);
        }
    }

    void General()
    {
        Nav(Groups, group, id => group = id);
        string[] ids;
        if (!Members.TryGetValue(group, out ids))
        {
            Editor(Ui.S(178), ClientSize.Width - Ui.S(194));
            if (group == "area") AreaPage(); else ResetPage();
            return;
        }
        Panel list = Column(Ui.S(178), Ui.S(232));
        string selected = picked.ContainsKey(group) ? picked[group] : ids[0];
        Tiles(list, Ui.S(6), ids.Select(Find), selected, group);
        Editor(Ui.S(420), ClientSize.Width - Ui.S(436));
        var memo = Find(selected) as MemoWindow;
        if (memo != null) MemoPage(memo); else TimerPage(Find(selected));
    }

    void Customs()
    {
        Nav(Kinds, kind, id => kind = id);
        List<CustomWindow> mine = timers.OfType<CustomWindow>().Where(t => t.Kind == kind).ToList();
        Panel list = Column(Ui.S(178), Ui.S(232));
        var add = new FlatButton { Text = "新增計時器", Bounds = new Rectangle(Ui.S(6), 0, Ui.S(204), Ui.S(38)) };
        add.Click += delegate { Go(() => { CustomWindow made = act.Add(kind); picked[made.Kind] = made.Id; }); };
        list.Controls.Add(add);
        list.Controls.Add(Ui.Text("我的計時器（" + mine.Count + "）", Ui.Small, Ui.Dim, Ui.S(6), Ui.S(48), Ui.S(208), Ui.S(26)));
        string wanted;
        picked.TryGetValue(kind, out wanted);
        CustomWindow selected = mine.Find(t => t.Id == wanted) ?? mine.FirstOrDefault();
        Tiles(list, Ui.S(76), mine.Cast<TimerWindow>(), selected == null ? "" : selected.Id, kind);
        Editor(Ui.S(420), ClientSize.Width - Ui.S(436));
        if (selected != null) { CustomPage(selected); return; }
        Header("還沒有計時器");
        Section("說明");
        Note(kind == "screen" ? "新增後框選一個增益圖示，圖示出現時就會自動倒數。" : kind == "note" ? "便箋是用顏色和文字標示的計時器，不需要圖片。"
            : kind == "photo" ? "圖示計時器可以從畫面裁切圖片，或使用自己的圖片檔。" : "按「新增計時器」，再設定名稱、秒數和快捷鍵。");
    }

    void MemoPage(MemoWindow t)
    {
        Header(t.Title);
        Section("基本設定");
        Row("顯示", Switch(t.On, on => { act.Toggle(t, on); Later(() => { }); }), Hint("", 260));
        if (t.IsText)
        {
            var input = new TextBox { Text = t.Content.Replace("\r\n", "\n").Replace("\n", "\r\n"), Multiline = true, AcceptsReturn = true, MaxLength = 500, BorderStyle = BorderStyle.None, Width = Ui.S(345), ScrollBars = ScrollBars.Vertical };
            input.Height = Ui.S(84);
            Control framed = Framed(input);
            framed.Height = input.Height + Ui.S(14);
            input.Top = Ui.S(7);
            input.TextChanged += delegate { t.Content = input.Text; };
            Row("文字", framed);
        }
        else Note("直接拖曳懸浮便條即可移動位置。");
        Section("顯示");
        Row("大小 %", Number(Math.Round(t.Zoom * 100), 50, MemoWindow.MostZoom * 100, 0, v => { t.Zoom = (float)(v / 100); cfg.Set(t.Id + ".zoom", t.Zoom); cfg.Save(); t.ApplyZoom(); act.Resized(t); }), Hint("100 為一般圖示的高度", 260));
        Row("比例", Number(t.Ratio, MemoWindow.LeastRatio, MemoWindow.MostRatio, 2, v => { t.SetRatio(v); act.Resized(t); }), Hint("寬為高的幾倍", 120));
        Row("", Make("恢復預設大小與比例", 180, () =>
        {
            t.Zoom = (float)MemoWindow.DefaultZoom(t.Id);
            cfg.Set(t.Id + ".zoom", t.Zoom);
            t.SetRatio(null);
            act.Resized(t);
            Later(() => { });
        }));
        if (t.IsText)
        {
            Row("文字顏色", ColorButton(t.Tint, c => { t.Tint = c; t.Invalidate(); }));
            Row("文字大小 %", Number(Math.Min(100, t.TextPercent), 50, 100, 0, t.SetTextPercent), Hint("100 為放得下的最大字級", 240));
        }
        Row("底色", ColorButton(t.Fill, c => { t.SetFill(c); Later(() => { }); }), Make("恢復預設", 100, () => { t.ClearFill(); t.SetFillAlpha(70); Later(() => { }); }));
        Row("底色不透明度 %", Number(t.BackAlpha, 0, 100, 0, t.SetFillAlpha), Hint("0 為全透明", 120));
        Row("顯示外框", Switch(t.Bordered, on => t.Bordered = on));
    }

    void Tiles(Panel list, int top, IEnumerable<TimerWindow> items, string selected, string key)
    {
        foreach (TimerWindow item in items)
        {
            TimerWindow t = item;
            list.Controls.Add(new Tile(t, t.Id == selected, () => Go(() => picked[key] = t.Id), on => act.Toggle(t, on)) { Bounds = new Rectangle(Ui.S(6), top, Ui.S(204), Ui.S(46)) });
            top += Ui.S(52);
        }
    }

    // ---- 設定欄的元件 ----
    const int LabelW = 130;
    void Header(string text) { rows.Controls.Add(Ui.Text(text, Ui.Title, Ui.Bright, Ui.S(4), pageY, PageW - Ui.S(8), Ui.S(30))); pageY += Ui.S(38); }
    void Section(string text)
    {
        CloseCard();
        box = new Card(text) { Location = new Point(0, pageY), Width = PageW };
        rows.Controls.Add(box);
        y = Card.HeadHeight + Ui.S(10);
    }
    // 超連結：交給 explorer 開啟，避免瀏覽器沿用本程式的管理員權限
    void Link(string url)
    {
        int h = Ui.S(24);
        var l = new LinkLabel { Text = url, UseMnemonic = false, Font = Ui.Small, AutoSize = false, Bounds = new Rectangle(Ui.S(18), y, box.Width - Ui.S(36), h),
            LinkColor = Color.FromArgb(40, 130, 230), ActiveLinkColor = Color.FromArgb(230, 90, 60), BackColor = Color.Transparent };
        l.LinkClicked += delegate
        {
            // explorer 遇到帶 ? & = 的網址會改開資料夾，所以先寫成捷徑檔再交給它開
            try
            {
                string shortcut = Path.Combine(Path.GetTempPath(), "ElswordTimer_link.url");
                File.WriteAllText(shortcut, "[InternetShortcut]\r\nURL=" + url + "\r\n");
                Process.Start("explorer.exe", "\"" + shortcut + "\"");
            }
            catch (Exception e)
            {
                if (!(e is Win32Exception || e is IOException || e is UnauthorizedAccessException)) throw;
                Log.Write("open_link_failed", "error=" + e.Message);
            }
        };
        box.Controls.Add(l);
        y += h + Ui.S(4);
    }

    void Note(string text, bool warn = false)
    {
        int w = box.Width - Ui.S(36);
        // 量測與繪製要用同一套文字引擎（GDI），否則實際換行比量到的多，最後一行會被切掉
        int h = TextRenderer.MeasureText(text, Ui.Small, new Size(w - Ui.S(12), 0), TextFormatFlags.WordBreak | TextFormatFlags.TextBoxControl).Height + Ui.S(8);
        Label l = Ui.Text(text, Ui.Small, warn ? Ui.Amber : Ui.Dim, Ui.S(18), y, w, h);
        l.UseCompatibleTextRendering = false;
        box.Controls.Add(l);
        y += h + Ui.S(4);
    }
    void Row(string label, params Control[] items)
    {
        if (label != "" && y > Card.HeadHeight + Ui.S(10)) { box.Dividers.Add(y); y += Ui.S(7); }
        int height = items.Aggregate(Ui.S(32), (h, c) => Math.Max(h, c.Height));
        box.Controls.Add(Ui.Text(label, Ui.Normal, Ui.Bright, Ui.S(18), y, Ui.S(LabelW), height));
        int x = Ui.S(18 + LabelW);
        foreach (Control c in items)
        {
            c.Location = new Point(x, y + (height - c.Height) / 2);
            box.Controls.Add(c);
            x += c.Width + Ui.S(8);
        }
        y += height + Ui.S(6);
    }
    FlatButton Make(string text, int w, Action click)
    {
        var b = new FlatButton { Text = text, Size = new Size(Ui.S(w), Ui.S(32)) };
        b.Click += delegate { Cancel(); click(); };
        return b;
    }
    Toggle Switch(bool on, Action<bool> change)
    {
        var t = new Toggle { Checked = on, Size = new Size(Ui.S(40), Ui.S(22)) };
        t.Click += delegate { Cancel(); if (change != null) change(t.Checked); };
        return t;
    }
    // 原生輸入框是直角，去掉邊框後放進圓角底框
    public static Control Framed(Control input)
    {
        var frame = new RoundPanel(9, Ui.Box) { Size = new Size(input.Width + Ui.S(16), Ui.S(32)) };
        Ui.Field(input);
        input.Location = new Point(Ui.S(8), (frame.Height - input.Height) / 2);
        frame.Controls.Add(input);
        return frame;
    }

    Control Number(double value, double min, double max, int places, Action<double> change)
    {
        var n = new NumericUpDown { Minimum = (decimal)min, Maximum = (decimal)max, DecimalPlaces = places, Width = Ui.S(80), BorderStyle = BorderStyle.None };
        n.Value = (decimal)Math.Min(max, Math.Max(min, value));
        n.ValueChanged += delegate { change((double)n.Value); };
        return Framed(n);
    }
    Label Hint(string text, int w = 200) { return Ui.Text(text, Ui.Small, Ui.Dim, 0, 0, Ui.S(w), Ui.S(28)); }
    FlatButton Key(KeySlot slot)
    {
        var b = new FlatButton { Text = slot.KeyName, Caption = slot.Label, Muted = slot.Key == 0, Size = new Size(Ui.S(140), Ui.S(32)) };
        b.Click += delegate { Cancel(); waiting = b; waitSlot = slot; b.Active = true; b.Invalidate(); };
        b.MouseUp += (sender, e) => { if (e.Button == MouseButtons.Right) Unbind(b, slot); };
        keyTips.SetToolTip(b, "左鍵設定，右鍵清除");
        return b;
    }
    void Keys(string label, IList<KeySlot> slots)
    {
        int columns = Math.Max(1, (box.Width - Ui.S(18 + LabelW + 10)) / Ui.S(148));
        for (int i = 0; i < slots.Count; i += columns) Row(i == 0 ? label : "", slots.Skip(i).Take(columns).Select(k => (Control)Key(k)).ToArray());
    }
    Control ColorButton(Color color, Action<Color> change)
    {
        var b = new Button { BackColor = color, FlatStyle = FlatStyle.Flat, Size = new Size(Ui.S(60), Ui.S(26)) };
        b.FlatAppearance.BorderSize = 0;
        Ui.Clip(b, 9);
        // 加細框，和背景相近的顏色（例如白色）才看得見
        b.Paint += (sender, e) =>
        {
            e.Graphics.SmoothingMode = SmoothingMode.AntiAlias;
            using (GraphicsPath p = Ui.Round(new RectangleF(0.5f, 0.5f, b.Width - 1.5f, b.Height - 1.5f), Ui.S(9)))
            using (var pen = new Pen(Color.FromArgb(130, 130, 130))) e.Graphics.DrawPath(pen, p);
        };
        b.Click += delegate
        {
            Cancel(); editing = true;
            using (var d = new ColorPicker(b.BackColor))
                if (d.ShowDialog(this) == DialogResult.OK) { b.BackColor = d.Value; change(d.Value); }
            editing = false;
        };
        return b;
    }
    // 一組音效設定：開關、檔案、音量，變更後立即儲存
    void SoundRows(string id, string label)
    {
        Row(label, Switch(Sound.On(id), on => { cfg.Set(id + ".snd", on ? 1 : 0); cfg.Save(); }));
        FlatButton file = null;
        file = Make(Path.GetFileName(Sound.FileOf(id)), 220, () => PickSound(id, file));
        Row("音效檔", file, Make("試聽", 70, () => TestSound(id)));
        Label percent = Hint("", 60);
        var volume = new TrackBar { AutoSize = false, Minimum = 0, Maximum = 100, TickStyle = TickStyle.None, BackColor = Ui.Card,
            Value = Math.Max(0, Math.Min(100, (int)cfg.Num(id + ".sndvol", 70))), Size = new Size(Ui.S(220), Ui.S(30)) };
        percent.Text = volume.Value + "%";
        volume.ValueChanged += delegate { percent.Text = volume.Value + "%"; cfg.Set(id + ".sndvol", volume.Value); cfg.Save(); };
        Row("音量", volume, percent);
    }
    void PickSound(string id, FlatButton shown)
    {
        editing = true;
        using (var d = new OpenFileDialog { Filter = "音效檔|*.wav;*.mp3" })
            if (d.ShowDialog(this) == DialogResult.OK) { cfg.Set(id + ".sndfile", d.FileName); cfg.Save(); shown.Text = Path.GetFileName(d.FileName); shown.Invalidate(); }
        editing = false;
    }
    void TestSound(string id)
    {
        if (!Sound.Play("test", Sound.FileOf(id), (int)cfg.Num(id + ".sndvol", 70))) MessageBox.Show(this, "無法播放此音效檔。", Text);
    }

    // ---- 各頁內容 ----
    void TimerPage(TimerWindow t)
    {
        Header(t.Title);
        Section("基本設定");
        Row(t is BossWindow ? t.Title : "啟用", Switch(t.On, on => { act.Toggle(t, on); Later(() => { }); }));
        if (t is BossWindow)
        {
            // 強者排熱關閉時不能勾選，但保留原本的選擇，重新開啟後恢復
            var owner = (BossWindow)t;
            Toggle stone = Switch(t.On && owner.CounterOn, on => owner.CounterOn = on);
            stone.Enabled = t.On;
            Row("反擊魔法石", stone, Hint(t.On ? "血量 " + BossState.CounterPercent + "% 以下時提示並更換圖示" : "需先開啟「強者排熱」", 300));
        }
        if (t.Unverified) Note("預設秒數未經確認，請依遊戲內冷卻時間調整。", true);
        if (t.Direction != null)
        {
            Row("稱號切換", Key(titleSwitch.Slot), Key(t.Direction));
            Note("稱號鍵＋方向鍵裝備（外框變藍），裝備中" + (t.Slots.Length > 0 ? "按觸發鍵" : "覺醒") + "才倒數。");
        }
        var boss = t as BossWindow;
        if (boss != null)
        {
            BossPage(boss);
            Appearance(t, false);
            Section("反擊魔法石");
            SoundRows(t.Id + ".counter", "提示音");
            Note("Boss 血量剩下最大值的 " + BossState.CounterPercent + "% 時播放一次音效，圖示換成反擊魔法石，直到回血超過或換下一隻 Boss。只想換圖片時，關閉提示音即可。");
            return;
        }
        var flow = t as FlowWindow;
        var pattern = t as PatternWindow;
        if (pattern != null)
        {
            Note(CycleNote(pattern.Dungeon));
            PatternKeys(pattern);
            Appearance(t, false);
            return;
        }
        if (t.Id == "enc")
        {
            Note("畫面出現鼓舞增益時自動開始；增益再次出現，或剩餘秒數跳回起始值時會重新倒數。基本冷卻 120 秒，扣掉寵物寶石的冷卻減少總和。");
            Label shown = Hint("");
            Action show = () => shown.Text = "實際冷卻 " + t.Clock.Duration.ToString("0.#") + " 秒";
            show();
            Row("冷卻減少總和 %", Number(cfg.Num("enc.reduction", 0), 0, 90, 1, v => { cfg.Set("enc.reduction", v); t.SetSeconds(120 * (1 - v / 100)); show(); }), shown);
        }
        else if (t is CycleWindow) Note("按快捷鍵開始，每 60 秒循環：藍 20 秒 → 紫 20 秒 → 黃 15 秒 → 白 5 秒。重設鍵按一下回到藍色重新開始，連按兩下停止。");
        else if (t.Id == "addps")
        {
            Note("啟用後進入 ADD 專用模式：按一下覺醒鍵開始超越欄倒數、圖示變彩色；再按一下停止、圖示變灰。藥水鍵作用相同。變回灰色後，在內部冷卻時間內不能再次覺醒。");
            Row("覺醒鍵", Key(global["awaken"]), Hint("與「重設 / 全域鍵」共用", 220));
            Row("內部冷卻(秒)", Number(cfg.Num("addps.cooldown", App.DefaultAddCooldown), 0, 60, 1, v => { cfg.Set("addps.cooldown", v); cfg.Save(); }), Hint("0 為不限制", 220));
            Row("再覺醒補正(秒)", Number(cfg.Num("addps.offset", App.DefaultAddOffset), 0, 10, 1, v => { cfg.Set("addps.offset", v); cfg.Save(); }), Hint("第二次起超越欄延後開始", 220));
        }
        else if (t is WindWindow) WindRows((WindWindow)t);
        else if (t is RepeatWindow) Note("冷卻固定 20 秒。");
        else if (flow == null) Row("秒數", Number(t.Clock.Duration, 1, 3600, 1, t.SetSeconds));
        else
        {
            Row("冷卻秒數", Number(t.Clock.Duration, 1, 3600, 1, t.SetSeconds), Hint("預設 15"));
            Row("辨識後秒數", Number(flow.BuffDuration, 1, 3600, 1, flow.SetBuffSeconds), Hint("預設 60"));
        }
        Section("按鍵");
        if (t.Slots.Length > 0) Keys(flow != null ? "消耗品鍵" : "觸發鍵", t.Slots);
        if (flow != null)
        {
            Row("冷卻重設鍵", Key(t.ResetSlot));
            Row("增益重設鍵", Key(flow.BuffResetSlot));
            Note("兩顆重設鍵各自獨立：按一下讓倒數中的秒數重新開始，快速連按兩下才停止（增益重設鍵停止時一併清空計數器）。全域重設鍵同樣是按一下重新倒數、連按兩下停止。");
        }
        else
        {
            Row("重設鍵", Key(t.ResetSlot));
            Note("重設鍵按一次讓倒數秒數從頭開始，快速連按兩次重設此項目的全部觸發。");
        }
        if (t.Id == "chowall") Note("開始倒數後會一直自動重複，連按兩次重設鍵才停止。");
        if (flow == null && t.Id != "addps" && t.CanUseAwaken) AwakenRow(t);

        if (t.Id.StartsWith("moon_")) MoonRecognition(t);
        if (ScreenWatcher.EffectIds.Contains(t.Id) && (!(t is WindWindow) || ((WindWindow)t).Scan)) EffectRecognition(t);
        if (t.Id == "chowall" || t.Id == "dilation" || t.Id == "enc" || flow != null) Recognition(t.Id, flow != null ? "流水增益" : t.Title);
        if (t.Id == "chowall")
        {
            Section("BETA");
            Row("超越圖示檢查", Switch(ScreenTarget.SkipEleven, on => { cfg.Set("chowall.skip11", on ? 1 : 0); cfg.Save(); }), Hint("", 340));
            Note("只有直接以10出現的超越圖示才會觸發。");
			Note("如果該觸發時沒有反應，請先關閉這個開關。");
            ExceptSection(t.On);
        }
        if (flow != null)
        {
            Section("流水寵物");
            Row("自動辨識寵物", Switch(act.PetOn(), act.SetPet));
            PetArea();
            Recognition("pet27", "寵物道具起始數字", true);
        }
        Appearance(t, flow != null);
        if (t is WindWindow) SoundRows(t.Id + ".scan", "辨識結束音效");
    }

    void BossPage(BossWindow t)
    {
        Note("血條層數降到最大值的 50% 以下時，圖示由「強者」換成「排熱」。持續到按重設鍵，或層數一次回升超過最大血量的 " + BossState.NextBoss + "%（下一隻 Boss）。");
        if (!watcher.EffectAreaSet) Note("尚未框選 Boss血條，請到「辨識區域」框選。", true);
        Section("切換時機");
        Row("提前條數", Number(t.State.Lead, 0, 500, 0, t.SetLead), Hint("預設 0，到 50% 才切換", 260));
        Note("比 50% 提前幾條切換成排熱。例如 300 條的 Boss 填 10，剩 160 條時就切換。");
        Section("按鍵");
        Row("重設鍵", Key(t.ResetSlot));
        Note("按一下重設；之後第一個穩定讀到的數值就是新的最大血量。全域重設鍵也會重設。");
    }

    void WindRows(WindWindow t)
    {
        Row("畫面辨識", Switch(t.Scan, on => { t.Scan = on; act.Toggle(t, t.On); Later(() => { }); }), Hint("開啟後兩段倒數：上方辨識、下方按鍵", 300));
        Row("按鍵秒數", Number(t.Clock.Duration, 1, 3600, 1, t.SetSeconds), Hint("預設 " + t.Standard + "，倒數中再按會重新開始", 300));
        if (t.Scan) Row("辨識秒數", Number(t.ScanSeconds, 1, 3600, 1, t.SetScanSeconds), Hint("預設 " + t.Standard));
    }

    void AwakenRow(TimerWindow t) { Row("覺醒觸發", Switch(t.AwakenTrigger, on => t.AwakenTrigger = on), Hint("覺醒鍵、藥水鍵可啟動", 260)); }

    void PetArea()
    {
        Note("框選寵物藥水，請涵蓋左右兩罐區域", true);
        Row("寵物欄區域", Make(watcher.PetAreaSet ? "已框選，重新框選" : "框選區域", 170, () => PickArea("請框選寵物道具欄的兩個格子（Esc：搜尋整個畫面）", watcher.SetPet, 20)));
    }

    void Recognition(string id, string name, bool number = false)
    {
        if (!number) Section("畫面辨識");
        bool mine = Program.HasUserMatch(id);
        var items = new List<Control> { Make(mine ? "已自訂，重新擷取" : "擷取辨識圖", 170,
            () => CaptureImage(id, number ? "只框住寵物道具剛使用時的黃色數字，盡量貼齊（Esc：取消）" : "沿圖示外框拖曳框選「" + name + "」（Esc：取消）")) };
        if (mine) items.Add(Make("還原預設", 100, () => { File.Delete(Program.UserMatch(id)); watcher.Reload(0); Later(() => { }); }));
        MatchImage(id, number ? "目前數字圖" : "目前辨識圖");
        Row(number ? "起始數字圖" : "辨識圖", items.ToArray());
        if (id == "chowall") Note("請在超越BUFF出現的瞬間截取圖片");
        bool start = id == "chowall" || id == "flow";
        Levels(id, !number, number || start, number ? 80 : ScreenTarget.NumberDefault(id));
    }

    // 月像沒有內建辨識圖，需要自己擷取
    void MoonRecognition(TimerWindow t)
    {
        Section("畫面辨識");
        bool set = Program.HasUserMatch(t.Id);
        if (set) MatchImage(t.Id, "目前辨識圖");
        else BuiltInImages(t.Id);
        var items = new List<Control> { Make(set ? "重新擷取" : "改用自己擷取", 170, () =>
        {
            CaptureImage(t.Id, "「" + t.Title + "」出現時，沿圖示外框拖曳框選（Esc：取消）");
        }) };
        if (set) items.Add(Make("改回內建", 100, () => { File.Delete(Program.UserMatch(t.Id)); watcher.ReloadMoons(0); Later(() => { }); }));
        Row("辨識圖", items.ToArray());
        if (!watcher.MoonAreaSet) Note("尚未框選月像區域，請到「辨識區域」框選。", true);
        Row("圖示辨識率 %", Number(Math.Round(ScreenTarget.Level(t.Id, "iconlevel", MoonDetector.DefaultLevel) * 100), 50, 99, 0, v => { cfg.Set(t.Id + ".iconlevel", v); cfg.Save(); watcher.ApplyLevels(); }),
            Hint("預設 " + MoonDetector.DefaultLevel + "，誤判就調高", 170));
        Label live = Hint("", 330);
        Row("目前吻合率", live);
        MoonDetector.Phase phase = watcher.Moons.Find(t.Id);
        refresh = () => live.Text = phase.On ? Percent(phase.Score) : "未啟用";
        refresh();
        Note("月像區域內正顯示這個月像時，覺醒（覺醒鍵、藥水鍵）才開始倒數；倒數中不會重新開始。");
    }

    // 風之水晶球、命運的預言書：內建 Boss Debuff 辨識圖，可自行擷取覆蓋
    void EffectRecognition(TimerWindow t)
    {
        string id = t.Id;
        Section("畫面辨識");
        bool set = Program.HasUserMatch(id);
        if (Program.HasMatch(id)) MatchImage(id, "目前辨識圖");
        var items = new List<Control> { Make(set ? "重新擷取" : "擷取辨識圖", 170,
            () => CaptureImage(id, "「" + t.Title + "」效果圖示出現時，沿圖示外框拖曳框選（Esc：取消）")) };
        if (set) items.Add(Make("清除", 80, () => { File.Delete(Program.UserMatch(id)); act.EffectChanged(id); Later(() => { }); }));
        Row("辨識圖", items.ToArray());
        if (!watcher.EffectAreaSet) Note("尚未框選 Boss血條，請到「辨識區域」框選。", true);
        if (Program.HasMatch(id)) Levels(id, true, false, 0);
        Note("Debuff 圖示在 Boss血條區域內出現時自動開始倒數；數字回到起始秒數時重新倒數。請在顯示起始秒數的瞬間擷取辨識圖。");
    }

    void BuiltInImages(string id)
    {
        var views = new List<Control>();
        foreach (Bitmap image in MoonDetector.BuiltIn(id))
        {
            var view = new PictureBox { Image = image, SizeMode = PictureBoxSizeMode.Zoom, BackColor = Ui.Box, Size = new Size(Ui.S(52), Ui.S(52)) };
            Ui.Clip(view, 10);
            Bitmap held = image;
            view.Disposed += delegate { held.Dispose(); };
            views.Add(view);
        }
        Row("內建辨識圖", views.ToArray());
    }

    // 目前使用中的辨識圖（自訂或內建）
    void MatchImage(string id, string label)
    {
        Bitmap image = Program.LoadMatch(id);
        var view = new PictureBox { Image = image, SizeMode = PictureBoxSizeMode.Zoom, BackColor = Ui.Box,
            Size = new Size(Ui.S(72), Ui.S(72)) };
        Ui.Clip(view, 10);
        view.Disposed += delegate { image.Dispose(); };
        Row(label, view, Hint(Program.HasUserMatch(id) ? "自訂" : "內建", 60));
    }

    // 辨識率：越高越嚴謹，越低越寬鬆
    void Levels(string id, bool icon, bool number, int numberDefault)
    {
        int iconDefault = ScreenTarget.DefaultIconLevel;
        if (icon) Row("圖示辨識率 %", LevelBox(id, "iconlevel", iconDefault), Hint("預設 " + iconDefault + "，越高越嚴謹", 170));
        if (number) Row("數字辨識率 %", LevelBox(id, "numberlevel", numberDefault), Hint("預設 " + numberDefault + "，誤判就調高", 170));
        if (!icon) return;
        Label live = Hint("", 330);
        Row("目前吻合率", live);
        ScreenTarget target = watcher.Target(id);
        if (target != null)
        {
            target.Watched = true;
            live.Disposed += delegate { target.Watched = false; target.Reading = -1; };
        }
        refresh = () =>
        {
            if (target == null || !target.On) { live.Text = "未啟用"; return; }
            int read = target.Reading;
            live.Text = "圖示 " + Percent(target.IconScore) + (number ? "　數字 " + Percent(target.NumberScore) : "") + "　辨識為 " + (read < 0 ? "無" : read.ToString(CultureInfo.InvariantCulture));
        };
        refresh();
    }
    static string Percent(double v) { return Math.Round(v * 100) + "%"; }
    Control LevelBox(string id, string kind, int def)
    {
        return Number(Math.Round(ScreenTarget.Level(id, kind, def) * 100), 50, 99, 0, v => { cfg.Set(id + "." + kind, v); cfg.Save(); watcher.ApplyLevels(); });
    }

    void Appearance(TimerWindow t, bool twoSounds = false)
    {
        Section("顯示");
        int percent = (int)Math.Round(t.Zoom * 100);
        Row("大小 %", Number(percent, 50, 200, 0, v => { t.Zoom = (float)(v / 100); cfg.Set(t.Id + ".zoom", t.Zoom); cfg.Save(); t.ApplyZoom(); act.Resized(t); }));
        Row("底色", ColorButton(t.Fill, c => { t.SetFill(c); Later(() => { }); }),
            Make("恢復預設", 100, () => { t.ClearFill(); Later(() => { }); }));
        Row("底色不透明度 %", Number(t.BackAlpha, 0, 100, 0, t.SetFillAlpha), Hint("0 為全透明", 120));
        bool counts = !(t is BossWindow); // 強者排熱沒有倒數數字
        if (counts) Row("數字顏色", ColorButton(t.Tint, c => t.Tint = c));
        if (counts) Row("文字大小 %", Number(t.TextPercent, 50, 130, 0, t.SetTextPercent));
        if (counts && !(t is CycleWindow)) Row("黑色遮罩", Switch(t.Masked, on => t.Masked = on), Hint("倒數時圖示變暗", 260)); // 星辰預言本來就沒有遮罩
        Toggle border = Switch(t.Bordered, on => t.Bordered = on);
        if (t.Direction != null) Row("顯示外框", border, Hint("裝備中仍顯示藍框", 260)); // 只有稱號有裝備狀態
        else Row("顯示外框", border);
        Section("音效");
        SoundRows(t.Id, twoSounds ? "冷卻結束音效" : counts ? "結束音效" : "排熱提示音");
        if (twoSounds) SoundRows(t.Id + ".buff", "增益結束音效");
    }

    void CustomPage(CustomWindow t)
    {
        Header("計時器設定");
        Section("基本設定");
        Row("啟用", Switch(t.On, on => { act.Toggle(t, on); Later(() => { }); }));
        var name = new TextBox { Text = t.Title, MaxLength = 20, Width = Ui.S(220), BorderStyle = BorderStyle.None };
        name.Leave += delegate { string title = name.Text.Trim(); if (title != "" && title != t.Title) t.Rename(title); };
        Row("名稱", Framed(name));
        Row("秒數", Number(t.Clock.Duration, 1, 3600, 1, t.SetSeconds));
        Section("按鍵");
        Keys("快捷鍵", t.Slots);
        Row("重設鍵", Key(t.ResetSlot));
        Note("重設鍵按一次讓倒數秒數從頭開始，快速連按兩次重設此項目的全部觸發。");
        AwakenRow(t);
        Section("計時方式");
        Row("倒數中可重新計時", Switch(t.Repeat, on => t.Repeat = on), Hint("關閉後，倒數結束前再按不會重來", 260));
        Row("自動循環", Switch(t.Loop, on => t.Loop = on), Hint("歸零後自動重新開始，連按兩次重設鍵停止", 260));
        if (t.Kind == "screen")
        {
            Section("畫面辨識");
            AreaChoice(t);
            bool set = Program.HasUserMatch(t.Id);
            var items = new List<Control> { Make(set ? "已設定，重新框選" : "框選增益圖示", 170, () =>
            {
                CaptureImage(t.Id, "沿增益圖示外框拖曳框選，出現時就會開始倒數（Esc：取消）");
                act.RecognitionChanged(t);
            }) };
            if (set) items.Add(Make("清除", 80, () => { File.Delete(Program.UserMatch(t.Id)); act.RecognitionChanged(t); Later(() => { }); }));
            if (set) MatchImage(t.Id, "目前辨識圖");
            Row("增益圖示", items.ToArray());
            if (set) Levels(t.Id, true, false, 0);
            Note("支援黃色和藍色外框的增益圖示，在所選的辨識區域裡出現時就開始倒數。");
        }
        Section(t.Kind == "note" ? "便箋" : "圖片");
        if (t.Kind != "note")
            Row("圖片", Make("從畫面裁切", 110, () => SetArt(t, CutIcon(t))), Make("選擇圖片檔", 110, () => SetArt(t, OpenImage())),
                Make("移除圖片", 90, () => { File.Delete(Program.UserIcon(t.Id)); t.ReloadArt(); Later(() => { }); }));
        Row(t.Kind == "note" ? "便箋顏色" : "無圖片時底色", ColorButton(t.Back, c => { t.Back = c; Later(() => { }); }));
        Appearance(t);
        Section("刪除");
        FlatButton remove = Make("刪除這個計時器", 150, () =>
        {
            if (MessageBox.Show(this, "要刪除「" + t.Title + "」嗎？", Text, MessageBoxButtons.YesNo) == DialogResult.Yes) Later(() => act.Remove(t));
        });
        remove.ForeColor = Ui.Red;
        Row("", remove);
    }

    void AreaChoice(CustomWindow t)
    {
        var names = new[] { "BUFF欄", "Boss血條", "寵物欄", "月像區域" };
        var ids = new[] { "", ScreenWatcher.EffectAreaId, "pet", "moon" };
        var buttons = new List<Control>();
        for (int i = 0; i < ids.Length; i++)
        {
            string area = ids[i];
            FlatButton button = Make(names[i], 88, () => { t.ScanArea = area; act.RecognitionChanged(t); Later(() => { }); });
            button.Selected = t.ScanArea == area;
            buttons.Add(button);
        }
        Row("辨識區域", buttons.ToArray());
        if (t.ScanArea != "" && cfg.Num(t.ScanArea + ".w", 0) <= 0) Note("這個區域尚未框選，請到「辨識區域」框選，否則不會辨識。", true);
    }

    void AreaPage()
    {
        Header("辨識區域");
        Section("即時顯示");
        Row("顯示框選畫面", Switch(cfg.Num("preview.on", 0) != 0, on => { cfg.Set("preview.on", on ? 1 : 0); cfg.Save(); Later(() => { }); }), Hint("關閉可降低 CPU 與記憶體用量", 300));
        Section("BUFF欄");
        Note("框選BUFF圖示出現的範圍，可抓寬一些。移動遊戲視窗後需重新框選。");
        Row("BUFF欄", Make(watcher.AreaSet ? "已框選，重新框選" : "框選區域", 170, () => PickArea("請拖曳框選增益圖示出現的整個區域（Esc：搜尋整個畫面）", watcher.SetArea, 60)));
        AreaPreview("area", watcher.AreaSet, "尚未框選，目前搜尋整個主螢幕。");
        Section("寵物欄");
        PetArea();
        Example("寵物欄", "1.png");
        AreaPreview("pet", watcher.PetAreaSet, "尚未框選，目前搜尋整個主螢幕。");
        Section("Boss血條");
        Row("Boss血條區域", Make(watcher.EffectAreaSet ? "已框選，重新框選" : "框選區域", 170, () => PickArea("請框選 Boss血條（含 Boss HP 與 Debuff 圖示）的區域（Esc：清除）", watcher.SetEffectArea, 20)));
        Example("Boss血條", "2.png");
        AreaPreview(ScreenWatcher.EffectAreaId, watcher.EffectAreaSet, "尚未框選，框選後才會辨識 Boss HP 以及 Debuff。");
        Section("月像");
        Row("月像區域", Make(watcher.MoonAreaSet ? "已框選，重新框選" : "框選區域", 170, () => PickArea("請框選月像圖示出現的區域（Esc：清除）", watcher.SetMoon, 20)));
        Example("月像", "3.png");
        AreaPreview("moon", watcher.MoonAreaSet, "尚未框選，框選後才會辨識月像。");
    }

    // 框選範例：點文字才載入並顯示圖片
    void Example(string name, string file)
    {
        string path = Path.Combine("images", "Demonstration", file);
        var link = new LinkLabel { Text = "查看範例圖片", UseMnemonic = false, Font = Ui.Normal, AutoSize = false, Size = new Size(Ui.S(200), Ui.S(28)), TextAlign = ContentAlignment.MiddleLeft,
            LinkColor = Color.FromArgb(40, 130, 230), ActiveLinkColor = Color.FromArgb(230, 90, 60), BackColor = Color.Transparent };
        link.LinkClicked += delegate
        {
            editing = true;
            using (Bitmap image = Artwork.LoadWhole(Program.PathOf(path)))
            {
                if (image == null) MessageBox.Show(this, "找不到範例圖片 app\\" + path, Text);
                else using (var window = new ExampleWindow("框選範例：" + name, image)) window.ShowDialog(this);
            }
            editing = false;
        };
        Row("框選範例", link);
    }

    // 顯示框選範圍的大小，並即時映射該區域目前的畫面
    void AreaPreview(string id, bool set, string unset)
    {
        if (!set) { Note(unset); return; }
        Rectangle area = watcher.Area(id);
        Label size = Ui.Text(area.Width + " × " + area.Height, Ui.Bold, Ui.Bright, 0, 0, Ui.S(200), Ui.S(28));
        Row("範圍", size);
        if (!SystemInformation.VirtualScreen.Contains(area)) Note("框選範圍超出目前的螢幕，請重新框選。", true);
        if (cfg.Num("preview.on", 0) == 0) return; // 關閉時不建立預覽，也不擷取畫面
        int w = box.Width - Ui.S(36);
        int h = Math.Max(Ui.S(48), Math.Min(Ui.S(200), (int)((long)w * area.Height / area.Width)));
        var view = new PictureBox { SizeMode = PictureBoxSizeMode.Zoom, BackColor = Ui.Box, Bounds = new Rectangle(Ui.S(18), y, w, h) };
        Ui.Clip(view, 10);
        view.Disposed += delegate { if (view.Image != null) view.Image.Dispose(); };
        box.Controls.Add(view);
        y += h + Ui.S(6);
        Note("即時畫面，本程式視窗遮住處為黑色。");
        Action update = () =>
        {
            if (watcher.Halted || WindowState == FormWindowState.Minimized) return;
            Bitmap shot = ScreenWatcher.Masked(area, timers.Cast<Form>().Concat(new Form[] { this }));
            if (shot == null) return;
            Image old = view.Image;
            view.Image = shot;
            if (old != null) old.Dispose();
        };
        update();
        refresh += update;
    }

    void ResetPage()
    {
        Header("重設 / 全域鍵");
        Section("全域快捷鍵");
        Row("重設全部", Key(global["reset"]), Hint("按一下從頭倒數，連按兩下回到未觸發", 300));
        Row("暫停 / 繼續", Key(global["pause"]), Hint("所有倒數停住，再按一次繼續"));
        Row("隱藏圖示", Key(global["hide"]), Hint("計時照常進行"));
        Row("鎖定快捷鍵", Key(global["lock"]), Hint("打字聊天時避免誤觸"));
        Row("稱號鍵", Key(titleSwitch.Slot));
        Note("設定按鍵時按 Esc 可以清除。");
        Section("覺醒");
        Row("覺醒鍵", Key(global["awaken"]));
        Row("洋蔥鍵", Key(global["onion"]), Hint("藥水覺醒"));
        Row("蘋果鍵", Key(global["apple"]), Hint("藥水覺醒"));
        Row("覺醒延遲(秒)", Number(cfg.Num("awaken.delay", App.DefaultAwakenDelay), 0, 10, 1, v => { cfg.Set("awaken.delay", v); cfg.Save(); }), Hint("只套用覺醒鍵；藥水覺醒立即開始", 300));
        Note("按下任一鍵，已開啟「覺醒觸發」的項目會在延遲後開始倒數。沒有觸發鍵的項目與月像預設開啟；超越欄只靠畫面辨識，啟用「ADD專用」時才由覺醒鍵控制；其他支援的項目可在各自的「按鍵」區開啟。");
    }

    // 超越欄設定裡的「排除」區塊
    void ExceptSection(bool usable)
    {
        Section("排除");
        Toggle master = Switch(cfg.Num("except.on", 0) != 0, on => { cfg.Set("except.on", on ? 1 : 0); cfg.Save(); });
        master.Enabled = usable;
        Row("啟用排除", master, Hint(usable ? "" : "需先啟用「超越欄」", 260));
        Note("按下排除鍵後，超越欄暫停偵測 0.8 秒，這段期間出現的超越圖示不會重置倒數。按鍵原本的功能照常。");
        Keys("排除鍵", watcher.PauseKeys);
        Note("左鍵設定，右鍵清除，Esc 取消。");
    }

    // 版面與「一般」分頁相同：左側選副本、中間招式清單、右側設定
    void NebronPage()
    {
        string dungeon = nebron.Engine.Dungeon;
        Controls.Add(Ui.Text("Beta功能", Ui.Title, Ui.Amber, Ui.S(20), Ui.S(54), Ui.S(140), Ui.S(30)));
        Controls.Add(Ui.Text("總開關", Ui.Normal, Ui.Bright, Ui.S(178), Ui.S(54), Ui.S(60), Ui.S(30)));
        Toggle master = Switch(PatternWindow.Master, on => { nebron.SetMaster(on); Later(() => { }); });
        master.Location = new Point(Ui.S(242), Ui.S(58));
        Controls.Add(master);
        inset = Ui.S(34);
        Panel nav = Column(Ui.S(16), Ui.S(150));
        for (int i = 0; i < NebronControl.Names.Length; i++)
        {
            string d = NebronEngine.Dungeons[i];
            var b = new FlatButton { Text = NebronControl.Names[i], Nav = true, Selected = dungeon == d, Bounds = new Rectangle(Ui.S(6), Ui.S(6) + i * Ui.S(44), Ui.S(138), Ui.S(38)) };
            b.Click += delegate { Go(() => nebron.SetDungeon(d)); };
            nav.Controls.Add(b);
        }
        Panel list = Column(Ui.S(178), Ui.S(232));
        List<PatternWindow> mine = nebron.Windows.FindAll(w => w.Dungeon == dungeon);
        string key = "nebron" + dungeon;
        PatternWindow selected = mine.Find(w => picked.ContainsKey(key) && w.Id == picked[key]) ?? mine[0];
        Tiles(list, Ui.S(6), mine.Cast<TimerWindow>(), selected.Id, key);
        Editor(Ui.S(420), ClientSize.Width - Ui.S(436));
        TimerPage(selected);
    }

    void PatternKeys(PatternWindow t)
    {
        Section("按鍵");
        Keys("校正鍵", t.Slots);
        Section("副本控制（三個招式共用）");
        foreach (KeySlot slot in nebron.Shared) Row(slot.Label, Key(slot));
        string extra = nebron.ExtraAction;
        FlatButton extraButton = Make(nebron.Shared[2].Label, 120, () => nebron.Run(extra));
        Row("手動操作", Make("開始 / 暫停", 110, () => nebron.Run("start")), Make("重置", 70, () => nebron.Run("reset")), extraButton);
        Note("校正鍵只在計時進行中有效。切換左側副本會重置計時，懸浮圖示只顯示該副本。全域「重設全部」不影響這裡。");
        NebronEngine engine = nebron.Engine;
        refresh = () => extraButton.Enabled = !(engine.Dungeon == "3" && engine.Reverse) && !(engine.Dungeon == "4" && engine.FirstLaserUsed);
        refresh();
    }

    static string CycleNote(string dungeon)
    {
        return dungeon == "3" ? "開始後：集氣 35 秒、安全區 85 秒。\n之後集氣每 50 秒、安全區每 110 秒。劍落在二階才計時。"
            : dungeon == "4" ? "開始後：標記 35 秒、雷射 40 秒、跑酷 200 秒。\n之後標記 55 秒、雷射 80 秒、跑酷 225 秒。"
            : "開始後：未爆彈 35 秒、推球 40 秒、敲地板 120 秒。\n之後分別為 60、80、240 秒。";
    }

    IntPtr chosenWindow; // 下拉選單選中的視窗

    void WindowPage()
    {
        Header("遊戲視窗");
        Section("儲存座標");
        List<OpenWindow> open = GameWindows.List();
        var choose = new ComboBox { DropDownStyle = ComboBoxStyle.DropDownList, FlatStyle = FlatStyle.Flat, Width = Ui.S(380), DropDownHeight = Ui.S(320) };
        foreach (OpenWindow w in open) choose.Items.Add(w);
        int at = open.FindIndex(w => w.Handle == chosenWindow);
        if (open.Count > 0) choose.SelectedIndex = Math.Max(0, at);
        chosenWindow = open.Count > 0 ? open[Math.Max(0, at)].Handle : IntPtr.Zero;
        choose.SelectedIndexChanged += delegate { chosenWindow = open[choose.SelectedIndex].Handle; };
        Row("開啟中的軟體", Framed(choose), Make("重新整理", 100, () => Later(() => { })));
        Row("", Make("儲存目前座標", 140, () =>
        {
            var w = choose.SelectedItem as OpenWindow;
            if (w == null) return;
            Point place;
            string error = GameWindows.Locate(w.Handle, out place);
            if (error != null) { MessageBox.Show(this, error, Text); return; }
            SavedWindow.Add(cfg, w, place);
            Later(() => { });
        }));
        Note("先把遊戲視窗擺到想要的位置，選擇它再按「儲存目前座標」。之後按「移動」就會把它移回同一個位置，不必重新框選辨識區域。");
        foreach (SavedWindow saved in SavedWindow.All(cfg))
        {
            SavedWindow item = saved;
            Section(OpenWindow.Short(item.Title == "" ? item.Process : item.Title));
            Row("座標 X / Y", Number(item.X, -30000, 30000, 0, v => item.SetX((int)v)), Number(item.Y, -30000, 30000, 0, v => item.SetY((int)v)), Hint("視窗左上角，可直接修改", 240));
            Row("", Make("移動", 100, () =>
            {
                ActiveControl = null; // 剛輸入、還沒離開欄位的座標先生效
                string error = GameWindows.Move(item);
                if (error != null) MessageBox.Show(this, error, Text);
            }), Make("刪除", 80, () => { item.Remove(); Later(() => { }); }));
            Note("程式：" + item.Process + "。只移動位置，不改變視窗大小。");
        }
    }

    void About()
    {
        Header("關於");
        Section("艾爾之光計時器");
        Note("不連網，資料存在程式資料夾。按視窗的 X 只會隱藏（照常計時），右鍵點圖示可重開；要完全關閉請按右上角「關閉程式」。\n若有偵測圖片異常，請嘗試重設偵測範圍及自行框選BUFF圖示");
        Note("本軟體首次發布於");
        Link("https://github.com/add1010751/ElswordTimer/releases");
        Note("本軟體改作自以下原始著作");
        Link("https://gall.dcinside.com/mgallery/board/view/?id=els&no=2631586&exception_mode=recommend&page=1");
        Note("原始碼公開。若透過他人分享取得本軟體，請留意內容是否遭到惡意竄改。\n因他人惡意修改、散佈所造成的任何損害，作者概不負責。");
    }

    // 改完立即套用到所有懸浮框
    void SetLook(string key, string value) { cfg.Set(key, value); cfg.Save(); act.LookChanged(); }

    // 切換成自訂形狀，並開啟視窗逐一設定
    void ChooseShapes()
    {
        string before = cfg["overlay.shape", "square"];
        // 第一次使用：從目前的形狀開始改
        if (before != "custom" && !timers.Any(t => cfg.Has(t.Id + ".shape")))
            foreach (TimerWindow t in timers) cfg.Set(t.Id + ".shape", before == "wide" ? 2 : 1);
        SetLook("overlay.shape", "custom");
        editing = true;
        using (var window = new ShapeWindow(timers.Where(t => !(t is MemoWindow)).ToList(), () => act.Resized(null))) window.ShowDialog(this);
        editing = false;
        Later(() => { });
    }

    void AppearanceSection()
    {
        Section("懸浮框外觀設定");
        string shape = cfg["overlay.shape", "square"];
        FlatButton square = Make("方形 1:1", 110, () => { SetLook("overlay.shape", "square"); Later(() => { }); }),
            oblong = Make("長方形 2:1", 110, () => { SetLook("overlay.shape", "wide"); Later(() => { }); }),
            own = Make("自訂…", 90, ChooseShapes);
        square.Selected = shape == "square"; oblong.Selected = shape == "wide"; own.Selected = shape == "custom";
        Row("形狀", square, oblong, own, Hint(shape == "custom" ? "再按一次「自訂」可修改" : "", 220));
        Row("圓角大小", Number(cfg.Num("overlay.radius", 0), 0, TimerWindow.MaxRadius, 0, v => SetLook("overlay.radius", v.ToString(CultureInfo.InvariantCulture))),
            Hint("0 為直角，" + TimerWindow.MaxRadius + " 最圓", 220));
        Row("外框漸層", Switch(cfg.Num("overlay.gradient", 0) != 0, on => SetLook("overlay.gradient", on ? "1" : "0")));
        Row("漸層顏色", BorderColor("overlay.border1", "#D6B828"), BorderColor("overlay.border2", "#3CDCFF"));
        Row("漸層角度", Number(cfg.Num("overlay.angle", 45), 0, 359, 0, v => SetLook("overlay.angle", v.ToString(CultureInfo.InvariantCulture))), Hint("0–359 度", 120));
        Note("長方形時圖片置中完整顯示、倒數疊在中央；圖示與便箋維持方形。裝備中的稱號仍顯示藍框。");
    }

    Control BorderColor(string key, string fallback)
    {
        return ColorButton(ColorTranslator.FromHtml(cfg[key, fallback]), c => SetLook(key, ColorTranslator.ToHtml(c)));
    }

    void Options()
    {
        Header("設定");
        Section("介面配色");
        FlatButton light = Make("淺色", 100, () => SetTheme(false)), dark = Make("深色", 100, () => SetTheme(true));
        light.Selected = !Ui.Dark; dark.Selected = Ui.Dark;
        Row("配色", light, dark);
        AppearanceSection();
        Section("懸浮圖示");
        Row("鎖定圖示位置", Switch(TimerWindow.Locked, on => { TimerWindow.Locked = on; cfg.Set("overlay.locked", on ? 1 : 0); cfg.Save(); }), Hint("避免不小心拖動", 260));
        if (CaptureGuard.Supported)
        {
            Row("辨識時看穿圖示", Switch(TimerWindow.SeeThrough, on =>
            {
                TimerWindow.SeeThrough = on; cfg.Set("overlay.seethrough", on ? 1 : 0); cfg.Save();
                foreach (TimerWindow t in timers) t.ApplyUnseen();
            }), Hint("錄影、直播、截圖也拍不到圖示", 290));
        }
        else Note("這個 Windows 版本不支援看穿懸浮圖示（需要 Windows 10 2004 以上），請不要把圖示蓋在辨識區域上。");
        Row("圖示不透明度 %", Number(cfg.Num("overlay.opacity", 100), 20, 100, 0, act.SetOpacity));
        Row("全部預設底色", ColorButton(ColorTranslator.FromHtml(cfg["overlay.back", "#2F5D8C"]), c => { cfg.Set("overlay.back", ColorTranslator.ToHtml(c)); cfg.Save(); act.LookChanged(); Later(() => { }); }),
            Make("恢復預設", 100, () => { cfg.Set("overlay.back", ""); cfg.Save(); act.LookChanged(); Later(() => { }); }));
        Note("底色與透明度可在各計時器的「顯示」區單獨設定；沒設定底色的套用這裡。");
        Row("單列水平對齊", Switch(cfg.Num("align.on", 0) != 0, act.SetAlign), Hint("顯示中的圖示排成一列", 260));
        Row("全部大小 %", Make("50", 60, () => ZoomAll(50)), Make("64", 60, () => ZoomAll(64)), Make("80", 60, () => ZoomAll(80)), Make("100", 60, () => ZoomAll(100)), Make("130", 60, () => ZoomAll(130)));
        SystemSection();
    }

    void SystemSection()
    {
        Section("系統");
        Row("系統匣模式", Switch(cfg.Num("tray.on", 1) != 0, act.SetTray), Hint("按 X 縮到右下角", 260));
        Toggle startup = Switch(false, null);
        startup.Enabled = false; // 查到目前狀態前不可操作
        Label state = Hint("查詢中…", 280);
        Row("開機啟動", startup, state);
        RunStartup(() => Startup.Enabled(), on => { startup.Checked = on; startup.Enabled = true; state.Text = "登入 Windows 時啟動懸浮圖示"; });
        startup.Click += delegate
        {
            bool want = startup.Checked;
            startup.Enabled = false; state.Text = "設定中…";
            RunStartup(() => Startup.Set(want), ok =>
            {
                startup.Enabled = true;
                if (!ok) startup.Checked = !want;
                state.Text = ok ? "登入 Windows 時啟動懸浮圖示" : "設定失敗，詳見記錄檔";
            });
        };
    }

    // schtasks 放背景執行緒，完成後回到介面執行緒更新
    void RunStartup(Func<bool> work, Action<bool> done)
    {
        ThreadPool.QueueUserWorkItem(delegate
        {
            bool result = work();
            if (IsHandleCreated && !IsDisposed) BeginInvoke((MethodInvoker)delegate { done(result); });
        });
    }

    void SetTheme(bool dark)
    {
        Later(() => { Ui.Use(dark); cfg.Set("ui.theme", dark ? "dark" : "light"); cfg.Save(); });
    }

    void ZoomAll(int percent)
    {
        foreach (TimerWindow t in timers.Where(x => !(x is MemoWindow))) { t.Zoom = percent / 100f; cfg.Set(t.Id + ".zoom", t.Zoom); t.ApplyZoom(); }
        cfg.Save();
        act.Resized(null);
    }

    void Save()
    {
        Header("儲存 / 備份");
        Section("備份");
        Note("設定會自動儲存。備份包含設定檔、圖示和 captures 資料夾裡的擷取圖片，存在 backup 資料夾。");
        Row("備份", Make("儲存", 120, SaveBackup));
        Row("ZIP", Make("匯出 ZIP", 120, ExportZip), Make("匯入 ZIP", 120, ImportZip));
        Note("匯出目前的設定與圖片。匯入會新增一筆備份，可選擇立即還原。自訂音效檔只記錄路徑，不會打包。");
        List<string> saved = Backup.List();
        Section("還原（" + saved.Count + "）");
        if (saved.Count == 0) Note("目前沒有備份。");
        foreach (string path in saved.Take(8))
        {
            string from = path;
            BackupRow(Path.GetFileName(path), Make("還原", 90, () =>
            {
                if (MessageBox.Show(this, "要還原這份備份嗎？目前的設定會被取代，程式會重新啟動。", Text, MessageBoxButtons.YesNo) != DialogResult.Yes) return;
                Backup.Restore(from);
                act.Restart();
            }), Make("移除", 90, () => RemoveBackup(from)));
        }
    }

    void RemoveBackup(string path)
    {
        editing = true;
        bool yes = MessageBox.Show(this, "要移除備份「" + Path.GetFileName(path) + "」嗎？移除後無法復原。", Text,
            MessageBoxButtons.YesNo, MessageBoxIcon.Warning, MessageBoxDefaultButton.Button2) == DialogResult.Yes;
        editing = false;
        if (!yes) return;
        try { Backup.Remove(path); }
        catch (IOException e) { RemoveFailed(e); }
        catch (UnauthorizedAccessException e) { RemoveFailed(e); }
        Later(() => { });
    }
    void RemoveFailed(Exception e)
    {
        Log.Write("backup_remove_failed", "error=" + e.Message);
        MessageBox.Show(this, "移除失敗：" + e.Message, Text);
    }

    void BackupRow(string name, Control restore, Control remove)
    {
        box.Dividers.Add(y); y += Ui.S(7);
        remove.Location = new Point(box.Width - Ui.S(18) - remove.Width, y);
        restore.Location = new Point(remove.Left - Ui.S(8) - restore.Width, y);
        box.Controls.Add(Ui.Text(name, Ui.Normal, Ui.Bright, Ui.S(18), y, restore.Left - Ui.S(26), Ui.S(32)));
        box.Controls.Add(restore);
        box.Controls.Add(remove);
        y += Ui.S(38);
    }

    // 詢問備份名稱，名稱不可用時重新輸入；取消回傳 null
    string AskBackupName()
    {
        using (var d = new NameDialog(DateTime.Now.ToString("yyyyMMdd_HHmmss", CultureInfo.InvariantCulture)))
            while (d.ShowDialog(this) == DialogResult.OK)
            {
                string error = Backup.NameError(d.Value);
                if (error == null) return d.Value;
                MessageBox.Show(this, error, Text);
            }
        return null;
    }

    void SaveBackup()
    {
        editing = true;
        string name = AskBackupName();
        editing = false;
        if (name == null) return;
        try { MessageBox.Show(this, "已備份到：\n" + Backup.Create(name), Text); }
        catch (IOException e) { BackupFailed(e); }
        catch (UnauthorizedAccessException e) { BackupFailed(e); }
        Later(() => { });
    }
    void BackupFailed(Exception e)
    {
        Log.Write("backup_failed", "error=" + e.Message);
        MessageBox.Show(this, "備份失敗：" + e.Message, Text);
    }

    void ExportZip()
    {
        editing = true;
        using (var d = new SaveFileDialog { Filter = "ZIP 壓縮檔|*.zip", DefaultExt = "zip",
            FileName = "ElswordTimer_" + DateTime.Now.ToString("yyyyMMdd_HHmmss", CultureInfo.InvariantCulture) })
            if (d.ShowDialog(this) == DialogResult.OK) RunZip("匯出", () =>
            {
                Backup.Export(d.FileName);
                MessageBox.Show(this, "已匯出到：\n" + d.FileName, Text);
            });
        editing = false;
    }

    void ImportZip()
    {
        editing = true;
        using (var d = new OpenFileDialog { Filter = "ZIP 壓縮檔|*.zip" })
            if (d.ShowDialog(this) == DialogResult.OK) RunZip("匯入", () =>
            {
                string added = Backup.Import(d.FileName);
                if (MessageBox.Show(this, "已匯入為備份「" + Path.GetFileName(added) + "」。\n要現在還原嗎？目前的設定會被取代，程式會重新啟動。", Text,
                    MessageBoxButtons.YesNo, MessageBoxIcon.Question, MessageBoxDefaultButton.Button2) != DialogResult.Yes) return;
                Backup.Restore(added);
                act.Restart();
            });
        editing = false;
        Later(() => { });
    }

    void RunZip(string action, Action work)
    {
        try { work(); }
        catch (Exception e)
        {
            if (!(e is IOException || e is UnauthorizedAccessException || e is InvalidDataException || e is ArgumentException || e is NotSupportedException)) throw;
            Log.Write("zip_failed", "action=" + action + " error=" + e.Message);
            MessageBox.Show(this, action + "失敗：" + e.Message, Text);
        }
    }

    // ---- 圖片與框選 ----
    void SetArt(CustomWindow t, Bitmap b)
    {
        if (b == null) return;
        Directory.CreateDirectory(Program.CapturesDir);
        b.Save(Program.UserIcon(t.Id), ImageFormat.Png);
        t.ReloadArt();
        Later(() => { });
    }
    Bitmap CutIcon(CustomWindow t)
    {
        Bitmap icon = null;
        bool wide = t.Ratio > 1;
        double most = Math.Max(2, t.Ratio);
        string guide = "請在要當作圖示的圖片內側拖曳（" + (wide ? "寬最多是高的 " + most.ToString("0.##", CultureInfo.InvariantCulture) + " 倍" : "會裁成正方形") + " / Esc：取消）";
        Pick(guide, !wide, (shot, r) => { if (!r.IsEmpty) icon = Artwork.Fit(shot, r, most); }, 12);
        return icon;
    }
    Bitmap OpenImage()
    {
        editing = true;
        try
        {
            using (var d = new OpenFileDialog { Filter = "圖片檔|*.png;*.jpg;*.jpeg;*.bmp;*.gif", Title = "選擇圖片" })
            {
                if (d.ShowDialog(this) != DialogResult.OK) return null;
                using (var b = new Bitmap(d.FileName)) return Artwork.Fit(b, new Rectangle(0, 0, b.Width, b.Height), TimerWindow.MaxRatio); // 顯示時再依各自的比例裁切
            }
        }
        catch (ArgumentException) { MessageBox.Show(this, "無法開啟圖片檔。", Text); return null; }
        finally { editing = false; }
    }

    void CaptureImage(string id, string guide)
    {
        bool number = id == "pet27";
        string rejected = null;
        editing = true;
        Pick(guide, !number, (shot, r) =>
        {
            if (r.IsEmpty) return;
            if (!number && !ScreenTarget.ValidScale(r.Width / 44.0))
            {
                rejected = "框選大小 " + r.Width + " × " + r.Height + " 不像增益圖示（需 " + ScreenTarget.MinIconSide + "～" + ScreenTarget.MaxIconSide + " 像素），請沿圖示外框重新框選。";
                return;
            }
            double scale = number ? StartNumber.NativeScale : r.Width / 44.0;
            if (!number && !id.StartsWith("moon_")) { cfg.Set(id + ".refscale", scale); cfg.Save(); }
            int w = number ? (int)Math.Round(r.Width / scale) : 44, h = number ? (int)Math.Round(r.Height / scale) : 44;
            using (var b = new Bitmap(w, h, PixelFormat.Format32bppArgb))
            {
                using (Graphics g = Graphics.FromImage(b))
                using (var a = new ImageAttributes())
                {
                    g.InterpolationMode = InterpolationMode.HighQualityBicubic;
                    g.PixelOffsetMode = PixelOffsetMode.HighQuality;
                    a.SetWrapMode(WrapMode.TileFlipXY);
                    g.DrawImage(shot, new Rectangle(0, 0, w, h), r.X, r.Y, r.Width, r.Height, GraphicsUnit.Pixel, a);
                }
                Directory.CreateDirectory(Program.CapturesDir);
                b.Save(Program.UserMatch(id), ImageFormat.Png);
            }
            if (id.StartsWith("moon_")) watcher.ReloadMoons(r.Width);
            else if (ScreenWatcher.EffectIds.Contains(id)) act.EffectChanged(id);
            else watcher.Reload(number || cfg[id + ".area", ""] != "" ? 0 : scale); // 其他區域的擷取不改 BUFF 欄比例
        }, number ? 8 : 16);
        editing = false;
        if (rejected != null) MessageBox.Show(this, rejected, Text); // 等設定視窗回到畫面上才顯示
        Later(() => { });
    }

    void PickArea(string guide, Action<Rectangle> save, int least)
    {
        Pick(guide, false, (shot, r) =>
        {
            if (!r.IsEmpty) r.Offset(SystemInformation.VirtualScreen.Location);
            save(r);
        }, least);
        Later(() => { });
    }

    void Pick(string guide, bool square, Action<Bitmap, Rectangle> done, int least = 60)
    {
        Cancel();
        watcher.Halted = true;
        Point place = Location;
        Rectangle screen = SystemInformation.VirtualScreen;
        Location = new Point(screen.Right + 100, screen.Top);
        foreach (TimerWindow t in timers) t.Hide();
        Application.DoEvents();
        Thread.Sleep(200);
        using (Bitmap shot = ScreenWatcher.Grab(screen))
        using (var p = new Picker(shot, screen, guide, square) { Least = least })
            done(shot, p.ShowDialog() == DialogResult.OK ? p.Picked : Rectangle.Empty);
        foreach (TimerWindow t in timers) t.UpdateVisible();
        Location = place;
        Activate();
        watcher.Halted = false;
    }

    // ---- 按鍵 ----
    readonly ToolTip keyTips = new ToolTip();
    void Unbind(FlatButton b, KeySlot slot)
    {
        Cancel();
        if (slot.Key == 0) return;
        Log.Write("key_cleared", "slot=" + slot.Label + " key=" + slot.KeyName);
        slot.Assign(0);
        b.Text = slot.KeyName; b.Muted = true; b.Invalidate();
    }
    void Cancel()
    {
        if (waiting != null)
        {
            waiting.Text = waitSlot.KeyName; waiting.Muted = waitSlot.Key == 0; waiting.Active = false;
            waiting.Invalidate();
        }
        waiting = null;
    }

    bool Typing { get { return ContainsFocus && (ActiveControl is NumericUpDown || ActiveControl is TextBox); } }

    public bool TakeKey(int key)
    {
        if (editing || Typing) return true;
        if (waiting == null) return false;
        waitSlot.Assign(key == 0x1B ? 0 : key);
        Cancel();
        return true;
    }

    protected override bool ProcessCmdKey(ref Message m, Keys k) { return !Typing || base.ProcessCmdKey(ref m, k); }

    protected override void OnFormClosing(FormClosingEventArgs e)
    {
        if (e.CloseReason == CloseReason.UserClosing)
        {
            e.Cancel = true; Cancel();
            if (cfg.Num("tray.on", 1) != 0 || timers.Any(t => t.On)) Hide(); else WindowState = FormWindowState.Minimized;
        }
        base.OnFormClosing(e);
    }
}

static class Backup
{
    static string Root { get { return Program.PathOf("backup"); } }
    public const string ConfigName = "config.json";
    static IEnumerable<string> Mine(string from) { return new[] { Path.Combine(from, ConfigName) }.Where(File.Exists); }
    static readonly string[] Folders = { "images", Path.Combine("images", "Horary"), "captures" };

    public static string NameError(string name)
    {
        if (name == "" || name.EndsWith(".", StringComparison.Ordinal)) return "名稱不可空白，也不可用句點結尾。";
        if (name.IndexOfAny(Path.GetInvalidFileNameChars()) >= 0) return "名稱不可包含 \\ / : * ? \" < > |";
        if (Regex.IsMatch(name, @"^(CON|PRN|AUX|NUL|COM\d|LPT\d)(\..*)?$", RegexOptions.IgnoreCase)) return "這是 Windows 保留名稱，請換一個。";
        string path = Path.Combine(Root, name);
        return Directory.Exists(path) || File.Exists(path) ? "已有同名的備份，請換一個名稱。" : null;
    }

    public static string Create(string name)
    {
        string to = Path.Combine(Root, name);
        Copy(Program.PathOf(""), to);
        return to;
    }
    public static List<string> List() { return Directory.Exists(Root) ? Directory.GetDirectories(Root).OrderByDescending(Directory.GetCreationTime).ToList() : new List<string>(); }
    public static void Remove(string path) { Directory.Delete(path, true); }

    // ZIP 裡只接受備份會產生的檔案，擋掉 ..\ 之類的路徑
    static readonly Regex ZipEntry = new Regex(@"^(config\.json|(images/(Horary/)?|captures/)[^/:]+\.png)$", RegexOptions.IgnoreCase);
    const int MaxEntries = 500;
    const long MaxBytes = 100L * 1024 * 1024;

    static string TempFolder() { return Path.Combine(Path.GetTempPath(), "ElswordTimer_" + Guid.NewGuid().ToString("N")); }

    public static void Export(string zipPath)
    {
        string temp = TempFolder();
        try
        {
            string files = Path.Combine(temp, "files"), packed = Path.Combine(temp, "out.zip");
            Copy(Program.PathOf(""), files);
            using (ZipArchive zip = ZipFile.Open(packed, ZipArchiveMode.Create))
                foreach (string f in Directory.GetFiles(files, "*", SearchOption.AllDirectories))
                    zip.CreateEntryFromFile(f, f.Substring(files.Length + 1).Replace('\\', '/'));
            File.Copy(packed, zipPath, true);
        }
        finally { if (Directory.Exists(temp)) Directory.Delete(temp, true); }
    }

    // 解壓成一筆新備份，回傳資料夾路徑；不會動到目前的設定
    public static string Import(string zipPath)
    {
        string temp = TempFolder();
        try
        {
            Directory.CreateDirectory(temp);
            using (ZipArchive zip = ZipFile.OpenRead(zipPath)) Extract(zip, temp);
            string config = Path.Combine(temp, ConfigName);
            if (!File.Exists(config)) throw new InvalidDataException("這個 ZIP 不是本軟體的備份（缺少 config.json）。");
            Ini.Parse(File.ReadAllText(config)); // 壞檔在匯入時就擋下
            string name = Path.GetFileNameWithoutExtension(zipPath);
            if (NameError(name) != null) name = "import_" + DateTime.Now.ToString("yyyyMMdd_HHmmss_fff", CultureInfo.InvariantCulture);
            string to = Path.Combine(Root, name);
            Copy(temp, to);
            return to;
        }
        finally { if (Directory.Exists(temp)) Directory.Delete(temp, true); }
    }

    static void Extract(ZipArchive zip, string to)
    {
        if (zip.Entries.Count > MaxEntries) throw new InvalidDataException("ZIP 內的檔案太多。");
        long total = 0;
        var buffer = new byte[65536];
        foreach (ZipArchiveEntry entry in zip.Entries)
        {
            string name = entry.FullName.Replace('\\', '/');
            if (!ZipEntry.IsMatch(name)) continue;
            string target = Path.Combine(to, name.Replace('/', Path.DirectorySeparatorChar));
            Directory.CreateDirectory(Path.GetDirectoryName(target));
            using (Stream input = entry.Open())
            using (FileStream output = File.Create(target))
                for (int read; (read = input.Read(buffer, 0, buffer.Length)) > 0; output.Write(buffer, 0, read))
                    if ((total += read) > MaxBytes) throw new InvalidDataException("ZIP 解壓後太大。");
        }
    }

    public static void Restore(string from)
    {
        if (Directory.Exists(Program.CapturesDir))
            foreach (string old in Directory.GetFiles(Program.CapturesDir, "*.png")) File.Delete(old);
        Copy(from, Program.PathOf(""));
    }
    static void Copy(string from, string to)
    {
        Directory.CreateDirectory(to);
        foreach (string f in Mine(from)) File.Copy(f, Path.Combine(to, Path.GetFileName(f)), true);
        foreach (string folder in Folders) CopyImages(Path.Combine(from, folder), Path.Combine(to, folder));
    }
    static void CopyImages(string from, string to)
    {
        if (!Directory.Exists(from)) return;
        Directory.CreateDirectory(to);
        foreach (string f in Directory.GetFiles(from, "*.png")) File.Copy(f, Path.Combine(to, Path.GetFileName(f)), true);
    }
}

class App : ApplicationContext
{
    readonly List<TimerWindow> timers = new List<TimerWindow>();
    readonly List<ScreenTarget> targets = new List<ScreenTarget>();
    readonly Dictionary<string, KeySlot> global = new Dictionary<string, KeySlot>();
    readonly ScreenWatcher watcher;
    readonly SettingsWindow settings;
    readonly TitleSwitch titleSwitch;
    readonly KeyListener keys;
    readonly NotifyIcon tray;
    string rowShape = ""; // 目前已對齊的圖示組合與寬度；改變時才重新排列
    readonly NebronControl nebron;
    double frozen; // 全域暫停累計的秒數，讓內布隆的時間軸一起停住
    readonly System.Windows.Forms.Timer loop = new System.Windows.Forms.Timer();
    readonly Stopwatch watch = Stopwatch.StartNew();
    readonly Ini cfg;
    readonly FlowWindow flow;
    readonly RepeatWindow chowall;
    readonly ScreenTarget chowallTarget;
    readonly AddWindow addps;
    readonly BossWindow boss;
    bool addShown;
    readonly ScreenTarget flowTarget;
    volatile Form[] shown;
    double last, resetPressed = -10;
    int resetKey;
    bool restoring;

    public App(bool overlayOnly)
    {
        cfg = new Ini(Program.PathOf(Backup.ConfigName));
        Sound.Cfg = cfg;
        ScreenTarget.Cfg = cfg;
        Ui.Use(cfg["ui.theme", "light"] == "dark");
        TimerWindow.Locked = cfg.Num("overlay.locked", 0) != 0;
        TimerWindow.SeeThrough = cfg.Num("overlay.seethrough", 1) != 0;
        Log.Write("capture_guard", "supported=" + CaptureGuard.Supported + " on=" + TimerWindow.SeeThrough);

        string[] skills = Enumerable.Range(1, 10).Select(n => "按鍵 " + n).ToArray();
        if (cfg["chowall.on", ""] == "") cfg.Set("chowall.on", 1);
        chowall = new RepeatWindow(cfg, "chowall", "超越欄", 20, timers.Count, new string[0]);
        timers.Add(chowall);
        Add("artifact", "黃套聖獸", 20, true);
        flow = new FlowWindow(cfg, "flow", "流水", timers.Count);
        timers.Add(flow);
        AddTitle("baekgwi", "百鬼夜行", 25, true, skills);
        AddTitle("steel", "鋼鐵機械的襲擊", 5, true, skills);
        AddTitle("overpower", "制壓", 60, false, new string[0]);
        AddTitle("dusk", "神的餘暉", 30, false, new string[0]);
        AddTitle("dogma", "Dogma", 30, false, skills);
        AddTitle("guardian", "秘密禁戒守護者", 180, false, new string[0]);
        AddTitle("focus", "一心專念", 180, false, new string[0]);
        TimerWindow enc = Add("enc", "寵物鼓舞", 120, true);
        TimerWindow dilation = Add("dilation", "時間膨脹", 29.7, false);
        if (cfg["wind.on", ""] == "") cfg.Set("wind.on", 0);
        timers.Add(new WindWindow(cfg, "wind", "風之水晶球", 15, timers.Count));

        Add("IceQueen", "冰之女王", 60, false);
        if (cfg["BookofFate.on", ""] == "") cfg.Set("BookofFate.on", 0);
        timers.Add(new WindWindow(cfg, "BookofFate", "命運的預言書", 30, timers.Count));

        AddHorary();
        foreach (string[] moon in new[] { new[] { "moon_half", "半月" }, new[] { "moon_new", "朔月" }, new[] { "moon_full", "滿月/赤月" } })
        {
            Add(moon[0], moon[1], 15, false);
        }

        if (cfg["addps.on", ""] == "") cfg.Set("addps.on", 0);
        addps = new AddWindow(cfg, "addps", "ADD專用", timers.Count, chowall); // 啟用即開啟 ADD 模式
        timers.Add(addps);
        if (cfg["boss.on", ""] == "") cfg.Set("boss.on", 0);
        if (cfg["boss.snd", ""] == "") cfg.Set("boss.snd", 1);
        if (cfg["boss.counter.on", ""] == "") { cfg.Set("boss.counter.on", Sound.On("boss.counter") ? 1 : 0); cfg.Set("boss.counter.snd", 1); } // 提示音預設開啟
        boss = new BossWindow(cfg, "boss", "強者排熱", timers.Count);
        timers.Add(boss);

        nebron = new NebronControl(cfg, () => watch.Elapsed.TotalSeconds - frozen, timers);

        chowallTarget = new ScreenTarget("chowall", true, 0.5,
            () => { if (!addps.On || chowall.Active) chowall.ScreenTrigger(); else Log.Write("trigger_ignored", "id=chowall reason=add_stopped"); }, // ADD 模式停止中時，畫面辨識不自行啟動
            anyNumber: true, canRefresh: true);
        targets.Add(chowallTarget);
        targets.Add(new ScreenTarget("dilation", false, 0.82, dilation.Clock.Start, anyNumber: true, buffSeconds: 6));
        // 增益從 36 秒開始：這段期間圖示閃爍不算，數字跳回起始值或結束後再出現才重新倒數
        targets.Add(new ScreenTarget("enc", false, 0.82, enc.Clock.Start, anyNumber: true, buffSeconds: 37, canRefresh: true));
        flowTarget = new ScreenTarget("flow", false, 0.85, flow.BuffSeen, true) { OnWeak = flow.BuffGuessed };
        targets.Add(flowTarget);

        foreach (string[] k in new[] { new[] { "reset", "重設鍵" }, new[] { "pause", "暫停鍵" }, new[] { "hide", "隱藏鍵" }, new[] { "lock", "鎖定鍵" },
            new[] { "awaken", "覺醒鍵" }, new[] { "onion", "洋蔥鍵" }, new[] { "apple", "蘋果鍵" } })
            global[k[0]] = new KeySlot(cfg, k[0] + ".key", k[1]);
        titleSwitch = new TitleSwitch(cfg, timers.FindAll(t => t.Direction != null));

        foreach (string id in cfg["custom.ids", ""].Split(',')) if (id != "") timers.Add(new CustomWindow(cfg, id, timers.Count));
        // 放在最後，不影響其他計時器的預設位置
        AddMemo(MemoWindow.TextId, "文字便條", 360);
        AddMemo(MemoWindow.ImageId, "214R2機制", 450);
        foreach (CustomWindow t in timers.OfType<CustomWindow>()) if (Program.HasUserMatch(t.Id)) targets.Add(Recognize(t));
        foreach (string id in ScreenWatcher.EffectIds) if (Program.HasMatch(id)) targets.Add(RecognizeEffect(id));

        watcher = new ScreenWatcher(cfg, targets);
        foreach (MoonDetector.Phase phase in watcher.Moons.Phases)
        {
            MoonDetector.Phase held = phase;
            timers.Find(t => t.Id == held.Id).Ready = () => watcher.Moons.Showing(held);
        }
        settings = new SettingsWindow(cfg, timers, watcher, titleSwitch, global, new Actions
        {
            Toggle = (t, on) => { t.SetOn(on); ApplySwitches(); },
            Resized = t => { shown = ShownForms(); },
            Add = AddCustom, Remove = RemoveCustom, RecognitionChanged = RecognitionChanged, EffectChanged = EffectChanged,
            PetOn = PetOn, SetPet = on => { cfg.Set("pet.on", on ? 1 : 0); cfg.Save(); ApplySwitches(); },
            SetAlign = on => { cfg.Set("align.on", on ? 1 : 0); cfg.Set("align.x", ""); cfg.Set("align.y", ""); cfg.Save(); },
            SetTray = on => { cfg.Set("tray.on", on ? 1 : 0); cfg.Save(); tray.Visible = on; },
            SetOpacity = v => { cfg.Set("overlay.opacity", v); cfg.Save(); foreach (TimerWindow t in timers) t.ApplyLook(); },
            LookChanged = () => { foreach (TimerWindow t in timers) t.ApplyLook(); shown = ShownForms(); },
            Restart = () => { restoring = true; Program.RestartOnExit = true; Application.Exit(); }
        }, nebron);
        ApplySwitches();
        foreach (TimerWindow t in timers) Open(t);
        var menu = new ContextMenuStrip();
        menu.Items.Add("開啟設定", null, delegate { ShowSettings(); });
        menu.Items.Add("結束", null, delegate { Application.Exit(); });
        tray = new NotifyIcon { Icon = AppIcon.Current ?? SystemIcons.Application, Text = "艾爾之光計時器", ContextMenuStrip = menu, Visible = cfg.Num("tray.on", 1) != 0 };
        tray.DoubleClick += delegate { ShowSettings(); };
        ThreadExit += delegate { tray.Dispose(); };
        if (!overlayOnly) settings.Show();
        ThreadExit += delegate { if (restoring) return; cfg.Set("chowall.scale", watcher.KnownScale); cfg.Save(); };
        keys = new KeyListener(OnKey);
        loop.Interval = 100;
        loop.Tick += delegate { Step(); };
        loop.Start();
        // 第三個參數是兩次辨識之間的休息毫秒數；月像不需要那麼密，留 CPU 給遊戲
        // 寵物（流水）和 BUFF 欄在同一條執行緒
        StartWatch("buff", watcher.CheckBuffs, 100);
        StartWatch("debuff", watcher.CheckOwnAreas, 100);
        StartWatch("moon", watcher.CheckMoon, 200);
        StartWatch("boss", watcher.CheckBoss, 200);
    }

    TimerWindow Add(string id, string title, double seconds, bool on, params string[] labels)
    {
        if (cfg[id + ".on", ""] == "") cfg.Set(id + ".on", on ? 1 : 0);
        var t = new TimerWindow(cfg, id, title, seconds, timers.Count, labels);
        timers.Add(t);
        return t;
    }
    TimerWindow AddTitle(string id, string title, double seconds, bool on, string[] labels)
    {
        TimerWindow t = Add(id, title, seconds, on, labels);
        t.Direction = new KeySlot(cfg, id + ".direction", "方向鍵");
        return t;
    }

    // 便條預設關閉、白字、底色半透明
    void AddMemo(string id, string title, int top)
    {
        foreach (var start in new Dictionary<string, object> { { ".on", 0 }, { ".zoom", MemoWindow.DefaultZoom(id) }, { ".color", "#FFFFFF" }, { ".fillalpha", 70 }, { ".x", 600 }, { ".y", top } })
            if (cfg[id + start.Key, ""] == "") cfg.Set(id + start.Key, start.Value);
        timers.Add(new MemoWindow(cfg, id, title, timers.Count));
    }

    void ShowSettings()
    {
        settings.Show(); settings.WindowState = FormWindowState.Normal; settings.KeepOnScreen(); settings.Activate();
    }

    void Open(TimerWindow t)
    {
        t.MouseUp += (s, e) => { if (e.Button == MouseButtons.Right) ShowSettings(); };
        t.UpdateVisible();
    }

    void AddHorary()
    {
        if (cfg["horary.on", ""] == "") cfg.Set("horary.on", 0);
        timers.Add(new CycleWindow(cfg, "horary", "星辰預言", timers.Count, new[] { "快捷鍵 1", "快捷鍵 2" }));
    }

    Form[] ShownForms() { return timers.Where(t => t.On).Cast<Form>().Concat(new Form[] { settings }).ToArray(); }
    bool PetOn() { return cfg.Num("pet.on", 1) != 0; }

    void ApplySwitches()
    {
        foreach (ScreenTarget target in targets)
        {
            TimerWindow timer = timers.Find(t => t.Id == target.Id);
            var wind = timer as WindWindow;
            target.On = timer.On && (wind == null || wind.Scan); // 風之水晶球關閉辨識時不必偵測
        }
        foreach (MoonDetector.Phase phase in watcher.Moons.Phases) phase.On = timers.Find(t => t.Id == phase.Id).On;
        watcher.PetWanted = flow.On && PetOn();
        watcher.BossWanted = boss.On;
        shown = ShownForms();
    }

    static ScreenTarget Recognize(CustomWindow t) { return new ScreenTarget(t.Id, true, 0.7, () => { if (t.Repeat || !t.Clock.Running) t.Clock.Start(); }, buffSeconds: 1, iconOnly: true, areaId: t.ScanArea == "" ? null : t.ScanArea) { On = t.On }; }
    void RecognitionChanged(CustomWindow t) { watcher.SetTarget(t.Id, Program.HasUserMatch(t.Id) ? Recognize(t) : null); }

    ScreenTarget RecognizeEffect(string id)
    {
        TimerWindow t = timers.Find(x => x.Id == id);
        var wind = t as WindWindow;
        ScreenTarget made = null;
        Action start = () => { if (wind != null) wind.ScreenSeen(made.AtStart); else if (!t.Clock.Running) t.Clock.Start(); };
        return made = new ScreenTarget(id, true, 0.7, start, buffSeconds: 1, iconOnly: true, areaId: ScreenWatcher.EffectAreaId) { On = t.On && (wind == null || wind.Scan) };
    }
    void EffectChanged(string id) { watcher.SetTarget(id, Program.HasMatch(id) ? RecognizeEffect(id) : null); }

    CustomWindow AddCustom(string kind)
    {
        int n = 1;
        while (timers.Exists(t => t.Id == "custom" + n)) n++;
        string id = "custom" + n;
        cfg.Set(id + ".kind", kind);
        var made = new CustomWindow(cfg, id, timers.Count);
        timers.Add(made);
        CustomChanged();
        Open(made);
        return made;
    }

    void RemoveCustom(CustomWindow t)
    {
        watcher.SetTarget(t.Id, null);
        timers.Remove(t);
        t.Close();
        cfg.RemoveAll(t.Id + ".");
        File.Delete(Program.UserIcon(t.Id));
        File.Delete(Program.UserMatch(t.Id));
        CustomChanged();
    }

    void CustomChanged()
    {
        cfg.Set("custom.ids", string.Join(",", timers.OfType<CustomWindow>().Select(t => t.Id).ToArray()));
        cfg.Save();
        shown = ShownForms();
    }

    static readonly string[] AwakenKeys = { "awaken", "onion", "apple" };
    public const double DefaultAwakenDelay = 0.5, DefaultAddOffset = 0.5, DefaultAddCooldown = 5;

    bool Pressed(string name, int key) { return key != 0 && global[name].Key == key; }

    void OnKey(int key)
    {
        if (settings.TakeKey(key)) return;
        if (Pressed("lock", key)) { TimerWindow.KeysLocked = !TimerWindow.KeysLocked; return; }
        if (TimerWindow.KeysLocked) return;
        if (Pressed("pause", key)) { TimerWindow.Paused = !TimerWindow.Paused; return; }
        if (Pressed("hide", key)) { TimerWindow.Hidden = !TimerWindow.Hidden; foreach (TimerWindow t in timers) t.UpdateVisible(); return; }
        nebron.KeyPressed(key);
        double now = watch.Elapsed.TotalSeconds;
        watcher.ExceptKey(key, now); // 不攔截：同一顆鍵的其他功能照常
        if (titleSwitch.KeyPressed(key, now)) return;
        if (Pressed("reset", key)) { if (DoublePress(key, now)) ResetAll(); else RestartAll(); return; }
        // 重設鍵：按一次只重設倒數秒數，快速連按第二次重設該項目的全部觸發
        bool buffKey = flow.BuffResetSlot.Key == key;
        List<TimerWindow> cleared = timers.FindAll(t => t.ResetSlot.Key == key);
        if (buffKey || cleared.Count > 0) // 60 秒重設鍵可與其他重設鍵共用同一顆
        {
            bool twice = DoublePress(key, now);
            if (buffKey) if (twice) flow.ResetBuff(); else flow.RestartBuff();
            foreach (TimerWindow t in cleared) if (twice) t.ResetByKey(); else t.ResetCountdown();
            return;
        }
        bool awaken = key != 0 && AwakenKeys.Any(name => global[name].Key == key);
        // 延遲是補償覺醒動作的時間，藥水覺醒沒有這段動作，立即開始
        double delay = Pressed("awaken", key) ? Math.Max(0, cfg.Num("awaken.delay", DefaultAwakenDelay)) : 0;
        // ADD 模式：覺醒鍵或藥水鍵，按一下開始超越欄，再按一下停止
        bool handled = addps.On && awaken;
        if (handled && !addps.Toggle(now, delay, Math.Max(0, cfg.Num("addps.offset", DefaultAddOffset)), Math.Max(0, cfg.Num("addps.cooldown", DefaultAddCooldown))))
            awaken = false; // 解除覺醒或冷卻中：其他覺醒觸發項目不跟著啟動
        foreach (TimerWindow t in timers)
        {
            if (!t.On || (handled && (t == chowall || t == addps))) continue;
            // 覺醒已接手的項目不再當一般觸發鍵處理，避免略過延遲
            if (awaken && !(t is FlowWindow) && !(t is PatternWindow) && t.AwakenTrigger && t.Awaken(delay)) continue;
            t.KeyPressed(key);
        }
    }

    // 同一顆重設鍵在 0.5 秒內按第二下
    bool DoublePress(int key, double now)
    {
        bool twice = key == resetKey && now - resetPressed < 0.5;
        resetKey = key; resetPressed = now;
        return twice;
    }
    void ResetAll() { foreach (TimerWindow t in timers) t.Reset(); }
    // 倒數中的項目回到完整秒數重新開始；未觸發的維持不動
    void RestartAll()
    {
        flow.RestartBuff();
        foreach (TimerWindow t in timers) t.ResetCountdown();
    }

    // 每種辨識一條執行緒，某一種耗時不會拖慢其他種
    void StartWatch(string name, Action<double, IEnumerable<Form>> check, int interval)
    {
        new Thread(() =>
        {
            while (true)
            {
                int pause = interval;
                try { if (!watcher.Halted) check(watch.Elapsed.TotalSeconds, shown); }
                catch (Exception e) // 執行緒最外層：辨識出錯只記錄，不讓整個程式結束
                {
                    Log.Write("watch_failed", "kind=" + name + " error=" + e.ToString().Replace(Environment.NewLine, " | "));
                    pause = 2000;
                }
                Thread.Sleep(pause);
            }
        }) { IsBackground = true, Name = name }.Start();
    }

    void Step()
    {
        int side = watcher.LearnedSide;
        if (side > 0 && side != (int)cfg.Num(ScreenWatcher.EffectAreaId + ".side", 0)) { cfg.Set(ScreenWatcher.EffectAreaId + ".side", side); cfg.Save(); }
        if (Program.ShowRequest.WaitOne(0)) { Program.ShowReply.Set(); ShowSettings(); }
        double now = watch.Elapsed.TotalSeconds;
        nebron.Engine.Tick();
        if (!TimerWindow.Paused) foreach (TimerWindow t in timers) { t.Advance(now - last); t.TickAwaken(now - last); }
        else frozen += now - last;
        last = now;
        foreach (ScreenTarget t in targets.ToArray()) 
        {
            if (t.Weak) { t.Weak = false; if (t.On && !t.Seen) t.OnWeak(); }
            if (t.Seen) { t.Seen = false; if (t.On) t.OnSeen(); }
        }
        flow.ScreenStack(flowTarget.Stack);
        foreach (int value in watcher.TakeBossReads()) boss.Feed(value);
        foreach (int pet in watcher.TakePets())
        {
            if (flow.On && PetOn()) flow.Use("pet side=" + pet);
        }
        AlignRow();
        foreach (TimerWindow t in timers) if (!(t is MemoWindow)) t.Invalidate(); // 便條內容不變，不必一直重畫
        if (addps.Engaged != addShown) { addShown = addps.Engaged; settings.Invalidate(true); }
    }

    // 單列水平對齊：顯示中的圖示排成一列並一起拖曳；超出螢幕右緣才換行
    void AlignRow()
    {
        if (cfg.Num("align.on", 0) == 0)
        {
            if (rowShape == "") return;
            rowShape = "";
            foreach (TimerWindow t in timers) t.Group = new[] { t };
            return;
        }
        List<TimerWindow> row = timers.FindAll(t => t.Visible && !(t is MemoWindow));
        if (row.Count == 0) return;
        string shape = string.Join(",", row.Select(t => t.Id + ":" + t.Width).ToArray());
        if (shape == rowShape && cfg["align.x", ""] != "")
        {
            // 拖曳後記住新的起點
            cfg.Set("align.x", row[0].Left); cfg.Set("align.y", row[0].Top);
            return;
        }
        rowShape = shape;
        var start = new Point((int)cfg.Num("align.x", row[0].Left), (int)cfg.Num("align.y", row[0].Top));
        Rectangle area = Screen.FromPoint(start).WorkingArea;
        Point next = start;
        foreach (TimerWindow t in timers) t.Group = new[] { t };
        foreach (TimerWindow t in row)
        {
            if (next.X != start.X && next.X + t.Width > area.Right) next = new Point(start.X, next.Y + t.Height + 2);
            t.Location = next;
            t.Group = row;
            cfg.Set(t.Id + ".x", next.X); cfg.Set(t.Id + ".y", next.Y);
            next.X += t.Width + 2;
        }
        cfg.Set("align.x", start.X); cfg.Set("align.y", start.Y);
        cfg.Save();
    }
}

static class Program
{
    public static bool RestartOnExit;
    [DllImport("user32.dll")] static extern bool SetProcessDPIAware();
    [DllImport("user32.dll")] static extern bool SetProcessDpiAwarenessContext(IntPtr context);
    [DllImport("shcore.dll")] static extern int SetProcessDpiAwareness(int mode);

    // 每台螢幕的縮放比例可能不同：宣告逐螢幕感知，座標和截圖才會是真正的像素，不會被 Windows 放大
    static string UseRealPixels()
    {
        try { if (SetProcessDpiAwarenessContext(new IntPtr(-4))) return "per_monitor_v2"; } // Windows 10 1703 以上
        catch (EntryPointNotFoundException) { } // 舊版 Windows 沒有這個函式，改用下一種
        try { if (SetProcessDpiAwareness(2) == 0) return "per_monitor"; } // Windows 8.1 以上
        catch (DllNotFoundException) { } // Windows 7 沒有 shcore.dll
        catch (EntryPointNotFoundException) { }
        return SetProcessDPIAware() ? "system" : "unaware";
    }

    // 視窗中心點不在任何螢幕內就視為超出畫面
    public static bool OnScreen(Rectangle window)
    {
        var center = new Point(window.X + window.Width / 2, window.Y + window.Height / 2);
        return Screen.AllScreens.Any(s => s.Bounds.Contains(center));
    }
    public static string PathOf(string f) { return Path.Combine(AppDomain.CurrentDomain.BaseDirectory, f); }
    // 使用者擷取或匯入的圖片都放在這裡
    public static string CapturesDir { get { return PathOf("captures"); } }
    public static string UserMatch(string id) { return Path.Combine(CapturesDir, id + "_match.png"); }
    public static string UserIcon(string id) { return Path.Combine(CapturesDir, id + ".png"); }
    public static bool HasUserMatch(string id) { return File.Exists(UserMatch(id)); }
    public static bool HasMatch(string id) { return HasUserMatch(id) || File.Exists(PathOf(Path.Combine("match", id + ".png"))); }
    public static Bitmap LoadMatch(string id)
    {
        string path = HasUserMatch(id) ? UserMatch(id) : PathOf(Path.Combine("match", id + ".png"));
        using (var b = new Bitmap(path)) return new Bitmap(b);
    }

    public static EventWaitHandle ShowRequest, ShowReply;

    [STAThread]
    static void Main(string[] args)
    {
        string dpi = UseRealPixels(); // 必須在建立任何視窗之前
        bool first;
        using (new Mutex(true, "OfflineTimerApp", out first))
        {
            ShowRequest = new EventWaitHandle(false, EventResetMode.AutoReset, "OfflineTimerApp.show");
            ShowReply = new EventWaitHandle(false, EventResetMode.AutoReset, "OfflineTimerApp.reply");
            if (!first) { WakeRunning(); return; }
            ShowRequest.Reset(); ShowReply.Reset();
            Application.EnableVisualStyles();
            Application.SetCompatibleTextRenderingDefault(false); // 用 GDI 畫字，中文比 GDI+ 清晰
            Application.ThreadException += (s, e) => Crash(e.Exception);
            AppDomain.CurrentDomain.UnhandledException += (s, e) => Crash(e.ExceptionObject as Exception);
            Log.Start();
            Log.Write("dpi", "mode=" + dpi);
            Directory.CreateDirectory(CapturesDir);
            Quarantine();
            Application.Run(new App(args.Contains("--overlay-only")));
        }
        if (RestartOnExit) Process.Start(Application.ExecutablePath);
    }

    // 已在執行：請它顯示設定視窗；沒有回應（卡住）就告訴使用者怎麼處理
    static void WakeRunning()
    {
        ShowReply.Reset();
        ShowRequest.Set();
        if (ShowReply.WaitOne(3000)) return;
        MessageBox.Show("艾爾之光計時器已在背景執行，但沒有回應。\n請在工作管理員結束它之後再開啟。", "艾爾之光計時器");
    }

    // 讀不出來的自訂辨識圖改名保留，避免每次啟動都失敗
    static void Quarantine()
    {
        foreach (string path in Directory.GetFiles(CapturesDir, "*.png"))
        {
            try { using (var b = new Bitmap(path)) { } }
            catch (ArgumentException e)
            {
                Log.Write("image_bad", "file=" + Path.GetFileName(path) + " error=" + e.Message);
                File.Delete(path + ".bad");
                File.Move(path, path + ".bad");
            }
        }
    }

    // 未處理的錯誤寫進 crash.log（不會被下次啟動清掉）
    static void Crash(Exception error)
    {
        string note = "錯誤內容已寫入 crash.log";
        try { File.AppendAllText(PathOf("crash.log"), DateTime.Now.ToString("yyyy-MM-dd HH:mm:ss", CultureInfo.InvariantCulture) + " event=crash error=" + error + Environment.NewLine); }
        catch (IOException e) { note = "無法寫入 crash.log：" + e.Message; }
        catch (UnauthorizedAccessException e) { note = "無法寫入 crash.log：" + e.Message; }
        MessageBox.Show("程式發生錯誤。" + note + "\n\n" + (error == null ? "" : error.Message), "艾爾之光計時器");
    }
}
