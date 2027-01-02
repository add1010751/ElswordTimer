@echo off
setlocal
pushd "%~dp0"
if not exist ElswordTimer.cs (
    echo ElswordTimer.cs not found. Please extract the whole ZIP first.
    goto failed
)
tasklist /fi "imagename eq ElswordTimer.exe" | find /i "ElswordTimer.exe" > nul && (
    echo ElswordTimer is already running. Right-click a timer icon to open its settings.
    goto failed
)
if exist ElswordTimer.exe del ElswordTimer.exe
"%WINDIR%\Microsoft.NET\Framework64\v4.0.30319\csc.exe" /nologo /target:winexe /win32manifest:admin.manifest /r:System.Windows.Forms.dll /r:System.Drawing.dll /r:System.IO.Compression.dll /r:System.IO.Compression.FileSystem.dll /r:System.Web.Extensions.dll /out:ElswordTimer.exe ElswordTimer.cs
if not exist ElswordTimer.exe (
    echo Build failed. Please send the text in this window.
    goto failed
)
start "" "%~dp0ElswordTimer.exe" %*
popd
exit /b 0

:failed
pause
popd
exit /b 1
