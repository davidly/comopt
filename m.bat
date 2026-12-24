@echo off
rem Build comopt.exe with the Microsoft C++ compiler. Run it from a Visual Studio
rem x64 developer command prompt, or after running vcvars64.bat.
setlocal
cd /d "%~dp0"
cl /nologo /std:c++17 /O2 /EHsc /W4 comopt.cxx /Fe:comopt.exe
