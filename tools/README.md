# 复核随机初态

完整流程可直接使用 [benchmark.py](benchmark.py)。[实测报告与复现命令](../benchmarks/README.md) 覆盖有界运动和周期发射。以下命令说明如何单独检查有界分片。

从项目根目录执行下面的 PowerShell 7 命令。需要 CMake、64 位 GCC 或 Clang、Lean 4.36.0。MinGW 环境配置 CMake 时可以指定 `-G "MinGW Makefiles"`。

```powershell
cmake -S . -B build/test
cmake --build build/test --target superca superca_survey
pwsh -File proof/check.ps1 -CoreOnly
./build/test/superca bench 0 32 50000 2 1024 --size 80x48 > build/test/run.csv
$rows = Get-Content build/test/run.csv
"size," + $rows[0] | Set-Content build/test/combined.csv -Encoding ascii
$rows | Select-Object -Skip 1 | ForEach-Object { "80x48,$_" } |
    Add-Content build/test/combined.csv -Encoding ascii
./build/test/superca_survey build/test/combined.csv build/test/part 1
pwsh -File tools/check-survey.ps1 build/test/part0.txt build/test/part0.csv
```

`superca_survey` 读取多尺寸 CSV，按行号对分片数取模，把每个有界候选的完整初态写入对应的文本文件。指定 6 片会得到 `part0.txt` 到 `part5.txt`。程序要求每行都有索引，遇到无解行立即报错。每周期有新增活格的记录单独打印，必须另行验证。

Lean 重新检查每行的宽高，从文本初态演化到指定的检查点，重新分组，证明每组周期平移和各组未来互不干扰，并计算第 `2^64-1` 代总人口和中心格。输出三列分别是尺寸、种子编号和是否通过。任何失败、空分片或格式错误都会返回非零退出码。`SuperCA.Survey.sound` 给出检查函数返回真的含义，包括任意自然数时刻的整盘和人口正确性。

批量运行用 Lean 的编译求值器。它检验实际传入的初态和两个远期结果。随机数生成、种子到初态的对应关系、内存字节数、计时和 CSV 的读写仍依赖外部程序。
