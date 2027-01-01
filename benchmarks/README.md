# 随机初态实测

[verified.csv](verified.csv) 共 21,376 行数据。每种尺寸的种子从 0 开始连续取值，使用 C++ 的 `mt19937_64`。初始矩形外的格子全死，之后在无限平面上演化。所有输入均成功建立索引，C++ 对照了 191,937 个时刻的棋盘。Lean 针对每份网格重新验证证书，并核对第 2⁶⁴−1 代的人口与中心格。

| 初态尺寸 | 样本数 | 整盘对照次数 | 检查点中位数 | 最晚检查点 | 索引中位数 MiB | 最大索引 MiB |
|---|---:|---:|---:|---:|---:|---:|
| 64×64 | 20,000 | 180,000 | 1536 | 15872 | 7.7522 | 233.4098 |
| 1×1 | 256 | 1,917 | 0 | 512 | 0 | 0.0391 |
| 3×3 | 256 | 2,244 | 512 | 1536 | 0.0392 | 3.0475 |
| 25×35 | 256 | 2,304 | 1024 | 6656 | 1.6103 | 43.2896 |
| 65×7 | 256 | 2,304 | 1024 | 5632 | 1.7411 | 38.1349 |
| 80×48 | 256 | 2,304 | 1536 | 8704 | 7.3060 | 114.2589 |
| 128×96 | 96 | 864 | 2816 | 8704 | 26.4449 | 131.1076 |

64×64 的种子 9553 从第 4096 代开始每 288 代多 32 个活格，使用 SCE13。其他 21,375 行使用 SCV12。有界与线性增长的证明分别见 [Survey.sound](../proof/Survey.lean) 和 [LinearCases.Puffer](../proof/LinearCases.lean)。样本中没有二次增长初态。二次增长的专门测试与反例见[二维区域](../REGIONS.md)。

## 复现

从仓库根目录运行。需要 CMake、支持 128 位整数的 GCC 或 Clang、Python 3.8 以上版本、PowerShell 7 与 Lean 4.36.0。以下例子使用 Windows 和 MinGW。Linux 下去掉生成器选项和 `.exe`。

~~~powershell
cmake -G "MinGW Makefiles" -S . -B build/bench -DCMAKE_BUILD_TYPE=Release
cmake --build build/bench --target superca superca_survey
pwsh -File proof/check.ps1 -CoreOnly
python tools/benchmark.py run build/small --exe build/bench/superca.exe --survey build/bench/superca_survey.exe --case 65x7=12 --case 80x48=8
python tools/benchmark.py run build/experiment --exe build/bench/superca.exe --survey build/bench/superca_survey.exe --jobs 2 --shards 6
~~~

`run` 创建新目录。省略 `--case` 就按表中规格运行。结果在 `superca-verified.csv`，每个有界样本的实际网格及 Lean 输出留在 `partN.txt` 和 `partN.csv`。分片数也是同时启动的 Lean 进程数，默认 1。完整复验可能需要较长时间，内存有限时请减少并行数。

`join` 适合已有分片、尚未生成最终表格的目录。它重新生成每幅网格，逐行检查与分片中的网格、检查点、周期和远期结果是否一致，要求每条日志都为真，并逐份重放增长证书。它会复用已有的有界检查日志，独立复验请使用 `run`。

## 数据的含义

- `checkpoint` 和 `proof_period` 是进入递推的代数和一个已验证周期。搜索预算为 50,000 代，默认索引上限为 512 MiB。
- `frames_checked` 按时刻去重。C++ 从头另行逐代演化到检查点后 1024 代，抽查初始、前缀中点、递推起点前后、周期边界、中途和末尾。每次核对参考棋盘的全部活格以及总人口。两条路径共用 C++ 演化规则。
- `pop_max` 与 `center_max` 中的 max 沿用旧列名，表示时间 2⁶⁴−1。中心坐标为宽高分别整除 2。人口和时间请按十进制整数读取，部分电子表格会丢失精度。
- `index_bytes` 是程序记录的索引空间，受平台和标准库分配策略影响，不包含临时内存。原始结果使用 Windows x64、MinGW Release 构建。
- `verification` 记录通过的 Lean 检查器。证明覆盖给定初态、所有自然数时刻的模型正确性以及上述远期查询。随机数生成、文件读写、C++ 可执行程序和运行环境依赖外部实现。有限随机样本无法保证对所有初态都能求解。
