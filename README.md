# SuperCA

SuperCA 是一个 C++20 的生命游戏编译器。它从有限初态搜索递推结构，在无限整数平面上按 B3/S23 演化。验证成功后，可以直接访问任意非负整数时刻的人口、单格、窗口和整盘压缩表示。

二维增长、线性增长、有界运动和锯齿型几何递推均有独立的 Lean 4 验证器与正确性证明。有限观察用于提出候选，验证器需要证明这些候选对所有未来时间成立。搜索受资源和模型限制，无法证明的远期查询返回 `UNKNOWN`。

## 快速开始

在仓库根目录用支持 `__int128` 的 64 位 GCC 或 Clang 构建。要同时编译测试程序，使用 CMake 3.16 或更高版本。Windows 下使用 MinGW 时，在第一条命令末尾加 `-G "MinGW Makefiles"`。

~~~sh
cmake -S . -B build/release -DCMAKE_BUILD_TYPE=Release
cmake --build build/release --parallel 2
ctest --test-dir build/release --output-on-failure
./build/release/superca solve 25x35 file:examples/rectangle.txt 64 18446744073709551616
~~~

配置时可选 `-DSUPERCA_STRICT=ON` 把编译器警告视为错误，`-DSUPERCA_LONG_TESTS=ON` 增加耗时较长的全量测试，或 `-DBUILD_TESTING=OFF` 只构建命令行程序。检测到 Python 3.8 以上版本时，CTest 还会用标准库中的整数与独立逐格演化核对大数查询，也可手动运行 `python tests/huge.py ./superca.exe`。

也可以直接编译。下面是 Windows PowerShell 示例。Linux 下去掉 `.exe` 后缀即可。

~~~powershell
g++ -std=c++20 -O3 -pthread life64.cpp -o superca.exe
./superca.exe solve 80x48 42
./superca.exe solve 25x35 file:examples/rectangle.txt 64
./superca.exe solve 64 file:spacefiller2-64.txt 64 0 56 60 18446744073709551615
./superca.exe selftest
~~~

`solve SIZE [INPUT [LIMIT [T ...]]]` 接受宽×高或单独一个正方形边长。每边允许 1 到 4096，默认输入为种子 0，默认搜索预算为 50000 代，省略目标时间时显示第 0 代和第 2⁶⁴−1 代。这个尺寸只约束初态。原点在左上角，向右、向下为正，演化可以越过任意一条边。

- 整数输入选择可复现的随机初态。每行从左到右每 64 格取一个 `mt19937_64` 输出，最低位在左。最后一段只取所需位数。
- `file:PATH` 按指定尺寸检查文本矩形。未指定时默认 64×64。`pattern:PATH` 从文件读取实际宽高，也可以加 `--size` 明确校验。活格写成 `O` 或 `1`，死格写成 `.` 或 `0`。
- 所有读入初态的查询和批量测试都可以加 `--size 80x48`。默认 64×64 的随机序列保持兼容。种子只决定一份初态，文件输入可以独立设置每个格子。

~~~powershell
./superca.exe initial --size 65x7 42 | Set-Content -Encoding ascii my-board.txt
./superca.exe info file:my-board.txt 50000 0 1000 18446744073709551615 --size 65x7
./superca.exe view 42 50000 500 -10 -15 80 48 --size 80x48
./superca.exe at file:spacefiller2-64.txt 64 18446744073709551615 38 9223372036854775857
./superca.exe bench 0 8 50000 2 128 --size 32x24
~~~

## 二维区域与证书

想试比 64 位大得多的时间，可以运行 `python tests/big_queries.py ./build/release/superca --exponent 100000`。它通过标准输入查询第 10¹⁰⁰⁰⁰⁰ 代和再往后 4 代，逐位核对两份 20 万位人口结果，再检查远处滑翔机的单格和窗口。加 `--lean` 会用 Lean 的 `auto` 同步复核。公式证明见 [DecimalTime](proof/DecimalTime.lean)。

[二维递推说明](REGIONS.md) 介绍各类模型、14 个实验、压缩文件格式和能骗过有限观察的反例。[Lean 核验指南](proof/README.md) 列出通用定理、实例及复验命令。

`T` 是递推起点，`P` 是周期。对每个相位 `r`，编译器分别求出整个棋盘和精确人口。第 `T + r + nP` 代的人口形如 `a + bn + c·n(n−1)/2`，其中 `c > 0`。它支持斜晶格、平移的增长中心、增长带、分支、多个独立区域，以及随主体移动的有限部件。

SCX11 可以处理两组飞船发生一次碰撞后进入新周期的情况。相位多项式描述持续增长的主体，碰撞期间另加局部演化的实际人口。用 `./superca.exe solve 64 file:examples/overtake-bad.txt 64 113 117` 可看到第 113 代有 4359 个活格，第 117 代有 4615 个。SCX11 支持 C++ 搜索和回放，也支持生成 Lean 证明、独立回放和导出审计。

例如 `spacefiller2-64.txt` 的结果为 `T = 56`，`P = 4`，相位零的人口是 `1457 + 150n + 8·n(n−1)/2`。第 2⁶⁴−1 代有 `85070591730234616004194232410763690221` 个活格，整盘导出为 750 个几何项。相同算法也能从裁掉空白边的 25×35 初态推导出这组系数。

~~~powershell
./superca.exe proof file:examples/rectangle.txt 64 --size 25x35 | Set-Content -Encoding ascii local.scr
./superca.exe verify pattern:examples/rectangle.txt 64 local.scr 56 18446744073709551615
./superca.exe dump pattern:examples/rectangle.txt 64 18446744073709551615 | Set-Content -Encoding ascii frame.life
./superca.exe lean pattern:examples/rectangle.txt 64 | Set-Content -Encoding utf8 Generated.lean
~~~

同一编译结果可以通过 `stream INPUT LIMIT` 重用。每行输入 `T` 查人口，输入 `T X Y` 查单格。输入 `T X Y W H` 查窗口。时间、坐标、人口均支持任意精度十进制整数。`dump` 输出压缩数据，`cells INPUT LIMIT T MAX_CELLS` 只在不超过限制时枚举。统计信息写入标准错误。未知结果退出码为 3，证书验证失败为 1。

## 超过 64 位的时间

~~~powershell
$t = '1' + '0' * 100
./superca.exe solve 25x35 file:examples/rectangle.txt 64 18446744073709551616 $t
./superca.exe lean pattern:examples/rectangle.txt 64 $t | Set-Content -Encoding utf8 Googol.lean
pwsh -File proof/check.ps1 -CoreOnly -Instance Googol.lean
./superca.exe dump file:spacefiller2-64.txt 64 $t | Set-Content -Encoding ascii huge.life
pwsh -File proof/query.ps1 audit spacefiller2-64.txt certificates/spacefiller2.scr $t huge.life
~~~

第 2⁶⁴ 代的 Spacefiller 2 有 `85070591730234616022640976484473241797` 个活格。第 10¹⁰⁰ 代的人口是 `25·10¹⁹⁸ + 85·10⁹⁹ + 197`。两项都有 [Lean 证明](proof/Beyond.lean)。PowerShell 下建议把大整数作为十进制字符串传递。需要在脚本里做精确运算时用 `[bigint]::Parse($t)`。

`lean INPUT LIMIT [T]` 命令会嵌入初态和候选证书，适用于上述各类模型。指定时间时生成 `Generated.atTarget`，省略时保留 `Generated.atMax`，即第 2⁶⁴−1 代。两个版本都证明任意自然数时间的整盘与人口查询正确。生成的文件需要用 Lean 检查。

C++ 接口可以直接写 `auto f = world["18446744073709551616"];`。也可以传入 `life64::Big::time("18446744073709551616")`、`__int128_t` 或 `__uint128_t`，三者均使用任意精度帧。用 `life64::Big::parse("-123")` 读取带符号坐标。负的整数下标会抛出 `std::invalid_argument`，浮点下标在编译时被拒绝。`world[uint64_t]` 仍使用有符号 128 位坐标和人口。命令行自动选择计算路径。所有递推模型共享这两种查询实现。时间和坐标没有预设位数上限，运行开销会随数字位数增加。输入和内存受操作系统限制。种子和 `MAX_CELLS` 仍为无符号 64 位，搜索代数上限为 10000000。

## 稀疏初态

Lean 的 `points` 模式直接读活格坐标。每行写两个十进制整数 `x y`，允许负坐标、空行和重复点。省略 `--size` 时，初态的包围盒可以超过机器字长。下例只用 270 个活格和 64 代搜索预算。

~~~powershell
pwsh -File proof/query.ps1 points examples/beyond.xy 64 18446744073709551616
pwsh -File proof/query.ps1 points examples/beyond.xy 64 18446744073709551616 9223372036854775835 4611686018427387932
$t = '1' + '0' * 100
python examples/beyond.py $t | Set-Content -Encoding ascii initial.xy
pwsh -File proof/query.ps1 points initial.xy 64 $t
~~~

前两条查询返回 `85070591730234616022640976484473241871` 和 `1`。这是带有两艘飞船的初态。两船在第 2⁶⁴ 代首次打破独立运动预测。最后两条把这个时刻推到第 10¹⁰⁰ 代。

## 反例也能重新求解

线性增长也能导出 [SCE13 证明](proof/LinearCases.lean)。例如 `./build/superca.exe proof 9553 50000` 给出移动发射源、五组其他部件和每周期新留下的一批活格。从第 4096 代起每隔 288 代增加 32 个活格。`pwsh -File proof/query.ps1 replay examples/seed9553.txt certificates/puffer.sce 18446744073709551616` 得到 `2049638230412172937`。同一个验证器可以处理 [双枪](certificates/twin-guns.sce)。

早期数据看似符合二次增长时，增加搜索预算有机会找到具有不同长期行为的正确模型。`examples/same-count.txt` 在第 110 代的人口预测仍然正确，棋盘已经错了两个格子。验证器在 64 代预算下拒绝这个外推。把预算提高到 3072 后，获得 `SCV12 3072 12`，从这一代起人口永远是 1496。[Lean 证明](proof/FleetCases.lean) 也排除了它持续二次增长的可能。

~~~powershell
./superca.exe solve 64 file:examples/same-count.txt 3072 110 3072 18446744073709551616
pwsh -File proof/query.ps1 auto examples/same-count.txt 3072 18446744073709551616
pwsh -File proof/query.ps1 replay examples/contact-bad.txt certificates/contact-bad.scv 18446744073709551617
~~~

锯齿型增长也可以从零搜索。C++ 和 Lean 只需初态与搜索预算就能独立找到轮次起点、发射周期、碰撞循环和几何倍率。下面两个命令在第 2⁶⁴ 代都给出 `554109522525848658`。

~~~powershell
./superca.exe solve 64 file:saw195-64.txt 5000 18446744073709551616
pwsh -File proof/query.ps1 auto saw195-64.txt 5000 18446744073709551616
~~~

[两条求解路径的等价证明](proof/GeoFound.lean) 覆盖两个样本的所有时刻。仅凭有限的人口历史无法获得同样的保证。[具体反例](proof/GeoBeyond.lean) 中，两段人口序列连续 845107431650819185118 代相同，然后相差 2 个活格。

## 随机初态的复验结果

[逐行数据](benchmarks/verified.csv) 包括 7 种尺寸的 21,376 份初态，其中 20,000 份是 64×64。C++ 执行了 191,937 次整盘对照。Lean 从输入网格重建了 21,375 份有界运动证书和 1 份线性增长证书，并核对每份的第 2⁶⁴−1 代人口和中心格。[实验设置与复现步骤](benchmarks/README.md) 列出了种子范围、索引大小及验证边界。这些数据只覆盖抽样的初态。

## 证明与边界

Lean 的通用定理针对可执行数学模型。验证通过后，任意自然数时间的所有格子和人口都与直接迭代相同。形式化证明覆盖了二维证书、SCV12、SCE13、SCG1、复核器和相应压缩导出的数学语义。具体大型算例使用 `native_decide`。C++ 编译器和机器码没有经过形式化验证，导出证书和整盘文件可交给 Lean 独立核验。

~~~powershell
pwsh -File proof/check.ps1 -Instance Generated.lean
pwsh -File proof/query.ps1 --size 25x35 auto examples/rectangle.txt 64 18446744073709551615
pwsh -File proof/query.ps1 audit examples/rectangle.txt local.scr 18446744073709551615 frame.life
~~~

固定索引后，跳时不必演化到目标代。长周期索引会从最近检查点补算有限的相位。查询开销仍与模型大小、窗口面积或输出量有关。默认索引预算为 512 MiB，构建期间的临时内存另计。无法证明所有初态都能建立这种索引。

[几何时间递推和多流发射](GEOMETRIC.md) 介绍 SCG1、双炮和 Sawtooth 195、201 等样例。运行不需要读取任何预置答案。原有 `file:`、`pattern:`、`speed`、`selftest` 和 `bench` 接口保留。

## 许可

项目原创代码按照 [Apache-2.0](LICENSE) 授权。第三方样例来源单独列出，见 [NOTICE](NOTICE)。
