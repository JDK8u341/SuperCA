# SuperCA 的几何时间递推与发射流

这些分支与二维增长证书共用无限棋盘接口。本页记录 SCG1 与原有回归测试。

## 导出和重放几何递推证书

~~~powershell
.\superca.exe proof file:saw195-64.txt 50000 | Set-Content -Encoding ascii local.scg
.\superca.exe verify file:saw195-64.txt 50000 local.scg 4560 556320 18446744073709551615
.\superca.exe verify pattern:saw201.txt 50000 saw201.scg 88320 4152880
~~~

SCG1 文件第一行依次给出检查点、方向的两个分量、切分投影、时间单位、核心相位数、飞船分离时刻、循环入口和循环长度。第二行列出推导结果。重放从头演化输入到检查点，按提示重新分区和生成每个相位，逐一检查局部演化、循环等式、分离条件、整除性和收尾，还原出的公式必须与第二行一致。它跳过候选位置和循环搜索，仍需重新构建索引。证书描述可验证的结构，结构兼容的其他初态也可能通过验证。

本页介绍 SCG1。`proof` 和 `verify` 同时支持二维证书。

## 示例结果

| 输入 | 检查点 | 内部时间单位 | 回拉循环 | 时间递推或周期 | 第 2⁶⁴−1 代人口 |
|---|---:|---:|---|---|---:|
| [Sawtooth 195](saw195-64.txt) | 4560 | 120 代 | 29 个单位消耗 1 批 | R' = 121R + 4560 | 554,109,522,525,848,615 |
| [Sawtooth 201](saw201.txt) | 1856 | 460 代 | 21 个单位消耗 2 批 | R' = 47R + 1104 | 1,665,416,656,928,591,154 |
| [双炮](twin-guns64.txt) | 0 | 60 代 | 两条反向流 | 每 60 代增加 20 格 | 6,148,914,691,236,517,284 |

R 表示编译器选定的轮次起点。相位选择会改变常数项。第二个样本的起点比重复低谷晚 16 代，换成低谷时刻 M = R − 16，即得到 M' = 47M + 1840。

第一个样本采用 [LifeWiki 的 Sawtooth 195](https://mail.conwaylife.com/wiki/Sawtooth_195) 中 62 × 56 的版本，补齐至 64 × 64。第二个样本来自 [LifeWiki 的 Sawtooth 201](https://conwaylife.com/wiki/Sawtooth_201)，原图为 55 × 79，单独用作不同倍率测试。双炮沿用先前实验中两门旋转平移的 [Gosper glider gun](https://conwaylife.com/wiki/Gosper_glider_gun)。

## 编译器如何工作

[life64.cpp](life64.cpp) 提供公共入口、旧证书、按位演化和 Frame。[emissions.hpp](emissions.hpp) 搜索平移和多流发射。[recurrence.hpp](recurrence.hpp) 搜索和验证几何递推。编译器无需读取样例文件，也不包含 Saw195 专用求解器。

### 1. 提出候选结构

优先尝试低成本的旧证书。对暂未解决的初态，在已保存的前缀上取样，沿八个方向寻找空白间隔，将检查点分成核心 C 和远端飞船 S。独立模拟 S 求平移周期。在核心演化中查找严格包含起始核心的时刻，分解增量，提出每个时间单位发射一次的图样 G。候选只用于安排验证。该分支通过集合等式验证递推。

多流分支把新增部分按邻域连通性切开，从实测平移量合并同速度的图样。检查每一批与核心、同一流不同批次，以及任意两条流之间的未来分离。若两条流存在相撞风险，这一路径不通过。

### 2. 逐相位证明

设一个单位为 p 代，方向向量为 e，用 X[d] 表示 X 平移 d·e。对所有核心相位 i，计算并检查完整集合等式

    F^p(C_i) = C_(i+1) ∪ G
    F^p(G)   = G[g]
    F^p(S)   = S[w]       0 < w < g

沿 e 的投影间隔大于 2(|e_x|+|e_y|) 时，不存在能同时看见两部分的 3 × 3 邻域。验证器在单位内每一代检查这个条件。对于按相同位移重复的序列，只需检查最靠近的批次。几何距离只会增大的情况只需检查最小值。

### 3. 自动找出碰撞后的循环

自由发射阶段结束后，把外侧的有限部分 H 放在随序列末端移动的局部坐标系里。遇到可能干扰 H 的末端批次时，从重复序列取出这些批次，合在一起实际演化 p 代。若演化后又得到完整的 G，就重新放回序列。

编译器跟踪飞船的预测位置，只有能逐格取出并验证后续分离才允许它独立运动。之后查找局部状态 H 完全相同且序列长度减少的两个时刻。设其间经过 b 个单位，消耗 z 批。检查整个循环首尾及各中间相位，在最后一次循环仍有足够的批次，第一次循环与飞船的分离也足够。末端剩余部分和核心共同演化，直到精确恢复原核心。

### 4. 推导下一轮

若当前整轮长度为 L 个单位，飞船又前进 wL 格，下一轮追赶就要多花

    E = wL / (g − w)

个单位，同时多生成 E 批。收回它们需要 E/z 次循环。于是

    L' = L + E + b(E/z)
    A  = L'/L
    R' = T + A(R − T) + pL₀

其中 T 为首次检查点，L₀ 为第一整轮的单位数。程序检查 E、E/z 和 A 的整除性，要求 A ≥ 2，还检查额外的时间不会改变进入收尾时的核心相位。这些条件可随轮次乘 A 保持。推导只用到有限长度的演化和整数等式，后续每轮由归纳覆盖。`uint64_t` 查询用有符号 128 位中间量，最多跳过 64 轮。`Big` 查询使用任意精度的时间和倍增跳跃。单格和人口的开销还与已编译的有限模板有关。枚举全部活格仍与输出量成正比。

### 大整数时间的倍增跳跃

设 `q` 为已经跳过的代数除以首轮长度，`g=A−1`。连续跳过两段，对应的首轮倍数为 `x+y+g·x·y`。从 1 开始，把同一段接到自己后面，得到 1、2、4、8 等轮数的跨度。按从大到小的顺序尝试这些跨度，就能定位包含目标时间的轮次。[GeoSkip.skip_exact](proof/GeoSkip.lean) 证明这种定位和逐轮前进等价。若目标属于第 `j` 轮，需要的跨度层数是 `O(log(j+2))`，每层的整数运算仍取决于位数。

`python tests/geometric_time.py ./superca.exe --rounds 60000` 用独立大整数幂公式计算两个十万位以上的轮次起点，并检查前一代、起点和后一代的人口。加 `--lean` 可同步运行证书复核。

## Lean 复验与一个超出 64 位的反例

~~~powershell
./superca.exe lean file:saw195-64.txt 50000 18446744073709551616 > Generated.lean
pwsh -File proof/check.ps1 -CoreOnly -Instance Generated.lean
pwsh -File proof/query.ps1 replay saw195-64.txt saw195.scg 18446744073709551616
./superca.exe dump pattern:saw201.txt 50000 18446744073709551616 > saw.life
pwsh -File proof/query.ps1 audit saw201.txt saw201.scg 18446744073709551616 saw.life
~~~

[GeoFile](proof/GeoFile.lean) 从原棋盘和整数提示重建局部状态。验证器需要重新证明各相位的分离、追赶、碰撞、脱离、反复消耗和收尾。[GeoClock](proof/GeoClock.lean) 给出归纳步骤，[GeoLookup](proof/GeoLookup.lean) 证明查询所有自然数代的压缩棋盘与人口都准确。[GeoCases](proof/GeoCases.lean) 检查了上面两份 SCG1 初态的具体递推式。Sawtooth 201 在这里选择的每个轮次起点有 302 个活格。

### 只看人口，能预测下一代吗？

同一张 64×64 的 Sawtooth 195 有两个起点，分别为 `211276857912704796240` 和 `25564499807437280349600`。从两个起点分别向后读，连续 **845107431650819185118 代**的人口逐项相同。下一项分别为 `70425619304234932320` 和 `70425619304234932318`。这是人口相同，两个时刻的空间布局有区别。

[GeoBeyond.first](proof/GeoBeyond.lean) 证明了第一次分歧的确切位置。[GeoMatch](proof/GeoMatch.lean) 先用整段自由飞行的定理覆盖 845107431650819185080 代，再核对最后 38 项和第一个不同值。下面的命令只查看分歧处。

~~~powershell
$h = [bigint]::Parse('845107431650819185118')
@('211276857912704796240','25564499807437280349600') |
    ForEach-Object { ([bigint]::Parse($_)+$h).ToString() } |
    ./superca.exe stream file:saw195-64.txt 50000
~~~

对每个通过验证的几何递推，[GeoGrowth](proof/GeoGrowth.lean) 证明任意正步长的每个余数类上都有人口无界的高峰，也有无限多次人口回落到某个固定上界以内。[GeoMemory](proof/GeoMemory.lean) 证明无论观察多少个连续人口值、从多晚开始、再附加多大的固定模时钟，仍可能出现历史完全相同而下一项不同的情况。[GeoDifference](proof/GeoDifference.lean) 进一步排除了任何固定阶数、固定正步长的差分最终周期化。这些限制针对仅使用有限人口历史与固定模时钟的预测器。SCG1 还跟踪空间布局、剩余批数和轮次。

## C++ 接口和测试

在一个翻译单元中包含 life64.cpp，并将仓库根目录的全部 .hpp 放在同一目录。

~~~cpp
#define LIFE64_NO_MAIN
#include "life64.cpp"
int main() {
    auto b=life64::readSoup("saw195-64.txt");
    auto w=life64::compile(b);
    if (!w.covers(UINT64_MAX)) return 3;
    auto f=w[UINT64_MAX];
    std::cout << w.description() << '\n' << life64::decimal(f.population()) << '\n';
    if (w.program()) {
        std::stringstream proof;
        w.program()->write(proof,w.checkpoint());
        auto checked=life64::replay(b,proof);
        std::cout << checked[4534].at(19,59) << '\n';
    }
}
~~~

使用有 __int128 支持的 64 位 GCC 或 Clang。以下为 MinGW 命令。

~~~powershell
g++ -std=c++20 -O3 -pthread -static -s life64.cpp -o superca.exe
g++ -std=c++20 -O3 -pthread -static -s regression.cpp -o regression.exe
.\superca.exe selftest
.\regression.exe
.\superca.exe bench 0 512 50000 4 512
~~~

[regression.cpp](regression.cpp) 逐代比较 913,012 个样本的人口，比较 52,645 个完整棋盘，检查大坐标处的局部规则、导出和证书重放。另用旧版专用求解器对照 100,000 个随机时间的人口。测试包含八种方向组合、平移、起始相位变化、增加振荡器、未来碰撞、篡改证书和预算不足。旧版专用验证器只有测试程序用到。

## 适用范围

能接收任意 64 × 64 初态，无法保证每个初态都有可发现的证书。几何分支目前要求一个周期发射核心、一条同方向的重复序列、一艘同向较慢且能分离的飞船、有限的碰撞状态和整数增长倍率。其他分支独立支持普通周期、平移、部分沉积和多条互不干扰的流。嵌套增长、多条持续相互作用的流、任意数列或任意计算过程没有通用的证明过程。

搜索有界。例如几何分支每 64 代取样并尝试区间内的低人口相位，最多考察 4096 个活格、64 代的飞船平移周期、1024 代的完整发射周期。搜索程序限制局部碰撞路径和收尾的模拟长度，各不超过 32768 代。默认前缀搜索上限为 50000 代，索引预算 512 MiB。预算按保存的索引计算，进程临时内存可能更高。为避免拖慢随机初态，部分候选会等优先路径失败后再回查。未找到证书可能源于预算、搜索启发式或模型能力，不能据此断定不存在递推。
