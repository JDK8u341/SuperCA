# SuperCA 的 Lean 4 验证

使用 Lean 4.36.0 和随附的标准库，不需要 Mathlib。代码从无限整数平面上的 B3/S23 开始定义。证明把**独立演化的结果**与**编译得到的整盘查询**连接起来。每一个成功的二维证书都需要覆盖所有自然数时间和所有整数坐标。

模型公式、输入与导出格式、实例搜索预算见[二维递推说明](../REGIONS.md)。

## 如何复验

从仓库根目录执行。若使用 elan，请先确保 `proof/lean-toolchain` 指定的工具链已安装。脚本按依赖顺序从源码构建，输出到 `proof/.lake/checked/`。

~~~powershell
pwsh -File proof/check.ps1 -CoreOnly
pwsh -File proof/check.ps1
pwsh -File proof/check.ps1 -Suite
pwsh -File proof/check.ps1 -Full
~~~

| 命令 | 内容 |
|---|---|
| `-CoreOnly` | 通用验证、搜索、计数、查询、导出、尺寸限制和轨迹判定 |
| 无选项 | 加入小型实例、从零搜索、欺骗性前缀、接触反例及历史线性模型 |
| `-Suite` | 再加多个增长中心、分区树、增长带、中型繁殖器和晚碰撞的最终状态 |
| `-Full` | 再加长周期实例、逐段验证的中间棋盘和实际导出文件，可能需要数小时 |

Windows 和 Linux 若可用 `leanc`，脚本从刚编译的通用 Lean 定义生成本地加速库。可加 `-NoPlugin` 使用默认求值器。该选项只禁用这个库，具体实例中的 `native_decide` 仍然依赖 Lean 的本机求值。用 `-Instance` 可以额外检查由本地 C++ 生成的证明文件。Lean 源文件可执行代码，请仅向此参数传入可信源码。普通数字证书可以直接用 `replay` 检查。

~~~powershell
./superca.exe lean --size 25x35 file:examples/rectangle.txt 64 | Set-Content -Encoding utf8 Generated.lean
pwsh -File proof/check.ps1 -CoreOnly -Instance Generated.lean
$t = '1' + '0' * 100
./superca.exe lean pattern:examples/rectangle.txt 64 $t | Set-Content -Encoding utf8 Googol.lean
pwsh -File proof/check.ps1 -CoreOnly -Instance Googol.lean
pwsh -File proof/crosscheck.ps1 -Exe ./superca.exe
~~~

## 直接使用 Lean

第一次运行或源码更新后，查询脚本会自动构建所需模块。用户可以显式指定初态尺寸，`--size` 放在模式之前。输入文件中的边缘死格仍参与尺寸校验。

~~~powershell
pwsh -File proof/query.ps1 --size 25x35 auto examples/rectangle.txt 64 18446744073709551615
pwsh -File proof/query.ps1 auto examples/inside-four.txt 64 56 56 54
pwsh -File proof/query.ps1 replay examples/contact.txt certificates/contact.scj 57 29 32 10 10
pwsh -File proof/query.ps1 dump examples/contact.txt certificates/contact.scj 1000
pwsh -File proof/query.ps1 audit spacefiller2-64.txt certificates/spacefiller2.scr 18446744073709551615 proof/dumps/dense.life
~~~

- `points FILE HORIZON` 读稀疏坐标行 `x y`。例如 `pwsh -File proof/query.ps1 points examples/beyond.xy 64 18446744073709551616`。省略尺寸时支持任意整数坐标。加上 `--size WxH` 时请用 ASCII 字母 x 分隔，坐标须落在 [0,W) × [0,H)。`Points.cells_of` 证明解析后的活格恰为文件中列出的点，`Points.dead` 给出有尺寸限制时的传播边界，`Points.sound` 证明成功查询的整盘和人口。二维分支先试有限碰撞搜索，再试普通二维候选池。时间参数、单格与窗口查询和标准输入流的接口同 `auto`。
- `auto FILE HORIZON` 从初态本身构造几何候选和系数并验证。纯 Lean 搜索器目前能提出单晶格、直线分层、轨迹、接触、有限碰撞、有界运动、周期发射和锯齿型几何递推候选。C++ 还会主动寻找增长带与多区域拼接等模型。
- `auto` 和 `points` 都会尝试有界运动。搜索预算至少 512 代时优先从目标检查点寻找周期组，以减少长前缀的存储。预算为 1 至 511 时优先尝试二维分支，预算为 0 时优先尝试周期发射。每个成功分支都保证任意时刻的精确结果。
- `auto` 的二维分支先试直接拟合与直线分离，再按需要构造部件组合。部件过多时，搜索优先考虑四周空隙大的部件。对周期运动可回溯到初始相位，重新估计晶格原点，并检查不同轴向。`Discover.branches_eq` 证明这种延迟求值与按同一顺序试完候选池有相同结果。
- 对分层和运动部件，拟合先用相隔一个周期的观测帧排除不符合截断宽度约束的候选，再尝试剩余相位。带号可能改变时优先试联合更新。通过仍需验证完整模型。
- `replay FILE CERT` 支持所有二维格式、有界运动 SCV12、线性增长 SCE13 和几何递推 SCG1。省略查询参数时，可逐行输入 `T`、`T X Y` 或 `T X Y W H`。时间使用任意精度自然数，坐标使用任意精度整数。
- 搜索时已经演化过的前缀和起点可直接用来建索引。若所需时刻不在缓存中，就从初态演化得到。`Index.reuse_eq` 和 `Index.discover_eq` 证明复用这些棋盘不会改变搜索结果、各相位、前缀或查询结果。
- 三个查询模式都能在同一进程内重复查询。常规二维自动搜索保留前缀和各相位的哈希表。SCV12 和 SCE13 使用每 256 代一页的前缀和分速度组的相位哈希表。对证书回放，令 `n=T+P`。如果 `n×(宽+2n)×(高+2n)≤4194304`，就保留完整索引。超过该估计时每 256 代保存一页，按需恢复相位。估计只影响缓存策略，`RunIndex.select_eq` 证明两种策略对所有时刻和坐标给出相同结果。
- `dump FILE CERT T` 生成整个棋盘的几何项。`audit FILE CERT T DUMP` 要求表头、项数及每个几何项都匹配，允许调整行序。覆盖同一集合的另一种任意分解未必能通过相同的审计。
- 证书被拒绝时查询返回 `UNKNOWN`，审计失败返回 `REJECTED`。失败结果不能证明该初态在其他模型或预算下也无解。

运行 `-Suite` 时，[SkewSearch.learned](SkewSearch.lean) 还会仅从斜晶格追越初态的坐标和观测预算 1984 出发，自动找到起点 1624、周期 180 的模型，检验它包含斜率非零的接触路径，并证明整盘正确和二次增长。起点、周期和路径属性仅在搜索结束后检查。该算例的构造及反例见 [Tilted](Tilted.lean)。

[Recovery](Recovery.lean) 和 [Census](Census.lean) 把延迟碰撞的负例重新求解。令 `u=112+4k`。除去增长主体，`u` 之前的人口为 `14+3(t mod 2)`，从 `u` 开始的五项为 `14,18,14,15,11`，此后为 `9+3(t mod 2)`。总人口仍然二次增长。有限点集 [Beyond.initial](Beyond.lean) 把第一次差异推到第 2⁶⁴ 代，`Recovery.boundary` 证明该代真实人口为 `85070591730234616022640976484473241871`。该点集的跨度超过矩形文件尺寸上限，稀疏文件 [beyond.xy](../examples/beyond.xy) 可以直接读入。

[Delayed](Delayed.lean) 中的 `TimedEncounter` 对每个自然数 `T≥113` 定义 `k=⌊(T−110)/4⌋` 和 `j=113+4k−T`。将两艘飞船分别向右、向下移 `k` 格，取演化 `j` 步后的棋盘作为初态。`first` 证明独立飞行预测在所有 `t<T` 上整盘正确，在第 `T` 代漏掉活格 `(83+2k,56+k)`。`atTarget` 证明该代真实人口为 `4k²+258k+4359`。`corrected` 和 `quadratic` 给出任意代的完整模型和二次增长证明。`fileQueries` 证明从示例文件自动搜索出的读取器与上述解析解在全部时间逐格一致，人口也完全相同。参数化构造对应 [beyond.py](../examples/beyond.py)。证明覆盖数学构造、随附的示例数据及 Lean 读取器，未验证 Python 解释器。

### 有限碰撞

初态文件为 `examples/overtake-bad.txt` 时，用 `pwsh -File proof/query.ps1 auto examples/overtake-bad.txt 64 113` 即可自动得到 4359。旧的 SCJ10 独立叠加会被拒绝。[MeetingSearch](MeetingSearch.lean) 从入射轨迹估算最早可能的接触时间，局部寻找出射周期，估算只用于提出候选。它先在两种邻域下寻找平移部件，在各自的前四个部件中尝试两两组合，搜索不超过 32 个联合周期且最多 8192 个局部步骤。相对完备性定理只针对这个候选池。[MeetingCases](MeetingCases.lean) 通过 64 代观测，从对照失败的初态自动恢复了整个未来，包括跨度极大的有限点集。

[Annihilation](Annihilation.lean) 验证了两个部件碰撞后完全消失的情形。`equalBefore` 和 `first` 确定第一次预测错误，`restored` 证明十代后整盘恢复成未放入飞船时的轨道。`delayed` 量化任意有限观察长度，`learned` 证明实际文件经搜索获得可用证书。

[GeoPool](GeoPool.lean) 从初态按 64 代一组扫描稀疏相位和分组末尾。[GeoSearch](GeoSearch.lean) 自动提出方向、切分位置、飞船速度和发射周期。[GeoInfer](GeoInfer.lean) 计算各相位的最小间隔并寻找可重复的局部碰撞。每份成功结果都必须通过 [GeoClock](GeoClock.lean) 的归纳检查。查询跳过整轮，只演化最后不足一个时间单位的局部状态。初始前缀每 256 代保存一个检查点。

~~~powershell
pwsh -File proof/query.ps1 auto saw195-64.txt 5000 18446744073709551616
pwsh -File proof/query.ps1 auto saw201.txt 5000 18446744073709551616
pwsh -File proof/query.ps1 replay saw201.txt saw201.scg 18446744073709551616
~~~

[GeoFound](GeoFound.lean) 证明上述两个样本的独立搜索与证书回放逐代、逐格一致。[GeoMemory](GeoMemory.lean)、[GeoDifference](GeoDifference.lean) 和 [GeoBeyond](GeoBeyond.lean) 说明了有限人口记录的局限，详见[几何递推](../GEOMETRIC.md)。

SCX11 给出入射部件的位置、速度和两个分界方向，还给出联合演算的起点、时长及出射平移向量。Lean 从零重建相位和碰撞区间，支持 `replay`、`dump`、`audit` 以及 C++ 的 `lean` 证明导出。碰撞前的独立运动可以直接跳过。

~~~powershell
./superca.exe lean pattern:examples/overtake-bad.txt 64 113 | Set-Content -Encoding utf8 Event.lean
pwsh -File proof/check.ps1 -CoreOnly -Instance Event.lean
pwsh -File proof/query.ps1 replay examples/overtake-bad.txt certificates/recovered.scx 113 83 56
~~~

- [MeetingBounds](MeetingBounds.lean)、[MeetingCheck](MeetingCheck.lean) 和 [MeetingOrbit](MeetingOrbit.lean) 证明间距、联合演化与离开碰撞后的平移。
- [MeetingFile.file_sound](MeetingFile.lean) 把初态、证书和查询结果联系起来。[MeetingGrowth.quadratic](MeetingGrowth.lean) 给出出射后每相位的精确二次式，并推出全时序的渐近二次增长。
- [MeetingIndex.load_sound](MeetingIndex.lean) 证明缓存查询正确。[MeetingDump.audit_sound](MeetingDump.lean) 证明审计通过的文件覆盖全部活格且无重复。

## 主要定理

| 文件及定理 | 所证明的命题 |
|---|---|
| [Life](Life.lean)、[Sparse](Sparse.lean)、[BlockCells](BlockCells.lean) | 单步规则，稀疏演化和分块演化与数学定义一致 |
| [Dimensions](Dimensions.lean) `Extent.exactSize`、`Extent.dead` | 合法尺寸唯一，第 t 代在初始矩形外扩 t 格之外全死 |
| [Lattice](Lattice.lean)、[Regions](Regions.lean)、[Verify](Verify.lean) | 晶格局部邻域的回拉引理，单周期与接缝验证推广到全部未来 |
| [BandVerify](BandVerify.lean)、[BendPatch](BendPatch.lean)、[ForkPatch](ForkPatch.lean) | 增长带及弯折、分叉两种扩展的递推 |
| [Mosaic](Mosaic.lean)、[Guards](Guards.lean) | 递归组合的每一条移动分界，所有相位的分离与人口相加 |
| [PathDecision](PathDecision.lean) `decide_path` | 给定正确的剩余模型和候选平移，参考构造能判定该分量是否按周期移动且永不共用邻域 |
| [Changes](Changes.lean) `chart_same`、`layer_same` | 找到移动坐标系里所有可能改变邻域的时刻，覆盖任意斜率、进入或离开增长带、不同速度部件的相遇 |
| [Contact](Contact.lean) `contact_sound` | 当共用邻域时，证明实际局部更新仍能分解，且活格没有重复计数 |
| [Sweep](Sweep.lean) `check_eq` | 路径与接触检验逐相位推进各部件。等价证明覆盖通过和拒绝，整周期模拟步数从每部件二次降到线性 |
| [ContactDecision](ContactDecision.lean) `decide_contact` | 给定移动部件、速度与已认证的剩余区域，构造有限检验，充要判定周期位移、逐代叠加正确和活格互斥。参考算法没有搜索上限 |
| [Unified](Unified.lean) `check_sound`、`compile_sound`、`file_sound` | 统一的全部棋盘、人口、分相位多项式和正二阶差分 |
| [SearchCache](SearchCache.lean) `testFrom_eq`、[Discover](Discover.lean) `solvePoints_eq` | 权重推导和验证可以共用已经观测的真实棋盘。即使候选起点超出缓存，搜索结果也与重演初态的参考实现相同 |
| [Synthesis](Synthesis.lean) `search_complete`、[Discover](Discover.lean) `auto_sound` | 对给定候选池的相对完备性，以及自动搜索成功时的正确性 |
| [Growth](Growth.lean) `certified` | 对所有足够大的 t 同时给出正的二次下界和有限二次上界 |
| [BitBounds](BitBounds.lean) `populationBound`、`doubled`、`noFixedWidth` | 初态宽高给出任意时刻的人口上界。二次增长时，人口的二进制位数渐近为时间位数的两倍加有界误差，任何固定人口字长最终都不够 |
| [RunIndex](RunIndex.lean) `accept_sound`、`guess_sound`、`Exact.view` | 独立复核或自动搜索得到的查询函数对任意时刻、任意窗口准确 |
| [Export](Export.lean) `exact`、[TermCount](TermCount.lean) `bounded` | 压缩项恰好覆盖活格，无重复。对固定模型，项数有与时间无关的上界 |
| [Dump](Dump.lean) `audit_sound` | 通过审计的压缩文本解码后与 Life 的真实棋盘和人口一致 |

## 有界运动和二次增长反证

[独立的线性搜索](LinearSearch.lean) 在检查点和第 0 代比较整盘快照。从新增格的连通分量估计各批的速度。对移动的源，先排除普通平移组，由剩余格推导可能的位移，再沿位移方向找投影间隙。候选周期、批次大小、投影切割数量和方向数有搜索上限。`Search.exhausted` 的结论仅针对实际枚举的候选。[LinearFound](LinearFound.lean) 从三个初态出发，不读取证书来搜索，再证明每次查询与已核验证书的结果完全相同。可运行 `pwsh -File proof/query.ps1 auto examples/seed9553.txt 4096 18446744073709551616`。

[线性增长证明](LinearModel.lean) 以随发射源移动的坐标系描述所有运动组和历次产生的批次。[LinearSeparation](LinearSeparation.lean) 对两个年龄下标做全称证明。[LinearOrbit](LinearOrbit.lean) 给出一步更新与精确计数。[LinearTiles](LinearTiles.lean) 证明导出记录条数不依赖周期数。[LinearFile](LinearFile.lean) 把验证器连接到实际初态和整盘导出。[LinearIndex](LinearIndex.lean) 证明缓存和直接公式等价。[LinearGrowth](LinearGrowth.lean) 给出人口的线性上下界，排除有界和二次增长。[实例](LinearCases.lean) 逐一验证了单枪、双枪和 9553 的递推公式。用 [批量检查器](../tools/README.md) 可以独立复核随机测试中的有界证书。

[运动组证明](Fleet.lean) 对每个相位和每对速度组检查全部非负周期数的未来邻域。[充要性](FleetDecision.lean) 只针对给定分组的邻域分离。分组本身的搜索仍然可能失败。用 [FleetFile](FleetFile.lean) 验证 SCV12 时从初态重建分组。[FleetGrowth](FleetGrowth.lean) 给出全时间人口上界和排除二次增长的定理。[FleetDump](FleetDump.lean) 支持核对多组带偏移的单次 BLOCK 和逐点 TILE。

~~~powershell
pwsh -File proof/query.ps1 auto examples/same-count.txt 3072 18446744073709551616
pwsh -File proof/query.ps1 replay examples/contact-bad.txt certificates/contact-bad.scv 18446744073709551617
pwsh -File proof/query.ps1 replay examples/late-block.txt certificates/late-block.scv 18446744073709551616
~~~

| 初态 | 通过验证的检查点 | 运动周期 | 检查点后的精确人口 |
|---|---:|---:|---|
| same-count | 3072 | 12 | 1496 |
| contact-bad | 4096 | 24 | 偶数代 1865，奇数代 1870 |
| late-block | 6144 | 12 | 3075 |

具体定理见 [FleetCases](FleetCases.lean) 和 [FleetLimits](FleetLimits.lean)。检查点是成功建立索引的一代，可能还有更早的选择。

## 反例与证明边界

1. [Transient](Transient.lean) 的 `fooledEveryCell` 证明错误模型在前 104 张完整棋盘上都对，第 104 代在 (2,1) 出错。[Late](Late.lean) 证明第 6144 代起人口一直是 3075，排除了统一语言中的所有正二次证书。[InfiniteDelay](InfiniteDelay.lean) 允许初态支撑范围随观察时长变化，证明能把这种错误推迟到任意给定期限以后。
2. [NoChart](NoChart.lean) 和 [NoProjection](NoProjection.lean) 排除任意单晶格。[Gapless](Gapless.lean) 与 [Hull](Hull.lean) 给出内侧滑翔机的几何障碍。`Inside.strict` 同时排除了任意起点、周期及任意层数的旧直线切割。
3. [ContactCases](ContactCases.lean) 的 `noDelay` 证明给定的两部分会无穷多次共用邻域，`independent` 证明这个分解仍对全部未来成立。[ContactTrap](ContactTrap.lean) 的 `noOverlap`、`everyCell` 和 `breaks` 证明只检查活格不重叠也会漏掉新生格。
4. [Placements](Placements.lean) 把 `contact-root` 的五格滑翔机平移 `(i,j)`。在 `i,j ≥ -4` 的整个无限范围内，`classification` 证明两个独立演化的并集始终正确当且仅当 `i+j ≥ 0`。成功时 `samePopulation` 和 `quadratic` 给出逐代相同的人口与二次增长。失败时 `earliest` 给出第一张错误棋盘。和小于等于 −2 时是第 1 代，和为 −1 时横移为奇数则是第 2 代，为偶数则是第 6 代。
5. [Passing](Passing.lean) 证明两艘反向斜飞的滑翔机可以安全错身。在反例 `same-count` 上，`Swap.before`、`Swap.equalCensus` 与 `Swap.twoErrors` 证明前 110 帧的全盘以及下一帧的人口都正确，但下一帧实际多出 (31,87) 和缺少 (32,87)。
6. [Overtake](Overtake.lean) 的 `safeForever`、`quadratic`、`firstError` 和 `arbitrarilyLate` 证明安全追越与任意延迟的碰撞族。两个基础图样仅相差一艘飞船的一格位移。允许初态范围增长时，碰撞前完全相同的帧数没有统一上界。
7. [Beyond](Beyond.lean) 的 `everyUInt64` 证明一个有限初态的预测在全部 64 位时间上逐格正确。`next` 证明第 2⁶⁴ 代在 (9223372036854775835,4611686018427387932) 第一次出错。这个初态的跨度超出 C++ 文件前端的 4096 限制。另有 `Counts.allMultiples`、`Counts.successor`、`Counts.googol` 证明 Spacefiller 2 在 `t=4m, m≥14`、第 2⁶⁴ 代与第 10¹⁰⁰ 代的精确人口。[DecimalTime](DecimalTime.lean) 证明任意 `k,m ≥ 0` 的第 `10^(k+2)+4m` 代精确人口，也证明任意 `n ≥ 5` 的第 `10^n` 和 `10^n+4` 代人口的十进制位数、前两位与末三位。
8. [Standoff](Standoff.lean) 的 `firstMismatch` 允许任意背景，初态中每个背景活格的纵坐标只需满足 `y ≥ 200 + 6k`。把两艘飞船分别演化再与背景合并的错误预测在第 `113 + 4k` 代第一次出错。`afterHorizon` 把背景实例化为平移后的 p90 rake factory，证明第 2113 代漏掉了 (1120,49)。
9. [Tilted](Tilted.lean) 从点集构造生成器的两个输入，证明负例首次出错的时间、正例的逐格正确性和第 2⁶⁴ 代人口。正例 `everyCycle` 给出第 `1624+180n` 代的精确人口 `7943+1097n+90·n(n−1)/2`。两层的相对斜率分别为 0、1。
10. [NoLayers](NoLayers.lean) 的 `Diverging.minimal` 和 `twoSuffice` 证明该例在现有语言中最少需要两个增长区域。[FourCuts](FourCuts.lean) 的 `noFirst` 针对指定的四个部件，证明它们不能逐个剥离。
11. [Files](Files.lean) 对调两份同人口、同项数的真实整盘文件，验证原配通过、错配拒绝。位移篡改、重复几何项和错误时间也有拒绝测试。

通用证明的 `#print axioms` 输出仅包含 Lean 的标准逻辑公理或其子集。具体实例的有限计算另有 `native_decide` 依赖。数学模型使用 `Nat` 和 `Int`，没有形式化验证 C++ 的源码、定宽运算、内存分配、并发或命令行 I/O。定理没有宣称所有有限初态都可由当前语言表示。历史版本的线性表示下界见 [HISTORICAL.md](HISTORICAL.md)。
