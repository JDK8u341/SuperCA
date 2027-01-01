# 旧版线性 Frame 的表示下界

以下记录针对引入二维区域前的版本。当前编译器已能压缩同一初态，证明里的旧模型仍然独立保留。

**结论**　在旧版 Frame 的表示及默认 512 MiB 索引预算下，不能保证覆盖全部 64 × 64 初态和全部 uint64_t 时间。见 [Counterexample.lean](Counterexample.lean) 中的 Space.notUniversal。

这是一个具体初态的下界。它没有排除其他压缩表示、其他编译器或允许更大索引的方案。事实上 [Space.lean](Space.lean) 中的 shape 已经给出了该反例的单格查询公式。

## 复验

只需 Lean 4.36.0，使用 Lean 自带的 Init。无需 Mathlib、第三方求解器或 Python。在项目的 proof 目录用 PowerShell 运行

~~~powershell
.\check.ps1
~~~

其他平台可在此目录中运行

~~~sh
export LEAN_PATH="$PWD"
for name in Space Lines Induction Counterexample Jump
do
  lean -DwarningAsError=true -o "$name.olean" "$PWD/$name.lean" || exit 1
done
~~~

脚本按依赖顺序从源文件构建，最后输出各主定理的公理依赖。Space.checked 用 native_decide 验证有限个布尔等式，需要信任 Lean 的本机计算机制。Space.fromFiniteCheck 单独证明从这个布尔检查到结论的蕴含，只依赖 propext、Classical.choice、Quot.sound。没有手写公理、跳过的证明或外部求解器结论。make_witness.py 可以重新生成两份候选表，表中每一个用于证明的局部转移都在 Lean 中核验。

## 具体初态与无限演化

[spacefiller2-64.txt](spacefiller2-64.txt) 来自 Tim Coe 的 [Spacefiller 2](https://conwaylife.com/wiki/Spacefiller_2)。把 25 × 35 的 187 个活格图案放到 64 × 64 棋盘，原图左上角为 (20,15)。Lean 以文件中的 (32,32) 为原点，相对坐标的初始范围为 [−32,31]²。

Space.step 在整数平面上按八邻居 B3/S23 计算。Space.run 是逐代应用 step。对任何 t ≥ 64，记

    d = |x| + |y| − 2⌊t/4⌋。

当 d ≤ 0，格子存活当且仅当 x 为偶数。当 d > 26，格子死亡。中间的边界由时间相位 t mod 4、d 和保留符号与奇偶性的截短坐标决定。

[Induction.lean](Induction.lean) 的 Space.allTimes 证明该公式连同前缀表在所有时刻、所有坐标都等于真实演化。有限部分验证 [−62,62]² 中的初态以及 t = 0 至 67 的每一次转移，区域外另证为死。归纳时，若中心的某个坐标绝对值至少 15，把整个邻域沿该轴向内平移 2 格，同时回退 4 代。九个输入和输出的边界参数均保持不变。若两个坐标绝对值都小于 15，整个邻域都已在内部条纹区。这就把所有未来转移归约到有限检查。

## 为什么旧版 Frame 不够

[Lines.lean](Lines.lean) 证明一条直线最多覆盖抛物线 (2z,z²) 上的两个不同点。取

    m = 2³¹，t = 2⁶⁴ − 1，−m ≤ z ≤ m。

这些 2m+1 个点全是活格，因为横坐标为偶数，又有

    |2z| + z² ≤ 2m + m² ≤ 2⌊t/4⌋。

因此哪怕允许直线覆盖多余的死格，m 条直线也不够。对于无界时间，Space.noFixedLineBound 进一步证明任何固定的直线条数都不够。

### 与 C++ 的对应范围

数学模型使用单点列表和任意起点、位移、重复次数的等差点列。单点和每条等差点列都各自包含在一条直线中。在 life64.cpp 的 Frame 中，平移后的 Plane 由 Word 组成，每个 Word 最多装 64 个单点。每个活跃的重复模板 Pt 对应一条等差点列。多个流分别计入。对正式 compile 路径，单帧引用的这些存储均计入索引。当前 Windows 64 位构建中实测 sizeof(Word) = 16，sizeof(Pt) = 8。忽略哈希表、非当前相位和其余开销，只会放宽表示能力。

令 W、P 分别为当前相位的 Word 和重复模板点数。Lean 中 Frame.packed 和 Frame.cost 使用上述容量及字节数，推出

    直线数 ≤ 64W + P ≤ 4(16W + 8P) ≤ 4 × 512 × 2²⁰ = 2³¹。

C++ 到上述模型的映射是源码层面的论证。Lean 没有验证 C++ 编译器、ABI、内存分配或所有实现分支。不能把这一定理读成对任意实现的下界。

用当时的 Windows 版本另行实测，可在包含 superca.exe 和初态文件的目录执行

~~~powershell
.\superca.exe info file:spacefiller2-64.txt 50000 0 64 128 1000 18446744073709551615
~~~

当时的版本最后保存第 1881 代，索引为 536,549,312 字节，最大时间返回 UNKNOWN。该实测不参与 Lean 证明。

## 成功跳时的条件

[Jump.lean](Jump.lean) 的 Jump.independent 证明，当每个 3 × 3 邻域至多看到一个非空部分时，分开演化后求并与合并演化得到相同结果。Jump.jump64 证明在轮长为正且至少逐轮翻倍、起点正确、轮内单步和跨轮单步均正确的条件下，最多跳过 64 轮即可精确查询任意 uint64_t 时间。该定理使用数学整数，没有形式化验证 C++ 检查器一定建立了这些前提。
