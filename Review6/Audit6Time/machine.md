# TCS-7377、显式子程序和有限时钟

核对 [原稿 model.md](../Round6/model.md)。第 1–2 节是原文和源码审查，第 3–4 节给独立可替换的证明。

## 1　精确题面

按 [固定提交的 RealPrograms.lean 第 88–94 行](https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/RealPrograms.lean#L88-L94)，先存在一个有限指令表 $P$ 和实数 $D,C>0$，再对所有 $n\ge1$、全部 $r,b:\mathrm{Fin}\ n\to\mathbb R^2$。令 $t=\lfloor Cn^{2-D}\rfloor$。每条长 $t$ 的布尔带必须返回 some，按全体带计，至少 $2/3$ 的结果是一个真最优置换的编号表。最优置换的存在量词在带内，不要求各带输出同一个。失败带也输出置换是原稿额外保证。

* [Optimization 第 11–15 行](https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/Optimization.lean#L11-L15) 的点积、实平方根及向量差给出欧氏距离，目标为距离总和。没有互异、一般位置、整数输入或间距约束。
* [Models 第 10、58–59 行](https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/Models.lean#L58-L59) 定义均匀有限比例，带是从 Fin t 到 Bool 的函数。样本总数为 $2^t$。
* [rlist](https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/RealPrograms.lean#L62) 先标签后坐标。实表 $0$ 位是 $n$，红点 $i$ 从 $1+2i$ 起，蓝点 $j$ 从 $1+2n+2j$ 起。每次取两格，末格为 $4n$。索引寄存器 0 初始也有 $n$，无需从实数还原整数。输出按红号递增逐个发射零起蓝号的实数，halt 会把内部逆序表翻回。
* 真正调用的是 [ArithmeticMachine.compute](https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/ArithmeticMachine.lean#L149-L154)。同一题面文件前半的 rrun、自然数上限以及把 coin 放进整数格的规则在此不适用。

| [解释器源码](https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/ArithmeticMachine.lean) | 结论及模拟要求 |
|---|---|
| 64–71、149–154 | ordinary 返回无字宽上限。全程序即使未执行的 literal 也须有理。显式程序可取零、一、二分之一及有理多项式系数。预算常数和阈值可硬编码为整数。 |
| 83–109 | 零燃料立即 none，halt 也要一步。实数四则、非负 sqrt、严格小于。除法先判零，根号先判负。两向比较恢复相等。coin 写实格 0 或 1，比较 $1/2$ 后走整数赋值分支。 |
| 110–126 | 有符号索引加减乘、非零商余、索引比较、转实、索引与实数各自间接读写。地址须非负，input 还须在输入表内。ordinary 没有 indexBit。对非负整数的正分母商就是所需下取整。 |
| 127–147 | 不使用磁带、外部样本或任何实转整。可用 jump 和两种比较实现循环、子程序返回分派及守卫。emit 写输出，需推迟到最终选择之后。 |

固定有理指数 $a/b>0$ 的预算与采样阈值可用倍增后整数二分找满足 $u^b\ge n^a$ 的最小整数 $u$，每次只需固定次乘法。对数上取整也用倍增。精确实和、价格和距离的大小及最小非零间隔都不进入费用。这里没有位复杂度或有界字长结论。

## 2　Matoya 的输入、输出和成本

[Matoya v1 定理 1，页 1](https://hexagonmath.org/pdf/2612.06996v1#page=1) 给每个固定 $\eta>0$ 一个确定程序，任意实权、两侧大小及 $m$ 个带唯一号的边记录，允许负价、并列与平行边。计费 $O_\eta(1+m^{1+\eta})$。第一项为两侧全覆盖的最小费用匹配或不可行判定，第二项为不限基数最大权匹配。定理没有承诺给出一组完美匹配对偶价。程序执行两项输出的时间已全计入，归约只消费第一项。页 2 式 (1) 的固定 $k\ge3,\ 4k\eta\ge1$ 也允许 $\eta=1/512,\ k=128$。常数很大不妨碍存在量词。

[论文 §2.1，页 4–5](https://hexagonmath.org/pdf/2612.06996v1#page=4) 的费用按引用、标量、控制和单格访问计。原稿移植是否成立需要查实际语言。固定 [代码提交 1c6e419](https://github.com/tomabou/weighted_bipartite_matching_near_linear/tree/1c6e41980bf1ffa188b5c19cb06f74e883855f9b) 并对应以下接口。

* [Problem.lean 第 21–72 行](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/Problem.lean#L21) 的 Instance 要求编号互异及端点在界内，$m$ 是列表长度。Perfect 对输入子表约束两侧无重复并覆盖全部，费用是原记录权之和。边顺序无关。扩展图按建表次序发唯一号，解码以数组把边号翻回端口记录。
* [主定理第 312–339 行](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/BinaryNear/Main.lean#L312) 在量化任意实实例前固定计划与常数。[observe](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/Driver/Spec.lean#L13) 的值与时间来自同一次 run，任意初始工作区一致。唯一性修饰实际运行结果，允许数学上的多个最优解。后半有理数据位长结论不用于本题。
* [纯指令及计费](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/Code.lean#L38) 的基本实常数零、一。自然数减用先判后截断，整数与实数除零均走返回零的分支。布尔、比较及传引用均只需固定步。pair、list、BinaryCell、option、sum 和环境扩展用定长标签和子引用，不递归复制。head、tail、parts、case 各只查看一层。空表尾仍为空。类型下标的数学函数在执行时不求值。
* [带状态指令](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/RAM/Code.lean#L48) 只聚焦静态工作区分量及单格读写。实际 [Near.Memory](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/Near/Free.lean#L14) 展开成三张表，依次为可选编号、原边记录和并行边桶。见 [Driver.Memory](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/Driver/Free.lean#L10)、[Map](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/Mirror/Number.lean#L8)、[Originals](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/Mirror/Projection.lean#L8) 和 [Buckets](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/Parallel/Basic.lean#L19)。各用固定地址余类 $Ki+j$，堆、输入副本、代际标志等用不同余类。初值可选 none 或全零边的共享引用。每次切换实例只需换代号，未写本代的读取给默认值。单调堆分配与调用编号都用 ordinary 索引。
* **模拟归纳。** 对固定计划的有限语法树，原子用上述常数块。pair、seq、bind、branch、case 和左右聚焦在实际求值子项外只需固定次引用、分支及保存。scan 逐个表头前进，loop 对实际执行的迭代减计数并检查退出标签，零燃料按源语义返回继续标签。源 runScan、runLoop 对每次迭代另有至少六的收费，终止也收费。由语法归纳和迭代次数归纳，取所有固定块开销与源收费比的最大常数，模拟不超过常数乘 $1+\mathrm{time}$。各静态嵌套层可用独立固定寄存器，动态记录在堆上。不支付未执行的循环次数，也不能把列表深拷贝视作一次。输入编成边表、返回结果读回另加 $O(M)$。这里 $M$ 含顶点，故可安全放宽 $m\le M$。

[本次 types.log](types.log) 来自缓存对象的类型和指令打印。[本次 replay.log](replay.log) 是用作者的 [Replay.lean](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/Tools/Replay.lean) 直接调用 Lean 4.24.0 的结果，19,596 个项目声明重新交给内核，主定理依赖 664 模块中 15,439 个声明，公理仅 propext、Classical.choice、Quot.sound。该检查以外部依赖为底座，检查缓存对象声明。另有 [来源记录](sources.json) 逐字节核过公开清单和本地 739 项。未做清洁重建，不能据此断言每个缓存对象都由所见源码生成。这里的指令模拟仍为手证。

## 3　独立补证　把前缀时钟证明化为两个坏事件

[原稿第 20–30 行](../Round6/model.md) 采用参考执行加中止前缀的期望。其拒绝采样说法在先给完整独立离散抽取、再按时钟截断的解释下成立。若先条件于“时钟内做完”再用未条件化的几何分布，推理就不适用。以下替代证明直接回避该条件化，不需修改算法。

**逻辑流。** 在分析中给逻辑抽样、装路排列等使用独立位，几何用另一独立流。固定前者，理想程序由确定的真最近对和平手规则驱动，操作序列几乎处处有限。多张几何图的内部遍历顺序不得外泄到逻辑选择，其他并列都按固定编号打破。设 $U$ 为完整序列上的外部操作数，$Y$ 为非几何实际成本，包含逻辑拒绝的全部读位、所有失败样本和装路重试、输入与最终静态证书。置

$$
X=Y+A(1+U)L^c,\qquad L=\lceil\log_2(2n)\rceil .
$$

取足够大固定 $A,c$，例如将 [动态上界](dynamic.md) 的幂再放宽。$X$ 是分析量，理想的真几何回答不用实机暴扫。对于逻辑上的长度 $r\ge2$ 区间，每次读 $\lceil\log_2 r\rceil$ 位，拒绝概率小于 $1/2$，期望尝试小于 2，单元素无须随机位。逻辑区间大小多项式有界。由 [总账](cost.md) 得逐输入 $\mathbb E X\le K n^p$，$K$ 不依赖坐标。此期望利用完整逻辑流，不条件于任何几何成功。

**几何流。** 在实际时钟内，分别将尺度开头、静态图启动、几何区间请求各计至少一步。用虚拟延续为本次请求或本尺度预留完整的新随机选择。令 $G$ 为以下两类事件的并集。

1. 某次已启动的随机图超长，或某已启动尺度的完整样本未覆盖某原位置。
2. 某次已启动的几何区间请求前 $L^2$ 次全部拒绝。单次条件概率至多 $2^{-L^2}$。

第二条只用于分析，实际程序仍可一直尝试到时钟到期。第一个界在尺度开始前算，第二个在请求开始前算。对每一个编号至多 $n^3$ 的启动，按实际到达历史条件化，对相应新随机选择用原始分布。不要求先前“未发生不可观测坏事件”成为可判定条件。停止在首次故障也可，只向完好的参考前缀发起新请求。即使时钟截在一份样本中央，用其尚未使用的独立延续并界仍有效。对足够大 $n$，

$$
\Pr(G)\le n^{O(1)}(e^{-2L^2}+2^{-L^2})<1/12 .
$$

理由是预算指数小于三，每类启动总次数都小于 $n^3$。对尺度用 $J=L^2$ 份的联合覆盖估计，不能把“某位置低于第 $k$ 名”的单张事件当作坏事件。用于计数的候选片由常数个场址确定。若已出错后结构变乱，直接只考虑首次错前的适格启动，后续均归入同一失败。可在分析中对每次尺度预分离独立随机流，已揭示的尺度再用新流，不用全局带上的未来实机下标作条件。

**路径比较。** 在 $G^c$ 上，直到实际时钟停，已返回的几何答案与参考序列一致。每个区间抽取至多 $L^2$ 次，每次 $O(L)$ 步。动态工作可按已经启动的外部操作前缀确定性支付，含半次更新。也可以补完当前操作至下一个外部边界，用完整操作的预算为已做前缀付费。前一种论证直接使用 [动态第 4 节](dynamic.md)。因此若 $X<B$ 又无事故，就不可能走满 $B$ 步仍未通过验收。守卫在好路径不会触发。于是

$$
\Pr(\text{未在预算内通过})\le\Pr(G)+\Pr(X\ge B)
\le 1/12+Kn^p/B\le1/6
$$

取 $B=K_0\lceil n^p\rceil,\ K_0\ge12K$，或取同系数的更大指数 $29/16$（限时例）。尝试计数单位为已编译、含守卫而未加计时包装的单条指令。若在几何故障后照样得到好证书，只增加成功概率。任意小规模例外可先固定整数 $n_0$，一律由精确全表匈牙利处理。不依赖价差大小，有限规模的操作数可统一吸收进常数。

## 4　终止、安全和有限带

**安全性。** 给每条模拟指令前插入固定步计时与退出判断，独立保留预算寄存器。对索引地址、表代号、空记录、输入范围、零分母和根号的负参数先分支。未定义情形进入整次拒绝。所有动态控制都分派到固定合法标签。只对合法扩展实例启动 S，故障后即使其数据不适格，原语仍受同样的定义域守卫和硬时钟限制。原输入、预算与验收的存储和读写路径独立。候选须按格式读够 $n$ 个整数和 $2n$ 个实数，重新核置换、真紧性、全量可行性。任何时候中断都不能提前 emit 或触发解释器 none。新尝试换代或分区，不把无限地址表当作可免费清空。

**无限新鲜位下的期望算法。** 一次尝试至多 $O(B)$ 步，成功率至少 $5/6$。失败换新流，达到第 $j$ 次尝试的概率至多 $6^{1-j}$，故期望次数至多 $6/5$，几乎必停。通过确定性验收才输出，因此零错误。此保证解释的是不预限全部尝试次数的算法，不能单凭它满足题库有限燃料的逐带终止要求。

**题面程序。** 固定 $u=29/16$，$B=K_0\lceil n^u\rceil$。计算预算本身用 $O(1+\log n)$ 步。只尝试一次，超时或拒绝即选恒等置换，统一经 toReal、emit 各 $n$ 次及循环控制，再 halt。设包装每步至多 $a$ 条，输入、预算、最终输出及小规模分支由 $b n^u$ 统一上界。实际步数至多 $(2aK_0+b)n^u$。选整数 $C\ge2aK_0+b+1$ 足以覆盖向下取整，不需要程序读取解释器的剩余燃料。$D=2-u=3/16$。任意有理 $0<D<1/5$ 同理，先把理想损耗选得严格小于 $1/5-D$。

**从位流到带计数。** 第 $j$ 次 coin 读取时的 elapsed 由此前位前缀决定，严格递增且小于 $t$。在长度 $t$ 的带上，一个可发生的 $j$ 位读取前缀只固定了 $j$ 个不同位置，有 $2^{t-j}$ 个扩展。停止的各条读取记录互斥，各获概率 $2^{-j}$。按请求交错逻辑流和几何流也具有同样分布。给未完成的随机选择安排虚拟独立延续仅用于上界，实机不访问带外位。因此一次按时验收的比例至少 $5/6$，回退偶然最优还可增加比例，逐带皆返回 some，符合题面 $2/3$ 下限。
