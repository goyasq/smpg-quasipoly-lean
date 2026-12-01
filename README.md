# Lean 形式化：随机均值博弈的确定性准多项式算法（正确性全文 + 调用次数的准多项式界）

论文：*Turn-Based Stochastic Mean-Payoff Games in Deterministic Quasipolynomial Time*（OpenAI，2026-10-05，openai/math 仓库 preprints/Turn-Based-Stochastic-Mean-Payoff-Games-in-Deterministic-Quasipolynomial-Time-October-5-2026）。

2026-11-26 用 AI（Claude）完成形式化，2026-12-01 补齐 Lemma 3.3、3.4 的具体次数和 Theorem 2.1 的三个中间结论。代码由 Lean 编译器逐步检查；陈述与论文是否对应也是 AI 对照的，**还没有数学背景的人逐条核对过**。Lean 4.37.0-rc1 + Mathlib（见 `lean-toolchain`、`lake-manifest.json`）。

**English summary.** A Lean 4 + Mathlib formalization of the correctness of the paper's algorithm (Sections 2–4, including the literal value definition over behavioural strategies: `Game.theorem11_literal`) and of the quasipolynomial bound on the number of calls of Procedure L (`Game.theorem11_combined`, `calls_quasipoly`). All theorems depend only on `propext`, `Classical.choice`, `Quot.sound`; no `sorry` (see `axioms_report.txt`). Not formalized: the bit cost of each call / Turing-machine model (second half of §4.3). Written with AI assistance. Statement-to-paper correspondence was checked by AI only and has **not yet been reviewed by a mathematician**.

## 复现

```
lake exe cache get
lake build
lake env lean LeanSmpg20261126/AxiomsCheck.lean   # 打印每条定理依赖的公理
```

`axioms_report.txt` 是最近一次的输出：全部定理只依赖 `propext, Classical.choice, Quot.sound`，全仓库没有 `sorry`。

## 文件与论文对应

| 文件 | 内容 |
|---|---|
| `Section3Basic.lean` | (3.1) 设定 `DiscMap`；Definition 3.1；Lemma 3.3（`comparison`, `box_iteration`）；Lemma 3.6（`lemma36_plus`）；(3.19)/(3.20) 算术 `reweight_lt_one` |
| `Section24Arith.lean` | §2.1 多项式符号 `poly_sign`；(3.10) 与 Lemma 3.5 的秩 `B_decreases`；(4.10)–(4.11) `final_rule`；Lemma 4.2 单步 `shrink_step` |
| `Lemma37.lean` | Lemma 3.6 负号情形 `lemma36_minus`；Lemma 3.7（`peak_step`, `downward_pass_plus`, `eq315`） |
| `Lemma38.lean` | Lemma 3.8（`zpeak_step`, `upward_pass_minus`, `eq317_of_eq315`, `eq318`） |
| `Theorem32Step.lean` | Theorem 3.2 归纳步 `induction_step`（§3.5） |
| `BaseCases.lean` | Step 1、2 基础情形 `mass_base`, `width_base_general` |
| `Theorem32.lean` | Procedure L 写成归纳谓词 `LRun`；Theorem 3.2 正确性 `theorem32` |
| `Termination.lean` | 终止性 `exists_run`；`theorem32_complete`（存在 + 正确） |
| `Lemma41.lean` | Lemma 4.1 `lemma41` |
| `Sec4.lean` | §4.2 缩盒循环 `Shrink`、Lemma 4.2 `lemma42`、终止 `shrink_exists`、(4.9)–(4.11) `final_decision` |
| `Theorem11.lean` | Theorem 1.1 正确性（以第 2 节的 (2.6) 和值间隙为前提）`theorem11_correct` |
| `GameOp.lean` | 博弈模型与折扣算子 `f_u`（2.2），满足 (3.1)（`Game.toDiscMap`, `Game.scaled`）；Banach 不动点 `DiscMap.exists_fixed` |
| `Sec2Coef.lean` | 系数范数 `cn`、(2.9) `eq29` |
| `Sec2Blackwell.lean` | (2.11)–(2.12) 与值间隙 `blackwell_poly` |
| `Sec2Pair.lean` | 位置策略对的克莱姆表示 (2.8) `PairData.cramer_fixed`；符号稳定 `ev_same_sign` |
| `Sec2Expand.lean` | 二阶展开 (2.4) `expand2`；系数提取 `coeffs_zero`, `coeffs_le` |
| `Sec2Game.lean` | Theorem 2.1 确定性部分 `Game.thm21_det`；带 ψ 与 (2.13)–(2.15) 的 `Game.thm21_ext` |
| `Lemma22.lean` | Lemma 2.2 `lemma22` |
| `Lemma23.lean` | Lemma 2.3 `lemma23`（按论文原证明） |
| `Pathwise.lean` | Theorem 2.1 收尾的路径论证（(2.16)–(2.17)）`pathwise_guarantee` |
| `Value.lean` | 对局 `Game.Play`；Theorem 2.1“G 就是值”（两个方向）`Game.value_eq_G` |
| `Theorem11Full.lean` | 算法端到端：输出 = {G ≥ 0} `Game.theorem11_full` |
| `Expectation.lean` | 论文 (2.5) 字面形式：从起点 i 出发，Max 保证 E[liminf] ≥ G_i，Min 保证 E[liminf] ≤ G_i（`Game.value_literal`） |
| `Pathwise2.lean`, `Value2.lean` | 同上，但对局条件只要求几乎处处（`Game.Play2`、`value_eq_G2`） |
| `PlayExists.lean` | 用 Ionescu–Tulcea（`Kernel.traj`）构造位置策略对的对局 `Game.play_exists` |
| `ValueExact.lean` | `value_literal2`；**非空洞**：双方按 σ 走时 E[MP] = G_i（`Game.value_exact`） |
| `Complexity.lean` | Lemma 3.4 推进长度 `down_pass_length`（≤512n）、`up_pass_length`（≤1024n）；递推界 `callF_rec`、`calls_bound` |
| `CallCount.lean` | 带计数的 Procedure L `LRunN`（`toLRun`）；调用总数 `LRunN.calls`；`Bv_uniform_le` |
| `TotalCalls.lean` | 整个算法的调用总数 `ShrinkN.total_calls` ≤ 128·d₀·(d₀+1)(1+(d₀+1)(1536n+3))^{6(log₂n+1)} |
| `MainTheorem.lean` | 总定理 `Game.main_theorem`：G 是值，且算法对任何博弈都结束、输出恰好是 {G ≥ 0} |
| `PlayGeneral.lean` | 任意（依赖历史、可随机的）策略对的对局构造 `legal_play`；位置策略的跟随 `positional_follow` |
| `Behavioral.lean` | 行为策略 `Strat`、策略对诱导的测度 `prof`、论文原样的值 `val = sup_σ inf_τ E[liminf]`；`Game.val_eq_G`：val = G |
| `FinalTheorem.lean` | **Theorem 1.1 正确性字面版** `Game.theorem11_literal`：用论文常数运行缩盒循环，运行存在，且输出 A'_i ≥ −8K ⇔ val(i) ≥ 0 |
| `Theorem11Combined.lean` | **Theorem 1.1 合成一句** `Game.theorem11_combined`：计数版缩盒循环有运行；每个运行输出 = {val ≥ 0}，且调用 L 不超过 2^{12k²+68k+7} 次 |
| `Quasipoly.lean` | 调用次数 ≤ 2^{12k²+68k+7}，k = log₂(d₀+n+2)+1（`quasi_bound`, `calls_quasipoly`）；输入长度 L 下 d₀ = 8L²+4L+19 足够（`d0_bound`）——即 2^{O((log L)²)} |
| `Mechanics.lean` | **Lemma 3.3 完整版** `lemma33`：比较原理 + 最多 nD+1 次求值就停 + y ≤ t* ≤ z；**Lemma 3.4** 的子盒都在父盒里且宽度形式合法 `child_boxes`、宽度基础情形最多 522240n+1 次求值 `width_base_evals`（两轮推进 ≤512n、≤1024n 见 `down_pass_length`/`up_pass_length`） |
| `Sec2Full.lean` | **Theorem 2.1 完整版** `Game.thm21_full`：在 `thm21_ext` 基础上补出 v(u) = G + uψ + O(u²)、σ* 在整个 (0, 1/(2H)] 上取到极值、G_i 是分母绝对值 ≤ A0 的有理数 |
| `ExistsRunN.lean` | 计数版运行存在 `exists_runN'`、`shrinkN_exists`；`total_calls_exists`（调用次数上界对真实存在的运行成立） |

## 没有形式化的部分

- 每次调用的位运算开销、位长与图灵机模型（§4.3 后半）。调用总次数已形式化（`TotalCalls.lean`）。

## 建模约定

- 非基础调用的盒子宽度 `D = 4096 e`（对应 d ≥ 12），`M = 512e`，`P = 128e`，`q = 32e`，`p = e`。
- 标签 `Bool`，`true = +`。
- 一般宽度的声明边距 `D/32` 写成不含除法的 `32 y ≥ 32(A+D) − D`、`32 z ≤ 32A + D`。
- 两轮推进是任意满足更新规则、在某步“更新后不变”的序列；子调用只要求满足 Theorem 3.2 的保证（比真实算法更一般）。
