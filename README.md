# Lean 形式化：随机均值博弈的确定性准多项式算法（正确性部分全文）

论文：*Turn-Based Stochastic Mean-Payoff Games in Deterministic Quasipolynomial Time*（OpenAI，2026-10-05，openai/math 仓库 preprints/Turn-Based-Stochastic-Mean-Payoff-Games-in-Deterministic-Quasipolynomial-Time-October-5-2026）。

2026-11-26 夜间自动完成（非人工）。Lean 4.37.0-rc1 + Mathlib（见 `lean-toolchain`、`lake-manifest.json`）。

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
| `MainTheorem.lean` | **总定理** `Game.main_theorem`：G 是值，且算法对任何博弈都结束、输出恰好是 {G ≥ 0} |

## 没有形式化的部分

- 第 4.3 节运行时间（节点计数、位长、图灵机模型），即 Theorem 1.1 的“准多项式时间”。
- “任何一对行为策略都会产生一个满足 `Game.Play` 的随机过程”（Ionescu–Tulcea，Mathlib 有）。
- （已补：`Game.value_literal` 给出论文字面形式 E[liminf 平均] ≥ G_i 和 ≤ G_i。）

## 建模约定

- 非基础调用的盒子宽度 `D = 4096 e`（对应 d ≥ 12），`M = 512e`，`P = 128e`，`q = 32e`，`p = e`。
- 标签 `Bool`，`true = +`。
- 一般宽度的声明边距 `D/32` 写成不含除法的 `32 y ≥ 32(A+D) − D`、`32 z ≤ 32A + D`。
- 两轮推进是任意满足更新规则、在某步“更新后不变”的序列；子调用只要求满足 Theorem 3.2 的保证（比真实算法更一般）。
