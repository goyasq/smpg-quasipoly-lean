import LeanSmpg20261126.Sec2Pair

/-!
# Theorem 2.1, deterministic part: discounted values, the gain `G`, error and gap

For a game with integer rewards `|w| ≤ W` and chance probabilities `p = qz / Q` (`qz` integer),
let `v(u)` be the fixed point of the discounted operator `f_u`. Then there is a vector `G` with
`|G_i| ≤ W`, `G_i = 0 ∨ |G_i| ≥ 1/A0`, and `|v_i(u) - G_i| ≤ 2 H u` for every
`0 < u ≤ 1/(2H)`, where `A0 = n! (Q(3+W))^n` and `H ≥ (W+4) A0` (eq. (2.1), (2.6), (2.12)).
The identification `G_i = val(i)` (Lemmas 2.2–2.3, a probabilistic argument) is not formalized.
-/

open Polynomial Finset

namespace SMPG

variable {n : ℕ}

namespace Game

/-- integer edge weights of a positional choice `σ` -/
def wgt (G : Game n) (Q : ℤ) (qz : (i : Fin n) → Fin (G.deg i) → ℤ)
    (σ : (i : Fin n) → Fin (G.deg i)) (i : Fin n) (e : Fin (G.deg i)) : ℤ :=
  if G.kind i = 2 then qz i e else if e = σ i then Q else 0

/-- the pair data of a positional choice -/
noncomputable def pair (G : Game n) (Q : ℤ) (hQ : 0 < Q) (qz : (i : Fin n) → Fin (G.deg i) → ℤ)
    (hq0 : ∀ i e, 0 ≤ qz i e) (hqsum : ∀ i, G.kind i = 2 → ∑ e, qz i e = Q)
    (σ : (i : Fin n) → Fin (G.deg i)) : PairData n where
  Q := Q
  Qpos := hQ
  Pz := fun i j => ∑ e, if G.tgt i e = j then G.wgt Q qz σ i e else 0
  rz := fun i => ∑ e, G.wgt Q qz σ i e * G.w i e
  P0 := fun i j => sum_nonneg (fun e _ => by
    unfold wgt; split_ifs <;> first | exact hq0 i e | exact hQ.le | exact le_refl 0)
  Prow := fun i => by
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, if_true]
    unfold wgt
    by_cases hk : G.kind i = 2
    · simp only [hk, if_true]; exact hqsum i hk
    · simp only [hk, if_false, sum_ite_eq', mem_univ, if_true]

theorem wgt_sum (G : Game n) (Q : ℤ) (qz : (i : Fin n) → Fin (G.deg i) → ℤ)
    (hqsum : ∀ i, G.kind i = 2 → ∑ e, qz i e = Q) (σ : (i : Fin n) → Fin (G.deg i)) (i : Fin n) :
    ∑ e, G.wgt Q qz σ i e = Q := by
  unfold wgt
  by_cases hk : G.kind i = 2
  · simp only [hk, if_true]; exact hqsum i hk
  · simp only [hk, if_false, sum_ite_eq', mem_univ, if_true]

/-- the pair map is the weighted average of the edge values -/
theorem pair_g (G : Game n) (Q : ℤ) (hQ : 0 < Q) (qz : (i : Fin n) → Fin (G.deg i) → ℤ)
    (hq0 : ∀ i e, 0 ≤ qz i e) (hqsum : ∀ i, G.kind i = 2 → ∑ e, qz i e = Q)
    (σ : (i : Fin n) → Fin (G.deg i)) (u : ℝ) (t : Fin n → ℝ) (i : Fin n) :
    (G.pair Q hQ qz hq0 hqsum σ).g u t i
      = ∑ e, ((G.wgt Q qz σ i e : ℝ) / Q) * G.ev u t i e := by
  unfold PairData.g pair Game.ev
  simp only
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hs : ∑ j, ((∑ e, if G.tgt i e = j then G.wgt Q qz σ i e else 0 : ℤ) : ℝ) * t j
      = ∑ e, (G.wgt Q qz σ i e : ℝ) * t (G.tgt i e) := by
    push_cast
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro e _
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq]
    simp
  rw [hs]
  push_cast
  rw [div_eq_iff hQR, sum_mul]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro e _
  field_simp




/-- fixed points of a pair map are bounded by `W` -/
theorem pair_fixed_bound (d : PairData n) (W : ℤ) (hr : ∀ i, |d.rz i| ≤ d.Q * W) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (x : Fin n → ℝ) (hx : d.g u x = x) : ∀ i, |x i| ≤ W := by
  intro i0
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j => |x j|) ⟨i0, mem_univ _⟩
  have hQR : (0 : ℝ) < d.Q := by exact_mod_cast d.Qpos
  have hxi := congrFun hx i
  unfold PairData.g at hxi
  have hsum : |∑ j, (d.Pz i j : ℝ) * x j| ≤ d.Q * |x i| := by
    calc |∑ j, (d.Pz i j : ℝ) * x j| ≤ ∑ j, |(d.Pz i j : ℝ) * x j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (d.Pz i j : ℝ) * |x i| := by
          apply sum_le_sum; intro j _
          rw [abs_mul, abs_of_nonneg (by exact_mod_cast d.P0 i j)]
          exact mul_le_mul_of_nonneg_left (hi j (mem_univ _)) (by exact_mod_cast d.P0 i j)
      _ = d.Q * |x i| := by rw [← sum_mul]; congr 1; exact_mod_cast d.Prow i
  have hrz : |(d.rz i : ℝ)| ≤ d.Q * W := by exact_mod_cast hr i
  have hnum : |u * d.rz i + (1 - u) * ∑ j, (d.Pz i j : ℝ) * x j|
      ≤ u * (d.Q * W) + (1 - u) * (d.Q * |x i|) := by
    calc |u * d.rz i + (1 - u) * ∑ j, (d.Pz i j : ℝ) * x j|
        ≤ |u * d.rz i| + |(1 - u) * ∑ j, (d.Pz i j : ℝ) * x j| := abs_add_le _ _
      _ = u * |(d.rz i : ℝ)| + (1 - u) * |∑ j, (d.Pz i j : ℝ) * x j| := by
          rw [abs_mul, abs_mul, abs_of_pos hu0, abs_of_pos (by linarith : (0 : ℝ) < 1 - u)]
      _ ≤ u * (d.Q * W) + (1 - u) * (d.Q * |x i|) := by gcongr
  have hxQ : |x i| * d.Q = |u * d.rz i + (1 - u) * ∑ j, (d.Pz i j : ℝ) * x j| := by
    rw [← hxi, abs_div, abs_of_pos hQR, div_mul_cancel₀ _ hQR.ne']
  have key : |x i| * d.Q ≤ u * (d.Q * W) + (1 - u) * (d.Q * |x i|) := by rw [hxQ]; exact hnum
  have h3 : u * (d.Q * |x i|) ≤ u * (d.Q * W) := by nlinarith
  have h4 : |x i| ≤ W := by
    have := le_of_mul_le_mul_left h3 hu0
    exact le_of_mul_le_mul_left this hQR
  exact le_trans (hi i0 (mem_univ _)) h4

theorem cn_X : cn (X : ℤ[X]) = 1 := by
  rw [← monomial_one_one_eq_X, cn_monomial]; simp

theorem cn_one_sub_X : cn ((1 : ℤ[X]) - X) ≤ 2 := by
  have := cn_add 1 (-X)
  rw [cn_neg, cn_one, cn_X, ← sub_eq_add_neg] at this
  linarith

theorem pev_mul (p q : ℤ[X]) (u : ℝ) : SMPG.ev (p * q) u = SMPG.ev p u * SMPG.ev q u := by
  simp [SMPG.ev, Polynomial.map_mul, eval_mul]
theorem pev_sub (p q : ℤ[X]) (u : ℝ) : SMPG.ev (p - q) u = SMPG.ev p u - SMPG.ev q u := by
  simp [SMPG.ev, Polynomial.map_sub, eval_sub]
theorem pev_C (c : ℤ) (u : ℝ) : SMPG.ev (C c) u = c := by simp [SMPG.ev]
theorem pev_X (u : ℝ) : SMPG.ev X u = u := by simp [SMPG.ev]
theorem pev_one (u : ℝ) : SMPG.ev 1 u = 1 := by simp [SMPG.ev]

theorem kind_two (G : Game n) (i : Fin n) (h0 : G.kind i ≠ 0) (h1 : G.kind i ≠ 1) :
    G.kind i = 2 := by
  have := (G.kind i).isLt
  ext; simp only [Fin.val_two]
  rcases Nat.lt_or_ge (G.kind i).val 2 with h | h
  · interval_cases hv : (G.kind i).val
    · exact absurd (Fin.ext hv) h0
    · exact absurd (Fin.ext hv) h1
  · omega

/-- the pair map of a positional choice, in game terms -/
theorem pair_g_game (G : Game n) (Q : ℤ) (hQ : 0 < Q) (qz : (i : Fin n) → Fin (G.deg i) → ℤ)
    (hq0 : ∀ i e, 0 ≤ qz i e) (hqsum : ∀ i, G.kind i = 2 → ∑ e, qz i e = Q)
    (hqp : ∀ i e, G.kind i = 2 → (qz i e : ℝ) = Q * (G.p i e : ℝ))
    (σ : (i : Fin n) → Fin (G.deg i)) (u : ℝ) (t : Fin n → ℝ) (i : Fin n) :
    (G.pair Q hQ qz hq0 hqsum σ).g u t i =
      if G.kind i = 2 then ∑ e, (G.p i e : ℝ) * G.ev u t i e else G.ev u t i (σ i) := by
  rw [pair_g]
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  split_ifs with hk
  · apply sum_congr rfl; intro e _
    simp only [wgt, hk, if_true]; rw [hqp i e hk]; field_simp
  · simp only [wgt, hk, if_false]
    rw [sum_eq_single (σ i)]
    · simp only [if_true]; field_simp
    · intro e _ he; simp [he]
    · simp

/-- comparison polynomial `N_i - w X D - (1 - X) N_j` and its evaluation -/
theorem cmp_eval (D Ni Nj : ℤ[X]) (w : ℤ) (u xi xj : ℝ) (hi : xi * SMPG.ev D u = SMPG.ev Ni u)
    (hj : xj * SMPG.ev D u = SMPG.ev Nj u) :
    SMPG.ev (Ni - C w * X * D - (1 - X) * Nj) u = SMPG.ev D u * (xi - (u * w + (1 - u) * xj)) := by
  simp only [pev_sub, pev_mul, pev_C, pev_X, pev_one]
  rw [← hi, ← hj]
  ring

theorem cn_cmp (D Ni Nj : ℤ[X]) (w A0 W : ℤ) (hw : |w| ≤ W) (hD : cn D ≤ A0) (hi : cn Ni ≤ A0)
    (hj : cn Nj ≤ A0) (hA0 : 0 ≤ A0) : cn (Ni - C w * X * D - (1 - X) * Nj) ≤ (3 + W) * A0 := by
  have h1 := cn_add (Ni - C w * X * D) (-((1 - X) * Nj))
  have h2 := cn_add Ni (-(C w * X * D))
  rw [cn_neg, ← sub_eq_add_neg] at h1 h2
  have h3 : cn (C w * X * D) ≤ |w| * A0 := by
    calc cn (C w * X * D) ≤ cn (C w * X) * cn D := cn_mul _ _
      _ ≤ (cn (C w) * cn X) * cn D := mul_le_mul_of_nonneg_right (cn_mul _ _) (cn_nonneg _)
      _ = |w| * cn D := by rw [cn_C, cn_X, mul_one]
      _ ≤ |w| * A0 := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
  have h4 : cn ((1 - X) * Nj) ≤ 2 * A0 := by
    calc cn ((1 - X) * Nj) ≤ cn (1 - X) * cn Nj := cn_mul _ _
      _ ≤ 2 * A0 := mul_le_mul cn_one_sub_X hj (cn_nonneg _) (by norm_num)
  have h5 : |w| * A0 ≤ W * A0 := mul_le_mul_of_nonneg_right hw hA0
  linarith

/-- **Theorem 2.1, deterministic part** (`A0 = n! (Q(3+W))^n`, `H ≥ (W+4) A0`). -/
theorem thm21_det (G : Game n) (hn : 0 < n) (W : ℤ) (hW : 0 ≤ W) (hw : ∀ i e, |G.w i e| ≤ W)
    (Q : ℤ) (hQ : 0 < Q) (qz : (i : Fin n) → Fin (G.deg i) → ℤ) (hq0 : ∀ i e, 0 ≤ qz i e)
    (hqsum : ∀ i, G.kind i = 2 → ∑ e, qz i e = Q)
    (hqp : ∀ i e, G.kind i = 2 → (qz i e : ℝ) = Q * (G.p i e : ℝ))
    (H : ℝ) (hH : ((W : ℝ) + 4) * ((n.factorial : ℤ) * (Q * (3 + W)) ^ n : ℤ) ≤ H) :
    ∃ Gv : Fin n → ℝ, (∀ i, |Gv i| ≤ W) ∧
      (∀ i, Gv i = 0 ∨ 1 / (((n.factorial : ℤ) * (Q * (3 + W)) ^ n : ℤ) : ℝ) ≤ |Gv i|) ∧
      ∀ u : ℝ, 0 < u → u ≤ 1 / (2 * H) → ∀ v, G.f u v = v → ∀ i, |v i - Gv i| ≤ 2 * H * u := by
  set A0 : ℤ := (n.factorial : ℤ) * (Q * (3 + W)) ^ n with hA0def
  have hA0pos : 0 < A0 := by positivity
  have hA0R : (1 : ℝ) ≤ A0 := by exact_mod_cast hA0pos
  have hWR : (0 : ℝ) ≤ W := by exact_mod_cast hW
  have hHA : (A0 : ℝ) ≤ H := by nlinarith
  have hH1 : (1 : ℝ) ≤ H := le_trans hA0R hHA
  have hHpos : (0 : ℝ) < H := by linarith
  have hHW : ((1 : ℝ) + W) * A0 ≤ H := by nlinarith
  have hH3 : ((3 : ℝ) + W) * A0 ≤ H := by nlinarith
  have hint : ∀ u : ℝ, 0 < u → u ≤ 1 / (2 * H) → u < 1 := by
    intro u h0 h1
    have : 1 / (2 * H) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  -- the pair chosen at u0 = 1/(2H)
  set u0 : ℝ := 1 / (2 * H) with hu0def
  have hu00 : 0 < u0 := by positivity
  have hu01 : u0 < 1 := hint u0 hu00 le_rfl
  obtain ⟨v0, hv0⟩ := (G.toDiscMap u0 hu00 hu01).exists_fixed
  have hv0' : G.f u0 v0 = v0 := hv0
  let σ : (i : Fin n) → Fin (G.deg i) := fun i =>
    if G.kind i = 0 then Classical.choose (exists_mem_eq_sup' (G.univ_nonempty i) (G.ev u0 v0 i))
    else if G.kind i = 1 then
      Classical.choose (exists_mem_eq_inf' (G.univ_nonempty i) (G.ev u0 v0 i))
    else ⟨0, G.deg_pos i⟩
  have hσmax : ∀ i, G.kind i = 0 →
      G.ev u0 v0 i (σ i) = univ.sup' (G.univ_nonempty i) (G.ev u0 v0 i) := by
    intro i hk
    simp only [σ, hk, if_true]
    exact (Classical.choose_spec (exists_mem_eq_sup' (G.univ_nonempty i) (G.ev u0 v0 i))).2.symm
  have hσmin : ∀ i, G.kind i = 1 →
      G.ev u0 v0 i (σ i) = univ.inf' (G.univ_nonempty i) (G.ev u0 v0 i) := by
    intro i hk
    have hk0 : G.kind i ≠ 0 := by rw [hk]; decide
    simp only [σ, hk0, hk, if_false, if_true]
    exact (Classical.choose_spec (exists_mem_eq_inf' (G.univ_nonempty i) (G.ev u0 v0 i))).2.symm
  set d := G.pair Q hQ qz hq0 hqsum σ with hd
  have hdg := pair_g_game G Q hQ qz hq0 hqsum hqp σ
  have hfk : ∀ u t i, G.f u t i = if G.kind i = 0 then univ.sup' (G.univ_nonempty i) (G.ev u t i)
      else if G.kind i = 1 then univ.inf' (G.univ_nonempty i) (G.ev u t i)
      else ∑ e, (G.p i e : ℝ) * G.ev u t i e := fun u t i => rfl
  have hv0pair : d.g u0 v0 = v0 := by
    funext i
    rw [hd, hdg]
    have hfi := congrFun hv0' i
    rw [hfk] at hfi
    by_cases h0 : G.kind i = 0
    · have h2 : G.kind i ≠ 2 := by rw [h0]; decide
      rw [if_neg h2, hσmax i h0]; rw [if_pos h0] at hfi; exact hfi
    · by_cases h1 : G.kind i = 1
      · have h2 : G.kind i ≠ 2 := by rw [h1]; decide
        rw [if_neg h2, hσmin i h1]; rw [if_neg h0, if_pos h1] at hfi; exact hfi
      · rw [if_pos (kind_two G i h0 h1)]; rw [if_neg h0, if_neg h1] at hfi; exact hfi
  -- polynomials and bounds
  have hr : ∀ i, |d.rz i| ≤ d.Q * W := by
    intro i
    show |∑ e, G.wgt Q qz σ i e * G.w i e| ≤ Q * W
    calc |∑ e, G.wgt Q qz σ i e * G.w i e| ≤ ∑ e, |G.wgt Q qz σ i e * G.w i e| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ e, G.wgt Q qz σ i e * W := by
          apply sum_le_sum; intro e _
          have hw0 : 0 ≤ G.wgt Q qz σ i e := by
            unfold wgt; split_ifs <;> first | exact hq0 i e | exact hQ.le | exact le_refl 0
          rw [abs_mul, abs_of_nonneg hw0]
          exact mul_le_mul_of_nonneg_left (hw i e) hw0
      _ = Q * W := by rw [← sum_mul, wgt_sum G Q qz hqsum σ i]
  obtain ⟨hcnD, hcnN⟩ := eq29 d.Q W d.Pz d.rz d.Qpos.le hW d.P0 d.PleQ hr
  set D := (Mpoly d.Q d.Pz).det with hDdef
  let N : Fin n → ℤ[X] := fun i => ((Mpoly d.Q d.Pz).updateCol i (fun r => C (d.rz r) * X)).det
  have hcnD' : cn D ≤ A0 := hcnD
  have hcnN' : ∀ i, cn (N i) ≤ A0 := hcnN
  -- pair fixed points
  have hxex : ∀ u, 0 < u → u < 1 → ∃ x, d.g u x = x :=
    fun u h0 h1 => (d.toDiscMap u h0 h1).exists_fixed
  have hcr : ∀ u, 0 < u → u < 1 → ∀ x, d.g u x = x →
      SMPG.ev D u ≠ 0 ∧ ∀ i, x i * SMPG.ev D u = SMPG.ev (N i) u := by
    intro u h0 h1 x hx
    refine ⟨(PairData.cramer_fixed d u h0 h1 x hx ⟨0, hn⟩).1, fun i => ?_⟩
    exact (PairData.cramer_fixed d u h0 h1 x hx i).2
  have hDne : D ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hxex u0 hu00 hu01
    have := (hcr u0 hu00 hu01 x hx).1
    rw [h0] at this; simp [SMPG.ev] at this
  have hcnDH : (cn D : ℝ) ≤ H := le_trans (by exact_mod_cast hcnD') hHA
  -- stability of the pair on (0, 1/(2H)]
  have hstab : ∀ u, 0 < u → u ≤ 1 / (2 * H) → ∀ x, d.g u x = x → G.f u x = x := by
    intro u hu0 hu x hx
    have hu1 := hint u hu0 hu
    obtain ⟨hDu, hNx⟩ := hcr u hu0 hu1 x hx
    obtain ⟨hDu0, hNv0⟩ := hcr u0 hu00 hu01 v0 hv0pair
    -- comparison at a player vertex: the sign at u0 transfers to u
    have cmp : ∀ i (e : Fin (G.deg i)),
        (0 ≤ v0 i - G.ev u0 v0 i e → 0 ≤ x i - G.ev u x i e) ∧
        (v0 i - G.ev u0 v0 i e ≤ 0 → x i - G.ev u x i e ≤ 0) := by
      intro i e
      set p := N i - C (G.w i e) * X * D - (1 - X) * N (G.tgt i e) with hp
      have ep : SMPG.ev p u = SMPG.ev D u * (x i - G.ev u x i e) := by
        rw [hp, cmp_eval D (N i) (N (G.tgt i e)) (G.w i e) u (x i) (x (G.tgt i e)) (hNx i)
          (hNx (G.tgt i e))]; rfl
      have ep0 : SMPG.ev p u0 = SMPG.ev D u0 * (v0 i - G.ev u0 v0 i e) := by
        rw [hp, cmp_eval D (N i) (N (G.tgt i e)) (G.w i e) u0 (v0 i) (v0 (G.tgt i e)) (hNv0 i)
          (hNv0 (G.tgt i e))]; rfl
      have hDD := ev_same_sign D hDne H hcnDH u u0 hu0 hu hu00 le_rfl
      by_cases hp0 : p = 0
      · have h1 : SMPG.ev D u * (x i - G.ev u x i e) = 0 := by rw [← ep, hp0]; simp [SMPG.ev]
        have h2 : x i - G.ev u x i e = 0 := by
          rcases mul_eq_zero.mp h1 with h | h
          · exact absurd h hDu
          · exact h
        exact ⟨fun _ => h2.ge, fun _ => h2.le⟩
      · have hcnp : (cn p : ℝ) ≤ H := by
          have := cn_cmp D (N i) (N (G.tgt i e)) (G.w i e) A0 W (hw i e) hcnD' (hcnN' i)
            (hcnN' _) hA0pos.le
          have h' : ((cn p : ℤ) : ℝ) ≤ (((3 + W) * A0 : ℤ) : ℝ) := by exact_mod_cast this
          push_cast at h'; linarith
        have hpp := ev_same_sign p hp0 H hcnp u u0 hu0 hu hu00 le_rfl
        have hp0ne : SMPG.ev p u0 ≠ 0 := by
          intro h; rw [h] at hpp; simp at hpp
        -- sign(x_i - ev) = sign(p(u) D(u)) = sign(p(u0) D(u0)) = sign(v0_i - ev0)
        have key : 0 < (SMPG.ev D u * (x i - G.ev u x i e)) * SMPG.ev D u *
            ((SMPG.ev D u0 * (v0 i - G.ev u0 v0 i e)) * SMPG.ev D u0) := by
          rw [← ep, ← ep0]
          have : 0 < (SMPG.ev p u * SMPG.ev p u0) * (SMPG.ev D u * SMPG.ev D u0) := mul_pos hpp hDD
          nlinarith
        have hDu2 : 0 < SMPG.ev D u * SMPG.ev D u := mul_self_pos.mpr hDu
        have hD02 : 0 < SMPG.ev D u0 * SMPG.ev D u0 := mul_self_pos.mpr hDu0
        have key2 : 0 < (x i - G.ev u x i e) * (v0 i - G.ev u0 v0 i e) *
            ((SMPG.ev D u * SMPG.ev D u) * (SMPG.ev D u0 * SMPG.ev D u0)) := by
          have : (SMPG.ev D u * (x i - G.ev u x i e)) * SMPG.ev D u *
              ((SMPG.ev D u0 * (v0 i - G.ev u0 v0 i e)) * SMPG.ev D u0)
              = (x i - G.ev u x i e) * (v0 i - G.ev u0 v0 i e) *
                ((SMPG.ev D u * SMPG.ev D u) * (SMPG.ev D u0 * SMPG.ev D u0)) := by ring
          rw [← this]; exact key
        have key3 : 0 < (x i - G.ev u x i e) * (v0 i - G.ev u0 v0 i e) :=
          pos_of_mul_pos_left key2 (by positivity)
        constructor
        · intro h; nlinarith
        · intro h; nlinarith
    funext i
    rw [hfk]
    have hxi := congrFun hx i
    rw [hd, hdg] at hxi
    by_cases h0 : G.kind i = 0
    · rw [if_pos h0]
      have h2 : G.kind i ≠ 2 := by rw [h0]; decide
      rw [if_neg h2] at hxi
      apply le_antisymm
      · apply sup'_le; intro e _
        have := (cmp i e).1 (by
          have := le_sup' (G.ev u0 v0 i) (mem_univ e)
          rw [← hσmax i h0] at this
          have hv := congrFun hv0pair i; rw [hd, hdg, if_neg h2] at hv
          linarith)
        linarith
      · rw [← hxi]; exact le_sup' (G.ev u x i) (mem_univ (σ i))
    · rw [if_neg h0]
      by_cases h1 : G.kind i = 1
      · rw [if_pos h1]
        have h2 : G.kind i ≠ 2 := by rw [h1]; decide
        rw [if_neg h2] at hxi
        apply le_antisymm
        · rw [← hxi]; exact inf'_le (G.ev u x i) (mem_univ (σ i))
        · apply le_inf'; intro e _
          have := (cmp i e).2 (by
            have := inf'_le (G.ev u0 v0 i) (mem_univ e)
            rw [← hσmin i h1] at this
            have hv := congrFun hv0pair i; rw [hd, hdg, if_neg h2] at hv
            linarith)
          linarith
      · rw [if_neg h1]
        rw [if_pos (kind_two G i h0 h1)] at hxi
        exact hxi
  -- Blackwell expansion for each coordinate
  set ℓ := D.natTrailingDegree with hℓ
  have hDl : D.coeff ℓ ≠ 0 := by
    rw [hℓ, ← trailingCoeff]; exact trailingCoeff_ne_zero.mpr hDne
  have hDlow : ∀ k < ℓ, D.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_natTrailingDegree hk
  have hbw : ∀ i, (∀ k < ℓ, (N i).coeff k = 0) ∧
      let Gi : ℝ := ((N i).coeff ℓ : ℝ) / (D.coeff ℓ : ℝ)
      |Gi| ≤ W ∧ (Gi ≠ 0 → 1 / (A0 : ℝ) ≤ |Gi|) ∧
      ∀ u : ℝ, 0 < u → u ≤ 1 / (2 * A0) → |SMPG.ev (N i) u / SMPG.ev D u - Gi| ≤ 2 * (1 + W) * A0 * u := by
    intro i
    apply blackwell_poly D (N i) A0 W hA0pos hW hcnD' (hcnN' i) ℓ hDl hDlow
    intro u hu0 hu
    have hu1 : u < 1 := by
      have : 1 / (2 * (A0 : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    obtain ⟨x, hx⟩ := hxex u hu0 hu1
    obtain ⟨-, hNx⟩ := hcr u hu0 hu1 x hx
    rw [← hNx i, abs_mul]
    exact mul_le_mul_of_nonneg_right (pair_fixed_bound d W hr u hu0 hu1 x hx i) (abs_nonneg _)
  refine ⟨fun i => ((N i).coeff ℓ : ℝ) / (D.coeff ℓ : ℝ), fun i => (hbw i).2.1, fun i => ?_, ?_⟩
  · by_cases h : ((N i).coeff ℓ : ℝ) / (D.coeff ℓ : ℝ) = 0
    · exact Or.inl h
    · exact Or.inr ((hbw i).2.2.1 h)
  · intro u hu0 hu v hv i
    have hu1 := hint u hu0 hu
    obtain ⟨x, hx⟩ := hxex u hu0 hu1
    have hfx := hstab u hu0 hu x hx
    have hvx : v = x := DiscMap.fixed_unique (G.toDiscMap u hu0 hu1) v x hv hfx
    obtain ⟨hDu, hNx⟩ := hcr u hu0 hu1 x hx
    have hxi : x i = SMPG.ev (N i) u / SMPG.ev D u := by rw [← hNx i]; field_simp
    have huA : u ≤ 1 / (2 * (A0 : ℝ)) := by
      calc u ≤ 1 / (2 * H) := hu
        _ ≤ 1 / (2 * (A0 : ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have := (hbw i).2.2.2 u hu0 huA
    rw [hvx, hxi]
    calc |SMPG.ev (N i) u / SMPG.ev D u - ((N i).coeff ℓ : ℝ) / (D.coeff ℓ : ℝ)|
        ≤ 2 * (1 + W) * A0 * u := this
      _ ≤ 2 * H * u := by nlinarith

end Game

end SMPG
