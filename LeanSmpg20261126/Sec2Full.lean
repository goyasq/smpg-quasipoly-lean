import LeanSmpg20261126.Sec2Game

/-!
# Theorem 2.1: the complete list of conclusions

`thm21_full` repeats the proof of `thm21_ext` and additionally exports the three
intermediate claims that `thm21_ext` only uses internally: the second-order expansion,
the stability of the positional pair on the whole interval `(0, 1/(2H)]`, and the
rationality of `G` with denominator at most `A0`.
-/

open Polynomial Finset

namespace SMPG

variable {n : ℕ}

namespace Game

/-- **Theorem 2.1, deterministic part, complete list of conclusions.**
Everything in `thm21_ext`, plus the three intermediate claims of the paper's statement:
* the expansion `v(u) = G + u ψ + O(u²)` (eq. (2.4)), with one constant for all
  `0 < u ≤ 1/(2H)`;
* the selected edges of the pure positional pair `σ*` attain the max / min defining
  `f_u(v(u))` for **every** `0 < u ≤ 1/(2H)`;
* every `G_i` is a fraction `p/q` of integers with `0 < |q| ≤ A0`. -/
theorem thm21_full (G : Game n) (hn : 0 < n) (W : ℤ) (hW : 0 ≤ W) (hw : ∀ i e, |G.w i e| ≤ W)
    (Q : ℤ) (hQ : 0 < Q) (qz : (i : Fin n) → Fin (G.deg i) → ℤ) (hq0 : ∀ i e, 0 ≤ qz i e)
    (hqsum : ∀ i, G.kind i = 2 → ∑ e, qz i e = Q)
    (hqp : ∀ i e, G.kind i = 2 → (qz i e : ℝ) = Q * (G.p i e : ℝ))
    (H : ℝ) (hH : ((W : ℝ) + 4) * ((n.factorial : ℤ) * (Q * (3 + W)) ^ n : ℤ) ≤ H) :
    ∃ (σ : (i : Fin n) → Fin (G.deg i)) (Gv ψv : Fin n → ℝ), (∀ i, |Gv i| ≤ W) ∧
      (∀ i, Gv i = 0 ∨ 1 / (((n.factorial : ℤ) * (Q * (3 + W)) ^ n : ℤ) : ℝ) ≤ |Gv i|) ∧
      (∀ u : ℝ, 0 < u → u ≤ 1 / (2 * H) → ∀ v, G.f u v = v → ∀ i, |v i - Gv i| ≤ 2 * H * u) ∧
      (∀ i, G.kind i ≠ 2 → Gv i = Gv (G.tgt i (σ i)) ∧
        ψv i = G.w i (σ i) + ψv (G.tgt i (σ i)) - Gv (G.tgt i (σ i))) ∧
      (∀ i, G.kind i = 2 → Gv i = ∑ e, (G.p i e : ℝ) * Gv (G.tgt i e) ∧
        ψv i = ∑ e, (G.p i e : ℝ) * (G.w i e + ψv (G.tgt i e) - Gv (G.tgt i e))) ∧
      (∀ i, G.kind i = 1 → ∀ e, Gv i ≤ Gv (G.tgt i e) ∧
        (Gv i = Gv (G.tgt i e) → ψv i ≤ G.w i e + ψv (G.tgt i e) - Gv (G.tgt i e))) ∧
      (∀ i, G.kind i = 0 → ∀ e, Gv (G.tgt i e) ≤ Gv i ∧
        (Gv i = Gv (G.tgt i e) → G.w i e + ψv (G.tgt i e) - Gv (G.tgt i e) ≤ ψv i)) ∧
      (∃ C : ℝ, ∀ u : ℝ, 0 < u → u ≤ 1 / (2 * H) → ∀ v, G.f u v = v →
        ∀ i, |v i - Gv i - u * ψv i| ≤ C * u ^ 2) ∧
      (∀ u : ℝ, 0 < u → u ≤ 1 / (2 * H) → ∀ v, G.f u v = v → ∀ i,
        (G.kind i = 0 → G.ev u v i (σ i) = univ.sup' (G.univ_nonempty i) (G.ev u v i)) ∧
        (G.kind i = 1 → G.ev u v i (σ i) = univ.inf' (G.univ_nonempty i) (G.ev u v i))) ∧
      (∀ i, ∃ p q : ℤ, q ≠ 0 ∧ |q| ≤ (n.factorial : ℤ) * (Q * (3 + W)) ^ n ∧
        Gv i = (p : ℝ) / (q : ℝ)) := by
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
  -- second-order expansion (2.4)
  set Gv : Fin n → ℝ := fun i => ((N i).coeff ℓ : ℝ) / (D.coeff ℓ : ℝ) with hGv
  set ψv : Fin n → ℝ := fun i =>
    (((N i).coeff (ℓ + 1) : ℝ) - Gv i * (D.coeff (ℓ + 1) : ℝ)) / (D.coeff ℓ : ℝ) with hψv
  have hexp : ∀ i, ∃ C : ℝ, ∀ u : ℝ, 0 < u → u ≤ 1 / (2 * A0) →
      |SMPG.ev (N i) u / SMPG.ev D u - Gv i - u * ψv i| ≤ C * u ^ 2 :=
    fun i => SMPG.expand2 D (N i) A0 hA0pos hcnD' (hcnN' i) ℓ hDl hDlow (hbw i).1
  choose Cf hCf using hexp
  set Cm : ℝ := ∑ i, |Cf i| with hCmdef
  have hCm : ∀ i, Cf i ≤ Cm := fun i =>
    (le_abs_self _).trans (single_le_sum (f := fun i => |Cf i|) (fun _ _ => abs_nonneg _) (mem_univ i))
  have hCm0 : 0 ≤ Cm := sum_nonneg (fun _ _ => abs_nonneg _)
  set Ψm : ℝ := ∑ i, |ψv i| with hΨmdef
  have hΨm : ∀ i, |ψv i| ≤ Ψm := fun i =>
    single_le_sum (f := fun i => |ψv i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have hΨm0 : 0 ≤ Ψm := sum_nonneg (fun _ _ => abs_nonneg _)
  have hx_exp : ∀ u, 0 < u → u ≤ 1 / (2 * H) → ∃ x, d.g u x = x ∧ G.f u x = x ∧
      ∀ i, |x i - Gv i - u * ψv i| ≤ Cm * u ^ 2 := by
    intro u hu0 hu
    have hu1 := hint u hu0 hu
    obtain ⟨x, hx⟩ := hxex u hu0 hu1
    refine ⟨x, hx, hstab u hu0 hu x hx, fun i => ?_⟩
    obtain ⟨hDu, hNx⟩ := hcr u hu0 hu1 x hx
    have hxi : x i = SMPG.ev (N i) u / SMPG.ev D u := by rw [← hNx i]; field_simp
    have huA : u ≤ 1 / (2 * (A0 : ℝ)) := by
      calc u ≤ 1 / (2 * H) := hu
        _ ≤ 1 / (2 * (A0 : ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [hxi]
    exact le_trans (hCf i u hu0 huA) (mul_le_mul_of_nonneg_right (hCm i) (sq_nonneg u))
  set K : ℝ := 2 * Cm + Ψm with hK
  have hedge : ∀ (xi xj Gi Gj ψi ψj w u : ℝ), 0 < u → u < 1 →
      |xi - Gi - u * ψi| ≤ Cm * u ^ 2 → |xj - Gj - u * ψj| ≤ Cm * u ^ 2 → |ψj| ≤ Ψm →
      |(xi - (u * w + (1 - u) * xj)) - ((Gi - Gj) + (ψi - w - ψj + Gj) * u)| ≤ K * u ^ 2 := by
    intro xi xj Gi Gj ψi ψj w u hu0 hu1 hi hj hψ
    have e : (xi - (u * w + (1 - u) * xj)) - ((Gi - Gj) + (ψi - w - ψj + Gj) * u)
        = (xi - Gi - u * ψi) - (1 - u) * (xj - Gj - u * ψj) + u ^ 2 * ψj := by ring
    rw [e]
    have h1u : |1 - u| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |(xi - Gi - u * ψi) - (1 - u) * (xj - Gj - u * ψj) + u ^ 2 * ψj|
        ≤ |(xi - Gi - u * ψi) - (1 - u) * (xj - Gj - u * ψj)| + |u ^ 2 * ψj| := abs_add_le _ _
      _ ≤ |xi - Gi - u * ψi| + |(1 - u) * (xj - Gj - u * ψj)| + |u ^ 2 * ψj| := by
          gcongr; exact abs_sub _ _
      _ = |xi - Gi - u * ψi| + |1 - u| * |xj - Gj - u * ψj| + u ^ 2 * |ψj| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u)]
      _ ≤ Cm * u ^ 2 + 1 * (Cm * u ^ 2) + u ^ 2 * Ψm := by
          gcongr
      _ = K * u ^ 2 := by rw [hK]; ring
  have hδ : (0 : ℝ) < 1 / (2 * H) := by positivity
  refine ⟨σ, Gv, ψv, fun i => (hbw i).2.1, fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : Gv i = 0
    · exact Or.inl h
    · exact Or.inr ((hbw i).2.2.1 h)
  · -- error bound
    intro u hu0 hu v hv i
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
    calc |SMPG.ev (N i) u / SMPG.ev D u - Gv i| ≤ 2 * (1 + W) * A0 * u := this
      _ ≤ 2 * H * u := by nlinarith
  · -- (2.13): selected edges at player vertices
    intro i hk
    have hc := SMPG.coeffs_zero (Gv i - Gv (G.tgt i (σ i)))
      (ψv i - G.w i (σ i) - ψv (G.tgt i (σ i)) + Gv (G.tgt i (σ i))) K (1 / (2 * H)) hδ
      (fun u hu0 hu => by
        obtain ⟨x, hx, -, hxe⟩ := hx_exp u hu0 hu
        have hpe := congrFun hx i
        rw [hd, hdg, if_neg hk] at hpe
        have h0 : x i - (u * G.w i (σ i) + (1 - u) * x (G.tgt i (σ i))) = 0 := by
          unfold Game.ev at hpe; linarith
        have := hedge (x i) (x (G.tgt i (σ i))) (Gv i) (Gv (G.tgt i (σ i))) (ψv i)
          (ψv (G.tgt i (σ i))) (G.w i (σ i)) u hu0 (hint u hu0 hu) (hxe i) (hxe _) (hΨm _)
        rw [h0, zero_sub, abs_neg] at this
        exact this)
    constructor
    · linarith [hc.1]
    · linarith [hc.2]
  · -- (2.14): chance vertices
    intro i hk
    have hps : ∑ e, (G.p i e : ℝ) = 1 := by exact_mod_cast G.p_sum i hk
    have hp0 : ∀ e, (0 : ℝ) ≤ G.p i e := fun e => by exact_mod_cast G.p_nonneg i e
    have hc := SMPG.coeffs_zero (Gv i - ∑ e, (G.p i e : ℝ) * Gv (G.tgt i e))
      (ψv i - ∑ e, (G.p i e : ℝ) * (G.w i e + ψv (G.tgt i e) - Gv (G.tgt i e))) K (1 / (2 * H)) hδ
      (fun u hu0 hu => by
        obtain ⟨x, hx, -, hxe⟩ := hx_exp u hu0 hu
        have hpe := congrFun hx i
        rw [hd, hdg, if_pos hk] at hpe
        -- a + b u = ∑ p_e (a_e + b_e u) and 0 = ∑ p_e (x_i - edge_e)
        have hsum0 : ∑ e, (G.p i e : ℝ) * (x i - (u * G.w i e + (1 - u) * x (G.tgt i e))) = 0 := by
          have : ∑ e, (G.p i e : ℝ) * (x i - (u * G.w i e + (1 - u) * x (G.tgt i e)))
              = x i * ∑ e, (G.p i e : ℝ) - ∑ e, (G.p i e : ℝ) * G.ev u x i e := by
            rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro e _; unfold Game.ev; ring
          rw [this, hps, mul_one, hpe]; ring
        have hab : (Gv i - ∑ e, (G.p i e : ℝ) * Gv (G.tgt i e)) +
            (ψv i - ∑ e, (G.p i e : ℝ) * (G.w i e + ψv (G.tgt i e) - Gv (G.tgt i e))) * u
            = ∑ e, (G.p i e : ℝ) * ((Gv i - Gv (G.tgt i e)) +
                (ψv i - G.w i e - ψv (G.tgt i e) + Gv (G.tgt i e)) * u) := by
          have e1 : Gv i = ∑ e, (G.p i e : ℝ) * Gv i := by rw [← sum_mul, hps, one_mul]
          have e2 : ψv i = ∑ e, (G.p i e : ℝ) * ψv i := by rw [← sum_mul, hps, one_mul]
          conv_lhs => rw [e1, e2]
          rw [← sum_sub_distrib, ← sum_sub_distrib, sum_mul, ← sum_add_distrib]
          apply sum_congr rfl; intro e _; ring
        rw [hab]
        calc |∑ e, (G.p i e : ℝ) * ((Gv i - Gv (G.tgt i e)) +
                (ψv i - G.w i e - ψv (G.tgt i e) + Gv (G.tgt i e)) * u)|
            = |∑ e, (G.p i e : ℝ) * (((Gv i - Gv (G.tgt i e)) +
                (ψv i - G.w i e - ψv (G.tgt i e) + Gv (G.tgt i e)) * u) -
                (x i - (u * G.w i e + (1 - u) * x (G.tgt i e))))| := by
              congr 1
              rw [← sub_zero (∑ e, _), ← hsum0, ← sum_sub_distrib]
              apply sum_congr rfl; intro e _; ring
          _ ≤ ∑ e, (G.p i e : ℝ) * (K * u ^ 2) := by
              refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (fun e _ => ?_))
              rw [abs_mul, abs_of_nonneg (hp0 e)]
              apply mul_le_mul_of_nonneg_left _ (hp0 e)
              have := hedge (x i) (x (G.tgt i e)) (Gv i) (Gv (G.tgt i e)) (ψv i)
                (ψv (G.tgt i e)) (G.w i e) u hu0 (hint u hu0 hu) (hxe i) (hxe _) (hΨm _)
              rw [abs_sub_comm]; exact this
          _ = K * u ^ 2 := by rw [← sum_mul, hps, one_mul])
    constructor
    · linarith [hc.1]
    · linarith [hc.2]
  · -- (2.15) at Min vertices, every edge
    intro i hk e
    have hc := SMPG.coeffs_le (Gv i - Gv (G.tgt i e))
      (ψv i - G.w i e - ψv (G.tgt i e) + Gv (G.tgt i e)) K (1 / (2 * H)) hδ
      (fun u hu0 hu => by
        obtain ⟨x, -, hfx, hxe⟩ := hx_exp u hu0 hu
        have hfi := congrFun hfx i
        rw [hfk] at hfi
        have hk0 : G.kind i ≠ 0 := by rw [hk]; decide
        rw [if_neg hk0, if_pos hk] at hfi
        have hle : x i ≤ G.ev u x i e := by rw [← hfi]; exact inf'_le _ (mem_univ e)
        unfold Game.ev at hle
        have := hedge (x i) (x (G.tgt i e)) (Gv i) (Gv (G.tgt i e)) (ψv i)
          (ψv (G.tgt i e)) (G.w i e) u hu0 (hint u hu0 hu) (hxe i) (hxe _) (hΨm _)
        have := (abs_le.mp this).1
        linarith)
    refine ⟨by linarith [hc.1], fun heq => ?_⟩
    have := hc.2 (by linarith)
    linarith
  · -- (2.15) reversed at Max vertices, every edge
    intro i hk e
    have hc := SMPG.coeffs_le (-(Gv i - Gv (G.tgt i e)))
      (-(ψv i - G.w i e - ψv (G.tgt i e) + Gv (G.tgt i e))) K (1 / (2 * H)) hδ
      (fun u hu0 hu => by
        obtain ⟨x, -, hfx, hxe⟩ := hx_exp u hu0 hu
        have hfi := congrFun hfx i
        rw [hfk, if_pos hk] at hfi
        have hle : G.ev u x i e ≤ x i := by rw [← hfi]; exact le_sup' _ (mem_univ e)
        unfold Game.ev at hle
        have := hedge (x i) (x (G.tgt i e)) (Gv i) (Gv (G.tgt i e)) (ψv i)
          (ψv (G.tgt i e)) (G.w i e) u hu0 (hint u hu0 hu) (hxe i) (hxe _) (hΨm _)
        have := (abs_le.mp this).2
        linarith)
    refine ⟨by linarith [hc.1], fun heq => ?_⟩
    have := hc.2 (by linarith)
    linarith
  · -- expansion (2.4) at the discounted value itself
    refine ⟨Cm, fun u hu0 hu v hv i => ?_⟩
    obtain ⟨x, -, hfx, hxe⟩ := hx_exp u hu0 hu
    have hvx : v = x := DiscMap.fixed_unique (G.toDiscMap u hu0 (hint u hu0 hu)) v x hv hfx
    rw [hvx]; exact hxe i
  · -- σ* attains the extrema for every small discount
    intro u hu0 hu v hv i
    have hu1 := hint u hu0 hu
    obtain ⟨x, hx⟩ := hxex u hu0 hu1
    have hfx := hstab u hu0 hu x hx
    have hvx : v = x := DiscMap.fixed_unique (G.toDiscMap u hu0 hu1) v x hv hfx
    rw [hvx]
    have hxi := congrFun hx i
    rw [hd, hdg] at hxi
    have hfi := congrFun hfx i
    rw [hfk] at hfi
    constructor
    · intro h0
      have h2 : G.kind i ≠ 2 := by rw [h0]; decide
      rw [if_neg h2] at hxi
      rw [if_pos h0] at hfi
      linarith
    · intro h1
      have h0 : G.kind i ≠ 0 := by rw [h1]; decide
      have h2 : G.kind i ≠ 2 := by rw [h1]; decide
      rw [if_neg h2] at hxi
      rw [if_neg h0, if_pos h1] at hfi
      linarith
  · -- rationality with denominator at most A0
    intro i
    refine ⟨(N i).coeff ℓ, D.coeff ℓ, hDl, ?_, rfl⟩
    have hc : |D.coeff ℓ| ≤ cn D := by
      unfold cn
      exact single_le_sum (f := fun k => |D.coeff k|) (fun _ _ => abs_nonneg _)
        (mem_support_iff.mpr hDl)
    exact le_trans hc hcnD'


end Game

end SMPG
