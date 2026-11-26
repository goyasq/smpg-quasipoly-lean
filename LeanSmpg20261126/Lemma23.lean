import Mathlib

/-!
# Lemma 2.3 (averages of bounded martingale differences), following the paper's proof

`D_t` is `ℱ_{t+1}`-measurable, `E[D_t | ℱ_t] = 0`, `|D_t| ≤ c`. Then `T⁻¹ ∑_{t<T} D_t → 0` a.s.
Proof as in the paper: orthogonality `E[D_s D_t] = 0` (`s < t`), hence `E[S_T²] ≤ T c²`;
Chebyshev along squares and Borel–Cantelli; interpolation between consecutive squares.
-/

open MeasureTheory Filter Topology Finset

namespace SMPG

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

structure MDiff (μ : Measure Ω) (ℱ : Filtration ℕ m0) (D : ℕ → Ω → ℝ) (c : ℝ) : Prop where
  meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t)
  bdd : ∀ t ω, |D t ω| ≤ c
  cond : ∀ t, μ[D t | ℱ t] =ᵐ[μ] 0

variable {ℱ : Filtration ℕ m0} {D : ℕ → Ω → ℝ} {c : ℝ}

theorem MDiff.sm (h : MDiff μ ℱ D c) (t : ℕ) : StronglyMeasurable (D t) :=
  (h.meas t).mono (ℱ.le (t + 1))

theorem MDiff.integrable (h : MDiff μ ℱ D c) (t : ℕ) : Integrable (D t) μ :=
  Integrable.of_bound (h.sm t).aestronglyMeasurable c
    (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact h.bdd t ω))

theorem MDiff.integrable_mul (h : MDiff μ ℱ D c) (s t : ℕ) :
    Integrable (fun ω => D s ω * D t ω) μ :=
  Integrable.of_bound ((h.sm s).mul (h.sm t)).aestronglyMeasurable (c * c)
    (Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (h.bdd s ω) (h.bdd t ω) (abs_nonneg _)
        (le_trans (abs_nonneg _) (h.bdd s ω))))

/-- orthogonality of martingale differences -/
theorem MDiff.orth (h : MDiff μ ℱ D c) {s t : ℕ} (hst : s < t) :
    ∫ ω, D s ω * D t ω ∂μ = 0 := by
  have hs : StronglyMeasurable[ℱ t] (D s) := (h.meas s).mono (ℱ.mono (by omega))
  have h1 : μ[D s * D t | ℱ t] =ᵐ[μ] D s * μ[D t | ℱ t] :=
    condExp_mul_of_stronglyMeasurable_left hs (f := D s) (g := D t) (h.integrable_mul s t) (h.integrable t)
  have h2 : μ[D s * D t | ℱ t] =ᵐ[μ] 0 := by
    filter_upwards [h1, h.cond t] with ω h1ω h2ω
    rw [h1ω, Pi.mul_apply, h2ω]; simp
  have := integral_condExp (μ := μ) (f := D s * D t) (ℱ.le t)
  show ∫ ω, (D s * D t) ω ∂μ = 0
  rw [← this, integral_congr_ae h2]
  simp

/-- `E[S_T²] ≤ T c²` -/
theorem MDiff.second_moment (h : MDiff μ ℱ D c) (T : ℕ) :
    ∫ ω, (∑ t ∈ range T, D t ω) ^ 2 ∂μ ≤ T * c ^ 2 := by
  have hexp : ∀ ω, (∑ t ∈ range T, D t ω) ^ 2 =
      ∑ s ∈ range T, ∑ t ∈ range T, D s ω * D t ω := by
    intro ω; rw [sq, sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun t _ => h.integrable_mul s t))]
  have hcross : ∀ s t, ∫ ω, D s ω * D t ω ∂μ = if s = t then ∫ ω, D s ω * D s ω ∂μ else 0 := by
    intro s t
    split_ifs with hst
    · rw [hst]
    · rcases lt_or_gt_of_ne hst with hlt | hgt
      · exact h.orth hlt
      · rw [show (fun ω => D s ω * D t ω) = fun ω => D t ω * D s ω by funext ω; ring]
        exact h.orth hgt
  have hdiag : ∀ s, ∫ ω, D s ω * D s ω ∂μ ≤ c ^ 2 := by
    intro s
    calc ∫ ω, D s ω * D s ω ∂μ ≤ ∫ _ω, c ^ 2 ∂μ := by
          apply integral_mono (h.integrable_mul s s) (integrable_const _)
          intro ω
          have := h.bdd s ω
          show D s ω * D s ω ≤ c ^ 2
          have : D s ω * D s ω = |D s ω| ^ 2 := by rw [sq_abs, sq]
          rw [this]
          have h0 := abs_nonneg (D s ω)
          nlinarith
      _ = c ^ 2 := by simp
  calc ∑ s ∈ range T, ∫ ω, ∑ t ∈ range T, D s ω * D t ω ∂μ
      = ∑ s ∈ range T, ∑ t ∈ range T, ∫ ω, D s ω * D t ω ∂μ := by
        apply sum_congr rfl; intro s _
        exact integral_finsetSum _ (fun t _ => h.integrable_mul s t)
    _ = ∑ s ∈ range T, ∫ ω, D s ω * D s ω ∂μ := by
        apply sum_congr rfl; intro s hs
        rw [sum_congr rfl (fun t _ => hcross s t), sum_ite_eq]
        simp [hs]
    _ ≤ ∑ _s ∈ range T, c ^ 2 := sum_le_sum (fun s _ => hdiag s)
    _ = T * c ^ 2 := by simp

/-- partial sums -/
def Spart (D : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ := ∑ t ∈ range T, D t ω

/-- Chebyshev along squares: `μ {ε² ((j+1)²)² ≤ S_{(j+1)²}²} ≤ c² / (ε² (j+1)²)` -/
theorem MDiff.cheb (h : MDiff μ ℱ D c) (ε : ℝ) (hε : 0 < ε) (j : ℕ) :
    μ.real {ω | ε ^ 2 * (((j + 1) ^ 2 : ℕ) : ℝ) ^ 2 ≤ Spart D ((j + 1) ^ 2) ω ^ 2}
      ≤ c ^ 2 / ε ^ 2 * ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  set T : ℕ := (j + 1) ^ 2 with hT
  have hTpos : (0 : ℝ) < T := by positivity
  have hint : Integrable (fun ω => Spart D T ω ^ 2) μ := by
    apply Integrable.of_bound _ ((T * c) ^ 2)
    · apply Eventually.of_forall; intro ω
      rw [Real.norm_eq_abs, abs_pow]
      have : |Spart D T ω| ≤ T * c := by
        unfold Spart
        calc |∑ t ∈ range T, D t ω| ≤ ∑ t ∈ range T, |D t ω| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t ∈ range T, c := sum_le_sum (fun t _ => h.bdd t ω)
          _ = T * c := by simp
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    · have := ((Finset.stronglyMeasurable_sum (range T) (fun t _ => h.sm t)).pow 2).aestronglyMeasurable (μ := μ)
      convert this using 1
      funext ω; simp [Spart, Finset.sum_apply]
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Eventually.of_forall (fun ω => sq_nonneg _))
    hint (ε ^ 2 * (T : ℝ) ^ 2)
  have h2 := h.second_moment T
  have hpos : 0 < ε ^ 2 * (T : ℝ) ^ 2 := by positivity
  have hle : μ.real {ω | ε ^ 2 * (T : ℝ) ^ 2 ≤ Spart D T ω ^ 2} ≤ T * c ^ 2 / (ε ^ 2 * (T : ℝ) ^ 2) := by
    rw [le_div_iff₀ hpos, mul_comm]
    exact le_trans hm (by show ∫ ω, Spart D T ω ^ 2 ∂μ ≤ _; exact h2)
  calc μ.real {ω | ε ^ 2 * (T : ℝ) ^ 2 ≤ Spart D T ω ^ 2} ≤ T * c ^ 2 / (ε ^ 2 * (T : ℝ) ^ 2) := hle
    _ = c ^ 2 / ε ^ 2 * ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      rw [hT]; push_cast; field_simp

/-- Borel–Cantelli along squares: for each `ε > 0`, a.s. eventually `|S_{(j+1)²}| < ε (j+1)²`. -/
theorem MDiff.ae_eventually_sq (h : MDiff μ ℱ D c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, |Spart D ((j + 1) ^ 2) ω| < ε * (((j + 1) ^ 2 : ℕ) : ℝ) := by
  set E : ℕ → Set Ω := fun j => {ω | ε ^ 2 * (((j + 1) ^ 2 : ℕ) : ℝ) ^ 2 ≤ Spart D ((j + 1) ^ 2) ω ^ 2}
  have hsum : ∑' j, μ (E j) ≠ ⊤ := by
    have hs : Summable (fun j : ℕ => c ^ 2 / ε ^ 2 * ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by
      apply Summable.mul_left
      have := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
      exact (summable_nat_add_iff 1).mpr this
    have hle : ∀ j, μ (E j) ≤ ENNReal.ofReal (c ^ 2 / ε ^ 2 * ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by
      intro j
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E j))]
      exact ENNReal.ofReal_le_ofReal (h.cheb ε hε j)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hbc := measure_limsup_atTop_eq_zero hsum
  have : ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ω ∉ E j := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hbc
    simp only [Set.mem_setOf_eq, not_eventually, not_not] at hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
    intro N
    obtain ⟨j, hj, hjE⟩ := (Filter.frequently_atTop.mp hω) N
    exact ⟨j, hj, hjE⟩
  filter_upwards [this] with ω hω
  filter_upwards [hω] with j hj
  simp only [E, Set.mem_setOf_eq, not_le] at hj
  have hT : (0 : ℝ) < (((j + 1) ^ 2 : ℕ) : ℝ) := by positivity
  have : |Spart D ((j + 1) ^ 2) ω| ^ 2 < (ε * (((j + 1) ^ 2 : ℕ) : ℝ)) ^ 2 := by
    rw [sq_abs, mul_pow]; exact hj
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this

/-- **Lemma 2.3.** -/
theorem lemma23 (h : MDiff μ ℱ D c) (hc : 0 ≤ c) :
    ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * Spart D T ω) atTop (𝓝 0) := by
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ j in atTop,
      |Spart D ((j + 1) ^ 2) ω| < (1 / ((k : ℝ) + 1)) * (((j + 1) ^ 2 : ℕ) : ℝ) :=
    ae_all_iff.mpr (fun k => h.ae_eventually_sq (1 / ((k : ℝ) + 1)) (by positivity))
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hω k)
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * c / ε)
  refine ⟨(max (J + 1) (M + 1)) ^ 2, fun T hT => ?_⟩
  set m := Nat.sqrt T with hm
  have hm1 : max (J + 1) (M + 1) ≤ m := by
    rw [hm, Nat.le_sqrt]; nlinarith [hT]
  have hmJ : J + 1 ≤ m := le_trans (le_max_left _ _) hm1
  have hmM : M + 1 ≤ m := le_trans (le_max_right _ _) hm1
  have hm2 : m * m ≤ T := by have := Nat.sqrt_le T; rw [← hm] at this; exact this
  have hm3 : T < (m + 1) * (m + 1) := by have := Nat.lt_succ_sqrt T; rw [← hm] at this; exact this
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hTpos : (0 : ℝ) < T := by
    have : 0 < T := by nlinarith
    exact_mod_cast this
  -- the square estimate at j = m - 1
  have hsq := hJ (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at hsq
  -- the increment between m² and T
  have hinc : |Spart D T ω - Spart D (m ^ 2) ω| ≤ c * (2 * m) := by
    unfold Spart
    rw [← Finset.sum_Ico_eq_sub _ (by nlinarith : m ^ 2 ≤ T)]
    calc |∑ t ∈ Ico (m ^ 2) T, D t ω| ≤ ∑ t ∈ Ico (m ^ 2) T, |D t ω| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Ico (m ^ 2) T, c := sum_le_sum (fun t _ => h.bdd t ω)
      _ = (T - m ^ 2 : ℕ) * c := by simp [Nat.card_Ico]
      _ ≤ c * (2 * m) := by
          have : T - m ^ 2 ≤ 2 * m := by
            rw [Nat.sub_le_iff_le_add]; nlinarith [hm3]
          have : ((T - m ^ 2 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast this
          nlinarith
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hTpos]
  have hmsq : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; ring
  rw [hmsq] at hsq
  have hTm : (m : ℝ) ^ 2 ≤ T := by exact_mod_cast (show m ^ 2 ≤ T by nlinarith)
  have hST : |Spart D T ω| ≤ |Spart D (m ^ 2) ω| + c * (2 * m) := by
    have := abs_sub_abs_le_abs_sub (Spart D T ω) (Spart D (m ^ 2) ω)
    linarith
  have hk' : 1 / ((k : ℝ) + 1) < ε / 2 := hk
  have hMc : 4 * c / ε < m := lt_of_lt_of_le hM (by exact_mod_cast (show M ≤ m by omega))
  have hcm : c * (2 * m) / (m : ℝ) ^ 2 < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hMc
    nlinarith
  calc (T : ℝ)⁻¹ * |Spart D T ω| ≤ (T : ℝ)⁻¹ * (|Spart D (m ^ 2) ω| + c * (2 * m)) :=
        mul_le_mul_of_nonneg_left hST (by positivity)
    _ ≤ ((m : ℝ) ^ 2)⁻¹ * (|Spart D (m ^ 2) ω| + c * (2 * m)) := by
        apply mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hTm) (by positivity)
    _ = |Spart D (m ^ 2) ω| / (m : ℝ) ^ 2 + c * (2 * m) / (m : ℝ) ^ 2 := by
        field_simp
    _ < ε / 2 + ε / 2 := by
        apply add_lt_add _ hcm
        rw [div_lt_iff₀ (by positivity)]
        calc |Spart D (m ^ 2) ω| < 1 / ((k : ℝ) + 1) * (m : ℝ) ^ 2 := hsq
          _ ≤ ε / 2 * (m : ℝ) ^ 2 := by
              apply mul_le_mul_of_nonneg_right hk'.le (by positivity)
    _ = ε := by ring

end SMPG
