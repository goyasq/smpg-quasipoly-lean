import LeanSmpg20261126.Lemma22
import LeanSmpg20261126.Lemma23
import LeanSmpg20261126.Pathwise

/-!
# The pathwise argument of Theorem 2.1, with the deterministic-move hypothesis holding a.s.

Abstract process form. `X_t` (random vertex, `ℱ_t`-measurable), `r_t` (reward of the edge
taken at time `t`, `ℱ_{t+1}`-measurable, bounded), gains `G`, biases `ψ`, and a set of chance
vertices `ch`. Residual `R_t = r_t + ψ(X_{t+1}) - ψ(X_t) - G(X_t)`, gain step
`Δ_t = G(X_{t+1}) - G(X_t)`. Hypotheses (what (2.13)–(2.15) give when Max plays the selected
pure positional strategy and Min plays anything, including history-dependent randomised play):
* at non-chance vertices `Δ_t ≥ 0`, and `Δ_t = 0 ⇒ R_t ≥ 0`;
* at chance vertices `E[Δ_t | ℱ_t] = 0` and `E[R_t | ℱ_t] = 0`.
Conclusion: a.s. `liminf_T T⁻¹ ∑_{t<T} r_t ≥ G_∞` (written with `ε`), and `E G_∞ ≥ E G(X_0)`.
-/

open MeasureTheory Filter Topology Finset

namespace SMPG

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ}

theorem sum_ite_lt_le' (T T0 : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∑ t ∈ range T, (if t < T0 then a else 0) ≤ T0 * a := by
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ ha
  have : ((range T).filter (· < T0)).card ≤ T0 := by
    calc ((range T).filter (· < T0)).card ≤ (range T0).card := by
          apply card_le_card; intro t ht
          simp only [mem_filter, mem_range] at ht ⊢; exact ht.2
      _ = T0 := card_range T0
  exact_mod_cast this

set_option maxHeartbeats 4000000 in
theorem pathwise_guarantee_ae (ℱ : Filtration ℕ m0) (X : ℕ → Ω → Fin n) (r : ℕ → Ω → ℝ)
    (G ψ : Fin n → ℝ) (ch : Fin n → Bool) (Rb : ℝ)
    (hX : ∀ t, Measurable[ℱ t] (X t)) (hr : ∀ t, StronglyMeasurable[ℱ (t + 1)] (r t))
    (hrb : ∀ t ω, |r t ω| ≤ Rb)
    (hdet : ∀ᵐ ω ∂μ, ∀ t, ch (X t ω) = false →
      0 ≤ G (X (t + 1) ω) - G (X t ω) ∧
      (G (X (t + 1) ω) = G (X t ω) → 0 ≤ r t ω + ψ (X (t + 1) ω) - ψ (X t ω) - G (X t ω)))
    (hchG : ∀ t, μ[fun ω => if ch (X t ω) then G (X (t + 1) ω) - G (X t ω) else 0 | ℱ t] =ᵐ[μ] 0)
    (hchR : ∀ t, μ[fun ω => if ch (X t ω) then
      r t ω + ψ (X (t + 1) ω) - ψ (X t ω) - G (X t ω) else 0 | ℱ t] =ᵐ[μ] 0) :
    (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
      ℱ.limitProcess (fun t ω => G (X t ω)) μ ω - ε ≤ (T : ℝ)⁻¹ * ∑ t ∈ range T, r t ω) ∧
    ∫ ω, G (X 0 ω) ∂μ ≤ ∫ ω, ℱ.limitProcess (fun t ω => G (X t ω)) μ ω ∂μ := by
  -- bounds
  set Γ : ℝ := ∑ i, |G i| with hΓ
  set Ψ : ℝ := ∑ i, |ψ i| with hΨ
  have hGb : ∀ i, |G i| ≤ Γ := fun i =>
    single_le_sum (f := fun i => |G i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have hψb : ∀ i, |ψ i| ≤ Ψ := fun i =>
    single_le_sum (f := fun i => |ψ i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have hΓ0 : 0 ≤ Γ := sum_nonneg (fun _ _ => abs_nonneg _)
  have hΨ0 : 0 ≤ Ψ := sum_nonneg (fun _ _ => abs_nonneg _)
  have hRb0 : 0 ≤ Rb := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact le_trans (abs_nonneg _) (hrb 0 ω)
  -- measurability helpers
  have hX1 : ∀ t, Measurable[ℱ (t + 1)] (X t) := fun t => (hX t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
  have mPair : ∀ (g : Fin n × Fin n → ℝ) t,
      StronglyMeasurable[ℱ (t + 1)] (fun ω => g (X t ω, X (t + 1) ω)) :=
    fun g t => ((measurable_of_countable g).comp ((hX1 t).prodMk (hX (t + 1)))).stronglyMeasurable
  have mOne : ∀ (g : Fin n → ℝ) t, StronglyMeasurable[ℱ t] (fun ω => g (X t ω)) :=
    fun g t => ((measurable_of_countable g).comp (hX t)).stronglyMeasurable
  have bdd_int : ∀ (g : Ω → ℝ) (B : ℝ), StronglyMeasurable g → (∀ ω, |g ω| ≤ B) → Integrable g μ :=
    fun g B hg hb => Integrable.of_bound hg.aestronglyMeasurable B
      (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hb ω))
  set Z : ℕ → Ω → ℝ := fun t ω => G (X t ω) with hZ
  have hZm : ∀ t, StronglyMeasurable (Z t) := fun t => (mOne G t).mono (ℱ.le t)
  have hZi : ∀ t, Integrable (Z t) μ := fun t => bdd_int _ Γ (hZm t) (fun ω => hGb _)
  -- Step 1: Z is a submartingale
  have hsub : Submartingale Z ℱ μ := by
    refine submartingale_nat (fun t => mOne G t) hZi (fun t => ?_)
    set A : Ω → ℝ := fun ω => if ch (X t ω) then G (X (t + 1) ω) - G (X t ω) else 0 with hA
    set B : Ω → ℝ := fun ω => if ch (X t ω) then 0 else G (X (t + 1) ω) - G (X t ω) with hB
    have hAm : StronglyMeasurable A :=
      (mPair (fun p => if ch p.1 then G p.2 - G p.1 else 0) t).mono (ℱ.le _)
    have hBm : StronglyMeasurable B :=
      (mPair (fun p => if ch p.1 then 0 else G p.2 - G p.1) t).mono (ℱ.le _)
    have hΔb : ∀ i j, |G j - G i| ≤ 2 * Γ := fun i j => by
      have := abs_sub (G j) (G i); linarith [hGb i, hGb j]
    have hAb : ∀ ω, |A ω| ≤ 2 * Γ := fun ω => by
      simp only [hA]; split_ifs
      · exact hΔb _ _
      · rw [abs_zero]; linarith
    have hBb : ∀ ω, |B ω| ≤ 2 * Γ := fun ω => by
      simp only [hB]; split_ifs
      · rw [abs_zero]; linarith
      · exact hΔb _ _
    have hAi : Integrable A μ := bdd_int _ (2 * Γ) hAm hAb
    have hBi : Integrable B μ := bdd_int _ (2 * Γ) hBm hBb
    have hsplit : Z (t + 1) = Z t + A + B := by
      funext ω; simp only [hZ, hA, hB, Pi.add_apply]; split_ifs <;> ring
    have hB0 : 0 ≤ᵐ[μ] B := by
      filter_upwards [hdet] with ω hω
      simp only [hB, Pi.zero_apply]; split_ifs with hc
      · exact le_refl 0
      · exact (hω t (by simpa using hc)).1
    have h3 : μ[Z t | ℱ t] = Z t := condExp_of_stronglyMeasurable (ℱ.le t) (mOne G t) (hZi t)
    have hce : μ[Z (t + 1) | ℱ t] =ᵐ[μ] Z t + μ[A | ℱ t] + μ[B | ℱ t] := by
      rw [hsplit]
      refine (condExp_add ((hZi t).add hAi) hBi (ℱ t)).trans ?_
      refine EventuallyEq.add ?_ EventuallyEq.rfl
      refine (condExp_add (hZi t) hAi (ℱ t)).trans ?_
      rw [h3]
    filter_upwards [hce, hchG t, condExp_nonneg (m := ℱ t) hB0] with ω h1 h2 h3'
    show Z t ω ≤ μ[Z (t + 1) | ℱ t] ω
    rw [h1]
    simp only [Pi.add_apply]
    have h2' : μ[A | ℱ t] ω = 0 := h2
    have h3'' : 0 ≤ μ[B | ℱ t] ω := h3'
    linarith
  -- Step 2: Lemma 2.2
  obtain ⟨hev, hE⟩ := lemma22 hsub (univ.image G) (fun t ω => mem_image_of_mem G (mem_univ _))
  -- Step 3: Lemma 2.3 for the chance residuals
  set c : ℝ := Rb + 2 * Ψ + Γ with hc
  set Dm : ℕ → Ω → ℝ := fun t ω => if ch (X t ω) then
    r t ω + ψ (X (t + 1) ω) - ψ (X t ω) - G (X t ω) else 0 with hDm
  have hDmeq : ∀ t, Dm t = fun ω => (fun i => if ch i then (1 : ℝ) else 0) (X t ω) * r t ω +
      (fun p : Fin n × Fin n => if ch p.1 then ψ p.2 - ψ p.1 - G p.1 else 0) (X t ω, X (t + 1) ω) := by
    intro t; funext ω; simp only [hDm]; split_ifs <;> ring
  have hMD : MDiff μ ℱ Dm c := by
    refine ⟨fun t => ?_, fun t ω => ?_, hchR⟩
    · rw [hDmeq t]
      exact (((mOne (fun i => if ch i then (1 : ℝ) else 0) t).mono (ℱ.mono (Nat.le_succ t))).mul
        (hr t)).add (mPair (fun p : Fin n × Fin n => if ch p.1 then ψ p.2 - ψ p.1 - G p.1 else 0) t)
    · simp only [hDm]; split_ifs
      · calc |r t ω + ψ (X (t + 1) ω) - ψ (X t ω) - G (X t ω)|
            ≤ |r t ω| + |ψ (X (t + 1) ω)| + |ψ (X t ω)| + |G (X t ω)| := by
              have a1 := abs_add_le (r t ω + ψ (X (t + 1) ω) - ψ (X t ω)) (-G (X t ω))
              have a2 := abs_add_le (r t ω + ψ (X (t + 1) ω)) (-ψ (X t ω))
              have a3 := abs_add_le (r t ω) (ψ (X (t + 1) ω))
              rw [abs_neg] at a1 a2
              simp only [← sub_eq_add_neg] at a1 a2
              linarith
          _ ≤ c := by linarith [hrb t ω, hψb (X (t + 1) ω), hψb (X t ω), hGb (X t ω)]
      · simp; linarith
  have hlim := lemma23 hMD (by linarith)
  refine ⟨?_, by simpa [hZ] using hE⟩
  -- Step 4: pathwise
  filter_upwards [hev, hlim, hdet] with ω hω1 hω2 hω3
  intro ε hε
  obtain ⟨T0, hT0⟩ := hω1
  set L := ℱ.limitProcess Z μ ω with hL
  have hRD : ∀ t, Dm t ω - (if t < T0 then 2 * c else 0) ≤
      r t ω + ψ (X (t + 1) ω) - ψ (X t ω) - G (X t ω) := by
    intro t
    have hDb : |Dm t ω| ≤ c := hMD.bdd t ω
    have hRb' : |r t ω + ψ (X (t + 1) ω) - ψ (X t ω) - G (X t ω)| ≤ c := by
      have a1 := abs_add_le (r t ω + ψ (X (t + 1) ω) - ψ (X t ω)) (-G (X t ω))
      have a2 := abs_add_le (r t ω + ψ (X (t + 1) ω)) (-ψ (X t ω))
      have a3 := abs_add_le (r t ω) (ψ (X (t + 1) ω))
      rw [abs_neg] at a1 a2
      simp only [← sub_eq_add_neg] at a1 a2
      linarith [hrb t ω, hψb (X (t + 1) ω), hψb (X t ω), hGb (X t ω)]
    split_ifs with ht
    · have := abs_le.mp hDb; have := abs_le.mp hRb'; linarith
    · push_neg at ht
      simp only [hDm]
      split_ifs with hch
      · simp
      · have hz1 := hT0 t ht
        have hz2 := hT0 (t + 1) (by omega)
        have := (hω3 t (by simpa using hch)).2 (by simp only [hZ] at hz1 hz2; rw [hz1, hz2])
        simpa using this
  have hZL : ∀ t, L - (if t < T0 then 2 * Γ else 0) ≤ G (X t ω) := by
    intro t
    split_ifs with ht
    · have h1 := hGb (X t ω)
      have h2 : |L| ≤ Γ := by
        obtain ⟨i, hi⟩ : ∃ i, L = G i := ⟨X T0 ω, (hT0 T0 le_rfl).symm⟩
        rw [hi]; exact hGb i
      have := abs_le.mp h1; have := abs_le.mp h2; linarith
    · push_neg at ht
      have := hT0 t ht; simp only [hZ] at this; rw [this]; simp
  -- the telescoping identity and the lower bound
  have htel : ∀ T, ∑ t ∈ range T, r t ω =
      ∑ t ∈ range T, (G (X t ω) + (r t ω + ψ (X (t + 1) ω) - ψ (X t ω) - G (X t ω)))
        - (ψ (X T ω) - ψ (X 0 ω)) := by
    intro T
    rw [← sum_range_sub (fun t => ψ (X t ω)), ← sum_sub_distrib]
    apply sum_congr rfl; intro t _; ring
  set K0 : ℝ := T0 * (2 * Γ) + T0 * (2 * c) + 2 * Ψ with hK0
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hlow : ∀ T : ℕ, (T : ℝ) * L + Spart Dm T ω - K0 ≤ ∑ t ∈ range T, r t ω := by
    intro T
    rw [htel T]
    have s1 : ∑ t ∈ range T, (L - (if t < T0 then 2 * Γ else 0)) ≤ ∑ t ∈ range T, G (X t ω) :=
      sum_le_sum (fun t _ => hZL t)
    have s2 : ∑ t ∈ range T, (Dm t ω - (if t < T0 then 2 * c else 0)) ≤
        ∑ t ∈ range T, (r t ω + ψ (X (t + 1) ω) - ψ (X t ω) - G (X t ω)) :=
      sum_le_sum (fun t _ => hRD t)
    rw [sum_sub_distrib] at s1 s2
    have i1 := sum_ite_lt_le' T T0 (2 * Γ) (by linarith)
    have i2 := sum_ite_lt_le' T T0 (2 * c) (by linarith)
    have hψT : |ψ (X T ω) - ψ (X 0 ω)| ≤ 2 * Ψ := by
      have := abs_sub (ψ (X T ω)) (ψ (X 0 ω)); linarith [hψb (X T ω), hψb (X 0 ω)]
    have hψT' := (abs_le.mp hψT).2
    simp only [sum_const, card_range, nsmul_eq_mul] at s1
    unfold Spart
    rw [sum_add_distrib]
    linarith
  -- conclude
  have hev2 : ∀ᶠ T : ℕ in atTop, |(T : ℝ)⁻¹ * Spart Dm T ω| < ε / 2 := by
    have := (Metric.tendsto_nhds.mp hω2) (ε / 2) (half_pos hε)
    filter_upwards [this] with T hT
    rwa [Real.dist_eq, sub_zero] at hT
  obtain ⟨T1, hT1⟩ := exists_nat_gt (2 * K0 / ε)
  filter_upwards [hev2, eventually_ge_atTop (max T1 1)] with T hT hTge
  have hTpos : (0 : ℝ) < T := by
    have : 1 ≤ T := le_trans (le_max_right _ _) hTge
    exact_mod_cast this
  have hTK : K0 / T < ε / 2 := by
    have hT1' : (T1 : ℝ) ≤ T := by exact_mod_cast le_trans (le_max_left _ _) hTge
    rw [div_lt_iff₀ hTpos]
    rw [div_lt_iff₀ hε] at hT1
    nlinarith
  have h1 := hlow T
  have h2 := (abs_lt.mp hT).1
  have h3 : (T : ℝ)⁻¹ * (T * L + Spart Dm T ω - K0) ≤ (T : ℝ)⁻¹ * ∑ t ∈ range T, r t ω :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : (T : ℝ)⁻¹ * (T * L + Spart Dm T ω - K0) = L + (T : ℝ)⁻¹ * Spart Dm T ω - K0 / T := by
    field_simp
  rw [h4] at h3
  show L - ε ≤ _
  linarith

end SMPG
