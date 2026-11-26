import LeanSmpg20261126.MainTheorem

/-!
# From the almost-sure bounds to the expected-liminf statement of (2.5)

If `T⁻¹ ∑_{t<T} r_t` is bounded, a.s. eventually `≥ L - ε` for every `ε`, and `E L ≥ c`, then
`E[liminf_T T⁻¹ ∑_{t<T} r_t] ≥ c`.  Symmetrically for upper bounds.  Hence, for plays started
at a fixed vertex `i`, Max following `σ` guarantees `E[MP] ≥ G_i` and Min following `σ`
guarantees `E[MP] ≤ G_i`, with `MP = liminf` of the averages as in the paper.
-/

open MeasureTheory Filter Topology Finset

namespace SMPG

variable {Ω : Type} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem liminf_ge_of_eventually (a : ℕ → ℝ) (B L : ℝ) (hb : ∀ T, |a T| ≤ B)
    (h : ∀ ε > 0, ∀ᶠ T in atTop, L - ε ≤ a T) : L ≤ liminf a atTop := by
  have hcob : IsCoboundedUnder (· ≥ ·) atTop a :=
    isCoboundedUnder_ge_of_le atTop (fun T => (abs_le.mp (hb T)).2)
  apply le_of_forall_pos_lt_add
  intro ε hε
  have := le_liminf_of_le hcob (h (ε / 2) (half_pos hε))
  linarith

theorem limsup_le_of_eventually (a : ℕ → ℝ) (B L : ℝ) (hb : ∀ T, |a T| ≤ B)
    (h : ∀ ε > 0, ∀ᶠ T in atTop, a T ≤ L + ε) : limsup a atTop ≤ L := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop a :=
    isCoboundedUnder_le_of_le atTop (fun T => (abs_le.mp (hb T)).1)
  apply le_of_forall_pos_lt_add
  intro ε hε
  have := limsup_le_of_le hcob (h (ε / 2) (half_pos hε))
  linarith

theorem liminf_le_limsup_of_bdd (a : ℕ → ℝ) (B : ℝ) (hb : ∀ T, |a T| ≤ B) :
    liminf a atTop ≤ limsup a atTop :=
  liminf_le_limsup (isBoundedUnder_of ⟨B, fun T => (abs_le.mp (hb T)).2⟩)
    (isBoundedUnder_of ⟨-B, fun T => (abs_le.mp (hb T)).1⟩)

/-- expected liminf lower bound -/
theorem integral_liminf_ge (a : ℕ → Ω → ℝ) (B : ℝ) (L : Ω → ℝ) (c : ℝ)
    (hm : ∀ T, Measurable (a T)) (hb : ∀ T ω, |a T ω| ≤ B) (hL : Integrable L μ)
    (hae : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ T in atTop, L ω - ε ≤ a T ω) (hc : c ≤ ∫ ω, L ω ∂μ) :
    c ≤ ∫ ω, liminf (fun T => a T ω) atTop ∂μ := by
  have hmeas : Measurable (fun ω => liminf (fun T => a T ω) atTop) := Measurable.liminf hm
  have hbdd : ∀ ω, |liminf (fun T => a T ω) atTop| ≤ B := by
    intro ω
    have h1 := liminf_le_limsup_of_bdd (fun T => a T ω) B (hb · ω)
    have h2 : liminf (fun T => a T ω) atTop ≥ -B :=
      le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (fun T => (abs_le.mp (hb T ω)).2))
        (Eventually.of_forall (fun T => (abs_le.mp (hb T ω)).1))
    have h3 : limsup (fun T => a T ω) atTop ≤ B :=
      limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun T => (abs_le.mp (hb T ω)).1))
        (Eventually.of_forall (fun T => (abs_le.mp (hb T ω)).2))
    rw [abs_le]; constructor <;> linarith
  have hint : Integrable (fun ω => liminf (fun T => a T ω) atTop) μ :=
    Integrable.of_bound hmeas.aestronglyMeasurable B
      (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hbdd ω))
  refine le_trans hc (integral_mono_ae hL hint ?_)
  filter_upwards [hae] with ω hω
  exact liminf_ge_of_eventually (fun T => a T ω) B (L ω) (hb · ω) hω

/-- expected liminf upper bound -/
theorem integral_liminf_le (a : ℕ → Ω → ℝ) (B : ℝ) (U : Ω → ℝ) (c : ℝ)
    (hm : ∀ T, Measurable (a T)) (hb : ∀ T ω, |a T ω| ≤ B) (hU : Integrable U μ)
    (hae : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ T in atTop, a T ω ≤ U ω + ε) (hc : ∫ ω, U ω ∂μ ≤ c) :
    ∫ ω, liminf (fun T => a T ω) atTop ∂μ ≤ c := by
  have hmeas : Measurable (fun ω => liminf (fun T => a T ω) atTop) := Measurable.liminf hm
  have hbdd : ∀ ω, |liminf (fun T => a T ω) atTop| ≤ B := by
    intro ω
    have h1 := liminf_le_limsup_of_bdd (fun T => a T ω) B (hb · ω)
    have h2 : liminf (fun T => a T ω) atTop ≥ -B :=
      le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (fun T => (abs_le.mp (hb T ω)).2))
        (Eventually.of_forall (fun T => (abs_le.mp (hb T ω)).1))
    have h3 : limsup (fun T => a T ω) atTop ≤ B :=
      limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun T => (abs_le.mp (hb T ω)).1))
        (Eventually.of_forall (fun T => (abs_le.mp (hb T ω)).2))
    rw [abs_le]; constructor <;> linarith
  have hint : Integrable (fun ω => liminf (fun T => a T ω) atTop) μ :=
    Integrable.of_bound hmeas.aestronglyMeasurable B
      (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hbdd ω))
  refine le_trans (integral_mono_ae hint hU ?_) hc
  filter_upwards [hae] with ω hω
  exact le_trans (liminf_le_limsup_of_bdd (fun T => a T ω) B (hb · ω))
    (limsup_le_of_eventually (fun T => a T ω) B (U ω) (hb · ω) hω)

/-- averages of a bounded reward sequence are bounded and measurable -/
theorem avg_bound (r : ℕ → Ω → ℝ) (W : ℝ) (hW : 0 ≤ W) (hr : ∀ t ω, |r t ω| ≤ W) (T : ℕ) (ω : Ω) :
    |(T : ℝ)⁻¹ * ∑ t ∈ range T, r t ω| ≤ W := by
  rcases Nat.eq_zero_or_pos T with h | h
  · subst h; simp [hW]
  · have hT : (0 : ℝ) < T := by exact_mod_cast h
    rw [abs_mul, abs_inv, abs_of_pos hT, inv_mul_le_iff₀ hT]
    calc |∑ t ∈ range T, r t ω| ≤ ∑ t ∈ range T, |r t ω| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ range T, W := sum_le_sum (fun t _ => hr t ω)
      _ = T * W := by simp

/-- the limit process of a bounded adapted process is integrable -/
theorem limitProcess_integrable (ℱ : Filtration ℕ m0) (Z : ℕ → Ω → ℝ) (B : ℝ)
    (hZ : ∀ t, StronglyMeasurable (Z t)) (hb : ∀ t ω, |Z t ω| ≤ B) :
    Integrable (ℱ.limitProcess Z μ) μ := by
  have hL1 : ⨆ n, eLpNorm (Z n) 1 μ < ⊤ := by
    have : ∀ n, eLpNorm (Z n) 1 μ ≤ ENNReal.ofReal B := by
      intro n
      have h := eLpNorm_le_of_ae_bound (μ := μ) (p := 1) (hZ n).aestronglyMeasurable
        (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hb n ω))
      simpa using h
    exact lt_of_le_of_lt (iSup_le this) ENNReal.ofReal_lt_top
  exact memLp_one_iff_integrable.mp
    (Filtration.memLp_limitProcess_of_eLpNorm_bdd (fun n => (hZ n).aestronglyMeasurable) hL1)

namespace Game

variable {n : ℕ}

/-- **(2.5), literal form.** For plays started at vertex `i`: if Max follows `σ` then
`E[liminf T⁻¹ ∑ r_t] ≥ G_i`; if Min follows `σ` then `E[liminf T⁻¹ ∑ r_t] ≤ G_i`. -/
theorem value_literal (G : Game n) (hn : 0 < n) (W : ℤ) (hW : 0 ≤ W) (hw : ∀ i e, |G.w i e| ≤ W)
    (Q : ℤ) (hQ : 0 < Q) (qz : (i : Fin n) → Fin (G.deg i) → ℤ) (hq0 : ∀ i e, 0 ≤ qz i e)
    (hqsum : ∀ i, G.kind i = 2 → ∑ e, qz i e = Q)
    (hqp : ∀ i e, G.kind i = 2 → (qz i e : ℝ) = Q * (G.p i e : ℝ))
    (H : ℝ) (hH : ((W : ℝ) + 4) * ((n.factorial : ℤ) * (Q * (3 + W)) ^ n : ℤ) ≤ H) :
    ∃ (σ : (i : Fin n) → Fin (G.deg i)) (Gv : Fin n → ℝ),
      (∀ u : ℝ, 0 < u → u ≤ 1 / (2 * H) → ∀ v, G.f u v = v → ∀ i, |v i - Gv i| ≤ 2 * H * u) ∧
      (∀ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ℱ : Filtration ℕ m0) (X : ℕ → Ω → Fin n) (r : ℕ → Ω → ℝ) (i : Fin n),
        G.Play μ ℱ X r → (∀ ω, X 0 ω = i) →
        (∀ t ω, G.kind (X t ω) = 0 →
          X (t + 1) ω = G.tgt (X t ω) (σ _) ∧ r t ω = G.w (X t ω) (σ _)) →
        Gv i ≤ ∫ ω, liminf (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T, r t ω) atTop ∂μ) ∧
      (∀ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ℱ : Filtration ℕ m0) (X : ℕ → Ω → Fin n) (r : ℕ → Ω → ℝ) (i : Fin n),
        G.Play μ ℱ X r → (∀ ω, X 0 ω = i) →
        (∀ t ω, G.kind (X t ω) = 1 →
          X (t + 1) ω = G.tgt (X t ω) (σ _) ∧ r t ω = G.w (X t ω) (σ _)) →
        ∫ ω, liminf (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T, r t ω) atTop ∂μ ≤ Gv i) := by
  obtain ⟨σ, Gv, -, -, herr, hmax, hmin⟩ := value_eq_G G hn W hW hw Q hQ qz hq0 hqsum hqp H hH
  have hWR : (0 : ℝ) ≤ W := by exact_mod_cast hW
  set Γ : ℝ := ∑ j, |Gv j| with hΓ
  have hGb : ∀ j, |Gv j| ≤ Γ := fun j =>
    single_le_sum (f := fun j => |Gv j|) (fun _ _ => abs_nonneg _) (mem_univ j)
  have hrb : ∀ {Ω : Type} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
      {X : ℕ → Ω → Fin n} {r : ℕ → Ω → ℝ}, G.Play μ ℱ X r → ∀ t ω, |r t ω| ≤ W := by
    intro Ω m0 μ ℱ X r hp t ω
    obtain ⟨e, -, hre⟩ := hp.step t ω
    rw [hre]; exact_mod_cast hw _ e
  have hmeasA : ∀ {Ω : Type} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
      {X : ℕ → Ω → Fin n} {r : ℕ → Ω → ℝ}, G.Play μ ℱ X r →
      ∀ T : ℕ, Measurable (fun ω => (T : ℝ)⁻¹ * ∑ t ∈ range T, r t ω) := by
    intro Ω m0 μ ℱ X r hp T
    apply Measurable.const_mul
    exact Finset.measurable_sum _ (fun t _ => ((hp.measr t).mono (ℱ.le (t + 1))).measurable)
  have hZm : ∀ {Ω : Type} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
      {X : ℕ → Ω → Fin n} {r : ℕ → Ω → ℝ}, G.Play μ ℱ X r → ∀ (s : ℝ) t,
      StronglyMeasurable (fun ω => s * Gv (X t ω)) := by
    intro Ω m0 μ ℱ X r hp s t
    exact (((measurable_of_countable (fun j => s * Gv j)).comp (hp.measX t)).mono
      (ℱ.le t) le_rfl).stronglyMeasurable
  refine ⟨σ, Gv, herr, ?_, ?_⟩
  · intro Ω m0 μ _ ℱ X r i hp h0 hσ
    obtain ⟨hae, hE⟩ := hmax Ω m0 μ ℱ X r hp hσ
    have hE' : Gv i ≤ ∫ ω, ℱ.limitProcess (fun t ω => Gv (X t ω)) μ ω ∂μ := by
      have : ∫ ω, Gv (X 0 ω) ∂μ = Gv i := by simp [h0]
      linarith
    have hint := limitProcess_integrable (μ := μ) ℱ (fun t ω => Gv (X t ω)) Γ
      (fun t => by simpa using hZm hp 1 t) (fun t ω => hGb _)
    exact integral_liminf_ge _ W _ _ (hmeasA hp) (fun T ω => avg_bound r W hWR (hrb hp) T ω)
      hint hae hE'
  · intro Ω m0 μ _ ℱ X r i hp h0 hσ
    obtain ⟨hae, hE⟩ := hmin Ω m0 μ ℱ X r hp hσ
    have hint := limitProcess_integrable (μ := μ) ℱ (fun t ω => -Gv (X t ω)) Γ
      (fun t => by simpa using hZm hp (-1) t) (fun t ω => by rw [abs_neg]; exact hGb _)
    have hE' : ∫ ω, -ℱ.limitProcess (fun t ω => -Gv (X t ω)) μ ω ∂μ ≤ Gv i := by
      have : ∫ ω, Gv (X 0 ω) ∂μ = Gv i := by simp [h0]
      rw [integral_neg]; linarith
    exact integral_liminf_le _ W _ _ (hmeasA hp) (fun T ω => avg_bound r W hWR (hrb hp) T ω)
      hint.neg hae hE'

end Game

end SMPG
