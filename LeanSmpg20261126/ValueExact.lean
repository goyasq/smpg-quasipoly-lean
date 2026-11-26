import LeanSmpg20261126.Expectation
import LeanSmpg20261126.PlayExists

/-!
# The value, with plays defined up to null sets, and non-vacuity

`value_literal2` is `value_literal` for `Play2` (moves and strategy compliance hold a.s.).
`value_exact` uses the plays constructed in `PlayExists` (Ionescu–Tulcea) to show that the
statements are not vacuous: when both players follow `σ`, the expected mean payoff from `i₀`
equals `G_{i₀}` exactly.
-/

open MeasureTheory Filter Topology Finset ProbabilityTheory

namespace SMPG

variable {n : ℕ}

namespace Game

/-- **(2.5), literal form.** For plays started at vertex `i`: if Max follows `σ` then
`E[liminf T⁻¹ ∑ r_t] ≥ G_i`; if Min follows `σ` then `E[liminf T⁻¹ ∑ r_t] ≤ G_i`. -/
theorem value_literal2 (G : Game n) (hn : 0 < n) (W : ℤ) (hW : 0 ≤ W) (hw : ∀ i e, |G.w i e| ≤ W)
    (Q : ℤ) (hQ : 0 < Q) (qz : (i : Fin n) → Fin (G.deg i) → ℤ) (hq0 : ∀ i e, 0 ≤ qz i e)
    (hqsum : ∀ i, G.kind i = 2 → ∑ e, qz i e = Q)
    (hqp : ∀ i e, G.kind i = 2 → (qz i e : ℝ) = Q * (G.p i e : ℝ))
    (H : ℝ) (hH : ((W : ℝ) + 4) * ((n.factorial : ℤ) * (Q * (3 + W)) ^ n : ℤ) ≤ H) :
    ∃ (σ : (i : Fin n) → Fin (G.deg i)) (Gv : Fin n → ℝ),
      (∀ u : ℝ, 0 < u → u ≤ 1 / (2 * H) → ∀ v, G.f u v = v → ∀ i, |v i - Gv i| ≤ 2 * H * u) ∧
      (∀ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ℱ : Filtration ℕ m0) (X : ℕ → Ω → Fin n) (r : ℕ → Ω → ℝ) (i : Fin n),
        G.Play2 μ ℱ X r → (∀ t ω, |r t ω| ≤ W) → (∀ᵐ ω ∂μ, X 0 ω = i) →
        (∀ᵐ ω ∂μ, ∀ t, G.kind (X t ω) = 0 →
          X (t + 1) ω = G.tgt (X t ω) (σ _) ∧ r t ω = G.w (X t ω) (σ _)) →
        Gv i ≤ ∫ ω, liminf (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T, r t ω) atTop ∂μ) ∧
      (∀ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ℱ : Filtration ℕ m0) (X : ℕ → Ω → Fin n) (r : ℕ → Ω → ℝ) (i : Fin n),
        G.Play2 μ ℱ X r → (∀ t ω, |r t ω| ≤ W) → (∀ᵐ ω ∂μ, X 0 ω = i) →
        (∀ᵐ ω ∂μ, ∀ t, G.kind (X t ω) = 1 →
          X (t + 1) ω = G.tgt (X t ω) (σ _) ∧ r t ω = G.w (X t ω) (σ _)) →
        ∫ ω, liminf (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T, r t ω) atTop ∂μ ≤ Gv i) := by
  obtain ⟨σ, Gv, -, -, herr, hmax, hmin⟩ := value_eq_G2 G hn W hW hw Q hQ qz hq0 hqsum hqp H hH
  have hWR : (0 : ℝ) ≤ W := by exact_mod_cast hW
  set Γ : ℝ := ∑ j, |Gv j| with hΓ
  have hGb : ∀ j, |Gv j| ≤ Γ := fun j =>
    single_le_sum (f := fun j => |Gv j|) (fun _ _ => abs_nonneg _) (mem_univ j)
  have hmeasA : ∀ {Ω : Type} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
      {X : ℕ → Ω → Fin n} {r : ℕ → Ω → ℝ}, G.Play2 μ ℱ X r →
      ∀ T : ℕ, Measurable (fun ω => (T : ℝ)⁻¹ * ∑ t ∈ range T, r t ω) := by
    intro Ω m0 μ ℱ X r hp T
    apply Measurable.const_mul
    exact Finset.measurable_sum _ (fun t _ => ((hp.measr t).mono (ℱ.le (t + 1))).measurable)
  have hZm : ∀ {Ω : Type} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
      {X : ℕ → Ω → Fin n} {r : ℕ → Ω → ℝ}, G.Play2 μ ℱ X r → ∀ (s : ℝ) t,
      StronglyMeasurable (fun ω => s * Gv (X t ω)) := by
    intro Ω m0 μ ℱ X r hp s t
    exact (((measurable_of_countable (fun j => s * Gv j)).comp (hp.measX t)).mono
      (ℱ.le t) le_rfl).stronglyMeasurable
  refine ⟨σ, Gv, herr, ?_, ?_⟩
  · intro Ω m0 μ _ ℱ X r i hp hrW h0 hσ
    obtain ⟨hae, hE⟩ := hmax Ω m0 μ ℱ X r hp hrW hσ
    have hE' : Gv i ≤ ∫ ω, ℱ.limitProcess (fun t ω => Gv (X t ω)) μ ω ∂μ := by
      have : ∫ ω, Gv (X 0 ω) ∂μ = Gv i := by
        have hc : (fun ω => Gv (X 0 ω)) =ᵐ[μ] (fun _ => Gv i) :=
          h0.mono (fun ω hω => by show Gv (X 0 ω) = Gv i; rw [hω])
        rw [integral_congr_ae hc]; simp
      linarith
    have hint := limitProcess_integrable (μ := μ) ℱ (fun t ω => Gv (X t ω)) Γ
      (fun t => by simpa using hZm hp 1 t) (fun t ω => hGb _)
    exact integral_liminf_ge _ W _ _ (hmeasA hp) (fun T ω => avg_bound r W hWR hrW T ω)
      hint hae hE'
  · intro Ω m0 μ _ ℱ X r i hp hrW h0 hσ
    obtain ⟨hae, hE⟩ := hmin Ω m0 μ ℱ X r hp hrW hσ
    have hint := limitProcess_integrable (μ := μ) ℱ (fun t ω => -Gv (X t ω)) Γ
      (fun t => by simpa using hZm hp (-1) t) (fun t ω => by rw [abs_neg]; exact hGb _)
    have hE' : ∫ ω, -ℱ.limitProcess (fun t ω => -Gv (X t ω)) μ ω ∂μ ≤ Gv i := by
      have : ∫ ω, Gv (X 0 ω) ∂μ = Gv i := by
        have hc : (fun ω => Gv (X 0 ω)) =ᵐ[μ] (fun _ => Gv i) :=
          h0.mono (fun ω hω => by show Gv (X 0 ω) = Gv i; rw [hω])
        rw [integral_congr_ae hc]; simp
      rw [integral_neg]; linarith
    exact integral_liminf_le _ W _ _ (hmeasA hp) (fun T ω => avg_bound r W hWR hrW T ω)
      hint.neg hae hE'


/-- **Non-vacuity**: for the constructed plays in which both players follow `σ`, the expected
mean payoff from `i₀` is exactly `G_{i₀}`. -/
theorem value_exact (G : Game n) (hn : 0 < n) (W : ℤ) (hW : 0 ≤ W) (hw : ∀ i e, |G.w i e| ≤ W)
    (Q : ℤ) (hQ : 0 < Q) (qz : (i : Fin n) → Fin (G.deg i) → ℤ) (hq0 : ∀ i e, 0 ≤ qz i e)
    (hqsum : ∀ i, G.kind i = 2 → ∑ e, qz i e = Q)
    (hqp : ∀ i e, G.kind i = 2 → (qz i e : ℝ) = Q * (G.p i e : ℝ))
    (H : ℝ) (hH : ((W : ℝ) + 4) * ((n.factorial : ℤ) * (Q * (3 + W)) ^ n : ℤ) ≤ H) :
    ∃ (σ : (i : Fin n) → Fin (G.deg i)) (Gv : Fin n → ℝ),
      (∀ u : ℝ, 0 < u → u ≤ 1 / (2 * H) → ∀ v, G.f u v = v → ∀ i, |v i - Gv i| ≤ 2 * H * u) ∧
      ∀ i0 : Fin n,
        ∫ (ω : ℕ → St n), liminf (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T, ((cz W (ω (t + 1)).2 : ℤ) : ℝ)) atTop
          ∂(Kernel.traj (G.kern σ) 0 (fun _ => ((i0, 0) : St n)) : Measure (ℕ → St n)) = Gv i0 := by
  obtain ⟨σ, Gv, herr, hmax, hmin⟩ := value_literal2 G hn W hW hw Q hQ qz hq0 hqsum hqp H hH
  refine ⟨σ, Gv, herr, fun i0 => ?_⟩
  obtain ⟨hp, hrW, h0, hboth⟩ := play_exists G W hW hw σ i0
  have hfmax : ∀ᵐ (ω : ℕ → St n) ∂(Kernel.traj (G.kern σ) 0 (fun _ => ((i0, 0) : St n))), ∀ t,
      G.kind (ω t).1 = 0 → (ω (t + 1)).1 = G.tgt (ω t).1 (σ _) ∧
        ((cz W (ω (t + 1)).2 : ℤ) : ℝ) = G.w (ω t).1 (σ _) := by
    filter_upwards [hboth] with ω hω t hk
    exact hω t (by rw [hk]; decide)
  have hfmin : ∀ᵐ (ω : ℕ → St n) ∂(Kernel.traj (G.kern σ) 0 (fun _ => ((i0, 0) : St n))), ∀ t,
      G.kind (ω t).1 = 1 → (ω (t + 1)).1 = G.tgt (ω t).1 (σ _) ∧
        ((cz W (ω (t + 1)).2 : ℤ) : ℝ) = G.w (ω t).1 (σ _) := by
    filter_upwards [hboth] with ω hω t hk
    exact hω t (by rw [hk]; decide)
  have a := hmax (ℕ → St n) _ _ _ _ _ i0 hp hrW h0 hfmax
  have b := hmin (ℕ → St n) _ _ _ _ _ i0 hp hrW h0 hfmin
  exact le_antisymm b a

end Game

end SMPG
