import Mathlib

/-!
# Lemma 2.2 (finite-valued submartingales)

Let `(Z_t)` be a submartingale with respect to a filtration, taking values in a fixed finite
set of reals. Then almost surely `Z_t` is eventually constant (equal to its limit `Z_∞`), and
`E Z_∞ ≥ E Z_0`.  (The paper proves this with an elementary square-increment argument; here we
use Mathlib's martingale convergence theorem, which gives the same statement.)
-/

open MeasureTheory Filter Topology

namespace SMPG

/-- a convergent sequence in a finite set of reals is eventually equal to its limit -/
theorem eventually_eq_of_tendsto_finite (S : Finset ℝ) (z : ℕ → ℝ) (hz : ∀ t, z t ∈ S) (L : ℝ)
    (hL : Tendsto z atTop (𝓝 L)) : ∃ T, ∀ t ≥ T, z t = L := by
  classical
  by_cases hS' : (S.erase L).Nonempty
  · set δ := (S.erase L).inf' hS' (fun s => |s - L|) with hδ
    have hδpos : 0 < δ := by
      rw [hδ, Finset.lt_inf'_iff]
      intro s hs
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hs))
    have hev : ∀ᶠ t in atTop, |z t - L| < δ := by
      have := (Metric.tendsto_nhds.mp hL) δ hδpos
      filter_upwards [this] with t ht
      rwa [Real.dist_eq] at ht
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    refine ⟨T, fun t ht => ?_⟩
    by_contra hne
    have hmem : z t ∈ S.erase L := Finset.mem_erase.mpr ⟨hne, hz t⟩
    have := Finset.inf'_le (fun s => |s - L|) hmem
    have := hT t ht
    linarith
  · refine ⟨0, fun t _ => ?_⟩
    by_contra hne
    exact hS' ⟨z t, Finset.mem_erase.mpr ⟨hne, hz t⟩⟩

/-- **Lemma 2.2.** -/
theorem lemma22 {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ} (hZ : Submartingale Z ℱ μ) (S : Finset ℝ)
    (hS : ∀ t ω, Z t ω ∈ S) :
    (∀ᵐ ω ∂μ, ∃ T, ∀ t ≥ T, Z t ω = ℱ.limitProcess Z μ ω) ∧
    ∫ ω, Z 0 ω ∂μ ≤ ∫ ω, ℱ.limitProcess Z μ ω ∂μ := by
  set B : ℝ := ∑ s ∈ S, |s| with hB
  have hbound : ∀ t ω, |Z t ω| ≤ B := fun t ω =>
    Finset.single_le_sum (f := fun s => |s|) (fun s _ => abs_nonneg s) (hS t ω)
  have hmeas : ∀ t, AEStronglyMeasurable (Z t) μ :=
    fun t => ((hZ.1 t).mono (ℱ.le t)).aestronglyMeasurable
  have hL1 : ⨆ n, eLpNorm (Z n) 1 μ < ⊤ := by
    have : ∀ n, eLpNorm (Z n) 1 μ ≤ ENNReal.ofReal B := by
      intro n
      have h := eLpNorm_le_of_ae_bound (p := 1) (hmeas n)
        (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hbound n ω))
      simpa using h
    exact lt_of_le_of_lt (iSup_le this) ENNReal.ofReal_lt_top
  have hconv := hZ.ae_tendsto_limitProcess hL1
  refine ⟨?_, ?_⟩
  · filter_upwards [hconv] with ω hω
    exact eventually_eq_of_tendsto_finite S (fun t => Z t ω) (fun t => hS t ω) _ hω
  · have hmono : ∀ t, ∫ ω, Z 0 ω ∂μ ≤ ∫ ω, Z t ω ∂μ := by
      intro t
      have := hZ.setIntegral_le (Nat.zero_le t) (MeasurableSet.univ)
      simpa using this
    have hlim : Tendsto (fun t => ∫ ω, Z t ω ∂μ) atTop (𝓝 (∫ ω, ℱ.limitProcess Z μ ω ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => B) hmeas (integrable_const B)
        (fun t => Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hbound t ω)) hconv
    exact ge_of_tendsto' hlim hmono

end SMPG
