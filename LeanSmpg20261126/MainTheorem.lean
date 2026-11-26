import LeanSmpg20261126.Value
import LeanSmpg20261126.Theorem11Full

/-!
# Main theorem: correctness of the algorithm of Theorem 1.1

For every finite turn-based stochastic mean-payoff game (integer rewards `|w| ≤ W`,
rational chance probabilities with common denominator `Q`), there are a pure positional
choice `σ` and a vector `G` such that
* **`G` is the value** (process form of Theorem 2.1 / (2.5)): if Max follows `σ`, every play
  has a.s. `liminf T⁻¹∑ r_t ≥ G_∞` with `E G_∞ ≥ E G(X_0)`; if Min follows `σ`, every play has
  a.s. `limsup T⁻¹∑ r_t ≤ -L'_∞` with `-E L'_∞ ≤ E G(X_0)`;
* **the algorithm decides `G ≥ 0`** (Sections 3–4): the shrinking loop of Section 4.2 with the
  paper's constants terminates, and every run outputs exactly `{ i : G_i ≥ 0 }`.

Not covered: the running-time bound of Theorem 1.1 (Section 4.3), and the routine
measure-theoretic fact that every pair of behavioural strategies induces a play.
-/

open MeasureTheory Filter Topology Finset

namespace SMPG

variable {n : ℕ}

namespace Game

/-- the vector `G` is pinned down by the error bound -/
theorem gain_unique (G : Game n) (H : ℝ) (hH : 0 < H) (G1 G2 : Fin n → ℝ)
    (h1 : ∀ u : ℝ, 0 < u → u ≤ 1 / (2 * H) → ∀ v, G.f u v = v → ∀ i, |v i - G1 i| ≤ 2 * H * u)
    (h2 : ∀ u : ℝ, 0 < u → u ≤ 1 / (2 * H) → ∀ v, G.f u v = v → ∀ i, |v i - G2 i| ≤ 2 * H * u)
    (hH1 : 1 ≤ H) : G1 = G2 := by
  funext i
  have hδ : (0 : ℝ) < 1 / (2 * H) := by positivity
  apply sub_eq_zero.mp
  apply eq_zero_of_abs_le_mul (G1 i - G2 i) (4 * H) (1 / (2 * H)) hδ
  intro u hu0 hu
  have hu1 : u < 1 := by
    have : 1 / (2 * H) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  obtain ⟨v, hv⟩ := (G.toDiscMap u hu0 hu1).exists_fixed
  have a := h1 u hu0 hu v hv i
  have b := h2 u hu0 hu v hv i
  have t1 := abs_sub_le (G1 i) (v i) (G2 i)
  have t2 : |G1 i - v i| = |v i - G1 i| := abs_sub_comm _ _
  linarith

/-- **Main theorem.** -/
theorem main_theorem (G : Game n) (hn : 0 < n) (W : ℤ) (hW : 0 ≤ W) (hw : ∀ i e, |G.w i e| ≤ W)
    (Q : ℤ) (hQ : 0 < Q) (qz : (i : Fin n) → Fin (G.deg i) → ℤ) (hq0 : ∀ i e, 0 ≤ qz i e)
    (hqsum : ∀ i, G.kind i = 2 → ∑ e, qz i e = Q)
    (hqp : ∀ i e, G.kind i = 2 → (qz i e : ℝ) = Q * (G.p i e : ℝ)) (d0 : ℕ) :
    let A0 : ℤ := (n.factorial : ℤ) * (Q * (3 + W)) ^ n
    let H : ℤ := (W + 4) * A0
    let N : ℤ := 32 * H ^ 2
    let K : ℤ := 256 * (N + 1)
    let S : ℤ := 16 * H * K
    let J : ℤ := S * W + N + 1
    2 * J ≤ 128 * 2 ^ d0 →
    ∃ (σ : (i : Fin n) → Fin (G.deg i)) (Gv : Fin n → ℝ) (Fop : DiscMap n),
      -- G is the value
      (∀ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ℱ : Filtration ℕ m0) (X : ℕ → Ω → Fin n) (r : ℕ → Ω → ℝ), G.Play μ ℱ X r →
        (∀ t ω, G.kind (X t ω) = 0 →
          X (t + 1) ω = G.tgt (X t ω) (σ _) ∧ r t ω = G.w (X t ω) (σ _)) →
        (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
          ℱ.limitProcess (fun t ω => Gv (X t ω)) μ ω - ε ≤ (T : ℝ)⁻¹ * ∑ t ∈ range T, r t ω) ∧
        ∫ ω, Gv (X 0 ω) ∂μ ≤ ∫ ω, ℱ.limitProcess (fun t ω => Gv (X t ω)) μ ω ∂μ) ∧
      (∀ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ℱ : Filtration ℕ m0) (X : ℕ → Ω → Fin n) (r : ℕ → Ω → ℝ), G.Play μ ℱ X r →
        (∀ t ω, G.kind (X t ω) = 1 →
          X (t + 1) ω = G.tgt (X t ω) (σ _) ∧ r t ω = G.w (X t ω) (σ _)) →
        (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
          (T : ℝ)⁻¹ * ∑ t ∈ range T, r t ω ≤
            -ℱ.limitProcess (fun t ω => -Gv (X t ω)) μ ω + ε) ∧
        -∫ ω, ℱ.limitProcess (fun t ω => -Gv (X t ω)) μ ω ∂μ ≤ ∫ ω, Gv (X 0 ω) ∂μ) ∧
      -- the algorithm
      (∀ t i, Fop.F t i = S * G.f (1 / N) (fun j => t j / S) i) ∧
      (∃ A' h' d', Shrink Fop K (fun _ => -J) 128 d0 A' h' d') ∧
      ∀ A' h' d', Shrink Fop K (fun _ => -J) 128 d0 A' h' d' →
        ∀ i, (-8 * K ≤ A' i ↔ 0 ≤ Gv i) := by
  intro A0 H N K S J hd0
  have hA0pos : 0 < A0 := by positivity
  have hHR1 : (1 : ℝ) ≤ H := by
    have : 1 ≤ H := by
      have : 1 ≤ A0 := hA0pos
      simp only [H]; nlinarith
    exact_mod_cast this
  obtain ⟨σ, Gv, -, -, herr, hmax, hmin⟩ := value_eq_G G hn W hW hw Q hQ qz hq0 hqsum hqp (H : ℝ)
    (le_of_eq (by simp only [H, A0]; push_cast; ring))
  obtain ⟨Gv', Fop, -, -, herr', hF, hex, hruns⟩ :=
    theorem11_full G hn W hW hw Q hQ qz hq0 hqsum hqp d0 hd0
  have hEq : Gv' = Gv := gain_unique G (H : ℝ) (by linarith) Gv' Gv herr' herr hHR1
  rw [hEq] at hruns
  exact ⟨σ, Gv, Fop, hmax, hmin, hF, hex, hruns⟩

end Game

end SMPG
