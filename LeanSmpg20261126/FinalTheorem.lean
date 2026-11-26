import LeanSmpg20261126.Behavioral
import LeanSmpg20261126.MainTheorem

/-!
# Theorem 1.1 (correctness), literal form

For every finite turn-based stochastic mean-payoff game in the paper's input class, the
algorithm of Sections 3–4 (the shrinking loop on `F(t) = S f_{1/N}(t/S)` with the paper's
constants, using Procedure L) terminates, and every run outputs exactly

  `U = { i : val(i) ≥ 0 }`,  `val(i) = sup_σ inf_τ E_{i,σ,τ}[liminf T⁻¹ ∑_{t<T} w(e_t)]`

over behavioural strategies — including the vertices of value zero.
-/

open MeasureTheory Filter Topology Finset ProbabilityTheory

namespace SMPG

variable {n : ℕ}

namespace Game

theorem theorem11_literal (G : Game n) (hn : 0 < n) (W : ℤ) (hW : 0 ≤ W)
    (hw : ∀ i e, |G.w i e| ≤ W)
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
    ∃ Fop : DiscMap n,
      (∀ t i, Fop.F t i = S * G.f (1 / N) (fun j => t j / S) i) ∧
      (∃ A' h' d', Shrink Fop K (fun _ => -J) 128 d0 A' h' d') ∧
      ∀ A' h' d', Shrink Fop K (fun _ => -J) 128 d0 A' h' d' →
        ∀ i, (-8 * K ≤ A' i ↔ 0 ≤ G.val W i) := by
  intro A0 H N K S J hd0
  have hA0pos : 0 < A0 := by positivity
  have hHR1 : (1 : ℝ) ≤ H := by
    have : 1 ≤ H := by
      have : 1 ≤ A0 := hA0pos
      simp only [H]; nlinarith
    exact_mod_cast this
  obtain ⟨Gv, herr, hval⟩ := val_eq_G G hn W hW hw Q hQ qz hq0 hqsum hqp (H : ℝ)
    (le_of_eq (by simp only [H, A0]; push_cast; ring))
  obtain ⟨Gv', Fop, -, -, herr', hF, hex, hruns⟩ :=
    theorem11_full G hn W hW hw Q hQ qz hq0 hqsum hqp d0 hd0
  have hEq : Gv' = Gv := gain_unique G (H : ℝ) (by linarith) Gv' Gv herr' herr hHR1
  refine ⟨Fop, hF, hex, fun A' h' d' hs i => ?_⟩
  rw [hval i, ← hEq]
  exact hruns A' h' d' hs i

end Game

end SMPG
