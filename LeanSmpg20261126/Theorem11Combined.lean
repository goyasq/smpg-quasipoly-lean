import LeanSmpg20261126.FinalTheorem
import LeanSmpg20261126.Quasipoly

/-!
# Theorem 1.1 in one statement (correctness + number of calls of L)

With the paper's constants, the counted shrinking loop on `F(t) = S f_{1/N}(t/S)` has a run;
every such run outputs exactly `{ i : val(i) ≥ 0 }` and calls Procedure L at most
`2^{12 k² + 68 k + 7}` times, `k = log₂(d₀ + n + 2) + 1`. (Bit cost per call not formalized.)
-/

namespace SMPG

variable {n : ℕ}

namespace Game

theorem theorem11_combined (G : Game n) (hn : 0 < n) (W : ℤ) (hW : 0 ≤ W)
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
      (∃ A' h' d' tot, ShrinkN Fop K (fun _ => -J) 128 d0 A' h' d' tot) ∧
      ∀ A' h' d' tot, ShrinkN Fop K (fun _ => -J) 128 d0 A' h' d' tot →
        (∀ i, (-8 * K ≤ A' i ↔ 0 ≤ G.val W i)) ∧
        tot ≤ 2 ^ (12 * (Nat.log 2 (d0 + n + 2) + 1) ^ 2 + 68 * (Nat.log 2 (d0 + n + 2) + 1) + 7) := by
  intro A0 H N K S J hd0
  obtain ⟨Fop, hF, -, hruns⟩ :=
    theorem11_literal G hn W hW hw Q hQ qz hq0 hqsum hqp d0 hd0
  have hA0pos : 0 < A0 := by positivity
  have hK : 256 ≤ K := by
    have : 0 ≤ N := by positivity
    simp only [K]; linarith
  obtain ⟨hex, hb⟩ := calls_quasipoly Fop hn K hK (fun _ => -J) d0
  exact ⟨Fop, hF, hex, fun A' h' d' tot hs =>
    ⟨hruns A' h' d' hs.toShrink, hb A' h' d' tot hs⟩⟩

end Game

end SMPG
