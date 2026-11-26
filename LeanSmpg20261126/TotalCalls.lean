import LeanSmpg20261126.CallCount
import LeanSmpg20261126.Sec4

/-!
# Total number of calls of Procedure L made by the algorithm of Section 4

`ShrinkN` is the loop of Section 4.2 in which every call of L is a counted run `LRunN`; it
records the total number of calls of `L`. Each loop step moves to the next permitted width, so
the potential `128 d + (h - 128)` drops by exactly one: at most `128 d₀` steps (Lemma 4.2).
Combined with `LRunN.calls` and `Bv_uniform_le`:

  total calls `≤ (128 d₀ + 1) · (d₀ + 1) · (1 + (d₀ + 1)(1536 n + 3))^{6 (log₂ n + 1)}`.

With `d₀ = O((L+2)²)` and `n ≤ L` this is `2^{O((log L)²)}` — the quasipolynomial count of
Theorem 1.1. (The polynomial bit cost of each individual call is not formalized.)
-/

open Finset

namespace SMPG

variable {n : ℕ}

inductive ShrinkN (Mp : DiscMap n) (K : ℤ) :
    (Fin n → ℤ) → ℕ → ℕ → (Fin n → ℤ) → ℕ → ℕ → ℕ → Prop
  | done (A : Fin n → ℤ) (h d : ℕ) (hK : (h : ℤ) * 2 ^ d ≤ K) : ShrinkN Mp K A h d A h d 0
  | step (A : Fin n → ℤ) (h d : ℕ) (ℓ : Fin n → Bool) (c : ℕ) (A' : Fin n → ℤ) (h' d' : ℕ)
      (tot : ℕ) (hK : K < (h : ℤ) * 2 ^ d)
      (hrun : LRunN Mp A h d (fun _ => 1 / (n : ℚ)) (fun _ => 1 / (n : ℚ)) ℓ c)
      (rest : ShrinkN Mp K
        (fun i => if ℓ i then A i + ((h : ℤ) * 2 ^ d - (nextH h : ℤ) * 2 ^ nextD h d) else A i)
        (nextH h) (nextD h d) A' h' d' tot) :
      ShrinkN Mp K A h d A' h' d' (c + tot)

theorem ShrinkN.toShrink {Mp : DiscMap n} {K A h d A' h' d' tot}
    (hs : ShrinkN Mp K A h d A' h' d' tot) : Shrink Mp K A h d A' h' d' := by
  induction hs with
  | done A h d hK => exact Shrink.done A h d hK
  | step A h d ℓ c A' h' d' tot hK hrun rest ih => exact Shrink.step A h d ℓ A' h' d' hK hrun.toLRun ih

/-- **Total calls.** -/
theorem ShrinkN.total_calls (Mp : DiscMap n) (hn : 0 < n) (K : ℤ) (hK256 : 256 ≤ K)
    {A A' : Fin n → ℤ} {h d h' d' tot : ℕ} (hs : ShrinkN Mp K A h d A' h' d' tot) :
    128 ≤ h → h ≤ 255 →
      tot ≤ (128 * d + (h - 128)) *
        callF (1536 * n + 3) d (6 * (Nat.log 2 n + 1)) := by
  induction hs with
  | done A h d hK => intro _ _; exact Nat.zero_le _
  | step A h d ℓ c A' h' d' tot hK hrun rest ih =>
    intro hh1 hh2
    have hd : 128 < h ∨ 1 ≤ d := by
      by_contra hc; push_neg at hc
      have : d = 0 := by omega
      subst this; simp at hK; omega
    obtain ⟨-, -, hn1, hn2⟩ := width_drop h d hh1 hh2 hd
    have hnpos : (0 : ℚ) < 1 / (n : ℚ) := by positivity
    have hc := hrun.calls (by omega) (fun _ => hnpos) (fun _ => hnpos)
    have hB := Bv_uniform_le (n := n) hn
    have hc' : c ≤ callF (1536 * n + 3) d (6 * (Nat.log 2 n + 1)) :=
      le_trans hc (callF_mono_B _ _ hB)
    have ihr := ih hn1 hn2
    -- the potential drops by one and the per-call bound is monotone in d
    have hpot : 128 * nextD h d + (nextH h - 128) + 1 = 128 * d + (h - 128) := by
      unfold nextH nextD
      by_cases h1 : 128 < h
      · simp only [h1, if_true]; omega
      · simp only [h1, if_false]; omega
    have hdmono : nextD h d ≤ d := by unfold nextD; split_ifs <;> omega
    have hmono := callF_mono_d (1536 * n + 3) hdmono (6 * (Nat.log 2 n + 1))
    calc c + tot ≤ callF (1536 * n + 3) d (6 * (Nat.log 2 n + 1)) +
          (128 * nextD h d + (nextH h - 128)) * callF (1536 * n + 3) d (6 * (Nat.log 2 n + 1)) := by
          have := Nat.mul_le_mul_left (128 * nextD h d + (nextH h - 128)) hmono
          omega
      _ = (128 * d + (h - 128)) * callF (1536 * n + 3) d (6 * (Nat.log 2 n + 1)) := by
          rw [← hpot]; ring

end SMPG
