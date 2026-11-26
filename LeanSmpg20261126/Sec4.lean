import LeanSmpg20261126.Termination
import LeanSmpg20261126.Lemma41

/-!
# Section 4.2: shrinking the box, and the final decision

`Shrink` models the loop of Section 4.2: while `D = h 2^d > K`, call Procedure L with
masses `1/n`, move the lower face up by `δ = D - D'` on `+` coordinates and pass to the next
permitted width `D'` (4.7). We prove, for every run of the loop (Lemma 4.2):
the comparison vectors `Y, Z` stay in every box, the loop ends with `D ≤ K`, and the final
corner approximates every coordinate of `x` within `D`.  With the two facts imported from
Section 2 (value gap and discount error, eq. (2.6)) this gives exact correctness (4.11).
-/

open Finset

namespace SMPG

variable {n : ℕ}

/-- next permitted width (4.7) -/
def nextH (h : ℕ) : ℕ := if 128 < h then h - 1 else 255
def nextD (h d : ℕ) : ℕ := if 128 < h then d else d - 1

/-- One run of the loop of Section 4.2 from `(A, h, d)` to the final `(A', h', d')`. -/
inductive Shrink (Mp : DiscMap n) (K : ℤ) :
    (Fin n → ℤ) → ℕ → ℕ → (Fin n → ℤ) → ℕ → ℕ → Prop
  | done (A : Fin n → ℤ) (h d : ℕ) (hK : (h : ℤ) * 2 ^ d ≤ K) : Shrink Mp K A h d A h d
  | step (A : Fin n → ℤ) (h d : ℕ) (ℓ : Fin n → Bool) (A' : Fin n → ℤ) (h' d' : ℕ)
      (hK : K < (h : ℤ) * 2 ^ d)
      (hrun : LRun Mp A h d (fun _ => 1 / (n : ℚ)) (fun _ => 1 / (n : ℚ)) ℓ)
      (rest : Shrink Mp K
        (fun i => if ℓ i then A i + ((h : ℤ) * 2 ^ d - (nextH h : ℤ) * 2 ^ nextD h d) else A i)
        (nextH h) (nextD h d) A' h' d') :
      Shrink Mp K A h d A' h' d'

theorem width_drop (h d : ℕ) (hh1 : 128 ≤ h) (hh2 : h ≤ 255) (hd : 128 < h ∨ 1 ≤ d) :
    0 < (h : ℤ) * 2 ^ d - (nextH h : ℤ) * 2 ^ nextD h d ∧
    128 * ((h : ℤ) * 2 ^ d - (nextH h : ℤ) * 2 ^ nextD h d) ≤ (h : ℤ) * 2 ^ d ∧
    128 ≤ nextH h ∧ nextH h ≤ 255 := by
  unfold nextH nextD
  by_cases h1 : 128 < h
  · simp only [h1, if_true]
    have hp : (0 : ℤ) < 2 ^ d := by positivity
    have e : (h : ℤ) * 2 ^ d - ((h - 1 : ℕ) : ℤ) * 2 ^ d = 2 ^ d := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ h)]; ring
    rw [e]
    refine ⟨hp, ?_, by omega, by omega⟩
    have : (128 : ℤ) ≤ h := by exact_mod_cast hh1
    nlinarith
  · simp only [h1, if_false]
    have hh : h = 128 := by omega
    have hd1 : 1 ≤ d := by omega
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hp : (0 : ℤ) < 2 ^ k := by positivity
    have e : (h : ℤ) * 2 ^ (k + 1) - ((255 : ℕ) : ℤ) * 2 ^ (k + 1 - 1) = 2 ^ k := by
      rw [hh, show k + 1 - 1 = k by omega, pow_succ]; push_cast; ring
    rw [e]
    refine ⟨hp, by rw [hh, pow_succ]; push_cast; nlinarith, by norm_num, by norm_num⟩

/-- **Lemma 4.2.** Along any run of the loop, if the comparison vectors are in the
starting box, they are in the final box, and the final width is `≤ K`. -/
theorem lemma42 (Mp : DiscMap n) (hn : 0 < n) (K : ℤ) (hK256 : 256 ≤ K)
    (Y Z : Fin n → ℤ) (hY : ∀ i, (Y i : ℝ) ≤ Mp.F (toR Y) i)
    (hZ : ∀ i, Mp.F (toR Z) i ≤ (Z i : ℝ)) (hYZ : ∀ i, 128 * (Z i - Y i) ≤ K)
    {A A' : Fin n → ℤ} {h d h' d' : ℕ} (hs : Shrink Mp K A h d A' h' d') :
    128 ≤ h → h ≤ 255 → (∀ i, A i ≤ Y i ∧ Y i ≤ Z i ∧ Z i ≤ A i + (h : ℤ) * 2 ^ d) →
    (∀ i, A' i ≤ Y i ∧ Y i ≤ Z i ∧ Z i ≤ A' i + (h' : ℤ) * 2 ^ d') ∧ (h' : ℤ) * 2 ^ d' ≤ K := by
  induction hs with
  | done A h d hK => intro _ _ hin; exact ⟨hin, hK⟩
  | step A h d ℓ A' h' d' hK hrun rest ih =>
    intro hh1 hh2 hin
    have hd : 128 < h ∨ 1 ≤ d := by
      by_contra hc; push_neg at hc
      have : d = 0 := by omega
      subst this; simp at hK; omega
    obtain ⟨hδ0, hδD, hn1, hn2⟩ := width_drop h d hh1 hh2 hd
    have hnpos : (0 : ℚ) < 1 / (n : ℚ) := by positivity
    have G := theorem32 Mp hrun (by omega) (fun _ => hnpos) (fun _ => hnpos)
    have hmass : ∀ s : Finset (Fin n), ∑ i ∈ s, (fun _ => 1 / (n : ℚ)) i ≤ 1 := by
      intro s
      calc ∑ i ∈ s, (fun _ => 1 / (n : ℚ)) i ≤ ∑ i : Fin n, (fun _ => 1 / (n : ℚ)) i :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hnpos.le)
        _ = 1 := by simp; field_simp
    apply ih hn1 hn2
    generalize hDdef : (h : ℤ) * 2 ^ d = D at *
    generalize hgdef : (nextH h : ℤ) * 2 ^ nextD h d = g at *
    have hYsub : IsSub Mp A (fun i => A i + D) Y :=
      ⟨fun i => ⟨(hin i).1, by show Y i ≤ A i + D; have := hin i; omega⟩, fun i _ => hY i⟩
    have hZsup : IsSuper Mp A (fun i => A i + D) Z :=
      ⟨fun i => ⟨by have := hin i; omega, by show Z i ≤ A i + D; exact (hin i).2.2⟩, fun i _ => hZ i⟩
    intro i
    have hyz := hYZ i
    have hi := hin i
    by_cases hl : ℓ i = true
    · have hp : 32 * A i + D < 32 * Z i := by
        by_contra hc; push_neg at hc
        have := G.2 Z hZsup (hmass _) i hc
        rw [hl] at this; exact absurd this (by simp)
      simp only [hl, if_true]
      refine ⟨by omega, hi.2.1, by omega⟩
    · have hl' : ℓ i = false := by simpa using hl
      have hm : 32 * Y i < 32 * (A i + D) - D := by
        by_contra hc; push_neg at hc
        have := G.1 Y hYsub (hmass _) i hc
        rw [hl'] at this; exact absurd this (by simp)
      simp only [hl', Bool.false_eq_true, if_false]
      refine ⟨hi.1, hi.2.1, by omega⟩

/-- The loop always terminates (existence of a run). -/
theorem shrink_exists (Mp : DiscMap n) (hn : 0 < n) (K : ℤ) (hK256 : 256 ≤ K) :
    ∀ (W : ℕ) (A : Fin n → ℤ) (h d : ℕ), 128 ≤ h → h ≤ 255 → (h : ℤ) * 2 ^ d < W →
      ∃ A' h' d', Shrink Mp K A h d A' h' d' := by
  intro W
  induction W with
  | zero =>
    intro A h d _ _ hW
    have : (0 : ℤ) ≤ (h : ℤ) * 2 ^ d := by positivity
    push_cast at hW
    omega
  | succ W IH =>
    intro A h d hh1 hh2 hW
    by_cases hK : (h : ℤ) * 2 ^ d ≤ K
    · exact ⟨A, h, d, Shrink.done A h d hK⟩
    push_neg at hK
    have hd : 128 < h ∨ 1 ≤ d := by
      by_contra hc; push_neg at hc
      have : d = 0 := by omega
      subst this; simp at hK; omega
    obtain ⟨hδ0, hδD, hn1, hn2⟩ := width_drop h d hh1 hh2 hd
    have hnpos : (0 : ℚ) < 1 / (n : ℚ) := by positivity
    obtain ⟨ℓ, hℓ⟩ := (theorem32_complete Mp A h d _ _ (fun _ => hnpos) (fun _ => hnpos)
      (by omega)).1
    obtain ⟨A', h', d', hs⟩ := IH _ (nextH h) (nextD h d) hn1 hn2 (by push_cast at hW ⊢; omega)
    exact ⟨A', h', d', Shrink.step A h d ℓ A' h' d' hK hℓ hs⟩

/-- **Final decision (Section 4.2, (4.9)–(4.11)).**  Inputs from earlier sections:
`x = S v` is the fixed point (`v` = discounted value), `|v_i - val_i| ≤ 1/(16H)` (2.6),
the value gap (`val_i = 0` or `|val_i| ≥ 1/H`), `K/S = 1/(16H)`.  If the final box
`[A', A' + D']` contains `x` and `D' ≤ K`, then `A'_i ≥ -8K ⇔ val_i ≥ 0`. -/
theorem final_decision (x v val : Fin n → ℝ) (S K H : ℝ) (hS : 0 < S) (hH : 0 < H)
    (hKS : K = S / (16 * H)) (hx : ∀ i, x i = S * v i)
    (h26 : ∀ i, |v i - val i| ≤ 1 / (16 * H)) (hgap : ∀ i, val i = 0 ∨ 1 / H ≤ |val i|)
    (A' : Fin n → ℝ) (D' : ℝ) (hD'0 : 0 ≤ D') (hD'K : D' ≤ K)
    (hin : ∀ i, A' i ≤ x i ∧ x i ≤ A' i + D') :
    ∀ i, (-8 * K ≤ A' i ↔ 0 ≤ val i) := by
  intro i
  have h49 : |A' i / S - v i| ≤ 1 / (16 * H) := by
    rw [abs_le]
    have hxi := hx i
    obtain ⟨h1, h2⟩ := hin i
    have hKS' : K / S = 1 / (16 * H) := by rw [hKS]; field_simp
    constructor
    · rw [← hKS']
      rw [div_sub' hS.ne', le_div_iff₀ hS]
      have : -(K / S) * S = -K := by field_simp
      nlinarith
    · rw [← hKS', div_sub' hS.ne', div_le_div_iff_of_pos_right hS]
      nlinarith
  have h410 : |A' i / S - val i| ≤ 1 / (8 * H) := by
    have := abs_sub_le (A' i / S) (v i) (val i)
    have h16 : 1 / (16 * H) + 1 / (16 * H) = 1 / (8 * H) := by field_simp; ring
    linarith [h26 i]
  have key := final_rule (A' i / S) (val i) H hH (hgap i) h410
  have e1 : (-8 * K ≤ A' i) ↔ (-1 / (2 * H) ≤ A' i / S) := by
    rw [le_div_iff₀ hS, hKS]
    constructor <;> intro h <;> [skip; skip] <;>
      · have : -1 / (2 * H) * S = -8 * (S / (16 * H)) := by field_simp; ring
        linarith
  rw [e1]; exact key

end SMPG
