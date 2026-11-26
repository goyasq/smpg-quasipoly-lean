import LeanSmpg20261126.Theorem32Step

/-!
# Theorem 3.2: the two base cases of Procedure L
-/

open Finset

namespace SMPG

variable {n : ℕ}

/-- Mass base case: if `a_i b_i > 1` for every `i`, the labels `+ ⇔ b_i > 1` satisfy the
guarantee (for any box with claim margin `m` strictly inside the width). -/
theorem mass_base (Mp : DiscMap n) (A u : Fin n → ℤ) (mm : ℤ) (hm : ∀ i, A i < u i - mm)
    (hm2 : ∀ i, A i + mm < u i)
    (a b : Fin n → ℚ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, 1 < a i * b i) :
    BoxGuarantee Mp A u mm a b (fun i => decide (1 < b i)) := by
  constructor
  · intro y hy hya i hi
    by_contra hl
    simp only [decide_eq_true_eq] at hl
    push_neg at hl
    -- b_i ≤ 1 and a_i b_i > 1 give a_i > 1, so i is outside the support
    have hai : 1 < a i := by
      by_contra h; push_neg at h
      have := hab i
      have : a i * b i ≤ 1 * 1 := mul_le_mul h hl (hb i) (by norm_num)
      linarith
    have hnot : i ∉ suppSub A y := by
      intro hmem
      have := single_le_sum (fun j _ => ha j) hmem
      linarith
    simp only [suppSub, mem_filter, mem_univ, true_and, not_lt] at hnot
    have := hm i
    omega
  · intro z hz hzb i hi
    by_contra hl
    simp only [decide_eq_false_iff_not, not_not] at hl
    have hnot : i ∉ suppSuper u z := by
      intro hmem
      have := single_le_sum (fun j _ => hb j) hmem
      linarith
    simp only [suppSuper, mem_filter, mem_univ, true_and, not_lt] at hnot
    have := hm2 i
    have := (hz.1 i).2
    omega

/-- Width base case: if the clipped iteration from the top stops at `t*`, labelling `+`
exactly where `t*_i > A_i + D/2` satisfies the guarantee (claim margin `D/32`). -/
theorem width_base (Mp : DiscMap n) (A : Fin n → ℤ) (e : ℤ) (he : 0 < e) (k : ℕ)
    (hfix : T Mp A (fun i => A i + 32 * e) ((T Mp A (fun i => A i + 32 * e))^[k]
      (fun i => A i + 32 * e)) = (T Mp A (fun i => A i + 32 * e))^[k] (fun i => A i + 32 * e))
    (a b : Fin n → ℚ) :
    BoxGuarantee Mp A (fun i => A i + 32 * e) e a b
      (fun i => decide (A i + 16 * e <
        (T Mp A (fun i => A i + 32 * e))^[k] (fun i => A i + 32 * e) i)) := by
  have hAu : A ≤ fun i => A i + 32 * e := fun i => by show A i ≤ A i + 32 * e; omega
  set t := (T Mp A (fun i => A i + 32 * e))^[k] (fun i => A i + 32 * e) with ht
  constructor
  · intro y hy _ i hi
    simp only [decide_eq_true_eq]
    have htop : IsSuper Mp A (fun i => A i + 32 * e) (fun i => A i + 32 * e) :=
      ⟨fun j => ⟨by show A j ≤ A j + 32 * e; omega, le_refl _⟩,
        fun j hj => absurd hj (lt_irrefl _)⟩
    have h1 : y i ≤ t i := (box_iteration Mp hAu k hfix hy htop).1 i
    have hi' : A i + 32 * e - e ≤ y i := hi
    omega
  · intro z hz _ i hi
    simp only [decide_eq_false_iff_not, not_lt]
    have hbot : IsSub Mp A (fun i => A i + 32 * e) A :=
      ⟨fun j => ⟨le_refl _, by show A j ≤ A j + 32 * e; omega⟩,
        fun j hj => absurd hj (lt_irrefl _)⟩
    have h2 : t i ≤ z i := (box_iteration Mp hAu k hfix hbot hz).2 i
    omega

/-- Width base case for an arbitrary width `D > 0` (claims use the rational margin `D/32`,
written as `32 y ≥ 32 A + 31 D` and `32 z ≤ 32 A + D`; labels `+ ⇔ t*_i > A_i + D/2`). -/
theorem width_base_general (Mp : DiscMap n) (A : Fin n → ℤ) (D : ℤ) (hD : 0 < D) (k : ℕ)
    (hfix : T Mp A (fun i => A i + D) ((T Mp A (fun i => A i + D))^[k]
      (fun i => A i + D)) = (T Mp A (fun i => A i + D))^[k] (fun i => A i + D))
    (y z : Fin n → ℤ) (hy : IsSub Mp A (fun i => A i + D) y)
    (hz : IsSuper Mp A (fun i => A i + D) z) (i : Fin n) :
    let t := (T Mp A (fun i => A i + D))^[k] (fun i => A i + D)
    (32 * A i + 31 * D ≤ 32 * y i → 2 * A i + D < 2 * t i) ∧
    (32 * z i ≤ 32 * A i + D → ¬ 2 * A i + D < 2 * t i) := by
  intro t
  have hAu : A ≤ fun i => A i + D := fun i => by show A i ≤ A i + D; omega
  have htop : IsSuper Mp A (fun i => A i + D) (fun i => A i + D) :=
    ⟨fun j => ⟨by show A j ≤ A j + D; omega, le_refl _⟩, fun j hj => absurd hj (lt_irrefl _)⟩
  have hbot : IsSub Mp A (fun i => A i + D) A :=
    ⟨fun j => ⟨le_refl _, by show A j ≤ A j + D; omega⟩, fun j hj => absurd hj (lt_irrefl _)⟩
  have h1 : y i ≤ t i := (box_iteration Mp hAu k hfix hy htop).1 i
  have h2 : t i ≤ z i := (box_iteration Mp hAu k hfix hbot hz).2 i
  constructor
  · intro h; omega
  · intro h; omega

end SMPG
