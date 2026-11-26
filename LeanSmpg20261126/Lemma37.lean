import LeanSmpg20261126.Section3Basic

/-!
# Lemma 3.7 (the downward pass)

Parent box `[A, A + D]` with `D = 4096 e`; `c = A + 2048 e`, `M = 512 e`, `P = 128 e`,
`q = 32 e`, `p = e`.  A centered width-`q` child at pivot `k` has box `[k - 16 e, k + 16 e]`
and claim margin `q/32 = e`.
-/

open Finset

namespace SMPG

variable {n : ℕ}

/-- support of a subsolution / supersolution -/
def suppSub (A y : Fin n → ℤ) : Finset (Fin n) := univ.filter (fun i => A i < y i)
def suppSuper (u z : Fin n → ℤ) : Finset (Fin n) := univ.filter (fun i => z i < u i)

/-- Guarantee of a centered width-`q` child at pivot `k` with plus masses `a'`
(Theorem 3.2 for the child, plus side). Labels: `true = +`. -/
def ChildPlusGuarantee (Mp : DiscMap n) (e : ℤ) (k : Fin n → ℤ) (a' : Fin n → ℚ)
    (ℓ : Fin n → Bool) : Prop :=
  ∀ y' : Fin n → ℤ, IsSub Mp (fun i => k i - 16 * e) (fun i => k i + 16 * e) y' →
    ∑ i ∈ suppSub (fun i => k i - 16 * e) y', a' i ≤ 1 →
    ∀ i, k i + 16 * e - e ≤ y' i → ℓ i = true

def ChildMinusGuarantee (Mp : DiscMap n) (e : ℤ) (k : Fin n → ℤ) (b' : Fin n → ℚ)
    (ℓ : Fin n → Bool) : Prop :=
  ∀ z' : Fin n → ℤ, IsSuper Mp (fun i => k i - 16 * e) (fun i => k i + 16 * e) z' →
    ∑ i ∈ suppSuper (fun i => k i + 16 * e) z', b' i ≤ 1 →
    ∀ i, z' i ≤ k i - 16 * e + e → ℓ i = false

/-- One update of the downward pass (3.5). -/
def downUpdate (A : Fin n → ℤ) (e : ℤ) (k : Fin n → ℤ) (ℓ : Fin n → Bool) : Fin n → ℤ :=
  fun i => if ℓ i then k i else max (A i + 2048 * e - 512 * e) (k i - e)

/-- peak of a plus witness at pivot `k` -/
def speak (y k : Fin n → ℤ) (j0 : Fin n) : ℤ :=
  univ.sup' ⟨j0, mem_univ _⟩ (fun i => y i - k i)

theorem speak_ge (y k : Fin n → ℤ) (j0 i : Fin n) : y i - k i ≤ speak y k j0 :=
  le_sup' (fun i => y i - k i) (mem_univ i)

theorem speak_attained (y k : Fin n → ℤ) (j0 : Fin n) : ∃ i, y i - k i = speak y k j0 := by
  obtain ⟨i, -, h⟩ := exists_mem_eq_sup' ⟨j0, mem_univ _⟩ (fun i => y i - k i)
  exact ⟨i, h.symm⟩

/-- Lemma 3.7, peak step: one update of the downward pass does not change the peak of a
relevant plus witness, provided the child satisfies its guarantee with the parent's
plus masses. Also the new pivot stays in `[c - M, c + M]`. -/
theorem peak_step (Mp : DiscMap n) {A y : Fin n → ℤ} (e : ℤ) (he : 0 < e)
    (a : Fin n → ℚ) (ha : ∀ i, 0 ≤ a i)
    (hy : IsSub Mp A (fun i => A i + 4096 * e) y)
    (hya : ∑ i ∈ suppSub A y, a i ≤ 1)
    (j0 : Fin n) (hclaim : A j0 + 4096 * e - 128 * e ≤ y j0)
    (k : Fin n → ℤ) (hk1 : ∀ i, A i + 2048 * e - 512 * e ≤ k i)
    (hk2 : ∀ i, k i ≤ A i + 2048 * e + 512 * e)
    (ℓ : Fin n → Bool) (hg : ChildPlusGuarantee Mp e k a ℓ) :
    speak y (downUpdate A e k ℓ) j0 = speak y k j0 ∧
    (∀ i, A i + 2048 * e - 512 * e ≤ downUpdate A e k ℓ i) ∧
    (∀ i, downUpdate A e k ℓ i ≤ A i + 2048 * e + 512 * e) := by
  obtain ⟨hsub, hiff, hsupp, hclaims⟩ :=
    lemma36_plus Mp e (16 * e) he (by omega) (by omega) hy k hk1 hk2 j0 hclaim
  set s := speak y k j0 with hs
  -- the translated vector is a plus witness of the child
  have hmass : ∑ i ∈ suppSub (fun i => k i - 16 * e)
      (fun i => max (k i - 16 * e) (y i - univ.sup' ⟨j0, mem_univ _⟩ (fun i => y i - k i)
        + 16 * e)), a i ≤ 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => ha i)) hya
    intro i hi
    simp only [suppSub, mem_filter, mem_univ, true_and] at hi ⊢
    exact hsupp i hi
  have hplus := hg _ hsub hmass
  -- coordinates with gap ≤ e are labelled +
  have hlab : ∀ i, s - (y i - k i) ≤ e → ℓ i = true := by
    intro i hi
    apply hplus i
    have := hclaims i (by
      show univ.sup' ⟨j0, mem_univ _⟩ (fun i => y i - k i) - (y i - k i) ≤ 2 * (16 * e) / 32
      have : 2 * (16 * e) / 32 = e := by omega
      rw [this]; exact hi)
    have h2 : 2 * (16 * e) / 32 = e := by omega
    rw [h2] at this
    exact this
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · apply le_antisymm
    · apply sup'_le
      intro i _
      show y i - downUpdate A e k ℓ i ≤ s
      unfold downUpdate
      by_cases hl : ℓ i = true
      · simp only [hl, if_true]; exact speak_ge y k j0 i
      · have hgap : e < s - (y i - k i) := by
          by_contra h; push_neg at h; exact hl (hlab i h)
        simp only [Bool.not_eq_true] at hl
        simp only [hl]
        have := le_max_right (A i + 2048 * e - 512 * e) (k i - e)
        simp only [Bool.false_eq_true, if_false]
        omega
    · obtain ⟨i, hi⟩ := speak_attained y k j0
      have hl : ℓ i = true := hlab i (by omega)
      calc s = y i - k i := hi.symm
        _ = y i - downUpdate A e k ℓ i := by unfold downUpdate; simp [hl]
        _ ≤ speak y (downUpdate A e k ℓ) j0 := speak_ge _ _ j0 i
  · unfold downUpdate
    by_cases hl : ℓ i = true
    · simp only [hl, if_true]; exact hk1 i
    · simp only [Bool.not_eq_true] at hl; simp only [hl, Bool.false_eq_true, if_false]
      exact le_max_left _ _
  · unfold downUpdate
    by_cases hl : ℓ i = true
    · simp only [hl, if_true]; exact hk2 i
    · simp only [Bool.not_eq_true] at hl; simp only [hl, Bool.false_eq_true, if_false]
      have := hk2 i
      exact max_le (by omega) (by omega)

/-- Lemma 3.7, peak constancy over a whole downward pass and the consequence
"no plus claim lies in `I₋`". A pass is any sequence of pivots starting at `c` where each
step is a `downUpdate` with labels satisfying the child plus guarantee. -/
theorem downward_pass_plus (Mp : DiscMap n) {A y : Fin n → ℤ} (e : ℤ) (he : 0 < e)
    (a : Fin n → ℚ) (ha : ∀ i, 0 ≤ a i)
    (hy : IsSub Mp A (fun i => A i + 4096 * e) y)
    (hya : ∑ i ∈ suppSub A y, a i ≤ 1)
    (j0 : Fin n) (hclaim : A j0 + 4096 * e - 128 * e ≤ y j0)
    (ks : ℕ → Fin n → ℤ) (ls : ℕ → Fin n → Bool)
    (h0 : ks 0 = fun i => A i + 2048 * e)
    (hstep : ∀ m, ks (m + 1) = downUpdate A e (ks m) (ls m))
    (hg : ∀ m, ChildPlusGuarantee Mp e (ks m) a (ls m)) :
    ∀ m, speak y (ks m) j0 = speak y (ks 0) j0 ∧
      (∀ i, A i + 2048 * e - 512 * e ≤ ks m i) ∧ (∀ i, ks m i ≤ A i + 2048 * e + 512 * e) ∧
      speak y (ks 0) j0 ≤ 2048 * e ∧
      (∀ i, A i + 4096 * e - 128 * e ≤ y i → A i + 2048 * e - 128 * e ≤ ks m i) := by
  have hpeak0 : speak y (ks 0) j0 ≤ 2048 * e := by
    apply sup'_le; intro i _; rw [h0]; have := (hy.1 i).2; simp only at this ⊢; omega
  have main : ∀ m, speak y (ks m) j0 = speak y (ks 0) j0 ∧
      (∀ i, A i + 2048 * e - 512 * e ≤ ks m i) ∧ (∀ i, ks m i ≤ A i + 2048 * e + 512 * e) := by
    intro m
    induction m with
    | zero => exact ⟨rfl, fun i => by rw [h0]; show _ ≤ A i + 2048 * e; omega,
        fun i => by rw [h0]; show A i + 2048 * e ≤ _; omega⟩
    | succ m ih =>
      obtain ⟨ihp, ih1, ih2⟩ := ih
      obtain ⟨p1, p2, p3⟩ := peak_step Mp e he a ha hy hya j0 hclaim (ks m) ih1 ih2 (ls m) (hg m)
      rw [hstep m]
      exact ⟨p1.trans ihp, p2, p3⟩
  intro m
  obtain ⟨hp, h1, h2⟩ := main m
  refine ⟨hp, h1, h2, hpeak0, fun i hi => ?_⟩
  have := speak_ge y (ks m) j0 i
  rw [hp] at this
  omega

/-! ## Equation (3.15): mass forced at the stopped pivot -/

/-- Lemma 3.6, minus case, in the form needed for (3.15). -/
theorem lemma36_minus (Mp : DiscMap n) {A z : Fin n → ℤ} (e h : ℤ)
    (hh : 0 < h) (hh2 : h ≤ 1024 * e)
    (hz : IsSuper Mp A (fun i => A i + 4096 * e) z)
    (k : Fin n → ℤ) (hk1 : ∀ i, A i + 2048 * e - 512 * e ≤ k i)
    (hk2 : ∀ i, k i ≤ A i + 2048 * e + 512 * e)
    (j0 : Fin n) (hpk : 1408 * e ≤ k j0 - z j0) :
    let s := univ.sup' ⟨j0, mem_univ _⟩ (fun i => k i - z i)
    let z' : Fin n → ℤ := fun i => min (k i + h) (z i + s - h)
    IsSuper Mp (fun i => k i - h) (fun i => k i + h) z' ∧
    (∀ i, z' i < k i + h ↔ s - (k i - z i) < 2 * h) ∧
    (∀ i, z' i < k i + h → z i < A i + 4096 * e) ∧
    (∀ i, s - (k i - z i) ≤ 2 * h / 32 → z' i ≤ k i - h + 2 * h / 32) := by
  intro s z'
  have hs_ge : ∀ i, k i - z i ≤ s := fun i =>
    le_sup' (fun i => k i - z i) (mem_univ i)
  have hs14 : 1408 * e ≤ s := le_trans hpk (hs_ge j0)
  have hz' : ∀ i, z' i = min (k i + h) (z i + s - h) := fun i => rfl
  have hsupp : ∀ i, z' i < k i + h → z i < A i + 4096 * e := by
    intro i hi
    by_contra hA
    have hzu : z i = A i + 4096 * e := le_antisymm (hz.1 i).2 (by omega)
    have := hk2 i
    rw [hz' i] at hi
    rcases le_total (k i + h) (z i + s - h) with hc | hc
    · rw [min_eq_left hc] at hi; omega
    · rw [min_eq_right hc] at hi; omega
  refine ⟨⟨fun i => ⟨?_, ?_⟩, fun i hi => ?_⟩, fun i => ?_, hsupp, fun i hi => ?_⟩
  · show k i - h ≤ min (k i + h) (z i + s - h)
    exact le_min (by omega) (by have := hs_ge i; omega)
  · exact min_le_left _ _
  · have hi' : z' i < k i + h := hi
    have heq : z' i = z i + (s - 2 * h) + h := by
      rw [hz' i] at hi' ⊢
      rcases le_total (k i + h) (z i + s - h) with hc | hc
      · rw [min_eq_left hc] at hi'; omega
      · rw [min_eq_right hc]; ring
    have heq' : z' i = z i + (s - h - h) + h := by omega
    have := transl_minus Mp hz (s - h - h + h) (by omega) (fun j => by
      show min (k j + h) (z j + s - h) ≤ z j + (s - h - h + h)
      exact le_trans (min_le_right _ _) (by omega)) i (by omega) (hsupp i hi')
    exact this
  · constructor
    · intro hi
      rw [hz' i] at hi
      rcases le_total (k i + h) (z i + s - h) with hc | hc
      · rw [min_eq_left hc] at hi; omega
      · rw [min_eq_right hc] at hi; omega
    · intro hi
      rw [hz' i]
      exact min_lt_of_right_lt (by omega)
  · rw [hz' i]
    exact le_trans (min_le_right _ _) (by omega)

/-- Equation (3.15) (Lemma 3.7, mass assertion).  At the stopped pivot `k` of the downward
pass (every `-` label of the last child is at the lower cap), every minus witness with a
claim outside `I₋` has `b`-mass `> 3/4` on its gaps `< q`. -/
theorem eq315 (Mp : DiscMap n) {A z : Fin n → ℤ} (e : ℤ) (he : 0 < e)
    (b : Fin n → ℚ) (hb : ∀ i, 0 ≤ b i)
    (hz : IsSuper Mp A (fun i => A i + 4096 * e) z)
    (k : Fin n → ℤ) (hk1 : ∀ i, A i + 2048 * e - 512 * e ≤ k i)
    (hk2 : ∀ i, k i ≤ A i + 2048 * e + 512 * e)
    (j0 : Fin n) (hclaim : z j0 ≤ A j0 + 128 * e)
    (hnotI : A j0 + 2048 * e - 128 * e ≤ k j0)
    (ℓ : Fin n → Bool) (hg : ChildMinusGuarantee Mp e k (fun i => 4 / 3 * b i) ℓ)
    (hstop : ∀ i, ℓ i = false → k i = A i + 2048 * e - 512 * e) :
    3 / 4 < ∑ i ∈ univ.filter (fun i =>
      univ.sup' ⟨j0, mem_univ _⟩ (fun i => k i - z i) - (k i - z i) < 32 * e), b i := by
  have hpk : 1408 * e ≤ k j0 - z j0 := by omega
  obtain ⟨hsuper, hiff, -, hclaims⟩ :=
    lemma36_minus Mp e (16 * e) (by omega) (by omega) hz k hk1 hk2 j0 hpk
  set s := univ.sup' ⟨j0, mem_univ _⟩ (fun i => k i - z i) with hs
  by_contra hm
  push_neg at hm
  have hmass : ∑ i ∈ suppSuper (fun i => k i + 16 * e)
      (fun i => min (k i + 16 * e) (z i + s - 16 * e)), (4 / 3 * b i) ≤ 1 := by
    have hset : suppSuper (fun i => k i + 16 * e)
        (fun i => min (k i + 16 * e) (z i + s - 16 * e))
        = univ.filter (fun i => s - (k i - z i) < 32 * e) := by
      ext i
      simp only [suppSuper, mem_filter, mem_univ, true_and]
      have := hiff i
      constructor
      · intro h; have := this.mp h; omega
      · intro h; exact this.mpr (by omega)
    rw [hset, ← mul_sum]
    linarith
  have hminus := hg _ hsuper hmass
  -- the peak achiever is claimed, hence labelled -, hence at the lower cap: contradiction
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' ⟨j0, mem_univ _⟩ (fun i => k i - z i)
  have hli : ℓ i = false := by
    apply hminus i
    have := hclaims i (by rw [← hs] at hi; rw [← hi]; omega)
    have h2 : 2 * (16 * e) / 32 = e := by omega
    rw [h2] at this
    exact this
  have hcap := hstop i hli
  have hzA := (hz.1 i).1
  have hsj := le_sup' (fun i => k i - z i) (mem_univ j0)
  rw [← hs] at hi hsj
  omega

end SMPG
