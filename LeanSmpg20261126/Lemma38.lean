import LeanSmpg20261126.Lemma37

/-!
# Lemma 3.8 (the upward pass), equations (3.17) and (3.18)
-/

open Finset

namespace SMPG

variable {n : ℕ}

/-- One update of the upward pass (3.7). -/
def upUpdate (A : Fin n → ℤ) (e : ℤ) (k : Fin n → ℤ) (ℓ : Fin n → Bool) : Fin n → ℤ :=
  fun i => if ℓ i then min (A i + 2048 * e + 512 * e) (k i + e) else k i

/-- peak of a minus witness at pivot `k` -/
def zpeak (z k : Fin n → ℤ) (j0 : Fin n) : ℤ :=
  univ.sup' ⟨j0, mem_univ _⟩ (fun i => k i - z i)

theorem zpeak_ge (z k : Fin n → ℤ) (j0 i : Fin n) : k i - z i ≤ zpeak z k j0 :=
  le_sup' (fun i => k i - z i) (mem_univ i)

theorem zpeak_attained (z k : Fin n → ℤ) (j0 : Fin n) : ∃ i, k i - z i = zpeak z k j0 := by
  obtain ⟨i, -, h⟩ := exists_mem_eq_sup' ⟨j0, mem_univ _⟩ (fun i => k i - z i)
  exact ⟨i, h.symm⟩

/-- Lemma 3.8, peak step for a relevant minus witness during the upward pass. -/
theorem zpeak_step (Mp : DiscMap n) {A z : Fin n → ℤ} (e : ℤ) (he : 0 < e)
    (b : Fin n → ℚ) (hb : ∀ i, 0 ≤ b i)
    (hz : IsSuper Mp A (fun i => A i + 4096 * e) z)
    (hzb : ∑ i ∈ suppSuper (fun i => A i + 4096 * e) z, b i ≤ 1)
    (j0 : Fin n) (hclaim : z j0 ≤ A j0 + 128 * e)
    (k : Fin n → ℤ) (hk1 : ∀ i, A i + 2048 * e - 512 * e ≤ k i)
    (hk2 : ∀ i, k i ≤ A i + 2048 * e + 512 * e)
    (ℓ : Fin n → Bool) (hg : ChildMinusGuarantee Mp e k b ℓ) :
    zpeak z (upUpdate A e k ℓ) j0 = zpeak z k j0 ∧
    (∀ i, A i + 2048 * e - 512 * e ≤ upUpdate A e k ℓ i) ∧
    (∀ i, upUpdate A e k ℓ i ≤ A i + 2048 * e + 512 * e) ∧
    (∀ i, k i ≤ upUpdate A e k ℓ i) := by
  have hpk : 1408 * e ≤ k j0 - z j0 := by have := hk1 j0; omega
  obtain ⟨hsuper, hiff, hsupp, hclaims⟩ :=
    lemma36_minus Mp e (16 * e) (by omega) (by omega) hz k hk1 hk2 j0 hpk
  set s := zpeak z k j0 with hs
  have hmass : ∑ i ∈ suppSuper (fun i => k i + 16 * e)
      (fun i => min (k i + 16 * e) (z i + univ.sup' ⟨j0, mem_univ _⟩ (fun i => k i - z i)
        - 16 * e)), b i ≤ 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hb i)) hzb
    intro i hi
    simp only [suppSuper, mem_filter, mem_univ, true_and] at hi ⊢
    exact hsupp i hi
  have hminus := hg _ hsuper hmass
  have hlab : ∀ i, s - (k i - z i) ≤ e → ℓ i = false := by
    intro i hi
    apply hminus i
    have h2 : 2 * (16 * e) / 32 = e := by omega
    have := hclaims i (by rw [h2]; exact hi)
    rw [h2] at this
    exact this
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · apply le_antisymm
    · apply sup'_le
      intro i _
      show upUpdate A e k ℓ i - z i ≤ s
      unfold upUpdate
      by_cases hl : ℓ i = true
      · have hgap : e < s - (k i - z i) := by
          by_contra h; push_neg at h; have := hlab i h; rw [this] at hl; exact absurd hl (by simp)
        simp only [hl, if_true]
        have := min_le_right (A i + 2048 * e + 512 * e) (k i + e)
        omega
      · simp only [Bool.not_eq_true] at hl
        simp only [hl, Bool.false_eq_true, if_false]
        exact zpeak_ge z k j0 i
    · obtain ⟨i, hi⟩ := zpeak_attained z k j0
      have hl : ℓ i = false := hlab i (by omega)
      calc s = k i - z i := hi.symm
        _ = upUpdate A e k ℓ i - z i := by unfold upUpdate; simp [hl]
        _ ≤ zpeak z (upUpdate A e k ℓ) j0 := zpeak_ge _ _ j0 i
  · unfold upUpdate
    by_cases hl : ℓ i = true
    · simp only [hl, if_true]; have := hk1 i; exact le_min (by omega) (by omega)
    · simp only [Bool.not_eq_true] at hl; simp only [hl, Bool.false_eq_true, if_false]
      exact hk1 i
  · unfold upUpdate
    by_cases hl : ℓ i = true
    · simp only [hl, if_true]; exact min_le_left _ _
    · simp only [Bool.not_eq_true] at hl; simp only [hl, Bool.false_eq_true, if_false]
      exact hk2 i
  · unfold upUpdate
    by_cases hl : ℓ i = true
    · simp only [hl, if_true]; have := hk2 i; exact le_min this (by omega)
    · simp only [Bool.not_eq_true] at hl; simp only [hl, Bool.false_eq_true, if_false]; rfl

/-- Lemma 3.8 over a whole upward pass starting at any pivot `k↓ ≤ c` in range. -/
theorem upward_pass_minus (Mp : DiscMap n) {A z : Fin n → ℤ} (e : ℤ) (he : 0 < e)
    (b : Fin n → ℚ) (hb : ∀ i, 0 ≤ b i)
    (hz : IsSuper Mp A (fun i => A i + 4096 * e) z)
    (hzb : ∑ i ∈ suppSuper (fun i => A i + 4096 * e) z, b i ≤ 1)
    (j0 : Fin n) (hclaim : z j0 ≤ A j0 + 128 * e)
    (ks : ℕ → Fin n → ℤ) (ls : ℕ → Fin n → Bool)
    (h01 : ∀ i, A i + 2048 * e - 512 * e ≤ ks 0 i) (h02 : ∀ i, ks 0 i ≤ A i + 2048 * e)
    (hstep : ∀ m, ks (m + 1) = upUpdate A e (ks m) (ls m))
    (hg : ∀ m, ChildMinusGuarantee Mp e (ks m) b (ls m)) :
    ∀ m, zpeak z (ks m) j0 = zpeak z (ks 0) j0 ∧
      (∀ i, A i + 2048 * e - 512 * e ≤ ks m i) ∧ (∀ i, ks m i ≤ A i + 2048 * e + 512 * e) ∧
      (∀ i, ks 0 i ≤ ks m i) ∧
      (∀ i, z i ≤ A i + 128 * e → ks m i ≤ A i + 2048 * e + 128 * e) := by
  have hpeak0 : zpeak z (ks 0) j0 ≤ 2048 * e := by
    apply sup'_le; intro i _; have := (hz.1 i).1; have := h02 i; omega
  have main : ∀ m, zpeak z (ks m) j0 = zpeak z (ks 0) j0 ∧
      (∀ i, A i + 2048 * e - 512 * e ≤ ks m i) ∧ (∀ i, ks m i ≤ A i + 2048 * e + 512 * e) ∧
      (∀ i, ks 0 i ≤ ks m i) := by
    intro m
    induction m with
    | zero => exact ⟨rfl, h01, fun i => by have := h02 i; omega, fun i => le_refl _⟩
    | succ m ih =>
      obtain ⟨ihp, ih1, ih2, ih3⟩ := ih
      obtain ⟨p1, p2, p3, p4⟩ :=
        zpeak_step Mp e he b hb hz hzb j0 hclaim (ks m) ih1 ih2 (ls m) (hg m)
      rw [hstep m]
      exact ⟨p1.trans ihp, p2, p3, fun i => le_trans (ih3 i) (p4 i)⟩
  intro m
  obtain ⟨hp, h1, h2, h3⟩ := main m
  refine ⟨hp, h1, h2, h3, fun i hi => ?_⟩
  have := zpeak_ge z (ks m) j0 i
  rw [hp] at this
  omega

/-- (3.17) from (3.15): the set of small gaps only grows during the upward pass. -/
theorem eq317_of_eq315 (z k0 kf : Fin n → ℤ) (j0 : Fin n) (e : ℤ) (b : Fin n → ℚ)
    (hb : ∀ i, 0 ≤ b i) (hpeak : zpeak z kf j0 = zpeak z k0 j0) (hmono : ∀ i, k0 i ≤ kf i)
    (h315 : 3 / 4 < ∑ i ∈ univ.filter (fun i => zpeak z k0 j0 - (k0 i - z i) < 32 * e), b i) :
    3 / 4 < ∑ i ∈ univ.filter (fun i => zpeak z kf j0 - (kf i - z i) < 32 * e), b i := by
  refine lt_of_lt_of_le h315 (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hb i))
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  rw [hpeak]; have := hmono i; omega

/-- (3.18): at the stopped pivot of the upward pass, every plus witness with a claim
outside `I₊` has `a`-mass `> 3/4` on its gaps `< q`. -/
theorem eq318 (Mp : DiscMap n) {A y : Fin n → ℤ} (e : ℤ) (he : 0 < e)
    (a : Fin n → ℚ) (ha : ∀ i, 0 ≤ a i)
    (hy : IsSub Mp A (fun i => A i + 4096 * e) y)
    (k : Fin n → ℤ) (hk1 : ∀ i, A i + 2048 * e - 512 * e ≤ k i)
    (hk2 : ∀ i, k i ≤ A i + 2048 * e + 512 * e)
    (j0 : Fin n) (hclaim : A j0 + 4096 * e - 128 * e ≤ y j0)
    (hnotI : k j0 ≤ A j0 + 2048 * e + 128 * e)
    (ℓ : Fin n → Bool) (hg : ChildPlusGuarantee Mp e k (fun i => 4 / 3 * a i) ℓ)
    (hstop : ∀ i, ℓ i = true → k i = A i + 2048 * e + 512 * e) :
    3 / 4 < ∑ i ∈ univ.filter (fun i => speak y k j0 - (y i - k i) < 32 * e), a i := by
  obtain ⟨hsub, hiff, -, hclaims⟩ :=
    lemma36_plus Mp e (16 * e) he (by omega) (by omega) hy k hk1 hk2 j0 hclaim
  by_contra hm
  push_neg at hm
  have hmass : ∑ i ∈ suppSub (fun i => k i - 16 * e)
      (fun i => max (k i - 16 * e) (y i - speak y k j0 + 16 * e)), (4 / 3 * a i) ≤ 1 := by
    have hset : suppSub (fun i => k i - 16 * e)
        (fun i => max (k i - 16 * e) (y i - speak y k j0 + 16 * e))
        = univ.filter (fun i => speak y k j0 - (y i - k i) < 32 * e) := by
      ext i
      simp only [suppSub, mem_filter, mem_univ, true_and]
      have := hiff i
      constructor
      · intro h; have := this.mp h; unfold speak; omega
      · intro h; exact this.mpr (by unfold speak at h; omega)
    rw [hset, ← mul_sum]
    linarith
  have hplus := hg _ hsub hmass
  obtain ⟨i, hi⟩ := speak_attained y k j0
  have hli : ℓ i = true := by
    apply hplus i
    have h2 : 2 * (16 * e) / 32 = e := by omega
    have := hclaims i (by rw [h2]; unfold speak at hi; omega)
    rw [h2] at this
    exact this
  have hcap := hstop i hli
  have hyu := (hy.1 i).2
  have hsj := speak_ge y k j0 j0
  simp only at hyu
  omega

end SMPG
