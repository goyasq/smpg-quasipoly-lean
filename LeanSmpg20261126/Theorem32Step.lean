import LeanSmpg20261126.Lemma38

/-!
# Theorem 3.2: the induction step (Section 3.5)

If every child call of a nonbase call satisfies the labelling guarantee of Theorem 3.2,
then so does the parent's output.  The two pivot passes are arbitrary finite sequences of
updates that stop at an unchanged update; the provisional call and the continuation are
arbitrary label vectors satisfying their guarantees.
-/

open Finset

namespace SMPG

variable {n : ℕ}

/-- Labelling guarantee (Theorem 3.2) for the box `[lo, hi]` with claim margin `m`
and masses `a`, `b`.  `true = +`. -/
def BoxGuarantee (Mp : DiscMap n) (lo hi : Fin n → ℤ) (m : ℤ) (a b : Fin n → ℚ)
    (ℓ : Fin n → Bool) : Prop :=
  (∀ y, IsSub Mp lo hi y → ∑ i ∈ suppSub lo y, a i ≤ 1 → ∀ i, hi i - m ≤ y i → ℓ i = true) ∧
  (∀ z, IsSuper Mp lo hi z → ∑ i ∈ suppSuper hi z, b i ≤ 1 → ∀ i, z i ≤ lo i + m → ℓ i = false)

theorem down_range (A : Fin n → ℤ) (e : ℤ) (he : 0 < e) (ks : ℕ → Fin n → ℤ)
    (ls : ℕ → Fin n → Bool) (h0 : ks 0 = fun i => A i + 2048 * e)
    (hstep : ∀ m, ks (m + 1) = downUpdate A e (ks m) (ls m)) :
    ∀ m i, A i + 2048 * e - 512 * e ≤ ks m i ∧ ks m i ≤ A i + 2048 * e := by
  intro m
  induction m with
  | zero => intro i; rw [h0]; constructor <;> (show _ ≤ _; simp only; omega)
  | succ m ih =>
    intro i
    rw [hstep m]
    unfold downUpdate
    obtain ⟨h1, h2⟩ := ih i
    split_ifs
    · exact ⟨h1, h2⟩
    · exact ⟨le_max_left _ _, max_le (by omega) (by omega)⟩

theorem down_stop (A : Fin n → ℤ) (e : ℤ) (he : 0 < e) (k : Fin n → ℤ) (ℓ : Fin n → Bool)
    (hk : ∀ i, A i + 2048 * e - 512 * e ≤ k i)
    (hst : downUpdate A e k ℓ = k) : ∀ i, ℓ i = false → k i = A i + 2048 * e - 512 * e := by
  intro i hl
  have := congrFun hst i
  unfold downUpdate at this
  simp only [hl, Bool.false_eq_true, if_false] at this
  have := hk i
  rcases le_total (A i + 2048 * e - 512 * e) (k i - e) with h | h
  · rw [max_eq_right h] at *; omega
  · rw [max_eq_left h] at *; omega

theorem up_stop (A : Fin n → ℤ) (e : ℤ) (he : 0 < e) (k : Fin n → ℤ) (ℓ : Fin n → Bool)
    (hk : ∀ i, k i ≤ A i + 2048 * e + 512 * e)
    (hst : upUpdate A e k ℓ = k) : ∀ i, ℓ i = true → k i = A i + 2048 * e + 512 * e := by
  intro i hl
  have := congrFun hst i
  unfold upUpdate at this
  simp only [hl, if_true] at this
  have := hk i
  rcases le_total (A i + 2048 * e + 512 * e) (k i + e) with h | h
  · rw [min_eq_left h] at *; omega
  · rw [min_eq_right h] at *; omega

theorem up_range (A : Fin n → ℤ) (e : ℤ) (he : 0 < e) (us : ℕ → Fin n → ℤ)
    (vs : ℕ → Fin n → Bool)
    (h01 : ∀ i, A i + 2048 * e - 512 * e ≤ us 0 i) (h02 : ∀ i, us 0 i ≤ A i + 2048 * e)
    (hstep : ∀ m, us (m + 1) = upUpdate A e (us m) (vs m)) :
    ∀ m i, A i + 2048 * e - 512 * e ≤ us m i ∧ us m i ≤ A i + 2048 * e + 512 * e ∧
      us 0 i ≤ us m i := by
  intro m
  induction m with
  | zero => intro i; exact ⟨h01 i, by have := h02 i; omega, le_refl _⟩
  | succ m ih =>
    intro i
    rw [hstep m]
    unfold upUpdate
    obtain ⟨h1, h2, h3⟩ := ih i
    split_ifs
    · exact ⟨le_min (by omega) (by omega), min_le_left _ _, le_min (by omega) (by omega)⟩
    · exact ⟨h1, h2, h3⟩

/-- **Theorem 3.2, induction step.** -/
theorem induction_step (Mp : DiscMap n) (A : Fin n → ℤ) (e : ℤ) (he : 0 < e)
    (a b : Fin n → ℚ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    -- downward pass
    (ks : ℕ → Fin n → ℤ) (ls : ℕ → Fin n → Bool) (m1 : ℕ)
    (hd0 : ks 0 = fun i => A i + 2048 * e)
    (hdstep : ∀ m, ks (m + 1) = downUpdate A e (ks m) (ls m))
    (hdgp : ∀ m, ChildPlusGuarantee Mp e (ks m) a (ls m))
    (hdgm : ∀ m, ChildMinusGuarantee Mp e (ks m) (fun i => 4 / 3 * b i) (ls m))
    (hdstop : downUpdate A e (ks m1) (ls m1) = ks m1)
    -- upward pass
    (us : ℕ → Fin n → ℤ) (vs : ℕ → Fin n → Bool) (m2 : ℕ)
    (hu0 : us 0 = ks m1)
    (hustep : ∀ m, us (m + 1) = upUpdate A e (us m) (vs m))
    (hugm : ∀ m, ChildMinusGuarantee Mp e (us m) b (vs m))
    (hugp : ∀ m, ChildPlusGuarantee Mp e (us m) (fun i => 4 / 3 * a i) (vs m))
    (hustop : upUpdate A e (us m2) (vs m2) = us m2)
    -- provisional call (width D/2 centered at the final pivot)
    (ℓ0 : Fin n → Bool)
    (hprov : BoxGuarantee Mp (fun i => us m2 i - 1024 * e) (fun i => us m2 i + 1024 * e)
      (64 * e) a b ℓ0)
    -- continuation with the reweighted masses
    (ℓc : Fin n → Bool)
    (hcont : BoxGuarantee Mp A (fun i => A i + 4096 * e) (128 * e)
      (fun i => if ℓ0 i then 4 / 5 * a i else 8 / 5 * a i)
      (fun i => if ℓ0 i then 8 / 5 * b i else 4 / 5 * b i) ℓc) :
    BoxGuarantee Mp A (fun i => A i + 4096 * e) (128 * e) a b
      (fun i => if ks m1 i < A i + 2048 * e - 128 * e then false
        else if A i + 2048 * e + 128 * e < us m2 i then true else ℓc i) := by
  have hdr := down_range A e he ks ls hd0 hdstep
  have hur := up_range A e he us vs (fun i => by rw [hu0]; exact (hdr m1 i).1)
    (fun i => by rw [hu0]; exact (hdr m1 i).2) hustep
  have ha0 : ∀ i, 0 ≤ a i := fun i => (ha i).le
  have hb0 : ∀ i, 0 ≤ b i := fun i => (hb i).le
  constructor
  · -- plus witnesses
    intro y hy hya i hi
    obtain ⟨-, -, -, -, hnotIm⟩ :=
      downward_pass_plus Mp e he a ha0 hy hya i hi ks ls hd0 hdstep hdgp m1
    have h1 : ¬ ks m1 i < A i + 2048 * e - 128 * e := by have := hnotIm i hi; omega
    simp only [h1, if_false]
    by_cases h2 : A i + 2048 * e + 128 * e < us m2 i
    · simp [h2]
    simp only [h2, if_false]
    -- (3.18) at the final pivot
    have h318 := eq318 Mp e he a ha0 hy (us m2) (fun j => (hur m2 j).1) (fun j => (hur m2 j).2.1)
      i hi (by omega) (vs m2) (hugp m2)
      (up_stop A e he (us m2) (vs m2) (fun j => (hur m2 j).2.1) hustop)
    -- provisional translation (Lemma 3.6 with r = D/2)
    obtain ⟨hsub, hiff, hsupp, hclaims⟩ := lemma36_plus Mp e (1024 * e) he (by omega) (le_refl _)
      hy (us m2) (fun j => (hur m2 j).1) (fun j => (hur m2 j).2.1) i hi
    have hmass : ∑ j ∈ suppSub (fun j => us m2 j - 1024 * e)
        (fun j => max (us m2 j - 1024 * e) (y j - univ.sup' ⟨i, mem_univ _⟩
          (fun j => y j - us m2 j) + 1024 * e)), a j ≤ 1 := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => ha0 j)) hya
      intro j hj
      simp only [suppSub, mem_filter, mem_univ, true_and] at hj ⊢
      exact hsupp j hj
    have hpl := hprov.1 _ hsub hmass
    -- G_y ⊆ S_y ∩ {ℓ0 = +}
    set G := univ.filter (fun j => speak y (us m2) i - (y j - us m2 j) < 32 * e) with hG
    have hGsub : G ⊆ suppSub A y ∩ univ.filter (fun j => ℓ0 j = true) := by
      intro j hj
      simp only [hG, mem_filter, mem_univ, true_and] at hj
      simp only [suppSub, mem_inter, mem_filter, mem_univ, true_and]
      have hc : univ.sup' ⟨i, mem_univ _⟩ (fun j => y j - us m2 j) - (y j - us m2 j)
          < 2 * (1024 * e) := by unfold speak at hj; omega
      refine ⟨hsupp j ((hiff j).mpr hc), hpl j ?_⟩
      have h64 : 2 * (1024 * e) / 32 = 64 * e := by omega
      have := hclaims j (by rw [h64]; unfold speak at hj; omega)
      rw [h64] at this
      exact this
    have hQ : 3 / 4 < ∑ j ∈ suppSub A y ∩ univ.filter (fun j => ℓ0 j = true), a j :=
      lt_of_lt_of_le h318 (sum_le_sum_of_subset_of_nonneg hGsub (fun j _ _ => ha0 j))
    have hrw := reweight_lt_one (suppSub A y) (univ.filter (fun j => ℓ0 j = true)) a ha hya hQ
    have hbar : ∑ j ∈ suppSub A y, (fun j => if ℓ0 j then 4 / 5 * a j else 8 / 5 * a j) j ≤ 1 := by
      refine le_of_lt (lt_of_eq_of_lt (sum_congr rfl (fun j _ => ?_)) hrw)
      simp only [mem_filter, mem_univ, true_and]
    exact hcont.1 y hy hbar i hi
  · -- minus witnesses
    intro z hz hzb i hi
    obtain ⟨hpeq, -, -, hmono, hnotIp⟩ :=
      upward_pass_minus Mp e he b hb0 hz hzb i hi us vs (fun j => (hur 0 j).1)
        (fun j => by rw [hu0]; exact (hdr m1 j).2) hustep hugm m2
    have h2 : ¬ A i + 2048 * e + 128 * e < us m2 i := by have := hnotIp i hi; omega
    by_cases h1 : ks m1 i < A i + 2048 * e - 128 * e
    · simp [h1]
    simp only [h1, h2, if_false]
    -- (3.15) at the stopped downward pivot, then (3.17)
    have h315 := eq315 Mp e he b hb0 hz (ks m1) (fun j => (hdr m1 j).1)
      (fun j => by have := (hdr m1 j).2; omega) i hi (by omega) (ls m1) (hdgm m1)
      (down_stop A e he (ks m1) (ls m1) (fun j => (hdr m1 j).1) hdstop)
    have h317 := eq317_of_eq315 z (us 0) (us m2) i e b hb0 hpeq hmono (by rw [hu0]; exact h315)
    -- provisional translation (minus, r = D/2)
    have hpk : 1408 * e ≤ us m2 i - z i := by
      have := hmono i; rw [hu0] at this; omega
    obtain ⟨hsuper, hiff, hsupp, hclaims⟩ := lemma36_minus Mp e (1024 * e) (by omega) (le_refl _)
      hz (us m2) (fun j => (hur m2 j).1) (fun j => (hur m2 j).2.1) i hpk
    have hmass : ∑ j ∈ suppSuper (fun j => us m2 j + 1024 * e)
        (fun j => min (us m2 j + 1024 * e) (z j + univ.sup' ⟨i, mem_univ _⟩
          (fun j => us m2 j - z j) - 1024 * e)), b j ≤ 1 := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hb0 j)) hzb
      intro j hj
      simp only [suppSuper, mem_filter, mem_univ, true_and] at hj ⊢
      exact hsupp j hj
    have hmi := hprov.2 _ hsuper hmass
    set G := univ.filter (fun j => zpeak z (us m2) i - (us m2 j - z j) < 32 * e) with hG
    have hGsub : G ⊆ suppSuper (fun j => A j + 4096 * e) z ∩
        univ.filter (fun j => ℓ0 j = false) := by
      intro j hj
      simp only [hG, mem_filter, mem_univ, true_and] at hj
      simp only [suppSuper, mem_inter, mem_filter, mem_univ, true_and]
      have hc : univ.sup' ⟨i, mem_univ _⟩ (fun j => us m2 j - z j) - (us m2 j - z j)
          < 2 * (1024 * e) := by unfold zpeak at hj; omega
      refine ⟨hsupp j ((hiff j).mpr hc), hmi j ?_⟩
      have h64 : 2 * (1024 * e) / 32 = 64 * e := by omega
      have := hclaims j (by rw [h64]; unfold zpeak at hj; omega)
      rw [h64] at this
      exact this
    have hQ : 3 / 4 < ∑ j ∈ suppSuper (fun j => A j + 4096 * e) z ∩
        univ.filter (fun j => ℓ0 j = false), b j :=
      lt_of_lt_of_le h317 (sum_le_sum_of_subset_of_nonneg hGsub (fun j _ _ => hb0 j))
    have hrw := reweight_lt_one (suppSuper (fun j => A j + 4096 * e) z)
      (univ.filter (fun j => ℓ0 j = false)) b hb hzb hQ
    have hbar : ∑ j ∈ suppSuper (fun j => A j + 4096 * e) z,
        (fun j => if ℓ0 j then 8 / 5 * b j else 4 / 5 * b j) j ≤ 1 := by
      refine le_of_lt (lt_of_eq_of_lt (sum_congr rfl (fun j _ => ?_)) hrw)
      simp only [mem_filter, mem_univ, true_and]
      cases ℓ0 j <;> simp
    exact hcont.2 z hz hbar i hi

end SMPG
