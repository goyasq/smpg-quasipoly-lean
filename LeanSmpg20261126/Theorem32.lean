import LeanSmpg20261126.BaseCases

/-!
# Theorem 3.2 (correctness): every output of Procedure L satisfies the labelling guarantee

`LRun Mp A h d a b ℓ` says that Procedure `L(A, D, a, b)` with `D = h 2^d` can return `ℓ`.
It is an inductive predicate with one constructor per branch of the procedure
(Step 1 mass base case, Step 2 width base case, Steps 3–6 nonbase call). The nonbase
constructor requires every child output to be itself an `LRun` of the child input.
We prove by rule induction that every such `ℓ` satisfies the guarantee of Theorem 3.2.
(Termination — that some `ℓ` exists — is the separate rank argument of Lemma 3.5.)

Claims use the exact rational margin `D/32`, written without division:
plus claim `32 y_i ≥ 32 (A_i + D) - D`, minus claim `32 z_i ≤ 32 A_i + D`.
-/

open Finset

namespace SMPG

variable {n : ℕ}

/-- Guarantee of Theorem 3.2 for input box `[A, A + D]`, exact margin `D/32`. -/
def Guar (Mp : DiscMap n) (A : Fin n → ℤ) (D : ℤ) (a b : Fin n → ℚ) (ℓ : Fin n → Bool) : Prop :=
  (∀ y, IsSub Mp A (fun i => A i + D) y → ∑ i ∈ suppSub A y, a i ≤ 1 →
      ∀ i, 32 * (A i + D) - D ≤ 32 * y i → ℓ i = true) ∧
  (∀ z, IsSuper Mp A (fun i => A i + D) z → ∑ i ∈ suppSuper (fun i => A i + D) z, b i ≤ 1 →
      ∀ i, 32 * z i ≤ 32 * A i + D → ℓ i = false)

/-- Procedure L as an inductive predicate. `D = h * 2^d`, `128 ≤ h ≤ 255`. -/
inductive LRun (Mp : DiscMap n) :
    (Fin n → ℤ) → ℕ → ℕ → (Fin n → ℚ) → (Fin n → ℚ) → (Fin n → Bool) → Prop
  /-- Step 1: mass base case. -/
  | massBase (A : Fin n → ℤ) (h d : ℕ) (a b : Fin n → ℚ) (hab : ∀ i, 1 < a i * b i) :
      LRun Mp A h d a b (fun i => decide (1 < b i))
  /-- Step 2: width base case (d < 12), via the clipped iteration of Lemma 3.3. -/
  | widthBase (A : Fin n → ℤ) (h d : ℕ) (a b : Fin n → ℚ) (hnm : ¬ ∀ i, 1 < a i * b i) (hd : d < 12) (k : ℕ)
      (hfix : T Mp A (fun i => A i + (h : ℤ) * 2 ^ d)
        ((T Mp A (fun i => A i + (h : ℤ) * 2 ^ d))^[k] (fun i => A i + (h : ℤ) * 2 ^ d))
        = (T Mp A (fun i => A i + (h : ℤ) * 2 ^ d))^[k] (fun i => A i + (h : ℤ) * 2 ^ d)) :
      LRun Mp A h d a b (fun i => decide (2 * A i + (h : ℤ) * 2 ^ d <
        2 * (T Mp A (fun i => A i + (h : ℤ) * 2 ^ d))^[k] (fun i => A i + (h : ℤ) * 2 ^ d) i))
  /-- Steps 3–6: nonbase call (d ≥ 12), with `e = h 2^(d-12)`, so `D = 4096 e`. -/
  | step (A : Fin n → ℤ) (h d : ℕ) (a b : Fin n → ℚ) (hnm : ¬ ∀ i, 1 < a i * b i) (hd : 12 ≤ d)
      (ks : ℕ → Fin n → ℤ) (ls : ℕ → Fin n → Bool) (m1 : ℕ)
      (hd0 : ks 0 = fun i => A i + 2048 * ((h : ℤ) * 2 ^ (d - 12)))
      (hdstep : ∀ m, ks (m + 1) = downUpdate A ((h : ℤ) * 2 ^ (d - 12)) (ks m) (ls m))
      (hdrun : ∀ m, LRun Mp (fun i => ks m i - 16 * ((h : ℤ) * 2 ^ (d - 12))) h (d - 7)
        a (fun i => 4 / 3 * b i) (ls m))
      (hdstop : downUpdate A ((h : ℤ) * 2 ^ (d - 12)) (ks m1) (ls m1) = ks m1)
      (us : ℕ → Fin n → ℤ) (vs : ℕ → Fin n → Bool) (m2 : ℕ)
      (hu0 : us 0 = ks m1)
      (hustep : ∀ m, us (m + 1) = upUpdate A ((h : ℤ) * 2 ^ (d - 12)) (us m) (vs m))
      (hurun : ∀ m, LRun Mp (fun i => us m i - 16 * ((h : ℤ) * 2 ^ (d - 12))) h (d - 7)
        (fun i => 4 / 3 * a i) b (vs m))
      (hustop : upUpdate A ((h : ℤ) * 2 ^ (d - 12)) (us m2) (vs m2) = us m2)
      (ℓ0 : Fin n → Bool)
      (hprun : LRun Mp (fun i => us m2 i - 1024 * ((h : ℤ) * 2 ^ (d - 12))) h (d - 1) a b ℓ0)
      (ℓc : Fin n → Bool)
      (hcrun : LRun Mp A h d (fun i => if ℓ0 i then 4 / 5 * a i else 8 / 5 * a i)
        (fun i => if ℓ0 i then 8 / 5 * b i else 4 / 5 * b i) ℓc) :
      LRun Mp A h d a b (fun i =>
        if ks m1 i < A i + 2048 * ((h : ℤ) * 2 ^ (d - 12)) - 128 * ((h : ℤ) * 2 ^ (d - 12))
        then false
        else if A i + 2048 * ((h : ℤ) * 2 ^ (d - 12)) + 128 * ((h : ℤ) * 2 ^ (d - 12)) < us m2 i
        then true else ℓc i)

/-- masses stay positive along the recursion -/
theorem pos_four_thirds {a : Fin n → ℚ} (ha : ∀ i, 0 < a i) : ∀ i, 0 < 4 / 3 * a i :=
  fun i => by have := ha i; positivity

theorem pos_rew {a : Fin n → ℚ} (ha : ∀ i, 0 < a i) (ℓ0 : Fin n → Bool) (x y : ℚ)
    (hx : 0 < x) (hy : 0 < y) : ∀ i, 0 < (if ℓ0 i then x * a i else y * a i) := by
  intro i; have := ha i; split_ifs <;> positivity

theorem pow_split (h : ℤ) (d : ℕ) (hd : 12 ≤ d) :
    h * 2 ^ d = 4096 * (h * 2 ^ (d - 12)) ∧ h * 2 ^ (d - 7) = 32 * (h * 2 ^ (d - 12)) ∧
    h * 2 ^ (d - 1) = 2048 * (h * 2 ^ (d - 12)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 12 := ⟨d - 12, by omega⟩
  simp only [show k + 12 - 12 = k by omega, show k + 12 - 7 = k + 5 by omega,
    show k + 12 - 1 = k + 11 by omega, pow_add]
  refine ⟨by ring, by ring, by ring⟩

/-- Convert the exact-margin guarantee to the integer-margin form when `D = 32 m`. -/
theorem guar_to_box (Mp : DiscMap n) (lo hi : Fin n → ℤ) (D m : ℤ) (hhi : ∀ i, hi i = lo i + D)
    (hm : D = 32 * m) (a b : Fin n → ℚ) (ℓ : Fin n → Bool) (G : Guar Mp lo D a b ℓ) :
    BoxGuarantee Mp lo hi m a b ℓ := by
  have hfun : (fun i => lo i + D) = hi := funext (fun i => (hhi i).symm)
  unfold Guar at G
  rw [hfun] at G
  constructor
  · intro y hy hya i hi'
    exact G.1 y hy hya i (by have := hhi i; omega)
  · intro z hz hzb i hi'
    exact G.2 z hz hzb i (by omega)

/-- **Theorem 3.2 (correctness).** Every label vector that Procedure L can return on an
input with positive masses and `128 ≤ h` satisfies the labelling guarantee. -/
theorem theorem32 (Mp : DiscMap n) {A : Fin n → ℤ} {h d : ℕ} {a b : Fin n → ℚ}
    {ℓ : Fin n → Bool} (hrun : LRun Mp A h d a b ℓ) :
    0 < h → (∀ i, 0 < a i) → (∀ i, 0 < b i) → Guar Mp A ((h : ℤ) * 2 ^ d) a b ℓ := by
  induction hrun with
  | massBase A h d a b hab =>
    intro hh ha hb
    have hD : 0 < (h : ℤ) * 2 ^ d := by
      have : (0 : ℤ) < h := by exact_mod_cast hh
      positivity
    have := mass_base Mp A (fun i => A i + (h : ℤ) * 2 ^ d) 0 (fun i => by simp; omega)
      (fun i => by simp; omega) a b (fun i => (ha i).le) (fun i => (hb i).le) hab
    -- margin 0 version is weaker than needed: redo directly with margin D/32
    constructor
    · intro y hy hya i hi
      by_contra hl
      simp only [decide_eq_true_eq] at hl
      push_neg at hl
      have hai : 1 < a i := by
        by_contra h'; push_neg at h'
        have h1 := hab i
        have : a i * b i ≤ 1 * 1 := mul_le_mul h' hl (hb i).le (by norm_num)
        linarith
      have hnot : i ∉ suppSub A y := by
        intro hmem
        have := single_le_sum (fun j _ => (ha j).le) hmem
        linarith
      simp only [suppSub, mem_filter, mem_univ, true_and, not_lt] at hnot
      have := (hy.1 i).1
      omega
    · intro z hz hzb i hi
      by_contra hl
      simp only [decide_eq_false_iff_not, not_not] at hl
      have hnot : i ∉ suppSuper (fun i => A i + (h : ℤ) * 2 ^ d) z := by
        intro hmem
        have := single_le_sum (fun j _ => (hb j).le) hmem
        linarith
      simp only [suppSuper, mem_filter, mem_univ, true_and, not_lt] at hnot
      have := (hz.1 i).2
      omega
  | widthBase A h d a b hnm hd k hfix =>
    intro hh ha hb
    have hD : 0 < (h : ℤ) * 2 ^ d := by
      have : (0 : ℤ) < h := by exact_mod_cast hh
      positivity
    constructor
    · intro y hy _ i hi
      have := (width_base_general Mp A ((h : ℤ) * 2 ^ d) hD k hfix y
        (fun i => A i + (h : ℤ) * 2 ^ d) hy
        ⟨fun j => ⟨by show A j ≤ A j + (h : ℤ) * 2 ^ d; omega, le_refl _⟩,
          fun j hj => absurd hj (lt_irrefl _)⟩ i).1 (by omega)
      simpa using this
    · intro z hz _ i hi
      have := (width_base_general Mp A ((h : ℤ) * 2 ^ d) hD k hfix A z
        ⟨fun j => ⟨le_refl _, by show A j ≤ A j + (h : ℤ) * 2 ^ d; omega⟩,
          fun j hj => absurd hj (lt_irrefl _)⟩ hz i).2 (by omega)
      simpa using this
  | step A h d a b hnm hd ks ls m1 hd0 hdstep hdrun hdstop us vs m2 hu0 hustep hurun hustop
      ℓ0 hprun ℓc hcrun ihd ihu ihp ihc =>
    intro hh ha hb
    set e : ℤ := (h : ℤ) * 2 ^ (d - 12) with he_def
    have he : 0 < e := by
      have : (0 : ℤ) < h := by exact_mod_cast hh
      positivity
    obtain ⟨hD, hq, hD2⟩ := pow_split (h : ℤ) d hd
    rw [← he_def] at hD hq hD2
    have Bd : ∀ m, BoxGuarantee Mp (fun i => ks m i - 16 * e) (fun i => ks m i + 16 * e) e
        a (fun i => 4 / 3 * b i) (ls m) := fun m =>
      guar_to_box Mp _ _ _ e (fun i => by rw [hq]; ring) hq _ _ _
        (ihd m hh ha (pos_four_thirds hb))
    have Bu : ∀ m, BoxGuarantee Mp (fun i => us m i - 16 * e) (fun i => us m i + 16 * e) e
        (fun i => 4 / 3 * a i) b (vs m) := fun m =>
      guar_to_box Mp _ _ _ e (fun i => by rw [hq]; ring) hq _ _ _
        (ihu m hh (pos_four_thirds ha) hb)
    have hprov : BoxGuarantee Mp (fun i => us m2 i - 1024 * e) (fun i => us m2 i + 1024 * e)
        (64 * e) a b ℓ0 :=
      guar_to_box Mp _ _ _ (64 * e) (fun i => by rw [hD2]; ring) (by rw [hD2]; ring) _ _ _
        (ihp hh ha hb)
    have hcont : BoxGuarantee Mp A (fun i => A i + 4096 * e) (128 * e)
        (fun i => if ℓ0 i then 4 / 5 * a i else 8 / 5 * a i)
        (fun i => if ℓ0 i then 8 / 5 * b i else 4 / 5 * b i) ℓc :=
      guar_to_box Mp _ _ _ (128 * e) (fun i => by rw [hD]) (by rw [hD]; ring) _ _ _
        (ihc hh (pos_rew ha ℓ0 _ _ (by norm_num) (by norm_num))
          (pos_rew hb ℓ0 _ _ (by norm_num) (by norm_num)))
    have S := induction_step Mp A e he a b ha hb ks ls m1 hd0 hdstep
      (fun m => (Bd m).1) (fun m => (Bd m).2) hdstop
      us vs m2 hu0 hustep (fun m => (Bu m).2) (fun m => (Bu m).1) hustop ℓ0 hprov ℓc hcont
    rw [hD]
    constructor
    · intro y hy hya i hi
      exact S.1 y hy hya i (by show A i + 4096 * e - 128 * e ≤ y i; omega)
    · intro z hz hzb i hi
      exact S.2 z hz hzb i (by show z i ≤ A i + 128 * e; omega)

end SMPG
