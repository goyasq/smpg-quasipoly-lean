import Mathlib

/-!
# Section 3 of "Turn-Based Stochastic Mean-Payoff Games in Deterministic
Quasipolynomial Time" — basic lemmas

Abstract setting (3.1): `F : (Fin n → ℝ) → (Fin n → ℝ)` monotone with
`F (t + c·1) = F t + γ c·1`, `0 < γ < 1`.
-/

open Finset

namespace SMPG

/-- The standing hypotheses (3.1). -/
structure DiscMap (n : ℕ) where
  F : (Fin n → ℝ) → (Fin n → ℝ)
  γ : ℝ
  mono : Monotone F
  transl : ∀ (t : Fin n → ℝ) (c : ℝ), F (t + fun _ => c) = F t + fun _ => γ * c
  γpos : 0 < γ
  γlt : γ < 1

variable {n : ℕ}

/-- cast an integer vector to a real vector -/
def toR (y : Fin n → ℤ) : Fin n → ℝ := fun j => (y j : ℝ)

/-- Definition 3.1: integer subsolution in the box `[A, u]`. -/
def IsSub (M : DiscMap n) (A u y : Fin n → ℤ) : Prop :=
  (∀ i, A i ≤ y i ∧ y i ≤ u i) ∧ ∀ i, A i < y i → (y i : ℝ) ≤ M.F (toR y) i

/-- Definition 3.1: integer supersolution in the box `[A, u]`. -/
def IsSuper (M : DiscMap n) (A u z : Fin n → ℤ) : Prop :=
  (∀ i, A i ≤ z i ∧ z i ≤ u i) ∧ ∀ i, z i < u i → M.F (toR z) i ≤ (z i : ℝ)

/-- Lemma 3.3, first part (comparison principle). -/
theorem comparison (M : DiscMap n) {A u y z : Fin n → ℤ}
    (hy : IsSub M A u y) (hz : IsSuper M A u z) : ∀ i, y i ≤ z i := by
  by_contra h
  push_neg at h
  obtain ⟨i0, hi0⟩ := h
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => y j - z j)
    ⟨i0, Finset.mem_univ _⟩
  have hi0' : y i0 - z i0 ≤ y i - z i := hi i0 (Finset.mem_univ _)
  have hmpos : 0 < y i - z i := by omega
  have hyA : A i < y i := by have := (hz.1 i).1; omega
  have hzu : z i < u i := by have := (hy.1 i).2; omega
  have h1 := hy.2 i hyA
  have h2 := hz.2 i hzu
  have hle : toR y ≤ toR z + fun _ => ((y i - z i : ℤ) : ℝ) := by
    intro j
    have hj : y j - z j ≤ y i - z i := hi j (Finset.mem_univ _)
    simp only [toR, Pi.add_apply]
    exact_mod_cast (by omega : y j ≤ z j + (y i - z i))
  have h3 := M.mono hle i
  rw [M.transl] at h3
  simp only [Pi.add_apply] at h3
  have hmR : (0:ℝ) < ((y i - z i : ℤ) : ℝ) := by exact_mod_cast hmpos
  have hyz : ((y i : ℤ) : ℝ) = (z i : ℝ) + ((y i - z i : ℤ) : ℝ) := by push_cast; ring
  have hγ := M.γlt
  nlinarith

/-- The clipped iteration map of Lemma 3.3. -/
noncomputable def T (M : DiscMap n) (A u : Fin n → ℤ) (t : Fin n → ℤ) : Fin n → ℤ :=
  fun i => min (u i) (max (A i) ⌊M.F (toR t) i⌋)

theorem T_mono (M : DiscMap n) (A u : Fin n → ℤ) : Monotone (T M A u) := by
  intro s t hst i
  have : toR s ≤ toR t := fun j => by simp only [toR]; exact_mod_cast hst j
  have h := M.mono this i
  unfold T
  apply min_le_min_left
  apply max_le_max_left
  exact Int.floor_mono h

theorem sub_le_T (M : DiscMap n) {A u y : Fin n → ℤ} (hy : IsSub M A u y) :
    y ≤ T M A u y := by
  intro i
  unfold T
  rcases lt_or_eq_of_le (hy.1 i).1 with h | h
  · have := hy.2 i h
    exact le_min (hy.1 i).2 (le_max_of_le_right (Int.le_floor.mpr this))
  · rw [← h]
    exact le_min (h ▸ (hy.1 i).2) (le_max_left _ _)

/-- Lemma 3.3, second part: every subsolution lies below every iterate from the top. -/
theorem sub_le_iter (M : DiscMap n) {A u y : Fin n → ℤ} (hy : IsSub M A u y) :
    ∀ m : ℕ, y ≤ (T M A u)^[m] u := by
  intro m
  induction m with
  | zero => exact fun i => (hy.1 i).2
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (sub_le_T M hy) (T_mono M A u ih)

/-- A fixed point of the clipped map is a subsolution. -/
theorem fixed_isSub (M : DiscMap n) {A u t : Fin n → ℤ} (hAu : A ≤ u)
    (ht : T M A u t = t) : IsSub M A u t := by
  have ht' : ∀ i, t i = min (u i) (max (A i) ⌊M.F (toR t) i⌋) := fun i =>
    (congrFun ht i).symm
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [ht' i]
    exact ⟨le_min (hAu i) (le_max_left _ _), min_le_left _ _⟩
  · have h1 : t i ≤ max (A i) ⌊M.F (toR t) i⌋ := by rw [ht' i]; exact min_le_right _ _
    have h2 : t i ≤ ⌊M.F (toR t) i⌋ := by
      rcases le_total (A i) ⌊M.F (toR t) i⌋ with h | h
      · rwa [max_eq_right h] at h1
      · rw [max_eq_left h] at h1; omega
    exact Int.le_floor.mp h2

/-- Lemma 3.3: if the iteration from the top stops at `t*`, then `y ≤ t* ≤ z` for every
subsolution `y` and supersolution `z`. -/
theorem box_iteration (M : DiscMap n) {A u : Fin n → ℤ} (hAu : A ≤ u) (m : ℕ)
    (hfix : T M A u ((T M A u)^[m] u) = (T M A u)^[m] u)
    {y z : Fin n → ℤ} (hy : IsSub M A u y) (hz : IsSuper M A u z) :
    y ≤ (T M A u)^[m] u ∧ (T M A u)^[m] u ≤ z :=
  ⟨sub_le_iter M hy m, comparison M (fixed_isSub M hAu hfix) hz⟩

/-! ## Lemma 3.6 (translation and clipping), plus case -/

/-- The core inequality of Lemma 3.6 (plus case): if `y` is a subsolution, `t ≤ 0` and
`y' ≥ y + t` with equality on the child support, which lies in the parent support,
then `y'` satisfies the subsolution inequality on the child support. -/
theorem transl_plus (M : DiscMap n) {A u y y' : Fin n → ℤ} (hy : IsSub M A u y)
    (t : ℤ) (ht : t ≤ 0) (hge : ∀ j, y j + t ≤ y' j)
    (i : Fin n) (heq : y' i = y i + t) (hsupp : A i < y i) :
    (y' i : ℝ) ≤ M.F (toR y') i := by
  have hle : toR y + (fun _ => (t : ℝ)) ≤ toR y' := fun j => by
    simp only [toR, Pi.add_apply]; exact_mod_cast hge j
  have h1 := M.mono hle i
  rw [M.transl] at h1
  simp only [Pi.add_apply] at h1
  have h2 := hy.2 i hsupp
  have htR : (t : ℝ) ≤ 0 := by exact_mod_cast ht
  have : (y' i : ℝ) = y i + t := by rw [heq]; push_cast; ring
  have hγ1 := M.γlt
  have hγ0 := M.γpos
  nlinarith

/-- Lemma 3.6, minus case. -/
theorem transl_minus (M : DiscMap n) {A u z z' : Fin n → ℤ} (hz : IsSuper M A u z)
    (t : ℤ) (ht : 0 ≤ t) (hle : ∀ j, z' j ≤ z j + t)
    (i : Fin n) (heq : z' i = z i + t) (hsupp : z i < u i) :
    M.F (toR z') i ≤ (z' i : ℝ) := by
  have hle' : toR z' ≤ toR z + (fun _ => (t : ℝ)) := fun j => by
    simp only [toR, Pi.add_apply]; exact_mod_cast hle j
  have h1 := M.mono hle' i
  rw [M.transl] at h1
  simp only [Pi.add_apply] at h1
  have h2 := hz.2 i hsupp
  have htR : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have : (z' i : ℝ) = z i + t := by rw [heq]; push_cast; ring
  have hγ1 := M.γlt
  have hγ0 := M.γpos
  nlinarith

/-- Lemma 3.6 (plus case), full statement with the explicit clipped vector.
Box parameters: `D = 4096 e`, `M = 512 e`, `P = 128 e`, child width `r = 2 h` with
`h ≤ D/4 = 1024 e`.  The parent witness `y` has a claim (some `y j ≥ A j + D - P`) and the
pivot satisfies `|k - c| ≤ M` with `c = A + D/2`.  The translated vector is
`y'_i = max (k_i - h) (y_i - s + h)` where `s` is the peak. -/
theorem lemma36_plus (Mp : DiscMap n) {A y : Fin n → ℤ} (e h : ℤ) (_he : 0 < e)
    (hh : 0 < h) (hh2 : h ≤ 1024 * e)
    (hy : IsSub Mp A (fun i => A i + 4096 * e) y)
    (k : Fin n → ℤ) (hk1 : ∀ i, A i + 2048 * e - 512 * e ≤ k i)
    (hk2 : ∀ i, k i ≤ A i + 2048 * e + 512 * e)
    (j0 : Fin n) (hclaim : A j0 + 4096 * e - 128 * e ≤ y j0) :
    let s := Finset.univ.sup' ⟨j0, Finset.mem_univ _⟩ (fun i => y i - k i)
    let y' : Fin n → ℤ := fun i => max (k i - h) (y i - s + h)
    IsSub Mp (fun i => k i - h) (fun i => k i + h) y' ∧
    (∀ i, k i - h < y' i ↔ s - (y i - k i) < 2 * h) ∧
    (∀ i, k i - h < y' i → A i < y i) ∧
    (∀ i, s - (y i - k i) ≤ 2 * h / 32 → k i + h - 2 * h / 32 ≤ y' i) := by
  intro s y'
  have hs_ge : ∀ i, y i - k i ≤ s := fun i =>
    Finset.le_sup' (fun i => y i - k i) (Finset.mem_univ i)
  have hs_claim : y j0 - k j0 ≤ s := hs_ge j0
  -- (3.14): s ≥ D/2 - M - P = 1408 e
  have hs14 : 1408 * e ≤ s := by have := hk2 j0; omega
  -- support containment: outside the parent support the gap is ≥ 23D/32 > 2h
  have hsupp : ∀ i, k i - h < y' i → A i < y i := by
    intro i hi
    by_contra hA
    have hyA : y i = A i := le_antisymm (by omega) (hy.1 i).1
    have := hk1 i
    have hmax : y' i = max (k i - h) (y i - s + h) := rfl
    rcases le_total (k i - h) (y i - s + h) with hc | hc
    · rw [max_eq_right hc] at hmax; omega
    · rw [max_eq_left hc] at hmax; omega
  refine ⟨⟨fun i => ⟨le_max_left _ _, ?_⟩, fun i hi => ?_⟩, fun i => ?_, hsupp, fun i hi => ?_⟩
  · show max (k i - h) (y i - s + h) ≤ k i + h
    exact max_le (by omega) (by have := hs_ge i; omega)
  · -- subsolution inequality via transl_plus with t = h - s ≤ 0
    have hi' : k i - h < y' i := hi
    have heq : y' i = y i + (h - s) := by
      have hmax : y' i = max (k i - h) (y i - s + h) := rfl
      rcases le_total (k i - h) (y i - s + h) with hc | hc
      · rw [max_eq_right hc] at hmax; omega
      · rw [max_eq_left hc] at hmax; omega
    exact transl_plus Mp hy (h - s) (by omega) (fun j => by
      show y j + (h - s) ≤ max (k j - h) (y j - s + h)
      exact le_max_of_le_right (by omega)) i heq (hsupp i hi)
  · constructor
    · intro hi
      have hmax : y' i = max (k i - h) (y i - s + h) := rfl
      rcases le_total (k i - h) (y i - s + h) with hc | hc
      · rw [max_eq_right hc] at hmax; omega
      · rw [max_eq_left hc] at hmax; omega
    · intro hi
      exact lt_max_of_lt_right (by omega)
  · exact le_max_of_le_right (by omega)

/-! ## Mass arithmetic of Step 5 (eqs. 3.19, 3.20) -/

/-- (3.19): reweighted mass of a remaining witness is `< 1`. -/
theorem reweight_lt_one {ι : Type*} [DecidableEq ι] (S Q : Finset ι) (a : ι → ℚ) (ha : ∀ i, 0 < a i)
    (hS : ∑ i ∈ S, a i ≤ 1) (hQ : 3 / 4 < ∑ i ∈ S ∩ Q, a i) :
    ∑ i ∈ S, (if i ∈ Q then (4 / 5 : ℚ) * a i else 8 / 5 * a i) < 1 := by
  have hpt : ∀ i, (if i ∈ Q then (4 / 5 : ℚ) * a i else 8 / 5 * a i)
      = 8 / 5 * a i - 4 / 5 * (if i ∈ Q then a i else 0) := by
    intro i; split_ifs <;> ring
  have hsplit : ∑ i ∈ S, (if i ∈ Q then (4 / 5 : ℚ) * a i else 8 / 5 * a i)
      = 8 / 5 * ∑ i ∈ S, a i - 4 / 5 * ∑ i ∈ S ∩ Q, a i := by
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_ite_mem]
  rw [hsplit]
  linarith

end SMPG
