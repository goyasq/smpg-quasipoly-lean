import Mathlib

/-!
# Section 2.1: coefficient-norm bounds (2.9), (2.10)

`cn p = ∑ |coeff|` (the coefficient norm `‖·‖_coef` of the paper) for integer polynomials.
It is subadditive and submultiplicative; hence for a matrix of polynomials the determinant
has coefficient norm at most `∑_σ ∏_i ‖M (σ i) i‖`, which gives (2.9) and (2.10).
-/

open Polynomial Finset

namespace SMPG

/-- coefficient norm -/
def cn (p : ℤ[X]) : ℤ := ∑ k ∈ p.support, |p.coeff k|

theorem cn_nonneg (p : ℤ[X]) : 0 ≤ cn p := sum_nonneg (fun _ _ => abs_nonneg _)

theorem cn_eq_of_subset (p : ℤ[X]) (S : Finset ℕ) (hS : p.support ⊆ S) :
    cn p = ∑ k ∈ S, |p.coeff k| := by
  unfold cn
  apply sum_subset hS
  intro k _ hk
  rw [mem_support_iff, not_not] at hk
  simp [hk]

theorem cn_add (p q : ℤ[X]) : cn (p + q) ≤ cn p + cn q := by
  rw [cn_eq_of_subset (p + q) (p.support ∪ q.support) support_add,
    cn_eq_of_subset p (p.support ∪ q.support) subset_union_left,
    cn_eq_of_subset q (p.support ∪ q.support) subset_union_right, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  rw [coeff_add]
  exact abs_add_le _ _

theorem cn_neg (p : ℤ[X]) : cn (-p) = cn p := by
  unfold cn; rw [support_neg]; simp [abs_neg]

theorem cn_zero : cn 0 = 0 := by simp [cn]

theorem cn_monomial (n : ℕ) (c : ℤ) : cn (monomial n c) = |c| := by
  by_cases hc : c = 0
  · simp [hc, cn]
  · unfold cn; rw [support_monomial n hc]; simp

theorem cn_C (c : ℤ) : cn (C c) = |c| := by rw [← monomial_zero_left]; exact cn_monomial 0 c

theorem cn_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    cn (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cn_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact le_trans (cn_add _ _) (by linarith)

theorem cn_mul (p q : ℤ[X]) : cn (p * q) ≤ cn p * cn q := by
  rw [mul_eq_sum_sum]
  refine le_trans (cn_sum _ _) ?_
  unfold cn
  rw [sum_mul_sum]
  apply sum_le_sum
  intro i _
  refine le_trans (cn_sum _ _) ?_
  apply sum_le_sum
  intro j _
  rw [cn_monomial, abs_mul]

theorem cn_one : cn 1 = 1 := by rw [← C_1, cn_C]; simp

theorem cn_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    cn (∏ i ∈ s, f i) ≤ ∏ i ∈ s, cn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cn_one]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact le_trans (cn_mul _ _) (mul_le_mul_of_nonneg_left ih (cn_nonneg _))

theorem cn_units_smul (u : ℤˣ) (p : ℤ[X]) : cn (u • p) = cn p := by
  rcases Int.units_eq_one_or u with h | h
  · simp [h]
  · simp [h, cn_neg]

/-- determinant bound: `cn (det M) ≤ ∑_σ ∏_i cn (M (σ i) i)` -/
theorem cn_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ[X]) :
    cn M.det ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, cn (M (σ i) i) := by
  rw [Matrix.det_apply]
  refine le_trans (cn_sum _ _) (sum_le_sum (fun σ _ => ?_))
  rw [cn_units_smul]
  exact cn_prod _ _

/-- column-wise bound: if every entry of column `i` has norm `≤ B i`, then
`cn (det M) ≤ n! ∏ B i`. -/
theorem cn_det_le_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ[X]) (B : Fin n → ℤ)
    (hB : ∀ r c, cn (M r c) ≤ B c) :
    cn M.det ≤ (n.factorial : ℤ) * ∏ i, B i := by
  refine le_trans (cn_det_le M) ?_
  have hB0 : ∀ c, 0 ≤ B c := fun c => le_trans (cn_nonneg _) (hB ⟨0, Fin.pos c⟩ c) |>.trans (le_refl _)
  calc ∑ σ : Equiv.Perm (Fin n), ∏ i, cn (M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ i, B i :=
        sum_le_sum (fun σ _ => prod_le_prod₀ (fun i _ => cn_nonneg _) (fun i _ => hB _ _))
    _ = (n.factorial : ℤ) * ∏ i, B i := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-! ## (2.9) for the matrix `Q (I - (1-u) P)` of a positional pair -/

/-- The polynomial matrix `Q·I - QP + QP·X` (integer data `Pz = QP ≥ 0`). -/
noncomputable def Mpoly {n : ℕ} (Q : ℤ) (Pz : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ[X] :=
  fun r c => C (if r = c then Q else 0) - C (Pz r c) + C (Pz r c) * X

theorem cn_X_mul (p : ℤ[X]) : cn (p * X) = cn p := by
  have hs : (p * X).support = p.support.map ⟨(· + 1), add_left_injective 1⟩ := by
    ext k; simp only [mem_support_iff, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro h
      rcases k with _ | k
      · simp at h
      · exact ⟨k, by simpa [coeff_mul_X] using h, rfl⟩
    · rintro ⟨j, hj, rfl⟩; simpa [coeff_mul_X] using hj
  unfold cn
  rw [hs, sum_map]
  simp [coeff_mul_X]

theorem cn_Mpoly_entry {n : ℕ} (Q : ℤ) (Pz : Matrix (Fin n) (Fin n) ℤ) (hQ : 0 ≤ Q)
    (hP0 : ∀ r c, 0 ≤ Pz r c) (hPQ : ∀ r c, Pz r c ≤ Q) (r c : Fin n) :
    cn (Mpoly Q Pz r c) ≤ 3 * Q := by
  unfold Mpoly
  have h1 := cn_add (C (if r = c then Q else 0) - C (Pz r c)) (C (Pz r c) * X)
  have h2 := cn_add (C (if r = c then Q else 0)) (-C (Pz r c))
  rw [cn_X_mul, cn_C] at h1
  rw [cn_neg, cn_C, cn_C] at h2
  rw [sub_eq_add_neg] at h1 ⊢
  have h3 : |(if r = c then Q else 0)| ≤ Q := by split_ifs <;> simp [abs_of_nonneg hQ, hQ]
  have h4 := hP0 r c; have h5 := hPQ r c
  rw [abs_of_nonneg h4] at h1 h2
  linarith

/-- **(2.9)**: `‖D‖_coef ≤ n! (3Q)^n ≤ A0` and `‖N_i‖_coef ≤ n! (3Q)^(n-1) Q W ≤ A0`. -/
theorem eq29 {n : ℕ} (Q W : ℤ) (Pz : Matrix (Fin n) (Fin n) ℤ) (rz : Fin n → ℤ)
    (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hP0 : ∀ r c, 0 ≤ Pz r c) (hPQ : ∀ r c, Pz r c ≤ Q)
    (hr : ∀ r, |rz r| ≤ Q * W) :
    cn (Mpoly Q Pz).det ≤ (n.factorial : ℤ) * (Q * (3 + W)) ^ n ∧
    ∀ i, cn ((Mpoly Q Pz).updateCol i (fun r => C (rz r) * X)).det ≤
      (n.factorial : ℤ) * (Q * (3 + W)) ^ n := by
  have hQW : 3 * Q ≤ Q * (3 + W) := by nlinarith
  have hQW' : Q * W ≤ Q * (3 + W) := by nlinarith
  constructor
  · refine le_trans (cn_det_le_col _ (fun _ => 3 * Q)
      (fun r c => cn_Mpoly_entry Q Pz hQ hP0 hPQ r c)) ?_
    rw [prod_const, card_univ, Fintype.card_fin]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) hQW n
  · intro i
    refine le_trans (cn_det_le_col _ (fun c => if c = i then Q * W else 3 * Q) (fun r c => ?_)) ?_
    · simp only [Matrix.updateCol_apply]
      split_ifs with h
      · rw [cn_X_mul, cn_C]; exact hr r
      · exact cn_Mpoly_entry Q Pz hQ hP0 hPQ r c
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc ∏ c, (if c = i then Q * W else 3 * Q) ≤ ∏ _c : Fin n, Q * (3 + W) :=
            prod_le_prod₀ (fun c _ => by split_ifs <;> nlinarith) (fun c _ => by split_ifs <;> linarith)
        _ = (Q * (3 + W)) ^ n := by rw [prod_const, card_univ, Fintype.card_fin]

end SMPG
