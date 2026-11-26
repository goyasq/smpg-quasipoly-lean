import Mathlib

/-!
# Arithmetic steps of Sections 2, 3.5 and 4
-/

open Finset

namespace SMPG

/-! ## Section 2.1: sign of an integer polynomial with small coefficient norm -/

/-- If an integer polynomial `∑ c_k u^k` has lowest nonzero coefficient `c ℓ` and
coefficient norm `≤ H`, then on `0 < u ≤ 1/(2H)` its sign is the sign of `c ℓ`. -/
theorem poly_sign (c : ℕ → ℤ) (N ℓ : ℕ) (hℓN : ℓ ≤ N) (H : ℝ)
    (hlow : ∀ k < ℓ, c k = 0) (hcl : c ℓ ≠ 0)
    (hnorm : ∑ k ∈ range (N + 1), (|c k| : ℝ) ≤ H)
    (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1 / (2 * H)) :
    0 < (c ℓ : ℝ) * ∑ k ∈ range (N + 1), (c k : ℝ) * u ^ k := by
  have hcl1 : (1 : ℝ) ≤ |(c ℓ : ℝ)| := by
    have : (1 : ℤ) ≤ |c ℓ| := Int.one_le_abs hcl
    exact_mod_cast this
  have hH1 : (1 : ℝ) ≤ H := by
    have : (|c ℓ| : ℝ) ≤ ∑ k ∈ range (N + 1), (|c k| : ℝ) :=
      single_le_sum (f := fun k => (|c k| : ℝ)) (fun k _ => by positivity)
        (mem_range.mpr (by omega))
    linarith
  have hHpos : 0 < H := by linarith
  have hu1 : u ≤ 1 / 2 := by
    calc u ≤ 1 / (2 * H) := hu
      _ ≤ 1 / 2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have huH : u * H ≤ 1 / 2 := by
    calc u * H ≤ 1 / (2 * H) * H := by exact mul_le_mul_of_nonneg_right hu hHpos.le
      _ = 1 / 2 := by field_simp
  -- split off the term ℓ
  set f : ℕ → ℝ := fun k => (c k : ℝ) * u ^ k with hf
  have hsplit : ∑ k ∈ range (N + 1), f k = f ℓ + ∑ k ∈ (range (N + 1)).erase ℓ, f k :=
    (add_sum_erase _ _ (mem_range.mpr (by omega))).symm
  -- every remaining nonzero term has k ≥ ℓ + 1, so |f k| ≤ |c k| u^(ℓ+1)
  have hterm : ∀ k ∈ (range (N + 1)).erase ℓ, |f k| ≤ (|c k| : ℝ) * u ^ (ℓ + 1) := by
    intro k hk
    have hkℓ : k ≠ ℓ := (mem_erase.mp hk).1
    rcases lt_or_gt_of_ne hkℓ with h | h
    · simp [hf, hlow k h]
    · simp only [hf, abs_mul, abs_pow, abs_of_pos hu0]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_of_le_one hu0.le (by linarith) h
  have htail : |∑ k ∈ (range (N + 1)).erase ℓ, f k| ≤ H * u ^ (ℓ + 1) := by
    calc |∑ k ∈ (range (N + 1)).erase ℓ, f k|
        ≤ ∑ k ∈ (range (N + 1)).erase ℓ, |f k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ (range (N + 1)).erase ℓ, (|c k| : ℝ) * u ^ (ℓ + 1) := sum_le_sum hterm
      _ = (∑ k ∈ (range (N + 1)).erase ℓ, (|c k| : ℝ)) * u ^ (ℓ + 1) := by rw [sum_mul]
      _ ≤ (∑ k ∈ range (N + 1), (|c k| : ℝ)) * u ^ (ℓ + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun k _ _ => by positivity)
      _ ≤ H * u ^ (ℓ + 1) := by apply mul_le_mul_of_nonneg_right hnorm (by positivity)
  have hpow : 0 < u ^ ℓ := pow_pos hu0 ℓ
  have htail' : |∑ k ∈ (range (N + 1)).erase ℓ, f k| ≤ u ^ ℓ / 2 := by
    calc _ ≤ H * u ^ (ℓ + 1) := htail
      _ = (u * H) * u ^ ℓ := by ring
      _ ≤ 1 / 2 * u ^ ℓ := by apply mul_le_mul_of_nonneg_right huH hpow.le
      _ = u ^ ℓ / 2 := by ring
  rw [hsplit]
  have hfl : (c ℓ : ℝ) * f ℓ = (c ℓ : ℝ) ^ 2 * u ^ ℓ := by simp [hf]; ring
  have hsq : |(c ℓ : ℝ)| ≤ (c ℓ : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith
  have hb := abs_le.mp htail'
  rw [mul_add, hfl]
  have key : -( |(c ℓ : ℝ)| * (u ^ ℓ / 2)) ≤ (c ℓ : ℝ) * ∑ k ∈ (range (N + 1)).erase ℓ, f k := by
    have := abs_mul (c ℓ : ℝ) (∑ k ∈ (range (N + 1)).erase ℓ, f k)
    have h2 : |(c ℓ : ℝ) * ∑ k ∈ (range (N + 1)).erase ℓ, f k| ≤ |(c ℓ : ℝ)| * (u ^ ℓ / 2) := by
      rw [this]; exact mul_le_mul_of_nonneg_left htail' (abs_nonneg _)
    exact (abs_le.mp h2).1
  nlinarith

/-! ## Section 3.5: the rank function `B` -/

theorem B_exists (μ : ℚ) (hμ : 0 < μ) : ∃ j : ℕ, 1 < (32 / 25 : ℚ) ^ j * μ := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / μ) (show (1 : ℚ) < 32 / 25 by norm_num)
  exact ⟨j, (div_lt_iff₀ hμ).mp hj⟩

/-- `B μ = min { j : ρ^j μ > 1 }`, with `ρ = 32/25` (eq. 3.10). -/
noncomputable def Bf (μ : ℚ) (hμ : 0 < μ) : ℕ := Nat.find (B_exists μ hμ)

/-- Lemma 3.5 (rank step): if `μ' ≥ ρ μ` and `μ ≤ 1`, then `B μ' < B μ`. -/
theorem B_decreases (μ μ' : ℚ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hμ' : 0 < μ')
    (hge : 32 / 25 * μ ≤ μ') : Bf μ' hμ' < Bf μ hμ := by
  have hspec := Nat.find_spec (B_exists μ hμ)
  have hjpos : 0 < Nat.find (B_exists μ hμ) := by
    rcases Nat.eq_zero_or_pos (Nat.find (B_exists μ hμ)) with h | h
    · rw [h] at hspec; simp at hspec; linarith
    · exact h
  have hlt : 1 < (32 / 25 : ℚ) ^ (Nat.find (B_exists μ hμ) - 1) * μ' := by
    have e : (32 / 25 : ℚ) ^ (Nat.find (B_exists μ hμ))
        = (32 / 25) ^ (Nat.find (B_exists μ hμ) - 1) * (32 / 25) := by
      rw [← pow_succ]; congr 1; omega
    rw [e] at hspec
    have hp : (0 : ℚ) < (32 / 25) ^ (Nat.find (B_exists μ hμ) - 1) := by positivity
    nlinarith
  have := Nat.find_min' (B_exists μ' hμ') hlt
  unfold Bf
  omega

/-! ## Section 4.1 / 4.2 / final rule -/

/-- Final decision (4.10)–(4.11): with `|A/S - val| ≤ 1/(8H)` and the value gap
(`val = 0` or `|val| ≥ 1/H`), the rule `A/S ≥ -1/(2H)` decides `val ≥ 0` exactly. -/
theorem final_rule (approx val H : ℝ) (hH : 0 < H)
    (hgap : val = 0 ∨ 1 / H ≤ |val|) (happ : |approx - val| ≤ 1 / (8 * H)) :
    (-1 / (2 * H) ≤ approx ↔ 0 ≤ val) := by
  have h8 : 1 / (8 * H) = (1 / H) / 8 := by field_simp
  have h2 : -1 / (2 * H) = -((1 / H) / 2) := by field_simp
  rw [h8] at happ; rw [h2]
  have hinv : 0 < 1 / H := by positivity
  set e := 1 / H
  have ha := abs_le.mp happ
  constructor
  · intro h
    by_contra hv; push_neg at hv
    rcases hgap with h0 | h1
    · linarith
    · rw [abs_of_neg hv] at h1; linarith
  · intro hv; linarith [ha.1]

/-- Lemma 4.2, one shrinking step for one coordinate. `δ ≤ D/128`, `Z - Y < D/128`,
`P = D/32`. With the contrapositive labelling guarantee (4.6), the new box still
contains `Y` and `Z`. (Integers, `D = 128 d'` to make the fractions exact.) -/
theorem shrink_step (A Y Z dd δ : ℤ) (hd : 0 < dd) (hδ : 0 < δ) (hδD : δ ≤ dd)
    (hYZ : Y ≤ Z) (hgap : Z - Y < dd)
    (hin : A ≤ Y ∧ Z ≤ A + 128 * dd)
    (lab : Bool)
    (hplus : lab = true → A + 4 * dd < Z)      -- label + ⇒ Z_i > A_i + P
    (hminus : lab = false → Y < A + 128 * dd - 4 * dd) :  -- label − ⇒ Y_i < u_i - P
    let A' := if lab then A + δ else A
    A' ≤ Y ∧ Z ≤ A' + (128 * dd - δ) := by
  intro A'
  cases lab
  · simp only [A', Bool.false_eq_true, ite_false]
    have := hminus rfl
    constructor <;> omega
  · simp only [A', ite_true]
    have := hplus rfl
    constructor <;> omega

end SMPG
