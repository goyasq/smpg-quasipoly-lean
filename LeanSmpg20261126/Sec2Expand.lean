import LeanSmpg20261126.Sec2Blackwell

/-!
# Second-order expansion (2.4): `N(u)/D(u) = G + u ψ + O(u²)`
-/

open Polynomial Finset

namespace SMPG

/-- two-term tail bound -/
theorem ev_tail2 (p : ℤ[X]) (m : ℕ) (hlow : ∀ k < m, p.coeff k = 0) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    |ev p u - (p.coeff m : ℝ) * u ^ m - (p.coeff (m + 1) : ℝ) * u ^ (m + 1)| ≤ u ^ (m + 2) * cn p := by
  rw [ev_eq_sum, cn_eq_range]
  -- write the sum over range (natDegree + 3) to be safe
  have hsub : ∀ N ≥ p.natDegree + 1, ev p u = ∑ k ∈ range N, (p.coeff k : ℝ) * u ^ k := by
    intro N hN
    rw [ev_eq_sum]
    apply sum_subset (Finset.range_mono hN)
    intro k hk hk'
    simp only [mem_range, not_lt] at hk'
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hcn : ∀ N ≥ p.natDegree + 1, (∑ k ∈ range (p.natDegree + 1), |p.coeff k| : ℤ)
      = ∑ k ∈ range N, |p.coeff k| := by
    intro N hN
    apply sum_subset (Finset.range_mono hN)
    intro k hk hk'
    simp only [mem_range, not_lt] at hk'
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  set N := max (p.natDegree + 1) (m + 2) with hNdef
  rw [← ev_eq_sum, hsub N (le_max_left _ _), hcn N (le_max_left _ _)]
  have hm1 : m ∈ range N := mem_range.mpr (by omega)
  have hm2 : m + 1 ∈ (range N).erase m := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  rw [← add_sum_erase _ _ hm1, ← add_sum_erase _ _ hm2]
  rw [show ∀ a b s : ℝ, a + (b + s) - a - b = s from fun a b s => by ring]
  calc |∑ k ∈ ((range N).erase m).erase (m + 1), (p.coeff k : ℝ) * u ^ k|
      ≤ ∑ k ∈ ((range N).erase m).erase (m + 1), |(p.coeff k : ℝ) * u ^ k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ ((range N).erase m).erase (m + 1), u ^ (m + 2) * |(p.coeff k : ℝ)| := by
        apply sum_le_sum
        intro k hk
        have hk1 : k ≠ m + 1 := (mem_erase.mp hk).1
        have hk2 : k ≠ m := (mem_erase.mp (mem_erase.mp hk).2).1
        rcases lt_or_ge k m with h | h
        · simp [hlow k h]
        · have : m + 2 ≤ k := by omega
          rw [abs_mul, abs_pow, abs_of_nonneg hu0, mul_comm]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact pow_le_pow_of_le_one hu0 hu1 this
    _ ≤ ∑ k ∈ range N, u ^ (m + 2) * |(p.coeff k : ℝ)| :=
        sum_le_sum_of_subset_of_nonneg
          ((erase_subset _ _).trans (erase_subset _ _)) (fun _ _ _ => by positivity)
    _ = u ^ (m + 2) * ((∑ k ∈ range N, |p.coeff k| : ℤ) : ℝ) := by
        rw [← mul_sum]; push_cast; rfl

/-- **(2.4)**: with `G = N_ℓ/D_ℓ` and `ψ = (N_{ℓ+1} - G D_{ℓ+1})/D_ℓ`,
`|N(u)/D(u) - G - u ψ| ≤ C u²` on `(0, 1/(2 A0)]`. -/
theorem expand2 (D N : ℤ[X]) (A0 : ℤ) (hA0 : 1 ≤ A0) (hD : cn D ≤ A0) (hN : cn N ≤ A0)
    (ℓ : ℕ) (hDl : D.coeff ℓ ≠ 0) (hDlow : ∀ k < ℓ, D.coeff k = 0)
    (hNlow : ∀ k < ℓ, N.coeff k = 0) :
    let G : ℝ := (N.coeff ℓ : ℝ) / (D.coeff ℓ : ℝ)
    let ψ : ℝ := ((N.coeff (ℓ + 1) : ℝ) - G * (D.coeff (ℓ + 1) : ℝ)) / (D.coeff ℓ : ℝ)
    ∃ C : ℝ, ∀ u : ℝ, 0 < u → u ≤ 1 / (2 * A0) → |ev N u / ev D u - G - u * ψ| ≤ C * u ^ 2 := by
  intro G ψ
  have hA0R : (1 : ℝ) ≤ A0 := by exact_mod_cast hA0
  have hDlR : (D.coeff ℓ : ℝ) ≠ 0 := by exact_mod_cast hDl
  have hcnD : (cn D : ℝ) ≤ A0 := by exact_mod_cast hD
  have hcnN : (cn N : ℝ) ≤ A0 := by exact_mod_cast hN
  have hcnD0 : (0 : ℝ) ≤ cn D := by exact_mod_cast cn_nonneg D
  have hDl1 : (1 : ℝ) ≤ |(D.coeff ℓ : ℝ)| := by exact_mod_cast Int.one_le_abs hDl
  refine ⟨2 * (A0 + |G| * A0 + |ψ| * A0), fun u hu0 hu => ?_⟩
  have hu1 : u ≤ 1 := le_trans hu (by rw [div_le_one (by positivity)]; linarith)
  have hpl : 0 < u ^ ℓ := pow_pos hu0 ℓ
  -- lower bound |D(u)| ≥ u^ℓ/2
  have hDu : u ^ ℓ / 2 ≤ |ev D u| := by
    have t := ev_tail D ℓ hDlow u hu0.le hu1
    have huA : u * A0 ≤ 1 / 2 := by
      calc u * A0 ≤ 1 / (2 * A0) * A0 := mul_le_mul_of_nonneg_right hu (by linarith)
        _ = 1 / 2 := by field_simp
    have h1 : u ^ (ℓ + 1) * cn D ≤ u ^ ℓ / 2 := by
      calc u ^ (ℓ + 1) * cn D ≤ u ^ (ℓ + 1) * A0 := mul_le_mul_of_nonneg_left hcnD (by positivity)
        _ = (u * A0) * u ^ ℓ := by ring
        _ ≤ 1 / 2 * u ^ ℓ := mul_le_mul_of_nonneg_right huA hpl.le
        _ = u ^ ℓ / 2 := by ring
    have h2 : u ^ ℓ ≤ |(D.coeff ℓ : ℝ) * u ^ ℓ| := by rw [abs_mul, abs_of_pos hpl]; nlinarith
    have := abs_sub_abs_le_abs_sub ((D.coeff ℓ : ℝ) * u ^ ℓ) (ev D u)
    rw [abs_sub_comm] at this
    linarith
  have hDpos : 0 < |ev D u| := by linarith
  -- coefficient identities
  have e1 : G * (D.coeff ℓ : ℝ) = N.coeff ℓ := by show (N.coeff ℓ : ℝ) / _ * _ = _; field_simp
  have e2 : ψ * (D.coeff ℓ : ℝ) = (N.coeff (ℓ + 1) : ℝ) - G * (D.coeff (ℓ + 1) : ℝ) := by
    show ((N.coeff (ℓ + 1) : ℝ) - G * (D.coeff (ℓ + 1) : ℝ)) / _ * _ = _; field_simp
  -- E(u) = N(u) - (G + u ψ) D(u) as a combination of tails
  set tN2 := ev N u - (N.coeff ℓ : ℝ) * u ^ ℓ - (N.coeff (ℓ + 1) : ℝ) * u ^ (ℓ + 1)
  set tD2 := ev D u - (D.coeff ℓ : ℝ) * u ^ ℓ - (D.coeff (ℓ + 1) : ℝ) * u ^ (ℓ + 1)
  set tD1 := ev D u - (D.coeff ℓ : ℝ) * u ^ ℓ
  have hE : ev N u - (G + u * ψ) * ev D u = tN2 - G * tD2 - u * ψ * tD1 := by
    simp only [tN2, tD2, tD1]
    linear_combination (-(u ^ ℓ)) * e1 + (-(u ^ (ℓ + 1))) * e2
  have b1 := ev_tail2 N ℓ hNlow u hu0.le hu1
  have b2 := ev_tail2 D ℓ hDlow u hu0.le hu1
  have b3 := ev_tail D ℓ hDlow u hu0.le hu1
  have hEb : |ev N u - (G + u * ψ) * ev D u| ≤ u ^ (ℓ + 2) * (A0 + |G| * A0 + |ψ| * A0) := by
    rw [hE]
    calc |tN2 - G * tD2 - u * ψ * tD1| ≤ |tN2 - G * tD2| + |u * ψ * tD1| := abs_sub _ _
      _ ≤ |tN2| + |G * tD2| + |u * ψ * tD1| := by gcongr; exact abs_sub _ _
      _ = |tN2| + |G| * |tD2| + u * |ψ| * |tD1| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hu0]
      _ ≤ u ^ (ℓ + 2) * A0 + |G| * (u ^ (ℓ + 2) * A0) + u * |ψ| * (u ^ (ℓ + 1) * A0) := by
          gcongr
          · exact le_trans b1 (mul_le_mul_of_nonneg_left hcnN (by positivity))
          · exact le_trans b2 (mul_le_mul_of_nonneg_left hcnD (by positivity))
          · exact le_trans b3 (mul_le_mul_of_nonneg_left hcnD (by positivity))
      _ = u ^ (ℓ + 2) * (A0 + |G| * A0 + |ψ| * A0) := by ring
  have hDne : ev D u ≠ 0 := abs_pos.mp hDpos
  have : ev N u / ev D u - G - u * ψ = (ev N u - (G + u * ψ) * ev D u) / ev D u := by
    field_simp; ring
  rw [this, abs_div, div_le_iff₀ hDpos]
  calc |ev N u - (G + u * ψ) * ev D u| ≤ u ^ (ℓ + 2) * (A0 + |G| * A0 + |ψ| * A0) := hEb
    _ = 2 * (A0 + |G| * A0 + |ψ| * A0) * u ^ 2 * (u ^ ℓ / 2) := by ring
    _ ≤ 2 * (A0 + |G| * A0 + |ψ| * A0) * u ^ 2 * |ev D u| := by
        apply mul_le_mul_of_nonneg_left hDu (by positivity)

/-- if `x ≤ K u` for all small `u > 0` then `x ≤ 0` -/
theorem le_zero_of_le_mul (x K δ : ℝ) (hδ : 0 < δ) (h : ∀ u : ℝ, 0 < u → u ≤ δ → x ≤ K * u) :
    x ≤ 0 := by
  by_contra hx
  push_neg at hx
  set u := min δ (x / (2 * (|K| + 1))) with hu
  have hu0 : 0 < u := lt_min hδ (by positivity)
  have h1 := h u hu0 (min_le_left _ _)
  have h2 : u ≤ x / (2 * (|K| + 1)) := min_le_right _ _
  have h3 : K * u ≤ |K| * u := mul_le_mul_of_nonneg_right (le_abs_self K) hu0.le
  have h4 : |K| * u ≤ |K| * (x / (2 * (|K| + 1))) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have h5 : |K| * (x / (2 * (|K| + 1))) < x := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg K]
  linarith

theorem eq_zero_of_abs_le_mul (x K δ : ℝ) (hδ : 0 < δ) (h : ∀ u : ℝ, 0 < u → u ≤ δ → |x| ≤ K * u) :
    x = 0 := by
  have h1 := le_zero_of_le_mul x K δ hδ (fun u hu0 hu => le_trans (le_abs_self x) (h u hu0 hu))
  have h2 := le_zero_of_le_mul (-x) K δ hδ (fun u hu0 hu => le_trans (neg_le_abs x) (h u hu0 hu))
  linarith

/-- coefficient extraction (equality): `|a + b u| ≤ C u²` for small `u` ⇒ `a = 0 ∧ b = 0` -/
theorem coeffs_zero (a b C δ : ℝ) (hδ : 0 < δ)
    (h : ∀ u : ℝ, 0 < u → u ≤ δ → |a + b * u| ≤ C * u ^ 2) : a = 0 ∧ b = 0 := by
  have hδ1 : 0 < min δ 1 := lt_min hδ one_pos
  have ha : a = 0 := by
    apply eq_zero_of_abs_le_mul a (|C| + |b|) (min δ 1) hδ1
    intro u hu0 hu
    have hu1 : u ≤ 1 := le_trans hu (min_le_right _ _)
    have := h u hu0 (le_trans hu (min_le_left _ _))
    have e1 : |a| ≤ |a + b * u| + |b| * u := by
      have := abs_sub (a + b * u) (b * u)
      rw [add_sub_cancel_right, abs_mul, abs_of_pos hu0] at this; linarith
    have e2 : C * u ^ 2 ≤ |C| * u := by
      have : u ^ 2 ≤ u := by nlinarith
      nlinarith [le_abs_self C, abs_nonneg C]
    linarith
  refine ⟨ha, ?_⟩
  apply eq_zero_of_abs_le_mul b |C| δ hδ
  intro u hu0 hu
  have := h u hu0 hu
  rw [ha, zero_add, abs_mul, abs_of_pos hu0] at this
  have e : |b| * u ≤ |C| * u * u := by nlinarith [le_abs_self C]
  exact le_of_mul_le_mul_right (by linarith) hu0

/-- coefficient extraction (inequality): `a + b u ≤ C u²` for small `u` ⇒ `a ≤ 0` and
`a = 0 → b ≤ 0` -/
theorem coeffs_le (a b C δ : ℝ) (hδ : 0 < δ)
    (h : ∀ u : ℝ, 0 < u → u ≤ δ → a + b * u ≤ C * u ^ 2) : a ≤ 0 ∧ (a = 0 → b ≤ 0) := by
  have hδ1 : 0 < min δ 1 := lt_min hδ one_pos
  refine ⟨?_, fun ha => ?_⟩
  · apply le_zero_of_le_mul a (|C| + |b|) (min δ 1) hδ1
    intro u hu0 hu
    have hu1 : u ≤ 1 := le_trans hu (min_le_right _ _)
    have := h u hu0 (le_trans hu (min_le_left _ _))
    have e2 : C * u ^ 2 ≤ |C| * u := by
      have : u ^ 2 ≤ u := by nlinarith
      nlinarith [le_abs_self C, abs_nonneg C]
    have e3 : -(b * u) ≤ |b| * u := by
      have := neg_abs_le b; nlinarith
    linarith
  · apply le_zero_of_le_mul b C δ hδ
    intro u hu0 hu
    have := h u hu0 hu
    rw [ha, zero_add] at this
    have e : b * u ≤ C * u * u := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) hu0

end SMPG
