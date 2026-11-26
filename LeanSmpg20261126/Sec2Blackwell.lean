import LeanSmpg20261126.Sec2Coef

/-!
# Section 2.2: the rational gain `G` and its approximation error (2.11)–(2.12), value gap

Pure polynomial statement. Let `D, N` be integer polynomials with coefficient norms
`≤ A0`, `D ≠ 0`, lowest nonzero coefficient of `D` at degree `ℓ`, and suppose the rational
function `N/D` is bounded by `W` on `(0, 1/(2 A0)]`. Then the coefficients of `N` below `ℓ`
vanish, `G := N_ℓ / D_ℓ` satisfies `|G| ≤ W`, `G ≠ 0 → |G| ≥ 1/A0`, and
`|N(u)/D(u) - G| ≤ 2 (1 + W) A0 u` for `0 < u ≤ 1/(2 A0 (1+W))`... (we prove it on
`0 < u ≤ 1/(2 A0)`, which contains the paper's range `u ≤ 1/(2H)`).
-/

open Polynomial Finset

namespace SMPG

/-- real evaluation of an integer polynomial -/
noncomputable def ev (p : ℤ[X]) (u : ℝ) : ℝ := (p.map (Int.castRingHom ℝ)).eval u

theorem ev_eq_sum (p : ℤ[X]) (u : ℝ) :
    ev p u = ∑ k ∈ range (p.natDegree + 1), (p.coeff k : ℝ) * u ^ k := by
  unfold ev
  rw [eval_eq_sum_range' (n := p.natDegree + 1)]
  · simp [coeff_map]
  · exact lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _)

theorem cn_eq_range (p : ℤ[X]) : cn p = ∑ k ∈ range (p.natDegree + 1), |p.coeff k| := by
  apply cn_eq_of_subset
  intro k hk
  rw [mem_range]
  exact Nat.lt_succ_of_le (le_natDegree_of_mem_supp k hk)

/-- tail bound: if the coefficients below `m` vanish and `0 ≤ u ≤ 1`, then
`|p(u) - p_m u^m| ≤ u^(m+1) ‖p‖`. -/
theorem ev_tail (p : ℤ[X]) (m : ℕ) (hlow : ∀ k < m, p.coeff k = 0) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : |ev p u - (p.coeff m : ℝ) * u ^ m| ≤ u ^ (m + 1) * cn p := by
  rw [ev_eq_sum, cn_eq_range]
  by_cases hm : m ≤ p.natDegree
  · rw [← add_sum_erase _ _ (mem_range.mpr (Nat.lt_succ_of_le hm))]
    simp only [add_sub_cancel_left]
    calc |∑ k ∈ (range (p.natDegree + 1)).erase m, (p.coeff k : ℝ) * u ^ k|
        ≤ ∑ k ∈ (range (p.natDegree + 1)).erase m, |(p.coeff k : ℝ) * u ^ k| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ (range (p.natDegree + 1)).erase m, u ^ (m + 1) * |(p.coeff k : ℝ)| := by
          apply sum_le_sum
          intro k hk
          have hkm : k ≠ m := (mem_erase.mp hk).1
          rcases lt_or_gt_of_ne hkm with h | h
          · simp [hlow k h]
          · rw [abs_mul, abs_pow, abs_of_nonneg hu0, mul_comm]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact pow_le_pow_of_le_one hu0 hu1 h
      _ ≤ ∑ k ∈ range (p.natDegree + 1), u ^ (m + 1) * |(p.coeff k : ℝ)| :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
      _ = u ^ (m + 1) * ((∑ k ∈ range (p.natDegree + 1), |p.coeff k| : ℤ) : ℝ) := by
          rw [← mul_sum]; push_cast; rfl
  · push_neg at hm
    have hc : p.coeff m = 0 := coeff_eq_zero_of_natDegree_lt hm
    have hall : ∀ k ∈ range (p.natDegree + 1), (p.coeff k : ℝ) * u ^ k = 0 := by
      intro k hk
      have : k < m := lt_of_lt_of_le (mem_range.mp hk) hm
      simp [hlow k this]
    rw [sum_eq_zero hall, hc]
    simp only [Int.cast_zero, zero_mul, sub_zero, abs_zero]
    positivity

/-- **Blackwell-type expansion (2.11)–(2.12) and the value gap.** -/
theorem blackwell_poly (D N : ℤ[X]) (A0 W : ℤ) (hA0 : 1 ≤ A0) (hW : 0 ≤ W)
    (hD : cn D ≤ A0) (hN : cn N ≤ A0) (ℓ : ℕ) (hDl : D.coeff ℓ ≠ 0)
    (hDlow : ∀ k < ℓ, D.coeff k = 0)
    (hbdd : ∀ u : ℝ, 0 < u → u ≤ 1 / (2 * A0) → |ev N u| ≤ W * |ev D u|) :
    (∀ k < ℓ, N.coeff k = 0) ∧
    let G : ℝ := (N.coeff ℓ : ℝ) / (D.coeff ℓ : ℝ)
    |G| ≤ W ∧ (G ≠ 0 → 1 / (A0 : ℝ) ≤ |G|) ∧
    ∀ u : ℝ, 0 < u → u ≤ 1 / (2 * A0) →
      |ev N u / ev D u - G| ≤ 2 * (1 + W) * A0 * u := by
  have hA0R : (1 : ℝ) ≤ A0 := by exact_mod_cast hA0
  have hWR : (0 : ℝ) ≤ W := by exact_mod_cast hW
  have hDl1 : (1 : ℝ) ≤ |(D.coeff ℓ : ℝ)| := by exact_mod_cast Int.one_le_abs hDl
  have hcnD : (cn D : ℝ) ≤ A0 := by exact_mod_cast hD
  have hcnN : (cn N : ℝ) ≤ A0 := by exact_mod_cast hN
  have hcnD0 : (0 : ℝ) ≤ cn D := by exact_mod_cast cn_nonneg D
  have hcnN0 : (0 : ℝ) ≤ cn N := by exact_mod_cast cn_nonneg N
  -- lower bound on |D(u)| near 0
  have hDu : ∀ u : ℝ, 0 < u → u ≤ 1 / (2 * A0) → u ^ ℓ / 2 ≤ |ev D u| := by
    intro u hu0 hu
    have hu1 : u ≤ 1 := le_trans hu (by rw [div_le_one (by positivity)]; linarith)
    have t := ev_tail D ℓ hDlow u hu0.le hu1
    have huA : u * A0 ≤ 1 / 2 := by
      calc u * A0 ≤ 1 / (2 * A0) * A0 := mul_le_mul_of_nonneg_right hu (by linarith)
        _ = 1 / 2 := by field_simp
    have hp : 0 < u ^ ℓ := pow_pos hu0 ℓ
    have h1 : u ^ (ℓ + 1) * cn D ≤ u ^ ℓ / 2 := by
      calc u ^ (ℓ + 1) * cn D ≤ u ^ (ℓ + 1) * A0 := mul_le_mul_of_nonneg_left hcnD (by positivity)
        _ = (u * A0) * u ^ ℓ := by ring
        _ ≤ 1 / 2 * u ^ ℓ := mul_le_mul_of_nonneg_right huA hp.le
        _ = u ^ ℓ / 2 := by ring
    have h2 : u ^ ℓ ≤ |(D.coeff ℓ : ℝ) * u ^ ℓ| := by
      rw [abs_mul, abs_of_pos hp]; nlinarith
    have := abs_sub_abs_le_abs_sub ((D.coeff ℓ : ℝ) * u ^ ℓ) (ev D u)
    rw [abs_sub_comm] at this
    linarith
  have hcoefD : |(D.coeff ℓ : ℝ)| ≤ A0 := by
    have : |D.coeff ℓ| ≤ cn D := by
      rw [cn_eq_range]
      by_cases hl : ℓ ≤ D.natDegree
      · exact single_le_sum (f := fun k => |D.coeff k|) (fun _ _ => abs_nonneg _)
          (mem_range.mpr (Nat.lt_succ_of_le hl))
      · push_neg at hl; rw [coeff_eq_zero_of_natDegree_lt hl] at hDl; exact absurd rfl hDl
    exact_mod_cast le_trans this hD
  -- (a) the low coefficients of N vanish
  have hNlow : ∀ k < ℓ, N.coeff k = 0 := by
    by_contra hc
    push_neg at hc
    -- the smallest index m < ℓ with N_m ≠ 0
    classical
    let m := Nat.find hc
    have hm : m < ℓ ∧ N.coeff m ≠ 0 := Nat.find_spec hc
    have hmlow : ∀ k < m, N.coeff k = 0 := fun k hk => by
      by_contra h; exact Nat.find_min hc hk ⟨by omega, h⟩
    -- pick u small
    set u : ℝ := 1 / (4 * A0 * (W + 1)) with hu_def
    have hu0 : 0 < u := by positivity
    have hu : u ≤ 1 / (2 * A0) := by
      rw [hu_def]; apply one_div_le_one_div_of_le (by positivity); nlinarith
    have hu1 : u ≤ 1 := le_trans hu (by rw [div_le_one (by positivity)]; linarith)
    have tN := ev_tail N m hmlow u hu0.le hu1
    have tD := ev_tail D ℓ hDlow u hu0.le hu1
    have hNm1 : (1 : ℝ) ≤ |(N.coeff m : ℝ)| := by exact_mod_cast Int.one_le_abs hm.2
    have huA : u * A0 ≤ 1 / 4 := by
      rw [hu_def]; field_simp; nlinarith
    have hpm : 0 < u ^ m := pow_pos hu0 m
    -- |N(u)| ≥ u^m / 2
    have hNu : u ^ m / 2 ≤ |ev N u| := by
      have h1 : u ^ (m + 1) * cn N ≤ u ^ m / 4 := by
        calc u ^ (m + 1) * cn N ≤ u ^ (m + 1) * A0 := mul_le_mul_of_nonneg_left hcnN (by positivity)
          _ = (u * A0) * u ^ m := by ring
          _ ≤ 1 / 4 * u ^ m := mul_le_mul_of_nonneg_right huA hpm.le
          _ = u ^ m / 4 := by ring
      have h2 : u ^ m ≤ |(N.coeff m : ℝ) * u ^ m| := by rw [abs_mul, abs_of_pos hpm]; nlinarith
      have := abs_sub_abs_le_abs_sub ((N.coeff m : ℝ) * u ^ m) (ev N u)
      rw [abs_sub_comm] at this
      linarith
    -- |D(u)| ≤ 2 A0 u^ℓ ≤ 2 A0 u^(m+1)
    have hDup : |ev D u| ≤ 2 * A0 * u ^ (m + 1) := by
      have hcoef : |(D.coeff ℓ : ℝ)| ≤ A0 := by
        have : |D.coeff ℓ| ≤ cn D := by
          rw [cn_eq_range]
          by_cases hl : ℓ ≤ D.natDegree
          · exact single_le_sum (f := fun k => |D.coeff k|) (fun _ _ => abs_nonneg _)
              (mem_range.mpr (Nat.lt_succ_of_le hl))
          · push_neg at hl; rw [coeff_eq_zero_of_natDegree_lt hl] at hDl; exact absurd rfl hDl
        exact_mod_cast le_trans this hD
      have hpl : u ^ ℓ ≤ u ^ (m + 1) := pow_le_pow_of_le_one hu0.le hu1 (by omega)
      have hpl' : u ^ (ℓ + 1) ≤ u ^ (m + 1) := pow_le_pow_of_le_one hu0.le hu1 (by omega)
      have := abs_sub_abs_le_abs_sub (ev D u) ((D.coeff ℓ : ℝ) * u ^ ℓ)
      rw [abs_mul, abs_of_pos (pow_pos hu0 ℓ)] at this
      have e1 : |(D.coeff ℓ : ℝ)| * u ^ ℓ ≤ A0 * u ^ (m + 1) :=
        mul_le_mul hcoef hpl (by positivity) (by linarith)
      have e2 : u ^ (ℓ + 1) * cn D ≤ A0 * u ^ (m + 1) := by
        rw [mul_comm]; exact mul_le_mul hcnD hpl' (by positivity) (by linarith)
      linarith
    have hb := hbdd u hu0 hu
    -- W * 2 A0 u^(m+1) < u^m / 2 since 4 A0 (W+1) u = 1
    have key : (W : ℝ) * (2 * A0 * u ^ (m + 1)) < u ^ m / 2 := by
      have hWu : (W : ℝ) * (2 * A0 * u) < 1 / 2 := by
        rw [hu_def]; field_simp; nlinarith
      calc (W : ℝ) * (2 * A0 * u ^ (m + 1)) = (W * (2 * A0 * u)) * u ^ m := by ring
        _ < 1 / 2 * u ^ m := mul_lt_mul_of_pos_right hWu hpm
        _ = u ^ m / 2 := by ring
    have : (W : ℝ) * |ev D u| ≤ W * (2 * A0 * u ^ (m + 1)) := mul_le_mul_of_nonneg_left hDup hWR
    linarith
  refine ⟨hNlow, ?_⟩
  intro G
  have hDlR : (D.coeff ℓ : ℝ) ≠ 0 := by exact_mod_cast hDl
  have hDlpos : 0 < |(D.coeff ℓ : ℝ)| := abs_pos.mpr hDlR
  -- |N_ℓ| ≤ W |D_ℓ| (integers), hence |G| ≤ W
  have hNW : |N.coeff ℓ| ≤ W * |D.coeff ℓ| := by
    set u : ℝ := 1 / (4 * A0 * (W + 1)) with hu_def
    have hu0 : 0 < u := by positivity
    have hu : u ≤ 1 / (2 * A0) := by
      rw [hu_def]; apply one_div_le_one_div_of_le (by positivity); nlinarith
    have hu1 : u ≤ 1 := le_trans hu (by rw [div_le_one (by positivity)]; linarith)
    have tN := ev_tail N ℓ hNlow u hu0.le hu1
    have tD := ev_tail D ℓ hDlow u hu0.le hu1
    have hb := hbdd u hu0 hu
    have hpl : 0 < u ^ ℓ := pow_pos hu0 ℓ
    have huA : u * (A0 * (1 + W)) ≤ 1 / 4 := by rw [hu_def]; field_simp; nlinarith
    -- |N_ℓ| u^ℓ ≤ |N(u)| + u^(ℓ+1) A0 ≤ W (|D_ℓ| u^ℓ + u^(ℓ+1) A0) + u^(ℓ+1) A0
    have e1 : |(N.coeff ℓ : ℝ)| * u ^ ℓ ≤ |ev N u| + u ^ (ℓ + 1) * A0 := by
      have := abs_sub_abs_le_abs_sub ((N.coeff ℓ : ℝ) * u ^ ℓ) (ev N u)
      rw [abs_sub_comm, abs_mul, abs_of_pos hpl] at this
      have : u ^ (ℓ + 1) * cn N ≤ u ^ (ℓ + 1) * A0 := mul_le_mul_of_nonneg_left hcnN (by positivity)
      linarith
    have e2 : |ev D u| ≤ |(D.coeff ℓ : ℝ)| * u ^ ℓ + u ^ (ℓ + 1) * A0 := by
      have := abs_sub_abs_le_abs_sub (ev D u) ((D.coeff ℓ : ℝ) * u ^ ℓ)
      rw [abs_mul, abs_of_pos hpl] at this
      have : u ^ (ℓ + 1) * cn D ≤ u ^ (ℓ + 1) * A0 := mul_le_mul_of_nonneg_left hcnD (by positivity)
      linarith
    have e3 : |(N.coeff ℓ : ℝ)| * u ^ ℓ < (W * |(D.coeff ℓ : ℝ)| + 1) * u ^ ℓ := by
      have : (W : ℝ) * |ev D u| ≤ W * (|(D.coeff ℓ : ℝ)| * u ^ ℓ + u ^ (ℓ + 1) * A0) :=
        mul_le_mul_of_nonneg_left e2 hWR
      have h4 : (W : ℝ) * (u ^ (ℓ + 1) * A0) + u ^ (ℓ + 1) * A0 < u ^ ℓ := by
        have : (W : ℝ) * (u ^ (ℓ + 1) * A0) + u ^ (ℓ + 1) * A0 = (u * (A0 * (1 + W))) * u ^ ℓ := by ring
        rw [this]; nlinarith
      nlinarith
    have e4 : |(N.coeff ℓ : ℝ)| < W * |(D.coeff ℓ : ℝ)| + 1 := lt_of_mul_lt_mul_right e3 hpl.le
    have e5 : (((|N.coeff ℓ| : ℤ)) : ℝ) < ((W * |D.coeff ℓ| + 1 : ℤ) : ℝ) := by push_cast; exact e4
    have e6 : |N.coeff ℓ| < W * |D.coeff ℓ| + 1 := by exact_mod_cast e5
    omega
  have hGW : |G| ≤ W := by
    show |(N.coeff ℓ : ℝ) / (D.coeff ℓ : ℝ)| ≤ W
    rw [abs_div, div_le_iff₀ hDlpos]
    have : ((|N.coeff ℓ| : ℤ) : ℝ) ≤ ((W * |D.coeff ℓ| : ℤ) : ℝ) := by exact_mod_cast hNW
    push_cast at this
    exact this
  refine ⟨hGW, fun hG => ?_, fun u hu0 hu => ?_⟩
  · -- value gap
    have hNl : N.coeff ℓ ≠ 0 := by
      intro h; apply hG; show (N.coeff ℓ : ℝ) / (D.coeff ℓ : ℝ) = 0; rw [h]; simp
    have hN1 : (1 : ℝ) ≤ |(N.coeff ℓ : ℝ)| := by exact_mod_cast Int.one_le_abs hNl
    show 1 / (A0 : ℝ) ≤ |(N.coeff ℓ : ℝ) / (D.coeff ℓ : ℝ)|
    rw [abs_div, div_le_div_iff₀ (by linarith) hDlpos]
    nlinarith
  · -- error bound (2.12)
    have hu1 : u ≤ 1 := le_trans hu (by rw [div_le_one (by positivity)]; linarith)
    have tN := ev_tail N ℓ hNlow u hu0.le hu1
    have tD := ev_tail D ℓ hDlow u hu0.le hu1
    have hDu' := hDu u hu0 hu
    have hpl : 0 < u ^ ℓ := pow_pos hu0 ℓ
    have hDpos : 0 < |ev D u| := by linarith
    have hDne : ev D u ≠ 0 := abs_pos.mp hDpos
    -- N(u) - G D(u) = (N(u) - N_ℓ u^ℓ) - G (D(u) - D_ℓ u^ℓ)
    have hlin : ev N u - G * ev D u =
        (ev N u - (N.coeff ℓ : ℝ) * u ^ ℓ) - G * (ev D u - (D.coeff ℓ : ℝ) * u ^ ℓ) := by
      have : G * (D.coeff ℓ : ℝ) = N.coeff ℓ := by
        show (N.coeff ℓ : ℝ) / (D.coeff ℓ : ℝ) * (D.coeff ℓ : ℝ) = N.coeff ℓ
        field_simp
      linear_combination (-(u ^ ℓ)) * this
    have hnum : |ev N u - G * ev D u| ≤ u ^ (ℓ + 1) * ((1 + W) * A0) := by
      rw [hlin]
      calc |(ev N u - (N.coeff ℓ : ℝ) * u ^ ℓ) - G * (ev D u - (D.coeff ℓ : ℝ) * u ^ ℓ)|
          ≤ |ev N u - (N.coeff ℓ : ℝ) * u ^ ℓ| + |G| * |ev D u - (D.coeff ℓ : ℝ) * u ^ ℓ| := by
            rw [← abs_mul]; exact abs_sub _ _
        _ ≤ u ^ (ℓ + 1) * cn N + W * (u ^ (ℓ + 1) * cn D) := by
            gcongr
        _ ≤ u ^ (ℓ + 1) * A0 + W * (u ^ (ℓ + 1) * A0) := by
            gcongr
        _ = u ^ (ℓ + 1) * ((1 + W) * A0) := by ring
    have : ev N u / ev D u - G = (ev N u - G * ev D u) / ev D u := by field_simp
    rw [this, abs_div, div_le_iff₀ hDpos]
    calc |ev N u - G * ev D u| ≤ u ^ (ℓ + 1) * ((1 + W) * A0) := hnum
      _ = 2 * (1 + W) * A0 * u * (u ^ ℓ / 2) := by ring
      _ ≤ 2 * (1 + W) * A0 * u * |ev D u| := by
          apply mul_le_mul_of_nonneg_left hDu' (by positivity)

end SMPG
