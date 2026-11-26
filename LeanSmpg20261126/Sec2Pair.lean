import LeanSmpg20261126.Sec2Blackwell
import LeanSmpg20261126.Section24Arith
import LeanSmpg20261126.GameOp

/-!
# Section 2.1: a fixed positional pair as a rational function (Cramer), sign stability

Integer data of a positional pair: `Q > 0`, `Pz = Q P` (nonnegative, rows summing to `Q`),
`rz = Q r`.  For `0 < u < 1` the pair map `g_u(t) = (u rz + (1-u) Pz t)/Q` has a unique fixed
point `x(u)`, and `x_i(u) D(u) = N_i(u)` with `D = det(Q I - Pz + Pz X)` and `N_i` the Cramer
numerator; `D(u) ≠ 0`.
-/

open Polynomial Finset

namespace SMPG

variable {n : ℕ}

/-- sign corollary of `poly_sign` for a nonzero integer polynomial -/
theorem ev_sign (p : ℤ[X]) (hp : p ≠ 0) (H : ℝ) (hH : (cn p : ℝ) ≤ H) (u : ℝ) (hu0 : 0 < u)
    (hu : u ≤ 1 / (2 * H)) : 0 < (p.trailingCoeff : ℝ) * ev p u := by
  have h := poly_sign p.coeff p.natDegree p.natTrailingDegree (natTrailingDegree_le_natDegree p) H
    (fun k hk => coeff_eq_zero_of_lt_natTrailingDegree hk)
    (by rw [← trailingCoeff]; exact trailingCoeff_ne_zero.mpr hp)
    (by
      have := cn_eq_range p
      have h2 : ((∑ k ∈ range (p.natDegree + 1), |p.coeff k| : ℤ) : ℝ) ≤ H := by rw [← this]; exact hH
      push_cast at h2; exact h2)
    u hu0 hu
  rw [ev_eq_sum]
  exact h

/-- two points of the interval give the same strict sign -/
theorem ev_same_sign (p : ℤ[X]) (hp : p ≠ 0) (H : ℝ) (hH : (cn p : ℝ) ≤ H) (u u' : ℝ)
    (hu0 : 0 < u) (hu : u ≤ 1 / (2 * H)) (hu0' : 0 < u') (hu' : u' ≤ 1 / (2 * H)) :
    0 < ev p u * ev p u' := by
  have a := ev_sign p hp H hH u hu0 hu
  have b := ev_sign p hp H hH u' hu0' hu'
  have : 0 < ((p.trailingCoeff : ℝ) * ev p u) * ((p.trailingCoeff : ℝ) * ev p u') := mul_pos a b
  have hc : (0 : ℝ) < (p.trailingCoeff : ℝ) ^ 2 := by
    have : (p.trailingCoeff : ℝ) ≠ 0 := by
      exact_mod_cast trailingCoeff_ne_zero.mpr hp
    positivity
  nlinarith

/-- integer data of a positional pair -/
structure PairData (n : ℕ) where
  Q : ℤ
  Qpos : 0 < Q
  Pz : Matrix (Fin n) (Fin n) ℤ
  rz : Fin n → ℤ
  P0 : ∀ i j, 0 ≤ Pz i j
  Prow : ∀ i, ∑ j, Pz i j = Q

namespace PairData

theorem PleQ (d : PairData n) (i j : Fin n) : d.Pz i j ≤ d.Q := by
  rw [← d.Prow i]
  exact single_le_sum (f := fun j => d.Pz i j) (fun j _ => d.P0 i j) (mem_univ j)

/-- the pair map `g_u` -/
noncomputable def g (d : PairData n) (u : ℝ) (t : Fin n → ℝ) : Fin n → ℝ := fun i =>
  (u * d.rz i + (1 - u) * ∑ j, (d.Pz i j : ℝ) * t j) / d.Q

noncomputable def toDiscMap (d : PairData n) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : DiscMap n where
  F := d.g u
  γ := 1 - u
  mono := by
    intro t s h i
    unfold g
    apply div_le_div_of_nonneg_right _ (by exact_mod_cast d.Qpos.le)
    have : ∑ j, (d.Pz i j : ℝ) * t j ≤ ∑ j, (d.Pz i j : ℝ) * s j :=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (by exact_mod_cast d.P0 i j))
    nlinarith
  transl := by
    intro t c
    funext i
    unfold g
    simp only [Pi.add_apply]
    have hQ : (d.Q : ℝ) ≠ 0 := by exact_mod_cast d.Qpos.ne'
    have hs : ∑ j, (d.Pz i j : ℝ) * (t j + c) = ∑ j, (d.Pz i j : ℝ) * t j + d.Q * c := by
      rw [show (d.Q : ℝ) = ∑ j, (d.Pz i j : ℝ) by exact_mod_cast (d.Prow i).symm]
      rw [sum_mul, ← sum_add_distrib]; congr 1; ext j; ring
    rw [hs]; field_simp; ring
  γpos := by linarith
  γlt := by linarith

/-- uniqueness of fixed points of a `DiscMap` -/
theorem _root_.SMPG.DiscMap.fixed_unique (M : DiscMap n) (x y : Fin n → ℝ) (hx : M.F x = x)
    (hy : M.F y = y) : x = y := by
  by_contra hne
  have : ∃ j, x j ≠ y j := by by_contra h; push_neg at h; exact hne (funext h)
  obtain ⟨j0, hj0⟩ := this
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j => |x j - y j|) ⟨j0, mem_univ _⟩
  have hb := M.coord_bound x y (|x i - y i|) (fun j => hi j (mem_univ _)) i
  rw [hx, hy] at hb
  have hpos : 0 < |x i - y i| :=
    lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hj0)) (hi j0 (mem_univ _))
  have := M.γlt
  nlinarith

/-- the real matrix `Q I - (1-u) Pz` -/
noncomputable def Mr (d : PairData n) (u : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if i = j then (d.Q : ℝ) else 0) - (d.Pz i j : ℝ) + (d.Pz i j : ℝ) * u

theorem Mr_eq_map (d : PairData n) (u : ℝ) :
    d.Mr u = (Mpoly d.Q d.Pz).map (fun p => ev p u) := by
  ext i j
  simp only [Mr, Mpoly, Matrix.map_apply, ev]
  split_ifs <;> simp

theorem det_Mr (d : PairData n) (u : ℝ) : (d.Mr u).det = ev (Mpoly d.Q d.Pz).det u := by
  rw [Mr_eq_map]
  have := RingHom.map_det ((Polynomial.evalRingHom u).comp (Polynomial.mapRingHom (Int.castRingHom ℝ)))
    (Mpoly d.Q d.Pz)
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, coe_mapRingHom] at this
  rw [ev, this]
  rfl

theorem Mr_row (d : PairData n) (u : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    ∑ j, d.Mr u i j * v j = d.Q * v i - (1 - u) * ∑ j, (d.Pz i j : ℝ) * v j := by
  have h : ∀ j, d.Mr u i j * v j
      = (if i = j then (d.Q : ℝ) * v j else 0) - (1 - u) * ((d.Pz i j : ℝ) * v j) := by
    intro j; simp only [Mr]; split_ifs <;> ring
  rw [sum_congr rfl (fun j _ => h j), sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _),
    ← mul_sum]

theorem Mr_mulVec_fixed (d : PairData n) (u : ℝ) (x : Fin n → ℝ) (hx : d.g u x = x) :
    (d.Mr u).mulVec x = fun i => u * d.rz i := by
  funext i
  have hQ : (d.Q : ℝ) ≠ 0 := by exact_mod_cast d.Qpos.ne'
  have h := congrFun hx i
  unfold g at h
  rw [div_eq_iff hQ] at h
  show ∑ j, d.Mr u i j * x j = _
  rw [Mr_row]
  linarith

theorem det_Mr_ne_zero (d : PairData n) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    (d.Mr u).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let d0 : PairData n := { d with rz := fun _ => 0 }
  have hfix : d0.g u v = v := by
    funext i
    have h1 := congrFun hMv i
    have h2 : ∑ j, d.Mr u i j * v j = 0 := h1
    rw [Mr_row] at h2
    unfold g
    have hQ : (d.Q : ℝ) ≠ 0 := by exact_mod_cast d.Qpos.ne'
    rw [div_eq_iff hQ]
    simp only [d0, Int.cast_zero, mul_zero, zero_add]
    linarith
  have h0fix : d0.g u 0 = 0 := by
    funext i; simp [g, d0]
  exact hv (DiscMap.fixed_unique (d0.toDiscMap u hu0 hu1) v 0 hfix h0fix)

/-- **Cramer (2.8)**: the fixed point satisfies `x_i D(u) = N_i(u)`, `D(u) ≠ 0`. -/
theorem cramer_fixed (d : PairData n) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (x : Fin n → ℝ)
    (hx : d.g u x = x) (i : Fin n) :
    ev (Mpoly d.Q d.Pz).det u ≠ 0 ∧
    x i * ev (Mpoly d.Q d.Pz).det u =
      ev ((Mpoly d.Q d.Pz).updateCol i (fun r => C (d.rz r) * X)).det u := by
  have hdet' := det_Mr_ne_zero d u hu0 hu1
  refine ⟨by rw [← det_Mr]; exact hdet', ?_⟩
  have hmul := Mr_mulVec_fixed d u x hx
  have hc := Matrix.mulVec_cramer (d.Mr u) (fun i => u * d.rz i)
  have hinj : Function.Injective (d.Mr u).mulVec := by
    intro a b hab
    by_contra hne
    have h3 : (d.Mr u).mulVec (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    exact hdet' (Matrix.exists_mulVec_eq_zero_iff.mp ⟨a - b, sub_ne_zero.mpr hne, h3⟩)
  have hx' : (d.Mr u).det • x = Matrix.cramer (d.Mr u) (fun i => u * d.rz i) := by
    apply hinj
    rw [Matrix.mulVec_smul, hmul, hc]
  have h4 := congrFun hx' i
  simp only [Pi.smul_apply, smul_eq_mul] at h4
  rw [← det_Mr, mul_comm, h4, Matrix.cramer_apply, Mr_eq_map]
  have hmap : ((Mpoly d.Q d.Pz).map (fun p => ev p u)).updateCol i (fun i => u * d.rz i)
      = ((Mpoly d.Q d.Pz).updateCol i (fun r => C (d.rz r) * X)).map (fun p => ev p u) := by
    ext r c
    simp only [Matrix.updateCol_apply, Matrix.map_apply]
    split_ifs
    · simp [ev]; ring
    · rfl
  rw [hmap]
  have h5 := RingHom.map_det ((Polynomial.evalRingHom u).comp (Polynomial.mapRingHom (Int.castRingHom ℝ)))
    ((Mpoly d.Q d.Pz).updateCol i (fun r => C (d.rz r) * X))
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, coe_mapRingHom] at h5
  rw [ev, h5]
  rfl

end PairData

end SMPG
