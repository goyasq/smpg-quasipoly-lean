import LeanSmpg20261126.Section3Basic

/-!
# The game operator satisfies (3.1), and every such map has a fixed point

* `DiscMap.lipschitz`: monotone + translation-by-`γ` implies `‖F t - F s‖ ≤ γ ‖t - s‖`
  (sup norm), hence `F` is a contraction and has a (unique) fixed point (Banach).
* `Game.f`: the discounted one-step operator of a finite turn-based stochastic game
  (max / min / chance average of `u w(e) + (1-u) t_j`), and its rescaling
  `F(t) = S f_λ(t/S)` used in Section 4, are `DiscMap`s with `γ = 1 - u` (resp. `1 - λ`).
-/

open Finset

namespace SMPG

variable {n : ℕ}

/-- monotone + translation ⇒ coordinatewise `γ`-Lipschitz in the sup sense -/
theorem DiscMap.coord_bound (M : DiscMap n) (t s : Fin n → ℝ) (c : ℝ)
    (hc : ∀ j, |t j - s j| ≤ c) (i : Fin n) : |M.F t i - M.F s i| ≤ M.γ * c := by
  have h1 : t ≤ s + fun _ => c := fun j => by
    have := (abs_le.mp (hc j)).2; simp only [Pi.add_apply]; linarith
  have h2 : s ≤ t + fun _ => c := fun j => by
    have := (abs_le.mp (hc j)).1; simp only [Pi.add_apply]; linarith
  have a1 := M.mono h1 i
  have a2 := M.mono h2 i
  rw [M.transl] at a1 a2
  simp only [Pi.add_apply] at a1 a2
  rw [abs_le]; constructor <;> linarith

theorem DiscMap.exists_fixed (M : DiscMap n) : ∃ x, M.F x = x := by
  have hγ0 := M.γpos
  have hγ1 := M.γlt
  have hK : ContractingWith (Real.toNNReal M.γ) M.F := by
    refine ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hγ0.le]; simpa using hγ1, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [Real.coe_toNNReal _ hγ0.le, dist_pi_le_iff (mul_nonneg hγ0.le dist_nonneg)]
    intro i
    rw [Real.dist_eq]
    exact M.coord_bound t s (dist t s) (fun j => by
      rw [← Real.dist_eq]; exact dist_le_pi_dist t s j) i
  exact ⟨_, ContractingWith.fixedPoint_isFixedPt hK⟩

/-- A finite turn-based stochastic game: vertex kinds (0 = Max, 1 = Min, 2 = chance),
outgoing edges with targets, integer rewards and (for chance vertices) probabilities. -/
structure Game (n : ℕ) where
  kind : Fin n → Fin 3
  deg : Fin n → ℕ
  deg_pos : ∀ i, 0 < deg i
  tgt : (i : Fin n) → Fin (deg i) → Fin n
  w : (i : Fin n) → Fin (deg i) → ℤ
  p : (i : Fin n) → Fin (deg i) → ℚ
  p_nonneg : ∀ i e, 0 ≤ p i e
  p_sum : ∀ i, kind i = 2 → ∑ e, p i e = 1

namespace Game

theorem univ_nonempty (G : Game n) (i : Fin n) : (univ : Finset (Fin (G.deg i))).Nonempty :=
  ⟨⟨0, G.deg_pos i⟩, mem_univ _⟩

/-- edge value `u w(e) + (1-u) t_j` -/
def ev (G : Game n) (u : ℝ) (t : Fin n → ℝ) (i : Fin n) (e : Fin (G.deg i)) : ℝ :=
  u * G.w i e + (1 - u) * t (G.tgt i e)

/-- the discounted operator `f_u` (2.2) -/
noncomputable def f (G : Game n) (u : ℝ) (t : Fin n → ℝ) : Fin n → ℝ := fun i =>
  if G.kind i = 0 then univ.sup' (G.univ_nonempty i) (G.ev u t i)
  else if G.kind i = 1 then univ.inf' (G.univ_nonempty i) (G.ev u t i)
  else ∑ e, (G.p i e : ℝ) * G.ev u t i e

theorem ev_mono (G : Game n) (u : ℝ) (hu : u ≤ 1) {t s : Fin n → ℝ} (h : t ≤ s) (i e) :
    G.ev u t i e ≤ G.ev u s i e := by
  unfold ev
  have := h (G.tgt i e)
  nlinarith

theorem ev_transl (G : Game n) (u : ℝ) (t : Fin n → ℝ) (c : ℝ) (i e) :
    G.ev u (t + fun _ => c) i e = G.ev u t i e + (1 - u) * c := by
  unfold ev; simp only [Pi.add_apply]; ring

theorem f_mono (G : Game n) (u : ℝ) (hu : u ≤ 1) : Monotone (G.f u) := by
  intro t s h i
  unfold f
  split_ifs
  · exact sup'_mono_fun (fun e _ => G.ev_mono u hu h i e)
  · exact inf'_mono_fun (fun e _ => G.ev_mono u hu h i e)
  · exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (G.ev_mono u hu h i e)
      (by exact_mod_cast G.p_nonneg i e))

theorem sup'_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) (c : ℝ) :
    s.sup' hs (fun e => g e + c) = s.sup' hs g + c := by
  apply le_antisymm
  · exact sup'_le _ _ (fun e he => by have := le_sup' g he; linarith)
  · obtain ⟨e, he, hm⟩ := exists_mem_eq_sup' hs g
    rw [hm]; exact le_sup' (fun e => g e + c) he

theorem inf'_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) (c : ℝ) :
    s.inf' hs (fun e => g e + c) = s.inf' hs g + c := by
  apply le_antisymm
  · obtain ⟨e, he, hm⟩ := exists_mem_eq_inf' hs g
    rw [hm]; exact inf'_le (fun e => g e + c) he
  · exact le_inf' _ _ (fun e he => by have := inf'_le g he; linarith)

theorem f_transl (G : Game n) (u : ℝ) (t : Fin n → ℝ) (c : ℝ) :
    G.f u (t + fun _ => c) = G.f u t + fun _ => (1 - u) * c := by
  funext i
  simp only [Pi.add_apply]
  unfold f
  simp only [G.ev_transl]
  split_ifs with h0 h1
  · exact sup'_add_const _ _ _ _
  · exact inf'_add_const _ _ _ _
  · have hk : G.kind i = 2 := by
      have := (G.kind i).isLt
      ext; simp only [Fin.val_two]
      rcases Nat.lt_or_ge (G.kind i).val 2 with h | h
      · interval_cases hv : (G.kind i).val
        · exact absurd (Fin.ext hv) h0
        · exact absurd (Fin.ext hv) h1
      · omega
    have hsum := G.p_sum i hk
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    have : ∑ e, (G.p i e : ℝ) = 1 := by exact_mod_cast hsum
    rw [this, one_mul]

/-- `f_u` is a `DiscMap` with `γ = 1 - u` for `0 < u < 1`. -/
noncomputable def toDiscMap (G : Game n) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : DiscMap n where
  F := G.f u
  γ := 1 - u
  mono := G.f_mono u hu1.le
  transl := G.f_transl u
  γpos := by linarith
  γlt := by linarith

/-- The rescaled operator of Section 4, `F(t) = S f_λ(t/S)`, is a `DiscMap` with
`γ = 1 - λ`, and its fixed points are `S` times those of `f_λ`. -/
noncomputable def scaled (G : Game n) (lam S : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (hS : 0 < S) :
    DiscMap n where
  F := fun t => fun i => S * G.f lam (fun j => t j / S) i
  γ := 1 - lam
  mono := by
    intro t s h i
    have : (fun j => t j / S) ≤ (fun j => s j / S) := fun j =>
      div_le_div_of_nonneg_right (h j) hS.le
    exact mul_le_mul_of_nonneg_left (G.f_mono lam hl1.le this i) hS.le
  transl := by
    intro t c
    funext i
    simp only [Pi.add_apply]
    have : (fun j => (t j + c) / S) = (fun j => t j / S) + fun _ => c / S := by
      funext j; simp only [Pi.add_apply]; ring
    rw [this, G.f_transl]
    simp only [Pi.add_apply]
    field_simp
  γpos := by linarith
  γlt := by linarith

end Game

end SMPG
