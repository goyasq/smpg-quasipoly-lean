import LeanSmpg20261126.Sec4

/-!
# Correctness half of Theorem 1.1, conditional on Section 2

Hypotheses imported from Section 2 / the game: `Mp` is the scaled discounted operator
(a `DiscMap`, eq. (4.2)) with fixed point `x = S v`; `|v_i - val_i| ≤ 1/(16H)` (2.6); the
value gap; `K = S/(16H)` with `K = 256 (N+1)`; `γ (N+1) ≤ N`; `|x_i| + N + 1 ≤ J`;
`2J ≤ 128·2^{d0}`.  Conclusion: the loop of Section 4.2 started at `A = -J·1`, `D = 128·2^{d0}`
terminates, and for every run the output rule `A'_i ≥ -8K` is exactly `val_i ≥ 0`.
-/

open Finset

namespace SMPG

variable {n : ℕ}

theorem theorem11_correct (Mp : DiscMap n) (hn : 0 < n)
    (x v val : Fin n → ℝ) (hx : Mp.F x = x)
    (N : ℤ) (hN : 0 < N) (hγN : Mp.γ * ((N : ℝ) + 1) ≤ N)
    (S H : ℝ) (hS : 0 < S) (hH : 0 < H) (hKS : ((256 * (N + 1) : ℤ) : ℝ) = S / (16 * H))
    (hxv : ∀ i, x i = S * v i)
    (h26 : ∀ i, |v i - val i| ≤ 1 / (16 * H)) (hgap : ∀ i, val i = 0 ∨ 1 / H ≤ |val i|)
    (J : ℤ) (hJ : ∀ i, |x i| + N + 1 ≤ J) (d0 : ℕ) (hd0 : 2 * J ≤ 128 * 2 ^ d0) :
    (∃ A' h' d', Shrink Mp (256 * (N + 1)) (fun _ => -J) 128 d0 A' h' d') ∧
    ∀ A' h' d', Shrink Mp (256 * (N + 1)) (fun _ => -J) 128 d0 A' h' d' →
      ∀ i, (-8 * (256 * (N + 1)) ≤ A' i ↔ 0 ≤ val i) := by
  obtain ⟨hY, hZ, hYxZ, hZY⟩ := lemma41 Mp x hx N hN hγN
  set Y : Fin n → ℤ := fun i => ⌊x i⌋ - N with hYdef
  set Z : Fin n → ℤ := fun i => ⌈x i⌉ + N with hZdef
  have hK256 : (256 : ℤ) ≤ 256 * (N + 1) := by omega
  have hYZ128 : ∀ i, 128 * (Z i - Y i) ≤ 256 * (N + 1) := fun i => by have := hZY i; omega
  -- initial box contains Y and Z
  have hYlo : ∀ i, -J ≤ Y i := by
    intro i
    have h1 := Int.lt_floor_add_one (x i)
    have h2 := hJ i
    have h3 := neg_abs_le (x i)
    have : ((-J : ℤ) : ℝ) < ((Y i : ℤ) : ℝ) := by
      simp only [hYdef]; push_cast; linarith
    have := (Int.cast_lt (R := ℝ)).mp this
    omega
  have hZhi : ∀ i, Z i ≤ J := by
    intro i
    have h1 := Int.ceil_lt_add_one (x i)
    have h2 := hJ i
    have h3 := le_abs_self (x i)
    have : ((Z i : ℤ) : ℝ) < ((J : ℤ) : ℝ) := by
      simp only [hZdef]; push_cast; linarith
    have := (Int.cast_lt (R := ℝ)).mp this
    omega
  have hYleZ : ∀ i, Y i ≤ Z i := fun i => by
    have := hYxZ i; exact_mod_cast le_trans this.1 this.2
  have hin0 : ∀ i, (fun _ => -J) i ≤ Y i ∧ Y i ≤ Z i ∧
      Z i ≤ (fun _ => -J) i + ((128 : ℕ) : ℤ) * 2 ^ d0 := by
    intro i
    refine ⟨hYlo i, hYleZ i, ?_⟩
    show Z i ≤ -J + 128 * 2 ^ d0
    have := hZhi i; omega
  have hW : ((128 : ℕ) : ℤ) * 2 ^ d0 < ((128 * 2 ^ d0 + 1 : ℕ) : ℤ) := by push_cast; omega
  refine ⟨shrink_exists Mp hn _ hK256 _ _ 128 d0 (le_refl _) (by norm_num) hW, ?_⟩
  intro A' h' d' hs i
  obtain ⟨hfin, hDK⟩ := lemma42 Mp hn _ hK256 Y Z hY hZ hYZ128 hs (le_refl _) (by norm_num) hin0
  have hD0 : (0 : ℤ) ≤ (h' : ℤ) * 2 ^ d' := by positivity
  have key := final_decision x v val S ((256 * (N + 1) : ℤ) : ℝ) H hS hH hKS hxv h26 hgap
    (fun i => (A' i : ℝ)) (((h' : ℤ) * 2 ^ d' : ℤ) : ℝ) (by exact_mod_cast hD0)
    (by exact_mod_cast hDK)
    (fun j => by
      obtain ⟨h1, -, h3⟩ := hfin j
      have hx1 := (hYxZ j).1
      have hx2 := (hYxZ j).2
      constructor
      · have : ((A' j : ℤ) : ℝ) ≤ ((Y j : ℤ) : ℝ) := by exact_mod_cast h1
        linarith
      · have : ((Z j : ℤ) : ℝ) ≤ ((A' j + (h' : ℤ) * 2 ^ d' : ℤ) : ℝ) := by exact_mod_cast h3
        push_cast at this ⊢; linarith) i
  rw [← key]
  constructor
  · intro h; have : ((-8 * (256 * (N + 1)) : ℤ) : ℝ) ≤ ((A' i : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at this ⊢; linarith
  · intro h
    have : ((-8 * (256 * (N + 1)) : ℤ) : ℝ) ≤ ((A' i : ℤ) : ℝ) := by push_cast at h ⊢; linarith
    exact_mod_cast this

end SMPG
