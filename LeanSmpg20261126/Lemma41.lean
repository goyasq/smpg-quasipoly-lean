import LeanSmpg20261126.Section3Basic

/-!
# Lemma 4.1: the two integer comparison vectors around the fixed point
-/

namespace SMPG

variable {n : ℕ}

/-- Lemma 4.1. If `x` is a fixed point of a discounted monotone map and `γ (N+1) ≤ N`, then
`Y = ⌊x⌋ - N` satisfies `F(Y) ≥ Y`, `Z = ⌈x⌉ + N` satisfies `F(Z) ≤ Z`, `Y ≤ x ≤ Z` and
`Z - Y ≤ 2(N+1)`. -/
theorem lemma41 (Mp : DiscMap n) (x : Fin n → ℝ) (hx : Mp.F x = x) (N : ℤ) (hN : 0 < N)
    (hγN : Mp.γ * ((N : ℝ) + 1) ≤ N) :
    let Y : Fin n → ℤ := fun i => ⌊x i⌋ - N
    let Z : Fin n → ℤ := fun i => ⌈x i⌉ + N
    (∀ i, (Y i : ℝ) ≤ Mp.F (toR Y) i) ∧ (∀ i, Mp.F (toR Z) i ≤ (Z i : ℝ)) ∧
    (∀ i, (Y i : ℝ) ≤ x i ∧ x i ≤ (Z i : ℝ)) ∧ (∀ i, Z i - Y i ≤ 2 * (N + 1)) := by
  intro Y Z
  have hγ0 := Mp.γpos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- Y ≥ x - (N+1), Z ≤ x + (N+1)
  have hYlo : x + (fun _ => -((N : ℝ) + 1)) ≤ toR Y := fun i => by
    simp only [toR, Y, Pi.add_apply]
    have := Int.lt_floor_add_one (x i)
    push_cast; linarith
  have hZhi : toR Z ≤ x + (fun _ => (N : ℝ) + 1) := fun i => by
    simp only [toR, Z, Pi.add_apply]
    have := Int.ceil_lt_add_one (x i)
    push_cast; linarith
  refine ⟨fun i => ?_, fun i => ?_, fun i => ⟨?_, ?_⟩, fun i => ?_⟩
  · have h1 := Mp.mono hYlo i
    rw [Mp.transl, hx] at h1
    simp only [Pi.add_apply] at h1
    have : (Y i : ℝ) ≤ x i - N := by
      simp only [Y]; push_cast; have := Int.floor_le (x i); linarith
    nlinarith
  · have h1 := Mp.mono hZhi i
    rw [Mp.transl, hx] at h1
    simp only [Pi.add_apply] at h1
    have : x i + N ≤ (Z i : ℝ) := by
      simp only [Z]; push_cast; have := Int.le_ceil (x i); linarith
    nlinarith
  · simp only [Y]; push_cast; have := Int.floor_le (x i); linarith
  · simp only [Z]; push_cast; have := Int.le_ceil (x i); linarith
  · simp only [Y, Z]
    have := Int.ceil_le_floor_add_one (x i)
    omega

end SMPG
