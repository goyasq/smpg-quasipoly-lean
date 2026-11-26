import LeanSmpg20261126.ExistsRunN

/-!
# The call bound is quasipolynomial

`total_calls_exists` bounds the number of calls of Procedure L by
`128 d₀ · (d₀+1)(1 + (d₀+1)(1536 n + 3))^{6 (log₂ n + 1)}`. Here we turn this into an explicit
power of two: with `k = log₂(d₀ + n + 2) + 1`,

  `calls ≤ 2^{12 k² + 68 k + 7}`.

So the number of calls is `2^{O((log (d₀ + n))²)}`. Since `d₀` is polynomial in the input
length `L` (see `d0_bound`), this is the `2^{O((log L)²)}` of Theorem 1.1.
-/

namespace SMPG

theorem quasi_bound (d0 n : ℕ) :
    128 * d0 * callF (1536 * n + 3) d0 (6 * (Nat.log 2 n + 1)) ≤
      2 ^ (12 * (Nat.log 2 (d0 + n + 2) + 1) ^ 2 + 68 * (Nat.log 2 (d0 + n + 2) + 1) + 7) := by
  set k := Nat.log 2 (d0 + n + 2) + 1 with hk
  have hM : d0 + n + 2 < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) _
  have hlog : Nat.log 2 n + 1 ≤ k := by
    have := Nat.log_mono_right (b := 2) (show n ≤ d0 + n + 2 by omega)
    omega
  set X := 2 ^ k with hX
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  -- the three factors
  have f1 : 128 * d0 ≤ 2 ^ 7 * X := by
    have : d0 ≤ X := by omega
    norm_num; omega
  have f2 : d0 + 1 ≤ X := by omega
  have f3 : 1 + (d0 + 1) * (1536 * n + 3) ≤ 2 ^ (2 * k + 11) := by
    have h1 : 1536 * n + 3 ≤ 1536 * X := by omega
    have h2 : (d0 + 1) * (1536 * n + 3) ≤ X * (1536 * X) := Nat.mul_le_mul f2 h1
    have h3 : 2 ^ (2 * k + 11) = 2048 * (X * X) := by
      rw [hX, show 2 * k + 11 = k + k + 11 by ring, pow_add, pow_add]; ring
    rw [h3]
    nlinarith
  have f4 : (1 + (d0 + 1) * (1536 * n + 3)) ^ (6 * (Nat.log 2 n + 1)) ≤
      (2 ^ (2 * k + 11)) ^ (6 * k) := by
    calc (1 + (d0 + 1) * (1536 * n + 3)) ^ (6 * (Nat.log 2 n + 1))
        ≤ (2 ^ (2 * k + 11)) ^ (6 * (Nat.log 2 n + 1)) := Nat.pow_le_pow_left f3 _
      _ ≤ (2 ^ (2 * k + 11)) ^ (6 * k) :=
          Nat.pow_le_pow_right (by positivity) (by omega)
  unfold callF
  calc 128 * d0 * ((d0 + 1) * (1 + (d0 + 1) * (1536 * n + 3)) ^ (6 * (Nat.log 2 n + 1)))
      ≤ (2 ^ 7 * X) * (X * (2 ^ (2 * k + 11)) ^ (6 * k)) :=
        Nat.mul_le_mul f1 (Nat.mul_le_mul f2 f4)
    _ = 2 ^ (12 * k ^ 2 + 68 * k + 7) := by
        rw [hX, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        congr 1; ring

/-- **Input size.** If the game has `n ≤ L` vertices and `Q (3 + W) ≤ 2^L`, `W + 4 ≤ 2^L`
(true when `L` is the bit length of the input), then the constant `J` of Section 4 satisfies
`2 J ≤ 128 · 2^{d₀}` with `d₀ = 8 L² + 4 L + 19`. So `d₀ = O(L²)` and the call bound above is
`2^{O((log L)²)}`. -/
theorem d0_bound (n : ℕ) (W Q : ℤ) (L : ℕ) (hW : 0 ≤ W) (hQ : 0 < Q) (hnL : n ≤ L)
    (hQW : Q * (3 + W) ≤ 2 ^ L) (hW4 : W + 4 ≤ 2 ^ L) :
    let A0 : ℤ := (n.factorial : ℤ) * (Q * (3 + W)) ^ n
    let H : ℤ := (W + 4) * A0
    let N : ℤ := 32 * H ^ 2
    let K : ℤ := 256 * (N + 1)
    let S : ℤ := 16 * H * K
    let J : ℤ := S * W + N + 1
    2 * J ≤ 128 * 2 ^ (8 * L ^ 2 + 4 * L + 19) := by
  intro A0 H N K S J
  -- n! ≤ n^n ≤ L^L ≤ 2^(L*L)
  have hfac : (n.factorial : ℤ) ≤ 2 ^ (L * L) := by
    have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    have h2 : n ^ n ≤ L ^ L := by
      calc n ^ n ≤ L ^ n := Nat.pow_le_pow_left hnL n
        _ ≤ L ^ L := by
          rcases Nat.eq_zero_or_pos L with hL | hL
          · subst hL; have : n = 0 := by omega
            subst this; simp
          · exact Nat.pow_le_pow_right hL hnL
    have h3 : L ^ L ≤ 2 ^ (L * L) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le L
    exact_mod_cast le_trans h1 (le_trans h2 h3)
  have hQW0 : 0 ≤ Q * (3 + W) := by positivity
  have hpowQ : (Q * (3 + W)) ^ n ≤ (2 : ℤ) ^ (L * L) := by
    calc (Q * (3 + W)) ^ n ≤ ((2 : ℤ) ^ L) ^ n := pow_le_pow_left₀ hQW0 hQW n
      _ = 2 ^ (L * n) := by rw [← pow_mul]
      _ ≤ 2 ^ (L * L) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left L hnL)
  have hA0 : 0 ≤ A0 := by positivity
  have hA0le : A0 ≤ 2 ^ (2 * (L * L)) := by
    calc A0 = (n.factorial : ℤ) * (Q * (3 + W)) ^ n := rfl
      _ ≤ 2 ^ (L * L) * 2 ^ (L * L) := mul_le_mul hfac hpowQ (by positivity) (by positivity)
      _ = 2 ^ (2 * (L * L)) := by rw [← pow_add]; ring_nf
  set P : ℤ := 2 ^ (2 * (L * L) + L) with hP
  have hH0 : 0 ≤ H := by positivity
  have hHle : H ≤ P := by
    calc H = (W + 4) * A0 := rfl
      _ ≤ 2 ^ L * 2 ^ (2 * (L * L)) := mul_le_mul hW4 hA0le hA0 (by positivity)
      _ = P := by rw [hP, ← pow_add]; ring_nf
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hWP : W ≤ P := by
    have : (2 : ℤ) ^ L ≤ P := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  -- J ≤ 2^25 P^4 ≤ 2^25 · 2^{8L²+4L}
  have hJ : J ≤ 2 ^ 25 * P ^ 4 := by
    have hN : N ≤ 32 * P ^ 2 := by
      have : H ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hH0 hHle 2
      simp only [N]; linarith
    have hN0 : 0 ≤ N := by positivity
    have hK : K ≤ 256 * (32 * P ^ 2 + 1) := by simp only [K]; linarith
    have hK0 : 0 ≤ K := by positivity
    have hS : S ≤ 16 * P * (256 * (32 * P ^ 2 + 1)) := by
      simp only [S]
      have := mul_le_mul hHle hK hK0 (by positivity)
      nlinarith
    have hS0 : 0 ≤ S := by positivity
    have hSW : S * W ≤ 16 * P * (256 * (32 * P ^ 2 + 1)) * P :=
      mul_le_mul hS hWP hW (by positivity)
    have hP2 : P ≤ P ^ 2 := by nlinarith
    have hP3 : P ^ 2 ≤ P ^ 4 := by nlinarith [sq_nonneg P]
    have hP34 : P ^ 3 ≤ P ^ 4 := by nlinarith [sq_nonneg P]
    simp only [J]
    nlinarith
  have hP4 : P ^ 4 = 2 ^ (8 * L ^ 2 + 4 * L) := by rw [hP, ← pow_mul]; ring_nf
  -- 2 J ≤ 2^26 · 2^{8L²+4L} = 2^7 · 2^{8L²+4L+19}
  calc 2 * J ≤ 2 * (2 ^ 25 * P ^ 4) := by linarith
    _ = 128 * 2 ^ (8 * L ^ 2 + 4 * L + 19) := by rw [hP4]; ring

/-- **Running time, call count (Section 4.3).** For any discounted map with `n > 0` coordinates,
starting the shrinking loop at depth `d₀`, a counted run exists and every counted run calls
Procedure L at most `2^{12 k² + 68 k + 7}` times, `k = log₂(d₀ + n + 2) + 1`.
With `d₀ = 8 L² + 4 L + 19` (`d0_bound`) and `n ≤ L`, `k = O(log L)`. -/
theorem calls_quasipoly {n : ℕ} (Mp : DiscMap n) (hn : 0 < n) (K : ℤ) (hK256 : 256 ≤ K)
    (A : Fin n → ℤ) (d0 : ℕ) :
    (∃ A' h' d' tot, ShrinkN Mp K A 128 d0 A' h' d' tot) ∧
    ∀ A' h' d' tot, ShrinkN Mp K A 128 d0 A' h' d' tot →
      tot ≤ 2 ^ (12 * (Nat.log 2 (d0 + n + 2) + 1) ^ 2 + 68 * (Nat.log 2 (d0 + n + 2) + 1) + 7) := by
  obtain ⟨hex, hb⟩ := total_calls_exists Mp hn K hK256 A d0
  exact ⟨hex, fun A' h' d' tot hs => le_trans (hb A' h' d' tot hs) (quasi_bound d0 n)⟩

end SMPG
