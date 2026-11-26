import LeanSmpg20261126.Complexity

/-!
# Number of recursive calls of Procedure L (Lemma 3.5, (4.13))

`LRunN Mp A h d a b ℓ N` is `LRun` in which each pivot pass stops at its *first* unchanged
update, together with the total number `N` of calls of `L` made (the call itself and all
recursive calls). We prove `LRunN → LRun` and

  `N ≤ (d + 1) (1 + (d + 1) s*)^{B(a,b)}`,  `s* = 1536 n + 3`,

using the pass lengths of Lemma 3.4 and the rank decrease of Lemma 3.5.  Finally
`B(1/n, 1/n) ≤ 6 (log₂ n + 1)`, so for one outer call (`d ≤ d₀`) the number of calls is at most
`(d₀ + 1) (1 + (d₀ + 1)(1536 n + 3))^{6 (log₂ n + 1)}`, quasipolynomial in the input length.
-/

open Finset

namespace SMPG

variable {n : ℕ}

inductive LRunN (Mp : DiscMap n) :
    (Fin n → ℤ) → ℕ → ℕ → (Fin n → ℚ) → (Fin n → ℚ) → (Fin n → Bool) → ℕ → Prop
  | massBase (A : Fin n → ℤ) (h d : ℕ) (a b : Fin n → ℚ) (hab : ∀ i, 1 < a i * b i) :
      LRunN Mp A h d a b (fun i => decide (1 < b i)) 1
  | widthBase (A : Fin n → ℤ) (h d : ℕ) (a b : Fin n → ℚ) (hnm : ¬ ∀ i, 1 < a i * b i)
      (hd : d < 12) (k : ℕ)
      (hfix : T Mp A (fun i => A i + (h : ℤ) * 2 ^ d)
        ((T Mp A (fun i => A i + (h : ℤ) * 2 ^ d))^[k] (fun i => A i + (h : ℤ) * 2 ^ d))
        = (T Mp A (fun i => A i + (h : ℤ) * 2 ^ d))^[k] (fun i => A i + (h : ℤ) * 2 ^ d)) :
      LRunN Mp A h d a b (fun i => decide (2 * A i + (h : ℤ) * 2 ^ d <
        2 * (T Mp A (fun i => A i + (h : ℤ) * 2 ^ d))^[k] (fun i => A i + (h : ℤ) * 2 ^ d) i)) 1
  | step (A : Fin n → ℤ) (h d : ℕ) (a b : Fin n → ℚ) (hnm : ¬ ∀ i, 1 < a i * b i) (hd : 12 ≤ d)
      (ks : ℕ → Fin n → ℤ) (ls : ℕ → Fin n → Bool) (m1 : ℕ) (cd : ℕ → ℕ)
      (hd0 : ks 0 = fun i => A i + 2048 * ((h : ℤ) * 2 ^ (d - 12)))
      (hdstep : ∀ m, ks (m + 1) = downUpdate A ((h : ℤ) * 2 ^ (d - 12)) (ks m) (ls m))
      (hdrun : ∀ m, LRunN Mp (fun i => ks m i - 16 * ((h : ℤ) * 2 ^ (d - 12))) h (d - 7)
        a (fun i => 4 / 3 * b i) (ls m) (cd m))
      (hdstop : downUpdate A ((h : ℤ) * 2 ^ (d - 12)) (ks m1) (ls m1) = ks m1)
      (hdfirst : ∀ m < m1, ks (m + 1) ≠ ks m)
      (us : ℕ → Fin n → ℤ) (vs : ℕ → Fin n → Bool) (m2 : ℕ) (cu : ℕ → ℕ)
      (hu0 : us 0 = ks m1)
      (hustep : ∀ m, us (m + 1) = upUpdate A ((h : ℤ) * 2 ^ (d - 12)) (us m) (vs m))
      (hurun : ∀ m, LRunN Mp (fun i => us m i - 16 * ((h : ℤ) * 2 ^ (d - 12))) h (d - 7)
        (fun i => 4 / 3 * a i) b (vs m) (cu m))
      (hustop : upUpdate A ((h : ℤ) * 2 ^ (d - 12)) (us m2) (vs m2) = us m2)
      (hufirst : ∀ m < m2, us (m + 1) ≠ us m)
      (ℓ0 : Fin n → Bool) (cp : ℕ)
      (hprun : LRunN Mp (fun i => us m2 i - 1024 * ((h : ℤ) * 2 ^ (d - 12))) h (d - 1) a b ℓ0 cp)
      (ℓc : Fin n → Bool) (cc : ℕ)
      (hcrun : LRunN Mp A h d (fun i => if ℓ0 i then 4 / 5 * a i else 8 / 5 * a i)
        (fun i => if ℓ0 i then 8 / 5 * b i else 4 / 5 * b i) ℓc cc) :
      LRunN Mp A h d a b (fun i =>
        if ks m1 i < A i + 2048 * ((h : ℤ) * 2 ^ (d - 12)) - 128 * ((h : ℤ) * 2 ^ (d - 12))
        then false
        else if A i + 2048 * ((h : ℤ) * 2 ^ (d - 12)) + 128 * ((h : ℤ) * 2 ^ (d - 12)) < us m2 i
        then true else ℓc i)
        (1 + ∑ m ∈ range (m1 + 1), cd m + ∑ m ∈ range (m2 + 1), cu m + cp + cc)

/-- every counted run is a run of Procedure L (so `theorem32` applies) -/
theorem LRunN.toLRun {Mp : DiscMap n} {A h d a b ℓ N} (hr : LRunN Mp A h d a b ℓ N) :
    LRun Mp A h d a b ℓ := by
  induction hr with
  | massBase A h d a b hab => exact LRun.massBase A h d a b hab
  | widthBase A h d a b hnm hd k hfix => exact LRun.widthBase A h d a b hnm hd k hfix
  | step A h d a b hnm hd ks ls m1 cd hd0 hdstep hdrun hdstop hdfirst us vs m2 cu hu0 hustep
      hurun hustop hufirst ℓ0 cp hprun ℓc cc hcrun ihd ihu ihp ihc =>
    exact LRun.step A h d a b hnm hd ks ls m1 hd0 hdstep ihd hdstop us vs m2 hu0 hustep ihu
      hustop ℓ0 ihp ℓc ihc

/-- **Call count (4.13).** -/
theorem LRunN.calls {Mp : DiscMap n} {A h d a b ℓ N} (hr : LRunN Mp A h d a b ℓ N) :
    0 < h → ∀ (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i),
      N ≤ callF (1536 * n + 3) d (Bv a b (fun i => mul_pos (ha i) (hb i))) := by
  induction hr with
  | massBase A h d a b hab =>
    intro _ _ _; unfold callF; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | widthBase A h d a b hnm hd k hfix =>
    intro _ _ _; unfold callF; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | step A h d a b hnm hd ks ls m1 cd hd0 hdstep hdrun hdstop hdfirst us vs m2 cu hu0 hustep
      hurun hustop hufirst ℓ0 cp hprun ℓc cc hcrun ihd ihu ihp ihc =>
    intro hh ha hb
    set e : ℤ := (h : ℤ) * 2 ^ (d - 12) with he_def
    have he : 0 < e := by
      have : (0 : ℤ) < h := by exact_mod_cast hh
      positivity
    set s := 1536 * n + 3 with hs
    have hab := fun i => mul_pos (ha i) (hb i)
    set B := Bv a b hab with hBdef
    have hb43 := pos_four_thirds hb
    have ha43 := pos_four_thirds ha
    -- ranks of the children
    have hBd : Bv a (fun i => 4 / 3 * b i) (fun i => mul_pos (ha i) (hb43 i)) < B :=
      Bv_dec a b a _ hab _ hnm (fun i => by have := hab i; nlinarith)
    have hBu : Bv (fun i => 4 / 3 * a i) b (fun i => mul_pos (ha43 i) (hb i)) < B :=
      Bv_dec a b _ b hab _ hnm (fun i => by have := hab i; nlinarith)
    have haa := pos_rew ha ℓ0 (4 / 5) (8 / 5) (by norm_num) (by norm_num)
    have hbb := pos_rew hb ℓ0 (8 / 5) (4 / 5) (by norm_num) (by norm_num)
    have hBc : Bv _ _ (fun i => mul_pos (haa i) (hbb i)) < B :=
      Bv_dec a b _ _ hab _ hnm (fun i => by split_ifs <;> nlinarith [hab i])
    have hB1 : 1 ≤ B := by omega
    -- children bounds, all by F(d, B-1) or F(d-1, B)
    have bd : ∀ m, cd m ≤ callF s d (B - 1) := fun m =>
      le_trans (ihd m hh ha hb43) (le_trans (callF_mono_d s (by omega) _) (callF_mono_B s _ (by omega)))
    have bu : ∀ m, cu m ≤ callF s d (B - 1) := fun m =>
      le_trans (ihu m hh ha43 hb) (le_trans (callF_mono_d s (by omega) _) (callF_mono_B s _ (by omega)))
    have bp : cp ≤ callF s (d - 1) B := ihp hh ha hb
    have bc : cc ≤ callF s d (B - 1) := le_trans (ihc hh haa hbb) (callF_mono_B s _ (by omega))
    -- pass lengths (Lemma 3.4)
    have hm1 : m1 ≤ 512 * n := down_pass_length A e he ks ls hd0 hdstep m1 hdfirst
    have hdg := down_grid A e he ks ls hd0 hdstep
    have hm2 : m2 ≤ 1024 * n := up_pass_length A e he us vs
      (fun i => by rw [hu0]; exact (hdg m1 i).1) (fun i => by rw [hu0]; exact (hdg m1 i).2.1)
      (fun i => by rw [hu0]; exact (hdg m1 i).2.2) hustep m2 hufirst
    have sd : ∑ m ∈ range (m1 + 1), cd m ≤ (m1 + 1) * callF s d (B - 1) := by
      calc ∑ m ∈ range (m1 + 1), cd m ≤ ∑ _m ∈ range (m1 + 1), callF s d (B - 1) :=
            sum_le_sum (fun m _ => bd m)
        _ = (m1 + 1) * callF s d (B - 1) := by simp
    have su : ∑ m ∈ range (m2 + 1), cu m ≤ (m2 + 1) * callF s d (B - 1) := by
      calc ∑ m ∈ range (m2 + 1), cu m ≤ ∑ _m ∈ range (m2 + 1), callF s d (B - 1) :=
            sum_le_sum (fun m _ => bu m)
        _ = (m2 + 1) * callF s d (B - 1) := by simp
    have hrec := callF_rec s d B (by omega) hB1
    have hcount : (m1 + 1) + (m2 + 1) + 1 ≤ s := by omega
    have : (m1 + 1) * callF s d (B - 1) + (m2 + 1) * callF s d (B - 1) + callF s d (B - 1)
        ≤ s * callF s d (B - 1) := by
      have := Nat.mul_le_mul_right (callF s d (B - 1)) hcount
      nlinarith
    omega

/-- `B(1/n, 1/n) ≤ 6 (log₂ n + 1)`: the number of mass-changing levels is logarithmic. -/
theorem Bv_uniform_le (hn : 0 < n) :
    Bv (fun _ : Fin n => (1 / (n : ℚ))) (fun _ => 1 / (n : ℚ))
      (fun _ => by positivity) ≤ 6 * (Nat.log 2 n + 1) := by
  unfold Bv
  apply Nat.find_min'
  intro i
  set k := Nat.log 2 n + 1
  have hk : n < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) n
  have hnR : (0 : ℚ) < n := by exact_mod_cast hn
  have h2k : (n : ℚ) < 2 ^ k := by exact_mod_cast hk
  have hρ : (4 : ℚ) ≤ (32 / 25) ^ 6 := by norm_num
  have hpow : ((4 : ℚ)) ^ k ≤ ((32 / 25 : ℚ) ^ 6) ^ k := pow_le_pow_left₀ (by norm_num) hρ k
  rw [← pow_mul] at hpow
  have h4 : (4 : ℚ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsq : (n : ℚ) ^ 2 < (2 ^ k) ^ 2 := by
    have : (0 : ℚ) ≤ n := hnR.le
    nlinarith
  have : (1 : ℚ) < (32 / 25) ^ (6 * k) * (1 / n * (1 / n)) := by
    rw [show (1 : ℚ) / n * (1 / n) = 1 / n ^ 2 by ring, mul_one_div, lt_div_iff₀ (by positivity)]
    linarith
  exact this

end SMPG
