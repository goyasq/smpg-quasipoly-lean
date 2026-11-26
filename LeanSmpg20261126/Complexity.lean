import LeanSmpg20261126.Termination

/-!
# Section 4.3, combinatorial core: pass lengths (Lemma 3.4) and the call-count bound

* `down_pass_length`, `up_pass_length` (Lemma 3.4): a pivot pass that stops at the first
  unchanged update makes at most `512 n` (downward) resp. `1024 n` (upward) changing updates,
  independently of the (exponentially large) width — the pivot moves on a grid of spacing `e`.
* `calls_bound` ((4.13)): any call-count function satisfying the recursion of Procedure L
  (one rank-preserving child with `d - 1`, at most `s` children with smaller `B`) is bounded by
  `(d + 1) (1 + (d + 1) s)^B`.  With `d ≤ d₀ = O((L+2)²)`, `B ≤ B₀ = O(log(n+1))`, `s = O(n)`,
  this is `2^{O((log L)²)}`.
-/

open Finset

namespace SMPG

variable {n : ℕ}

/-! ## Lemma 3.4: pass lengths -/

/-- downward pass: grid invariant and potential -/
theorem down_grid (A : Fin n → ℤ) (e : ℤ) (he : 0 < e) (ks : ℕ → Fin n → ℤ)
    (ls : ℕ → Fin n → Bool) (h0 : ks 0 = fun i => A i + 2048 * e)
    (hstep : ∀ m, ks (m + 1) = downUpdate A e (ks m) (ls m)) :
    ∀ m i, A i + 2048 * e - 512 * e ≤ ks m i ∧ ks m i ≤ A i + 2048 * e ∧
      e ∣ (A i + 2048 * e - ks m i) := by
  intro m
  induction m with
  | zero => intro i; rw [h0]; refine ⟨by simp only; omega, by simp only; omega, ?_⟩; simp
  | succ m ih =>
    intro i
    obtain ⟨h1, h2, h3⟩ := ih i
    rw [hstep m]; unfold downUpdate
    split_ifs
    · exact ⟨h1, h2, h3⟩
    · -- on the grid, k > c - M implies k - e ≥ c - M
      obtain ⟨j, hj⟩ := h3
      rcases eq_or_lt_of_le h1 with heq | hlt
      · rw [max_eq_left (by omega)]
        exact ⟨le_refl _, by omega, ⟨512, by ring⟩⟩
      · have hj1 : j < 512 := by
          by_contra hc; push_neg at hc
          have : 512 * e ≤ j * e := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) he.le
          nlinarith
        have : A i + 2048 * e - 512 * e ≤ ks m i - e := by
          have : (j + 1) * e ≤ 512 * e := mul_le_mul_of_nonneg_right (by omega) he.le
          nlinarith
        rw [max_eq_right this]
        exact ⟨this, by omega, ⟨j + 1, by linear_combination hj⟩⟩

theorem down_pass_length (A : Fin n → ℤ) (e : ℤ) (he : 0 < e) (ks : ℕ → Fin n → ℤ)
    (ls : ℕ → Fin n → Bool) (h0 : ks 0 = fun i => A i + 2048 * e)
    (hstep : ∀ m, ks (m + 1) = downUpdate A e (ks m) (ls m)) (m1 : ℕ)
    (hfirst : ∀ m < m1, ks (m + 1) ≠ ks m) : m1 ≤ 512 * n := by
  have hg := down_grid A e he ks ls h0 hstep
  -- potential: number of grid steps still available
  let Φ : ℕ → ℤ := fun m => ∑ i, (ks m i - (A i + 2048 * e - 512 * e))
  have hdec : ∀ m < m1, Φ (m + 1) + e ≤ Φ m := by
    intro m hm
    have hle : ∀ i, ks (m + 1) i ≤ ks m i := by
      intro i; rw [hstep m]; unfold downUpdate
      split_ifs
      · exact le_refl _
      · exact max_le (hg m i).1 (by omega)
    obtain ⟨i, hi⟩ : ∃ i, ks (m + 1) i ≠ ks m i := by
      by_contra h; push_neg at h; exact hfirst m hm (funext h)
    -- the changed coordinate moved down by a multiple of e, hence by ≥ e
    have hmult : e ∣ (ks m i - ks (m + 1) i) := by
      obtain ⟨a, ha⟩ := (hg m i).2.2; obtain ⟨b, hb⟩ := (hg (m + 1) i).2.2
      exact ⟨b - a, by rw [mul_sub]; linarith⟩
    have hpos : 0 < ks m i - ks (m + 1) i := by have := hle i; omega
    have hge : e ≤ ks m i - ks (m + 1) i := Int.le_of_dvd hpos hmult
    have : Φ m - Φ (m + 1) = ∑ j, (ks m j - ks (m + 1) j) := by
      simp only [Φ, ← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
    have hsum : e ≤ ∑ j, (ks m j - ks (m + 1) j) :=
      le_trans hge (single_le_sum (f := fun j => ks m j - ks (m + 1) j)
        (fun j _ => by have := hle j; omega) (mem_univ i))
    linarith
  have hΦ0 : Φ 0 = n * (512 * e) := by
    simp only [Φ, h0]; simp
  have hΦnn : ∀ m, 0 ≤ Φ m := fun m => sum_nonneg (fun i _ => by have := (hg m i).1; omega)
  have hmain : ∀ m ≤ m1, Φ m + m * e ≤ Φ 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have := hdec m (by omega)
      have := ih (by omega)
      push_cast; linarith
  have := hmain m1 le_rfl
  have := hΦnn m1
  rw [hΦ0] at *
  have h2 : (m1 : ℤ) * e ≤ (n : ℤ) * 512 * e := by linarith
  have h3 : (m1 : ℤ) ≤ n * 512 := le_of_mul_le_mul_right (by linarith) he
  omega

/-- upward pass: grid invariant -/
theorem up_grid (A : Fin n → ℤ) (e : ℤ) (he : 0 < e) (us : ℕ → Fin n → ℤ)
    (vs : ℕ → Fin n → Bool)
    (h01 : ∀ i, A i + 2048 * e - 512 * e ≤ us 0 i) (h02 : ∀ i, us 0 i ≤ A i + 2048 * e)
    (h0g : ∀ i, e ∣ (A i + 2048 * e - us 0 i))
    (hstep : ∀ m, us (m + 1) = upUpdate A e (us m) (vs m)) :
    ∀ m i, A i + 2048 * e - 512 * e ≤ us m i ∧ us m i ≤ A i + 2048 * e + 512 * e ∧
      e ∣ (A i + 2048 * e - us m i) := by
  intro m
  induction m with
  | zero => intro i; exact ⟨h01 i, by have := h02 i; omega, h0g i⟩
  | succ m ih =>
    intro i
    obtain ⟨h1, h2, h3⟩ := ih i
    rw [hstep m]; unfold upUpdate
    split_ifs
    · obtain ⟨j, hj⟩ := h3
      rcases eq_or_lt_of_le h2 with heq | hlt
      · rw [min_eq_left (by omega)]
        exact ⟨by omega, le_refl _, ⟨-512, by ring⟩⟩
      · have hj1 : -512 < j := by
          by_contra hc; push_neg at hc
          have : j * e ≤ -512 * e := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) he.le
          nlinarith
        have : us m i + e ≤ A i + 2048 * e + 512 * e := by
          have : -512 * e ≤ (j - 1) * e := mul_le_mul_of_nonneg_right (by omega) he.le
          nlinarith
        rw [min_eq_right this]
        exact ⟨by omega, this, ⟨j - 1, by linear_combination hj⟩⟩
    · exact ⟨h1, h2, h3⟩

theorem up_pass_length (A : Fin n → ℤ) (e : ℤ) (he : 0 < e) (us : ℕ → Fin n → ℤ)
    (vs : ℕ → Fin n → Bool)
    (h01 : ∀ i, A i + 2048 * e - 512 * e ≤ us 0 i) (h02 : ∀ i, us 0 i ≤ A i + 2048 * e)
    (h0g : ∀ i, e ∣ (A i + 2048 * e - us 0 i))
    (hstep : ∀ m, us (m + 1) = upUpdate A e (us m) (vs m)) (m2 : ℕ)
    (hfirst : ∀ m < m2, us (m + 1) ≠ us m) : m2 ≤ 1024 * n := by
  have hg := up_grid A e he us vs h01 h02 h0g hstep
  let Φ : ℕ → ℤ := fun m => ∑ i, ((A i + 2048 * e + 512 * e) - us m i)
  have hdec : ∀ m < m2, Φ (m + 1) + e ≤ Φ m := by
    intro m hm
    have hle : ∀ i, us m i ≤ us (m + 1) i := by
      intro i; rw [hstep m]; unfold upUpdate
      split_ifs
      · exact le_min (hg m i).2.1 (by omega)
      · exact le_refl _
    obtain ⟨i, hi⟩ : ∃ i, us (m + 1) i ≠ us m i := by
      by_contra h; push_neg at h; exact hfirst m hm (funext h)
    have hmult : e ∣ (us (m + 1) i - us m i) := by
      obtain ⟨a, ha⟩ := (hg m i).2.2; obtain ⟨b, hb⟩ := (hg (m + 1) i).2.2
      exact ⟨a - b, by rw [mul_sub]; linarith⟩
    have hpos : 0 < us (m + 1) i - us m i := by have := hle i; omega
    have hge : e ≤ us (m + 1) i - us m i := Int.le_of_dvd hpos hmult
    have : Φ m - Φ (m + 1) = ∑ j, (us (m + 1) j - us m j) := by
      simp only [Φ, ← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
    have hsum : e ≤ ∑ j, (us (m + 1) j - us m j) :=
      le_trans hge (single_le_sum (f := fun j => us (m + 1) j - us m j)
        (fun j _ => by have := hle j; omega) (mem_univ i))
    linarith
  have hΦ0 : Φ 0 ≤ n * (1024 * e) := by
    have : ∀ i, (A i + 2048 * e + 512 * e) - us 0 i ≤ 1024 * e := fun i => by have := h01 i; omega
    calc Φ 0 ≤ ∑ _i : Fin n, 1024 * e := sum_le_sum (fun i _ => this i)
      _ = n * (1024 * e) := by simp
  have hΦnn : ∀ m, 0 ≤ Φ m := fun m => sum_nonneg (fun i _ => by have := (hg m i).2.1; omega)
  have hmain : ∀ m ≤ m2, Φ m + m * e ≤ Φ 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have := hdec m (by omega)
      have := ih (by omega)
      push_cast; linarith
  have h1 := hmain m2 le_rfl
  have h2 := hΦnn m2
  have h3 : (m2 : ℤ) * e ≤ (n : ℤ) * 1024 * e := by linarith
  have h4 : (m2 : ℤ) ≤ n * 1024 := le_of_mul_le_mul_right (by linarith) he
  omega

/-! ## (4.13): the call-count bound -/

/-- the bounding function `F d B = (d+1)(1+(d+1)s)^B` -/
def callF (s d B : ℕ) : ℕ := (d + 1) * (1 + (d + 1) * s) ^ B

theorem callF_mono_d (s : ℕ) {d d' : ℕ} (h : d ≤ d') (B : ℕ) : callF s d B ≤ callF s d' B := by
  unfold callF
  apply Nat.mul_le_mul (by omega)
  apply Nat.pow_le_pow_left
  have := Nat.mul_le_mul_right s (show d + 1 ≤ d' + 1 by omega)
  omega

theorem callF_mono_B (s d : ℕ) {B B' : ℕ} (h : B ≤ B') : callF s d B ≤ callF s d B' := by
  unfold callF
  apply Nat.mul_le_mul le_rfl
  exact Nat.pow_le_pow_right (by omega) h

/-- the key recursion inequality: `1 + F(d-1, B) + s F(d, B-1) ≤ F(d, B)` -/
theorem callF_rec (s d B : ℕ) (hd : 1 ≤ d) (hB : 1 ≤ B) :
    1 + callF s (d - 1) B + s * callF s d (B - 1) ≤ callF s d B := by
  unfold callF
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set X := 1 + (d' + 1 + 1) * s with hXdef
  have hY : 1 ≤ X ^ B' := Nat.one_le_pow _ _ (by omega)
  have hX : 1 + (d' + 1) * s ≤ X := by
    have := Nat.mul_le_mul_right s (show d' + 1 ≤ d' + 1 + 1 by omega); omega
  have h1 : (1 + (d' + 1) * s) ^ B' * (1 + (d' + 1) * s) ≤ X ^ B' * X := by
    rw [← pow_succ, ← pow_succ]; exact Nat.pow_le_pow_left hX _
  rw [show X ^ (B' + 1) = X ^ B' * X from pow_succ _ _,
    show (1 + (d' + 1) * s) ^ (B' + 1) = (1 + (d' + 1) * s) ^ B' * (1 + (d' + 1) * s) from pow_succ _ _]
  have h2 : 1 + s * ((d' + 1 + 1) * X ^ B') ≤ X ^ B' * X := by
    have : X ^ B' * X = X ^ B' + (d' + 1 + 1) * s * X ^ B' := by rw [hXdef]; ring
    rw [this]; nlinarith
  have h3 := Nat.mul_le_mul_left (d' + 1) h1
  have e : (d' + 1 + 1) * (X ^ B' * X) = (d' + 1) * (X ^ B' * X) + X ^ B' * X := by ring
  omega

/-- **Call-count bound.** Any count function `N` of a ranked recursion — leaves count 1, and
a node of rank `(d, B)` (`d ≥ 1`, `B ≥ 1`) has one child of rank `(d - 1, B)` and at most `s`
children of rank `(d', B')` with `d' ≤ d`, `B' < B` — satisfies `N ≤ (d+1)(1+(d+1)s)^B`. -/
theorem calls_bound (s : ℕ) (N : ℕ → ℕ → ℕ)
    (hleaf : ∀ d B, d = 0 ∨ B = 0 → N d B ≤ 1)
    (hrec : ∀ d B, 1 ≤ d → 1 ≤ B →
      N d B ≤ 1 + N (d - 1) B + s * (univ : Finset (Fin (d + 1) × Fin B)).sup (fun p => N p.1 p.2)) :
    ∀ d B, N d B ≤ callF s d B := by
  intro d B
  induction B using Nat.strong_induction_on generalizing d with
  | _ B ihB =>
    induction d with
    | zero =>
      exact le_trans (hleaf 0 B (Or.inl rfl)) (by unfold callF; simp; exact Nat.one_le_pow _ _ (by omega))
    | succ d ihd =>
      rcases Nat.eq_zero_or_pos B with hB | hB
      · subst hB; exact le_trans (hleaf _ 0 (Or.inr rfl)) (by unfold callF; simp)
      · have h := hrec (d + 1) B (by omega) hB
        have hsup : (univ : Finset (Fin (d + 1 + 1) × Fin B)).sup (fun p => N p.1 p.2) ≤ callF s (d + 1) (B - 1) := by
          apply Finset.sup_le
          intro p _
          refine le_trans (ihB p.2 p.2.isLt p.1) ?_
          exact le_trans (callF_mono_d s (by omega) _) (callF_mono_B s _ (by omega))
        have hrc := callF_rec s (d + 1) B (by omega) hB
        simp only [Nat.add_sub_cancel] at h hrc
        calc N (d + 1) B ≤ 1 + N d B + s * (univ : Finset (Fin (d + 1 + 1) × Fin B)).sup (fun p => N p.1 p.2) := h
          _ ≤ 1 + callF s d B + s * callF s (d + 1) (B - 1) := by
              have h5 := Nat.mul_le_mul_left s hsup
              have h6 := ihd
              linarith
          _ ≤ callF s (d + 1) B := hrc

end SMPG
