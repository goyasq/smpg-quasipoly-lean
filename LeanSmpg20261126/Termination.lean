import LeanSmpg20261126.Theorem32
import LeanSmpg20261126.Section24Arith

/-!
# Termination of Procedure L (Lemmas 3.4 and 3.5, existence part)

For every input with positive masses, Procedure L has a run: `∃ ℓ, LRun Mp A h d a b ℓ`.
Strong induction on the rank `d + B(a, b)`; both pivot passes stop because the pivot moves
monotonically on a bounded integer range; the clipped iteration of the width base case stops
for the same reason.  Combined with `theorem32`, Procedure L always returns a label vector
with the guarantee of Theorem 3.2.
-/

open Finset

namespace SMPG

variable {n : ℕ}

/-! ## Stabilisation of monotone bounded integer sequences -/

theorem stab_dec (f : ℕ → Fin n → ℤ) (L : Fin n → ℤ) (hdec : ∀ m, f (m + 1) ≤ f m)
    (hL : ∀ m, L ≤ f m) : ∃ m, f (m + 1) = f m := by
  by_contra hne
  push_neg at hne
  let φ : ℕ → ℤ := fun m => ∑ i, (f m i - L i)
  have hstep : ∀ m, φ (m + 1) < φ m := by
    intro m
    have hle : ∀ i, f (m + 1) i ≤ f m i := hdec m
    obtain ⟨i, hi⟩ : ∃ i, f (m + 1) i ≠ f m i := by
      by_contra h; push_neg at h; exact hne m (funext h)
    apply sum_lt_sum (fun j _ => by have := hle j; omega)
    exact ⟨i, mem_univ _, by have := hle i; omega⟩
  have hφ0 : ∀ m, 0 ≤ φ m := fun m => sum_nonneg (fun i _ => by
    have h' : L i ≤ f m i := hL m i; omega)
  have hdecr : ∀ m, φ m ≤ φ 0 - m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => have := hstep m; push_cast; omega
  have := hdecr (φ 0).toNat.succ
  have := hφ0 (φ 0).toNat.succ
  push_cast at *
  omega

theorem stab_inc (f : ℕ → Fin n → ℤ) (U : Fin n → ℤ) (hinc : ∀ m, f m ≤ f (m + 1))
    (hU : ∀ m, f m ≤ U) : ∃ m, f (m + 1) = f m := by
  obtain ⟨m, hm⟩ := stab_dec (fun m i => -f m i) (fun i => -U i)
    (fun m i => by have h' : f m i ≤ f (m + 1) i := hinc m i; show -f (m + 1) i ≤ -f m i; omega)
    (fun m i => by have h' : f m i ≤ U i := hU m i; show -U i ≤ -f m i; omega)
  exact ⟨m, funext fun i => by have h' : -f (m + 1) i = -f m i := congrFun hm i; omega⟩

/-! ## The mass rank `B(a, b)` -/

theorem Bv_exists (a b : Fin n → ℚ) (hab : ∀ i, 0 < a i * b i) :
    ∃ j : ℕ, ∀ i, 1 < (32 / 25 : ℚ) ^ j * (a i * b i) := by
  refine ⟨univ.sup (fun i => Nat.find (B_exists _ (hab i))), fun i => ?_⟩
  have h1 := Nat.find_spec (B_exists _ (hab i))
  have hle : Nat.find (B_exists _ (hab i)) ≤ univ.sup (fun i => Nat.find (B_exists _ (hab i))) :=
    le_sup (f := fun i => Nat.find (B_exists _ (hab i))) (mem_univ i)
  have hp : (32 / 25 : ℚ) ^ Nat.find (B_exists _ (hab i)) ≤
      (32 / 25) ^ univ.sup (fun i => Nat.find (B_exists _ (hab i))) :=
    pow_le_pow_right₀ (by norm_num) hle
  have := hab i
  nlinarith

noncomputable def Bv (a b : Fin n → ℚ) (hab : ∀ i, 0 < a i * b i) : ℕ :=
  Nat.find (Bv_exists a b hab)

theorem Bv_dec (a b a' b' : Fin n → ℚ) (hab : ∀ i, 0 < a i * b i)
    (hab' : ∀ i, 0 < a' i * b' i) (hnm : ¬ ∀ i, 1 < a i * b i)
    (hgrow : ∀ i, 32 / 25 * (a i * b i) ≤ a' i * b' i) : Bv a' b' hab' < Bv a b hab := by
  have hspec := Nat.find_spec (Bv_exists a b hab)
  have hpos : 0 < Nat.find (Bv_exists a b hab) := by
    rcases Nat.eq_zero_or_pos (Nat.find (Bv_exists a b hab)) with h | h
    · exfalso; apply hnm; intro i; have := hspec i; rw [h] at this; simpa using this
    · exact h
  have hlt : ∀ i, 1 < (32 / 25 : ℚ) ^ (Nat.find (Bv_exists a b hab) - 1) * (a' i * b' i) := by
    intro i
    have e : (32 / 25 : ℚ) ^ (Nat.find (Bv_exists a b hab))
        = (32 / 25) ^ (Nat.find (Bv_exists a b hab) - 1) * (32 / 25) := by
      rw [← pow_succ]; congr 1; omega
    have h1 := hspec i
    rw [e] at h1
    have hp : (0 : ℚ) < (32 / 25) ^ (Nat.find (Bv_exists a b hab) - 1) := by positivity
    have := hgrow i
    nlinarith
  have := Nat.find_min' (Bv_exists a' b' hab') hlt
  unfold Bv
  omega

/-! ## Existence of a run -/

theorem T_le_top (Mp : DiscMap n) (A u t : Fin n → ℤ) : T Mp A u t ≤ u :=
  fun i => min_le_left _ _

theorem T_ge_bot (Mp : DiscMap n) (A u t : Fin n → ℤ) (hAu : A ≤ u) : A ≤ T Mp A u t :=
  fun i => le_min (hAu i) (le_max_left _ _)

theorem width_iter_stops (Mp : DiscMap n) (A u : Fin n → ℤ) (hAu : A ≤ u) :
    ∃ k, T Mp A u ((T Mp A u)^[k] u) = (T Mp A u)^[k] u := by
  have hdec : ∀ m, (T Mp A u)^[m + 1] u ≤ (T Mp A u)^[m] u := by
    intro m
    rw [Function.iterate_succ_apply]
    exact (T_mono Mp A u).iterate m (T_le_top Mp A u u)
  obtain ⟨m, hm⟩ := stab_dec (fun m => (T Mp A u)^[m] u) A hdec (fun m => by
    cases m with
    | zero => exact hAu
    | succ m => rw [Function.iterate_succ_apply']; exact T_ge_bot Mp A u _ hAu)
  refine ⟨m, ?_⟩
  have hm' : (T Mp A u)^[m + 1] u = (T Mp A u)^[m] u := hm
  rw [Function.iterate_succ_apply'] at hm'
  exact hm'

theorem exists_run (Mp : DiscMap n) :
    ∀ N : ℕ, ∀ (A : Fin n → ℤ) (h d : ℕ) (a b : Fin n → ℚ) (ha : ∀ i, 0 < a i)
      (hb : ∀ i, 0 < b i), 0 < h →
      d + Bv a b (fun i => mul_pos (ha i) (hb i)) < N → ∃ ℓ, LRun Mp A h d a b ℓ := by
  intro N
  induction N with
  | zero => intro A h d a b ha hb _ hN; omega
  | succ N IH =>
    intro A h d a b ha hb hh hN
    by_cases hm : ∀ i, 1 < a i * b i
    · exact ⟨_, LRun.massBase A h d a b hm⟩
    by_cases hd : d < 12
    · have hD : (0 : ℤ) ≤ (h : ℤ) * 2 ^ d := by positivity
      obtain ⟨k, hk⟩ := width_iter_stops Mp A (fun i => A i + (h : ℤ) * 2 ^ d)
        (fun i => by show A i ≤ A i + (h : ℤ) * 2 ^ d; omega)
      exact ⟨_, LRun.widthBase A h d a b hm hd k hk⟩
    push_neg at hd
    set e : ℤ := (h : ℤ) * 2 ^ (d - 12) with he_def
    have he : 0 < e := by
      have : (0 : ℤ) < h := by exact_mod_cast hh
      positivity
    have hab := fun i => mul_pos (ha i) (hb i)
    have hb43 := pos_four_thirds hb
    have ha43 := pos_four_thirds ha
    -- rank of the pass children
    have rD : (d - 7) + Bv a (fun i => 4 / 3 * b i) (fun i => mul_pos (ha i) (hb43 i)) < N := by
      have := Bv_dec a b a (fun i => 4 / 3 * b i) hab (fun i => mul_pos (ha i) (hb43 i)) hm
        (fun i => by have := hab i; nlinarith)
      omega
    have rU : (d - 7) + Bv (fun i => 4 / 3 * a i) b (fun i => mul_pos (ha43 i) (hb i)) < N := by
      have := Bv_dec a b (fun i => 4 / 3 * a i) b hab (fun i => mul_pos (ha43 i) (hb i)) hm
        (fun i => by have := hab i; nlinarith)
      omega
    have rP : (d - 1) + Bv a b hab < N := by omega
    -- downward pass
    obtain ⟨chD, chD_spec⟩ : ∃ chD : (Fin n → ℤ) → (Fin n → Bool), ∀ k,
        LRun Mp (fun i => k i - 16 * e) h (d - 7) a (fun i => 4 / 3 * b i) (chD k) :=
      ⟨fun k => Classical.choose
          (IH (fun i => k i - 16 * e) h (d - 7) a (fun i => 4 / 3 * b i) ha hb43 hh rD),
        fun k => Classical.choose_spec
          (IH (fun i => k i - 16 * e) h (d - 7) a (fun i => 4 / 3 * b i) ha hb43 hh rD)⟩
    obtain ⟨ks, hks0, hksS⟩ : ∃ ks : ℕ → Fin n → ℤ, ks 0 = (fun i => A i + 2048 * e) ∧
        ∀ m, ks (m + 1) = downUpdate A e (ks m) (chD (ks m)) :=
      ⟨fun m => Nat.rec (fun i => A i + 2048 * e) (fun _ k => downUpdate A e k (chD k)) m,
        rfl, fun m => rfl⟩
    have hdr := down_range A e he ks (fun m => chD (ks m)) hks0 hksS
    obtain ⟨m1, hm1⟩ := stab_dec ks (fun i => A i + 2048 * e - 512 * e)
      (fun m i => by
        have h1 : A i + 2048 * e - 512 * e ≤ ks m i := (hdr m i).1
        show ks (m + 1) i ≤ ks m i
        rw [hksS m]; unfold downUpdate
        split_ifs
        · exact le_refl _
        · exact max_le h1 (by omega))
      (fun m i => (hdr m i).1)
    -- upward pass
    obtain ⟨chU, chU_spec⟩ : ∃ chU : (Fin n → ℤ) → (Fin n → Bool), ∀ k,
        LRun Mp (fun i => k i - 16 * e) h (d - 7) (fun i => 4 / 3 * a i) b (chU k) :=
      ⟨fun k => Classical.choose
          (IH (fun i => k i - 16 * e) h (d - 7) (fun i => 4 / 3 * a i) b ha43 hb hh rU),
        fun k => Classical.choose_spec
          (IH (fun i => k i - 16 * e) h (d - 7) (fun i => 4 / 3 * a i) b ha43 hb hh rU)⟩
    obtain ⟨us, hus0, husS⟩ : ∃ us : ℕ → Fin n → ℤ, us 0 = ks m1 ∧
        ∀ m, us (m + 1) = upUpdate A e (us m) (chU (us m)) :=
      ⟨fun m => Nat.rec (ks m1) (fun _ k => upUpdate A e k (chU k)) m, rfl, fun m => rfl⟩
    have hur := up_range A e he us (fun m => chU (us m))
      (fun i => by rw [hus0]; exact (hdr m1 i).1) (fun i => by rw [hus0]; exact (hdr m1 i).2) husS
    obtain ⟨m2, hm2⟩ := stab_inc us (fun i => A i + 2048 * e + 512 * e)
      (fun m i => by
        have h2 : us m i ≤ A i + 2048 * e + 512 * e := (hur m i).2.1
        show us m i ≤ us (m + 1) i
        rw [husS m]; unfold upUpdate
        split_ifs
        · exact le_min h2 (by omega)
        · exact le_refl _)
      (fun m i => (hur m i).2.1)
    -- provisional call
    obtain ⟨ℓ0, hℓ0⟩ := IH (fun i => us m2 i - 1024 * e) h (d - 1) a b ha hb hh rP
    -- continuation
    have haa := pos_rew ha ℓ0 (4 / 5) (8 / 5) (by norm_num) (by norm_num)
    have hbb := pos_rew hb ℓ0 (8 / 5) (4 / 5) (by norm_num) (by norm_num)
    have rC : d + Bv (fun i => if ℓ0 i then 4 / 5 * a i else 8 / 5 * a i)
        (fun i => if ℓ0 i then 8 / 5 * b i else 4 / 5 * b i)
        (fun i => mul_pos (haa i) (hbb i)) < N := by
      have := Bv_dec a b _ _ hab (fun i => mul_pos (haa i) (hbb i)) hm
        (fun i => by split_ifs <;> nlinarith [hab i])
      omega
    obtain ⟨ℓc, hℓc⟩ := IH A h d _ _ haa hbb hh rC
    exact ⟨_, LRun.step A h d a b hm hd ks (fun m => chD (ks m)) m1 hks0 hksS
      (fun m => chD_spec (ks m)) (by rw [← hksS]; exact hm1)
      us (fun m => chU (us m)) m2 hus0 husS (fun m => chU_spec (us m))
      (by rw [← husS]; exact hm2) ℓ0 hℓ0 ℓc hℓc⟩

/-- **Theorem 3.2 (complete).** For every input of Procedure L with positive masses and
`h > 0`, the procedure returns a label vector, and every returned label vector satisfies
the labelling guarantee. -/
theorem theorem32_complete (Mp : DiscMap n) (A : Fin n → ℤ) (h d : ℕ) (a b : Fin n → ℚ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hh : 0 < h) :
    (∃ ℓ, LRun Mp A h d a b ℓ) ∧
    ∀ ℓ, LRun Mp A h d a b ℓ → Guar Mp A ((h : ℤ) * 2 ^ d) a b ℓ :=
  ⟨exists_run Mp _ A h d a b ha hb hh (Nat.lt_succ_self _),
   fun ℓ hrun => theorem32 Mp hrun hh ha hb⟩

end SMPG
