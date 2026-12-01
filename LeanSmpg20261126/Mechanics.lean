import LeanSmpg20261126.Termination

/-!
# Lemmas 3.3 and 3.4: the explicit numbers

* Lemma 3.3: the clipped box iteration started at `u = A + D` stops after at most `nD + 1`
  evaluations of `T` (`lemma33`).
* Lemma 3.4: every child box of a nonbase call lies inside its parent's box, with the
  allowed width representation (`child_boxes`); the width base case (`d < 12`,
  `h ≤ 255`) makes at most `522240 n + 1` evaluations (`width_base_evals`).
  The pass lengths (`≤ 512 n` resp. `≤ 1024 n` changing updates) are
  `down_pass_length` / `up_pass_length`.
-/

open Finset

namespace SMPG

variable {n : ℕ}

/-- Quantitative stabilisation: a decreasing integer vector sequence bounded below by `L`
stops changing after at most `∑ (f 0 - L)` changing steps. -/
theorem stab_dec_le (f : ℕ → Fin n → ℤ) (L : Fin n → ℤ) (hdec : ∀ m, f (m + 1) ≤ f m)
    (hL : ∀ m, L ≤ f m) :
    ∃ m, m ≤ (∑ i, (f 0 i - L i)).toNat ∧ f (m + 1) = f m := by
  by_contra hne
  push_neg at hne
  set N := (∑ i, (f 0 i - L i)).toNat with hN
  let φ : ℕ → ℤ := fun m => ∑ i, (f m i - L i)
  have hstep : ∀ m, m ≤ N → φ (m + 1) < φ m := by
    intro m hm
    have hle : ∀ i, f (m + 1) i ≤ f m i := hdec m
    obtain ⟨i, hi⟩ : ∃ i, f (m + 1) i ≠ f m i := by
      by_contra h; push_neg at h; exact hne m hm (funext h)
    apply sum_lt_sum (fun j _ => by have := hle j; omega)
    exact ⟨i, mem_univ _, by have := hle i; omega⟩
  have hφ0 : ∀ m, 0 ≤ φ m := fun m => sum_nonneg (fun i _ => by
    have h' : L i ≤ f m i := hL m i; omega)
  have hdecr : ∀ m, m ≤ N + 1 → φ m ≤ φ 0 - m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := hstep m (by omega)
      have h2 := ih (by omega)
      push_cast; omega
  have h1 := hdecr (N + 1) le_rfl
  have h2 := hφ0 (N + 1)
  have h3 : φ 0 ≤ (N : ℤ) := by
    show ∑ i, (f 0 i - L i) ≤ _
    rw [hN]; exact Int.self_le_toNat _
  push_cast at h1
  omega

/-- **Lemma 3.3, termination bound.** Started at `u = A + D·1`, the clipped iteration
reaches a fixed point after `k ≤ n D` changing steps, i.e. at most `n D + 1`
evaluations of `T` (including the final unchanged one). -/
theorem width_iter_stops_le (Mp : DiscMap n) (A : Fin n → ℤ) (D : ℕ) :
    ∃ k, k ≤ n * D ∧
      T Mp A (fun i => A i + (D : ℤ)) ((T Mp A (fun i => A i + (D : ℤ)))^[k] (fun i => A i + (D : ℤ)))
        = (T Mp A (fun i => A i + (D : ℤ)))^[k] (fun i => A i + (D : ℤ)) := by
  set u : Fin n → ℤ := fun i => A i + (D : ℤ) with hu
  have hAu : A ≤ u := fun i => by show A i ≤ A i + (D : ℤ); omega
  have hdec : ∀ m, (T Mp A u)^[m + 1] u ≤ (T Mp A u)^[m] u := by
    intro m
    rw [Function.iterate_succ_apply]
    exact (T_mono Mp A u).iterate m (T_le_top Mp A u u)
  obtain ⟨m, hmle, hm⟩ := stab_dec_le (fun m => (T Mp A u)^[m] u) A hdec (fun m => by
    cases m with
    | zero => exact hAu
    | succ m => rw [Function.iterate_succ_apply']; exact T_ge_bot Mp A u _ hAu)
  have hsum : (∑ i, ((T Mp A u)^[0] u i - A i)) = ((n * D : ℕ) : ℤ) := by
    have : ∀ i, (T Mp A u)^[0] u i - A i = (D : ℤ) := fun i => by
      simp [hu]
    rw [sum_congr rfl (fun i _ => this i)]
    simp
  refine ⟨m, ?_, ?_⟩
  · have : (∑ i, ((T Mp A u)^[0] u i - A i)).toNat = n * D := by
      rw [hsum]; exact Int.toNat_natCast _
    exact le_trans hmle (le_of_eq this)
  · have hm' : (T Mp A u)^[m + 1] u = (T Mp A u)^[m] u := hm
    rw [Function.iterate_succ_apply'] at hm'
    exact hm'

/-- **Lemma 3.3 (complete statement).** Comparison, the `nD + 1` evaluation bound, and the
sandwich `y ≤ t* ≤ z` for every subsolution `y` and supersolution `z` of the box
`[A, A + D]`. -/
theorem lemma33 (Mp : DiscMap n) (A : Fin n → ℤ) (D : ℕ) :
    (∀ y z, IsSub Mp A (fun i => A i + (D : ℤ)) y → IsSuper Mp A (fun i => A i + (D : ℤ)) z →
      y ≤ z) ∧
    ∃ k, k + 1 ≤ n * D + 1 ∧
      T Mp A (fun i => A i + (D : ℤ)) ((T Mp A (fun i => A i + (D : ℤ)))^[k] (fun i => A i + (D : ℤ)))
        = (T Mp A (fun i => A i + (D : ℤ)))^[k] (fun i => A i + (D : ℤ)) ∧
      ∀ y z, IsSub Mp A (fun i => A i + (D : ℤ)) y → IsSuper Mp A (fun i => A i + (D : ℤ)) z →
        y ≤ (T Mp A (fun i => A i + (D : ℤ)))^[k] (fun i => A i + (D : ℤ)) ∧
        (T Mp A (fun i => A i + (D : ℤ)))^[k] (fun i => A i + (D : ℤ)) ≤ z := by
  have hAu : A ≤ fun i => A i + (D : ℤ) := fun i => by show A i ≤ A i + (D : ℤ); omega
  refine ⟨fun y z hy hz => comparison Mp hy hz, ?_⟩
  obtain ⟨k, hk, hfix⟩ := width_iter_stops_le Mp A D
  exact ⟨k, by omega, hfix, fun y z hy hz => box_iteration Mp hAu k hfix hy hz⟩

/-- **Lemma 3.4, width base case.** With `D = h 2^d`, `d < 12`, `h ≤ 255`, the base-case
iteration makes at most `522240 n + 1` evaluations. -/
theorem width_base_evals (Mp : DiscMap n) (A : Fin n → ℤ) (h d : ℕ) (hd : d < 12)
    (hh : h ≤ 255) :
    ∃ k, k + 1 ≤ 522240 * n + 1 ∧
      T Mp A (fun i => A i + ((h * 2 ^ d : ℕ) : ℤ))
        ((T Mp A (fun i => A i + ((h * 2 ^ d : ℕ) : ℤ)))^[k] (fun i => A i + ((h * 2 ^ d : ℕ) : ℤ)))
        = (T Mp A (fun i => A i + ((h * 2 ^ d : ℕ) : ℤ)))^[k]
            (fun i => A i + ((h * 2 ^ d : ℕ) : ℤ)) := by
  obtain ⟨k, hk, hfix⟩ := width_iter_stops_le Mp A (h * 2 ^ d)
  refine ⟨k, ?_, hfix⟩
  have h2 : 2 ^ d ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD : h * 2 ^ d ≤ 522240 := by
    calc h * 2 ^ d ≤ 255 * 2 ^ 11 := Nat.mul_le_mul hh h2
      _ = 522240 := by norm_num
  have : n * (h * 2 ^ d) ≤ n * 522240 := Nat.mul_le_mul_left n hD
  omega

/-- **Lemma 3.4, valid boxes.** In a nonbase call (`d ≥ 12`, `e = h 2^(d-12)`, parent box
`[A, A + 4096 e]`), every pivot child `[k - 16e, k + 16e]` (width `h 2^(d-7)`) and the
provisional child `[k - 1024e, k + 1024e]` (width `h 2^(d-1)`) lie inside the parent box;
in fact inside `[A + D/8, A + 7D/8]`.  The continuation uses the parent box itself. -/
theorem child_boxes (A : Fin n → ℤ) (h d : ℕ) (hd : 12 ≤ d)
    (ks : ℕ → Fin n → ℤ) (ls : ℕ → Fin n → Bool) (m1 : ℕ)
    (hd0 : ks 0 = fun i => A i + 2048 * ((h : ℤ) * 2 ^ (d - 12)))
    (hdstep : ∀ m, ks (m + 1) = downUpdate A ((h : ℤ) * 2 ^ (d - 12)) (ks m) (ls m))
    (us : ℕ → Fin n → ℤ) (vs : ℕ → Fin n → Bool)
    (hu0 : us 0 = ks m1)
    (hustep : ∀ m, us (m + 1) = upUpdate A ((h : ℤ) * 2 ^ (d - 12)) (us m) (vs m))
    (hh : 0 < h) :
    -- widths of the children have the allowed form `h 2^d'`
    ((h : ℤ) * 2 ^ (d - 7) = 32 * ((h : ℤ) * 2 ^ (d - 12)) ∧
      (h : ℤ) * 2 ^ (d - 1) = 2048 * ((h : ℤ) * 2 ^ (d - 12)) ∧
      (h : ℤ) * 2 ^ d = 4096 * ((h : ℤ) * 2 ^ (d - 12))) ∧
    -- downward-pass children
    (∀ m i, A i + 512 * ((h : ℤ) * 2 ^ (d - 12)) ≤ ks m i - 16 * ((h : ℤ) * 2 ^ (d - 12)) ∧
      ks m i + 16 * ((h : ℤ) * 2 ^ (d - 12)) ≤ A i + 3584 * ((h : ℤ) * 2 ^ (d - 12))) ∧
    -- upward-pass children
    (∀ m i, A i + 512 * ((h : ℤ) * 2 ^ (d - 12)) ≤ us m i - 16 * ((h : ℤ) * 2 ^ (d - 12)) ∧
      us m i + 16 * ((h : ℤ) * 2 ^ (d - 12)) ≤ A i + 3584 * ((h : ℤ) * 2 ^ (d - 12))) ∧
    -- provisional children (centered at any upward pivot, in particular the final one)
    (∀ m i, A i + 512 * ((h : ℤ) * 2 ^ (d - 12)) ≤ us m i - 1024 * ((h : ℤ) * 2 ^ (d - 12)) ∧
      us m i + 1024 * ((h : ℤ) * 2 ^ (d - 12)) ≤ A i + 3584 * ((h : ℤ) * 2 ^ (d - 12))) := by
  set e : ℤ := (h : ℤ) * 2 ^ (d - 12) with he_def
  have he : 0 < e := by
    have : (0 : ℤ) < h := by exact_mod_cast hh
    positivity
  have hdr := down_range A e he ks ls hd0 hdstep
  have hur := up_range A e he us vs (fun i => by rw [hu0]; exact (hdr m1 i).1)
    (fun i => by rw [hu0]; exact (hdr m1 i).2) hustep
  refine ⟨⟨?_, ?_, ?_⟩, fun m i => ?_, fun m i => ?_, fun m i => ?_⟩
  · have : d - 7 = (d - 12) + 5 := by omega
    rw [this, pow_add]; ring
  · have : d - 1 = (d - 12) + 11 := by omega
    rw [this, pow_add]; ring
  · have : d = (d - 12) + 12 := by omega
    conv_lhs => rw [this]
    rw [pow_add]; ring
  · obtain ⟨h1, h2⟩ := hdr m i; constructor <;> linarith
  · obtain ⟨h1, h2, -⟩ := hur m i; constructor <;> linarith
  · obtain ⟨h1, h2, -⟩ := hur m i; constructor <;> linarith

end SMPG
