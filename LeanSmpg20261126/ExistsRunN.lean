import LeanSmpg20261126.CallCount
import LeanSmpg20261126.Termination
import LeanSmpg20261126.TotalCalls

/-!
# Counted runs exist

`exists_run` shows that Procedure L always returns. Here the same induction is redone for the
counted version `LRunN`, in which every pivot pass stops at its *first* unchanged update (found
with `Nat.find`). So the call bound `LRunN.calls` is about runs that really exist, not an empty
statement. The same is then done for the counted shrinking loop `ShrinkN`.
-/

open Finset

namespace SMPG

variable {n : ℕ}

theorem exists_runN (Mp : DiscMap n) :
    ∀ N : ℕ, ∀ (A : Fin n → ℤ) (h d : ℕ) (a b : Fin n → ℚ) (ha : ∀ i, 0 < a i)
      (hb : ∀ i, 0 < b i), 0 < h →
      d + Bv a b (fun i => mul_pos (ha i) (hb i)) < N → ∃ ℓ c, LRunN Mp A h d a b ℓ c := by
  classical
  intro N
  induction N with
  | zero => intro A h d a b ha hb _ hN; omega
  | succ N IH =>
    intro A h d a b ha hb hh hN
    by_cases hm : ∀ i, 1 < a i * b i
    · exact ⟨_, _, LRunN.massBase A h d a b hm⟩
    by_cases hd : d < 12
    · obtain ⟨k, hk⟩ := width_iter_stops Mp A (fun i => A i + (h : ℤ) * 2 ^ d)
        (fun i => by show A i ≤ A i + (h : ℤ) * 2 ^ d; have : (0 : ℤ) ≤ (h : ℤ) * 2 ^ d := by positivity
                     omega)
      exact ⟨_, _, LRunN.widthBase A h d a b hm hd k hk⟩
    push_neg at hd
    set e : ℤ := (h : ℤ) * 2 ^ (d - 12) with he_def
    have he : 0 < e := by
      have : (0 : ℤ) < h := by exact_mod_cast hh
      positivity
    have hab := fun i => mul_pos (ha i) (hb i)
    have hb43 := pos_four_thirds hb
    have ha43 := pos_four_thirds ha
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
    obtain ⟨chD, chD_spec⟩ : ∃ chD : (Fin n → ℤ) → (Fin n → Bool) × ℕ, ∀ k,
        LRunN Mp (fun i => k i - 16 * e) h (d - 7) a (fun i => 4 / 3 * b i) (chD k).1 (chD k).2 :=
      ⟨fun k => (Classical.choose
          (IH (fun i => k i - 16 * e) h (d - 7) a (fun i => 4 / 3 * b i) ha hb43 hh rD),
          Classical.choose (Classical.choose_spec
          (IH (fun i => k i - 16 * e) h (d - 7) a (fun i => 4 / 3 * b i) ha hb43 hh rD))),
        fun k => Classical.choose_spec (Classical.choose_spec
          (IH (fun i => k i - 16 * e) h (d - 7) a (fun i => 4 / 3 * b i) ha hb43 hh rD))⟩
    obtain ⟨ks, hks0, hksS⟩ : ∃ ks : ℕ → Fin n → ℤ, ks 0 = (fun i => A i + 2048 * e) ∧
        ∀ m, ks (m + 1) = downUpdate A e (ks m) (chD (ks m)).1 :=
      ⟨fun m => Nat.rec (fun i => A i + 2048 * e) (fun _ k => downUpdate A e k (chD k).1) m,
        rfl, fun m => rfl⟩
    have hdr := down_range A e he ks (fun m => (chD (ks m)).1) hks0 hksS
    have hexD : ∃ m, ks (m + 1) = ks m := stab_dec ks (fun i => A i + 2048 * e - 512 * e)
      (fun m i => by
        have h1 : A i + 2048 * e - 512 * e ≤ ks m i := (hdr m i).1
        show ks (m + 1) i ≤ ks m i
        rw [hksS m]; unfold downUpdate
        split_ifs
        · exact le_refl _
        · exact max_le h1 (by omega))
      (fun m i => (hdr m i).1)
    set m1 := Nat.find hexD with hm1def
    have hm1 : ks (m1 + 1) = ks m1 := Nat.find_spec hexD
    have hfirst1 : ∀ m < m1, ks (m + 1) ≠ ks m := fun m hm => Nat.find_min hexD hm
    -- upward pass
    obtain ⟨chU, chU_spec⟩ : ∃ chU : (Fin n → ℤ) → (Fin n → Bool) × ℕ, ∀ k,
        LRunN Mp (fun i => k i - 16 * e) h (d - 7) (fun i => 4 / 3 * a i) b (chU k).1 (chU k).2 :=
      ⟨fun k => (Classical.choose
          (IH (fun i => k i - 16 * e) h (d - 7) (fun i => 4 / 3 * a i) b ha43 hb hh rU),
          Classical.choose (Classical.choose_spec
          (IH (fun i => k i - 16 * e) h (d - 7) (fun i => 4 / 3 * a i) b ha43 hb hh rU))),
        fun k => Classical.choose_spec (Classical.choose_spec
          (IH (fun i => k i - 16 * e) h (d - 7) (fun i => 4 / 3 * a i) b ha43 hb hh rU))⟩
    obtain ⟨us, hus0, husS⟩ : ∃ us : ℕ → Fin n → ℤ, us 0 = ks m1 ∧
        ∀ m, us (m + 1) = upUpdate A e (us m) (chU (us m)).1 :=
      ⟨fun m => Nat.rec (ks m1) (fun _ k => upUpdate A e k (chU k).1) m, rfl, fun m => rfl⟩
    have hur := up_range A e he us (fun m => (chU (us m)).1)
      (fun i => by rw [hus0]; exact (hdr m1 i).1) (fun i => by rw [hus0]; exact (hdr m1 i).2) husS
    have hexU : ∃ m, us (m + 1) = us m := stab_inc us (fun i => A i + 2048 * e + 512 * e)
      (fun m i => by
        have h2 : us m i ≤ A i + 2048 * e + 512 * e := (hur m i).2.1
        show us m i ≤ us (m + 1) i
        rw [husS m]; unfold upUpdate
        split_ifs
        · exact le_min h2 (by omega)
        · exact le_refl _)
      (fun m i => (hur m i).2.1)
    set m2 := Nat.find hexU with hm2def
    have hm2 : us (m2 + 1) = us m2 := Nat.find_spec hexU
    have hfirst2 : ∀ m < m2, us (m + 1) ≠ us m := fun m hm => Nat.find_min hexU hm
    -- provisional call
    obtain ⟨ℓ0, cp, hℓ0⟩ := IH (fun i => us m2 i - 1024 * e) h (d - 1) a b ha hb hh rP
    -- continuation
    have haa := pos_rew ha ℓ0 (4 / 5) (8 / 5) (by norm_num) (by norm_num)
    have hbb := pos_rew hb ℓ0 (8 / 5) (4 / 5) (by norm_num) (by norm_num)
    have rC : d + Bv (fun i => if ℓ0 i then 4 / 5 * a i else 8 / 5 * a i)
        (fun i => if ℓ0 i then 8 / 5 * b i else 4 / 5 * b i)
        (fun i => mul_pos (haa i) (hbb i)) < N := by
      have := Bv_dec a b _ _ hab (fun i => mul_pos (haa i) (hbb i)) hm
        (fun i => by split_ifs <;> nlinarith [hab i])
      omega
    obtain ⟨ℓc, cc, hℓc⟩ := IH A h d _ _ haa hbb hh rC
    exact ⟨_, _, LRunN.step A h d a b hm hd ks (fun m => (chD (ks m)).1) m1
      (fun m => (chD (ks m)).2) hks0 hksS
      (fun m => chD_spec (ks m)) (by rw [← hksS]; exact hm1) hfirst1
      us (fun m => (chU (us m)).1) m2 (fun m => (chU (us m)).2) hus0 husS
      (fun m => chU_spec (us m)) (by rw [← husS]; exact hm2) hfirst2 ℓ0 cp hℓ0 ℓc cc hℓc⟩

/-- Every call of Procedure L with positive masses and `h > 0` has a counted run. -/
theorem exists_runN' (Mp : DiscMap n) (A : Fin n → ℤ) (h d : ℕ) (a b : Fin n → ℚ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hh : 0 < h) :
    ∃ ℓ c, LRunN Mp A h d a b ℓ c :=
  exists_runN Mp _ A h d a b ha hb hh (Nat.lt_succ_self _)

/-- The counted shrinking loop also always exists (same induction as `shrink_exists`). -/
theorem shrinkN_exists (Mp : DiscMap n) (hn : 0 < n) (K : ℤ) (hK256 : 256 ≤ K) :
    ∀ (W : ℕ) (A : Fin n → ℤ) (h d : ℕ), 128 ≤ h → h ≤ 255 → (h : ℤ) * 2 ^ d < W →
      ∃ A' h' d' tot, ShrinkN Mp K A h d A' h' d' tot := by
  intro W
  induction W with
  | zero =>
    intro A h d _ _ hW
    have : (0 : ℤ) ≤ (h : ℤ) * 2 ^ d := by positivity
    push_cast at hW
    omega
  | succ W IH =>
    intro A h d hh1 hh2 hW
    by_cases hK : (h : ℤ) * 2 ^ d ≤ K
    · exact ⟨A, h, d, 0, ShrinkN.done A h d hK⟩
    push_neg at hK
    have hd : 128 < h ∨ 1 ≤ d := by
      by_contra hc; push_neg at hc
      have : d = 0 := by omega
      subst this; simp at hK; omega
    obtain ⟨hδ0, hδD, hn1, hn2⟩ := width_drop h d hh1 hh2 hd
    have hnpos : (0 : ℚ) < 1 / (n : ℚ) := by positivity
    obtain ⟨ℓ, c, hℓ⟩ := exists_runN' Mp A h d _ _ (fun _ => hnpos) (fun _ => hnpos) (by omega)
    obtain ⟨A', h', d', tot, hs⟩ := IH _ (nextH h) (nextD h d) hn1 hn2 (by push_cast at hW ⊢; omega)
    exact ⟨A', h', d', c + tot, ShrinkN.step A h d ℓ c A' h' d' tot hK hℓ hs⟩

/-- **Call count of the whole algorithm, for runs that exist.** From the start of Section 4
(`h = 128`, depth `d₀`) a counted run exists, and every counted run makes at most
`128 d₀ · (d₀+1)(1 + (d₀+1)(1536 n + 3))^{6 (log₂ n + 1)}` calls of Procedure L. -/
theorem total_calls_exists (Mp : DiscMap n) (hn : 0 < n) (K : ℤ) (hK256 : 256 ≤ K)
    (A : Fin n → ℤ) (d0 : ℕ) :
    (∃ A' h' d' tot, ShrinkN Mp K A 128 d0 A' h' d' tot) ∧
    ∀ A' h' d' tot, ShrinkN Mp K A 128 d0 A' h' d' tot →
      tot ≤ 128 * d0 * callF (1536 * n + 3) d0 (6 * (Nat.log 2 n + 1)) := by
  refine ⟨shrinkN_exists Mp hn K hK256 (128 * 2 ^ d0 + 1) A 128 d0 (le_refl _)
    (by norm_num) (by push_cast; omega), ?_⟩
  intro A' h' d' tot hs
  have := ShrinkN.total_calls Mp hn K hK256 hs (le_refl _) (by norm_num)
  simpa using this

end SMPG
