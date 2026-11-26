import LeanSmpg20261126.Sec2Game
import LeanSmpg20261126.Theorem11

/-!
# Theorem 1.1 (correctness), end to end, modulo `G = val`

For a game with integer rewards `|w| ≤ W` and probabilities `qz/Q`, with the paper's constants
`A0 = n!(Q(3+W))^n`, `H = (W+4) A0`, `N = 32 H^2`, `K = 256 (N+1)`, `S = 16 H K`,
`J = S W + N + 1`, the loop of Section 4.2 on the rescaled operator `F(t) = S f_{1/N}(t/S)`,
started from `A = -J·1`, `D = 128·2^{d0}` (`2J ≤ 128·2^{d0}`), terminates, and every run outputs
exactly `{ i : G_i ≥ 0 }`, where `G` is the gain vector of Theorem 2.1 (deterministic part):
`|v_i(u) - G_i| ≤ 2Hu` on `(0, 1/(2H)]`, `|G_i| ≤ W`, `G_i = 0 ∨ |G_i| ≥ 1/A0`.
The only step of the paper not covered is `G_i = val(i)` (Lemmas 2.2–2.3).
-/

open Finset

namespace SMPG

variable {n : ℕ}

namespace Game

theorem abs_le_of_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) (B : ℝ)
    (h : ∀ e ∈ s, |g e| ≤ B) : |s.sup' hs g| ≤ B := by
  obtain ⟨e, he, hm⟩ := exists_mem_eq_sup' hs g
  rw [hm]; exact h e he

theorem abs_le_of_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) (B : ℝ)
    (h : ∀ e ∈ s, |g e| ≤ B) : |s.inf' hs g| ≤ B := by
  obtain ⟨e, he, hm⟩ := exists_mem_eq_inf' hs g
  rw [hm]; exact h e he

/-- fixed points of the discounted operator are bounded by `W` -/
theorem fixed_bound (G : Game n) (W : ℤ) (hw : ∀ i e, |G.w i e| ≤ W) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (v : Fin n → ℝ) (hv : G.f u v = v) : ∀ i, |v i| ≤ W := by
  intro i0
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j => |v j|) ⟨i0, mem_univ _⟩
  set B : ℝ := u * W + (1 - u) * |v i| with hB
  have hedge : ∀ e : Fin (G.deg i), |G.ev u v i e| ≤ B := by
    intro e
    unfold Game.ev
    have h1 : |(G.w i e : ℝ)| ≤ W := by exact_mod_cast hw i e
    have h2 := hi (G.tgt i e) (mem_univ _)
    calc |u * G.w i e + (1 - u) * v (G.tgt i e)|
        ≤ |u * G.w i e| + |(1 - u) * v (G.tgt i e)| := abs_add_le _ _
      _ = u * |(G.w i e : ℝ)| + (1 - u) * |v (G.tgt i e)| := by
          rw [abs_mul, abs_mul, abs_of_pos hu0, abs_of_pos (by linarith : (0 : ℝ) < 1 - u)]
      _ ≤ B := by rw [hB]; gcongr
  have hfi : |G.f u v i| ≤ B := by
    unfold Game.f
    split_ifs with h0 h1
    · exact abs_le_of_sup' _ _ _ _ (fun e _ => hedge e)
    · exact abs_le_of_inf' _ _ _ _ (fun e _ => hedge e)
    · have hk := kind_two G i h0 h1
      have hps : ∑ e, (G.p i e : ℝ) = 1 := by exact_mod_cast G.p_sum i hk
      calc |∑ e, (G.p i e : ℝ) * G.ev u v i e| ≤ ∑ e, |(G.p i e : ℝ) * G.ev u v i e| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ e, (G.p i e : ℝ) * B := by
            apply sum_le_sum; intro e _
            have hp0 : (0 : ℝ) ≤ G.p i e := by exact_mod_cast G.p_nonneg i e
            rw [abs_mul, abs_of_nonneg hp0]
            exact mul_le_mul_of_nonneg_left (hedge e) hp0
        _ = B := by rw [← sum_mul, hps, one_mul]
  rw [hv] at hfi
  have : u * |v i| ≤ u * W := by rw [hB] at hfi; nlinarith
  have h3 : |v i| ≤ W := le_of_mul_le_mul_left this hu0
  exact le_trans (hi i0 (mem_univ _)) h3

/-- **Theorem 1.1 (correctness), end to end modulo `G = val`.** -/
theorem theorem11_full (G : Game n) (hn : 0 < n) (W : ℤ) (hW : 0 ≤ W)
    (hw : ∀ i e, |G.w i e| ≤ W)
    (Q : ℤ) (hQ : 0 < Q) (qz : (i : Fin n) → Fin (G.deg i) → ℤ) (hq0 : ∀ i e, 0 ≤ qz i e)
    (hqsum : ∀ i, G.kind i = 2 → ∑ e, qz i e = Q)
    (hqp : ∀ i e, G.kind i = 2 → (qz i e : ℝ) = Q * (G.p i e : ℝ))
    (d0 : ℕ) :
    let A0 : ℤ := (n.factorial : ℤ) * (Q * (3 + W)) ^ n
    let H : ℤ := (W + 4) * A0
    let N : ℤ := 32 * H ^ 2
    let K : ℤ := 256 * (N + 1)
    let S : ℤ := 16 * H * K
    let J : ℤ := S * W + N + 1
    2 * J ≤ 128 * 2 ^ d0 →
    ∃ (Gv : Fin n → ℝ) (Fop : DiscMap n),
      -- the gain vector of Theorem 2.1 (deterministic part)
      (∀ i, |Gv i| ≤ W) ∧ (∀ i, Gv i = 0 ∨ 1 / (A0 : ℝ) ≤ |Gv i|) ∧
      (∀ u : ℝ, 0 < u → u ≤ 1 / (2 * H) → ∀ v, G.f u v = v → ∀ i, |v i - Gv i| ≤ 2 * H * u) ∧
      -- the operator used by the algorithm
      (∀ t i, Fop.F t i = S * G.f (1 / N) (fun j => t j / S) i) ∧
      -- termination and exact correctness of the decision
      (∃ A' h' d', Shrink Fop K (fun _ => -J) 128 d0 A' h' d') ∧
      ∀ A' h' d', Shrink Fop K (fun _ => -J) 128 d0 A' h' d' →
        ∀ i, (-8 * K ≤ A' i ↔ 0 ≤ Gv i) := by
  intro A0 H N K S J hd0
  have hA0pos : 0 < A0 := by positivity
  have hHpos : 0 < H := by positivity
  have hNpos : 0 < N := by positivity
  have hSpos : 0 < S := by positivity
  have hHR : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hNR : (1 : ℝ) < N := by
    have : (2 : ℤ) ≤ N := by
      have : 1 ≤ H := hHpos
      have : 1 ≤ H ^ 2 := one_le_pow₀ this
      omega
    exact_mod_cast this
  obtain ⟨Gv, hGW, hGgap, hGerr⟩ := thm21_det G hn W hW hw Q hQ qz hq0 hqsum hqp (H : ℝ)
    (le_of_eq (by simp only [H, A0]; push_cast; ring))
  set lam : ℝ := 1 / (N : ℝ) with hlam
  have hl0 : 0 < lam := by positivity
  have hl1 : lam < 1 := by rw [hlam, div_lt_one (by linarith)]; exact hNR
  let Fop := G.scaled lam (S : ℝ) hl0 hl1 (by exact_mod_cast hSpos)
  refine ⟨Gv, Fop, hGW, hGgap, hGerr, fun t i => rfl, ?_⟩
  -- fixed point and the hypotheses of `theorem11_correct`
  obtain ⟨x, hx⟩ := Fop.exists_fixed
  set v : Fin n → ℝ := fun i => x i / S with hv
  have hSR : (0 : ℝ) < S := by exact_mod_cast hSpos
  have hfv : G.f lam v = v := by
    funext i
    have := congrFun hx i
    show G.f lam (fun j => x j / S) i = x i / S
    have e : (Fop.F x) i = S * G.f lam (fun j => x j / S) i := rfl
    rw [e] at this
    field_simp
    linarith
  have hxv : ∀ i, x i = S * v i := fun i => by simp only [hv]; field_simp
  have hγ : Fop.γ = 1 - lam := rfl
  have hγN : Fop.γ * ((N : ℝ) + 1) ≤ N := by
    rw [hγ, hlam]; field_simp; nlinarith
  have hKS : ((256 * (N + 1) : ℤ) : ℝ) = (S : ℝ) / (16 * H) := by
    simp only [S, K]; push_cast; field_simp
  have hlamle : lam ≤ 1 / (2 * (H : ℝ)) := by
    rw [hlam]; apply one_div_le_one_div_of_le (by positivity)
    simp only [N]; push_cast
    have : (1 : ℝ) ≤ H := by exact_mod_cast hHpos
    nlinarith
  have h26 : ∀ i, |v i - Gv i| ≤ 1 / (16 * (H : ℝ)) := by
    intro i
    have := hGerr lam hl0 hlamle v hfv i
    have e : 2 * (H : ℝ) * lam = 1 / (16 * H) := by
      rw [hlam]; simp only [N]; push_cast; field_simp; ring
    linarith
  have hgap : ∀ i, Gv i = 0 ∨ 1 / (H : ℝ) ≤ |Gv i| := by
    intro i
    rcases hGgap i with h | h
    · exact Or.inl h
    · right
      refine le_trans ?_ h
      apply one_div_le_one_div_of_le (by exact_mod_cast hA0pos)
      have : (A0 : ℝ) ≤ H := by
        simp only [H]; push_cast
        have : (0 : ℝ) ≤ W := by exact_mod_cast hW
        have : (1 : ℝ) ≤ A0 := by exact_mod_cast hA0pos
        nlinarith
      exact this
  have hvb := fixed_bound G W hw lam hl0 hl1 v hfv
  have hJ : ∀ i, |x i| + N + 1 ≤ J := by
    intro i
    rw [hxv i, abs_mul, abs_of_pos hSR]
    have := hvb i
    have : (S : ℝ) * |v i| ≤ S * W := mul_le_mul_of_nonneg_left this hSR.le
    simp only [J]; push_cast; linarith
  have := theorem11_correct Fop hn x v Gv hx N hNpos hγN (S : ℝ) (H : ℝ) hSR hHR hKS hxv h26 hgap
    J hJ d0 hd0
  exact this

end Game

end SMPG
