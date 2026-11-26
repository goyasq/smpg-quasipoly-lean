import LeanSmpg20261126.Sec2Game
import LeanSmpg20261126.Pathwise

/-!
# Theorem 2.1, completed in process form: Max can guarantee `G`, Min can guarantee `G`

A *play* of the game is any process `(X_t, r_t)` on a probability space with a filtration
such that: `X_t` is `ℱ_t`-measurable, `r_t` is `ℱ_{t+1}`-measurable, each step follows some
edge of the current vertex (`X_{t+1} = tgt e`, `r_t = w e`), and at chance vertices the next
edge is drawn from `p` given the past (for every test function `g`,
`E[1_{chance}(X_t) g(X_t, X_{t+1}, r_t) | ℱ_t] = 1_{chance}(X_t) ∑_e p_e g(X_t, tgt e, w e)`).
Player moves are otherwise unrestricted, so this covers every behavioural (history-dependent,
randomised) strategy profile.

With the pure positional choice `σ` of Theorem 2.1:
* if Max follows `σ`, then a.s. `liminf T⁻¹ ∑ r_t ≥ G_∞` and `E G_∞ ≥ E G(X_0)`;
* if Min follows `σ`, then a.s. `limsup T⁻¹ ∑ r_t ≤ -L'_∞` and `E G(X_0) ≥ -E L'_∞`,
  where `L'` is the limit of `-G(X_t)`.
Starting from a fixed vertex `i` (`X_0 = i`), this is (2.5): Max guarantees `G_i` and Min
guarantees `G_i`, i.e. `val(i) = G_i`.
-/

open MeasureTheory Filter Topology Finset

namespace SMPG

variable {n : ℕ}

namespace Game

/-- a play of the game -/
structure Play (G : Game n) {Ω : Type} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) (X : ℕ → Ω → Fin n) (r : ℕ → Ω → ℝ) : Prop where
  measX : ∀ t, Measurable[ℱ t] (X t)
  measr : ∀ t, StronglyMeasurable[ℱ (t + 1)] (r t)
  step : ∀ t ω, ∃ e : Fin (G.deg (X t ω)), X (t + 1) ω = G.tgt (X t ω) e ∧ r t ω = G.w (X t ω) e
  chance : ∀ t (g : Fin n → Fin n → ℝ → ℝ),
    μ[fun ω => if G.kind (X t ω) = 2 then g (X t ω) (X (t + 1) ω) (r t ω) else 0 | ℱ t] =ᵐ[μ]
      fun ω => if G.kind (X t ω) = 2 then
        ∑ e, (G.p (X t ω) e : ℝ) * g (X t ω) (G.tgt (X t ω) e) (G.w (X t ω) e) else 0

/-- **Theorem 2.1 (complete, process form).** -/
theorem value_eq_G (G : Game n) (hn : 0 < n) (W : ℤ) (hW : 0 ≤ W) (hw : ∀ i e, |G.w i e| ≤ W)
    (Q : ℤ) (hQ : 0 < Q) (qz : (i : Fin n) → Fin (G.deg i) → ℤ) (hq0 : ∀ i e, 0 ≤ qz i e)
    (hqsum : ∀ i, G.kind i = 2 → ∑ e, qz i e = Q)
    (hqp : ∀ i e, G.kind i = 2 → (qz i e : ℝ) = Q * (G.p i e : ℝ))
    (H : ℝ) (hH : ((W : ℝ) + 4) * ((n.factorial : ℤ) * (Q * (3 + W)) ^ n : ℤ) ≤ H) :
    ∃ (σ : (i : Fin n) → Fin (G.deg i)) (Gv : Fin n → ℝ),
      (∀ i, |Gv i| ≤ W) ∧
      (∀ i, Gv i = 0 ∨ 1 / (((n.factorial : ℤ) * (Q * (3 + W)) ^ n : ℤ) : ℝ) ≤ |Gv i|) ∧
      (∀ u : ℝ, 0 < u → u ≤ 1 / (2 * H) → ∀ v, G.f u v = v → ∀ i, |v i - Gv i| ≤ 2 * H * u) ∧
      -- Max following σ guarantees G
      (∀ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ℱ : Filtration ℕ m0) (X : ℕ → Ω → Fin n) (r : ℕ → Ω → ℝ), G.Play μ ℱ X r →
        (∀ t ω, G.kind (X t ω) = 0 →
          X (t + 1) ω = G.tgt (X t ω) (σ _) ∧ r t ω = G.w (X t ω) (σ _)) →
        (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
          ℱ.limitProcess (fun t ω => Gv (X t ω)) μ ω - ε ≤ (T : ℝ)⁻¹ * ∑ t ∈ range T, r t ω) ∧
        ∫ ω, Gv (X 0 ω) ∂μ ≤ ∫ ω, ℱ.limitProcess (fun t ω => Gv (X t ω)) μ ω ∂μ) ∧
      -- Min following σ guarantees G
      (∀ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ℱ : Filtration ℕ m0) (X : ℕ → Ω → Fin n) (r : ℕ → Ω → ℝ), G.Play μ ℱ X r →
        (∀ t ω, G.kind (X t ω) = 1 →
          X (t + 1) ω = G.tgt (X t ω) (σ _) ∧ r t ω = G.w (X t ω) (σ _)) →
        (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
          (T : ℝ)⁻¹ * ∑ t ∈ range T, r t ω ≤
            -ℱ.limitProcess (fun t ω => -Gv (X t ω)) μ ω + ε) ∧
        -∫ ω, ℱ.limitProcess (fun t ω => -Gv (X t ω)) μ ω ∂μ ≤ ∫ ω, Gv (X 0 ω) ∂μ) := by
  obtain ⟨σ, Gv, ψv, hGW, hgap, herr, h213, h214, h215min, h215max⟩ :=
    thm21_ext G hn W hW hw Q hQ qz hq0 hqsum hqp H hH
  have hrb : ∀ {Ω : Type} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
      {X : ℕ → Ω → Fin n} {r : ℕ → Ω → ℝ}, G.Play μ ℱ X r → ∀ t ω, |r t ω| ≤ W := by
    intro Ω m0 μ ℱ X r hp t ω
    obtain ⟨e, -, hre⟩ := hp.step t ω
    rw [hre]; exact_mod_cast hw _ e
  have hps : ∀ i, G.kind i = 2 → ∑ e, (G.p i e : ℝ) = 1 := fun i hk => by
    exact_mod_cast G.p_sum i hk
  refine ⟨σ, Gv, hGW, hgap, herr, ?_, ?_⟩
  · -- Max side
    intro Ω m0 μ _ ℱ X r hp hmax
    set ch : Fin n → Bool := fun i => decide (G.kind i = 2) with hch
    have hconv : ∀ (t : ℕ) (g : Ω → ℝ), (fun ω => if ch (X t ω) then g ω else 0) =
        fun ω => if G.kind (X t ω) = 2 then g ω else 0 := by
      intro t g; funext ω; simp [hch]
    apply pathwise_guarantee ℱ X r Gv ψv ch W hp.measX hp.measr (hrb hp)
    · intro t ω hc
      have hk2 : G.kind (X t ω) ≠ 2 := by simpa [hch] using hc
      by_cases hk0 : G.kind (X t ω) = 0
      · obtain ⟨hx, hr⟩ := hmax t ω hk0
        obtain ⟨hG, hψ⟩ := h213 (X t ω) hk2
        rw [hx, hr]
        exact ⟨by linarith, fun _ => by linarith⟩
      · have hk1 : G.kind (X t ω) = 1 := by
          have := kind_two G (X t ω); by_contra h; exact hk2 (this hk0 h)
        obtain ⟨e, hx, hr⟩ := hp.step t ω
        obtain ⟨h1, h2⟩ := h215min (X t ω) hk1 e
        rw [hx, hr]
        refine ⟨by linarith, fun heq => ?_⟩
        have := h2 heq.symm
        linarith
    · intro t
      rw [hconv t (fun ω => Gv (X (t + 1) ω) - Gv (X t ω))]
      refine (hp.chance t (fun i j _ => Gv j - Gv i)).trans (Eventually.of_forall (fun ω => ?_))
      simp only [Pi.zero_apply]
      split_ifs with hk
      · obtain ⟨hG, -⟩ := h214 (X t ω) hk
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hps _ hk, one_mul]
        linarith
      · rfl
    · intro t
      rw [hconv t (fun ω => r t ω + ψv (X (t + 1) ω) - ψv (X t ω) - Gv (X t ω))]
      refine (hp.chance t (fun i j ρ => ρ + ψv j - ψv i - Gv i)).trans
        (Eventually.of_forall (fun ω => ?_))
      simp only [Pi.zero_apply]
      split_ifs with hk
      · obtain ⟨hG, hψ⟩ := h214 (X t ω) hk
        have : ∑ e, (G.p (X t ω) e : ℝ) * ((G.w (X t ω) e : ℝ) + ψv (G.tgt (X t ω) e) -
            ψv (X t ω) - Gv (X t ω)) =
            ∑ e, (G.p (X t ω) e : ℝ) * ((G.w (X t ω) e : ℝ) + ψv (G.tgt (X t ω) e) -
              Gv (G.tgt (X t ω) e)) + ∑ e, (G.p (X t ω) e : ℝ) * Gv (G.tgt (X t ω) e) -
            (ψv (X t ω) + Gv (X t ω)) * ∑ e, (G.p (X t ω) e : ℝ) := by
          rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
          apply sum_congr rfl; intro e _; ring
        rw [this, hps _ hk, ← hψ, ← hG]; ring
      · rfl
  · -- Min side: apply the same argument to -r, -G, -ψ
    intro Ω m0 μ _ ℱ X r hp hmin
    set ch : Fin n → Bool := fun i => decide (G.kind i = 2) with hch
    have hconv : ∀ (t : ℕ) (g : Ω → ℝ), (fun ω => if ch (X t ω) then g ω else 0) =
        fun ω => if G.kind (X t ω) = 2 then g ω else 0 := by
      intro t g; funext ω; simp [hch]
    have key := pathwise_guarantee ℱ X (fun t ω => -r t ω) (fun i => -Gv i) (fun i => -ψv i) ch W
      hp.measX (fun t => (hp.measr t).neg) (fun t ω => by rw [abs_neg]; exact hrb hp t ω)
      (by
        intro t ω hc
        have hk2 : G.kind (X t ω) ≠ 2 := by simpa [hch] using hc
        by_cases hk1 : G.kind (X t ω) = 1
        · obtain ⟨hx, hr⟩ := hmin t ω hk1
          obtain ⟨hG, hψ⟩ := h213 (X t ω) hk2
          rw [hx, hr]
          exact ⟨by linarith, fun _ => by linarith⟩
        · have hk0 : G.kind (X t ω) = 0 := by
            by_contra h; exact hk2 (kind_two G (X t ω) h hk1)
          obtain ⟨e, hx, hr⟩ := hp.step t ω
          obtain ⟨h1, h2⟩ := h215max (X t ω) hk0 e
          rw [hx, hr]
          refine ⟨by linarith, fun heq => ?_⟩
          have heq' : Gv (X t ω) = Gv (G.tgt (X t ω) e) := by linarith
          have := h2 heq'
          linarith)
      (by
        intro t
        rw [hconv t (fun ω => -Gv (X (t + 1) ω) - -Gv (X t ω))]
        refine (hp.chance t (fun i j _ => -Gv j - -Gv i)).trans (Eventually.of_forall (fun ω => ?_))
        simp only [Pi.zero_apply]
        split_ifs with hk
        · obtain ⟨hG, -⟩ := h214 (X t ω) hk
          have : ∑ e, (G.p (X t ω) e : ℝ) * (-Gv (G.tgt (X t ω) e) - -Gv (X t ω)) =
              Gv (X t ω) * ∑ e, (G.p (X t ω) e : ℝ) - ∑ e, (G.p (X t ω) e : ℝ) * Gv (G.tgt (X t ω) e) := by
            rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro e _; ring
          rw [this, hps _ hk, ← hG]; ring
        · rfl)
      (by
        intro t
        rw [hconv t (fun ω => -r t ω + -ψv (X (t + 1) ω) - -ψv (X t ω) - -Gv (X t ω))]
        refine (hp.chance t (fun i j ρ => -ρ + -ψv j - -ψv i - -Gv i)).trans
          (Eventually.of_forall (fun ω => ?_))
        simp only [Pi.zero_apply]
        split_ifs with hk
        · obtain ⟨hG, hψ⟩ := h214 (X t ω) hk
          have : ∑ e, (G.p (X t ω) e : ℝ) * (-(G.w (X t ω) e : ℝ) + -ψv (G.tgt (X t ω) e) -
              -ψv (X t ω) - -Gv (X t ω)) =
              (ψv (X t ω) + Gv (X t ω)) * ∑ e, (G.p (X t ω) e : ℝ) -
              (∑ e, (G.p (X t ω) e : ℝ) * ((G.w (X t ω) e : ℝ) + ψv (G.tgt (X t ω) e) -
                Gv (G.tgt (X t ω) e)) + ∑ e, (G.p (X t ω) e : ℝ) * Gv (G.tgt (X t ω) e)) := by
            rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
            apply sum_congr rfl; intro e _; ring
          rw [this, hps _ hk, ← hψ, ← hG]; ring
        · rfl)
    obtain ⟨k1, k2⟩ := key
    refine ⟨?_, ?_⟩
    · filter_upwards [k1] with ω hω ε hε
      filter_upwards [hω ε hε] with T hT
      have : (T : ℝ)⁻¹ * ∑ t ∈ range T, -r t ω = -((T : ℝ)⁻¹ * ∑ t ∈ range T, r t ω) := by
        rw [sum_neg_distrib, mul_neg]
      rw [this] at hT
      linarith
    · have : ∫ ω, -Gv (X 0 ω) ∂μ = -∫ ω, Gv (X 0 ω) ∂μ := integral_neg _
      rw [this] at k2
      linarith

end Game

end SMPG
