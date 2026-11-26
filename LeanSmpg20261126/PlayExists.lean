import LeanSmpg20261126.Value2

/-!
# Plays exist (non-vacuity): the Markov chain of a positional strategy pair

For a positional choice `σ` (used by both players) and a start vertex `i₀`, the Ionescu–Tulcea
theorem (`ProbabilityTheory.Kernel.traj`) gives a probability measure on trajectories
`ω : ℕ → Fin n × ℤ` (current vertex, reward of the edge just taken). The coordinate process is a
`Play2` that starts at `i₀` a.s. and in which both players follow `σ` a.s.
-/

open MeasureTheory Filter Topology Finset ProbabilityTheory

namespace SMPG

variable {n : ℕ}

namespace Game

/-- state: (vertex, last reward) -/
abbrev St (n : ℕ) := Fin n × ℤ

/-- one-step law from state `s` under the positional choice `σ` -/
noncomputable def nextM (G : Game n) (σ : (i : Fin n) → Fin (G.deg i)) (s : St n) : Measure (St n) :=
  if G.kind s.1 = 2 then
    ∑ e, ENNReal.ofReal (G.p s.1 e : ℝ) • Measure.dirac (G.tgt s.1 e, G.w s.1 e)
  else Measure.dirac (G.tgt s.1 (σ s.1), G.w s.1 (σ s.1))

theorem nextM_prob (G : Game n) (σ : (i : Fin n) → Fin (G.deg i)) (s : St n) :
    IsProbabilityMeasure (G.nextM σ s) := by
  unfold nextM
  split_ifs with hk
  · constructor
    simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => by exact_mod_cast G.p_nonneg s.1 e)]
    have : ∑ e, (G.p s.1 e : ℝ) = 1 := by exact_mod_cast G.p_sum s.1 hk
    rw [this, ENNReal.ofReal_one]
  · infer_instance

/-- integral of a function against the one-step law -/
theorem integral_nextM (G : Game n) (σ : (i : Fin n) → Fin (G.deg i)) (s : St n)
    (f : St n → ℝ) :
    ∫ s', f s' ∂(G.nextM σ s) = if G.kind s.1 = 2 then
      ∑ e, (G.p s.1 e : ℝ) * f (G.tgt s.1 e, G.w s.1 e) else f (G.tgt s.1 (σ s.1), G.w s.1 (σ s.1)) := by
  unfold nextM
  split_ifs with hk
  · rw [integral_finsetSum_measure]
    · apply sum_congr rfl; intro e _
      rw [integral_smul_measure, integral_dirac, smul_eq_mul,
        ENNReal.toReal_ofReal (by exact_mod_cast G.p_nonneg s.1 e)]
    · intro e _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · rw [integral_dirac]

/-- the kernels for Ionescu–Tulcea -/
noncomputable def kern (G : Game n) (σ : (i : Fin n) → Fin (G.deg i)) (t : ℕ) :
    Kernel (Π i : Iic t, St n) (St n) where
  toFun := fun x => G.nextM σ (x ⟨t, mem_Iic.2 le_rfl⟩)
  measurable' := measurable_of_countable _

instance kern_markov (G : Game n) (σ : (i : Fin n) → Fin (G.deg i)) (t : ℕ) :
    IsMarkovKernel (G.kern σ t) :=
  ⟨fun x => G.nextM_prob σ _⟩

/-- **two-step lemma**: under `traj κ t x'`, `g(y_t, y_{t+1})` integrates as `g(x'_t, ·)`
against the kernel. -/
theorem integral_traj_two (G : Game n) (σ : (i : Fin n) → Fin (G.deg i)) (t : ℕ)
    (x' : Π i : Iic t, St n) (g : St n → St n → ℝ) :
    ∫ y : (ℕ → St n), g (y t) (y (t + 1)) ∂(Kernel.traj (G.kern σ) t x') =
      ∫ s, g (x' ⟨t, mem_Iic.2 le_rfl⟩) s ∂(G.nextM σ (x' ⟨t, mem_Iic.2 le_rfl⟩)) := by
  have hupd := Kernel.traj_map_updateFinset (X := fun _ => St n) (κ := G.kern σ) x'
  have hmeas_upd : Measurable (fun y : (ℕ → St n) => Function.updateFinset y (Iic t) x') :=
    measurable_updateFinset_left (X := fun _ => St n)
  have hgm : Measurable (fun y : (ℕ → St n) => g (y t) (y (t + 1))) :=
    (measurable_of_countable (fun p : St n × St n => g p.1 p.2)).comp
      ((measurable_pi_apply (X := fun _ => St n) t).prodMk (measurable_pi_apply (X := fun _ => St n) (t + 1)))
  conv_lhs => rw [← hupd]
  rw [integral_map hmeas_upd.aemeasurable hgm.aestronglyMeasurable]
  have e1 : ∀ y : (ℕ → St n), Function.updateFinset y (Iic t) x' t = x' ⟨t, mem_Iic.2 le_rfl⟩ := by
    intro y; simp [Function.updateFinset]
  have e2 : ∀ y : (ℕ → St n), Function.updateFinset y (Iic t) x' (t + 1) = y (t + 1) := by
    intro y; simp [Function.updateFinset]
  simp_rw [e1, e2]
  have hmap := Kernel.map_traj_succ_self (X := fun _ => St n) (κ := G.kern σ) (a := t)
  have hm1 : Measurable (fun y : (ℕ → St n) => y (t + 1)) := measurable_pi_apply (X := fun _ => St n) (t + 1)
  have hgm2 : Measurable (fun s : St n => g (x' ⟨t, mem_Iic.2 le_rfl⟩) s) := measurable_of_countable _
  have h3 : ∫ y : (ℕ → St n), g (x' ⟨t, mem_Iic.2 le_rfl⟩) (y (t + 1)) ∂(Kernel.traj (G.kern σ) t x') =
      ∫ s : St n, g (x' ⟨t, mem_Iic.2 le_rfl⟩) s
        ∂(((Kernel.traj (G.kern σ) t).map (fun y : (ℕ → St n) => y (t + 1))) x') := by
    rw [Kernel.map_apply _ hm1, integral_map hm1.aemeasurable hgm2.aestronglyMeasurable]
  rw [h3, hmap]
  rfl

/-- clamping of rewards to `[-W, W]` (a.s. the identity) -/
def cz (W z : ℤ) : ℤ := max (-W) (min W z)

theorem cz_mem (W z : ℤ) (hW : 0 ≤ W) : cz W z ∈ Finset.Icc (-W) W := by
  simp only [cz, Finset.mem_Icc]; constructor <;> omega

theorem cz_eq (W z : ℤ) (h : |z| ≤ W) : cz W z = z := by
  simp only [cz]; rw [abs_le] at h; omega

/-- conditional expectation of a bounded function of two consecutive states -/
theorem condExp_two (G : Game n) (σ : (i : Fin n) → Fin (G.deg i)) (x0 : Π i : Iic 0, St n)
    (t : ℕ) (f : St n → St n → ℝ) (B : ℝ) (hb : ∀ s s', |f s s'| ≤ B) :
    (Kernel.traj (G.kern σ) 0 x0)[fun ω : (ℕ → St n) => f (ω t) (ω (t + 1)) |
        Filtration.piLE (X := fun _ => St n) t] =ᵐ[Kernel.traj (G.kern σ) 0 x0]
      fun ω => ∫ s, f (ω t) s ∂(G.nextM σ (ω t)) := by
  have hfm : Measurable (fun ω : (ℕ → St n) => f (ω t) (ω (t + 1))) :=
    (measurable_of_countable (fun p : St n × St n => f p.1 p.2)).comp
      ((measurable_pi_apply (X := fun _ => St n) t).prodMk (measurable_pi_apply (X := fun _ => St n) (t + 1)))
  have hint : Integrable (fun ω : (ℕ → St n) => f (ω t) (ω (t + 1))) (Kernel.traj (G.kern σ) 0 x0) :=
    Integrable.of_bound hfm.aestronglyMeasurable B
      (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hb _ _))
  filter_upwards [Kernel.condExp_traj (X := fun _ => St n) (κ := G.kern σ) (Nat.zero_le t) hint]
    with ω hω
  rw [hω, integral_traj_two]
  rfl

end Game

namespace Game

/-- **Plays exist.** The coordinate process of the Ionescu–Tulcea measure of the positional
choice `σ` is a `Play2` starting at `i₀` in which both players follow `σ`. -/
theorem play_exists (G : Game n) (W : ℤ) (hW : 0 ≤ W) (hw : ∀ i e, |G.w i e| ≤ W)
    (σ : (i : Fin n) → Fin (G.deg i)) (i0 : Fin n) :
    G.Play2 (Kernel.traj (G.kern σ) 0 (fun _ => ((i0, 0) : St n)))
      (Filtration.piLE (X := fun _ => St n)) (fun t (ω : ℕ → St n) => (ω t).1)
      (fun t (ω : ℕ → St n) => ((cz W (ω (t + 1)).2 : ℤ) : ℝ)) ∧
    (∀ t (ω : ℕ → St n), |((cz W (ω (t + 1)).2 : ℤ) : ℝ)| ≤ W) ∧
    (∀ᵐ (ω : ℕ → St n) ∂(Kernel.traj (G.kern σ) 0 (fun _ => ((i0, 0) : St n))), (ω 0).1 = i0) ∧
    (∀ᵐ (ω : ℕ → St n) ∂(Kernel.traj (G.kern σ) 0 (fun _ => ((i0, 0) : St n))), ∀ t, G.kind (ω t).1 ≠ 2 →
      (ω (t + 1)).1 = G.tgt (ω t).1 (σ _) ∧
      ((cz W (ω (t + 1)).2 : ℤ) : ℝ) = G.w (ω t).1 (σ _)) := by
  set x0 : Π i : Iic 0, St n := fun _ => ((i0, 0) : St n) with hx0
  set μ : Measure (ℕ → St n) := Kernel.traj (G.kern σ) 0 x0 with hμ
  -- measurability of coordinate functionals
  have mcoord : ∀ (t : ℕ) {β : Type} [MeasurableSpace β] [MeasurableSingletonClass β] (h : St n → β),
      Measurable[Filtration.piLE (X := fun _ => St n) t] (fun ω : (ℕ → St n) => h (ω t)) := by
    intro t β _ _ h
    have e : (fun ω : (ℕ → St n) => h (ω t)) =
        (fun x : (Π i : Iic t, St n) => h (x ⟨t, mem_Iic.2 le_rfl⟩)) ∘ Preorder.frestrictLe t := by
      funext ω; rfl
    rw [e, Filtration.piLE_eq_comap_frestrictLe]
    exact (measurable_of_countable _).comp (comap_measurable _)
  have mcoord1 : ∀ (t : ℕ) (h : St n → ℝ),
      Measurable[Filtration.piLE (X := fun _ => St n) (t + 1)] (fun ω : (ℕ → St n) => h (ω (t + 1))) := by
    intro t h
    have e : (fun ω : (ℕ → St n) => h (ω (t + 1))) =
        (fun x : (Π i : Iic (t + 1), St n) => h (x ⟨t + 1, mem_Iic.2 le_rfl⟩)) ∘
          Preorder.frestrictLe (t + 1) := by
      funext ω; rfl
    rw [e, Filtration.piLE_eq_comap_frestrictLe]
    exact (measurable_of_countable _).comp (comap_measurable _)
  have hczb : ∀ z : ℤ, |((cz W z : ℤ) : ℝ)| ≤ W := by
    intro z
    have := cz_mem W z hW
    rw [Finset.mem_Icc] at this
    have : |cz W z| ≤ W := abs_le.mpr this
    exact_mod_cast this
  -- validity of every step, a.s.
  let valid : St n → St n → Prop := fun s s' => ∃ e : Fin (G.deg s.1),
    s'.1 = G.tgt s.1 e ∧ s'.2 = G.w s.1 e ∧ (G.kind s.1 ≠ 2 → e = σ s.1)
  classical
  let bad : St n → St n → ℝ := fun s s' => if valid s s' then 0 else 1
  have hbad0 : ∀ s s', 0 ≤ bad s s' := fun s s' => by simp only [bad]; split_ifs <;> norm_num
  have hbadb : ∀ s s', |bad s s'| ≤ 1 := fun s s' => by simp only [bad]; split_ifs <;> norm_num
  have hval : ∀ t, ∀ᵐ ω ∂μ, valid (ω t) (ω (t + 1)) := by
    intro t
    have hm : Measurable (fun ω : (ℕ → St n) => bad (ω t) (ω (t + 1))) :=
      (measurable_of_countable (fun p : St n × St n => bad p.1 p.2)).comp
        ((measurable_pi_apply (X := fun _ => St n) t).prodMk (measurable_pi_apply (X := fun _ => St n) (t + 1)))
    have hint : Integrable (fun ω : (ℕ → St n) => bad (ω t) (ω (t + 1))) μ :=
      Integrable.of_bound hm.aestronglyMeasurable 1
        (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hbadb _ _))
    have hzero : ∫ ω, bad (ω t) (ω (t + 1)) ∂μ = 0 := by
      rw [← integral_condExp (μ := μ) ((Filtration.piLE (X := fun _ => St n)).le t)]
      rw [integral_congr_ae (condExp_two G σ x0 t bad 1 hbadb)]
      apply integral_eq_zero_of_ae
      apply Eventually.of_forall
      intro ω
      show ∫ s, bad (ω t) s ∂(G.nextM σ (ω t)) = 0
      rw [integral_nextM]
      split_ifs with hk
      · apply sum_eq_zero; intro e _
        have : bad (ω t) (G.tgt (ω t).1 e, G.w (ω t).1 e) = 0 := by
          simp only [bad]; rw [if_pos ⟨e, rfl, rfl, fun h => absurd hk h⟩]
        rw [this, mul_zero]
      · simp only [bad]; rw [if_pos ⟨σ (ω t).1, rfl, rfl, fun _ => rfl⟩]
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => hbad0 _ _) hint).mp hzero
    filter_upwards [hae] with ω hω
    by_contra hv
    have : bad (ω t) (ω (t + 1)) = 1 := by simp only [bad]; rw [if_neg hv]
    rw [Pi.zero_apply] at hω
    linarith
  have hvalall : ∀ᵐ ω ∂μ, ∀ t, valid (ω t) (ω (t + 1)) := ae_all_iff.mpr hval
  refine ⟨⟨fun t => mcoord t (fun s => s.1), fun t => (mcoord1 t (fun s => ((cz W s.2 : ℤ) : ℝ))).stronglyMeasurable,
    ?_, ?_⟩, fun t ω => hczb _, ?_, ?_⟩
  · -- step
    filter_upwards [hvalall] with ω hω
    intro t
    obtain ⟨e, h1, h2, -⟩ := hω t
    refine ⟨e, h1, ?_⟩
    rw [h2, cz_eq W _ (hw _ e)]
  · -- chance
    intro t g
    set f : St n → St n → ℝ := fun s s' =>
      if G.kind s.1 = 2 then g s.1 s'.1 ((cz W s'.2 : ℤ) : ℝ) else 0 with hf
    set B : ℝ := ∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ Finset.Icc (-W) W, |g i j (k : ℝ)| with hB
    have hfb : ∀ s s', |f s s'| ≤ B := by
      intro s s'
      simp only [hf]
      split_ifs
      · have h1 : |g s.1 s'.1 ((cz W s'.2 : ℤ) : ℝ)| ≤ ∑ k ∈ Finset.Icc (-W) W, |g s.1 s'.1 (k : ℝ)| :=
          single_le_sum (f := fun k : ℤ => |g s.1 s'.1 (k : ℝ)|) (fun _ _ => abs_nonneg _) (cz_mem W s'.2 hW)
        have h2 : ∑ k ∈ Finset.Icc (-W) W, |g s.1 s'.1 (k : ℝ)| ≤ ∑ j : Fin n, ∑ k ∈ Finset.Icc (-W) W, |g s.1 j (k : ℝ)| :=
          single_le_sum (f := fun j => ∑ k ∈ Finset.Icc (-W) W, |g s.1 j (k : ℝ)|)
            (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _)) (mem_univ s'.1)
        have h3 : ∑ j : Fin n, ∑ k ∈ Finset.Icc (-W) W, |g s.1 j (k : ℝ)| ≤ B :=
          single_le_sum (f := fun i => ∑ j : Fin n, ∑ k ∈ Finset.Icc (-W) W, |g i j (k : ℝ)|)
            (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))) (mem_univ s.1)
        linarith
      · rw [abs_zero]
        exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _)))
    have h := condExp_two G σ x0 t f B hfb
    refine h.trans (Eventually.of_forall (fun ω => ?_))
    simp only
    rw [integral_nextM]
    split_ifs with hk
    · apply sum_congr rfl; intro e _
      simp only [hf, if_pos hk]
      rw [cz_eq W _ (hw _ e)]
    · simp only [hf, if_neg hk]
  · -- start
    have hmap : μ.map (Preorder.frestrictLe 0) = Measure.dirac x0 := by
      rw [hμ, ← Kernel.map_apply _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self, Kernel.id_apply]
    rw [ae_iff]
    have hS : MeasurableSet {x : (Π i : Iic 0, St n) | (x ⟨0, mem_Iic.2 le_rfl⟩).1 ≠ i0} :=
      (Set.to_countable _).measurableSet
    have : {ω : (ℕ → St n) | ¬ (ω 0).1 = i0} =
        Preorder.frestrictLe 0 ⁻¹' {x : (Π i : Iic 0, St n) | (x ⟨0, mem_Iic.2 le_rfl⟩).1 ≠ i0} := by
      ext ω; rfl
    rw [this, ← Measure.map_apply (Preorder.measurable_frestrictLe 0) hS, hmap,
      Measure.dirac_apply' _ hS]
    simp [hx0]
  · -- both players follow σ
    filter_upwards [hvalall] with ω hω
    intro t hk
    obtain ⟨e, h1, h2, h3⟩ := hω t
    have he := h3 hk
    subst he
    refine ⟨h1, ?_⟩
    rw [h2, cz_eq W _ (hw _ _)]

end Game

end SMPG
