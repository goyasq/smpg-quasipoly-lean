import LeanSmpg20261126.PlayExists

/-!
# Every legal history-dependent strategy profile induces a play

A *profile* is a family of Markov kernels `κ t : Kernel (Π i : Iic t, St n) (St n)` (history
up to `t` ↦ law of the next state). It is *legal* if it puts no mass on illegal moves from the
current vertex and draws chance moves from `p`. Randomised, history-dependent (behavioural)
strategies of both players give such profiles. The coordinate process under the
Ionescu–Tulcea measure of a legal profile is a `Play2`.
-/

open MeasureTheory Filter Topology Finset ProbabilityTheory

namespace SMPG

variable {n : ℕ}

namespace Game

/-- legal successor states of `s` -/
def legalNext (G : Game n) (s s' : St n) : Prop :=
  ∃ e : Fin (G.deg s.1), s'.1 = G.tgt s.1 e ∧ s'.2 = G.w s.1 e

/-- the chance law at a state -/
noncomputable def chanceLaw (G : Game n) (s : St n) : Measure (St n) :=
  ∑ e, ENNReal.ofReal (G.p s.1 e : ℝ) • Measure.dirac (G.tgt s.1 e, G.w s.1 e)

structure Legal (G : Game n) (κ : (t : ℕ) → Kernel (Π i : Iic t, St n) (St n)) : Prop where
  legal : ∀ t x, κ t x {s' | ¬ G.legalNext (x ⟨t, mem_Iic.2 le_rfl⟩) s'} = 0
  chance : ∀ t x, G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = 2 → κ t x = G.chanceLaw (x ⟨t, mem_Iic.2 le_rfl⟩)

theorem integral_chanceLaw (G : Game n) (s : St n) (f : St n → ℝ) :
    ∫ s', f s' ∂(G.chanceLaw s) = ∑ e, (G.p s.1 e : ℝ) * f (G.tgt s.1 e, G.w s.1 e) := by
  unfold chanceLaw
  rw [integral_finsetSum_measure]
  · apply sum_congr rfl; intro e _
    rw [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (by exact_mod_cast G.p_nonneg s.1 e)]
  · intro e _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

variable (G : Game n) (κ : (t : ℕ) → Kernel (Π i : Iic t, St n) (St n)) [∀ t, IsMarkovKernel (κ t)]

theorem integral_traj_two_gen (t : ℕ) (x' : Π i : Iic t, St n) (g : St n → St n → ℝ) :
    ∫ y : (ℕ → St n), g (y t) (y (t + 1)) ∂(Kernel.traj κ t x') =
      ∫ s, g (x' ⟨t, mem_Iic.2 le_rfl⟩) s ∂(κ t x') := by
  have hupd := Kernel.traj_map_updateFinset (X := fun _ => St n) (κ := κ) x'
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
  have hmap := Kernel.map_traj_succ_self (X := fun _ => St n) (κ := κ) (a := t)
  have hm1 : Measurable (fun y : (ℕ → St n) => y (t + 1)) := measurable_pi_apply (X := fun _ => St n) (t + 1)
  have hgm2 : Measurable (fun s : St n => g (x' ⟨t, mem_Iic.2 le_rfl⟩) s) := measurable_of_countable _
  have h3 : ∫ y : (ℕ → St n), g (x' ⟨t, mem_Iic.2 le_rfl⟩) (y (t + 1)) ∂(Kernel.traj κ t x') =
      ∫ s : St n, g (x' ⟨t, mem_Iic.2 le_rfl⟩) s ∂(((Kernel.traj κ t).map (fun y : (ℕ → St n) => y (t + 1))) x') := by
    rw [Kernel.map_apply _ hm1, integral_map hm1.aemeasurable hgm2.aestronglyMeasurable]
  rw [h3, hmap]

theorem condExp_two_gen (x0 : Π i : Iic 0, St n) (t : ℕ) (f : St n → St n → ℝ) (B : ℝ)
    (hb : ∀ s s', |f s s'| ≤ B) :
    (Kernel.traj κ 0 x0)[fun ω : (ℕ → St n) => f (ω t) (ω (t + 1)) |
        Filtration.piLE (X := fun _ => St n) t] =ᵐ[Kernel.traj κ 0 x0]
      fun ω => ∫ s, f (ω t) s ∂(κ t (Preorder.frestrictLe t ω)) := by
  have hfm : Measurable (fun ω : (ℕ → St n) => f (ω t) (ω (t + 1))) :=
    (measurable_of_countable (fun p : St n × St n => f p.1 p.2)).comp
      ((measurable_pi_apply (X := fun _ => St n) t).prodMk (measurable_pi_apply (X := fun _ => St n) (t + 1)))
  have hint : Integrable (fun ω : (ℕ → St n) => f (ω t) (ω (t + 1))) (Kernel.traj κ 0 x0) :=
    Integrable.of_bound hfm.aestronglyMeasurable B
      (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hb _ _))
  filter_upwards [Kernel.condExp_traj (X := fun _ => St n) (κ := κ) (Nat.zero_le t) hint] with ω hω
  rw [hω, integral_traj_two_gen]
  rfl

end Game

namespace Game

variable (G : Game n) (κ : (t : ℕ) → Kernel (Π i : Iic t, St n) (St n)) [∀ t, IsMarkovKernel (κ t)]

/-- if a nonnegative bounded function of two consecutive states has zero integral against
every kernel step, it vanishes along almost every trajectory -/
theorem ae_zero_two (x0 : Π i : Iic 0, St n) (f : St n → St n → ℝ) (hf0 : ∀ s s', 0 ≤ f s s')
    (hfb : ∀ s s', f s s' ≤ 1)
    (hk : ∀ t (x : Π i : Iic t, St n), ∀ᵐ s ∂(κ t x), f (x ⟨t, mem_Iic.2 le_rfl⟩) s = 0) :
    ∀ᵐ ω ∂(Kernel.traj κ 0 x0), ∀ t, f (ω t) (ω (t + 1)) = 0 := by
  rw [ae_all_iff]
  intro t
  set μ : Measure (ℕ → St n) := Kernel.traj κ 0 x0
  have hm : Measurable (fun ω : (ℕ → St n) => f (ω t) (ω (t + 1))) :=
    (measurable_of_countable (fun p : St n × St n => f p.1 p.2)).comp
      ((measurable_pi_apply (X := fun _ => St n) t).prodMk (measurable_pi_apply (X := fun _ => St n) (t + 1)))
  have hint : Integrable (fun ω : (ℕ → St n) => f (ω t) (ω (t + 1))) μ :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _ _)]; exact hfb _ _))
  have hzero : ∫ ω, f (ω t) (ω (t + 1)) ∂μ = 0 := by
    rw [← integral_condExp (μ := μ) ((Filtration.piLE (X := fun _ => St n)).le t)]
    rw [integral_congr_ae (condExp_two_gen κ x0 t f 1 (fun s s' => by
      rw [abs_of_nonneg (hf0 _ _)]; exact hfb _ _))]
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro ω
    show ∫ s, f (ω t) s ∂(κ t (Preorder.frestrictLe t ω)) = 0
    exact integral_eq_zero_of_ae (hk t (Preorder.frestrictLe t ω))
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => hf0 _ _) hint).mp hzero
  exact hae

/-- **A legal profile induces a play.** -/
theorem legal_play (W : ℤ) (hW : 0 ≤ W) (hw : ∀ i e, |G.w i e| ≤ W) (hL : G.Legal κ) (i0 : Fin n) :
    G.Play2 (Kernel.traj κ 0 (fun _ => ((i0, 0) : St n)))
      (Filtration.piLE (X := fun _ => St n)) (fun t (ω : ℕ → St n) => (ω t).1)
      (fun t (ω : ℕ → St n) => ((cz W (ω (t + 1)).2 : ℤ) : ℝ)) ∧
    (∀ t (ω : ℕ → St n), |((cz W (ω (t + 1)).2 : ℤ) : ℝ)| ≤ W) ∧
    (∀ᵐ (ω : ℕ → St n) ∂(Kernel.traj κ 0 (fun _ => ((i0, 0) : St n))), (ω 0).1 = i0) := by
  set x0 : Π i : Iic 0, St n := fun _ => ((i0, 0) : St n) with hx0
  have mcoord : ∀ (t : ℕ) (h : St n → Fin n),
      Measurable[Filtration.piLE (X := fun _ => St n) t] (fun ω : (ℕ → St n) => h (ω t)) := by
    intro t h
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
  classical
  -- legality a.s.
  have hlegal : ∀ᵐ (ω : ℕ → St n) ∂(Kernel.traj κ 0 x0), ∀ t, G.legalNext (ω t) (ω (t + 1)) := by
    have := ae_zero_two κ x0 (fun s s' => if G.legalNext s s' then 0 else 1)
      (fun s s' => by split_ifs <;> norm_num) (fun s s' => by split_ifs <;> norm_num)
      (fun t x => by
        have h0 := hL.legal t x
        rw [measure_eq_zero_iff_ae_notMem] at h0
        filter_upwards [h0] with s hs
        simp only [Set.mem_setOf_eq, not_not] at hs
        simp [hs])
    filter_upwards [this] with ω hω t
    have := hω t
    by_contra hc
    simp [hc] at this
  refine ⟨⟨fun t => mcoord t (fun s => s.1),
    fun t => (mcoord1 t (fun s => ((cz W s.2 : ℤ) : ℝ))).stronglyMeasurable, ?_, ?_⟩,
    fun t ω => hczb _, ?_⟩
  · filter_upwards [hlegal] with ω hω
    intro t
    obtain ⟨e, h1, h2⟩ := hω t
    exact ⟨e, h1, by rw [h2, cz_eq W _ (hw _ e)]⟩
  · intro t g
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
    have h := condExp_two_gen κ x0 t f B hfb
    refine h.trans (Eventually.of_forall (fun ω => ?_))
    show ∫ s, f (ω t) s ∂(κ t (Preorder.frestrictLe t ω)) =
      if G.kind (ω t).1 = 2 then ∑ e, (G.p (ω t).1 e : ℝ) * g (ω t).1 (G.tgt (ω t).1 e) (G.w (ω t).1 e)
      else 0
    by_cases hk : G.kind (ω t).1 = 2
    · have hc := hL.chance t (Preorder.frestrictLe t ω) hk
      rw [hc]
      show ∫ s, f (ω t) s ∂(G.chanceLaw (ω t)) = _
      rw [integral_chanceLaw, if_pos hk]
      apply sum_congr rfl; intro e _
      simp only [hf, if_pos hk]
      rw [cz_eq W _ (hw _ e)]
    · rw [if_neg hk]
      simp only [hf, if_neg hk, integral_zero]
  · -- start
    set μ : Measure (ℕ → St n) := Kernel.traj κ 0 x0 with hμ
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

/-- positional compliance: if at kind-`k` vertices the profile is the Dirac move of `σ`, then
a.s. the play follows `σ` there -/
theorem positional_follow (W : ℤ) (hw : ∀ i e, |G.w i e| ≤ W) (x0 : Π i : Iic 0, St n)
    (k : Fin 3) (σ : (i : Fin n) → Fin (G.deg i))
    (hσ : ∀ t x, G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = k →
      κ t x = Measure.dirac (G.tgt (x ⟨t, mem_Iic.2 le_rfl⟩).1 (σ _), G.w (x ⟨t, mem_Iic.2 le_rfl⟩).1 (σ _))) :
    ∀ᵐ (ω : ℕ → St n) ∂(Kernel.traj κ 0 x0), ∀ t, G.kind (ω t).1 = k →
      (ω (t + 1)).1 = G.tgt (ω t).1 (σ _) ∧ ((cz W (ω (t + 1)).2 : ℤ) : ℝ) = G.w (ω t).1 (σ _) := by
  classical
  have := ae_zero_two κ x0
    (fun s s' => if G.kind s.1 = k ∧ s' ≠ (G.tgt s.1 (σ s.1), G.w s.1 (σ s.1)) then 1 else 0)
    (fun s s' => by split_ifs <;> norm_num) (fun s s' => by split_ifs <;> norm_num)
    (fun t x => by
      by_cases hk : G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = k
      · rw [hσ t x hk]
        rw [ae_dirac_iff (measurableSet_eq_fun (measurable_of_countable _) measurable_const)]
        simp
      · exact Eventually.of_forall (fun s => by simp [hk]))
  filter_upwards [this] with ω hω t hk
  have h := hω t
  have heq : ω (t + 1) = (G.tgt (ω t).1 (σ (ω t).1), G.w (ω t).1 (σ (ω t).1)) := by
    by_contra hc; simp [hk, hc] at h
  rw [heq]
  exact ⟨rfl, by simp only; rw [cz_eq W _ (hw _ _)]⟩

end Game

end SMPG
