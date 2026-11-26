import LeanSmpg20261126.PlayGeneral
import LeanSmpg20261126.ValueExact

/-!
# Theorem 2.1, literally: `val(i) = sup_σ inf_τ E[MP] = G_i` over behavioural strategies

A behavioural strategy of a player is a family of Markov kernels from finite histories to the
next state, putting no mass on illegal moves at that player's vertices (randomised,
history-dependent play). A pair of strategies together with the chance law gives a legal
profile; its Ionescu–Tulcea measure from `i` defines `E_{i,σ,τ}[MP]` with `MP` the liminf of
the average rewards. We prove `val(i) = G_i`.
-/

open MeasureTheory Filter Topology Finset ProbabilityTheory

namespace SMPG

variable {n : ℕ}

namespace Game

/-- behavioural strategy of the player owning kind-`k` vertices -/
structure Strat (G : Game n) (k : Fin 3) where
  κ : (t : ℕ) → Kernel (Π i : Iic t, St n) (St n)
  markov : ∀ t, IsMarkovKernel (κ t)
  legal : ∀ t x, G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = k →
    κ t x {s' | ¬ G.legalNext (x ⟨t, mem_Iic.2 le_rfl⟩) s'} = 0

theorem chanceLaw_prob (G : Game n) (s : St n) (hk : G.kind s.1 = 2) :
    IsProbabilityMeasure (G.chanceLaw s) := by
  have := G.nextM_prob (fun i => ⟨0, G.deg_pos i⟩) s
  unfold nextM at this
  rw [if_pos hk] at this
  exact this

/-- the profile kernel of `(σ, τ)` -/
noncomputable def prof (G : Game n) (σ : G.Strat 0) (τ : G.Strat 1) (t : ℕ) :
    Kernel (Π i : Iic t, St n) (St n) where
  toFun := fun x =>
    if G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = 0 then σ.κ t x
    else if G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = 1 then τ.κ t x
    else G.chanceLaw (x ⟨t, mem_Iic.2 le_rfl⟩)
  measurable' := measurable_of_countable _

instance prof_markov (G : Game n) (σ : G.Strat 0) (τ : G.Strat 1) (t : ℕ) :
    IsMarkovKernel (G.prof σ τ t) := by
  constructor
  intro x
  show IsProbabilityMeasure (if G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = 0 then σ.κ t x
    else if G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = 1 then τ.κ t x
    else G.chanceLaw (x ⟨t, mem_Iic.2 le_rfl⟩))
  split_ifs with h0 h1
  · haveI := σ.markov t; infer_instance
  · haveI := τ.markov t; infer_instance
  · exact G.chanceLaw_prob _ (kind_two G _ h0 h1)

theorem prof_legal (G : Game n) (σ : G.Strat 0) (τ : G.Strat 1) : G.Legal (G.prof σ τ) := by
  constructor
  · intro t x
    show (if G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = 0 then σ.κ t x
      else if G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = 1 then τ.κ t x
      else G.chanceLaw (x ⟨t, mem_Iic.2 le_rfl⟩)) {s' | ¬ G.legalNext (x ⟨t, mem_Iic.2 le_rfl⟩) s'} = 0
    split_ifs with h0 h1
    · exact σ.legal t x h0
    · exact τ.legal t x h1
    · unfold chanceLaw
      simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
      apply sum_eq_zero; intro e _
      rw [Measure.dirac_apply' _ ((Set.to_countable _).measurableSet)]
      simp only [Set.indicator, Set.mem_setOf_eq]
      rw [if_neg (fun h => h ⟨e, rfl, rfl⟩)]; simp
  · intro t x hk
    show (if G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = 0 then σ.κ t x
      else if G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = 1 then τ.κ t x
      else G.chanceLaw (x ⟨t, mem_Iic.2 le_rfl⟩)) = _
    rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide)]

/-- expected mean payoff `E_{i,σ,τ}[MP]` -/
noncomputable def EMP (G : Game n) (W : ℤ) (σ : G.Strat 0) (τ : G.Strat 1) (i : Fin n) : ℝ :=
  ∫ (ω : ℕ → St n), liminf (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T, ((cz W (ω (t + 1)).2 : ℤ) : ℝ))
    atTop ∂(Kernel.traj (G.prof σ τ) 0 (fun _ => ((i, 0) : St n)))

/-- the value `val(i) = sup_σ inf_τ E_{i,σ,τ}[MP]` -/
noncomputable def val (G : Game n) (W : ℤ) (i : Fin n) : ℝ :=
  ⨆ σ : G.Strat 0, ⨅ τ : G.Strat 1, G.EMP W σ τ i

/-- a positional choice as a behavioural strategy -/
noncomputable def posStrat (G : Game n) (k : Fin 3) (σ : (i : Fin n) → Fin (G.deg i)) : G.Strat k where
  κ := fun t => ⟨fun x => Measure.dirac (G.tgt (x ⟨t, mem_Iic.2 le_rfl⟩).1 (σ _),
    G.w (x ⟨t, mem_Iic.2 le_rfl⟩).1 (σ _)), measurable_of_countable _⟩
  markov := fun t => ⟨fun x => by show IsProbabilityMeasure (Measure.dirac _); infer_instance⟩
  legal := fun t x _ => by
    show Measure.dirac _ _ = 0
    rw [Measure.dirac_apply' _ ((Set.to_countable _).measurableSet)]
    simp only [Set.indicator, Set.mem_setOf_eq]
    rw [if_neg (fun h => h ⟨σ _, rfl, rfl⟩)]

theorem EMP_bound (G : Game n) (W : ℤ) (hW : 0 ≤ W) (σ : G.Strat 0) (τ : G.Strat 1) (i : Fin n) :
    |G.EMP W σ τ i| ≤ W := by
  have hWR : (0 : ℝ) ≤ W := by exact_mod_cast hW
  have hb : ∀ (ω : ℕ → St n) (T : ℕ),
      |(T : ℝ)⁻¹ * ∑ t ∈ range T, ((cz W (ω (t + 1)).2 : ℤ) : ℝ)| ≤ W := by
    intro ω T
    apply avg_bound _ W hWR (fun t ω => by
      have := cz_mem W (ω (t + 1)).2 hW
      rw [Finset.mem_Icc] at this
      have : |cz W (ω (t + 1)).2| ≤ W := abs_le.mpr this
      exact_mod_cast this) T ω
  have hlim : ∀ ω : ℕ → St n, |liminf (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T,
      ((cz W (ω (t + 1)).2 : ℤ) : ℝ)) atTop| ≤ W := by
    intro ω
    have h1 := liminf_le_limsup_of_bdd _ W (hb ω)
    have h2 := le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (fun T => (abs_le.mp (hb ω T)).2))
      (Eventually.of_forall (fun T => (abs_le.mp (hb ω T)).1))
    have h3 := limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun T => (abs_le.mp (hb ω T)).1))
      (Eventually.of_forall (fun T => (abs_le.mp (hb ω T)).2))
    rw [abs_le]; constructor <;> linarith
  unfold EMP
  haveI : IsProbabilityMeasure (Kernel.traj (X := fun _ => St n) (G.prof σ τ) 0 (fun _ => ((i, 0) : St n))) := inferInstance
  calc |∫ ω, _ ∂_| ≤ ∫ ω, |liminf (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T,
        ((cz W (ω (t + 1)).2 : ℤ) : ℝ)) atTop| ∂(Kernel.traj (X := fun _ => St n) (G.prof σ τ) 0 (fun _ => ((i, 0) : St n))) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ω, (W : ℝ) ∂(Kernel.traj (X := fun _ => St n) (G.prof σ τ) 0 (fun _ => ((i, 0) : St n))) :=
        integral_mono_of_nonneg (Eventually.of_forall (fun _ => abs_nonneg _)) (integrable_const _)
          (Eventually.of_forall hlim)
    _ = W := by simp

/-- **Theorem 2.1 (literal): `val(i) = G_i`.** -/
theorem val_eq_G (G : Game n) (hn : 0 < n) (W : ℤ) (hW : 0 ≤ W) (hw : ∀ i e, |G.w i e| ≤ W)
    (Q : ℤ) (hQ : 0 < Q) (qz : (i : Fin n) → Fin (G.deg i) → ℤ) (hq0 : ∀ i e, 0 ≤ qz i e)
    (hqsum : ∀ i, G.kind i = 2 → ∑ e, qz i e = Q)
    (hqp : ∀ i e, G.kind i = 2 → (qz i e : ℝ) = Q * (G.p i e : ℝ))
    (H : ℝ) (hH : ((W : ℝ) + 4) * ((n.factorial : ℤ) * (Q * (3 + W)) ^ n : ℤ) ≤ H) :
    ∃ Gv : Fin n → ℝ,
      (∀ u : ℝ, 0 < u → u ≤ 1 / (2 * H) → ∀ v, G.f u v = v → ∀ i, |v i - Gv i| ≤ 2 * H * u) ∧
      ∀ i, G.val W i = Gv i := by
  obtain ⟨σ, Gv, herr, hmax, hmin⟩ := value_literal2 G hn W hW hw Q hQ qz hq0 hqsum hqp H hH
  refine ⟨Gv, herr, fun i => ?_⟩
  have hWR : (0 : ℝ) ≤ W := by exact_mod_cast hW
  -- Max side: the positional σ guarantees ≥ G_i against every τ
  have hσmax : ∀ τ : G.Strat 1, Gv i ≤ G.EMP W (G.posStrat 0 σ) τ i := by
    intro τ
    obtain ⟨hp, hrW, h0⟩ := legal_play G (G.prof (G.posStrat 0 σ) τ) W hW hw
      (prof_legal G _ _) i
    have hf := positional_follow G (G.prof (G.posStrat 0 σ) τ) W hw (fun _ => ((i, 0) : St n)) 0 σ
      (fun t x hk => by
        show (if G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = 0 then (G.posStrat 0 σ).κ t x else _) = _
        rw [if_pos hk]; rfl)
    exact hmax (ℕ → St n) _ _ _ _ _ i hp hrW h0 hf
  -- Min side: the positional σ guarantees ≤ G_i against every σ'
  have hσmin : ∀ σ' : G.Strat 0, G.EMP W σ' (G.posStrat 1 σ) i ≤ Gv i := by
    intro σ'
    obtain ⟨hp, hrW, h0⟩ := legal_play G (G.prof σ' (G.posStrat 1 σ)) W hW hw
      (prof_legal G _ _) i
    have hf := positional_follow G (G.prof σ' (G.posStrat 1 σ)) W hw (fun _ => ((i, 0) : St n)) 1 σ
      (fun t x hk => by
        show (if G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = 0 then _ else
          if G.kind (x ⟨t, mem_Iic.2 le_rfl⟩).1 = 1 then (G.posStrat 1 σ).κ t x else _) = _
        rw [if_neg (by rw [hk]; decide), if_pos hk]; rfl)
    exact hmin (ℕ → St n) _ _ _ _ _ i hp hrW h0 hf
  have hbdd : ∀ σ' τ', |G.EMP W σ' τ' i| ≤ W := fun σ' τ' => EMP_bound G W hW σ' τ' i
  haveI : Nonempty (G.Strat 1) := ⟨G.posStrat 1 σ⟩
  haveI : Nonempty (G.Strat 0) := ⟨G.posStrat 0 σ⟩
  have hBB : ∀ σ' : G.Strat 0, BddBelow (Set.range fun τ : G.Strat 1 => G.EMP W σ' τ i) :=
    fun σ' => ⟨-W, by rintro _ ⟨τ, rfl⟩; exact (abs_le.mp (hbdd σ' τ)).1⟩
  have hBA : BddAbove (Set.range fun σ' : G.Strat 0 => ⨅ τ : G.Strat 1, G.EMP W σ' τ i) :=
    ⟨W, by
      rintro _ ⟨σ', rfl⟩
      exact le_trans (ciInf_le (hBB σ') (G.posStrat 1 σ)) (abs_le.mp (hbdd σ' _)).2⟩
  apply le_antisymm
  · apply ciSup_le
    intro σ'
    exact le_trans (ciInf_le (hBB σ') (G.posStrat 1 σ)) (hσmin σ')
  · refine le_trans ?_ (le_ciSup hBA (G.posStrat 0 σ))
    exact le_ciInf hσmax

end Game

end SMPG
