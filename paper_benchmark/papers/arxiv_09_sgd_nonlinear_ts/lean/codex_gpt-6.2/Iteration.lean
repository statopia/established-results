import Contraction

open scoped RealInnerProductSpace ENNReal NNReal Topology
open Set Filter Real MeasureTheory
noncomputable section
namespace SGD

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def pointLaw {S : Type*} [MeasurableSpace S] (x : S) : ProbabilityMeasure S :=
  ⟨Measure.dirac x, inferInstance⟩

def stepLaw {S : Type*} [MeasurableSpace S] (ν : ProbabilityMeasure A)
    (F : S × A → S) (hF : Measurable F) (initialLaw : ProbabilityMeasure S) : ProbabilityMeasure S :=
  ⟨Measure.map F ((initialLaw : Measure S).prod (ν : Measure A)),
    Measure.isProbabilityMeasure_map hF.aemeasurable⟩

def iterateLaw {S : Type*} [MeasurableSpace S] (ν : ProbabilityMeasure A)
    (F : S × A → S) (hF : Measurable F) : ℕ → ProbabilityMeasure S → ProbabilityMeasure S
  | 0, initialLaw => initialLaw
  | n+1, initialLaw => stepLaw ν F hF (iterateLaw ν F hF n initialLaw)

def coupleMap (F : E × A → E) (v : (E × E) × A) : E × E :=
  (F (v.1.1,v.2), F (v.1.2,v.2))

theorem measurable_coupleMap {F : E × A → E} (hF : Measurable F) :
    Measurable (coupleMap F) :=
  (hF.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    (hF.comp (measurable_fst.snd.prodMk measurable_snd))

def jointIterates (ν : ProbabilityMeasure A) (F : E × A → E) (hF : Measurable F)
    (n : ℕ) (initialLaw : ProbabilityMeasure (E × E)) : ProbabilityMeasure (E × E) :=
  iterateLaw ν (coupleMap F) (measurable_coupleMap hF) n initialLaw

def initialCoupling (x : E) (piLaw : ProbabilityMeasure E) : ProbabilityMeasure (E × E) :=
  piLaw.map ((measurable_const : Measurable (fun _ : E => x)).prodMk measurable_id).aemeasurable

def cost (p : ℝ) (z : E × E) : ℝ≥0∞ := ENNReal.ofReal (‖z.1-z.2‖^p)

theorem measurable_cost (p : ℝ) : Measurable (cost (E := E) p) := by
  unfold cost
  fun_prop

def jointCost (p : ℝ) (initialLaw : ProbabilityMeasure (E × E)) : ℝ≥0∞ :=
  ∫⁻ z, cost p z ∂(initialLaw : Measure (E × E))

def difference (v : E × E) : E := v.1-v.2

theorem jointCost_eq_moment {p : ℝ} (initialLaw : ProbabilityMeasure (E × E)) :
    (jointCost p initialLaw).toReal = moment (initialLaw : Measure (E × E)) p difference := by
  unfold jointCost moment cost difference
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
    fun z => Real.rpow_nonneg (norm_nonneg _) p)]
  exact (show Measurable (fun z : E×E => ‖z.1-z.2‖^p) by fun_prop).aestronglyMeasurable

-- Integrate the conditional contraction, using the fresh independent draw.
theorem jointCost_step {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (ν : ProbabilityMeasure A) (F : E × A → E) (hF : Measurable F)
    (hone : ∀ x y : E, inLp (ν : Measure A) p (fun z => F (x,z)-F (y,z)) ∧
      moment (ν : Measure A) p (fun z => F (x,z)-F (y,z)) ≤ q*‖x-y‖^p)
    (initialLaw : ProbabilityMeasure (E × E)) :
    jointCost p (stepLaw ν (coupleMap F) (measurable_coupleMap hF) initialLaw) ≤
      ENNReal.ofReal q * jointCost p initialLaw := by
  unfold jointCost stepLaw
  change (∫⁻ z, cost p z ∂Measure.map (coupleMap F) ((initialLaw : Measure (E×E)).prod (ν : Measure A))) ≤ _
  rw [lintegral_map (measurable_cost p) (measurable_coupleMap hF)]
  have hm : Measurable (fun z => cost p (coupleMap F z)) := (measurable_cost p).comp (measurable_coupleMap hF)
  rw [lintegral_prod _ hm.aemeasurable]
  rw [← lintegral_const_mul _ (measurable_cost p)]
  apply lintegral_mono
  intro v
  have hi := inLp_integrable_moment hp (hone v.1 v.2).1
  have hm := (hone v.1 v.2).2
  change (∫⁻ z, ENNReal.ofReal (‖F (v.1,z)-F (v.2,z)‖^p) ∂(ν : Measure A)) ≤ ENNReal.ofReal q * ENNReal.ofReal (‖v.1-v.2‖^p)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    fun z => Real.rpow_nonneg (norm_nonneg _) _), ← ENNReal.ofReal_mul hq]
  exact ENNReal.ofReal_le_ofReal hm

-- Equation (51), by induction, also for any independent random initialization.
theorem jointCost_iterate {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (ν : ProbabilityMeasure A) (F : E × A → E) (hF : Measurable F)
    (hone : ∀ x y : E, inLp (ν : Measure A) p (fun z => F (x,z)-F (y,z)) ∧
      moment (ν : Measure A) p (fun z => F (x,z)-F (y,z)) ≤ q*‖x-y‖^p)
    (n : ℕ) (initialLaw : ProbabilityMeasure (E × E)) :
    jointCost p (jointIterates ν F hF n initialLaw) ≤ (ENNReal.ofReal q)^n * jointCost p initialLaw := by
  induction n with
  | zero => simp [jointIterates, iterateLaw]
  | succ n ih =>
    calc
      _ ≤ ENNReal.ofReal q * jointCost p (jointIterates ν F hF n initialLaw) :=
        jointCost_step hp hq ν F hF hone _
      _ ≤ _ := by
        rw [pow_succ, mul_comm ((ENNReal.ofReal q)^n), mul_assoc]
        exact mul_le_mul_left' ih _

theorem jointCost_point (p : ℝ) (x y : E) :
    jointCost p (pointLaw (x,y)) = ENNReal.ofReal (‖x-y‖^p) := by
  simp [jointCost, pointLaw, lintegral_dirac' _ (measurable_cost p), cost]

theorem jointCost_initial (p : ℝ) (x : E) (piLaw : ProbabilityMeasure E) :
    jointCost p (initialCoupling x piLaw) = ∫⁻ y, ENNReal.ofReal (‖x-y‖^p) ∂(piLaw : Measure E) := by
  unfold jointCost initialCoupling
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map (measurable_cost p) ((measurable_const : Measurable (fun _ : E => x)).prodMk measurable_id)]
  rfl

theorem initial_cost_finite {p : ℝ} (hp : 0 < p) (x : E) (piLaw : ProbabilityMeasure E)
    (hpiLaw : inLp (piLaw : Measure E) p id) : jointCost p (initialCoupling x piLaw) < ⊤ := by
  rw [jointCost_initial]
  have hi : inLp (piLaw : Measure E) p (fun y => x-y) := (memLp_const x).sub hpiLaw
  rw [← ofReal_integral_eq_lintegral_ofReal (inLp_integrable_moment hp hi)
    (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_lt_top

theorem joint_lp_iterate {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (ν : ProbabilityMeasure A) (F : E × A → E) (hF : Measurable F)
    (hone : ∀ x y : E, inLp (ν : Measure A) p (fun z => F (x,z)-F (y,z)) ∧
      moment (ν : Measure A) p (fun z => F (x,z)-F (y,z)) ≤ q*‖x-y‖^p)
    (n : ℕ) (initialLaw : ProbabilityMeasure (E × E)) (hinitialLaw : jointCost p initialLaw < ⊤) :
    lp (jointIterates ν F hF n initialLaw : Measure (E×E)) p difference ≤
      (q^(1/p))^n * lp (initialLaw : Measure (E×E)) p difference := by
  have h := jointCost_iterate hp hq ν F hF hone n initialLaw
  have ht : (ENNReal.ofReal q)^n * jointCost p initialLaw ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hinitialLaw.ne
  have hh := ENNReal.toReal_mono ht h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hq,
    jointCost_eq_moment, jointCost_eq_moment] at hh
  unfold lp
  have hpow := Real.rpow_le_rpow (moment_nonneg p difference) hh (by positivity : 0 ≤ 1/p)
  rw [Real.mul_rpow (by positivity : 0 ≤ q^n) (moment_nonneg p difference),
    ← Real.rpow_natCast, ← Real.rpow_mul hq, mul_comm (n : ℝ), Real.rpow_mul hq, Real.rpow_natCast] at hpow
  exact hpow

theorem initial_lp {p : ℝ} (x : E) (piLaw : ProbabilityMeasure E) :
    lp (initialCoupling x piLaw : Measure (E×E)) p difference =
      lp (piLaw : Measure E) p (fun y => x-y) := by
  unfold lp
  rw [← jointCost_eq_moment, jointCost_initial]
  unfold moment
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z =>
    Real.rpow_nonneg (norm_nonneg _) _)]
  exact (show Measurable (fun y : E => ‖x-y‖^p) by fun_prop).aestronglyMeasurable

-- Wu and Shao (2004), Theorem 2 and Remark 1; Diaconis and Freedman
-- (1999), Theorem 1.  Law formulation of the backward-iteration theorem:
-- with iid draws, the forward law equals the backward law, whose limit is
-- independent of the starting point, and is the unique invariant law.
axiom wu_shao_diaconis_freedman
    {p : ℝ} (hp : 0 < p) (ν : ProbabilityMeasure A)
    (F : E × A → E) (hF : Measurable F) (x₀ : E)
    (hbase : inLp (ν : Measure A) p (fun z => F (x₀,z)-x₀))
    (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (hcontract : ∀ (x y : E) (n : ℕ), jointCost p
      (jointIterates ν F hF n (pointLaw (x,y))) ≤
        (ENNReal.ofReal q)^n * ENNReal.ofReal (‖x-y‖^p)) :
    ∃ piLaw : ProbabilityMeasure E,
      stepLaw ν F hF piLaw = piLaw ∧
      (∀ σ : ProbabilityMeasure E, stepLaw ν F hF σ = σ → σ = piLaw) ∧
      (∀ x : E, Tendsto (fun n => iterateLaw ν F hF n (pointLaw x)) atTop (𝓝 piLaw))


-- Both marginals of the common-noise iteration follow the ordinary SGD law.
theorem joint_step_fst (ν : ProbabilityMeasure A) (F : E × A → E) (hF : Measurable F)
    (joint : ProbabilityMeasure (E×E)) :
    Measure.map Prod.fst (stepLaw ν (coupleMap F) (measurable_coupleMap hF) joint : Measure (E×E)) =
      (stepLaw ν F hF (joint.map measurable_fst.aemeasurable) : Measure E) := by
  change Measure.map Prod.fst (Measure.map (coupleMap F) ((joint : Measure (E×E)).prod (ν : Measure A))) =
    Measure.map F (((joint.map measurable_fst.aemeasurable : ProbabilityMeasure E) : Measure E).prod (ν : Measure A))
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst (measurable_coupleMap hF),
    ← Measure.map_id (μ := (ν : Measure A)), Measure.map_prod_map _ _ measurable_fst measurable_id,
    Measure.map_map hF (measurable_fst.prodMap measurable_id), Measure.map_id]
  rfl

theorem joint_step_snd (ν : ProbabilityMeasure A) (F : E × A → E) (hF : Measurable F)
    (joint : ProbabilityMeasure (E×E)) :
    Measure.map Prod.snd (stepLaw ν (coupleMap F) (measurable_coupleMap hF) joint : Measure (E×E)) =
      (stepLaw ν F hF (joint.map measurable_snd.aemeasurable) : Measure E) := by
  change Measure.map Prod.snd (Measure.map (coupleMap F) ((joint : Measure (E×E)).prod (ν : Measure A))) =
    Measure.map F (((joint.map measurable_snd.aemeasurable : ProbabilityMeasure E) : Measure E).prod (ν : Measure A))
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd (measurable_coupleMap hF),
    ← Measure.map_id (μ := (ν : Measure A)), Measure.map_prod_map _ _ measurable_snd measurable_id,
    Measure.map_map hF (measurable_snd.prodMap measurable_id), Measure.map_id]
  rfl

theorem joint_iterates_fst (ν : ProbabilityMeasure A) (F : E × A → E) (hF : Measurable F)
    (joint : ProbabilityMeasure (E×E)) (n : ℕ) :
    (jointIterates ν F hF n joint).map measurable_fst.aemeasurable =
      iterateLaw ν F hF n (joint.map measurable_fst.aemeasurable) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Subtype.ext
    change (((jointIterates ν F hF (n+1) joint).map measurable_fst.aemeasurable : ProbabilityMeasure E) : Measure E) = _
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map Prod.fst (stepLaw ν (coupleMap F) (measurable_coupleMap hF) (jointIterates ν F hF n joint) : Measure (E×E)) = _
    rw [joint_step_fst, ih]
    rfl

theorem joint_iterates_snd (ν : ProbabilityMeasure A) (F : E × A → E) (hF : Measurable F)
    (joint : ProbabilityMeasure (E×E)) (n : ℕ) :
    (jointIterates ν F hF n joint).map measurable_snd.aemeasurable =
      iterateLaw ν F hF n (joint.map measurable_snd.aemeasurable) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Subtype.ext
    change (((jointIterates ν F hF (n+1) joint).map measurable_snd.aemeasurable : ProbabilityMeasure E) : Measure E) = _
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map Prod.snd (stepLaw ν (coupleMap F) (measurable_coupleMap hF) (jointIterates ν F hF n joint) : Measure (E×E)) = _
    rw [joint_step_snd, ih]
    rfl

theorem initialCoupling_fst (x : E) (piLaw : ProbabilityMeasure E) :
    (initialCoupling x piLaw).map measurable_fst.aemeasurable = pointLaw x := by
  apply Subtype.ext
  change (((initialCoupling x piLaw).map measurable_fst.aemeasurable : ProbabilityMeasure E) : Measure E) = _
  rw [ProbabilityMeasure.toMeasure_map]
  unfold initialCoupling
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst (by fun_prop)]
  change Measure.map (fun _ : E => x) (piLaw : Measure E) = Measure.dirac x
  simp [Measure.map_const]

theorem initialCoupling_snd (x : E) (piLaw : ProbabilityMeasure E) :
    (initialCoupling x piLaw).map measurable_snd.aemeasurable = piLaw := by
  apply Subtype.ext
  change (((initialCoupling x piLaw).map measurable_snd.aemeasurable : ProbabilityMeasure E) : Measure E) = _
  rw [ProbabilityMeasure.toMeasure_map]
  unfold initialCoupling
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd (by fun_prop)]
  exact Measure.map_id

theorem invariant_iterate (ν : ProbabilityMeasure A) (F : E × A → E) (hF : Measurable F)
    (piLaw : ProbabilityMeasure E) (hπ : stepLaw ν F hF piLaw = piLaw) (n : ℕ) :
    iterateLaw ν F hF n piLaw = piLaw := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateLaw, ih, hπ]

end SGD
