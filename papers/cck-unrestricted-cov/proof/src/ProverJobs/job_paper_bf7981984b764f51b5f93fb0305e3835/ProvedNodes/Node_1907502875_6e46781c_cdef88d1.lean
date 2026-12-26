import Statlib.StatFoundation.RandomVariable.Gaussian.ChangeOfMeasure
import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base

namespace PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix
open LogisticMatrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix

set_option autoImplicit false in
theorem standard_law_orthogonal_projection_mgf_6e46781c : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d : ℕ) (hd : 1 ≤ d) (G : Ω → Support d) (hG : Measurable G)
    (hLaw : Measure.map G P = standardLaw d) (u t : Support d)
    (hut : @inner ℝ (Support d) _ u t = 0)
    (beta : ℝ → ℝ) (hbeta : Measurable beta)
    (hRange : ∀ x : ℝ, beta x ∈ Set.Icc (0 : ℝ) 1),
    let X : Ω → ℝ := fun omega => @inner ℝ (Support d) _ u (G omega)
    let Y : Ω → ℝ := fun omega => @inner ℝ (Support d) _ t (G omega)
    Integrable (fun omega => Real.exp (Y omega)) P ∧
      Integrable (fun omega => beta (X omega) * Real.exp (Y omega)) P ∧
      (∫ omega, beta (X omega) * Real.exp (Y omega) ∂P) =
        (∫ omega, beta (X omega) ∂P) * Real.exp (‖t‖ ^ (2 : ℕ) / 2) := by
  /- @proof-region region.target-node.session.576578b89179219c begin -/
  intro Ω _ P _ d hd G hG hLaw u t hut beta hbeta hRange
  dsimp only
  have hm (v : Support d) : Measurable (fun z : Support d => @inner ℝ _ _ v z) := by
    fun_prop
  have hme : Measurable (fun z : Support d => Real.exp (@inner ℝ _ _ t z)) :=
    Real.continuous_exp.measurable.comp (hm t)
  have hmb : Measurable (fun z : Support d => beta (@inner ℝ _ _ u z)) := hbeta.comp (hm u)
  have hmf := hmb.mul hme
  let e := (EuclideanSpace.equiv (Fin d) ℝ).symm
  let mu := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d
  have hem : Measurable e := by fun_prop
  have hmu : standardLaw d = Measure.map e mu := rfl
  let a : Fin d → ℝ := e.symm t
  let k : ℝ := ‖t‖ ^ 2 / 2
  let tilt : (Fin d → ℝ) → ENNReal := fun x =>
    ENNReal.ofReal (Real.exp (@inner ℝ _ _ t (e x) - k))
  have htiltm : Measurable tilt := by
    dsimp only [tilt]
    exact (Real.continuous_exp.measurable.comp (((hm t).comp hem).sub measurable_const)).ennreal_ofReal
  have hshift (x : Fin d → ℝ) : beta (@inner ℝ _ _ u (e (x + a))) =
      beta (@inner ℝ _ _ u (e x)) := by
    rw [e.map_add, inner_add_right]
    have ha : e a = t := e.apply_symm_apply t
    rw [ha, hut, add_zero]
  let weight (c y : ℝ) := ENNReal.ofReal (Real.exp (c * y - c ^ 2 / 2))
  have hweight (c : ℝ) : Measurable (weight c) := by
    dsimp only [weight]
    fun_prop
  have hweightMap (c : ℝ) : (gaussianReal 0 1).withDensity (weight c) =
      Measure.map (fun y : ℝ => y + c) (gaussianReal 0 1) := by
    rw [gaussianReal_map_add_const, zero_add]
    have h := (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianReal_shift_density_moments
      1 (by norm_num) 0 c).2.1
    dsimp only at h
    simp only [sub_zero, inv_one, one_mul] at h
    have hv : (1 : ℝ).toNNReal = 1 := by norm_num
    rw [hv] at h
    rw [h]
    congr 1
    funext y
    dsimp only [weight]
    congr 2
    ring
  have htiltProd (x : Fin d → ℝ) : tilt x = ∏ i, weight (a i) (x i) := by
    have ha : WithLp.toLp 2 a = t := e.apply_symm_apply t
    have hn : ‖t‖ ^ 2 = ∑ i, a i ^ 2 := by
      rw [← ha, PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    have hi : @inner ℝ _ _ t (e x) = ∑ i, a i * x i := by
      change @inner ℝ _ _ t (WithLp.toLp 2 x) = _
      rw [← ha, EuclideanSpace.inner_toLp_toLp]
      simp [dotProduct, mul_comm]
    dsimp only [tilt, weight, k]
    rw [hi, hn, Finset.sum_div, ← Finset.sum_sub_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  have hmuPi : mu = Measure.pi (fun _ : Fin d => gaussianReal 0 1) := rfl
  have hshiftm : Measurable (fun x : Fin d → ℝ => x + a) := by fun_prop
  have htiltMap : mu.withDensity tilt = Measure.map (fun x => x + a) mu := by
    rw [hmuPi]
    have hp (i : Fin d) : Measure.map (fun z : ℝ => z + a i) (gaussianReal 0 1) =
        gaussianReal (a i) 1 := by rw [gaussianReal_map_add_const, zero_add]
    letI (i : Fin d) : SigmaFinite (Measure.map (fun z : ℝ => z + a i) (gaussianReal 0 1)) := by
      rw [hp i]
      infer_instance
    have hh (i : Fin d) : Measurable (fun z : ℝ => z + a i) := by fun_prop
    change (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).withDensity tilt =
      Measure.map (fun x : Fin d → ℝ => fun i => x i + a i) (Measure.pi (fun _ : Fin d => gaussianReal 0 1))
    rw [Measure.pi_map_pi (fun i => (hh i).aemeasurable)]
    symm
    apply Measure.pi_eq
    intro s hs
    have hs' : MeasurableSet (Set.univ.pi s) := MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i)
    let b (i : Fin d) := (s i).indicator (weight (a i))
    have hb (i : Fin d) : Measurable (b i) := (hweight (a i)).indicator (hs i)
    have hind : iIndepFun (fun i (x : Fin d → ℝ) => b i (x i))
        (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) :=
      iIndepFun_pi (fun i => (hb i).aemeasurable)
    rw [withDensity_apply tilt hs', ← lintegral_indicator hs']
    calc
      _ = ∫⁻ x : Fin d → ℝ, ∏ i, b i (x i) ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ Set.univ.pi s
        · have hx' (i : Fin d) : x i ∈ s i := hx i (Set.mem_univ i)
          simp [b, hx, hx', htiltProd]
        · have hx' : ∃ i, x i ∉ s i := by
            by_contra! hn
            exact hx (fun i _ => hn i)
          obtain ⟨i, hi⟩ := hx'
          simp only [Set.indicator_of_notMem hx]
          symm
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [b, hi]
      _ = ∏ i, ∫⁻ x : Fin d → ℝ, b i (x i) ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1) :=
        lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
          (fun i => (hb i).comp (measurable_pi_apply i))
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        rw [(measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).lintegral_comp (hb i)]
        rw [← hweightMap, withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  have htiltFinite : ∀ᵐ x ∂mu, tilt x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hreal (x : Fin d → ℝ) : (tilt x).toReal =
      Real.exp (@inner ℝ _ _ t (e x) - k) := ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hexp (x : Fin d → ℝ) : Real.exp (@inner ℝ _ _ t (e x)) =
      Real.exp k * (tilt x).toReal := by
    rw [hreal, ← Real.exp_add]
    congr 1
    ring
  letI : IsProbabilityMeasure mu := by
    rw [hmuPi]
    infer_instance
  letI : IsProbabilityMeasure (mu.withDensity tilt) := by
    rw [htiltMap]
    exact Measure.isProbabilityMeasure_map hshiftm.aemeasurable
  have heCoord : Integrable (fun x => Real.exp (@inner ℝ _ _ t (e x))) mu := by
    have hg := (integrable_withDensity_iff htiltm htiltFinite (g := fun _ => (1 : ℝ))).mp
      (integrable_const 1)
    simp only [one_mul] at hg
    simpa only [hexp] using hg.const_mul (Real.exp k)
  have hfCoord : (∫ x, beta (@inner ℝ _ _ u (e x)) * Real.exp (@inner ℝ _ _ t (e x)) ∂mu) =
      (∫ x, beta (@inner ℝ _ _ u (e x)) ∂mu) * Real.exp (‖t‖ ^ 2 / 2) := by
    let b : (Fin d → ℝ) → ℝ := fun x => beta (@inner ℝ _ _ u (e x))
    have hb : Measurable b := hmb.comp hem
    have hchange : (∫ x, b x ∂mu.withDensity tilt) = ∫ x, b x ∂mu := by
      rw [htiltMap, integral_map hshiftm.aemeasurable hb.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall hshift)
    have hint := integral_withDensity_eq_integral_toReal_smul htiltm htiltFinite b
    change (∫ x, b x * Real.exp (@inner ℝ _ _ t (e x)) ∂mu) =
      (∫ x, b x ∂mu) * Real.exp k
    calc
      _ = ∫ x, Real.exp k * ((tilt x).toReal • b x) ∂mu := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hexp]
        change b x * (Real.exp k * (tilt x).toReal) = Real.exp k * ((tilt x).toReal * b x)
        ring
      _ = _ := by rw [integral_const_mul, ← hint, hchange, mul_comm]
  have he : Integrable (fun z : Support d => Real.exp (@inner ℝ _ _ t z)) (standardLaw d) := by
    rw [hmu]
    exact (integrable_map_measure hme.aestronglyMeasurable hem.aemeasurable).mpr heCoord
  have hf : (∫ z : Support d, beta (@inner ℝ _ _ u z) * Real.exp (@inner ℝ _ _ t z) ∂standardLaw d) =
      (∫ z : Support d, beta (@inner ℝ _ _ u z) ∂standardLaw d) * Real.exp (‖t‖ ^ 2 / 2) := by
    rw [hmu, integral_map hem.aemeasurable hmf.aestronglyMeasurable,
      integral_map hem.aemeasurable hmb.aestronglyMeasurable]
    exact hfCoord
  have heP : Integrable (fun w => Real.exp (@inner ℝ _ _ t (G w))) P := by
    rw [← hLaw] at he
    exact (integrable_map_measure hme.aestronglyMeasurable hG.aemeasurable).mp he
  refine ⟨heP, heP.mono' (hmf.comp hG).aestronglyMeasurable ?_, ?_⟩
  · filter_upwards with w
    have hb := hRange (@inner ℝ _ _ u (G w))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hb.2
  · rw [← hLaw] at hf
    rw [integral_map hG.aemeasurable hmf.aestronglyMeasurable,
      integral_map hG.aemeasurable hmb.aestronglyMeasurable] at hf
    exact hf
  /- @proof-region region.target-node.session.576578b89179219c end -/

end

end Statlib.Imported

