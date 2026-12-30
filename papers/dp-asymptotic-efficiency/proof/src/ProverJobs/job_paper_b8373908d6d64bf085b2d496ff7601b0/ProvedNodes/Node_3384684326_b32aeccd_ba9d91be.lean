import Lean
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.Vocabulary
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.Base
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.ProvedNodes.Node_1556447516_0f80ef82_f844c7fd

namespace PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FrozenComparison then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FrozenComparison))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison
open FrozenComparison

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FrozenComparison then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FrozenComparison))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison

set_option autoImplicit false in
theorem frozen_dqm_b32aeccd : ∀ {X : Type*} [MeasurableSpace X] {p : ℕ}
    (theta0 : Vec p) (Theta : Set (Vec p))
    (hTheta : Theta ∈ 𝓝 theta0) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (reference : ProbabilityMeasure X)
    (hreference : P theta0 = reference)
    (mu : Measure X) (p0 : X → ℝ)
    (hdensity : FrozenComparison.HasDensity (reference : Measure X) mu p0)
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (reference : Measure X))
    (part : PositivePartition (reference : Measure X))
    (hderiv : HasFDerivWithinAt
      (fun theta : Vec p => categoricalProb part (P theta : Measure X))
      (categoricalDerivative part score) Theta theta0),
    let sPart : X → Vec p := frozenScore part score
    let pPart : Vec p → X → ℝ := fun theta => frozenDensity part (P theta : Measure X) p0
    MemLp sPart 2 (reference : Measure X) ∧ DQM mu pPart Theta theta0 sPart := by
  /- @proof-region region.target-node.session.37309b5b262446f7 begin -/
  intro X _ p theta0 Theta hTheta hzero P reference hreference mu p0 hdensity
    score hscore hscoreL2 part hderiv
  dsimp only
  let m : Fin part.size → Vec p := fun j =>
    (cellProb part j)⁻¹ • (∫ y in cell part j, score y ∂(reference : Measure X))
  have hpos (j : Fin part.size) : 0 < cellProb part j := part.positive j
  have hmeas : Measurable (frozenScore part score) :=
    (measurable_of_countable m).comp part.measurable_label
  refine ⟨MemLp.of_bound hmeas.aestronglyMeasurable (∑ j, ‖m j‖) ?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun x =>
      Finset.single_le_sum (fun j _ => norm_nonneg (m j)) (Finset.mem_univ (part.label x)))
  · let q (j : Fin part.size) (theta : Vec p) : ℝ :=
      (P theta : Measure X).real (cell part j) / cellProb part j
    have hq0 (j : Fin part.size) : q j theta0 = 1 := by
      dsimp [q]
      rw [hreference]
      exact div_self (hpos j).ne'
    have hd0 (x : X) : frozenDensity part (P theta0 : Measure X) p0 x = p0 x := by
      change q (part.label x) theta0 * p0 x = p0 x
      rw [hq0, one_mul]
    have hInt : Integrable score (reference : Measure X) :=
      hscoreL2.integrable (by norm_num)
    have hcoord (j : Fin part.size) (i : Fin p) :
        (∫ y in cell part j, score y i ∂(reference : Measure X)) =
          (∫ y in cell part j, score y ∂(reference : Measure X)) i :=
      (EuclideanSpace.proj i).integral_comp_comm hInt.integrableOn
    have hcat (j : Fin part.size) (t : Vec p) :
        (categoricalDerivative part score t) j / cellProb part j = ∑ i, t i * m j i := by
      change ((Matrix.toEuclideanLin _) t) j / cellProb part j = _
      rw [Matrix.toEuclideanLin_apply]
      change (∑ i : Fin p, (∫ y in cell part j, score y i ∂(reference : Measure X)) * t i) /
        cellProb part j = _
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [hcoord j i]
      change _ = t i * ((cellProb part j)⁻¹ *
        (∫ y in cell part j, score y ∂(reference : Measure X)) i)
      ring
    let L (j : Fin part.size) : Vec p →L[ℝ] ℝ :=
      (cellProb part j)⁻¹ • (EuclideanSpace.proj j).comp (categoricalDerivative part score)
    have hL (j : Fin part.size) (t : Vec p) : L j t = ∑ i, t i * m j i := by
      change (cellProb part j)⁻¹ * (categoricalDerivative part score t) j = _
      rw [mul_comm, ← div_eq_mul_inv, hcat]
    have hq (j : Fin part.size) : HasFDerivAt (q j) (L j) theta0 := by
      have h := (EuclideanSpace.proj j).hasFDerivAt.comp theta0 (hderiv.hasFDerivAt hTheta)
      have h' : HasFDerivAt
          (fun theta : Vec p => (cellProb part j)⁻¹ * (P theta : Measure X).real (cell part j))
          (L j) theta0 := h.const_smul (cellProb part j)⁻¹
      simpa only [q, div_eq_mul_inv, mul_comm] using h'
    let e (j : Fin part.size) (t : Vec p) : ℝ :=
      Real.sqrt (q j (theta0 + t)) - 1 - (1 / 2 : ℝ) * L j t
    have he (j : Fin part.size) : Asymptotics.IsLittleO (𝓝 (0 : Vec p)) (e j) id := by
      have hs : HasDerivAt Real.sqrt (1 / 2 : ℝ) (q j theta0) := by
        rw [hq0]
        simpa using Real.hasDerivAt_sqrt (show (1 : ℝ) ≠ 0 by norm_num)
      have h := hasFDerivAt_iff_isLittleO_nhds_zero.mp (hs.comp_hasFDerivAt theta0 (hq j))
      simpa only [e, hq0, Real.sqrt_one, Function.comp_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, id_eq] using h
    have hsum : Asymptotics.IsLittleO (𝓝 (0 : Vec p)) (fun t => ∑ j, ‖e j t‖) id :=
      Asymptotics.IsLittleO.sum (fun j _ => (he j).norm_left)
    have hq_nonneg (j : Fin part.size) (theta : Vec p) : 0 ≤ q j theta := by
      exact div_nonneg measureReal_nonneg (hpos j).le
    let r (t : Vec p) (x : X) : ℝ :=
      Real.sqrt (frozenDensity part (P (theta0 + t) : Measure X) p0 x) -
        Real.sqrt (frozenDensity part (P theta0 : Measure X) p0 x) -
        (1 / 2 : ℝ) * scoreEval (frozenScore part score) t x *
          Real.sqrt (frozenDensity part (P theta0 : Measure X) p0 x)
    have hr (t : Vec p) (x : X) : r t x = e (part.label x) t * Real.sqrt (p0 x) := by
      have hev : scoreEval (frozenScore part score) t x = L (part.label x) t :=
        (hL (part.label x) t).symm
      change Real.sqrt (q (part.label x) (theta0 + t) * p0 x) - _ - _ = _
      rw [hd0, Real.sqrt_mul (hq_nonneg _ _), hev]
      dsimp only [e]
      ring
    have hdMass : (∫⁻ x, ENNReal.ofReal (p0 x) ∂mu) = 1 := by
      have h := withDensity_apply (μ := mu) (fun x => ENNReal.ofReal (p0 x))
        (s := Set.univ) MeasurableSet.univ
      rw [← hdensity.2.2, IsProbabilityMeasure.measure_univ] at h
      simpa using h.symm
    have hsqrt : eLpNorm (fun x => Real.sqrt (p0 x)) 2 mu = 1 := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      have hintegral : (∫⁻ x, ‖Real.sqrt (p0 x)‖ₑ ^ (2 : ℝ) ∂mu) = 1 := by
        rw [← hdMass]
        apply lintegral_congr_ae
        filter_upwards [hdensity.2.1] with x hx
        rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hx]
      have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [htwo, hintegral, ENNReal.one_rpow]
    have hr_bound (t : Vec p) : (eLpNorm (r t) 2 mu).toReal ≤ ∑ j, ‖e j t‖ := by
      have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := mu)
        (f := r t) (g := fun x => Real.sqrt (p0 x)) (c := ∑ j, ‖e j t‖)
        (Filter.Eventually.of_forall (fun x => by
          rw [hr, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => norm_nonneg (e j t))
              (Finset.mem_univ (part.label x))) (norm_nonneg _))) 2
      rw [hsqrt, mul_one] at h
      have hnonneg : 0 ≤ ∑ j, ‖e j t‖ := Finset.sum_nonneg (fun j _ => norm_nonneg (e j t))
      simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    change Asymptotics.IsLittleO (nhdsWithin 0 {t | theta0 + t ∈ Theta})
      (fun t => (eLpNorm (r t) 2 mu).toReal) id
    apply Asymptotics.IsLittleO.of_bound
    intro c hc
    filter_upwards [(hsum.mono nhdsWithin_le_nhds).bound hc] with t ht
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (hr_bound t).trans ((le_abs_self _).trans ht)
  /- @proof-region region.target-node.session.37309b5b262446f7 end -/

end
end Statlib.Imported

