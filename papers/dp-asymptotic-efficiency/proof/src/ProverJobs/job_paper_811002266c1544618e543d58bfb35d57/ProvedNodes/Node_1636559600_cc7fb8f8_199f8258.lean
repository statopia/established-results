import Lean
import ProverJobs.job_paper_811002266c1544618e543d58bfb35d57.Vocabulary
import ProverJobs.job_paper_811002266c1544618e543d58bfb35d57.Base

namespace PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PrivacyDominated then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PrivacyDominated))
open _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated
open PrivacyDominated

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PrivacyDominated then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PrivacyDominated))
open _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated

set_option autoImplicit false in
theorem centered_score_class_cc7fb8f8 : ∀ {X : Type*} [MeasurableSpace X] {p : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta)
    (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x : X ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hL1 : L1Regularity mu (P theta0 : Measure X) density Theta theta0 score),
    ∀ h : Vec p, ∃! f : TangentSpace (P theta0 : Measure X),
      (f.val : X → ℝ) =ᵐ[(P theta0 : Measure X)] scoreEval score h := by
  /- @proof-region region.target-node.session.3ea8e55326739c7f begin -/
  intro X _ p Theta hopen theta0 hzero P mu density hdensity score hscore hL1 h
  obtain ⟨hInt, hRem⟩ := hL1
  have hd : ∀ theta ∈ Theta, Integrable (density theta) mu ∧
      (∫ x, density theta x ∂mu) = 1 := by
    intro theta htheta
    obtain ⟨hm, hn, he⟩ := hdensity theta htheta
    have hmass : (∫⁻ x, ENNReal.ofReal (density theta x) ∂mu) = 1 := by
      have hu : (P theta : Measure X) Set.univ = 1 :=
        IsProbabilityMeasure.measure_univ
      rw [he, withDensity_apply _ MeasurableSet.univ] at hu
      simpa using hu
    have hi : Integrable (density theta) mu :=
      ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).2 (by simp [hmass])⟩
    refine ⟨hi, ?_⟩
    have heq := ofReal_integral_eq_lintegral_ofReal hi hn
    rw [hmass] at heq
    have hnon : 0 ≤ ∫ x, density theta x ∂mu := by
      exact integral_nonneg_of_ae hn
    simpa [ENNReal.toReal_ofReal hnon] using congrArg ENNReal.toReal heq
  obtain ⟨hm0, hn0, he0⟩ := hdensity theta0 hzero
  have hm0' : Measurable (fun x => ENNReal.ofReal (density theta0 x)) := by
    fun_prop
  have hfin0 : ∀ᵐ x ∂mu, ENNReal.ofReal (density theta0 x) < ⊤ := by
    filter_upwards [] with x
    simp
  have hprod : Integrable (fun x => scoreEval score h x * density theta0 x) mu := by
    have hi := hInt h
    rw [he0] at hi
    apply (integrable_congr ?_).mp ((integrable_withDensity_iff hm0' hfin0).mp hi)
    filter_upwards [hn0] with x hx
    rw [ENNReal.toReal_ofReal hx]
  have hmean : (∫ x, scoreEval score h x ∂(P theta0 : Measure X)) =
      ∫ x, scoreEval score h x * density theta0 x ∂mu := by
    rw [he0, integral_withDensity_eq_integral_toReal_smul hm0' hfin0]
    apply integral_congr_ae
    filter_upwards [hn0] with x hx
    rw [ENNReal.toReal_ofReal hx]
    exact mul_comm _ _
  have hz : (∫ x, scoreEval score h x * density theta0 x ∂mu) = 0 := by
    let D : Set (Vec p) := {t | theta0 + t ∈ Theta}
    have hcont : Continuous (fun t : Vec p => theta0 + t) := by fun_prop
    have hD : IsOpen D := hopen.preimage hcont
    have hD0 : (0 : Vec p) ∈ D := by simpa [D] using hzero
    have hray : Tendsto (fun r : ℝ => r • h) (nhdsWithin 0 (Set.Ioi 0 : Set ℝ))
        (nhdsWithin 0 D) := by
      rw [hD.nhdsWithin_eq hD0]
      have hc : Continuous (fun r : ℝ => r • h) := by fun_prop
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto
      simpa using ht.mono_left nhdsWithin_le_nhds
    have hscale (r : ℝ) (x : X) : scoreEval score (r • h) x = r * scoreEval score h x := by
      simp only [scoreEval, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    let a : ℝ := ∫ x, scoreEval score h x * density theta0 x ∂mu
    change a = 0
    suffices hb : ∀ c : ℝ, 0 < c → |a| ≤ c * ‖h‖ by
      have ha : |a| ≤ 0 := by
        apply le_of_forall_pos_le_add
        intro e he
        have hn : 0 < ‖h‖ + 1 := by positivity
        have hc := hb (e / (‖h‖ + 1)) (div_pos he hn)
        have hm : e / (‖h‖ + 1) * ‖h‖ ≤ e := by
          calc
            e / (‖h‖ + 1) * ‖h‖ ≤ e / (‖h‖ + 1) * (‖h‖ + 1) := by
              exact mul_le_mul_of_nonneg_left (by linarith) (div_pos he hn).le
            _ = e := by field_simp
        linarith
      exact abs_nonpos_iff.mp ha
    intro c hc
    have hev := hRem c hc
    change (∀ᶠ t in nhdsWithin (0 : Vec p) D,
      (∫⁻ x : X, ENNReal.ofReal
        |density (theta0 + t) x - density theta0 x - scoreEval score t x * density theta0 x|
        ∂mu) ≤ ENNReal.ofReal (c * ‖t‖)) at hev
    have hmem : ∀ᶠ t in nhdsWithin (0 : Vec p) D, t ∈ D := self_mem_nhdsWithin
    have hpos : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < r := self_mem_nhdsWithin
    obtain ⟨r, hr, hrt, hre⟩ := (hpos.and (hray.eventually (hmem.and hev))).exists
    have htheta : theta0 + r • h ∈ Theta := hrt
    let R : X → ℝ := fun x => density (theta0 + r • h) x - density theta0 x -
      r * (scoreEval score h x * density theta0 x)
    have hR : Integrable R mu :=
      ((hd _ htheta).1.sub (hd _ hzero).1).sub (hprod.const_mul r)
    have hRI : (∫ x, R x ∂mu) = -(r * a) := by
      calc
        (∫ x, R x ∂mu) =
            (∫ x, density (theta0 + r • h) x - density theta0 x ∂mu) -
              (∫ x, r * (scoreEval score h x * density theta0 x) ∂mu) :=
          integral_sub ((hd _ htheta).1.sub (hd _ hzero).1) (hprod.const_mul r)
        _ = -(r * a) := by
          rw [integral_sub (hd _ htheta).1 (hd _ hzero).1,
            (hd _ htheta).2, (hd _ hzero).2, integral_const_mul, sub_self, zero_sub]
    have hRabs : Integrable (fun x => |R x|) mu := by
      simpa only [Real.norm_eq_abs] using hR.norm
    have hRnon : 0 ≤ᶠ[ae mu] (fun x => |R x|) := by
      filter_upwards [] with x
      exact abs_nonneg _
    have hRb : (∫ x, |R x| ∂mu) ≤ c * ‖r • h‖ := by
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le (norm_nonneg _))).1
      rw [ofReal_integral_eq_lintegral_ofReal hRabs hRnon]
      simpa only [R, hscale, mul_assoc] using hre
    have hbound : r * |a| ≤ r * (c * ‖h‖) := by
      calc
        r * |a| = ‖∫ x, R x ∂mu‖ := by
          rw [hRI, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hr]
        _ ≤ ∫ x, |R x| ∂mu := by
          simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := mu) R)
        _ ≤ c * ‖r • h‖ := hRb
        _ = r * (c * ‖h‖) := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]; ring
    exact le_of_mul_le_mul_left hbound hr
  refine ⟨⟨(hInt h).toL1 _, ?_⟩, (hInt h).coeFn_toL1, ?_⟩
  · exact (integral_congr_ae (hInt h).coeFn_toL1).trans (hmean.trans hz)
  · intro g hg
    apply Subtype.ext
    exact Lp.ext (hg.trans (hInt h).coeFn_toL1.symm)
  /- @proof-region region.target-node.session.3ea8e55326739c7f end -/

end Statlib.Imported

