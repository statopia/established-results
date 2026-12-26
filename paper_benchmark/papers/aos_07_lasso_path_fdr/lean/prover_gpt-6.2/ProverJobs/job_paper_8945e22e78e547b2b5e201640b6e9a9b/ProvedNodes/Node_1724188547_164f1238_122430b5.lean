import Lean
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Vocabulary
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Base
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.ProvedNodes.Node_1429743153_2b7e6cf7_554ed42c
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.ProvedNodes.Node_3255167397_15c9e10b_991f1957

namespace PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

set_option autoImplicit false in
theorem state_normalization_164f1238 : ∀ (eps tau alpha : ℝ) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (hTau : 0 < tau) (hAlpha : 0 < alpha)
    (nu : Measure ℝ) (hNu : LassoNonzeroPrior nu),
    let gamma : Measure ℝ := gaussianReal 0 1
    let mu : Measure ℝ := lassoPriorFromNonzero eps nu
    let x : ℝ → ℝ := fun t => gamma.real {w : ℝ | alpha < |t + w|}
    let r : ℝ → ℝ := fun t =>
      ∫ w : ℝ, (lassoSoftThreshold alpha (t + w) - t) ^ 2 ∂gamma
    let S : ℝ → ℝ := fun b => |b| / tau
    let p : ℝ := ∫ b : ℝ, x (S b) ∂nu
    let Q : ℝ := (1 - eps) * (2 * lassoPhi (-alpha)) + eps * p
    let R : ℝ := (1 - eps) * (2 * lassoH alpha) + eps * (∫ b : ℝ, r (S b) ∂nu)
    Integrable (fun b : ℝ => x (S b)) nu ∧
    Integrable (fun b : ℝ => r (S b)) nu ∧
    lassoSelectionProbability nu alpha tau = p ∧
    lassoSelectionProbability mu alpha tau = Q ∧
    (∫ bw : ℝ × ℝ,
      (lassoSoftThreshold (alpha * tau) (bw.1 + tau * bw.2) - bw.1) ^ 2
      ∂(mu.prod gamma)) = tau ^ 2 * R := by
  /- @proof-region region.target-node.session.df2f013d614ca019 begin -/
  intro eps tau alpha hEpsPos hEpsLt hTau hAlpha nu hNu gamma mu x r S p Q R
  letI : IsProbabilityMeasure nu := hNu.1
  have hProfiles := scalar_shift_profiles_15c9e10b alpha hAlpha
  rcases hProfiles with ⟨hxEven, hrEven, hxDiff, hrDiff, _, _, _, hZero, _, _, _⟩
  have hx0 : x 0 = 2 * lassoPhi (-alpha) := congrArg Prod.fst hZero
  have hr0 : r 0 = 2 * lassoH alpha := congrArg Prod.snd hZero
  have heven (f : ℝ → ℝ) (hf : Function.Even f) (b : ℝ) : f (b / tau) = f (S b) := by
    change f (b / tau) = f (|b| / tau)
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg hb]
    · rw [abs_of_neg hb, neg_div, hf]
  let A : Set (ℝ × ℝ) := {bw | alpha * tau < |bw.1 + tau * bw.2|}
  have hA : MeasurableSet A := by
    have hc : Continuous (fun bw : ℝ × ℝ => |bw.1 + tau * bw.2|) :=
      (continuous_fst.add (continuous_const.mul continuous_snd)).abs
    exact measurableSet_lt measurable_const hc.measurable
  have hscale (b w : ℝ) : b + tau * w = tau * (b / tau + w) := by
    field_simp
  have hcross (b w : ℝ) : (b, w) ∈ A ↔ alpha < |b / tau + w| := by
    change alpha * tau < |b + tau * w| ↔ _
    rw [hscale, abs_mul, abs_of_pos hTau, mul_comm alpha tau]
    constructor <;> intro h <;> nlinarith
  let I : ℝ × ℝ → ℝ := A.indicator 1
  have hI (m : Measure ℝ) [IsFiniteMeasure m] : Integrable I (m.prod gamma) := by
    apply Integrable.of_bound ((measurable_const.indicator hA).aestronglyMeasurable) 1
    filter_upwards with z
    change ‖A.indicator (fun _ => (1 : ℝ)) z‖ ≤ 1
    by_cases hz : z ∈ A <;> simp [hz]
  have hSlice (b : ℝ) : (∫ w, I (b,w) ∂gamma) = x (S b) := by
    have hm : MeasurableSet {w : ℝ | alpha < |b / tau + w|} :=
      measurableSet_lt measurable_const (continuous_const.add continuous_id).abs.measurable
    rw [← heven x hxEven b]
    change _ = gamma.real {w : ℝ | alpha < |b / tau + w|}
    rw [← integral_indicator_one hm]
    congr 1
    funext w
    by_cases hw : (b,w) ∈ A
    · have hw' := (hcross b w).mp hw
      simp [I, hw, hw']
    · have hw' : ¬ alpha < |b / tau + w| := fun h => hw ((hcross b w).mpr h)
      simp [I, hw, hw']
  have hxInt : Integrable (fun b => x (S b)) nu := by
    simpa only [hSlice] using (hI nu).integral_prod_left
  have hSel (m : Measure ℝ) [IsFiniteMeasure m] :
      lassoSelectionProbability m alpha tau = ∫ b, x (S b) ∂m := by
    change (m.prod gamma).real A = _
    rw [← integral_indicator_one hA, integral_prod I (hI m)]
    simp only [hSlice]
  have hForm (a : ℝ) (ha : 0 ≤ a) (y : ℝ) :
      lassoSoftThreshold a y = max (y - a) 0 - max (-y - a) 0 := by
    rcases lt_trichotomy y 0 with hy | hy | hy
    · simp [lassoSoftThreshold, Real.sign_of_neg hy, abs_of_neg hy,
        max_eq_right (show y - a ≤ 0 by linarith)]
    · subst y
      simp [lassoSoftThreshold, max_eq_right (show -a ≤ 0 by linarith)]
    · simp [lassoSoftThreshold, Real.sign_of_pos hy, abs_of_pos hy,
        max_eq_right (show -y - a ≤ 0 by linarith)]
  have hHom (y : ℝ) : lassoSoftThreshold (alpha * tau) (tau * y) =
      tau * lassoSoftThreshold alpha y := by
    have hmax (z : ℝ) : max (tau * z) 0 = tau * max z 0 := by
      simpa only [mul_zero] using (mul_max_of_nonneg z 0 hTau.le).symm
    rw [hForm _ (by positivity), hForm _ hAlpha.le,
      show tau * y - alpha * tau = tau * (y - alpha) by ring,
      show -(tau * y) - alpha * tau = tau * (-y - alpha) by ring,
      hmax, hmax, mul_sub]
  have hErr (y : ℝ) : |lassoSoftThreshold alpha y - y| ≤ alpha := by
    rw [hForm _ hAlpha.le, abs_le]
    by_cases hy : 0 ≤ y
    · rw [max_eq_right (show -y - alpha ≤ 0 by linarith)]
      rcases le_or_gt (y - alpha) 0 with h | h
      · rw [max_eq_right h]; constructor <;> linarith
      · rw [max_eq_left h.le]; constructor <;> linarith
    · rw [max_eq_right (show y - alpha ≤ 0 by linarith)]
      rcases le_or_gt (-y - alpha) 0 with h | h
      · rw [max_eq_right h]; constructor <;> linarith
      · rw [max_eq_left h.le]; constructor <;> linarith
  let F : ℝ × ℝ → ℝ := fun z =>
    (lassoSoftThreshold alpha (z.1 / tau + z.2) - z.1 / tau) ^ 2
  have hFcont : Continuous F := by
    have hb : Continuous (fun z : ℝ × ℝ => z.1 / tau) := continuous_fst.div_const tau
    have hy : Continuous (fun z : ℝ × ℝ => z.1 / tau + z.2) := hb.add continuous_snd
    simp only [F, hForm _ hAlpha.le]
    exact ((((hy.sub continuous_const).max continuous_const).sub
      ((hy.neg.sub continuous_const).max continuous_const)).sub hb).pow 2
  have hBound (z : ℝ × ℝ) : ‖F z‖ ≤ 2 * (z.2 ^ 2 + alpha ^ 2) := by
    let y := z.1 / tau + z.2
    let e := lassoSoftThreshold alpha y - y
    have he : -alpha ≤ e ∧ e ≤ alpha := abs_le.mp (hErr y)
    have he2 : e ^ 2 ≤ alpha ^ 2 := by
      have hh := mul_nonneg (sub_nonneg.mpr he.2) (show 0 ≤ alpha + e by linarith [he.1])
      nlinarith only [hh]
    have hEq : F z = (e + z.2) ^ 2 := by dsimp [F, e, y]; ring
    rw [hEq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith only [he2, sq_nonneg (e - z.2)]
  have hg2 : Integrable (fun w : ℝ => w ^ 2) gamma :=
    gaussian_tail_calculus_2b7e6cf7.2.2.2.2.2.2.1
  have hEnv : Integrable (fun w : ℝ => 2 * (w ^ 2 + alpha ^ 2)) gamma :=
    (hg2.add (integrable_const (alpha ^ 2))).const_mul 2
  have hF (m : Measure ℝ) [IsFiniteMeasure m] : Integrable F (m.prod gamma) :=
    (hEnv.comp_snd m).mono' hFcont.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall hBound)
  have hFSlice (b : ℝ) : (∫ w, F (b,w) ∂gamma) = r (S b) := heven r hrEven b
  have hrInt : Integrable (fun b => r (S b)) nu := by
    simpa only [hFSlice] using (hF nu).integral_prod_left
  have hOrig (z : ℝ × ℝ) :
      (lassoSoftThreshold (alpha * tau) (z.1 + tau * z.2) - z.1) ^ 2 = tau ^ 2 * F z := by
    rw [hscale, hHom]
    have hz : tau * (z.1 / tau) = z.1 := by field_simp
    change (tau * lassoSoftThreshold alpha (z.1 / tau + z.2) - z.1) ^ 2 = _
    calc
      _ = (tau * (lassoSoftThreshold alpha (z.1 / tau + z.2) - z.1 / tau)) ^ 2 := by
        rw [mul_sub, hz]
      _ = _ := by simp only [F, mul_pow]
  letI : IsFiniteMeasure mu := ⟨by
    change (lassoPriorFromNonzero eps nu) Set.univ < ⊤
    rw [lassoPriorFromNonzero, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    change ENNReal.ofReal eps * nu Set.univ +
      ENNReal.ofReal (1 - eps) * (Measure.dirac (0 : ℝ)) Set.univ < ⊤
    rw [Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top
      (measure_lt_top nu _), ENNReal.ofReal_ne_top.lt_top⟩⟩
  have hMix (f : ℝ → ℝ) (hf : Integrable f nu) :
      (∫ b, f b ∂mu) = (1 - eps) * f 0 + eps * (∫ b, f b ∂nu) := by
    have hd : Integrable f (Measure.dirac 0) := integrable_dirac (by simp)
    change (∫ b, f b ∂(ENNReal.ofReal eps • nu +
      ENNReal.ofReal (1 - eps) • Measure.dirac 0)) = _
    rw [integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
      (hd.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hEpsPos.le,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hEpsLt.le)]
    change eps * (∫ b, f b ∂nu) + (1 - eps) * f 0 = _
    exact add_comm _ _
  have hS0 : S 0 = 0 := by simp [S]
  refine ⟨hxInt, hrInt, hSel nu, ?_, ?_⟩
  · rw [hSel mu, hMix _ hxInt, hS0, hx0]
  · simp_rw [hOrig]
    rw [integral_const_mul, integral_prod F (hF mu)]
    simp only [hFSlice]
    rw [hMix _ hrInt, hS0, hr0]
  /- @proof-region region.target-node.session.df2f013d614ca019 end -/

end

end Statlib.Imported

