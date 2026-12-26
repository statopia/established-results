import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ProvedNodes.Node_1907502875_6e46781c_cdef88d1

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
theorem single_face_tilted_mean_36bcb506 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d : ℕ) (hd : 1 ≤ d) (G : Ω → Support d) (hG : Measurable G)
    (hLaw : Measure.map G P = standardLaw d)
    (u : Support d) (hu : ‖u‖ = 1)
    (beta : ℝ → ℝ) (w : Support d → ℝ)
    (hbeta : Measurable beta) (hw : Measurable w)
    (hbeta_range : ∀ t : ℝ, beta t ∈ Set.Icc (0 : ℝ) 1)
    (hw_range : ∀ g : Support d, w g ∈ Set.Icc (0 : ℝ) 1)
    (hdom : ∀ g : Support d, w g ≤ beta (@inner ℝ (Support d) _ u g))
    (hpw : 0 < ∫ omega : Ω, w (G omega) ∂P),
    let pw : ℝ := ∫ omega : Ω, w (G omega) ∂P
    let pb : ℝ := ∫ omega : Ω, beta (@inner ℝ (Support d) _ u (G omega)) ∂P
    let muw : Support d := pw⁻¹ • (∫ omega : Ω, w (G omega) • G omega ∂P)
    pw * ‖muw‖ ^ 2 ≤
      (∫ omega : Ω, w (G omega) * (@inner ℝ (Support d) _ u (G omega)) ^ 2 ∂P) +
        2 * pw * Real.log (pb / pw) := by
  /- @proof-region region.target-node.session.79dddb63bd93542f begin -/
  intro Ω _ P _ d hd G hG hLaw u hu beta w hbeta hw hbeta_range hw_range hdom hpw
  intro pw pb muw
  let a : ℝ := @inner ℝ (Support d) _ u muw
  let t : Support d := muw - a • u
  have huu : @inner ℝ (Support d) _ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  have hut : @inner ℝ (Support d) _ u t = 0 := by
    change @inner ℝ (Support d) _ u (muw - a • u) = 0
    rw [inner_sub_right]
    have haux : @inner ℝ (Support d) _ u (a • u) = a := by
      rw [inner_smul_right, huu, mul_one]
    rw [haux]
    exact sub_self a
  have htu : @inner ℝ (Support d) _ t u = 0 := by
    rw [real_inner_comm]
    exact hut
  have htm : @inner ℝ (Support d) _ t muw = ‖t‖ ^ 2 := by
    have hsplit : muw = t + a • u := by dsimp [t]; abel
    conv_lhs => rw [hsplit]
    rw [inner_add_right, inner_smul_right, htu, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have hnorm : ‖muw‖ ^ 2 = a ^ 2 + ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hsplit : muw = t + a • u := by dsimp [t]; abel
    have hsum : @inner ℝ (Support d) _ muw muw =
        @inner ℝ (Support d) _ (t + a • u) muw := congrArg (fun x => @inner ℝ (Support d) _ x muw) hsplit
    rw [hsum, inner_add_left, inner_smul_left, htm]
    change ‖t‖ ^ 2 + a * a = a ^ 2 + ‖t‖ ^ 2
    ring
  have hpw' : 0 < pw := hpw
  let W : Ω → ℝ := fun omega => w (G omega)
  let X : Ω → ℝ := fun omega => @inner ℝ (Support d) _ u (G omega)
  let Y : Ω → ℝ := fun omega => @inner ℝ (Support d) _ t (G omega)
  have hWm : Measurable W := hw.comp hG
  have hXm : Measurable X := (innerSL ℝ u).continuous.measurable.comp hG
  have hYm : Measurable Y := (innerSL ℝ t).continuous.measurable.comp hG
  have hW0 (omega : Ω) : 0 ≤ W omega := (hw_range (G omega)).1
  have hW1 (omega : Ω) : ‖W omega‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hW0 omega)]
    exact (hw_range (G omega)).2
  have hWi : Integrable W P := by
    apply (integrable_const (1 : ℝ)).mono' hWm.aestronglyMeasurable
    exact Filter.Eventually.of_forall hW1
  have hProj (L : Support d →L[ℝ] ℝ) :
      ∃ v : NNReal, Measure.map L (standardLaw d) = gaussianReal 0 v := by
    let e := EuclideanSpace.equiv (Fin d) ℝ
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    let c : Fin d → ℝ := fun i => L (b i)
    have heq : (L : Support d → ℝ) ∘ e.symm = fun z => ∑ i, c i * z i := by
      funext z
      have hrep : (∑ i : Fin d, z i • b i) = e.symm z := by
        simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr (e.symm z)
      change L (e.symm z) = _
      rw [← hrep, map_sum]
      simp only [map_smul, smul_eq_mul, c, mul_comm]
    change ∃ v : NNReal, Measure.map L (Measure.map e.symm _) = gaussianReal 0 v
    rw [Measure.map_map L.continuous.measurable e.symm.continuous.measurable, heq]
    exact ⟨_, Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian d hd c⟩
  letI : IsGaussian (standardLaw d) := isGaussian_of_map_eq_gaussianReal fun L => by
    obtain ⟨v, hv⟩ := hProj L
    exact ⟨0, v, hv⟩
  have hGi : Integrable G P := by
    have hi : Integrable (id : Support d → Support d) (Measure.map G P) := by
      rw [hLaw]
      exact IsGaussian.integrable_id
    exact hi.comp_measurable hG
  have hX2i : Integrable (fun omega => X omega ^ 2) P := by
    obtain ⟨v, hv⟩ := hProj (innerSL ℝ u)
    have hmap : Measure.map X P = gaussianReal 0 v := by
      change Measure.map ((innerSL ℝ u : Support d → ℝ) ∘ G) P = _
      rw [← Measure.map_map (innerSL ℝ u).continuous.measurable hG, hLaw, hv]
    have hLp : MemLp (id : ℝ → ℝ) 2 (Measure.map X P) := by
      rw [hmap]
      exact IsGaussian.memLp_two_id
    have hLpX : MemLp X 2 P := hLp.comp_of_map hXm.aemeasurable
    have hi := hLpX.integrable_norm_pow (p := 2) (by decide)
    simpa only [Real.norm_eq_abs, sq_abs] using hi
  have hWGi : Integrable (fun omega => W omega • G omega) P := by
    apply hGi.norm.mono' (hWm.smul hG).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun omega => by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hW1 omega)
  have hmean (v : Support d) :
      (∫ omega : Ω, W omega * @inner ℝ (Support d) _ v (G omega) ∂P) =
        pw * @inner ℝ (Support d) _ v muw := by
    have heq := (innerSL ℝ v).integral_comp_comm hWGi
    simp only [map_smul, innerSL_apply_apply, smul_eq_mul] at heq
    rw [heq]
    change _ = pw * @inner ℝ (Support d) _ v (pw⁻¹ • (∫ omega : Ω, W omega • G omega ∂P))
    rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hpw'.ne', one_mul]
  have hWVi (v : Support d) : Integrable
      (fun omega => W omega * @inner ℝ (Support d) _ v (G omega)) P := by
    have hi := (innerSL ℝ v).integrable_comp hGi
    exact hi.bdd_mul hWm.aestronglyMeasurable (Filter.Eventually.of_forall hW1)
  have hAffine (v : Support d) (c b : ℝ) :
      (∫ omega, c * (W omega * @inner ℝ (Support d) _ v (G omega)) - b * W omega ∂P) =
        c * (pw * @inner ℝ (Support d) _ v muw) - b * pw := by
    rw [integral_sub ((hWVi v).const_mul c) (hWi.const_mul b),
      integral_const_mul, integral_const_mul, hmean]
  have hpar : pw * a ^ 2 ≤
      ∫ omega : Ω, w (G omega) * (@inner ℝ (Support d) _ u (G omega)) ^ 2 ∂P := by
    change pw * a ^ 2 ≤ ∫ omega, W omega * X omega ^ 2 ∂P
    have hpoint (omega : Ω) :
        (2*a) * (W omega * X omega) - a^2 * W omega ≤ W omega * X omega ^ 2 := by
      nlinarith only [mul_nonneg (hW0 omega) (sq_nonneg (X omega - a))]
    calc
      pw * a ^ 2 = (∫ omega, (2*a) * (W omega * X omega) - a^2 * W omega ∂P) := by
        change _ = ∫ omega, (2*a) * (W omega * @inner ℝ (Support d) _ u (G omega)) - a^2 * W omega ∂P
        rw [hAffine]
        change _ = 2 * a * (pw * a) - a^2 * pw
        ring
      _ ≤ _ := integral_mono (((hWVi u).const_mul (2*a)).sub (hWi.const_mul (a^2)))
        (hX2i.bdd_mul hWm.aestronglyMeasurable (Filter.Eventually.of_forall hW1)) hpoint
  have horth : ‖t‖ ^ 2 ≤ 2 * Real.log (pb / pw) := by
    obtain ⟨hExp, hBetaExp, hFactor⟩ :=
      standard_law_orthogonal_projection_mgf_6e46781c P d hd G hG hLaw u t hut beta hbeta hbeta_range
    change Integrable (fun omega => Real.exp (Y omega)) P at hExp
    change Integrable (fun omega => beta (X omega) * Real.exp (Y omega)) P at hBetaExp
    change (∫ omega, beta (X omega) * Real.exp (Y omega) ∂P) =
      pb * Real.exp (‖t‖ ^ 2 / 2) at hFactor
    let s : ℝ := ‖t‖ ^ 2
    have hWei := hExp.bdd_mul hWm.aestronglyMeasurable (Filter.Eventually.of_forall hW1)
    have htangent (omega : Ω) :
        Real.exp s * (W omega * Y omega) - (Real.exp s * (s-1)) * W omega ≤
          W omega * Real.exp (Y omega) := by
      have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Y omega - s)) (Real.exp_pos s).le
      rw [← Real.exp_add, show s + (Y omega - s) = Y omega by ring] at he
      calc
        _ = W omega * (Real.exp s * (Y omega - s + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (hW0 omega)
    have hmgf : pw * Real.exp s ≤ pb * Real.exp (s / 2) := calc
      pw * Real.exp s = (∫ omega, Real.exp s * (W omega * Y omega) -
          (Real.exp s * (s-1)) * W omega ∂P) := by
        change _ = ∫ omega, Real.exp s * (W omega * @inner ℝ (Support d) _ t (G omega)) -
          (Real.exp s * (s-1)) * W omega ∂P
        rw [hAffine, htm]
        change _ = Real.exp s * (pw * s) - Real.exp s * (s-1) * pw
        ring
      _ ≤ (∫ omega, W omega * Real.exp (Y omega) ∂P) :=
        integral_mono (((hWVi t).const_mul (Real.exp s)).sub (hWi.const_mul _)) hWei htangent
      _ ≤ (∫ omega, beta (X omega) * Real.exp (Y omega) ∂P) := by
        apply integral_mono hWei hBetaExp
        intro omega
        exact mul_le_mul_of_nonneg_right (hdom (G omega)) (Real.exp_pos _).le
      _ = _ := hFactor
    have hratio : Real.exp (s / 2) ≤ pb / pw := by
      apply (le_div_iff₀ hpw').2
      have heq : Real.exp s = Real.exp (s / 2) * Real.exp (s / 2) := by
        rw [← Real.exp_add, show s / 2 + s / 2 = s by ring]
      rw [heq, ← mul_assoc, mul_comm pw] at hmgf
      exact le_of_mul_le_mul_right hmgf (Real.exp_pos (s / 2))
    have hl := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hratio)).2 hratio
    change s ≤ 2 * Real.log (pb / pw)
    linarith
  rw [hnorm, mul_add]
  calc
    pw * a ^ 2 + pw * ‖t‖ ^ 2 ≤ _ :=
      add_le_add hpar (mul_le_mul_of_nonneg_left horth hpw'.le)
    _ = _ := by ring
  /- @proof-region region.target-node.session.79dddb63bd93542f end -/

end

end Statlib.Imported

