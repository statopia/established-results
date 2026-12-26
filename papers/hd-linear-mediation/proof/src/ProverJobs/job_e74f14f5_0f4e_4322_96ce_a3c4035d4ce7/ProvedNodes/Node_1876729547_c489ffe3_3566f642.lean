import Statlib.StatFoundation.Convergence.AnalysisTools.LevyContinuity
import Lean
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Vocabulary
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Base
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ProvedNodes.Node_3485803081_8aae10fc_ff9ae25c

namespace PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31
open Mediation31

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31

set_option autoImplicit false in
theorem conditional_gaussian_sum_c489ffe3 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {𝒵 : ℕ → Type*} [∀ k : ℕ, MeasurableSpace (𝒵 k)]
    (Z : (k : ℕ) → Ω → 𝒵 k) (X : ℕ → Ω → ℝ)
    (s : (k : ℕ) → 𝒵 k → NNReal) (h : (k : ℕ) → 𝒵 k → ℝ)
    (hZ : ∀ k : ℕ, Measurable (Z k))
    (hX : ∀ k : ℕ, Measurable (X k))
    (hs : ∀ k : ℕ, Measurable (s k))
    (hh : ∀ k : ℕ, Measurable (h k))
    (hCond : ∀ (k : ℕ) (φ : 𝒵 k × ℝ → ℝ), Measurable φ →
      (∃ C : ℝ, ∀ p : 𝒵 k × ℝ, ‖φ p‖ ≤ C) →
      (∫ ω : Ω, φ (Z k ω, X k ω) ∂μ) =
        ∫ ω : Ω, (∫ x : ℝ, φ (Z k ω, x) ∂(gaussianReal 0 (s k (Z k ω)))) ∂μ)
    (v w : NNReal)
    (hVar : TendstoInMeasure μ (fun (k : ℕ) (ω : Ω) => (s k (Z k ω) : ℝ))
      atTop (fun _ : Ω => (v : ℝ)))
    (hY : Mediation31.ConvergesInLaw μ (fun (k : ℕ) (ω : Ω) => h k (Z k ω))
      ⟨gaussianReal 0 w, inferInstance⟩),
    Mediation31.ConvergesInLaw μ (fun (k : ℕ) (ω : Ω) => X k ω + h k (Z k ω))
      ⟨gaussianReal 0 (v + w), inferInstance⟩ := by
  /- @proof-region region.target-node.session.2d43119a0762821e begin -/
  intro Ω _ μ _ 𝒵 _ Z X s h hZ hX hs hh hCond v w hVar hY
  let Y : ℕ → Ω → ℝ := fun k ω => h k (Z k ω)
  let S : ℕ → Ω → ℝ := fun k ω => X k ω + Y k ω
  have mY (k : ℕ) : Measurable (Y k) := (hh k).comp (hZ k)
  have mS (k : ℕ) : Measurable (S k) := (hX k).add (mY k)
  obtain ⟨aY, cY⟩ := hY
  refine ⟨fun k => (mS k).aemeasurable, ?_⟩
  let P : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
  let PS : ℕ → ProbabilityMeasure ℝ := fun k => P.map (mS k).aemeasurable
  let G : NNReal → ProbabilityMeasure ℝ := fun r => ⟨gaussianReal 0 r, inferInstance⟩
  change Tendsto PS atTop (𝓝 (G (v + w)))
  have hgauss (r : NNReal) (t : ℝ) :
      charFun (gaussianReal 0 r) t = Complex.exp (-(r : ℝ) * (t : ℂ)^2 / 2) := by
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  have hlim (t : ℝ) : Tendsto (fun k => charFun (PS k : Measure ℝ) t) atTop
      (𝓝 (charFun (gaussianReal 0 (v + w)) t)) := by
    let E : ℝ → ℂ := fun x => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
    have cE : Continuous E := by
      dsimp [E]
      fun_prop
    have nE (x : ℝ) : ‖E x‖ = 1 := by
      simp [E, Complex.norm_exp, Complex.mul_re]
    have cfMap (f : Ω → ℝ) (hf : AEMeasurable f μ) :
        charFun ((P.map hf : ProbabilityMeasure ℝ) : Measure ℝ) t =
          ∫ ω, E (f ω) ∂μ := by
      rw [charFun_apply_real]
      change (∫ x, E x ∂Measure.map f μ) = _
      exact integral_map hf cE.measurable.aestronglyMeasurable
    let B : BoundedContinuousFunction ℝ ℂ :=
      BoundedContinuousFunction.ofNormedAddCommGroup E cE 1 (fun x => (nE x).le)
    have cEY : Tendsto (fun k => ∫ ω, E (Y k ω) ∂μ) atTop
        (𝓝 (charFun (gaussianReal 0 w) t)) := by
      have c := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp cY B
      rw [charFun_apply_real]
      change Tendsto (fun k => ∫ ω, E (Y k ω) ∂μ) atTop (𝓝 (∫ x, E x ∂gaussianReal 0 w))
      change Tendsto (fun k => ∫ x, E x ∂Measure.map (Y k) μ)
        atTop (𝓝 (∫ x, E x ∂gaussianReal 0 w)) at c
      have eq (k : ℕ) : (∫ x, E x ∂Measure.map (Y k) μ) = ∫ ω, E (Y k ω) ∂μ :=
        integral_map (aY k) cE.measurable.aestronglyMeasurable
      simpa only [eq] using c
    let K : ℝ → ℂ := fun r => Complex.exp (-(r : ℂ) * (t : ℂ)^2 / 2)
    let V : ℕ → Ω → ℝ := fun k ω => (s k (Z k ω) : ℝ)
    have cK : Continuous K := by
      dsimp [K]
      fun_prop
    have nK (r : ℝ) (hr : 0 ≤ r) : ‖K r‖ ≤ 1 := by
      have expArg : (-(r : ℂ) * (t : ℂ)^2 / 2) = ((-r * t^2 / 2 : ℝ) : ℂ) := by
        push_cast
        norm_num
      dsimp [K]
      rw [expArg, Complex.norm_exp, Complex.ofReal_re]
      have hn : -r * t^2 / 2 ≤ 0 := by
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (sq_nonneg t)) (by norm_num)
      simpa using Real.exp_le_exp.mpr hn
    have mV (k : ℕ) : Measurable (V k) := by
      dsimp [V]
      fun_prop
    have Eadd (x y : ℝ) : E (x + y) = E y * E x := by
      dsimp [E]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have inner (k : ℕ) (ω : Ω) :
        (∫ x, E (x + Y k ω) ∂gaussianReal 0 (s k (Z k ω))) = E (Y k ω) * K (V k ω) := by
      simp_rw [Eadd]
      rw [integral_const_mul]
      congr 1
      rw [← show charFun (gaussianReal 0 (s k (Z k ω))) t =
        (∫ x, E x ∂gaussianReal 0 (s k (Z k ω))) from charFun_apply_real t]
      exact hgauss _ _
    let A : ℕ → Ω → ℂ := fun k ω => E (Y k ω) * K (V k ω)
    have mA (k : ℕ) : Measurable (A k) :=
      (cE.measurable.comp (mY k)).mul (cK.measurable.comp (mV k))
    have nA (k : ℕ) (ω : Ω) : ‖A k ω‖ ≤ 1 := by
      dsimp [A]
      rw [norm_mul, nE, one_mul]
      exact nK _ (by positivity)
    have intA (k : ℕ) : Integrable (A k) μ :=
      Integrable.of_bound (mA k).aestronglyMeasurable 1 (Eventually.of_forall (nA k))
    have charA (k : ℕ) : charFun (PS k : Measure ℝ) t = ∫ ω, A k ω ∂μ := by
      change charFun ((P.map (mS k).aemeasurable : ProbabilityMeasure ℝ) : Measure ℝ) t = _
      rw [cfMap]
      let T : 𝒵 k × ℝ → ℝ := fun p => p.2 + h k p.1
      have mT : Measurable T := measurable_snd.add ((hh k).comp measurable_fst)
      have intS : Integrable (fun ω => E (S k ω)) μ :=
        Integrable.of_bound (cE.measurable.comp (mS k)).aestronglyMeasurable 1
          (Eventually.of_forall fun ω => (nE (S k ω)).le)
      have intF (ω : Ω) : Integrable (fun x => E (x + Y k ω)) (gaussianReal 0 (s k (Z k ω))) :=
        Integrable.of_bound (cE.measurable.comp (measurable_id.add measurable_const)).aestronglyMeasurable 1
          (Eventually.of_forall fun x => (nE (x + Y k ω)).le)
      apply Complex.ext
      · have eq := hCond k (fun p => (E (T p)).re)
          (Complex.reCLM.continuous.measurable.comp (cE.measurable.comp mT))
          ⟨1, fun p => (Complex.abs_re_le_norm _).trans (nE (T p)).le⟩
        change (∫ ω, RCLike.re (E (S k ω)) ∂μ) =
          ∫ ω, (∫ x, RCLike.re (E (x + Y k ω)) ∂gaussianReal 0 (s k (Z k ω))) ∂μ at eq
        simp_rw [fun ω => integral_re (intF ω), inner] at eq
        rw [integral_re intS, integral_re (intA k)] at eq
        exact eq
      · have eq := hCond k (fun p => (E (T p)).im)
          (Complex.imCLM.continuous.measurable.comp (cE.measurable.comp mT))
          ⟨1, fun p => (Complex.abs_im_le_norm _).trans (nE (T p)).le⟩
        change (∫ ω, RCLike.im (E (S k ω)) ∂μ) =
          ∫ ω, (∫ x, RCLike.im (E (x + Y k ω)) ∂gaussianReal 0 (s k (Z k ω))) ∂μ at eq
        simp_rw [fun ω => integral_im (intF ω), inner] at eq
        rw [integral_im intS, integral_im (intA k)] at eq
        exact eq
    let D : ℕ → Ω → ℝ := fun k ω => ‖K (V k ω) - K (v : ℝ)‖
    have cD : Tendsto (fun k => ∫ ω, D k ω ∂μ) atTop (𝓝 0) := by
      apply Filter.tendsto_of_subseq_tendsto
      intro ns hns
      obtain ⟨ms, _, hae⟩ := (hVar.comp hns).exists_seq_tendsto_ae
      refine ⟨ms, ?_⟩
      have cd : Tendsto (fun n => ∫ ω, D (ns (ms n)) ω ∂μ) atTop
          (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
        apply tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
        · intro n
          exact ((cK.measurable.comp (mV _)).sub measurable_const).norm.aestronglyMeasurable
        · exact integrable_const _
        · intro n
          filter_upwards with ω
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [nK (V (ns (ms n)) ω) (by positivity), nK (v : ℝ) (by positivity)])
        · filter_upwards [hae] with ω hω
          have ck := (cK.continuousAt (x := (v : ℝ))).tendsto.comp hω
          have cdiff := (ck.sub (tendsto_const_nhds (x := K (v : ℝ)))).norm
          simpa [D, V, Function.comp_def] using cdiff
      simpa using cd
    let M : ℕ → ℂ := fun k => (∫ ω, E (Y k ω) ∂μ) * K (v : ℝ)
    have cM : Tendsto M atTop (𝓝 (charFun (gaussianReal 0 w) t * K (v : ℝ))) :=
      cEY.mul_const _
    have err (k : ℕ) : ‖(∫ ω, A k ω ∂μ) - M k‖ ≤ ∫ ω, D k ω ∂μ := by
      have intB : Integrable (fun ω => E (Y k ω) * K (v : ℝ)) μ := by
        apply Integrable.of_bound ((cE.measurable.comp (mY k)).mul measurable_const).aestronglyMeasurable 1
        filter_upwards with ω
        change ‖E (Y k ω) * K (v : ℝ)‖ ≤ 1
        rw [norm_mul, nE, one_mul]
        exact nK _ (by positivity)
      dsimp [M]
      rw [← integral_mul_const, ← integral_sub (intA k) intB]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      congr 1
      funext ω
      dsimp [A, D]
      rw [← mul_sub, norm_mul, nE, one_mul]
    have cErr : Tendsto (fun k => (∫ ω, A k ω ∂μ) - M k) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds cD
        (fun _ => norm_nonneg _) err
    have target : charFun (gaussianReal 0 w) t * K (v : ℝ) =
        charFun (gaussianReal 0 (v + w)) t := by
      rw [hgauss w, hgauss (v + w)]
      dsimp [K]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have c := cErr.add cM
    rw [zero_add, target] at c
    simpa only [sub_add_cancel, charA] using c
  have cg : Continuous (fun t : ℝ => charFun (gaussianReal 0 (v + w)) t) := by
    simp only [hgauss]
    fun_prop
  obtain ⟨q, hq, cq⟩ := Statlib.StatFoundation.Convergence.levy_continuity hlim
    (by simp [hgauss]) cg.continuousAt
  have hqG : q = G (v + w) :=
    Statlib.StatFoundation.Convergence.probMeasure_eq_of_charFun_eq hq
  exact hqG ▸ cq
  /- @proof-region region.target-node.session.2d43119a0762821e end -/

end Statlib.Imported

