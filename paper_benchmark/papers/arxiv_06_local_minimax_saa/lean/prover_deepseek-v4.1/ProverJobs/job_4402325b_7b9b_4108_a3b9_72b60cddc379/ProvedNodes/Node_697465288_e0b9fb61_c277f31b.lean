import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem risk_profile_borel_measurable_e0b9fb61 : ∀ (d : ℕ) (n : ℕ) (hn : 1 ≤ n)
    (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_sym : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef)
    (policy : Policy d n Omega),
    Measurable (fun s : Vec d =>
      ∫ x : Fin n → Vec d,
        (supportFunction Omega (localMean n mu s) -
          eucDot (policy.1 x).1 (localMean n mu s))
        ∂(sampleMeasure n (localMean n mu s) Sigma)) := by
  /- @proof-region region.target-node.session.355d85f89d601342 begin -/
  intro d n hn Omega hOmega_compact hOmega_zero mu Sigma hSigma_sym hSigma_psd policy
  let ν0 : Measure (Fin n → Vec d) := sampleMeasure n 0 Sigma
  let Φ : Vec d → (Fin n → Vec d) → ℝ := fun θ y =>
    supportFunction Omega θ - eucDot (policy.1 (fun i => θ + y i)).1 θ
  have hcoord : ∀ θ : Vec d,
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure θ Sigma =
        Measure.map (fun y : Vec d => θ + y)
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure 0 Sigma) := by
    intro θ
    have hSigmaT_psd : Sigmaᵀ.PosSemidef := by
      rwa [hSigma_sym]
    have hhalf : ((1 / 2 : ℝ) • (Sigma + Sigmaᵀ)).PosSemidef :=
      (hSigma_psd.add hSigmaT_psd).smul (by norm_num)
    simp only [Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure,
      dif_pos hhalf, zero_add]
    rw [Measure.map_map]
    · rfl
    · fun_prop
    · fun_prop
  have hΦ_int_meas : Measurable (fun θ : Vec d => ∫ y, Φ θ y ∂ν0) := by
    haveI hg0_finite :
        IsFiniteMeasure
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure 0 Sigma) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      split_ifs
      · infer_instance
      · infer_instance
    haveI hν0_finite : IsFiniteMeasure ν0 := by
      dsimp [ν0, sampleMeasure]
      infer_instance
    have hsupport_cont : Continuous (supportFunction Omega) := by
      have hcont_sup :
          Continuous (fun z : Vec d =>
            sSup ((fun w : Vec d => eucDot w z) '' Omega)) := by
        refine hOmega_compact.continuous_sSup ?_
        unfold eucDot
        fun_prop
      have heq : (fun z : Vec d =>
            sSup ((fun w : Vec d => eucDot w z) '' Omega)) = supportFunction Omega := by
        funext z
        rw [supportFunction, ← sSup_range]
        congr 1
        ext r
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨⟨w, hw⟩, rfl⟩
        · rintro ⟨⟨w, hw⟩, rfl⟩
          exact ⟨w, hw, rfl⟩
      rwa [heq] at hcont_sup
    have hT_cont : Continuous (fun p : Vec d × (Fin n → Vec d) =>
        fun i => p.1 + p.2 i) := by
      rw [continuous_pi_iff]
      intro i
      fun_prop
    have hpolicy_pair_meas :
        Measurable (fun p : Vec d × (Fin n → Vec d) =>
          (policy.1 (fun i => p.1 + p.2 i)).1) :=
      continuous_subtype_val.measurable.comp (policy.2.comp hT_cont.measurable)
    have hdot_cont : Continuous (fun q : Vec d × Vec d => eucDot q.1 q.2) := by
      unfold eucDot
      fun_prop
    have hq_meas :
        Measurable (fun p : Vec d × (Fin n → Vec d) =>
          ((policy.1 (fun i => p.1 + p.2 i)).1, p.1)) :=
      Measurable.prodMk hpolicy_pair_meas measurable_fst
    have hΦ_meas : Measurable (Function.uncurry Φ) := by
      have hsup_meas :
          Measurable (fun p : Vec d × (Fin n → Vec d) => supportFunction Omega p.1) :=
        hsupport_cont.measurable.comp measurable_fst
      have hpair_meas :
          Measurable (fun p : Vec d × (Fin n → Vec d) =>
            eucDot (policy.1 (fun i => p.1 + p.2 i)).1 p.1) :=
        hdot_cont.measurable.comp hq_meas
      exact hsup_meas.sub hpair_meas
    have hΦ_strong : StronglyMeasurable (Function.uncurry Φ) :=
      hΦ_meas.stronglyMeasurable
    have hint_strong : StronglyMeasurable (fun θ : Vec d => ∫ y, Φ θ y ∂ν0) :=
      StronglyMeasurable.integral_prod_right (ν := ν0) hΦ_strong
    exact hint_strong.measurable
  have hmean_continuous : Continuous (fun s : Vec d => localMean n mu s) := by
    unfold localMean
    fun_prop
  have hcomp := hΦ_int_meas.comp hmean_continuous.measurable
  have hfun : (fun s : Vec d =>
      ∫ x : Fin n → Vec d,
        (supportFunction Omega (localMean n mu s) -
          eucDot (policy.1 x).1 (localMean n mu s))
        ∂(sampleMeasure n (localMean n mu s) Sigma)) =
      (fun θ : Vec d => ∫ y, Φ θ y ∂ν0) ∘ (fun s => localMean n mu s) := by
    funext s
    simp only [Function.comp_apply, Φ, ν0]
    let θ : Vec d := localMean n mu s
    have hT_meas : Measurable (fun y : Fin n → Vec d => fun i => θ + y i) := by
      fun_prop
    have hshift_meas : Measurable (fun y : Vec d => θ + y) :=
      (continuous_const.add continuous_id).measurable
    have hg0_finite :
        IsFiniteMeasure
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure 0 Sigma) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      split_ifs
      · infer_instance
      · infer_instance
    haveI hmap_sfin : ∀ _ : Fin n,
        SigmaFinite (Measure.map (fun y : Vec d => θ + y)
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure 0 Sigma)) :=
      fun _ => (MeasureTheory.Measure.isFiniteMeasure_map _ (fun y : Vec d => θ + y)).toSigmaFinite
    have hsample : sampleMeasure n θ Sigma =
        Measure.map (fun y : Fin n → Vec d => fun i => θ + y i)
          (sampleMeasure n 0 Sigma) := by
      simp only [sampleMeasure]
      symm
      rw [Measure.pi_map_pi]
      · congr 1
        funext i
        exact (hcoord θ).symm
      · intro i
        exact hshift_meas.aemeasurable
    have hpolicy_vec_meas :
        Measurable (fun x : Fin n → Vec d => (policy.1 x).1) :=
      continuous_subtype_val.measurable.comp policy.2
    have hdot_continuous : Continuous (fun w : Vec d => eucDot w θ) := by
      unfold eucDot
      fun_prop
    have hint_meas :
        Measurable (fun x : Fin n → Vec d =>
          supportFunction Omega θ - eucDot (policy.1 x).1 θ) :=
      measurable_const.sub (hdot_continuous.measurable.comp hpolicy_vec_meas)
    rw [hsample]
    rw [MeasureTheory.integral_map]
    · exact hT_meas.aemeasurable
    · exact hint_meas.aemeasurable.aestronglyMeasurable
  rw [hfun]
  exact hcomp
  /- @proof-region region.target-node.session.355d85f89d601342 end -/

end Statlib.Imported

