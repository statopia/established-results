import Lean
import ProverJobs.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.Vocabulary
import ProverJobs.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.ProvedNodes
import ProverJobs.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.Base

namespace PaperProofTasks.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_dc9d6285b4f9460abe55e5ced7d0b4b4
    {X Z : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Z] [StandardBorelSpace Z] {n : ℕ}
    (P0 : ProbabilityMeasure X) (part : PositivePartition (P0 : Measure X))
    (epsilon delta : ℝ) (hepsilon : 0 ≤ epsilon) (hdelta : delta ∈ Set.Ico (0 : ℝ) 1)
    (M : Kernel (Fin n → X) Z) (hM : Private epsilon delta M) :
    let Mbar : Kernel (Fin n → Fin part.size) Z := M.comp (reconstructionKernel part n)
    Private epsilon delta Mbar ∧
    ∀ Ptheta : ProbabilityMeasure X,
      Measure.bind
        (Measure.pi (fun _i : Fin n => Measure.map part.label (Ptheta : Measure X)))
        (fun labels : Fin n → Fin part.size => Mbar labels) =
      Measure.bind
        (Measure.pi (fun _i : Fin n => frozenPartitionLaw part (Ptheta : Measure X)))
        (fun records : Fin n → X => M records)
:= by
  /- @proof-region region.root.a447826fac9b begin -/
  dsimp only
  have hcell : ∀ j : Fin part.size, IsProbabilityMeasure (referenceCellLaw part j) := by
    intro j
    let B : Set X := part.label ⁻¹' {j}
    have hne : (P0 : Measure X) B ≠ 0 := by
      intro hz
      have hp : 0 < (P0 : Measure X).real B := part.positive j
      rw [measureReal_def, hz, ENNReal.toReal_zero] at hp
      exact (lt_irrefl 0) hp
    constructor
    change (((P0 : Measure X) B)⁻¹ • (P0 : Measure X).restrict B) Set.univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.inv_mul_cancel hne (measure_ne_top (P0 : Measure X) B)
  letI : IsMarkovKernel M := hM.1
  letI : IsMarkovKernel (reconstructionKernel part n) := by
    constructor
    intro a
    change IsProbabilityMeasure (Measure.pi (fun i : Fin n => referenceCellLaw part (a i)))
    letI (i : Fin n) : IsProbabilityMeasure (referenceCellLaw part (a i)) := hcell (a i)
    infer_instance
  constructor
  · refine ⟨inferInstance, ?_⟩
    intro a b A hab hA
    obtain ⟨γ, hγ, ha, hb, hadj⟩ := adjacent_reconstruction_coupling_f978b5e3 P0 part hcell a b hab
    letI : IsProbabilityMeasure γ := hγ
    let f : (Fin n → X) → ENNReal := fun x => M x A
    have hf : Measurable f := M.measurable_coe hA
    have hfs : Measurable (fun xy : (Fin n → X) × (Fin n → X) => f xy.2) :=
      hf.comp measurable_snd
    have hle : ∀ᵐ xy ∂γ, f xy.1 ≤ ENNReal.ofReal (Real.exp epsilon) * f xy.2 + ENNReal.ofReal delta := by
      filter_upwards [hadj] with xy hxy
      exact hM.2 xy.1 xy.2 A hxy hA
    have hi := lintegral_mono_ae hle
    rw [lintegral_add_left (measurable_const.mul hfs), lintegral_const_mul _ hfs,
      lintegral_const, IsProbabilityMeasure.measure_univ, mul_one] at hi
    rw [Kernel.comp_apply' _ _ _ hA, Kernel.comp_apply' _ _ _ hA]
    change (∫⁻ x, f x ∂reconstructionKernel part n a) ≤
      ENNReal.ofReal (Real.exp epsilon) * (∫⁻ x, f x ∂reconstructionKernel part n b) + ENNReal.ofReal delta
    rw [← ha, ← hb, lintegral_map hf measurable_fst, lintegral_map hf measurable_snd]
    exact hi
  · intro Ptheta
    let L : Measure (Fin n → Fin part.size) :=
      Measure.pi (fun _i : Fin n => Measure.map part.label (Ptheta : Measure X))
    change Measure.bind L (fun a => (M.comp (reconstructionKernel part n)) a) = _
    simp only [Kernel.comp_apply]
    rw [← Measure.bind_bind (reconstructionKernel part n).measurable.aemeasurable M.measurable.aemeasurable,
      reconstruction_bind_frozen_product_e4661a68 (n := n) P0 part Ptheta hcell]
  /- @proof-region region.root.a447826fac9b end -/

end Statlib.Imported

