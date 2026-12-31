import Lean
import ProverJobs.job_paper_2644e03e3d494fbd91d13f36e229fc49.Vocabulary
import ProverJobs.job_paper_2644e03e3d494fbd91d13f36e229fc49.Base

namespace PaperProofTasks.job_paper_2644e03e3d494fbd91d13f36e229fc49

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2644e03e3d494fbd91d13f36e229fc49.Statlib.Imported
open scoped BigOperators ComplexOrder

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder

set_option autoImplicit false in
theorem density_compact_convex_5df71086 : ∀ (d : ℕ) (hd : 0 < d),
    IsCompact (ATEDensitySet d) ∧ Convex ℝ (ATEDensitySet d) := by
  /- @proof-region region.target-node.session.5895d588366b1c04 begin -/
  intro d _hd
  classical
  have htr : Continuous (fun A : ATEMatrix d => A.trace) := by
    change Continuous (fun A : ATEMatrix d => ∑ i : Fin d, A i i)
    fun_prop
  constructor
  · let gram : ATEMatrix d → ATEMatrix d := fun B => B.conjTranspose * B
    have hgram : Continuous gram := by
      change Continuous (fun B : ATEMatrix d => B.conjTranspose * B)
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      change Continuous (fun B : ATEMatrix d => ∑ k : Fin d, (starRingEnd ℂ) (B k i) * B k j)
      fun_prop
    let box : Set (ATEMatrix d) := {B | ∀ i j, B i j ∈ Metric.closedBall (0 : ℂ) 1}
    have hbox : IsCompact box := by
      exact isCompact_pi_infinite
        (s := fun _ : Fin d => {v : Fin d → ℂ | ∀ j, v j ∈ Metric.closedBall (0 : ℂ) 1})
        (fun _ => isCompact_pi_infinite (s := fun _ : Fin d => Metric.closedBall (0 : ℂ) 1)
          (fun _ => ProperSpace.isCompact_closedBall _ _))
    have hcut : IsClosed ({B : ATEMatrix d | (gram B).trace = 1}) :=
      isClosed_eq (htr.comp hgram) continuous_const
    have himage : gram '' (box ∩ {B | (gram B).trace = 1}) = ATEDensitySet d := by
      ext A
      constructor
      · rintro ⟨B, ⟨_, hB⟩, rfl⟩
        exact ⟨Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mpr ⟨B, rfl⟩, hB⟩
      · intro hA
        change A.PosSemidef ∧ A.trace = 1 at hA
        obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA.1
        refine ⟨B, ⟨?_, hA.2⟩, rfl⟩
        change ∀ i j, B i j ∈ Metric.closedBall (0 : ℂ) 1
        intro i j
        have hsum : (∑ l : Fin d, ∑ k : Fin d, ‖B k l‖ ^ 2) = 1 := by
          have ht := congrArg Complex.reCLM hA.2
          change Complex.reCLM (∑ l : Fin d, (B.conjTranspose * B) l l) = Complex.reCLM 1 at ht
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum] at ht
          change (∑ l : Fin d, ∑ k : Fin d, ((starRingEnd ℂ) (B k l) * B k l).re) = 1 at ht
          simpa only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
            Complex.normSq_apply, neg_mul, sub_neg_eq_add] using ht
        have hentry : ‖B i j‖ ^ 2 ≤ ∑ k : Fin d, ‖B k j‖ ^ 2 :=
          Finset.single_le_sum (f := fun k : Fin d => ‖B k j‖ ^ 2)
            (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have hcol : (∑ k : Fin d, ‖B k j‖ ^ 2) ≤ ∑ l : Fin d, ∑ k : Fin d, ‖B k l‖ ^ 2 :=
          Finset.single_le_sum (f := fun l : Fin d => ∑ k : Fin d, ‖B k l‖ ^ 2)
            (fun l _ => Finset.sum_nonneg (fun k _ => sq_nonneg _)) (Finset.mem_univ j)
        have hsq : ‖B i j‖ ^ 2 ≤ 1 := hsum ▸ hentry.trans hcol
        have hle : ‖B i j‖ ≤ 1 := by nlinarith [norm_nonneg (B i j)]
        simpa using hle
    rw [← himage]
    exact (hbox.inter_right hcut).image hgram
  · intro A hA B hB a b ha hb hab
    change (a • A + b • B).PosSemidef ∧ (a • A + b • B).trace = 1
    change A.PosSemidef ∧ A.trace = 1 at hA
    change B.PosSemidef ∧ B.trace = 1 at hB
    refine ⟨?_, ?_⟩
    · exact (hA.1.smul ha).add (hB.1.smul hb)
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hA.2, hB.2]
      simpa using congrArg (fun r : ℝ => (r : ℂ)) hab
  /- @proof-region region.target-node.session.5895d588366b1c04 end -/

end Statlib.Imported

