import Lean
import ProverJobs.job_73f43576_6839_4265_8acd_27595866d8c8.Vocabulary
import ProverJobs.job_73f43576_6839_4265_8acd_27595866d8c8.Base

namespace PaperProofTasks.job_73f43576_6839_4265_8acd_27595866d8c8

open MeasureTheory
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_73f43576_6839_4265_8acd_27595866d8c8.Statlib.Imported

open MeasureTheory
open scoped BigOperators ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem density_set_compact_39e15532 : ∀ (d : ℕ) (hd : 0 < d),
    IsCompact (ATEDensitySet d) := by
  /- @proof-region region.target-node.session.dbab570e26c36efa begin -/
  intro d _hd
  let gram (B : ATEMatrix d) : ATEMatrix d := B.conjTranspose * B
  let S : Set (ATEMatrix d) := {B | (gram B).trace = 1}
  have hentry (i j : Fin d) : Continuous (fun B : ATEMatrix d => gram B i j) := by
    simp only [gram, Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  have hgram : Continuous gram := by
    apply continuous_pi
    intro i
    apply continuous_pi
    exact hentry i
  have hclosed : IsClosed S := by
    have ht : Continuous (fun B : ATEMatrix d => (gram B).trace) := by
      change Continuous (fun B : ATEMatrix d => ∑ i, gram B i i)
      fun_prop
    exact isClosed_eq ht continuous_const
  have htrace (B : ATEMatrix d) : (gram B).trace =
      (↑(∑ j : Fin d, ∑ k : Fin d, ‖B k j‖ ^ 2) : ℂ) := by
    change (∑ j : Fin d, gram B j j) = _
    simp only [gram, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum,
      Complex.sq_norm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm]
    exact Complex.mul_conj (B k j)
  let K : Set (ATEMatrix d) := {B | ∀ i j, B i j ∈ Metric.closedBall (0 : ℂ) 1}
  have hK : IsCompact K := by
    exact isCompact_pi_infinite
      (s := fun _ : Fin d => {v : Fin d → ℂ | ∀ j, v j ∈ Metric.closedBall (0 : ℂ) 1})
      (fun _ => isCompact_pi_infinite (s := fun _ : Fin d => Metric.closedBall (0 : ℂ) 1)
        (fun _ => ProperSpace.isCompact_closedBall (0 : ℂ) 1))
  have hSK : S ⊆ K := by
    intro B hB i j
    change (gram B).trace = 1 at hB
    have hsum : (∑ l : Fin d, ∑ k : Fin d, ‖B k l‖ ^ 2) = 1 := by
      rw [htrace] at hB
      simpa only [Complex.ofReal_re] using congrArg Complex.re hB
    have hcol : (∑ k : Fin d, ‖B k j‖ ^ 2) ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun k _ => sq_nonneg ‖B k l‖))
        (Finset.mem_univ j)
    have hij : ‖B i j‖ ^ 2 ≤ ∑ k : Fin d, ‖B k j‖ ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖B k j‖) (Finset.mem_univ i)
    have hn : ‖B i j‖ ≤ 1 := by
      nlinarith [hij.trans hcol, norm_nonneg (B i j)]
    simpa using hn
  have himage : gram '' S = ATEDensitySet d := by
    ext A
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mpr ⟨B, rfl⟩, hB⟩
    · rintro ⟨hA, htr⟩
      obtain ⟨B, hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA
      change A = gram B at hB
      refine ⟨B, ?_, hB.symm⟩
      change (gram B).trace = 1
      rw [← hB]
      exact htr
  rw [← himage]
  exact (hK.of_isClosed_subset hclosed hSK).image hgram
  /- @proof-region region.target-node.session.dbab570e26c36efa end -/

end Statlib.Imported

