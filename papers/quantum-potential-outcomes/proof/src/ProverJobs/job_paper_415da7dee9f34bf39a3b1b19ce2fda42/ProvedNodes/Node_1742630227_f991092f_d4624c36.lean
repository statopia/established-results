import Lean
import ProverJobs.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Vocabulary
import ProverJobs.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Base

namespace PaperProofTasks.job_paper_415da7dee9f34bf39a3b1b19ce2fda42

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumATE then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumATE))
open _root_.PaperProofTasks.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Statlib.Imported.QuantumATE
open QuantumATE

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumATE then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumATE))
open _root_.PaperProofTasks.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Statlib.Imported.QuantumATE

set_option autoImplicit false in
theorem density_compact_convex_f991092f : ∀ (d : ℕ),
    IsCompact {rho : QMatrix d | Density rho} ∧
      Convex ℝ {rho : QMatrix d | Density rho} := by
  /- @proof-region region.target-node.session.ab2742ce0d93c942 begin -/
  intro d
  let gram : QMatrix d → QMatrix d := fun B => B.conjTranspose * B
  let S : Set (QMatrix d) := {B | (gram B).trace = (1 : ℂ)}
  have hgram : Continuous gram := by
    dsimp [gram]
    fun_prop
  have htrace : Continuous (fun A : QMatrix d => A.trace) := by
    change Continuous (fun A : QMatrix d => ∑ i : Fin d, A i i)
    fun_prop
  have hSclosed : IsClosed S := by
    change IsClosed {B | (fun A : QMatrix d => A.trace) (gram B) = (1 : ℂ)}
    exact isClosed_eq (htrace.comp hgram) continuous_const
  have himage : gram '' S = {rho : QMatrix d | Density rho} := by
    ext A
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mpr ⟨B, rfl⟩, hB⟩
    · intro hA
      change Density A at hA
      obtain ⟨B, hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA.1
      refine ⟨B, ?_, hB.symm⟩
      change (B.conjTranspose * B).trace = 1
      rw [← hB]
      exact hA.2
  have hScompact : IsCompact S := by
    let disk : Set ℂ := Metric.closedBall 0 1
    have hrows : IsCompact {r : Fin d → ℂ | ∀ k, r k ∈ disk} :=
      isCompact_pi_infinite fun _ => ProperSpace.isCompact_closedBall (0 : ℂ) 1
    have hbox : IsCompact {B : QMatrix d | ∀ k, B k ∈ {r : Fin d → ℂ | ∀ i, r i ∈ disk}} :=
      isCompact_pi_infinite fun _ => hrows
    apply hbox.of_isClosed_subset hSclosed
    intro B hB
    change (gram B).trace = 1 at hB
    have hsum : (∑ i : Fin d, ∑ k : Fin d, ‖B k i‖ ^ 2) = (1 : ℝ) := by
      have he := congrArg Complex.reCLM hB
      change Complex.reCLM (∑ i : Fin d, ∑ k : Fin d, star (B k i) * B k i) = 1 at he
      simp only [map_sum] at he
      have hterm (z : ℂ) : Complex.reCLM (star z * z) = ‖z‖ ^ 2 := by
        change (star z * z).re = ‖z‖ ^ 2
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        ring
      simpa only [hterm] using he
    change ∀ k i, B k i ∈ disk
    intro k i
    change B k i ∈ Metric.closedBall (0 : ℂ) 1
    rw [Metric.mem_closedBall, dist_zero_right]
    have hi : ‖B k i‖ ^ 2 ≤ (1 : ℝ) := calc
      ‖B k i‖ ^ 2 ≤ ∑ j : Fin d, ‖B j i‖ ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖B j i‖) (Finset.mem_univ k)
      _ ≤ ∑ l : Fin d, ∑ j : Fin d, ‖B j l‖ ^ 2 :=
        Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖B j l‖)
          (Finset.mem_univ i)
      _ = 1 := hsum
    nlinarith [norm_nonneg (B k i)]
  constructor
  · rw [← himage]
    exact hScompact.image hgram
  · intro A hA B hB a b ha hb hab
    change Density A at hA
    change Density B at hB
    change Density (a • A + b • B)
    refine ⟨(hA.1.smul ha).add (hB.1.smul hb), ?_⟩
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hA.2, hB.2,
      ← add_smul, hab, one_smul]
  /- @proof-region region.target-node.session.ab2742ce0d93c942 end -/

end Statlib.Imported

