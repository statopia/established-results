import Lean
import ProverJobs.job_paper_3f9958a560764a4d9e6b23ad90f922ac.Vocabulary
import ProverJobs.job_paper_3f9958a560764a4d9e6b23ad90f922ac.Base

namespace PaperProofTasks.job_paper_3f9958a560764a4d9e6b23ad90f922ac

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3f9958a560764a4d9e6b23ad90f922ac.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumInterior then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumInterior))
open _root_.PaperProofTasks.job_paper_3f9958a560764a4d9e6b23ad90f922ac.Statlib.Imported.QuantumInterior
open QuantumInterior

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumInterior then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumInterior))
open _root_.PaperProofTasks.job_paper_3f9958a560764a4d9e6b23ad90f922ac.Statlib.Imported.QuantumInterior

set_option autoImplicit false in
theorem density_states_compact_827c3a88 : ∀ (d : ℕ),
    IsCompact (densityStates d) := by
  /- @proof-region region.target-node.session.279b470802b3fbcc begin -/
  intro d
  let g : Square d → Square d := fun B => B.conjTranspose * B
  let D : Set (Square d) :=
    Set.univ.pi (fun _ : Fin d =>
      Set.univ.pi (fun _ : Fin d => Metric.closedBall (0 : ℂ) 1))
  let T : Set (Square d) := {B | (g B).trace = (1 : ℂ)}
  have hcSum (s : Finset (Fin d)) (f : Fin d → Square d → ℂ)
      (hf : ∀ i, Continuous (f i)) : Continuous (fun B => ∑ i ∈ s, f i B) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp; fun_prop
    | insert i s hi ih =>
      simpa [Finset.sum_insert hi] using (hf i).add ih
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [g, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    apply hcSum
    intro k
    have hki : Continuous (fun B : Square d => B k i) :=
      (continuous_apply i).comp (continuous_apply k)
    have hkj : Continuous (fun B : Square d => B k j) :=
      (continuous_apply j).comp (continuous_apply k)
    exact (Complex.continuous_conj.comp hki).mul hkj
  have hK : IsCompact (D ∩ T) := by
    have hD : IsCompact D :=
      isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ =>
        ProperSpace.isCompact_closedBall (0 : ℂ) 1))
    have htrace : Continuous (fun B : Square d => (g B).trace) := by
      change Continuous (fun B : Square d => ∑ i : Fin d, g B i i)
      apply hcSum
      intro i
      exact (continuous_apply i).comp ((continuous_apply i).comp hg)
    exact hD.inter_right (isClosed_eq htrace (by fun_prop))
  have hImage : g '' (D ∩ T) = densityStates d := by
    ext rho
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨Matrix.posSemidef_conjTranspose_mul_self B, hB.2⟩
    · intro hrho
      change rho.PosSemidef ∧ rho.trace = (1 : ℂ) at hrho
      obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hrho.1
      have hT : (g B).trace = (1 : ℂ) := hrho.2
      have hRe (f : Fin d → ℂ) : (∑ i, f i).re = ∑ i, (f i).re :=
        map_sum Complex.reAddGroupHom f Finset.univ
      have hEntry (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
      have hsum : (∑ i : Fin d, ∑ k : Fin d, ‖B k i‖ ^ 2) = 1 := by
        calc
          _ = ((g B).trace).re := by
            change (∑ i : Fin d, ∑ k : Fin d, ‖B k i‖ ^ 2) =
              (∑ i : Fin d, (B.conjTranspose * B) i i).re
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hRe, hEntry]
          _ = 1 := by rw [hT, Complex.one_re]
      have hDmem : B ∈ D := by
        apply Set.mem_pi.mpr
        intro k _
        apply Set.mem_pi.mpr
        intro i _
        rw [Metric.mem_closedBall, dist_zero_right]
        have hle : ‖B k i‖ ^ 2 ≤ 1 := calc
          _ ≤ ∑ l : Fin d, ‖B l i‖ ^ 2 :=
            Finset.single_le_sum (fun l _ => sq_nonneg ‖B l i‖) (by simp)
          _ ≤ ∑ j : Fin d, ∑ l : Fin d, ‖B l j‖ ^ 2 :=
            Finset.single_le_sum (f := fun j : Fin d => ∑ l : Fin d, ‖B l j‖ ^ 2)
              (s := Finset.univ) (fun j _ => by positivity) (a := i) (by simp)
          _ = 1 := hsum
        nlinarith [norm_nonneg (B k i)]
      exact ⟨B, ⟨hDmem, hT⟩, rfl⟩
  rw [← hImage]
  exact hK.image hg
  /- @proof-region region.target-node.session.279b470802b3fbcc end -/

end Statlib.Imported

