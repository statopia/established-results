import Lean
import ProverJobs.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Vocabulary
import ProverJobs.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Base

namespace PaperProofTasks.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumATE then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumATE))
open _root_.PaperProofTasks.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Statlib.Imported.QuantumATE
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
open _root_.PaperProofTasks.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Statlib.Imported.QuantumATE

set_option autoImplicit false in
theorem available_probabilities_iff_coordinates_4ac36ae2 : ∀ {d m : ℕ} {T R : Type*} [Fintype T] [Fintype R]
    {O : R → Type*} [∀ r : R, Fintype (O r)]
    (arms : Finset (T × R)) (effects : (r : R) → O r → QMatrix d)
    (t : T) (E : Fin m → QMatrix d)
    (hBasis : IsMeasurementBasis arms effects t E)
    (X Z : QMatrix d) (hX : Density X) (hZ : Density Z),
    measurementMap E X = measurementMap E Z ↔
      (∀ r : R, (t, r) ∈ arms → ∀ y : O r,
        tracePair (effects r y) X = tracePair (effects r y) Z) := by
  /- @proof-region region.target-node.session.16548bd0ae3e28bc begin -/
  intro d m T R _ _ O _ arms effects t E hBasis X Z hX hZ
  rcases hBasis with ⟨hchosen, _, hspan⟩
  constructor
  · intro hcoord r hr y
    have hone : tracePair (1 : QMatrix d) X = tracePair 1 Z := by
      simp only [tracePair, Matrix.one_mul, hX.2, hZ.2]
    have hE (j : Fin m) : tracePair (E j) X = tracePair (E j) Z :=
      congrFun hcoord j
    have hA : effects r y ∈ Submodule.span ℝ (Set.range (Fin.cases (1 : QMatrix d) E)) := by
      rw [hspan]
      exact Submodule.subset_span (s := availableEffects arms effects t) ⟨r, y, hr, rfl⟩
    exact Submodule.span_induction (p := fun A _ => tracePair A X = tracePair A Z)
      (by
        rintro A ⟨i, rfl⟩
        exact Fin.cases (motive := fun i =>
          tracePair (Fin.cases (1 : QMatrix d) E i) X =
            tracePair (Fin.cases (1 : QMatrix d) E i) Z)
          (by simpa only [Fin.cases_zero] using hone)
          (fun j => by simpa only [Fin.cases_succ] using hE j) i)
      (by simp only [tracePair, Matrix.zero_mul])
      (by
        intro A B _ _ hA hB
        simp only [tracePair, Matrix.add_mul, Matrix.trace_add, Complex.add_re] at *
        rw [hA, hB])
      (by
        intro c A _ hA
        simp only [tracePair, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re] at *
        rw [hA]) hA
  · intro hall
    funext j
    change tracePair (E j) X = tracePair (E j) Z
    obtain ⟨r, y, hr, he⟩ := hchosen j
    rw [he]
    exact hall r hr y
  /- @proof-region region.target-node.session.16548bd0ae3e28bc end -/

end Statlib.Imported

