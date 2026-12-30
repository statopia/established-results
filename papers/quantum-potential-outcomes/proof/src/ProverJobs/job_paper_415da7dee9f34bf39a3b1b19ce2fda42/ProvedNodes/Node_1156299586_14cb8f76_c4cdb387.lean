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
theorem constant_state_population_14cb8f76 : ∀ {n d : ℕ} {T R : Type*} [Fintype T] [Fintype R]
    {O : R → Type*} [∀ r : R, Fintype (O r)]
    (arms : Finset (T × R))
    (effects : (r : R) → O r → QMatrix d)
    (hPOVM : ∀ r : R, IsPOVM (effects r))
    (design : PMF (Fin n → Arm arms))
    (rho : QMatrix d) (hDensity : Density rho),
    ∃ pop : Population O arms n d,
      IsAdmissiblePopulation effects design pop ∧
        ∀ (i : Fin n) (t : T), pop.rho i t = rho := by
  /- @proof-region region.target-node.session.d8233e24aaa37000 begin -/
  classical
  intro n d T R instT instR O instO arms effects hPOVM design rho hDensity
  have hnonneg (r : R) (y : O r) : 0 ≤ tracePair (effects r y) rho := by
    obtain ⟨C, hC⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp ((hPOVM r).1 y)
    have ht : ((effects r y) * rho).trace = (C * rho * C.conjTranspose).trace := by
      rw [hC, mul_assoc, Matrix.trace_mul_comm C.conjTranspose (C * rho)]
    unfold tracePair
    rw [ht, ← Complex.zero_re]
    exact Complex.re_le_re (hDensity.1.mul_mul_conjTranspose_same C).trace_nonneg
  have hsum (r : R) : ∑ y : O r, tracePair (effects r y) rho = 1 := by
    unfold tracePair
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, (hPOVM r).2,
      one_mul, hDensity.2, Complex.one_re]
  have hmass (r : R) : ∑ y : O r, ENNReal.ofReal (tracePair (effects r y) rho) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hnonneg r y), hsum r,
      ENNReal.ofReal_one]
  let B (r : R) : PMF (O r) :=
    PMF.ofFintype (fun y => ENNReal.ofReal (tracePair (effects r y) rho)) (hmass r)
  let tag (r : R) (y : O r) : Σ r : R, O r := ⟨r, y⟩
  let pop : Population O arms n d :=
    { rho := fun _ _ => rho
      density := fun _ _ => hDensity
      potential := fun _ _ r => B r
      potentialGiven := fun _ g _ => B g.val.2
      observed := fun i gamma => PMF.map (tag (gamma i).val.2) (B (gamma i).val.2) }
  refine ⟨pop, ⟨?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro i t r y
    change (B r y).toReal = tracePair (effects r y) rho
    exact (congrArg ENNReal.toReal (PMF.ofFintype_apply (hmass r) y)).trans
      (ENNReal.toReal_ofReal (hnonneg r y))
  · intro i g gamma _ hg y
    change (PMF.map (tag (gamma i).val.2) (B (gamma i).val.2) (tag g.val.2 y)).toReal =
      (B g.val.2 y).toReal
    rw [hg, PMF.map_apply]
    have htag : Function.Injective (tag g.val.2) := by
      intro a b hab
      exact heq_iff_eq.mp (Sigma.mk.inj_iff.mp hab).2
    congr 1
    rw [tsum_eq_single y]
    · simp
    · intro a ha
      exact if_neg (fun h => ha (htag h).symm)
  · intro i g gamma _
    rfl
  /- @proof-region region.target-node.session.d8233e24aaa37000 end -/

end Statlib.Imported

