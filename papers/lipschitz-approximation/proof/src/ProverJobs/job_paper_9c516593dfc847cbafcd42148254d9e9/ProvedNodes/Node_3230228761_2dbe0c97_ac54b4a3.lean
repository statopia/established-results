import Lean
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Vocabulary
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Base

namespace PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3230228761_2dbe0c97 : ∀ (d N : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : (Fin d → ℝ) → F) (x : Fin d → ℝ)
    (h1 : x ∈ unitCube d)
    (h2 : ∀ᶠ y in nhdsWithin x (unitCube d),
      ∀ (w1 w2 : Fin N → Fin d), (List.ofFn w1).Perm (List.ofFn w2) →
        (iteratedFDerivWithin ℝ N G (unitCube d) y)
            (fun i => (Pi.single (w1 i) (1 : ℝ) : Fin d → ℝ))
          = (iteratedFDerivWithin ℝ N G (unitCube d) y)
              (fun i => (Pi.single (w2 i) (1 : ℝ) : Fin d → ℝ)))
    (h3 : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ N G (unitCube d))
      (unitCube d) x),
    ∀ (u : Fin d → ℝ) (w1 w2 : Fin N → Fin d), (List.ofFn w1).Perm (List.ofFn w2) →
      (fderivWithin ℝ (iteratedFDerivWithin ℝ N G (unitCube d)) (unitCube d) x u)
          (fun i => (Pi.single (w1 i) (1 : ℝ) : Fin d → ℝ))
        = (fderivWithin ℝ (iteratedFDerivWithin ℝ N G (unitCube d)) (unitCube d) x u)
            (fun i => (Pi.single (w2 i) (1 : ℝ) : Fin d → ℝ)) := by
  /- @proof-region region.target-node.session.d6ddefe817826ee9 begin -/
  intro d N F _ _ G x h1 h2 h3 u w1 w2 hperm
  let f : (Fin d → ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin N => (Fin d → ℝ)) F :=
    iteratedFDerivWithin ℝ N G (unitCube d)
  have hcube : unitCube d = Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
    simp [unitCube]
    rfl
  have hCunique : UniqueDiffOn ℝ (unitCube d) := by
    rw [hcube]
    exact UniqueDiffOn.univ_pi (fun _ => uniqueDiffOn_Icc zero_lt_one)
  have hux : UniqueDiffWithinAt ℝ (unitCube d) x := hCunique.uniqueDiffWithinAt h1
  have h3' : HasFDerivWithinAt f (fderivWithin ℝ f (unitCube d) x) (unitCube d) x := by
    simpa [f] using h3.hasFDerivWithinAt
  have hderiv : ∀ w : Fin N → Fin d,
      HasFDerivWithinAt (fun y => f y (fun i => Pi.single (w i) (1 : ℝ)))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin N => (Fin d → ℝ)) F
            (fun i => Pi.single (w i) (1 : ℝ))).comp (fderivWithin ℝ f (unitCube d) x))
        (unitCube d) x := by
    intro w
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin N => (Fin d → ℝ)) F
      (fun i => Pi.single (w i) (1 : ℝ))
    have hL : HasFDerivWithinAt (⇑L) L Set.univ (f x) :=
      (ContinuousLinearMap.hasFDerivAt L).hasFDerivWithinAt
    have hcomp := HasFDerivWithinAt.comp x hL h3' (fun y _ => Set.mem_univ _)
    simpa [L, Function.comp, ContinuousMultilinearMap.apply] using hcomp
  have hF1 : fderivWithin ℝ (fun y => f y (fun i => Pi.single (w1 i) (1 : ℝ))) (unitCube d) x
      = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin N => (Fin d → ℝ)) F
          (fun i => Pi.single (w1 i) (1 : ℝ))).comp (fderivWithin ℝ f (unitCube d) x) :=
    (hderiv w1).fderivWithin hux
  have hF2 : fderivWithin ℝ (fun y => f y (fun i => Pi.single (w2 i) (1 : ℝ))) (unitCube d) x
      = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin N => (Fin d → ℝ)) F
          (fun i => Pi.single (w2 i) (1 : ℝ))).comp (fderivWithin ℝ f (unitCube d) x) :=
    (hderiv w2).fderivWithin hux
  have hEq : (fun y => f y (fun i => Pi.single (w1 i) (1 : ℝ)))
      =ᶠ[nhdsWithin x (unitCube d)] (fun y => f y (fun i => Pi.single (w2 i) (1 : ℝ))) := by
    filter_upwards [h2] with y hy
    simpa [f] using hy w1 w2 hperm
  have hcongr : fderivWithin ℝ (fun y => f y (fun i => Pi.single (w1 i) (1 : ℝ))) (unitCube d) x
      = fderivWithin ℝ (fun y => f y (fun i => Pi.single (w2 i) (1 : ℝ))) (unitCube d) x :=
    hEq.fderivWithin_eq_of_mem h1
  have step1 : (fderivWithin ℝ f (unitCube d) x u) (fun i => Pi.single (w1 i) (1 : ℝ))
      = fderivWithin ℝ (fun y => f y (fun i => Pi.single (w1 i) (1 : ℝ))) (unitCube d) x u := by
    rw [hF1]
    rfl
  have step2 : fderivWithin ℝ (fun y => f y (fun i => Pi.single (w2 i) (1 : ℝ))) (unitCube d) x u
      = (fderivWithin ℝ f (unitCube d) x u) (fun i => Pi.single (w2 i) (1 : ℝ)) := by
    rw [hF2]
    rfl
  calc
    (fderivWithin ℝ f (unitCube d) x u) (fun i => Pi.single (w1 i) (1 : ℝ))
        = fderivWithin ℝ (fun y => f y (fun i => Pi.single (w1 i) (1 : ℝ))) (unitCube d) x u := step1
    _ = fderivWithin ℝ (fun y => f y (fun i => Pi.single (w2 i) (1 : ℝ))) (unitCube d) x u := by rw [hcongr]
    _ = (fderivWithin ℝ f (unitCube d) x u) (fun i => Pi.single (w2 i) (1 : ℝ)) := step2
  /- @proof-region region.target-node.session.d6ddefe817826ee9 end -/

end Statlib.Imported

