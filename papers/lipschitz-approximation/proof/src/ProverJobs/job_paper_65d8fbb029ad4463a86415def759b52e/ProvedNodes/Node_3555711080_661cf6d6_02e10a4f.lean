import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3555711080_661cf6d6 : ∀ (d N : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : (Fin d → ℝ) → F) (x : Fin d → ℝ)
    (h1 : x ∈ Statlib.Imported.IntermediateMixed.unitCube d)
    (h2 : ∀ᶠ y in nhdsWithin x (Statlib.Imported.IntermediateMixed.unitCube d),
      ∀ (w1 w2 : Fin N → Fin d), (List.ofFn w1).Perm (List.ofFn w2) →
        (iteratedFDerivWithin ℝ N G (Statlib.Imported.IntermediateMixed.unitCube d) y)
            (fun i => (Pi.single (w1 i) (1 : ℝ) : Fin d → ℝ))
          = (iteratedFDerivWithin ℝ N G (Statlib.Imported.IntermediateMixed.unitCube d) y)
              (fun i => (Pi.single (w2 i) (1 : ℝ) : Fin d → ℝ)))
    (h3 : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ N G (Statlib.Imported.IntermediateMixed.unitCube d))
      (Statlib.Imported.IntermediateMixed.unitCube d) x),
    ∀ (u : Fin d → ℝ) (w1 w2 : Fin N → Fin d), (List.ofFn w1).Perm (List.ofFn w2) →
      (fderivWithin ℝ (iteratedFDerivWithin ℝ N G (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) x u)
          (fun i => (Pi.single (w1 i) (1 : ℝ) : Fin d → ℝ))
        = (fderivWithin ℝ (iteratedFDerivWithin ℝ N G (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) x u)
            (fun i => (Pi.single (w2 i) (1 : ℝ) : Fin d → ℝ)) := by
  /- @proof-region region.target-node.session.d669b9ab4457415a begin -/
  intro d N F _ _ G x h1 h2 h3 u w1 w2 hperm
  let f : (Fin d → ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin N => (Fin d → ℝ)) F :=
    iteratedFDerivWithin ℝ N G (Statlib.Imported.IntermediateMixed.unitCube d)
  have hcube : Statlib.Imported.IntermediateMixed.unitCube d = Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
    simp [Statlib.Imported.IntermediateMixed.unitCube]
    rfl
  have hCunique : UniqueDiffOn ℝ (Statlib.Imported.IntermediateMixed.unitCube d) := by
    rw [hcube]
    exact UniqueDiffOn.univ_pi (fun _ => uniqueDiffOn_Icc zero_lt_one)
  have hux : UniqueDiffWithinAt ℝ (Statlib.Imported.IntermediateMixed.unitCube d) x := hCunique.uniqueDiffWithinAt h1
  have h3' : HasFDerivWithinAt f (fderivWithin ℝ f (Statlib.Imported.IntermediateMixed.unitCube d) x) (Statlib.Imported.IntermediateMixed.unitCube d) x := by
    simpa [f] using h3.hasFDerivWithinAt
  have hderiv : ∀ w : Fin N → Fin d,
      HasFDerivWithinAt (fun y => f y (fun i => Pi.single (w i) (1 : ℝ)))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin N => (Fin d → ℝ)) F
            (fun i => Pi.single (w i) (1 : ℝ))).comp (fderivWithin ℝ f (Statlib.Imported.IntermediateMixed.unitCube d) x))
        (Statlib.Imported.IntermediateMixed.unitCube d) x := by
    intro w
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin N => (Fin d → ℝ)) F
      (fun i => Pi.single (w i) (1 : ℝ))
    have hL : HasFDerivWithinAt (⇑L) L Set.univ (f x) :=
      (ContinuousLinearMap.hasFDerivAt L).hasFDerivWithinAt
    have hcomp := HasFDerivWithinAt.comp x hL h3' (fun y _ => Set.mem_univ _)
    simpa [L, Function.comp, ContinuousMultilinearMap.apply] using hcomp
  have hF1 : fderivWithin ℝ (fun y => f y (fun i => Pi.single (w1 i) (1 : ℝ))) (Statlib.Imported.IntermediateMixed.unitCube d) x
      = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin N => (Fin d → ℝ)) F
          (fun i => Pi.single (w1 i) (1 : ℝ))).comp (fderivWithin ℝ f (Statlib.Imported.IntermediateMixed.unitCube d) x) :=
    (hderiv w1).fderivWithin hux
  have hF2 : fderivWithin ℝ (fun y => f y (fun i => Pi.single (w2 i) (1 : ℝ))) (Statlib.Imported.IntermediateMixed.unitCube d) x
      = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin N => (Fin d → ℝ)) F
          (fun i => Pi.single (w2 i) (1 : ℝ))).comp (fderivWithin ℝ f (Statlib.Imported.IntermediateMixed.unitCube d) x) :=
    (hderiv w2).fderivWithin hux
  have hEq : (fun y => f y (fun i => Pi.single (w1 i) (1 : ℝ)))
      =ᶠ[nhdsWithin x (Statlib.Imported.IntermediateMixed.unitCube d)] (fun y => f y (fun i => Pi.single (w2 i) (1 : ℝ))) := by
    filter_upwards [h2] with y hy
    simpa [f] using hy w1 w2 hperm
  have hcongr : fderivWithin ℝ (fun y => f y (fun i => Pi.single (w1 i) (1 : ℝ))) (Statlib.Imported.IntermediateMixed.unitCube d) x
      = fderivWithin ℝ (fun y => f y (fun i => Pi.single (w2 i) (1 : ℝ))) (Statlib.Imported.IntermediateMixed.unitCube d) x :=
    hEq.fderivWithin_eq_of_mem h1
  have step1 : (fderivWithin ℝ f (Statlib.Imported.IntermediateMixed.unitCube d) x u) (fun i => Pi.single (w1 i) (1 : ℝ))
      = fderivWithin ℝ (fun y => f y (fun i => Pi.single (w1 i) (1 : ℝ))) (Statlib.Imported.IntermediateMixed.unitCube d) x u := by
    rw [hF1]
    rfl
  have step2 : fderivWithin ℝ (fun y => f y (fun i => Pi.single (w2 i) (1 : ℝ))) (Statlib.Imported.IntermediateMixed.unitCube d) x u
      = (fderivWithin ℝ f (Statlib.Imported.IntermediateMixed.unitCube d) x u) (fun i => Pi.single (w2 i) (1 : ℝ)) := by
    rw [hF2]
    rfl
  calc
    (fderivWithin ℝ f (Statlib.Imported.IntermediateMixed.unitCube d) x u) (fun i => Pi.single (w1 i) (1 : ℝ))
        = fderivWithin ℝ (fun y => f y (fun i => Pi.single (w1 i) (1 : ℝ))) (Statlib.Imported.IntermediateMixed.unitCube d) x u := step1
    _ = fderivWithin ℝ (fun y => f y (fun i => Pi.single (w2 i) (1 : ℝ))) (Statlib.Imported.IntermediateMixed.unitCube d) x u := by rw [hcongr]
    _ = (fderivWithin ℝ f (Statlib.Imported.IntermediateMixed.unitCube d) x u) (fun i => Pi.single (w2 i) (1 : ℝ)) := step2
  /- @proof-region region.target-node.session.d669b9ab4457415a end -/

end Statlib.Imported
end

