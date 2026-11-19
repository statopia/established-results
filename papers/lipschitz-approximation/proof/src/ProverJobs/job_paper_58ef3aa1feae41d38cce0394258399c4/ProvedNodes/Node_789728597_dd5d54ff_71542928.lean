import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3090516480_f4fc43d3_a5869ad9

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_789728597_dd5d54ff : ∀ (d : ℕ) (hd : 1 ≤ d) (g : (Fin d → ℝ) → ℝ)
    (hg : DifferentiableOn ℝ g (unitCube d))
    (hg' : ∀ i : Fin d, DifferentiableOn ℝ (coordDerivWithin i g) (unitCube d))
    (i j : Fin d) (y : Fin d → ℝ) (hy : y ∈ unitCube d),
    coordDerivWithin i (coordDerivWithin j g) y =
      coordDerivWithin j (coordDerivWithin i g) y := by
  /- @proof-region region.target-node.session.5d87eb7716b3d62a begin -/
  intro d hd g hg hg' i j y hy
  set f' : (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℝ) := fun z => fderivWithin ℝ g (unitCube d) z with hf'
  have hconv : Convex ℝ (unitCube d) := by
    intro x hx y hy a b ha hb hab k
    simpa [Pi.add_apply, Pi.smul_apply] using (convex_Icc (0 : ℝ) 1) (hx k) (hy k) ha hb hab
  have hinter : (interior (unitCube d)).Nonempty := by
    have hball : Metric.ball (fun _ : Fin d => (1 / 2 : ℝ)) (1 / 2) ⊆ unitCube d := by
      intro x hx k
      have hx' : ‖x - (fun _ : Fin d => (1 / 2 : ℝ))‖ < 1 / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have h2 : |x k - 1 / 2| < 1 / 2 := by
        have h3 : ‖(x - (fun _ : Fin d => (1 / 2 : ℝ))) k‖ < 1 / 2 :=
          lt_of_le_of_lt (norm_le_pi_norm _ k) hx'
        simpa [Pi.sub_apply, Real.norm_eq_abs] using h3
      exact ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩
    exact ⟨fun _ => (1 / 2 : ℝ), interior_maximal hball Metric.isOpen_ball (by
      rw [Metric.mem_ball, dist_self]
      norm_num)⟩
  have hgd : ∀ x ∈ interior (unitCube d), HasFDerivAt g (f' x) x := by
    intro x hx
    have hmem : unitCube d ∈ nhds x := mem_interior_iff_mem_nhds.mp hx
    exact ((hg x (interior_subset hx)).hasFDerivWithinAt).hasFDerivAt hmem
  have hf'diff : DifferentiableOn ℝ f' (unitCube d) := fun z hz =>
    statopia_math_node_3090516480_f4fc43d3 d (unitCube d) f' z (fun i => (hg' i) z hz)
  have hL : HasFDerivWithinAt f' (fderivWithin ℝ f' (unitCube d) y) (unitCube d) y :=
    (hf'diff y hy).hasFDerivWithinAt
  have hLint : HasFDerivWithinAt f' (fderivWithin ℝ f' (unitCube d) y) (interior (unitCube d)) y :=
    hL.mono interior_subset
  have hsymm : ∀ v w : Fin d → ℝ,
      ((fderivWithin ℝ f' (unitCube d) y) v) w = ((fderivWithin ℝ f' (unitCube d) y) w) v :=
    Convex.second_derivative_within_at_symmetric hconv hinter hgd hy hLint
  have hkey : ∀ (k : Fin d) (v : Fin d → ℝ),
      fderivWithin ℝ (coordDerivWithin k g) (unitCube d) y v
        = ((fderivWithin ℝ f' (unitCube d) y) v) (Pi.single k (1 : ℝ)) := by
    intro k v
    set e : Fin d → ℝ := Pi.single k (1 : ℝ) with he
    obtain ⟨ev, hev⟩ : ∃ ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ,
        ∀ L, ev L = L e := by
      refine ⟨LinearMap.mkContinuous
        { toFun := fun L => L e
          map_add' := fun L M => rfl
          map_smul' := fun c L => rfl }
        ‖e‖ (fun L => by
          have h := ContinuousLinearMap.le_opNorm L e
          have hc : ‖e‖ * ‖L‖ = ‖L‖ * ‖e‖ := mul_comm _ _
          show ‖L e‖ ≤ ‖e‖ * ‖L‖
          linarith [h, hc]), fun L => rfl⟩
    have hderiv : fderivWithin ℝ ev Set.univ (f' y) = ev :=
      ((ContinuousLinearMap.hasFDerivAt ev).hasFDerivWithinAt).fderivWithin
        (isOpen_univ.uniqueDiffWithinAt (Set.mem_univ (f' y)))
    have hchain := fderivWithin_fderivWithin (g := ev) (f := f') (x := y) (y := f' y)
      (s := unitCube d) (t := Set.univ)
      ((ContinuousLinearMap.hasFDerivAt ev).differentiableAt.differentiableWithinAt)
      (hf'diff y hy) (fun _ _ => Set.mem_univ _)
      ((uniqueDiffOn_convex hconv hinter).uniqueDiffWithinAt hy) rfl v
    have hfun : (ev ∘ f') = coordDerivWithin k g := by
      funext z
      exact hev (f' z)
    rw [← hfun, ← hchain, hderiv, hev]
  show fderivWithin ℝ (coordDerivWithin j g) (unitCube d) y (Pi.single i (1 : ℝ))
      = fderivWithin ℝ (coordDerivWithin i g) (unitCube d) y (Pi.single j (1 : ℝ))
  rw [hkey j (Pi.single i (1 : ℝ)), hkey i (Pi.single j (1 : ℝ))]
  exact hsymm _ _
  /- @proof-region region.target-node.session.5d87eb7716b3d62a end -/

end
end Statlib.Imported

