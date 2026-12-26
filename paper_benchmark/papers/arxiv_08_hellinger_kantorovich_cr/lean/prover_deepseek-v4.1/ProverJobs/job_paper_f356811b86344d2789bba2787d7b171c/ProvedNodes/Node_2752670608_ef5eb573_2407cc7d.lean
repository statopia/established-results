import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ExternalNodes.Node_09d644dca8f0a8aeedfc

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem ae_pderiv_mul_locally_lipschitz_ef5eb573 : ∀ {m : ℕ} (hm : 1 ≤ m)
    (f : DataSpace m → ℝ) (hf_lip : LocallyLipschitz f)
    (χ : DataSpace m → ℝ) (hχ : ContDiff ℝ ∞ χ),
    ∀ᵐ x ∂(volume : Measure (DataSpace m)),
      DifferentiableAt ℝ (fun y => f y * χ y) x ∧
        ∀ a : Fin m,
          pderiv (fun y => f y * χ y) x a =
            χ x * pderiv f x a + f x * pderiv χ x a := by
  /- @proof-region region.target-node.session.2164d91ff31ac4c2 begin -/
  intro m hm f hf_lip χ hχ
  let eL : EuclideanSpace ℝ (Fin m) ≃L[ℝ] DataSpace m :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)
  have heL_lip : LocallyLipschitz (eL : EuclideanSpace ℝ (Fin m) → DataSpace m) :=
    (ContinuousLinearMap.lipschitz (eL : EuclideanSpace ℝ (Fin m) →L[ℝ] DataSpace m)).locallyLipschitz
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun y => f (eL y)
  have hg_lip : LocallyLipschitz g := hf_lip.comp heL_lip
  let L1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm :
      DataSpace 1 →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)
  let F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 1) := fun y => L1 (g y)
  have hF_lip : LocallyLipschitz F := by
    simpa [F, Function.comp_def] using
      (ContinuousLinearMap.lipschitz L1).locallyLipschitz.comp hg_lip
  obtain ⟨N, -, hNnull, hNdiff⟩ :=
    _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.ExternalRevision_3288312300d98705f1e482d95de3c0da34efe52895a7cd409c68bedc829ceac3.citation
      m 1 hm le_rfl Set.univ isOpen_univ ⟨0, Set.mem_univ 0⟩ F hF_lip.locallyLipschitzOn
  let P1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] DataSpace 1)
  have hP1F : ∀ y, P1 (F y) = g y := by
    intro y
    simp [P1, F, L1, DataSpace]
  have hg_diff_N : ∀ y, y ∉ N → DifferentiableAt ℝ g y := by
    intro y hy
    have hFy : DifferentiableAt ℝ F y := hNdiff y ⟨Set.mem_univ y, hy⟩
    have hcomp : DifferentiableAt ℝ (P1 ∘ F) y :=
      (ContinuousLinearMap.differentiableAt P1).comp y hFy
    simpa [Function.comp_def, hP1F] using hcomp
  let eM : EuclideanSpace ℝ (Fin m) ≃ᵐ DataSpace m :=
    (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
  have heM_eq : (eM : EuclideanSpace ℝ (Fin m) → DataSpace m) =
      (eL : EuclideanSpace ℝ (Fin m) → DataSpace m) := by
    funext y
    ext i
    simp [eM, eL, MeasurableEquiv.toLp_symm_apply, PiLp.continuousLinearEquiv_apply]
  have hvol : MeasurePreserving (eM : EuclideanSpace ℝ (Fin m) → DataSpace m) volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  have hqmp : Measure.QuasiMeasurePreserving
      (eM.symm : DataSpace m → EuclideanSpace ℝ (Fin m))
      (volume : Measure (DataSpace m))
      (volume : Measure (EuclideanSpace ℝ (Fin m))) := by
    rw [← hvol.map_eq]
    exact MeasurableEquiv.quasiMeasurePreserving_symm
      (volume : Measure (EuclideanSpace ℝ (Fin m))) eM
  have hae_notN : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), y ∉ N := by
    rw [MeasureTheory.ae_iff]
    simpa using hNnull
  have hae_y : ∀ᵐ x ∂(volume : Measure (DataSpace m)), eM.symm x ∉ N :=
    hqmp.ae hae_notN
  have hsymm_eq : (eL.symm : DataSpace m → EuclideanSpace ℝ (Fin m)) =
      (eM.symm : DataSpace m → EuclideanSpace ℝ (Fin m)) := by
    funext x
    have h1 : (eM : EuclideanSpace ℝ (Fin m) → DataSpace m) (eL.symm x) = x := by
      simpa [heM_eq] using eL.apply_symm_apply x
    simpa using congrArg (eM.symm : DataSpace m → EuclideanSpace ℝ (Fin m)) h1
  have hae_f : ∀ᵐ x ∂(volume : Measure (DataSpace m)), DifferentiableAt ℝ f x := by
    filter_upwards [hae_y] with x hxN
    have hxN' : eL.symm x ∉ N := by
      simpa [hsymm_eq] using hxN
    have hgy : DifferentiableAt ℝ g (eL.symm x) := hg_diff_N (eL.symm x) hxN'
    have hcomp : DifferentiableAt ℝ (g ∘ eL.symm) x :=
      hgy.comp x (ContinuousLinearEquiv.differentiableAt eL.symm)
    simpa [g, Function.comp_def] using hcomp
  filter_upwards [hae_f] with x hf_diff
  have hχ_diff : DifferentiableAt ℝ χ x :=
    (hχ.contDiffAt.differentiableAt (by simp))
  have hmul_diff : DifferentiableAt ℝ (fun y => f y * χ y) x := by
    simpa [Pi.mul_apply] using hf_diff.mul hχ_diff
  refine ⟨hmul_diff, ?_⟩
  intro a
  have hderiv : fderiv ℝ (fun y => f y * χ y) x =
      f x • fderiv ℝ χ x + χ x • fderiv ℝ f x := by
    simpa [Pi.mul_apply] using fderiv_mul hf_diff hχ_diff
  simp only [pderiv]
  rw [hderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring
  /- @proof-region region.target-node.session.2164d91ff31ac4c2 end -/

end Statlib.Imported

