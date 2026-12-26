import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1438923826_c04a7785_91439207
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3558336608_6140c396_bf824caa

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem weak_solution_hk_norm_sq_aestrongly_measurable_514a4274 : ∀ (d : ℕ) (p : ℕ) (hp : 0 < p)
    (Θ : Set (ParamSpace p))
    (P : ParamSpace p → Measure (DataSpace d))
    (hP : ∀ ϑ ∈ Θ, InP2ac (P ϑ))
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (θ : ParamSpace p) (hθ : θ ∈ Θ)
    (h : ParamSpace p)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ + t • h ∈ Θ)
    (ψ : ℝ → DataSpace d → ℝ)
    (hψ : IsWeakSolution lam P θ h ψ),
    AEStronglyMeasurable
        (fun t : ℝ => hkNormSq lam (P (θ + t • h)) (ψ t))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (∀ q : ℝ → DataSpace d → ℝ,
        (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          LocallyLipschitz (q t) ∧ q t =ᵐ[P (θ + t • h)] ψ t) →
        ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          ∫ x : DataSpace d,
              (lam * (q t x) ^ 2 + (1 - lam) * gradSq (q t) x)
            ∂(P (θ + t • h))
            = hkNormSq lam (P (θ + t • h)) (ψ t)) := by
  /- @proof-region region.target-node.session.35cdfe94f43cb33d begin -/
  intro d p hp Θ P hP lam hlam0 hlam1 θ hθ h hseg ψ hψ
  have hkRep_spec : ∀ (μ : Measure (DataSpace d)) (φ : DataSpace d → ℝ),
      (∃ g : DataSpace d → ℝ, LocallyLipschitz g ∧ φ =ᵐ[μ] g) →
        LocallyLipschitz (hkRep μ φ) ∧ φ =ᵐ[μ] hkRep μ φ := by
    intro μ φ h
    unfold hkRep
    rw [dif_pos h]
    exact Classical.choose_spec h
  constructor
  · exact weak_solution_hk_energy_ae_strongly_measurable_c04a7785
      hp Θ P hP lam hlam0 hlam1 θ hθ h hseg ψ hψ
  · intro q hq
    filter_upwards [MeasureTheory.ae_restrict_mem (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc,
      hψ.1, hq] with t htI hmem hqt
    let μ := P (θ + t • h)
    obtain ⟨g, hglip, hψg, _⟩ := hmem
    have hEx : ∃ g : DataSpace d → ℝ, LocallyLipschitz g ∧ ψ t =ᵐ[μ] g :=
      ⟨g, hglip, hψg⟩
    obtain ⟨hlipRep, hψRep⟩ := hkRep_spec μ (ψ t) hEx
    have hqtRep : q t =ᵐ[μ] hkRep μ (ψ t) := hqt.2.trans hψRep
    have hac : μ ≪ (volume : Measure (DataSpace d)) :=
      (hP (θ + t • h) (hseg t htI)).2.1
    have hgrad := locally_lipschitz_fderiv_ae_eq_of_ae_eq_6140c396
      d μ (q t) (hkRep μ (ψ t)) hqt.1 hlipRep hac hqtRep
    have hEq : (fun x : DataSpace d =>
        lam * (q t x) ^ 2 + (1 - lam) * gradSq (q t) x)
        =ᵐ[μ] (fun x : DataSpace d =>
        lam * (hkRep μ (ψ t) x) ^ 2 + (1 - lam) * gradSq (hkRep μ (ψ t)) x) := by
      filter_upwards [hqtRep, hgrad] with x hx hg
      rw [hx, hg.2.2.2.2.2]
    rw [hkNormSq]
    exact MeasureTheory.integral_congr_ae hEq
  /- @proof-region region.target-node.session.35cdfe94f43cb33d end -/

end Statlib.Imported

