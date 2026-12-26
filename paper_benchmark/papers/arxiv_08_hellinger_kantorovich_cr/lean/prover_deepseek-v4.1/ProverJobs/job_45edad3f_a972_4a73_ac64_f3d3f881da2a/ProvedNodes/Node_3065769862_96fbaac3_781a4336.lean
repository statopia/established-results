import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1365670865_9a558787_11595171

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
theorem cumulative_inverse_exact_characterization_96fbaac3 : ∀ (s t eta : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (heta : 0 < eta)
    (h : ℝ → ℝ)
    (hmeas : AEMeasurable h (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hnonneg : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ h u)
    (hsq : MemLp h 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hqint : IntervalIntegrable (fun u : ℝ => h u + eta) volume s t)
    (hLpos : 0 < ∫ v in s..t, (h v + eta) ∂volume),
    ∃ tau c : ℝ → ℝ,
      tau 0 = s ∧ tau 1 = t ∧
      (tau '' Set.Icc (0 : ℝ) 1 = Set.Icc s t) ∧
      ContinuousOn tau (Set.Icc (0 : ℝ) 1) ∧
      (∀ r1 ∈ Set.Icc (0 : ℝ) 1, ∀ r2 ∈ Set.Icc (0 : ℝ) 1,
        r1 < r2 → tau r1 < tau r2) ∧
      (∀ r1 ∈ Set.Icc (0 : ℝ) 1, ∀ r2 ∈ Set.Icc (0 : ℝ) 1,
        |tau r1 - tau r2| ≤
          ((∫ v in s..t, (h v + eta) ∂volume) / eta) * |r1 - r2|) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < c r) ∧
      AEMeasurable c (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        c r = (∫ v in s..t, (h v + eta) ∂volume) / (h (tau r) + eta)) ∧
      (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ h (tau r)) ∧
      (∀ N : Set ℝ, volume N = 0 →
        volume {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ tau r ∈ N} = 0) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1,
        (∫ v in s..(tau r), (h v + eta) ∂volume) /
          (∫ v in s..t, (h v + eta) ∂volume) = r) := by
  /- @proof-region region.target-node.session.b483724f037b24cf begin -/
  intro s t eta hs hst ht heta h hmeas hnonneg hsq hqint hLpos
  let q : ℝ → ℝ := fun u => h u + eta
  let L : ℝ := ∫ v in s..t, q v ∂volume
  have hL_eq : L = ∫ v in s..t, (h v + eta) ∂volume := rfl
  have hLpos' : 0 < ∫ v in s..t, (h v + eta) := hLpos
  obtain ⟨tau, htau0, htau1, htauImg, htauCont, htauStrict, htauLip, htauNull,
      htauInv, htauInv'⟩ :=
    cumulative_inverse_tau_properties_9a558787 s t eta hs hst ht heta h
      hmeas.aestronglyMeasurable hnonneg hsq hqint hLpos'
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let g : ℝ → ℝ := AEMeasurable.mk h hmeas
  have hgmeas : Measurable g := AEMeasurable.measurable_mk hmeas
  have hgh : h =ᵐ[μ] g := AEMeasurable.ae_eq_mk hmeas
  let F : ℝ → ℝ := fun x => if 0 ≤ x then L / (x + eta) else L / eta
  have hFmeas : Measurable F := by
    have hnum : Measurable (fun x : ℝ => L / (x + eta)) :=
      Measurable.div measurable_const (Measurable.add measurable_id measurable_const)
    exact Measurable.ite measurableSet_Ici hnum measurable_const
  let c : ℝ → ℝ := fun r => F (g (tau r))
  have hcpos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < c r := by
    intro r hr
    dsimp [c, F]
    split_ifs with hg
    · exact div_pos hLpos' (by linarith)
    · exact div_pos hLpos' heta
  have hcmeas : AEMeasurable c μ := by
    have htauAe : AEMeasurable tau μ := htauCont.aemeasurable measurableSet_Icc
    have hgcomp : AEMeasurable (fun r => g (tau r)) μ :=
      hgmeas.comp_aemeasurable htauAe
    exact hFmeas.comp_aemeasurable hgcomp
  have hgood_u : ∀ᵐ u ∂μ, 0 ≤ g u ∧ g u = h u := by
    filter_upwards [hnonneg, hgh] with u hu hgu
    exact ⟨hgu ▸ hu, hgu.symm⟩
  have hgood_global : ∀ᵐ u ∂volume,
      u ∈ Set.Icc (0 : ℝ) 1 → (0 ≤ g u ∧ g u = h u) := by
    rw [← MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    exact hgood_u
  let N : Set ℝ := {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ ¬ (0 ≤ g u ∧ g u = h u)}
  have hNnull : volume N = 0 := by
    have hbad : volume
        {u : ℝ | ¬ (u ∈ Set.Icc (0 : ℝ) 1 → (0 ≤ g u ∧ g u = h u))} = 0 :=
      MeasureTheory.ae_iff.mp hgood_global
    have hset : N = {u : ℝ | ¬ (u ∈ Set.Icc (0 : ℝ) 1 → (0 ≤ g u ∧ g u = h u))} := by
      ext u
      exact Classical.not_imp.symm
    rw [hset]
    exact hbad
  have htauNnull :
      volume {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ tau r ∈ N} = 0 :=
    htauNull N hNnull
  have htau_mem : ∀ r ∈ Set.Icc (0 : ℝ) 1, tau r ∈ Set.Icc s t := by
    intro r hr
    rw [← htauImg]
    exact ⟨r, hr, rfl⟩
  have htau_mem01 : ∀ r ∈ Set.Icc (0 : ℝ) 1, tau r ∈ Set.Icc (0 : ℝ) 1 := by
    intro r hr
    have hm := htau_mem r hr
    exact ⟨le_trans hs hm.1, le_trans hm.2 ht⟩
  have hnotP : ∀ᵐ r ∂volume,
      ¬ (r ∈ Set.Icc (0 : ℝ) 1 ∧ tau r ∈ N) := by
    have hdouble :
        {a : ℝ | ¬ ¬ (a ∈ Set.Icc (0 : ℝ) 1 ∧ tau a ∈ N)} =
        {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ tau r ∈ N} := by
      ext r
      simp only [not_not, Set.mem_Icc, Set.mem_setOf_eq]
    rw [MeasureTheory.ae_iff, hdouble]
    exact htauNnull
  have hgood_tau_global : ∀ᵐ r ∂volume,
      r ∈ Set.Icc (0 : ℝ) 1 → (0 ≤ g (tau r) ∧ g (tau r) = h (tau r)) := by
    filter_upwards [hnotP] with r hr hrIcc
    have htauIcc := htau_mem01 r hrIcc
    by_contra hbad
    exact hr ⟨hrIcc, ⟨htauIcc, hbad⟩⟩
  have hgood_tau : ∀ᵐ r ∂μ,
      0 ≤ g (tau r) ∧ g (tau r) = h (tau r) := by
    change ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      0 ≤ g (tau r) ∧ g (tau r) = h (tau r)
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    exact hgood_tau_global
  have hae_nonneg : ∀ᵐ r ∂μ, 0 ≤ h (tau r) := by
    filter_upwards [hgood_tau] with r hr
    rw [← hr.2]
    exact hr.1
  have hae_c_eq : ∀ᵐ r ∂μ,
      c r = (∫ v in s..t, (h v + eta) ∂volume) / (h (tau r) + eta) := by
    filter_upwards [hgood_tau] with r hr
    dsimp [c, F]
    rw [if_pos hr.1, hr.2]
  have htauStrict' : ∀ r1 ∈ Set.Icc (0 : ℝ) 1, ∀ r2 ∈ Set.Icc (0 : ℝ) 1,
      r1 < r2 → tau r1 < tau r2 :=
    fun r1 hr1 r2 hr2 hlt => htauStrict r1 r2 hr1 hr2 hlt
  have htauLip' : ∀ r1 ∈ Set.Icc (0 : ℝ) 1, ∀ r2 ∈ Set.Icc (0 : ℝ) 1,
      |tau r1 - tau r2| ≤
        ((∫ v in s..t, (h v + eta) ∂volume) / eta) * |r1 - r2| :=
    fun r1 hr1 r2 hr2 => htauLip r1 r2 hr1 hr2
  refine ⟨tau, c, ?_⟩
  exact ⟨htau0, htau1, htauImg, htauCont, htauStrict', htauLip', hcpos, hcmeas,
    hae_c_eq, hae_nonneg, htauNull, htauInv⟩
  /- @proof-region region.target-node.session.b483724f037b24cf end -/

end Statlib.Imported

