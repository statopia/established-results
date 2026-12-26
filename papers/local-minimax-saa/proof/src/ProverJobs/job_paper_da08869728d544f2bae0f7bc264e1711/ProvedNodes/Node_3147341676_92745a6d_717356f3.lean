import Lean
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Vocabulary
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Base


namespace PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711

open Statlib.Imported
open MeasureTheory
open scoped BigOperators
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))

open MeasureTheory
open scoped BigOperators
open LocalGaussianRegret

set_option autoImplicit false in
theorem finite_pi_probability_with_density_92745a6d : ∀ (k : ℕ) (E : Type*) [MeasurableSpace E] (mu : Measure E) [SigmaFinite mu]
    (g : E → ENNReal) (hg : Measurable g) (hnorm : (∫⁻ x, g x ∂mu) = 1),
    Measure.pi (fun _ : Fin k => mu.withDensity g) =
      (Measure.pi (fun _ : Fin k => mu)).withDensity
        (fun x : Fin k → E => ∏ i : Fin k, g (x i)) := by
  /- @proof-region region.target-node.session.da26be99fd9717f3 begin -/
  classical
  intro k E _ mu _ g hg hnorm
  letI : IsProbabilityMeasure (mu.withDensity g) := ⟨by
    rw [withDensity_apply g MeasurableSet.univ]
    simpa using hnorm⟩
  induction k with
  | zero =>
    have h : (fun x : Fin 0 → E => ∏ i : Fin 0, g (x i)) = 1 := by
      funext x
      simp
    rw [h, withDensity_one]
    apply Measure.pi_eq
    intro s _
    rw [Measure.pi_pi]
    simp
  | succ n ih =>
    let e : (Fin (n + 1) → E) ≃ᵐ E × (Fin n → E) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => E) 0
    let F : E × (Fin n → E) → ENNReal := fun z =>
      g z.1 * ∏ i : Fin n, g (z.2 i)
    have he (x : Fin (n + 1) → E) : e x = (x 0, fun i => x i.succ) := by
      change MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0 x = _
      rw [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
      simp
      rfl
    have hF (x : Fin (n + 1) → E) : F (e x) = ∏ i : Fin (n + 1), g (x i) := by
      rw [he, Fin.prod_univ_succ]
    have hμ : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => mu))
        (mu.prod (Measure.pi (fun _ : Fin n => mu))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => mu) 0
    have hν : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => mu.withDensity g))
        ((mu.withDensity g).prod (Measure.pi (fun _ : Fin n => mu.withDensity g))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => mu.withDensity g) 0
    have htail : Measurable (fun x : Fin n → E => ∏ i : Fin n, g (x i)) :=
      Finset.measurable_prod _ (fun i _ => hg.comp (measurable_pi_apply i))
    have hprod : (mu.withDensity g).prod (Measure.pi (fun _ : Fin n => mu.withDensity g)) =
        (mu.prod (Measure.pi (fun _ : Fin n => mu))).withDensity F := by
      rw [ih]
      exact prod_withDensity hg htail
    have hFm : Measurable F := (hg.comp measurable_fst).mul (htail.comp measurable_snd)
    apply Measure.ext
    intro s hs
    let t : Set (E × (Fin n → E)) := e.symm ⁻¹' s
    have ht : MeasurableSet t := hs.preimage e.symm.measurable
    have hp : (⇑e) ⁻¹' t = s := by
      ext x
      simp [t]
    calc
      (Measure.pi (fun _ : Fin (n + 1) => mu.withDensity g)) s =
          ((mu.withDensity g).prod (Measure.pi (fun _ : Fin n => mu.withDensity g))) t := by
        rw [← hν.map_eq, e.map_apply, hp]
      _ = ((mu.prod (Measure.pi (fun _ : Fin n => mu))).withDensity F) t := by rw [hprod]
      _ = ((Measure.pi (fun _ : Fin (n + 1) => mu)).withDensity
          (fun x => ∏ i : Fin (n + 1), g (x i))) s := by
        rw [withDensity_apply F ht, withDensity_apply _ hs, ← hμ.map_eq,
          setLIntegral_map ht hFm e.measurable, hp]
        simp_rw [hF]
  /- @proof-region region.target-node.session.da26be99fd9717f3 end -/

end Statlib.Imported

end PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711
