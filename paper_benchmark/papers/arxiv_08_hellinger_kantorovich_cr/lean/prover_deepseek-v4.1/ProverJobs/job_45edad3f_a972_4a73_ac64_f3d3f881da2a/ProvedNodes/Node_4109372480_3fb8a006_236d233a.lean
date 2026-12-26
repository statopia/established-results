import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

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
theorem pi_measure_absolutely_continuous_volume_3fb8a006 : ∀ (d : ℕ) (n : ℕ) (hn : 0 < n)
    (μ : Fin n → Measure (DataSpace d))
    (hfin : ∀ i : Fin n, IsFiniteMeasure (μ i))
    (hac : ∀ i : Fin n, μ i ≪ (volume : Measure (DataSpace d))),
    (Measure.pi (fun i : Fin n => μ i)) ≪
      (Measure.pi (fun _ : Fin n => (volume : Measure (DataSpace d)))) := by
  /- @proof-region region.target-node.session.2ff92c0fedab97b0 begin -/
  intro d n hn μ hfin hac
  have hbinary : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (ρ : Measure α) (σ : Measure β) (ν : Measure α) (ξ : Measure β),
      IsFiniteMeasure ρ → IsFiniteMeasure σ → SigmaFinite ν → SigmaFinite ξ →
      ρ ≪ ν → σ ≪ ξ → ρ.prod σ ≪ ν.prod ξ := by
    intro α β _ _ ρ σ ν ξ hρfin hσfin hνsig hξsig hρν hσξ s hs
    obtain ⟨t, hst, htmeas, htzero⟩ :=
      (exists_measurable_superset_iff_measure_eq_zero).2 hs
    have hρprod_t : (ρ.prod σ) t = 0 := by
      haveI : IsFiniteMeasure σ := hσfin
      haveI : IsFiniteMeasure ρ := hρfin
      rw [Measure.prod_apply htmeas] at htzero
      have hξmeas : Measurable (fun x => ξ (Prod.mk x ⁻¹' t)) :=
        measurable_measure_prodMk_left htmeas
      have hσξ_ae : (fun x => σ (Prod.mk x ⁻¹' t)) =ᶠ[ae ν] 0 := by
        filter_upwards [(lintegral_eq_zero_iff hξmeas).1 htzero] with x hx
        exact hσξ hx
      have hσmeas : Measurable (fun x => σ (Prod.mk x ⁻¹' t)) :=
        measurable_measure_prodMk_left htmeas
      have hρae : (fun x => σ (Prod.mk x ⁻¹' t)) =ᶠ[ae ρ] 0 := hρν.ae_eq hσξ_ae
      rw [Measure.prod_apply htmeas]
      exact (lintegral_eq_zero_iff hσmeas).2 hρae
    exact measure_mono_null hst hρprod_t
  rcases n with _ | k
  · exact absurd hn (Nat.not_lt_zero 0)
  · have hmain : ∀ (k : ℕ) (ν : Fin k → Measure (DataSpace d)),
        (∀ i, IsFiniteMeasure (ν i)) →
        (∀ i, ν i ≪ (volume : Measure (DataSpace d))) →
        (Measure.pi ν) ≪
          (Measure.pi (fun _ : Fin k => (volume : Measure (DataSpace d)))) := by
      intro k
      induction k with
      | zero =>
          intro ν hνfin hνac
          have hν : ν = fun _ : Fin 0 => (volume : Measure (DataSpace d)) := by
            funext i
            exact Fin.elim0 i
          rw [hν]
      | succ k ih =>
          intro ν hνfin hνac
          let τ : Fin k → Measure (DataSpace d) :=
            fun j => ν ((0 : Fin (k + 1)).succAbove j)
          let vol : Fin k → Measure (DataSpace d) :=
            fun _ => (volume : Measure (DataSpace d))
          have hτfin : ∀ j : Fin k, IsFiniteMeasure (τ j) := fun j => hνfin _
          have hτac : ∀ j : Fin k, τ j ≪ (volume : Measure (DataSpace d)) := fun j => hνac _
          have hτ : Measure.pi τ ≪ Measure.pi vol := ih τ hτfin hτac
          haveI : ∀ i : Fin (k + 1), IsFiniteMeasure (ν i) := hνfin
          haveI : ∀ j : Fin k, IsFiniteMeasure (τ j) := hτfin
          have htailfin : IsFiniteMeasure (Measure.pi τ) := inferInstance
          have hvtail_sig : SigmaFinite (Measure.pi vol) := inferInstance
          have hprod : (ν 0).prod (Measure.pi τ) ≪
              (volume : Measure (DataSpace d)).prod (Measure.pi vol) :=
            hbinary (ν 0) (Measure.pi τ)
              (volume : Measure (DataSpace d)) (Measure.pi vol)
              (hνfin 0) htailfin (inferInstance) hvtail_sig (hνac 0) hτ
          let e := MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (k + 1) => DataSpace d) (0 : Fin (k + 1))
          have hpeν : MeasurePreserving e (Measure.pi ν)
              ((ν 0).prod (Measure.pi τ)) :=
            measurePreserving_piFinSuccAbove ν 0
          have hpev : MeasurePreserving e
              (Measure.pi (fun _ : Fin (k + 1) => (volume : Measure (DataSpace d))))
              ((volume : Measure (DataSpace d)).prod (Measure.pi vol)) :=
            measurePreserving_piFinSuccAbove
              (fun _ : Fin (k + 1) => (volume : Measure (DataSpace d))) 0
          have hcancel : ∀ ρ : Measure ((i : Fin (k + 1)) → DataSpace d),
              Measure.map (⇑e.symm) (Measure.map (⇑e) ρ) = ρ := by
            intro ρ
            rw [Measure.map_map e.symm.measurable e.measurable]
            have hcomp : (⇑e.symm ∘ ⇑e) = id := by
              funext x
              exact e.symm_apply_apply x
            rw [hcomp, Measure.map_id]
          have hback := e.symm.measurableEmbedding.absolutelyContinuous_map hprod
          rw [← hpeν.map_eq, ← hpev.map_eq] at hback
          rw [hcancel (Measure.pi ν),
            hcancel (Measure.pi (fun _ : Fin (k + 1) => (volume : Measure (DataSpace d))))] at hback
          exact hback
    exact hmain (k + 1) μ hfin hac
  /- @proof-region region.target-node.session.2ff92c0fedab97b0 end -/

end Statlib.Imported

