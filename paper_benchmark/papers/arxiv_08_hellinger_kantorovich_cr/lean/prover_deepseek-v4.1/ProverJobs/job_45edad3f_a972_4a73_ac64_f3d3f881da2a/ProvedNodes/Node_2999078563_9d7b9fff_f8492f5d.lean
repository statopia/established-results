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
theorem product_section_pderiv_linear_combination_ae_9d7b9fff : ∀ (d p n : ℕ)
    (μ : Measure (DataSpace d))
    (hμ : IsProbabilityMeasure μ ∧ μ ≪ (volume : Measure (DataSpace d)))
    (T : (Fin n → DataSpace d) → ParamSpace p)
    (hT : LocallyLipschitz T)
    (a : ParamSpace p),
    (Measure.pi (fun _ : Fin n => μ) ≪
        (volume : Measure (Fin n → DataSpace d))) ∧
      (∀ᵐ z ∂(Measure.pi (fun _ : Fin n => μ)),
        ∀ i : Fin n, ∀ r : Fin d,
          pderiv
              (fun y : DataSpace d =>
                ∑ ℓ : Fin p, a ℓ * T (Function.update z i y) ℓ)
              (z i) r =
            ∑ ℓ : Fin p, a ℓ *
              pderiv
                (fun y : DataSpace d => T (Function.update z i y) ℓ)
                (z i) r) := by
  /- @proof-region region.target-node.session.04f8220a0dbf04fe begin -/
  intro d p n μ hμ T hT a
  have hν_ac : Measure.pi (fun _ : Fin n => μ) ≪
      (volume : Measure (Fin n → DataSpace d)) := by
    haveI : IsProbabilityMeasure μ := hμ.1
    have hprod : ∀ k : ℕ,
        Measure.pi (fun _ : Fin k => μ) ≪
          (volume : Measure (Fin k → DataSpace d)) := by
      intro k
      induction k with
      | zero =>
        intro s hs
        by_cases hne : s.Nonempty
        · have huniv : s = Set.univ := by
            ext y
            simp only [Set.mem_univ, iff_true]
            obtain ⟨x, hx⟩ := hne
            simpa [Subsingleton.elim y x] using hx
          rw [huniv] at hs
          have hdirac : (volume : Measure (Fin 0 → DataSpace d)) =
              Measure.dirac (fun a => isEmptyElim a) := by
            simpa using MeasureTheory.Measure.volume_pi_eq_dirac
              (α := fun _ : Fin 0 => DataSpace d)
          rw [hdirac] at hs
          simp at hs
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]
          simp
      | succ k ih =>
        let α : Fin (k + 1) → Type := fun _ => DataSpace d
        let e := MeasurableEquiv.piFinSuccAbove α (Fin.last k)
        have hpe : MeasurePreserving e
            (Measure.pi (fun _ : Fin (k + 1) => μ))
            (μ.prod (Measure.pi (fun _ : Fin k => μ))) := by
          simpa [e, α] using
            (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) (Fin.last k))
        have hvp : MeasurePreserving e
            (volume : Measure (Fin (k + 1) → DataSpace d))
            (volume : Measure (DataSpace d × (Fin k → DataSpace d))) := by
          simpa [e, α] using
            (volume_preserving_piFinSuccAbove
              (fun _ : Fin (k + 1) => DataSpace d) (Fin.last k))
        have hmap_pi : Measure.map e (Measure.pi (fun _ : Fin (k + 1) => μ)) =
            μ.prod (Measure.pi (fun _ : Fin k => μ)) := hpe.map_eq
        have hmap_vol : Measure.map e
            (volume : Measure (Fin (k + 1) → DataSpace d)) =
            (volume : Measure (DataSpace d × (Fin k → DataSpace d))) := hvp.map_eq
        have hrev_pi : Measure.map e.symm
            (μ.prod (Measure.pi (fun _ : Fin k => μ))) =
            Measure.pi (fun _ : Fin (k + 1) => μ) := by
          rw [← hmap_pi, Measure.map_map e.symm.measurable e.measurable]
          simp [MeasurableEquiv.symm_comp_self]
        have hrev_vol : Measure.map e.symm
            (volume : Measure (DataSpace d × (Fin k → DataSpace d))) =
            (volume : Measure (Fin (k + 1) → DataSpace d)) := by
          rw [← hmap_vol, Measure.map_map e.symm.measurable e.measurable]
          simp [MeasurableEquiv.symm_comp_self]
        have hprod_ac : μ.prod (Measure.pi (fun _ : Fin k => μ)) ≪
            (volume : Measure (DataSpace d × (Fin k → DataSpace d))) := by
          simpa using MeasureTheory.Measure.AbsolutelyContinuous.prod hμ.2 ih
        have hm := MeasureTheory.Measure.AbsolutelyContinuous.map hprod_ac
          (f := ⇑e.symm) e.symm.measurable
        simpa [hrev_pi, hrev_vol] using hm
    exact hprod n
  refine ⟨hν_ac, ?_⟩
  have hdiff : ∀ᵐ z ∂(Measure.pi fun _ : Fin n => μ), DifferentiableAt ℝ T z := by
    have hLip : ∀ m : ℕ, ∃ K : NNReal,
        LipschitzOnWith K T (Metric.closedBall (0 : Fin n → DataSpace d) (m + 1 : ℝ)) := by
      intro m
      exact (hT.locallyLipschitzOn (s := Metric.closedBall
        (0 : Fin n → DataSpace d) (m + 1 : ℝ))).exists_lipschitzOnWith_of_compact
          (ProperSpace.isCompact_closedBall _ _)
    have hvol_diff : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
        DifferentiableAt ℝ T x := by
      have hloc : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
          ∀ m : ℕ, x ∈ Metric.closedBall (0 : Fin n → DataSpace d) (m + 1 : ℝ) →
            DifferentiableWithinAt ℝ T
              (Metric.closedBall (0 : Fin n → DataSpace d) (m + 1 : ℝ)) x := by
        rw [MeasureTheory.ae_all_iff]
        intro m
        obtain ⟨K, hK⟩ := hLip m
        have hae : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)).restrict
            (Metric.closedBall (0 : Fin n → DataSpace d) (m + 1 : ℝ)),
            DifferentiableWithinAt ℝ T
              (Metric.closedBall (0 : Fin n → DataSpace d) (m + 1 : ℝ)) x :=
          hK.ae_differentiableWithinAt measurableSet_closedBall
        exact (MeasureTheory.ae_restrict_iff' measurableSet_closedBall).mp hae
      filter_upwards [hloc] with x hx
      obtain ⟨N, hN⟩ := exists_nat_gt (dist x (0 : Fin n → DataSpace d))
      have hNlt : dist x (0 : Fin n → DataSpace d) < (N : ℝ) + 1 := by
        linarith
      have hnhds : Metric.closedBall (0 : Fin n → DataSpace d) ((N : ℝ) + 1) ∈ nhds x := by
        rw [Metric.mem_nhds_iff]
        refine ⟨(N : ℝ) + 1 - dist x 0, by linarith, ?_⟩
        intro y hy
        rw [Metric.mem_ball] at hy
        rw [Metric.mem_closedBall]
        have htri := dist_triangle y x 0
        linarith
      exact (hx N (Metric.mem_closedBall.mpr (le_of_lt hNlt))).differentiableAt hnhds
    exact hν_ac.ae_le hvol_diff
  filter_upwards [hdiff] with z hz i r
  have hsec : ∀ ℓ : Fin p,
      DifferentiableAt ℝ (fun y : DataSpace d => T (Function.update z i y) ℓ) (z i) := by
    intro ℓ
    have hupd : DifferentiableAt ℝ (Function.update z i) (z i) :=
      (hasFDerivAt_update (𝕜 := ℝ) z (i := i) (z i)).differentiableAt
    have hTℓ : DifferentiableAt ℝ
        (fun x : Fin n → DataSpace d => T x ℓ) z :=
      (differentiableAt_apply (𝕜 := ℝ) ℓ (T z)).comp z hz
    have hTℓ' : DifferentiableAt ℝ
        (fun x : Fin n → DataSpace d => T x ℓ) (Function.update z i (z i)) := by
      simpa [Function.update_eq_self] using hTℓ
    exact hTℓ'.comp (z i) hupd
  have hmul : ∀ ℓ : Fin p,
      DifferentiableAt ℝ
        (fun y : DataSpace d => a ℓ * T (Function.update z i y) ℓ) (z i) := by
    intro ℓ
    exact (HasFDerivAt.const_mul (hsec ℓ).hasFDerivAt (a ℓ)).differentiableAt
  simp only [pderiv]
  rw [show (fun y : DataSpace d => ∑ ℓ : Fin p,
          a ℓ * T (Function.update z i y) ℓ) =
        ∑ ℓ : Fin p, (fun y : DataSpace d =>
          a ℓ * T (Function.update z i y) ℓ) by
    funext y
    simp [Finset.sum_apply]]
  rw [fderiv_sum (fun ℓ _ => hmul ℓ)]
  rw [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [fderiv_const_mul (hsec ℓ)]
  simp [ContinuousLinearMap.smul_apply]
  /- @proof-region region.target-node.session.04f8220a0dbf04fe end -/

end Statlib.Imported

