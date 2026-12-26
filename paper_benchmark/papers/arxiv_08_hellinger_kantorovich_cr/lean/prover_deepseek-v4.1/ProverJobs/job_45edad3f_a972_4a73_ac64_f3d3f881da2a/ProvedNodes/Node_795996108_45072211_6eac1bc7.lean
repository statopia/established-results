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
theorem slice_product_rule_ae_45072211 : ∀ (d n : ℕ)
    (ν : Measure (Fin n → DataSpace d))
    (hνfin : IsFiniteMeasure ν)
    (hνabs : ν ≪ (volume : Measure (Fin n → DataSpace d)))
    (F : (Fin n → DataSpace d) → ℝ)
    (hF : LocallyLipschitz F)
    (χ : (Fin n → DataSpace d) → ℝ)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ),
    ∀ᵐ x ∂ν,
      DifferentiableAt ℝ F x ∧
        ∀ (i : Fin n) (a : Fin d),
          fderiv ℝ
              (fun y : DataSpace d =>
                (fun z => χ z * F z) (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ))
            = χ x *
                fderiv ℝ
                  (fun y : DataSpace d => F (Function.update x i y))
                  (x i) (Pi.single a (1 : ℝ))
              + F x *
                fderiv ℝ
                  (fun y : DataSpace d => χ (Function.update x i y))
                  (x i) (Pi.single a (1 : ℝ)) := by
  /- @proof-region region.target-node.session.a43c6c7af4cc4322 begin -/
  intro d n ν hνfin hνabs F hF χ hχ
  have hvol : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)), DifferentiableAt ℝ F x := by
    have hball : ∀ k : ℕ, ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
        x ∈ Metric.ball (0 : Fin n → DataSpace d) (((k + 1 : ℕ) : ℝ)) →
          DifferentiableAt ℝ F x := by
      intro k
      let s : Set (Fin n → DataSpace d) :=
        Metric.closedBall (0 : Fin n → DataSpace d) (((k + 1 : ℕ) : ℝ))
      let t : Set (Fin n → DataSpace d) :=
        Metric.ball (0 : Fin n → DataSpace d) (((k + 1 : ℕ) : ℝ))
      have hsc : IsCompact s := ProperSpace.isCompact_closedBall 0 (((k + 1 : ℕ) : ℝ))
      obtain ⟨K, hK⟩ :=
        LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hsc (hF.locallyLipschitzOn (s := s))
      have hKt : LipschitzOnWith K F t := hK.mono (by simpa [s, t] using Metric.ball_subset_closedBall)
      have htopen : IsOpen t := by
        simpa [t] using
          (Metric.isOpen_ball (x := (0 : Fin n → DataSpace d)) (ε := (((k + 1 : ℕ) : ℝ))))
      have hmeas : MeasurableSet t := htopen.measurableSet
      have hRad : ∀ᵐ x ∂(volume.restrict t), DifferentiableWithinAt ℝ F t x :=
        hKt.ae_differentiableWithinAt hmeas
      have hv : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
          x ∈ t → DifferentiableWithinAt ℝ F t x :=
        (MeasureTheory.ae_restrict_iff' hmeas).mp hRad
      refine hv.mono ?_
      intro x hx
      exact fun hxt => (hx hxt).differentiableAt (htopen.mem_nhds hxt)
    have hall : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
        ∀ k : ℕ, x ∈ Metric.ball (0 : Fin n → DataSpace d) (((k + 1 : ℕ) : ℝ)) →
          DifferentiableAt ℝ F x :=
      MeasureTheory.ae_all_iff.mpr hball
    refine hall.mono ?_
    intro x hx
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    refine hx m ?_
    rw [Metric.mem_ball, dist_eq_norm]
    simpa using lt_of_lt_of_le hm (by exact_mod_cast Nat.le_succ m)
  have hν : ∀ᵐ x ∂ν, DifferentiableAt ℝ F x := hνabs hvol
  refine hν.mono ?_
  intro x hx
  refine ⟨hx, ?_⟩
  intro i a
  have hT : HasFDerivAt (fun y : DataSpace d => Function.update x i y)
      (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (DataSpace d)))) (x i) :=
    hasFDerivAt_update x (i := i) (y := x i)
  have hFslice : DifferentiableAt ℝ (fun y : DataSpace d => F (Function.update x i y)) (x i) := by
    have hx' : DifferentiableAt ℝ F (Function.update x i (x i)) := by simpa using hx
    simpa [Function.comp_def] using hx'.comp (x i) hT.differentiableAt
  have hχx : DifferentiableAt ℝ χ (Function.update x i (x i)) := by
    have hχdiff : Differentiable ℝ χ := hχ.differentiable (by simp)
    simpa using hχdiff.differentiableAt
  have hχslice : DifferentiableAt ℝ (fun y : DataSpace d => χ (Function.update x i y)) (x i) := by
    simpa [Function.comp_def] using hχx.comp (x i) hT.differentiableAt
  rw [show (fun y : DataSpace d => (fun z => χ z * F z) (Function.update x i y))
      = (fun y : DataSpace d => χ (Function.update x i y)) *
        (fun y : DataSpace d => F (Function.update x i y)) by rfl]
  rw [fderiv_mul hχslice hFslice]
  simp [Function.update_eq_self]
  /- @proof-region region.target-node.session.a43c6c7af4cc4322 end -/

end Statlib.Imported

