import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem finite_iid_integrable_average_deviation_79f8731c : ∀ (nu : Measure ℝ) (hNu : IsProbabilityMeasure nu)
    (f : ℝ → ℝ) (hfMeas : Measurable f) (hfInt : Integrable f nu)
    (t : ℝ) (ht : 0 < t),
    let a : ℝ := ∫ u, f u ∂nu
    let deviation (d : ℕ) : Set (LassoVec d) :=
      {x : LassoVec d |
        t < |(if d = 0 then 0 else (d : ℝ)⁻¹ * (∑ j : Fin d, f (x j))) - a|}
    (∀ d : ℕ, MeasurableSet (deviation d)) ∧
      Tendsto (fun d : ℕ => (Measure.pi (fun _ : Fin d => nu)).real (deviation d))
        atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.73b08d6625530e76 begin -/
  intro nu hNu f hfMeas hfInt t ht a deviation
  have hdev (d : ℕ) : MeasurableSet (deviation d) := by
    by_cases hd : d = 0
    · simp only [deviation, if_pos hd]
      exact measurableSet_lt measurable_const measurable_const
    · simp only [deviation, if_neg hd]
      have hs : Measurable (fun x : LassoVec d => ∑ j : Fin d, f (x j)) :=
        Finset.measurable_sum _ (fun j _ => hfMeas.comp (measurable_pi_apply j))
      exact measurableSet_lt measurable_const
        (((measurable_const.mul hs).sub measurable_const).abs)
  refine ⟨hdev, ?_⟩
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => nu)
  let X (i : ℕ) (x : ℕ → ℝ) : ℝ := f (x i)
  have hEval (i : ℕ) : Measure.map (fun x : ℕ → ℝ => x i) μ = nu :=
    Measure.infinitePi_map_eval (fun _ : ℕ => nu) i
  have hX (i : ℕ) : Measurable (X i) := hfMeas.comp (measurable_pi_apply i)
  have hInt : Integrable (X 0) μ :=
    (integrable_map_measure hfMeas.aestronglyMeasurable
      (μ := μ) (measurable_pi_apply (0 : ℕ)).aemeasurable).mp ((hEval 0).symm ▸ hfInt)
  have hMean : (∫ x, X 0 x ∂μ) = a := by
    calc
      _ = ∫ u, f u ∂Measure.map (fun x : ℕ → ℝ => x 0) μ :=
        (integral_map (measurable_pi_apply (0 : ℕ)).aemeasurable
          hfMeas.aestronglyMeasurable).symm
      _ = a := by rw [hEval]
  have hInd : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => nu) (X := fun _ : ℕ => f) (fun _ => hfMeas)
  have hId (i : ℕ) : IdentDistrib (X i) (X 0) μ μ := by
    refine ⟨(hX i).aemeasurable, (hX 0).aemeasurable, ?_⟩
    change Measure.map (f ∘ (fun x : ℕ → ℝ => x i)) μ =
      Measure.map (f ∘ (fun x : ℕ → ℝ => x 0)) μ
    rw [← Measure.map_map hfMeas (measurable_pi_apply i),
      ← Measure.map_map hfMeas (measurable_pi_apply (0 : ℕ)), hEval, hEval]
  let A (d : ℕ) (x : ℕ → ℝ) : ℝ := (d : ℝ)⁻¹ * ∑ i ∈ Finset.range d, X i x
  have hAE : ∀ᵐ x ∂μ, Tendsto (fun d => A d x) atTop (𝓝 a) := by
    simpa only [hMean, smul_eq_mul, A] using
      (strong_law_ae X hInt (fun _ _ hij => hInd.indepFun hij) hId)
  have hAM (d : ℕ) : Measurable (A d) :=
    measurable_const.mul (Finset.measurable_sum _ (fun i _ => hX i))
  have hConv : TendstoInMeasure μ A atTop (fun _ => a) :=
    tendstoInMeasure_of_tendsto_ae (fun d => (hAM d).aestronglyMeasurable) hAE
  have hBound := tendstoInMeasure_iff_measureReal_norm.mp hConv t ht
  let proj (d : ℕ) (x : ℕ → ℝ) : LassoVec d := fun j => x j
  have hProjM (d : ℕ) : Measurable (proj d) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply (j : ℕ))
  have hProj (d : ℕ) : Measure.map (proj d) μ = Measure.pi (fun _ : Fin d => nu) := by
    let I := Finset.range d
    let e : I ≃ Fin d :=
      { toFun := fun i => ⟨i.1, Finset.mem_range.mp i.2⟩
        invFun := fun j => ⟨j.1, Finset.mem_range.mpr j.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let E := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e
    have hcomp : proj d = E ∘ I.restrict := by
      funext x j
      obtain ⟨i, rfl⟩ := e.surjective j
      change x (i : ℕ) = E (I.restrict x) (e i)
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    rw [hcomp, ← Measure.map_map E.measurable (Finset.measurable_restrict I),
      Measure.infinitePi_map_restrict (fun _ : ℕ => nu)]
    exact Measure.pi_map_piCongrLeft e (fun _ : Fin d => nu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
    (fun d => measureReal_nonneg) (fun d => ?_)
  rw [← hProj d, Measure.real, Measure.map_apply (hProjM d) (hdev d)]
  refine measureReal_mono (fun x hx => ?_) (by simp)

  have hA : (if d = 0 then 0 else (d : ℝ)⁻¹ * (∑ j : Fin d, f (proj d x j))) = A d x := by
    by_cases hd : d = 0
    · simp [hd, A]
    · simp only [if_neg hd, A, Finset.sum_range, X, proj]
  change t < |(if d = 0 then 0 else (d : ℝ)⁻¹ * (∑ j : Fin d, f (proj d x j))) - a| at hx
  rw [hA] at hx
  change t ≤ ‖A d x - a‖
  rw [Real.norm_eq_abs]
  exact hx.le
  /- @proof-region region.target-node.session.73b08d6625530e76 end -/

end

end Statlib.Imported

