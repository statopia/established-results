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
theorem aemeasurable_slice_fderiv_locally_lipschitz_d34f83a8 : ∀ {d n : ℕ} (hn : 0 < n)
    (f : (Fin n → DataSpace d) → ℝ) (hf : LocallyLipschitz f),
    (∀ (i : Fin n) (a : Fin d),
      AEMeasurable
        (fun x : Fin n → DataSpace d =>
          fderiv ℝ (fun y : DataSpace d => f (Function.update x i y)) (x i)
            (Pi.single a (1 : ℝ) : DataSpace d))
        (volume : Measure (Fin n → DataSpace d))) ∧
    (∀ (i : Fin n) (a : Fin d),
      ∃ g : (Fin n → DataSpace d) → ℝ, Measurable g ∧
        ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
          g x = fderiv ℝ (fun y : DataSpace d => f (Function.update x i y)) (x i)
            (Pi.single a (1 : ℝ) : DataSpace d)) ∧
    (∀ (ν : Measure (Fin n → DataSpace d)),
      ν ≪ (volume : Measure (Fin n → DataSpace d)) →
        ∀ (i : Fin n) (a : Fin d),
          AEMeasurable
            (fun x : Fin n → DataSpace d =>
              fderiv ℝ (fun y : DataSpace d => f (Function.update x i y)) (x i)
                (Pi.single a (1 : ℝ) : DataSpace d)) ν) := by
  /- @proof-region region.target-node.session.a3fce7daa2d083e1 begin -/
  intro d n hn f hf
  have hrep : ∀ (i : Fin n) (a : Fin d),
      ∃ g : (Fin n → DataSpace d) → ℝ, Measurable g ∧
        ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
          g x = fderiv ℝ (fun y : DataSpace d => f (Function.update x i y)) (x i)
            (Pi.single a (1 : ℝ) : DataSpace d) := by
    intro i a
    let v : Fin n → DataSpace d :=
      Pi.single i (Pi.single a (1 : ℝ) : DataSpace d)
    let q : ℕ → (Fin n → DataSpace d) → ℝ :=
      fun k x => ((k : ℝ) + 1) * (f (x + (((k : ℝ) + 1)⁻¹) • v) - f x)
    have hdiff : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
        DifferentiableAt ℝ f x := by
      have hball : ∀ k : ℕ, ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
          x ∈ Metric.ball (0 : Fin n → DataSpace d) (k : ℝ) →
            DifferentiableAt ℝ f x := by
        intro k
        have hcomp : IsCompact (Metric.closedBall (0 : Fin n → DataSpace d) (k : ℝ)) :=
          ProperSpace.isCompact_closedBall (0 : Fin n → DataSpace d) (k : ℝ)
        obtain ⟨K, hK⟩ :=
          LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcomp
            (hf.locallyLipschitzOn (s := Metric.closedBall (0 : Fin n → DataSpace d) (k : ℝ)))
        have hKball : LipschitzOnWith K f
            (Metric.ball (0 : Fin n → DataSpace d) (k : ℝ)) :=
          hK.mono Metric.ball_subset_closedBall
        have hae := hKball.ae_differentiableWithinAt
          (μ := (volume : Measure (Fin n → DataSpace d))) Metric.isOpen_ball.measurableSet
        rw [MeasureTheory.ae_restrict_iff' Metric.isOpen_ball.measurableSet] at hae
        filter_upwards [hae] with x hx hmem
        have hwd : DifferentiableWithinAt ℝ f
            (Metric.ball (0 : Fin n → DataSpace d) (k : ℝ)) x := hx hmem
        exact ((DifferentiableWithinAt.hasFDerivWithinAt hwd).hasFDerivAt
          (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt
      have hall : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
          ∀ k : ℕ, x ∈ Metric.ball (0 : Fin n → DataSpace d) (k : ℝ) →
            DifferentiableAt ℝ f x := by
        rw [MeasureTheory.ae_all_iff]
        exact hball
      filter_upwards [hall] with x hx
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact hx k (by simpa [Metric.mem_ball, dist_eq_norm] using hk)
    have hq_meas : ∀ k : ℕ, Measurable (q k) := by
      intro k
      exact (continuous_const.mul
        ((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous)).measurable
    have hconv : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
        Tendsto (fun k : ℕ => q k x) atTop
          (nhds (fderiv ℝ (fun y : DataSpace d => f (Function.update x i y)) (x i)
            (Pi.single a (1 : ℝ) : DataSpace d))) := by
      filter_upwards [hdiff] with x hx
      let L : DataSpace d →L[ℝ] (Fin n → DataSpace d) :=
        ContinuousLinearMap.pi (fun j : Fin n =>
          if j = i then ContinuousLinearMap.id ℝ (DataSpace d) else 0)
      have hu : HasFDerivAt (fun y : DataSpace d => Function.update x i y) L (x i) := by
        rw [hasFDerivAt_pi]
        intro j
        by_cases hji : j = i
        · subst hji
          simpa [L, Function.update] using
            (hasFDerivAt_id (𝕜 := ℝ) (x := x j))
        · simpa [L, Function.update, hji] using
            (hasFDerivAt_const (𝕜 := ℝ) (x := x i) (c := x j))
      have hf_update : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
        simpa [Function.update_eq_self] using hx.hasFDerivAt
      have hslice_has : HasFDerivAt (fun y : DataSpace d => f (Function.update x i y))
          ((fderiv ℝ f x).comp L) (x i) :=
        hf_update.comp (x i) hu
      have hL : L (Pi.single a (1 : ℝ) : DataSpace d) = v := by
        ext j l
        by_cases hji : j = i
        · subst hji
          simp [L, v]
        · simp [L, v, hji]
      have hslice_eq : fderiv ℝ (fun y : DataSpace d => f (Function.update x i y)) (x i)
            (Pi.single a (1 : ℝ) : DataSpace d) = fderiv ℝ f x v := by
        have h := congrArg
          (fun T : DataSpace d →L[ℝ] ℝ => T (Pi.single a (1 : ℝ))) hslice_has.fderiv
        simpa [ContinuousLinearMap.comp_apply, hL] using h
      rw [hslice_eq]
      have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).add_const x
      have hderiv : HasDerivAt (fun t : ℝ => f (x + t • v)) ((fderiv ℝ f x) v) 0 := by
        have h := (hx.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
        simpa [Function.comp_def, zero_smul, add_zero] using h
      have ht0 : Tendsto (fun k : ℕ => (((k : ℝ) + 1)⁻¹)) atTop (nhds (0 : ℝ)) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have htpos : ∀ᶠ k : ℕ in atTop, (((k : ℝ) + 1)⁻¹) ∈ Set.Ioi (0 : ℝ) := by
        filter_upwards with k
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact inv_pos.mpr hk
      have ht : Tendsto (fun k : ℕ => (((k : ℝ) + 1)⁻¹)) atTop
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0 htpos
      have htend := hderiv.tendsto_slope_zero_right.comp ht
      simpa [q, Function.comp_def, zero_smul, add_zero, inv_inv, smul_eq_mul] using htend
    have hA : AEMeasurable
        (fun x : Fin n → DataSpace d =>
          fderiv ℝ (fun y : DataSpace d => f (Function.update x i y)) (x i)
            (Pi.single a (1 : ℝ) : DataSpace d))
        (volume : Measure (Fin n → DataSpace d)) := by
      let D : (Fin n → DataSpace d) → ℝ := fun x =>
        fderiv ℝ (fun y : DataSpace d => f (Function.update x i y)) (x i)
          (Pi.single a (1 : ℝ) : DataSpace d)
      have hq_enn : ∀ k : ℕ, AEMeasurable
          (fun x : Fin n → DataSpace d => ENNReal.ofReal (q k x))
          (volume : Measure (Fin n → DataSpace d)) := by
        intro k
        exact (ENNReal.continuous_ofReal.measurable.comp (hq_meas k)).aemeasurable
      have hconv_enn : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
          Tendsto (fun k : ℕ => ENNReal.ofReal (q k x)) atTop
            (nhds (ENNReal.ofReal (D x))) := by
        filter_upwards [hconv] with x hx
        exact (ENNReal.continuous_ofReal.tendsto (D x)).comp hx
      have hU : AEMeasurable
          (fun x : Fin n → DataSpace d => ENNReal.ofReal (D x))
          (volume : Measure (Fin n → DataSpace d)) :=
        ENNReal.aemeasurable_of_tendsto hq_enn hconv_enn
      have hq_enn_neg : ∀ k : ℕ, AEMeasurable
          (fun x : Fin n → DataSpace d => ENNReal.ofReal (-(q k x)))
          (volume : Measure (Fin n → DataSpace d)) := by
        intro k
        exact (ENNReal.continuous_ofReal.measurable.comp (hq_meas k).neg).aemeasurable
      have hconv_enn_neg : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
          Tendsto (fun k : ℕ => ENNReal.ofReal (-(q k x))) atTop
            (nhds (ENNReal.ofReal (-(D x)))) := by
        filter_upwards [hconv] with x hx
        exact (ENNReal.continuous_ofReal.tendsto (-(D x))).comp hx.neg
      have hV : AEMeasurable
          (fun x : Fin n → DataSpace d => ENNReal.ofReal (-(D x)))
          (volume : Measure (Fin n → DataSpace d)) :=
        ENNReal.aemeasurable_of_tendsto hq_enn_neg hconv_enn_neg
      obtain ⟨u, hu, hu_eq⟩ := hU
      obtain ⟨v, hv, hv_eq⟩ := hV
      refine ⟨fun x => (u x).toReal - (v x).toReal, ?_, ?_⟩
      · exact (ENNReal.measurable_toReal.comp hu).sub
          (ENNReal.measurable_toReal.comp hv)
      · have hsub : ∀ r : ℝ,
            (ENNReal.ofReal r).toReal - (ENNReal.ofReal (-r)).toReal = r := by
          intro r
          simp only [ENNReal.toReal_ofReal']
          rw [max_def, max_def]
          split_ifs <;> linarith
        filter_upwards [hu_eq, hv_eq] with x hux hvx
        rw [← hux, ← hvx]
        exact (hsub (D x)).symm
    obtain ⟨g, hg, hfg⟩ := hA
    exact ⟨g, hg, Filter.EventuallyEq.symm hfg⟩
  refine ⟨?_, hrep, ?_⟩
  · intro i a
    obtain ⟨g, hg, hgae⟩ := hrep i a
    exact ⟨g, hg, Filter.EventuallyEq.symm hgae⟩
  · intro ν hν i a
    obtain ⟨g, hg, hgae⟩ := hrep i a
    exact ⟨g, hg, Filter.EventuallyEq.symm (hν.ae_le hgae)⟩
  /- @proof-region region.target-node.session.a3fce7daa2d083e1 end -/

end Statlib.Imported

