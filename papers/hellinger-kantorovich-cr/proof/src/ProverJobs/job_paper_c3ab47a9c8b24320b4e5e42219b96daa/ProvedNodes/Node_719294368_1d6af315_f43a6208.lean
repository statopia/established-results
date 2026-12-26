import Lean
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Vocabulary
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Base
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.ProvedNodes.Node_3000388346_0f0f8d56_1729e353
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.ExternalNodes.Node_db4d645b77957b8d955d

namespace PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa


open MeasureTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Statlib.Imported
open Filter Topology

open MeasureTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem hk_mollification_gradient_tendsto_ae_1d6af315 : ∀ (m : ℕ) (hm : 1 ≤ m)
    (u : HKSpace m → ℝ) (huCompact : HasCompactSupport u)
    (L : NNReal) (huLip : LipschitzWith L u)
    (eta : HKSpace m → ℝ) (hetaSmooth : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta)
    (hetaNonneg : ∀ y : HKSpace m, 0 ≤ eta y)
    (hetaSupport : tsupport eta ⊆ Metric.ball (0 : HKSpace m) 1)
    (hetaMass : (∫ y : HKSpace m, eta y ∂volume) = 1),
    let v : ℝ → HKSpace m → ℝ := fun t x =>
      ∫ y : HKSpace m, u (x - y) * ((t ^ m)⁻¹ * eta (t⁻¹ • y)) ∂volume
    (∀ t : ℝ, 0 < t → Differentiable ℝ (v t)) →
      ∀ᵐ x : HKSpace m ∂(volume : Measure (HKSpace m)),
        Tendsto (fun t : ℝ => hkGradient (v t) x) (𝓝[>] (0 : ℝ))
          (𝓝 (hkGradient u x)) := by
  /- @proof-region region.target-node.session.e072dbe7830789cb begin -/
  intro m hm u huCompact L huLip eta hetaSmooth hetaCompact hetaNonneg hetaSupport hetaMass v hv
  let a : Fin m → HKSpace m → ℝ := fun j x =>
    fderiv ℝ u x (EuclideanSpace.single j 1)
  have hdiff : ∀ᵐ x : HKSpace m ∂(volume : Measure (HKSpace m)),
      DifferentiableAt ℝ u x := huLip.ae_differentiableAt
  let q : (HKSpace m → ℝ) → Fin m → ℕ → HKSpace m → ℝ := fun f j n x =>
    (n : ℝ) * (f (x + (n : ℝ)⁻¹ • EuclideanSpace.single j 1) - f x)
  have hqLim (f : HKSpace m → ℝ) (j : Fin m) (x : HKSpace m)
      (hx : DifferentiableAt ℝ f x) :
      Tendsto (fun n => q f j n x) atTop (𝓝 (fderiv ℝ f x (EuclideanSpace.single j 1))) := by
    have hn : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := by
      simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
    exact hx.hasFDerivAt.lim (EuclideanSpace.single j 1) hn
  have hqCont (j : Fin m) (n : ℕ) : Continuous (q u j n) := by
    have hu : Continuous u := huLip.continuous
    unfold q
    fun_prop
  have haMeas (j : Fin m) : AEMeasurable (a j) (volume : Measure (HKSpace m)) := by
    apply aemeasurable_of_tendsto_metrizable_ae' (f := q u j)
    · exact fun n => (hqCont j n).measurable.aemeasurable
    · filter_upwards [hdiff] with x hx
      exact hqLim u j x hx
  have hqBound (j : Fin m) (n : ℕ) (x : HKSpace m) : ‖q u j n x‖ ≤ (L : ℝ) := by
    by_cases hn : n = 0
    · simp [q, hn]
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    change ‖(n : ℝ) * (u (x + (n : ℝ)⁻¹ • EuclideanSpace.single j 1) - u x)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg hnpos.le]
    calc
      (n : ℝ) * ‖u (x + (n : ℝ)⁻¹ • EuclideanSpace.single j 1) - u x‖ ≤
          (n : ℝ) * ((L : ℝ) * ‖x + (n : ℝ)⁻¹ • EuclideanSpace.single j (1 : ℝ) - x‖) :=
        mul_le_mul_of_nonneg_left (huLip.norm_sub_le _ _) hnpos.le
      _ = (L : ℝ) := by
        rw [add_sub_cancel_left, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), mul_left_comm,
          mul_inv_cancel₀ hnpos.ne', mul_one]
  have haBound (j : Fin m) : ∀ᵐ x : HKSpace m ∂(volume : Measure (HKSpace m)),
      ‖a j x‖ ≤ (L : ℝ) := by
    filter_upwards [hdiff] with x hx
    exact le_of_tendsto (hqLim u j x hx).norm (Eventually.of_forall fun n => hqBound j n x)
  have haInt (j : Fin m) (K : Set (HKSpace m)) (hK : IsCompact K) :
      IntegrableOn (a j) K volume := by
    letI : IsFiniteMeasure ((volume : Measure (HKSpace m)).restrict K) := by
      constructor
      simpa using hK.measure_lt_top (μ := (volume : Measure (HKSpace m)))
    have habs : (volume : Measure (HKSpace m)).restrict K ≪ volume :=
      Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    exact Integrable.of_bound ((haMeas j).aestronglyMeasurable.mono_ac habs) (L : ℝ)
      (habs.ae_le (haBound j))
  have hcomm (j : Fin m) (x : HKSpace m) (t : ℝ) (ht : 0 < t) :
      fderiv ℝ (v t) x (EuclideanSpace.single j 1) =
        ∫ y : HKSpace m, a j (x - y) * ((t ^ m)⁻¹ * eta (t⁻¹ • y)) ∂volume := by
    let k : HKSpace m → ℝ := fun y => (t ^ m)⁻¹ * eta (t⁻¹ • y)
    have heta : Continuous eta := hetaSmooth.continuous
    have hkCont : Continuous k := by
      unfold k
      fun_prop
    have hkSupp : HasCompactSupport k := by
      apply (isCompact_closedBall (0 : HKSpace m) t).of_isClosed_subset
        (isClosed_closure)
      apply closure_minimal _ Metric.isClosed_closedBall
      intro y hy
      have he : eta (t⁻¹ • y) ≠ 0 := by
        intro he
        exact hy (by simp [k, he])
      have hb := hetaSupport (subset_closure (show t⁻¹ • y ∈ Function.support eta from he))
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)] at hb
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (by simpa [div_eq_inv_mul] using (div_lt_iff₀ ht).mp (show ‖y‖ / t < 1 by simpa [div_eq_inv_mul] using hb) : ‖y‖ < t).le
    have hInt (z : HKSpace m) : Integrable (fun y => u (z - y) * k y) volume := by
      have hu : Continuous u := huLip.continuous
      apply Continuous.integrable_of_hasCompactSupport
      · fun_prop
      · exact hkSupp.mul_left
    have heq (n : ℕ) : q (v t) j n x =
        ∫ y : HKSpace m, q u j n (x - y) * k y ∂volume := by
      have hpoint (y : HKSpace m) : q u j n (x - y) * k y =
          (n : ℝ) * (u ((x + (n : ℝ)⁻¹ • EuclideanSpace.single j 1) - y) * k y -
            u (x - y) * k y) := by
        have hshift : x - y + (n : ℝ)⁻¹ • EuclideanSpace.single j (1 : ℝ) =
            x + (n : ℝ)⁻¹ • EuclideanSpace.single j (1 : ℝ) - y := by abel
        simp only [q, hshift]
        ring
      simp_rw [hpoint]
      rw [integral_const_mul, integral_sub (hInt _) (hInt _)]
    have hadd := (Measure.measurePreserving_sub_left (volume : Measure (HKSpace m)) x).quasiMeasurePreserving
    have hlim : Tendsto (fun n : ℕ => ∫ y : HKSpace m, q u j n (x - y) * k y ∂volume)
        atTop (𝓝 (∫ y : HKSpace m, a j (x - y) * k y ∂volume)) := by
      apply tendsto_integral_of_dominated_convergence (fun y => (L : ℝ) * ‖k y‖)
      · intro n
        exact (((hqCont j n).comp (by fun_prop)).mul hkCont).measurable.aestronglyMeasurable
      · exact (hkCont.integrable_of_hasCompactSupport hkSupp).norm.const_mul _
      · intro n
        exact Eventually.of_forall fun y => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hqBound j n (x - y)) (norm_nonneg _)
      · filter_upwards [hadd.ae hdiff] with y hy
        exact (hqLim u j (x - y) hy).mul tendsto_const_nhds
    exact tendsto_nhds_unique (hqLim (v t) j x (hv t ht x)) (by simpa only [heq] using hlim)
  have hcoord (j : Fin m) : ∀ᵐ x : HKSpace m ∂(volume : Measure (HKSpace m)),
      Tendsto (fun t : ℝ => fderiv ℝ (v t) x (EuclideanSpace.single j 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (a j x)) := by
    have hloc : LocallyIntegrable (a j) (volume : Measure (HKSpace m)) :=
      locallyIntegrable_iff.mpr (haInt j)
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
      (volume : Measure (HKSpace m)) hloc 1
    filter_upwards [hleb] with x hx
    have hclosed := hx (fun _ : ℝ => x) (fun r : ℝ => r) tendsto_id
      (hpos.mono fun r hr => Metric.mem_closedBall_self (by simpa using hr.le))
    letI : Nontrivial (HKSpace m) := by
      let i : Fin m := ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le hm)⟩
      refine ⟨⟨EuclideanSpace.single i 1, 0, ?_⟩⟩
      intro he
      have := congrArg norm he
      simpa [EuclideanSpace.norm_single] using this
    have hsets (r : ℝ) : Metric.ball x r =ᶠ[ae (volume : Measure (HKSpace m))]
        Metric.closedBall x r := by
      have hs : ∀ᵐ y ∂(volume : Measure (HKSpace m)), y ∉ Metric.sphere x r := by
        rw [ae_iff]
        simpa using (volume : Measure (HKSpace m)).addHaar_sphere x r
      filter_upwards [hs] with y hy
      change (y ∈ Metric.ball x r) = (y ∈ Metric.closedBall x r)
      rw [Metric.mem_ball, Metric.mem_closedBall, Metric.mem_sphere] at *
      exact propext ⟨le_of_lt, fun h => lt_of_le_of_ne h hy⟩
    have hmean (r : ℝ) :
        (⨍ y in Metric.closedBall x r, ‖a j y - a j x‖ ∂volume) =
          (∫ y in Metric.ball x r, |a j y - a j x| ∂volume) /
            ((volume : Measure (HKSpace m)) (Metric.ball x r)).toReal := by
      rw [setAverage_eq, ← Measure.restrict_congr_set (hsets r)]
      rw [Measure.real, ← measure_congr (hsets r)]
      simp only [smul_eq_mul, Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
    have hball : Tendsto (fun r : ℝ =>
        (∫ y in Metric.ball x r, |a j y - a j x| ∂volume) /
          ((volume : Measure (HKSpace m)) (Metric.ball x r)).toReal)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [hmean] using hclosed
    have hconv := ext_mollifier_convergence_at_lebesgue_points_leo17_db4d645b
      m hm (a j) (haInt j) eta hetaSmooth hetaCompact hetaNonneg hetaSupport hetaMass x hball
    exact hconv.congr' (hpos.mono fun t ht => (hcomm j x t ht).symm)
  have hall : ∀ᵐ x : HKSpace m ∂(volume : Measure (HKSpace m)),
      ∀ j : Fin m, Tendsto (fun t : ℝ => fderiv ℝ (v t) x (EuclideanSpace.single j 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (a j x)) := by
    exact MeasureTheory.ae_all_iff.mpr hcoord
  filter_upwards [hall] with x hx
  unfold hkGradient
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hx)
  /- @proof-region region.target-node.session.e072dbe7830789cb end -/

end

end Statlib.Imported

