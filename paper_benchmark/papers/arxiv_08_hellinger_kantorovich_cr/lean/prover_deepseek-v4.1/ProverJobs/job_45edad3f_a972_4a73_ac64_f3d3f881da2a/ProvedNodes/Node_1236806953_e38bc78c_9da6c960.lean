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
theorem grad_sq_difference_integrable_e38bc78c : ∀ {d : ℕ} (hd : 0 < d)
    (μ : Measure (DataSpace d)) (hμ : IsProbabilityMeasure μ)
    (hac : μ ≪ (volume : Measure (DataSpace d)))
    (h : DataSpace d → ℝ) (hh_lip : LocallyLipschitz h) (hh_cs : HasCompactSupport h)
    (f : DataSpace d → ℝ) (hf : SmoothCompactSupport f),
    Integrable (fun x : DataSpace d => gradSq (fun y : DataSpace d => f y - h y) x) μ := by
  /- @proof-region region.target-node.session.d98ea61e6e5ed332 begin -/
  intro d hd μ hμ hac h hh_lip hh_cs f hf
  haveI : IsProbabilityMeasure μ := hμ
  have hh_cont : Continuous h := hh_lip.continuous
  have hf_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := hf.1
  have hf_cont : Continuous f := hf_contDiff.continuous
  have hf_lip : LocallyLipschitz f :=
    (hf_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).locallyLipschitz
  have hg_lip : LocallyLipschitz (fun y : DataSpace d => f y - h y) := hf_lip.sub hh_lip
  have hg_cont : Continuous (fun y : DataSpace d => f y - h y) := hf_cont.sub hh_cont
  have hg_cs : HasCompactSupport (fun y : DataSpace d => f y - h y) := by
    unfold HasCompactSupport
    have hf_comp : IsCompact (closure (Function.support f)) := hf.2
    have hh_comp : IsCompact (closure (Function.support h)) := hh_cs
    have hU : IsCompact (closure (Function.support f) ∪ closure (Function.support h)) :=
      hf_comp.union hh_comp
    have hsub : closure (Function.support (fun y : DataSpace d => f y - h y)) ⊆
        closure (Function.support f) ∪ closure (Function.support h) := by
      rw [← closure_union]
      exact closure_mono (Function.support_sub f h)
    exact IsCompact.of_isClosed_subset hU isClosed_closure hsub
  let g : DataSpace d → ℝ := fun y => f y - h y
  have hgb : Bornology.IsBounded (closure (Function.support g)) := hg_cs.isBounded
  obtain ⟨R, hR⟩ := hgb.subset_closedBall (0 : DataSpace d)
  have hS_compact : IsCompact (Metric.closedBall (0 : DataSpace d) (R + 1)) :=
    ProperSpace.isCompact_closedBall 0 (R + 1)
  have hg_lipOnS :
      LocallyLipschitzOn (Metric.closedBall (0 : DataSpace d) (R + 1)) g :=
    hg_lip.locallyLipschitzOn
  obtain ⟨K, hK⟩ := hg_lipOnS.exists_lipschitzOnWith_of_compact hS_compact
  have hfderiv_bound : ∀ x : DataSpace d, ‖fderiv ℝ g x‖ ≤ (K : ℝ) := by
    intro x
    by_cases hx : x ∈ closure (Function.support g)
    · have hxR : dist x (0 : DataSpace d) ≤ R := by
        simpa [Metric.mem_closedBall, dist_comm] using hR hx
      have hxS : x ∈ Metric.closedBall (0 : DataSpace d) (R + 1) := by
        rw [Metric.mem_closedBall]
        linarith
      have hxball : x ∈ Metric.ball (0 : DataSpace d) (R + 1) := by
        rw [Metric.mem_ball]
        linarith
      have hevS : ∀ᶠ y in nhds x, y ∈ Metric.closedBall (0 : DataSpace d) (R + 1) :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxball) Metric.ball_subset_closedBall
      have hlip_event :
          ∀ᶠ y in nhds x, ‖g y - g x‖ ≤ (K : ℝ) * ‖y - x‖ := by
        filter_upwards [hevS] with y hy
        exact hK.norm_sub_le hy hxS
      exact norm_fderiv_le_of_lip' ℝ (by positivity) hlip_event
    · have hx_supp : x ∉ Function.support g := fun h => hx (subset_closure h)
      have hx_zero : g x = 0 := not_not.mp hx_supp
      have hev_supp : ∀ᶠ y in nhds x, y ∉ Function.support g := by
        refine Filter.mem_of_superset
          (isClosed_closure.isOpen_compl.mem_nhds hx) ?_
        intro y hy hys
        exact hy (subset_closure hys)
      have hzero_event : ∀ᶠ y in nhds x, ‖g y - g x‖ ≤ (0 : ℝ) * ‖y - x‖ := by
        filter_upwards [hev_supp] with y hy
        have hy_zero : g y = 0 := not_not.mp hy
        simp [hy_zero, hx_zero]
      have hzero_bound : ‖fderiv ℝ g x‖ ≤ (0 : ℝ) :=
        norm_fderiv_le_of_lip' ℝ (le_refl (0 : ℝ)) hzero_event
      exact le_trans hzero_bound (by positivity)
  have hmeas_pderiv : ∀ a : Fin d, Measurable (fun x : DataSpace d => pderiv g x a) := by
    intro a
    simpa [pderiv] using
      measurable_fderiv_apply_const ℝ g (Pi.single a (1 : ℝ) : DataSpace d)
  have hmeas_grad : Measurable (fun x : DataSpace d => gradSq g x) := by
    unfold gradSq
    refine Finset.measurable_sum Finset.univ ?_
    intro a _
    simpa [pow_two] using (hmeas_pderiv a).mul (hmeas_pderiv a)
  have hpderiv_bound :
      ∀ (x : DataSpace d) (a : Fin d), |pderiv g x a| ≤ (K : ℝ) := by
    intro x a
    have hsingle : ‖(Pi.single a (1 : ℝ) : DataSpace d)‖ = 1 := by
      simpa using (Pi.norm_single (ι := Fin d) (G := fun _ : Fin d => ℝ) (i := a) (y := (1 : ℝ)))
    have h_eval : ‖fderiv ℝ g x (Pi.single a (1 : ℝ) : DataSpace d)‖ ≤ (K : ℝ) := by
      calc
        ‖fderiv ℝ g x (Pi.single a (1 : ℝ) : DataSpace d)‖
            ≤ ‖fderiv ℝ g x‖ * ‖(Pi.single a (1 : ℝ) : DataSpace d)‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K : ℝ) * 1 := by
              exact mul_le_mul (hfderiv_bound x) hsingle.le (norm_nonneg _) (by positivity)
        _ = (K : ℝ) := by ring
    simpa [pderiv, Real.norm_eq_abs] using h_eval
  have hgrad_bound : ∀ x : DataSpace d, ‖gradSq g x‖ ≤ (d : ℝ) * (K : ℝ) ^ 2 := by
    intro x
    have hnonneg : 0 ≤ gradSq g x := by
      unfold gradSq
      exact Finset.sum_nonneg (fun a _ => sq_nonneg (pderiv g x a))
    have hsum_le : gradSq g x ≤ (d : ℝ) * (K : ℝ) ^ 2 := by
      unfold gradSq
      calc
        ∑ a : Fin d, (pderiv g x a) ^ 2 ≤ ∑ _a : Fin d, (K : ℝ) ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro a _
          rw [← sq_abs (pderiv g x a)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hpderiv_bound x a) 2
        _ = (d : ℝ) * (K : ℝ) ^ 2 := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hsum_le
  exact Integrable.of_bound hmeas_grad.aestronglyMeasurable
    ((d : ℝ) * (K : ℝ) ^ 2) (Filter.Eventually.of_forall hgrad_bound)
  /- @proof-region region.target-node.session.d98ea61e6e5ed332 end -/

end Statlib.Imported

