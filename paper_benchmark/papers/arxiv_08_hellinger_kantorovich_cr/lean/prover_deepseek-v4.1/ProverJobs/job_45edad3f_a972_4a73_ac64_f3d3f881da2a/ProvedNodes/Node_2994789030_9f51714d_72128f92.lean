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
theorem cutoff_product_regularity_and_integrability_9f51714d : ∀ (d : ℕ) (μ : Measure (DataSpace d))
    (hμ : IsProbabilityMeasure μ)
    (hac : μ ≪ (volume : Measure (DataSpace d)))
    (g : DataSpace d → ℝ) (hg : LocallyLipschitz g)
    (χ : DataSpace d → ℝ) (hχ : SmoothCompactSupport χ),
    LocallyLipschitz (fun x : DataSpace d => χ x * g x) ∧
      HasCompactSupport (fun x : DataSpace d => χ x * g x) ∧
      Integrable (fun x : DataSpace d =>
        (χ x * g x) ^ 2 + gradSq (fun y : DataSpace d => χ y * g y) x) μ ∧
      (∀ᵐ x ∂μ, DifferentiableAt ℝ g x) := by
  /- @proof-region region.target-node.session.603fc90a8a0bf3a3 begin -/
  intro d μ hμ hac g hg χ hχ
  rcases hχ with ⟨hχsmooth, hχcomp⟩
  have hχ1 : ContDiff ℝ 1 χ := hχsmooth.of_le (by simp)
  have hχlip : LocallyLipschitz χ := hχ1.locallyLipschitz
  have hhlip : LocallyLipschitz (fun x : DataSpace d => χ x * g x) := by
    have hsqCont : ContDiff ℝ 1 (fun r : ℝ => r ^ 2 / 4) := by fun_prop
    have hsq : LocallyLipschitz (fun r : ℝ => r ^ 2 / 4) :=
      hsqCont.locallyLipschitz
    have hplus : LocallyLipschitz (fun x : DataSpace d => χ x + g x) :=
      hχlip.add hg
    have hminus : LocallyLipschitz (fun x : DataSpace d => χ x - g x) :=
      hχlip.sub hg
    have hp : LocallyLipschitz
        (fun x : DataSpace d => (χ x + g x) ^ 2 / 4) :=
      hsq.comp hplus
    have hm : LocallyLipschitz
        (fun x : DataSpace d => (χ x - g x) ^ 2 / 4) :=
      hsq.comp hminus
    have hres : LocallyLipschitz (fun x : DataSpace d =>
        (χ x + g x) ^ 2 / 4 - (χ x - g x) ^ 2 / 4) :=
      hp.sub hm
    convert hres using 1
    funext x
    ring
  have hhcomp : HasCompactSupport (fun x : DataSpace d => χ x * g x) :=
    hχcomp.mul_right
  refine ⟨hhlip, hhcomp, ?_, ?_⟩
  · let h : DataSpace d → ℝ := fun x => χ x * g x
    change Integrable (fun x : DataSpace d => h x ^ 2 + gradSq h x) μ
    have hcont : Continuous h := hhlip.continuous
    obtain ⟨Ch, hCh⟩ := hhcomp.exists_bound_of_continuous hcont
    obtain ⟨R, hRpos, hRsub⟩ :=
      hhcomp.isBounded.subset_closedBall_lt 0 (0 : DataSpace d)
    have hzero_of_not_mem : ∀ {x : DataSpace d},
        x ∉ Metric.closedBall (0 : DataSpace d) R → h x = 0 := by
      intro x hx
      by_contra hx0
      apply hx
      refine hRsub (subset_closure ?_)
      exact hx0
    let B : Set (DataSpace d) :=
      Metric.closedBall (0 : DataSpace d) (R + 1)
    have hBcompact : IsCompact B :=
      ProperSpace.isCompact_closedBall (0 : DataSpace d) (R + 1)
    obtain ⟨K, hK⟩ :=
      LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hBcompact
        (hhlip.locallyLipschitzOn (s := B))
    have hderiv_bound : ∀ x : DataSpace d,
        ‖fderiv ℝ h x‖ ≤ (K : ℝ) := by
      intro x
      by_cases hxball : x ∈ Metric.ball (0 : DataSpace d) (R + 1)
      · have hxB : x ∈ B :=
          Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hxball))
        have hBnhds : B ∈ nhds x := by
          refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxball) ?_
          intro y hy
          exact Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hy))
        have hloc : ∀ᶠ y in nhds x,
            ‖h y - h x‖ ≤ (K : ℝ) * ‖y - x‖ := by
          refine Filter.eventually_of_mem hBnhds ?_
          intro y hy
          exact hK.norm_sub_le hy hxB
        exact norm_fderiv_le_of_lip' ℝ (f := h) (x₀ := x)
          (C := (K : ℝ)) (by positivity) hloc
      · have hx_ge : R + 1 ≤ dist x (0 : DataSpace d) :=
          le_of_not_gt (by simpa [Metric.mem_ball] using hxball)
        have hx_not_mem : x ∉ Metric.closedBall (0 : DataSpace d) R := by
          intro hxR
          have hdist : dist x (0 : DataSpace d) ≤ R :=
            Metric.mem_closedBall.mp hxR
          linarith
        have hxzero : h x = 0 := hzero_of_not_mem hx_not_mem
        have hδ : 0 < dist x (0 : DataSpace d) - R := by linarith
        have hzero_event : ∀ᶠ y in nhds x, h y = 0 := by
          refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hδ) ?_
          intro y hy
          apply hzero_of_not_mem
          intro hyR
          have hxy : dist y x < dist x (0 : DataSpace d) - R :=
            Metric.mem_ball.mp hy
          have hy0_le : dist y (0 : DataSpace d) ≤ R :=
            Metric.mem_closedBall.mp hyR
          have htri : dist x (0 : DataSpace d) ≤
              dist x y + dist y (0 : DataSpace d) :=
            dist_triangle x y (0 : DataSpace d)
          have hxy_eq : dist x y = dist y x := dist_comm x y
          linarith
        have hloc : ∀ᶠ y in nhds x,
            ‖h y - h x‖ ≤ (0 : ℝ) * ‖y - x‖ := by
          filter_upwards [hzero_event] with y hy
          rw [hy, hxzero]
          simp
        have hbd0 : ‖fderiv ℝ h x‖ ≤ 0 :=
          norm_fderiv_le_of_lip' ℝ (f := h) (x₀ := x) (C := 0)
            (by norm_num) hloc
        exact le_trans hbd0 (by positivity)
    let Cg : ℝ := ∑ a : Fin d,
      ((K : ℝ) * ‖(Pi.single a (1 : ℝ) : DataSpace d)‖) ^ 2
    have hgrad_bound : ∀ x : DataSpace d,
        0 ≤ gradSq h x ∧ gradSq h x ≤ Cg := by
      intro x
      constructor
      · rw [gradSq]
        exact Finset.sum_nonneg (fun a _ => sq_nonneg _)
      · rw [gradSq]
        refine Finset.sum_le_sum (fun a _ => ?_)
        have hp : |pderiv h x a| ≤
            (K : ℝ) * ‖(Pi.single a (1 : ℝ) : DataSpace d)‖ := by
          rw [pderiv]
          calc
            |fderiv ℝ h x (Pi.single a (1 : ℝ) : DataSpace d)|
                = ‖fderiv ℝ h x (Pi.single a (1 : ℝ) : DataSpace d)‖ := by
                    rw [Real.norm_eq_abs]
            _ ≤ ‖fderiv ℝ h x‖ *
                  ‖(Pi.single a (1 : ℝ) : DataSpace d)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (K : ℝ) *
                  ‖(Pi.single a (1 : ℝ) : DataSpace d)‖ :=
                mul_le_mul_of_nonneg_right (hderiv_bound x) (norm_nonneg _)
        have := pow_le_pow_left₀ (abs_nonneg (pderiv h x a)) hp 2
        simpa [sq_abs] using this
    have hCh_nonneg : 0 ≤ Ch := le_trans (norm_nonneg (h 0)) (hCh 0)
    have hh2_bound : ∀ x : DataSpace d, (h x) ^ 2 ≤ Ch ^ 2 := by
      intro x
      have hxabs : |h x| ≤ Ch := by
        have := hCh x
        rwa [Real.norm_eq_abs] at this
      have := pow_le_pow_left₀ (abs_nonneg (h x)) hxabs 2
      simpa [sq_abs] using this
    have hsum_bound : ∀ x : DataSpace d,
        ‖(h x) ^ 2 + gradSq h x‖ ≤ Ch ^ 2 + Cg := by
      intro x
      have hgrad := hgrad_bound x
      have hsum_nonneg : 0 ≤ (h x) ^ 2 + gradSq h x :=
        add_nonneg (sq_nonneg _) hgrad.1
      rw [Real.norm_eq_abs, abs_of_nonneg hsum_nonneg]
      exact add_le_add (hh2_bound x) hgrad.2
    refine MeasureTheory.Integrable.of_bound ?_ (Ch ^ 2 + Cg) ?_
    · have hgrad_meas : Measurable (gradSq h) := by
        unfold gradSq
        refine Finset.measurable_sum (Finset.univ : Finset (Fin d)) ?_
        intro a _
        have hp : Measurable (fun x : DataSpace d => pderiv h x a) :=
          measurable_fderiv_apply_const ℝ h
            (Pi.single a (1 : ℝ) : DataSpace d)
        simpa [pow_two] using hp.mul hp
      exact ((hcont.pow 2).measurable.add hgrad_meas).aestronglyMeasurable
    · exact Filter.Eventually.of_forall hsum_bound
  · have hg_ae_volume :
        ∀ᵐ x ∂(volume : Measure (DataSpace d)), DifferentiableAt ℝ g x := by
      have hcover : ∀ n : ℕ,
          ∀ᵐ x ∂(volume : Measure (DataSpace d)),
            x ∈ Metric.ball (0 : DataSpace d) ((n : ℝ) + 1) →
              DifferentiableAt ℝ g x := by
        intro n
        let s : Set (DataSpace d) :=
          Metric.closedBall (0 : DataSpace d) ((n : ℝ) + 1)
        have hs : IsCompact s :=
          ProperSpace.isCompact_closedBall (0 : DataSpace d) ((n : ℝ) + 1)
        obtain ⟨K, hK⟩ :=
          LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
            (hg.locallyLipschitzOn (s := s))
        obtain ⟨G, hGlip, hGEq⟩ := hK.extend_real
        have hGae : ∀ᵐ x ∂(volume : Measure (DataSpace d)),
            DifferentiableAt ℝ G x :=
          hGlip.ae_differentiableAt (μ := (volume : Measure (DataSpace d)))
        refine hGae.mono ?_
        intro x hxdiff hxball
        have hx_lt : dist x (0 : DataSpace d) < (n : ℝ) + 1 :=
          Metric.mem_ball.mp hxball
        have hδ : 0 < (n : ℝ) + 1 - dist x (0 : DataSpace d) :=
          sub_pos.mpr hx_lt
        have hball_sub :
            Metric.ball x ((n : ℝ) + 1 - dist x (0 : DataSpace d)) ⊆ s := by
          intro y hy
          have hxy : dist y x < (n : ℝ) + 1 - dist x (0 : DataSpace d) :=
            Metric.mem_ball.mp hy
          have htri : dist y (0 : DataSpace d) ≤
              dist y x + dist x (0 : DataSpace d) :=
            dist_triangle y x (0 : DataSpace d)
          exact Metric.mem_closedBall.mpr (by linarith)
        have hs_nhds : s ∈ nhds x :=
          Filter.mem_of_superset (Metric.ball_mem_nhds x hδ) hball_sub
        have hEq : g =ᶠ[nhds x] G :=
          Filter.eventually_of_mem hs_nhds hGEq
        exact hxdiff.congr_of_eventuallyEq hEq
      have hall : ∀ᵐ x ∂(volume : Measure (DataSpace d)), ∀ n : ℕ,
          x ∈ Metric.ball (0 : DataSpace d) ((n : ℝ) + 1) →
            DifferentiableAt ℝ g x :=
        MeasureTheory.ae_all_iff.mpr hcover
      refine hall.mono ?_
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      have hmem : x ∈ Metric.ball (0 : DataSpace d) ((n : ℝ) + 1) := by
        rw [Metric.mem_ball]
        have hdist : dist x (0 : DataSpace d) = ‖x‖ := by simp
        rw [hdist]
        linarith
      exact hx n hmem
    exact hac.ae_le hg_ae_volume
  /- @proof-region region.target-node.session.603fc90a8a0bf3a3 end -/

end Statlib.Imported

