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
theorem one_dim_lipschitz_ibp_9e607e1b : ∀ (h dK φ : ℝ → ℝ)
    (hh_lip : LocallyLipschitz h)
    (hh_cs : HasCompactSupport h)
    (hφ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφ_cs : HasCompactSupport φ)
    (hderiv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt h (dK t) t),
    AEStronglyMeasurable h (volume : Measure ℝ) ∧
    AEStronglyMeasurable dK (volume : Measure ℝ) ∧
    (∀ A B : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc A B)), |h t| ≤ C) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc A B)), |dK t| ≤ C)) ∧
    Integrable (fun t : ℝ => h t * deriv φ t) (volume : Measure ℝ) ∧
    Integrable (fun t : ℝ => dK t * φ t) (volume : Measure ℝ) ∧
    (∫ t : ℝ, h t * deriv φ t ∂(volume : Measure ℝ))
      = -(∫ t : ℝ, dK t * φ t ∂(volume : Measure ℝ)) := by
  /- @proof-region region.target-node.session.c9a34106eaae35f3 begin -/
  intro h dK φ hh_lip hh_cs hφ_smooth hφ_cs hderiv
  have hh_cont : Continuous h := hh_lip.continuous
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hφ_deriv_cont : Continuous (deriv φ) :=
    hφ_smooth.continuous_deriv (by simp)
  have hφ_deriv_cs : HasCompactSupport (deriv φ) := hφ_cs.deriv
  have hh_integrable : Integrable h (volume : Measure ℝ) :=
    hh_cont.integrable_of_hasCompactSupport hh_cs
  obtain ⟨Mφ, hMφ⟩ := hφ_deriv_cs.exists_bound_of_continuous hφ_deriv_cont
  have hh_meas : AEStronglyMeasurable h (volume : Measure ℝ) := hh_cont.aestronglyMeasurable
  have hdK_meas : AEStronglyMeasurable dK (volume : Measure ℝ) :=
    (measurable_deriv h).aestronglyMeasurable.congr
      (hderiv.mono fun t ht => ht.deriv)
  have hφ_integrable : Integrable φ (volume : Measure ℝ) :=
    hφ_cont.integrable_of_hasCompactSupport hφ_cs
  have hφ_abs_integrable : Integrable (fun t : ℝ => |φ t|) (volume : Measure ℝ) :=
    hφ_integrable.abs
  have hK_h : IsCompact (tsupport h) := hh_cs
  have hK_φ : IsCompact (tsupport φ) := hφ_cs
  have hK_dφ : IsCompact (tsupport (deriv φ)) := hφ_deriv_cs
  have hK_union : IsCompact (tsupport h ∪ tsupport φ ∪ tsupport (deriv φ)) :=
    (hK_h.union hK_φ).union hK_dφ
  obtain ⟨r, hr⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hK_union.isBounded
  let R : ℝ := |r| + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have h_union_Icc : tsupport h ∪ tsupport φ ∪ tsupport (deriv φ) ⊆ Set.Icc (-R) R := by
    intro x hx
    have hxr : |x| ≤ r := by
      have hxball : x ∈ Metric.closedBall (0 : ℝ) r := hr hx
      have := Metric.mem_closedBall.mp hxball
      simpa [Real.dist_eq] using this
    have hxR : |x| ≤ R := by
      have hrle : r ≤ |r| := le_abs_self r
      dsimp [R]
      linarith
    exact abs_le.mp hxR
  have hsupp_h : Function.support h ⊆ Set.Icc (-R) R := by
    intro x hx
    exact h_union_Icc (Or.inl (Or.inl (subset_closure hx)))
  have hsupp_φ : Function.support φ ⊆ Set.Icc (-R) R := by
    intro x hx
    exact h_union_Icc (Or.inl (Or.inr (subset_closure hx)))
  have hsupp_dφ : Function.support (deriv φ) ⊆ Set.Icc (-R) R := by
    intro x hx
    exact h_union_Icc (Or.inr (subset_closure hx))
  let S0 := Set.Icc (-R - 1) (R + 1)
  have hS0_compact : IsCompact S0 := isCompact_Icc
  obtain ⟨K, hK⟩ :=
    (hh_lip.locallyLipschitzOn (s := S0)).exists_lipschitzOnWith_of_compact hS0_compact
  have hderiv_bound_R : ∀ x ∈ Set.Icc (-R) R, |deriv h x| ≤ (K : ℝ) := by
    intro x hx
    have hS0_nhds : S0 ∈ nhds x := by
      have hxIoo : x ∈ Set.Ioo (-R - 1) (R + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioo hxIoo)
        (fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
    have hnd := norm_deriv_le_of_lipschitzOn (f := h) hS0_nhds hK
    simpa [Real.norm_eq_abs] using hnd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hh_meas
  · exact hdK_meas
  · intro A B
    let a := min A B
    let b := max A B
    let S := Set.Icc (a - 1) (b + 1)
    have hS_compact : IsCompact S := isCompact_Icc
    obtain ⟨K, hK⟩ :=
      (hh_lip.locallyLipschitzOn (s := S)).exists_lipschitzOnWith_of_compact hS_compact
    have hS_nhds : ∀ x ∈ Set.Icc A B, S ∈ nhds x := by
      intro x hx
      have hAB : A ≤ B := hx.1.trans hx.2
      have hax : a ≤ x := by
        dsimp [a]
        rw [min_eq_left hAB]
        exact hx.1
      have hxb : x ≤ b := by
        dsimp [b]
        rw [max_eq_right hAB]
        exact hx.2
      have hxIoo : x ∈ Set.Ioo (a - 1) (b + 1) := ⟨by linarith, by linarith⟩
      exact Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioo hxIoo)
        (fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
    have hderiv_bound : ∀ x ∈ Set.Icc A B, |deriv h x| ≤ (K : ℝ) := by
      intro x hx
      have hnd := norm_deriv_le_of_lipschitzOn (f := h) (hS_nhds x hx) hK
      simpa [Real.norm_eq_abs] using hnd
    let C : ℝ := |h a| + (K : ℝ) * (|b - a| + 1)
    have hba : a ≤ b := min_le_max
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := by positivity
    have hC_nonneg : 0 ≤ C := by
      dsimp [C]
      positivity
    have haS : a ∈ S := by
      dsimp [S]
      exact ⟨by linarith, by linarith⟩
    have hxS_of_mem : ∀ x ∈ Set.Icc A B, x ∈ S := by
      intro x hx
      have hAB : A ≤ B := hx.1.trans hx.2
      have hax : a ≤ x := by
        dsimp [a]
        rw [min_eq_left hAB]
        exact hx.1
      have hxb : x ≤ b := by
        dsimp [b]
        rw [max_eq_right hAB]
        exact hx.2
      exact ⟨by linarith, by linarith⟩
    have hh_bound : ∀ x ∈ Set.Icc A B, |h x| ≤ C := by
      intro x hx
      have hxS : x ∈ S := hxS_of_mem x hx
      have hAB : A ≤ B := hx.1.trans hx.2
      have hax : a ≤ x := by
        dsimp [a]
        rw [min_eq_left hAB]
        exact hx.1
      have hxb : x ≤ b := by
        dsimp [b]
        rw [max_eq_right hAB]
        exact hx.2
      have hdist : dist (h x) (h a) ≤ (K : ℝ) * dist x a :=
        hK.dist_le_mul x hxS a haS
      have hdist_le : dist x a ≤ |b - a| := by
        rw [Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr hax),
          abs_of_nonneg (sub_nonneg.mpr hba)]
        linarith
      have hdist_le_K : dist (h x) (h a) ≤ (K : ℝ) * |b - a| :=
        hdist.trans (mul_le_mul_of_nonneg_left hdist_le hK_nonneg)
      calc
        |h x| = |(h x - h a) + h a| := by ring_nf
        _ ≤ |h x - h a| + |h a| := abs_add_le _ _
        _ = dist (h x) (h a) + |h a| := by rw [Real.dist_eq]
        _ ≤ (K : ℝ) * |b - a| + |h a| := by gcongr
        _ ≤ C := by
          dsimp [C]
          have : (K : ℝ) * |b - a| ≤ (K : ℝ) * (|b - a| + 1) := by gcongr; linarith
          linarith
    have hK_le_C : (K : ℝ) ≤ C := by
      dsimp [C]
      have h1 : (K : ℝ) ≤ (K : ℝ) * (|b - a| + 1) := by
        nlinarith [abs_nonneg (b - a)]
      linarith [abs_nonneg (h a)]
    refine ⟨C, hC_nonneg, ?_, ?_⟩
    · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht => hh_bound t ht
    · have hd : ∀ᵐ t ∂(volume.restrict (Set.Icc A B)), dK t = deriv h t :=
        (hderiv.filter_mono (ae_mono Measure.restrict_le_self)).mono fun t ht => ht.deriv.symm
      exact (hd.and (ae_restrict_mem measurableSet_Icc)).mono fun t ht =>
        by
          rw [ht.1]
          exact (hderiv_bound t ht.2).trans hK_le_C
  · have hcs : HasCompactSupport (fun t : ℝ => h t * deriv φ t) :=
      hφ_deriv_cs.mul_left (f := h)
    exact (hh_cont.mul hφ_deriv_cont).integrable_of_hasCompactSupport hcs
  · let Cb : ℝ := (K : ℝ)
    have hCb_nonneg : 0 ≤ Cb := by dsimp [Cb]; positivity
    have hdom : Integrable (fun t : ℝ => Cb * |φ t|) (volume : Measure ℝ) :=
      hφ_abs_integrable.const_mul Cb
    have hint_meas : AEStronglyMeasurable (fun t : ℝ => dK t * φ t) (volume : Measure ℝ) :=
      hdK_meas.mul hφ_cont.aestronglyMeasurable
    have hpoint : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
        ‖dK t * φ t‖ ≤ Cb * |φ t| := by
      refine hderiv.mono ?_
      intro t ht
      by_cases hzero : φ t = 0
      · simp [hzero]
      · have htIcc : t ∈ Set.Icc (-R) R := hsupp_φ hzero
        have hdt : deriv h t = dK t := ht.deriv
        have hdb : |dK t| ≤ Cb := by
          rw [← hdt]
          exact hderiv_bound_R t htIcc
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hdb (abs_nonneg _)
    exact hdom.mono' hint_meas hpoint
  · let M := max Mφ 0
    have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
    have hM_bound : ∀ t : ℝ, |deriv φ t| ≤ M := by
      intro t
      have h1 : |deriv φ t| ≤ Mφ := by
        simpa [Real.norm_eq_abs] using hMφ t
      exact h1.trans (le_max_left Mφ 0)
    have hφ_diff : Differentiable ℝ φ := hφ_smooth.differentiable (by simp)
    have hφ_sub_bound : ∀ t ε : ℝ, |φ (t + ε) - φ t| ≤ M * |ε| := by
      intro t ε
      have hres := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := φ) (s := (Set.univ : Set ℝ))
        (fun x _ => hφ_diff x)
        (fun x _ => by simpa [Real.norm_eq_abs] using hM_bound x)
        convex_univ (Set.mem_univ t) (Set.mem_univ (t + ε))
      simpa [Real.norm_eq_abs] using hres
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let F1 : ℝ → ℝ → ℝ := fun ε t => h t * ((φ (t + ε) - φ t) / ε)
    let b1 : ℝ → ℝ := fun t => M * |h t|
    have hb1_integrable : Integrable b1 (volume : Measure ℝ) := by
      dsimp [b1]
      exact hh_integrable.abs.const_mul M
    have hF1_meas : ∀ᶠ ε in l, AEStronglyMeasurable (F1 ε) (volume : Measure ℝ) := by
      exact Filter.Eventually.of_forall fun ε =>
        (show Continuous (fun t : ℝ => h t * ((φ (t + ε) - φ t) / ε)) from by
          continuity).aestronglyMeasurable
    have hF1_bound : ∀ᶠ ε in l,
        ∀ᵐ t : ℝ ∂(volume : Measure ℝ), ‖F1 ε t‖ ≤ b1 t := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεpos : 0 < ε := hε
      refine Filter.Eventually.of_forall fun t => ?_
      have hquot_abs : |φ (t + ε) - φ t| / |ε| ≤ M := by
        rw [abs_of_pos hεpos, div_le_iff₀ hεpos]
        simpa [abs_of_pos hεpos] using hφ_sub_bound t ε
      have hmul_abs : |h t * ((φ (t + ε) - φ t) / ε)| ≤ M * |h t| := by
        rw [abs_mul, abs_div]
        calc
          |h t| * (|φ (t + ε) - φ t| / |ε|) ≤ |h t| * M := by
            gcongr
          _ = M * |h t| := by ring
      dsimp [F1, b1]
      exact hmul_abs
    have hF1_lim : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
        Tendsto (fun ε => F1 ε t) l (nhds (h t * deriv φ t)) := by
      refine Filter.Eventually.of_forall fun t => ?_
      have hder : HasDerivAt φ (deriv φ t) t :=
        (hasDerivAt_deriv_iff).mpr (hφ_diff t)
      have hlim : Tendsto (fun ε : ℝ => (φ (t + ε) - φ t) / ε) l
          (nhds (deriv φ t)) := by
        simpa [l, div_eq_inv_mul] using hder.tendsto_slope_zero_right
      have hlim' : Tendsto (fun ε : ℝ => h t * ((φ (t + ε) - φ t) / ε)) l
          (nhds (h t * deriv φ t)) :=
        hlim.const_mul (h t)
      simpa [F1] using hlim'
    have hT1 : Tendsto (fun ε : ℝ => ∫ t : ℝ, F1 ε t ∂(volume : Measure ℝ)) l
        (nhds (∫ t : ℝ, h t * deriv φ t ∂(volume : Measure ℝ))) :=
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (μ := (volume : Measure ℝ)) (l := l) (F := F1)
        (f := fun t : ℝ => h t * deriv φ t) (bound := b1)
        hF1_meas hF1_bound hb1_integrable hF1_lim
    let F2 : ℝ → ℝ → ℝ := fun ε t => ((h t - h (t - ε)) / ε) * φ t
    let b2 : ℝ → ℝ := fun t => (K : ℝ) * |φ t|
    have hb2_integrable : Integrable b2 (volume : Measure ℝ) := by
      dsimp [b2]
      exact hφ_abs_integrable.const_mul (K : ℝ)
    have hF2_meas : ∀ᶠ ε in l, AEStronglyMeasurable (F2 ε) (volume : Measure ℝ) := by
      exact Filter.Eventually.of_forall fun ε =>
        (show Continuous (fun t : ℝ => ((h t - h (t - ε)) / ε) * φ t) from by
          continuity).aestronglyMeasurable
    have hF2_bound : ∀ᶠ ε in l,
        ∀ᵐ t : ℝ ∂(volume : Measure ℝ), ‖F2 ε t‖ ≤ b2 t := by
      have hε_lt1 : ∀ᶠ ε in l, ε < 1 := by
        exact nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
      filter_upwards [self_mem_nhdsWithin, hε_lt1] with ε hε hε1
      have hεpos : 0 < ε := hε
      have hεlt : ε < 1 := hε1
      refine Filter.Eventually.of_forall fun t => ?_
      by_cases hzero : φ t = 0
      · simp [F2, b2, hzero]
      · have htIcc : t ∈ Set.Icc (-R) R := hsupp_φ hzero
        have htS0 : t ∈ S0 := by
          dsimp [S0]
          exact ⟨by linarith [htIcc.1], by linarith [htIcc.2]⟩
        have htεS0 : t - ε ∈ S0 := by
          dsimp [S0]
          exact ⟨by linarith [htIcc.1], by linarith [htIcc.2]⟩
        have hbase : |h t - h (t - ε)| ≤ (K : ℝ) * |t - (t - ε)| := by
          simpa [Real.dist_eq] using hK.dist_le_mul t htS0 (t - ε) htεS0
        have htdiff : |t - (t - ε)| = ε := by
          rw [show t - (t - ε) = ε by ring, abs_of_pos hεpos]
        have hsub_abs : |h t - h (t - ε)| ≤ (K : ℝ) * ε := by
          simpa [htdiff, abs_of_pos hεpos] using hbase
        have hq_abs : |(h t - h (t - ε)) / ε| ≤ (K : ℝ) := by
          rw [abs_div, abs_of_pos hεpos, div_le_iff₀ hεpos]
          exact hsub_abs
        have hmul_abs : |((h t - h (t - ε)) / ε) * φ t| ≤ (K : ℝ) * |φ t| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hq_abs (abs_nonneg _)
        dsimp [F2, b2]
        exact hmul_abs
    have hF2_lim : ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
        Tendsto (fun ε => F2 ε t) l (nhds (dK t * φ t)) := by
      refine hderiv.mono fun t ht => ?_
      have hlin : HasDerivAt (fun ε : ℝ => t - ε) (-1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) t).sub (hasDerivAt_id (0 : ℝ))
      have ht' : HasDerivAt h (dK t) ((fun ε : ℝ => t - ε) 0) := by
        simpa using ht
      have hcomp : HasDerivAt (fun ε : ℝ => h (t - ε)) (-(dK t)) 0 := by
        simpa [Function.comp_def] using ht'.comp (0 : ℝ) hlin
      have hquot : Tendsto (fun ε : ℝ => (h t - h (t - ε)) / ε) l
          (nhds (dK t)) := by
        have hlim0 := hcomp.tendsto_slope_zero_right.neg
        simp only [zero_add, sub_zero, smul_eq_mul, neg_neg] at hlim0
        have hfun : (fun x : ℝ => -(x⁻¹ * (h (t - x) - h t))) =
            (fun ε : ℝ => (h t - h (t - ε)) / ε) := by
          funext ε
          rw [div_eq_mul_inv]
          ring
        rwa [hfun] at hlim0
      have hlim' := hquot.const_mul (φ t)
      simpa [F2, mul_comm] using hlim'
    have hT2 : Tendsto (fun ε : ℝ => ∫ t : ℝ, F2 ε t ∂(volume : Measure ℝ)) l
        (nhds (∫ t : ℝ, dK t * φ t ∂(volume : Measure ℝ))) :=
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (μ := (volume : Measure ℝ)) (l := l) (F := F2)
        (f := fun t : ℝ => dK t * φ t) (bound := b2)
        hF2_meas hF2_bound hb2_integrable hF2_lim
    have hEq : ∀ᶠ ε in l,
        (∫ t : ℝ, F2 ε t ∂(volume : Measure ℝ))
          = -(∫ t : ℝ, F1 ε t ∂(volume : Measure ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεne : ε ≠ 0 := ne_of_gt hε
      let g1 : ℝ → ℝ := fun t => h t * φ (t + ε)
      let g2 : ℝ → ℝ := fun t => h t * φ t
      let gs : ℝ → ℝ := fun t => h (t - ε) * φ t
      have hg1_cs : HasCompactSupport g1 := by
        have h := hh_cs.mul_left (f := fun t : ℝ => φ (t + ε))
        simpa [g1, mul_comm] using h
      have hg1_cont : Continuous g1 := by dsimp [g1]; continuity
      have hg1_int : Integrable g1 (volume : Measure ℝ) :=
        hg1_cont.integrable_of_hasCompactSupport hg1_cs
      have hg2_cs : HasCompactSupport g2 := by
        have h := hφ_cs.mul_left (f := h)
        simpa [g2] using h
      have hg2_cont : Continuous g2 := by dsimp [g2]; continuity
      have hg2_int : Integrable g2 (volume : Measure ℝ) :=
        hg2_cont.integrable_of_hasCompactSupport hg2_cs
      have hgs_cs : HasCompactSupport gs := by
        have h := hφ_cs.mul_left (f := fun t : ℝ => h (t - ε))
        simpa [gs] using h
      have hgs_cont : Continuous gs := by dsimp [gs]; continuity
      have hgs_int : Integrable gs (volume : Measure ℝ) :=
        hgs_cont.integrable_of_hasCompactSupport hgs_cs
      have htrans : (∫ t : ℝ, g1 t ∂(volume : Measure ℝ))
          = ∫ t : ℝ, gs t ∂(volume : Measure ℝ) := by
        have h := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
          (f := fun y : ℝ => h y * φ (y + ε)) (g := ε)
        simpa [g1, gs, sub_add_cancel] using h.symm
      have hF1_int_eq : (∫ t : ℝ, F1 ε t ∂(volume : Measure ℝ))
          = ((∫ t : ℝ, g1 t ∂(volume : Measure ℝ))
              - (∫ t : ℝ, g2 t ∂(volume : Measure ℝ))) / ε := by
        calc
          (∫ t : ℝ, F1 ε t ∂(volume : Measure ℝ))
              = ∫ t : ℝ, (g1 t - g2 t) * ε⁻¹ ∂(volume : Measure ℝ) := by
                apply MeasureTheory.integral_congr_ae
                refine Filter.Eventually.of_forall fun t => ?_
                dsimp [F1, g1, g2]
                rw [div_eq_mul_inv]
                ring
          _ = (∫ t : ℝ, (g1 t - g2 t) ∂(volume : Measure ℝ)) * ε⁻¹ := by
                rw [integral_mul_const]
          _ = ((∫ t : ℝ, g1 t ∂(volume : Measure ℝ))
                - (∫ t : ℝ, g2 t ∂(volume : Measure ℝ))) * ε⁻¹ := by
                rw [integral_sub hg1_int hg2_int]
          _ = ((∫ t : ℝ, g1 t ∂(volume : Measure ℝ))
                - (∫ t : ℝ, g2 t ∂(volume : Measure ℝ))) / ε := by
                rw [div_eq_mul_inv]
      have hF2_int_eq : (∫ t : ℝ, F2 ε t ∂(volume : Measure ℝ))
          = ((∫ t : ℝ, g2 t ∂(volume : Measure ℝ))
              - (∫ t : ℝ, gs t ∂(volume : Measure ℝ))) / ε := by
        calc
          (∫ t : ℝ, F2 ε t ∂(volume : Measure ℝ))
              = ∫ t : ℝ, (g2 t - gs t) * ε⁻¹ ∂(volume : Measure ℝ) := by
                apply MeasureTheory.integral_congr_ae
                refine Filter.Eventually.of_forall fun t => ?_
                dsimp [F2, g2, gs]
                rw [div_eq_mul_inv]
                ring
          _ = (∫ t : ℝ, (g2 t - gs t) ∂(volume : Measure ℝ)) * ε⁻¹ := by
                rw [integral_mul_const]
          _ = ((∫ t : ℝ, g2 t ∂(volume : Measure ℝ))
                - (∫ t : ℝ, gs t ∂(volume : Measure ℝ))) * ε⁻¹ := by
                rw [integral_sub hg2_int hgs_int]
          _ = ((∫ t : ℝ, g2 t ∂(volume : Measure ℝ))
                - (∫ t : ℝ, gs t ∂(volume : Measure ℝ))) / ε := by
                rw [div_eq_mul_inv]
      rw [hF2_int_eq, hF1_int_eq, ← htrans, div_eq_mul_inv, div_eq_mul_inv]
      ring
    have hT1neg : Tendsto (fun ε : ℝ => -(∫ t : ℝ, F1 ε t ∂(volume : Measure ℝ))) l
        (nhds (-(∫ t : ℝ, h t * deriv φ t ∂(volume : Measure ℝ)))) := hT1.neg
    have hT2eq : Tendsto (fun ε : ℝ => -(∫ t : ℝ, F1 ε t ∂(volume : Measure ℝ))) l
        (nhds (∫ t : ℝ, dK t * φ t ∂(volume : Measure ℝ))) :=
      hT2.congr' hEq
    have huniq : (∫ t : ℝ, dK t * φ t ∂(volume : Measure ℝ))
        = -(∫ t : ℝ, h t * deriv φ t ∂(volume : Measure ℝ)) :=
      tendsto_nhds_unique hT2eq hT1neg
    linarith
  /- @proof-region region.target-node.session.c9a34106eaae35f3 end -/

end Statlib.Imported

