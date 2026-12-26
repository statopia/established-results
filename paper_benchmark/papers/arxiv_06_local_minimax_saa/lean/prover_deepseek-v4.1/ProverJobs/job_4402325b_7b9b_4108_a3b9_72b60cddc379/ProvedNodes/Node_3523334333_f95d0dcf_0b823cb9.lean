import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem support_hessian_regularity_f95d0dcf : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (wstar : Vec d → Vec d)
    (hwstar_argmax : ∀ z : Vec d, wstar z ∈ Omega ∧
      ∀ w ∈ Omega, eucDot w z ≤ eucDot (wstar z) z),
    (∀ z0 : Vec d, DifferentiableAt ℝ (supportFunction Omega) z0 →
      ∀ h : Vec d,
        eucDot (wstar z0) h = (fderiv ℝ (supportFunction Omega) z0) h) ∧
    (∀ z0 : Vec d, ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) z0 →
      (hessian Omega z0).transpose = hessian Omega z0 ∧
        (hessian Omega z0).PosSemidef) ∧
    (∀ μ : Vec d, ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) μ →
      ∃ r : ℝ, 0 < r ∧ ∃ C_r : ℝ, 0 ≤ C_r ∧
        ∃ U : Set (Vec d), IsOpen U ∧
          (∀ z : Vec d, eucNorm (z - μ) ≤ r → z ∈ U) ∧
          (∀ z ∈ U, ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) z) ∧
          (∀ z : Vec d, eucNorm (z - μ) ≤ r →
            ∀ v : Vec d,
              eucNorm ((hessian Omega z).mulVec v) ≤ C_r * eucNorm v)) := by
  /- @proof-region region.target-node.session.a7f23941b7e304fd begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero wstar hwstar_argmax
  haveI : Nonempty Omega := ⟨⟨0, hOmega_zero⟩⟩
  have hbdd : ∀ z : Vec d,
      BddAbove (Set.range (fun w : Omega => eucDot (w : Vec d) z)) := by
    intro z
    refine ⟨eucDot (wstar z) z, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (hwstar_argmax z).2 (w : Vec d) w.2
  refine ⟨?_, ?_, ?_⟩
  · intro z0 hdiff h
    have hz0 : supportFunction Omega z0 = eucDot (wstar z0) z0 := by
      unfold supportFunction
      apply le_antisymm
      · exact ciSup_le (fun w : Omega =>
          (hwstar_argmax z0).2 (w : Vec d) w.2)
      · exact le_ciSup (hbdd z0) ⟨wstar z0, (hwstar_argmax z0).1⟩
    have hsupport_ge : ∀ t : ℝ,
        supportFunction Omega (z0 + t • h) ≥
          supportFunction Omega z0 + t * eucDot (wstar z0) h := by
      intro t
      have hle : eucDot (wstar z0) (z0 + t • h) ≤
          supportFunction Omega (z0 + t • h) := by
        unfold supportFunction
        exact le_ciSup (hbdd (z0 + t • h))
          ⟨wstar z0, (hwstar_argmax z0).1⟩
      have hlin : eucDot (wstar z0) (z0 + t • h) =
          eucDot (wstar z0) z0 + t * eucDot (wstar z0) h := by
        simp [eucDot, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [hz0, ← hlin]
      exact hle
    let c : ℝ := eucDot (wstar z0) h
    let Lh : ℝ := (fderiv ℝ (supportFunction Omega) z0) h
    let g : ℝ → ℝ := fun t => supportFunction Omega (z0 + t • h)
    have hcurve : HasDerivAt (fun t : ℝ => z0 + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z0
    have hgderiv : HasDerivAt g Lh 0 := by
      have hout : HasFDerivAt (supportFunction Omega)
          (fderiv ℝ (supportFunction Omega) z0) z0 := hdiff.hasFDerivAt
      have hout' : HasFDerivAt (supportFunction Omega)
          (fderiv ℝ (supportFunction Omega) z0) (z0 + (0 : ℝ) • h) := by
        simpa using hout
      have hcomp := HasFDerivAt.comp_hasDerivAt
        (f := fun t : ℝ => z0 + t • h) (f' := h) (0 : ℝ) hout' hcurve
      simpa [g, Lh, Function.comp_def] using hcomp
    have hev_right : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        c ≤ t⁻¹ • (g (0 + t) - g 0) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : 0 < t := ht
      have hsub : t * c ≤ g t - g 0 := by
        have hg0 : g 0 = supportFunction Omega z0 := by simp [g]
        have hge := hsupport_ge t
        dsimp [g, c] at hge ⊢
        linarith
      calc
        c = t⁻¹ * (t * c) := by field_simp [ne_of_gt htpos]
        _ ≤ t⁻¹ * (g t - g 0) := by gcongr
        _ = t⁻¹ • (g (0 + t) - g 0) := by simp [smul_eq_mul]
    have hc_le : c ≤ Lh :=
      ge_of_tendsto hgderiv.tendsto_slope_zero_right hev_right
    have hev_left : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
        t⁻¹ • (g (0 + t) - g 0) ≤ c := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htneg : t < 0 := ht
      have hsub : t * c ≤ g t - g 0 := by
        have hg0 : g 0 = supportFunction Omega z0 := by simp [g]
        have hge := hsupport_ge t
        dsimp [g, c] at hge ⊢
        linarith
      have hmul : t⁻¹ * (g t - g 0) ≤ t⁻¹ * (t * c) :=
        mul_le_mul_of_nonpos_left hsub (le_of_lt (inv_lt_zero.mpr htneg))
      calc
        t⁻¹ • (g (0 + t) - g 0) = t⁻¹ * (g t - g 0) := by simp [smul_eq_mul]
        _ ≤ t⁻¹ * (t * c) := hmul
        _ = c := by field_simp [ne_of_lt htneg]
    have hLh_le : Lh ≤ c :=
      le_of_tendsto hgderiv.tendsto_slope_zero_left hev_left
    exact le_antisymm hc_le hLh_le
  · intro z0 hsecond
    have hsymm : IsSymmSndFDerivAt ℝ (supportFunction Omega) z0 :=
      ContDiffAt.isSymmSndFDerivAt hsecond (by simp [minSmoothness])
    have htranspose : (hessian Omega z0).transpose = hessian Omega z0 := by
      ext i j
      simp only [Matrix.transpose_apply, hessian]
      exact (hsymm (standardBasis i) (standardBasis j)).symm
    have hdot_lin : ∀ (w x y : Vec d) (a b : ℝ),
        eucDot w (a • x + b • y) =
          a * eucDot w x + b * eucDot w y := by
      intro w x y a b
      unfold eucDot
      calc
        ∑ i, w i * (a * x i + b * y i) =
            ∑ i, (a * (w i * x i) + b * (w i * y i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = (∑ i, a * (w i * x i)) + (∑ i, b * (w i * y i)) := by
              rw [Finset.sum_add_distrib]
        _ = a * (∑ i, w i * x i) + b * (∑ i, w i * y i) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hconv : ConvexOn ℝ (Set.univ : Set (Vec d)) (supportFunction Omega) := by
      refine ⟨convex_univ, ?_⟩
      intro x hx y hy a b ha hb hab
      unfold supportFunction
      exact ciSup_le (fun w : Omega => by
        have hwx : eucDot (w : Vec d) x ≤
            ⨆ w : Omega, eucDot (w : Vec d) x := le_ciSup (hbdd x) w
        have hwy : eucDot (w : Vec d) y ≤
            ⨆ w : Omega, eucDot (w : Vec d) y := le_ciSup (hbdd y) w
        rw [hdot_lin (w : Vec d) x y a b]
        exact add_le_add (mul_le_mul_of_nonneg_left hwx ha)
          (mul_le_mul_of_nonneg_left hwy hb))
    have hherm : (hessian Omega z0).IsHermitian := by
      rw [Matrix.IsHermitian]
      simpa using htranspose
    refine ⟨htranspose, ?_⟩
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm
    intro x
    let v : Vec d := x
    let g : ℝ → ℝ := fun t => supportFunction Omega (z0 + t • v)
    have hgconv : ConvexOn ℝ (Set.univ : Set ℝ) g := by
      refine ⟨convex_univ, ?_⟩
      intro s hs t ht a b ha hb hab
      have hc : supportFunction Omega (a • (z0 + s • v) + b • (z0 + t • v)) ≤
          a * supportFunction Omega (z0 + s • v) +
            b * supportFunction Omega (z0 + t • v) :=
        hconv.2 (Set.mem_univ (z0 + s • v)) (Set.mem_univ (z0 + t • v))
          ha hb hab
      have haff : a • (z0 + s • v) + b • (z0 + t • v) =
          z0 + (a * s + b * t) • v := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (z0 i) * hab
      rw [haff] at hc
      simpa [g] using hc
    have hsecond' : ContDiffAt ℝ ((1 : ℕ) + 1 : WithTop ℕ∞)
        (supportFunction Omega) z0 := by simpa using hsecond
    obtain ⟨f', ⟨u, hu, hderiv_f⟩, hf'cont⟩ :=
      (contDiffAt_succ_iff_hasFDerivAt (n := 1)
        (f := supportFunction Omega) (x := z0)).mp hsecond'
    have hevent : fderiv ℝ (supportFunction Omega) =ᶠ[nhds z0] f' := by
      filter_upwards [hu] with y hy
      exact (hderiv_f y hy).fderiv
    have hf'diff : DifferentiableAt ℝ f' z0 :=
      hf'cont.differentiableAt (by norm_num)
    have hd2 : HasFDerivAt (fderiv ℝ (supportFunction Omega))
        (fderiv ℝ (fderiv ℝ (supportFunction Omega)) z0) z0 := by
      have hbase : HasFDerivAt f' (fderiv ℝ f' z0) z0 := hf'diff.hasFDerivAt
      have hcongr : HasFDerivAt (fderiv ℝ (supportFunction Omega))
          (fderiv ℝ f' z0) z0 :=
        HasFDerivAt.congr_of_eventuallyEq hbase hevent
      have hval : fderiv ℝ (fderiv ℝ (supportFunction Omega)) z0 =
          fderiv ℝ f' z0 := hevent.fderiv_eq
      rw [hval]
      exact hcongr
    let φ : ℝ → Vec d := fun t => z0 + t • v
    have hφ_deriv0 : HasDerivAt φ v 0 := by
      simpa [φ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z0
    have hu' : u ∈ nhds (φ 0) := by simpa [φ] using hu
    have hpre : φ ⁻¹' u ∈ nhds (0 : ℝ) :=
      hφ_deriv0.continuousAt.preimage_mem_nhds hu'
    rw [Metric.mem_nhds_iff] at hpre
    obtain ⟨ε, hε, hball⟩ := hpre
    let S : Set ℝ := Set.Ioo (-ε) ε
    have hS_nhds : S ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by linarith) hε
    have hmemu : ∀ t ∈ S, φ t ∈ u := by
      intro t ht
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      simpa using abs_lt.mpr ht
    have hderiv_g_t : ∀ t ∈ S, HasDerivAt g ((f' (φ t)) v) t := by
      intro t ht
      have hcur_t : HasDerivAt φ v t := by
        simpa [φ] using ((hasDerivAt_id t).smul_const v).const_add z0
      have hf_t : HasFDerivAt (supportFunction Omega) (f' (φ t)) (φ t) :=
        hderiv_f (φ t) (hmemu t ht)
      have hcomp_t := HasFDerivAt.comp_hasDerivAt
        (f := φ) (f' := v) t hf_t hcur_t
      simpa [g, φ, Function.comp_def] using hcomp_t
    have hSdiff : ∀ t ∈ S, DifferentiableAt ℝ g t := fun t ht =>
      (hderiv_g_t t ht).differentiableAt
    have hgconvS : ConvexOn ℝ S g := by
      refine ⟨convex_Ioo _ _, ?_⟩
      intro s hs t ht a b ha hb hab
      exact hgconv.2 (Set.mem_univ s) (Set.mem_univ t) ha hb hab
    have hmono : MonotoneOn (deriv g) S :=
      hgconvS.monotoneOn_deriv hSdiff
    let h : ℝ → ℝ := fun t => (f' (φ t)) v
    let F2 : Vec d →L[ℝ] (Vec d →L[ℝ] ℝ) :=
      fderiv ℝ (fderiv ℝ (supportFunction Omega)) z0
    have hd2' : HasFDerivAt (fderiv ℝ (supportFunction Omega)) F2 (φ 0) := by
      simpa [φ, F2] using hd2
    have hevent_phi : (fun t : ℝ => f' (φ t)) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => fderiv ℝ (supportFunction Omega) (φ t)) := by
      filter_upwards [hS_nhds] with t ht
      exact (hderiv_f (φ t) (hmemu t ht)).fderiv.symm
    have hA : HasDerivAt (fun t : ℝ => f' (φ t)) (F2 v) 0 := by
      have hcomp := HasFDerivAt.comp_hasDerivAt
        (f := φ) (f' := v) (0 : ℝ) hd2' hφ_deriv0
      have hA0 : HasDerivAt
          (fun t : ℝ => fderiv ℝ (supportFunction Omega) (φ t)) (F2 v) 0 := by
        simpa [φ, Function.comp_def] using hcomp
      exact HasDerivAt.congr_of_eventuallyEq hA0 hevent_phi
    have hconstv : HasDerivAt (fun _ : ℝ => v) (0 : Vec d) 0 :=
      hasDerivAt_const 0 v
    have hclm := HasDerivAt.clm_apply hA hconstv
    have hderiv_h : HasDerivAt h ((F2 v) v) 0 := by
      simpa [h, φ] using hclm
    have hevent_deriv : deriv g =ᶠ[nhds (0 : ℝ)] h := by
      filter_upwards [hS_nhds] with t ht
      exact (hderiv_g_t t ht).deriv
    have hderiv_derivg : HasDerivAt (deriv g) ((F2 v) v) 0 :=
      HasDerivAt.congr_of_eventuallyEq hderiv_h hevent_deriv
    have h0S : (0 : ℝ) ∈ S := ⟨by linarith, hε⟩
    have hdw : derivWithin (deriv g) S 0 = (F2 v) v :=
      (hderiv_derivg.hasDerivWithinAt).derivWithin
        (isOpen_Ioo.uniqueDiffWithinAt h0S)
    have hnonnegF2 : 0 ≤ (F2 v) v := by
      have hnd := hmono.derivWithin_nonneg (x := (0 : ℝ))
      rwa [hdw] at hnd
    have h_expand : ∀ y : Vec d,
        (∑ i : Fin d, y i • standardBasis i) = y := by
      intro y
      ext j
      simp [standardBasis]
    have hvsum : v = ∑ i : Fin d, v i • standardBasis i :=
      (h_expand v).symm
    have hF2_sum : (F2 v) v =
        ∑ i : Fin d, ∑ j : Fin d,
          v i * (v j * F2 (standardBasis i) (standardBasis j)) := by
      have hlin1 : F2 (∑ i : Fin d, v i • standardBasis i) =
          ∑ i : Fin d, v i • F2 (standardBasis i) := by
        simp [map_sum, map_smul]
      have hlin2 : ∀ i : Fin d,
          (F2 (standardBasis i)) (∑ j : Fin d, v j • standardBasis j) =
            ∑ j : Fin d, v j * F2 (standardBasis i) (standardBasis j) := by
        intro i
        simp [map_sum, map_smul]
      have hrev :
          (∑ i : Fin d, ∑ j : Fin d,
              v i * (v j * F2 (standardBasis i) (standardBasis j))) =
            (F2 v) v := by
        calc
          ∑ i : Fin d, ∑ j : Fin d,
                v i * (v j * F2 (standardBasis i) (standardBasis j))
              = ∑ i : Fin d, v i *
                  ((F2 (standardBasis i))
                    (∑ j : Fin d, v j • standardBasis j)) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [hlin2 i, Finset.mul_sum]
          _ = (∑ i : Fin d, v i • F2 (standardBasis i))
                (∑ j : Fin d, v j • standardBasis j) := by
                rw [ContinuousLinearMap.sum_apply]
                apply Finset.sum_congr rfl
                intro i hi
                rw [ContinuousLinearMap.smul_apply]
                simp [smul_eq_mul]
          _ = F2 (∑ i : Fin d, v i • standardBasis i)
                (∑ j : Fin d, v j • standardBasis j) := by
                rw [hlin1]
          _ = (F2 v) v := by
                rw [h_expand v]
      exact hrev.symm
    have hmat : star v ⬝ᵥ (hessian Omega z0).mulVec v = (F2 v) v := by
      rw [hF2_sum]
      simp only [dotProduct, Matrix.mulVec, hessian, F2, Pi.star_apply, star_trivial]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    change 0 ≤ star v ⬝ᵥ (hessian Omega z0).mulVec v
    rw [hmat]
    exact hnonnegF2
  · intro μ hμ
    have hev : ∀ᶠ z in nhds μ,
        ContDiffAt ℝ 2 (supportFunction Omega) z :=
      hμ.eventually (by norm_num)
    have hUmem : {z : Vec d | ContDiffAt ℝ 2 (supportFunction Omega) z} ∈
        nhds μ := hev
    rw [mem_nhds_iff] at hUmem
    obtain ⟨U, hUsub, hUopen, hμU⟩ := hUmem
    have hUnhds : U ∈ nhds μ := hUopen.mem_nhds hμU
    rw [Metric.mem_nhds_iff] at hUnhds
    obtain ⟨δ, hδ, hballU⟩ := hUnhds
    refine ⟨δ / 2, by linarith, ?_⟩
    have heuc_coord : ∀ (y : Vec d) (i : Fin d), |y i| ≤ eucNorm y := by
      intro y i
      have hsq : (y i) ^ 2 ≤ eucDot y y := by
        simpa [eucDot, sq] using
          (Finset.single_le_sum (fun j _ => sq_nonneg (y j))
            (Finset.mem_univ i))
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs] at hsqrt
      simpa [eucNorm] using hsqrt
    have hpi_le_euc : ∀ y : Vec d, ‖y‖ ≤ eucNorm y := by
      intro y
      rw [pi_norm_le_iff_of_nonneg (show 0 ≤ eucNorm y from Real.sqrt_nonneg _)]
      intro i
      simpa [Real.norm_eq_abs] using heuc_coord y i
    have hB_subset_U : ∀ z : Vec d,
        eucNorm (z - μ) ≤ δ / 2 → z ∈ U := by
      intro z hz
      apply hballU
      rw [Metric.mem_ball]
      calc
        dist z μ = ‖z - μ‖ := rfl
        _ ≤ eucNorm (z - μ) := hpi_le_euc (z - μ)
        _ ≤ δ / 2 := hz
        _ < δ := by linarith
    have heuc_cont : Continuous (fun y : Vec d => eucNorm y) := by
      unfold eucNorm eucDot
      continuity
    let B : Set (Vec d) := {z : Vec d | eucNorm (z - μ) ≤ δ / 2}
    have hBcont : Continuous (fun z : Vec d => eucNorm (z - μ)) :=
      heuc_cont.comp (continuous_id.sub continuous_const)
    have hB_closed : IsClosed B := isClosed_le hBcont continuous_const
    have hB_subset_closed : B ⊆ Metric.closedBall μ (δ / 2) := by
      intro z hz
      rw [Metric.mem_closedBall]
      calc
        dist z μ = ‖z - μ‖ := rfl
        _ ≤ eucNorm (z - μ) := hpi_le_euc (z - μ)
        _ ≤ δ / 2 := hz
    have hB_compact : IsCompact B :=
      IsCompact.of_isClosed_subset
        (ProperSpace.isCompact_closedBall μ (δ / 2)) hB_closed hB_subset_closed
    have hB_nonempty : B.Nonempty := by
      refine ⟨μ, ?_⟩
      simp [B, eucNorm, eucDot]
      linarith
    let Fnorm : Vec d → ℝ := fun z =>
      ‖iteratedFDeriv ℝ 2 (supportFunction Omega) z‖
    have hF_cont : ContinuousOn Fnorm B := by
      intro z hzB
      have hzU : z ∈ U := hB_subset_U z hzB
      have hzC2 : ContDiffAt ℝ 2 (supportFunction Omega) z := hUsub hzU
      exact ((hzC2.continuousAt_iteratedFDeriv (k := 2) (by simp)).norm).continuousWithinAt
    obtain ⟨zmax, hzmaxB, hmax⟩ :=
      hB_compact.exists_isMaxOn hB_nonempty hF_cont
    let M : ℝ := Fnorm zmax
    have hM_nonneg : 0 ≤ M := norm_nonneg _
    have hbound_norm : ∀ z ∈ B,
        ‖iteratedFDeriv ℝ 2 (supportFunction Omega) z‖ ≤ M := by
      intro z hz
      exact hmax hz
    have hstandard_norm : ∀ i : Fin d, ‖standardBasis i‖ ≤ 1 := by
      intro i
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      simp only [standardBasis]
      split_ifs <;> norm_num
    have hentry_bound : ∀ z ∈ B, ∀ i j : Fin d,
        |(hessian Omega z) i j| ≤ M := by
      intro z hzB i j
      let m : Fin 2 → Vec d := ![standardBasis i, standardBasis j]
      have hm0 : ‖m 0‖ ≤ 1 := by simpa [m] using hstandard_norm i
      have hm1 : ‖m 1‖ ≤ 1 := by simpa [m] using hstandard_norm j
      have hprod : (∏ k : Fin 2, ‖m k‖) ≤ 1 := by
        rw [Fin.prod_univ_two]
        calc
          ‖m 0‖ * ‖m 1‖ ≤ 1 * ‖m 1‖ :=
            mul_le_mul_of_nonneg_right hm0 (norm_nonneg _)
          _ = ‖m 1‖ := one_mul _
          _ ≤ 1 := hm1
      have hleop := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 2 (supportFunction Omega) z) m
      have hleM : ‖(iteratedFDeriv ℝ 2 (supportFunction Omega) z) m‖ ≤ M := by
        calc
          ‖(iteratedFDeriv ℝ 2 (supportFunction Omega) z) m‖
              ≤ ‖iteratedFDeriv ℝ 2 (supportFunction Omega) z‖ *
                  ∏ k : Fin 2, ‖m k‖ := hleop
          _ ≤ ‖iteratedFDeriv ℝ 2 (supportFunction Omega) z‖ * 1 :=
              mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ 2 (supportFunction Omega) z‖ := mul_one _
          _ ≤ M := hbound_norm z hzB
      have heq : (iteratedFDeriv ℝ 2 (supportFunction Omega) z) m =
          (hessian Omega z) i j := by
        rw [iteratedFDeriv_two_apply]
        simp [m, hessian]
      simpa [heq, Real.norm_eq_abs] using hleM
    let K : ℝ := (d : ℝ) * ((d : ℝ) * M) ^ 2
    let C_r : ℝ := Real.sqrt K
    have hK_nonneg : 0 ≤ K := by
      simp only [K]
      positivity
    have hC_nonneg : 0 ≤ C_r := Real.sqrt_nonneg _
    refine ⟨C_r, hC_nonneg, U, hUopen, hB_subset_U,
      (fun z hz => hUsub hz), ?_⟩
    intro z hzB v
    let t : ℝ := eucNorm v
    have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
    let y : Vec d := (hessian Omega z).mulVec v
    have hy_coord : ∀ i : Fin d, |y i| ≤ (d : ℝ) * (M * t) := by
      intro i
      have h1 : |y i| = |∑ j : Fin d, (hessian Omega z) i j * v j| := by
        simp [y, Matrix.mulVec, dotProduct]
      calc
        |y i| = |∑ j : Fin d, (hessian Omega z) i j * v j| := h1
        _ ≤ ∑ j : Fin d, |(hessian Omega z) i j * v j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |(hessian Omega z) i j| * |v j| := by
            simp [abs_mul]
        _ ≤ ∑ j : Fin d, M * |v j| := by
            apply Finset.sum_le_sum
            intro j hj
            exact mul_le_mul_of_nonneg_right (hentry_bound z hzB i j) (abs_nonneg _)
        _ ≤ ∑ _j : Fin d, M * t := by
            apply Finset.sum_le_sum
            intro j hj
            exact mul_le_mul_of_nonneg_left (heuc_coord v j) hM_nonneg
        _ = (d : ℝ) * (M * t) := by simp
    have hdot_y : eucDot y y ≤ K * t ^ 2 := by
      have hA_nonneg : 0 ≤ (d : ℝ) * (M * t) := by positivity
      calc
        eucDot y y = ∑ i : Fin d, (y i) ^ 2 := by
            simp [eucDot, sq]
        _ ≤ ∑ _i : Fin d, ((d : ℝ) * (M * t)) ^ 2 := by
            apply Finset.sum_le_sum
            intro i hi
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hy_coord i) 2
        _ = (d : ℝ) * ((d : ℝ) * (M * t)) ^ 2 := by simp
        _ = K * t ^ 2 := by
            simp only [K]
            ring
    have hsqrt_le := Real.sqrt_le_sqrt hdot_y
    calc
      eucNorm ((hessian Omega z).mulVec v) = Real.sqrt (eucDot y y) := by rfl
      _ ≤ Real.sqrt (K * t ^ 2) := hsqrt_le
      _ = Real.sqrt K * Real.sqrt (t ^ 2) := by
          rw [Real.sqrt_mul hK_nonneg]
      _ = C_r * eucNorm v := by
          simp [C_r, t, Real.sqrt_sq ht_nonneg]
  /- @proof-region region.target-node.session.a7f23941b7e304fd end -/

end Statlib.Imported

