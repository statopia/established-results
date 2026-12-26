import Lean
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Vocabulary
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Base
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.ProvedNodes.Node_3577935253_6de0e841_aa50de22

namespace PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9

open MeasureTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported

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
theorem radial_cutoff_in_spatial_l2_8d896a12 : ∀ {m : ℕ}
    (nu : Measure (HKSpace m)) (hnu_finite : IsFiniteMeasure nu)
    (hnu_ac : nu.AbsolutelyContinuous volume)
    (f : HKSpace m → ℝ) (hf : LocallyLipschitz f)
    (hf_sq : (∫⁻ x, ENNReal.ofReal (|f x| ^ (2 : ℕ)) ∂nu) < ∞)
    (hgrad_sq : (∫⁻ x, ENNReal.ofReal (‖hkGradient f x‖ ^ (2 : ℕ)) ∂nu) < ∞),
    
    let fn : ℕ → HKSpace m → ℝ := fun n x =>
      f x * min (1 : ℝ) (max 0 (2 - ‖x‖ / ((n : ℝ) + 1)))
    (∀ n : ℕ, (∃ C : NNReal, LipschitzWith C (fn n)) ∧ HasCompactSupport (fn n) ∧
      MemLp (fn n) 2 nu ∧ MemLp (hkGradient (fn n)) 2 nu) ∧
    (MemLp f 2 nu ∧
      Filter.Tendsto (fun n : ℕ => eLpNorm (fun x => fn n x - f x) 2 nu)
        Filter.atTop (nhds (0 : ℝ≥0∞))) ∧
    (MemLp (hkGradient f) 2 nu ∧
      Filter.Tendsto (fun n : ℕ =>
        eLpNorm (fun x => hkGradient (fn n) x - hkGradient f x) 2 nu)
        Filter.atTop (nhds (0 : ℝ≥0∞))) := by
  /- @proof-region region.target-node.session.74b6b482d256cae6 begin -/
  intro m nu hnu_finite hnu_ac f hf hf_sq hgrad_sq
  letI : IsFiniteMeasure nu := hnu_finite
  let R (n : ℕ) : ℝ := (n : ℝ) + 1
  let c (n : ℕ) (x : HKSpace m) : ℝ := min 1 (max 0 (2 - ‖x‖ / R n))
  let g (n : ℕ) (x : HKSpace m) : ℝ := f x * c n x
  change (∀ n, (∃ C : NNReal, LipschitzWith C (g n)) ∧ HasCompactSupport (g n) ∧
      MemLp (g n) 2 nu ∧ MemLp (hkGradient (g n)) 2 nu) ∧
    (MemLp f 2 nu ∧ Filter.Tendsto (fun n => eLpNorm (fun x => g n x - f x) 2 nu)
      Filter.atTop (nhds 0)) ∧
    (MemLp (hkGradient f) 2 nu ∧ Filter.Tendsto
      (fun n => eLpNorm (fun x => hkGradient (g n) x - hkGradient f x) 2 nu)
      Filter.atTop (nhds 0))
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hc0 (n : ℕ) (x : HKSpace m) : 0 ≤ c n x := le_min (by norm_num) (le_max_left ..)
  have hc1 (n : ℕ) (x : HKSpace m) : c n x ≤ 1 := min_le_left ..
  have hc_eq (n : ℕ) (x : HKSpace m) (hx : ‖x‖ ≤ R n) : c n x = 1 := by
    have h : ‖x‖ / R n ≤ 1 := (div_le_iff₀ (hR n)).2 (by simpa using hx)
    exact min_eq_left (le_trans (by linarith) (le_max_right ..))
  have hc_zero (n : ℕ) (x : HKSpace m) (hx : 2 * R n ≤ ‖x‖) : c n x = 0 := by
    have h : 2 ≤ ‖x‖ / R n := (le_div_iff₀ (hR n)).2 hx
    dsimp [c]
    rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
  let K (n : ℕ) : NNReal := ⟨(R n)⁻¹, inv_nonneg.mpr (hR n).le⟩
  have hc_lip (n : ℕ) : LipschitzWith (K n) (c n) := by
    have h : LipschitzWith (K n) (fun x : HKSpace m => 2 - ‖x‖ / R n) := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      rw [Real.dist_eq, show 2 - ‖x‖ / R n - (2 - ‖y‖ / R n) =
          (‖y‖ - ‖x‖) * (R n)⁻¹ by ring]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (hR n).le)]
      change |‖y‖ - ‖x‖| * (R n)⁻¹ ≤ (R n)⁻¹ * dist x y
      rw [mul_comm |‖y‖ - ‖x‖|, ← dist_comm y x]
      exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using abs_norm_sub_norm_le y x)
        (inv_nonneg.mpr (hR n).le)
    exact (h.const_max 0).const_min 1
  have hg_props (n : ℕ) : (∃ C : NNReal, LipschitzWith C (g n)) ∧ HasCompactSupport (g n) := by
    let s := Metric.closedBall (0 : HKSpace m) (2 * R n)
    have hs : IsCompact s := ProperSpace.isCompact_closedBall _ _
    have hz (x : HKSpace m) (hx : x ∉ s) : c n x = 0 := by
      apply hc_zero
      have hn : ¬ ‖x‖ ≤ 2 * R n := by
        simpa [s, Metric.mem_closedBall, dist_zero_right] using hx
      exact (lt_of_not_ge hn).le
    obtain ⟨C, hC⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
    obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hf.continuous.continuousOn
    let A : NNReal := ⟨max B 0, le_max_right ..⟩
    have hA (x : HKSpace m) (hx : x ∈ s) : |f x| ≤ (A : ℝ) :=
      (hB x hx).trans (le_max_left ..)
    refine ⟨⟨C + A * K n, lipschitzWith_iff_dist_le_mul.mpr ?_⟩, ?_⟩
    · have hcross (x y : HKSpace m) (hx : x ∈ s) (hy : y ∉ s) :
          dist (g n x) (g n y) ≤ ((C + A * K n : NNReal) : ℝ) * dist x y := by
        have hcy := hz y hy
        have hd := (hc_lip n).dist_le_mul x y
        rw [Real.dist_eq, hcy, sub_zero, abs_of_nonneg (hc0 n x)] at hd
        rw [Real.dist_eq]
        simp only [g, hcy, mul_zero, sub_zero, abs_mul, abs_of_nonneg (hc0 n x)]
        calc
          |f x| * c n x ≤ (A : ℝ) * ((K n : ℝ) * dist x y) :=
            mul_le_mul (hA x hx) hd (hc0 n x) A.property
          _ ≤ ((C + A * K n : NNReal) : ℝ) * dist x y := by
            push_cast
            have hp : 0 ≤ (C : ℝ) * dist x y := mul_nonneg C.property dist_nonneg
            linarith only [hp]
      intro x y
      by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
      · have hd := hC.dist_le_mul x hx y hy
        have hc := (hc_lip n).dist_le_mul x y
        rw [Real.dist_eq] at hd hc ⊢
        change |f x * c n x - f y * c n y| ≤ _
        rw [show f x * c n x - f y * c n y =
          (f x - f y) * c n y + f x * (c n x - c n y) by ring]
        calc
          _ ≤ |(f x - f y) * c n y| + |f x * (c n x - c n y)| := abs_add_le ..
          _ ≤ (C : ℝ) * dist x y * 1 + (A : ℝ) * ((K n : ℝ) * dist x y) := by
            simp only [abs_mul, abs_of_nonneg (hc0 n y)]
            exact add_le_add (mul_le_mul hd (hc1 n y) (hc0 n y) (by positivity))
              (mul_le_mul (hA x hx) hc (abs_nonneg _) A.property)
          _ = _ := by push_cast; ring
      · exact hcross x y hx hy
      · rw [dist_comm (g n x), dist_comm x y]
        exact hcross y x hy hx
      · simp only [g, hz x hx, hz y hy, mul_zero, dist_self]
        positivity
    · change IsCompact (closure (Function.support (g n)))
      apply hs.of_isClosed_subset isClosed_closure
      apply closure_minimal _ Metric.isClosed_closedBall
      intro x hx
      by_contra hxs
      exact hx (by simp [g, hz x hxs])
  have hrepr (u : HKSpace m → ℝ) (x : HKSpace m) :
      hkGradient u x = (InnerProductSpace.toDual ℝ (HKSpace m)).symm (fderiv ℝ u x) := by
    let e := InnerProductSpace.toDual ℝ (HKSpace m)
    let v := e.symm (fderiv ℝ u x)
    have hv : e v = fderiv ℝ u x := e.apply_symm_apply _
    apply (EuclideanSpace.equiv (Fin m) ℝ).injective
    rw [hkGradient, (EuclideanSpace.equiv (Fin m) ℝ).apply_symm_apply]
    funext i
    change fderiv ℝ u x (EuclideanSpace.single i 1) = v.ofLp i
    rw [← hv, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
    simp
  have hmeas (u : HKSpace m → ℝ) : Measurable (hkGradient u) := by
    rw [show hkGradient u = fun x =>
      (InnerProductSpace.toDual ℝ (HKSpace m)).symm (fderiv ℝ u x) from funext (hrepr u)]
    exact (InnerProductSpace.toDual ℝ (HKSpace m)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ u)
  have hnorm (u : HKSpace m → ℝ) (x : HKSpace m) :
      ‖hkGradient u x‖ = ‖fderiv ℝ u x‖ := by
    rw [hrepr, LinearIsometryEquiv.norm_map]
  have hbound {u : HKSpace m → ℝ} {C : NNReal} (hu : LipschitzWith C u) (x : HKSpace m) :
      ‖hkGradient u x‖ ≤ (C : ℝ) := by
    rw [hnorm]
    apply norm_fderiv_le_of_lip' ℝ C.property
    exact Filter.Eventually.of_forall fun y => by
      simpa only [dist_eq_norm] using hu.dist_le_mul y x
  have hlocal (n : ℕ) (x : HKSpace m) (hx : ‖x‖ < R n) : g n =ᶠ[nhds x] f := by
    have hb : x ∈ Metric.ball (0 : HKSpace m) (R n) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    filter_upwards [Metric.isOpen_ball.mem_nhds hb] with y hy
    have hy' : ‖y‖ < R n := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    simp [g, hc_eq n y hy'.le]
  have hevent (x : HKSpace m) : ∀ᶠ n in Filter.atTop, ‖x‖ < R n := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    apply Filter.eventually_atTop.mpr
    refine ⟨N, fun n hn => ?_⟩
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [R]
    linarith
  have hdif (u : HKSpace m → ℝ) (hu : ∃ C : NNReal, LipschitzWith C u) :
      ∀ᵐ x ∂nu, DifferentiableAt ℝ u x := by
    by_cases hm : 1 ≤ m
    · exact hnu_ac.ae_le (statopia_math_node_3577935253_6de0e841 m hm u hu)
    · have hm0 : m = 0 := by omega
      subst m
      apply Filter.Eventually.of_forall
      intro x
      apply (differentiableAt_const (𝕜 := ℝ) (x := x) (u x)).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun y => congrArg u (Subsingleton.elim y x)
  have hdf : ∀ᵐ x ∂nu, DifferentiableAt ℝ f x := by
    have ha : ∀ᵐ x ∂nu, ∀ n, DifferentiableAt ℝ (g n) x :=
      ae_all_iff.mpr fun n => hdif _ (hg_props n).1
    filter_upwards [ha] with x hx
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hevent x)
    exact (hx N).congr_of_eventuallyEq (hlocal N x (hN N le_rfl)).symm
  have hK1 (n : ℕ) : (K n : ℝ) ≤ 1 := by
    change (R n)⁻¹ ≤ 1
    rw [← one_div, div_le_iff₀ (hR n), one_mul]
    dsimp [R]
    linarith [show 0 ≤ (n : ℝ) by positivity]
  have hdiff_bound (n : ℕ) : ∀ᵐ x ∂nu,
      ‖hkGradient (g n) x - hkGradient f x‖ ≤ ‖hkGradient f x‖ + ‖f x‖ := by
    filter_upwards [hdf, hdif (c n) ⟨K n, hc_lip n⟩] with x hfx hcx
    have hprod : fderiv ℝ (g n) x = f x • fderiv ℝ (c n) x + c n x • fderiv ℝ f x :=
      fderiv_mul hfx hcx
    simp only [hrepr, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [hprod, show f x • fderiv ℝ (c n) x + c n x • fderiv ℝ f x - fderiv ℝ f x =
      f x • fderiv ℝ (c n) x + (c n x - 1) • fderiv ℝ f x by rw [sub_smul, one_smul, add_sub_assoc]]
    have hcn : ‖c n x - 1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hc1 n x))]
      linarith only [hc0 n x]
    have hcder : ‖fderiv ℝ (c n) x‖ ≤ 1 := by
      rw [← hnorm]
      exact (hbound (hc_lip n) x).trans (hK1 n)
    calc
      _ ≤ ‖f x • fderiv ℝ (c n) x‖ + ‖(c n x - 1) • fderiv ℝ f x‖ := norm_add_le ..
      _ ≤ ‖f x‖ * 1 + 1 * ‖fderiv ℝ f x‖ := by
        simp only [norm_smul]
        exact add_le_add (mul_le_mul_of_nonneg_left hcder (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hcn (norm_nonneg _))
      _ = _ := by rw [mul_one, one_mul, add_comm]
  have htwo {E : Type} [NormedAddCommGroup E] (u : HKSpace m → E) :
      eLpNorm u 2 nu = (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ (2 : ℕ)) ∂nu) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    norm_num only [ENNReal.toReal_ofNat]
    congr 1
    apply congrArg (fun v : HKSpace m → ℝ≥0∞ => ∫⁻ x, v x ∂nu)
    funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hmem {E : Type} [NormedAddCommGroup E] (u : HKSpace m → E)
      (hu : AEStronglyMeasurable u nu)
      (hb : (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ (2 : ℕ)) ∂nu) < ∞) : MemLp u 2 nu := by
    refine ⟨hu, ?_⟩
    rw [htwo]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hb.ne
  have hf_mem : MemLp f 2 nu := hmem _ hf.continuous.measurable.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hf_sq)
  have hgrad_mem : MemLp (hkGradient f) 2 nu := hmem _ (hmeas f).aestronglyMeasurable hgrad_sq
  have hdom {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
      (u : ℕ → HKSpace m → E) (hu : ∀ n, Measurable (u n))
      (B : HKSpace m → ℝ) (hB : MemLp B 2 nu)
      (hb : ∀ n, ∀ᵐ x ∂nu, ‖u n x‖ ≤ ‖B x‖)
      (hz : ∀ x, ∀ᶠ n in Filter.atTop, u n x = 0) :
      Filter.Tendsto (fun n => eLpNorm (u n) 2 nu) Filter.atTop (nhds 0) := by
    have hfin : (∫⁻ x, ENNReal.ofReal (‖B x‖ ^ (2 : ℕ)) ∂nu) ≠ ∞ := by
      intro ht
      have hp := hB.2
      rw [htwo, ht, ENNReal.top_rpow_of_pos (by norm_num)] at hp
      exact (lt_irrefl _) hp
    have hv := tendsto_lintegral_of_dominated_convergence
      (μ := nu) (F := fun n x => ENNReal.ofReal (‖u n x‖ ^ (2 : ℕ))) (f := fun _ => 0)
      (fun x => ENNReal.ofReal (‖B x‖ ^ (2 : ℕ)))
      (fun n => ((hu n).norm.pow_const _).ennreal_ofReal)
      (fun n => (hb n).mono fun x hx => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) hx _)) hfin (Filter.Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hz x] with n hn
        simp [hn])
    rw [lintegral_zero] at hv
    have hw := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hv
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hw
    simpa only [Function.comp_def, htwo] using hw
  have hval_bound (n : ℕ) (x : HKSpace m) : ‖g n x - f x‖ ≤ ‖f x‖ := by
    change ‖f x * c n x - f x‖ ≤ ‖f x‖
    rw [show f x * c n x - f x = f x * (c n x - 1) by ring]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonpos (sub_nonpos.mpr (hc1 n x))]
    calc
      |f x| * -(c n x - 1) ≤ |f x| * 1 :=
        mul_le_mul_of_nonneg_left (by linarith only [hc0 n x]) (abs_nonneg _)
      _ = _ := mul_one _
  have hg_meas (n : ℕ) : Measurable (g n) := by
    obtain ⟨C, hC⟩ := (hg_props n).1
    exact hC.continuous.measurable
  refine ⟨?_, ⟨hf_mem, ?_⟩, ⟨hgrad_mem, ?_⟩⟩
  · intro n
    obtain ⟨⟨C, hC⟩, hs⟩ := hg_props n
    refine ⟨⟨C, hC⟩, hs, ?_, ?_⟩
    · apply hf_mem.mono (hg_meas n).aestronglyMeasurable
      apply Filter.Eventually.of_forall
      intro x
      change ‖f x * c n x‖ ≤ ‖f x‖
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 n x)]
      calc
        |f x| * c n x ≤ |f x| * 1 := mul_le_mul_of_nonneg_left (hc1 n x) (abs_nonneg _)
        _ = _ := mul_one _
    · apply (memLp_const (μ := nu) (p := 2) (C : ℝ)).mono (hmeas (g n)).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun x => by
        change ‖hkGradient (g n) x‖ ≤ ‖(C : ℝ)‖
        have hC0 : (0 : ℝ) ≤ (C : ℝ) := C.property
        rw [Real.norm_eq_abs, abs_of_nonneg hC0]
        exact hbound hC x
  · apply hdom (fun n x => g n x - f x) (fun n => (hg_meas n).sub hf.continuous.measurable) f hf_mem
    · exact fun n => Filter.Eventually.of_forall (hval_bound n)
    · intro x
      filter_upwards [hevent x] with n hn
      simp [g, hc_eq n x hn.le]
  · apply hdom (fun n x => hkGradient (g n) x - hkGradient f x)
      (fun n => (hmeas (g n)).sub (hmeas f))
      (fun x => ‖hkGradient f x‖ + ‖f x‖) (hgrad_mem.norm.add hf_mem.norm)
    · intro n
      filter_upwards [hdiff_bound n] with x hx
      have hnon : 0 ≤ ‖hkGradient f x‖ + ‖f x‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [show ‖‖hkGradient f x‖ + ‖f x‖‖ = ‖hkGradient f x‖ + ‖f x‖ by
        rw [Real.norm_eq_abs, abs_of_nonneg hnon]]
      exact hx
    · intro x
      filter_upwards [hevent x] with n hn
      have hder := (hlocal n x hn).fderiv_eq (𝕜 := ℝ)
      rw [hrepr, hrepr, hder, sub_self]
  /- @proof-region region.target-node.session.74b6b482d256cae6 end -/

end

end Statlib.Imported

