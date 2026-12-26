import Lean
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Vocabulary
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Base
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.ProvedNodes.Node_3000388346_0f0f8d56_1729e353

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
theorem hk_radial_cutoff_l2_74343f63 : ∀ (m : ℕ)
    (mu : Measure (HKSpace m)) [IsFiniteMeasure mu]
    (hmu : mu.AbsolutelyContinuous (volume : Measure (HKSpace m)))
    (u : HKSpace m → ℝ) (hu : LocallyLipschitz u) (hu2 : MemLp u 2 mu),
    let chi (R : ℝ) (x : HKSpace m) : ℝ := max 0 (min 1 (2 - ‖x‖ / R))
    let uR (R : ℝ) (x : HKSpace m) : ℝ := u x * chi R x
    let valueError (R : ℝ) (x : HKSpace m) : ℝ := uR R x - u x
    let gradError (R : ℝ) (x : HKSpace m) : HKSpace m :=
      hkGradient (uR R) x - hkGradient u x
    (∀ R : ℝ, 0 < R →
      (∃ L : NNReal, LipschitzWith L (uR R)) ∧ HasCompactSupport (uR R) ∧
        MemLp (valueError R) 2 mu) ∧
    Tendsto (fun R : ℝ => eLpNorm (valueError R) 2 mu) atTop (𝓝 0) ∧
    (MemLp (hkGradient u) 2 mu →
      (∀ R : ℝ, 0 < R → MemLp (gradError R) 2 mu) ∧
      Tendsto (fun R : ℝ => eLpNorm (gradError R) 2 mu) atTop (𝓝 0)) := by
  /- @proof-region region.target-node.session.c8ee8c76fb1e1e82 begin -/
  intro m mu _ hmu u hu hu2 chi uR valueError gradError
  have chi_nonneg (R : ℝ) (x : HKSpace m) : 0 ≤ chi R x := le_max_left _ _
  have chi_le (R : ℝ) (x : HKSpace m) : chi R x ≤ 1 :=
    max_le (by norm_num) (min_le_left _ _)
  have chi_one (R : ℝ) (hR : 0 < R) (x : HKSpace m) (hx : ‖x‖ ≤ R) : chi R x = 1 := by
    change max 0 (min 1 (2 - ‖x‖ / R)) = 1
    have hx' : ‖x‖ / R ≤ 1 := (div_le_iff₀ hR).2 (by simpa using hx)
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  have chi_zero (R : ℝ) (hR : 0 < R) (x : HKSpace m) (hx : 2 * R ≤ ‖x‖) : chi R x = 0 := by
    change max 0 (min 1 (2 - ‖x‖ / R)) = 0
    have hx' : 2 ≤ ‖x‖ / R := (le_div_iff₀ hR).2 hx
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  let K (R : ℝ) : NNReal := ⟨|R⁻¹|, abs_nonneg _⟩
  have hK (R : ℝ) (hR : 0 < R) : (K R : ℝ) = R⁻¹ :=
    abs_of_nonneg (inv_nonneg.mpr hR.le)
  have hchi (R : ℝ) (hR : 0 < R) : LipschitzWith (K R) (chi R) := by
    have h : LipschitzWith (K R) (fun x : HKSpace m => 2 - ‖x‖ / R) := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      rw [Real.dist_eq, hK R hR, dist_eq_norm]
      rw [show (2 - ‖x‖ / R) - (2 - ‖y‖ / R) = (‖y‖ - ‖x‖) * R⁻¹ by
        simp only [div_eq_mul_inv]; ring, abs_mul, abs_of_nonneg (inv_nonneg.mpr hR.le), mul_comm]
      rw [← norm_sub_rev]
      gcongr
      exact abs_norm_sub_norm_le y x
    exact (h.const_min 1).const_max 0
  have hregular (R : ℝ) (hR : 0 < R) :
      (∃ L : NNReal, LipschitzWith L (uR R)) ∧ HasCompactSupport (uR R) := by
    let s := Metric.closedBall (0 : HKSpace m) (2 * R)
    have hs : IsCompact s := ProperSpace.isCompact_closedBall _ _
    have hz (x : HKSpace m) (hx : x ∉ s) : chi R x = 0 := by
      apply chi_zero R hR x
      exact le_of_lt (lt_of_not_ge (by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hx))
    have hzu (x : HKSpace m) (hx : x ∉ s) : uR R x = 0 := by
      change u x * chi R x = 0
      rw [hz x hx, mul_zero]
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hu.continuous.continuousOn
    let B : NNReal := ⟨max 0 C, le_max_left _ _⟩
    have hB x (hx : x ∈ s) : ‖u x‖ ≤ (B : ℝ) := (hC x hx).trans (le_max_right _ _)
    obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
      (hu.locallyLipschitzOn (s := s))
    let M : NNReal := L + B * K R
    have hcross (x y : HKSpace m) (hx : x ∈ s) (hy : y ∉ s) :
        dist (uR R x) (uR R y) ≤ (M : ℝ) * dist x y := by
      have hh := (hchi R hR).dist_le_mul x y
      rw [hz y hy, Real.dist_eq, sub_zero, abs_of_nonneg (chi_nonneg R x)] at hh
      rw [hzu y hy, Real.dist_eq, sub_zero]
      change |u x * chi R x| ≤ _
      rw [abs_mul, abs_of_nonneg (chi_nonneg R x)]
      calc
        _ ≤ (B : ℝ) * ((K R : ℝ) * dist x y) :=
          mul_le_mul (hB x hx) hh (chi_nonneg R x) B.coe_nonneg
        _ ≤ _ := by push_cast [M]; nlinarith [mul_nonneg L.coe_nonneg (dist_nonneg (x := x) (y := y))]
    refine ⟨⟨M, lipschitzWith_iff_dist_le_mul.mpr ?_⟩, ?_⟩
    · intro x y
      by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
      · have hu' := (lipschitzOnWith_iff_dist_le_mul.mp hL) x hx y hy
        have hc' := (hchi R hR).dist_le_mul x y
        rw [Real.dist_eq] at hu' hc' ⊢
        change |u x * chi R x - u y * chi R y| ≤ _
        calc
          _ = |(u x - u y) * chi R x + u y * (chi R x - chi R y)| := by congr 1; ring
          _ ≤ |(u x - u y) * chi R x| + |u y * (chi R x - chi R y)| := abs_add_le _ _
          _ ≤ (L : ℝ) * dist x y * 1 + (B : ℝ) * ((K R : ℝ) * dist x y) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (chi_nonneg R x)]
            gcongr
            · exact chi_le R x
            · exact hB y hy
          _ = _ := by push_cast [M]; ring
      · exact hcross x y hx hy
      · simpa only [dist_comm] using hcross y x hy hx
      · rw [hzu x hx, hzu y hy, dist_self]
        positivity
    · change IsCompact (closure (Function.support (uR R)))
      apply hs.of_isClosed_subset isClosed_closure
      apply closure_minimal _ Metric.isClosed_closedBall
      intro x hx
      by_contra hxs
      exact hx (hzu x hxs)
  have hclip (R : ℝ) (x : HKSpace m) : ‖chi R x - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (chi_le R x))]
    linarith [chi_nonneg R x]
  have hdom {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
      [SecondCountableTopology E] {f : ℝ → HKSpace m → E} {g : HKSpace m → E}
      (hg : MemLp g 2 mu) (hf : ∀ R > 0, Measurable (f R))
      (hfg : ∀ R > 0, ∀ x, ‖f R x‖ ≤ ‖g x‖)
      (hvan : ∀ x, ∀ᶠ R : ℝ in atTop, f R x = 0) :
      (∀ R > 0, MemLp (f R) 2 mu) ∧ Tendsto (fun R => eLpNorm (f R) 2 mu) atTop (𝓝 0) := by
    refine ⟨fun R hR => hg.mono (hf R hR).aestronglyMeasurable (ae_of_all _ (hfg R hR)), ?_⟩
    have hpos : ∀ᶠ R : ℝ in atTop, 0 < R := (eventually_ge_atTop 1).mono (fun R hR => by linarith)
    have hnorm (v : HKSpace m → E) : eLpNorm v 2 mu =
        (∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) ∂mu) ^ ((2 : ℝ)⁻¹) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      norm_num
    have hI : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂mu) ≠ ⊤ := by
      intro h
      apply hg.eLpNorm_ne_top
      rw [hnorm, h]
      simp
    have ht : Tendsto (fun R => ∫⁻ x, ‖f R x‖ₑ ^ (2 : ℝ) ∂mu) atTop (𝓝 0) := by
      suffices h : Tendsto (fun R => ∫⁻ x, ‖f R x‖ₑ ^ (2 : ℝ) ∂mu) atTop
          (𝓝 (∫⁻ _ : HKSpace m, (0 : ENNReal) ∂mu)) by simpa using h
      refine tendsto_lintegral_filter_of_dominated_convergence (fun x => ‖g x‖ₑ ^ (2 : ℝ))
        (hpos.mono fun R hR => (hf R hR).enorm.pow_const _) ?_ hI ?_
      · filter_upwards [hpos] with R hR
        apply ae_of_all
        intro x
        gcongr
        exact enorm_le_iff_norm_le.mpr (hfg R hR x)
      · apply ae_of_all
        intro x
        apply Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [hvan x] with R hR
        simp [hR]
    have ht' := ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹) |>.continuousAt.tendsto.comp ht
    rw [show (fun R => eLpNorm (f R) 2 mu) =
      (fun a : ENNReal => a ^ ((2 : ℝ)⁻¹)) ∘ (fun R => ∫⁻ x, ‖f R x‖ₑ ^ (2 : ℝ) ∂mu)
        from funext (fun R => hnorm (f R))]
    simpa only [show (0 : ENNReal) ^ ((2 : ℝ)⁻¹) = 0 by norm_num] using ht'
  have hvalue : (∀ R > 0, MemLp (valueError R) 2 mu) ∧
      Tendsto (fun R => eLpNorm (valueError R) 2 mu) atTop (𝓝 0) := by
    refine hdom hu2 ?_ ?_ ?_
    · intro R hR
      exact ((hu.continuous.mul (hchi R hR).continuous).sub hu.continuous).measurable
    · intro R hR x
      change ‖u x * chi R x - u x‖ ≤ ‖u x‖
      rw [← mul_sub_one, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hclip R x)
    · intro x
      filter_upwards [eventually_ge_atTop (max 1 ‖x‖)] with R hR
      have hp : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
      change u x * chi R x - u x = 0
      rw [chi_one R hp x ((le_max_right _ _).trans hR), mul_one, sub_self]
  refine ⟨fun R hR => ⟨(hregular R hR).1, (hregular R hR).2, hvalue.1 R hR⟩, hvalue.2, ?_⟩
  intro hg
  let T := InnerProductSpace.toDual ℝ (HKSpace m)
  have hrepr (f : HKSpace m → ℝ) (x : HKSpace m) : hkGradient f x = T.symm (fderiv ℝ f x) := by
    apply PiLp.ext
    intro i
    change fderiv ℝ f x (EuclideanSpace.single i 1) = (T.symm (fderiv ℝ f x)).ofLp i
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (x := EuclideanSpace.single i (1 : ℝ)) (y := fderiv ℝ f x)
    rw [EuclideanSpace.inner_single_right] at h
    simpa [T] using h.symm
  have hmeas (f : HKSpace m → ℝ) : Measurable (hkGradient f) := by
    have hh : hkGradient f = fun x => T.symm (fderiv ℝ f x) := funext (hrepr f)
    rw [hh]
    exact T.symm.continuous.measurable.comp (measurable_fderiv ℝ f)
  have hbgrad (R : ℝ) (hR : 0 < R) (x : HKSpace m) : ‖hkGradient (chi R) x‖ ≤ R⁻¹ := by
    rw [hrepr, LinearIsometryEquiv.norm_map, ← hK R hR]
    exact norm_fderiv_le_of_lipschitz ℝ (hchi R hR)
  have hu_diff : ∀ᵐ x ∂mu, DifferentiableAt ℝ u x := by
    apply hmu.ae_le
    have hballs (n : ℕ) : ∀ᵐ x ∂(volume : Measure (HKSpace m)),
        x ∈ Metric.ball (0 : HKSpace m) (n : ℝ) → DifferentiableAt ℝ u x := by
      let s := Metric.ball (0 : HKSpace m) (n : ℝ)
      have hs : IsOpen s := Metric.isOpen_ball
      have hsub : s ⊆ Metric.closedBall (0 : HKSpace m) (n : ℝ) := Metric.ball_subset_closedBall
      obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
        (ProperSpace.isCompact_closedBall (0 : HKSpace m) (n : ℝ)) hu.locallyLipschitzOn
      have hLs : LipschitzOnWith L u s := by
        refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_
        exact lipschitzOnWith_iff_dist_le_mul.mp hL x (hsub hx) y (hsub hy)
      have h := (ae_restrict_iff' hs.measurableSet).mp
        (hLs.ae_differentiableWithinAt (μ := volume) hs.measurableSet)
      exact h.mono fun x hx hxs => (hx hxs).differentiableAt (hs.mem_nhds hxs)
    have hall : ∀ᵐ x ∂(volume : Measure (HKSpace m)), ∀ n : ℕ,
        x ∈ Metric.ball (0 : HKSpace m) (n : ℝ) → DifferentiableAt ℝ u x :=
      ae_all_iff.mpr hballs
    filter_upwards [hall] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact hx n (by simpa [Metric.mem_ball, dist_eq_norm] using hn)
  have hproduct (R : ℝ) (hR : 0 < R) : ∀ᵐ x ∂mu,
      gradError R x = (chi R x - 1) • hkGradient u x + u x • hkGradient (chi R) x := by
    have hc_diff := hmu.ae_le ((hchi R hR).ae_differentiableAt_of_real (μ := volume))
    filter_upwards [hu_diff, hc_diff] with x hux hcx
    have hp : fderiv ℝ (uR R) x =
        u x • fderiv ℝ (chi R) x + chi R x • fderiv ℝ u x :=
      (hux.hasFDerivAt.mul hcx.hasFDerivAt).fderiv
    change hkGradient (uR R) x - hkGradient u x = _
    rw [hrepr, hrepr u, hrepr (chi R), hp]
    simp only [map_add, map_smul, RingHom.id_apply, sub_smul, one_smul]
    abel
  let A (R : ℝ) (x : HKSpace m) : HKSpace m := (chi R x - 1) • hkGradient u x
  let D (R : ℝ) (x : HKSpace m) : HKSpace m := u x • hkGradient (chi R) x
  have hA : (∀ R > 0, MemLp (A R) 2 mu) ∧
      Tendsto (fun R => eLpNorm (A R) 2 mu) atTop (𝓝 0) := by
    refine hdom hg ?_ ?_ ?_
    · intro R hR
      exact ((hchi R hR).continuous.measurable.sub measurable_const).smul (hmeas u)
    · intro R hR x
      change ‖(chi R x - 1) • hkGradient u x‖ ≤ _
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hclip R x)
    · intro x
      filter_upwards [eventually_ge_atTop (max 1 ‖x‖)] with R hR
      have hp : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
      change (chi R x - 1) • hkGradient u x = 0
      rw [chi_one R hp x ((le_max_right _ _).trans hR), sub_self, zero_smul]
  have hDmeas (R : ℝ) : Measurable (D R) := hu.continuous.measurable.smul (hmeas (chi R))
  have hDpoint (R : ℝ) (hR : 0 < R) (x : HKSpace m) : ‖D R x‖ ≤ ‖(R⁻¹ • u) x‖ := by
    change ‖u x • hkGradient (chi R) x‖ ≤ ‖R⁻¹ • u x‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_comm R⁻¹]
    exact mul_le_mul_of_nonneg_left (hbgrad R hR x) (norm_nonneg _)
  have hDmem (R : ℝ) (hR : 0 < R) : MemLp (D R) 2 mu :=
    (hu2.const_smul R⁻¹).mono (hDmeas R).aestronglyMeasurable (ae_of_all _ (hDpoint R hR))
  have hpos : ∀ᶠ R : ℝ in atTop, 0 < R := (eventually_ge_atTop 1).mono (fun R hR => by linarith)
  have hDlim : Tendsto (fun R => eLpNorm (D R) 2 mu) atTop (𝓝 0) := by
    have hInv : Tendsto (fun R : ℝ => ENNReal.ofReal R⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0))
    have ht : Tendsto (fun R : ℝ => ENNReal.ofReal R⁻¹ * eLpNorm u 2 mu) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hInv (Or.inr hu2.eLpNorm_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [hpos] with R hR
    calc
      _ ≤ eLpNorm (R⁻¹ • u) 2 mu := eLpNorm_mono (hDpoint R hR)
      _ = _ := by rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  have hsum (R : ℝ) (hR : 0 < R) : gradError R =ᵐ[mu] A R + D R := hproduct R hR
  refine ⟨fun R hR => ?_, ?_⟩
  · have hh : MemLp (A R + D R) 2 mu := (hA.1 R hR).add (hDmem R hR)
    refine ⟨((hmeas (uR R)).sub (hmeas u)).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_congr_ae (hsum R hR)]
    exact hh.eLpNorm_lt_top
  · have ht : Tendsto (fun R => eLpNorm (A R) 2 mu + eLpNorm (D R) 2 mu) atTop (𝓝 0) := by
      simpa using hA.2.add hDlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [hpos] with R hR
    rw [eLpNorm_congr_ae (hsum R hR)]
    exact eLpNorm_add_le (hA.1 R hR).aestronglyMeasurable (hDmem R hR).aestronglyMeasurable (by norm_num)
  /- @proof-region region.target-node.session.c8ee8c76fb1e1e82 end -/

end

end Statlib.Imported

