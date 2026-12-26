import Statlib.StatFoundation.Convergence.CentralLimitTheorem.LindebergFeller
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Vocabulary
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.ProvedNodes
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Base

namespace Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

theorem Theorem_1
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure ℝ) [IsProbabilityMeasure law]
    (X : ℕ → Ω → ℝ) (hX : ∀ i : ℕ, Measurable (X i))
    (hIndep : iIndepFun X μ) (hLaw : ∀ i : ℕ, Measure.map (X i) μ = law)
    (S : Set ℝ) (hSupport : S = law.support) (hInterval : S.OrdConnected)
    (F f : ℝ → ℝ) (hCDF : F = fun t : ℝ => cdf law t)
    (hDensityMeas : Measurable f) (hDensityNonneg : ∀ t : ℝ, 0 ≤ f t)
    (hDensity : law = volume.withDensity (fun t : ℝ => ENNReal.ofReal (f t)))
    (xLimit : ℝ) (hxLimit : xLimit ∈ S) (p : ℕ) (hp : 1 ≤ p)
    (hSmooth : ContDiffWithinAt ℝ (↑(p + 1) : WithTop ℕ∞) F S xLimit)
    (hDensityAt : f xLimit = derivWithin F S xLimit) (hDensityPos : 0 < f xLimit)
    (K : ℝ → ℝ) (hKNonneg : ∀ u : ℝ, 0 ≤ K u)
    (hKSymm : ∀ u : ℝ, K (-u) = K u)
    (hKSupport : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (hKCont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKNorm : (∫ u : ℝ, K u) = 1)
    (h : ℕ → ℝ) (hhPos : ∀ n : ℕ, 0 < h n)
    (hhZero : Tendsto h atTop (𝓝 0))
    (hRate : Tendsto (fun n : ℕ => (n : ℝ) * h n ^ 2) atTop atTop)
    (hOrder : IsBigO atTop (fun n : ℕ => (n : ℝ) * h n ^ (2 * p + 1))
      (fun _ : ℕ => (1 : ℝ)))
    (xEval : ℕ → ℝ) (hRegime : lpDensityEvaluationRegime S h xEval xLimit)
    (hEvalMem : ∀ᶠ n : ℕ in atTop, xEval n ∈ S)
    (hDensityEval : ∀ᶠ n : ℕ in atTop, f (xEval n) = derivWithin F S (xEval n))
    (betaHat : ℕ → Ω → (Fin (p + 1) → ℝ))
    (hBetaMeas : ∀ n : ℕ, Measurable (betaHat n))
    (hBetaMin : ∀ n : ℕ, 0 < n → ∀ ω : Ω,
      IsMinOn (lpDensityLoss (p := p) X K (xEval n) (h n) n ω) Set.univ (betaHat n ω)) :
    let A := fun n : ℕ => lpDensityA p S K (f (xEval n)) (xEval n) (h n)
    let a := fun n : ℕ => lpDensitya p S K (f (xEval n))
      (iteratedDerivWithin (p + 1) F S (xEval n)) (xEval n) (h n)
    let B := fun n : ℕ => lpDensityB p S K (f (xEval n)) (xEval n) (h n)
    let e := lpDensitySlopeVector p
    let bias := fun n : ℕ => dotProduct e ((A n)⁻¹.mulVec (a n))
    let variance := fun n : ℕ =>
      dotProduct e ((A n)⁻¹.mulVec ((B n).mulVec ((A n)⁻¹.mulVec e)))
    let slopeIndex : Fin (p + 1) := ⟨1, Nat.lt_succ_of_le hp⟩
    let fHat := fun (n : ℕ) (ω : Ω) => betaHat n ω slopeIndex
    let scale := fun n : ℕ => Real.sqrt ((1 / ((n : ℝ) * h n)) * variance n)
    let Z := fun (n : ℕ) (ω : Ω) => (fHat n ω - f (xEval n) - h n ^ p * bias n) / scale n
    let hZ : ∀ n : ℕ, AEMeasurable (Z n) μ := fun n =>
      ((((measurable_pi_apply slopeIndex).comp (hBetaMeas n)).sub_const (f (xEval n))).sub_const
        (h n ^ p * bias n) |>.div_const (scale n)).aemeasurable
    let laws : ℕ → ProbabilityMeasure ℝ := fun n =>
      ⟨Measure.map (Z n) μ, Measure.isProbabilityMeasure_map (hZ n)⟩
    let standardNormal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
    (∀ᶠ n : ℕ in atTop, (A n).det ≠ 0 ∧ 0 < variance n) ∧
      Tendsto laws atTop (𝓝 standardNormal)
:= by
  /- @proof-region region.root.499aa33a1c16 begin -/
  intro A a B e bias variance slopeIndex fHat scale Z hZ laws standardNormal
  have hAC : law ≪ (volume : Measure ℝ) := by
    rw [hDensity]
    exact withDensity_absolutelyContinuous _ _
  have hSlope (b : Fin (p + 1) → ℝ) : dotProduct e b = b slopeIndex := by
    classical
    change (∑ j, (if j.val = 1 then (1 : ℝ) else 0) * b j) = b slopeIndex
    have hidx (j : Fin (p + 1)) : j.val = 1 ↔ j = slopeIndex :=
      ⟨fun hj => Fin.ext hj, fun hj => congrArg Fin.val hj⟩
    simp only [hidx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  let uAt := fun (n : ℕ) (s : ℝ) => (s - xEval n) / h n
  let w := fun (n : ℕ) (s : ℝ) => (K (uAt n s) / h n) • lpDensityBasis p (uAt n s)
  let q := fun (n : ℕ) (s y : ℝ) => ((if y ≤ s then (1 : ℝ) else 0) - F s) • w n s
  let lam := fun (n : ℕ) (y : ℝ) => ∫ s : ℝ, q n s y ∂law
  let L := fun (n : ℕ) (ω : Ω) => (1 / (n : ℝ)) • ∑ j : Fin n, lam n (X j.val ω)
  let Y := fun (n : ℕ) (ω : Ω) =>
    Real.sqrt ((n : ℝ) / h n) * dotProduct e ((A n)⁻¹.mulVec (L n ω)) /
      Real.sqrt (variance n)
  have hLinear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω : Ω | ε < |Z n ω - Y n ω|})
      atTop (𝓝 0) := by
    have H := estimator_linearization_929bdffe μ law hAC X hX hIndep hLaw S hSupport
      hInterval F f hCDF xLimit hxLimit p hp hSmooth hDensityAt hDensityPos h hhPos hhZero
      hRate hOrder xEval hRegime hEvalMem hDensityEval K hKNonneg hKSupport hKCont
      betaHat (fun n _ => hBetaMeas n) hBetaMin
    have hs (n : ℕ) (ω : Ω) : dotProduct (lpDensitySlopeVector p) (betaHat n ω) =
        betaHat n ω slopeIndex := hSlope _
    dsimp only at H
    simpa only [hs, Z, fHat, Y, L, lam, q, w, uAt, bias, scale, variance, e, A, a, B] using H
  let lamScalar := fun (n : ℕ) (y : ℝ) (j : Fin (p + 1)) =>
    ∫ s : ℝ, (h n)⁻¹ * lpDensityBasis p (uAt n s) j * K (uAt n s) *
      ((if y ≤ s then (1 : ℝ) else 0) - F s) ∂law
  let psi := fun (n : ℕ) (y : ℝ) => dotProduct e ((A n)⁻¹.mulVec (lamScalar n y))
  let τ := fun n : ℕ => ∫ y : ℝ, psi n y ^ 2 ∂law
  have hVariance : IsBigO atTop (fun n : ℕ => τ n - h n * variance n) (fun n : ℕ => h n ^ 2) :=
    scalar_projection_variance_0bc3f742 law hAC S hSupport hInterval F f hCDF
      xLimit hxLimit p hp hSmooth hDensityAt hDensityPos h xEval hhPos hhZero hRegime hEvalMem
      hDensityEval K hKNonneg hKCont hKSupport
  have hKernelZero {u : ℝ} (hu : u ∉ Set.Icc (-1 : ℝ) 1) : K u = 0 := by
    by_contra hn
    apply hu
    rw [← hKSupport]
    exact subset_closure hn
  have hBandSmall : ∀ᶠ n in atTop, h n < 1 := hhZero.eventually (Iio_mem_nhds zero_lt_one)
  have hNBand : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 hRate b, hBandSmall] with n hn hs
    have hm : h n ^ 2 ≤ h n := by nlinarith [mul_nonneg (hhPos n).le (sub_nonneg.mpr hs.le)]
    exact hn.trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n))
  classical
  have hKm : Measurable K := by
    have H := hKCont.measurable_piecewise (g := fun _ : ℝ => (0 : ℝ))
      (continuous_const.continuousOn) (measurableSet_Icc)
    convert H using 1
    funext u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · simp [Set.piecewise, hu]
    · simp [Set.piecewise, hu, hKernelZero hu]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hKCont
  have hKC (u : ℝ) : ‖K u‖ ≤ max C 0 := by
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · exact (hC u hu).trans (le_max_left _ _)
    · simp [hKernelZero hu]
  have hFm : Measurable F := by
    rw [hCDF]
    exact (monotone_cdf law).measurable
  have hF0 (s : ℝ) : 0 ≤ F s := by rw [hCDF]; exact cdf_nonneg law s
  have hF1 (s : ℝ) : F s ≤ 1 := by rw [hCDF]; exact cdf_le_one law s
  let weight := fun (n : ℕ) (j : Fin (p + 1)) (s : ℝ) =>
    (h n)⁻¹ * lpDensityBasis p (uAt n s) j * K (uAt n s)
  let coord := fun (n : ℕ) (j : Fin (p + 1)) (s y : ℝ) =>
    weight n j s * ((if y ≤ s then (1 : ℝ) else 0) - F s)
  have huM (n : ℕ) : Measurable (uAt n) := (measurable_id.sub_const _).div_const _
  have hwM (n : ℕ) (j : Fin (p + 1)) : Measurable (weight n j) :=
    (measurable_const.mul ((huM n).pow_const j.val)).mul (hKm.comp (huM n))
  have hcoordM (n : ℕ) (j : Fin (p + 1)) : Measurable (Function.uncurry (coord n j)) := by
    exact ((hwM n j).comp measurable_fst).mul
      ((measurable_const.ite (measurableSet_le measurable_snd measurable_fst) measurable_const).sub
        (hFm.comp measurable_fst))
  have hwBound (n : ℕ) (j : Fin (p + 1)) (s : ℝ) :
      ‖weight n j s‖ ≤ (h n)⁻¹ * max C 0 := by
    by_cases hu : uAt n s ∈ Set.Icc (-1 : ℝ) 1
    · have hpw : |uAt n s| ^ j.val ≤ 1 := by
        exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hu)
      change |(h n)⁻¹ * uAt n s ^ j.val * K (uAt n s)| ≤ _
      rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hhPos n).le), abs_pow]
      calc
        (h n)⁻¹ * |uAt n s| ^ j.val * ‖K (uAt n s)‖ ≤ (h n)⁻¹ * 1 * max C 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpw (inv_nonneg.mpr (hhPos n).le))
            (hKC _) (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (hhPos n).le) zero_le_one)
        _ = _ := by ring
    · simpa [weight, hKernelZero hu] using mul_nonneg (inv_nonneg.mpr (hhPos n).le) (le_max_right C 0)
  have hcoordBound (n : ℕ) (j : Fin (p + 1)) (s y : ℝ) :
      ‖coord n j s y‖ ≤ (h n)⁻¹ * max C 0 := by
    have hb : |(if y ≤ s then (1 : ℝ) else 0) - F s| ≤ 1 := by
      split <;> exact abs_le.mpr ⟨by linarith [hF0 s, hF1 s], by linarith [hF0 s, hF1 s]⟩
    rw [show coord n j s y = weight n j s * ((if y ≤ s then (1 : ℝ) else 0) - F s) from rfl,
      norm_mul, Real.norm_eq_abs ((if y ≤ s then (1 : ℝ) else 0) - F s)]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans (by simpa using hwBound n j s)
  have hcoordI (n : ℕ) (j : Fin (p + 1)) (y : ℝ) : Integrable (fun s => coord n j s y) law :=
    Integrable.of_bound ((hcoordM n j).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      _ (Eventually.of_forall fun s => hcoordBound n j s y)
  have hcoordP (n : ℕ) (j : Fin (p + 1)) : Integrable (Function.uncurry (coord n j)) (law.prod law) :=
    Integrable.of_bound (hcoordM n j).aestronglyMeasurable _
      (Eventually.of_forall fun z => hcoordBound n j z.1 z.2)
  have hlamMeas (n : ℕ) (j : Fin (p + 1)) : Measurable (fun y => lamScalar n y j) :=
    ((hcoordM n j).stronglyMeasurable.integral_prod_left (μ := law)).measurable
  have hLamEq (n : ℕ) (y : ℝ) : lam n y = lamScalar n y := by
    have H (s : ℝ) (j : Fin (p + 1)) : q n s y j = coord n j s y := by
      change ((if y ≤ s then (1 : ℝ) else 0) - F s) *
          (K (uAt n s) / h n * lpDensityBasis p (uAt n s) j) = _
      simp only [coord, weight, div_eq_mul_inv]
      ring
    funext j
    change (∫ s : ℝ, q n s y ∂law) j = _
    rw [eval_integral (fun i => by simpa only [H] using hcoordI n i y)]
    simp only [H, lamScalar, coord, weight]
  have hlamBound (n : ℕ) (j : Fin (p + 1)) (y : ℝ) :
      ‖lamScalar n y j‖ ≤ (h n)⁻¹ * max C 0 := by
    have H := norm_integral_le_of_norm_le_const (μ := law)
      (Eventually.of_forall fun s => hcoordBound n j s y)
    simpa [lamScalar, coord, weight] using H
  have hlamMean (n : ℕ) (j : Fin (p + 1)) : ∫ y, lamScalar n y j ∂law = 0 := by
    change (∫ y, ∫ s, coord n j s y ∂law ∂law) = 0
    rw [← integral_integral_swap (hcoordP n j)]
    have H (s : ℝ) : (∫ y : ℝ, (if y ≤ s then (1 : ℝ) else 0) ∂law) = F s := by
      rw [hCDF]
      change (∫ y : ℝ, (Set.Iic s).indicator (fun _ => (1 : ℝ)) y ∂law) = cdf law s
      rw [cdf_eq_real]
      rw [integral_indicator measurableSet_Iic, setIntegral_const]
      simp
    have hi (s : ℝ) : Integrable (fun y : ℝ => if y ≤ s then (1 : ℝ) else 0) law := by
      change Integrable ((Set.Iic s).indicator (fun _ : ℝ => (1 : ℝ))) law
      exact (integrable_const _).indicator measurableSet_Iic
    have hz (s : ℝ) : ∫ y, coord n j s y ∂law = 0 := by
      change (∫ y, weight n j s * ((if y ≤ s then (1 : ℝ) else 0) - F s) ∂law) = 0
      rw [integral_const_mul, integral_sub (hi s) (integrable_const _), H]
      simp
    simp only [hz, integral_zero]
  have hPsiSum (n : ℕ) (y : ℝ) : psi n y = ∑ j, (A n)⁻¹ slopeIndex j * lamScalar n y j := by
    exact hSlope _
  have hPsiMeas (n : ℕ) : Measurable (psi n) := by
    change Measurable (fun y => psi n y)
    simp only [hPsiSum]
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul (hlamMeas n j)
  have hPsiMean (n : ℕ) : ∫ y, psi n y ∂law = 0 := by
    simp only [hPsiSum]
    rw [integral_finset_sum]
    · simp [integral_const_mul, hlamMean]
    · intro j _
      exact (Integrable.of_bound (hlamMeas n j).aestronglyMeasurable _
        (Eventually.of_forall (hlamBound n j))).const_mul _
  obtain ⟨hdet, v0, CI, D, hv0, hCI, hD, hv, hInv, hMass⟩ :=
    density_window_positive_variance_5ae3e5d3 law hAC S hSupport hInterval F f hCDF
      xLimit hxLimit p hp hSmooth hDensityAt hDensityPos K hKNonneg hKSupport hKCont
      h hhPos hhZero xEval hRegime hEvalMem hDensityEval
  change Tendsto variance atTop (𝓝 v0) at hv
  have hvPos : ∀ᶠ n in atTop, v0 / 2 < variance n := hv.eventually (Ioi_mem_nhds (by linarith))
  constructor
  · filter_upwards [hdet, hvPos] with n hd hnv
    exact ⟨hd, by linarith⟩
  have hPsiBound : ∃ M : ℝ, ∀ᶠ n in atTop, ∀ y, ‖psi n y‖ ≤ M := by
    refine ⟨(p + 1 : ℝ) * (CI * (max C 0 * D)), ?_⟩
    filter_upwards [hInv, hMass] with n hi hm
    intro y
    have hl (j : Fin (p + 1)) : ‖lamScalar n y j‖ ≤ max C 0 * D := by
      let I := Set.Icc (xEval n - h n) (xEval n + h n)
      have hz (s : ℝ) (hs : s ∉ I) : coord n j s y = 0 := by
        have hu : uAt n s ∉ Set.Icc (-1 : ℝ) 1 := by
          intro hu
          obtain ⟨hlo, hhi⟩ := hu
          change -1 ≤ (s - xEval n) / h n at hlo
          change (s - xEval n) / h n ≤ 1 at hhi
          rw [le_div_iff₀ (hhPos n)] at hlo
          rw [div_le_iff₀ (hhPos n)] at hhi
          exact hs ⟨by linarith, by linarith⟩
        simp [coord, weight, hKernelZero hu]
      change ‖∫ s, coord n j s y ∂law‖ ≤ _
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      calc
        _ ≤ (h n)⁻¹ * max C 0 * law.real I :=
          norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun s _ => hcoordBound n j s y
        _ ≤ (h n)⁻¹ * max C 0 * (D * h n) :=
          mul_le_mul_of_nonneg_left hm (mul_nonneg (inv_nonneg.mpr (hhPos n).le) (le_max_right _ _))
        _ = _ := by field_simp [(hhPos n).ne']
    rw [hPsiSum]
    calc
      _ ≤ ∑ j, ‖(A n)⁻¹ slopeIndex j * lamScalar n y j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin (p + 1), CI * (max C 0 * D) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul (hi slopeIndex j) (hl j) (norm_nonneg _) hCI
      _ = _ := by simp
  have hτnonneg (n : ℕ) : 0 ≤ τ n := integral_nonneg fun y => sq_nonneg (psi n y)
  have hτh : Tendsto (fun n => τ n / h n) atTop (𝓝 v0) := by
    obtain ⟨c, hc⟩ := hVariance.bound
    have he : Tendsto (fun n => |(τ n - h n * variance n) / h n|) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun n => c * h n) (Eventually.of_forall fun _ => abs_nonneg _) ?_ ?_
      · filter_upwards [hc] with n hn
        rw [abs_div, abs_of_pos (hhPos n), div_le_iff₀ (hhPos n)]
        have hb : |τ n - h n * variance n| ≤ c * h n ^ 2 := by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h n))] using hn
        simpa only [pow_two, mul_assoc] using hb
      · have ht : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
        simpa using ht.mul hhZero
    have he' : Tendsto (fun n => (τ n - h n * variance n) / h n) atTop (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simpa only [sub_zero, Real.norm_eq_abs] using he
    have ht : Tendsto (fun n => (τ n - h n * variance n) / h n + variance n) atTop (𝓝 v0) := by
      simpa only [zero_add] using he'.add hv
    apply ht.congr
    intro n
    field_simp [(hhPos n).ne']
    ring
  have hτPos : ∀ᶠ n in atTop, 0 < τ n := by
    filter_upwards [hτh.eventually (Ioi_mem_nhds hv0)] with n hn
    exact (div_pos_iff_of_pos_right (hhPos n)).mp hn
  let s0 := fun (n : ℕ) => Real.sqrt ((n : ℝ) * τ n)
  have hs0 : Tendsto s0 atTop atTop := by
    apply Real.tendsto_sqrt_atTop.comp
    apply (hNBand.atTop_mul_pos hv0 hτh).congr
    intro n
    field_simp [(hhPos n).ne']
  have hratio : Tendsto (fun n => Real.sqrt ((τ n / h n) / variance n)) atTop (𝓝 1) := by
    simpa [hv0.ne'] using (hτh.div hv hv0.ne').sqrt
  obtain ⟨M, hM⟩ := hPsiBound
  have hNatPos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hNatPos.and (hτPos.and hM))
  let k := fun n : ℕ => max N n
  have hk (n : ℕ) : 0 < k n := (hN (k n) (le_max_left _ _)).1
  have hkEq : ∀ᶠ n in atTop, k n = n := by
    filter_upwards [eventually_ge_atTop N] with n hn using max_eq_right hn
  let row := fun (n : ℕ) (j : Fin (k n)) (ω : Ω) => psi (k n) (X j.val ω)
  let s := fun n => s0 (k n)
  have hs (n : ℕ) : 0 < s n :=
    Real.sqrt_pos.2 (mul_pos (by exact_mod_cast hk n) (hN (k n) (le_max_left _ _)).2.1)
  have hsInf : Tendsto s atTop atTop := hs0.congr' (hkEq.mono fun n hn => by simp [s, hn])
  have hrowM (n : ℕ) (j : Fin (k n)) : Measurable (row n j) := (hPsiMeas _).comp (hX _)
  have hrowInd (n : ℕ) : iIndepFun (row n) μ :=
    (iIndepFun.precomp (g := fun j : Fin (k n) => j.val) Fin.val_injective hIndep).comp
      (fun _ => psi (k n)) (fun _ => hPsiMeas _)
  have hrowBd (n : ℕ) (j : Fin (k n)) (ω : Ω) : ‖row n j ω‖ ≤ M :=
    (hN (k n) (le_max_left _ _)).2.2 _
  have hrowLp (n : ℕ) (j : Fin (k n)) : MemLp (row n j) 2 μ :=
    MemLp.of_bound (hrowM n j).aestronglyMeasurable M (Eventually.of_forall (hrowBd n j))
  have hrowMean (n : ℕ) (j : Fin (k n)) : ∫ ω, row n j ω ∂μ = 0 := by
    change ∫ ω, psi (k n) (X j.val ω) ∂μ = 0
    rw [← integral_map (hX j.val).aemeasurable (hPsiMeas _).aestronglyMeasurable, hLaw]
    exact hPsiMean _
  have hrowVar (n : ℕ) : (∑ j, ∫ ω, row n j ω ^ 2 ∂μ) = s n ^ 2 := by
    have H (j : Fin (k n)) : ∫ ω, row n j ω ^ 2 ∂μ = τ (k n) := by
      change (∫ ω, psi (k n) (X j.val ω) ^ 2 ∂μ) = _
      rw [← integral_map (hX j.val).aemeasurable ((hPsiMeas _).pow_const 2).aestronglyMeasurable, hLaw]
    simp only [H, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hτnonneg _))).symm
  let T := fun (n : ℕ) (ω : Ω) => (∑ j, row n j ω) / s n
  have hTm (n : ℕ) : Measurable (T n) :=
    (Finset.measurable_sum _ fun j _ => hrowM n j).div_const _
  have hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      Statlib.StatFoundation.Convergence.LindebergFeller.LindebergSum μ (row n) (s n) ε)
      atTop (𝓝 0) := by
    intro ε hε
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [tendsto_atTop.1 hsInf (M / ε + 1)] with n hn
    have hb (j : Fin (k n)) (ω : Ω) : ¬ ε * s n < |row n j ω| := by
      have h := (div_lt_iff₀ hε).mp (lt_of_lt_of_le (lt_add_one (M / ε)) hn)
      have hb := hrowBd n j ω
      change |row n j ω| ≤ M at hb
      linarith [mul_comm (s n) ε]
    unfold Statlib.StatFoundation.Convergence.LindebergFeller.LindebergSum
    simp [hb]
  obtain ⟨P, hPc, hP⟩ :=
    Statlib.StatFoundation.Convergence.LindebergFeller.lindeberg_feller_central_limit_theorem
      (μ := μ) (X := row) (s := s) hk hs hrowM hrowInd hrowMean hrowLp hrowVar hLind
  have hPeq : P = standardNormal :=
    Statlib.StatFoundation.Convergence.probMeasure_eq_of_charFun_eq hPc
  subst P
  have hYm (n : ℕ) : Measurable (Y n) := by
    have hLL (i : Fin (p + 1)) : Measurable (fun ω => L n ω i) := by
      change Measurable (fun ω => (1 / (n : ℝ)) * (∑ j : Fin n, lam n (X j.val ω)) i)
      simp only [Finset.sum_apply, hLamEq]
      exact measurable_const.mul (Finset.measurable_sum _ fun j _ => (hlamMeas n i).comp (hX j.val))
    change Measurable (fun ω => Real.sqrt ((n : ℝ) / h n) *
      dotProduct e ((A n)⁻¹.mulVec (L n ω)) / Real.sqrt (variance n))
    simp only [hSlope]
    change Measurable (fun ω => Real.sqrt ((n : ℝ) / h n) *
      (∑ j, (A n)⁻¹ slopeIndex j * L n ω j) / Real.sqrt (variance n))
    exact (measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_const.mul (hLL j))).div_const _
  let rSD := fun n => Real.sqrt ((τ n / h n) / variance n)
  have hYrel : ∀ᶠ n in atTop, ∀ ω, Y n ω = rSD n * T n ω := by
    filter_upwards [hkEq, hNatPos, hτPos, hvPos] with n hk' hn ht hvn
    intro ω
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hv' : 0 < variance n := by linarith
    have hLsum : dotProduct e ((A n)⁻¹.mulVec (L n ω)) =
        (1 / (n : ℝ)) * ∑ j : Fin n, psi n (X j.val ω) := by
      rw [hSlope]
      change (∑ i, (A n)⁻¹ slopeIndex i * ((1 / (n : ℝ)) *
        (∑ j : Fin n, lam n (X j.val ω)) i)) = _
      simp only [Finset.sum_apply, hLamEq, hPsiSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hT' : T n ω = (∑ j : Fin n, psi n (X j.val ω)) / s0 n := by
      let sumAt (m : ℕ) := (∑ j : Fin m, psi m (X j.val ω)) / s0 m
      change sumAt (k n) = sumAt n
      exact congrArg sumAt hk'
    change Real.sqrt ((n : ℝ) / h n) * dotProduct e ((A n)⁻¹.mulVec (L n ω)) /
      Real.sqrt (variance n) = rSD n * T n ω
    rw [hT', hLsum]
    dsimp only [rSD, s0]
    rw [Real.sqrt_div hn'.le, Real.sqrt_div (div_nonneg ht.le (hhPos n).le),
      Real.sqrt_div ht.le, Real.sqrt_mul hn'.le]
    field_simp [(Real.sqrt_pos.2 hn').ne', (Real.sqrt_pos.2 (hhPos n)).ne',
      (Real.sqrt_pos.2 ht).ne', (Real.sqrt_pos.2 hv').ne', hn'.ne']
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := by
      simpa only [pow_two] using Real.sq_sqrt hn'.le
    linear_combination (∑ j : Fin n, psi n (X j.val ω)) * hsq
  have hZm (n : ℕ) : Measurable (Z n) :=
    ((((measurable_pi_apply slopeIndex).comp (hBetaMeas n)).sub_const (f (xEval n))).sub_const
      (h n ^ p * bias n)).div_const (scale n)
  let ρ : Measure (Ω × ℝ) := μ.prod (gaussianReal 0 1)
  letI : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  have hfst : Measure.map Prod.fst ρ = μ := by simp [ρ, Measure.map_fst_prod]
  have hsnd : Measure.map Prod.snd ρ = gaussianReal 0 1 := by simp [ρ, Measure.map_snd_prod]
  have hLift (g : Ω → ℝ) (hg : Measurable g) : Measure.map (g ∘ Prod.fst) ρ = Measure.map g μ := by
    rw [← Measure.map_map hg measurable_fst, hfst]
  let TL := fun n => T n ∘ (Prod.fst : Ω × ℝ → Ω)
  let YL := fun n => Y n ∘ (Prod.fst : Ω × ℝ → Ω)
  let ZL := fun n => Z n ∘ (Prod.fst : Ω × ℝ → Ω)
  have hTL : TendstoInDistribution TL atTop (Prod.snd : Ω × ℝ → ℝ) ρ := by
    refine ⟨fun n => ((hTm n).comp measurable_fst).aemeasurable, measurable_snd.aemeasurable, ?_⟩
    have hseq : (fun n => (⟨Measure.map (TL n) ρ,
          Measure.isProbabilityMeasure_map ((hTm n).comp measurable_fst).aemeasurable⟩ : ProbabilityMeasure ℝ)) =
        (fun n => ⟨Measure.map (T n) μ, Measure.isProbabilityMeasure_map (hTm n).aemeasurable⟩) := by
      funext n
      exact ProbabilityMeasure.toMeasure_injective (hLift _ (hTm n))
    have hlim : (⟨Measure.map (Prod.snd : Ω × ℝ → ℝ) ρ,
        Measure.isProbabilityMeasure_map measurable_snd.aemeasurable⟩ : ProbabilityMeasure ℝ) = standardNormal :=
      ProbabilityMeasure.toMeasure_injective hsnd
    rw [hseq, hlim]
    exact hP
  have hRD : TendstoInMeasure ρ (fun n (_ : Ω × ℝ) => rSD n) atTop (fun _ => (1 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have he : ∀ᶠ n in atTop, ‖rSD n - 1‖ < ε :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hratio).eventually (Iio_mem_nhds hε)
    apply (tendsto_const_nhds (x := (0 : ENNReal))).congr'
    filter_upwards [he] with n hn
    have hempty : {x : Ω × ℝ | ε ≤ ‖rSD n - 1‖} = ∅ := by
      ext x
      change (ε ≤ ‖rSD n - 1‖) ↔ x ∈ (∅ : Set (Ω × ℝ))
      simp only [Set.mem_empty_iff_false, iff_false]
      exact not_le.mpr hn
    simp only [hempty, measure_empty]
  have hMult := TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun v : ℝ × ℝ => v.2 * v.1) (continuous_snd.mul continuous_fst) hTL hRD
    (fun _ => measurable_const.aemeasurable)
  have hYL : TendstoInDistribution YL atTop (Prod.snd : Ω × ℝ → ℝ) ρ := by
    refine ⟨fun n => ((hYm n).comp measurable_fst).aemeasurable, measurable_snd.aemeasurable, ?_⟩
    have hlim : (fun z : Ω × ℝ => 1 * z.2) = Prod.snd := by funext z; simp
    have hconv := hMult.tendsto
    simp only [one_mul] at hconv
    apply hconv.congr'
    filter_upwards [hYrel] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (fun z : Ω × ℝ => rSD n * T n z.1) ρ = Measure.map (YL n) ρ
    congr 1
    funext z
    exact (hn z.1).symm
  let U := fun (n : ℕ) (ω : Ω) => Z n ω - Y n ω
  let UL := fun n => U n ∘ (Prod.fst : Ω × ℝ → Ω)
  have hUm (n : ℕ) : Measurable (U n) := (hZm n).sub (hYm n)
  have hUL : TendstoInMeasure ρ UL atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hLinear (ε / 2) (half_pos hε)) (fun _ => zero_le _) ?_
    intro n
    let E : Set Ω := {ω | ε ≤ ‖U n ω‖}
    have hE : MeasurableSet E := measurableSet_le measurable_const (hUm n).norm
    have heq : {z : Ω × ℝ | ε ≤ ‖UL n z - 0‖} = Prod.fst ⁻¹' E := by
      ext z
      simp [UL, E, Function.comp_def]
    change ρ {z : Ω × ℝ | ε ≤ ‖UL n z - 0‖} ≤ μ {ω | ε / 2 < |Z n ω - Y n ω|}
    rw [heq, ← Measure.map_apply measurable_fst hE, hfst]
    apply measure_mono
    intro ω hω
    change ε ≤ |Z n ω - Y n ω| at hω
    exact lt_of_lt_of_le (by linarith) hω
  have hFinal := TendstoInDistribution.add_of_tendstoInMeasure_const hYL hUL
    (fun n => ((hUm n).comp measurable_fst).aemeasurable)
  have hconv := hFinal.tendsto
  simp only [add_zero] at hconv
  have hseq : (fun n => (⟨Measure.map (fun z : Ω × ℝ => YL n z + UL n z) ρ,
        Measure.isProbabilityMeasure_map
          (((hYm n).comp measurable_fst).add ((hUm n).comp measurable_fst)).aemeasurable⟩ : ProbabilityMeasure ℝ)) = laws := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (fun z : Ω × ℝ => YL n z + UL n z) ρ = Measure.map (Z n) μ
    rw [← hLift _ (hZm n)]
    congr 1
    funext z
    dsimp only [YL, UL, U, Function.comp_apply]
    ring
  have hlim : (⟨Measure.map (Prod.snd : Ω × ℝ → ℝ) ρ,
      Measure.isProbabilityMeasure_map measurable_snd.aemeasurable⟩ : ProbabilityMeasure ℝ) = standardNormal :=
    ProbabilityMeasure.toMeasure_injective hsnd
  rw [← hseq, ← hlim]
  exact hconv
  /- @proof-region region.root.499aa33a1c16 end -/

end Statlib.Imported
