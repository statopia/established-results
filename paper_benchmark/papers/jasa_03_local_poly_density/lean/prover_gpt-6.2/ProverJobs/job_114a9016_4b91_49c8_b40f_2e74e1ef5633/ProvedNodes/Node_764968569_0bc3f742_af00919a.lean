import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Vocabulary
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Base
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.ProvedNodes.Node_1430196727_473f0547_b8ae7478
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.ProvedNodes.Node_16362754_231d47b7_51612112
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.ProvedNodes.Node_2416508317_e3e959d2_0f9a9791


open Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

namespace Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

set_option autoImplicit false in
theorem scalar_projection_variance_0bc3f742 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hAC : ν ≪ (volume : Measure ℝ))
    (S : Set ℝ) (hSupport : S = ν.support) (hInterval : S.OrdConnected)
    (F f : ℝ → ℝ) (hCDF : F = fun t : ℝ => cdf ν t)
    (xLimit : ℝ) (hxLimit : xLimit ∈ S) (p : ℕ) (hp : 1 ≤ p)
    (hSmooth : ContDiffWithinAt ℝ (↑(p + 1) : WithTop ℕ∞) F S xLimit)
    (hDensityAt : f xLimit = derivWithin F S xLimit)
    (hDensityPos : 0 < f xLimit)
    (h xEval : ℕ → ℝ) (hhPos : ∀ n : ℕ, 0 < h n)
    (hhZero : Tendsto h atTop (𝓝 0))
    (hRegime : lpDensityEvaluationRegime S h xEval xLimit)
    (hEvalMem : ∀ᶠ n : ℕ in atTop, xEval n ∈ S)
    (hDensityEval : ∀ᶠ n : ℕ in atTop, f (xEval n) = derivWithin F S (xEval n))
    (K : ℝ → ℝ) (hKNonneg : ∀ u : ℝ, 0 ≤ K u)
    (hKCont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKSupport : closure (Function.support K) = Set.Icc (-1 : ℝ) 1),
    let r := lpDensityBasis p
    let e := lpDensitySlopeVector p
    let A := fun n : ℕ => lpDensityA p S K (f (xEval n)) (xEval n) (h n)
    let B := fun n : ℕ => lpDensityB p S K (f (xEval n)) (xEval n) (h n)
    let v := fun n : ℕ => dotProduct e ((A n)⁻¹.mulVec ((B n).mulVec ((A n)⁻¹.mulVec e)))
    let rescale := fun (n : ℕ) (s : ℝ) => (s - xEval n) / h n
    let lam := fun (n : ℕ) (y : ℝ) (j : Fin (p + 1)) =>
      ∫ s : ℝ, (h n)⁻¹ * r (rescale n s) j * K (rescale n s) *
        ((if y ≤ s then (1 : ℝ) else 0) - F s) ∂ν
    let psi := fun (n : ℕ) (y : ℝ) => dotProduct e ((A n)⁻¹.mulVec (lam n y))
    IsBigO atTop
      (fun n : ℕ => (∫ y : ℝ, psi n y ^ 2 ∂ν) - h n * v n)
      (fun n : ℕ => h n ^ 2) := by
  /- @proof-region region.target-node.session.934fa8a4fb2c21a8 begin -/
  intro ν hProb hAC S hSupport hInterval F f hCDF xLimit hxLimit p hp
    hSmooth hDensityAt hDensityPos h xEval hhPos hhZero hRegime hEvalMem
    hDensityEval K hKNonneg hKCont hKSupport r e A B v rescale lam psi
  obtain ⟨-, d, b, lo, hi, g, hdb, hJsub, hJ0, hlohi, hIS, hxI, hgcont,
    hgderiv, ⟨G, hG⟩, hνI, hwindow, hfn, -, -, -, -, ⟨C, hC, happrox⟩,
    -, -, hchange⟩ := local_window_calculus_473f0547 ν hAC S hSupport hInterval
      F f hCDF xLimit hxLimit p hp hSmooth hDensityAt hDensityPos h xEval
      hhPos hhZero hRegime hEvalMem hDensityEval
  let J := Set.Icc d b
  let I := Set.Icc lo hi
  let fn := fun n : ℕ => f (xEval n)
  let T := fun (n : ℕ) (u : ℝ) => xEval n + h n * u
  let M := lpDensityA p J K 1 0 1
  let Γ := lpDensityB p J K 1 0 1
  let ℓ := fun u : ℝ => dotProduct e (M⁻¹.mulVec (r u)) * K u
  let κ := ∫ u in J, ∫ w in J, min u w * ℓ u * ℓ w
  have hd : -1 ≤ d := (hJsub (show d ∈ J from ⟨le_rfl, hdb.le⟩)).1
  have hb : b ≤ 1 := (hJsub (show b ∈ J from ⟨hdb.le, le_rfl⟩)).2
  have hmom := slope_window_moments_e3e959d2 p hp d b hd hdb hb K hKNonneg hKCont hKSupport
  change M.PosDef ∧ M.det ≠ 0 ∧ (∫ u in J, ℓ u) = 0 ∧
    (∫ u in J, u * ℓ u) = 1 ∧
    dotProduct e (M⁻¹.mulVec (Γ.mulVec (M⁻¹.mulVec e))) = κ ∧ 0 < κ at hmom
  obtain ⟨hMpos, hMdet, hℓzero, hℓone, hκ, hκpos⟩ := hmom
  have hKzero (u : ℝ) (hu : u ∉ Set.Icc (-1 : ℝ) 1) : K u = 0 := by
    by_contra hn
    exact hu (hKSupport ▸ subset_closure (show u ∈ Function.support K from hn))
  have hFu : ∀ t : ℝ, F t ≤ 1 := by
    intro t
    rw [hCDF]
    exact cdf_le_one ν t
  have hFl : ∀ t : ℝ, 0 ≤ F t := by
    intro t
    rw [hCDF]
    exact cdf_nonneg ν t
  have hregJ : lpDensityRegion J 0 1 = J := by
    ext u
    change (0 + 1 * u ∈ J) ↔ u ∈ J
    simp
  have hrestrict (n : ℕ)
      (hn : J = Set.Icc (-1 : ℝ) 1 ∩ lpDensityRegion S (xEval n) (h n))
      (H : ℝ → ℝ) (hH : ∀ u ∉ Set.Icc (-1 : ℝ) 1, H u = 0) :
      (∫ u in lpDensityRegion S (xEval n) (h n), H u) = ∫ u in J, H u := by
    classical
    calc
      _ = ∫ u in lpDensityRegion S (xEval n) (h n), (Set.Icc (-1 : ℝ) 1).indicator H u := by
        apply integral_congr_ae
        filter_upwards [] with u
        by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
        · simp [Set.indicator_of_mem hu]
        · simp [Set.indicator_of_notMem hu, hH u hu]
      _ = _ := by
        rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc, ← hn]
  have hmat (n : ℕ)
      (hn : J = Set.Icc (-1 : ℝ) 1 ∩ lpDensityRegion S (xEval n) (h n)) :
      A n = fn n • M ∧ B n = fn n ^ 3 • Γ := by
    constructor
    · ext i j
      change fn n * (∫ u in lpDensityRegion S (xEval n) (h n), r u i * r u j * K u) =
        fn n * (1 * (∫ u in lpDensityRegion J 0 1, r u i * r u j * K u))
      rw [one_mul, hregJ, hrestrict n hn]
      intro u hu
      simp [hKzero u hu]
    · ext i j
      change fn n ^ 3 * (∫ u in lpDensityRegion S (xEval n) (h n),
        ∫ w in lpDensityRegion S (xEval n) (h n), min u w * r u i * r w j * K u * K w) =
        fn n ^ 3 * (1 ^ 3 * (∫ u in lpDensityRegion J 0 1,
        ∫ w in lpDensityRegion J 0 1, min u w * r u i * r w j * K u * K w))
      rw [one_pow, one_mul, hregJ, hrestrict n hn]
      · congr 1
        apply integral_congr_ae
        filter_upwards [] with u
        apply hrestrict n hn
        intro w hw
        simp [hKzero w hw]
      · intro u hu
        simp [hKzero u hu]
  have hinv (n : ℕ) (hn : A n = fn n • M) (hf : fn n ≠ 0) :
      (A n)⁻¹ = (fn n)⁻¹ • M⁻¹ := by
    letI := invertibleOfNonzero hf
    rw [hn, Matrix.inv_smul M (fn n) (isUnit_iff_ne_zero.mpr hMdet), invOf_eq_inv]
  have hv (n : ℕ) (ha : (A n)⁻¹ = (fn n)⁻¹ • M⁻¹)
      (hb' : B n = fn n ^ 3 • Γ) (hf : fn n ≠ 0) : v n = fn n * κ := by
    dsimp only [v]
    rw [ha, hb']
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, hκ, smul_eq_mul]
    field_simp
  have hFmeas : Measurable F := by
    rw [hCDF]
    exact (monotone_cdf ν).measurable
  have hTcont (n : ℕ) : Continuous (T n) := by dsimp [T]; fun_prop
  have hrcont (j : Fin (p + 1)) : Continuous (fun u => r u j) := by
    dsimp [r, lpDensityBasis]
    fun_prop
  have hPcont : Continuous (fun u => dotProduct e (M⁻¹.mulVec (r u))) := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hKmeas : Measurable K := by
    classical
    have hpiece : Measurable ((Set.Icc (-1 : ℝ) 1).piecewise K (fun _ => 0)) :=
      hKCont.measurable_piecewise continuous_const.continuousOn measurableSet_Icc
    convert hpiece using 1
    ext u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · simp [Set.piecewise, hu]
    · simp [Set.piecewise, hu, hKzero u hu]
  have hqmeas (z : ℝ) : Measurable (fun s : ℝ => (if z ≤ s then (1 : ℝ) else 0) - F s) :=
    (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const).sub hFmeas
  have hqbound (z s : ℝ) : |(if z ≤ s then (1 : ℝ) else 0) - F s| ≤ 1 := by
    have hl := hFl s
    have hu := hFu s
    split <;> exact abs_le.mpr (by constructor <;> linarith)
  have hbounded (P : ℝ → ℝ) (hP : Continuous P) : ∃ L : ℝ, 0 ≤ L ∧ ∀ u, |P u * K u| ≤ L := by
    obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hP.continuousOn.mul hKCont)
    refine ⟨max L 0, le_max_right _ _, fun u => ?_⟩
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · exact (by simpa only [Real.norm_eq_abs] using hL u hu : |P u * K u| ≤ L).trans (le_max_left _ _)
    · simp [hKzero u hu]
  have hℓcont : ContinuousOn ℓ J := hPcont.continuousOn.mul (hKCont.mono hJsub)
  obtain ⟨L, hL, hℓbound⟩ := hbounded _ hPcont
  change ∀ u, |ℓ u| ≤ L at hℓbound
  let m := fun (n : ℕ) (u : ℝ) => (fn n)⁻¹ * ℓ u * g (T n u)
  let q := fun (n : ℕ) (z u : ℝ) => (if z ≤ T n u then (1 : ℝ) else 0) - F (T n u)
  have hmc (n : ℕ) (hTI : (T n) '' J ⊆ I) : ContinuousOn (m n) J :=
    (continuous_const.continuousOn.mul hℓcont).mul
      (hgcont.comp (hTcont n).continuousOn fun u hu => hTI ⟨u, hu, rfl⟩)
  have hψ (n : ℕ) (ha : (A n)⁻¹ = (fn n)⁻¹ • M⁻¹)
      (hc : ∀ H : ℝ → ℝ, Measurable H → (∃ L' : ℝ, ∀ u, |H u| ≤ L') →
        Function.support H ⊆ Set.Icc (-1 : ℝ) 1 →
        (∫ s, H (rescale n s) ∂ν) = h n * ∫ u in J, H u * g (T n u))
      (z : ℝ) : psi n z = ∫ u in J, m n u * q n z u := by
    let Q := fun s : ℝ => (if z ≤ s then (1 : ℝ) else 0) - F s
    let W := fun (j : Fin (p + 1)) (s : ℝ) =>
      (h n)⁻¹ * r (rescale n s) j * K (rescale n s) * Q s
    have hs : Measurable (rescale n) := by
      dsimp [rescale]
      fun_prop
    have hWi (j : Fin (p + 1)) : Integrable (W j) ν := by
      have hw : Measurable (W j) :=
        (((measurable_const.mul ((hrcont j).measurable.comp hs)).mul (hKmeas.comp hs))).mul (hqmeas z)
      obtain ⟨Lj, hLj, hj⟩ := hbounded _ (hrcont j)
      refine Integrable.of_bound hw.aestronglyMeasurable (|(h n)⁻¹| * Lj) ?_
      filter_upwards [] with s
      change ‖(h n)⁻¹ * r (rescale n s) j * K (rescale n s) * Q s‖ ≤ _
      rw [show (h n)⁻¹ * r (rescale n s) j * K (rescale n s) * Q s =
        (h n)⁻¹ * (r (rescale n s) j * K (rescale n s)) * Q s by ring]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc
        _ ≤ (|(h n)⁻¹| * Lj) * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_left (hj _) (abs_nonneg _)) (hqbound z s)
          (abs_nonneg _) (mul_nonneg (abs_nonneg _) hLj)
        _ = _ := mul_one _
    have hpull : dotProduct e (M⁻¹.mulVec (lam n z)) =
        ∫ s, dotProduct e (M⁻¹.mulVec (fun j => W j s)) ∂ν := by
      have hrow (i : Fin (p + 1)) :
          (M⁻¹.mulVec (lam n z)) i = ∫ s, (M⁻¹.mulVec (fun j => W j s)) i ∂ν := by
        change (∑ j, M⁻¹ i j * (∫ s, W j s ∂ν)) = ∫ s, ∑ j, M⁻¹ i j * W j s ∂ν
        rw [integral_finset_sum _ (fun j _ => (hWi j).const_mul _)]
        simp only [integral_const_mul]
      change (∑ i, e i * (M⁻¹.mulVec (lam n z)) i) =
        ∫ s, ∑ i, e i * (M⁻¹.mulVec (fun j => W j s)) i ∂ν
      have hrowi (i : Fin (p + 1)) : Integrable (fun s => (M⁻¹.mulVec (fun j => W j s)) i) ν := by
        change Integrable (fun s => ∑ j, M⁻¹ i j * W j s) ν
        exact integrable_finset_sum Finset.univ (fun j _ => (hWi j).const_mul (M⁻¹ i j))
      rw [integral_finset_sum _ (fun i _ => (hrowi i).const_mul _)]
      simp only [hrow, integral_const_mul]
    let H := fun u : ℝ => ℓ u * q n z u
    have hHmeas : Measurable H := (hPcont.measurable.mul hKmeas).mul ((hqmeas z).comp (hTcont n).measurable)
    have hHbound : ∃ L' : ℝ, ∀ u, |H u| ≤ L' := by
      refine ⟨L, fun u => ?_⟩
      calc
        |H u| = |ℓ u| * |q n z u| := abs_mul ..
        _ ≤ L * 1 := mul_le_mul (hℓbound u) (hqbound z _) (abs_nonneg _) hL
        _ = L := mul_one _
    have hHsupport : Function.support H ⊆ Set.Icc (-1 : ℝ) 1 := by
      intro u hu
      by_contra hout
      exact hu (by simp [H, ℓ, hKzero u hout])
    have hTinv (s : ℝ) : T n (rescale n s) = s := by
      dsimp [T, rescale]
      field_simp [ne_of_gt (hhPos n)]
      <;> ring
    have hpoint (s : ℝ) :
        dotProduct e (M⁻¹.mulVec (fun j => W j s)) = (h n)⁻¹ * H (rescale n s) := by
      have hvec : (fun j => W j s) = ((h n)⁻¹ * K (rescale n s) * Q s) • r (rescale n s) := by
        funext j
        change (h n)⁻¹ * _ * _ * _ = ((h n)⁻¹ * _ * _) * _
        ring
      rw [hvec, Matrix.mulVec_smul, dotProduct_smul]
      simp only [smul_eq_mul, H, ℓ, q, hTinv, Q]
      ring
    calc
      psi n z = (fn n)⁻¹ * dotProduct e (M⁻¹.mulVec (lam n z)) := by
        dsimp only [psi]
        rw [ha, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      _ = (fn n)⁻¹ * ((h n)⁻¹ * ∫ s, H (rescale n s) ∂ν) := by
        rw [hpull]
        simp_rw [hpoint, integral_const_mul]
      _ = (fn n)⁻¹ * ∫ u in J, H u * g (T n u) := by
        rw [hc H hHmeas hHbound hHsupport, ← mul_assoc ((h n)⁻¹), inv_mul_cancel₀ (ne_of_gt (hhPos n)), one_mul]
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with u
        dsimp only [H, m]
        ring
  let μ := (volume : Measure ℝ).restrict J
  haveI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure ℝ).restrict J) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have hminT (n : ℕ) (u w : ℝ) : min (T n u) (T n w) = T n (min u w) := by
    rcases le_total u w with huw | hwu
    · rw [min_eq_left huw, min_eq_left]
      exact add_le_add_right (mul_le_mul_of_nonneg_left huw (hhPos n).le) _
    · rw [min_eq_right hwu, min_eq_right]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hwu (hhPos n).le) _
  let W := fun (n : ℕ) (u w : ℝ) => F (T n (min u w)) - F (T n u) * F (T n w)
  have hcov (n : ℕ) (hm : ContinuousOn (m n) J)
      (hψn : ∀ z, psi n z = ∫ u in J, m n u * q n z u) :
      (∫ z, psi n z ^ 2 ∂ν) = ∫ u in J, ∫ w in J, m n u * m n w * W n u w := by
    classical
    let m' := J.piecewise (m n) (fun _ => 0)
    have heq : Set.EqOn m' (m n) J := by
      intro u hu
      simp [m', Set.piecewise, hu]
    have hm' : Measurable m' := hm.measurable_piecewise continuous_const.continuousOn measurableSet_Icc
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := d) (b := b)).exists_bound_of_continuousOn hm
    have hbnd : ∃ D : ℝ, 0 ≤ D ∧ ∀ u, |m' u| ≤ D := by
      refine ⟨max D 0, le_max_right _ _, fun u => ?_⟩
      by_cases hu : u ∈ J
      · rw [heq hu, ← Real.norm_eq_abs]
        exact (hD u hu).trans (le_max_left _ _)
      · simp [m', Set.piecewise, hu]
    have hcov' := bounded_weighted_cdf_covariance_231d47b7 μ ν m' (T n) hm'
      (hTcont n).measurable hbnd
    have hrep (z : ℝ) : psi n z = ∫ u, m' u * q n z u ∂μ := by
      rw [hψn z]
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      change m n u * q n z u = m' u * q n z u
      rw [heq hu]
    simp_rw [hrep]
    dsimp only [q]
    rw [hCDF]
    refine hcov'.trans ?_
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    apply setIntegral_congr_fun measurableSet_Icc
    intro w hw
    change m' u * m' w * (cdf ν (min (T n u) (T n w)) - cdf ν (T n u) * cdf ν (T n w)) =
      m n u * m n w * W n u w
    rw [heq hu, heq hw, hminT]
    simp only [W, hCDF]
  let η := f xLimit / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hlow : ∀ᶠ n in atTop, η < fn n := hfn.eventually_const_lt (by dsimp [η]; linarith)
  have hhsmall : ∀ᶠ n in atTop, h n ≤ 1 :=
    (hhZero.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).mono fun _ hn => hn.le
  have hG0 : 0 ≤ G := (hG _ hxI).1.trans (hG _ hxI).2
  let U := μ.real Set.univ
  have hU : 0 ≤ U := by dsimp [U, Measure.real]; positivity
  let D := η⁻¹ * L * C
  let P := L + D
  let V := G + C
  let R := D + L * V
  let E := P * P * C + G * (D * (P + L))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP : 0 ≤ P := add_nonneg hL hD
  have hV : 0 ≤ V := add_nonneg hG0 hC
  have hR : 0 ≤ R := add_nonneg hD (mul_nonneg hL hV)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hnormInt (H : ℝ → ℝ) (c : ℝ) (hH : ∀ u ∈ J, |H u| ≤ c) :
      |∫ u, H u ∂μ| ≤ c * U := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := J) measurableSet_Icc] with u hu
    simpa only [Real.norm_eq_abs] using hH u hu
  have hnormDouble (H : ℝ → ℝ → ℝ) (c : ℝ) (hH : ∀ u ∈ J, ∀ w ∈ J, |H u w| ≤ c) :
      |∫ u, ∫ w, H u w ∂μ ∂μ| ≤ c * U * U :=
    hnormInt _ _ (fun u hu => hnormInt _ _ (hH u hu))
  have huAbs (u : ℝ) (hu : u ∈ J) : |u| ≤ 1 := abs_le.mpr (hJsub hu)
  have hminJ {u w : ℝ} (hu : u ∈ J) (hw : w ∈ J) : min u w ∈ J := by
    rcases le_total u w with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  apply IsBigO.of_bound (2 * (D * U)^2 + (R * U)^2 + E * U * U)
  filter_upwards [hwindow, hchange, happrox, hlow, hhsmall] with n hn hnchange hnapprox hnlow hnsmall
  have hh := hhPos n
  have hfnPos : 0 < fn n := hη.trans hnlow
  have hfnNe := ne_of_gt hfnPos
  have hTI : T n '' J ⊆ I := hn.2.1
  have hnG : fn n ≤ G := by
    have hx : T n 0 ∈ I := hTI ⟨0, hJ0, rfl⟩
    have he : T n 0 = xEval n := by simp [T]
    rw [he] at hx
    exact (show g (xEval n) = fn n from hn.2.2) ▸ (hG _ hx).2
  obtain ⟨ha, hb'⟩ := hmat n hn.1
  have hainv := hinv n ha hfnNe
  have hvar := hcov n (hmc n hTI) (hψ n hainv hnchange)
  have hvn := hv n hainv hb' hfnNe
  let F₀ := F (xEval n)
  let Δ := fun u => F (T n u) - F₀
  have hF₀ : |F₀| ≤ 1 := by
    rw [abs_of_nonneg (hFl _)]
    exact hFu _
  have hΔ (u : ℝ) (hu : u ∈ J) : |Δ u| ≤ V * h n := by
    have hlin : |h n * fn n * u| ≤ G * h n := by
      simp only [abs_mul, abs_of_pos hh, abs_of_pos hfnPos]
      calc
        h n * fn n * |u| ≤ (h n * G) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnG hh.le) (huAbs u hu)
            (abs_nonneg _) (mul_nonneg hh.le hG0)
        _ = _ := by ring
    have hrem : |Δ u - h n * fn n * u| ≤ C * h n ^ 2 := (hnapprox u hu).2
    have hsquare : h n ^ 2 ≤ h n := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hnsmall)]
    calc
      |Δ u| = |(Δ u - h n * fn n * u) + h n * fn n * u| := by congr 1; ring
      _ ≤ |Δ u - h n * fn n * u| + |h n * fn n * u| := abs_add_le ..
      _ ≤ C * h n ^ 2 + G * h n := add_le_add hrem hlin
      _ ≤ V * h n := by dsimp [V]; nlinarith [mul_le_mul_of_nonneg_left hsquare hC]
  have hmm (u : ℝ) (hu : u ∈ J) : |m n u - ℓ u| ≤ D * h n := by
    rw [show m n u - ℓ u = (fn n)⁻¹ * ℓ u * (g (T n u) - fn n) by
      dsimp only [m]
      field_simp [hfnNe]
      <;> ring]
    simp only [abs_mul, abs_of_pos (inv_pos.mpr hfnPos)]
    have hi : (fn n)⁻¹ ≤ η⁻¹ := by
      exact (inv_le_inv₀ hfnPos hη).mpr hnlow.le
    calc
      _ ≤ (η⁻¹ * L) * (C * h n) :=
        mul_le_mul (mul_le_mul hi (hℓbound u) (abs_nonneg _) (inv_nonneg.mpr hη.le))
          (hnapprox u hu).1 (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr hη.le) hL)
      _ = _ := by dsimp only [D]; ring
  have hmabs (u : ℝ) (hu : u ∈ J) : |m n u| ≤ P := by
    calc
      |m n u| = |(m n u - ℓ u) + ℓ u| := by congr 1; ring
      _ ≤ |m n u - ℓ u| + |ℓ u| := abs_add_le ..
      _ ≤ D * h n + L := add_le_add (hmm u hu) (hℓbound u)
      _ ≤ P := by dsimp [P]; nlinarith [mul_le_mul_of_nonneg_left hnsmall hD]
  let a := fun u => m n u * F (T n u)
  let Z := ∫ u, m n u ∂μ
  let Q := ∫ u, a u ∂μ
  have hae : ∀ᵐ u ∂μ, u ∈ J := ae_restrict_mem measurableSet_Icc
  have hm_ae := (hmc n hTI).aestronglyMeasurable (μ := (volume : Measure ℝ)) measurableSet_Icc
  have hℓi : Integrable ℓ μ := Integrable.of_bound
    (hPcont.measurable.mul hKmeas).aestronglyMeasurable L
    (Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hℓbound u)
  have hmi : Integrable (m n) μ := Integrable.of_bound hm_ae P (by
    filter_upwards [hae] with u hu
    simpa only [Real.norm_eq_abs] using hmabs u hu)
  have hFabs (u : ℝ) : |F (T n u)| ≤ 1 := by
    rw [abs_of_nonneg (hFl _)]
    exact hFu _
  have hai : Integrable a μ := Integrable.of_bound
    (hm_ae.mul (hFmeas.comp (hTcont n).measurable).aestronglyMeasurable) P (by
      filter_upwards [hae] with u hu
      change ‖m n u * F (T n u)‖ ≤ P
      rw [Real.norm_eq_abs, abs_mul, ← mul_one P]
      exact mul_le_mul (hmabs u hu) (hFabs u) (abs_nonneg _) hP)
  have hZ : |Z| ≤ D * U * h n := by
    have he : (∫ u, m n u - ℓ u ∂μ) = Z := by rw [integral_sub hmi hℓi, hℓzero, sub_zero]
    rw [← he]
    calc
      _ ≤ (D * h n) * U := hnormInt _ _ hmm
      _ = _ := by ring
  have hQ : |Q| ≤ R * U * h n := by
    have he : (∫ u, a u - F₀ * ℓ u ∂μ) = Q := by
      rw [integral_sub hai (hℓi.const_mul F₀), integral_const_mul, hℓzero, mul_zero, sub_zero]
    rw [← he]
    calc
      _ ≤ (R * h n) * U := by
        apply hnormInt
        intro u hu
        change |a u - F₀ * ℓ u| ≤ _
        rw [show a u - F₀ * ℓ u = (m n u - ℓ u) * F (T n u) + ℓ u * Δ u by
          dsimp only [a, Δ]; ring]
        calc
          _ ≤ |(m n u - ℓ u) * F (T n u)| + |ℓ u * Δ u| := abs_add_le ..
          _ ≤ (D * h n) * 1 + L * (V * h n) := by
            simp only [abs_mul]
            exact add_le_add (mul_le_mul (hmm u hu) (hFabs u) (abs_nonneg _) (mul_nonneg hD hh.le))
              (mul_le_mul (hℓbound u) (hΔ u hu) (abs_nonneg _) hL)
          _ = _ := by dsimp only [R]; ring
      _ = _ := by ring
  let X := fun u w => m n u * m n w * Δ (min u w)
  let Y := fun u w => min u w * ℓ u * ℓ w
  have hXerr (u : ℝ) (hu : u ∈ J) (w : ℝ) (hw : w ∈ J) :
      |X u w - h n * fn n * Y u w| ≤ E * h n ^ 2 := by
    let t := min u w
    have ht : t ∈ J := hminJ hu hw
    have hpairs : |m n u * m n w - ℓ u * ℓ w| ≤ (D * (P + L)) * h n := by
      rw [show m n u * m n w - ℓ u * ℓ w =
        (m n u - ℓ u) * m n w + ℓ u * (m n w - ℓ w) by ring]
      calc
        _ ≤ |(m n u - ℓ u) * m n w| + |ℓ u * (m n w - ℓ w)| := abs_add_le ..
        _ ≤ (D * h n) * P + L * (D * h n) := by
          simp only [abs_mul]
          exact add_le_add (mul_le_mul (hmm u hu) (hmabs w hw) (abs_nonneg _) (mul_nonneg hD hh.le))
            (mul_le_mul (hℓbound u) (hmm w hw) (abs_nonneg _) hL)
        _ = _ := by ring
    rw [show X u w - h n * fn n * Y u w =
      m n u * m n w * (Δ t - h n * fn n * t) +
        h n * fn n * t * (m n u * m n w - ℓ u * ℓ w) by dsimp only [X, Y, t]; ring]
    calc
      _ ≤ |m n u * m n w * (Δ t - h n * fn n * t)| +
          |h n * fn n * t * (m n u * m n w - ℓ u * ℓ w)| := abs_add_le ..
      _ ≤ P * P * (C * h n ^ 2) + h n * G * 1 * ((D * (P + L)) * h n) := by
        simp only [abs_mul, abs_of_pos hh, abs_of_pos hfnPos]
        exact add_le_add
          (mul_le_mul (mul_le_mul (hmabs u hu) (hmabs w hw) (abs_nonneg _) hP)
            (hnapprox t ht).2 (abs_nonneg _) (mul_nonneg hP hP))
          (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hnG hh.le) (huAbs t ht)
            (abs_nonneg _) (mul_nonneg hh.le hG0)) hpairs (abs_nonneg _)
            (mul_nonneg (mul_nonneg hh.le hG0) zero_le_one))
      _ = _ := by dsimp only [E]; ring
  classical
  let m' := J.piecewise (m n) (fun _ => 0)
  have hm'eq (u : ℝ) (hu : u ∈ J) : m' u = m n u := by simp [m', Set.piecewise, hu]
  have hm'meas : Measurable m' := (hmc n hTI).measurable_piecewise continuous_const.continuousOn measurableSet_Icc
  have hℓmeas : Measurable ℓ := hPcont.measurable.mul hKmeas
  have hΔmeas : Measurable Δ := (hFmeas.comp (hTcont n).measurable).sub measurable_const
  let X' := fun u w => m' u * m' w * Δ (min u w)
  have hXm : Measurable (Function.uncurry X') :=
    ((hm'meas.comp measurable_fst).mul (hm'meas.comp measurable_snd)).mul
      (hΔmeas.comp (measurable_fst.min measurable_snd))
  have hYm : Measurable (Function.uncurry Y) :=
    ((measurable_fst.min measurable_snd).mul (hℓmeas.comp measurable_fst)).mul
      (hℓmeas.comp measurable_snd)
  have hXnorm (u : ℝ) (hu : u ∈ J) (w : ℝ) (hw : w ∈ J) :
      |X u w| ≤ P * P * (V * h n) := by
    dsimp only [X]
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul (hmabs u hu) (hmabs w hw) (abs_nonneg _) hP)
      (hΔ _ (hminJ hu hw)) (abs_nonneg _) (mul_nonneg hP hP)
  have hYnorm (u : ℝ) (hu : u ∈ J) (w : ℝ) (hw : w ∈ J) : |Y u w| ≤ 1 * L * L := by
    dsimp only [Y]
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul (huAbs _ (hminJ hu hw)) (hℓbound u) (abs_nonneg _) zero_le_one)
      (hℓbound w) (abs_nonneg _) (mul_nonneg zero_le_one hL)
  have hX'eq (u : ℝ) (hu : u ∈ J) : (∫ w, X' u w ∂μ) = ∫ w, X u w ∂μ := by
    apply integral_congr_ae
    filter_upwards [hae] with w hw
    simp only [X', X, hm'eq u hu, hm'eq w hw]
  have hXinner (u : ℝ) (hu : u ∈ J) : Integrable (X u) μ := by
    have he : X' u =ᶠ[ae μ] X u := by
      filter_upwards [hae] with w hw
      simp only [X', X, hm'eq u hu, hm'eq w hw]
    refine (Integrable.of_bound (μ := μ) (f := X' u) ?_ (P * P * (V * h n)) ?_).congr he
    · exact ((hXm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    · filter_upwards [hae] with w hw
      simpa only [Real.norm_eq_abs, X', hm'eq u hu, hm'eq w hw] using hXnorm u hu w hw
  have hYinner (u : ℝ) (hu : u ∈ J) : Integrable (Y u) μ := by
    refine Integrable.of_bound ((hYm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (1 * L * L) ?_
    filter_upwards [hae] with w hw
    simpa only [Real.norm_eq_abs] using hYnorm u hu w hw
  have hXouter : Integrable (fun u => ∫ w, X u w ∂μ) μ := by
    have hmX : AEStronglyMeasurable (fun u => ∫ w, X u w ∂μ) μ := by
      apply (hXm.stronglyMeasurable.integral_prod_right (ν := μ)).aestronglyMeasurable.congr
      filter_upwards [hae] with u hu
      exact hX'eq u hu
    refine Integrable.of_bound hmX ((P * P * (V * h n)) * U) ?_
    filter_upwards [hae] with u hu
    rw [Real.norm_eq_abs]
    exact hnormInt _ _ (hXnorm u hu)
  have hYouter : Integrable (fun u => ∫ w, Y u w ∂μ) μ := by
    apply Integrable.of_bound (hYm.stronglyMeasurable.integral_prod_right (ν := μ)).aestronglyMeasurable
      ((1 * L * L) * U)
    filter_upwards [hae] with u hu
    rw [Real.norm_eq_abs]
    exact hnormInt _ _ (hYnorm u hu)
  have hsplit : (∫ z, psi n z ^ 2 ∂ν) = (∫ u, ∫ w, X u w ∂μ ∂μ) + (F₀ * Z ^ 2 - Q ^ 2) := by
    rw [hvar]
    change (∫ u, ∫ w, m n u * m n w * W n u w ∂μ ∂μ) = _
    have hinner : (fun u => ∫ w, m n u * m n w * W n u w ∂μ) =ᶠ[ae μ]
        (fun u => (∫ w, X u w ∂μ) + (F₀ * Z * m n u - Q * a u)) := by
      filter_upwards [hae] with u hu
      calc
        _ = ∫ w, X u w + ((F₀ * m n u) * m n w - a u * a w) ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with w
          dsimp only [X, Δ, W, a]
          ring
        _ = _ := by
          have hi : Integrable (fun w => F₀ * m n u * m n w - a u * a w) μ :=
            (hmi.const_mul (F₀ * m n u)).sub (hai.const_mul (a u))
          rw [integral_add (hXinner u hu) hi,
            integral_sub (hmi.const_mul (F₀ * m n u)) (hai.const_mul (a u))]
          simp only [integral_const_mul]
          change _ + (F₀ * m n u * Z - a u * Q) = _
          ring
    have hi : Integrable (fun u => F₀ * Z * m n u - Q * a u) μ :=
      (hmi.const_mul (F₀ * Z)).sub (hai.const_mul Q)
    rw [integral_congr_ae hinner, integral_add hXouter hi,
      integral_sub (hmi.const_mul (F₀ * Z)) (hai.const_mul Q)]
    simp only [integral_const_mul]
    change _ + (F₀ * Z * Z - Q * Q) = _
    ring
  have hdiff : (∫ u, ∫ w, X u w - h n * fn n * Y u w ∂μ ∂μ) =
      (∫ u, ∫ w, X u w ∂μ ∂μ) - h n * fn n * κ := by
    have he : (fun u => ∫ w, X u w - h n * fn n * Y u w ∂μ) =ᶠ[ae μ]
        (fun u => (∫ w, X u w ∂μ) - (h n * fn n) * ∫ w, Y u w ∂μ) := by
      filter_upwards [hae] with u hu
      rw [integral_sub (hXinner u hu) ((hYinner u hu).const_mul _), integral_const_mul]
    rw [integral_congr_ae he, integral_sub hXouter (hYouter.const_mul (h n * fn n)), integral_const_mul]
  have hZsq : Z ^ 2 ≤ (D * U * h n)^2 :=
    sq_le_sq.mpr (hZ.trans (le_abs_self _))
  have hQsq : Q ^ 2 ≤ (R * U * h n)^2 :=
    sq_le_sq.mpr (hQ.trans (le_abs_self _))
  have hconstant : |F₀ * Z ^ 2 - Q ^ 2| ≤ (D * U * h n)^2 + (R * U * h n)^2 := by
    calc
      _ ≤ |F₀ * Z ^ 2| + |Q ^ 2| := abs_sub ..
      _ = |F₀| * Z ^ 2 + Q ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg Z), abs_of_nonneg (sq_nonneg Q)]
      _ ≤ _ := add_le_add ((mul_le_mul_of_nonneg_right hF₀ (sq_nonneg Z)).trans (by simpa using hZsq)) hQsq
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h n)), hvn, hsplit]
  rw [show (∫ u, ∫ w, X u w ∂μ ∂μ) + (F₀ * Z ^ 2 - Q ^ 2) - h n * (fn n * κ) =
      (∫ u, ∫ w, X u w - h n * fn n * Y u w ∂μ ∂μ) + (F₀ * Z ^ 2 - Q ^ 2) by rw [hdiff]; ring]
  calc
    _ ≤ |∫ u, ∫ w, X u w - h n * fn n * Y u w ∂μ ∂μ| + |F₀ * Z ^ 2 - Q ^ 2| := abs_add_le ..
    _ ≤ E * h n ^ 2 * U * U + ((D * U * h n)^2 + (R * U * h n)^2) :=
      add_le_add (hnormDouble _ _ hXerr) hconstant
    _ ≤ _ := by
      have he := sq_nonneg (D * U * h n)
      nlinarith only [he]
  /- @proof-region region.target-node.session.934fa8a4fb2c21a8 end -/

end Statlib.Imported
