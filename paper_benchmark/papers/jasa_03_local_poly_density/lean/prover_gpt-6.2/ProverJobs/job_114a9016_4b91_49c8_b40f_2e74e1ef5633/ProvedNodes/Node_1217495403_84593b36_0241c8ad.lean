import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Vocabulary
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Base
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.ProvedNodes.Node_1430196727_473f0547_b8ae7478
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.ProvedNodes.Node_3071177484_d5f00de8_178ef4d1

open Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

namespace Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

set_option autoImplicit false in
theorem edf_projection_remainder_84593b36 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hAC : ν ≪ (volume : Measure ℝ))
    (S : Set ℝ) (hSupport : S = ν.support) (hInterval : S.OrdConnected)
    (F f : ℝ → ℝ) (hCDF : F = fun t : ℝ => cdf ν t)
    (xLimit : ℝ) (hxLimit : xLimit ∈ S) (p : ℕ) (hp : 1 ≤ p)
    (hSmooth : ContDiffWithinAt ℝ (↑(p + 1) : WithTop ℕ∞) F S xLimit)
    (hDensityAt : f xLimit = derivWithin F S xLimit) (hDensityPos : 0 < f xLimit)
    (h xEval : ℕ → ℝ) (hhPos : ∀ n : ℕ, 0 < h n) (hhZero : Tendsto h atTop (𝓝 0))
    (hRate : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hRegime : lpDensityEvaluationRegime S h xEval xLimit)
    (hEvalMem : ∀ᶠ n : ℕ in atTop, xEval n ∈ S)
    (hDensityEval : ∀ᶠ n : ℕ in atTop, f (xEval n) = derivWithin F S (xEval n))
    (K : ℝ → ℝ) (hKMeas : Measurable K)
    (hKBound : ∃ M : ℝ, ∀ u : ℝ, |K u| ≤ M)
    (hKSupport : Function.support K ⊆ Set.Icc (-1 : ℝ) 1)
    (X : ℕ → Ω → ℝ) (hX : ∀ i : ℕ, Measurable (X i))
    (hIndep : iIndepFun X μ) (hLaw : ∀ i : ℕ, Measure.map (X i) μ = ν),
    let V := Fin (p + 1) → ℝ
    let r := lpDensityBasis p
    let uAt := fun (n : ℕ) (s : ℝ) => (s - xEval n) / h n
    let yAt := fun (n : ℕ) (u : ℝ) => xEval n + h n * u
    let w := fun (n : ℕ) (s : ℝ) => (K (uAt n s) / h n) • r (uAt n s)
    let q := fun (n : ℕ) (s y : ℝ) => ((if y ≤ s then (1 : ℝ) else 0) - F s) • w n s
    let lam := fun (n : ℕ) (y : ℝ) => ∫ s : ℝ, q n s y ∂ν
    let k := fun (n : ℕ) (s y : ℝ) => q n s y - lam n y
    let L := fun (n : ℕ) (ω : Ω) =>
      (1 / (n : ℝ)) • ∑ j : Fin n, lam n (X j.val ω)
    let D := fun (n : ℕ) (ω : Ω) =>
      (1 / (n : ℝ) ^ 2) • ∑ i : Fin n, (1 - F (X i.val ω)) • w n (X i.val ω)
    let R := fun (n : ℕ) (ω : Ω) =>
      (1 / (n : ℝ) ^ 2) • ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then k n (X i.val ω) (X j.val ω) else 0
    let normSq := fun v : V => ∑ j : Fin (p + 1), (v j) ^ 2
    let secondMoment := fun (T : ℕ → Ω → V) (n : ℕ) => ∫ ω : Ω, normSq (T n ω) ∂μ
    (∀ n : ℕ, 0 < n → ∀ ω : Ω,
      (1 / (n : ℝ)) • ∑ i : Fin n,
        (lpDensityEDF X n ω (X i.val ω) - F (X i.val ω)) • w n (X i.val ω) =
        D n ω + (1 - 1 / (n : ℝ)) • L n ω + R n ω) ∧
    (∀ n : ℕ, 0 < n → Measurable (lam n) ∧ Integrable (lam n) ν ∧
      (∫ y : ℝ, lam n y ∂ν) = 0) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, Real.sqrt (normSq (lam n y)) ≤ C) ∧
    (∃ (d b lo hi : ℝ) (g : ℝ → ℝ),
      let J := Set.Icc d b
      let I := Set.Icc lo hi
      d < b ∧ J ⊆ Set.Icc (-1 : ℝ) 1 ∧ (0 : ℝ) ∈ J ∧
      lo < hi ∧ I ⊆ S ∧ xLimit ∈ I ∧
      ContinuousOn g I ∧ Set.EqOn g (derivWithin F I) I ∧
      (∀ t : ℝ, t ∈ I → 0 ≤ g t) ∧
      ν.restrict I = (volume.restrict I).withDensity (fun t : ℝ => ENNReal.ofReal (g t)) ∧
      (xLimit ∈ interior S → J = Set.Icc (-1 : ℝ) 1) ∧
      (IsLeast S xLimit → ∀ c : ℝ, c ∈ Set.Ico (0 : ℝ) 1 →
        (∀ᶠ n : ℕ in atTop, xEval n = xLimit + c * h n) → J = Set.Icc (-c) 1) ∧
      (IsGreatest S xLimit → ∀ c : ℝ, c ∈ Set.Ico (0 : ℝ) 1 →
        (∀ᶠ n : ℕ in atTop, xEval n = xLimit - c * h n) → J = Set.Icc (-1 : ℝ) c) ∧
      (∀ᶠ n : ℕ in atTop,
        J = Set.Icc (-1 : ℝ) 1 ∩ lpDensityRegion S (xEval n) (h n) ∧
        yAt n '' J ⊆ I ∧
        ∀ y : ℝ, lam n y = ∫ u in J,
          (K u * g (yAt n u) * ((if y ≤ yAt n u then (1 : ℝ) else 0) - F (yAt n u))) • r u)) ∧
    (∀ n : ℕ, 0 < n →
      Integrable (fun ω : Ω => normSq (D n ω)) μ ∧
      Integrable (fun ω : Ω => normSq (L n ω)) μ ∧
      Integrable (fun ω : Ω => normSq (R n ω)) μ) ∧
    IsBigO atTop (secondMoment D) (fun n : ℕ => 1 / (n : ℝ) ^ 2) ∧
    IsBigO atTop (secondMoment L) (fun n : ℕ => 1 / (n : ℝ)) ∧
    IsBigO atTop (secondMoment R) (fun n : ℕ => 1 / ((n : ℝ) ^ 2 * h n)) ∧
    ((IsLeast S xLimit ∨ IsGreatest S xLimit) →
      IsBigO atTop (secondMoment R) (fun n : ℕ => 1 / (n : ℝ) ^ 2)) := by
  /- @proof-region region.target-node.session.5d2efa4fc9a507d3 begin -/
  classical
  intro Ω mΩ μ hμ ν hν hAC S hSupport hInterval F f hCDF xLimit hxLimit p hp
    hSmooth hDensityAt hDensityPos h xEval hhPos hhZero hRate hRegime hEvalMem
    hDensityEval K hKMeas hKBound hKSupport X hX hIndep hLaw
  intro V r uAt yAt w q lam k L D R normSq secondMoment
  obtain ⟨hxConv, d, b, lo, hi, g, hdb, hJsub, hJzero, hlohi, hIsub, hxI,
    hgCont, hgDeriv, ⟨G, hG⟩, hRestr, hWin, hfConv, hIntWin, hMinWin, hMaxWin,
    hDerivBound, hExpand, hTaylor, hEndpoint, hAffine⟩ :=
    local_window_calculus_473f0547 ν hAC S hSupport hInterval F f hCDF xLimit hxLimit
      p hp hSmooth hDensityAt hDensityPos h xEval hhPos hhZero hRegime hEvalMem hDensityEval
  have hGnonneg : 0 ≤ G := (hG xLimit hxI).1.trans (hG xLimit hxI).2
  obtain ⟨M, hM⟩ := hKBound
  have hM0 : 0 ≤ M := (abs_nonneg (K 0)).trans (hM 0)
  have hFmeas : Measurable F := by rw [hCDF]; exact (monotone_cdf ν).measurable
  have hF0 (s : ℝ) : 0 ≤ F s := by rw [hCDF]; exact cdf_nonneg ν s
  have hF1 (s : ℝ) : F s ≤ 1 := by rw [hCDF]; exact cdf_le_one ν s
  let δ : ℝ → ℝ → ℝ := fun s y => (if y ≤ s then 1 else 0) - F s
  have hδ (s y : ℝ) : |δ s y| ≤ 1 := by
    apply abs_le.mpr
    dsimp [δ]
    split <;> constructor <;> linarith [hF0 s, hF1 s]
  have hδm : Measurable (fun z : ℝ × ℝ => δ z.1 z.2) := by
    exact (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      measurable_const measurable_const).sub (hFmeas.comp measurable_fst)
  have hyM (n : ℕ) : Measurable (yAt n) := by
    change Measurable (fun u : ℝ => xEval n + h n * u)
    fun_prop
  have huM (n : ℕ) : Measurable (uAt n) := by
    change Measurable (fun s : ℝ => (s - xEval n) / h n)
    fun_prop
  have hyu (n : ℕ) (s : ℝ) : yAt n (uAt n s) = s := by
    change xEval n + h n * ((s - xEval n) / h n) = s
    field_simp [(hhPos n).ne'] <;> ring
  let A : (ℝ → ℝ) → Fin (p + 1) → ℝ → ℝ := fun B a u => K u * r u a * B u
  have hAm (B : ℝ → ℝ) (hB : Measurable B) (a : Fin (p + 1)) :
      Measurable (A B a) := by
    change Measurable (fun u : ℝ => K u * u ^ a.val * B u)
    exact (hKMeas.mul (measurable_id.pow_const _)).mul hB
  have hAs (B : ℝ → ℝ) (a : Fin (p + 1)) :
      Function.support (A B a) ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro u hu
    apply hKSupport
    intro hz
    exact hu (by simp [A, show K u = 0 from hz])
  have hr (a : Fin (p + 1)) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
      |r u a| ≤ 1 := by
    change |u ^ a.val| ≤ 1
    rw [abs_pow]
    simpa using (pow_le_pow_left₀ (abs_nonneg u) (abs_le.mpr hu) a.val)
  have hAb (B : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ u, |B u| ≤ C)
      (a : Fin (p + 1)) (u : ℝ) : |A B a u| ≤ M * C := by
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · simp only [A, abs_mul]
      calc
        |K u| * |r u a| * |B u| ≤ M * 1 * C := mul_le_mul (mul_le_mul (hM u) (hr a hu) (abs_nonneg _) hM0)
          (hB u) (abs_nonneg _) (by positivity)
        _ = M * C := by ring
    · have hz : A B a u = 0 := by by_contra hn; exact hu (hAs B a hn)
      simpa [hz] using mul_nonneg hM0 hC
  have hwM (n : ℕ) : Measurable (w n) := by
    apply measurable_pi_lambda
    intro a
    change Measurable (fun s => (K (uAt n s) / h n) * (uAt n s) ^ a.val)
    exact (((hKMeas.comp (huM n)).div measurable_const).mul ((huM n).pow_const _))
  have hwb (n : ℕ) (s : ℝ) (a : Fin (p + 1)) : |w n s a| ≤ M / h n := by
    have he : w n s a = A (fun _ => 1) a (uAt n s) / h n := by
      change K (uAt n s) / h n * r (uAt n s) a = (K (uAt n s) * r (uAt n s) a * 1) / h n
      ring
    rw [he, abs_div, abs_of_pos (hhPos n)]
    apply div_le_div_of_nonneg_right _ (hhPos n).le
    simpa using hAb (fun _ => 1) 1 (by norm_num) (by simp) a (uAt n s)
  have hqM (n : ℕ) : Measurable (fun z : ℝ × ℝ => q n z.1 z.2) :=
    hδm.smul ((hwM n).comp measurable_fst)
  have hqb (n : ℕ) (s y : ℝ) : ‖q n s y‖ ≤ M / h n := by
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hM0 (hhPos n).le)).mpr
    intro a
    change ‖δ s y * w n s a‖ ≤ M / h n
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |δ s y| * |w n s a| ≤ 1 * (M / h n) := mul_le_mul (hδ s y) (hwb n s a) (abs_nonneg _) (by norm_num)
      _ = M / h n := one_mul _
  have hqI (n : ℕ) (y : ℝ) : Integrable (fun s => q n s y) ν :=
    Integrable.of_bound ((hqM n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (M / h n) (Eventually.of_forall fun s => hqb n s y)
  have hlamM (n : ℕ) : Measurable (lam n) :=
    ((hqM n).stronglyMeasurable.integral_prod_left (μ := ν)).measurable
  have hlamCoord (n : ℕ) (y : ℝ) (a : Fin (p + 1)) :
      lam n y a = ∫ s, q n s y a ∂ν :=
    ((ContinuousLinearMap.proj (R := ℝ) a).integral_comp_comm (hqI n y)).symm
  have hlamB (n : ℕ) (y : ℝ) : ‖lam n y‖ ≤ M / h n := by
    simpa [lam, measureReal_univ_eq_one] using
      (norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall fun s => hqb n s y))
  have hlamI (n : ℕ) : Integrable (lam n) ν :=
    Integrable.of_bound (hlamM n).aestronglyMeasurable _ (Eventually.of_forall (hlamB n))
  let Bnd := fun s : ℝ => (Set.Iic s).indicator (fun _ => (1 : ℝ))
  have hBm (s : ℝ) : Measurable (Bnd s) :=
    measurable_const.indicator measurableSet_Iic
  have hBi (s : ℝ) : Integrable (Bnd s) ν :=
    Integrable.of_bound (hBm s).aestronglyMeasurable 1
      (Eventually.of_forall fun y => by by_cases hy : y ≤ s <;> simp [Bnd, Set.indicator, hy])
  have hBint (s : ℝ) : (∫ y, Bnd s y ∂ν) = F s := by
    rw [hCDF]
    change (∫ y, (Set.Iic s).indicator (fun _ => (1 : ℝ)) y ∂ν) = cdf ν s
    rw [cdf_eq_real, integral_indicator measurableSet_Iic, setIntegral_const]
    simp
  have hδi (s : ℝ) : Integrable (δ s) ν :=
    (hBi s).sub (integrable_const (F s))
  have hδzero (s : ℝ) : (∫ y, δ s y ∂ν) = 0 := by
    change (∫ y, Bnd s y - F s ∂ν) = 0
    rw [integral_sub (hBi s) (integrable_const _), hBint, integral_const]
    simp [measureReal_univ_eq_one]
  have hqzero (n : ℕ) (s : ℝ) : (∫ y, q n s y ∂ν) = 0 := by
    change (∫ y, δ s y • w n s ∂ν) = 0
    rw [integral_smul_const, hδzero, zero_smul]
  have hqProd (n : ℕ) : Integrable (fun z : ℝ × ℝ => q n z.1 z.2) (ν.prod ν) :=
    Integrable.of_bound (hqM n).aestronglyMeasurable _
      (Eventually.of_forall fun z => hqb n z.1 z.2)
  have hlamZero (n : ℕ) : (∫ y, lam n y ∂ν) = 0 := by
    change (∫ y, ∫ s, q n s y ∂ν ∂ν) = 0
    rw [← integral_prod_symm _ (hqProd n), integral_prod _ (hqProd n)]
    simp [hqzero]
  have hkM (n : ℕ) : Measurable (fun z : ℝ × ℝ => k n z.1 z.2) :=
    (hqM n).sub ((hlamM n).comp measurable_snd)
  have hkB (n : ℕ) (s y : ℝ) : ‖k n s y‖ ≤ 2 * (M / h n) := by
    change ‖q n s y - lam n y‖ ≤ _
    exact (norm_sub_le _ _).trans (by linarith [hqb n s y, hlamB n y])
  have hkZeroLeft (n : ℕ) (y : ℝ) : (∫ s, k n s y ∂ν) = 0 := by
    change (∫ s, q n s y - lam n y ∂ν) = 0
    rw [integral_sub (hqI n y) (integrable_const _), integral_const]
    simp [measureReal_univ_eq_one, ← show lam n y = ∫ s, q n s y ∂ν from rfl]
  have hkZeroRight (n : ℕ) (s : ℝ) : (∫ y, k n s y ∂ν) = 0 := by
    change (∫ y, q n s y - lam n y ∂ν) = 0
    have hI : Integrable (fun y => q n s y) ν :=
      Integrable.of_bound ((hqM n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        _ (Eventually.of_forall fun y => hqb n s y)
    rw [integral_sub hI (hlamI n), hqzero, hlamZero, sub_zero]
  let J := Set.Icc d b
  let ρ : Measure ℝ := volume.restrict J
  have hρ : ρ Set.univ = ENNReal.ofReal (b - d) := by
    rw [show ρ = volume.restrict J from rfl, Measure.restrict_apply_univ]
    exact Real.volume_Icc
  letI : IsFiniteMeasure ρ := ⟨by rw [hρ]; simp⟩
  have hρreal : ρ.real Set.univ = b - d := by
    rw [Measure.real_def, hρ, ENNReal.toReal_ofReal (sub_nonneg.mpr hdb.le)]
  have hwidth : b - d ≤ 2 := by
    have hd := (hJsub (show d ∈ J from ⟨le_rfl, hdb.le⟩)).1
    have hb := (hJsub (show b ∈ J from ⟨hdb.le, le_rfl⟩)).2
    linarith
  have hgm (n : ℕ) (hImg : yAt n '' J ⊆ Set.Icc lo hi) :
      AEStronglyMeasurable (fun u => g (yAt n u)) ρ := by
    have hcy : Continuous (yAt n) := by
      change Continuous (fun u : ℝ => xEval n + h n * u)
      fun_prop
    exact (hgCont.comp hcy.continuousOn (fun u hu => hImg ⟨u, hu, rfl⟩)).aestronglyMeasurable
      measurableSet_Icc
  have hWinIntegral (n : ℕ) (hImg : yAt n '' J ⊆ Set.Icc lo hi)
      (H : ℝ → ℝ) (hH : Measurable H) (C : ℝ) (hC : 0 ≤ C)
      (hbound : ∀ u ∈ J, |H u| ≤ C) :
      Integrable (fun u => H u * g (yAt n u)) ρ ∧
        |∫ u, H u * g (yAt n u) ∂ρ| ≤ 2 * C * G := by
    have hae : ∀ᵐ u ∂ρ, ‖H u * g (yAt n u)‖ ≤ C * G := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := J) measurableSet_Icc] with u hu
      have hg := hG (yAt n u) (hImg ⟨u, hu, rfl⟩)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg.1]
      exact mul_le_mul (hbound u hu) hg.2 hg.1 hC
    refine ⟨Integrable.of_bound (hH.aestronglyMeasurable.mul (hgm n hImg)) _ hae, ?_⟩
    calc
      |∫ u, H u * g (yAt n u) ∂ρ| ≤ C * G * ρ.real Set.univ :=
        by simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hae
      _ ≤ C * G * 2 := by rw [hρreal]; exact mul_le_mul_of_nonneg_left hwidth (mul_nonneg hC hGnonneg)
      _ = 2 * C * G := by ring
  have hProjection : ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      (lam n y = ∫ u in J, (K u * g (yAt n u) * δ (yAt n u) y) • r u) ∧
      ∀ a : Fin (p + 1), |lam n y a| ≤ 2 * M * G := by
    filter_upwards [hWin, hAffine] with n hn haff
    intro y
    let B : ℝ → ℝ := fun u => δ (yAt n u) y
    have hBm' : Measurable B := hδm.comp ((hyM n).prodMk measurable_const)
    have hcoord (a : Fin (p + 1)) : lam n y a = ∫ u, A B a u * g (yAt n u) ∂ρ := by
      rw [hlamCoord]
      have he (s : ℝ) : q n s y a = (h n)⁻¹ * A B a (uAt n s) := by
        change δ s y * (K (uAt n s) / h n * r (uAt n s) a) =
          (h n)⁻¹ * (K (uAt n s) * r (uAt n s) a * δ (yAt n (uAt n s)) y)
        rw [hyu]; ring
      simp_rw [he]
      rw [integral_const_mul, haff (A B a) (hAm B hBm' a)
        ⟨M * 1, fun u => hAb B 1 zero_le_one (fun u => hδ (yAt n u) y) a u⟩ (hAs B a)]
      change (h n)⁻¹ * (h n * ∫ u, A B a u * g (yAt n u) ∂ρ) = _
      rw [← mul_assoc, inv_mul_cancel₀ (hhPos n).ne', one_mul]
    have hB' (a : Fin (p + 1)) (u : ℝ) : |A B a u| ≤ M := by
      simpa using hAb B 1 zero_le_one (fun u => hδ (yAt n u) y) a u
    have hco (a : Fin (p + 1)) := hWinIntegral n hn.2.1 (A B a) (hAm B hBm' a) M hM0
      (fun u _ => hB' a u)
    refine ⟨?_, fun a => (hcoord a).symm ▸ (hco a).2⟩
    let v : ℝ → V := fun u => (K u * g (yAt n u) * δ (yAt n u) y) • r u
    have hv (u : ℝ) (a : Fin (p + 1)) : v u a = A B a u * g (yAt n u) := by
      change K u * g (yAt n u) * δ (yAt n u) y * r u a =
        K u * r u a * δ (yAt n u) y * g (yAt n u)
      ring
    have hvI : Integrable v ρ := by
      apply Integrable.of_bound
      · have hsm : AEStronglyMeasurable (fun u => K u * g (yAt n u) * B u) ρ :=
          (hKMeas.aestronglyMeasurable.mul (hgm n hn.2.1)).mul hBm'.aestronglyMeasurable
        have hrm : Measurable r := by
          apply measurable_pi_lambda
          intro a
          exact measurable_id.pow_const a.val
        exact hsm.smul hrm.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := J) measurableSet_Icc] with u hu
        apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM0 hGnonneg)).mpr
        intro a
        have hg := hG (yAt n u) (hn.2.1 ⟨u, hu, rfl⟩)
        rw [hv, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg.1]
        exact mul_le_mul (hB' a u) hg.2 hg.1 hM0
    change lam n y = ∫ u, v u ∂ρ
    funext a
    have he : (∫ u, v u ∂ρ) a = ∫ u, v u a ∂ρ :=
      ((ContinuousLinearMap.proj (R := ℝ) a).integral_comp_comm hvI).symm
    rw [hcoord a, he]
    exact integral_congr_ae (Eventually.of_forall fun u => (hv u a).symm)
  have hDecomp (n : ℕ) (hn : 0 < n) (ω : Ω) :
      (1 / (n : ℝ)) • ∑ i : Fin n,
        (lpDensityEDF X n ω (X i.val ω) - F (X i.val ω)) • w n (X i.val ω) =
      D n ω + (1 - 1 / (n : ℝ)) • L n ω + R n ω := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    funext a
    let x := fun i : Fin n => X i.val ω
    let Q := fun i j : Fin n => q n (x i) (x j) a
    let P := fun j : Fin n => lam n (x j) a
    let U := fun i j : Fin n => if i ≠ j then k n (x i) (x j) a else 0
    have hrow (i : Fin n) :
        (lpDensityEDF X n ω (x i) - F (x i)) * w n (x i) a =
          (1 / (n : ℝ)) * ∑ j : Fin n, Q i j := by
      have hi : (∑ j : Fin n, δ (x i) (x j)) =
          (∑ j : Fin n, if x j ≤ x i then (1 : ℝ) else 0) - (n : ℝ) * F (x i) := by
        simp [δ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      change ((1 / (n : ℝ)) * (∑ j : Fin n, if x j ≤ x i then (1 : ℝ) else 0) - _)
        * _ = (1 / (n : ℝ)) * ∑ j : Fin n, δ (x i) (x j) * w n (x i) a
      rw [← Finset.sum_mul, hi]
      field_simp [hn0]
    have hsplit (i j : Fin n) : Q i j =
        (if i = j then Q i j else 0) + (if i ≠ j then P j else 0) + U i j := by
      by_cases hij : i = j
      · simp [hij, U]
      · simp only [if_neg hij, if_pos hij, zero_add, U]
        change Q i j = P j + (Q i j - P j)
        ring
    have hP (i j : Fin n) : (if i ≠ j then P j else 0) = P j - (if i = j then P j else 0) := by
      by_cases hij : i = j <;> simp [hij]
    have hsum : (∑ i : Fin n, ∑ j : Fin n, Q i j) =
        (∑ i : Fin n, Q i i) + ((n : ℝ) * ∑ j : Fin n, P j) - (∑ j : Fin n, P j) +
        ∑ i : Fin n, ∑ j : Fin n, U i j := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, Q i j) = ∑ i : Fin n, ∑ j : Fin n,
            ((if i = j then Q i j else 0) + (if i ≠ j then P j else 0) + U i j) := by
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hsplit i j))
        _ = _ := by
          simp_rw [hP, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    have hdiag (i : Fin n) : Q i i = (1 - F (x i)) * w n (x i) a := by
      change ((if x i ≤ x i then (1 : ℝ) else 0) - F (x i)) * _ = _
      rw [if_pos le_rfl]
    simp only [D, L, R, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Finset.sum_apply', Pi.zero_apply, apply_ite (fun v : V => v a)]
    change (1 / (n : ℝ)) * (∑ i : Fin n,
      (lpDensityEDF X n ω (x i) - F (x i)) * w n (x i) a) =
      (1 / (n : ℝ) ^ 2) * (∑ i : Fin n, (1 - F (x i)) * w n (x i) a) +
      (1 - 1 / (n : ℝ)) * ((1 / (n : ℝ)) * ∑ j : Fin n, P j) +
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, U i j
    simp_rw [hrow, ← hdiag]
    rw [← Finset.mul_sum, hsum]
    field_simp [hn0]
    <;> ring
  have hIμ (H : Ω → ℝ) (hm : Measurable H) (C : ℝ) (hb : ∀ t, |H t| ≤ C) : Integrable H μ :=
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun t => by simpa using hb t)
  have hIν (H : ℝ → ℝ) (hm : Measurable H) (C : ℝ) (hb : ∀ t, |H t| ≤ C) : Integrable H ν :=
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun t => by simpa using hb t)
  have hSumBound (n : ℕ) (U : Fin n → ℝ) (C : ℝ)
      (hB : ∀ i, |U i| ≤ C) : |∑ i, U i| ≤ (n : ℝ) * C := by
    calc
      |∑ i, U i| ≤ ∑ i, |U i| := by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ U
      _ ≤ ∑ _i : Fin n, C := Finset.sum_le_sum fun i _ => hB i
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hNormIntegral (T : Ω → V) (C : ℝ) (hm : Measurable T)
      (hb : ∀ ω a, |T ω a| ≤ C) :
      Integrable (fun ω => normSq (T ω)) μ ∧
      (∫ ω, normSq (T ω) ∂μ) = ∑ a : Fin (p + 1), ∫ ω, (T ω a)^2 ∂μ := by
    have hsq (a : Fin (p + 1)) : Integrable (fun ω => (T ω a)^2) μ := by
      exact hIμ (fun ω => (T ω a)^2) (((measurable_pi_apply a).comp hm).pow_const 2) (C^2) (fun ω => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb ω a) 2)

    exact ⟨integrable_finset_sum _ (fun a _ => hsq a), integral_finset_sum _ (fun a _ => hsq a)⟩
  let E : ℕ → ℝ → V := fun n s => (1 - F s) • w n s
  have hEM (n : ℕ) : Measurable (E n) :=
    (measurable_const.sub hFmeas).smul (hwM n)
  have hEB (n : ℕ) (s : ℝ) (a : Fin (p + 1)) : |E n s a| ≤ M / h n := by
    change |(1 - F s) * w n s a| ≤ _
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hF1 s))]
    simpa using mul_le_mul (show 1 - F s ≤ 1 by linarith [hF0 s]) (hwb n s a)
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hlamAbs (n : ℕ) (y : ℝ) (a : Fin (p + 1)) : |lam n y a| ≤ M / h n :=
    (pi_norm_le_iff_of_nonneg (div_nonneg hM0 (hhPos n).le)).mp (hlamB n y) a
  have hkAbs (n : ℕ) (s y : ℝ) (a : Fin (p + 1)) : |k n s y a| ≤ 2 * (M / h n) :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (div_nonneg hM0 (hhPos n).le))).mp (hkB n s y) a
  have hScaled (n : ℕ) (c C : ℝ) (U : Fin n → Ω → V)
      (hm : ∀ i, Measurable (U i)) (hb : ∀ i ω a, |U i ω a| ≤ C) :
      let T : Ω → V := fun ω => c • ∑ i, U i ω
      Integrable (fun ω => normSq (T ω)) μ ∧
      (∫ ω, normSq (T ω) ∂μ) = ∑ a : Fin (p + 1), ∫ ω, (T ω a)^2 ∂μ := by
    dsimp only
    refine hNormIntegral (fun ω => c • ∑ i, U i ω) (|c| * ((n : ℝ) * C)) ?_ ?_
    · exact measurable_const.smul (Finset.measurable_sum _ (fun i _ => hm i))
    · intro ω a
      change |c * (∑ i, U i ω) a| ≤ _
      rw [abs_mul, Finset.sum_apply]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact hSumBound n (fun i => U i ω a) C (fun i => hb i ω a)
  have hDm (n : ℕ) := hScaled n (1 / (n : ℝ)^2) (M / h n)
    (fun i ω => E n (X i.val ω)) (fun i => (hEM n).comp (hX i.val))
    (fun i ω a => hEB n (X i.val ω) a)
  have hLm (n : ℕ) := hScaled n (1 / (n : ℝ)) (M / h n)
    (fun i ω => lam n (X i.val ω)) (fun i => (hlamM n).comp (hX i.val))
    (fun i ω a => hlamAbs n (X i.val ω) a)
  let U (n : ℕ) (i j : Fin n) (ω : Ω) : V :=
    if i ≠ j then k n (X i.val ω) (X j.val ω) else 0
  have hUM (n : ℕ) (i j : Fin n) : Measurable (U n i j) := by
    by_cases hij : i = j
    · simpa [U, hij] using (measurable_const : Measurable (fun _ : Ω => (0 : V)))
    · simpa [U, hij] using (hkM n).comp ((hX i.val).prodMk (hX j.val))
  have hUB (n : ℕ) (i j : Fin n) (ω : Ω) (a : Fin (p + 1)) :
      |U n i j ω a| ≤ 2 * (M / h n) := by
    by_cases hij : i = j
    · simp only [U, if_neg (not_not_intro hij)]
      change |(0 : ℝ)| ≤ _
      rw [abs_zero]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg hM0 (hhPos n).le)
    · simpa [U, hij] using hkAbs n (X i.val ω) (X j.val ω) a
  have hRm (n : ℕ) := hScaled n (1 / (n : ℝ)^2) ((n : ℝ) * (2 * (M / h n)))
    (fun i ω => ∑ j, U n i j ω) (fun i => Finset.measurable_sum _ (fun j _ => hUM n i j))
    (fun i ω a => by
      change |(∑ j : Fin n, U n i j ω) a| ≤ _
      rw [Finset.sum_apply]
      exact hSumBound n (fun j => U n i j ω a) _ (fun j => hUB n i j ω a))
  have hMap (H : ℝ → ℝ) (hm : Measurable H) (i : ℕ) :
      (∫ ω, H (X i ω) ∂μ) = ∫ s, H s ∂ν := by
    rw [← hLaw i]
    exact (integral_map (hX i).aemeasurable hm.aestronglyMeasurable).symm
  have hIID (n : ℕ) (H : ℝ → ℝ) (hm : Measurable H) (C : ℝ) (hb : ∀ t, |H t| ≤ C)
      (c : ℝ) :
      (∫ ω, (c * ∑ i : Fin n, H (X i.val ω))^2 ∂μ) ≤
        c^2 * ((n : ℝ) * (∫ s, (H s)^2 ∂ν) + (n : ℝ)^2 * (∫ s, H s ∂ν)^2) := by
    let Y := fun (i : Fin n) (ω : Ω) => H (X i.val ω)
    let A2 := ∫ s, (H s)^2 ∂ν
    let A1 := (∫ s, H s ∂ν)^2
    have hY (i : Fin n) : Measurable (Y i) := hm.comp (hX i.val)
    have hI (i j : Fin n) : Integrable (fun ω => Y i ω * Y j ω) μ :=
      hIμ _ ((hY i).mul (hY j)) (C * C) fun ω => by
        rw [abs_mul]
        exact mul_le_mul (hb _) (hb _) (abs_nonneg _) ((abs_nonneg (H 0)).trans (hb 0))
    have hij (i j : Fin n) : (∫ ω, Y i ω * Y j ω ∂μ) = if i = j then A2 else A1 := by
      by_cases hEq : i = j
      · subst j
        rw [if_pos rfl]
        simpa only [pow_two, Y, A2] using hMap (fun s => H s * H s) (hm.mul hm) i.val
      · rw [if_neg hEq]
        have hInd := (hIndep.indepFun (fun he => hEq (Fin.val_injective he))).comp hm hm
        have he := hInd.integral_mul (hY i).aestronglyMeasurable (hY j).aestronglyMeasurable
        change (∫ ω, Y i ω * Y j ω ∂μ) = _ at he
        rw [he]
        change (∫ ω, H (X i.val ω) ∂μ) * (∫ ω, H (X j.val ω) ∂μ) = A1
        rw [hMap H hm i.val, hMap H hm j.val]
        exact (pow_two _).symm
    have hExpandSq (ω : Ω) : (c * ∑ i, Y i ω)^2 =
        c^2 * ∑ i : Fin n, ∑ j : Fin n, Y i ω * Y j ω := by
      rw [mul_pow, pow_two (∑ i, Y i ω), Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => Finset.mul_sum (s := Finset.univ) (f := fun j => Y j ω) (a := Y i ω))
    change (∫ ω, (c * ∑ i, Y i ω)^2 ∂μ) ≤ c^2 * ((n : ℝ) * A2 + (n : ℝ)^2 * A1)
    simp_rw [hExpandSq]
    rw [integral_const_mul, integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hI i j))]
    simp_rw [integral_finset_sum _ (fun j _ => hI _ j), hij]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
    calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i = j then A2 else 0) + A1) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        split <;> simp_all [A1, sq_nonneg]
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]
  have hNonneg (T : ℕ → Ω → V) (n : ℕ) : 0 ≤ secondMoment T n :=
    integral_nonneg fun ω => Finset.sum_nonneg fun a _ => sq_nonneg (T n ω a)
  have hnTail : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hBigL : IsBigO atTop (secondMoment L) (fun n : ℕ => 1 / (n : ℝ)) := by
    let C := 2 * M * G
    apply IsBigO.of_bound ((p + 1 : ℕ) * C^2)
    filter_upwards [hProjection, hnTail] with n hP hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg L n), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change (∫ ω, normSq (L n ω) ∂μ) ≤ _
    rw [(hLm n).2]
    calc
      _ ≤ ∑ _a : Fin (p + 1), C^2 / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        let H := fun y => lam n y a
        have hm : Measurable H := (measurable_pi_apply a).comp (hlamM n)
        have hb (y : ℝ) : |H y| ≤ C := (hP y).2 a
        have hzero : (∫ y, H y ∂ν) = 0 := by
          change (∫ y, (ContinuousLinearMap.proj (R := ℝ) a) (lam n y) ∂ν) = 0
          rw [(ContinuousLinearMap.proj (R := ℝ) a).integral_comp_comm (hlamI n), hlamZero]
          rfl
        have hs (y : ℝ) : (H y)^2 ≤ C^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb y) 2
        have h2 : (∫ y, (H y)^2 ∂ν) ≤ C^2 := by
          have hi := hIν (fun y => (H y)^2) (hm.pow_const 2) (C^2)
            (fun y => by rw [abs_of_nonneg (sq_nonneg _)]; exact hs y)
          simpa using integral_mono_ae hi (integrable_const (C^2)) (Eventually.of_forall hs)
        have he := hIID n H hm C hb (1 / (n : ℝ))
        rw [hzero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at he
        change (∫ ω, ((1 / (n : ℝ)) * (∑ i : Fin n, lam n (X i.val ω)) a)^2 ∂μ) ≤ _
        simp only [Finset.sum_apply]
        refine he.trans ?_
        calc
          _ ≤ (1 / (n : ℝ))^2 * ((n : ℝ) * C^2) := by gcongr
          _ = _ := by field_simp [hn'.ne']
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  let P₀ : ℝ → ℝ := fun s => F s * (1 - F s)
  have hP₀m : Measurable P₀ := hFmeas.mul (measurable_const.sub hFmeas)
  have hP₀b (s : ℝ) : |P₀ s| ≤ 1 := by
    have h1 : 0 ≤ 1 - F s := sub_nonneg.mpr (hF1 s)
    rw [abs_of_nonneg (mul_nonneg (hF0 s) h1)]
    exact (mul_le_mul (hF1 s) (show 1 - F s ≤ 1 by linarith [hF0 s]) h1 zero_le_one).trans (by norm_num)
  have hSqWindow : ∀ᶠ n : ℕ in atTop,
      ∀ (B : ℝ → ℝ), Measurable B → (∀ s, |B s| ≤ 1) →
        ∀ C : ℝ, 0 ≤ C → (∀ u ∈ J, |B (yAt n u)| ≤ C) →
        ∀ a : Fin (p + 1), (∫ s, (w n s a)^2 * B s ∂ν) ≤ (2 * M^2 * C * G) / h n := by
    filter_upwards [hWin, hAffine] with n hn hA
    intro B hm hb C hC hBC a
    let H := fun u => (A (fun _ => 1) a u)^2 * B (yAt n u)
    have hHm : Measurable H := ((hAm _ measurable_const a).pow_const 2).mul (hm.comp (hyM n))
    have hHsup : Function.support H ⊆ Set.Icc (-1 : ℝ) 1 := by
      intro u hu
      apply hAs (fun _ => 1) a
      intro hz
      exact hu (by simp [H, show A (fun _ => 1) a u = 0 from hz])
    have hbound (u : ℝ) (c : ℝ) (hc : |B (yAt n u)| ≤ c) : |H u| ≤ M^2 * c := by
      have hAu : |A (fun _ => 1) a u| ≤ M := by
        simpa using hAb (fun _ => 1) 1 zero_le_one (by simp) a u
      change |(A (fun _ => 1) a u)^2 * B (yAt n u)| ≤ _
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hAu 2) hc (abs_nonneg _) (sq_nonneg _)
    have he (s : ℝ) : (w n s a)^2 * B s = (h n)⁻¹ ^ 2 * H (uAt n s) := by
      change ((K (uAt n s) / h n) * r (uAt n s) a)^2 * B s =
        (h n)⁻¹ ^ 2 * ((K (uAt n s) * r (uAt n s) a * 1)^2 * B (yAt n (uAt n s)))
      rw [hyu, div_eq_mul_inv]
      ring
    simp_rw [he]
    rw [integral_const_mul, hA H hHm ⟨M^2 * 1, fun u => hbound u 1 (hb _)⟩ hHsup]
    have hInt := (hWinIntegral n hn.2.1 H hHm (M^2 * C) (mul_nonneg (sq_nonneg _) hC)
      (fun u hu => hbound u C (hBC u hu))).2
    change (h n)⁻¹ ^ 2 * (h n * ∫ u, H u * g (yAt n u) ∂ρ) ≤ _
    calc
      _ ≤ (h n)⁻¹ ^ 2 * (h n * (2 * (M^2 * C) * G)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hInt) (hhPos n).le) (sq_nonneg _)
      _ = _ := by field_simp [(hhPos n).ne']
  have hFirstW : ∀ᶠ n : ℕ in atTop, ∀ a : Fin (p + 1),
      (∫ s, |w n s a| ∂ν) ≤ 2 * M * G := by
    filter_upwards [hWin, hAffine] with n hn hA
    intro a
    let H := fun u => |A (fun _ => 1) a u|
    have hHm : Measurable H := (hAm _ measurable_const a).abs
    have hHb (u : ℝ) : |H u| ≤ M := by
      simpa [H] using hAb (fun _ => 1) 1 zero_le_one (by simp) a u
    have hHs : Function.support H ⊆ Set.Icc (-1 : ℝ) 1 := by
      intro u hu
      apply hAs (fun _ => 1) a
      intro hz
      exact hu (by simp [H, show A (fun _ => 1) a u = 0 from hz])
    have he (s : ℝ) : |w n s a| = (h n)⁻¹ * H (uAt n s) := by
      change |(K (uAt n s) / h n) * r (uAt n s) a| =
        (h n)⁻¹ * |K (uAt n s) * r (uAt n s) a * 1|
      rw [mul_one, abs_mul, abs_mul, abs_div, abs_of_pos (hhPos n), div_eq_mul_inv]
      ring
    simp_rw [he]
    rw [integral_const_mul, hA H hHm ⟨M, hHb⟩ hHs]
    change (h n)⁻¹ * (h n * ∫ u, H u * g (yAt n u) ∂ρ) ≤ _
    rw [← mul_assoc, inv_mul_cancel₀ (hhPos n).ne', one_mul]
    exact (le_abs_self _).trans (hWinIntegral n hn.2.1 H hHm M hM0 (fun u _ => hHb u)).2
  have hBigD : IsBigO atTop (secondMoment D) (fun n : ℕ => 1 / (n : ℝ)^2) := by
    let C := 2 * M * G
    let B := 2 * M^2 * G
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    apply IsBigO.of_bound ((p + 1 : ℕ) * (B + C^2))
    filter_upwards [hFirstW, hSqWindow, hnTail, tendsto_atTop.mp hRate 1] with n hW hSq hn hnH
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg D n), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change (∫ ω, normSq (D n ω) ∂μ) ≤ _
    rw [(hDm n).2]
    calc
      _ ≤ ∑ _a : Fin (p + 1), (B + C^2) / (n : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro a _
        let H := fun s => E n s a
        let W := fun s => w n s a
        have hm : Measurable H := (measurable_pi_apply a).comp (hEM n)
        have wm : Measurable W := (measurable_pi_apply a).comp (hwM n)
        have hpoint (s : ℝ) : |H s| ≤ |W s| := by
          change |(1 - F s) * W s| ≤ |W s|
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hF1 s))]
          calc
            _ ≤ 1 * |W s| := mul_le_mul_of_nonneg_right (by linarith [hF0 s]) (abs_nonneg _)
            _ = _ := one_mul _
        have hi := hIν H hm (M / h n) (fun s => hEB n s a)
        have wi := hIν W wm (M / h n) (fun s => hwb n s a)
        have h1 : |∫ s, H s ∂ν| ≤ C :=
          (abs_integral_le_integral_abs).trans ((integral_mono
            (by simpa only [Real.norm_eq_abs] using hi.norm)
            (by simpa only [Real.norm_eq_abs] using wi.norm) hpoint).trans (hW a))
        have h2point (s : ℝ) : (H s)^2 ≤ (W s)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hpoint s) 2
        have h2 : (∫ s, (H s)^2 ∂ν) ≤ B / h n := by
          have hsH := hIν (fun s => (H s)^2) (hm.pow_const 2) ((M / h n)^2) (fun s => by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hEB n s a) 2)
          have hsW := hIν (fun s => (W s)^2) (wm.pow_const 2) ((M / h n)^2) (fun s => by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hwb n s a) 2)
          refine (integral_mono hsH hsW h2point).trans ?_
          simpa [B] using hSq (fun _ => 1) measurable_const (by simp) 1 zero_le_one (by simp) a
        have h1sq : (∫ s, H s ∂ν)^2 ≤ C^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        have he := hIID n H hm (M / h n) (fun s => hEB n s a) (1 / (n : ℝ)^2)
        change (∫ ω, ((1 / (n : ℝ)^2) * (∑ i : Fin n, E n (X i.val ω)) a)^2 ∂μ) ≤ _
        have heval (ω : Ω) : (∑ i : Fin n, E n (X i.val ω)) a = ∑ i : Fin n, H (X i.val ω) := by
          rw [Finset.sum_apply]
        simp_rw [heval]
        refine he.trans ?_
        calc
          _ ≤ (1 / (n : ℝ)^2)^2 * ((n : ℝ) * (B / h n) + (n : ℝ)^2 * C^2) := by gcongr
          _ = ((B / ((n : ℝ) * h n)) + C^2) / (n : ℝ)^2 := by
            field_simp [hn'.ne', (hhPos n).ne'] <;> ring
          _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ (sq_nonneg _)
            exact add_le_add ((div_le_iff₀ (mul_pos hn' (hhPos n))).mpr
              (by simpa only [mul_one, one_mul] using mul_le_mul_of_nonneg_left hnH hB)) le_rfl
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hδsq (s : ℝ) : (∫ y, (δ s y)^2 ∂ν) = P₀ s := by
    have he (y : ℝ) : (δ s y)^2 = (1 - 2 * F s) * Bnd s y + (F s)^2 := by
      by_cases hy : y ≤ s <;> simp [δ, Bnd, Set.indicator, hy] <;> ring
    simp_rw [he]
    rw [integral_add ((hBi s).const_mul _) (integrable_const _), integral_const_mul, hBint, integral_const]
    simp [P₀, probReal_univ, smul_eq_mul]
    <;> ring
  have hKsecond (n : ℕ) (a : Fin (p + 1)) :
      (∫ s, ∫ y, (k n s y a)^2 ∂ν ∂ν) ≤ ∫ s, (w n s a)^2 * P₀ s ∂ν := by
    let Q : ℝ × ℝ → ℝ := fun z => q n z.1 z.2 a
    let T : ℝ × ℝ → ℝ := fun z => k n z.1 z.2 a
    let C := M / h n
    have hC : 0 ≤ C := div_nonneg hM0 (hhPos n).le
    have hQm : Measurable Q := (measurable_pi_apply a).comp (hqM n)
    have hTm : Measurable T := (measurable_pi_apply a).comp (hkM n)
    have hQb (z : ℝ × ℝ) : |Q z| ≤ C := (pi_norm_le_iff_of_nonneg hC).mp (hqb n z.1 z.2) a
    have hTb (z : ℝ × ℝ) : |T z| ≤ 2 * C := hkAbs n z.1 z.2 a
    have hSqI (H : ℝ × ℝ → ℝ) (hm : Measurable H) (B : ℝ) (hb : ∀ z, |H z| ≤ B) :
        Integrable (fun z => (H z)^2) (ν.prod ν) := by
      refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (B^2) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
    have hQI := hSqI Q hQm C hQb
    have hTI := hSqI T hTm (2*C) hTb
    have hCenter (y : ℝ) : (∫ s, (T (s,y))^2 ∂ν) ≤ ∫ s, (Q (s,y))^2 ∂ν := by
      let U₀ := fun s => Q (s,y)
      let c := lam n y a
      have hU₀m : Measurable U₀ := hQm.comp (measurable_id.prodMk measurable_const)
      have hU₀i := hIν U₀ hU₀m C fun s => hQb (s,y)
      have hU₂i := hIν (fun s => (U₀ s)^2) (hU₀m.pow_const 2) (C^2) fun s => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hQb (s,y)) 2
      have he (s : ℝ) : (T (s,y))^2 = ((U₀ s)^2 + (-2 * c) * U₀ s) + c^2 := by
        change (U₀ s - c)^2 = _
        ring
      have hc : (∫ s, U₀ s ∂ν) = c := (hlamCoord n y a).symm
      simp_rw [he]
      have hi₁ : Integrable (fun s => (-2 * c) * U₀ s) ν := hU₀i.const_mul (-2 * c)
      have hi₂ : Integrable (fun s => (U₀ s)^2 + (-2 * c) * U₀ s) ν := hU₂i.add hi₁
      rw [integral_add hi₂ (integrable_const (c^2)), integral_add hU₂i hi₁,
        integral_const_mul, hc, integral_const]
      simp only [probReal_univ, one_smul]
      nlinarith [sq_nonneg c]
    have hBern (s : ℝ) : (∫ y, (Q (s,y))^2 ∂ν) = (w n s a)^2 * P₀ s := by
      have he (y : ℝ) : (Q (s,y))^2 = (w n s a)^2 * (δ s y)^2 := by
        change (δ s y * w n s a)^2 = _
        ring
      simp_rw [he]
      rw [integral_const_mul, hδsq]
    calc
      (∫ s, ∫ y, (k n s y a)^2 ∂ν ∂ν) = ∫ y, ∫ s, (T (s,y))^2 ∂ν ∂ν := by
        rw [← integral_prod _ hTI, integral_prod_symm _ hTI]
      _ ≤ ∫ y, ∫ s, (Q (s,y))^2 ∂ν ∂ν :=
        integral_mono hTI.integral_prod_right hQI.integral_prod_right hCenter
      _ = ∫ s, (w n s a)^2 * P₀ s ∂ν := by
        rw [← integral_prod_symm _ hQI, integral_prod _ hQI]
        simp_rw [hBern]
  have hRcoord (n : ℕ) (hn : 0 < n) (a : Fin (p + 1)) :
      (∫ ω, (R n ω a)^2 ∂μ) ≤ (2 / (n : ℝ)^2) * (∫ s, (w n s a)^2 * P₀ s ∂ν) := by
    let T : ℝ × ℝ → ℝ := fun z => k n z.1 z.2 a
    have hTm : Measurable T := (measurable_pi_apply a).comp (hkM n)
    have hT₂ (s : ℝ) : (∫ y, T (s,y) ∂ν) = 0 := by
      have hi : Integrable (fun y => k n s y) ν := Integrable.of_bound
        ((hkM n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
        (Eventually.of_forall fun y => hkB n s y)
      change (∫ y, (ContinuousLinearMap.proj (R := ℝ) a) (k n s y) ∂ν) = 0
      rw [(ContinuousLinearMap.proj (R := ℝ) a).integral_comp_comm hi, hkZeroRight]
      rfl
    have hT₁ (y : ℝ) : (∫ s, T (s,y) ∂ν) = 0 := by
      have hi : Integrable (fun s => k n s y) ν := Integrable.of_bound
        ((hkM n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable _
        (Eventually.of_forall fun s => hkB n s y)
      change (∫ s, (ContinuousLinearMap.proj (R := ℝ) a) (k n s y) ∂ν) = 0
      rw [(ContinuousLinearMap.proj (R := ℝ) a).integral_comp_comm hi, hkZeroLeft]
      rfl
    let A₀ (ω : Ω) : ℝ := ∑ i ∈ Finset.range n, ∑ j ∈ (Finset.range n).erase i, T (X i ω, X j ω)
    have hDeg : (∫ ω, (A₀ ω)^2 ∂μ) ≤
        2 * (n : ℝ)^2 * (∫ s, ∫ y, (T (s,y))^2 ∂ν ∂ν) :=
      ordered_degenerate_kernel_second_moment_d5f00de8 μ ν X hX hIndep hLaw T hTm _
        (fun z => hkAbs n z.1 z.2 a) hT₂ hT₁ n
    have hSum (ω : Ω) : (∑ i : Fin n, ∑ j : Fin n, U n i j ω) a = A₀ ω := by
      change (∑ i : Fin n, ∑ j : Fin n, U n i j ω : Fin (p + 1) → ℝ) a = _
      rw [Finset.sum_apply]
      have hInner (i : Fin n) : (∑ j : Fin n, U n i j ω) a = ∑ j : Fin n, U n i j ω a := by
        rw [Finset.sum_apply]
      simp_rw [hInner]
      have hU (i j : Fin n) : U n i j ω a =
          if i.val ≠ j.val then T (X i.val ω, X j.val ω) else 0 := by
        by_cases he : i.val = j.val
        · have he' : i = j := Fin.val_injective he
          simp only [U, if_neg (not_not_intro he'), if_neg (not_not_intro he)]
          rfl
        · have he' : i ≠ j := fun hij => he (congrArg Fin.val hij)
          simp only [U, if_pos he', if_pos he]
          rfl
      simp_rw [hU]
      let B₀ (i j : ℕ) := if i ≠ j then T (X i ω, X j ω) else 0
      change (∑ i : Fin n, ∑ j : Fin n, B₀ i.val j.val) = _
      calc
        _ = ∑ i ∈ Finset.range n, ∑ j : Fin n, B₀ i j.val :=
          Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin n, B₀ i j.val) n
        _ = A₀ ω := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Fin.sum_univ_eq_sum_range (B₀ i) n]
          change (∑ j ∈ Finset.range n, if i ≠ j then T (X i ω, X j ω) else 0) = _
          rw [← Finset.sum_filter, Finset.filter_ne]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change (∫ ω, ((1 / (n : ℝ)^2) * (∑ i : Fin n, ∑ j : Fin n, U n i j ω) a)^2 ∂μ) ≤ _
    simp_rw [hSum, mul_pow, integral_const_mul]
    calc
      _ ≤ (1 / (n : ℝ)^2)^2 * (2 * (n : ℝ)^2 * (∫ s, ∫ y, (T (s,y))^2 ∂ν ∂ν)) :=
        mul_le_mul_of_nonneg_left hDeg (sq_nonneg _)
      _ = (2 / (n : ℝ)^2) * (∫ s, ∫ y, (T (s,y))^2 ∂ν ∂ν) := by
        field_simp [hn'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hKsecond n a) (by positivity)
  have hRbound (n : ℕ) (hn : 0 < n) (C : ℝ)
      (hC : ∀ a : Fin (p + 1), (∫ s, (w n s a)^2 * P₀ s ∂ν) ≤ C) :
      secondMoment R n ≤ ((p + 1 : ℕ) : ℝ) * (2 / (n : ℝ)^2 * C) := by
    change (∫ ω, normSq (R n ω) ∂μ) ≤ _
    rw [(hRm n).2]
    calc
      _ ≤ ∑ _a : Fin (p + 1), (2 / (n : ℝ)^2 * C) :=
        Finset.sum_le_sum fun a _ => (hRcoord n hn a).trans
          (mul_le_mul_of_nonneg_left (hC a) (by positivity))
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨hDecomp, fun n _ => ⟨hlamM n, hlamI n, hlamZero n⟩, ?_, ?_, ?_⟩
  · refine ⟨Real.sqrt ((p + 1 : ℕ) * (2 * M * G) ^ 2), Real.sqrt_nonneg _, ?_⟩
    filter_upwards [hProjection] with n hn y
    apply Real.sqrt_le_sqrt
    change (∑ a : Fin (p + 1), (lam n y a)^2) ≤ _
    calc
      _ ≤ ∑ _a : Fin (p + 1), (2 * M * G)^2 := by
        apply Finset.sum_le_sum
        intro a _
        obtain ⟨hb, hc⟩ := abs_le.mp ((hn y).2 a)
        have hd' : 0 ≤ 2 * M * G + lam n y a := by linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hc) hd']
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  · refine ⟨d, b, lo, hi, g, hdb, hJsub, hJzero, hlohi, hIsub, hxI, hgCont, hgDeriv,
      fun t ht => (hG t ht).1, hRestr, hIntWin, hMinWin, hMaxWin, ?_⟩
    filter_upwards [hWin, hProjection] with n hn hl
    exact ⟨hn.1, hn.2.1, fun y => (hl y).1⟩
  · refine ⟨fun n _ => ⟨(hDm n).1, (hLm n).1, (hRm n).1⟩, hBigD, hBigL, ?_, ?_⟩
    · apply IsBigO.of_bound (((p + 1 : ℕ) : ℝ) * 4 * M^2 * G)
      filter_upwards [hSqWindow, hnTail] with n hSq hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg R n), Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (hhPos n).le))]
      have hb := hRbound n hn _ (hSq P₀ hP₀m hP₀b 1 zero_le_one (fun u _ => hP₀b _) )
      refine hb.trans_eq ?_
      field_simp [hn', (hhPos n).ne'] <;> ring
    · intro he
      obtain ⟨C, hC, hEnd⟩ := hEndpoint he
      apply IsBigO.of_bound (((p + 1 : ℕ) : ℝ) * 4 * M^2 * C * G)
      filter_upwards [hSqWindow, hnTail, hEnd] with n hSq hn hE
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg R n), Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg _))]
      have hb := hRbound n hn _ (hSq P₀ hP₀m hP₀b (C * h n) (mul_nonneg hC (hhPos n).le) hE)
      refine hb.trans_eq ?_
      field_simp [hn', (hhPos n).ne'] <;> ring
  /- @proof-region region.target-node.session.5d2efa4fc9a507d3 end -/

end Statlib.Imported
