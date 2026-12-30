import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem exponential_family_standardization_a594f603 : ∀ (nu : Measure ℝ) (hnu : nu ≠ 0)
    (hOpen : IsOpen (t21NaturalSpace nu))
    (hInterval : Convex ℝ (t21NaturalSpace nu))
    (hMinimal : StrictConvexOn ℝ (t21NaturalSpace nu) (t21Cumulant nu)),
    let F : ℝ → Measure ℝ := t21Law nu
    let mu : ℝ → ℝ := fun theta => ∫ x : ℝ, x ∂(F theta)
    let sigma : ℝ → ℝ := fun theta => Real.sqrt (variance (id : ℝ → ℝ) (F theta))
    let X : ℝ → ℝ → ℝ := fun theta x => (x - mu theta) / sigma theta
    let D : ℝ → Set ℝ := fun theta => {lam : ℝ | theta + lam / sigma theta ∈ t21NaturalSpace nu}
    let kappa : ℝ → ℝ → ℝ := fun theta => cgf (X theta) (F theta)
    let standardized : ℝ → Measure ℝ := fun theta => Measure.map (X theta) (F theta)
    (∀ theta : ℝ, theta ∈ t21NaturalSpace nu →
      IsProbabilityMeasure (F theta) ∧
      Integrable (id : ℝ → ℝ) (F theta) ∧
      MemLp (id : ℝ → ℝ) 2 (F theta) ∧
      0 < sigma theta ∧
      (∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, t ∈ Set.Ioo (-b) b →
        Integrable (fun x : ℝ => Real.exp (t * x)) (F theta)) ∧
      ConvexOn ℝ (D theta) (kappa theta) ∧
      (∀ lam : ℝ, lam ∈ D theta →
        Integrable (fun x : ℝ => Real.exp (lam * X theta x)) (F theta) ∧
        0 < mgf (X theta) (F theta) lam ∧
        kappa theta lam = t21Cumulant nu (theta + lam / sigma theta) -
          t21Cumulant nu theta - lam * mu theta / sigma theta) ∧
      (∃ r : ℝ, 0 < r ∧ Set.Ioo (-r) r ⊆ D theta ∧
        ContDiffOn ℝ 3 (kappa theta) (Set.Ioo (-r) r)) ∧
      kappa theta 0 = 0 ∧ deriv (kappa theta) 0 = 0 ∧ iteratedDeriv 2 (kappa theta) 0 = 1 ∧
      IsProbabilityMeasure (standardized theta) ∧
      (∫ x : ℝ, x ∂(standardized theta)) = 0 ∧
      (∫ x : ℝ, x ^ (2 : ℕ) ∂(standardized theta)) = 1 ∧
      (∀ p : ℕ, p ≤ 4 → Integrable (fun x : ℝ => |x| ^ p) (standardized theta)) ∧
      MemLp (id : ℝ → ℝ) 3 (standardized theta)) ∧
    (∀ (K : ℕ) (levels : Fin (K + 1) → ℝ),
      (∀ k : Fin (K + 1), levels k ∈ t21NaturalSpace nu) →
      ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ k : Fin (K + 1),
        Set.Icc (-a) a ⊆ D (levels k) ∧
        ∀ lam : ℝ, lam ∈ Set.Icc (-a) a →
          |kappa (levels k) lam - lam ^ (2 : ℕ) / 2| ≤ C * |lam| ^ (3 : ℕ)) := by
  /- @proof-region region.target-node.session.d8345c3c85e7fc58 begin -/
  intro nu hnu hOpen hInterval hMinimal F mu sigma X D kappa standardized
  have hPart0 (eta : ℝ) : t21Partition nu eta ≠ 0 := by
    intro hz
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (eta * x))) := by fun_prop
    have ha := (lintegral_eq_zero_iff hm).mp hz
    have hf : ∀ᵐ x : ℝ ∂nu, False := by
      filter_upwards [ha] with x hx
      exact (Real.exp_pos (eta * x)).not_ge (ENNReal.ofReal_eq_zero.mp hx)
    simpa [hnu] using hf
  have hPart (eta : ℝ) (heta : eta ∈ t21NaturalSpace nu) :
      0 < (t21Partition nu eta).toReal :=
    ENNReal.toReal_pos (hPart0 eta) (ne_of_lt heta)
  have hTilt (theta t c : ℝ) :
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x + c)) ∂(F theta)) =
        ENNReal.ofReal (Real.exp (c - t21Cumulant nu theta)) * t21Partition nu (theta + t) := by
    change (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x + c)) ∂(nu.withDensity _)) = _
    rw [lintegral_withDensity_eq_lintegral_mul nu (by fun_prop) (by fun_prop)]
    unfold t21Partition
    rw [← lintegral_const_mul _ (show Measurable (fun x : ℝ =>
        ENNReal.ofReal (Real.exp ((theta + t) * x))) by fun_prop)]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (Real.exp (theta * x - t21Cumulant nu theta)) *
      ENNReal.ofReal (Real.exp (t * x + c)) = _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hTiltInt (theta t c : ℝ) (ht : theta + t ∈ t21NaturalSpace nu) :
      Integrable (fun x : ℝ => Real.exp (t * x + c)) (F theta) := by
    have hm : Measurable (fun x : ℝ => Real.exp (t * x + c)) := by fun_prop
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x => (Real.exp_pos (t * x + c)).le)).mpr ?_⟩
    rw [hTilt]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt ht))
  have hTiltVal (theta t c : ℝ) (ht : theta + t ∈ t21NaturalSpace nu) :
      (∫ x : ℝ, Real.exp (t * x + c) ∂(F theta)) =
        Real.exp (t21Cumulant nu (theta + t) - t21Cumulant nu theta + c) := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => (Real.exp_pos (t * x + c)).le)
      (hTiltInt theta t c ht).aestronglyMeasurable, hTilt, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    nth_rw 1 [← Real.exp_log (hPart (theta + t) ht)]
    rw [← Real.exp_add]
    change Real.exp (c - t21Cumulant nu theta + t21Cumulant nu (theta + t)) = _
    congr 1
    ring
  have hNear (theta : ℝ) (ht : theta ∈ t21NaturalSpace nu) :
      ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Set.Ioo (-b) b, theta + t ∈ t21NaturalSpace nu := by
    obtain ⟨b, hb, hball⟩ := Metric.isOpen_iff.mp hOpen theta ht
    refine ⟨b, hb, fun t ht' => hball ?_⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hProb (theta : ℝ) (ht : theta ∈ t21NaturalSpace nu) : IsProbabilityMeasure (F theta) := by
    constructor
    have h := hTilt theta 0 0
    have hp : t21Partition nu theta ≠ ⊤ := ne_of_lt ht
    change F theta Set.univ = 1
    have he : Real.exp (-t21Cumulant nu theta) = ((t21Partition nu theta).toReal)⁻¹ := by
      change Real.exp (-Real.log (t21Partition nu theta).toReal) = _
      rw [Real.exp_neg, Real.exp_log (hPart theta ht)]
    have hprod : ENNReal.ofReal (Real.exp (-t21Cumulant nu theta)) * t21Partition nu theta = 1 := by
      rw [he, ← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_mul (by positivity)]
      simp [ne_of_gt (hPart theta ht)]
    simpa using h.trans (by simpa using hprod)
  have hYInterior (theta : ℝ) (ht : theta ∈ t21NaturalSpace nu) :
      0 ∈ interior (integrableExpSet (id : ℝ → ℝ) (F theta)) := by
    obtain ⟨b, hb, hball⟩ := hNear theta ht
    have hs : Set.Ioo (-b) b ⊆ integrableExpSet (id : ℝ → ℝ) (F theta) := by
      intro t ht'
      change Integrable (fun x : ℝ => Real.exp (t * x)) (F theta)
      simpa using hTiltInt theta t 0 (hball t ht')
    exact (isOpen_Ioo.subset_interior_iff.mpr hs) (show (0 : ℝ) ∈ Set.Ioo (-b) b from ⟨by linarith, hb⟩)
  have hY2 (theta : ℝ) (ht : theta ∈ t21NaturalSpace nu) :
      MemLp (id : ℝ → ℝ) 2 (F theta) := by
    simpa using memLp_of_mem_interior_integrableExpSet (hYInterior theta ht) (2 : ℝ≥0)
  have hSigma (theta : ℝ) (ht : theta ∈ t21NaturalSpace nu) : 0 < sigma theta := by
    letI := hProb theta ht
    have hv : 0 < variance (id : ℝ → ℝ) (F theta) := by
      by_contra! hn
      have hz := le_antisymm hn (variance_nonneg (id : ℝ → ℝ) (F theta))
      have hz' : evariance (id : ℝ → ℝ) (F theta) = 0 := by
        change (evariance (id : ℝ → ℝ) (F theta)).toReal = 0 at hz
        simpa [hz] using (ENNReal.ofReal_toReal (ne_of_lt (hY2 theta ht).evariance_lt_top)).symm
      have hae : ∀ᵐ x : ℝ ∂(F theta), x = mu theta :=
        (evariance_eq_zero_iff (hY2 theta ht).aestronglyMeasurable.aemeasurable).mp hz'
      have hbase := (ae_withDensity_iff (show Measurable (fun x : ℝ =>
        ENNReal.ofReal (Real.exp (theta * x - t21Cumulant nu theta))) by fun_prop)).mp hae
      have ha : ∀ᵐ x : ℝ ∂nu, x = mu theta := by
        filter_upwards [hbase] with x hx
        exact hx (fun hh => (Real.exp_pos _).not_ge (ENNReal.ofReal_eq_zero.mp hh))
      have hconst (eta : ℝ) : t21Partition nu eta =
          ENNReal.ofReal (Real.exp (eta * mu theta)) * nu Set.univ := by
        unfold t21Partition
        rw [lintegral_congr_ae (show (fun x : ℝ => ENNReal.ofReal (Real.exp (eta * x))) =ᶠ[ae nu]
          (fun _ => ENNReal.ofReal (Real.exp (eta * mu theta))) from by
            filter_upwards [ha] with x hx
            rw [hx])]
        simp
      have hmass : 0 < (nu Set.univ).toReal := by
        have hp := hPart theta ht
        rw [hconst, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hp
        exact pos_of_mul_pos_right hp (Real.exp_pos _).le
      have haff (eta : ℝ) : t21Cumulant nu eta = eta * mu theta + Real.log (nu Set.univ).toReal := by
        unfold t21Cumulant
        rw [hconst, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
          Real.log_mul (Real.exp_ne_zero _) hmass.ne', Real.log_exp]
      obtain ⟨b, hb, hball⟩ := hNear theta ht
      have h1 : theta + b / 2 ∈ t21NaturalSpace nu := hball _ ⟨by linarith, by linarith⟩
      have hn' : theta ≠ theta + b / 2 := by intro hh; linarith
      have hstrict : ∀ ⦃x : ℝ⦄, x ∈ t21NaturalSpace nu → ∀ ⦃y : ℝ⦄, y ∈ t21NaturalSpace nu → x ≠ y →
          ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
            t21Cumulant nu (a • x + b • y) < a • t21Cumulant nu x + b • t21Cumulant nu y :=
        hMinimal.2
      have hlt := hstrict ht h1 hn' (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num)
      simp only [haff, smul_eq_mul] at hlt
      nlinarith
    exact Real.sqrt_pos.2 hv
  have hFormula (theta : ℝ) (ht : theta ∈ t21NaturalSpace nu) (l : ℝ) (hl : l ∈ D theta) :
      Integrable (fun x : ℝ => Real.exp (l * X theta x)) (F theta) ∧
      0 < mgf (X theta) (F theta) l ∧
      kappa theta l = t21Cumulant nu (theta + l / sigma theta) - t21Cumulant nu theta -
        l * mu theta / sigma theta := by
    letI := hProb theta ht
    have he (x : ℝ) : l * X theta x = (l / sigma theta) * x + (-(l * mu theta / sigma theta)) := by
      dsimp [X]
      ring
    have hi : Integrable (fun x : ℝ => Real.exp (l * X theta x)) (F theta) := by
      simp only [he]
      exact hTiltInt theta _ _ hl
    refine ⟨hi, mgf_pos hi, ?_⟩
    change Real.log (∫ x : ℝ, Real.exp (l * X theta x) ∂(F theta)) = _
    simp only [he]
    rw [hTiltVal theta _ _ hl, Real.log_exp]
    ring
  have hDopen (theta : ℝ) : IsOpen (D theta) :=
    hOpen.preimage (show Continuous (fun l : ℝ => theta + l / sigma theta) by fun_prop)
  have hDInterior (theta : ℝ) (ht : theta ∈ t21NaturalSpace nu) :
      D theta ⊆ interior (integrableExpSet (X theta) (F theta)) :=
    (hDopen theta).subset_interior_iff.mpr fun l hl => (hFormula theta ht l hl).1
  have hD0 (theta : ℝ) (ht : theta ∈ t21NaturalSpace nu) : 0 ∈ D theta := by
    change theta + 0 / sigma theta ∈ t21NaturalSpace nu
    simpa using ht
  have hSmooth (theta : ℝ) (ht : theta ∈ t21NaturalSpace nu) :
      ∃ r : ℝ, 0 < r ∧ Set.Ioo (-r) r ⊆ D theta ∧
        ContDiffOn ℝ 3 (kappa theta) (Set.Ioo (-r) r) := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hDopen theta) 0 (hD0 theta ht)
    have hsub : Set.Ioo (-r) r ⊆ D theta := by
      simpa [Real.ball_eq_Ioo] using hball
    refine ⟨r, hr, hsub, ?_⟩
    exact (analyticOnNhd_cgf.contDiffOn isOpen_interior.uniqueDiffOn).mono
      (hsub.trans (hDInterior theta ht))
  have hConv (theta : ℝ) (ht : theta ∈ t21NaturalSpace nu) : ConvexOn ℝ (D theta) (kappa theta) := by
    have hcomb (x y a b : ℝ) (hab : a + b = 1) :
        theta + (a • x + b • y) / sigma theta =
          a • (theta + x / sigma theta) + b • (theta + y / sigma theta) := by
      simp only [smul_eq_mul]
      linear_combination -theta * hab
    have hc : Convex ℝ (D theta) := by
      intro x hx y hy a b ha hb hab
      change theta + (a • x + b • y) / sigma theta ∈ t21NaturalSpace nu
      rw [hcomb x y a b hab]
      exact hInterval hx hy ha hb hab
    refine ⟨hc, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := hMinimal.convexOn.2 (show theta + x / sigma theta ∈ t21NaturalSpace nu from hx)
      (show theta + y / sigma theta ∈ t21NaturalSpace nu from hy) ha hb hab
    rw [(hFormula theta ht _ (hc hx hy ha hb hab)).2.2,
      (hFormula theta ht _ hx).2.2, (hFormula theta ht _ hy).2.2, hcomb x y a b hab]
    simp only [smul_eq_mul] at h ⊢
    linear_combination h + (t21Cumulant nu theta) * hab
  have hFacts (theta : ℝ) (ht : theta ∈ t21NaturalSpace nu) :
      (∫ x : ℝ, X theta x ∂(F theta)) = 0 ∧
      (∫ x : ℝ, X theta x ^ (2 : ℕ) ∂(F theta)) = 1 := by
    letI := hProb theta ht
    have hy : Integrable (id : ℝ → ℝ) (F theta) := (hY2 theta ht).integrable (by norm_num)
    have hmean : (∫ x : ℝ, X theta x ∂(F theta)) = 0 := by
      change (∫ x : ℝ, (id x - mu theta) / sigma theta ∂(F theta)) = 0
      rw [integral_div, integral_sub hy (integrable_const _), integral_const, measureReal_univ_eq_one,
        one_smul]
      change (mu theta - mu theta) / sigma theta = 0
      simp
    refine ⟨hmean, ?_⟩
    have hs : sigma theta ^ 2 = variance (id : ℝ → ℝ) (F theta) :=
      Real.sq_sqrt (variance_nonneg (id : ℝ → ℝ) (F theta))
    have hvar : (∫ x : ℝ, (x - mu theta) ^ (2 : ℕ) ∂(F theta)) =
        variance (id : ℝ → ℝ) (F theta) :=
      (variance_eq_integral hy.aestronglyMeasurable.aemeasurable).symm
    change (∫ x : ℝ, ((x - mu theta) / sigma theta) ^ (2 : ℕ) ∂(F theta)) = 1
    simp only [div_pow]
    rw [integral_div, hvar, ← hs]
    exact div_self (pow_ne_zero _ (hSigma theta ht).ne')
  have hDerivs (theta : ℝ) (ht : theta ∈ t21NaturalSpace nu) :
      kappa theta 0 = 0 ∧ deriv (kappa theta) 0 = 0 ∧ iteratedDeriv 2 (kappa theta) 0 = 1 := by
    letI := hProb theta ht
    have h0 := hDInterior theta ht (hD0 theta ht)
    have h1 : deriv (kappa theta) 0 = 0 := by
      change deriv (cgf (X theta) (F theta)) 0 = 0
      rw [deriv_cgf_zero h0, (hFacts theta ht).1, zero_div]
    refine ⟨cgf_zero, h1, ?_⟩
    change iteratedDeriv 2 (cgf (X theta) (F theta)) 0 = 1
    rw [iteratedDeriv_two_cgf h0, mgf_zero, show deriv (cgf (X theta) (F theta)) 0 = 0 from h1]
    simpa using (hFacts theta ht).2
  constructor
  · intro theta ht
    letI := hProb theta ht
    have hx : Measurable (X theta) := by dsimp [X]; fun_prop
    have hp : IsProbabilityMeasure (standardized theta) := by
      constructor
      change Measure.map (X theta) (F theta) Set.univ = 1
      rw [Measure.map_apply hx MeasurableSet.univ]
      simp
    letI := hp
    have h0 := hDInterior theta ht (hD0 theta ht)
    have hm (p : ℝ≥0) : MemLp (id : ℝ → ℝ) (p : ℝ≥0∞) (standardized theta) := by
      apply (memLp_map_measure_iff (by fun_prop : AEStronglyMeasurable (id : ℝ → ℝ) (standardized theta))
        hx.aemeasurable).mpr
      exact memLp_of_mem_interior_integrableExpSet h0 p
    refine ⟨hProb theta ht, (hY2 theta ht).integrable (by norm_num), hY2 theta ht,
      hSigma theta ht, ?_, hConv theta ht, hFormula theta ht, hSmooth theta ht,
      (hDerivs theta ht).1, (hDerivs theta ht).2.1, (hDerivs theta ht).2.2, hp,
      ?_, ?_, ?_, ?_⟩
    · obtain ⟨b, hb, hb'⟩ := hNear theta ht
      exact ⟨b, hb, fun t h => by simpa using hTiltInt theta t 0 (hb' t h)⟩
    · change (∫ x : ℝ, x ∂(Measure.map (X theta) (F theta))) = 0
      rw [integral_map hx.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x) _)]
      exact (hFacts theta ht).1
    · change (∫ x : ℝ, x ^ (2 : ℕ) ∂(Measure.map (X theta) (F theta))) = 1
      rw [integral_map hx.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ (2 : ℕ)) _)]
      exact (hFacts theta ht).2
    · intro p _
      by_cases h : p = 0
      · subst p
        simpa using (integrable_const (μ := standardized theta) (1 : ℝ))
      · have hmp : MemLp (id : ℝ → ℝ) (p : ℝ≥0∞) (standardized theta) := by
          simpa using hm (p : ℝ≥0)
        simpa [Real.norm_eq_abs] using hmp.integrable_norm_pow h
    · simpa using hm 3
  · intro K levels hlevels
    have hLocal (theta : ℝ) (ht : theta ∈ t21NaturalSpace nu) :
        ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Set.Icc (-a) a ⊆ D theta ∧
          ∀ l ∈ Set.Icc (-a) a, |kappa theta l - l ^ (2 : ℕ) / 2| ≤ C * |l| ^ (3 : ℕ) := by
      obtain ⟨r, hr, hsub, hdiff⟩ := hSmooth theta ht
      have ha : 0 < r / 2 := by positivity
      have hsmall : Set.Icc (-(r / 2)) (r / 2) ⊆ Set.Ioo (-r) r := by
        intro x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h0 : (0 : ℝ) ∈ Set.Icc (-(r / 2)) (r / 2) := ⟨by linarith, ha.le⟩
      obtain ⟨hk0, hk1, hk2⟩ := hDerivs theta ht
      let f : ℝ → ℝ := fun x => kappa theta x - x ^ (2 : ℕ) / 2
      have hpoly : ContDiff ℝ 3 (fun x : ℝ => x ^ (2 : ℕ) / 2) :=
        (contDiff_id.pow 2).div_const 2
      have hf : ContDiffOn ℝ 3 f (Set.Ioo (-r) r) := hdiff.sub hpoly.contDiffOn
      have hf1 : ContDiffOn ℝ 2 (deriv f) (Set.Ioo (-r) r) :=
        hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
      have hf2 : ContDiffOn ℝ 1 (deriv (deriv f)) (Set.Ioo (-r) r) :=
        hf1.deriv_of_isOpen isOpen_Ioo (by norm_num)
      have hf3 : ContinuousOn (deriv (deriv (deriv f))) (Set.Ioo (-r) r) :=
        hf2.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
      have hdf (x : ℝ) (hx : x ∈ Set.Ioo (-r) r) : deriv f x = deriv (kappa theta) x - x := by
        have hd := (hdiff.differentiableOn (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).differentiableAt
          (isOpen_Ioo.mem_nhds hx)
        have hq : HasDerivAt (fun y : ℝ => y ^ (2 : ℕ) / 2) x x := by
          convert (hasDerivAt_pow 2 x).div_const 2 using 1 <;> norm_num <;> ring
        exact (hd.hasDerivAt.sub hq).deriv
      have hf0 : f 0 = 0 := by simp [f, hk0]
      have hf10 : deriv f 0 = 0 := by rw [hdf 0 (hsmall h0), hk1, sub_zero]
      have hf20 : deriv (deriv f) 0 = 0 := by
        have hg : deriv f =ᶠ[𝓝 (0 : ℝ)] fun x => deriv (kappa theta) x - x := by
          filter_upwards [isOpen_Ioo.mem_nhds (hsmall h0)] with x hx
          exact hdf x hx
        have hd : DifferentiableAt ℝ (deriv (kappa theta)) 0 := by
          apply (hdiff.deriv_of_isOpen isOpen_Ioo (show (2 : WithTop ℕ∞) + 1 ≤ 3 by norm_num)).differentiableOn
            (by norm_num) |>.differentiableAt
          exact isOpen_Ioo.mem_nhds (hsmall h0)
        rw [hg.deriv_eq]
        have he : deriv (fun x : ℝ => deriv (kappa theta) x - x) 0 =
            deriv (deriv (kappa theta)) 0 - 1 :=
          (hd.hasDerivAt.sub (hasDerivAt_id (0 : ℝ))).deriv
        rw [he, show deriv (deriv (kappa theta)) 0 = iteratedDeriv 2 (kappa theta) 0 by
          rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one], hk2, sub_self]
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf3.mono hsmall)
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0)
      refine ⟨r / 2, B + 1, ha, by linarith, hsmall.trans hsub, ?_⟩
      intro l hl
      have hl' : |l| ≤ r / 2 := abs_le.mpr hl
      let S : Set ℝ := Set.Icc (-|l|) |l|
      have hS : S ⊆ Set.Icc (-(r / 2)) (r / 2) := by
        intro x hx
        exact ⟨(neg_le_neg hl').trans hx.1, hx.2.trans hl'⟩
      have hcS : Convex ℝ S := convex_Icc _ _
      have hzero : (0 : ℝ) ∈ S := ⟨by linarith [abs_nonneg l], abs_nonneg l⟩
      have hlS : l ∈ S := abs_le.mp le_rfl
      have hstep (g : ℝ → ℝ) (hg : ∀ x ∈ S, DifferentiableAt ℝ g x) (hg0 : g 0 = 0)
          (c : ℝ) (hc : 0 ≤ c) (hg' : ∀ x ∈ S, ‖deriv g x‖ ≤ c) :
          ∀ x ∈ S, ‖g x‖ ≤ c * |l| := by
        intro x hx
        have he := Convex.norm_image_sub_le_of_norm_deriv_le hg hg' hcS hzero hx
        rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs] at he
        exact he.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hc)
      have hlocal (x : ℝ) (hx : x ∈ S) := isOpen_Ioo.mem_nhds (hsmall (hS hx))
      have h2 := hstep (deriv (deriv f))
        (fun x hx => (hf2.contDiffAt (hlocal x hx)).differentiableAt (by norm_num)) hf20
        B hB0 (fun x hx => hB x (hS hx))
      have h1 := hstep (deriv f)
        (fun x hx => (hf1.contDiffAt (hlocal x hx)).differentiableAt (by norm_num)) hf10
        (B * |l|) (by positivity) h2
      have h := hstep f (fun x hx => (hf.contDiffAt (hlocal x hx)).differentiableAt (by norm_num))
        hf0 (B * |l| * |l|) (by positivity) h1 l hlS
      rw [Real.norm_eq_abs] at h
      change |f l| ≤ (B + 1) * |l| ^ 3
      calc
        |f l| ≤ B * |l| * |l| * |l| := h
        _ = B * |l| ^ 3 := by ring
        _ ≤ (B + 1) * |l| ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    choose a C ha hC hsub hbound using fun k => hLocal (levels k) (hlevels k)
    have hne : (Finset.univ : Finset (Fin (K + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ a hne
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ C hne
    refine ⟨a i, C j, ha i, hC j, fun k => ?_⟩
    have hik := hi k (Finset.mem_univ k)
    have hkj := hj k (Finset.mem_univ k)
    have hsubset : Set.Icc (-a i) (a i) ⊆ Set.Icc (-a k) (a k) := by
      intro l hl
      exact ⟨(neg_le_neg hik).trans hl.1, hl.2.trans hik⟩
    exact ⟨hsubset.trans (hsub k), fun l hl =>
      (hbound k l (hsubset hl)).trans (mul_le_mul_of_nonneg_right hkj (by positivity))⟩
  /- @proof-region region.target-node.session.d8345c3c85e7fc58 end -/

end Statlib.Imported

