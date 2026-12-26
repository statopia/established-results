import Lean
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Vocabulary
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Base
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.ProvedNodes.Node_4105674194_d5931f55_a3272e73

namespace PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589
open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianWishartD2 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianWishartD2))
open _root_.PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported.GaussianWishartD2

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem gaussian_polar_law_7e165a00 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℕ) (hp : 0 < p) (Z : Ω → Fin p → ℝ)
    (hZ_meas : Measurable Z)
    (hZ_indep : iIndepFun (fun (i : Fin p) (ω : Ω) => Z ω i) μ)
    (hZ_law : ∀ i : Fin p, Measure.map (fun ω : Ω => Z ω i) μ = gaussianReal 0 1),
    let z : Ω → EuclideanSpace ℝ (Fin p) := fun ω => WithLp.toLp 2 (Z ω)
    let rho : Ω → ℝ := fun ω => ‖z ω‖
    let U : Ω → EuclideanSpace ℝ (Fin p) := fun ω =>
      if 0 < rho ω then (rho ω)⁻¹ • z ω else EuclideanSpace.single (⟨0, hp⟩ : Fin p) 1
    let sphereVol := (volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere
    let sigma : Measure (EuclideanSpace ℝ (Fin p)) :=
      Measure.map
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 => x.val)
        ((sphereVol Set.univ)⁻¹ • sphereVol)
    let m : ℝ := (p : ℝ) ^ 2 + 2 * (p : ℝ)
    let T : Ω → ℝ := fun ω => (rho ω) ^ 2 / Real.sqrt m
    (∀ ω : Ω, z ω = rho ω • U ω ∧
      U ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) ∧
    Measure.map (fun ω : Ω => ((rho ω) ^ 2, U ω)) μ =
      (gammaMeasure ((p : ℝ) / 2) (1 / 2)).prod sigma ∧
    Measure.map T μ = GaussianWishartD2.radialLaw p ∧
    GaussianWishartD2.radialLaw p (Set.Ioi (0 : ℝ)) = 1 ∧
    Integrable (fun x : ℝ => x) (GaussianWishartD2.radialLaw p) ∧
    Integrable (fun x : ℝ => x ^ 2) (GaussianWishartD2.radialLaw p) ∧
    (∫ x : ℝ, x ∂(GaussianWishartD2.radialLaw p)) = (p : ℝ) / Real.sqrt m ∧
    (∫ x : ℝ, x ^ 2 ∂(GaussianWishartD2.radialLaw p)) = 1 ∧
    Integrable (fun ω : Ω => (rho ω) ^ 2) μ ∧
    Integrable (fun ω : Ω => (rho ω) ^ 4) μ ∧
    (∫ ω : Ω, (rho ω) ^ 2 ∂μ) = (p : ℝ) ∧
    (∫ ω : Ω, (rho ω) ^ 4 ∂μ) = m := by
  /- @proof-region region.target-node.session.8cae9d3bba735b97 begin -/
  intro Ω hΩ μ hμ p hp Z hZ_meas hZ_indep hZ_law z rho U sphereVol sigma m T
  have hz : Measurable z := (MeasurableEquiv.toLp 2 (Fin p → ℝ)).measurable.comp hZ_meas
  have hrho : Measurable rho := hz.norm
  have hU : Measurable U :=
    (hrho.inv.smul hz).ite (measurableSet_lt measurable_const hrho) measurable_const
  have hdir : ∀ ω : Ω, z ω = rho ω • U ω ∧
      U ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
    intro ω
    by_cases h : 0 < rho ω
    · have hn : rho ω ≠ 0 := ne_of_gt h
      change z ω = rho ω • (if 0 < rho ω then (rho ω)⁻¹ • z ω else _) ∧ _
      constructor
      · rw [if_pos h, smul_smul, mul_inv_cancel₀ hn, one_smul]
      · change (if 0 < rho ω then (rho ω)⁻¹ • z ω else _) ∈ _
        rw [if_pos h, Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h.le)]
        change (rho ω)⁻¹ * rho ω = 1
        exact inv_mul_cancel₀ hn
    · have hzero : rho ω = 0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
      have hz0 : z ω = 0 := norm_eq_zero.mp hzero
      constructor
      · rw [hzero, zero_smul, hz0]
      · change (if 0 < rho ω then (rho ω)⁻¹ • z ω else _) ∈ _
        rw [if_neg h, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_single]
        norm_num
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hm : 0 < m := by dsimp [m]; positivity
  have hT : Measurable T := (hrho.pow_const 2).div_const (Real.sqrt m)
  have hpair : Measurable (fun ω : Ω => ((rho ω) ^ 2, U ω)) :=
    (hrho.pow_const 2).prodMk hU
  have hjoint : Measure.map (fun ω : Ω => ((rho ω) ^ 2, U ω)) μ =
      (gammaMeasure ((p : ℝ) / 2) (1 / 2)).prod sigma := by
    let E := EuclideanSpace ℝ (Fin p)
    have hZ_map : Measure.map Z μ = Measure.pi (fun _ : Fin p => gaussianReal 0 1) := by
      have H := (iIndepFun_iff_map_fun_eq_pi_map
        (fun i : Fin p => ((measurable_pi_apply i).comp hZ_meas).aemeasurable)).mp hZ_indep
      change Measure.map Z μ = Measure.pi (fun i : Fin p => Measure.map (fun ω => Z ω i) μ) at H
      simpa only [hZ_law] using H
    let c : ℝ := ((Real.sqrt (2 * Real.pi))⁻¹) ^ p
    have hc : 0 < c := by dsimp [c]; positivity
    have hz_map : Measure.map z μ = (volume : Measure E).withDensity
        (fun x : E => ENNReal.ofReal (c * Real.exp (-(‖x‖ ^ 2) / 2))) := by
      let e := MeasurableEquiv.toLp 2 (Fin p → ℝ)
      have he : MeasurePreserving e (volume : Measure (Fin p → ℝ)) (volume : Measure E) :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin p)).symm e.symm
      have hez : Measure.map z μ = Measure.map e (Measure.pi (fun _ : Fin p => gaussianReal 0 1)) := by
        rw [← hZ_map, Measure.map_map e.measurable hZ_meas]
        rfl
      have hnorm (x : Fin p → ℝ) : ‖e x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e, Real.norm_eq_abs, sq_abs]
      classical
      let g := gaussianPDFReal 0 1
      have hg (x : ℝ) : 0 ≤ g x := gaussianPDFReal_nonneg 0 1 x
      have hprod : Measure.pi (fun _ : Fin p => gaussianReal 0 1) =
          (volume : Measure (Fin p → ℝ)).withDensity
            (fun x => ENNReal.ofReal (∏ i, g (x i))) := by
        apply Measure.pi_eq
        intro s hs
        have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i)
        let a : Fin p → ℝ → ℝ := fun i => (s i).indicator g
        have ha (i : Fin p) : Integrable (a i) volume :=
          (integrable_gaussianPDFReal 0 1).indicator (hs i)
        have ha0 (i : Fin p) (x : ℝ) : 0 ≤ a i x := by
          by_cases hx : x ∈ s i <;> simp [a, hx, hg]
        have hprodI : Integrable (fun x : Fin p → ℝ => ∏ i, a i (x i)) volume :=
          Integrable.fintype_prod_dep ha
        have hprodi : (Set.univ.pi s).indicator (fun x : Fin p → ℝ =>
            ENNReal.ofReal (∏ i, g (x i))) = fun x => ENNReal.ofReal (∏ i, a i (x i)) := by
          funext x
          by_cases hx : x ∈ Set.univ.pi s
          · have ht := Set.mem_univ_pi.mp hx
            simp [hx, a, ht]
          · have ht : ∃ i, x i ∉ s i := by simpa [Set.mem_univ_pi] using hx
            obtain ⟨i, hi⟩ := ht
            have hz' : (∏ j, a j (x j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [a, hi])
            simp [hx, hz']
        rw [withDensity_apply _ hbox, ← lintegral_indicator hbox, hprodi,
          ← ofReal_integral_eq_lintegral_ofReal hprodI
            (Filter.Eventually.of_forall fun x => Finset.prod_nonneg (fun i _ => ha0 i (x i))),
          integral_fintype_prod_volume_eq_prod,
          ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (ha0 i))]
        apply Finset.prod_congr rfl
        intro i _
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def, withDensity_apply _ (hs i),
          ← lintegral_indicator (hs i), ofReal_integral_eq_lintegral_ofReal (ha i)
            (Filter.Eventually.of_forall (ha0 i))]
        congr 1
        funext x
        by_cases hx : x ∈ s i <;> simp [a, g, hx]
      have hdensity (x : Fin p → ℝ) : (∏ i, g (x i)) = c * Real.exp (-(‖e x‖ ^ 2) / 2) := by
        rw [hnorm]
        have hs : -(∑ i : Fin p, (x i) ^ 2) / 2 = ∑ i : Fin p, -((x i) ^ 2) / 2 := by
          rw [← Finset.sum_neg_distrib, Finset.sum_div]
        rw [hs, Real.exp_sum]
        simp only [g, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, c]
      rw [hez, hprod]
      ext s hs
      rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
        ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
      let w : E → ENNReal := fun x => ENNReal.ofReal (c * Real.exp (-(‖x‖ ^ 2) / 2))
      have hw : Measurable w := by dsimp [w]; fun_prop
      rw [← he.lintegral_comp (hw.indicator hs)]
      apply lintegral_congr
      intro x
      by_cases hx : e x ∈ s
      · simp [hx, hdensity, w]
      · simp [hx]
    have hmass : ((volume : Measure E).withDensity
        (fun x : E => ENNReal.ofReal (c * Real.exp (-(‖x‖ ^ 2) / 2)))) Set.univ = 1 := by
      rw [← hz_map, Measure.map_apply hz MeasurableSet.univ]
      simp
    let d : E → E := fun x => if ‖x‖ = 0 then
      EuclideanSpace.single (⟨0, hp⟩ : Fin p) (1 : ℝ) else ‖x‖⁻¹ • x
    have hv : Measurable (fun x : E => (‖x‖ ^ 2, d x)) :=
      (measurable_id.norm.pow_const 2).prodMk
        (measurable_const.ite (measurableSet_eq_fun measurable_id.norm measurable_const)
          (measurable_id.norm.inv.smul measurable_id))
    have hcomp : (fun x : E => (‖x‖ ^ 2, d x)) ∘ z = fun ω => ((rho ω) ^ 2, U ω) := by
      funext ω
      change ((rho ω) ^ 2, d (z ω)) = ((rho ω) ^ 2, U ω)
      congr 1
      change (if rho ω = 0 then _ else (rho ω)⁻¹ • z ω) =
        (if 0 < rho ω then (rho ω)⁻¹ • z ω else _)
      by_cases h : 0 < rho ω
      · simp [h, ne_of_gt h]
      · simp [le_antisymm (le_of_not_gt h) (norm_nonneg (z ω))]
    rw [← hcomp, ← Measure.map_map hv hz, hz_map]
    exact polar_law_of_radial_gaussian_density_d5931f55 p hp c hc hmass
  let G := gammaMeasure ((p : ℝ) / 2) (1 / 2)
  haveI : IsProbabilityMeasure G := isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  have hsigma : sigma Set.univ = 1 := by
    haveI : SFinite sigma := by
      dsimp [sigma, sphereVol]
      infer_instance
    have H := congrArg (fun ν : Measure (ℝ × EuclideanSpace ℝ (Fin p)) =>
      ν (Set.univ ×ˢ Set.univ)) hjoint
    change Measure.map (fun ω => ((rho ω) ^ 2, U ω)) μ (Set.univ ×ˢ Set.univ) =
      (G.prod sigma) (Set.univ ×ˢ Set.univ) at H
    rw [Measure.prod_prod, Measure.map_apply hpair (MeasurableSet.univ.prod MeasurableSet.univ)] at H
    simpa [show G Set.univ = 1 by simp] using H.symm
  have hr_map : Measure.map (fun ω => (rho ω) ^ 2) μ = G := by
    have H := congrArg (Measure.map Prod.fst) hjoint
    rw [Measure.map_map measurable_fst hpair] at H
    haveI : IsProbabilityMeasure sigma := ⟨hsigma⟩
    rw [Measure.map_fst_prod, hsigma, one_smul] at H
    exact H
  let f : ℝ → ℝ := fun x => x / Real.sqrt m
  have hf : Measurable f := measurable_id.div_const _
  have hrad : GaussianWishartD2.radialLaw p = Measure.map f G := rfl
  have hT_map : Measure.map T μ = GaussianWishartD2.radialLaw p := by
    rw [hrad, ← hr_map, Measure.map_map hf (hrho.pow_const 2)]
    rfl
  let a : ℝ := (p : ℝ) / 2
  let b : ℝ := 1 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by norm_num [b]
  have hG : G = (volume : Measure ℝ).withDensity (gammaPDF a b) := rfl
  have hneg : G (Set.Iic (0 : ℝ)) = 0 := by
    rw [hG, withDensity_apply _ measurableSet_Iic]
    rw [show Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} by ext x; simp,
      Measure.restrict_union (by simp) (measurableSet_singleton 0),
      lintegral_add_measure, Measure.restrict_singleton]
    simp only [Real.volume_singleton, zero_smul, lintegral_zero_measure, add_zero]
    calc
      (∫⁻ x in Set.Iio (0 : ℝ), gammaPDF a b x) = ∫⁻ _ in Set.Iio (0 : ℝ), 0 := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Iio] with x hx
        rw [gammaPDF_eq, if_neg (not_le.mpr hx), ENNReal.ofReal_zero]
      _ = 0 := by simp
  have hpos : G (Set.Ioi (0 : ℝ)) = 1 := by
    have H := measure_add_measure_compl (μ := G) (measurableSet_Iic (a := (0 : ℝ)))
    simpa [hneg] using H
  have hsupport : GaussianWishartD2.radialLaw p (Set.Ioi (0 : ℝ)) = 1 := by
    rw [hrad, Measure.map_apply hf measurableSet_Ioi]
    have H : f ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
      ext x
      change 0 < x / Real.sqrt m ↔ 0 < x
      exact div_pos_iff_of_pos_right (Real.sqrt_pos.2 hm)
    rw [H, hpos]
  have hpositive : ∀ᵐ x ∂G, 0 < x := by
    rw [ae_iff]
    simpa only [not_lt] using hneg
  have hpdf (s : ℝ) : Measurable (gammaPDF s b) := (measurable_gammaPDFReal s b).ennreal_ofReal
  let A (s : ℝ) : ℝ := b ^ s / Real.Gamma s
  have hA (s : ℝ) (hs : 0 < s) : 0 < A s := by
    exact div_pos (Real.rpow_pos_of_pos hb _) (Real.Gamma_pos_of_pos hs)
  have hpow (n : ℕ) : Integrable (fun x : ℝ => x ^ n) G ∧
      (∫ x : ℝ, x ^ n ∂G) = A a / A (a + n) := by
    have han : 0 < a + (n : ℝ) := by positivity
    let W : ℝ → ENNReal := fun x => ENNReal.ofReal (x ^ n)
    have hW : Measurable W := by dsimp [W]; fun_prop
    have hshift : G.withDensity W = ENNReal.ofReal (A a / A (a + n)) • gammaMeasure (a + n) b := by
      rw [hG, ← withDensity_mul _ (hpdf a) hW]
      change (volume : Measure ℝ).withDensity (gammaPDF a b * W) =
        ENNReal.ofReal (A a / A (a + n)) • (volume : Measure ℝ).withDensity (gammaPDF (a + n) b)
      rw [← withDensity_smul _ (hpdf (a + n))]
      apply withDensity_congr_ae
      have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx
      by_cases h : 0 < x
      · rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gammaPDF_eq, gammaPDF_eq,
          if_pos h.le, if_pos h.le]
        change ENNReal.ofReal (A a * x ^ (a - 1) * Real.exp (-(b * x))) * ENNReal.ofReal (x ^ n) =
          ENNReal.ofReal (A a / A (a + n)) *
            ENNReal.ofReal (A (a + n) * x ^ (a + n - 1) * Real.exp (-(b * x)))
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (div_nonneg (hA a ha).le (hA _ han).le)]
        congr 1
        rw [show a + (n : ℝ) - 1 = (a - 1) + (n : ℝ) by ring, Real.rpow_add h, Real.rpow_natCast]
        field_simp [(hA _ han).ne']
      · have ht : ¬ 0 ≤ x := by intro H; exact hx (le_antisymm (le_of_not_gt h) H)
        simp [gammaPDF_eq, ht, W]
    haveI : IsProbabilityMeasure (gammaMeasure (a + n) b) := isProbabilityMeasure_gammaMeasure han hb
    have hlin : (∫⁻ x, W x ∂G) = ENNReal.ofReal (A a / A (a + n)) := by
      rw [← Measure.restrict_univ (μ := G), ← withDensity_apply W MeasurableSet.univ,
        hshift, Measure.smul_apply]
      simp [smul_eq_mul]
    have hnonneg : 0 ≤ᶠ[ae G] (fun x : ℝ => x ^ n) := hpositive.mono fun x hx => pow_nonneg hx.le _
    have hstrong : AEStronglyMeasurable (fun x : ℝ => x ^ n) G :=
      (measurable_id.pow_const n).aestronglyMeasurable
    constructor
    · apply (lintegral_ofReal_ne_top_iff_integrable hstrong hnonneg).mp
      change (∫⁻ x, W x ∂G) ≠ ⊤
      rw [hlin]
      simp
    · rw [integral_eq_lintegral_of_nonneg_ae hnonneg hstrong]
      change (∫⁻ x, W x ∂G).toReal = _
      rw [hlin, ENNReal.toReal_ofReal (div_nonneg (hA _ ha).le (hA _ han).le)]
  have hformula (n : ℕ) : A a / A (a + n) = Real.Gamma (a + n) / (Real.Gamma a * b ^ n) := by
    have H : 0 < a + (n : ℝ) := by positivity
    dsimp [A]
    rw [Real.rpow_add hb, Real.rpow_natCast]
    field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos H).ne',
      (Real.rpow_pos_of_pos hb a).ne', hb.ne']
  have hG1I : Integrable (fun x : ℝ => x) G := by simpa only [pow_one] using (hpow 1).1
  have hG2I := (hpow 2).1
  have hG1 : (∫ x : ℝ, x ∂G) = (p : ℝ) := by
    have H := (hpow 1).2.trans (hformula 1)
    simp only [pow_one, Nat.cast_one, Real.Gamma_add_one ha.ne'] at H
    rw [H]
    dsimp [a, b]
    field_simp [(Real.Gamma_pos_of_pos ha).ne']
  have hG2 : (∫ x : ℝ, x ^ 2 ∂G) = m := by
    have H := (hpow 2).2.trans (hformula 2)
    rw [H]
    norm_num only [Nat.cast_ofNat]
    rw [show a + (2 : ℝ) = (a + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity : a + 1 ≠ 0), Real.Gamma_add_one ha.ne']
    dsimp [a, b, m]
    field_simp [(Real.Gamma_pos_of_pos ha).ne']
    <;> ring
  have hnormI1 : Integrable (fun x : ℝ => x) (GaussianWishartD2.radialLaw p) := by
    rw [hrad]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hf.aemeasurable).2
      (hG1I.div_const (Real.sqrt m))
  have hnormI2 : Integrable (fun x : ℝ => x ^ 2) (GaussianWishartD2.radialLaw p) := by
    rw [hrad]
    apply (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hf.aemeasurable).2
    change Integrable (fun x : ℝ => (x / Real.sqrt m) ^ 2) G
    simpa only [div_pow] using hG2I.div_const (Real.sqrt m ^ 2)
  have hnorm1 : (∫ x : ℝ, x ∂(GaussianWishartD2.radialLaw p)) = (p : ℝ) / Real.sqrt m := by
    rw [hrad, integral_map hf.aemeasurable (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable]
    change (∫ x : ℝ, x / Real.sqrt m ∂G) = _
    rw [integral_div, hG1]
  have hnorm2 : (∫ x : ℝ, x ^ 2 ∂(GaussianWishartD2.radialLaw p)) = 1 := by
    rw [hrad, integral_map hf.aemeasurable (f := fun x : ℝ => x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable]
    simp only [f, div_pow, integral_div, hG2, Real.sq_sqrt hm.le, div_self hm.ne']
  let r : Ω → ℝ := fun ω => (rho ω) ^ 2
  have hr : Measurable r := hrho.pow_const 2
  have hri : Integrable r μ :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hr.aemeasurable).1 (hr_map.symm ▸ hG1I)
  have hr4 (ω : Ω) : (rho ω) ^ 4 = (r ω) ^ 2 := by
    change (rho ω) ^ (2 * 2) = ((rho ω) ^ 2) ^ 2
    exact pow_mul _ _ _
  have hri4 : Integrable (fun ω : Ω => (rho ω) ^ 4) μ := by
    simp only [hr4]
    exact (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hr.aemeasurable).1
      (hr_map.symm ▸ hG2I)
  have hr1 : (∫ ω : Ω, (rho ω) ^ 2 ∂μ) = (p : ℝ) := by
    rw [← integral_map hr.aemeasurable (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable]
    rw [show Measure.map r μ = G from hr_map, hG1]
  have hr2 : (∫ ω : Ω, (rho ω) ^ 4 ∂μ) = m := by
    simp only [hr4]
    rw [← integral_map hr.aemeasurable (f := fun x : ℝ => x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable]
    rw [show Measure.map r μ = G from hr_map, hG2]
  exact ⟨hdir, hjoint, hT_map, hsupport, hnormI1, hnormI2, hnorm1, hnorm2, hri, hri4, hr1, hr2⟩
  /- @proof-region region.target-node.session.8cae9d3bba735b97 end -/

end

end Statlib.Imported

