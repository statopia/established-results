import Lean
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Vocabulary
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Base

namespace PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

set_option autoImplicit false in
theorem clean_loss_mean_variance_and_l2_bound_c38e202c : ∀ (L : ℝ) (hL : 0 < L)
    (sigma : ℝ) (hsigma : 0 < sigma)
    (c : ℝ) (hc : (3 : ℝ) ≤ c / 2 - 1)
    (p : ℕ) (chi : Set (Fin p → ℝ)) (hchi : MeasurableSet chi)
    (μ : Measure (Covariate p chi)) (hμ : IsProbabilityMeasure μ)
    (F : Set (Func p chi))
    (hF : ∀ u ∈ F, Measurable u ∧ MemLp u 2 μ)
    (hBern : BernsteinMoment μ L F)
    (fstar : Func p chi) (hfstar : fstar ∈ F)
    (PxiX : Measure (ℝ × Covariate p chi))
    (hP : IsAdmissibleNoiseLaw μ sigma PxiX)
    (f : Func p chi) (hf : f ∈ F)
    (g : Func p chi) (hg : g ∈ F)
    (delta : ℝ) (hdelta : 0 < delta)
    (hg_fstar : l2Dist μ g fstar ≤ delta)
    (hfg : (c / 2 - 1) * delta ≤ l2Dist μ f g),
    let r : ℝ := l2Dist μ f g
    let Pclean : Measure (Covariate p chi × ℝ) := cleanObservationLaw fstar PxiX
    let Z : Covariate p chi × ℝ → ℝ := normalizedLossDiff μ f g
    let m : ℝ := ∫ z, Z z ∂Pclean
    (0 < r ∧ Measurable Z) ∧
    (Integrable Z Pclean ∧ Integrable (fun z => (Z z) ^ 2) Pclean ∧
      (∫ z, (Z z - m) ∂Pclean) = 0) ∧
    delta ≤ m ∧
    (∫ z, (Z z - m) ^ 2 ∂Pclean) ≤ 4 * (L + sigma ^ 2) ∧
    r ^ 2 ≤ L := by
  /- @proof-region region.target-node.session.bddad11f64961277 begin -/
  intro L hL sigma hsigma c hc p chi hchi μ hμ F hF hBern fstar hfstar PxiX hP f hf g hg delta hdelta hg_fstar hfg
  dsimp only
  haveI : IsProbabilityMeasure μ := hμ
  have hr3 : 3 * delta ≤ l2Dist μ f g := by
    exact le_trans (mul_le_mul_of_nonneg_right hc hdelta.le) hfg
  have hrpos : 0 < l2Dist μ f g :=
    lt_of_lt_of_le (by positivity) hr3
  have hmeas_f : Measurable f := (hF f hf).1
  have hmeas_g : Measurable g := (hF g hg).1
  have hmeas_fstar : Measurable fstar := (hF fstar hfstar).1
  have hmeasZ : Measurable (normalizedLossDiff μ f g) := by
    unfold normalizedLossDiff
    have h1 : Measurable (fun z : Covariate p chi × ℝ => z.2 - f z.1) :=
      measurable_snd.sub (hmeas_f.comp measurable_fst)
    have h2 : Measurable (fun z : Covariate p chi × ℝ => z.2 - g z.1) :=
      measurable_snd.sub (hmeas_g.comp measurable_fst)
    exact (((h1.pow_const 2).sub (h2.pow_const 2)).div_const _)
  have hf_mem : MemLp f 2 μ := (hF f hf).2
  have hg_mem : MemLp g 2 μ := (hF g hg).2
  have hfstar_mem : MemLp fstar 2 μ := (hF fstar hfstar).2
  have hfg_mem : MemLp (fun x => f x - g x) 2 μ := hf_mem.sub hg_mem
  have hfg_sq_int : Integrable (fun x => (f x - g x) ^ 2) μ :=
    hfg_mem.integrable_sq
  have hfg_sq_nonneg : 0 ≤ ∫ x, (f x - g x) ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg _)
  have hENN_sq : ENNReal.ofReal (∫ x, (f x - g x) ^ 2 ∂μ) =
      ∫⁻ x, ENNReal.ofReal ((f x - g x) ^ 2) ∂μ :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfg_sq_int
      (Eventually.of_forall (fun x => sq_nonneg (f x - g x)))
  have hr_sq : (l2Dist μ f g) ^ 2 = ∫ x, (f x - g x) ^ 2 ∂μ := by
    unfold l2Dist
    rw [← hENN_sq]
    simp [ENNReal.toReal_ofReal hfg_sq_nonneg, Real.sq_sqrt hfg_sq_nonneg]
  have hfg4_meas : Measurable (fun x => (f x - g x) ^ 4) :=
    (hmeas_f.sub hmeas_g).pow_const 4
  have hBern4 := hBern 2 (by norm_num) f hf g hg
  have habs4 : ∀ t : ℝ, |t| ^ 4 = t ^ 4 := by
    intro t
    calc
      |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      _ = (t ^ 2) ^ 2 := by rw [sq_abs]
      _ = t ^ 4 := by ring
  have hBern4' : (∫⁻ x, ENNReal.ofReal ((f x - g x) ^ 4) ∂μ)
      ≤ ENNReal.ofReal L * (∫⁻ x, ENNReal.ofReal ((f x - g x) ^ 2) ∂μ) := by
    simpa [habs4] using hBern4
  have hfg4_lin_lt : (∫⁻ x, ENNReal.ofReal ((f x - g x) ^ 4) ∂μ) < ⊤ := by
    refine lt_of_le_of_lt hBern4' ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfg_sq_int.lintegral_lt_top
  have hfg4_fin : HasFiniteIntegral (fun x => (f x - g x) ^ 4) μ :=
    (MeasureTheory.hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall (fun x => by positivity))).2 hfg4_lin_lt
  have hfg4_int : Integrable (fun x => (f x - g x) ^ 4) μ :=
    ⟨hfg4_meas.aestronglyMeasurable, hfg4_fin⟩
  have hENN4 : ENNReal.ofReal (∫ x, (f x - g x) ^ 4 ∂μ) =
      ∫⁻ x, ENNReal.ofReal ((f x - g x) ^ 4) ∂μ :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfg4_int
      (Eventually.of_forall (fun x => by positivity))
  have hfg4_le : (∫ x, (f x - g x) ^ 4 ∂μ)
      ≤ L * ∫ x, (f x - g x) ^ 2 ∂μ := by
    have hof : ENNReal.ofReal (∫ x, (f x - g x) ^ 4 ∂μ)
        ≤ ENNReal.ofReal (L * ∫ x, (f x - g x) ^ 2 ∂μ) := by
      rw [hENN4]
      refine le_trans hBern4' ?_
      rw [← hENN_sq]
      rw [← ENNReal.ofReal_mul hL.le]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL.le hfg_sq_nonneg)).1 hof
  have hsq_le_four : (∫ x, (f x - g x) ^ 2 ∂μ) ^ 2 ≤
      ∫ x, (f x - g x) ^ 4 ∂μ := by
    have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ 2) := by
      constructor
      · exact convex_univ
      · intro x _ y _ a b ha hb hab
        simp only [smul_eq_mul]
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
    have hpoweq : (fun x => ((f x - g x) ^ 2) ^ 2) = (fun x => (f x - g x) ^ 4) := by
      funext x
      ring
    have hfg_sq_sq_int : Integrable (fun x => ((f x - g x) ^ 2) ^ 2) μ := by
      rw [hpoweq]
      exact hfg4_int
    have hj := Statlib.StatFoundation.Concentration.MomentType.jensen_inequality_prob
      μ (fun x => (f x - g x) ^ 2) hfg_sq_int (fun t : ℝ => t ^ 2) hconv hfg_sq_sq_int
    rw [hpoweq] at hj
    exact hj
  have hr_sq_le_L : (l2Dist μ f g) ^ 2 ≤ L := by
    have hp : 0 < (l2Dist μ f g) ^ 2 := sq_pos_of_pos hrpos
    have hle : ((l2Dist μ f g) ^ 2) ^ 2 ≤ L * (l2Dist μ f g) ^ 2 := by
      rw [hr_sq]
      exact le_trans hsq_le_four (by simpa [hr_sq] using hfg4_le)
    nlinarith
  have bern_power_integrable : ∀ (u v : Func p chi) (hu : u ∈ F) (hv : v ∈ F)
      (q : ℕ), 2 ≤ q → Integrable (fun x => |u x - v x| ^ (2 * q)) μ := by
    intro u v hu hv q hq
    have hdiff_meas : Measurable (fun x => u x - v x) :=
      (hF u hu).1.sub (hF v hv).1
    have hpow_meas : Measurable (fun x => |u x - v x| ^ (2 * q)) :=
      (continuous_abs.measurable.comp hdiff_meas).pow_const _
    have hdiff_mem : MemLp (fun x => u x - v x) 2 μ :=
      (hF u hu).2.sub (hF v hv).2
    have hsq_int : Integrable (fun x => (u x - v x) ^ 2) μ := hdiff_mem.integrable_sq
    have hlin_lt : (∫⁻ x, ENNReal.ofReal (|u x - v x| ^ (2 * q)) ∂μ) < ⊤ := by
      refine lt_of_le_of_lt (hBern q hq u hu v hv) ?_
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsq_int.lintegral_lt_top
    have hfin : HasFiniteIntegral (fun x => |u x - v x| ^ (2 * q)) μ :=
      (MeasureTheory.hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall (fun x => by positivity))).2 hlin_lt
    exact ⟨hpow_meas.aestronglyMeasurable, hfin⟩
  let p0 : Covariate p chi → ℝ := fun x => fstar x - f x
  let q0 : Covariate p chi → ℝ := fun x => fstar x - g x
  let h : Covariate p chi → ℝ := fun x => g x - f x
  have habs8 : ∀ t : ℝ, |t| ^ 8 = t ^ 8 := by
    intro t
    calc
      |t| ^ 8 = (|t| ^ 2) ^ 4 := by ring
      _ = (t ^ 2) ^ 4 := by rw [sq_abs]
      _ = t ^ 8 := by ring
  have hp0_4_int : Integrable (fun x => (p0 x) ^ 4) μ := by
    simpa [p0, habs4] using bern_power_integrable fstar f hfstar hf 2 (by norm_num)
  have hq0_4_int : Integrable (fun x => (q0 x) ^ 4) μ := by
    simpa [q0, habs4] using bern_power_integrable fstar g hfstar hg 2 (by norm_num)
  have hp0_8_int : Integrable (fun x => (p0 x) ^ 8) μ := by
    simpa [p0, habs8] using bern_power_integrable fstar f hfstar hf 4 (by norm_num)
  have hq0_8_int : Integrable (fun x => (q0 x) ^ 8) μ := by
    simpa [q0, habs8] using bern_power_integrable fstar g hfstar hg 4 (by norm_num)
  have hh_4_int : Integrable (fun x => (h x) ^ 4) μ := by
    have hh := hfg4_int
    have heq : (fun x => (f x - g x) ^ 4) = (fun x => (h x) ^ 4) := by
      funext x
      dsimp [h]
      ring
    rwa [heq] at hh
  have hp0sq_mem2 : MemLp (fun x => (p0 x) ^ 2) 2 μ := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq]
    · have heq : (fun x => ((p0 x) ^ 2) ^ 2) = (fun x => (p0 x) ^ 4) := by
        funext x; ring
      rw [heq]
      exact hp0_4_int
    · exact ((hmeas_fstar.sub hmeas_f)).pow_const 2 |>.aestronglyMeasurable
  have hq0sq_mem2 : MemLp (fun x => (q0 x) ^ 2) 2 μ := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq]
    · have heq : (fun x => ((q0 x) ^ 2) ^ 2) = (fun x => (q0 x) ^ 4) := by
        funext x; ring
      rw [heq]
      exact hq0_4_int
    · exact ((hmeas_fstar.sub hmeas_g).pow_const 2).aestronglyMeasurable
  have hu_mem2 : MemLp (fun x => (p0 x) ^ 2 - (q0 x) ^ 2) 2 μ :=
    hp0sq_mem2.sub hq0sq_mem2
  have hu_sq_int : Integrable (fun x => ((p0 x) ^ 2 - (q0 x) ^ 2) ^ 2) μ :=
    hu_mem2.integrable_sq
  have hp0four_mem2 : MemLp (fun x => (p0 x) ^ 4) 2 μ := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq]
    · have heq : (fun x => ((p0 x) ^ 4) ^ 2) = (fun x => (p0 x) ^ 8) := by
        funext x; ring
      rw [heq]
      exact hp0_8_int
    · exact ((hmeas_fstar.sub hmeas_f).pow_const 4).aestronglyMeasurable
  have hq0four_mem2 : MemLp (fun x => (q0 x) ^ 4) 2 μ := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq]
    · have heq : (fun x => ((q0 x) ^ 4) ^ 2) = (fun x => (q0 x) ^ 8) := by
        funext x; ring
      rw [heq]
      exact hq0_8_int
    · exact ((hmeas_fstar.sub hmeas_g).pow_const 4).aestronglyMeasurable
  have hh2_mem2 : MemLp (fun x => (h x) ^ 2) 2 μ := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq]
    · have heq : (fun x => ((h x) ^ 2) ^ 2) = (fun x => (h x) ^ 4) := by
        funext x; ring
      rw [heq]
      exact hh_4_int
    · exact ((hmeas_g.sub hmeas_f).pow_const 2).aestronglyMeasurable
  have hp0four_h2_int : Integrable (fun x => (p0 x) ^ 4 * (h x) ^ 2) μ := by
    simpa only [Pi.mul_apply] using
      (hp0four_mem2.integrable_mul hh2_mem2 :
        Integrable ((fun x => (p0 x) ^ 4) * (fun x => (h x) ^ 2)) μ)
  have hq0four_h2_int : Integrable (fun x => (q0 x) ^ 4 * (h x) ^ 2) μ := by
    simpa only [Pi.mul_apply] using
      (hq0four_mem2.integrable_mul hh2_mem2 :
        Integrable ((fun x => (q0 x) ^ 4) * (fun x => (h x) ^ 2)) μ)
  let φ : Covariate p chi → ℝ := fun x =>
    ((p0 x) ^ 2 - (q0 x) ^ 2) * h x
  have hφ_sq_int : Integrable (fun x => (φ x) ^ 2) μ := by
    have hbound_int : Integrable (fun x =>
        2 * ((p0 x) ^ 4 * (h x) ^ 2 + (q0 x) ^ 4 * (h x) ^ 2)) μ := by
      exact (hp0four_h2_int.add hq0four_h2_int).const_mul 2
    have hmeasφsq : AEStronglyMeasurable (fun x => (φ x) ^ 2) μ := by
      have hp0_meas : Measurable p0 := hmeas_fstar.sub hmeas_f
      have hq0_meas : Measurable q0 := hmeas_fstar.sub hmeas_g
      have hh_meas : Measurable h := hmeas_g.sub hmeas_f
      have hφ_meas : Measurable φ :=
        ((hp0_meas.pow_const 2).sub (hq0_meas.pow_const 2)).mul hh_meas
      exact (hφ_meas.pow_const 2).aestronglyMeasurable
    refine Integrable.mono hbound_int hmeasφsq ?_
    filter_upwards with x
    have hb : ((p0 x) ^ 2 - (q0 x) ^ 2) ^ 2 ≤
        2 * ((p0 x) ^ 4 + (q0 x) ^ 4) := by
      nlinarith [sq_nonneg ((p0 x) ^ 2 + (q0 x) ^ 2),
        sq_nonneg ((p0 x) ^ 2 - (q0 x) ^ 2)]
    have hhb : 0 ≤ (h x) ^ 2 := sq_nonneg _
    have hgoal : (φ x) ^ 2 ≤
        2 * ((p0 x) ^ 4 * (h x) ^ 2 + (q0 x) ^ 4 * (h x) ^ 2) := by
      dsimp [φ]
      rw [mul_pow]
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (φ x)), Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact hgoal
  have hφ_mem2 : MemLp φ 2 μ := by
    have hφ_meas : Measurable φ := by
      have hp0_meas : Measurable p0 := hmeas_fstar.sub hmeas_f
      have hq0_meas : Measurable q0 := hmeas_fstar.sub hmeas_g
      have hh_meas : Measurable h := hmeas_g.sub hmeas_f
      exact ((hp0_meas.pow_const 2).sub (hq0_meas.pow_const 2)).mul hh_meas
    rw [MeasureTheory.memLp_two_iff_integrable_sq hφ_meas.aestronglyMeasurable]
    exact hφ_sq_int
  let A : Covariate p chi → ℝ := fun x =>
    ((fstar x - f x) ^ 2 - (fstar x - g x) ^ 2) / l2Dist μ f g
  let B : ℝ × Covariate p chi → ℝ := fun z =>
    2 * (g z.2 - f z.2) * z.1 / l2Dist μ f g
  have hZcomp : ∀ z : ℝ × Covariate p chi,
      normalizedLossDiff μ f g (z.2, fstar z.2 + z.1) = A z.2 + B z := by
    intro z
    unfold normalizedLossDiff
    dsimp only [A, B]
    field_simp [hrpos.ne']
    ring
  have hP_prob : IsProbabilityMeasure PxiX := hP.1
  have hP_map : PxiX.map Prod.snd = μ := hP.2.1
  have hP_int_xi : Integrable (fun z : ℝ × Covariate p chi => z.1) PxiX := hP.2.2.1
  have hP_int_xi2 : Integrable (fun z : ℝ × Covariate p chi => (z.1) ^ 2) PxiX :=
    hP.2.2.2.1
  have hP_cond := hP.2.2.2.2
  haveI : IsProbabilityMeasure PxiX := hP_prob
  let mσ : MeasurableSpace (ℝ × Covariate p chi) :=
    MeasurableSpace.comap (Prod.snd : ℝ × Covariate p chi → Covariate p chi) inferInstance
  have hm_le : mσ ≤ Prod.instMeasurableSpace :=
    Measurable.comap_le
      (f := (Prod.snd : ℝ × Covariate p chi → Covariate p chi))
      (m₁ := Prod.instMeasurableSpace)
      (m₂ := (inferInstance : MeasurableSpace (Covariate p chi)))
      (by exact measurable_snd)
  letI : MeasurableSpace (ℝ × Covariate p chi) := Prod.instMeasurableSpace
  haveI : SigmaFinite (PxiX.trim (m := mσ) hm_le) := inferInstance
  have hcond_zero : (fun _ : ℝ × Covariate p chi => (0 : ℝ)) =ᵐ[PxiX]
      PxiX[(fun z : ℝ × Covariate p chi => z.1)|mσ] := by
    refine MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hm_le hP_int_xi ?_ ?_ ?_
    · intro s hs hfin
      exact (integrable_zero (ℝ × Covariate p chi) ℝ PxiX).integrableOn
    · intro s hs hfin
      rcases (MeasurableSpace.measurableSet_comap
        (f := (Prod.snd : ℝ × Covariate p chi → Covariate p chi))
        (m := (inferInstance : MeasurableSpace (Covariate p chi)))).1 hs with ⟨B, hB, rfl⟩
      simpa using (hP_cond B hB).1.symm
    · exact aestronglyMeasurable_zero
  let cst : ℝ × Covariate p chi → ℝ := fun _ => sigma ^ 2
  let ccond : ℝ × Covariate p chi → ℝ :=
    PxiX[(fun z : ℝ × Covariate p chi => (z.1) ^ 2)|mσ]
  have hccond_le : ccond ≤ᶠ[ae PxiX] cst := by
    let gap : ℝ × Covariate p chi → ℝ := fun z => cst z - ccond z
    have hccond_int : Integrable ccond PxiX := MeasureTheory.integrable_condExp
    have hcst_int : Integrable cst PxiX := integrable_const (sigma ^ 2)
    have hgap_int : Integrable gap PxiX := hcst_int.sub hccond_int
    have hccond_strong :
        @MeasureTheory.StronglyMeasurable (ℝ × Covariate p chi) ℝ
          inferInstance mσ ccond :=
      MeasureTheory.stronglyMeasurable_condExp
    have hcst_strong :
        @MeasureTheory.StronglyMeasurable (ℝ × Covariate p chi) ℝ
          inferInstance mσ cst :=
      MeasureTheory.stronglyMeasurable_const
    have hgap_strong := hcst_strong.sub hccond_strong
    have hnonneg_trim : 0 ≤ᶠ[ae (PxiX.trim (m := mσ) hm_le)] gap := by
      exact MeasureTheory.ae_nonneg_of_forall_setIntegral_nonneg
        (m0 := mσ) (μ := PxiX.trim (m := mσ) hm_le) (f := gap)
        (hgap_int.trim hm_le hgap_strong)
        (by
          intro s hs hfin
          rcases (MeasurableSpace.measurableSet_comap
            (f := (Prod.snd : ℝ × Covariate p chi → Covariate p chi))
            (m := (inferInstance : MeasurableSpace (Covariate p chi)))).1 hs with
            ⟨B, hB, rfl⟩
          change 0 ≤ ∫ x in Prod.snd ⁻¹' B, (cst - ccond) x
            ∂(PxiX.trim (m := mσ) hm_le)
          rw [← MeasureTheory.setIntegral_trim hm_le hgap_strong hs]
          change 0 ≤ ∫ x, (cst x - ccond x) ∂(PxiX.restrict (Prod.snd ⁻¹' B))
          rw [integral_sub]
          · rw [MeasureTheory.setIntegral_condExp hm_le hP_int_xi2 hs]
            have hPs : PxiX (Prod.snd ⁻¹' B) = μ B := by
              rw [← MeasureTheory.Measure.map_apply measurable_snd hB, hP_map]
            have hconst : (∫ x in Prod.snd ⁻¹' B, cst x ∂PxiX)
                = sigma ^ 2 * PxiX.real (Prod.snd ⁻¹' B) := by
              simp [cst, MeasureTheory.Measure.real, integral_const]
              ring
            rw [hconst]
            have hBbound := (hP_cond B hB).2
            simp only [MeasureTheory.Measure.real, hPs] at *
            nlinarith
          · exact hcst_int.integrableOn
          · exact hccond_int.integrableOn)
    have hnonneg : 0 ≤ᶠ[ae PxiX] gap := MeasureTheory.ae_of_ae_trim hm_le hnonneg_trim
    filter_upwards [hnonneg] with z hz
    dsimp only [gap] at hz
    simp only [Pi.zero_apply] at hz
    exact sub_nonneg.mp hz
  have hφ_meas : Measurable φ := by
    have hp0_meas : Measurable p0 := hmeas_fstar.sub hmeas_f
    have hq0_meas : Measurable q0 := hmeas_fstar.sub hmeas_g
    have hh_meas : Measurable h := hmeas_g.sub hmeas_f
    exact ((hp0_meas.pow_const 2).sub (hq0_meas.pow_const 2)).mul hh_meas
  have hpres : MeasurePreserving
      (Prod.snd : ℝ × Covariate p chi → Covariate p chi) PxiX μ :=
    ⟨measurable_snd, hP_map⟩
  have hφ_snd_memP : MemLp (fun z : ℝ × Covariate p chi => φ z.2) 2 PxiX :=
    hφ_mem2.comp_measurePreserving hpres
  have hxi_memP : MemLp (fun z : ℝ × Covariate p chi => z.1) 2 PxiX := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq]
    · simpa using hP_int_xi2
    · exact measurable_fst.aestronglyMeasurable
  have hφxi_int : Integrable (fun z : ℝ × Covariate p chi => φ z.2 * z.1) PxiX := by
    simpa only [Pi.mul_apply] using
      (hφ_snd_memP.integrable_mul hxi_memP :
        Integrable ((fun z : ℝ × Covariate p chi => φ z.2) *
          (fun z : ℝ × Covariate p chi => z.1)) PxiX)
  have hφ_snd_strong_m : @MeasureTheory.StronglyMeasurable
      (ℝ × Covariate p chi) ℝ inferInstance mσ (fun z => φ z.2) := by
    have hmeas_m : Measurable[mσ] (fun z : ℝ × Covariate p chi => φ z.2) := by
      intro B hB
      exact (MeasurableSpace.measurableSet_comap
        (f := (Prod.snd : ℝ × Covariate p chi → Covariate p chi))
        (m := (inferInstance : MeasurableSpace (Covariate p chi)))).2
        ⟨φ ⁻¹' B, hφ_meas hB, rfl⟩
    exact hmeas_m.stronglyMeasurable
  have hweighted_xi_zero :
      (∫ z, φ z.2 * z.1 ∂PxiX) = 0 := by
    have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_left
      (μ := PxiX) (m := mσ) (f := fun z : ℝ × Covariate p chi => φ z.2)
      (g := fun z : ℝ × Covariate p chi => z.1)
      hφ_snd_strong_m hφxi_int hP_int_xi
    have hzero_ae :
        (fun z : ℝ × Covariate p chi => φ z.2 * PxiX[(fun z => z.1)|mσ] z)
          =ᵐ[PxiX] 0 := by
      filter_upwards [hcond_zero] with z hz
      rw [← hz]
      simp
    calc
      (∫ z, φ z.2 * z.1 ∂PxiX)
          = ∫ z, PxiX[(fun z : ℝ × Covariate p chi => φ z.2 * z.1)|mσ] z ∂PxiX := by
              rw [MeasureTheory.integral_condExp hm_le]
      _ = ∫ z, φ z.2 * PxiX[(fun z => z.1)|mσ] z ∂PxiX :=
              MeasureTheory.integral_congr_ae hpull
      _ = 0 := by
              rw [MeasureTheory.integral_congr_ae hzero_ae]
              simp
  have hccond_nonneg : 0 ≤ᶠ[ae PxiX] ccond :=
    MeasureTheory.condExp_nonneg (μ := PxiX) (m := mσ)
      (f := fun z : ℝ × Covariate p chi => (z.1) ^ 2)
      (Eventually.of_forall (fun z => sq_nonneg _))
  have hccond_meas_amb : Measurable ccond := by
    have hccond_strong_m :
        @MeasureTheory.StronglyMeasurable (ℝ × Covariate p chi) ℝ
          inferInstance mσ ccond :=
      MeasureTheory.stronglyMeasurable_condExp
    intro B hB
    exact hm_le (ccond ⁻¹' B) (hccond_strong_m.measurable hB)
  have strong_snd_comp : ∀ (u : Covariate p chi → ℝ), Measurable u →
      @MeasureTheory.StronglyMeasurable (ℝ × Covariate p chi) ℝ
        inferInstance mσ (fun z => u z.2) := by
    intro u hu
    have hmeas_m : Measurable[mσ] (fun z : ℝ × Covariate p chi => u z.2) := by
      intro B hB
      exact (MeasurableSpace.measurableSet_comap
        (f := (Prod.snd : ℝ × Covariate p chi → Covariate p chi))
        (m := (inferInstance : MeasurableSpace (Covariate p chi)))).2
        ⟨u ⁻¹' B, hu hB, rfl⟩
    exact hmeas_m.stronglyMeasurable
  let ψ : ℕ → Covariate p chi → ℝ := fun n x => min ((h x) ^ 2) (n : ℝ)
  have hψ_nonneg : ∀ n x, 0 ≤ ψ n x := by
    intro n x
    exact le_min (sq_nonneg _) (Nat.cast_nonneg n)
  have hψ_le_sq : ∀ n x, ψ n x ≤ (h x) ^ 2 := by
    intro n x
    exact min_le_left _ _
  have hψ_le_n : ∀ n x, ψ n x ≤ (n : ℝ) := by
    intro n x
    exact min_le_right _ _
  have hψ_meas : ∀ n, Measurable (ψ n) := by
    intro n
    have hh_meas : Measurable h := hmeas_g.sub hmeas_f
    exact (hh_meas.pow_const 2).min measurable_const
  have hψ_mono : ∀ n m, n ≤ m → ∀ x, ψ n x ≤ ψ m x := by
    intro n m hnm x
    exact min_le_min le_rfl (Nat.cast_le.mpr hnm)
  have hψ_n_bound : ∀ n : ℕ,
      (∫ z, ψ n z.2 * z.1 ^ 2 ∂PxiX) ≤ sigma ^ 2 * ∫ x, ψ n x ∂μ := by
    intro n
    let bn : ℝ × Covariate p chi → ℝ := fun z => ψ n z.2 * z.1 ^ 2
    let fnc : ℝ × Covariate p chi → ℝ := fun z => ψ n z.2 * ccond z
    let fnk : ℝ × Covariate p chi → ℝ := fun z => ψ n z.2 * cst z
    have hbn_meas : Measurable bn :=
      ((hψ_meas n).comp measurable_snd).mul (measurable_fst.pow_const 2)
    have hbn_int : Integrable bn PxiX := by
      have hdom_int : Integrable (fun z : ℝ × Covariate p chi =>
          (n : ℝ) * z.1 ^ 2) PxiX := hP_int_xi2.const_mul (n : ℝ)
      refine Integrable.mono hdom_int hbn_meas.aestronglyMeasurable ?_
      filter_upwards with z
      have hbn_nonneg : 0 ≤ bn z := mul_nonneg (hψ_nonneg n z.2) (sq_nonneg z.1)
      have hdom_nonneg : 0 ≤ (n : ℝ) * z.1 ^ 2 :=
        mul_nonneg (Nat.cast_nonneg n) (sq_nonneg z.1)
      rw [Real.norm_eq_abs, abs_of_nonneg hbn_nonneg,
        Real.norm_eq_abs, abs_of_nonneg hdom_nonneg]
      exact mul_le_mul_of_nonneg_right (hψ_le_n n z.2) (sq_nonneg z.1)
    have hpsi_strong := strong_snd_comp (ψ n) (hψ_meas n)
    have hpulln := MeasureTheory.condExp_mul_of_stronglyMeasurable_left
      (μ := PxiX) (m := mσ) (f := fun z : ℝ × Covariate p chi => ψ n z.2)
      (g := fun z : ℝ × Covariate p chi => z.1 ^ 2)
      hpsi_strong hbn_int hP_int_xi2
    have hbn_eq_cond : (∫ z, bn z ∂PxiX) = ∫ z, fnc z ∂PxiX := by
      calc
        (∫ z, bn z ∂PxiX)
            = ∫ z, PxiX[bn|mσ] z ∂PxiX := by
                rw [MeasureTheory.integral_condExp hm_le]
        _ = ∫ z, fnc z ∂PxiX :=
                MeasureTheory.integral_congr_ae hpulln
    have hfnc_meas : Measurable fnc :=
      ((hψ_meas n).comp measurable_snd).mul hccond_meas_amb
    have hfnc_int : Integrable fnc PxiX := by
      have hconst_int : Integrable
          (fun _ : ℝ × Covariate p chi => (n : ℝ) * sigma ^ 2) PxiX :=
        integrable_const _
      refine Integrable.mono hconst_int hfnc_meas.aestronglyMeasurable ?_
      filter_upwards [hccond_nonneg, hccond_le] with z hz0 hzle
      have hψ0 : 0 ≤ ψ n z.2 := hψ_nonneg n z.2
      have hcc0 : 0 ≤ ccond z := hz0
      have hccle : ccond z ≤ sigma ^ 2 := by
        simpa [cst] using hzle
      have hfnc_nonneg : 0 ≤ fnc z := mul_nonneg hψ0 hcc0
      have hconst_nonneg : 0 ≤ (n : ℝ) * sigma ^ 2 :=
        mul_nonneg (Nat.cast_nonneg n) (sq_nonneg sigma)
      rw [Real.norm_eq_abs, abs_of_nonneg hfnc_nonneg,
        Real.norm_eq_abs, abs_of_nonneg hconst_nonneg]
      exact mul_le_mul (hψ_le_n n z.2) hccle hcc0 (Nat.cast_nonneg n)
    have hfnk_meas : Measurable fnk :=
      ((hψ_meas n).comp measurable_snd).mul measurable_const
    have hfnk_int : Integrable fnk PxiX := by
      have hconst_int : Integrable
          (fun _ : ℝ × Covariate p chi => (n : ℝ) * sigma ^ 2) PxiX :=
        integrable_const _
      refine Integrable.mono hconst_int hfnk_meas.aestronglyMeasurable ?_
      filter_upwards with z
      have hfnk_nonneg : 0 ≤ fnk z :=
        mul_nonneg (hψ_nonneg n z.2) (sq_nonneg sigma)
      have hconst_nonneg : 0 ≤ (n : ℝ) * sigma ^ 2 :=
        mul_nonneg (Nat.cast_nonneg n) (sq_nonneg sigma)
      rw [Real.norm_eq_abs, abs_of_nonneg hfnk_nonneg,
        Real.norm_eq_abs, abs_of_nonneg hconst_nonneg]
      dsimp only [fnk, cst]
      exact mul_le_mul_of_nonneg_right (hψ_le_n n z.2) (sq_nonneg sigma)
    have hfn_mono_int : (∫ z, fnc z ∂PxiX) ≤ ∫ z, fnk z ∂PxiX := by
      refine MeasureTheory.integral_mono_ae hfnc_int hfnk_int ?_
      filter_upwards [hccond_le] with z hz
      have hψ_nonneg_z : 0 ≤ ψ n z.2 := hψ_nonneg n z.2
      exact mul_le_mul_of_nonneg_left (by simpa [cst] using hz) hψ_nonneg_z
    have hfnk_eq : (∫ z, fnk z ∂PxiX) =
        sigma ^ 2 * ∫ z, ψ n z.2 ∂PxiX := by
      dsimp only [fnk, cst]
      rw [show (fun z : ℝ × Covariate p chi => ψ n z.2 * sigma ^ 2) =
        (fun z => sigma ^ 2 * ψ n z.2) by funext z; ring]
      rw [MeasureTheory.integral_const_mul]
    have hcomp_int : (∫ z, ψ n z.2 ∂PxiX) = ∫ x, ψ n x ∂μ := by
      rw [← hP_map]
      have hmapeq := MeasureTheory.integral_map
        (μ := PxiX)
        (φ := (Prod.snd : ℝ × Covariate p chi → Covariate p chi))
        measurable_snd.aemeasurable
        (f := ψ n)
        (by simpa [hP_map] using (hψ_meas n).aestronglyMeasurable)
      exact hmapeq.symm
    calc
      (∫ z, ψ n z.2 * z.1 ^ 2 ∂PxiX) = ∫ z, bn z ∂PxiX := rfl
      _ = ∫ z, fnc z ∂PxiX := hbn_eq_cond
      _ ≤ ∫ z, fnk z ∂PxiX := hfn_mono_int
      _ = sigma ^ 2 * ∫ z, ψ n z.2 ∂PxiX := hfnk_eq
      _ = sigma ^ 2 * ∫ x, ψ n x ∂μ := by rw [hcomp_int]
  have hh2_int : Integrable (fun x => (h x) ^ 2) μ :=
    hh2_mem2.integrable (by norm_num)
  have hψn_intμ : ∀ n, Integrable (ψ n) μ := by
    intro n
    refine Integrable.mono hh2_int (hψ_meas n).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nonneg n x),
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h x))]
    exact hψ_le_sq n x
  have hpsi_int_le : ∀ n, (∫ x, ψ n x ∂μ) ≤ ∫ x, (h x) ^ 2 ∂μ := by
    intro n
    refine MeasureTheory.integral_mono_ae (hψn_intμ n) hh2_int ?_
    filter_upwards with x
    exact hψ_le_sq n x
  have hh2_nonneg : 0 ≤ ∫ x, (h x) ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg (h x))
  have hpsi_xi2_int : ∀ n : ℕ,
      Integrable (fun z : ℝ × Covariate p chi => ψ n z.2 * z.1 ^ 2) PxiX := by
    intro n
    have hmeas : Measurable
        (fun z : ℝ × Covariate p chi => ψ n z.2 * z.1 ^ 2) :=
      ((hψ_meas n).comp measurable_snd).mul (measurable_fst.pow_const 2)
    refine Integrable.mono (hP_int_xi2.const_mul (n : ℝ))
      hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    have hleft_nonneg : 0 ≤ ψ n z.2 * z.1 ^ 2 :=
      mul_nonneg (hψ_nonneg n z.2) (sq_nonneg z.1)
    have hright_nonneg : 0 ≤ (n : ℝ) * z.1 ^ 2 :=
      mul_nonneg (Nat.cast_nonneg n) (sq_nonneg z.1)
    rw [Real.norm_eq_abs, abs_of_nonneg hleft_nonneg,
      Real.norm_eq_abs, abs_of_nonneg hright_nonneg]
    exact mul_le_mul_of_nonneg_right (hψ_le_n n z.2) (sq_nonneg z.1)
  let seq : ℕ → ℝ × Covariate p chi → ENNReal := fun n z =>
    ENNReal.ofReal (ψ n z.2 * z.1 ^ 2)
  have hseq_meas : ∀ n, Measurable (seq n) := by
    intro n
    have hreal : Measurable
        (fun z : ℝ × Covariate p chi => ψ n z.2 * z.1 ^ 2) :=
      ((hψ_meas n).comp measurable_snd).mul (measurable_fst.pow_const 2)
    exact hreal.ennreal_ofReal
  have hseq_mono : Monotone seq := by
    intro n m hnm z
    dsimp only [seq]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hψ_mono n m hnm z.2) (sq_nonneg z.1))
  have hseq_bound : ∀ n, (∫⁻ z, seq n z ∂PxiX) ≤
      ENNReal.ofReal (sigma ^ 2 * ∫ x, (h x) ^ 2 ∂μ) := by
    intro n
    have hreal_bound : (∫ z, ψ n z.2 * z.1 ^ 2 ∂PxiX)
        ≤ sigma ^ 2 * ∫ x, (h x) ^ 2 ∂μ := by
      refine le_trans (hψ_n_bound n) ?_
      exact mul_le_mul_of_nonneg_left (hpsi_int_le n) (sq_nonneg sigma)
    have hnonneg : 0 ≤ᶠ[ae PxiX]
        (fun z : ℝ × Covariate p chi => ψ n z.2 * z.1 ^ 2) :=
      Eventually.of_forall (fun z =>
        mul_nonneg (hψ_nonneg n z.2) (sq_nonneg z.1))
    have hENN_eq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hpsi_xi2_int n) hnonneg
    rw [← hENN_eq]
    exact ENNReal.ofReal_le_ofReal hreal_bound
  have hseq_iSup : ∀ z : ℝ × Covariate p chi,
      (⨆ n, seq n z) = ENNReal.ofReal ((h z.2) ^ 2 * z.1 ^ 2) := by
    intro z
    apply le_antisymm
    · refine iSup_le fun n => ?_
      dsimp only [seq]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hψ_le_sq n z.2) (sq_nonneg z.1))
    · rcases exists_nat_ge ((h z.2) ^ 2) with ⟨n, hn⟩
      have hmin : ψ n z.2 = (h z.2) ^ 2 := min_eq_left hn
      have hterm : seq n z = ENNReal.ofReal ((h z.2) ^ 2 * z.1 ^ 2) := by
        dsimp only [seq]
        rw [hmin]
      rw [← hterm]
      exact le_iSup (fun n => seq n z) n
  have hfinal_lin_eq :
      (∫⁻ z, ENNReal.ofReal ((h z.2) ^ 2 * z.1 ^ 2) ∂PxiX)
        = ⨆ n, ∫⁻ z, seq n z ∂PxiX := by
    rw [← MeasureTheory.lintegral_iSup hseq_meas hseq_mono]
    apply MeasureTheory.lintegral_congr
    intro z
    exact (hseq_iSup z).symm
  have hfinal_lin_le :
      (∫⁻ z, ENNReal.ofReal ((h z.2) ^ 2 * z.1 ^ 2) ∂PxiX)
        ≤ ENNReal.ofReal (sigma ^ 2 * ∫ x, (h x) ^ 2 ∂μ) := by
    rw [hfinal_lin_eq]
    exact iSup_le hseq_bound
  have hprod_meas : Measurable
      (fun z : ℝ × Covariate p chi => (h z.2) ^ 2 * z.1 ^ 2) := by
    have hh_meas : Measurable h := hmeas_g.sub hmeas_f
    exact ((hh_meas.pow_const 2).comp measurable_snd).mul
      (measurable_fst.pow_const 2)
  have hprod_nonneg : 0 ≤ᶠ[ae PxiX]
      (fun z : ℝ × Covariate p chi => (h z.2) ^ 2 * z.1 ^ 2) :=
    Eventually.of_forall (fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hprod_lin_lt :
      (∫⁻ z, ENNReal.ofReal ((h z.2) ^ 2 * z.1 ^ 2) ∂PxiX) < ⊤ :=
    lt_of_le_of_lt hfinal_lin_le ENNReal.ofReal_lt_top
  have hprod_fin : HasFiniteIntegral
      (fun z : ℝ × Covariate p chi => (h z.2) ^ 2 * z.1 ^ 2) PxiX :=
    (MeasureTheory.hasFiniteIntegral_iff_ofReal hprod_nonneg).2 hprod_lin_lt
  have hprod_int : Integrable
      (fun z : ℝ × Covariate p chi => (h z.2) ^ 2 * z.1 ^ 2) PxiX :=
    ⟨hprod_meas.aestronglyMeasurable, hprod_fin⟩
  have hprod_int_bound :
      (∫ z, (h z.2) ^ 2 * z.1 ^ 2 ∂PxiX)
        ≤ sigma ^ 2 * ∫ x, (h x) ^ 2 ∂μ := by
    have hENN_eq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nonneg
    have hof : ENNReal.ofReal (∫ z, (h z.2) ^ 2 * z.1 ^ 2 ∂PxiX)
        ≤ ENNReal.ofReal (sigma ^ 2 * ∫ x, (h x) ^ 2 ∂μ) := by
      rw [hENN_eq]
      exact hfinal_lin_le
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (sq_nonneg sigma) hh2_nonneg)).1 hof
  have bern_four_le : ∀ (u v : Func p chi) (hu : u ∈ F) (hv : v ∈ F),
      (∫ x, (u x - v x) ^ 4 ∂μ) ≤ L * ∫ x, (u x - v x) ^ 2 ∂μ := by
    intro u v hu hv
    have hpow_abs := bern_power_integrable u v hu hv 2 (by norm_num)
    have h4_int : Integrable (fun x => (u x - v x) ^ 4) μ := by
      simpa [habs4] using hpow_abs
    have hmem := (hF u hu).2.sub (hF v hv).2
    have hsq_int : Integrable (fun x => (u x - v x) ^ 2) μ := hmem.integrable_sq
    have h4_nonneg : 0 ≤ᶠ[ae μ] (fun x => (u x - v x) ^ 4) :=
      Eventually.of_forall (fun x => by positivity)
    have h2_nonneg : 0 ≤ᶠ[ae μ] (fun x => (u x - v x) ^ 2) :=
      Eventually.of_forall (fun x => sq_nonneg _)
    have hENN4 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal h4_int h4_nonneg
    have hENN2 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hsq_int h2_nonneg
    have hb := hBern 2 (by norm_num) u hu v hv
    have hb' : (∫⁻ x, ENNReal.ofReal ((u x - v x) ^ 4) ∂μ)
        ≤ ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal ((u x - v x) ^ 2) ∂μ := by
      simpa [habs4] using hb
    have hsb_nonneg : 0 ≤ ∫ x, (u x - v x) ^ 2 ∂μ :=
      integral_nonneg (fun x => sq_nonneg _)
    have hof : ENNReal.ofReal (∫ x, (u x - v x) ^ 4 ∂μ)
        ≤ ENNReal.ofReal (L * ∫ x, (u x - v x) ^ 2 ∂μ) := by
      rw [hENN4]
      refine le_trans hb' ?_
      rw [← hENN2]
      rw [← ENNReal.ofReal_mul hL.le]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL.le hsb_nonneg)).1 hof
  have hp0_sq_int : Integrable (fun x => (p0 x) ^ 2) μ :=
    (hfstar_mem.sub hf_mem).integrable_sq
  have hq0_sq_int : Integrable (fun x => (q0 x) ^ 2) μ :=
    (hfstar_mem.sub hg_mem).integrable_sq
  let d : ℝ := l2Dist μ g fstar
  have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
  have hd_le_delta : d ≤ delta := hg_fstar
  have hgstar_sq_int : Integrable (fun x => (g x - fstar x) ^ 2) μ :=
    (hg_mem.sub hfstar_mem).integrable_sq
  have hgstar_sq_nonneg : 0 ≤ ∫ x, (g x - fstar x) ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg _)
  have hd_sq : d ^ 2 = ∫ x, (g x - fstar x) ^ 2 ∂μ := by
    have hENN := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgstar_sq_int
      (Eventually.of_forall (fun x => sq_nonneg (g x - fstar x)))
    dsimp only [d]
    unfold l2Dist
    rw [← hENN]
    simp [ENNReal.toReal_ofReal hgstar_sq_nonneg, Real.sq_sqrt hgstar_sq_nonneg]
  have hq0_sq_eq_d : (∫ x, (q0 x) ^ 2 ∂μ) = d ^ 2 := by
    rw [hd_sq]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    dsimp only [q0]
    ring
  have hh_sq_eq_r2 : (∫ x, (h x) ^ 2 ∂μ) = (l2Dist μ f g) ^ 2 := by
    rw [hr_sq]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    dsimp only [h]
    ring
  have hp0_sq_int_le : (∫ x, (p0 x) ^ 2 ∂μ) ≤
      2 * ((l2Dist μ f g) ^ 2 + d ^ 2) := by
    have hbound_int : Integrable (fun x =>
        2 * ((h x) ^ 2 + (q0 x) ^ 2)) μ := by
      exact (hh2_int.add hq0_sq_int).const_mul 2
    have hmono := MeasureTheory.integral_mono_ae hp0_sq_int hbound_int ?_
    · refine le_trans hmono ?_
      have hadd : (∫ x, (h x) ^ 2 + (q0 x) ^ 2 ∂μ) =
          (∫ x, (h x) ^ 2 ∂μ) + ∫ x, (q0 x) ^ 2 ∂μ :=
        MeasureTheory.integral_add hh2_int hq0_sq_int
      have htwo : (∫ x, 2 * ((h x) ^ 2 + (q0 x) ^ 2) ∂μ) =
          2 * ((∫ x, (h x) ^ 2 ∂μ) + ∫ x, (q0 x) ^ 2 ∂μ) := by
        rw [MeasureTheory.integral_const_mul, hadd]
      rw [htwo, hh_sq_eq_r2, hq0_sq_eq_d]
    · filter_upwards with x
      have hp0eq : p0 x = h x + q0 x := by
        dsimp only [p0, h, q0]
        ring
      rw [hp0eq]
      nlinarith [sq_nonneg (h x + q0 x), sq_nonneg (h x - q0 x)]
  have hp0_four_int_le : (∫ x, (p0 x) ^ 4 ∂μ) ≤
      L * ∫ x, (p0 x) ^ 2 ∂μ := by
    simpa [p0] using bern_four_le fstar f hfstar hf
  have hq0_four_int_le : (∫ x, (q0 x) ^ 4 ∂μ) ≤
      L * ∫ x, (q0 x) ^ 2 ∂μ := by
    simpa [q0] using bern_four_le fstar g hfstar hg
  have hu_sq_int_le : (∫ x, ((p0 x) ^ 2 - (q0 x) ^ 2) ^ 2 ∂μ) ≤
      L * ((∫ x, (p0 x) ^ 2 ∂μ) + ∫ x, (q0 x) ^ 2 ∂μ) := by
    have hfour_sum_int : Integrable
        (fun x => (p0 x) ^ 4 + (q0 x) ^ 4) μ :=
      hp0_4_int.add hq0_4_int
    have hmono := MeasureTheory.integral_mono_ae hu_sq_int hfour_sum_int ?_
    · have hadd : (∫ x, (p0 x) ^ 4 + (q0 x) ^ 4 ∂μ) =
          (∫ x, (p0 x) ^ 4 ∂μ) + ∫ x, (q0 x) ^ 4 ∂μ :=
        MeasureTheory.integral_add hp0_4_int hq0_4_int
      rw [hadd] at hmono
      refine le_trans hmono ?_
      have hsum_le : (∫ x, (p0 x) ^ 4 ∂μ) + ∫ x, (q0 x) ^ 4 ∂μ
          ≤ L * ((∫ x, (p0 x) ^ 2 ∂μ) + ∫ x, (q0 x) ^ 2 ∂μ) := by
        nlinarith [hp0_four_int_le, hq0_four_int_le]
      exact hsum_le
    · filter_upwards with x
      have ha : 0 ≤ (p0 x) ^ 2 := sq_nonneg _
      have hb : 0 ≤ (q0 x) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg ((p0 x) ^ 2 + (q0 x) ^ 2),
        sq_nonneg ((p0 x) ^ 2 - (q0 x) ^ 2)]
  have hA_meas : Measurable A := by
    have hp0_meas : Measurable p0 := hmeas_fstar.sub hmeas_f
    have hq0_meas : Measurable q0 := hmeas_fstar.sub hmeas_g
    exact ((hp0_meas.pow_const 2).sub (hq0_meas.pow_const 2)).div_const _
  have hu_int : Integrable (fun x => (p0 x) ^ 2 - (q0 x) ^ 2) μ :=
    hu_mem2.integrable (by norm_num)
  have hA_intμ : Integrable A μ := by
    have htmp := hu_int.mul_const (1 / l2Dist μ f g)
    convert htmp using 1
    funext x
    dsimp only [A, p0, q0]
    rw [div_eq_mul_inv]
    ring
  have hA2_intμ : Integrable (fun x => (A x) ^ 2) μ := by
    have htmp := hu_sq_int.mul_const (1 / (l2Dist μ f g) ^ 2)
    convert htmp using 1
    funext x
    dsimp only [A, p0, q0]
    field_simp [hrpos.ne']
  have hd_sq_mul : 9 * d ^ 2 ≤ (l2Dist μ f g) ^ 2 := by
    have h3d : 3 * d ≤ l2Dist μ f g := by nlinarith [hr3, hd_le_delta]
    nlinarith [sq_nonneg (3 * d), sq_nonneg (l2Dist μ f g)]
  have hA2_bound : (∫ x, (A x) ^ 2 ∂μ) ≤ 4 * L := by
    have hr2pos : 0 < (l2Dist μ f g) ^ 2 := sq_pos_of_pos hrpos
    have hu2_eq : (∫ x, (A x) ^ 2 ∂μ)
        = (1 / (l2Dist μ f g) ^ 2) *
            ∫ x, ((p0 x) ^ 2 - (q0 x) ^ 2) ^ 2 ∂μ := by
      have hfn : (fun x => (A x) ^ 2) =
          fun x => (1 / (l2Dist μ f g) ^ 2) *
            ((p0 x) ^ 2 - (q0 x) ^ 2) ^ 2 := by
        funext x
        dsimp only [A]
        field_simp [hrpos.ne']
        ring
      rw [hfn, MeasureTheory.integral_const_mul]
    have hsum_sq_le : (∫ x, (p0 x) ^ 2 ∂μ) + ∫ x, (q0 x) ^ 2 ∂μ
        ≤ 2 * (l2Dist μ f g) ^ 2 + 3 * d ^ 2 := by
      nlinarith [hp0_sq_int_le, hq0_sq_eq_d]
    have hinside : (∫ x, ((p0 x) ^ 2 - (q0 x) ^ 2) ^ 2 ∂μ)
        ≤ 4 * L * (l2Dist μ f g) ^ 2 := by
      have h1 : (∫ x, ((p0 x) ^ 2 - (q0 x) ^ 2) ^ 2 ∂μ)
          ≤ L * (2 * (l2Dist μ f g) ^ 2 + 3 * d ^ 2) := by
        exact le_trans hu_sq_int_le (mul_le_mul_of_nonneg_left hsum_sq_le hL.le)
      have h2 : 2 * (l2Dist μ f g) ^ 2 + 3 * d ^ 2
          ≤ 4 * (l2Dist μ f g) ^ 2 := by nlinarith [hd_sq_mul]
      exact le_trans h1 (by
        calc
          L * (2 * (l2Dist μ f g) ^ 2 + 3 * d ^ 2)
              ≤ L * (4 * (l2Dist μ f g) ^ 2) :=
                mul_le_mul_of_nonneg_left h2 hL.le
          _ = 4 * L * (l2Dist μ f g) ^ 2 := by ring)
    rw [hu2_eq]
    calc
      (1 / (l2Dist μ f g) ^ 2) *
          ∫ x, ((p0 x) ^ 2 - (q0 x) ^ 2) ^ 2 ∂μ
          ≤ (1 / (l2Dist μ f g) ^ 2) *
              (4 * L * (l2Dist μ f g) ^ 2) :=
            mul_le_mul_of_nonneg_left hinside (by positivity)
      _ = 4 * L := by
            field_simp [hrpos.ne']
  have hh_mem2 : MemLp h 2 μ := hg_mem.sub hf_mem
  have hh_snd_memP : MemLp (fun z : ℝ × Covariate p chi => h z.2) 2 PxiX :=
    hh_mem2.comp_measurePreserving hpres
  have hhxi_int : Integrable (fun z : ℝ × Covariate p chi => h z.2 * z.1) PxiX := by
    simpa only [Pi.mul_apply] using
      (hh_snd_memP.integrable_mul hxi_memP :
        Integrable ((fun z : ℝ × Covariate p chi => h z.2) *
          (fun z : ℝ × Covariate p chi => z.1)) PxiX)
  have hB_intP : Integrable B PxiX := by
    have hfn : B = fun z : ℝ × Covariate p chi =>
        (2 / l2Dist μ f g) * (h z.2 * z.1) := by
      funext z
      dsimp only [B, h]
      ring
    rw [hfn]
    exact hhxi_int.const_mul _
  have hB2_intP : Integrable (fun z => (B z) ^ 2) PxiX := by
    have hfn : (fun z : ℝ × Covariate p chi => (B z) ^ 2) =
        fun z => (4 / (l2Dist μ f g) ^ 2) * ((h z.2) ^ 2 * z.1 ^ 2) := by
      funext z
      dsimp only [B, h]
      field_simp [hrpos.ne']
      ring
    rw [hfn]
    exact hprod_int.const_mul _
  have hB2_bound : (∫ z, (B z) ^ 2 ∂PxiX) ≤ 4 * sigma ^ 2 := by
    have hfn : (∫ z, (B z) ^ 2 ∂PxiX)
        = (4 / (l2Dist μ f g) ^ 2) *
            ∫ z, (h z.2) ^ 2 * z.1 ^ 2 ∂PxiX := by
      have hfeq : (fun z : ℝ × Covariate p chi => (B z) ^ 2) =
          fun z => (4 / (l2Dist μ f g) ^ 2) * ((h z.2) ^ 2 * z.1 ^ 2) := by
        funext z
        dsimp only [B, h]
        field_simp [hrpos.ne']
        ring
      rw [hfeq, MeasureTheory.integral_const_mul]
    rw [hfn]
    have hcoef_nonneg : 0 ≤ 4 / (l2Dist μ f g) ^ 2 := by positivity
    calc
      (4 / (l2Dist μ f g) ^ 2) *
          ∫ z, (h z.2) ^ 2 * z.1 ^ 2 ∂PxiX
          ≤ (4 / (l2Dist μ f g) ^ 2) *
              (sigma ^ 2 * ∫ x, (h x) ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_left hprod_int_bound hcoef_nonneg
      _ = 4 * sigma ^ 2 := by
            rw [hh_sq_eq_r2]
            field_simp [hrpos.ne']
  let cleanObs : ℝ × Covariate p chi → Covariate p chi × ℝ := fun z =>
    (z.2, fstar z.2 + z.1)
  have hclean_meas : Measurable cleanObs :=
    Measurable.prodMk measurable_snd ((hmeas_fstar.comp measurable_snd).add measurable_fst)
  have push_integrable : ∀ (G : Covariate p chi × ℝ → ℝ), Measurable G →
      Integrable (fun z : ℝ × Covariate p chi => G (cleanObs z)) PxiX →
      Integrable G (PxiX.map cleanObs) := by
    intro G hG hGint
    exact (MeasureTheory.integrable_map_measure
      hG.aestronglyMeasurable hclean_meas.aemeasurable).2
      (by simpa [Function.comp_def] using hGint)
  have hA_mem2 : MemLp A 2 μ := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq hA_meas.aestronglyMeasurable]
    exact hA2_intμ
  have hA_snd_memP : MemLp (fun z : ℝ × Covariate p chi => A z.2) 2 PxiX :=
    hA_mem2.comp_measurePreserving hpres
  have hA_snd_intP : Integrable (fun z : ℝ × Covariate p chi => A z.2) PxiX :=
    hA_snd_memP.integrable (by norm_num)
  have hZ_comp_intP : Integrable
      (fun z : ℝ × Covariate p chi => normalizedLossDiff μ f g (cleanObs z)) PxiX := by
    have heq : (fun z : ℝ × Covariate p chi => normalizedLossDiff μ f g (cleanObs z)) =
        fun z => A z.2 + B z := by
      funext z
      exact hZcomp z
    rw [heq]
    exact hA_snd_intP.add hB_intP
  have hAB_intP : Integrable (fun z : ℝ × Covariate p chi => A z.2 * B z) PxiX := by
    have hfn : (fun z : ℝ × Covariate p chi => A z.2 * B z) =
        fun z => (2 / (l2Dist μ f g) ^ 2) * (φ z.2 * z.1) := by
      funext z
      dsimp only [A, B, φ, p0, q0, h]
      field_simp [hrpos.ne']
    rw [hfn]
    exact hφxi_int.const_mul _
  have hAB_zero : (∫ z, A z.2 * B z ∂PxiX) = 0 := by
    have hfn : (fun z : ℝ × Covariate p chi => A z.2 * B z) =
        fun z => (2 / (l2Dist μ f g) ^ 2) * (φ z.2 * z.1) := by
      funext z
      dsimp only [A, B, φ, p0, q0, h]
      field_simp [hrpos.ne']
    rw [hfn, MeasureTheory.integral_const_mul, hweighted_xi_zero, mul_zero]
  have hA2_comp_intP : Integrable
      (fun z : ℝ × Covariate p chi => (A z.2) ^ 2) PxiX :=
    hA_snd_memP.integrable_sq
  have hZ2_comp_intP : Integrable
      (fun z : ℝ × Covariate p chi => (normalizedLossDiff μ f g (cleanObs z)) ^ 2) PxiX := by
    have heq : (fun z : ℝ × Covariate p chi =>
        (normalizedLossDiff μ f g (cleanObs z)) ^ 2) =
        fun z => (A z.2) ^ 2 + 2 * (A z.2 * B z) + (B z) ^ 2 := by
      funext z
      rw [hZcomp z]
      ring
    rw [heq]
    exact (hA2_comp_intP.add (hAB_intP.const_mul 2)).add hB2_intP
  have hZ_intPclean : Integrable (normalizedLossDiff μ f g) (PxiX.map cleanObs) :=
    push_integrable (normalizedLossDiff μ f g) hmeasZ hZ_comp_intP
  have hZ2_meas : Measurable
      (fun y : Covariate p chi × ℝ => (normalizedLossDiff μ f g y) ^ 2) :=
    hmeasZ.pow_const 2
  have hZ2_intPclean : Integrable
      (fun y : Covariate p chi × ℝ => (normalizedLossDiff μ f g y) ^ 2)
      (PxiX.map cleanObs) :=
    push_integrable (fun y => (normalizedLossDiff μ f g y) ^ 2) hZ2_meas hZ2_comp_intP
  have hPclean_univ : (PxiX.map cleanObs) Set.univ = 1 := by
    rw [MeasureTheory.Measure.map_apply hclean_meas MeasurableSet.univ]
    simp
  haveI : IsFiniteMeasure (PxiX.map cleanObs) :=
    ⟨by rw [hPclean_univ]; exact ENNReal.one_lt_top⟩
  have hPclean_real_univ : (PxiX.map cleanObs).real Set.univ = 1 := by
    simp [MeasureTheory.Measure.real, hPclean_univ]
  have hh_weighted_zero : (∫ z, h z.2 * z.1 ∂PxiX) = 0 := by
    have hh_snd_strong := strong_snd_comp h (hmeas_g.sub hmeas_f)
    have hpull_h := MeasureTheory.condExp_mul_of_stronglyMeasurable_left
      (μ := PxiX) (m := mσ) (f := fun z : ℝ × Covariate p chi => h z.2)
      (g := fun z : ℝ × Covariate p chi => z.1)
      hh_snd_strong hhxi_int hP_int_xi
    have hzero_h_ae :
        (fun z : ℝ × Covariate p chi => h z.2 * PxiX[(fun z => z.1)|mσ] z)
          =ᶠ[ae PxiX] 0 := by
      filter_upwards [hcond_zero] with z hz
      rw [← hz]
      simp
    calc
      (∫ z, h z.2 * z.1 ∂PxiX)
          = ∫ z, PxiX[(fun z : ℝ × Covariate p chi => h z.2 * z.1)|mσ] z ∂PxiX := by
              rw [MeasureTheory.integral_condExp hm_le]
      _ = ∫ z, h z.2 * PxiX[(fun z => z.1)|mσ] z ∂PxiX :=
              MeasureTheory.integral_congr_ae hpull_h
      _ = 0 := by
              rw [MeasureTheory.integral_congr_ae hzero_h_ae]
              simp
  have hB_zero : (∫ z, B z ∂PxiX) = 0 := by
    have hfn : B = fun z : ℝ × Covariate p chi =>
        (2 / l2Dist μ f g) * (h z.2 * z.1) := by
      funext z
      dsimp only [B, h]
      ring
    rw [hfn, MeasureTheory.integral_const_mul, hh_weighted_zero, mul_zero]
  have hA_snd_integral : (∫ z, A z.2 ∂PxiX) = ∫ x, A x ∂μ := by
    rw [← hP_map]
    have hmapA := MeasureTheory.integral_map
      (μ := PxiX)
      (φ := (Prod.snd : ℝ × Covariate p chi → Covariate p chi))
      measurable_snd.aemeasurable
      (f := A)
      (by simpa [hP_map] using hA_meas.aestronglyMeasurable)
    exact hmapA.symm
  have hZ_map_int :
      (∫ y : Covariate p chi × ℝ, normalizedLossDiff μ f g y
        ∂(PxiX.map cleanObs))
        = ∫ z, normalizedLossDiff μ f g (cleanObs z) ∂PxiX :=
    MeasureTheory.integral_map hclean_meas.aemeasurable hmeasZ.aestronglyMeasurable
  have hZ_integral_eq_A :
      (∫ y : Covariate p chi × ℝ, normalizedLossDiff μ f g y
        ∂(PxiX.map cleanObs)) = ∫ x, A x ∂μ := by
    rw [hZ_map_int]
    have heq : (fun z : ℝ × Covariate p chi => normalizedLossDiff μ f g (cleanObs z)) =
        fun z => A z.2 + B z := by
      funext z
      exact hZcomp z
    rw [heq, MeasureTheory.integral_add hA_snd_intP hB_intP,
      hA_snd_integral, hB_zero, add_zero]
  have hA_integral_eq : (∫ x, A x ∂μ) =
      ((∫ x, (p0 x) ^ 2 ∂μ) - ∫ x, (q0 x) ^ 2 ∂μ) / l2Dist μ f g := by
    have hfn : A = fun x => (1 / l2Dist μ f g) *
        ((p0 x) ^ 2 - (q0 x) ^ 2) := by
      funext x
      dsimp only [A, p0, q0]
      rw [div_eq_mul_inv]
      ring
    rw [hfn, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub hp0_sq_int hq0_sq_int]
    ring
  have hp0_lower : (∫ x, (p0 x) ^ 2 ∂μ) ≥
      (2 / 3) * (∫ x, (h x) ^ 2 ∂μ) - 2 * ∫ x, (q0 x) ^ 2 ∂μ := by
    have hbound_int : Integrable
        (fun x => (2 / 3) * (h x) ^ 2 - 2 * (q0 x) ^ 2) μ :=
      (hh2_int.const_mul (2 / 3)).sub (hq0_sq_int.const_mul 2)
    have hmono := MeasureTheory.integral_mono_ae hbound_int hp0_sq_int ?_
    · have hbound_eq : (∫ x, ((2 / 3) * (h x) ^ 2 - 2 * (q0 x) ^ 2) ∂μ) =
          (2 / 3) * ∫ x, (h x) ^ 2 ∂μ - 2 * ∫ x, (q0 x) ^ 2 ∂μ := by
        rw [MeasureTheory.integral_sub (hh2_int.const_mul (2 / 3))
            (hq0_sq_int.const_mul 2),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      simpa [hbound_eq] using hmono
    · filter_upwards with x
      have hp0eq : p0 x = h x + q0 x := by
        dsimp only [p0, h, q0]
        ring
      rw [hp0eq]
      nlinarith [sq_nonneg (h x + 3 * q0 x)]
  have hnum_ge : ((∫ x, (p0 x) ^ 2 ∂μ) - ∫ x, (q0 x) ^ 2 ∂μ)
      ≥ l2Dist μ f g * delta := by
    have hge : (∫ x, (p0 x) ^ 2 ∂μ) - ∫ x, (q0 x) ^ 2 ∂μ
        ≥ (l2Dist μ f g) ^ 2 / 3 := by
      nlinarith [hp0_lower, hh_sq_eq_r2, hq0_sq_eq_d, hd_sq_mul]
    have hsq_ge : (l2Dist μ f g) ^ 2 / 3 ≥ l2Dist μ f g * delta := by
      nlinarith [hr3]
    exact le_trans hsq_ge hge
  have hm_ge_delta : delta ≤
      (∫ y : Covariate p chi × ℝ, normalizedLossDiff μ f g y
        ∂(PxiX.map cleanObs)) := by
    rw [hZ_integral_eq_A, hA_integral_eq]
    rw [le_div_iff₀ hrpos]
    nlinarith [hnum_ge]
  have hmean_centered :
      (∫ y : Covariate p chi × ℝ,
        normalizedLossDiff μ f g y -
          (∫ z : Covariate p chi × ℝ, normalizedLossDiff μ f g z
            ∂(PxiX.map cleanObs)) ∂(PxiX.map cleanObs)) = 0 := by
    rw [MeasureTheory.integral_sub hZ_intPclean (integrable_const _)]
    have hcint : (∫ _ : Covariate p chi × ℝ,
        (∫ z : Covariate p chi × ℝ, normalizedLossDiff μ f g z
          ∂(PxiX.map cleanObs)) ∂(PxiX.map cleanObs)) =
        ∫ z : Covariate p chi × ℝ, normalizedLossDiff μ f g z
          ∂(PxiX.map cleanObs) := by
      simp [MeasureTheory.Measure.real, hPclean_univ]
    rw [hcint, sub_self]
  have hA2_snd_integral :
      (∫ z, (A z.2) ^ 2 ∂PxiX) = ∫ x, (A x) ^ 2 ∂μ := by
    rw [← hP_map]
    have hmapA2 := MeasureTheory.integral_map
      (μ := PxiX)
      (φ := (Prod.snd : ℝ × Covariate p chi → Covariate p chi))
      measurable_snd.aemeasurable
      (f := fun x => (A x) ^ 2)
      (by simpa [hP_map] using hA2_intμ.aestronglyMeasurable)
    exact hmapA2.symm
  have hZ2_map_int :
      (∫ y : Covariate p chi × ℝ, (normalizedLossDiff μ f g y) ^ 2
        ∂(PxiX.map cleanObs))
        = ∫ z, (normalizedLossDiff μ f g (cleanObs z)) ^ 2 ∂PxiX :=
    MeasureTheory.integral_map hclean_meas.aemeasurable hZ2_meas.aestronglyMeasurable
  have hZ2_integral_eq :
      (∫ y : Covariate p chi × ℝ, (normalizedLossDiff μ f g y) ^ 2
        ∂(PxiX.map cleanObs))
        = (∫ x, (A x) ^ 2 ∂μ) + ∫ z, (B z) ^ 2 ∂PxiX := by
    rw [hZ2_map_int]
    have heq : (fun z : ℝ × Covariate p chi =>
        (normalizedLossDiff μ f g (cleanObs z)) ^ 2) =
        fun z => (A z.2) ^ 2 + 2 * (A z.2 * B z) + (B z) ^ 2 := by
      funext z
      rw [hZcomp z]
      ring
    rw [heq]
    have hsplit1 : (∫ z : ℝ × Covariate p chi,
        (A z.2) ^ 2 + 2 * (A z.2 * B z) + (B z) ^ 2 ∂PxiX)
        = (∫ z : ℝ × Covariate p chi,
            (A z.2) ^ 2 + 2 * (A z.2 * B z) ∂PxiX)
          + ∫ z : ℝ × Covariate p chi, (B z) ^ 2 ∂PxiX := by
      simpa only [Pi.add_apply] using MeasureTheory.integral_add
        (hA2_comp_intP.add (hAB_intP.const_mul 2)) hB2_intP
    have hsplit2 : (∫ z : ℝ × Covariate p chi,
        (A z.2) ^ 2 + 2 * (A z.2 * B z) ∂PxiX)
        = (∫ z : ℝ × Covariate p chi, (A z.2) ^ 2 ∂PxiX)
          + ∫ z : ℝ × Covariate p chi, 2 * (A z.2 * B z) ∂PxiX := by
      simpa only [Pi.add_apply] using MeasureTheory.integral_add
        hA2_comp_intP (hAB_intP.const_mul 2)
    have hsplit3 : (∫ z : ℝ × Covariate p chi, 2 * (A z.2 * B z) ∂PxiX)
        = 2 * ∫ z : ℝ × Covariate p chi, A z.2 * B z ∂PxiX :=
      MeasureTheory.integral_const_mul 2 (fun z : ℝ × Covariate p chi => A z.2 * B z)
    rw [hsplit1, hsplit2, hsplit3, hAB_zero, mul_zero, add_zero,
      hA2_snd_integral]
  have hZ2_bound :
      (∫ y : Covariate p chi × ℝ, (normalizedLossDiff μ f g y) ^ 2
        ∂(PxiX.map cleanObs)) ≤ 4 * (L + sigma ^ 2) := by
    rw [hZ2_integral_eq]
    nlinarith [hA2_bound, hB2_bound]
  have hZsubsq_int : Integrable
      (fun y : Covariate p chi × ℝ =>
        (normalizedLossDiff μ f g y -
          (∫ z : Covariate p chi × ℝ, normalizedLossDiff μ f g z
            ∂(PxiX.map cleanObs))) ^ 2)
      (PxiX.map cleanObs) := by
    let mm : ℝ := ∫ z : Covariate p chi × ℝ, normalizedLossDiff μ f g z
      ∂(PxiX.map cleanObs)
    have hfn : (fun y : Covariate p chi × ℝ =>
        (normalizedLossDiff μ f g y - mm) ^ 2) =
        fun y => (normalizedLossDiff μ f g y) ^ 2 -
          2 * mm * normalizedLossDiff μ f g y + mm ^ 2 := by
      funext y
      ring
    change Integrable (fun y : Covariate p chi × ℝ =>
      (normalizedLossDiff μ f g y - mm) ^ 2) (PxiX.map cleanObs)
    rw [hfn]
    exact (hZ2_intPclean.sub (hZ_intPclean.const_mul (2 * mm))).add (integrable_const _)
  have hvar_bound :
      (∫ y : Covariate p chi × ℝ,
        (normalizedLossDiff μ f g y -
          (∫ z : Covariate p chi × ℝ, normalizedLossDiff μ f g z
            ∂(PxiX.map cleanObs))) ^ 2 ∂(PxiX.map cleanObs))
        ≤ 4 * (L + sigma ^ 2) := by
    let mm : ℝ := ∫ z : Covariate p chi × ℝ, normalizedLossDiff μ f g z
      ∂(PxiX.map cleanObs)
    have hsub_eq :
        (∫ y : Covariate p chi × ℝ,
          (normalizedLossDiff μ f g y - mm) ^ 2
          ∂(PxiX.map cleanObs)) =
          (∫ y : Covariate p chi × ℝ, (normalizedLossDiff μ f g y) ^ 2
            ∂(PxiX.map cleanObs)) - mm ^ 2 := by
      have hfn : (fun y : Covariate p chi × ℝ =>
          (normalizedLossDiff μ f g y - mm) ^ 2) =
          fun y => (normalizedLossDiff μ f g y) ^ 2 -
            2 * mm * normalizedLossDiff μ f g y + mm ^ 2 := by
        funext y
        ring
      rw [hfn]
      have h1 : Integrable (fun y : Covariate p chi × ℝ =>
          (normalizedLossDiff μ f g y) ^ 2 -
            2 * mm * normalizedLossDiff μ f g y)
          (PxiX.map cleanObs) :=
        hZ2_intPclean.sub (hZ_intPclean.const_mul (2 * mm))
      rw [MeasureTheory.integral_add h1 (integrable_const _),
        MeasureTheory.integral_sub hZ2_intPclean (hZ_intPclean.const_mul (2 * mm)),
        MeasureTheory.integral_const_mul]
      have h1int : (∫ y : Covariate p chi × ℝ,
          normalizedLossDiff μ f g y ∂(PxiX.map cleanObs)) = mm := rfl
      have hc : (∫ _ : Covariate p chi × ℝ, mm ^ 2
          ∂(PxiX.map cleanObs)) = mm ^ 2 := by
        simp [MeasureTheory.Measure.real, hPclean_univ]
      rw [h1int, hc]
      ring
    change (∫ y : Covariate p chi × ℝ,
      (normalizedLossDiff μ f g y - mm) ^ 2 ∂(PxiX.map cleanObs)) ≤ _
    rw [hsub_eq]
    have hle := hZ2_bound
    nlinarith [sq_nonneg mm]
  refine ⟨⟨hrpos, hmeasZ⟩, ?_⟩
  refine ⟨⟨hZ_intPclean, hZ2_intPclean, hmean_centered⟩, ?_⟩
  exact ⟨hm_ge_delta, hvar_bound, hr_sq_le_L⟩
  /- @proof-region region.target-node.session.bddad11f64961277 end -/

end

end Statlib.Imported
-- Main formalization revision 5009f740ac3effbdc31a60e6
-- Main formalization revision ff8f7b4be0e3933b50560ddb

