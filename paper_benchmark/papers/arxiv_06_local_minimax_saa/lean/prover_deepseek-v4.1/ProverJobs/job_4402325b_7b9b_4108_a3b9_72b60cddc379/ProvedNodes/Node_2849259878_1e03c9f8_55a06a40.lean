import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1343323043_9b75a376_dc91cb6b
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_4102786802_edbdfa3c_440507a8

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
theorem kernel_orthogonal_fiber_risk_continuity_1e03c9f8 : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d) (n : ℕ) (hn : 1 ≤ n)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef)
    (pi : Policy d n Omega)
    (s0 : Vec d),
    Continuous (fun v : { v : Vec d // ∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w v = 0 } =>
      let s : Vec d := s0 + (v : Vec d)
      ∫ x : Fin n → Vec d,
        (supportFunction Omega (localMean n mu s) -
          eucDot (pi.1 x).1 (localMean n mu s))
        ∂(sampleMeasure n (localMean n mu s) Sigma)) := by
  /- @proof-region region.target-node.session.f2ffa9a22ad04ba0 begin -/
  intro d Omega hOmega_compact hOmega_zero mu n hn Sigma hSigma_symm hSigma_psd pi s0
  classical
  rw [continuous_iff_continuousAt]
  intro v0
  have hEucDot_add_left : ∀ x y z : Vec d, eucDot (x + y) z = eucDot x z + eucDot y z := by
    intro x y z
    simp only [eucDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hEucDot_add_right : ∀ x y z : Vec d, eucDot x (y + z) = eucDot x y + eucDot x z := by
    intro x y z
    simp only [eucDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hEucDot_smul_left : ∀ (c : ℝ) (x z : Vec d), eucDot (c • x) z = c * eucDot x z := by
    intro c x z
    simp only [eucDot, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hEucDot_smul_right : ∀ (c : ℝ) (x z : Vec d), eucDot x (c • z) = c * eucDot x z := by
    intro c x z
    simp only [eucDot, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hEucDot_comm : ∀ x y : Vec d, eucDot x y = eucDot y x := by
    intro x y
    unfold eucDot
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hEucDot_self_nonneg : ∀ x : Vec d, 0 ≤ eucDot x x := by
    intro x
    unfold eucDot
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  have hEucNorm_sq : ∀ x : Vec d, eucNorm x ^ 2 = eucDot x x := by
    intro x
    unfold eucNorm
    exact Real.sq_sqrt (hEucDot_self_nonneg x)
  have hEucNorm_nonneg : ∀ x : Vec d, 0 ≤ eucNorm x := fun x => Real.sqrt_nonneg _
  have hcontinuous_eucNorm : Continuous (fun x : Vec d => eucNorm x) := by
    unfold eucNorm eucDot
    refine Real.continuous_sqrt.comp ?_
    refine continuous_finset_sum _ (fun i _ => ?_)
    exact (continuous_apply i).mul (continuous_apply i)
  have hcs : ∀ x y : Vec d, |eucDot x y| ≤ eucNorm x * eucNorm y := by
    intro x y
    have hsum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun i : Fin d => x i) (fun i : Fin d => y i)
    have hsq : (eucDot x y) ^ 2 ≤ eucDot x x * eucDot y y := by
      simpa [eucDot, sq] using hsum
    have hsq2 : (eucDot x y) ^ 2 ≤ (eucNorm x * eucNorm y) ^ 2 := by
      rw [mul_pow, hEucNorm_sq x, hEucNorm_sq y]
      exact hsq
    have hb : 0 ≤ eucNorm x * eucNorm y := mul_nonneg (hEucNorm_nonneg x) (hEucNorm_nonneg y)
    have habs := (sq_le_sq).mp hsq2
    simpa [abs_of_nonneg hb] using habs
  have hEucNorm_zero : eucNorm (0 : Vec d) = 0 := by
    simp [eucNorm, eucDot]
  have hcont_eucDot_right : ∀ z : Vec d, Continuous (fun x : Vec d => eucDot x z) := by
    intro z
    unfold eucDot
    exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)
  have hcont_eucDot_left : ∀ z : Vec d, Continuous (fun x : Vec d => eucDot z x) := by
    intro z
    unfold eucDot
    exact continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i))
  have hval_meas : Measurable (fun x : Fin n → Vec d => (pi.1 x).1) := by
    exact (continuous_subtype_val).measurable.comp pi.2
  obtain ⟨C, hC⟩ := hOmega_compact.exists_bound_of_continuousOn
    (f := fun w : Vec d => eucNorm w) hcontinuous_eucNorm.continuousOn
  let R : ℝ := max C 0
  have hR_nonneg : 0 ≤ R := le_max_right C 0
  have hR_bound : ∀ w ∈ Omega, eucNorm w ≤ R := by
    intro w hw
    have h1 := hC w hw
    have h2 : ‖eucNorm w‖ = eucNorm w := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hEucNorm_nonneg w)]
    rw [h2] at h1
    exact h1.trans (le_max_left C 0)
  haveI hOmega_ne : Nonempty Omega := ⟨⟨0, hOmega_zero⟩⟩
  have hsupp_le : ∀ z : Vec d, supportFunction Omega z ≤ R * eucNorm z := by
    intro z
    unfold supportFunction
    refine ciSup_le ?_
    intro w
    have h1 : |eucDot (w : Vec d) z| ≤ eucNorm (w : Vec d) * eucNorm z := hcs _ _
    have h2 : eucNorm (w : Vec d) ≤ R := hR_bound (w : Vec d) w.2
    have h3 : eucNorm (w : Vec d) * eucNorm z ≤ R * eucNorm z :=
      mul_le_mul_of_nonneg_right h2 (hEucNorm_nonneg z)
    exact (le_abs_self _).trans (h1.trans h3)
  have hsupp_nonneg : ∀ z : Vec d, 0 ≤ supportFunction Omega z := by
    intro z
    unfold supportFunction
    have hbdd : BddAbove (Set.range (fun w : Omega => eucDot (w : Vec d) z)) := by
      refine ⟨R * eucNorm z, ?_⟩
      rintro _ ⟨w, rfl⟩
      have h1 : |eucDot (w : Vec d) z| ≤ eucNorm (w : Vec d) * eucNorm z := hcs _ _
      have h2 : eucNorm (w : Vec d) ≤ R := hR_bound (w : Vec d) w.2
      have h3 : eucNorm (w : Vec d) * eucNorm z ≤ R * eucNorm z :=
        mul_le_mul_of_nonneg_right h2 (hEucNorm_nonneg z)
      exact (le_abs_self _).trans (h1.trans h3)
    have h0 : eucDot ((⟨0, hOmega_zero⟩ : Omega) : Vec d) z = 0 := by
      simp [eucDot]
    rw [← h0]
    exact le_ciSup hbdd ⟨0, hOmega_zero⟩
  have hsupp_abs : ∀ z : Vec d, |supportFunction Omega z| ≤ R * eucNorm z := by
    intro z
    rw [abs_of_nonneg (hsupp_nonneg z)]
    exact hsupp_le z
  have hF_abs : ∀ (z : Vec d) (x : Fin n → Vec d),
      |supportFunction Omega z - eucDot (pi.1 x).1 z| ≤ 2 * R * eucNorm z := by
    intro z x
    have h1 : |supportFunction Omega z| ≤ R * eucNorm z := hsupp_abs z
    have h2 : |eucDot (pi.1 x).1 z| ≤ R * eucNorm z := by
      have ha : |eucDot (pi.1 x).1 z| ≤ eucNorm (pi.1 x).1 * eucNorm z := hcs _ _
      have hb : eucNorm (pi.1 x).1 ≤ R := hR_bound (pi.1 x).1 (pi.1 x).2
      have hc : eucNorm (pi.1 x).1 * eucNorm z ≤ R * eucNorm z :=
        mul_le_mul_of_nonneg_right hb (hEucNorm_nonneg z)
      exact ha.trans hc
    calc |supportFunction Omega z - eucDot (pi.1 x).1 z|
        = |supportFunction Omega z + (- eucDot (pi.1 x).1 z)| := by ring_nf
      _ ≤ |supportFunction Omega z| + |- eucDot (pi.1 x).1 z| := abs_add_le _ _
      _ = |supportFunction Omega z| + |eucDot (pi.1 x).1 z| := by rw [abs_neg]
      _ ≤ R * eucNorm z + R * eucNorm z := add_le_add h1 h2
      _ = 2 * R * eucNorm z := by ring
  have hF_meas : ∀ z : Vec d, Measurable (fun x : Fin n → Vec d =>
      supportFunction Omega z - eucDot (pi.1 x).1 z) := by
    intro z
    exact measurable_const.sub ((hcont_eucDot_right z).measurable.comp hval_meas)
  have hF_integrable : ∀ (z : Vec d) (ν : Measure (Fin n → Vec d)) [IsFiniteMeasure ν],
      Integrable (fun x : Fin n → Vec d => supportFunction Omega z - eucDot (pi.1 x).1 z) ν := by
    intro z ν hν
    refine Integrable.of_bound (hF_meas z).aestronglyMeasurable (2 * R * eucNorm z) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hF_abs z x
  have hM_psd : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
    have hsum : Sigma + Sigma.transpose = (2 : ℝ) • Sigma := by
      rw [hSigma_symm]
      simp [two_smul]
    rw [hsum, smul_smul]
    have h1 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [h1, one_smul]
    exact hSigma_psd
  have hgaussian_prob : ∀ z : Vec d,
      IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure z Sigma) := by
    intro z
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hM_psd]
    apply Measure.isProbabilityMeasure_map
    have hf_cont : Continuous (fun y : Vec d => z + hM_psd.sqrt *ᵥ y) := by
      refine continuous_const.add ?_
      refine continuous_pi ?_
      intro i
      simp only [Matrix.mulVec]
      exact continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j))
    exact hf_cont.measurable.aemeasurable
  have hsample_prob : ∀ z : Vec d, IsProbabilityMeasure (sampleMeasure n z Sigma) := by
    intro z
    unfold sampleMeasure
    haveI : ∀ i : Fin n, IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure z Sigma) :=
      fun _ => hgaussian_prob z
    infer_instance
  have nonneg_tv_bound :
      ∀ (ν μ : Measure (Fin n → Vec d)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
        (f : (Fin n → Vec d) → ℝ), Measurable f → (∀ x, 0 ≤ f x) →
        ∀ (B : ℝ), 0 ≤ B → (∀ x, f x ≤ B) →
        |(∫ x, f x ∂ν) - (∫ x, f x ∂μ)| ≤
          B * sSup { r : ℝ |
            ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
              r = |(ν A).toReal - (μ A).toReal| } := by
    intro ν μ hν hμ f hf_meas hf_nonneg B hB hf_le
    let D : ℝ := sSup { r : ℝ |
      ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
        r = |(ν A).toReal - (μ A).toReal| }
    have hbdd : BddAbove { r : ℝ |
        ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
          r = |(ν A).toReal - (μ A).toReal| } := by
      refine ⟨1, ?_⟩
      rintro r ⟨A, hA, rfl⟩
      have hνA : ν.real A ≤ 1 := measureReal_le_one
      have hμA : μ.real A ≤ 1 := measureReal_le_one
      have hν0 : 0 ≤ ν.real A := measureReal_nonneg
      have hμ0 : 0 ≤ μ.real A := measureReal_nonneg
      rw [measureReal_def] at hνA hμA hν0 hμ0
      rw [abs_le]
      constructor <;> linarith
    have hD_bound : ∀ A : Set (Fin n → Vec d), MeasurableSet A →
        |ν.real A - μ.real A| ≤ D := by
      intro A hA
      have hmem : |ν.real A - μ.real A| ∈
          { r : ℝ | ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
              r = |(ν A).toReal - (μ A).toReal| } := by
        refine ⟨A, hA, ?_⟩
        rw [measureReal_def, measureReal_def]
      exact le_csSup hbdd hmem
    have hf_intν : Integrable f ν := by
      refine MeasureTheory.Integrable.of_bound hf_meas.aestronglyMeasurable B ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]
      exact hf_le x
    have hf_intμ : Integrable f μ := by
      refine MeasureTheory.Integrable.of_bound hf_meas.aestronglyMeasurable B ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]
      exact hf_le x
    have htailν : (∫ x, f x ∂ν) =
        ∫ t in Set.Ioi (0:ℝ), ν.real {x : Fin n → Vec d | t < f x} :=
      Statlib.StatFoundation.BasicAnalysis.TailIntegral.integral_nonneg_eq_integral_measReal_gt
        (μ := ν) (f := f) (Filter.Eventually.of_forall hf_nonneg) hf_intν
    have htailμ : (∫ x, f x ∂μ) =
        ∫ t in Set.Ioi (0:ℝ), μ.real {x : Fin n → Vec d | t < f x} :=
      Statlib.StatFoundation.BasicAnalysis.TailIntegral.integral_nonneg_eq_integral_measReal_gt
        (μ := μ) (f := f) (Filter.Eventually.of_forall hf_nonneg) hf_intμ
    let Fν : ℝ → ℝ := fun t => ν.real {x : Fin n → Vec d | t < f x}
    let Fμ : ℝ → ℝ := fun t => μ.real {x : Fin n → Vec d | t < f x}
    have hfinIoc : volume (Set.Ioc (0:ℝ) B) < ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hIoi_eq : Set.Ioi (0:ℝ) = Set.Ioc (0:ℝ) B ∪ Set.Ioi B := by
      ext t
      constructor
      · intro ht
        by_cases hle : t ≤ B
        · exact Or.inl ⟨ht, hle⟩
        · exact Or.inr (lt_of_not_ge hle)
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · exact lt_of_le_of_lt hB ht
    have integrable_tail : ∀ (ρ : Measure (Fin n → Vec d)) [IsProbabilityMeasure ρ],
        Integrable (fun t : ℝ => ρ.real {x : Fin n → Vec d | t < f x})
          (volume.restrict (Set.Ioi (0:ℝ))) := by
      intro ρ hρ
      have hG_meas : Measurable (fun t : ℝ => ρ.real {x : Fin n → Vec d | t < f x}) := by
        have hanti : Antitone (fun t : ℝ => ρ.real {x : Fin n → Vec d | t < f x}) := by
          intro s t hst
          exact measureReal_mono (fun x hx => lt_of_le_of_lt hst hx)
        exact hanti.measurable
      have hIoc_int : IntegrableOn (fun t : ℝ => ρ.real {x : Fin n → Vec d | t < f x})
          (Set.Ioc (0:ℝ) B) volume := by
        refine MeasureTheory.IntegrableOn.of_bound hfinIoc hG_meas.aestronglyMeasurable 1 ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        have hbound : ρ.real {x : Fin n → Vec d | t < f x} ≤ 1 := measureReal_le_one
        have hnonneg : 0 ≤ ρ.real {x : Fin n → Vec d | t < f x} := measureReal_nonneg
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact hbound
      have hIoiB_int : IntegrableOn (fun t : ℝ => ρ.real {x : Fin n → Vec d | t < f x})
          (Set.Ioi B) volume := by
        have hzero : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Set.Ioi B) volume := by
          show Integrable (fun _ : ℝ => (0:ℝ)) (volume.restrict (Set.Ioi B))
          exact integrable_zero ℝ ℝ (volume.restrict (Set.Ioi B))
        refine MeasureTheory.IntegrableOn.congr_fun hzero ?_ measurableSet_Ioi
        intro t ht
        have hempty : {x : Fin n → Vec d | t < f x} = ∅ := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          have hfx : f x ≤ B := hf_le x
          exact not_lt.mpr (hfx.trans (le_of_lt ht))
        change (0:ℝ) = ρ.real {x : Fin n → Vec d | t < f x}
        rw [hempty, measureReal_def]
        simp
      have hG_int : IntegrableOn (fun t : ℝ => ρ.real {x : Fin n → Vec d | t < f x})
          (Set.Ioi (0:ℝ)) volume := by
        rw [hIoi_eq]
        exact (MeasureTheory.integrableOn_union).2 ⟨hIoc_int, hIoiB_int⟩
      exact hG_int
    have hFν_int : Integrable Fν (volume.restrict (Set.Ioi (0:ℝ))) := integrable_tail ν
    have hFμ_int : Integrable Fμ (volume.restrict (Set.Ioi (0:ℝ))) := integrable_tail μ
    have hF_diff_int : Integrable (fun t : ℝ => Fν t - Fμ t)
        (volume.restrict (Set.Ioi (0:ℝ))) := hFν_int.sub hFμ_int
    have hF_abs_int : Integrable (fun t : ℝ => |Fν t - Fμ t|)
        (volume.restrict (Set.Ioi (0:ℝ))) := hF_diff_int.abs
    let g_ind : ℝ → ℝ := (Set.Ioc (0:ℝ) B).indicator (fun _ => D)
    have hg_ind_meas : Measurable g_ind := by
      show Measurable ((Set.Ioc (0:ℝ) B).indicator (fun _ : ℝ => D))
      exact measurable_const.indicator measurableSet_Ioc
    have hg_ind_Ioc : IntegrableOn g_ind (Set.Ioc (0:ℝ) B) volume := by
      refine MeasureTheory.IntegrableOn.of_bound hfinIoc hg_ind_meas.aestronglyMeasurable |D| ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      have hgt : g_ind t = D := by simp [g_ind, Set.indicator, ht]
      rw [Real.norm_eq_abs, hgt]
    have hg_ind_IoiB : IntegrableOn g_ind (Set.Ioi B) volume := by
      have hzero : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Set.Ioi B) volume := by
        show Integrable (fun _ : ℝ => (0:ℝ)) (volume.restrict (Set.Ioi B))
        exact integrable_zero ℝ ℝ (volume.restrict (Set.Ioi B))
      refine MeasureTheory.IntegrableOn.congr_fun hzero ?_ measurableSet_Ioi
      intro t ht
      have htnot : t ∉ Set.Ioc (0:ℝ) B := fun h => not_le_of_gt ht h.2
      have hgt0 : g_ind t = 0 := by simp [g_ind, Set.indicator, htnot]
      exact hgt0.symm
    have hg_ind_int : IntegrableOn g_ind (Set.Ioi (0:ℝ)) volume := by
      rw [hIoi_eq]
      exact (MeasureTheory.integrableOn_union).2 ⟨hg_ind_Ioc, hg_ind_IoiB⟩
    have hpt : ∀ t ∈ Set.Ioi (0:ℝ), |Fν t - Fμ t| ≤ g_ind t := by
      intro t ht
      by_cases htB : t ≤ B
      · have htIoc : t ∈ Set.Ioc (0:ℝ) B := ⟨ht, htB⟩
        have hgt : g_ind t = D := by simp [g_ind, Set.indicator, htIoc]
        rw [hgt]
        exact hD_bound {x : Fin n → Vec d | t < f x} (hf_meas measurableSet_Ioi)
      · have htB' : B < t := lt_of_not_ge htB
        have htnot : t ∉ Set.Ioc (0:ℝ) B := fun h => htB h.2
        have hgt0 : g_ind t = 0 := by simp [g_ind, Set.indicator, htnot]
        rw [hgt0]
        have hempty : {x : Fin n → Vec d | t < f x} = ∅ := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          exact not_lt.mpr ((hf_le x).trans (le_of_lt htB'))
        have hFν0 : Fν t = 0 := by
          change ν.real {x : Fin n → Vec d | t < f x} = 0
          rw [hempty, measureReal_def]
          simp
        have hFμ0 : Fμ t = 0 := by
          change μ.real {x : Fin n → Vec d | t < f x} = 0
          rw [hempty, measureReal_def]
          simp
        rw [hFν0, hFμ0, sub_self, abs_zero]
    have hmono : (∫ t in Set.Ioi (0:ℝ), |Fν t - Fμ t|) ≤
        ∫ t in Set.Ioi (0:ℝ), g_ind t := by
      change ∫ t, |Fν t - Fμ t| ∂(volume.restrict (Set.Ioi (0:ℝ))) ≤
        ∫ t, g_ind t ∂(volume.restrict (Set.Ioi (0:ℝ)))
      refine MeasureTheory.integral_mono_ae hF_abs_int hg_ind_int ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact hpt t ht
    have hg_ind_val : (∫ t in Set.Ioi (0:ℝ), g_ind t) = B * D := by
      have hg_supp : (Set.Ioi (0:ℝ)).indicator g_ind = g_ind := by
        funext t
        by_cases ht : t ∈ Set.Ioi (0:ℝ)
        · simp [Set.indicator, ht]
        · have ht0 : t ≤ 0 := le_of_not_gt ht
          have hnot : t ∉ Set.Ioc (0:ℝ) B := fun h => not_lt_of_ge ht0 h.1
          have hgt0 : g_ind t = 0 := by simp [g_ind, Set.indicator, hnot]
          simp [Set.indicator, ht, hgt0]
      calc (∫ t in Set.Ioi (0:ℝ), g_ind t)
          = ∫ t, (Set.Ioi (0:ℝ)).indicator g_ind t ∂volume := by
              rw [MeasureTheory.integral_indicator measurableSet_Ioi]
          _ = ∫ t, g_ind t ∂volume := by rw [hg_supp]
          _ = volume.real (Set.Ioc (0:ℝ) B) • D := by
              have hg_eq : g_ind = (Set.Ioc (0:ℝ) B).indicator (fun _ : ℝ => D) := rfl
              rw [hg_eq]
              exact MeasureTheory.integral_indicator_const D measurableSet_Ioc
          _ = B * D := by
              rw [Real.volume_real_Ioc_of_le hB]
              simp [smul_eq_mul]
    have hsub_eq : (∫ x, f x ∂ν) - (∫ x, f x ∂μ)
        = ∫ t in Set.Ioi (0:ℝ), (Fν t - Fμ t) := by
      rw [htailν, htailμ]
      exact (MeasureTheory.integral_sub hFν_int hFμ_int).symm
    have hfinal : |(∫ x, f x ∂ν) - (∫ x, f x ∂μ)| ≤ B * D := by
      calc |(∫ x, f x ∂ν) - (∫ x, f x ∂μ)|
          = |∫ t in Set.Ioi (0:ℝ), (Fν t - Fμ t)| := by rw [hsub_eq]
        _ ≤ ∫ t in Set.Ioi (0:ℝ), |Fν t - Fμ t| :=
              MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioi (0:ℝ), g_ind t := hmono
        _ = B * D := hg_ind_val
    simpa [D] using hfinal
  have tv_bound :
      ∀ (ν μ : Measure (Fin n → Vec d)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
        (g : (Fin n → Vec d) → ℝ), Measurable g →
        ∀ (B : ℝ), 0 ≤ B → (∀ x, |g x| ≤ B) →
        |(∫ x, g x ∂ν) - (∫ x, g x ∂μ)| ≤
          2 * B * sSup { r : ℝ |
            ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
              r = |(ν A).toReal - (μ A).toReal| } := by
    intro ν μ hν hμ g hg_meas B hB hg_bound
    let D : ℝ := sSup { r : ℝ |
      ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
        r = |(ν A).toReal - (μ A).toReal| }
    let gpos : (Fin n → Vec d) → ℝ := fun x => max (g x) 0
    let gneg : (Fin n → Vec d) → ℝ := fun x => max (-g x) 0
    have hgpos_meas : Measurable gpos := by
      change Measurable (fun x : Fin n → Vec d => max (g x) 0)
      exact hg_meas.max measurable_const
    have hgneg_meas : Measurable gneg := by
      change Measurable (fun x : Fin n → Vec d => max (-g x) 0)
      exact hg_meas.neg.max measurable_const
    have hgpos_nonneg : ∀ x, 0 ≤ gpos x := fun x => le_max_right _ _
    have hgneg_nonneg : ∀ x, 0 ≤ gneg x := fun x => le_max_right _ _
    have hgpos_le : ∀ x, gpos x ≤ B := by
      intro x
      exact max_le ((le_abs_self (g x)).trans (hg_bound x)) hB
    have hgneg_le : ∀ x, gneg x ≤ B := by
      intro x
      refine max_le ?_ hB
      have h := (abs_le.mp (hg_bound x)).1
      linarith
    have hpos : |(∫ x, gpos x ∂ν) - (∫ x, gpos x ∂μ)| ≤ B * D := by
      simpa [D] using nonneg_tv_bound ν μ gpos hgpos_meas hgpos_nonneg B hB hgpos_le
    have hneg : |(∫ x, gneg x ∂ν) - (∫ x, gneg x ∂μ)| ≤ B * D := by
      simpa [D] using nonneg_tv_bound ν μ gneg hgneg_meas hgneg_nonneg B hB hgneg_le
    have hgpos_intν : Integrable gpos ν := by
      refine MeasureTheory.Integrable.of_bound hgpos_meas.aestronglyMeasurable B ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hgpos_nonneg x)]
      exact hgpos_le x
    have hgneg_intν : Integrable gneg ν := by
      refine MeasureTheory.Integrable.of_bound hgneg_meas.aestronglyMeasurable B ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hgneg_nonneg x)]
      exact hgneg_le x
    have hgpos_intμ : Integrable gpos μ := by
      refine MeasureTheory.Integrable.of_bound hgpos_meas.aestronglyMeasurable B ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hgpos_nonneg x)]
      exact hgpos_le x
    have hgneg_intμ : Integrable gneg μ := by
      refine MeasureTheory.Integrable.of_bound hgneg_meas.aestronglyMeasurable B ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hgneg_nonneg x)]
      exact hgneg_le x
    have hdecomp : ∀ x : Fin n → Vec d, g x = gpos x - gneg x := by
      intro x
      change g x = max (g x) 0 - max (-g x) 0
      by_cases hgx : 0 ≤ g x
      · have hneg : -g x ≤ 0 := by linarith
        rw [max_eq_left hgx, max_eq_right hneg]
        ring
      · have hneg : 0 ≤ -g x := by linarith
        have hle : g x ≤ 0 := le_of_not_ge hgx
        rw [max_eq_right hle, max_eq_left hneg]
        ring
    have hInt_gν : (∫ x, g x ∂ν) = (∫ x, gpos x ∂ν) - (∫ x, gneg x ∂ν) := by
      have hEq : g = fun x => gpos x - gneg x := funext hdecomp
      rw [hEq]
      exact MeasureTheory.integral_sub hgpos_intν hgneg_intν
    have hInt_gμ : (∫ x, g x ∂μ) = (∫ x, gpos x ∂μ) - (∫ x, gneg x ∂μ) := by
      have hEq : g = fun x => gpos x - gneg x := funext hdecomp
      rw [hEq]
      exact MeasureTheory.integral_sub hgpos_intμ hgneg_intμ
    have hEq1 : (∫ x, g x ∂ν) - (∫ x, g x ∂μ)
        = ((∫ x, gpos x ∂ν) - (∫ x, gpos x ∂μ))
          - ((∫ x, gneg x ∂ν) - (∫ x, gneg x ∂μ)) := by
      rw [hInt_gν, hInt_gμ]
      ring
    have htri :
        |((∫ x, gpos x ∂ν) - (∫ x, gpos x ∂μ)) -
            ((∫ x, gneg x ∂ν) - (∫ x, gneg x ∂μ))|
          ≤ |(∫ x, gpos x ∂ν) - (∫ x, gpos x ∂μ)|
            + |(∫ x, gneg x ∂ν) - (∫ x, gneg x ∂μ)| := by
      have h := abs_add_le
        ((∫ x, gpos x ∂ν) - (∫ x, gpos x ∂μ))
        (-((∫ x, gneg x ∂ν) - (∫ x, gneg x ∂μ)))
      calc |((∫ x, gpos x ∂ν) - (∫ x, gpos x ∂μ)) -
              ((∫ x, gneg x ∂ν) - (∫ x, gneg x ∂μ))|
          = |((∫ x, gpos x ∂ν) - (∫ x, gpos x ∂μ)) +
              (-((∫ x, gneg x ∂ν) - (∫ x, gneg x ∂μ)))| := by ring_nf
        _ ≤ |((∫ x, gpos x ∂ν) - (∫ x, gpos x ∂μ))|
            + |-((∫ x, gneg x ∂ν) - (∫ x, gneg x ∂μ))| := h
        _ = |(∫ x, gpos x ∂ν) - (∫ x, gpos x ∂μ)|
            + |(∫ x, gneg x ∂ν) - (∫ x, gneg x ∂μ)| := by rw [abs_neg]
    have hfinal : |(∫ x, g x ∂ν) - (∫ x, g x ∂μ)| ≤ 2 * B * D := by
      calc |(∫ x, g x ∂ν) - (∫ x, g x ∂μ)|
          = |((∫ x, gpos x ∂ν) - (∫ x, gpos x ∂μ)) -
              ((∫ x, gneg x ∂ν) - (∫ x, gneg x ∂μ))| := by rw [hEq1]
        _ ≤ |(∫ x, gpos x ∂ν) - (∫ x, gpos x ∂μ)|
              + |(∫ x, gneg x ∂ν) - (∫ x, gneg x ∂μ)| := htri
        _ ≤ B * D + B * D := add_le_add hpos hneg
        _ = 2 * B * D := by ring
    simpa [D] using hfinal
  let Vsub := { v : Vec d // ∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w v = 0 }
  let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
  let F : Vec d → (Fin n → Vec d) → ℝ := fun w x =>
    supportFunction Omega w - eucDot (pi.1 x).1 w
  let z : Vsub → Vec d := fun v => localMean n mu (s0 + (v : Vec d))
  let Q : Vec d → ℝ := fun w => ∫ x : Fin n → Vec d, F w x ∂(sampleMeasure n w Sigma)
  change Tendsto (fun v : Vsub => Q (z v)) (𝓝 v0) (𝓝 (Q (z v0)))
  have hEucDot_sub_right : ∀ u a b : Vec d,
      eucDot u (a - b) = eucDot u a - eucDot u b := by
    intro u a b
    simp only [eucDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hEucNorm_neg : ∀ x : Vec d, eucNorm (-x) = eucNorm x := by
    intro x
    unfold eucNorm
    congr 1
    have hx : (-x : Vec d) = (-1 : ℝ) • x := by ext i; simp
    rw [hx, hEucDot_smul_left, hEucDot_smul_right]
    ring
  have hEucNorm_sub_comm : ∀ a b : Vec d, eucNorm (a - b) = eucNorm (b - a) := by
    intro a b
    have h : a - b = -(b - a) := by ext i; simp
    rw [h, hEucNorm_neg]
  have hz_eq : ∀ v : Vsub,
      z v = z v0 + c • ((v : Vec d) - (v0 : Vec d)) := by
    intro v
    ext i
    simp only [z, c, localMean, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  have hz_cont : Continuous z := by
    change Continuous (fun v : Vsub => localMean n mu (s0 + (v : Vec d)))
    change Continuous (fun v : Vsub => mu + c • (s0 + (v : Vec d)))
    have h1 : Continuous (fun v : Vsub => s0 + (v : Vec d)) :=
      continuous_const.add continuous_subtype_val
    exact continuous_const.add (h1.const_smul c)
  have hsupp_bdd : ∀ z' : Vec d,
      BddAbove (Set.range (fun w : Omega => eucDot (w : Vec d) z')) := by
    intro z'
    refine ⟨R * eucNorm z', ?_⟩
    rintro _ ⟨w, rfl⟩
    have ha : |eucDot (w : Vec d) z'| ≤ eucNorm (w : Vec d) * eucNorm z' := hcs _ _
    have hb : eucNorm (w : Vec d) ≤ R := hR_bound (w : Vec d) w.2
    have hc : eucNorm (w : Vec d) * eucNorm z' ≤ R * eucNorm z' :=
      mul_le_mul_of_nonneg_right hb (hEucNorm_nonneg z')
    exact (le_abs_self _).trans (ha.trans hc)
  have hsupp_point : ∀ (z' : Vec d) (w : Omega),
      eucDot (w : Vec d) z' ≤ supportFunction Omega z' := by
    intro z' w
    unfold supportFunction
    exact le_ciSup (hsupp_bdd z') w
  have hsupp_lip : ∀ z z' : Vec d,
      |supportFunction Omega z' - supportFunction Omega z| ≤ R * eucNorm (z' - z) := by
    intro z z'
    have hdir : ∀ a b : Vec d,
        supportFunction Omega b ≤ supportFunction Omega a + R * eucNorm (b - a) := by
      intro a b
      change (⨆ w : Omega, eucDot (w : Vec d) b) ≤
        supportFunction Omega a + R * eucNorm (b - a)
      refine ciSup_le ?_
      intro w
      have hsplit : eucDot (w : Vec d) b = eucDot (w : Vec d) a + eucDot (w : Vec d) (b - a) := by
        have := hEucDot_sub_right (w : Vec d) b a
        linarith
      have hw_bound : eucDot (w : Vec d) (b - a) ≤ R * eucNorm (b - a) := by
        have ha : |eucDot (w : Vec d) (b - a)| ≤ eucNorm (w : Vec d) * eucNorm (b - a) := hcs _ _
        have hb : eucNorm (w : Vec d) ≤ R := hR_bound (w : Vec d) w.2
        have hc : eucNorm (w : Vec d) * eucNorm (b - a) ≤ R * eucNorm (b - a) :=
          mul_le_mul_of_nonneg_right hb (hEucNorm_nonneg (b - a))
        exact (le_abs_self _).trans (ha.trans hc)
      calc eucDot (w : Vec d) b
          = eucDot (w : Vec d) a + eucDot (w : Vec d) (b - a) := hsplit
        _ ≤ supportFunction Omega a + R * eucNorm (b - a) :=
            add_le_add (hsupp_point a w) hw_bound
    have h1 := hdir z z'
    have h2 := hdir z' z
    have h2' : supportFunction Omega z ≤ supportFunction Omega z' + R * eucNorm (z' - z) := by
      have hcomm := hEucNorm_sub_comm z z'
      simpa [hcomm] using h2
    rw [abs_le]
    constructor <;> linarith
  have habs_sub_le : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := by
    intro a b
    have h := abs_add_le a (-b)
    calc |a - b| = |a + (-b)| := by rw [sub_eq_add_neg]
      _ ≤ |a| + |-b| := h
      _ = |a| + |b| := by rw [abs_neg]
  have hF_lip : ∀ (z z' : Vec d) (x : Fin n → Vec d),
      |F z' x - F z x| ≤ 2 * R * eucNorm (z' - z) := by
    intro z z' x
    have hsupp := hsupp_lip z z'
    have he : |eucDot (pi.1 x).1 z' - eucDot (pi.1 x).1 z| ≤ R * eucNorm (z' - z) := by
      have hsplit : eucDot (pi.1 x).1 z' - eucDot (pi.1 x).1 z
          = eucDot (pi.1 x).1 (z' - z) := by
        have := hEucDot_sub_right (pi.1 x).1 z' z
        linarith
      rw [hsplit]
      have ha : |eucDot (pi.1 x).1 (z' - z)| ≤ eucNorm (pi.1 x).1 * eucNorm (z' - z) := hcs _ _
      have hb : eucNorm (pi.1 x).1 ≤ R := hR_bound (pi.1 x).1 (pi.1 x).2
      have hc : eucNorm (pi.1 x).1 * eucNorm (z' - z) ≤ R * eucNorm (z' - z) :=
        mul_le_mul_of_nonneg_right hb (hEucNorm_nonneg (z' - z))
      exact ha.trans hc
    have hFdiff : F z' x - F z x
        = (supportFunction Omega z' - supportFunction Omega z)
          - (eucDot (pi.1 x).1 z' - eucDot (pi.1 x).1 z) := by
      change (supportFunction Omega z' - eucDot (pi.1 x).1 z')
          - (supportFunction Omega z - eucDot (pi.1 x).1 z)
        = (supportFunction Omega z' - supportFunction Omega z)
          - (eucDot (pi.1 x).1 z' - eucDot (pi.1 x).1 z)
      ring
    rw [hFdiff]
    calc |(supportFunction Omega z' - supportFunction Omega z)
            - (eucDot (pi.1 x).1 z' - eucDot (pi.1 x).1 z)|
        ≤ |supportFunction Omega z' - supportFunction Omega z|
          + |eucDot (pi.1 x).1 z' - eucDot (pi.1 x).1 z| := habs_sub_le _ _
      _ ≤ R * eucNorm (z' - z) + R * eucNorm (z' - z) := add_le_add hsupp he
      _ = 2 * R * eucNorm (z' - z) := by ring
  have hF_measurable : ∀ w : Vec d, Measurable (F w) := by
    intro w
    change Measurable (fun x : Fin n → Vec d =>
      supportFunction Omega w - eucDot (pi.1 x).1 w)
    exact hF_meas w
  have hF_abs' : ∀ (w : Vec d) (x : Fin n → Vec d), |F w x| ≤ 2 * R * eucNorm w := by
    intro w x
    change |supportFunction Omega w - eucDot (pi.1 x).1 w| ≤ 2 * R * eucNorm w
    exact hF_abs w x
  have hFint : ∀ (w : Vec d) (ρ : Measure (Fin n → Vec d)) [IsFiniteMeasure ρ],
      Integrable (F w) ρ := by
    intro w ρ hρ
    exact hF_integrable w ρ
  let w_val : Vsub → Vec d := fun v => c • ((v : Vec d) - (v0 : Vec d))
  have hw_cond : ∀ v : Vsub, ∀ u : Vec d, Sigma.mulVec u = 0 → eucDot u (w_val v) = 0 := by
    intro v u hu
    simp only [w_val]
    rw [hEucDot_smul_right, hEucDot_sub_right, v.2 u hu, v0.2 u hu]
    simp
  let w : Vsub → Vsub := fun v => ⟨w_val v, hw_cond v⟩
  have hw_val_cont : Continuous w_val := by
    have h1 : Continuous (fun v : Vsub => (v : Vec d) - (v0 : Vec d)) :=
      continuous_subtype_val.sub continuous_const
    exact h1.const_smul c
  have hw_cont : Continuous w := hw_val_cont.subtype_mk hw_cond
  let baseV : Vsub := ⟨0, by intro w hw; simp [eucDot]⟩
  have hw_v0 : w v0 = baseV := by
    apply Subtype.ext
    simp [w, w_val, baseV]
  have hz_w : ∀ v : Vsub, z v = z v0 + ((w v : Vec d)) := by
    intro v
    have h := hz_eq v
    simpa [w, w_val] using h
  let Dtv : Vsub → ℝ := fun v => sSup { r : ℝ |
    ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
      r = |((sampleMeasure n (z v) Sigma) A).toReal -
            ((sampleMeasure n (z v0) Sigma) A).toReal| }
  let Fchild : Vsub → ℝ := fun v => sSup { r : ℝ |
    ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
      r = |((sampleMeasure n (z v0 + (v : Vec d)) Sigma) A).toReal -
            ((sampleMeasure n (z v0) Sigma) A).toReal| }
  have hFchild_orig : Tendsto Fchild (𝓝 baseV) (𝓝 (0 : ℝ)) :=
    multivariate_tv_continuity_along_orthogonal_9b75a376 d n hn Sigma hSigma_symm hSigma_psd (z v0)
  have hw_tendsto : Tendsto w (𝓝 v0) (𝓝 baseV) := by
    simpa [hw_v0] using hw_cont.tendsto v0
  have hFchild_comp : Tendsto (fun v : Vsub => Fchild (w v)) (𝓝 v0) (𝓝 (0 : ℝ)) := by
    have h := hFchild_orig.comp hw_tendsto
    simpa [Function.comp] using h
  have hDtv_eq : ∀ v : Vsub, Dtv v = Fchild (w v) := by
    intro v
    simp only [Dtv, Fchild]
    rw [← hz_w v]
  have hDtv_tendsto : Tendsto Dtv (𝓝 v0) (𝓝 (0 : ℝ)) := by
    have hfun : Dtv = fun v => Fchild (w v) := funext hDtv_eq
    rw [hfun]
    exact hFchild_comp
  have heuc_tendsto : Tendsto (fun v : Vsub => eucNorm (z v - z v0)) (𝓝 v0) (𝓝 (0 : ℝ)) := by
    have hcont : Continuous (fun v : Vsub => eucNorm (z v - z v0)) :=
      hcontinuous_eucNorm.comp (hz_cont.sub continuous_const)
    have h := hcont.tendsto v0
    rw [sub_self, hEucNorm_zero] at h
    exact h
  let Bval : ℝ := 2 * R * eucNorm (z v0)
  have hBval_nonneg : 0 ≤ Bval := by
    have h2R : 0 ≤ 2 * R := by linarith
    exact mul_nonneg h2R (hEucNorm_nonneg (z v0))
  have hpointwise : ∀ v : Vsub,
      ‖Q (z v) - Q (z v0)‖ ≤
        2 * R * eucNorm (z v - z v0) + (2 * Bval) * Dtv v := by
    intro v
    haveI hprobv : IsProbabilityMeasure (sampleMeasure n (z v) Sigma) := hsample_prob (z v)
    haveI hprob0 : IsProbabilityMeasure (sampleMeasure n (z v0) Sigma) := hsample_prob (z v0)
    rw [Real.norm_eq_abs]
    have hInt1 : (∫ x : Fin n → Vec d, (F (z v) x - F (z v0) x)
          ∂(sampleMeasure n (z v) Sigma))
        = (∫ x : Fin n → Vec d, F (z v) x ∂(sampleMeasure n (z v) Sigma))
          - (∫ x : Fin n → Vec d, F (z v0) x ∂(sampleMeasure n (z v) Sigma)) := by
      exact MeasureTheory.integral_sub (hFint (z v) _) (hFint (z v0) _)
    have hdec : Q (z v) - Q (z v0)
        = (∫ x : Fin n → Vec d, (F (z v) x - F (z v0) x)
              ∂(sampleMeasure n (z v) Sigma))
          + ((∫ x : Fin n → Vec d, F (z v0) x ∂(sampleMeasure n (z v) Sigma))
             - (∫ x : Fin n → Vec d, F (z v0) x
                  ∂(sampleMeasure n (z v0) Sigma))) := by
      have hQv : Q (z v) =
          ∫ x : Fin n → Vec d, F (z v) x ∂(sampleMeasure n (z v) Sigma) := rfl
      have hQ0 : Q (z v0) =
          ∫ x : Fin n → Vec d, F (z v0) x ∂(sampleMeasure n (z v0) Sigma) := rfl
      rw [hQv, hQ0, hInt1]
      ring
    have hfirst_abs : |(∫ x : Fin n → Vec d, (F (z v) x - F (z v0) x)
          ∂(sampleMeasure n (z v) Sigma))|
        ≤ 2 * R * eucNorm (z v - z v0) := by
      refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
      have hint_f : Integrable (fun x : Fin n → Vec d => |F (z v) x - F (z v0) x|)
          (sampleMeasure n (z v) Sigma) := by
        exact ((hFint (z v) (sampleMeasure n (z v) Sigma)).sub
          (hFint (z v0) (sampleMeasure n (z v) Sigma))).abs
      have hint_g : Integrable (fun _ : Fin n → Vec d => 2 * R * eucNorm (z v - z v0))
          (sampleMeasure n (z v) Sigma) := by
        refine MeasureTheory.Integrable.of_bound measurable_const.aestronglyMeasurable
          |2 * R * eucNorm (z v - z v0)| ?_
        filter_upwards with x
        rw [Real.norm_eq_abs]
      have hmono := MeasureTheory.integral_mono_ae hint_f hint_g
        (Filter.Eventually.of_forall (fun x => hF_lip (z v0) (z v) x))
      have hconst : (∫ x : Fin n → Vec d, (2 * R * eucNorm (z v - z v0))
          ∂(sampleMeasure n (z v) Sigma)) = 2 * R * eucNorm (z v - z v0) := by
        rw [MeasureTheory.integral_const, measureReal_def, IsProbabilityMeasure.measure_univ]
        simp [smul_eq_mul]
      refine hmono.trans ?_
      rw [hconst]
    have hbound0 : ∀ x : Fin n → Vec d, |F (z v0) x| ≤ Bval := by
      intro x
      exact hF_abs' (z v0) x
    have hsecond_raw := tv_bound (sampleMeasure n (z v) Sigma) (sampleMeasure n (z v0) Sigma)
      (F (z v0)) (hF_measurable (z v0)) Bval hBval_nonneg hbound0
    have hsecond : |(∫ x : Fin n → Vec d, F (z v0) x ∂(sampleMeasure n (z v) Sigma))
          - (∫ x : Fin n → Vec d, F (z v0) x ∂(sampleMeasure n (z v0) Sigma))|
        ≤ (2 * Bval) * Dtv v := by
      simpa [Dtv] using hsecond_raw
    rw [hdec]
    calc |(∫ x : Fin n → Vec d, (F (z v) x - F (z v0) x)
            ∂(sampleMeasure n (z v) Sigma))
          + ((∫ x : Fin n → Vec d, F (z v0) x ∂(sampleMeasure n (z v) Sigma))
             - (∫ x : Fin n → Vec d, F (z v0) x ∂(sampleMeasure n (z v0) Sigma)))|
        ≤ |(∫ x : Fin n → Vec d, (F (z v) x - F (z v0) x)
              ∂(sampleMeasure n (z v) Sigma))|
          + |(∫ x : Fin n → Vec d, F (z v0) x ∂(sampleMeasure n (z v) Sigma))
             - (∫ x : Fin n → Vec d, F (z v0) x ∂(sampleMeasure n (z v0) Sigma))| :=
            abs_add_le _ _
      _ ≤ 2 * R * eucNorm (z v - z v0) + (2 * Bval) * Dtv v := add_le_add hfirst_abs hsecond
  have hmajor : Tendsto (fun v : Vsub =>
        2 * R * eucNorm (z v - z v0) + (2 * Bval) * Dtv v) (𝓝 v0) (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun v : Vsub => 2 * R * eucNorm (z v - z v0))
        (𝓝 v0) (𝓝 (0 : ℝ)) := by
      have h := heuc_tendsto.const_mul (2 * R)
      simpa using h
    have h2 : Tendsto (fun v : Vsub => (2 * Bval) * Dtv v) (𝓝 v0) (𝓝 (0 : ℝ)) := by
      have h := hDtv_tendsto.const_mul (2 * Bval)
      simpa using h
    simpa using h1.add h2
  have hnorm_tendsto : Tendsto (fun v : Vsub => ‖Q (z v) - Q (z v0)‖)
      (𝓝 v0) (𝓝 (0 : ℝ)) := by
    refine squeeze_zero' (Filter.Eventually.of_forall (fun v => norm_nonneg _))
      (Filter.Eventually.of_forall hpointwise) hmajor
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hnorm_tendsto
  /- @proof-region region.target-node.session.f2ffa9a22ad04ba0 end -/

end Statlib.Imported

