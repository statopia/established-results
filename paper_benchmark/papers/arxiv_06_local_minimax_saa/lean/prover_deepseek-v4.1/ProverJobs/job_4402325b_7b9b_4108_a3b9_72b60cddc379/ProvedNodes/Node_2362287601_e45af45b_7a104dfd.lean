import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1804897244_67696b36_26f809bf
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3899608073_10b0b6f4_6482080e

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
theorem prior_bayes_identity_local_minimax_e45af45b : ∀ (d : ℕ)
    (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (wstar : Vec d → Vec d)
    (hwstar_meas : Measurable wstar)
    (hwstar_argmax : ∀ z : Vec d, wstar z ∈ Omega ∧
      ∀ w ∈ Omega, eucDot w z ≤ eucDot (wstar z) z)
    (mu : Vec d)
    (n : ℕ) (hn : 0 < n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (tau : Measure (Vec d))
    (htau : Prior M tau),
    let hatT : Vec d × Vec d → Vec d :=
      condExp (posteriorSigma d) (jointMeasure Sigma tau)
        (fun p : Vec d × Vec d => p.1)
    let B : ℝ :=
      sInf { r : ℝ | ∃ π : Policy d n Omega,
        r = ∫ t : Vec d,
          (∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu t) -
              eucDot (π.1 x).1 (localMean n mu t))
            ∂(sampleMeasure n (localMean n mu t) Sigma))
          ∂tau }
    B = ∫ p : Vec d × Vec d,
          ((supportFunction Omega (localMean n mu p.1) - supportFunction Omega mu -
              eucDot (wstar mu) (localMean n mu p.1 - mu)) -
            (supportFunction Omega (localMean n mu (hatT p)) - supportFunction Omega mu -
              eucDot (wstar mu) (localMean n mu (hatT p) - mu)))
          ∂(jointMeasure Sigma tau) ∧
    (∃ g : Vec d → Vec d,
      Measurable g ∧
      (hatT =ᵐ[jointMeasure Sigma tau]
        (fun p : Vec d × Vec d => g (p.1 + p.2))) ∧
      ∃ π : Policy d n Omega,
        (∀ x : Fin n → Vec d,
          (π.1 x).1 =
            wstar (localMean n mu
              (g ((Real.sqrt (n : ℝ)) • (sampleMean n x - mu))))) ∧
        (∫ t : Vec d,
          (∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu t) -
              eucDot (π.1 x).1 (localMean n mu t))
            ∂(sampleMeasure n (localMean n mu t) Sigma))
          ∂tau) = B) := by
  /- @proof-region region.target-node.session.f04baabf2f3d1370 begin -/
  classical
  intro d Omega hOmega_compact hOmega_convex hOmega_zero wstar hwstar_meas
    hwstar_argmax mu n hn M hM Sigma hSigma_symm tau htau hatT B
  obtain ⟨g, hg_meas, hg_ae, hmoment, hYlaw, hgL1⟩ :=
    gaussian_sample_sufficiency_posterior_factor_10b0b6f4 d n hn mu Sigma hSigma_symm M hM tau htau
  have hsupp : ∀ z : Vec d, supportFunction Omega z = eucDot (wstar z) z := by
    intro z
    letI : Nonempty Omega := ⟨wstar z, (hwstar_argmax z).1⟩
    apply le_antisymm
    · refine ciSup_le ?_
      intro w
      exact (hwstar_argmax z).2 w.1 w.2
    · have hbdd : BddAbove (Set.range fun w : Omega => eucDot (w : Vec d) z) := by
        refine ⟨eucDot (wstar z) z, ?_⟩
        rintro _ ⟨w, rfl⟩
        exact (hwstar_argmax z).2 w.1 w.2
      exact le_ciSup (f := fun w : Omega => eucDot (w : Vec d) z) hbdd
        ⟨wstar z, (hwstar_argmax z).1⟩
  have hcoord_bound : ∀ i : Fin d, ∃ C : ℝ, ∀ w ∈ Omega, |w i| ≤ C := by
    intro i
    exact hOmega_compact.exists_bound_of_continuousOn (f := fun w : Vec d => w i)
      (by fun_prop : ContinuousOn (fun w : Vec d => w i) Omega)
  choose CΩ hCΩ using hcoord_bound
  have hsupp_bound : ∀ z : Vec d,
      |supportFunction Omega z| ≤ ∑ i : Fin d, CΩ i * |z i| := by
    intro z
    rw [hsupp z, eucDot]
    calc
      |∑ i : Fin d, wstar z i * z i|
          ≤ ∑ i : Fin d, |wstar z i * z i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |wstar z i| * |z i| := by simp [abs_mul]
      _ ≤ ∑ i : Fin d, CΩ i * |z i| := by
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right
            (hCΩ i (wstar z) (hwstar_argmax z).1) (abs_nonneg (z i))
  have hsupport_meas : Measurable (supportFunction Omega) := by
    rw [show supportFunction Omega = fun z : Vec d => eucDot (wstar z) z by
      funext z
      exact hsupp z]
    unfold eucDot
    fun_prop
  have hlocalBall_coord : ∀ t : Vec d, t ∈ localBall M → ∀ i : Fin d, |t i| ≤ M := by
    intro t ht i
    have hle_sq : t i * t i ≤ eucDot t t := by
      unfold eucDot
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (t j))
        (Finset.mem_univ i)
    have hsqrt_le : Real.sqrt (t i * t i) ≤ Real.sqrt (eucDot t t) :=
      Real.sqrt_le_sqrt hle_sq
    have hsq : Real.sqrt (t i * t i) = |t i| := by
      simpa [pow_two] using Real.sqrt_sq_eq_abs (t i)
    rw [hsq] at hsqrt_le
    exact hsqrt_le.trans ht
  let Y : (Fin n → Vec d) → Vec d := fun x =>
    (Real.sqrt (n : ℝ)) • (sampleMean n x - mu)
  have hprob_psd
      (hG : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef) :
      ∀ m : Vec d, IsProbabilityMeasure (sampleMeasure n m Sigma) := by
    intro m
    unfold sampleMeasure
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hG]
    haveI : IsProbabilityMeasure
        (Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) 1) := inferInstance
    have hmap : IsProbabilityMeasure
        (Measure.map (fun y : Fin d → ℝ => m + hG.sqrt *ᵥ y)
          (Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) 1)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    haveI : IsProbabilityMeasure
        (Measure.map (fun y : Fin d → ℝ => m + hG.sqrt *ᵥ y)
          (Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) 1)) := hmap
    infer_instance
  have htau_prob : IsProbabilityMeasure tau := htau.1
  have hY_meas : Measurable Y := by
    unfold Y sampleMean
    fun_prop
  have hlocal_meas : Measurable (localMean n mu) := by
    unfold localMean
    fun_prop
  have hπ0_meas : Measurable (fun x : Fin n → Vec d =>
      wstar (localMean n mu (g (Y x)))) :=
    hwstar_meas.comp (hlocal_meas.comp (hg_meas.comp hY_meas))
  let π0 : Policy d n Omega :=
    ⟨fun x => ⟨wstar (localMean n mu (g (Y x))),
      (hwstar_argmax (localMean n mu (g (Y x)))).1⟩, hπ0_meas.subtype_mk⟩
  by_cases hG : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef
  · have hprob := hprob_psd hG
    haveI : ∀ m : Vec d, IsProbabilityMeasure (sampleMeasure n m Sigma) := hprob
    let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
    have hc_pos : 0 < c := by
      dsimp [c]
      positivity
    let A : Matrix (Fin d) (Fin d) ℝ := hG.sqrt
    let μ0 : Measure (Vec d) := Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) 1
    letI : IsProbabilityMeasure μ0 := by
      dsimp [μ0]
      infer_instance
    let ν : Measure (Fin n → Vec d) := Measure.pi fun _ : Fin n => μ0
    letI : IsProbabilityMeasure ν := by
      dsimp [ν]
      infer_instance
    have hsample_map : ∀ m : Vec d,
        sampleMeasure n m Sigma =
          Measure.map (fun z : Fin n → Vec d => fun i => m + A *ᵥ z i) ν := by
      intro m
      unfold sampleMeasure
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hG]
      change Measure.pi (fun _ : Fin n =>
          Measure.map (fun y : Vec d => m + A *ᵥ y) μ0) =
        Measure.map (fun z : Fin n → Vec d => fun i => m + A *ᵥ z i) ν
      exact (Measure.pi_map_pi (μ := fun _ : Fin n => μ0)
        (f := fun _ : Fin n => fun y : Vec d => m + A *ᵥ y)
        (fun _ : Fin n =>
          (by fun_prop : Measurable (fun y : Vec d => m + A *ᵥ y)).aemeasurable)).symm
    have hsample_integral_map : ∀ (m : Vec d) (F : (Fin n → Vec d) → ℝ),
        Measurable F →
        (∫ x : Fin n → Vec d, F x ∂sampleMeasure n m Sigma) =
          ∫ z : Fin n → Vec d,
            F (fun i => m + A *ᵥ z i) ∂ν := by
      intro m F hF
      rw [hsample_map m]
      have hmap_meas : Measurable (fun z : Fin n → Vec d =>
          fun i => m + A *ᵥ z i) := by
        apply measurable_pi_iff.mpr
        intro i
        apply measurable_pi_iff.mpr
        intro j
        simp [Matrix.mulVec]
        fun_prop
      exact integral_map (f := F) hmap_meas.aemeasurable hF.aestronglyMeasurable
    have hparam_meas : ∀ (F : (Fin n → Vec d) → ℝ), Measurable F →
        Measurable (fun t : Vec d =>
          ∫ x : Fin n → Vec d, F x ∂sampleMeasure n (localMean n mu t) Sigma) := by
      intro F hF
      have hjoint_meas : Measurable (fun p : Vec d × (Fin n → Vec d) =>
          F (fun i => localMean n mu p.1 + A *ᵥ p.2 i)) := by
        apply hF.comp
        apply measurable_pi_iff.mpr
        intro i
        apply measurable_pi_iff.mpr
        intro j
        simp [Matrix.mulVec]
        fun_prop
      have hstrong : StronglyMeasurable (fun t : Vec d =>
          ∫ z : Fin n → Vec d,
            F (fun i => localMean n mu t + A *ᵥ z i) ∂ν) :=
        StronglyMeasurable.integral_prod_right (ν := ν)
          (f := fun (t : Vec d) (z : Fin n → Vec d) =>
            F (fun i => localMean n mu t + A *ᵥ z i))
          hjoint_meas.stronglyMeasurable
      convert hstrong.measurable using 1
      funext t
      exact hsample_integral_map (localMean n mu t) F hF
    have houter_integrable : ∀ (F : (Fin n → Vec d) → ℝ), Measurable F →
        (∫⁻ t : Vec d,
          ∫⁻ x : Fin n → Vec d,
            ‖F x‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) < ⊤ →
        Integrable (fun t : Vec d =>
          ∫ x : Fin n → Vec d, F x ∂sampleMeasure n (localMean n mu t) Sigma) tau := by
      intro F hF hfin
      refine ⟨(hparam_meas F hF).aestronglyMeasurable, ?_⟩
      have hlefun : ∀ t : Vec d,
          ‖∫ x : Fin n → Vec d,
            F x ∂sampleMeasure n (localMean n mu t) Sigma‖ₑ ≤
          ∫⁻ x : Fin n → Vec d, ‖F x‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma := by
        intro t
        exact enorm_integral_le_lintegral_enorm _
      exact (lintegral_mono hlefun).trans_lt hfin
    have hparam_lintegral_meas : ∀ (F : (Fin n → Vec d) → ℝ), Measurable F →
        Measurable (fun t : Vec d =>
          ∫⁻ x : Fin n → Vec d,
            ‖F x‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma) := by
      intro F hF
      have hjoint_meas : Measurable (fun p : Vec d × (Fin n → Vec d) =>
          F (fun i => localMean n mu p.1 + A *ᵥ p.2 i)) := by
        apply hF.comp
        apply measurable_pi_iff.mpr
        intro i
        apply measurable_pi_iff.mpr
        intro j
        simp [Matrix.mulVec]
        fun_prop
      have hjoint_enorm : Measurable (fun p : Vec d × (Fin n → Vec d) =>
          ‖F (fun i => localMean n mu p.1 + A *ᵥ p.2 i)‖ₑ) :=
        hjoint_meas.enorm
      have hmeas0 : Measurable (fun t : Vec d =>
          ∫⁻ z : Fin n → Vec d,
            ‖F (fun i => localMean n mu t + A *ᵥ z i)‖ₑ ∂ν) :=
        Measurable.lintegral_prod_right (ν := ν)
          (f := fun (t : Vec d) (z : Fin n → Vec d) =>
            ‖F (fun i => localMean n mu t + A *ᵥ z i)‖ₑ)
          hjoint_enorm
      convert hmeas0 using 1
      funext t
      have hS_meas : Measurable (fun z : Fin n → Vec d =>
          fun i => localMean n mu t + A *ᵥ z i) := by
        apply measurable_pi_iff.mpr
        intro i
        apply measurable_pi_iff.mpr
        intro j
        simp [Matrix.mulVec]
        fun_prop
      rw [hsample_map (localMean n mu t)]
      exact lintegral_map hF.enorm hS_meas
    have htau_ae_ball : ∀ᵐ t : Vec d ∂tau, t ∈ localBall M := by
      rw [ae_iff]
      have hmeas_ball : MeasurableSet (localBall (d := d) M) := by
        unfold localBall
        exact measurableSet_le (by
          unfold eucNorm eucDot
          fun_prop) measurable_const
      have hcompl : tau (localBall M)ᶜ = 0 := by
        have hfin : tau (localBall M) ≠ ⊤ :=
          (MeasureTheory.measure_lt_top tau (localBall M)).ne
        rw [MeasureTheory.measure_compl hmeas_ball hfin]
        simp [htau.2]
      simpa [Set.compl_setOf] using hcompl
    have hintegrable_ball : ∀ (f : Vec d → ℝ), Measurable f → ∀ C : ℝ,
        (∀ t ∈ localBall M, |f t| ≤ C) → Integrable f tau := by
      intro f hf C hbound
      refine Integrable.of_bound hf.aestronglyMeasurable C ?_
      filter_upwards [htau_ae_ball] with t ht
      simpa [Real.norm_eq_abs] using hbound t ht
    have hφ_data : ∀ (π : Policy d n Omega) (j : Fin d),
        Measurable (fun x : Fin n → Vec d => (π.1 x).1 j) ∧
        ∃ C : ℝ, ∀ x : Fin n → Vec d, |(π.1 x).1 j| ≤ C := by
      intro π j
      constructor
      · exact (measurable_pi_apply j).comp
          (measurable_subtype_coe.comp π.2)
      · exact ⟨CΩ j, fun x => hCΩ j (π.1 x).1 (π.1 x).2⟩
    have haction_dot_eq : ∀ (π : Policy d n Omega),
        (∫ t : Vec d,
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 t ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) =
        (∫ t : Vec d,
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (g (Y x))
              ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) := by
      intro π
      let φ : Fin d → (Fin n → Vec d) → ℝ :=
        fun j x => (π.1 x).1 j
      have hφ_meas : ∀ j : Fin d, Measurable (φ j) := by
        intro j
        exact (hφ_data π j).1
      have hφ_bound : ∀ (j : Fin d) (x : Fin n → Vec d),
          |φ j x| ≤ |CΩ j| := by
        intro j x
        exact le_trans (hCΩ j (π.1 x).1 (π.1 x).2) (le_abs_self _)
      have hgL1_enorm : ∀ j : Fin d,
          (∫⁻ t : Vec d,
            ∫⁻ x : Fin n → Vec d,
              ‖g (Y x) j‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) < ⊤ := by
        intro j
        simpa [Real.enorm_eq_ofReal_abs] using hgL1 j
      have hφ_integrable_sample : ∀ (j : Fin d) (m : Vec d),
          Integrable (φ j) (sampleMeasure n m Sigma) := by
        intro j m
        refine Integrable.of_bound (hφ_meas j).aestronglyMeasurable |CΩ j| ?_
        exact Eventually.of_forall fun x => by
          simpa [Real.norm_eq_abs] using hφ_bound j x
      have hφ_integral_bound : ∀ (j : Fin d) (m : Vec d),
          |∫ x : Fin n → Vec d, φ j x ∂sampleMeasure n m Sigma| ≤ |CΩ j| := by
        intro j m
        have h := MeasureTheory.norm_integral_le_of_norm_le_const
          (μ := sampleMeasure n m Sigma) (f := φ j) (C := |CΩ j|)
          (Eventually.of_forall fun x => by
            simpa [Real.norm_eq_abs] using hφ_bound j x)
        simpa [Real.norm_eq_abs] using h
      have hφt_meas : ∀ j : Fin d,
          Measurable (fun t : Vec d =>
            ∫ x : Fin n → Vec d,
              φ j x * t j ∂sampleMeasure n (localMean n mu t) Sigma) := by
        intro j
        have hfun : (fun t : Vec d =>
            ∫ x : Fin n → Vec d,
              φ j x * t j ∂sampleMeasure n (localMean n mu t) Sigma) =
            fun t : Vec d =>
              (∫ x : Fin n → Vec d,
                φ j x ∂sampleMeasure n (localMean n mu t) Sigma) * t j := by
          funext t
          exact integral_mul_const (t j) (φ j)
        rw [hfun]
        exact (hparam_meas (φ j) (hφ_meas j)).mul (measurable_pi_apply j)
      have hφt_integrable : ∀ j : Fin d,
          Integrable (fun t : Vec d =>
            ∫ x : Fin n → Vec d,
              φ j x * t j ∂sampleMeasure n (localMean n mu t) Sigma) tau := by
        intro j
        refine hintegrable_ball _ (hφt_meas j) (|CΩ j| * M) ?_
        intro t ht
        have hrew : (∫ x : Fin n → Vec d,
              φ j x * t j ∂sampleMeasure n (localMean n mu t) Sigma) =
            (∫ x : Fin n → Vec d,
              φ j x ∂sampleMeasure n (localMean n mu t) Sigma) * t j :=
          integral_mul_const (t j) (φ j)
        rw [hrew, abs_mul]
        exact mul_le_mul (hφ_integral_bound j (localMean n mu t))
          (hlocalBall_coord t ht j) (abs_nonneg _) (abs_nonneg _)
      have hleft_eval :
          (∫ t : Vec d,
            ∫ x : Fin n → Vec d,
              eucDot (π.1 x).1 t ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) =
          ∑ j : Fin d,
            ∫ t : Vec d,
              ∫ x : Fin n → Vec d,
                φ j x * t j ∂sampleMeasure n (localMean n mu t) Sigma ∂tau := by
        calc
          (∫ t : Vec d,
            ∫ x : Fin n → Vec d,
              eucDot (π.1 x).1 t ∂sampleMeasure n (localMean n mu t) Sigma ∂tau)
              = ∫ t : Vec d,
                  ∑ j : Fin d,
                    ∫ x : Fin n → Vec d,
                      φ j x * t j ∂sampleMeasure n (localMean n mu t) Sigma ∂tau := by
                congr 1
                funext t
                unfold eucDot
                exact integral_finset_sum Finset.univ fun j _ =>
                  (hφ_integrable_sample j (localMean n mu t)).mul_const (t j)
          _ = ∑ j : Fin d,
                ∫ t : Vec d,
                  ∫ x : Fin n → Vec d,
                    φ j x * t j ∂sampleMeasure n (localMean n mu t) Sigma ∂tau := by
                exact integral_finset_sum Finset.univ fun j _ => hφt_integrable j
      let Fg : Fin d → (Fin n → Vec d) → ℝ :=
        fun j x => φ j x * g (Y x) j
      have hgY_meas : ∀ j : Fin d, Measurable (fun x : Fin n → Vec d => g (Y x) j) := by
        intro j
        exact (measurable_pi_apply j).comp (hg_meas.comp hY_meas)
      have hFg_meas : ∀ j : Fin d, Measurable (Fg j) := by
        intro j
        exact (hφ_meas j).mul (hgY_meas j)
      have hFg_enorm_bound : ∀ (j : Fin d) (x : Fin n → Vec d),
          ‖Fg j x‖ₑ ≤ ENNReal.ofReal |CΩ j| * ‖g (Y x) j‖ₑ := by
        intro j x
        calc
          ‖Fg j x‖ₑ = ENNReal.ofReal |φ j x * g (Y x) j| :=
            Real.enorm_eq_ofReal_abs _
          _ ≤ ENNReal.ofReal (|CΩ j| * |g (Y x) j|) := by
            apply ENNReal.ofReal_le_ofReal
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hφ_bound j x) (abs_nonneg _)
          _ = ENNReal.ofReal |CΩ j| * ENNReal.ofReal |g (Y x) j| :=
            ENNReal.ofReal_mul (abs_nonneg _)
          _ = ENNReal.ofReal |CΩ j| * ‖g (Y x) j‖ₑ := by
            rw [Real.enorm_eq_ofReal_abs]
      have hFg_fin : ∀ j : Fin d,
          (∫⁻ t : Vec d,
            ∫⁻ x : Fin n → Vec d,
              ‖Fg j x‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) < ⊤ := by
        intro j
        have hinner_le : ∀ t : Vec d,
            (∫⁻ x : Fin n → Vec d,
              ‖Fg j x‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma) ≤
            ENNReal.ofReal |CΩ j| *
              (∫⁻ x : Fin n → Vec d,
                ‖g (Y x) j‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma) := by
          intro t
          calc
            (∫⁻ x : Fin n → Vec d,
              ‖Fg j x‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma)
                ≤ ∫⁻ x : Fin n → Vec d,
                    (ENNReal.ofReal |CΩ j| * ‖g (Y x) j‖ₑ)
                      ∂sampleMeasure n (localMean n mu t) Sigma :=
                  lintegral_mono fun x => hFg_enorm_bound j x
            _ = ENNReal.ofReal |CΩ j| *
                  (∫⁻ x : Fin n → Vec d,
                    ‖g (Y x) j‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma) :=
                  lintegral_const_mul (ENNReal.ofReal |CΩ j|) (hgY_meas j).enorm
        have houter_le :
            (∫⁻ t : Vec d,
              ∫⁻ x : Fin n → Vec d,
                ‖Fg j x‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) ≤
            ENNReal.ofReal |CΩ j| *
              (∫⁻ t : Vec d,
                ∫⁻ x : Fin n → Vec d,
                  ‖g (Y x) j‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) := by
          calc
            (∫⁻ t : Vec d,
              ∫⁻ x : Fin n → Vec d,
                ‖Fg j x‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma ∂tau)
                ≤ ∫⁻ t : Vec d,
                    (ENNReal.ofReal |CΩ j| *
                      (∫⁻ x : Fin n → Vec d,
                        ‖g (Y x) j‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma)) ∂tau :=
                  lintegral_mono hinner_le
            _ = ENNReal.ofReal |CΩ j| *
                  (∫⁻ t : Vec d,
                    ∫⁻ x : Fin n → Vec d,
                      ‖g (Y x) j‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) :=
                  lintegral_const_mul (ENNReal.ofReal |CΩ j|)
                    (hparam_lintegral_meas (fun x : Fin n → Vec d => g (Y x) j) (hgY_meas j))
        exact lt_of_le_of_lt houter_le
          (ENNReal.mul_lt_top
            (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top) (hgL1_enorm j))
      have hFg_outer_integrable : ∀ j : Fin d,
          Integrable (fun t : Vec d =>
            ∫ x : Fin n → Vec d,
              Fg j x ∂sampleMeasure n (localMean n mu t) Sigma) tau := by
        intro j
        exact houter_integrable (Fg j) (hFg_meas j) (hFg_fin j)
      have hFg_inner_ae : ∀ j : Fin d,
          ∀ᵐ t : Vec d ∂tau,
            Integrable (fun x : Fin n → Vec d => g (Y x) j)
              (sampleMeasure n (localMean n mu t) Sigma) := by
        intro j
        have hmeasI := hparam_lintegral_meas (fun x : Fin n → Vec d => g (Y x) j) (hgY_meas j)
        have haelt : ∀ᵐ t : Vec d ∂tau,
            (∫⁻ x : Fin n → Vec d,
              ‖g (Y x) j‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma) < ⊤ :=
          MeasureTheory.ae_lt_top hmeasI (ne_of_lt (hgL1_enorm j))
        filter_upwards [haelt] with t ht
        exact ⟨(hgY_meas j).aestronglyMeasurable, ht⟩
      have hFg_inner_all : ∀ᵐ t : Vec d ∂tau,
          ∀ j : Fin d,
            Integrable (Fg j) (sampleMeasure n (localMean n mu t) Sigma) := by
        rw [Filter.eventually_all]
        intro j
        filter_upwards [hFg_inner_ae j] with t ht
        exact ht.bdd_mul (hφ_meas j).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            simpa [Real.norm_eq_abs] using hφ_bound j x)
      have hright_inner_ae : ∀ᵐ t : Vec d ∂tau,
          (∫ x : Fin n → Vec d,
            ∑ j : Fin d,
              φ j x * g (Y x) j
              ∂sampleMeasure n (localMean n mu t) Sigma) =
          ∑ j : Fin d,
            ∫ x : Fin n → Vec d,
              Fg j x ∂sampleMeasure n (localMean n mu t) Sigma := by
        filter_upwards [hFg_inner_all] with t ht
        exact integral_finset_sum Finset.univ fun j _ => ht j
      have hright_eval :
          (∫ t : Vec d,
            ∫ x : Fin n → Vec d,
              eucDot (π.1 x).1 (g (Y x))
                ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) =
          ∑ j : Fin d,
            ∫ t : Vec d,
              ∫ x : Fin n → Vec d,
                Fg j x ∂sampleMeasure n (localMean n mu t) Sigma ∂tau := by
        calc
          (∫ t : Vec d,
            ∫ x : Fin n → Vec d,
              eucDot (π.1 x).1 (g (Y x))
                ∂sampleMeasure n (localMean n mu t) Sigma ∂tau)
              = ∫ t : Vec d,
                  ∫ x : Fin n → Vec d,
                    ∑ j : Fin d, φ j x * g (Y x) j
                    ∂sampleMeasure n (localMean n mu t) Sigma ∂tau := by
                apply integral_congr_ae
                filter_upwards with t
                apply integral_congr_ae
                filter_upwards with x
                simp [eucDot, φ]
          _ = ∫ t : Vec d,
                ∑ j : Fin d,
                  ∫ x : Fin n → Vec d,
                    Fg j x ∂sampleMeasure n (localMean n mu t) Sigma ∂tau := by
                apply integral_congr_ae
                filter_upwards [hright_inner_ae] with t ht
                exact ht
          _ = ∑ j : Fin d,
                ∫ t : Vec d,
                  ∫ x : Fin n → Vec d,
                    Fg j x ∂sampleMeasure n (localMean n mu t) Sigma ∂tau := by
                exact integral_finset_sum Finset.univ fun j _ => hFg_outer_integrable j
      calc
        (∫ t : Vec d,
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 t ∂sampleMeasure n (localMean n mu t) Sigma ∂tau)
            = ∑ j : Fin d,
                ∫ t : Vec d,
                  ∫ x : Fin n → Vec d,
                    φ j x * t j ∂sampleMeasure n (localMean n mu t) Sigma ∂tau :=
              hleft_eval
        _ = ∑ j : Fin d,
                ∫ t : Vec d,
                  ∫ x : Fin n → Vec d,
                    Fg j x ∂sampleMeasure n (localMean n mu t) Sigma ∂tau := by
              apply Finset.sum_congr rfl
              intro j _
              simpa [Fg, φ, Y] using
                hmoment (φ j) (hφ_meas j) ⟨|CΩ j|, hφ_bound j⟩ j
        _ = (∫ t : Vec d,
              ∫ x : Fin n → Vec d,
                eucDot (π.1 x).1 (g (Y x))
                  ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) :=
              hright_eval.symm
    have haction_data : ∀ (π : Policy d n Omega),
        ((∫ t : Vec d,
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (localMean n mu t)
              ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) =
        (∫ t : Vec d,
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (localMean n mu (g (Y x)))
              ∂sampleMeasure n (localMean n mu t) Sigma ∂tau)) ∧
        Integrable (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (localMean n mu t)
              ∂sampleMeasure n (localMean n mu t) Sigma) tau ∧
        Integrable (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (localMean n mu (g (Y x)))
              ∂sampleMeasure n (localMean n mu t) Sigma) tau ∧
        (∀ᵐ t : Vec d ∂tau,
          Integrable (fun x : Fin n → Vec d =>
            eucDot (π.1 x).1 (g (Y x)))
            (sampleMeasure n (localMean n mu t) Sigma)) ∧
        (∀ᵐ t : Vec d ∂tau,
          Integrable (fun x : Fin n → Vec d =>
            eucDot (π.1 x).1 (localMean n mu (g (Y x))))
            (sampleMeasure n (localMean n mu t) Sigma)) := by
      intro π
      let φ : Fin d → (Fin n → Vec d) → ℝ :=
        fun j x => (π.1 x).1 j
      have hφ_meas : ∀ j : Fin d, Measurable (φ j) := by
        intro j
        exact (hφ_data π j).1
      have hφ_bound : ∀ (j : Fin d) (x : Fin n → Vec d),
          |φ j x| ≤ |CΩ j| := by
        intro j x
        exact le_trans (hCΩ j (π.1 x).1 (π.1 x).2) (le_abs_self _)
      have hπ_vec_meas : Measurable (fun x : Fin n → Vec d => (π.1 x).1) :=
        measurable_subtype_coe.comp π.2
      have hY_meas' : Measurable (fun x : Fin n → Vec d => g (Y x)) :=
        hg_meas.comp hY_meas
      have hgY_meas : ∀ j : Fin d,
          Measurable (fun x : Fin n → Vec d => g (Y x) j) := by
        intro j
        exact (measurable_pi_apply j).comp hY_meas'
      have heuc_local : ∀ (w v : Vec d),
          eucDot w (localMean n mu v) = eucDot w mu + c * eucDot w v := by
        intro w v
        simp [localMean, c, eucDot, Finset.sum_add_distrib, Finset.mul_sum,
          mul_add, mul_assoc, mul_left_comm, mul_comm]
      let Kmu : ℝ := ∑ j : Fin d, |CΩ j| * |mu j|
      have heuc_left_meas : ∀ v : Vec d, Measurable (fun w : Vec d => eucDot w v) := by
        intro v
        unfold eucDot
        fun_prop
      have hmu_dot_meas : Measurable (fun x : Fin n → Vec d =>
          eucDot (π.1 x).1 mu) :=
        (heuc_left_meas mu).comp hπ_vec_meas
      have hmu_dot_bound : ∀ x : Fin n → Vec d,
          |eucDot (π.1 x).1 mu| ≤ Kmu := by
        intro x
        calc
          |eucDot (π.1 x).1 mu|
              ≤ ∑ j : Fin d, |(π.1 x).1 j * mu j| := by
                unfold eucDot
                exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin d, |(π.1 x).1 j| * |mu j| := by
                simp [abs_mul]
          _ ≤ ∑ j : Fin d, |CΩ j| * |mu j| := by
                exact Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_right (hφ_bound j x) (abs_nonneg _)
      have hDm_meas : Measurable (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 mu ∂sampleMeasure n (localMean n mu t) Sigma) :=
        hparam_meas _ hmu_dot_meas
      have hDm_int : Integrable (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 mu ∂sampleMeasure n (localMean n mu t) Sigma) tau := by
        refine hintegrable_ball _ hDm_meas Kmu ?_
        intro t _
        have h := MeasureTheory.norm_integral_le_of_norm_le_const
          (μ := sampleMeasure n (localMean n mu t) Sigma)
          (f := fun x : Fin n → Vec d => eucDot (π.1 x).1 mu) (C := Kmu)
          (Eventually.of_forall fun x => by
            simpa [Real.norm_eq_abs] using hmu_dot_bound x)
        simpa [Real.norm_eq_abs] using h
      have hGφ_meas : ∀ j : Fin d, Measurable (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            φ j x ∂sampleMeasure n (localMean n mu t) Sigma) := by
        intro j
        exact hparam_meas (φ j) (hφ_meas j)
      have hGφ_bound : ∀ (j : Fin d) (t : Vec d),
          |∫ x : Fin n → Vec d,
            φ j x ∂sampleMeasure n (localMean n mu t) Sigma| ≤ |CΩ j| := by
        intro j t
        have h := MeasureTheory.norm_integral_le_of_norm_le_const
          (μ := sampleMeasure n (localMean n mu t) Sigma)
          (f := φ j) (C := |CΩ j|)
          (Eventually.of_forall fun x => by
            simpa [Real.norm_eq_abs] using hφ_bound j x)
        simpa [Real.norm_eq_abs] using h
      have hDt_fun_eq : (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 t ∂sampleMeasure n (localMean n mu t) Sigma) =
          fun t : Vec d =>
            ∑ j : Fin d,
              (∫ x : Fin n → Vec d,
                φ j x ∂sampleMeasure n (localMean n mu t) Sigma) * t j := by
        funext t
        have hφ_int : ∀ j : Fin d,
            Integrable (fun x : Fin n → Vec d => φ j x * t j)
              (sampleMeasure n (localMean n mu t) Sigma) := by
          intro j
          refine Integrable.of_bound
            ((hφ_meas j).mul measurable_const).aestronglyMeasurable
            (|CΩ j| * |t j|) (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hφ_bound j x) (abs_nonneg _)
        calc
          (∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 t ∂sampleMeasure n (localMean n mu t) Sigma)
              = ∫ x : Fin n → Vec d,
                  ∑ j : Fin d, φ j x * t j
                  ∂sampleMeasure n (localMean n mu t) Sigma := by
                apply integral_congr_ae
                filter_upwards with x
                simp [eucDot, φ]
          _ = ∑ j : Fin d,
                ∫ x : Fin n → Vec d,
                  φ j x * t j ∂sampleMeasure n (localMean n mu t) Sigma :=
                integral_finset_sum Finset.univ fun j _ => hφ_int j
          _ = ∑ j : Fin d,
                (∫ x : Fin n → Vec d,
                  φ j x ∂sampleMeasure n (localMean n mu t) Sigma) * t j := by
                apply Finset.sum_congr rfl
                intro j _
                exact integral_mul_const (t j) (φ j)
      have hDt_meas : Measurable (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 t ∂sampleMeasure n (localMean n mu t) Sigma) := by
        rw [hDt_fun_eq]
        exact Finset.measurable_sum Finset.univ fun j _ =>
          (hGφ_meas j).mul (measurable_pi_apply j)
      let Kt : ℝ := ∑ j : Fin d, |CΩ j| * M
      have hDt_int : Integrable (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 t ∂sampleMeasure n (localMean n mu t) Sigma) tau := by
        refine hintegrable_ball _ hDt_meas Kt ?_
        intro t ht
        have hfun_bound : ∀ x : Fin n → Vec d,
            |eucDot (π.1 x).1 t| ≤ Kt := by
          intro x
          calc
            |eucDot (π.1 x).1 t|
                ≤ ∑ j : Fin d, |(π.1 x).1 j * t j| := by
                  unfold eucDot
                  exact Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin d, |(π.1 x).1 j| * |t j| := by simp [abs_mul]
            _ ≤ ∑ j : Fin d, |CΩ j| * M := by
                  exact Finset.sum_le_sum fun j _ =>
                    mul_le_mul (hφ_bound j x) (hlocalBall_coord t ht j)
                      (abs_nonneg _) (abs_nonneg _)
        have h := MeasureTheory.norm_integral_le_of_norm_le_const
          (μ := sampleMeasure n (localMean n mu t) Sigma)
          (f := fun x : Fin n → Vec d => eucDot (π.1 x).1 t) (C := Kt)
          (Eventually.of_forall fun x => by
            simpa [Real.norm_eq_abs] using hfun_bound x)
        simpa [Real.norm_eq_abs] using h
      let FgVec : (Fin n → Vec d) → ℝ :=
        fun x => eucDot (π.1 x).1 (g (Y x))
      have hFgVec_coord_meas : ∀ j : Fin d,
          Measurable (fun x : Fin n → Vec d =>
            (π.1 x).1 j * g (Y x) j) := by
        intro j
        exact ((measurable_pi_apply j).comp hπ_vec_meas).mul
          ((measurable_pi_apply j).comp hY_meas')
      have hFgVec_meas : Measurable FgVec := by
        unfold FgVec eucDot
        exact Finset.measurable_sum Finset.univ fun j _ => hFgVec_coord_meas j
      have hFgVec_fin :
          (∫⁻ t : Vec d,
            ∫⁻ x : Fin n → Vec d,
              ‖FgVec x‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) < ⊤ := by
        have hFgVec_enorm_bound : ∀ x : Fin n → Vec d,
            ‖FgVec x‖ₑ ≤
              ∑ j : Fin d,
                ENNReal.ofReal |CΩ j| * ‖g (Y x) j‖ₑ := by
          intro x
          have hsum : FgVec x =
              ∑ j : Fin d, (π.1 x).1 j * g (Y x) j := by
            simp [FgVec, eucDot]
          rw [hsum]
          refine (enorm_sum_le Finset.univ _).trans ?_
          refine Finset.sum_le_sum ?_
          intro j _
          calc
            ‖(π.1 x).1 j * g (Y x) j‖ₑ =
                ENNReal.ofReal |(π.1 x).1 j * g (Y x) j| :=
              Real.enorm_eq_ofReal_abs _
            _ ≤ ENNReal.ofReal (|CΩ j| * |g (Y x) j|) := by
              apply ENNReal.ofReal_le_ofReal
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hφ_bound j x) (abs_nonneg _)
            _ = ENNReal.ofReal |CΩ j| * ENNReal.ofReal |g (Y x) j| :=
              ENNReal.ofReal_mul (abs_nonneg _)
            _ = ENNReal.ofReal |CΩ j| * ‖g (Y x) j‖ₑ := by
              rw [Real.enorm_eq_ofReal_abs]
        have hinner_le : ∀ t : Vec d,
            (∫⁻ x : Fin n → Vec d,
              ‖FgVec x‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma) ≤
            ∑ j : Fin d,
              ENNReal.ofReal |CΩ j| *
                (∫⁻ x : Fin n → Vec d,
                  ‖g (Y x) j‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma) := by
          intro t
          calc
            (∫⁻ x : Fin n → Vec d,
              ‖FgVec x‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma)
                ≤ ∫⁻ x : Fin n → Vec d,
                    (∑ j : Fin d,
                      ENNReal.ofReal |CΩ j| * ‖g (Y x) j‖ₑ)
                      ∂sampleMeasure n (localMean n mu t) Sigma :=
                  lintegral_mono fun x => hFgVec_enorm_bound x
            _ = ∑ j : Fin d,
                  ∫⁻ x : Fin n → Vec d,
                    (ENNReal.ofReal |CΩ j| * ‖g (Y x) j‖ₑ)
                      ∂sampleMeasure n (localMean n mu t) Sigma :=
                  lintegral_finset_sum Finset.univ fun j _ =>
                    measurable_const.mul (hgY_meas j).enorm
            _ = ∑ j : Fin d,
                  ENNReal.ofReal |CΩ j| *
                    (∫⁻ x : Fin n → Vec d,
                      ‖g (Y x) j‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma) := by
                  apply Finset.sum_congr rfl
                  intro j _
                  exact lintegral_const_mul (ENNReal.ofReal |CΩ j|) (hgY_meas j).enorm
        have houter_le :
            (∫⁻ t : Vec d,
              ∫⁻ x : Fin n → Vec d,
                ‖FgVec x‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) ≤
            ∑ j : Fin d,
              ENNReal.ofReal |CΩ j| *
                (∫⁻ t : Vec d,
                  ∫⁻ x : Fin n → Vec d,
                    ‖g (Y x) j‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) := by
          calc
            (∫⁻ t : Vec d,
              ∫⁻ x : Fin n → Vec d,
                ‖FgVec x‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma ∂tau)
                ≤ ∫⁻ t : Vec d,
                    (∑ j : Fin d,
                      ENNReal.ofReal |CΩ j| *
                        (∫⁻ x : Fin n → Vec d,
                          ‖g (Y x) j‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma)) ∂tau :=
                  lintegral_mono hinner_le
            _ = ∑ j : Fin d,
                  ∫⁻ t : Vec d,
                    (ENNReal.ofReal |CΩ j| *
                      (∫⁻ x : Fin n → Vec d,
                        ‖g (Y x) j‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma)) ∂tau :=
                  lintegral_finset_sum Finset.univ fun j _ =>
                    measurable_const.mul
                      (hparam_lintegral_meas (fun x : Fin n → Vec d => g (Y x) j) (hgY_meas j))
            _ = ∑ j : Fin d,
                  ENNReal.ofReal |CΩ j| *
                    (∫⁻ t : Vec d,
                      ∫⁻ x : Fin n → Vec d,
                        ‖g (Y x) j‖ₑ ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) := by
                  apply Finset.sum_congr rfl
                  intro j _
                  exact lintegral_const_mul (ENNReal.ofReal |CΩ j|)
                    (hparam_lintegral_meas (fun x : Fin n → Vec d => g (Y x) j) (hgY_meas j))
        exact lt_of_le_of_lt houter_le <| ENNReal.sum_lt_top.mpr fun j _ =>
          ENNReal.mul_lt_top
            (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
            (by simpa [Real.enorm_eq_ofReal_abs] using hgL1 j)
      have hDg_meas : Measurable (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (g (Y x))
              ∂sampleMeasure n (localMean n mu t) Sigma) :=
        hparam_meas FgVec hFgVec_meas
      have hDg_int : Integrable (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (g (Y x))
              ∂sampleMeasure n (localMean n mu t) Sigma) tau :=
        houter_integrable FgVec hFgVec_meas hFgVec_fin
      have hinner_local_t : ∀ t : Vec d,
          (∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (localMean n mu t)
              ∂sampleMeasure n (localMean n mu t) Sigma) =
          (∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 mu
              ∂sampleMeasure n (localMean n mu t) Sigma) +
          c * (∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 t
              ∂sampleMeasure n (localMean n mu t) Sigma) := by
        intro t
        have h1 : Integrable (fun x : Fin n → Vec d =>
            eucDot (π.1 x).1 mu) (sampleMeasure n (localMean n mu t) Sigma) := by
          refine Integrable.of_bound hmu_dot_meas.aestronglyMeasurable Kmu
            (Eventually.of_forall fun x => by
              simpa [Real.norm_eq_abs] using hmu_dot_bound x)
        have h2 : Integrable (fun x : Fin n → Vec d =>
            eucDot (π.1 x).1 t) (sampleMeasure n (localMean n mu t) Sigma) := by
          let K := ∑ j : Fin d, |CΩ j| * |t j|
          refine Integrable.of_bound ?_ K (Eventually.of_forall fun x => ?_)
          · exact ((heuc_left_meas t).comp hπ_vec_meas).aestronglyMeasurable
          · simpa [Real.norm_eq_abs] using (show
              |eucDot (π.1 x).1 t| ≤ K by
                calc
                  |eucDot (π.1 x).1 t|
                      ≤ ∑ j : Fin d, |(π.1 x).1 j * t j| := by
                        unfold eucDot
                        exact Finset.abs_sum_le_sum_abs _ _
                  _ = ∑ j : Fin d, |(π.1 x).1 j| * |t j| := by simp [abs_mul]
                  _ ≤ ∑ j : Fin d, |CΩ j| * |t j| := by
                        exact Finset.sum_le_sum fun j _ =>
                          mul_le_mul_of_nonneg_right (hφ_bound j x) (abs_nonneg _))
        calc
          (∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (localMean n mu t)
              ∂sampleMeasure n (localMean n mu t) Sigma)
              = ∫ x : Fin n → Vec d,
                  (eucDot (π.1 x).1 mu + c * eucDot (π.1 x).1 t)
                  ∂sampleMeasure n (localMean n mu t) Sigma := by
                apply integral_congr_ae
                filter_upwards with x
                exact heuc_local (π.1 x).1 t
          _ = (∫ x : Fin n → Vec d,
                eucDot (π.1 x).1 mu
                  ∂sampleMeasure n (localMean n mu t) Sigma) +
              (∫ x : Fin n → Vec d,
                c * eucDot (π.1 x).1 t
                  ∂sampleMeasure n (localMean n mu t) Sigma) :=
                integral_add h1 (h2.const_mul c)
          _ = (∫ x : Fin n → Vec d,
                eucDot (π.1 x).1 mu
                  ∂sampleMeasure n (localMean n mu t) Sigma) +
              c * (∫ x : Fin n → Vec d,
                eucDot (π.1 x).1 t
                  ∂sampleMeasure n (localMean n mu t) Sigma) := by
                rw [integral_const_mul]
      have hFgVec_inner_ae : ∀ᵐ t : Vec d ∂tau,
          Integrable FgVec (sampleMeasure n (localMean n mu t) Sigma) := by
        have hmeasI := hparam_lintegral_meas FgVec hFgVec_meas
        have haelt := MeasureTheory.ae_lt_top hmeasI (ne_of_lt hFgVec_fin)
        filter_upwards [haelt] with t ht
        exact ⟨hFgVec_meas.aestronglyMeasurable, ht⟩
      have hinner_local_g : ∀ᵐ t : Vec d ∂tau,
          (∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (localMean n mu (g (Y x)))
              ∂sampleMeasure n (localMean n mu t) Sigma) =
          (∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 mu
              ∂sampleMeasure n (localMean n mu t) Sigma) +
          c * (∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (g (Y x))
              ∂sampleMeasure n (localMean n mu t) Sigma) := by
        filter_upwards [hFgVec_inner_ae] with t h2
        have h1 : Integrable (fun x : Fin n → Vec d =>
            eucDot (π.1 x).1 mu) (sampleMeasure n (localMean n mu t) Sigma) := by
          refine Integrable.of_bound hmu_dot_meas.aestronglyMeasurable Kmu
            (Eventually.of_forall fun x => by
              simpa [Real.norm_eq_abs] using hmu_dot_bound x)
        calc
          (∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (localMean n mu (g (Y x)))
              ∂sampleMeasure n (localMean n mu t) Sigma)
              = ∫ x : Fin n → Vec d,
                  (eucDot (π.1 x).1 mu +
                    c * eucDot (π.1 x).1 (g (Y x)))
                  ∂sampleMeasure n (localMean n mu t) Sigma := by
                apply integral_congr_ae
                filter_upwards with x
                exact heuc_local (π.1 x).1 (g (Y x))
          _ = (∫ x : Fin n → Vec d,
                eucDot (π.1 x).1 mu
                  ∂sampleMeasure n (localMean n mu t) Sigma) +
              (∫ x : Fin n → Vec d,
                c * eucDot (π.1 x).1 (g (Y x))
                  ∂sampleMeasure n (localMean n mu t) Sigma) :=
                integral_add h1 (h2.const_mul c)
          _ = (∫ x : Fin n → Vec d,
                eucDot (π.1 x).1 mu
                  ∂sampleMeasure n (localMean n mu t) Sigma) +
              c * (∫ x : Fin n → Vec d,
                eucDot (π.1 x).1 (g (Y x))
                  ∂sampleMeasure n (localMean n mu t) Sigma) := by
                rw [integral_const_mul]
      have hAt_int : Integrable (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (localMean n mu t)
              ∂sampleMeasure n (localMean n mu t) Sigma) tau := by
        have hfun : (fun t : Vec d =>
            ∫ x : Fin n → Vec d,
              eucDot (π.1 x).1 (localMean n mu t)
                ∂sampleMeasure n (localMean n mu t) Sigma) =
            fun t : Vec d =>
              (∫ x : Fin n → Vec d,
                eucDot (π.1 x).1 mu
                  ∂sampleMeasure n (localMean n mu t) Sigma) +
              c * (∫ x : Fin n → Vec d,
                eucDot (π.1 x).1 t
                  ∂sampleMeasure n (localMean n mu t) Sigma) := by
          funext t
          exact hinner_local_t t
        rw [hfun]
        exact hDm_int.add (hDt_int.const_mul c)
      have hAg_int : Integrable (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (localMean n mu (g (Y x)))
              ∂sampleMeasure n (localMean n mu t) Sigma) tau := by
        have hsum_int : Integrable (fun t : Vec d =>
            (∫ x : Fin n → Vec d,
              eucDot (π.1 x).1 mu
                ∂sampleMeasure n (localMean n mu t) Sigma) +
            c * (∫ x : Fin n → Vec d,
              eucDot (π.1 x).1 (g (Y x))
                ∂sampleMeasure n (localMean n mu t) Sigma)) tau :=
          hDm_int.add (hDg_int.const_mul c)
        refine hsum_int.congr ?_
        filter_upwards [hinner_local_g] with t ht
        exact ht.symm
      have hAg_inner_ae : ∀ᵐ t : Vec d ∂tau,
          Integrable (fun x : Fin n → Vec d =>
            eucDot (π.1 x).1 (localMean n mu (g (Y x))))
            (sampleMeasure n (localMean n mu t) Sigma) := by
        filter_upwards [hFgVec_inner_ae] with t h2
        have h1 : Integrable (fun x : Fin n → Vec d =>
            eucDot (π.1 x).1 mu)
            (sampleMeasure n (localMean n mu t) Sigma) := by
          refine Integrable.of_bound hmu_dot_meas.aestronglyMeasurable Kmu
            (Eventually.of_forall fun x => by
              simpa [Real.norm_eq_abs] using hmu_dot_bound x)
        refine (h1.add (h2.const_mul c)).congr ?_
        filter_upwards with x
        exact (heuc_local (π.1 x).1 (g (Y x))).symm
      refine ⟨?_, hAt_int, hAg_int, hFgVec_inner_ae, hAg_inner_ae⟩
      calc
        (∫ t : Vec d,
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (localMean n mu t)
              ∂sampleMeasure n (localMean n mu t) Sigma ∂tau)
            = ∫ t : Vec d,
                ((∫ x : Fin n → Vec d,
                  eucDot (π.1 x).1 mu
                    ∂sampleMeasure n (localMean n mu t) Sigma) +
                c * (∫ x : Fin n → Vec d,
                  eucDot (π.1 x).1 t
                    ∂sampleMeasure n (localMean n mu t) Sigma)) ∂tau := by
              apply integral_congr_ae
              filter_upwards with t
              exact hinner_local_t t
        _ = (∫ t : Vec d,
                ∫ x : Fin n → Vec d,
                  eucDot (π.1 x).1 mu
                    ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) +
              c * (∫ t : Vec d,
                ∫ x : Fin n → Vec d,
                  eucDot (π.1 x).1 t
                    ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) := by
              rw [integral_add hDm_int (hDt_int.const_mul c), integral_const_mul]
        _ = (∫ t : Vec d,
                ∫ x : Fin n → Vec d,
                  eucDot (π.1 x).1 mu
                    ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) +
              c * (∫ t : Vec d,
                ∫ x : Fin n → Vec d,
                  eucDot (π.1 x).1 (g (Y x))
                    ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) := by
              rw [haction_dot_eq π]
        _ = (∫ t : Vec d,
                ((∫ x : Fin n → Vec d,
                  eucDot (π.1 x).1 mu
                    ∂sampleMeasure n (localMean n mu t) Sigma) +
                c * (∫ x : Fin n → Vec d,
                  eucDot (π.1 x).1 (g (Y x))
                    ∂sampleMeasure n (localMean n mu t) Sigma)) ∂tau) := by
              rw [integral_add hDm_int (hDg_int.const_mul c), integral_const_mul]
        _ = (∫ t : Vec d,
              ∫ x : Fin n → Vec d,
                eucDot (π.1 x).1 (localMean n mu (g (Y x)))
                  ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) := by
              apply integral_congr_ae
              filter_upwards [hinner_local_g] with t ht
              exact ht.symm
    have hCΩ_nonneg : ∀ j : Fin d, 0 ≤ CΩ j := by
      intro j
      simpa using hCΩ j 0 hOmega_zero
    let Fouter : Vec d → ℝ := fun t =>
      ∫ x : Fin n → Vec d,
        supportFunction Omega (localMean n mu t)
        ∂sampleMeasure n (localMean n mu t) Sigma
    have hFouter_eq : Fouter =
        fun t : Vec d => supportFunction Omega (localMean n mu t) := by
      funext t
      simp [Fouter]
    have hFouter_base_meas : Measurable (fun t : Vec d =>
        supportFunction Omega (localMean n mu t)) :=
      hsupport_meas.comp hlocal_meas
    let Ksupp : ℝ := ∑ j : Fin d, CΩ j * (|mu j| + c * M)
    have hFouter_base_int : Integrable
        (fun t : Vec d => supportFunction Omega (localMean n mu t)) tau := by
      refine hintegrable_ball _ hFouter_base_meas Ksupp ?_
      intro t ht
      calc
        |supportFunction Omega (localMean n mu t)|
            ≤ ∑ j : Fin d, CΩ j * |(localMean n mu t) j| :=
              hsupp_bound _
        _ ≤ ∑ j : Fin d, CΩ j * (|mu j| + c * M) := by
              apply Finset.sum_le_sum
              intro j _
              have hcoord : |(localMean n mu t) j| ≤ |mu j| + c * |t j| := by
                have hloc : (localMean n mu t) j = mu j + c * t j := by
                  simp [localMean, c]
                rw [hloc]
                calc
                  |mu j + c * t j| ≤ |mu j| + |c * t j| := abs_add_le _ _
                  _ = |mu j| + c * |t j| := by
                    rw [abs_mul, abs_of_pos hc_pos]
              have hcM : c * |t j| ≤ c * M :=
                mul_le_mul_of_nonneg_left (hlocalBall_coord t ht j) hc_pos.le
              exact mul_le_mul_of_nonneg_left
                (by linarith [hcoord, hcM]) (hCΩ_nonneg j)
        _ = Ksupp := rfl
    have hFouter_int : Integrable Fouter tau := by
      rw [hFouter_eq]
      exact hFouter_base_int
    have haction_local_inner_int : ∀ (π : Policy d n Omega) (t : Vec d),
        Integrable (fun x : Fin n → Vec d =>
          eucDot (π.1 x).1 (localMean n mu t))
          (sampleMeasure n (localMean n mu t) Sigma) := by
      intro π t
      have hvec_meas : Measurable (fun x : Fin n → Vec d => (π.1 x).1) :=
        measurable_subtype_coe.comp π.2
      have hmeas : Measurable (fun x : Fin n → Vec d =>
          eucDot (π.1 x).1 (localMean n mu t)) := by
        unfold eucDot
        exact Finset.measurable_sum Finset.univ fun j _ =>
          ((measurable_pi_apply j).comp hvec_meas).mul measurable_const
      let K : ℝ := ∑ j : Fin d, |CΩ j| * |(localMean n mu t) j|
      refine Integrable.of_bound hmeas.aestronglyMeasurable K
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      calc
        |eucDot (π.1 x).1 (localMean n mu t)|
            ≤ ∑ j : Fin d, |(π.1 x).1 j * (localMean n mu t) j| := by
              unfold eucDot
              exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |(π.1 x).1 j| * |(localMean n mu t) j| := by
              simp [abs_mul]
        _ ≤ ∑ j : Fin d, |CΩ j| * |(localMean n mu t) j| := by
              exact Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_right
                  (le_trans (hCΩ j (π.1 x).1 (π.1 x).2) (le_abs_self _))
                  (abs_nonneg _)
    let J : Policy d n Omega → ℝ := fun π =>
      ∫ t : Vec d,
        ∫ x : Fin n → Vec d,
          (supportFunction Omega (localMean n mu t) -
            eucDot (π.1 x).1 (localMean n mu t))
          ∂sampleMeasure n (localMean n mu t) Sigma ∂tau
    have hJ_formula : ∀ (π : Policy d n Omega),
        J π = (∫ t : Vec d, Fouter t ∂tau) -
          (∫ t : Vec d,
            ∫ x : Fin n → Vec d,
              eucDot (π.1 x).1 (localMean n mu (g (Y x)))
                ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) := by
      intro π
      have hAt_int := (haction_data π).2.1
      have hinner_eq : ∀ t : Vec d,
          (∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu t) -
              eucDot (π.1 x).1 (localMean n mu t))
            ∂sampleMeasure n (localMean n mu t) Sigma) =
          supportFunction Omega (localMean n mu t) -
            (∫ x : Fin n → Vec d,
              eucDot (π.1 x).1 (localMean n mu t)
                ∂sampleMeasure n (localMean n mu t) Sigma) := by
        intro t
        rw [integral_sub (integrable_const _) (haction_local_inner_int π t)]
        simp
      calc
        J π = ∫ t : Vec d,
            (supportFunction Omega (localMean n mu t) -
              (∫ x : Fin n → Vec d,
                eucDot (π.1 x).1 (localMean n mu t)
                  ∂sampleMeasure n (localMean n mu t) Sigma)) ∂tau := by
              dsimp [J]
              apply integral_congr_ae
              filter_upwards with t
              exact hinner_eq t
        _ = (∫ t : Vec d,
              supportFunction Omega (localMean n mu t) ∂tau) -
            (∫ t : Vec d,
              ∫ x : Fin n → Vec d,
                eucDot (π.1 x).1 (localMean n mu t)
                  ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) :=
              integral_sub hFouter_base_int hAt_int
        _ = (∫ t : Vec d, Fouter t ∂tau) -
            (∫ t : Vec d,
              ∫ x : Fin n → Vec d,
                eucDot (π.1 x).1 (localMean n mu (g (Y x)))
                  ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) := by
              rw [← hFouter_eq]
              rw [(haction_data π).1]
    have hAg_le : ∀ (π : Policy d n Omega),
        (∫ t : Vec d,
          ∫ x : Fin n → Vec d,
            eucDot (π.1 x).1 (localMean n mu (g (Y x)))
              ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) ≤
        (∫ t : Vec d,
          ∫ x : Fin n → Vec d,
            eucDot (π0.1 x).1 (localMean n mu (g (Y x)))
              ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) := by
      intro π
      refine integral_mono_ae (haction_data π).2.2.1
        (haction_data π0).2.2.1 ?_
      filter_upwards [(haction_data π).2.2.2.2,
        (haction_data π0).2.2.2.2] with t hπ hπ0
      refine integral_mono hπ hπ0 ?_
      intro x
      exact (hwstar_argmax (localMean n mu (g (Y x)))).2
        (π.1 x).1 (π.1 x).2
    have hJ_ge : ∀ (π : Policy d n Omega), J π0 ≤ J π := by
      intro π
      rw [hJ_formula π0, hJ_formula π]
      linarith [hAg_le π]
    have hB_eq_J : B = J π0 := by
      have hBfun : B = sInf {r : ℝ | ∃ π : Policy d n Omega, r = J π} := rfl
      rw [hBfun]
      apply le_antisymm
      · exact csInf_le (by
            refine ⟨J π0, ?_⟩
            rintro r ⟨π, rfl⟩
            exact hJ_ge π)
          ⟨π0, rfl⟩
      · exact le_csInf ⟨J π0, π0, rfl⟩ fun r ⟨π, hr⟩ => by
          rw [hr]
          exact hJ_ge π
    let H : Vec d → ℝ := fun y =>
      supportFunction Omega (localMean n mu (g y))
    have hH_meas : Measurable H :=
      hsupport_meas.comp (hlocal_meas.comp hg_meas)
    have hH_nonneg : ∀ y : Vec d, 0 ≤ H y := by
      intro y
      change 0 ≤ supportFunction Omega (localMean n mu (g y))
      rw [hsupp]
      simpa [eucDot] using (hwstar_argmax (localMean n mu (g y))).2
        (0 : Vec d) hOmega_zero
    let A : Vec d → ℝ := fun t =>
      ∫ x : Fin n → Vec d,
        H (Y x) ∂sampleMeasure n (localMean n mu t) Sigma
    have hπ0_H : ∀ x : Fin n → Vec d,
        eucDot (π0.1 x).1 (localMean n mu (g (Y x))) = H (Y x) := by
      intro x
      simp [H, π0, hsupp]
    have hA_eq : A = fun t : Vec d =>
        ∫ x : Fin n → Vec d,
          eucDot (π0.1 x).1 (localMean n mu (g (Y x)))
            ∂sampleMeasure n (localMean n mu t) Sigma := by
      funext t
      apply integral_congr_ae
      filter_upwards with x
      exact (hπ0_H x).symm
    have hA_int : Integrable A tau := by
      rw [hA_eq]
      exact (haction_data π0).2.2.1
    have hA_inner_ae : ∀ᵐ t : Vec d ∂tau,
        Integrable (fun x : Fin n → Vec d => H (Y x))
          (sampleMeasure n (localMean n mu t) Sigma) := by
      filter_upwards [(haction_data π0).2.2.2.2] with t ht
      refine ht.congr ?_
      filter_upwards with x
      exact hπ0_H x
    have hH_fin :
        (∫⁻ t : Vec d,
          ∫⁻ x : Fin n → Vec d,
            ENNReal.ofReal (H (Y x))
              ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) < ⊤ := by
      have hinner_eq : ∀ᵐ t : Vec d ∂tau,
          (∫⁻ x : Fin n → Vec d,
            ENNReal.ofReal (H (Y x))
              ∂sampleMeasure n (localMean n mu t) Sigma) = ‖A t‖ₑ := by
        filter_upwards [hA_inner_ae] with t hInt
        have hmeasHY : Measurable (fun x : Fin n → Vec d => H (Y x)) :=
          hH_meas.comp hY_meas
        have hnonneg : ∀ x : Fin n → Vec d, 0 ≤ H (Y x) :=
          fun x => hH_nonneg (Y x)
        have hint_eq : A t =
            (∫⁻ x : Fin n → Vec d,
              ENNReal.ofReal (H (Y x))
                ∂sampleMeasure n (localMean n mu t) Sigma).toReal :=
          MeasureTheory.integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall hnonneg) hmeasHY.aestronglyMeasurable
        have hI_lt :
            (∫⁻ x : Fin n → Vec d,
              ENNReal.ofReal (H (Y x))
                ∂sampleMeasure n (localMean n mu t) Sigma) < ⊤ := by
          have hlt : (∫⁻ x : Fin n → Vec d,
              ‖H (Y x)‖ₑ
                ∂sampleMeasure n (localMean n mu t) Sigma) < ⊤ := hInt.2
          simpa [Real.enorm_eq_ofReal (hnonneg _)] using hlt
        have hA_nonneg : 0 ≤ A t :=
          integral_nonneg fun x => hnonneg x
        rw [Real.enorm_eq_ofReal hA_nonneg, hint_eq]
        exact (ENNReal.ofReal_toReal hI_lt.ne).symm
      calc
        (∫⁻ t : Vec d,
          ∫⁻ x : Fin n → Vec d,
            ENNReal.ofReal (H (Y x))
              ∂sampleMeasure n (localMean n mu t) Sigma ∂tau)
            = ∫⁻ t : Vec d, ‖A t‖ₑ ∂tau :=
              lintegral_congr_ae hinner_eq
        _ < ⊤ := hA_int.2
    have htransfer_all :=
      unbounded_test_transfer_for_y_law_67696b36 d n hn mu Sigma hSigma_symm
        M hM tau htau hYlaw H hH_meas hH_nonneg hH_fin
    have htransfer :
        (∫ t : Vec d,
          ∫ x : Fin n → Vec d,
            H (Y x) ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) =
        ∫ p : Vec d × Vec d, H (p.1 + p.2) ∂jointMeasure Sigma tau :=
      htransfer_all.2.2.2.2.2
    have hH_joint_int : Integrable
        (fun p : Vec d × Vec d => H (p.1 + p.2))
        (jointMeasure Sigma tau) :=
      htransfer_all.2.2.1
    have hgauss_prob : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hG]
      haveI : IsProbabilityMeasure
          (Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) 1) := inferInstance
      exact Measure.isProbabilityMeasure_map (by fun_prop)
    haveI : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) := hgauss_prob
    haveI : IsProbabilityMeasure (jointMeasure Sigma tau) := by
      unfold jointMeasure
      infer_instance
    have htcoord_int : ∀ j : Fin d, Integrable (fun t : Vec d => t j) tau := by
      intro j
      refine Integrable.of_bound (measurable_pi_apply j).aestronglyMeasurable M ?_
      filter_upwards [htau_ae_ball] with t ht
      simpa [Real.norm_eq_abs] using hlocalBall_coord t ht j
    have hp1_coord_int : ∀ j : Fin d,
        Integrable (fun p : Vec d × Vec d => p.1 j) (jointMeasure Sigma tau) := by
      intro j
      have h := (htcoord_int j).comp_fst
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma)
      simpa [jointMeasure] using h
    have hp1_int : Integrable (fun p : Vec d × Vec d => p.1)
        (jointMeasure Sigma tau) :=
      MeasureTheory.integrable_pi_iff.mpr hp1_coord_int
    have hhat_int : Integrable hatT (jointMeasure Sigma tau) := by
      simpa [hatT] using (MeasureTheory.integrable_condExp
        (m := posteriorSigma d) (m₀ := (inferInstance : MeasurableSpace (Vec d × Vec d)))
        (μ := jointMeasure Sigma tau) (f := fun p : Vec d × Vec d => p.1))
    constructor
    · let Fz : Vec d → ℝ := fun v => supportFunction Omega (localMean n mu v)
      have hFz_fst_int : Integrable
          (fun p : Vec d × Vec d => Fz p.1) (jointMeasure Sigma tau) := by
        unfold jointMeasure
        exact hFouter_base_int.comp_fst
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma)
      have hFz_fst_integral :
          (∫ p : Vec d × Vec d, Fz p.1 ∂jointMeasure Sigma tau) =
            ∫ t : Vec d, Fz t ∂tau := by
        unfold jointMeasure
        rw [MeasureTheory.integral_prod
          (fun p : Vec d × Vec d => Fz p.1)
          (by
            simpa [jointMeasure] using hFz_fst_int)]
        simp
      have hFz_hat_ae :
          (fun p : Vec d × Vec d => Fz (hatT p))
            =ᵐ[jointMeasure Sigma tau]
          (fun p : Vec d × Vec d => H (p.1 + p.2)) := by
        filter_upwards [show hatT =ᵐ[jointMeasure Sigma tau]
            (fun p : Vec d × Vec d => g (p.1 + p.2)) from by
              simpa [hatT] using hg_ae] with p hp
        simp [Fz, H, hp]
      have hFz_hat_int : Integrable
          (fun p : Vec d × Vec d => Fz (hatT p)) (jointMeasure Sigma tau) :=
        hH_joint_int.congr hFz_hat_ae.symm
      have hFz_hat_integral :
          (∫ p : Vec d × Vec d, Fz (hatT p) ∂jointMeasure Sigma tau) =
            ∫ p : Vec d × Vec d, H (p.1 + p.2) ∂jointMeasure Sigma tau :=
        integral_congr_ae hFz_hat_ae
      have hm_post :
          posteriorSigma d ≤ (inferInstance : MeasurableSpace (Vec d × Vec d)) := by
        dsimp [posteriorSigma]
        exact (measurable_fst.add measurable_snd).comap_le
      have hvec_cond :
          (∫ p : Vec d × Vec d, hatT p ∂jointMeasure Sigma tau) =
            (∫ p : Vec d × Vec d, p.1 ∂jointMeasure Sigma tau) := by
        simpa [hatT] using (MeasureTheory.integral_condExp
          (m := posteriorSigma d)
          (m₀ := (inferInstance : MeasurableSpace (Vec d × Vec d)))
          (μ := jointMeasure Sigma tau)
          (f := fun p : Vec d × Vec d => p.1) hm_post)
      let L : Vec d →L[ℝ] ℝ :=
        ∑ j : Fin d, (wstar mu j) •
          (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ)
      have hL_eq : ∀ v : Vec d, L v = eucDot (wstar mu) v := by
        intro v
        simp [L, eucDot]
      have hdot_int_eq :
          (∫ p : Vec d × Vec d, eucDot (wstar mu) (hatT p)
              ∂jointMeasure Sigma tau) =
            ∫ p : Vec d × Vec d, eucDot (wstar mu) p.1
              ∂jointMeasure Sigma tau := by
        calc
          (∫ p : Vec d × Vec d, eucDot (wstar mu) (hatT p)
              ∂jointMeasure Sigma tau)
              = ∫ p : Vec d × Vec d, L (hatT p)
                  ∂jointMeasure Sigma tau := by
                apply integral_congr_ae
                filter_upwards with p
                exact (hL_eq (hatT p)).symm
          _ = L (∫ p : Vec d × Vec d, hatT p
                  ∂jointMeasure Sigma tau) :=
                ContinuousLinearMap.integral_comp_comm L hhat_int
          _ = L (∫ p : Vec d × Vec d, p.1
                  ∂jointMeasure Sigma tau) := by rw [hvec_cond]
          _ = ∫ p : Vec d × Vec d, L p.1
                  ∂jointMeasure Sigma tau :=
                (ContinuousLinearMap.integral_comp_comm L hp1_int).symm
          _ = ∫ p : Vec d × Vec d, eucDot (wstar mu) p.1
                  ∂jointMeasure Sigma tau := by
                apply integral_congr_ae
                filter_upwards with p
                exact hL_eq p.1
      have hlin_eq : ∀ v : Vec d,
          eucDot (wstar mu) (localMean n mu v - mu) =
            c * eucDot (wstar mu) v := by
        intro v
        have hsub : localMean n mu v - mu = c • v := by
          ext j
          simp [localMean, c]
        rw [hsub]
        simp [eucDot, Finset.mul_sum, mul_assoc, mul_left_comm]
      have hdot_p1_int : Integrable
          (fun p : Vec d × Vec d => eucDot (wstar mu) p.1)
          (jointMeasure Sigma tau) := by
        have hsum : (fun p : Vec d × Vec d => eucDot (wstar mu) p.1) =
            fun p : Vec d × Vec d =>
              ∑ j : Fin d, wstar mu j * p.1 j := by
          funext p
          rfl
        rw [hsum]
        exact MeasureTheory.integrable_finset_sum Finset.univ fun j _ =>
          (hp1_coord_int j).const_mul (wstar mu j)
      have hdot_hat_int : Integrable
          (fun p : Vec d × Vec d => eucDot (wstar mu) (hatT p))
          (jointMeasure Sigma tau) := by
        have hcoord : ∀ j : Fin d,
            Integrable (fun p : Vec d × Vec d => (hatT p) j)
              (jointMeasure Sigma tau) :=
          MeasureTheory.integrable_pi_iff.mp hhat_int
        have hsum : (fun p : Vec d × Vec d => eucDot (wstar mu) (hatT p)) =
            fun p : Vec d × Vec d =>
              ∑ j : Fin d, wstar mu j * (hatT p) j := by
          funext p
          rfl
        rw [hsum]
        exact MeasureTheory.integrable_finset_sum Finset.univ fun j _ =>
          (hcoord j).const_mul (wstar mu j)
      have hlin_p1_int : Integrable
          (fun p : Vec d × Vec d =>
            eucDot (wstar mu) (localMean n mu p.1 - mu))
          (jointMeasure Sigma tau) := by
        have hEq : (fun p : Vec d × Vec d =>
              eucDot (wstar mu) (localMean n mu p.1 - mu)) =
            fun p : Vec d × Vec d => c * eucDot (wstar mu) p.1 := by
          funext p
          exact hlin_eq p.1
        rw [hEq]
        exact hdot_p1_int.const_mul c
      have hlin_hat_int : Integrable
          (fun p : Vec d × Vec d =>
            eucDot (wstar mu) (localMean n mu (hatT p) - mu))
          (jointMeasure Sigma tau) := by
        have hEq : (fun p : Vec d × Vec d =>
              eucDot (wstar mu) (localMean n mu (hatT p) - mu)) =
            fun p : Vec d × Vec d => c * eucDot (wstar mu) (hatT p) := by
          funext p
          exact hlin_eq (hatT p)
        rw [hEq]
        exact hdot_hat_int.const_mul c
      have hlin_int_eq :
          (∫ p : Vec d × Vec d,
              eucDot (wstar mu) (localMean n mu (hatT p) - mu)
              ∂jointMeasure Sigma tau) =
            ∫ p : Vec d × Vec d,
              eucDot (wstar mu) (localMean n mu p.1 - mu)
              ∂jointMeasure Sigma tau := by
        calc
          (∫ p : Vec d × Vec d,
              eucDot (wstar mu) (localMean n mu (hatT p) - mu)
              ∂jointMeasure Sigma tau)
              = ∫ p : Vec d × Vec d, c * eucDot (wstar mu) (hatT p)
                  ∂jointMeasure Sigma tau := by
                apply integral_congr_ae
                filter_upwards with p
                exact hlin_eq (hatT p)
          _ = c * ∫ p : Vec d × Vec d, eucDot (wstar mu) (hatT p)
                  ∂jointMeasure Sigma tau :=
                integral_const_mul c _
          _ = c * ∫ p : Vec d × Vec d, eucDot (wstar mu) p.1
                  ∂jointMeasure Sigma tau := by rw [hdot_int_eq]
          _ = ∫ p : Vec d × Vec d, c * eucDot (wstar mu) p.1
                  ∂jointMeasure Sigma tau :=
                (integral_const_mul c _).symm
          _ = ∫ p : Vec d × Vec d,
                eucDot (wstar mu) (localMean n mu p.1 - mu)
                ∂jointMeasure Sigma tau := by
                apply integral_congr_ae
                filter_upwards with p
                exact (hlin_eq p.1).symm
      let Ibase : ℝ :=
        ∫ p : Vec d × Vec d, Fz p.1 ∂jointMeasure Sigma tau
      let Ihat : ℝ :=
        ∫ p : Vec d × Vec d, Fz (hatT p) ∂jointMeasure Sigma tau
      let Lbase : ℝ :=
        ∫ p : Vec d × Vec d,
          eucDot (wstar mu) (localMean n mu p.1 - mu)
          ∂jointMeasure Sigma tau
      let Lhat : ℝ :=
        ∫ p : Vec d × Vec d,
          eucDot (wstar mu) (localMean n mu (hatT p) - mu)
          ∂jointMeasure Sigma tau
      have hB_expr : B = Ibase - Ihat := by
        rw [hB_eq_J, hJ_formula π0]
        have hfirst :
            (∫ t : Vec d, Fouter t ∂tau) = Ibase := by
          rw [hFouter_eq]
          exact hFz_fst_integral.symm
        have hsecond :
            (∫ t : Vec d,
              ∫ x : Fin n → Vec d,
                eucDot (π0.1 x).1 (localMean n mu (g (Y x)))
                ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) = Ihat := by
          rw [← hA_eq]
          change (∫ t : Vec d, A t ∂tau) = Ihat
          rw [htransfer]
          exact hFz_hat_integral.symm
        rw [hfirst, hsecond]
      let R : Vec d → ℝ := fun v =>
        supportFunction Omega (localMean n mu v) - supportFunction Omega mu -
          eucDot (wstar mu) (localMean n mu v - mu)
      have hR_p1_int : Integrable
          (fun p : Vec d × Vec d => R p.1) (jointMeasure Sigma tau) := by
        have h1 := hFz_fst_int.sub
          (integrable_const (supportFunction Omega mu))
        have h2 := h1.sub hlin_p1_int
        simpa [R, Fz] using h2
      have hR_hat_int : Integrable
          (fun p : Vec d × Vec d => R (hatT p)) (jointMeasure Sigma tau) := by
        have h1 := hFz_hat_int.sub
          (integrable_const (supportFunction Omega mu))
        have h2 := h1.sub hlin_hat_int
        simpa [R, Fz] using h2
      have hR_p1_integral :
          (∫ p : Vec d × Vec d, R p.1 ∂jointMeasure Sigma tau) =
            Ibase - supportFunction Omega mu - Lbase := by
        have h1 := hFz_fst_int.sub
          (integrable_const (supportFunction Omega mu))
        have hbase :
            (∫ p : Vec d × Vec d,
                Fz p.1 - supportFunction Omega mu
                ∂jointMeasure Sigma tau) =
              Ibase - supportFunction Omega mu := by
          rw [integral_sub hFz_fst_int (integrable_const _)]
          simp [Ibase]
        calc
          (∫ p : Vec d × Vec d, R p.1 ∂jointMeasure Sigma tau)
              = (∫ p : Vec d × Vec d,
                    Fz p.1 - supportFunction Omega mu
                    ∂jointMeasure Sigma tau) -
                ∫ p : Vec d × Vec d,
                  eucDot (wstar mu) (localMean n mu p.1 - mu)
                  ∂jointMeasure Sigma tau := by
                simpa [R, Fz] using integral_sub h1 hlin_p1_int
          _ = Ibase - supportFunction Omega mu - Lbase := by
                rw [hbase]
      have hR_hat_integral :
          (∫ p : Vec d × Vec d, R (hatT p) ∂jointMeasure Sigma tau) =
            Ihat - supportFunction Omega mu - Lhat := by
        have h1 := hFz_hat_int.sub
          (integrable_const (supportFunction Omega mu))
        have hbase :
            (∫ p : Vec d × Vec d,
                Fz (hatT p) - supportFunction Omega mu
                ∂jointMeasure Sigma tau) =
              Ihat - supportFunction Omega mu := by
          rw [integral_sub hFz_hat_int (integrable_const _)]
          simp [Ihat]
        calc
          (∫ p : Vec d × Vec d, R (hatT p) ∂jointMeasure Sigma tau)
              = (∫ p : Vec d × Vec d,
                    Fz (hatT p) - supportFunction Omega mu
                    ∂jointMeasure Sigma tau) -
                ∫ p : Vec d × Vec d,
                  eucDot (wstar mu) (localMean n mu (hatT p) - mu)
                  ∂jointMeasure Sigma tau := by
                simpa [R, Fz] using integral_sub h1 hlin_hat_int
          _ = Ihat - supportFunction Omega mu - Lhat := by
                rw [hbase]
      have hTarget_integral :
          (∫ p : Vec d × Vec d, (R p.1 - R (hatT p))
              ∂jointMeasure Sigma tau) = Ibase - Ihat := by
        rw [integral_sub hR_p1_int hR_hat_int,
          hR_p1_integral, hR_hat_integral]
        change (Ibase - supportFunction Omega mu - Lbase) -
            (Ihat - supportFunction Omega mu - Lhat) = Ibase - Ihat
        have hLH : Lhat = Lbase := hlin_int_eq
        rw [hLH]
        ring
      rw [hB_expr]
      simpa [R, Fz] using hTarget_integral.symm
    · refine ⟨g, hg_meas, ?_, ?_⟩
      · simpa [hatT] using hg_ae
      · refine ⟨π0, ?_, ?_⟩
        · intro x
          rfl
        · exact hB_eq_J.symm
  · have hzero_s : ∀ m : Vec d, sampleMeasure n m Sigma = 0 := by
      intro m
      unfold sampleMeasure
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_neg hG]
      apply Measure.ext
      intro s hs
      rw [Measure.coe_zero, Pi.zero_apply]
      have hsub :
          Measure.pi (fun _ : Fin n => (0 : Measure (Vec d))) s ≤
            Measure.pi (fun _ : Fin n => (0 : Measure (Vec d))) Set.univ :=
        MeasureTheory.measure_mono (Set.subset_univ s)
      have huniv :
          Measure.pi (fun _ : Fin n => (0 : Measure (Vec d))) Set.univ = 0 := by
        rw [Measure.pi_univ]
        simp [hn.ne']
      simpa [huniv] using hsub
    have hzero_j : jointMeasure Sigma tau = 0 := by
      unfold jointMeasure
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_neg hG]
      simp [Measure.prod_zero]
    have hB0 : B = 0 := by
      rw [show (0 : ℝ) = sInf ({0} : Set ℝ) by simp]
      apply congrArg sInf
      ext r
      constructor
      · rintro ⟨π, rfl⟩
        simp [hzero_s]
      · intro hr
        simp only [Set.mem_singleton_iff] at hr
        subst r
        refine ⟨π0, ?_⟩
        simp [hzero_s]
    constructor
    · simp [hB0, hzero_j]
    · refine ⟨g, hg_meas, ?_, ?_⟩
      · simpa [hatT] using hg_ae
      · refine ⟨π0, ?_, ?_⟩
        · intro x
          rfl
        · simp [hB0, hzero_s]
  /- @proof-region region.target-node.session.f04baabf2f3d1370 end -/

end Statlib.Imported

