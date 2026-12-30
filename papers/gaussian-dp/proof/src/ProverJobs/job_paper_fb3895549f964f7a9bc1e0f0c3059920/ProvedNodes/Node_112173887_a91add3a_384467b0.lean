import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_101332005_5be5c048_f72c9d7c
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_1312646505_28a6ce8e_7fafce9c
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_2412950199_ca2331a3_200aa2e6

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem neyman_pearson_cdf_brackets_a91add3a : ∀ {n : ℕ} (hn : 0 < n)
    (f : Fin n → ℝ → ℝ)
    (hsym : ∀ i : Fin n, IsSymmetricTradeOff (f i))
    (hk3 : ∀ i : Fin n, kappa3 (f i) < (⊤ : ℝ≥0∞))
    (hvar : 0 < varianceTerm f)
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1),
    let U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let Q : Fin n → Measure ℝ := fun i =>
      U.withDensity (fun x : ℝ => ENNReal.ofReal (-deriv (f i) (1 - x)))
    let P0 : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => U)
    let P1 : Measure (Fin n → ℝ) := Measure.pi Q
    let T : (Fin n → ℝ) → ℝ := fun x =>
      ∑ i : Fin n, Real.log (-deriv (f i) (1 - x i))
    let K : ℝ := ∑ i : Fin n, (kl (f i)).toReal
    let s : ℝ := Real.sqrt (varianceTerm f)
    let mu : ℝ := 2 * K / s
    let F : ℝ → ℝ := fun t =>
      P0.real {x : Fin n → ℝ | (T x + K) / s ≤ t}
    let Ft : ℝ → ℝ := fun t =>
      P1.real {x : Fin n → ℝ | (T x - K) / s ≤ t}
    ∃ (t p : ℝ), p ∈ Set.Icc (0 : ℝ) 1 ∧
      Function.leftLim F t ≤ 1 - α ∧
      1 - α ≤ F t ∧
      Function.leftLim Ft (t - mu) ≤ tradeOff P0 P1 α ∧
      tradeOff P0 P1 α ≤ Ft (t - mu) := by
  /- @proof-region region.target-node.session.6fdceeb892f9ddfc begin -/
  intro n hn f hsym hk3 hvar α hα
  intro U Q P0 P1 T K s mu F Ft
  have hαpos : 0 < α := hα.1
  have hαlt : α < 1 := hα.2
  have hαmem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hαpos, le_of_lt hαlt⟩
  let g : Fin n → ℝ → ℝ := fun i x => max (-deriv (f i) (1 - x)) 0
  have hcan : ∀ i : Fin n,
      f i 0 = 1 ∧ f i 1 = 0 ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
          deriv (f i) x ≤ 0 ∧ deriv (f i) x ≠ 0) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
          0 ≤ -deriv (f i) (1 - x) ∧ 0 < -deriv (f i) (1 - x)) ∧
      IntegrableOn (fun x : ℝ => -deriv (f i) (1 - x))
        (Set.Ioo (0 : ℝ) 1) volume ∧
      (∫ x in Set.Ioo (0 : ℝ) 1, -deriv (f i) (1 - x)) = 1 ∧
      (∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (-deriv (f i) (1 - x))) = 1 ∧
      IsProbabilityMeasure
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
          (fun x : ℝ => ENNReal.ofReal (-deriv (f i) (1 - x)))) ∧
      (∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
        tradeOff (volume.restrict (Set.Icc (0 : ℝ) 1))
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
            (fun x : ℝ => ENNReal.ofReal (-deriv (f i) (1 - x)))) α = f i α) ∧
      IntegrableOn (fun x : ℝ => abs (Real.log (abs (deriv (f i) x))))
        (Set.Ioo (0 : ℝ) 1) volume ∧
      kl (f i) < (⊤ : ℝ≥0∞) ∧
      kappa2 (f i) < (⊤ : ℝ≥0∞) ∧
      barKappa3 (f i) < (⊤ : ℝ≥0∞) ∧
      kl (f i) = ENNReal.ofReal
        (-∫ x in Set.Ioo (0 : ℝ) 1,
            Real.log (-deriv (f i) (1 - x))) ∧
      (0 ≤ -∫ x in Set.Ioo (0 : ℝ) 1,
            Real.log (-deriv (f i) (1 - x))) ∧
      kappa2 (f i) = ENNReal.ofReal
        (∫ x in Set.Ioo (0 : ℝ) 1,
            (Real.log (-deriv (f i) (1 - x))) ^ 2) ∧
      barKappa3 (f i) = ENNReal.ofReal
        (∫ x in Set.Ioo (0 : ℝ) 1,
            (abs (Real.log (-deriv (f i) (1 - x)) + (kl (f i)).toReal)) ^ 3) ∧
      (0 ≤ (kl (f i)).toReal ∧ 0 ≤ (kappa2 (f i)).toReal ∧ 0 ≤ (barKappa3 (f i)).toReal) := by
    intro i
    exact finite_tradeoff_canonical_density_ca2331a3 (f i) (hsym i) (hk3 i)
  have hg_meas : ∀ i : Fin n, Measurable (g i) := by
    intro i
    dsimp [g]
    have hd : Measurable (fun x : ℝ => deriv (f i) (1 - x)) :=
      (measurable_deriv (f i)).comp (by fun_prop : Measurable fun x : ℝ => 1 - x)
    exact (Measurable.neg hd).max measurable_const
  have hg_nonneg : ∀ i : Fin n, ∀ x : ℝ, 0 ≤ g i x := by
    intro i x
    dsimp [g]
    exact le_max_right _ _
  have hUprob : IsProbabilityMeasure U := by
    refine ⟨?_⟩
    change (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1
    simp
  have hQ_eq : Q = fun i : Fin n => U.withDensity (fun x : ℝ => ENNReal.ofReal (g i x)) := by
    funext i
    dsimp [Q, g]
    congr 1
    funext x
    rw [ENNReal.ofReal_max]
    simp
  have hP1_density : P1 = P0.withDensity
      (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, g i (x i))) := by
    dsimp only [P1, P0]
    rw [hQ_eq]
    exact measure_pi_with_density_fintype_product_28a6ce8e
      n (fun _ : Fin n => U) (fun _ => hUprob) g hg_meas hg_nonneg

  have hQprob : ∀ i : Fin n, IsProbabilityMeasure (Q i) := by
    intro i
    exact (hcan i).2.2.2.2.2.2.2.1
  haveI : IsProbabilityMeasure U := hUprob
  haveI : ∀ i : Fin n, IsProbabilityMeasure (Q i) := hQprob
  have hP0prob : IsProbabilityMeasure P0 := by
    dsimp only [P0]
    infer_instance
  have hP1prob : IsProbabilityMeasure P1 := by
    dsimp only [P1]
    infer_instance

  have hDposU : ∀ i : Fin n, ∀ᵐ x ∂U, 0 < -deriv (f i) (1 - x) := by
    intro i
    have h' : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        0 < -deriv (f i) (1 - x) := by
      filter_upwards [(hcan i).2.2.2.1] with x hx
      exact hx.2
    simpa [U, MeasureTheory.restrict_Ioo_eq_restrict_Icc] using h'
  have hP0_goodD : ∀ᵐ x ∂P0,
      ∀ i : Fin n, 0 < -deriv (f i) (1 - x i) := by
    rw [Filter.eventually_all]
    intro i
    have hzU : U {y : ℝ | ¬ 0 < -deriv (f i) (1 - y)} = 0 :=
      MeasureTheory.ae_iff.mp (hDposU i)
    have hzP : (Measure.pi (fun _ : Fin n => U))
        (Function.eval i ⁻¹' {y : ℝ | ¬ 0 < -deriv (f i) (1 - y)}) = 0 :=
      MeasureTheory.Measure.pi_eval_preimage_null (fun _ : Fin n => U) hzU
    rw [MeasureTheory.ae_iff]
    simpa [P0, Function.eval] using hzP

  let f1 : (Fin n → ℝ) → ℝ := fun x => ∏ i : Fin n, g i (x i)
  have hf1_meas : Measurable f1 := by
    dsimp [f1]
    fun_prop
  have hf1_nonneg : ∀ x : Fin n → ℝ, 0 ≤ f1 x := by
    intro x
    dsimp [f1]
    exact Finset.prod_nonneg (fun i _ => hg_nonneg i (x i))
  have hP0_goodg : ∀ᵐ x ∂P0, ∀ i : Fin n, 0 < g i (x i) := by
    filter_upwards [hP0_goodD] with x hx i
    dsimp [g]
    exact lt_of_lt_of_le (hx i) (le_max_left _ _)
  have hP0_f1pos : ∀ᵐ x ∂P0, 0 < f1 x := by
    filter_upwards [hP0_goodg] with x hx
    dsimp [f1]
    exact Finset.prod_pos (fun i _ => hx i)
  have hP0_f1_exp : ∀ᵐ x ∂P0, f1 x = Real.exp (T x) := by
    filter_upwards [hP0_goodD] with x hx
    have hg_eq : ∀ i : Fin n, g i (x i) = -deriv (f i) (1 - x i) := by
      intro i
      dsimp [g]
      exact max_eq_left (le_of_lt (hx i))
    dsimp [f1, T]
    calc
      (∏ i : Fin n, g i (x i))
          = ∏ i : Fin n, -deriv (f i) (1 - x i) := by
              exact Finset.prod_congr rfl (fun i _ => hg_eq i)
      _ = ∏ i : Fin n, Real.exp (Real.log (-deriv (f i) (1 - x i))) := by
              exact Finset.prod_congr rfl (fun i _ => (Real.exp_log (hx i)).symm)
      _ = Real.exp (∑ i : Fin n, Real.log (-deriv (f i) (1 - x i))) := by
              rw [Real.exp_sum]

  have hP1_ac : P1 ≪ P0 := by
    rw [hP1_density]
    exact MeasureTheory.withDensity_absolutelyContinuous P0 _
  have hlin : (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (f1 x) ∂P0) = 1 := by
    calc
      (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (f1 x) ∂P0)
          = (P0.withDensity (fun x : Fin n → ℝ => ENNReal.ofReal (f1 x))) Set.univ := by
              rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ]
              simp
      _ = P1 Set.univ := by rw [hP1_density]
      _ = 1 := hP1prob.measure_univ
  have hf1_finite : MeasureTheory.HasFiniteIntegral f1 P0 := by
    have hnorm : ∀ x : Fin n → ℝ, ‖f1 x‖ₑ = ENNReal.ofReal (f1 x) := fun x =>
      Real.enorm_eq_ofReal (hf1_nonneg x)
    have hlin' : (∫⁻ x : Fin n → ℝ, ‖f1 x‖ₑ ∂P0) = 1 := by
      simpa only [hnorm] using hlin
    rw [MeasureTheory.HasFiniteIntegral, hlin']
    simp
  have hf1_int : Integrable f1 P0 :=
    ⟨hf1_meas.aestronglyMeasurable, hf1_finite⟩
  have hf1_intval : (∫ x : Fin n → ℝ, f1 x ∂P0) = 1 := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hf1_nonneg) hf1_meas.aestronglyMeasurable, hlin]
    simp
  have hf0_int : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) P0 := by
    simpa using (integrable_const (μ := P0) (c := (1 : ℝ)))
  have hf0_intval : (∫ _ : Fin n → ℝ, (1 : ℝ) ∂P0) = 1 := by
    simp
  let f0 : (Fin n → ℝ) → ℝ := fun _ => 1
  have hP0_density_one : P0 = P0.withDensity (fun x : Fin n → ℝ => ENNReal.ofReal (f0 x)) := by
    change P0 = P0.withDensity (fun _ : Fin n → ℝ => ENNReal.ofReal (1 : ℝ))
    have hd : (fun _ : Fin n → ℝ => ENNReal.ofReal (1 : ℝ)) = 1 := by
      funext x
      simp
    rw [hd, MeasureTheory.withDensity_one]
  let P : Statlib.StatFoundation.Vocabulary.ParametricFamily Bool (Fin n → ℝ) :=
    ⟨fun b : Bool => if b then P1 else P0, fun b => by
      cases b
      · simpa using hP0prob
      · simpa using hP1prob⟩
  have hNP := Statlib.HypothesisTesting.neyman_pearson_complete
    P0 f0 f1 measurable_const hf1_meas
    (fun _ => zero_le_one) hf1_nonneg
    hf0_int hf1_int hf0_intval hf1_intval α hα
    Bool P false true
    (by
      dsimp [P]
      simpa using hP0_density_one)
    (by
      dsimp [P]
      simpa using hP1_density)
  rcases hNP with ⟨φ, c, hc0, γ, hγ0, hγ1, hφform, hsize, hopt⟩
  have hsize_power : Statlib.HypothesisTesting.Vocabulary.power P φ false = α := by
    rw [← Statlib.HypothesisTesting.size_singleton_eq_power]
    exact hsize
  have hsize_int : (∫ x : Fin n → ℝ, φ.φ x ∂P0) = α := by
    simpa [Statlib.HypothesisTesting.Vocabulary.power, P] using hsize_power
  have mkTest : ∀ (ψ : (Fin n → ℝ) → ℝ), Measurable ψ →
      (∀ x : Fin n → ℝ, 0 ≤ ψ x) → (∀ x : Fin n → ℝ, ψ x ≤ 1) →
      Statlib.HypothesisTesting.Vocabulary.TestFunction (Fin n → ℝ) := by
    intro ψ hm h0 h1
    exact { φ := ψ, measurable := hm, nonneg := h0, le_one := h1 }
  have hcpos : 0 < c := by
    rcases eq_or_lt_of_le hc0 with hc | hc
    · exfalso
      have hc_eq : c = 0 := hc.symm
      subst c
      have hφ_one : ∀ᵐ x ∂P0, φ.φ x = 1 := by
        filter_upwards [hP0_f1pos] with x hx
        rw [hφform x]
        simp [Statlib.HypothesisTesting.NP_test, f0, hx]
      have hint1 : (∫ x : Fin n → ℝ, φ.φ x ∂P0) = 1 := by
        calc
          (∫ x : Fin n → ℝ, φ.φ x ∂P0)
              = (∫ _ : Fin n → ℝ, (1 : ℝ) ∂P0) :=
                  MeasureTheory.integral_congr_ae hφ_one
          _ = 1 := by simp
      have hαeq : α = 1 := by rw [← hsize_int, hint1]
      linarith
    · exact hc
  have hs_pos : 0 < s := by
    change 0 < Real.sqrt (varianceTerm f)
    exact Real.sqrt_pos.2 hvar
  have hD_meas : ∀ i : Fin n, Measurable (fun y : ℝ => -deriv (f i) (1 - y)) := by
    intro i
    have hd : Measurable (fun y : ℝ => deriv (f i) (1 - y)) :=
      (measurable_deriv (f i)).comp (by fun_prop : Measurable fun y : ℝ => 1 - y)
    exact Measurable.neg hd
  have hT_meas : Measurable T := by
    dsimp [T]
    fun_prop
  have hU_meas : Measurable (fun x : Fin n → ℝ => (T x + K) / s) := by
    fun_prop
  have hV_meas : Measurable (fun x : Fin n → ℝ => (T x - K) / s) := by
    fun_prop
  let t : ℝ := (Real.log c + K) / s
  let tau : ℝ := t - mu
  have htau_eq : tau = (Real.log c - K) / s := by
    dsimp [tau, t, mu]
    field_simp [hs_pos.ne']
    ring
  have integral_piecewise : ∀ {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
      (A B : Set (Fin n → ℝ)), MeasurableSet A → MeasurableSet B →
      ∀ (γ : ℝ) (f : (Fin n → ℝ) → ℝ),
      f =ᵐ[μ] (A.indicator (1 : (Fin n → ℝ) → ℝ) +
        B.indicator (fun _ : Fin n → ℝ => γ)) →
      (∫ x : Fin n → ℝ, f x ∂μ) = μ.real A + γ * μ.real B := by
    intro μ _ A B hA hB γ f hf
    have hiA : Integrable (A.indicator (1 : (Fin n → ℝ) → ℝ)) μ :=
      (integrable_const (μ := μ) (c := (1 : ℝ))).indicator hA
    have hiB : Integrable (B.indicator (fun _ : Fin n → ℝ => γ)) μ :=
      (integrable_const (μ := μ) (c := γ)).indicator hB
    calc
      (∫ x : Fin n → ℝ, f x ∂μ)
          = ∫ x : Fin n → ℝ, A.indicator (1 : (Fin n → ℝ) → ℝ) x
              + B.indicator (fun _ : Fin n → ℝ => γ) x ∂μ :=
          MeasureTheory.integral_congr_ae hf
      _ = (∫ x : Fin n → ℝ, A.indicator (1 : (Fin n → ℝ) → ℝ) x ∂μ)
            + ∫ x : Fin n → ℝ, B.indicator (fun _ : Fin n → ℝ => γ) x ∂μ := by
          exact MeasureTheory.integral_add hiA hiB
      _ = μ.real A + ∫ x : Fin n → ℝ, B.indicator (fun _ : Fin n → ℝ => γ) x ∂μ := by
          rw [MeasureTheory.integral_indicator_one hA]
      _ = μ.real A + ∫ x : Fin n → ℝ in B, γ ∂μ := by
          rw [MeasureTheory.integral_indicator hB]
      _ = μ.real A + μ.real B • γ := by
          rw [MeasureTheory.setIntegral_const]
      _ = μ.real A + γ * μ.real B := by
          simp [smul_eq_mul, mul_comm]

  have hP0_piece : φ.φ =ᵐ[P0]
      (fun x : Fin n → ℝ =>
        if (T x + K) / s > t then (1 : ℝ) else
          if (T x + K) / s = t then γ else 0) := by
    filter_upwards [hP0_f1_exp] with x hxexp
    rw [hφform x]
    simp only [Statlib.HypothesisTesting.NP_test, f0, mul_one]
    have hgt : f1 x > c ↔ (T x + K) / s > t := by
      rw [hxexp, ← Real.exp_log hcpos, gt_iff_lt, Real.exp_lt_exp]
      dsimp only [t]
      constructor
      · intro hT
        exact div_lt_div_of_pos_right (by linarith : Real.log c + K < T x + K) hs_pos
      · intro hdiv
        have h' := mul_lt_mul_of_pos_right
          (show (Real.log c + K) / s < (T x + K) / s from hdiv) hs_pos
        rw [div_mul_cancel₀ _ hs_pos.ne', div_mul_cancel₀ _ hs_pos.ne'] at h'
        linarith
    have heq : f1 x = c ↔ (T x + K) / s = t := by
      rw [hxexp, ← Real.exp_log hcpos, Real.exp_eq_exp]
      dsimp only [t]
      constructor
      · intro hT
        rw [hT]
      · intro hdiv
        have h' := congrArg (fun z : ℝ => z * s) hdiv
        dsimp only at h'
        rw [div_mul_cancel₀ _ hs_pos.ne', div_mul_cancel₀ _ hs_pos.ne'] at h'
        linarith
    by_cases h1 : f1 x > c
    · have h1' : (T x + K) / s > t := hgt.mp h1
      simp [h1, h1']
    · have h1' : ¬ (T x + K) / s > t := fun h => h1 (hgt.mpr h)
      by_cases h2 : f1 x = c
      · have h2' : (T x + K) / s = t := heq.mp h2
        simp [h1, h1', h2, h2']
      · have h2' : ¬ (T x + K) / s = t := fun h => h2 (heq.mpr h)
        simp [h1, h1', h2, h2']

  have hP1_f1_exp : ∀ᵐ x ∂P1, f1 x = Real.exp (T x) := by
    rw [MeasureTheory.ae_iff]
    exact hP1_ac (MeasureTheory.ae_iff.mp hP0_f1_exp)
  have hP1_piece : φ.φ =ᵐ[P1]
      (fun x : Fin n → ℝ =>
        if (T x - K) / s > tau then (1 : ℝ) else
          if (T x - K) / s = tau then γ else 0) := by
    filter_upwards [hP1_f1_exp] with x hxexp
    rw [hφform x]
    simp only [Statlib.HypothesisTesting.NP_test, f0, mul_one]
    have hgt : f1 x > c ↔ (T x - K) / s > tau := by
      rw [hxexp, ← Real.exp_log hcpos, gt_iff_lt, Real.exp_lt_exp, htau_eq]
      constructor
      · intro hT
        exact div_lt_div_of_pos_right (by linarith : Real.log c - K < T x - K) hs_pos
      · intro hdiv
        have h' := mul_lt_mul_of_pos_right
          (show (Real.log c - K) / s < (T x - K) / s from hdiv) hs_pos
        rw [div_mul_cancel₀ _ hs_pos.ne', div_mul_cancel₀ _ hs_pos.ne'] at h'
        linarith
    have heq : f1 x = c ↔ (T x - K) / s = tau := by
      rw [hxexp, ← Real.exp_log hcpos, Real.exp_eq_exp, htau_eq]
      constructor
      · intro hT
        rw [hT]
      · intro hdiv
        have h' := congrArg (fun z : ℝ => z * s) hdiv
        dsimp only at h'
        rw [div_mul_cancel₀ _ hs_pos.ne', div_mul_cancel₀ _ hs_pos.ne'] at h'
        linarith
    by_cases h1 : f1 x > c
    · have h1' : (T x - K) / s > tau := hgt.mp h1
      simp [h1, h1']
    · have h1' : ¬ (T x - K) / s > tau := fun h => h1 (hgt.mpr h)
      by_cases h2 : f1 x = c
      · have h2' : (T x - K) / s = tau := heq.mp h2
        simp [h1, h1', h2, h2']
      · have h2' : ¬ (T x - K) / s = tau := fun h => h2 (heq.mpr h)
        simp [h1, h1', h2, h2']

  haveI : IsProbabilityMeasure P0 := hP0prob
  haveI : IsProbabilityMeasure P1 := hP1prob
  let Agt : Set (Fin n → ℝ) := {x | (T x + K) / s > t}
  let Aeq : Set (Fin n → ℝ) := {x | (T x + K) / s = t}
  let Ale : Set (Fin n → ℝ) := {x | (T x + K) / s ≤ t}
  let Alt : Set (Fin n → ℝ) := {x | (T x + K) / s < t}
  let Bgt : Set (Fin n → ℝ) := {x | (T x - K) / s > tau}
  let Beq : Set (Fin n → ℝ) := {x | (T x - K) / s = tau}
  let Ble : Set (Fin n → ℝ) := {x | (T x - K) / s ≤ tau}
  let Blt : Set (Fin n → ℝ) := {x | (T x - K) / s < tau}
  have hAgt_meas : MeasurableSet Agt := hU_meas measurableSet_Ioi
  have hAeq_meas : MeasurableSet Aeq := hU_meas (measurableSet_singleton t)
  have hAle_meas : MeasurableSet Ale := hU_meas measurableSet_Iic
  have hAlt_meas : MeasurableSet Alt := hU_meas measurableSet_Iio
  have hBgt_meas : MeasurableSet Bgt := hV_meas measurableSet_Ioi
  have hBeq_meas : MeasurableSet Beq := hV_meas (measurableSet_singleton tau)
  have hBle_meas : MeasurableSet Ble := hV_meas measurableSet_Iic
  have hBlt_meas : MeasurableSet Blt := hV_meas measurableSet_Iio

  have hP0_indicator : φ.φ =ᵐ[P0]
      (Agt.indicator (1 : (Fin n → ℝ) → ℝ) +
        Aeq.indicator (fun _ : Fin n → ℝ => γ)) := by
    filter_upwards [hP0_piece] with x hx
    rw [hx]
    classical
    dsimp [Agt, Aeq, Set.indicator]
    by_cases hgt : (T x + K) / s > t
    · have hne : ¬ (T x + K) / s = t := by linarith
      simp [hgt, hne]
    · by_cases heq : (T x + K) / s = t
      · simp [hgt, heq]
      · simp [hgt, heq]
  have hP1_indicator : φ.φ =ᵐ[P1]
      (Bgt.indicator (1 : (Fin n → ℝ) → ℝ) +
        Beq.indicator (fun _ : Fin n → ℝ => γ)) := by
    filter_upwards [hP1_piece] with x hx
    rw [hx]
    classical
    dsimp [Bgt, Beq, Set.indicator]
    by_cases hgt : (T x - K) / s > tau
    · have hne : ¬ (T x - K) / s = tau := by linarith
      simp [hgt, hne]
    · by_cases heq : (T x - K) / s = tau
      · simp [hgt, heq]
      · simp [hgt, heq]
  have hintP0 : (∫ x : Fin n → ℝ, φ.φ x ∂P0) = P0.real Agt + γ * P0.real Aeq :=
    integral_piecewise Agt Aeq hAgt_meas hAeq_meas γ φ.φ hP0_indicator
  have hintP1 : (∫ x : Fin n → ℝ, φ.φ x ∂P1) = P1.real Bgt + γ * P1.real Beq :=
    integral_piecewise Bgt Beq hBgt_meas hBeq_meas γ φ.φ hP1_indicator

  have hF_mono : Monotone F := by
    intro a b hab
    dsimp [F]
    exact MeasureTheory.measureReal_mono (fun x hx => le_trans hx hab)
  have hF_left : Function.leftLim F t = P0.real Alt := by
    exact tendsto_nhds_unique (l := nhdsWithin t (Set.Iio t)) (f := F)
      (Monotone.tendsto_leftLim hF_mono t)
      (finite_measure_cdf_left_lim_eq_measure_real_lt_5be5c048
        P0 (fun x : Fin n → ℝ => (T x + K) / s) hU_meas t)
  have hFt_mono : Monotone Ft := by
    intro a b hab
    dsimp [Ft]
    exact MeasureTheory.measureReal_mono (fun x hx => le_trans hx hab)
  have hFt_left : Function.leftLim Ft tau = P1.real Blt := by
    exact tendsto_nhds_unique (l := nhdsWithin tau (Set.Iio tau)) (f := Ft)
      (Monotone.tendsto_leftLim hFt_mono tau)
      (finite_measure_cdf_left_lim_eq_measure_real_lt_5be5c048
        P1 (fun x : Fin n → ℝ => (T x - K) / s) hV_meas tau)

  have hAle_union : Alt ∪ Aeq = Ale := by
    ext x
    dsimp [Alt, Aeq, Ale]
    constructor
    · intro hx
      rcases hx with hx | hx
      · exact le_of_lt hx
      · exact le_of_eq hx
    · intro hx
      rcases lt_or_eq_of_le hx with hxlt | hxeq
      · exact Or.inl hxlt
      · exact Or.inr hxeq
  have hAlt_disj_Aeq : Disjoint Alt Aeq := by
    rw [Set.disjoint_left]
    intro x hxlt hxeq
    dsimp [Alt, Aeq] at hxlt hxeq
    exact (lt_irrefl ((T x + K) / s)) (hxeq ▸ hxlt)
  have hAle_sum : P0.real Ale = P0.real Alt + P0.real Aeq := by
    rw [← hAle_union]
    exact MeasureTheory.measureReal_union hAlt_disj_Aeq hAeq_meas
  have hAgt_compl : Agt = Aleᶜ := by
    ext x
    dsimp [Agt, Ale]
    simp [not_le]
  have hFval : F t = P0.real Ale := rfl
  have hAgt_measure : P0.real Agt = 1 - F t := by
    have hcomp := MeasureTheory.measureReal_add_measureReal_compl (μ := P0) hAle_meas
    have huniv : P0.real Set.univ = 1 := by
      simp [MeasureTheory.measureReal_def, hP0prob.measure_univ]
    have hsum : P0.real Ale + P0.real Agt = 1 := by
      have h' := hcomp
      rw [← hAgt_compl, huniv] at h'
      exact h'
    rw [hFval]
    linarith
  have hAeq_measure : P0.real Aeq = F t - Function.leftLim F t := by
    rw [hF_left, hFval]
    linarith [hAle_sum]

  have hBle_union : Blt ∪ Beq = Ble := by
    ext x
    dsimp [Blt, Beq, Ble]
    constructor
    · intro hx
      rcases hx with hx | hx
      · exact le_of_lt hx
      · exact le_of_eq hx
    · intro hx
      rcases lt_or_eq_of_le hx with hxlt | hxeq
      · exact Or.inl hxlt
      · exact Or.inr hxeq
  have hBlt_disj_Beq : Disjoint Blt Beq := by
    rw [Set.disjoint_left]
    intro x hxlt hxeq
    dsimp [Blt, Beq] at hxlt hxeq
    exact (lt_irrefl ((T x - K) / s)) (hxeq ▸ hxlt)
  have hBle_sum : P1.real Ble = P1.real Blt + P1.real Beq := by
    rw [← hBle_union]
    exact MeasureTheory.measureReal_union hBlt_disj_Beq hBeq_meas
  have hBgt_compl : Bgt = Bleᶜ := by
    ext x
    dsimp [Bgt, Ble]
    simp [not_le]
  have hFtval : Ft tau = P1.real Ble := rfl
  have hBgt_measure : P1.real Bgt = 1 - Ft tau := by
    have hcomp := MeasureTheory.measureReal_add_measureReal_compl (μ := P1) hBle_meas
    have huniv : P1.real Set.univ = 1 := by
      simp [MeasureTheory.measureReal_def, hP1prob.measure_univ]
    have hsum : P1.real Ble + P1.real Bgt = 1 := by
      have h' := hcomp
      rw [← hBgt_compl, huniv] at h'
      exact h'
    rw [hFtval]
    linarith
  have hBeq_measure : P1.real Beq = Ft tau - Function.leftLim Ft tau := by
    rw [hFt_left, hFtval]
    linarith [hBle_sum]

  have hα_eq : α = 1 - F t + γ * (F t - Function.leftLim F t) := by
    calc
      α = (∫ x : Fin n → ℝ, φ.φ x ∂P0) := hsize_int.symm
      _ = P0.real Agt + γ * P0.real Aeq := hintP0
      _ = 1 - F t + γ * (F t - Function.leftLim F t) := by
          rw [hAgt_measure, hAeq_measure]
  have hpow_eq : (∫ x : Fin n → ℝ, φ.φ x ∂P1) =
      1 - Ft tau + γ * (Ft tau - Function.leftLim Ft tau) := by
    rw [hintP1, hBgt_measure, hBeq_measure]

  let S : Set ℝ := {y : ℝ | ∃ ψ : (Fin n → ℝ) → ℝ,
    Measurable ψ ∧ (∀ x : Fin n → ℝ, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
    (∫ x : Fin n → ℝ, ψ x ∂P0) ≤ α ∧ y = 1 - ∫ x : Fin n → ℝ, ψ x ∂P1}
  have hφ_mem : (1 - ∫ x : Fin n → ℝ, φ.φ x ∂P1) ∈ S := by
    refine ⟨φ.φ, φ.measurable, ?_, ?_, rfl⟩
    · intro x
      exact ⟨φ.nonneg x, φ.le_one x⟩
    · exact le_of_eq hsize_int
  have hS_nonempty : S.Nonempty := ⟨_, hφ_mem⟩
  have hlower : ∀ y ∈ S, 1 - (∫ x : Fin n → ℝ, φ.φ x ∂P1) ≤ y := by
    intro y hy
    rcases hy with ⟨ψ, hψ_meas, hψ_bounds, hψ_size, rfl⟩
    let ψtf : Statlib.HypothesisTesting.Vocabulary.TestFunction (Fin n → ℝ) :=
      { φ := ψ
        measurable := hψ_meas
        nonneg := fun x => (hψ_bounds x).1
        le_one := fun x => (hψ_bounds x).2 }
    have hsizeψ : Statlib.HypothesisTesting.Vocabulary.size P ψtf {false} ≤ α := by
      rw [Statlib.HypothesisTesting.size_singleton_eq_power]
      have hpψ : Statlib.HypothesisTesting.Vocabulary.power P ψtf false =
          ∫ x : Fin n → ℝ, ψ x ∂P0 := by
        dsimp [Statlib.HypothesisTesting.Vocabulary.power, P, ψtf]
      rw [hpψ]
      exact hψ_size
    have hoptψ := hopt ψtf hsizeψ
    have hpowle : (∫ x : Fin n → ℝ, ψ x ∂P1) ≤
        ∫ x : Fin n → ℝ, φ.φ x ∂P1 := by
      simpa [Statlib.HypothesisTesting.Vocabulary.power, P, ψtf] using hoptψ
    linarith
  have hS_bdd : BddBelow S := ⟨1 - (∫ x : Fin n → ℝ, φ.φ x ∂P1), hlower⟩
  have htrade_le : tradeOff P0 P1 α ≤ 1 - (∫ x : Fin n → ℝ, φ.φ x ∂P1) := by
    change sInf S ≤ 1 - (∫ x : Fin n → ℝ, φ.φ x ∂P1)
    exact csInf_le hS_bdd hφ_mem
  have htrade_ge : 1 - (∫ x : Fin n → ℝ, φ.φ x ∂P1) ≤ tradeOff P0 P1 α := by
    change 1 - (∫ x : Fin n → ℝ, φ.φ x ∂P1) ≤ sInf S
    exact le_csInf hS_nonempty hlower
  have htrade_eq : tradeOff P0 P1 α = 1 - (∫ x : Fin n → ℝ, φ.φ x ∂P1) :=
    le_antisymm htrade_le htrade_ge

  have hFleft_le : Function.leftLim F t ≤ F t := by
    rw [hF_left, hFval]
    exact MeasureTheory.measureReal_mono (by
      intro x hx
      dsimp [Alt, Ale] at hx ⊢
      exact le_of_lt hx)
  have hFd_nonneg : 0 ≤ F t - Function.leftLim F t := sub_nonneg.mpr hFleft_le
  have hFmul_nonneg : 0 ≤ γ * (F t - Function.leftLim F t) :=
    mul_nonneg hγ0 hFd_nonneg
  have hFmul_le : γ * (F t - Function.leftLim F t) ≤
      F t - Function.leftLim F t := by
    simpa using mul_le_mul_of_nonneg_right hγ1 hFd_nonneg
  have hF_one_minus : 1 - α = F t - γ * (F t - Function.leftLim F t) := by
    linarith
  have hleft_bound : Function.leftLim F t ≤ 1 - α := by
    linarith
  have hright_bound : 1 - α ≤ F t := by
    linarith

  have hFtleft_le : Function.leftLim Ft tau ≤ Ft tau := by
    rw [hFt_left, hFtval]
    exact MeasureTheory.measureReal_mono (by
      intro x hx
      dsimp [Blt, Ble] at hx ⊢
      exact le_of_lt hx)
  have hFtd_nonneg : 0 ≤ Ft tau - Function.leftLim Ft tau :=
    sub_nonneg.mpr hFtleft_le
  have hFtmul_nonneg : 0 ≤ γ * (Ft tau - Function.leftLim Ft tau) :=
    mul_nonneg hγ0 hFtd_nonneg
  have hFtmul_le : γ * (Ft tau - Function.leftLim Ft tau) ≤
      Ft tau - Function.leftLim Ft tau := by
    simpa using mul_le_mul_of_nonneg_right hγ1 hFtd_nonneg
  have htrade_formula : tradeOff P0 P1 α =
      Ft tau - γ * (Ft tau - Function.leftLim Ft tau) := by
    rw [htrade_eq, hpow_eq]
    ring
  have halt_lower : Function.leftLim Ft tau ≤ tradeOff P0 P1 α := by
    linarith
  have halt_upper : tradeOff P0 P1 α ≤ Ft tau := by
    linarith

  refine ⟨t, γ, ⟨hγ0, hγ1⟩, hleft_bound, hright_bound, ?_, ?_⟩
  · simpa [tau] using halt_lower
  · simpa [tau] using halt_upper
  /- @proof-region region.target-node.session.6fdceeb892f9ddfc end -/

end Statlib.Imported

