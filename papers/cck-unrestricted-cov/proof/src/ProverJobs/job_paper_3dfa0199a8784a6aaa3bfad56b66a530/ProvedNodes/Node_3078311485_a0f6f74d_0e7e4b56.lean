import Statlib.StatFoundation.RandomVariable.Gaussian.Standard
import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_2369084736_f53a5744_2af0bf1e

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem gaussian_weighted_projection_envelope_a0f6f74d : ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ), 1 ≤ r →
        ∀ (x ell sigma : ℝ) (u v : EuclideanSpace ℝ (Fin r)),
          0 < ell → 0 < sigma → ‖u‖ = 1 → ‖v‖ = 1 →
          let gamma : Measure (EuclideanSpace ℝ (Fin r)) :=
            Measure.map (MeasurableEquiv.toLp 2 (Fin r → ℝ))
              (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
          let f : EuclideanSpace ℝ (Fin r) → ℝ := fun y =>
            ell⁻¹ * Real.exp (-|x + sigma * inner ℝ u y| / (2 * ell)) *
              Real.exp (|inner ℝ u y| / 2) * (inner ℝ v y) ^ (4 : ℕ)
          Integrable f gamma ∧ (∫ y, f y ∂gamma) ≤ C / sigma := by
  /- @proof-region region.target-node.session.4afe0b6d3369fa13 begin -/
  obtain ⟨M, hM, hbound⟩ : ∃ M : ℝ, 0 < M ∧
      ∀ s : ℝ, Real.exp (|s| / 2) * (s ^ 4 + 1) * gaussianPDFReal 0 1 s ≤ M := by
    let K : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨385 * Real.exp (1 / 4) * K, by positivity, ?_⟩
    intro s
    let t : ℝ := s ^ 2 / 4
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hpoly : s ^ (4 : ℕ) + 1 ≤ 385 * Real.exp t := by
      have h := Real.pow_div_factorial_le_exp t ht 2
      norm_num at h
      have h' : 1 ≤ Real.exp t := by simpa using Real.exp_le_exp.mpr ht
      have hpow : s ^ (4 : ℕ) = 16 * t ^ 2 := by dsimp [t]; ring
      rw [hpow]
      linarith
    have hs : (|s| / 2) + (-(s ^ (2 : ℕ)) / 2) + t ≤ 1 / 4 := by
      have hsq : |s| ^ (2 : ℕ) = s ^ 2 := by
        rcases le_total 0 s with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h]; ring
      have h := sq_nonneg (|s| - 1)
      dsimp [t]
      nlinarith only [h, hsq]
    have heq : gaussianPDFReal 0 1 s = K * Real.exp (-(s ^ (2 : ℕ)) / 2) := by
      rw [gaussianPDFReal_def]
      simp [K]
    rw [heq]
    calc
      _ = (s ^ (4 : ℕ) + 1) * (K * Real.exp (|s| / 2 + -(s ^ (2 : ℕ)) / 2)) := by
        rw [Real.exp_add]
        ring
      _ ≤ (385 * Real.exp t) * (K * Real.exp (|s| / 2 + -(s ^ (2 : ℕ)) / 2)) :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = (385 * K) * Real.exp (|s| / 2 + -(s ^ (2 : ℕ)) / 2 + t) := by
        rw [Real.exp_add (|s| / 2 + -(s ^ (2 : ℕ)) / 2) t]
        ring
      _ ≤ (385 * K) * Real.exp (1 / 4) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity)
      _ = _ := by ring
  have h4i : Integrable (fun z : ℝ => z ^ (4 : ℕ)) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp
      (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal 4 1 (by simp))
  let D : ℝ := 1 + ∫ z : ℝ, z ^ (4 : ℕ) ∂gaussianReal 0 1
  have h4₀ : 0 ≤ ∫ z : ℝ, z ^ (4 : ℕ) ∂gaussianReal 0 1 :=
    integral_nonneg (fun z => by positivity)
  have hD : 1 ≤ D := by dsimp [D]; linarith
  refine ⟨32 * M * D, by positivity, ?_⟩
  intro r hr x ell sigma u v hell hsigma hu hv
  let gamma : Measure (EuclideanSpace ℝ (Fin r)) :=
    Measure.map (MeasurableEquiv.toLp 2 (Fin r → ℝ))
      (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
  let S : EuclideanSpace ℝ (Fin r) → ℝ := fun y => inner ℝ u y
  let T : EuclideanSpace ℝ (Fin r) → ℝ := fun y => inner ℝ v y
  let k : ℝ → ℝ := fun s => ell⁻¹ * Real.exp (-|x + sigma * s| / (2 * ell))
  change Integrable (fun y => k (S y) * Real.exp (|S y| / 2) * T y ^ 4) gamma ∧
    (∫ y, k (S y) * Real.exp (|S y| / 2) * T y ^ 4 ∂gamma) ≤ 32 * M * D / sigma
  have hk_nonneg (s : ℝ) : 0 ≤ k s := by
    dsimp [k]
    positivity
  have hk : Integrable k ∧ (∫ s, k s) = 4 / sigma := by
    let L : ℝ → ℝ := fun z => Real.exp (-|z|)
    have hL_left : (∫ z in Set.Iic (0 : ℝ), L z) = 1 := by
      calc
        _ = ∫ z in Set.Iic (0 : ℝ), Real.exp z := by
          apply setIntegral_congr_fun measurableSet_Iic
          intro z hz
          simp [L, abs_of_nonpos (Set.mem_Iic.mp hz)]
        _ = 1 := by simpa only [Real.exp_zero] using integral_exp_Iic 0
    have hL_right : (∫ z in Set.Ioi (0 : ℝ), L z) = 1 := by
      calc
        _ = ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro z hz
          simp [L, abs_of_pos (Set.mem_Ioi.mp hz)]
        _ = 1 := integral_exp_neg_Ioi_zero
    have hi_left : IntegrableOn L (Set.Iic (0 : ℝ)) := by
      by_contra h
      rw [integral_undef h] at hL_left
      norm_num at hL_left
    have hi_right : IntegrableOn L (Set.Ioi (0 : ℝ)) := by
      by_contra h
      rw [integral_undef h] at hL_right
      norm_num at hL_right
    have hL : (∫ z, L z) = 2 := by
      calc
        _ = ∫ z in Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ), L z := by
          rw [Set.Iic_union_Ioi, setIntegral_univ]
        _ = (∫ z in Set.Iic (0 : ℝ), L z) + (∫ z in Set.Ioi (0 : ℝ), L z) :=
          setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi_left hi_right
        _ = 2 := by rw [hL_left, hL_right]; norm_num
    let a : ℝ := sigma / (2 * ell)
    let b : ℝ := x / (2 * ell)
    have ha : 0 < a := by dsimp [a]; positivity
    have hkeq (s : ℝ) : k s = ell⁻¹ * L (b + a * s) := by
      have harg : b + a * s = (x + sigma * s) / (2 * ell) := by
        dsimp [a, b]
        ring
      dsimp [k, L]
      rw [harg, abs_div, abs_of_pos (show 0 < 2 * ell by positivity), neg_div]
    have hki : (∫ s, k s) = 4 / sigma := by
      calc
        _ = ell⁻¹ * ∫ s, L (b + a * s) := by simp only [hkeq, integral_const_mul]
        _ = ell⁻¹ * (|a⁻¹| • ∫ z, L (b + z)) := by
          rw [Measure.integral_comp_mul_left (fun z => L (b + z)) a]
        _ = ell⁻¹ * (a⁻¹ * 2) := by
          rw [integral_add_left_eq_self L b, hL, abs_of_pos (by positivity : 0 < a⁻¹)]
          rfl
        _ = 4 / sigma := by
          dsimp [a]
          field_simp
          <;> ring
    refine ⟨?_, hki⟩
    by_contra h
    rw [integral_undef h] at hki
    linarith [show 0 < 4 / sigma by positivity]
  let rho : ℝ := inner ℝ u v
  let w : EuclideanSpace ℝ (Fin r) := v - rho • u
  let B : EuclideanSpace ℝ (Fin r) → ℝ := fun y => inner ℝ w y
  let P : EuclideanSpace ℝ (Fin r) → ℝ × ℝ := fun y => (S y, B y)
  obtain ⟨q, hq₀, hq₁, _, hqrho, hlaw⟩ :=
    standard_gaussian_orthogonal_residual_joint_law_f53a5744 r hr u v hu hv
  have hP : Measure.map P gamma = (gaussianReal 0 1).prod (gaussianReal 0 q.toNNReal) := by
    exact hlaw
  have hT (y : EuclideanSpace ℝ (Fin r)) : T y = rho * S y + B y := by
    dsimp [T, S, B, w]
    rw [inner_sub_left, real_inner_smul_left]
    ring
  have hPm : Measurable P := by
    have hS : Continuous S := continuous_const.inner continuous_id
    have hB : Continuous B := continuous_const.inner continuous_id
    exact hS.measurable.prodMk hB.measurable
  let F : ℝ × ℝ → ℝ := fun z => k z.1 * Real.exp (|z.1| / 2) * (rho * z.1 + z.2) ^ 4
  have hFc : Continuous F := by
    dsimp [F, k]
    fun_prop
  suffices hF : Integrable F ((gaussianReal 0 1).prod (gaussianReal 0 q.toNNReal)) ∧
      (∫ z, F z ∂(gaussianReal 0 1).prod (gaussianReal 0 q.toNNReal)) ≤ 32 * M * D / sigma by
    rw [← hP] at hF
    have hFi := (integrable_map_measure hFc.aestronglyMeasurable hPm.aemeasurable).1 hF.1
    have hFeq : F ∘ P = fun y => k (S y) * Real.exp (|S y| / 2) * T y ^ 4 := by
      funext y
      change _ * (rho * S y + B y) ^ 4 = _ * T y ^ 4
      rw [← hT]
    rw [hFeq] at hFi
    refine ⟨hFi, ?_⟩
    have hInt := hF.2
    rw [integral_map hPm.aemeasurable hFc.aestronglyMeasurable] at hInt
    change (∫ y, (F ∘ P) y ∂gamma) ≤ _ at hInt
    rwa [hFeq] at hInt
  have h4q : Integrable (fun z : ℝ => z ^ (4 : ℕ)) (gaussianReal 0 q.toNNReal) :=
    memLp_one_iff_integrable.mp
      (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal 4 1 (by simp))
  have hqmap : Measure.map (fun z : ℝ => Real.sqrt q * z) (gaussianReal 0 1) =
      gaussianReal 0 q.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply Subtype.ext
    exact (Real.sq_sqrt hq₀).trans (Real.coe_toNNReal q hq₀).symm
  have h4qle : (∫ z : ℝ, z ^ (4 : ℕ) ∂gaussianReal 0 q.toNNReal) ≤
      (∫ z : ℝ, z ^ (4 : ℕ) ∂gaussianReal 0 1) := by
    have hm : Continuous (fun z : ℝ => Real.sqrt q * z) := by fun_prop
    have hp : Continuous (fun z : ℝ => z ^ (4 : ℕ)) := by fun_prop
    rw [← hqmap, integral_map hm.measurable.aemeasurable hp.aestronglyMeasurable]
    simp only [mul_pow, integral_const_mul]
    have hs : Real.sqrt q ^ (4 : ℕ) = q ^ (2 : ℕ) := by
      calc
        _ = (Real.sqrt q ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
        _ = _ := by rw [Real.sq_sqrt hq₀]
    rw [hs]
    have hq2 : q ^ (2 : ℕ) ≤ 1 := by nlinarith [mul_nonneg hq₀ (sub_nonneg.mpr hq₁)]
    simpa using mul_le_mul_of_nonneg_right hq2 h4₀
  let A : ℝ → ℝ := fun s => k s * Real.exp (|s| / 2) * (s ^ 4 + 1)
  let H : ℝ → ℝ := fun z => z ^ 4 + 1
  have hA₀ (s : ℝ) : 0 ≤ A s := by
    dsimp [A]
    positivity
  have hH₀ (z : ℝ) : 0 ≤ H z := by dsimp [H]; positivity
  have hH : Integrable H (gaussianReal 0 q.toNNReal) := by
    exact h4q.add (integrable_const 1)
  have hHi : (∫ z, H z ∂gaussianReal 0 q.toNNReal) ≤ D := by
    change (∫ z : ℝ, z ^ (4 : ℕ) + 1 ∂gaussianReal 0 q.toNNReal) ≤ D
    rw [integral_add h4q (integrable_const 1)]
    simp [D]
    linarith
  have hA : Integrable A (gaussianReal 0 1) ∧
      (∫ s, A s ∂gaussianReal 0 1) ≤ M * (4 / sigma) := by
    let J : ℝ → ℝ := fun s => A s * gaussianPDFReal 0 1 s
    have hJ₀ (s : ℝ) : 0 ≤ J s := mul_nonneg (hA₀ s) (gaussianPDFReal_nonneg 0 1 s)
    have hJle (s : ℝ) : J s ≤ M * k s := by
      calc
        J s = k s * (Real.exp (|s| / 2) * (s ^ 4 + 1) * gaussianPDFReal 0 1 s) := by
          dsimp [J, A]
          ring
        _ ≤ k s * M := mul_le_mul_of_nonneg_left (hbound s) (hk_nonneg s)
        _ = M * k s := mul_comm _ _
    have hAc : Continuous A := by dsimp [A, k]; fun_prop
    have hJm : Measurable J := hAc.measurable.mul (measurable_gaussianPDFReal 0 1)
    have hMk := hk.1.const_mul M
    have hJ : Integrable J := hMk.mono' hJm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hJ₀ s)]
        exact hJle s))
    have hn : (1 : NNReal) ≠ 0 := by norm_num
    constructor
    · rw [gaussianReal_of_var_ne_zero 0 hn,
        integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (Filter.Eventually.of_forall (fun _ => gaussianPDF_lt_top))]
      simpa only [toReal_gaussianPDF] using hJ
    · rw [integral_gaussianReal_eq_integral_smul hn]
      calc
        (∫ s : ℝ, gaussianPDFReal 0 1 s • A s) = ∫ s : ℝ, J s := by
          congr 1
          funext s
          exact mul_comm _ _
        _ ≤ ∫ s : ℝ, M * k s := integral_mono hJ hMk hJle
        _ = M * (4 / sigma) := by rw [integral_const_mul, hk.2]
  have hpow (s z : ℝ) : (rho * s + z) ^ (4 : ℕ) ≤ 8 * ((s ^ 4 + 1) * H z) := by
    have hrho : rho ^ (2 : ℕ) ≤ 1 := by linarith
    have h1 : (rho * s + z) ^ (2 : ℕ) ≤ 2 * ((rho * s) ^ 2 + z ^ 2) := by
      nlinarith [sq_nonneg (rho * s - z)]
    have h2 : (rho * s + z) ^ (4 : ℕ) ≤ (2 * ((rho * s) ^ 2 + z ^ 2)) ^ (2 : ℕ) := by
      have hm := mul_le_mul h1 h1 (sq_nonneg (rho * s + z)) (by positivity : 0 ≤ 2 * ((rho * s) ^ 2 + z ^ 2))
      nlinarith only [hm]
    have h3 : (2 * ((rho * s) ^ 2 + z ^ 2)) ^ (2 : ℕ) ≤ 8 * ((rho * s) ^ 4 + z ^ 4) := by
      nlinarith [sq_nonneg ((rho * s) ^ 2 - z ^ 2)]
    have h4 : (rho * s) ^ (4 : ℕ) ≤ s ^ 4 := by
      have hh : rho ^ (4 : ℕ) ≤ 1 := by
        have hm := mul_le_mul hrho hrho (sq_nonneg rho) zero_le_one
        nlinarith only [hm]
      rw [mul_pow]
      simpa using mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ s ^ (4 : ℕ))
    have h5 : 0 ≤ s ^ (4 : ℕ) * z ^ (4 : ℕ) := by positivity
    dsimp [H]
    linarith only [h2, h3, h4, show 8 * (s ^ (4 : ℕ) + z ^ 4) ≤
      8 * ((s ^ 4 + 1) * (z ^ 4 + 1)) by nlinarith only [h5]]
  let G : ℝ × ℝ → ℝ := fun z => 8 * (A z.1 * H z.2)
  have hG : Integrable G ((gaussianReal 0 1).prod (gaussianReal 0 q.toNNReal)) :=
    (hA.1.mul_prod hH).const_mul 8
  have hFG (z : ℝ × ℝ) : ‖F z‖ ≤ G z := by
    have hF₀ : 0 ≤ F z := by dsimp [F]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hF₀]
    calc
      F z ≤ (k z.1 * Real.exp (|z.1| / 2)) * (8 * ((z.1 ^ 4 + 1) * H z.2)) :=
        mul_le_mul_of_nonneg_left (hpow z.1 z.2) (by positivity)
      _ = G z := by dsimp [G, A]; ring
  have hFi := hG.mono' hFc.aestronglyMeasurable (Filter.Eventually.of_forall hFG)
  refine ⟨hFi, ?_⟩
  calc
    (∫ z, F z ∂(gaussianReal 0 1).prod (gaussianReal 0 q.toNNReal)) ≤
        ∫ z, G z ∂(gaussianReal 0 1).prod (gaussianReal 0 q.toNNReal) :=
      integral_mono hFi hG (fun z => (le_abs_self (F z)).trans (by simpa only [Real.norm_eq_abs] using hFG z))
    _ = 8 * ((∫ s, A s ∂gaussianReal 0 1) * ∫ z, H z ∂gaussianReal 0 q.toNNReal) := by
      dsimp [G]
      rw [integral_const_mul, integral_prod_mul]
    _ ≤ 8 * ((M * (4 / sigma)) * D) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hA.2 hHi (integral_nonneg hH₀) (by positivity)) (by norm_num)
    _ = 32 * M * D / sigma := by ring
  /- @proof-region region.target-node.session.4afe0b6d3369fa13 end -/

end Statlib.Imported

