import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_2313171831_370b732f_0057891a
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_4227059375_07edc576_99ba261d

namespace PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported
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

set_option autoImplicit false in
theorem projected_small_boxes_c0260a94 : ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n m r : ℕ) (U : Fin m → g2Space r)
        (X : Fin n → Ω → g2Space r) (G : Ω → g2Space r)
        (delta ell tauSq : ℝ),
        0 < m → 0 < r →
        (∀ j : Fin m, ‖U j‖ = 1) →
        (∀ i : Fin n, Measurable (X i)) →
        (∀ i : Fin n, MemLp (X i) 2 P) →
        (∀ i : Fin n, (∫ ω, X i ω ∂P) = 0) →
        Measurable G → IsGaussian (Measure.map G P) →
        (∫ ω, G ω ∂P) = 0 →
        iIndepFun (Sum.elim X (fun _ : Unit => G)) P →
        0 ≤ delta → 0 < ell → 8 * delta ≤ ell →
        (∀ i : Fin n, ∀ᵐ ω ∂P, g2Envelope U (X i ω) ≤ 2 * delta) →
        (1 : ℝ) / 2 ≤ tauSq → tauSq ≤ 5 / 4 →
        let V : Ω → g2Space r := fun ω => (∑ i : Fin n, X i ω) + G ω
        (∀ a b : Fin r,
          covariance (fun ω => V ω a) (fun ω => V ω b) P =
            if a = b then tauSq else 0) →
        ∀ (d : ℕ), (d = 1 ∨ d = 2) →
          ∀ (row : Fin d → Fin m),
            (∀ a b : Fin d, a ≠ b → |g2Dot (U (row a)) (U (row b))| < 1) →
            let D : Matrix (Fin d) (Fin r) ℝ := fun a b => U (row a) b
            ∀ y : Fin d → ℝ,
              P.real {ω | ‖(fun a : Fin d => g2Dot (U (row a)) (V ω) - y a)‖ ≤ ell} ≤
                K * ell ^ d / Real.sqrt (Matrix.det (D * D.transpose)) := by
  /- @proof-region region.target-node.session.781b9750e01bee74 begin -/
  obtain ⟨K, hK, hBox⟩ := gram_fourier_box_bound_07edc576
  refine ⟨K, hK, ?_⟩
  intro Ω _ P _ n m r U X G delta ell tauSq hm hr hU hXm hXlp hX0 hGm hGg hG0
    hInd hdelta hell hwidth hXbd htau htau' V hCov d hd row hrow D y
  have hBound (i : Fin n) (a : Fin d) :
      ∀ᵐ ω ∂P, |g2Dot (U (row a)) (X i ω)| ≤ 2 * delta := by
    filter_upwards [hXbd i] with ω hω
    have hle : |g2Dot (U (row a)) (X i ω)| ≤ g2Envelope U (X i ω) := by
      unfold g2Envelope
      exact le_ciSup (f := fun j : Fin m => |g2Dot (U j) (X i ω)|)
        (Finite.bddAbove_range _) (row a)
    exact hle.trans hω
  have hVm : Measurable V := by
    dsimp [V]
    fun_prop
  have hdotm (u : g2Space r) : Measurable (g2Dot u) := by
    have hcoord (j : Fin r) : Measurable (fun x : g2Space r => x j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) j).measurable
    unfold g2Dot
    fun_prop
  let Z : Ω → g2Space d := fun ω => WithLp.toLp 2 (fun a => g2Dot (U (row a)) (V ω))
  have hZm : Measurable Z := by
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp
      (measurable_pi_lambda _ fun a => (hdotm (U (row a))).comp hVm)
  have hGram (a b : Fin d) : (D * D.transpose) a b = g2Dot (U (row a)) (U (row b)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, g2Dot, D]
  have hSymm : (D * D.transpose).IsSymm := by
    change (D * D.transpose).transpose = D * D.transpose
    ext a b
    rw [Matrix.transpose_apply, hGram, hGram]
    simp only [g2Dot, mul_comm]
  have hDiag (a : Fin d) : (D * D.transpose) a a = 1 := by
    rw [hGram]
    have he := EuclideanSpace.norm_sq_eq (U (row a))
    simp only [hU, one_pow, Real.norm_eq_abs, sq_abs] at he
    simpa only [g2Dot, pow_two] using he.symm
  have hOff (a b : Fin d) (hab : a ≠ b) : |(D * D.transpose) a b| < 1 :=
    hGram a b ▸ hrow a b hab
  refine hBox P d Z ell (WithLp.toLp 2 y) (D * D.transpose) hd hZm hell hSymm hDiag hOff ?_
  intro t ht
  let wj : Fin r → ℝ := fun j => ∑ a : Fin d, t a * U (row a) j
  let w : g2Space r := WithLp.toLp 2 wj
  let L : StrongDual ℝ (g2Space r) := (innerSL ℝ) w
  have hL (x : g2Space r) : L x = ∑ j : Fin r, wj j * x j := by
    rw [show L x = inner ℝ w x from innerSL_apply_apply ℝ w x,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, w, mul_comm]
  have hL' (x : g2Space r) : L x = ∑ a : Fin d, t a * g2Dot (U (row a)) x := by
    simp only [hL, wj, g2Dot, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have hPhase (i : Fin n) : ∀ᵐ ω ∂P, |L (X i ω)| ≤ 1 / 2 := by
    have hall : ∀ᵐ ω ∂P, ∀ a : Fin d, |g2Dot (U (row a)) (X i ω)| ≤ 2 * delta :=
      ae_all_iff.2 (hBound i)
    filter_upwards [hall] with ω hω
    rw [hL']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (a : Fin d) : |t a * g2Dot (U (row a)) (X i ω)| ≤ (1 / ell) * (2 * delta) := by
      rw [abs_mul]
      exact mul_le_mul ((norm_le_pi_norm t.ofLp a).trans ht) (hω a) (abs_nonneg _) (by positivity)
    calc
      _ ≤ ∑ _a : Fin d, (1 / ell) * (2 * delta) := Finset.sum_le_sum fun a _ => hterm a
      _ = (d : ℝ) * ((1 / ell) * (2 * delta)) := by simp
      _ ≤ 1 / 2 := by
        have hb : (1 / ell) * (2 * delta) ≤ 1 / 4 := by
          rw [one_div, inv_mul_eq_div, div_le_iff₀ hell]
          linarith
        rw [one_div] at hb
        rcases hd with h | h <;> rw [h] <;> norm_num <;> linarith
  have hProj (ω : Ω) : g2Dot t (Z ω) = L (V ω) := (hL' (V ω)).symm
  simp only [hProj]
  letI : IsGaussian (Measure.map G P) := hGg
  have hGlp : MemLp G 2 P :=
    (memLp_map_measure_iff (g := id) continuous_id.measurable.aestronglyMeasurable hGm.aemeasurable).1
      IsGaussian.memLp_two_id
  have hVlp : MemLp V 2 P :=
    (memLp_finset_sum Finset.univ (fun i _ => hXlp i)).add hGlp
  let F : Fin n ⊕ Unit → Ω → g2Space r := Sum.elim X (fun _ => G)
  let W : Fin n ⊕ Unit → Ω → ℝ := fun i => L ∘ F i
  have hFm (i : Fin n ⊕ Unit) : Measurable (F i) := by
    cases i with
    | inl i => exact hXm i
    | inr i => exact hGm
  have hFlp (i : Fin n ⊕ Unit) : MemLp (F i) 2 P := by
    cases i with
    | inl i => exact hXlp i
    | inr i => exact hGlp
  have hWm (i : Fin n ⊕ Unit) : Measurable (W i) := L.continuous.measurable.comp (hFm i)
  have hWlp (i : Fin n ⊕ Unit) : MemLp (W i) 2 P := L.comp_memLp' (hFlp i)
  have hWind : iIndepFun W P := hInd.comp (fun _ => L) (fun _ => L.continuous.measurable)
  have hSum : (∑ i, W i) = L ∘ V := by
    funext ω
    simp [Fintype.sum_sum_type, W, F, V, map_sum]
  have hVarSum : variance (L ∘ V) P = ∑ i, variance (W i) P := by
    rw [← hSum]
    exact IndepFun.variance_sum (fun i _ => hWlp i) (fun i _ j _ hij => hWind.indepFun hij)
  have hGcf : ‖∫ ω, Complex.exp (Complex.I * (L (G ω) : ℂ)) ∂P‖ =
      Real.exp (-variance (L ∘ G) P / 2) := by
    have hmean : ∫ x : g2Space r, id x ∂(Measure.map G P) = 0 := by
      rw [integral_map hGm.aemeasurable continuous_id.measurable.aestronglyMeasurable]
      exact hG0
    have hexp : Continuous (fun x : g2Space r => Complex.exp ((L x : ℂ) * Complex.I)) := by
      fun_prop
    have he := IsGaussian.charFunDual_eq_of_integral_eq_zero hmean L
    rw [charFunDual_apply, integral_map hGm.aemeasurable hexp.measurable.aestronglyMeasurable,
      variance_map L.continuous.measurable.aemeasurable hGm.aemeasurable] at he
    simp only [mul_comm Complex.I, he, Complex.norm_exp]
    norm_cast
  let E : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
  have hEm : Measurable E := by
    dsimp [E]
    fun_prop
  have hFactor : (∫ ω, E (L (V ω)) ∂P) = ∏ i, ∫ ω, E (W i ω) ∂P := by
    have hprod (ω : Ω) : E (L (V ω)) = (∏ i, E ∘ W i) ω := by
      have hs := congrFun hSum ω
      dsimp [Function.comp] at hs
      rw [← hs]
      simp only [Finset.sum_apply, Finset.prod_apply, E, Function.comp_apply, Complex.ofReal_sum,
        Finset.mul_sum, Complex.exp_sum]
    simp only [hprod]
    exact (hWind.comp (fun _ => E) (fun _ => hEm)).integral_prod_eq_prod_integral
      (fun i => (hEm.comp (hWm i)).aestronglyMeasurable)
  let B : Fin r → Ω → ℝ := fun j ω => wj j * V ω j
  have hBlp (j : Fin r) : MemLp (B j) 2 P := by
    have hc : MemLp (fun ω => V ω j) 2 P :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin r => ℝ) j).comp_memLp' hVlp
    exact hc.const_smul (wj j)
  have hVarQuad : variance (L ∘ V) P = tauSq * ∑ j : Fin r, (wj j)^2 := by
    have hB : (∑ j, B j) = L ∘ V := by
      funext ω
      simp only [Finset.sum_apply, B, Function.comp_apply, hL]
    rw [← hB, variance_sum hBlp]
    have hcovB (j k : Fin r) : covariance (B j) (B k) P =
        wj j * (wj k * (if j = k then tauSq else 0)) := by
      change covariance (wj j • (fun ω => V ω j)) (wj k • (fun ω => V ω k)) P = _
      rw [covariance_smul_left, covariance_smul_right, hCov]
    simp only [hcovB, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hQuad : (∑ a : Fin d, ∑ b : Fin d, t a * (D * D.transpose) a b * t b) =
      ∑ j : Fin r, (wj j)^2 := by
    symm
    simp only [wj, pow_two, Finset.sum_mul_sum, hGram, g2Dot, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Finset.sum_congr rfl fun j _ => by ring
  have hGaussianBound (i : Unit) : ‖∫ ω, E (W (Sum.inr i) ω) ∂P‖ ≤
      Real.exp (-variance (W (Sum.inr i)) P / 8) := by
    change ‖∫ ω, Complex.exp (Complex.I * (L (G ω) : ℂ)) ∂P‖ ≤
      Real.exp (-variance (L ∘ G) P / 8)
    rw [hGcf]
    exact Real.exp_le_exp.mpr (by linarith [variance_nonneg (L ∘ G) P])
  have hSumBound (i : Fin n) : ‖∫ ω, E (W (Sum.inl i) ω) ∂P‖ ≤
      Real.exp (-variance (W (Sum.inl i)) P / 8) :=
    bounded_phase_characteristic_decay_370b732f P (W (Sum.inl i)) (hWm (Sum.inl i)) (hPhase i)
  change ‖∫ ω, E (L (V ω)) ∂P‖ ≤ _
  rw [hFactor, norm_prod, hQuad]
  calc
    _ ≤ ∏ i, Real.exp (-variance (W i) P / 8) := by
      refine Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => ?_)
      exact Sum.rec hSumBound hGaussianBound i
    _ = Real.exp (-variance (L ∘ V) P / 8) := by
      rw [← Real.exp_sum, hVarSum]
      congr 1
      simp only [div_eq_mul_inv, ← Finset.sum_neg_distrib, Finset.sum_mul]
    _ ≤ _ := by
      rw [hVarQuad]
      apply Real.exp_le_exp.mpr
      have hq : 0 ≤ ∑ j : Fin r, (wj j)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      nlinarith [mul_nonneg (sub_nonneg.mpr htau) hq]
  /- @proof-region region.target-node.session.781b9750e01bee74 end -/

end Statlib.Imported

