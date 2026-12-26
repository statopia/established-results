import Statlib.StatFoundation.RandomVariable.Gaussian.Hermite
import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base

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
theorem gaussian_kernel_absolute_quadratic_moment_79df7e26 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℕ) (hr : 0 < r) (G : Ω → g2Space r) (hG : Measurable G)
    (hLaw : Measure.map (fun (ω : Ω) (d : Fin r) => G ω d) P =
      _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r)
    (z u : g2Space r) (hu : ‖u‖ = 1),
    let H2 : g2Space r → Matrix (Fin r) (Fin r) ℝ :=
      fun g => Matrix.vecMulVec g.ofLp g.ofLp - 1
    let H3 : g2Space r → Matrix (Fin r) (Fin r) ℝ :=
      fun g => g2Dot u g • H2 g - Matrix.vecMulVec u.ofLp g.ofLp -
        Matrix.vecMulVec g.ofLp u.ofLp
    let Q2 : Ω → ℝ := fun ω => dotProduct z.ofLp ((H2 (G ω)).mulVec z.ofLp)
    let Q3 : Ω → ℝ := fun ω => dotProduct z.ofLp ((H3 (G ω)).mulVec z.ofLp)
    (Integrable Q2 P ∧ (∫ ω, |Q2 ω| ∂P) ≤ 6 * ‖z‖ ^ (2 : ℕ)) ∧
    (Integrable Q3 P ∧ (∫ ω, |Q3 ω| ∂P) ≤ 6 * ‖z‖ ^ (2 : ℕ)) := by
  /- @proof-region region.target-node.session.6b9d92f59dea7980 begin -/
  intro Ω _ P _ r hr G hG hLaw z u hu
  dsimp only
  have hswap (x y : g2Space r) : dotProduct x.ofLp y.ofLp = dotProduct y.ofLp x.ofLp := by
    unfold dotProduct
    simp only [mul_comm]
  have hself (x : g2Space r) : dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold dotProduct
    simp [Real.norm_eq_abs, pow_two]
  have hdot (x y : g2Space r) : g2Dot x y = dotProduct x.ofLp y.ofLp := rfl
  have hvec (x a b : g2Space r) :
      dotProduct x.ofLp ((Matrix.vecMulVec a.ofLp b.ofLp).mulVec x.ofLp) =
        g2Dot x a * g2Dot x b := by
    rw [Matrix.vecMulVec_mulVec, dotProduct_smul, hdot, hdot, hswap x b]
    rfl
  have h₂ (g : g2Space r) :
      dotProduct z.ofLp ((Matrix.vecMulVec g.ofLp g.ofLp - 1).mulVec z.ofLp) =
        (g2Dot z g)^2 - ‖z‖^2 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hvec, hself]
    ring
  have h₃ (g : g2Space r) :
      dotProduct z.ofLp
        ((g2Dot u g • (Matrix.vecMulVec g.ofLp g.ofLp - 1) -
          Matrix.vecMulVec u.ofLp g.ofLp - Matrix.vecMulVec g.ofLp u.ofLp).mulVec z.ofLp) =
        g2Dot u g * ((g2Dot z g)^2 - ‖z‖^2) - 2 * g2Dot z u * g2Dot z g := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      Matrix.one_mulVec, hself, hvec, smul_eq_mul]
    ring
  simp only [h₂, h₃]
  have hcoord : Measurable (fun (ω : Ω) (d : Fin r) => G ω d) := by
    fun_prop
  have hprojection (x : g2Space r) :
      Measure.map (fun ω => g2Dot x (G ω)) P =
        gaussianReal 0 (∑ d : Fin r, (⟨(x d)^2, sq_nonneg (x d)⟩ : NNReal)) := by
    let f : (Fin r → ℝ) → ℝ := fun y => ∑ d : Fin r, x d * y d
    have hf : Measurable f := by
      dsimp [f]
      fun_prop
    change Measure.map (f ∘ _) P = _
    rw [← Measure.map_map hf hcoord, hLaw]
    exact Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian r hr _
  have hunit (x : g2Space r) (hx : ‖x‖ = 1) :
      Measure.map (fun ω => g2Dot x (G ω)) P = gaussianReal 0 1 := by
    rw [hprojection]
    congr 1
    apply Subtype.ext
    simpa [hdot, dotProduct, pow_two] using (show g2Dot x x = 1 by
      rw [hdot, hself, hx, one_pow])
  have her1 (t : ℝ) : Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval 1 t = t := by
    change (Polynomial.aeval t) (Polynomial.hermite (0 + 1)) = t
    simp [Polynomial.hermite_succ, Polynomial.hermite_zero]
  have her2 (t : ℝ) : Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval 2 t = t ^ 2 - 1 := by
    change (Polynomial.aeval t) (Polynomial.hermite (1 + 1)) = t ^ 2 - 1
    have p1 : Polynomial.hermite 1 = Polynomial.X := by
      change Polynomial.hermite (0 + 1) = Polynomial.X
      simp [Polynomial.hermite_succ, Polynomial.hermite_zero]
    rw [Polynomial.hermite_succ, p1]
    simp [pow_two]
  have hmom (x : g2Space r) (hx : ‖x‖ = 1) (k : ℕ) :
      Integrable (fun ω => (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval k
        (g2Dot x (G ω))) ^ 2) P ∧
      (∫ ω, (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval k
        (g2Dot x (G ω))) ^ 2 ∂P) = (k.factorial : ℝ) := by
    let f : ℝ → ℝ := fun t => (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval k t)^2
    let X : Ω → ℝ := fun ω => g2Dot x (G ω)
    have hX : Measurable X := by
      dsimp [X, g2Dot]
      fun_prop
    have hXlaw : Measure.map X P = Statlib.StatFoundation.RandomVariable.Gaussian.standardReal :=
      hunit x hx
    have hf : Integrable f Statlib.StatFoundation.RandomVariable.Gaussian.standardReal := by
      have hmem := Statlib.StatFoundation.RandomVariable.Gaussian.memLp_hermite_eval_mul k k
      simpa only [f, pow_two] using hmem.integrable (by norm_num : (1 : ENNReal) ≤ 2)
    have hfm : AEStronglyMeasurable f (Measure.map X P) := hXlaw ▸ hf.aestronglyMeasurable
    change Integrable (f ∘ X) P ∧ (∫ ω, f (X ω) ∂P) = _
    constructor
    · apply (integrable_map_measure hfm hX.aemeasurable).mp
      rwa [hXlaw]
    · rw [← integral_map hX.aemeasurable hfm, hXlaw]
      simpa only [f, pow_two, if_pos rfl] using
        Statlib.StatFoundation.RandomVariable.Gaussian.integral_hermite_eval_mul_eq k k
  by_cases hz : z = 0
  · subst z
    simp [g2Dot]
  let n : ℝ := ‖z‖
  have hn : 0 < n := lt_of_le_of_ne (norm_nonneg z) (Ne.symm (mt norm_eq_zero.mp hz))
  let e : g2Space r := n⁻¹ • z
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
    exact inv_mul_cancel₀ hn.ne'
  have hzscale : n • e = z := by
    dsimp [e]
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hscale (x : g2Space r) : g2Dot z x = n * g2Dot e x := by
    conv_lhs => rw [← hzscale]
    unfold g2Dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    change (n * e d) * x d = n * (e d * x d)
    ring
  let A : Ω → ℝ := fun ω => g2Dot u (G ω)
  let B : Ω → ℝ := fun ω => g2Dot e (G ω)
  let D : Ω → ℝ := fun ω => (B ω)^2 - 1
  let c : ℝ := g2Dot e u
  have hc : |c| ≤ 1 := by
    have hi : inner ℝ e u = c := by
      unfold c
      rw [EuclideanSpace.inner_eq_star_dotProduct, hdot, hswap e u]
      simp [dotProduct, Pi.star_apply]
    simpa only [hi, he, hu, mul_one] using abs_real_inner_le_norm e u
  have hA : Measurable A := by
    dsimp [A, g2Dot]
    fun_prop
  have hB : Measurable B := by
    dsimp [B, g2Dot]
    fun_prop
  have hD : Measurable D := by
    dsimp only [D]
    fun_prop
  have ha2 : Integrable (fun ω => (A ω)^2) P ∧ (∫ ω, (A ω)^2 ∂P) = 1 := by
    simpa [A, her1] using hmom u hu 1
  have hb2 : Integrable (fun ω => (B ω)^2) P ∧ (∫ ω, (B ω)^2 ∂P) = 1 := by
    simpa [B, her1] using hmom e he 1
  have hd2 : Integrable (fun ω => (D ω)^2) P ∧ (∫ ω, (D ω)^2 ∂P) = 2 := by
    simpa [D, B, her2] using hmom e he 2
  let F : Ω → ℝ := fun ω => A ω * D ω - 2 * c * B ω
  have hF : Measurable F := by
    dsimp only [F]
    fun_prop
  let U : Ω → ℝ := fun ω => ((D ω)^2 + 1) / 2
  let V : Ω → ℝ := fun ω => ((A ω)^2 + (D ω)^2) / 2 + (1 + (B ω)^2)
  have hUi : Integrable U P := (hd2.1.add (integrable_const 1)).div_const 2
  have hVi : Integrable V P :=
    ((ha2.1.add hd2.1).div_const 2).add ((integrable_const 1).add hb2.1)
  have hUmean : (∫ ω, U ω ∂P) = 3 / 2 := by
    dsimp only [U]
    rw [integral_div, integral_add hd2.1 (integrable_const 1), hd2.2, integral_const]
    simp
    <;> norm_num
  have hVmean : (∫ ω, V ω ∂P) = 7 / 2 := by
    dsimp only [V]
    have hL : Integrable (fun ω => (A ω ^ 2 + D ω ^ 2) / 2) P :=
      (ha2.1.add hd2.1).div_const 2
    have hR : Integrable (fun ω => 1 + B ω ^ 2) P :=
      (integrable_const 1).add hb2.1
    rw [integral_add hL hR, integral_div, integral_add ha2.1 hd2.1,
      integral_add (integrable_const 1) hb2.1,
      ha2.2, hd2.2, hb2.2, integral_const]
    simp
    <;> norm_num
  have hUdom (ω : Ω) : |D ω| ≤ U ω := by
    dsimp only [U]
    have h := sq_nonneg (|D ω| - 1)
    rw [sub_sq, sq_abs] at h
    linarith
  have hVdom (ω : Ω) : |F ω| ≤ V ω := by
    have hAD := sq_nonneg (|A ω| - |D ω|)
    rw [sub_sq, sq_abs, sq_abs] at hAD
    have hBsq := sq_nonneg (|B ω| - 1)
    rw [sub_sq, sq_abs] at hBsq
    have hcB := mul_le_mul_of_nonneg_right hc (abs_nonneg (B ω))
    calc
      |F ω| ≤ |A ω * D ω| + |2 * c * B ω| := abs_sub _ _
      _ ≤ V ω := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), V]
        linarith
  have hDi : Integrable D P := hUi.mono' hD.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hUdom ω)
  have hFi : Integrable F P := hVi.mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hVdom ω)
  have hDmean : (∫ ω, |D ω| ∂P) ≤ 6 := by
    calc
      _ ≤ ∫ ω, U ω ∂P := integral_mono hDi.abs hUi hUdom
      _ ≤ 6 := by rw [hUmean]; norm_num
  have hFmean : (∫ ω, |F ω| ∂P) ≤ 6 := by
    calc
      _ ≤ ∫ ω, V ω ∂P := integral_mono hFi.abs hVi hVdom
      _ ≤ 6 := by rw [hVmean]; norm_num
  have hs2 : (fun ω => (g2Dot z (G ω))^2 - ‖z‖^2) = fun ω => n^2 * D ω := by
    funext ω
    rw [hscale]
    change (n * B ω)^2 - n^2 = n^2 * (B ω ^ 2 - 1)
    ring
  have hs3 : (fun ω => g2Dot u (G ω) * ((g2Dot z (G ω))^2 - ‖z‖^2) -
      2 * g2Dot z u * g2Dot z (G ω)) = fun ω => n^2 * F ω := by
    funext ω
    rw [hscale u, hscale (G ω)]
    change A ω * ((n * B ω)^2 - n^2) - 2 * (n * c) * (n * B ω) =
      n^2 * (A ω * (B ω ^ 2 - 1) - 2 * c * B ω)
    ring
  have hmul (K : Ω → ℝ) (hi : Integrable K P) (hb : (∫ ω, |K ω| ∂P) ≤ 6) :
      Integrable (fun ω => n^2 * K ω) P ∧
        (∫ ω, |n^2 * K ω| ∂P) ≤ 6 * ‖z‖^2 := by
    refine ⟨hi.const_mul _, ?_⟩
    simp only [abs_mul, abs_of_nonneg (sq_nonneg n), integral_const_mul]
    change n^2 * (∫ ω, |K ω| ∂P) ≤ 6 * n^2
    rw [mul_comm 6]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg n)
  constructor
  · change (fun K : Ω → ℝ => Integrable K P ∧
        (∫ ω, |K ω| ∂P) ≤ 6 * ‖z‖^2) (fun ω => (g2Dot z (G ω))^2 - ‖z‖^2)
    rw [hs2]
    exact hmul D hDi hDmean
  · change (fun K : Ω → ℝ => Integrable K P ∧
        (∫ ω, |K ω| ∂P) ≤ 6 * ‖z‖^2)
      (fun ω => g2Dot u (G ω) * ((g2Dot z (G ω))^2 - ‖z‖^2) -
        2 * g2Dot z u * g2Dot z (G ω))
    rw [hs3]
    exact hmul F hFi hFmean
  /- @proof-region region.target-node.session.6b9d92f59dea7980 end -/

end Statlib.Imported

