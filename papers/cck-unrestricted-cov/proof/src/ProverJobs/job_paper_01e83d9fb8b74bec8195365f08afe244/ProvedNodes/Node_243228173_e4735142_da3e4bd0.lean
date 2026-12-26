import Statlib.StatFoundation.Convergence.AnalysisTools.GaussianSteinGeneral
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
theorem g2_gaussian_directional_stein_e4735142 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℕ) (hr : 0 < r) (G : Ω → g2Space r) (hG : Measurable G)
    (hLaw : Measure.map (fun (ω : Ω) (i : Fin r) => G ω i) P =
      _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r)
    (f : g2Space r → ℝ) (hf : ContDiff ℝ 1 f)
    (hCoord : ∀ i : Fin r, Integrable (fun ω : Ω => G ω i * f (G ω)) P)
    (hDir : ∀ d : g2Space r, Integrable (fun ω : Ω => g2Directional d f (G ω)) P)
    (e : g2Space r),
    ((∫ ω : Ω, g2Directional e f (G ω) ∂P) =
      (∫ ω : Ω, g2Dot e (G ω) * f (G ω) ∂P)) ∧
    Integrable (fun ω : Ω => g2Directional e f (G ω)) P ∧
    Integrable (fun ω : Ω => g2Dot e (G ω) * f (G ω)) P := by
  /- @proof-region region.target-node.session.10be4613cd955e7a begin -/
  intro Ω _ P _ r hr G hG hLaw f hf hCoord hDir e
  let b : Fin r → g2Space r := fun i => EuclideanSpace.single i 1
  have hIBP (i : Fin r) :
      (∫ ω, g2Directional (b i) f (G ω) ∂P) = ∫ ω, G ω i * f (G ω) ∂P := by
    let W : Ω → Fin r → ℝ := fun ω j => G ω j
    let F : (Fin r → ℝ) → ℝ := fun x => f (WithLp.toLp 2 x)
    have hW : Measurable W := by
      exact measurable_pi_lambda _ (fun j => (PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) j).measurable.comp hG)
    have hDiff (i : Fin r) (x : Fin r → ℝ) :
        deriv (fun t => F (Function.update x i t)) (x i) =
          g2Directional (b i) f (WithLp.toLp 2 x) := by
      let a : ℝ → g2Space r := fun t => WithLp.toLp 2 x + (t - x i) • b i
      have ha : HasDerivAt a (b i) (x i) := by
        simpa [a] using (((hasDerivAt_id (x i)).sub_const (x i)).smul_const (b i)).const_add (WithLp.toLp 2 x)
      have hax : a (x i) = WithLp.toLp 2 x := by simp [a]
      have hfun : (fun t => F (Function.update x i t)) = f ∘ a := by
        funext t
        change f (WithLp.toLp 2 (Function.update x i t)) = f (a t)
        congr 1
        ext j
        by_cases h : j = i
        · subst j; simp [a, b]
        · simp [a, b, h, Function.update_of_ne]
      rw [hfun]
      have hd := ((hf.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)) (a (x i))).hasFDerivAt
      simpa only [g2Directional, hax] using (hd.comp_hasDerivAt (x i) ha).deriv
    have hDiffW (j : Fin r) (ω : Ω) :
        deriv (fun t => F (Function.update (W ω) j t)) (W ω j) =
          g2Directional (b j) f (G ω) := by
      exact hDiff j (W ω)
    have hMeasProj (c : Fin r → ℝ) : Measurable (fun ω => ∑ j, c j * W ω j) := by
      have hm : Measurable (fun z : Fin r → ℝ => ∑ j, c j * z j) := by fun_prop
      exact hm.comp hW
    have hProj (c : Fin r → ℝ) :
        Measure.map (fun ω => ∑ j, c j * W ω j) P =
          gaussianReal 0 (∑ j, (⟨c j ^ 2, sq_nonneg _⟩ : NNReal)) := by
      have hm : Measurable (fun z : Fin r → ℝ => ∑ j, c j * z j) := by fun_prop
      change Measure.map ((fun z : Fin r → ℝ => ∑ j, c j * z j) ∘ W) P = _
      rw [← Measure.map_map hm hW, show Measure.map W P = _ from hLaw]
      exact _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian r hr c
    have hGauss : _root_.Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector P W
        (1 : Matrix (Fin r) (Fin r) ℝ) := by
      classical
      refine ⟨hW, ?_, ?_⟩
      · intro u
        have hi : Integrable Real.exp (Measure.map (fun ω => ∑ j, u j * W ω j) P) := by
          rw [hProj]
          simpa only [one_mul] using (integrable_exp_mul_gaussianReal (μ := 0)
            (v := ∑ j, (⟨u j ^ 2, sq_nonneg _⟩ : NNReal)) 1)
        exact (integrable_map_measure Real.continuous_exp.measurable.aestronglyMeasurable
          (hMeasProj u).aemeasurable).mp hi
      · intro u
        simpa [mgf, NNReal.coe_sum, Matrix.one_apply, mul_ite, ite_mul, pow_two] using
          mgf_gaussianReal (hProj u) 1
    have hSecond (c : Fin r → ℝ) :
        (∫ ω, (∑ j, c j * W ω j) ^ 2 ∂P) = ∑ j, c j ^ 2 := by
      let v : NNReal := ∑ j, ⟨c j ^ 2, sq_nonneg _⟩
      have hs : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
        have hh := variance_eq_integral (X := id) (μ := gaussianReal 0 v)
          measurable_id.aemeasurable
        rw [variance_id_gaussianReal] at hh
        simpa only [id_eq, integral_id_gaussianReal, sub_zero] using hh.symm
      have hm : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
      rw [← integral_map (hMeasProj c).aemeasurable hm.aestronglyMeasurable, hProj c]
      simpa [v, NNReal.coe_sum] using hs
    classical
    let c₁ : Fin r → Fin r → ℝ := fun j => Pi.single j 1
    have hLin (j : Fin r) (ω : Ω) : (∑ l, c₁ j l * W ω l) = W ω j := by
      simp [c₁, Pi.single_apply, ite_mul]
    have hMem (j : Fin r) : MemLp (fun ω => W ω j) 2 P := by
      have hh : MemLp id 2 (Measure.map (fun ω => ∑ k, c₁ j k * W ω k) P) := by
        rw [hProj]
        exact memLp_id_gaussianReal 2
      simpa [Function.comp_def, hLin] using hh.comp_of_map (hMeasProj (c₁ j)).aemeasurable
    have hSq (j : Fin r) : (∫ ω, W ω j ^ 2 ∂P) = 1 := by
      simpa [hLin, c₁, Pi.single_apply, apply_ite (fun a : ℝ => a ^ 2)] using hSecond (c₁ j)
    have hCov (j k : Fin r) : (∫ ω, W ω j * W ω k ∂P) = if j = k then 1 else 0 := by
      by_cases hjk : j = k
      · subst k
        simpa only [if_pos rfl, pow_two] using hSq j
      · rw [if_neg hjk]
        have hlin (ω : Ω) : (∑ l, (c₁ j l + c₁ k l) * W ω l) = W ω j + W ω k := by
          simp only [add_mul, Finset.sum_add_distrib, hLin]
        have hcoeff : (∑ l, (c₁ j l + c₁ k l) ^ 2) = 2 := by
          have hpoint (l : Fin r) : (c₁ j l + c₁ k l) ^ 2 = c₁ j l + c₁ k l := by
            by_cases hlj : l = j
            · subst l; simp [c₁, hjk]
            · by_cases hlk : l = k
              · subst l; simp [c₁, Ne.symm hjk]
              · simp [c₁, Pi.single_apply, hlj, hlk]
          simp only [hpoint, Finset.sum_add_distrib]
          norm_num [c₁, Pi.single_apply]
        have hh := hSecond (fun l => c₁ j l + c₁ k l)
        simp only [hlin, hcoeff] at hh
        have hmul : Integrable (fun ω => W ω j * W ω k) P := (hMem j).integrable_mul (hMem k)
        have heq (ω : Ω) : (W ω j + W ω k) ^ 2 = W ω j ^ 2 + 2 * (W ω j * W ω k) + W ω k ^ 2 := by ring
        simp only [heq] at hh
        rw [integral_add (f := fun ω => W ω j ^ 2 + 2 * (W ω j * W ω k))
          ((hMem j).integrable_sq.add (hmul.const_mul 2)) (hMem k).integrable_sq,
          integral_add (f := fun ω => W ω j ^ 2) (hMem j).integrable_sq (hmul.const_mul 2),
          integral_const_mul, hSq, hSq] at hh
        linarith only [hh]
    have h := _root_.Statlib.StatFoundation.RandomVariable.Gaussian.gaussian_stein_integration_by_parts
      P r hr W 1 hGauss F (by exact hf) (fun j => by simpa only [hDiffW, Real.norm_eq_abs] using (hDir (b j)).norm) i
    simpa [hCov, hDiffW, W, F] using h.symm
  have hDot (ω : Ω) : g2Dot e (G ω) * f (G ω) =
      ∑ i : Fin r, e i * (G ω i * f (G ω)) := by
    simp only [g2Dot, Finset.sum_mul, mul_assoc]
  have hSum : Integrable (fun ω => ∑ i : Fin r, e i * (G ω i * f (G ω))) P := by
    suffices h : ∀ s : Finset (Fin r),
        Integrable (fun ω => ∑ i ∈ s, e i * (G ω i * f (G ω))) P by exact h _
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using ((hCoord i).const_mul (e i)).add ih
  have hIntDot : Integrable (fun ω => g2Dot e (G ω) * f (G ω)) P := by
    simpa only [hDot] using hSum
  refine ⟨?_, hDir e, hIntDot⟩
  have hExp : e = ∑ i : Fin r, e i • b i := by
    classical
    ext i
    simp [b, Pi.single_apply, Finset.sum_apply, smul_eq_mul]
  have hExpD (ω : Ω) : g2Directional e f (G ω) =
      ∑ i : Fin r, e i * g2Directional (b i) f (G ω) := by
    conv_lhs => rw [hExp]
    simp [g2Directional, smul_eq_mul]
  rw [show (fun ω => g2Directional e f (G ω)) = _ from funext hExpD,
    show (fun ω => g2Dot e (G ω) * f (G ω)) = _ from funext hDot,
    integral_finset_sum _ (fun i _ => (hDir (b i)).const_mul (e i)),
    integral_finset_sum _ (fun i _ => (hCoord i).const_mul (e i))]
  simp only [integral_const_mul, hIBP]
  /- @proof-region region.target-node.session.10be4613cd955e7a end -/

end Statlib.Imported

