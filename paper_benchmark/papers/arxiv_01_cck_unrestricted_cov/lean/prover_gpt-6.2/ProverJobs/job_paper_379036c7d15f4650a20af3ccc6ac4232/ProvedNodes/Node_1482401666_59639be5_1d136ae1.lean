import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base

namespace PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold
open GaussianThreshold

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold

set_option autoImplicit false in
theorem standard_law_inv_smul_with_density_59639be5 : ∀ (r : ℕ) (hr : 0 < r) (t : ℝ) (ht : 0 < t),
    Measure.map (fun x : Support r => t⁻¹ • x) (standardLaw r) =
      (standardLaw r).withDensity (fun x : Support r =>
        ENNReal.ofReal (t ^ r * Real.exp ((1 - t ^ (2 : ℕ)) * ‖x‖ ^ (2 : ℕ) / 2))) := by
  /- @proof-region region.target-node.session.fdaf67b726ec7e0b begin -/
  intro r hr t ht
  let w : Support r → ENNReal := fun x =>
    ENNReal.ofReal (t ^ r * Real.exp ((1 - t ^ (2 : ℕ)) * ‖x‖ ^ (2 : ℕ) / 2))
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hs : Measurable (fun x : Support r => t⁻¹ • x) := by fun_prop
  change Measure.map (fun x : Support r => t⁻¹ • x) (standardLaw r) =
    (standardLaw r).withDensity w
  have hvol : Measure.map (fun x : ℝ => t⁻¹ • x) volume =
      ENNReal.ofReal t • (volume : Measure ℝ) := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero ht.ne')]
    simp [abs_of_pos ht]
  let ν : Measure ℝ := gaussianReal 0 1
  have hpi : Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r =
      Measure.pi (fun _ : Fin r => ν) := by rfl
  let d : ℝ → ENNReal := fun y => ENNReal.ofReal (t * Real.exp ((1 - t ^ 2) * y ^ 2 / 2))
  have hd : Measurable d := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hpdf (y : ℝ) : ENNReal.ofReal t * gaussianPDF 0 1 (t • y) =
      gaussianPDF 0 1 y * d y := by
    unfold gaussianPDF gaussianPDFReal d
    simp only [NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have he : Real.exp (-(t * y) ^ 2 / 2) =
        Real.exp (-y ^ 2 / 2) * Real.exp ((1 - t ^ 2) * y ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    ring
  have htransport {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (μ : Measure α) {f : α → β} (hf : Measurable f) {p : α → ENNReal}
      {q : β → ENNReal} (hq : Measurable q) (hpq : ∀ x, p x = q (f x)) :
      Measure.map f (μ.withDensity p) = (Measure.map f μ).withDensity q := by
    ext s hs'
    rw [Measure.map_apply hf hs', withDensity_apply p (hf hs'), withDensity_apply q hs',
      ← lintegral_indicator (hf hs'), ← lintegral_indicator hs',
      lintegral_map (hq.indicator hs') hf]
    congr 1
    funext x
    by_cases hx : f x ∈ s
    · simpa [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ f ⁻¹' s from hx)] using hpq x
    · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ f ⁻¹' s from hx)]
  have hν : ν = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hs₁ : Measurable (fun x : ℝ => t⁻¹ • x) := by fun_prop
  have hscale₁ : Measure.map (fun x : ℝ => t⁻¹ • x) ν = ν.withDensity d := by
    rw [hν, htransport volume hs₁ (q := fun y => gaussianPDF 0 1 (t • y))
      ((measurable_gaussianPDF 0 1).comp (by fun_prop)) (by
        intro x
        change gaussianPDF 0 1 x = gaussianPDF 0 1 (t • (t⁻¹ • x))
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]), hvol, ← withDensity_mul _
          (measurable_gaussianPDF 0 1) hd]
    ext s hms
    rw [withDensity_apply _ hms, withDensity_apply _ hms]
    rw [show (ENNReal.ofReal t • (volume : Measure ℝ)).restrict s =
      ENNReal.ofReal t • (volume : Measure ℝ).restrict s by ext u hu; simp [hu]]
    have hm : Measurable (fun y : ℝ => gaussianPDF 0 1 (t • y)) :=
      (measurable_gaussianPDF 0 1).comp (by fun_prop)
    rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hm]
    exact congrArg (fun f : ℝ → ENNReal => ∫⁻ x in s, f x) (funext hpdf)
  let μ : Measure (Fin r → ℝ) := Measure.pi (fun _ : Fin r => ν)
  let v : (Fin r → ℝ) → ENNReal := fun x => ∏ i, d (x i)
  let S : (Fin r → ℝ) → (Fin r → ℝ) := fun x i => t⁻¹ • x i
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsProbabilityMeasure (Measure.map (fun x : ℝ => t⁻¹ • x) ν) :=
    Measure.isProbabilityMeasure_map hs₁.aemeasurable
  have hmap : Measure.map S μ =
      Measure.pi (fun _ : Fin r => Measure.map (fun x : ℝ => t⁻¹ • x) ν) :=
    Measure.pi_map_pi (fun _ => hs₁.aemeasurable)
  letI : IsProbabilityMeasure (ν.withDensity d) := hscale₁ ▸ inferInstanceAs
    (IsProbabilityMeasure (Measure.map (fun x : ℝ => t⁻¹ • x) ν))
  have hprod : Measure.map S μ = μ.withDensity v := by
    rw [hmap, hscale₁]
    apply Measure.pi_eq
    intro s hm
    let k : Fin r → ℝ → ENNReal := fun i => (s i).indicator d
    have hk (i : Fin r) : Measurable (k i) := hd.indicator (hm i)
    have hind : iIndepFun (fun (i : Fin r) (x : Fin r → ℝ) => k i (x i)) μ :=
      iIndepFun_pi (μ := fun _ : Fin r => ν) (fun i => (hk i).aemeasurable)
    have hrect : MeasurableSet (Set.univ.pi s) :=
      MeasurableSet.pi Set.countable_univ (fun i _ => hm i)
    have hpoint (x : Fin r → ℝ) : (Set.univ.pi s).indicator v x = ∏ i, k i (x i) := by
      by_cases hx : ∀ i, x i ∈ s i
      · rw [Set.indicator_of_mem (Set.mem_pi.mpr (fun i _ => hx i))]
        apply Finset.prod_congr rfl
        intro i hi
        exact (Set.indicator_of_mem (hx i) d).symm
      · have hn : x ∉ Set.univ.pi s := fun hx' => hx (fun i => Set.mem_pi.mp hx' i (by simp))
        rw [Set.indicator_of_notMem hn]
        push_neg at hx
        obtain ⟨i, hi⟩ := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi d)).symm
    rw [withDensity_apply v hrect, ← lintegral_indicator hrect,
      show (Set.univ.pi s).indicator v = (fun x => ∏ i, k i (x i)) from funext hpoint,
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
        (fun i => (hk i).comp (measurable_pi_apply i))]
    apply Finset.prod_congr rfl
    intro i hi
    have heval : Measure.map (fun x : Fin r → ℝ => x i) μ = ν := by
      simpa [μ, Function.eval] using Measure.pi_map_eval (fun _ : Fin r => ν) i
    rw [← lintegral_map (hk i) (measurable_pi_apply i), heval,
      lintegral_indicator (hm i), withDensity_apply d (hm i)]
  let e := (EuclideanSpace.equiv (Fin r) ℝ).symm
  have he : Measurable (⇑e) := e.continuous.measurable
  have hS : Measurable S := measurable_pi_iff.mpr (fun i => hs₁.comp (measurable_pi_apply i))
  have hcomm : (fun x : Support r => t⁻¹ • x) ∘ e = e ∘ S := by
    funext x
    exact (e.map_smul t⁻¹ x).symm
  have hv (x : Fin r → ℝ) : v x = w (e x) := by
    let a : Fin r → ℝ := fun i => t * Real.exp ((1 - t ^ 2) * (x i) ^ 2 / 2)
    have ha (i : Fin r) : 0 ≤ a i := by dsimp [a]; positivity
    have hconv (s : Finset (Fin r)) : (∏ i ∈ s, ENNReal.ofReal (a i)) =
        ENNReal.ofReal (∏ i ∈ s, a i) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => simp [Finset.prod_insert hi, ih, ENNReal.ofReal_mul (ha i)]
    have hn : ‖e x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      change (∑ i, ‖x i‖ ^ 2) = ∑ i, (x i) ^ 2
      simp only [Real.norm_eq_abs, sq_abs]
    change (∏ i, ENNReal.ofReal (a i)) = _
    dsimp only [w]
    rw [hconv, hn]
    dsimp only [a]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 3
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.mul_sum]
  have hlaw : standardLaw r = Measure.map e μ := by
    unfold standardLaw
    rw [hpi]
  rw [hlaw, Measure.map_map hs he, hcomm, ← Measure.map_map he hS, hprod,
    htransport μ he hw hv]
  /- @proof-region region.target-node.session.fdaf67b726ec7e0b end -/

end

end Statlib.Imported

