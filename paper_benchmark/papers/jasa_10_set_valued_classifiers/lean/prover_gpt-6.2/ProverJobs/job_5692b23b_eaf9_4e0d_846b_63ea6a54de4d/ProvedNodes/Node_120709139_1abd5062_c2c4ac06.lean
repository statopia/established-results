import Lean
import ProverJobs.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Vocabulary
import ProverJobs.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Base

namespace PaperProofTasks.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem label14_gated_endpoint_tests_1abd5062 : ∀ {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    (P : Measure Z) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 2 ≤ n) (D : Fin n → Ω → Z)
    (hD : ∀ i : Fin n, Measurable (D i)) (hIndep : iIndepFun D μ)
    (hLaw : ∀ i : Fin n, μ.map (D i) = P)
    (A : Set Z) (hA : MeasurableSet A) (f : Z → ℝ) (hf : Measurable f)
    (beta t b c1 gamma : ℝ) (hBeta : beta ∈ Set.Ioo (0 : ℝ) 1)
    (hb : 0 < b) (hc1 : 0 < c1) (hGamma : 0 < gamma)
    (hLower : P.real (A ∩ {z : Z | f z ≤ t - b}) ≤
      P.real A * (beta - c1 * Real.rpow b gamma))
    (hUpper : P.real A * (beta + c1 * Real.rpow b gamma) ≤
      P.real (A ∩ {z : Z | f z ≤ t + b}))
    (hMargin : 2 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤
      P.real A * c1 * Real.rpow b gamma),
    let g (u : ℝ) : Z → ℝ :=
      A.indicator (fun z : Z => (if f z < u then (1 : ℝ) else 0) - beta)
    let T (u : ℝ) (ω : Ω) : ℝ := ∑ i : Fin n, g u (D i ω)
    μ {ω : Ω | 0 ≤ T (t - 2 * b) ω} ≤ ENNReal.ofReal ((n : ℝ) ^ (-(2 : ℤ))) ∧
    μ {ω : Ω | T (t + 2 * b) ω ≤ 0} ≤ ENNReal.ofReal ((n : ℝ) ^ (-(2 : ℤ))) := by
  /- @proof-region region.target-node.session.4877452be160bcd7 begin -/
  intro Z Ω _ _ P _ μ _ n hn D hD hIndep hLaw A hA f hf beta t b c1 gamma
    hBeta hb hc1 hGamma hLower hUpper hMargin g T
  let B (u : ℝ) : Set Z := A ∩ {z | f z < u}
  have hB (u : ℝ) : MeasurableSet (B u) := hA.inter (measurableSet_lt hf measurable_const)
  have hg_form (u : ℝ) : g u = (fun z =>
      (B u).indicator (fun _ => (1 : ℝ)) z - A.indicator (fun _ => beta) z) := by
    funext z
    by_cases hz : z ∈ A <;> by_cases hfz : f z < u <;> simp [g, B, hz, hfz]
  have hg_meas (u : ℝ) : Measurable (g u) := by
    rw [hg_form u]
    exact (measurable_const.indicator (hB u)).sub (measurable_const.indicator hA)
  have hg_bounds (u : ℝ) (z : Z) : g u z ∈ Set.Icc (-beta) (1 - beta) := by
    have h0 : 0 < beta := hBeta.1
    have h1 : beta < 1 := hBeta.2
    by_cases hz : z ∈ A <;> by_cases hfz : f z < u <;>
      simp [g, hz, hfz, Set.mem_Icc] <;> constructor <;> linarith
  have hg_int (u : ℝ) : (∫ z, g u z ∂P) = P.real (B u) - P.real A * beta := by
    rw [hg_form u, integral_sub ((integrable_const (1 : ℝ)).indicator (hB u))
      ((integrable_const beta).indicator hA), integral_indicator_const 1 (hB u),
      integral_indicator_const beta hA]
    simp
  let r : ℝ := Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr_sq : r ^ 2 = Real.log (n : ℝ) / (n : ℝ) :=
    Real.sq_sqrt (div_nonneg (Real.log_nonneg hn1) hn0.le)
  have hLow : (∫ z, g (t - 2 * b) z ∂P) ≤ -(2 * r) := by
    have hsub : B (t - 2 * b) ⊆ A ∩ {z | f z ≤ t - b} := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      change f z ≤ t - b
      have hh : f z < t - 2 * b := hz.2
      linarith
    have hm := (measureReal_mono (μ := P) hsub).trans hLower
    rw [hg_int]
    change 2 * r ≤ P.real A * c1 * Real.rpow b gamma at hMargin
    linarith [show P.real A * (beta - c1 * Real.rpow b gamma) =
      P.real A * beta - P.real A * c1 * Real.rpow b gamma by ring]
  have hUp : 2 * r ≤ ∫ z, g (t + 2 * b) z ∂P := by
    have hsub : A ∩ {z | f z ≤ t + b} ⊆ B (t + 2 * b) := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      change f z < t + 2 * b
      have hh : f z ≤ t + b := hz.2
      linarith
    have hm := hUpper.trans (measureReal_mono (μ := P) hsub)
    rw [hg_int]
    change 2 * r ≤ P.real A * c1 * Real.rpow b gamma at hMargin
    linarith [show P.real A * (beta + c1 * Real.rpow b gamma) =
      P.real A * beta + P.real A * c1 * Real.rpow b gamma by ring]
  have tail (H : Z → ℝ) (l : ℝ) (hH : Measurable H)
      (hbd : ∀ z, H z ∈ Set.Icc l (l + 1))
      (hm : (∫ z, H z ∂P) ≤ -(2 * r)) :
      μ {ω | 0 ≤ ∑ i : Fin n, H (D i ω)} ≤ ENNReal.ofReal ((n : ℝ) ^ (-(2 : ℤ))) := by
    let m := ∫ z, H z ∂P
    let X (i : Fin n) (ω : Ω) := H (D i ω) - m
    have hXind : iIndepFun X μ :=
      hIndep.comp (fun _ z => H z - m) (fun _ => hH.sub measurable_const)
    have hXmgf (i : Fin n) : HasSubgaussianMGF (X i) ((1 / 2 : NNReal) ^ 2) μ := by
      have hv : Measurable (fun ω => H (D i ω)) := hH.comp (hD i)
      have hi : ∫ ω, H (D i ω) ∂μ = m := by
        rw [← integral_map (hD i).aemeasurable hH.aestronglyMeasurable, hLaw i]
      have hs := hasSubgaussianMGF_of_mem_Icc (μ := μ) hv.aemeasurable
        (Filter.Eventually.of_forall (fun ω => hbd (D i ω)))
      rw [hi, show l + 1 - l = 1 by ring] at hs
      simpa [X] using hs
    have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hXind
      (s := Finset.univ) (fun i _ => hXmgf i) (mul_nonneg hn0.le hr)
    have he : Real.exp (-((n : ℝ) * r) ^ 2 /
        (2 * ↑(∑ _i : Fin n, ((1 / 2 : NNReal) ^ 2)))) = (n : ℝ) ^ (-(2 : ℤ)) := by
      have hd : (2 : ℝ) * ↑(∑ _i : Fin n, ((1 / 2 : NNReal) ^ 2)) = (n : ℝ) / 2 := by
        simp [Finset.sum_const]
        <;> ring
      rw [hd, show -((n : ℝ) * r) ^ 2 / ((n : ℝ) / 2) = -(2 * Real.log (n : ℝ)) by
        rw [mul_pow, hr_sq]
        field_simp
        <;> ring]
      rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hn0, zpow_neg]
      rfl
    have hinc : {ω | 0 ≤ ∑ i : Fin n, H (D i ω)} ⊆
        {ω | (n : ℝ) * r ≤ ∑ i : Fin n, X i ω} := by
      intro ω hω
      change 0 ≤ ∑ i : Fin n, H (D i ω) at hω
      change (n : ℝ) * r ≤ ∑ i : Fin n, (H (D i ω) - m)
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hh : r ≤ -m := by change m ≤ -(2 * r) at hm; linarith
      linarith [mul_le_mul_of_nonneg_left hh hn0.le]
    rw [he] at htail
    exact (measure_mono hinc).trans (by
      rw [← ofReal_measureReal (μ := μ) (s := {ω | (n : ℝ) * r ≤ ∑ i : Fin n, X i ω})]
      exact ENNReal.ofReal_le_ofReal htail)
  change μ {ω | 0 ≤ ∑ i : Fin n, g (t - 2 * b) (D i ω)} ≤ _ ∧
    μ {ω | (∑ i : Fin n, g (t + 2 * b) (D i ω)) ≤ 0} ≤ _
  refine ⟨tail (g (t - 2 * b)) (-beta) (hg_meas _) (fun z => ?_) hLow, ?_⟩
  · have hz := hg_bounds (t - 2 * b) z
    exact ⟨hz.1, by linarith [hz.2]⟩
  · have hh := tail (fun z => -g (t + 2 * b) z) (beta - 1) (hg_meas _).neg
      (fun z => by
        have hz := hg_bounds (t + 2 * b) z
        exact ⟨by linarith [hz.2], by linarith [hz.1]⟩)
      (by rw [integral_neg]; linarith)
    refine (measure_mono ?_).trans hh
    intro ω hω
    change (∑ i : Fin n, g (t + 2 * b) (D i ω)) ≤ 0 at hω
    change 0 ≤ ∑ i : Fin n, -g (t + 2 * b) (D i ω)
    have hneg : 0 ≤ -(∑ i : Fin n, g (t + 2 * b) (D i ω)) := neg_nonneg.mpr hω
    rw [Finset.sum_neg_distrib (s := Finset.univ) (fun i : Fin n => g (t + 2 * b) (D i ω))]
    exact hneg
  /- @proof-region region.target-node.session.4877452be160bcd7 end -/

end Statlib.Imported

