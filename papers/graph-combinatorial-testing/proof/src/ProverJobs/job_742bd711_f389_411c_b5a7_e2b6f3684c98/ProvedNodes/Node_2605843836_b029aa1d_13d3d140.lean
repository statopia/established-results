import Lean
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Vocabulary
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Base

import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.InformationTheory.KullbackLeibler.Basic

namespace PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2605843836_b029aa1d : ∀ {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q),
    (⨆ A : {s : Set Ω // MeasurableSet s}, |P.real A.val - Q.real A.val|) ≤
      Real.sqrt (1 - (if InformationTheory.klDiv P Q = ⊤ then 0
        else Real.exp (-(InformationTheory.klDiv P Q).toReal))) := by
  /- @proof-region region.external.44bdef7d25db0bb18bf3ed21b1b43135 begin -/
  intro Ω _ P Q _ _ hPQ
  apply ciSup_le
  intro A
  have hP : P.real A.val ≤ 1 := probReal_univ (μ := P) ▸ measureReal_mono (Set.subset_univ A.val)
  have hQ : Q.real A.val ≤ 1 := probReal_univ (μ := Q) ▸ measureReal_mono (Set.subset_univ A.val)
  by_cases htop : InformationTheory.klDiv P Q = ⊤
  · rw [if_pos htop, sub_zero, Real.sqrt_one, abs_le]
    constructor <;> linarith [measureReal_nonneg (μ := P) (s := A.val),
      measureReal_nonneg (μ := Q) (s := A.val)]
  rw [if_neg htop]
  have hlog : Integrable (llr P Q) P := by
    by_contra hn
    exact htop (InformationTheory.klDiv_of_not_integrable hn)
  have hkl : (InformationTheory.klDiv P Q).toReal = ∫ x, llr P Q x ∂P := by
    rw [InformationTheory.toReal_klDiv hPQ hlog, probReal_univ, probReal_univ]
    ring
  let f : Ω → ℝ := fun x => (P.rnDeriv Q x).toReal
  have hf : Integrable f Q := Measure.integrable_toReal_rnDeriv
  have hf₀ (x : Ω) : 0 ≤ f x := ENNReal.toReal_nonneg
  have hfA (s : Set Ω) (hs : MeasurableSet s) : ∫ x in s, f x ∂Q = P.real s := by
    simpa [f] using
      (setIntegral_rnDeriv_smul (f := fun _ : Ω => (1 : ℝ)) hPQ hs)
  let g : Ω → ℝ := fun x => Real.sqrt (f x)
  have hg₀ (x : Ω) : 0 ≤ g x := Real.sqrt_nonneg _
  have hgsq (x : Ω) : g x ^ 2 = f x := Real.sq_sqrt (hf₀ x)
  have hfi : ∫ x, f x ∂Q = 1 := by simpa using hfA Set.univ MeasurableSet.univ
  let e : Ω → ℝ := fun x => Real.exp (-(llr P Q x) / 2)
  have heR (x : Ω) : f x * e x = g x := by
    by_cases hz : f x = 0
    · simp [g, hz]
    have hp : 0 < f x := lt_of_le_of_ne (hf₀ x) (Ne.symm hz)
    have hsq : (f x * e x) ^ 2 = f x := by
      have hmul : e x * e x * f x = 1 := by
        dsimp [e]
        rw [← Real.exp_add, llr_def]
        change Real.exp (-(Real.log (f x)) / 2 + -(Real.log (f x)) / 2) * f x = 1
        calc
          _ = Real.exp (-(Real.log (f x)) / 2 + -(Real.log (f x)) / 2) *
              Real.exp (Real.log (f x)) := by rw [Real.exp_log hp]
          _ = Real.exp 0 := by rw [← Real.exp_add]; congr 1 <;> ring
          _ = 1 := Real.exp_zero
      calc
        (f x * e x) ^ 2 = f x * (e x * e x * f x) := by ring
        _ = f x := by rw [hmul, mul_one]
    have he₀ : 0 ≤ f x * e x := mul_nonneg (hf₀ x) (Real.exp_pos _).le
    nlinarith [sq_nonneg (f x * e x - g x), hgsq x,
      mul_nonneg he₀ (hg₀ x)]
  have hgm : Measurable g := (P.measurable_rnDeriv Q).ennreal_toReal.sqrt
  have hg : Integrable g Q := by
    have hh : Integrable (fun x => f x + 1) Q := hf.add (integrable_const (1 : ℝ))
    apply hh.mono' hgm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ x)]
    nlinarith [hgsq x, sq_nonneg (g x - 1)]
  have he : Integrable e P := by
    apply (integrable_rnDeriv_smul_iff hPQ).mp
    apply hg.congr
    filter_upwards with x
    exact (heR x).symm
  let H : ℝ := ∫ x, g x ∂Q
  have heI : ∫ x, e x ∂P = H := by
    rw [← integral_rnDeriv_smul hPQ]
    exact integral_congr_ae (Filter.Eventually.of_forall heR)
  let j : Ω → ℝ := fun x => -(llr P Q x) / 2
  let m : ℝ := -(InformationTheory.klDiv P Q).toReal / 2
  have hj : Integrable j P := by
    convert hlog.const_mul (-(1 / 2 : ℝ)) using 1
    ext x
    dsimp [j]
    ring
  have hjI : ∫ x, j x ∂P = m := by
    have hh : j = fun x => (-(1 / 2 : ℝ)) * llr P Q x := by
      ext x
      dsimp [j]
      ring
    rw [hh, integral_const_mul]
    dsimp [m]
    rw [hkl]
    ring
  have hH : Real.exp m ≤ H := by
    have ht : Integrable (fun x => (j x - m) + 1) P :=
      (hj.sub (integrable_const m)).add (integrable_const (1 : ℝ))
    have htI : ∫ x, (j x - m) + 1 ∂P = 1 := by
      have hd : Integrable (fun x => j x - m) P := hj.sub (integrable_const m)
      rw [integral_add hd (integrable_const (1 : ℝ)),
        integral_sub hj (integrable_const m), hjI]
      simp [integral_const]
    have hb : (∫ x, Real.exp m * ((j x - m) + 1) ∂P) ≤ ∫ x, e x ∂P := by
      apply integral_mono (ht.const_mul _) he
      intro x
      calc
        _ ≤ Real.exp m * Real.exp (j x - m) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = e x := by rw [← Real.exp_add]; change Real.exp (m + (j x - m)) = Real.exp (j x); congr 1 <;> ring
    rwa [integral_const_mul, htI, mul_one, heI] at hb
  have hHsq : Real.exp (-(InformationTheory.klDiv P Q).toReal) ≤ H ^ 2 := by
    have hh : Real.exp m ^ 2 = Real.exp (-(InformationTheory.klDiv P Q).toReal) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      dsimp [m]
      ring
    rw [← hh]
    nlinarith [Real.exp_pos m, mul_nonneg (sub_nonneg.mpr hH) (Real.exp_pos m).le,
      sq_nonneg (H - Real.exp m)]
  have h1 : Integrable (fun _ : Ω => (1 : ℝ)) Q := integrable_const 1
  have hd : Integrable (fun x => f x - 1) Q := hf.sub h1
  have hdI : ∫ x, f x - 1 ∂Q = 0 := by
    rw [integral_sub hf h1, hfi]
    simp [integral_const]
  have hA : ∫ x in A.val, f x - 1 ∂Q = P.real A.val - Q.real A.val := by
    rw [integral_sub hf.restrict h1.restrict, hfA _ A.property]
    simp
  have hTV : 2 * |P.real A.val - Q.real A.val| ≤ ∫ x, |f x - 1| ∂Q := by
    have ha := abs_integral_le_integral_abs (μ := Q.restrict A.val) (f := fun x => f x - 1)
    have hb := abs_integral_le_integral_abs (μ := Q.restrict A.valᶜ) (f := fun x => f x - 1)
    have hc := integral_add_compl A.property hd
    rw [hdI] at hc
    have heq : (∫ x in A.valᶜ, f x - 1 ∂Q) = -(∫ x in A.val, f x - 1 ∂Q) := by linarith
    rw [heq, abs_neg] at hb
    rw [← hA, ← integral_add_compl A.property hd.abs]
    rw [two_mul]
    exact add_le_add ha hb
  let u : Ω → ℝ := fun x => |g x - 1|
  let v : Ω → ℝ := fun x => g x + 1
  have hv₀ (x : Ω) : 0 ≤ v x := by dsimp [v]; linarith [hg₀ x]
  have huE (x : Ω) : u x ^ 2 = f x + 1 - 2 * g x := by
    dsimp [u]
    rw [sq_abs]
    nlinarith [hgsq x]
  have hvE (x : Ω) : v x ^ 2 = f x + 1 + 2 * g x := by
    dsimp [v]
    nlinarith [hgsq x]
  have hb : Integrable (fun x => f x + 1) Q := hf.add h1
  have h2g : Integrable (fun x => 2 * g x) Q := hg.const_mul 2
  have hu2 : Integrable (fun x => u x ^ 2) Q := (hb.sub h2g).congr
    (Filter.Eventually.of_forall fun x => (huE x).symm)
  have hv2 : Integrable (fun x => v x ^ 2) Q := (hb.add h2g).congr
    (Filter.Eventually.of_forall fun x => (hvE x).symm)
  have huI : ∫ x, u x ^ 2 ∂Q = 2 - 2 * H := by
    simp only [huE, integral_sub hb h2g, integral_add hf h1, integral_const_mul, hfi,
      integral_const, probReal_univ, smul_eq_mul, mul_one, H]
    ring
  have hvI : ∫ x, v x ^ 2 ∂Q = 2 + 2 * H := by
    simp only [hvE, integral_add hb h2g, integral_add hf h1, integral_const_mul, hfi,
      integral_const, probReal_univ, smul_eq_mul, mul_one, H]
    ring
  have huM : Measurable u := (hgm.sub measurable_const).abs
  have hvM : Measurable v := hgm.add measurable_const
  have hup : MemLp u 2 Q := (memLp_two_iff_integrable_sq huM.aestronglyMeasurable).mpr hu2
  have hvp : MemLp v 2 Q := (memLp_two_iff_integrable_sq hvM.aestronglyMeasurable).mpr hv2
  have hof : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (show ∀ x, 0 ≤ u x from fun x => abs_nonneg (g x - 1)))
    (Filter.Eventually.of_forall hv₀) (hof.symm ▸ hup) (hof.symm ▸ hvp)
  have huvp (x : Ω) : u x * v x = |f x - 1| := by
    have hprod : (g x - 1) * v x = f x - 1 := by dsimp [v]; nlinarith [hgsq x]
    rw [← hprod, abs_mul, abs_of_nonneg (hv₀ x)]
  have hr (z : ℝ) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := by
    exact_mod_cast Real.rpow_natCast z 2
  rw [show (fun x => u x * v x) = (fun x => |f x - 1|) from funext huvp] at hCS
  simp only [hr, huI, hvI, ← Real.sqrt_eq_rpow] at hCS
  have huN : 0 ≤ 2 - 2 * H := by
    rw [← huI]
    exact integral_nonneg (fun x => sq_nonneg (u x))
  rw [← Real.sqrt_mul huN] at hCS
  have hprod : (2 - 2 * H) * (2 + 2 * H) = 4 * (1 - H ^ 2) := by ring
  rw [hprod, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hCS
  have hs4 : Real.sqrt 4 = 2 := by norm_num
  rw [hs4] at hCS
  have hbound : |P.real A.val - Q.real A.val| ≤ Real.sqrt (1 - H ^ 2) := by linarith
  exact hbound.trans (Real.sqrt_le_sqrt (by linarith [hHsq]))
  /- @proof-region region.external.44bdef7d25db0bb18bf3ed21b1b43135 end -/

end

end Statlib.Imported

