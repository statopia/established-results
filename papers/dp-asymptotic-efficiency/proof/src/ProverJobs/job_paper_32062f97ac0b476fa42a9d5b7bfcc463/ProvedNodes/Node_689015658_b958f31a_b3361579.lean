import Lean
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Vocabulary
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Base

namespace PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound
open CategoricalLowerBound

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound

set_option autoImplicit false in
theorem lattice_group_coefficients_b958f31a : ∀ (epsilon delta : ℕ → ℝ)
    (hnonneg : ∀ ell : ℕ, 0 ≤ epsilon ell ∧ 0 ≤ delta ell)
    (hgammaPos : ∀ ell : ℕ, 0 < CategoricalLowerBound.gamma (epsilon ell) (delta ell))
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (hgamma : Tendsto (fun ell : ℕ => CategoricalLowerBound.gamma (epsilon ell) (delta ell))
      atTop (𝓝 0))
    (hkappaLimit : Tendsto (CategoricalLowerBound.kappaSeq epsilon delta) atTop (𝓝 kappa)),
    let dist (ell r : ℕ) : ℝ := (r : ℝ) * CategoricalLowerBound.gamma (epsilon ell) (delta ell)
    let c (ell r : ℕ) : ℝ := Real.exp ((r : ℝ) * epsilon ell)
    let b (ell r : ℕ) : ℝ := delta ell * (∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * epsilon ell))
    (∀ (rSeq : ℕ → ℕ) (d : ℝ), 0 ≤ d →
      Tendsto (fun ell : ℕ => dist ell (rSeq ell)) atTop (𝓝 d) →
      Tendsto (fun ell : ℕ => (c ell (rSeq ell), b ell (rSeq ell))) atTop
        (𝓝 (Real.exp (kappa * d), (1 - kappa) * CategoricalLowerBound.phi kappa d))) ∧
    (∀ ell r : ℕ,
      c ell r - 1 ≤ Real.exp (2 * dist ell r) - 1 ∧
      b ell r ≤ dist ell r * Real.exp (2 * dist ell r)) := by
  /- @proof-region region.target-node.session.31913a373f274cab begin -/
  intro epsilon delta hnonneg hgammaPos kappa hkappa hgamma hkappaLimit dist c b
  have hε : ∀ i, epsilon i ≤ gamma (epsilon i) (delta i) := by
    intro i
    unfold gamma
    linarith [Real.add_one_le_exp (epsilon i), (hnonneg i).2]
  have hδ : ∀ i, delta i ≤ gamma (epsilon i) (delta i) := by
    intro i
    unfold gamma
    linarith [Real.add_one_le_exp (epsilon i), (hnonneg i).1]
  constructor
  · intro rSeq d hd hr
    let F : ℝ → ℝ := dslope Real.exp 0
    have hF0 : F 0 = 1 := by
      change dslope Real.exp 0 0 = 1
      rw [dslope_same, (Real.hasDerivAt_exp 0).deriv]
      simp
    have hFne (x : ℝ) (hx : x ≠ 0) : F x = (Real.exp x - 1) / x := by
      change dslope Real.exp 0 x = _
      rw [dslope_of_ne Real.exp hx, slope_def_field]
      simp
    have hFc (x : ℝ) : ContinuousAt F x := by
      by_cases hx : x = 0
      · subst x
        exact continuousAt_dslope_same.mpr (Real.hasDerivAt_exp 0).differentiableAt
      · exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_exp.continuousAt
    have hFmul (x : ℝ) : F x * x = Real.exp x - 1 := by
      by_cases hx : x = 0
      · simp [hx]
      · rw [hFne x hx]
        field_simp
    have heps : Tendsto epsilon atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgamma
        (fun i => (hnonneg i).1) hε
    have hFeps : Tendsto (fun i => F (epsilon i)) atTop (𝓝 1) := by
      rw [← hF0]
      exact (hFc 0).tendsto.comp heps
    have hFnz (i : ℕ) : F (epsilon i) ≠ 0 := by
      by_cases hi : epsilon i = 0
      · simp [hi, hF0]
      · rw [hFne _ hi]
        apply div_ne_zero _ hi
        have hp : 0 < epsilon i := lt_of_le_of_ne (hnonneg i).1 (fun h => hi h.symm)
        have hexp : 0 < Real.exp (epsilon i) - 1 := by
          linarith [Real.add_one_le_exp (epsilon i)]
        exact hexp.ne'
    have hratio : Tendsto (fun i => epsilon i / gamma (epsilon i) (delta i)) atTop
        (𝓝 kappa) := by
      have hlim : Tendsto (fun i => kappaSeq epsilon delta i / F (epsilon i)) atTop
          (𝓝 kappa) := by
        simpa only [div_one] using hkappaLimit.div hFeps one_ne_zero
      apply hlim.congr' (Eventually.of_forall fun i => ?_)
      symm
      apply (eq_div_iff (hFnz i)).2
      rw [kappaSeq, ← hFmul (epsilon i)]
      ring
    have hδratio : Tendsto (fun i => delta i / gamma (epsilon i) (delta i)) atTop
        (𝓝 (1 - kappa)) := by
      have hlim : Tendsto (fun i => 1 - kappaSeq epsilon delta i) atTop
          (𝓝 (1 - kappa)) := tendsto_const_nhds.sub hkappaLimit
      apply hlim.congr' (Eventually.of_forall fun i => ?_)
      apply (eq_div_iff (hgammaPos i).ne').2
      unfold kappaSeq
      rw [sub_mul, one_mul, div_mul_cancel₀ _ (hgammaPos i).ne']
      unfold gamma
      ring
    have hrl : Tendsto (fun i => (rSeq i : ℝ) * epsilon i) atTop (𝓝 (kappa * d)) := by
      have hlim : Tendsto (fun i => dist i (rSeq i) * (epsilon i / gamma (epsilon i) (delta i)))
          atTop (𝓝 (kappa * d)) := by
        simpa only [mul_comm d kappa] using hr.mul hratio
      apply hlim.congr' (Eventually.of_forall fun i => ?_)
      change ((rSeq i : ℝ) * gamma (epsilon i) (delta i)) *
        (epsilon i / gamma (epsilon i) (delta i)) = (rSeq i : ℝ) * epsilon i
      field_simp [(hgammaPos i).ne']
    have hc : Tendsto (fun i => c i (rSeq i)) atTop (𝓝 (Real.exp (kappa * d))) :=
      Real.continuous_exp.continuousAt.tendsto.comp hrl
    have hsum (e : ℝ) (r : ℕ) :
        (∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * e)) * F e =
          (r : ℝ) * F ((r : ℝ) * e) := by
      by_cases he : e = 0
      · simp [he, hF0, nsmul_eq_mul]
      · apply mul_right_cancel₀ he
        calc
          _ = (∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * e)) * (Real.exp e - 1) := by
            rw [mul_assoc, hFmul]
          _ = Real.exp ((r : ℝ) * e) - 1 := by
            simpa only [← Real.exp_nat_mul] using geom_sum_mul (Real.exp e) r
          _ = ((r : ℝ) * F ((r : ℝ) * e)) * e := by
            rw [← hFmul ((r : ℝ) * e)]
            ring
    have hFr : Tendsto (fun i => F ((rSeq i : ℝ) * epsilon i)) atTop
        (𝓝 (F (kappa * d))) := (hFc _).tendsto.comp hrl
    have hb : Tendsto (fun i => b i (rSeq i)) atTop (𝓝 (((1 - kappa) * d) * F (kappa * d))) := by
      have hlim : Tendsto (fun i => ((delta i / gamma (epsilon i) (delta i)) *
          dist i (rSeq i)) * F ((rSeq i : ℝ) * epsilon i) / F (epsilon i)) atTop
          (𝓝 (((1 - kappa) * d) * F (kappa * d))) := by
        simpa only [div_one] using ((hδratio.mul hr).mul hFr).div hFeps one_ne_zero
      apply hlim.congr' (Eventually.of_forall fun i => ?_)
      symm
      apply (eq_div_iff (hFnz i)).2
      change (delta i * (∑ j ∈ Finset.range (rSeq i), Real.exp ((j : ℝ) * epsilon i))) *
        F (epsilon i) = _
      rw [mul_assoc, hsum]
      change delta i * ((rSeq i : ℝ) * F ((rSeq i : ℝ) * epsilon i)) =
        delta i / gamma (epsilon i) (delta i) * ((rSeq i : ℝ) * gamma (epsilon i) (delta i)) *
          F ((rSeq i : ℝ) * epsilon i)
      field_simp [(hgammaPos i).ne']
    have hphi : phi kappa d = d * F (kappa * d) := by
      by_cases hk : kappa = 0
      · simp [phi, hk, hF0]
      · rw [phi, if_neg hk]
        symm
        apply (eq_div_iff hk).2
        calc
          (d * F (kappa * d)) * kappa = F (kappa * d) * (kappa * d) := by ring
          _ = _ := hFmul _
    rw [hphi, ← mul_assoc]
    exact hc.prodMk_nhds hb
  · intro ell r
    have hx : (r : ℝ) * epsilon ell ≤ 2 * dist ell r := by
      change (r : ℝ) * epsilon ell ≤ 2 * ((r : ℝ) * gamma (epsilon ell) (delta ell))
      have h := mul_le_mul_of_nonneg_left (hε ell) (show (0 : ℝ) ≤ r by positivity)
      have hg : 0 ≤ (r : ℝ) * gamma (epsilon ell) (delta ell) :=
        mul_nonneg (by positivity) (hgammaPos ell).le
      linarith
    have hc : c ell r ≤ Real.exp (2 * dist ell r) := Real.exp_le_exp.mpr hx
    refine ⟨sub_le_sub_right hc 1, ?_⟩
    have hs : (∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * epsilon ell)) ≤
        (r : ℝ) * Real.exp (2 * dist ell r) := by
      calc
        _ ≤ ∑ _j ∈ Finset.range r, Real.exp (2 * dist ell r) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjr : (j : ℝ) ≤ r := by
            exact_mod_cast (Finset.mem_range.mp hj).le
          exact Real.exp_le_exp.mpr
            ((mul_le_mul_of_nonneg_right hjr (hnonneg ell).1).trans hx)
        _ = _ := by simp [nsmul_eq_mul]
    change delta ell * (∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * epsilon ell)) ≤ _
    calc
      _ ≤ delta ell * ((r : ℝ) * Real.exp (2 * dist ell r)) :=
        mul_le_mul_of_nonneg_left hs (hnonneg ell).2
      _ = ((r : ℝ) * delta ell) * Real.exp (2 * dist ell r) := by ring
      _ ≤ dist ell r * Real.exp (2 * dist ell r) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hδ ell) (by positivity)) (by positivity)
  /- @proof-region region.target-node.session.31913a373f274cab end -/

end Statlib.Imported

