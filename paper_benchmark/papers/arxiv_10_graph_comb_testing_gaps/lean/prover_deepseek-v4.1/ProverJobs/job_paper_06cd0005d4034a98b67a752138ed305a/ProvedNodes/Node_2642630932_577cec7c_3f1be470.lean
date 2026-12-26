import Lean
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Vocabulary
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Base

namespace PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem polynomial_mem_lp_two_gaussian_product_577cec7c : ∀ (m D : ℕ) (h : (Edge m → ℝ) → ℝ)
    (hdeg : IsPolynomialDegreeLE m D h),
    MemLp h (2 : ENNReal) (nullMeasure m) := by
  /- @proof-region region.target-node.session.51a424a992368aab begin -/
  intro m D h hdeg
  obtain ⟨p, -, rfl⟩ := hdeg
  have hmono : ∀ s : Edge m →₀ ℕ,
      MemLp (fun y : Edge m → ℝ => s.prod (fun e n => y e ^ n))
        (2 : ENNReal) (nullMeasure m) := by
    intro s
    have hcoord : ∀ e : Edge m,
        Integrable (fun x : ℝ => (x ^ s e) ^ 2) (gaussianReal 0 (1 : NNReal)) := by
      intro e
      have hmom : MemLp (fun x : ℝ => x ^ s e) (2 : ENNReal)
          (gaussianReal 0 (1 : NNReal)) :=
        Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
          (s e) 2 (by simp)
      exact (MeasureTheory.memLp_two_iff_integrable_sq
        ((continuous_id.pow (s e)).aestronglyMeasurable)).mp hmom
    have hprod : Integrable
        (fun y : Edge m → ℝ => ∏ e : Edge m, (y e ^ s e) ^ 2) (nullMeasure m) := by
      rw [nullMeasure]
      exact MeasureTheory.Integrable.fintype_prod
        (μ := fun _ : Edge m => gaussianReal 0 (1 : NNReal))
        (f := fun e x => (x ^ s e) ^ 2) (fun e => hcoord e)
    have hsquare :
        Integrable (fun y : Edge m → ℝ =>
          (s.prod (fun e n => y e ^ n)) ^ 2) (nullMeasure m) := by
      have hfun : (fun y : Edge m → ℝ =>
          (s.prod (fun e n => y e ^ n)) ^ 2)
          = fun y => ∏ e : Edge m, (y e ^ s e) ^ 2 := by
        funext y
        rw [Finsupp.prod, ← Finset.prod_pow]
        have hout : ∀ e ∈ (Finset.univ : Finset (Edge m)), e ∉ s.support →
            (y e ^ s e) ^ 2 = 1 := by
          intro e _ hnot
          have hzero : s e = 0 := by
            simpa [Finsupp.mem_support_iff] using hnot
          simp [hzero]
        exact Finset.prod_subset (Finset.subset_univ s.support) hout
      rw [hfun]
      exact hprod
    have hcont : Continuous
        (fun y : Edge m → ℝ => s.prod (fun e n => y e ^ n)) := by
      simp only [Finsupp.prod]
      fun_prop
    exact (MeasureTheory.memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr hsquare
  have h_eval : (fun y : Edge m → ℝ => MvPolynomial.eval y p)
      = fun y => ∑ s ∈ p.support,
          MvPolynomial.coeff s p * s.prod (fun e n => y e ^ n) := by
    funext y
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [MvPolynomial.eval_monomial]
  rw [h_eval]
  exact MeasureTheory.memLp_finset_sum p.support (fun s _ =>
    (hmono s).const_mul (MvPolynomial.coeff s p))
  /- @proof-region region.target-node.session.51a424a992368aab end -/

end Statlib.Imported

