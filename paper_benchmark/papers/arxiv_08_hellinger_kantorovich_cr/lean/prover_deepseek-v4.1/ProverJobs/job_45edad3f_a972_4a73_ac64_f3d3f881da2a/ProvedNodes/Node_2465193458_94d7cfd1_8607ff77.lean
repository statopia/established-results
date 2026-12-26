import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2716523120_45682820_59a4fa68
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3026665364_de5e894f_88d2312d
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_385497088_54a3b011_91ccfb18

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem multivariate_bernstein_c1_quantitative_estimate_94d7cfd1 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (g : DataSpace d → ℝ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (H : ℝ) (hH : 0 ≤ H)
    (hsecond : ∀ x : DataSpace d, (∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ a b : Fin d,
        |pderiv (fun y : DataSpace d => pderiv g y a) x b| ≤ H)
    (m : ℕ) (hm : 2 ≤ m),
    ∃ P : MvPolynomial (Fin d) ℝ,
      (∀ t : DataSpace d, (∀ i : Fin d, t i ∈ Set.Icc (0 : ℝ) 1) →
        |MvPolynomial.eval t P - g t| ≤
          H * (d : ℝ) ^ 2 / (8 * (m : ℝ))) ∧
      (∀ a : Fin d, ∀ t : DataSpace d, (∀ i : Fin d, t i ∈ Set.Icc (0 : ℝ) 1) →
        |pderiv (fun x : DataSpace d => MvPolynomial.eval x P) t a - pderiv g t a| ≤
          H / (m : ℝ) + H * (d : ℝ) / Real.sqrt (m : ℝ)) := by
  /- @proof-region region.target-node.session.f341d51f8ae32555 begin -/
  classical
  intro d hd g hg H hH hsecond m hm
  rcases multivariate_bernstein_polynomial_representation_54a3b011 d m hd hm g with
    ⟨P, hPval, hPder, hPder'⟩
  refine ⟨P, ?_, ?_⟩
  · intro t ht
    have hv := bernstein_value_error_estimate_45682820 d m hd hm g hg H hH hsecond t ht
    rw [hPval t]
    simpa using hv
  · intro a t ht
    rw [hPder' a t]
    have hd' := bernstein_derivative_error_estimate_de5e894f d m hd hm g hg H hH
      (fun x hx => hsecond x (fun i => ⟨(hx i).1, (hx i).2⟩)) a t
      (fun i => ⟨(ht i).1, (ht i).2⟩)
    have hprod_eq : ∀ (b : Fin d → ℝ),
        (∏ i : Fin d, if i = a then (1 : ℝ) else b i) =
          ∏ i ∈ Finset.univ.erase a, b i := by
      intro b
      rw [← Finset.prod_erase (s := Finset.univ)
        (f := fun i : Fin d => if i = a then (1 : ℝ) else b i) (a := a) (by simp)]
      refine Finset.prod_congr rfl ?_
      intro i hi
      simp [(Finset.mem_erase.mp hi).1]
    convert hd' using 1
    congr 1
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hlt : (r a).val < m
    · simp only [if_pos hlt]
      have hgfun :
          (fun i : Fin d =>
              (((r i).val : ℝ) + (Nat.cast (R := ℝ) (if i = a then (1 : ℕ) else 0))) / (m : ℝ)) =
            fun i : Fin d =>
              (r i).val / (m : ℝ) + (if i = a then (1 : ℝ) / (m : ℝ) else 0) := by
        funext i
        by_cases hi : i = a
        · simp [hi, add_div]
        · simp [hi]
      have hprod := hprod_eq (fun i : Fin d =>
        if (r i).val ≤ m then
          (Nat.choose m (r i).val : ℝ) * t i ^ (r i).val * (1 - t i) ^ (m - (r i).val)
        else 0)
      rw [hgfun, hprod]
      simp
    · simp [hlt]
  /- @proof-region region.target-node.session.f341d51f8ae32555 end -/

end Statlib.Imported

