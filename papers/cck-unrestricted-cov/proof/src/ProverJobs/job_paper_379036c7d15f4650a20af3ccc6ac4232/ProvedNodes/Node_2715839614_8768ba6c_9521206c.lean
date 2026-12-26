import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.ProvedNodes.Node_1772274266_9f61a296_0ae07701
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.ProvedNodes.Node_2513350256_b4141043_455ab2b9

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
theorem gaussian_trace_expansion_8768ba6c : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (u : Fin m → Support r) (hu : ∀ j : Fin m, ‖u j‖ = 1)
    (hli : LinearIndependent ℝ u)
    (G : Ω → Support r) (hG : Measurable G)
    (hLaw : Measure.map G P = standardLaw r),
    let F : (Fin m → ℝ) → ℝ := fun b => (standardLaw r).real (region u b 0)
    let F1 : Fin m → (Fin m → ℝ) → ℝ := fun j b =>
      deriv (fun t : ℝ => F (Function.update b j t)) (b j)
    let F2 : Fin m → Fin m → (Fin m → ℝ) → ℝ := fun j l b =>
      deriv (fun t : ℝ => F1 j (Function.update b l t)) (b l)
    let rho : Fin m → Fin m → ℝ := fun j l => Inner.inner ℝ (u j) (u l)
    ∀ b : Fin m → ℝ,
      traceDerivative P G u b =
        (∑ j : Fin m, (b j ^ 2 - 1) * F1 j b) -
        (∑ j : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m => j < l),
          (1 - rho j l) * (b j + b l) * F2 j l b) := by
  /- @proof-region region.target-node.session.8fe7fcdac4d94b16 begin -/
  intro Ω _ P _ m r hm hr u hu hli G hG hLaw F F1 F2 rho b
  classical
  obtain ⟨hF, _, hdiag, hmix⟩ := gaussian_boundary_calculus_9f61a296 m r hm hr u hu hli
  have hC : ContDiff ℝ 2 F := hF
  have hD (a : Fin m → ℝ) (j : Fin m) :
      F2 j j a = -(a j) * F1 j a -
        ∑ l ∈ Finset.univ.erase j, rho j l * F2 j l a := (hdiag a j).2.2
  have hS (a : Fin m → ℝ) (j l : Fin m) (h : j ≠ l) : F2 j l a = F2 l j a :=
    (hmix a j l h).2.2
  have hTrace (a : Fin m → ℝ) : traceIntegral P G u a = -(∑ j, a j * F1 j a) :=
    gaussian_weighted_region_scaling_b4141043 P m r u G hm hr hG hLaw
      (hC.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)) a
  let e (j : Fin m) : Fin m → ℝ := fun k => if k = j then 1 else 0
  have hUpdate (a : Fin m → ℝ) (j : Fin m) (t : ℝ) :
      Function.update a j t = a + (t - a j) • e j := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [e]
    · simp [e, Function.update_of_ne hk, hk]
  have hU (a : Fin m → ℝ) (j : Fin m) :
      HasDerivAt (fun t : ℝ => Function.update a j t) (e j) (a j) := by
    simp only [hUpdate]
    simpa using ((((hasDerivAt_id (a j)).sub_const (a j)).smul_const (e j)).const_add a)
  have hF1 (j : Fin m) : F1 j = fun a => fderiv ℝ F a (e j) := by
    funext a
    have hd := (hC.differentiable (by decide) a).hasFDerivAt
    rw [← Function.update_eq_self j a] at hd
    have hc := hd.comp_hasDerivAt (a j) (hU a j)
    rw [Function.update_eq_self] at hc
    exact hc.deriv
  have hC1 (j : Fin m) : ContDiff ℝ 1 (F1 j) := by
    rw [hF1]
    exact (hC.fderiv_right (by decide)).clm_apply contDiff_const
  have hRow (j : Fin m) : (∑ l, F2 j l b) =
      -(b j) * F1 j b + ∑ l ∈ Finset.univ.erase j, (1 - rho j l) * F2 j l b := by
    rw [← Finset.sum_erase_add Finset.univ (fun l => F2 j l b) (Finset.mem_univ j), hD,
      show (∑ l ∈ Finset.univ.erase j, (1 - rho j l) * F2 j l b) =
        (∑ l ∈ Finset.univ.erase j, F2 j l b) -
          ∑ l ∈ Finset.univ.erase j, rho j l * F2 j l b by
        simp only [sub_mul, one_mul, Finset.sum_sub_distrib]]
    ring
  have hFD (j l : Fin m) :
      HasDerivAt (fun t : ℝ => F1 j (Function.update b l t)) (F2 j l b) (b l) := by
    have hd := ((hC1 j).differentiable (by decide) (Function.update b l (b l))).hasFDerivAt
    have hc := hd.comp_hasDerivAt (b l) (hU b l)
    exact hc.differentiableAt.hasDerivAt
  have hTerm (j l : Fin m) :
      HasDerivAt (fun t : ℝ => Function.update b l t j * F1 j (Function.update b l t))
        ((if l = j then F1 j b else 0) + b j * F2 j l b) (b l) := by
    by_cases h : l = j
    · subst j
      simpa [Function.update_eq_self] using (hasDerivAt_id (b l)).fun_mul (hFD l l)
    · simpa [h, Function.update_of_ne (Ne.symm h)] using
        (hasDerivAt_const (b l) (b j)).fun_mul (hFD j l)
  have hCoord (l : Fin m) :
      deriv (fun t : ℝ => traceIntegral P G u (Function.update b l t)) (b l) =
        -(F1 l b + ∑ j, b j * F2 j l b) := by
    simp only [hTrace]
    have hd := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hTerm j l)).fun_neg
    rw [hd.deriv, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  let W (j l : Fin m) := (1 - rho j l) * F2 j l b
  have hW (j l : Fin m) (h : j ≠ l) : W j l = W l j := by
    dsimp [W, rho]
    rw [real_inner_comm (u l) (u j), hS b j l h]
  have hSplit (j : Fin m) :
      (∑ l ∈ Finset.univ.erase j, b j * W j l) =
        (∑ l ∈ Finset.univ.filter (fun l => j < l), b j * W j l) +
        (∑ l ∈ Finset.univ.filter (fun l => l < j), b j * W j l) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j) (fun l => j < l)]
    congr 1 <;> apply Finset.sum_congr _ (fun _ _ => rfl) <;> ext l <;>
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and] <;>
      exact (by omega)
  have hLower :
      (∑ j, ∑ l ∈ Finset.univ.filter (fun l => l < j), b j * W j l) =
        ∑ j, ∑ l ∈ Finset.univ.filter (fun l => j < l), b l * W j l := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    by_cases hjl : j < l
    · simp [hjl, hW j l (ne_of_lt hjl)]
    · simp [hjl]
  have hPair :
      (∑ j, ∑ l ∈ Finset.univ.erase j, b j * W j l) =
        ∑ j, ∑ l ∈ Finset.univ.filter (fun l => j < l), (b j + b l) * W j l := by
    simp only [hSplit, Finset.sum_add_distrib, hLower, add_mul]
  calc
    traceDerivative P G u b = -(∑ j, F1 j b) - ∑ l, ∑ j, b j * F2 j l b := by
      simp only [traceDerivative, hCoord, Finset.sum_neg_distrib, Finset.sum_add_distrib]
      ring
    _ = ∑ j, (-F1 j b - b j * (∑ l, F2 j l b)) := by
      rw [Finset.sum_comm (f := fun l j : Fin m => b j * F2 j l b)]
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
    _ = (∑ j, (b j ^ 2 - 1) * F1 j b) -
          ∑ j, ∑ l ∈ Finset.univ.erase j, b j * W j l := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hRow]
      change -F1 j b - b j * (-(b j) * F1 j b + ∑ l ∈ Finset.univ.erase j, W j l) = _
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      rw [hPair]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      dsimp [W]
      ring
  /- @proof-region region.target-node.session.8fe7fcdac4d94b16 end -/

end

end Statlib.Imported

