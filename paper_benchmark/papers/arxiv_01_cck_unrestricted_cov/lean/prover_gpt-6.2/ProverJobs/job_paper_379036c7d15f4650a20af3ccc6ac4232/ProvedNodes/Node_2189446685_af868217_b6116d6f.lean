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
theorem has_f_deriv_at_of_continuous_update_partials_af868217 : ∀ {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → ℝ) (d : I → (I → ℝ) → ℝ)
    (hd_cont : ∀ i : I, Continuous (d i))
    (hd : ∀ (x : I → ℝ) (i : I),
      HasDerivAt (fun t : ℝ => f (Function.update x i t)) (d i x) (x i)),
    let L : (I → ℝ) → ((I → ℝ) →L[ℝ] ℝ) := fun x =>
      ∑ i : I, d i x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
    (∀ x : I → ℝ, HasFDerivAt f (L x) x) ∧ Continuous L ∧ ContDiff ℝ 1 f := by
  /- @proof-region region.target-node.session.42e19151ad737010 begin -/
  intro I _ _ f d hd_cont hd L
  have hL_apply (x h : I → ℝ) : L x h = ∑ i : I, d i x * h i := by
    simp [L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hL_cont : Continuous L := by
    change Continuous (fun x => ∑ i : I, d i x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i)
    apply continuous_finset_sum
    intro i _
    exact (hd_cont i).smul continuous_const
  have hF (x : I → ℝ) : HasFDerivAt f (L x) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let c : ℝ := ε / ((Fintype.card I : ℝ) + 1)
    have hc : 0 < c := by dsimp [c]; positivity
    have hnear (s : Finset I) : ∀ᶠ y in nhds x, ∀ i ∈ s, ‖d i y - d i x‖ < c := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        have hi' : ∀ᶠ y in nhds x, ‖d i y - d i x‖ < c := by
          obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hd_cont i).continuousAt c hc
          refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, ?_⟩
          intro y hy
          simpa only [dist_eq_norm] using h hy
        filter_upwards [hi', ih] with y hy hs j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hy
        · exact hs j hj
    obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.mp (hnear Finset.univ)
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨δ, hδ, ?_⟩
    intro h hh
    have hhδ : ‖h‖ < δ := by simpa [dist_eq_norm] using hh
    let z (s : Finset I) (i : I) : ℝ := if i ∈ s then x i + h i else x i
    have hstep (s : Finset I) (i : I) (hi : i ∉ s) :
        ‖f (z (insert i s)) - f (z s) - d i x * h i‖ ≤ c * ‖h‖ := by
      let a (t : ℝ) : ℝ := x i + t * h i
      let w (t : ℝ) : I → ℝ := Function.update (z s) i (a t)
      let p (t : ℝ) : ℝ := f (w t)
      have hp (t : ℝ) : HasDerivAt p (d i (w t) * h i) t := by
        have ha : HasDerivAt a (h i) t := by
          simpa [a, id] using (((hasDerivAt_id t).mul_const (h i)).const_add (x i))
        have hout : HasDerivAt (fun u : ℝ => f (Function.update (z s) i u)) (d i (w t)) (a t) := by
          simpa only [w, Function.update_idem, Function.update_self] using hd (w t) i
        exact hout.comp t ha
      have hw0 : w 0 = z s := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [w, a, z, hi]
        · simp [w, Function.update_of_ne hj]
      have hw1 : w 1 = z (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [w, a, z]
        · simp [w, Function.update_of_ne hj, z, hj]
      obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope p (fun t => d i (w t) * h i)
        (a := 0) (b := 1) zero_lt_one
        (fun t _ => (hp t).continuousAt.continuousWithinAt) (fun t _ => hp t)
      have he : d i (w t) * h i = f (z (insert i s)) - f (z s) := by
        simpa [p, hw0, hw1] using heq
      have hdist : ‖w t - x‖ ≤ ‖h‖ := by
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg h)).mpr
        intro j
        change ‖w t j - x j‖ ≤ ‖h‖
        by_cases hj : j = i
        · subst j
          have ht' : ‖t‖ ≤ 1 := by
            simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1.le] using ht.2.le
          simp only [w, Function.update_self, a, add_sub_cancel_left, norm_mul]
          calc
            ‖t‖ * ‖h i‖ ≤ 1 * ‖h i‖ := mul_le_mul_of_nonneg_right ht' (norm_nonneg _)
            _ ≤ ‖h‖ := by simpa using norm_le_pi_norm h i
        · by_cases hs : j ∈ s
          · simpa [w, Function.update_of_ne hj, z, hs] using norm_le_pi_norm h j
          · simp [w, Function.update_of_ne hj, z, hs]
      have hdi : ‖d i (w t) - d i x‖ < c :=
        hclose (by rw [dist_eq_norm]; exact hdist.trans_lt hhδ) i (Finset.mem_univ i)
      rw [← he, ← sub_mul, norm_mul]
      exact mul_le_mul hdi.le (norm_le_pi_norm h i) (norm_nonneg _) hc.le
    have hsum (s : Finset I) :
        ‖f (z s) - f x - ∑ i ∈ s, d i x * h i‖ ≤ (s.card : ℝ) * (c * ‖h‖) := by
      induction s using Finset.induction_on with
      | empty =>
        have hz : z ∅ = x := by ext j; simp [z]
        simp [hz]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        calc
          _ = ‖(f (z (insert i s)) - f (z s) - d i x * h i) +
                (f (z s) - f x - ∑ j ∈ s, d j x * h j)‖ := by congr 1 <;> ring
          _ ≤ _ := (norm_add_le _ _).trans (by
            simpa only [add_mul, one_mul, add_comm (c * ‖h‖)] using add_le_add (hstep s i hi) ih)
    have hz : z Finset.univ = x + h := by ext j; simp [z]
    rw [hL_apply, ← hz]
    refine (hsum Finset.univ).trans ?_
    rw [Finset.card_univ, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
    dsimp [c]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hF, hL_cont, contDiff_one_iff_fderiv.mpr ⟨fun x => (hF x).differentiableAt, ?_⟩⟩
  have hEq : fderiv ℝ f = L := funext fun x => (hF x).fderiv
  rwa [hEq]
  /- @proof-region region.target-node.session.42e19151ad737010 end -/

end

end Statlib.Imported

