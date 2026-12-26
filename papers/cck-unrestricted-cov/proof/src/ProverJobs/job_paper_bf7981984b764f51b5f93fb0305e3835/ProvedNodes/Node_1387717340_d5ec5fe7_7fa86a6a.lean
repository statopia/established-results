import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base

namespace PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix
open LogisticMatrix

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix

set_option autoImplicit false in
theorem finite_small_isotropic_summands_d5ec5fe7 : ∀ (D : ℕ) (delta : ℝ) (hD : 1 ≤ D) (hdelta : 0 < delta),
    ∃ (n : ℕ) (mu : Measure (Fin n → Bool)) (zeta : Fin n → (Fin n → Bool) → Support D),
      1 ≤ n ∧ IsProbabilityMeasure mu ∧
      (∀ i : Fin n, Measurable (zeta i)) ∧
      iIndepFun zeta mu ∧
      (∀ i : Fin n, MemLp (zeta i) 2 mu) ∧
      (∀ i : Fin n, (∫ eps : Fin n → Bool, zeta i eps ∂mu) = 0) ∧
      (∀ q s : Fin D,
        (∑ i : Fin n, ∫ eps : Fin n → Bool,
          let z := EuclideanSpace.equiv (Fin D) ℝ (zeta i eps)
          z q * z s ∂mu) = (1 : Matrix (Fin D) (Fin D) ℝ) q s) ∧
      (∀ (i : Fin n) (eps : Fin n → Bool), ‖zeta i eps‖ ≤ delta) := by
  /- @proof-region region.target-node.session.db8146fad3394fb0 begin -/
  classical
  intro D delta hD hdelta
  obtain ⟨M, hM⟩ := exists_nat_gt (max (1 : ℝ) delta⁻¹)
  have hMpos : (0 : ℝ) < M := lt_trans (by norm_num) (lt_of_le_of_lt (le_max_left _ _) hM)
  have hMnat : 0 < M := by exact_mod_cast hMpos
  let N := M * M
  let n := D * N
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.mul_pos hD (Nat.mul_pos hMnat hMnat))
  let a : ℝ := (M : ℝ)⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr hMpos.le
  have had : a ≤ delta := by
    change (M : ℝ)⁻¹ ≤ delta
    calc
      (M : ℝ)⁻¹ ≤ (delta⁻¹)⁻¹ := by
        gcongr
        exact (lt_of_le_of_lt (le_max_right _ _) hM).le
      _ = delta := inv_inv delta
  have hNa : (N : ℝ) * (a * a) = 1 := by
    dsimp [N, a]
    push_cast
    field_simp
  let e : Fin D × Fin N ≃ Fin n := finProdFinEquiv
  let b (i : Fin n) := (e.symm i).1
  let rho := (PMF.uniformOfFintype Bool).toMeasure
  letI (i : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => rho) i) := by
    change IsProbabilityMeasure (PMF.uniformOfFintype Bool).toMeasure
    infer_instance
  let mu : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n => rho)
  let g (i : Fin n) (t : Bool) : Support D := EuclideanSpace.single (b i) (if t then a else -a)
  let zeta (i : Fin n) (eps : Fin n → Bool) := g i (eps i)
  have hg (i : Fin n) : Measurable (g i) := by fun_prop
  have heval (i : Fin n) : Measurable (fun eps : Fin n → Bool => eps i) := by fun_prop
  have hz (i : Fin n) : Measurable (zeta i) := (hg i).comp (heval i)
  have hprob : IsProbabilityMeasure mu := by dsimp [mu]; infer_instance
  letI : IsProbabilityMeasure mu := hprob
  have hind : iIndepFun (fun (i : Fin n) (eps : Fin n → Bool) => eps i) mu := by
    exact iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hmap (i : Fin n) : Measure.map (fun eps : Fin n → Bool => eps i) mu = rho := by
    simpa only [mu, IsProbabilityMeasure.measure_univ, Finset.prod_const_one, one_smul]
      using Measure.pi_map_eval (fun _ : Fin n => rho) i
  have hmean (i : Fin n) : (∫ eps, zeta i eps ∂mu) = 0 := by
    have hf : AEStronglyMeasurable (g i) (Measure.map (fun eps : Fin n → Bool => eps i) mu) :=
      (hg i).aestronglyMeasurable
    change (∫ eps, g i (eps i) ∂mu) = 0
    rw [← integral_map (heval i).aemeasurable hf, hmap i]
    dsimp [rho]
    rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, g]
    ext j
    change _ * (EuclideanSpace.single (b i) a).ofLp j +
      _ * (EuclideanSpace.single (b i) (-a)).ofLp j = (0 : ℝ)
    simp only [EuclideanSpace.single_apply]
    split <;> ring
  have hcoord (i : Fin n) (eps : Fin n → Bool) (q : Fin D) :
      EuclideanSpace.equiv (Fin D) ℝ (zeta i eps) q =
        if q = b i then (if eps i then a else -a) else 0 := by
    exact EuclideanSpace.single_apply _ _ _
  have hmoment (i : Fin n) (q s : Fin D) :
      (∫ eps, let z := EuclideanSpace.equiv (Fin D) ℝ (zeta i eps)
        z q * z s ∂mu) = if q = b i then (if s = b i then a * a else 0) else 0 := by
    have hpoint (eps : Fin n → Bool) :
        (let z := EuclideanSpace.equiv (Fin D) ℝ (zeta i eps); z q * z s) =
          if q = b i then (if s = b i then a * a else 0) else 0 := by
      dsimp only
      rw [hcoord, hcoord]
      by_cases hq : q = b i <;> by_cases hs : s = b i <;> cases eps i <;> simp [hq, hs]
    calc
      (∫ eps, let z := EuclideanSpace.equiv (Fin D) ℝ (zeta i eps); z q * z s ∂mu) =
          ∫ _ : Fin n → Bool, (if q = b i then (if s = b i then a * a else 0) else 0) ∂mu := by
        exact congrArg (fun f : (Fin n → Bool) → ℝ => ∫ eps, f eps ∂mu) (funext hpoint)
      _ = _ := by simp
  have hbound (i : Fin n) (eps : Fin n → Bool) : ‖zeta i eps‖ ≤ delta := by
    change ‖EuclideanSpace.single (b i) (if eps i then a else -a)‖ ≤ delta
    rw [EuclideanSpace.norm_single]
    cases eps i <;> simpa [Real.norm_eq_abs, abs_of_nonneg ha] using had
  refine ⟨n, mu, zeta, hn, hprob, hz, hind.comp g hg, ?_, hmean, ?_, hbound⟩
  · intro i
    exact MemLp.of_bound (hz i).aestronglyMeasurable delta (Filter.Eventually.of_forall (hbound i))
  · intro q s
    simp only [hmoment, Matrix.one_apply]
    rw [← e.sum_comp (fun i => if q = b i then (if s = b i then a * a else 0) else 0),
      Fintype.sum_prod_type]
    simp only [b, Equiv.symm_apply_apply]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases h : q = s
    · subst s
      simp only [ite_true]
      have hterm (j : Fin D) :
          (N : ℝ) * (if q = j then (if q = j then a * a else 0) else 0) =
            if q = j then (N : ℝ) * (a * a) else 0 := by
        split <;> simp_all
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true, hNa]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : q = j
      · have hs : s ≠ j := fun hs => h (hj.trans hs.symm)
        simp [hj, hs]
      · simp [hj]
  /- @proof-region region.target-node.session.db8146fad3394fb0 end -/

end

end Statlib.Imported

