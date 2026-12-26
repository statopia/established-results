import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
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
universe u v

set_option autoImplicit false in
theorem balanced_variance_partition_b7dfb253 : ∀ (n d : ℕ) (L a : ℝ) (v : Fin n → Fin d → ℝ)
    (hd : 1 ≤ d) (hL : 1 ≤ L) (ha : 0 ≤ a)
    (hlog : Real.log (d : ℝ) ≤ L) (hsmall : a * L ≤ (1 : ℝ) / 100)
    (hentry : ∀ (i : Fin n) (j : Fin d), 0 ≤ v i j ∧ v i j ≤ a)
    (hcol : ∀ j : Fin d, (∑ i : Fin n, v i j) = 1),
    ∃ I : Finset (Fin n), ∀ j : Fin d,
      (1 : ℝ) / 3 ≤ (∑ i ∈ I, v i j) ∧
        (∑ i ∈ I, v i j) ≤ (2 : ℝ) / 3 := by
  /- @proof-region region.target-node.session.5f07a03c8ed68873 begin -/
  classical
  intro n d L a v hd hL ha hlog hsmall hentry hcol
  let S (σ : Fin n → Bool) (j : Fin d) : ℝ :=
    ∑ i, (if σ i then (1 : ℝ) else -1) * v i j
  have hsq (j : Fin d) : (∑ i, v i j ^ 2) ≤ a := by
    calc
      (∑ i, v i j ^ 2) ≤ ∑ i, a * v i j := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [mul_nonneg (hentry i j).1 (sub_nonneg.mpr (hentry i j).2)]
      _ = a := by rw [← Finset.mul_sum, hcol, mul_one]
  have hb : (Finset.univ : Finset Bool) = {true, false} := by
    ext b
    cases b <;> decide
  have hmgf (j : Fin d) (c : ℝ) :
      (∑ σ : Fin n → Bool, Real.exp (c * S σ j)) ≤
        (2 : ℝ)^n * Real.exp (c ^ 2 * a / 2) := by
    let g (i : Fin n) (b : Bool) : ℝ :=
      Real.exp (c * ((if b then (1 : ℝ) else -1) * v i j))
    have hfactor (i : Fin n) : (∑ b, g i b) = 2 * Real.cosh (c * v i j) := by
      rw [hb, Real.cosh_eq]
      simp [g] <;> ring
    calc
      (∑ σ : Fin n → Bool, Real.exp (c * S σ j)) = ∑ σ : Fin n → Bool, ∏ i, g i (σ i) := by
        apply Finset.sum_congr rfl
        intro σ _
        dsimp only [S]
        rw [Finset.mul_sum, Real.exp_sum]
      _ = ∏ i, ∑ b, g i b := by
        simpa only [Fintype.piFinset_univ] using Finset.sum_prod_piFinset Finset.univ g
      _ = (2 : ℝ)^n * ∏ i, Real.cosh (c * v i j) := by
        simp only [hfactor, Finset.prod_mul_distrib, Finset.prod_const]
        simp
      _ ≤ (2 : ℝ)^n * Real.exp (c ^ 2 * a / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          (∏ i, Real.cosh (c * v i j)) ≤ ∏ i, Real.exp ((c * v i j)^2 / 2) := by
            apply Finset.prod_le_prod
            · intro i _
              rw [Real.cosh_eq]
              positivity
            · intro i _
              exact Real.cosh_le_exp_half_sq _
          _ = Real.exp (∑ i, (c * v i j)^2 / 2) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (c ^ 2 * a / 2) := by
            have heq : (∑ i, (c * v i j)^2 / 2) = (c^2 / 2) * ∑ i, v i j ^ 2 := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
            rw [heq]
            apply Real.exp_le_exp.mpr
            calc
              (c^2 / 2) * (∑ i, v i j ^ 2) ≤ (c^2 / 2) * a :=
                mul_le_mul_of_nonneg_left (hsq j) (by positivity)
              _ = c^2 * a / 2 := by ring
  let θ : ℝ := 12 * L
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθa : θ^2 * a / 2 ≤ L := by
    dsimp [θ]
    nlinarith [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ L by linarith)]
  have hnegθa : (-θ)^2 * a / 2 ≤ L := by nlinarith [hθa]
  have hcount : (2 : ℝ) * (d : ℝ) ≤ Real.exp (2 * L) := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have h2 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    rw [← Real.exp_log (show 0 < (2 : ℝ) * d by positivity)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by norm_num) hdR.ne']
    linarith
  let P (σ : Fin n → Bool) : ℝ :=
    ∑ j, (Real.exp (θ * S σ j) + Real.exp (-θ * S σ j))
  have hP : (∑ σ, P σ) ≤ (2 : ℝ)^n * Real.exp (3 * L) := by
    calc
      (∑ σ, P σ) = ∑ j, ((∑ σ, Real.exp (θ * S σ j)) + ∑ σ, Real.exp (-θ * S σ j)) := by
        dsimp [P]
        rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib]
      _ ≤ ∑ _j : Fin d, ((2 : ℝ)^n * Real.exp L + (2 : ℝ)^n * Real.exp L) := by
        apply Finset.sum_le_sum
        intro j _
        exact add_le_add
          ((hmgf j θ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hθa) (by positivity)))
          ((hmgf j (-θ)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnegθa) (by positivity)))
      _ = (2 : ℝ)^n * ((2 * (d : ℝ)) * Real.exp L) := by
        simp [Finset.sum_const, nsmul_eq_mul] <;> ring
      _ ≤ (2 : ℝ)^n * Real.exp (3 * L) := by
        rw [show 3 * L = 2 * L + L by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcount (by positivity)) (by positivity)
  have hex : ∃ σ, P σ < Real.exp (4 * L) := by
    by_contra! hn
    have hlo : (2 : ℝ)^n * Real.exp (4 * L) ≤ ∑ σ, P σ := by
      calc
        (2 : ℝ)^n * Real.exp (4 * L) = ∑ _σ : Fin n → Bool, Real.exp (4 * L) := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_bool]
        _ ≤ ∑ σ, P σ := Finset.sum_le_sum (fun σ _ => hn σ)
    have hstrict : (2 : ℝ)^n * Real.exp (3 * L) < (2 : ℝ)^n * Real.exp (4 * L) := by
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by positivity)
    exact (not_lt_of_ge (hlo.trans hP)) hstrict
  obtain ⟨σ, hσ⟩ := hex
  refine ⟨Finset.univ.filter (fun i => σ i = true), fun j => ?_⟩
  have hj : Real.exp (θ * S σ j) + Real.exp (-θ * S σ j) ≤ P σ := by
    exact Finset.single_le_sum
      (f := fun k : Fin d => Real.exp (θ * S σ k) + Real.exp (-θ * S σ k))
      (fun k _ => by positivity) (Finset.mem_univ j)
  have hup : θ * S σ j < 4 * L := by
    apply Real.exp_lt_exp.mp
    linarith [Real.exp_pos (-θ * S σ j)]
  have hlo : -θ * S σ j < 4 * L := by
    apply Real.exp_lt_exp.mp
    linarith [Real.exp_pos (θ * S σ j)]
  have hcut : 4 * L = θ * (1 / 3) := by dsimp [θ]; ring
  rw [hcut] at hup hlo
  have hup' : S σ j < (1 : ℝ) / 3 := by
    by_contra! hh
    exact (not_le_of_gt hup) (mul_le_mul_of_nonneg_left hh hθ.le)
  have hlo' : -S σ j < (1 : ℝ) / 3 := by
    by_contra! hh
    have h := mul_le_mul_of_nonneg_left hh hθ.le
    linarith only [h, hlo]
  have hshare : S σ j = 2 * (∑ i ∈ Finset.univ.filter (fun i => σ i = true), v i j) - 1 := by
    dsimp only [S]
    rw [Finset.sum_filter, Finset.mul_sum]
    calc
      _ = (∑ i, 2 * (if σ i = true then v i j else 0)) - ∑ i, v i j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        cases h : σ i <;> simp [h] <;> ring
      _ = _ := by rw [hcol j]
  rw [hshare] at hup' hlo'
  constructor <;> linarith
  /- @proof-region region.target-node.session.5f07a03c8ed68873 end -/

end Statlib.Imported

