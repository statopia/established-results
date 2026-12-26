import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ExternalNodes.Node_4fbe5d1e9fb54847b292

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9

open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem proposition1_smoother_fourth_bounded_da70c52a : ∀ (p r : ℕ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
    (a : Fin (p + p) → ℝ) (h : ℝ) (hh : 0 < h),
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ y : PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.Support r,
        ‖iteratedFDeriv ℝ 4
          (PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.smoother Gamma a h) y‖ ≤ K := by
  /- @proof-region region.target-node.session.979c6cc384357428 begin -/
  intro p r Gamma a h hh
  let E := PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.Support r
  let J := Option (Fin (p + p))
  let L : J → E →L[ℝ] ℝ := fun j => j.elim 0 fun i =>
    ∑ k : Fin r, (h⁻¹ * PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.signedNormal Gamma i k) • EuclideanSpace.proj k
  let b : J → ℝ := fun j => j.elim 0 fun i => a i / h
  let U : J → E → ℝ := fun j y => Real.exp (L j y - b j)
  let H : E → ℝ := fun y => ∑ j, U j y
  let W : J → E → ℝ := fun j y => U j y / H y
  have hUpos (j : J) (y : E) : 0 < U j y := Real.exp_pos _
  have hHpos (y : E) : 0 < H y := by
    exact Finset.sum_pos (fun j _ => hUpos j y) ⟨none, Finset.mem_univ _⟩
  have hW (j : J) (y : E) : ‖W j y‖ ≤ 1 := by
    have hu : U j y ≤ H y :=
      Finset.single_le_sum (fun k _ => (hUpos k y).le) (Finset.mem_univ j)
    rw [Real.norm_of_nonneg (div_nonneg (hUpos j y).le (hHpos y).le)]
    exact (div_le_iff₀ (hHpos y)).2 (by simpa using hu)
  have hDU (j : J) (y : E) : HasFDerivAt (U j) (U j y • L j) y :=
    ((L j).hasFDerivAt.sub_const (b j)).exp
  have hDU_sum (y : E) : HasFDerivAt H (∑ j, U j y • L j) y := by
    convert HasFDerivAt.sum (u := Finset.univ) (fun j _ => hDU j y) using 1
    ext z
    simp [H]
  have hUsmooth (j : J) : ContDiff ℝ ⊤ (U j) :=
    ((L j).contDiff.sub contDiff_const).exp
  have hWsmooth (j : J) : ContDiff ℝ ⊤ (W j) :=
    (hUsmooth j).div (ContDiff.sum fun k _ => hUsmooth k) (fun y => (hHpos y).ne')
  have hWH (j : J) (y : E) : W j y * H y = U j y :=
    div_mul_cancel₀ _ (hHpos y).ne'
  have hDW (j : J) (y : E) : fderiv ℝ (W j) y =
      W j y • L j - ∑ k, (W j y * W k y) • L k := by
    have hprod := ((hWsmooth j).differentiable (by simp) y).hasFDerivAt.fun_mul (hDU_sum y)
    rw [show (fun z => W j z * H z) = U j from funext (hWH j)] at hprod
    have he := hprod.fderiv.symm.trans (hDU j y).fderiv
    ext v
    have hev := congrArg (fun f : E →L[ℝ] ℝ => f v) he
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.sum_apply] at hev
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.sum_apply]
    have hs : H y * (∑ k, W j y * W k y * L k v) = W j y * (∑ k, U k y * L k v) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← hWH k y]
      ring
    apply mul_left_cancel₀ (hHpos y).ne'
    rw [mul_sub, hs, ← mul_assoc, mul_comm (H y) (W j y), hWH]
    linarith only [hev]
  have hF : W none = PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.smoother Gamma a h := by
    funext y
    change U none y / H y = _
    have hnone : U none y = 1 := by simp [U, L, b]
    have hsome (j : Fin (p + p)) : U (some j) y =
        Real.exp (((∑ k : Fin r, PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.signedNormal Gamma j k * EuclideanSpace.equiv (Fin r) ℝ y k) - a j) / h) := by
      dsimp only [U, L, b, Option.elim]
      congr 1
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      simp only [div_eq_mul_inv, sub_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      change (h⁻¹ * _) * EuclideanSpace.equiv (Fin r) ℝ y k = _
      ring
    have hsplit : H y = U none y + ∑ j : Fin (p + p), U (some j) y :=
      Fintype.sum_option (fun j : Option (Fin (p + p)) => U j y)
    simp only [hsplit, hnone, hsome, one_div,
      PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.smoother]
  let T (v : E →L[ℝ] ℝ) : ℝ →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hT (v : E →L[ℝ] ℝ) (c : ℝ) : T v c = c • v := rfl
  have hDfun (j : J) : fderiv ℝ (W j) =
      (T (L j) ∘ W j) + (fun y => ∑ k, (T (-L k) ∘ fun z => W j z * W k z) y) := by
    funext y
    rw [hDW]
    simp only [Pi.add_apply, Function.comp_apply, hT, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hLift (v : E →L[ℝ] ℝ) (f : E → ℝ) (hf : ContDiff ℝ ⊤ f)
      (n : ℕ) (y : E) : ‖iteratedFDeriv ℝ n (T v ∘ f) y‖ ≤
        ‖T v‖ * ‖iteratedFDeriv ℝ n f y‖ :=
    (T v).norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)
  have hBound (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ (j : J) (k : ℕ), k ≤ n → ∀ y : E, ‖iteratedFDeriv ℝ k (W j) y‖ ≤ K := by
    induction n with
    | zero =>
      refine ⟨1, zero_le_one, ?_⟩
      intro j k hk y
      have : k = 0 := by omega
      subst k
      simpa only [norm_iteratedFDeriv_zero] using hW j y
    | succ n ih =>
      obtain ⟨K, hK, hprev⟩ := ih
      let M : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * K * K
      have hM : 0 ≤ M := by
        dsimp only [M]
        exact Finset.sum_nonneg (fun _ _ => by positivity)
      have hMul (j k : J) (y : E) :
          ‖iteratedFDeriv ℝ n (fun z => W j z * W k z) y‖ ≤ M := by
        refine (norm_iteratedFDeriv_mul_le (hWsmooth j) (hWsmooth k) y (by simp : (n : WithTop ℕ∞) ≤ ⊤)).trans ?_
        apply Finset.sum_le_sum
        intro i hi
        have hin : i ≤ n := by
          have := Finset.mem_range.mp hi
          omega
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hprev j i hin y) (by positivity))
          (hprev k (n - i) (by omega) y) (norm_nonneg _) (by positivity)
      let P : ℝ := ∑ j, ‖T (L j)‖ * K
      let Q : ℝ := ∑ j, ‖T (-L j)‖ * M
      have hP : 0 ≤ P := Finset.sum_nonneg (fun _ _ => by positivity)
      have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => by positivity)
      refine ⟨K + P + Q, by positivity, ?_⟩
      intro j k hk y
      by_cases hkn : k ≤ n
      · exact (hprev j k hkn y).trans (by linarith)
      · have hk' : k = n + 1 := by omega
        subst k
        have hsumSmooth (i : J) : ContDiff ℝ ⊤
            (T (-L i) ∘ fun z => W j z * W i z) :=
          (T (-L i)).contDiff.comp ((hWsmooth j).mul (hWsmooth i))
        have hfirst : ‖iteratedFDeriv ℝ n (T (L j) ∘ W j) y‖ ≤ P := by
          calc
            _ ≤ ‖T (L j)‖ * ‖iteratedFDeriv ℝ n (W j) y‖ := hLift _ _ (hWsmooth j) n y
            _ ≤ ‖T (L j)‖ * K := mul_le_mul_of_nonneg_left (hprev j n le_rfl y) (norm_nonneg (T (L j)))
            _ ≤ P := Finset.single_le_sum (f := fun i : J => ‖T (L i)‖ * K)
              (fun i _ => by positivity) (Finset.mem_univ j)
        have hsum : ‖iteratedFDeriv ℝ n (fun z => ∑ i, (T (-L i) ∘ fun w => W j w * W i w) z) y‖ ≤ Q := by
          rw [iteratedFDeriv_sum (fun i _ => (hsumSmooth i).of_le (by simp))]
          simp only [Finset.sum_apply]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
          exact (hLift _ _ ((hWsmooth j).mul (hWsmooth i)) n y).trans
            (mul_le_mul_of_nonneg_left (hMul j i y) (norm_nonneg (T (-L i))))
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
          hDfun j, iteratedFDeriv_add
            (((T (L j)).contDiff.comp (hWsmooth j)).of_le (by simp))
            ((ContDiff.sum fun i _ => hsumSmooth i).of_le (by simp)), Pi.add_apply]
        refine (norm_add_le _ _).trans ((add_le_add hfirst hsum).trans ?_)
        linarith only [hK]
  obtain ⟨K, hK, hbound⟩ := hBound 4
  refine ⟨K, hK, fun y => ?_⟩
  rw [← hF]
  exact hbound none 4 le_rfl y
  /- @proof-region region.target-node.session.979c6cc384357428 end -/

end Statlib.Imported

