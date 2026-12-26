import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base

namespace PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1
open Proposition1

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1

set_option autoImplicit false in
theorem smoother_bounded_derivatives_2b3d8d77 : ∀ (p r : ℕ)
    (Gamma : Matrix (Fin p) (Fin r) ℝ) (a : Fin (p + p) → ℝ)
    (h : ℝ) (hh : 0 < h),
    let F : Support r → ℝ := smoother Gamma a h
    ContDiff ℝ 4 F ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 4 →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Support r, ‖iteratedFDeriv ℝ k F x‖ ≤ B) := by
  /- @proof-region region.target-node.session.c6e24f7e9b295d5a begin -/
  intro p r Gamma a h hh
  classical
  let I := Option (Fin (p + p))
  let R : Fin (p + p) → Support r →L[ℝ] ℝ := fun j =>
    ∑ k : Fin r, signedNormal Gamma j k • EuclideanSpace.proj k
  let L : I → Support r →L[ℝ] ℝ := fun j => j.elim 0 (fun i => h⁻¹ • R i)
  let c : I → ℝ := fun j => j.elim 0 (fun i => a i / h)
  let b : I → Support r → ℝ := fun j x => L j x - c j
  let e : I → Support r → ℝ := fun j x => Real.exp (b j x)
  let s : Support r → ℝ := fun x => ∑ j : I, e j x
  let w : I → Support r → ℝ := fun j x => e j x / s x
  have epos (j : I) (x : Support r) : 0 < e j x := Real.exp_pos _
  have ele (j : I) (x : Support r) : e j x ≤ s x := by
    exact Finset.single_le_sum (fun i _ => (epos i x).le) (Finset.mem_univ j)
  have spos (x : Support r) : 0 < s x := (epos none x).trans_le (ele none x)
  have esmooth (j : I) : ContDiff ℝ ⊤ (e j) :=
    ((L j).contDiff.sub contDiff_const).exp
  have ssmooth : ContDiff ℝ ⊤ s := by
    change ContDiff ℝ ⊤ (fun x => ∑ j : I, e j x)
    fun_prop (disch := assumption)
  have wsmooth (j : I) : ContDiff ℝ ⊤ (w j) :=
    (esmooth j).div ssmooth (fun x => (spos x).ne')
  have weq : w none = smoother Gamma a h := by
    funext x
    have en : e none x = 1 := by simp [e, b, L, c]
    have ee (j : Fin (p + p)) : e (some j) x =
        Real.exp (((∑ k : Fin r, signedNormal Gamma j k *
          EuclideanSpace.equiv (Fin r) ℝ x k) - a j) / h) := by
      simp [e, b, L, c, R, Finset.sum_apply, div_eq_mul_inv]
      congr 1
      ring
    change e none x / (∑ j : Option (Fin (p + p)), e j x) = smoother Gamma a h x
    rw [Fintype.sum_option, en]
    simp only [ee, one_div, smoother]
  have ederiv (j : I) (x : Support r) :
      HasFDerivAt (e j) (e j x • L j) x :=
    ((L j).hasFDerivAt.sub_const (c j)).exp
  have sderiv (x : Support r) : HasFDerivAt s (∑ j : I, e j x • L j) x := by
    have hsum : s = ∑ j : I, e j := by
      funext y
      simp only [s, Finset.sum_apply]
    rw [hsum]
    exact HasFDerivAt.sum (fun j _ => ederiv j x)
  have wmul (j : I) (x : Support r) : w j x * s x = e j x :=
    div_mul_cancel₀ _ (spos x).ne'
  have wderiv (j : I) : fderiv ℝ (w j) =
      fun x => w j x • (L j - ∑ i : I, w i x • L i) := by
    funext x
    have hw := ((wsmooth j).differentiable (by simp) x).hasFDerivAt
    have he : (fun y => w j y * s y) = e j := funext (wmul j)
    have hd := (hw.fun_mul (sderiv x)).fderiv
    rw [he, (ederiv j x).fderiv] at hd
    have hs : s x • (∑ i : I, w i x • L i) = ∑ i : I, e i x • L i := by
      simp_rw [Finset.smul_sum, smul_smul, mul_comm (s x), wmul]
    rw [← hs] at hd
    ext v
    have hv := congrArg (fun A : Support r →L[ℝ] ℝ => A v) hd
    change e j x * L j v = w j x * (s x * (∑ i : I, w i x • L i) v) +
      s x * (fderiv ℝ (w j) x) v at hv
    change (fderiv ℝ (w j) x) v = w j x * (L j v - (∑ i : I, w i x • L i) v)
    apply (mul_right_inj' (spos x).ne').mp
    rw [← wmul j x] at hv
    linear_combination -hv
  let V := Support r →L[ℝ] ℝ
  have normSucc (f : Support r → ℝ) (n : ℕ) (x : Support r) :
      ‖iteratedFDeriv ℝ (n + 1) f x‖ = ‖iteratedFDeriv ℝ n (fderiv ℝ f) x‖ := by
    rw [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ n (Support r) ℝ).symm.norm_map _
  have normConst (v : V) (m : ℕ) (x : Support r) :
      ‖iteratedFDeriv ℝ m (fun _ : Support r => v) x‖ ≤ ‖v‖ := by
    cases m with
    | zero => rw [norm_iteratedFDeriv_zero]
    | succ m => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact norm_nonneg _
  have smulBound (f : Support r → ℝ) (g : Support r → V)
      (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (m : ℕ) (A B : ℝ)
      (hA : 0 ≤ A) (hA' : ∀ l ≤ m, ∀ x, ‖iteratedFDeriv ℝ l f x‖ ≤ A)
      (hB' : ∀ l ≤ m, ∀ x, ‖iteratedFDeriv ℝ l g x‖ ≤ B) (x : Support r) :
      ‖iteratedFDeriv ℝ m (fun y => f y • g y) x‖ ≤ (2 : ℝ) ^ m * A * B := by
    have hc : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    rw [← hc, Finset.sum_mul, Finset.sum_mul]
    apply (norm_iteratedFDeriv_smul_le hf hg x le_top).trans
    apply Finset.sum_le_sum
    intro i hi
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hA' i him x) (by positivity))
      (hB' (m - i) (Nat.sub_le m i) x) (norm_nonneg _) (mul_nonneg (by positivity) hA)
  have subBound (f g : Support r → V) (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
      (m : ℕ) (x : Support r) :
      ‖iteratedFDeriv ℝ m (fun y => f y - g y) x‖ ≤
        ‖iteratedFDeriv ℝ m f x‖ + ‖iteratedFDeriv ℝ m g x‖ := by
    have he : (fun y => f y - g y) = f + -g := by
      funext y
      exact sub_eq_add_neg _ _
    have hn : ContDiff ℝ (m : WithTop ℕ∞) (-g) := (show ContDiff ℝ ⊤ (-g) from hg.neg).of_le le_top
    rw [he, iteratedFDeriv_add (hf.of_le le_top) hn, iteratedFDeriv_neg]
    change ‖iteratedFDeriv ℝ m f x + -iteratedFDeriv ℝ m g x‖ ≤ _
    simpa only [sub_eq_add_neg] using norm_sub_le (iteratedFDeriv ℝ m f x) (iteratedFDeriv ℝ m g x)
  let t : I → Support r → V := fun i x => w i x • L i
  let u : Support r → V := fun x => ∑ i : I, t i x
  have tsmooth (i : I) : ContDiff ℝ ⊤ (t i) := (wsmooth i).smul contDiff_const
  have usmooth : ContDiff ℝ ⊤ u := by
    change ContDiff ℝ ⊤ (fun x => ∑ i : I, t i x)
    fun_prop (disch := assumption)
  have allBound (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ j : I, ∀ m ≤ n, ∀ x : Support r, ‖iteratedFDeriv ℝ m (w j) x‖ ≤ B := by
    induction n with
    | zero =>
      refine ⟨1, zero_le_one, ?_⟩
      intro j m hm x
      have hm0 : m = 0 := by omega
      subst m
      rw [norm_iteratedFDeriv_zero]
      change ‖e j x / s x‖ ≤ 1
      rw [Real.norm_of_nonneg (div_nonneg (epos j x).le (spos x).le)]
      exact (div_le_one (spos x)).2 (ele j x)
    | succ n ih =>
      obtain ⟨B, hB, hder⟩ := ih
      let T : I → ℝ := fun i => (2 : ℝ) ^ n * B * ‖L i‖
      let U : ℝ := ∑ i : I, T i
      have hT (i : I) : 0 ≤ T i := by dsimp [T]; positivity
      have hU : 0 ≤ U := Finset.sum_nonneg (fun i _ => hT i)
      have ht (i : I) (m : ℕ) (hm : m ≤ n) (x : Support r) :
          ‖iteratedFDeriv ℝ m (t i) x‖ ≤ T i := by
        change ‖iteratedFDeriv ℝ m (fun y => w i y • L i) x‖ ≤ _
        apply (smulBound (w i) (fun _ => L i) (wsmooth i) contDiff_const m B ‖L i‖ hB
          (fun l hl => hder i l (hl.trans hm)) (fun l _ => normConst (L i) l) x).trans
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) hB) (norm_nonneg _)
      have hu (m : ℕ) (hm : m ≤ n) (x : Support r) : ‖iteratedFDeriv ℝ m u x‖ ≤ U := by
        change ‖iteratedFDeriv ℝ m (fun y => ∑ i : I, t i y) x‖ ≤ _
        rw [iteratedFDeriv_sum (fun i _ => (tsmooth i).of_le le_top), Finset.sum_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ht i m hm x))
      let C : I → ℝ := fun j => (2 : ℝ) ^ n * B * (‖L j‖ + U)
      have hC (j : I) : 0 ≤ C j := by dsimp [C]; positivity
      have hsum : 0 ≤ ∑ j : I, C j := Finset.sum_nonneg (fun j _ => hC j)
      refine ⟨B + ∑ j : I, C j, add_nonneg hB hsum, ?_⟩
      intro j m hm x
      by_cases hm' : m ≤ n
      · exact (hder j m hm' x).trans (le_add_of_nonneg_right hsum)
      have heq : m = n + 1 := by omega
      subst m
      rw [normSucc, wderiv j]
      have hg : ContDiff ℝ ⊤ (fun y => L j - u y) := contDiff_const.sub usmooth
      have hg' (l : ℕ) (hl : l ≤ n) (y : Support r) :
          ‖iteratedFDeriv ℝ l (fun z => L j - u z) y‖ ≤ ‖L j‖ + U :=
        (subBound (fun _ => L j) u contDiff_const usmooth l y).trans
          (add_le_add (normConst (L j) l y) (hu l hl y))
      have hj : ‖iteratedFDeriv ℝ n (fun y => w j y • (L j - u y)) x‖ ≤ C j :=
        smulBound (w j) (fun y => L j - u y) (wsmooth j) hg n B (‖L j‖ + U) hB
          (hder j) hg' x
      exact hj.trans ((Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left hB))
  change ContDiff ℝ 4 (smoother Gamma a h) ∧ _
  rw [← weq]
  refine ⟨(wsmooth none).of_le le_top, ?_⟩
  intro k _ hk
  obtain ⟨B, hB, hder⟩ := allBound 4
  exact ⟨B, hB, hder none k hk⟩
  /- @proof-region region.target-node.session.c6e24f7e9b295d5a end -/

end

end Statlib.Imported

