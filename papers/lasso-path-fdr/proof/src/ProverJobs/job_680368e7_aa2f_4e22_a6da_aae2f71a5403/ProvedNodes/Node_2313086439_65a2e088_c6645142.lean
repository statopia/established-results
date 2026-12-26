import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem lasso_kkt_perturbation_bounds_65a2e088 : ∀ (n p : ℕ) (X : LassoDesign n p) (fitPath : LassoPath n p)
    (hKKT : ∀ (u : LassoVec n) (t : ℝ), 0 < t → ∀ j : Fin p,
      let b := fitPath.fit X u t
      let r : LassoVec n := u - Matrix.mulVec X b
      let g : ℝ := Matrix.mulVec (Matrix.transpose X) r j / t
      |g| ≤ 1 ∧ (j ∈ lassoSupport b → g = Real.sign (b j)))
    (y y' : LassoVec n) (ell lam B : ℝ) (hEll : 0 < ell) (hLam : 0 < lam)
    (hPerturb :
      let E := fun v : LassoVec n => Real.sqrt (∑ i : Fin n, (v i) ^ 2)
      E (y - y') + 2 * |lam - ell| * E y' / ell ≤ B),
    let E := fun v : LassoVec n => Real.sqrt (∑ i : Fin n, (v i) ^ 2)
    let b := fitPath.fit X y ell
    let b' := fitPath.fit X y' lam
    let r : LassoVec n := y - Matrix.mulVec X b
    let r' : LassoVec n := y' - Matrix.mulVec X b'
    E (r - r') ≤ B ∧ E (Matrix.mulVec X (b - b')) ≤ B := by
  /- @proof-region region.target-node.session.42f2aea1a26233ab begin -/
  intro n p X fitPath hKKT y y' ell lam B hEll hLam hPerturb
  let E : LassoVec n → ℝ := fun v => Real.sqrt (∑ i : Fin n, (v i) ^ 2)
  let R : LassoVec n → ℝ → LassoVec n := fun u t => u - Matrix.mulVec X (fitPath.fit X u t)
  let C : ℝ → LassoVec n → Prop := fun t v => ∀ j, |Matrix.mulVec X.transpose v j| ≤ t
  let V : ℝ → LassoVec n → LassoVec n → Prop := fun t u r =>
    C t r ∧ ∀ v, C t v → dotProduct (u - r) (v - r) ≤ 0
  have hVI (u : LassoVec n) (t : ℝ) (ht : 0 < t) : V t u (R u t) := by
    let b := fitPath.fit X u t
    let r := R u t
    have hk (j : Fin p) : |Matrix.mulVec X.transpose r j / t| ≤ 1 ∧
        (j ∈ lassoSupport b → Matrix.mulVec X.transpose r j / t = Real.sign (b j)) :=
      hKKT u t ht j
    refine ⟨?_, ?_⟩
    · intro j
      have hj := (hk j).1
      rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, one_mul] at hj
      exact hj
    · intro v hv
      change dotProduct (u - r) (v - r) ≤ 0
      have hur : u - r = Matrix.mulVec X b := by
        change u - (u - Matrix.mulVec X b) = Matrix.mulVec X b
        abel
      have htrans : Matrix.vecMul (v - r) X = Matrix.mulVec X.transpose (v - r) := by
        simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose X.transpose (v - r)
      rw [hur, dotProduct_comm, Matrix.dotProduct_mulVec, htrans, Matrix.mulVec_sub]
      unfold dotProduct
      apply Finset.sum_nonpos
      intro j _
      change (Matrix.mulVec X.transpose v j - Matrix.mulVec X.transpose r j) * b j ≤ 0
      by_cases hj : b j = 0
      · simp [hj]
      have hsupp : j ∈ lassoSupport b := by simp [lassoSupport, hj]
      have hs := (div_eq_iff (ne_of_gt ht)).mp ((hk j).2 hsupp)
      have hvc := abs_le.mp (hv j)
      rcases lt_or_gt_of_ne hj with hn | hp
      · rw [Real.sign_of_neg hn] at hs
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hvc.1]) hn.le
      · rw [Real.sign_of_pos hp] at hs
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hvc.2]) hp.le
  have hcontract (t : ℝ) (u v r s : LassoVec n) (hr : V t u r) (hs : V t v s) :
      E (r - s) ≤ E (u - v) ∧ E ((u - r) - (v - s)) ≤ E (u - v) := by
    let a : LassoVec n := r - s
    let b : LassoVec n := (u - r) - (v - s)
    have h₁ := hr.2 s hs.1
    have h₂ := hs.2 r hr.1
    have hcross : 0 ≤ dotProduct b a := by
      dsimp only [a, b]
      rw [sub_dotProduct]
      rw [dotProduct_sub] at h₁ ⊢
      linarith
    have hab : u - v = a + b := by
      dsimp only [a, b]
      abel
    have hsq : ∑ i : Fin n, ((a + b) i) ^ 2 =
        (∑ i : Fin n, (a i) ^ 2) + (∑ i : Fin n, (b i) ^ 2) + dotProduct b a + dotProduct b a := by
      unfold dotProduct
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change (a i + b i) ^ 2 = a i ^ 2 + b i ^ 2 + b i * a i + b i * a i
      ring
    have ha : 0 ≤ ∑ i : Fin n, (a i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
    have hb : 0 ≤ ∑ i : Fin n, (b i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (b i))
    change E a ≤ E (u - v) ∧ E b ≤ E (u - v)
    rw [hab]
    constructor <;> apply Real.sqrt_le_sqrt <;> rw [hsq] <;> linarith
  let e : LassoVec n ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have hE (u : LassoVec n) : E u = ‖e u‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [e, PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, E]
  have hEadd (u v : LassoVec n) : E (u + v) ≤ E u + E v := by
    simp only [hE, map_add]
    exact norm_add_le _ _
  have hEsmul (c : ℝ) (u : LassoVec n) : E (c • u) = |c| * E u := by
    simp only [hE, map_smul, norm_smul, Real.norm_eq_abs]
  have hCsmul (c t : ℝ) (hc : 0 < c) (v : LassoVec n) (hv : C t v) : C (c * t) (c • v) := by
    intro j
    change |Matrix.mulVec X.transpose (c • v) j| ≤ c * t
    rw [Matrix.mulVec_smul]
    change |c * Matrix.mulVec X.transpose v j| ≤ c * t
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hv j) hc.le
  have hVsmul (c t : ℝ) (hc : 0 < c) (u r : LassoVec n) (h : V t u r) :
      V (c * t) (c • u) (c • r) := by
    refine ⟨hCsmul c t hc r h.1, ?_⟩
    intro v hv
    let w : LassoVec n := c⁻¹ • v
    have hw : C t w := by
      have h' := hCsmul c⁻¹ (c * t) (inv_pos.mpr hc) v hv
      rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), one_mul] at h'
    have hvw : c • w = v := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul]
    change dotProduct (c • u - c • r) (v - c • r) ≤ 0
    rw [← hvw, ← smul_sub, ← smul_sub, smul_dotProduct, dotProduct_smul]
    change c * (c * dotProduct (u - r) (w - r)) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (mul_nonpos_of_nonneg_of_nonpos hc.le (h.2 w hw))
  have hzero : V ell 0 0 := by
    refine ⟨?_, ?_⟩
    · intro j
      change |Matrix.mulVec X.transpose 0 j| ≤ ell
      rw [Matrix.mulVec_zero]
      change |(0 : ℝ)| ≤ ell
      rw [abs_zero]
      exact hEll.le
    · intro v _
      change dotProduct ((0 : LassoVec n) - 0) (v - 0) ≤ 0
      simp
  have hsize : E (R y' ell) ≤ E y' ∧ E (y' - R y' ell) ≤ E y' := by
    simpa only [sub_zero, zero_sub, neg_zero] using
      hcontract ell y' 0 (R y' ell) 0 (hVI y' ell hEll) hzero
  have hm := hcontract ell y y' (R y ell) (R y' ell) (hVI y ell hEll) (hVI y' ell hEll)
  have hscaled := hcontract (lam * ell) (lam • y') (ell • y')
    (lam • R y' ell) (ell • R y' lam)
    (hVsmul lam ell hLam y' (R y' ell) (hVI y' ell hEll))
    (by simpa only [mul_comm ell lam] using hVsmul ell lam hEll y' (R y' lam) (hVI y' lam hLam))
  rw [← sub_smul, hEsmul, ← smul_sub, ← smul_sub] at hscaled
  have hpen (a b : LassoVec n) (ha : E a ≤ E y')
      (hab : E (lam • a - ell • b) ≤ |lam - ell| * E y') :
      E (a - b) ≤ 2 * |lam - ell| * E y' / ell := by
    apply (le_div_iff₀ hEll).mpr
    have hsplit : ell • (a - b) = (lam • a - ell • b) + (ell - lam) • a := by
      rw [smul_sub, sub_smul]
      abel
    calc
      E (a - b) * ell = E (ell • (a - b)) := by rw [hEsmul, abs_of_pos hEll, mul_comm]
      _ ≤ E (lam • a - ell • b) + E ((ell - lam) • a) := by rw [hsplit]; exact hEadd _ _
      _ ≤ 2 * |lam - ell| * E y' := by
        rw [hEsmul, abs_sub_comm ell lam]
        have hz := mul_le_mul_of_nonneg_left ha (abs_nonneg (lam - ell))
        linarith only [hab, hz]
  have hjoin (a b c : LassoVec n) (hab : E (a - b) ≤ E (y - y'))
      (hbc : E (b - c) ≤ 2 * |lam - ell| * E y' / ell) : E (a - c) ≤ B := by
    have heq : a - c = (a - b) + (b - c) := by abel
    calc
      E (a - c) ≤ E (a - b) + E (b - c) := by rw [heq]; exact hEadd _ _
      _ ≤ E (y - y') + 2 * |lam - ell| * E y' / ell := by linarith only [hab, hbc]
      _ ≤ B := hPerturb
  change E (R y ell - R y' lam) ≤ B ∧
    E (Matrix.mulVec X (fitPath.fit X y ell - fitPath.fit X y' lam)) ≤ B
  refine ⟨hjoin _ _ _ hm.1 (hpen _ _ hsize.1 hscaled.1), ?_⟩
  rw [Matrix.mulVec_sub]
  have hfit (u : LassoVec n) (t : ℝ) : Matrix.mulVec X (fitPath.fit X u t) = u - R u t := by
    dsimp only [R]
    abel
  rw [hfit, hfit]
  exact hjoin _ _ _ hm.2 (hpen _ _ hsize.2 hscaled.2)
  /- @proof-region region.target-node.session.42f2aea1a26233ab end -/

end

end Statlib.Imported

