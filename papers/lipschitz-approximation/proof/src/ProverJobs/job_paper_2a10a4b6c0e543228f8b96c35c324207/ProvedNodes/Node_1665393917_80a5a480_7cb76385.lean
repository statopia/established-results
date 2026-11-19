import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator.ReluNet))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator.ReluNet
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1665393917_80a5a480 : ∀ (w0 : ℕ) {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) (b : m → ℝ) (Jset : Set (Finset n))
    (Dg : ℝ) (hDg : 1 ≤ Dg)
    (σ : m ≃ (Fin 1 ⊕ Fin w0)) (τ : n ≃ (Fin 1 ⊕ Fin w0))
    (hW : ∀ (i : m) (j : n),
      W i j = (match σ i, τ j with
        | Sum.inl _, Sum.inl _ => Dg
        | Sum.inl _, Sum.inr _ => 0
        | Sum.inr _, Sum.inl _ => 0
        | Sum.inr r, Sum.inr s => if r = s then 1 else 0)),
    ssnp W b Jset ≤ Dg := by
  /- @proof-region region.target-node.session.e7301852064e8d80 begin -/
  intro w0 m n _ _ _ _ W b Jset Dg hDg σ τ hW
  have hDg0 : (0 : ℝ) ≤ Dg := le_trans zero_le_one hDg
  unfold ssnp
  refine Real.sSup_le ?_ hDg0
  rintro r ⟨I, hI, J, hJ, rfl⟩
  classical
  set N : Matrix ↥I ↥J ℝ := W.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n) with hN
  set k : m → n := fun i => τ.symm (σ i) with hkdef
  have hkapp : ∀ i : m, k i = τ.symm (σ i) := fun i => by rw [hkdef]
  have hktau : ∀ i : m, τ (k i) = σ i := fun i => by
    rw [hkapp i]
    exact Equiv.apply_symm_apply τ (σ i)
  have hk_inj : ∀ i i' : m, k i = k i' → i = i' := by
    intro i i' h
    refine σ.injective ?_
    rw [← hktau i, ← hktau i', h]
  have hrow : ∀ (i : m) (j : n), W i j = if j = k i then W i (k i) else 0 := by
    intro i j
    by_cases h : j = k i
    · rw [if_pos h, h]
    · rw [if_neg h, hW i j]
      have hne : τ j ≠ σ i := by
        intro he
        apply h
        rw [hkapp i, ← he, Equiv.symm_apply_apply]
      cases hσ : σ i with
      | inl a =>
        cases hτ : τ j with
        | inl a' => exact absurd (by rw [hτ, hσ, Subsingleton.elim a' a]) hne
        | inr s => rfl
      | inr r =>
        cases hτ : τ j with
        | inl a' => rfl
        | inr s =>
          have hrs : ¬ (r = s) := fun he => hne (by rw [hτ, hσ, he])
          show (if r = s then (1 : ℝ) else 0) = 0
          rw [if_neg hrs]
  have hdiag : ∀ i : m, W i (k i) = Dg ∨ W i (k i) = 1 := by
    intro i
    rw [hW i (k i), hktau i]
    cases hσ : σ i with
    | inl a => exact Or.inl rfl
    | inr r =>
      refine Or.inr ?_
      show (if r = r then (1 : ℝ) else 0) = 1
      rw [if_pos rfl]
  have hdiagsq : ∀ i : m, (W i (k i)) ^ 2 ≤ Dg ^ 2 := by
    intro i
    rcases hdiag i with h | h
    · rw [h]
    · rw [h]
      nlinarith [hDg]
  have hIk : ∀ g : n → ℝ, (∀ j, 0 ≤ g j) → (∑ i : ↥I, g (k (i : m))) ≤ ∑ j : n, g j := by
    intro g hg
    have hinner : ∀ i : ↥I, (∑ j : n, (if k (i : m) = j then g j else 0)) = g (k (i : m)) := by
      intro i
      rw [Finset.sum_eq_single (k (i : m))]
      · rw [if_pos rfl]
      · intro j _ hj
        rw [if_neg]
        exact fun hc => hj hc.symm
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    have hstep : (∑ i : ↥I, g (k (i : m)))
        = ∑ i : ↥I, ∑ j : n, (if k (i : m) = j then g j else 0) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact (hinner i).symm
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_le_sum ?_
    intro j _
    by_cases hex : ∃ i : ↥I, k (i : m) = j
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · rw [if_pos hi₀]
      · intro i _ hi
        rw [if_neg]
        intro hc
        exact hi (Subtype.ext (hk_inj (i : m) (i₀ : m) (by rw [hc, hi₀])))
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · exact hg j
      · intro i _
        rw [if_neg]
        intro hc
        exact hex ⟨i, hc⟩
  have key : ∀ u : ↥J → ℝ,
      (∑ i : ↥I, ((N.mulVec u) i) ^ 2) ≤ Dg ^ 2 * (∑ j : ↥J, (u j) ^ 2) := by
    intro u
    set ut : n → ℝ := fun j => if h : j ∈ J then u ⟨j, h⟩ else 0 with hutdef
    have hut : ∀ j : n, ut j = if h : j ∈ J then u ⟨j, h⟩ else 0 := fun j => by rw [hutdef]
    have hut_mem : ∀ (j : n) (h : j ∈ J), ut j = u ⟨j, h⟩ := fun j h => by rw [hut j, dif_pos h]
    have hut_not : ∀ (j : n), j ∉ J → ut j = 0 := fun j h => by rw [hut j, dif_neg h]
    have hpoint : ∀ j : n, (ut j) ^ 2 = (if h : j ∈ J then (u ⟨j, h⟩) ^ 2 else 0) := by
      intro j
      rw [hut j]
      by_cases h : j ∈ J
      · rw [dif_pos h, dif_pos h]
      · rw [dif_neg h, dif_neg h]
        simp
    have hB : (∑ i : n, (if h : i ∈ J then (u ⟨i, h⟩) ^ 2 else 0)) = ∑ j : ↥J, (u j) ^ 2 := by
      have hinner : ∀ j : ↥J, (u j) ^ 2 = ∑ i : n, (if (j : n) = i then (u j) ^ 2 else 0) := by
        intro j
        rw [Finset.sum_eq_single (j : n)]
        · rw [if_pos rfl]
        · intro i _ hi
          rw [if_neg]
          exact fun hc => hi hc.symm
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      have hstep : (∑ j : ↥J, (u j) ^ 2)
          = ∑ j : ↥J, ∑ i : n, (if (j : n) = i then (u j) ^ 2 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        exact hinner j
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases h : i ∈ J
      · rw [dif_pos h, Finset.sum_eq_single (⟨i, h⟩ : ↥J)]
        · rw [if_pos rfl]
        · intro j _ hj
          rw [if_neg]
          intro hc
          exact hj (Subtype.ext hc)
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · rw [dif_neg h, Finset.sum_eq_zero]
        · intro j _
          rw [if_neg]
          intro hc
          exact h (hc ▸ j.2)
    have hmul : ∀ i : ↥I, (N.mulVec u) i = W (i : m) (k (i : m)) * ut (k (i : m)) := by
      intro i
      have hentry : ∀ j : ↥J, N i j * u j
          = if (j : n) = k (i : m) then W (i : m) (k (i : m)) * u j else 0 := by
        intro j
        have hNj : N i j = W (i : m) (j : n) := by
          rw [hN, Matrix.submatrix_apply]
        rw [hNj, hrow]
        split_ifs with hh
        · rfl
        · rw [zero_mul]
      change (∑ j : ↥J, N i j * u j) = W (i : m) (k (i : m)) * ut (k (i : m))
      rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hentry j)]
      by_cases hk : k (i : m) ∈ J
      · rw [Finset.sum_eq_single (⟨k (i : m), hk⟩ : ↥J)]
        · rw [if_pos (rfl : ((⟨k (i : m), hk⟩ : ↥J) : n) = k (i : m)),
              hut_mem (k (i : m)) hk]
        · intro j _ hj
          rw [if_neg]
          intro hcon
          exact hj (Subtype.ext hcon)
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · rw [Finset.sum_eq_zero]
        · rw [hut_not (k (i : m)) hk, mul_zero]
        · intro j _
          rw [if_neg]
          intro hcon
          exact hk (hcon ▸ j.2)
    have s1 : (∑ i : ↥I, ((N.mulVec u) i) ^ 2)
        = ∑ i : ↥I, (W (i : m) (k (i : m)) * ut (k (i : m))) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by rw [hmul i])
    have s2 : (∑ i : ↥I, (W (i : m) (k (i : m)) * ut (k (i : m))) ^ 2)
        ≤ ∑ i : ↥I, Dg ^ 2 * (ut (k (i : m))) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro i _
      have h1 : (W (i : m) (k (i : m))) ^ 2 ≤ Dg ^ 2 := hdiagsq (i : m)
      calc (W (i : m) (k (i : m)) * ut (k (i : m))) ^ 2
          = (W (i : m) (k (i : m))) ^ 2 * (ut (k (i : m))) ^ 2 := by ring
        _ ≤ Dg ^ 2 * (ut (k (i : m))) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have s3 : (∑ i : ↥I, Dg ^ 2 * (ut (k (i : m))) ^ 2)
        = Dg ^ 2 * ∑ i : ↥I, (ut (k (i : m))) ^ 2 := by
      rw [Finset.mul_sum]
    have s4 : (∑ i : ↥I, (ut (k (i : m))) ^ 2) ≤ ∑ j : n, (ut j) ^ 2 :=
      hIk (fun j => (ut j) ^ 2) (fun j => sq_nonneg _)
    have s5 : (∑ j : n, (ut j) ^ 2) = ∑ j : ↥J, (u j) ^ 2 := by
      rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hpoint j)]
      exact hB
    calc (∑ i : ↥I, ((N.mulVec u) i) ^ 2)
        = ∑ i : ↥I, (W (i : m) (k (i : m)) * ut (k (i : m))) ^ 2 := s1
      _ ≤ ∑ i : ↥I, Dg ^ 2 * (ut (k (i : m))) ^ 2 := s2
      _ = Dg ^ 2 * ∑ i : ↥I, (ut (k (i : m))) ^ 2 := s3
      _ ≤ Dg ^ 2 * ∑ j : n, (ut j) ^ 2 := mul_le_mul_of_nonneg_left s4 (sq_nonneg Dg)
      _ = Dg ^ 2 * ∑ j : ↥J, (u j) ^ 2 := by rw [s5]
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin N)) hDg0 ?_
  intro x
  show ‖(Matrix.toEuclideanLin N) x‖ ≤ Dg * ‖x‖
  rw [Matrix.toEuclideanLin_apply]
  have hL : ‖WithLp.toLp 2 (N.mulVec x.ofLp)‖
      = Real.sqrt (∑ i : ↥I, ((N.mulVec x.ofLp) i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← norm_pow, Real.norm_of_nonneg (sq_nonneg _)]
  have hR : ‖x‖ = Real.sqrt (∑ j : ↥J, ((x.ofLp) j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← norm_pow, Real.norm_of_nonneg (sq_nonneg _)]
  rw [hL, hR]
  rw [← Real.sqrt_sq hDg0, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Dg ^ 2)]
  refine Real.sqrt_le_sqrt ?_
  exact key x.ofLp
  /- @proof-region region.target-node.session.e7301852064e8d80 end -/

end

end Statlib.Imported

