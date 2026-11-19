import Lean
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Vocabulary
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Base

namespace PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Statlib.Imported
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_2362698737_9478d3da : (∀ {n : Type} [Fintype n] (v : n → ℝ), 0 ≤ l2Norm v) ∧
    (∀ {n n' : Type} [Fintype n] [Fintype n'] (v : n → ℝ) (e : n' ≃ n),
      l2Norm (fun i : n' => v (e i)) = l2Norm v) ∧
    (∀ {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ),
      BddAbove {r : ℝ | ∃ x : n → ℝ, l2Norm x ≤ 1 ∧ r = l2Norm (A.mulVec x)}) ∧
    (∀ {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ),
      l2Norm (A.mulVec x) ≤ matOpNorm A * l2Norm x) ∧
    (∀ {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
      (M : Matrix l m ℝ) (N : Matrix m n ℝ),
      matOpNorm (M * N) ≤ matOpNorm M * matOpNorm N) := by
  /- @proof-region region.target-node.session.7a6e78e6470800ca begin -/
  have l2_sq : ∀ {n : Type} [Fintype n] (v : n → ℝ), l2Norm v ^ 2 = ∑ i, v i ^ 2 := by
    intro n _ v
    rw [l2Norm, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (v i)))]
  have l2_nn : ∀ {n : Type} [Fintype n] (v : n → ℝ), 0 ≤ l2Norm v := by
    intro n _ v
    exact Real.sqrt_nonneg _
  have l2_smul : ∀ {n : Type} [Fintype n] (c : ℝ) (v : n → ℝ),
      l2Norm (c • v) = |c| * l2Norm v := by
    intro n _ c v
    have hsum : ∑ i, (c • v) i ^ 2 = c ^ 2 * ∑ i, v i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow])
    calc l2Norm (c • v) = Real.sqrt (c ^ 2 * ∑ i, v i ^ 2) := by simp only [l2Norm, hsum]
      _ = Real.sqrt (c ^ 2) * Real.sqrt (∑ i, v i ^ 2) :=
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ c ^ 2) (∑ i, v i ^ 2)
      _ = |c| * Real.sqrt (∑ i, v i ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ = |c| * l2Norm v := by simp only [l2Norm]
  have mv_smul : ∀ {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (c : ℝ) (x : n → ℝ),
      A.mulVec (c • x) = c • A.mulVec x := by
    intro m n _ _ A c x
    ext i
    show ∑ j : n, A i j * (c * x j) = c * ∑ j : n, A i j * x j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hbdd : ∀ {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ),
      BddAbove {r : ℝ | ∃ x : n → ℝ, l2Norm x ≤ 1 ∧ r = l2Norm (A.mulVec x)} := by
    intro m n _ _ A
    refine ⟨Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2), ?_⟩
    rintro r ⟨x, hx, rfl⟩
    have hxs : ∑ j : n, x j ^ 2 ≤ 1 := by
      have hsq := l2_sq x
      have hnn := l2_nn x
      have h2 : l2Norm x * l2Norm x ≤ 1 * 1 := mul_le_mul hx hx hnn zero_le_one
      linarith
    rw [l2Norm]
    apply Real.sqrt_le_sqrt
    calc ∑ i : m, (A.mulVec x) i ^ 2
        = ∑ i : m, (∑ j : n, A i j * x j) ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rfl
      _ ≤ ∑ i : m, ∑ j : n, A i j ^ 2 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hcs : (∑ j : n, A i j * x j) ^ 2
              ≤ (∑ j : n, A i j ^ 2) * (∑ j : n, x j ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x
          have hA : (0 : ℝ) ≤ ∑ j : n, A i j ^ 2 :=
            Finset.sum_nonneg (fun j _ => sq_nonneg _)
          have hPS : (∑ j : n, A i j ^ 2) * (∑ j : n, x j ^ 2)
              ≤ (∑ j : n, A i j ^ 2) * 1 := mul_le_mul_of_nonneg_left hxs hA
          linarith
  have mulVec_mul : ∀ {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
      (M : Matrix l m ℝ) (N : Matrix m n ℝ) (x : n → ℝ),
      (M * N).mulVec x = M.mulVec (N.mulVec x) := by
    intro l m n _ _ _ M N x
    ext i
    show ∑ j : n, (∑ k : m, M i k * N k j) * x j
        = ∑ k : m, M i k * ∑ j : n, N k j * x j
    calc ∑ j : n, (∑ k : m, M i k * N k j) * x j
        = ∑ j : n, ∑ k : m, (M i k * N k j) * x j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_mul]
      _ = ∑ k : m, ∑ j : n, (M i k * N k j) * x j := Finset.sum_comm
      _ = ∑ k : m, ∑ j : n, M i k * (N k j * x j) := by
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
          ring
      _ = ∑ k : m, M i k * ∑ j : n, N k j * x j := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
  have hop : ∀ {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ),
      l2Norm (A.mulVec x) ≤ matOpNorm A * l2Norm x := by
    intro m n _ _ A x
    by_cases hx0 : l2Norm x = 0
    · have hxzero : x = 0 := by
        funext i
        have hsum : ∑ j : n, x j ^ 2 = 0 := by
          have h := l2_sq x
          rw [hx0] at h
          simpa using h.symm
        have hin : ∀ j ∈ (Finset.univ : Finset n), (0 : ℝ) ≤ x j ^ 2 :=
          fun j _ => sq_nonneg _
        have hi : x i ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hin).1 hsum i (Finset.mem_univ i)
        have hi2 : x i * x i = 0 := by simpa [pow_two] using hi
        exact mul_self_eq_zero.1 hi2
      rw [hxzero]
      have hmv0 : A.mulVec (0 : n → ℝ) = 0 := by
        ext i
        show ∑ j : n, A i j * 0 = 0
        simp
      rw [hmv0]
      simp [l2Norm]
    · have hxpos : 0 < l2Norm x := lt_of_le_of_ne (l2_nn x) (Ne.symm hx0)
      have hinv : 0 < (l2Norm x)⁻¹ := inv_pos.2 hxpos
      set c : ℝ := (l2Norm x)⁻¹ with hc
      have hcx : c * l2Norm x = 1 := by
        rw [hc]
        exact inv_mul_cancel₀ hx0
      have hcx' : l2Norm x * c = 1 := by rw [mul_comm, hcx]
      have hyle : l2Norm (c • x) ≤ 1 := by
        rw [l2_smul, abs_of_pos (by rw [hc]; exact hinv), hcx]
      have hmem : l2Norm (A.mulVec (c • x)) ∈
          {r : ℝ | ∃ y : n → ℝ, l2Norm y ≤ 1 ∧ r = l2Norm (A.mulVec y)} :=
        ⟨c • x, hyle, rfl⟩
      have hb : l2Norm (A.mulVec (c • x)) ≤ matOpNorm A := le_csSup (hbdd A) hmem
      rw [mv_smul A c x, l2_smul, abs_of_pos (by rw [hc]; exact hinv)] at hb
      have hstep : l2Norm x * (c * l2Norm (A.mulVec x)) ≤ l2Norm x * matOpNorm A :=
        mul_le_mul_of_nonneg_left hb (le_of_lt hxpos)
      rw [← mul_assoc, hcx', one_mul] at hstep
      rw [mul_comm (l2Norm x) (matOpNorm A)] at hstep
      exact hstep
  have hop_nn : ∀ {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ),
      0 ≤ matOpNorm A := by
    intro m n _ _ A
    show 0 ≤ sSup {r : ℝ | ∃ x : n → ℝ, l2Norm x ≤ 1 ∧ r = l2Norm (A.mulVec x)}
    refine Real.sSup_nonneg ?_
    rintro r ⟨x, _, rfl⟩
    exact l2_nn _
  refine ⟨l2_nn, ?_, hbdd, hop, ?_⟩
  · intro n n' _ _ v e
    unfold l2Norm
    congr 1
    exact Equiv.sum_comp e (fun i => v i ^ 2)
  · intro l m n _ _ _ M N
    show sSup {r : ℝ | ∃ x : n → ℝ, l2Norm x ≤ 1 ∧ r = l2Norm ((M * N).mulVec x)}
      ≤ matOpNorm M * matOpNorm N
    refine Real.sSup_le ?_ (mul_nonneg (hop_nn M) (hop_nn N))
    rintro r ⟨x, hx, rfl⟩
    rw [mulVec_mul M N x]
    calc l2Norm (M.mulVec (N.mulVec x))
        ≤ matOpNorm M * l2Norm (N.mulVec x) := hop M (N.mulVec x)
      _ ≤ matOpNorm M * (matOpNorm N * l2Norm x) :=
          mul_le_mul_of_nonneg_left (hop N x) (hop_nn M)
      _ = matOpNorm M * matOpNorm N * l2Norm x := by ring
      _ ≤ matOpNorm M * matOpNorm N * 1 :=
          mul_le_mul_of_nonneg_left hx (mul_nonneg (hop_nn M) (hop_nn N))
      _ = matOpNorm M * matOpNorm N := by ring
  /- @proof-region region.target-node.session.7a6e78e6470800ca end -/

end Statlib.Imported

