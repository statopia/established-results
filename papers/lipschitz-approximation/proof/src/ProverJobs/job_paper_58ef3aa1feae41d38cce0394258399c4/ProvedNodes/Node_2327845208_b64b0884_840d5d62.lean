import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1697061030_a59862ca_637fbfda
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3274047771_a3b24dd4_d6574bc6
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4100876486_05c1a2da_355a4c76

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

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
theorem statopia_math_node_2327845208_b64b0884 : ∀ (N d : ℕ) (Theta0 Theta : SSNN)
    (al mu : ℕ → ℝ) (halpos : ∀ k : ℕ, k ≤ d → 0 < al k)
    (hmupos : ∀ k : ℕ, k ≤ d → 0 < mu k)
    (phi : ∀ k : ℕ, k ≤ d + 1 → (Fin (Theta.dim k) ≃ Fin (Theta0.dim k) ⊕ Fin N))
    (hwt : ∀ (k : ℕ) (hk : k ≤ d) (hk1 : k + 1 ≤ d + 1)
      (i : Fin (Theta.dim (k + 1))) (q : Fin (Theta.dim k)),
      Theta.weight k i q =
        (match phi (k + 1) hk1 i, phi k (Nat.le_trans hk (Nat.le_succ d)) q with
          | Sum.inl a, Sum.inl c => al k * Theta0.weight k a c
          | Sum.inr b, Sum.inr g => if b = g then mu k else 0
          | _, _ => 0))
    (j : ℕ) (hj : j ≤ d) (I : Finset (Fin (Theta.dim (j + 1))))
    (J : Finset (Fin (Theta.dim j))),
    submatrixNorm (Theta.weight j) I J ≤
      max (al j * submatrixNorm (Theta0.weight j)
        (Finset.univ.filter (fun a : Fin (Theta0.dim (j + 1)) =>
          (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a) ∈ I))
        (Finset.univ.filter (fun c : Fin (Theta0.dim j) =>
          (phi j (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c) ∈ J))) (mu j) := by
  /- @proof-region region.target-node.session.01a0057c230b55e0 begin -/
  intro N d Theta0 Theta al mu halpos hmupos phi hwt j hj I J
  set e : Fin (Theta.dim (j + 1)) ≃ (Fin (Theta0.dim (j + 1)) ⊕ Fin N) :=
    phi (j + 1) (Nat.succ_le_succ hj) with he
  set f : Fin (Theta.dim j) ≃ (Fin (Theta0.dim j) ⊕ Fin N) :=
    phi j (Nat.le_trans hj (Nat.le_succ d)) with hf
  set Iin : Finset (Fin (Theta0.dim (j + 1))) :=
    Finset.univ.filter (fun a => e.symm (Sum.inl a) ∈ I) with hIin
  set Jin : Finset (Fin (Theta0.dim j)) :=
    Finset.univ.filter (fun c => f.symm (Sum.inl c) ∈ J) with hJin
  have pad_norm : ∀ (p r : ℕ) (W : Matrix (Fin p) (Fin r) ℝ) (I : Finset (Fin p))
      (J : Finset (Fin r)),
      matOpNorm (fun i q => if i ∈ I ∧ q ∈ J then W i q else (0 : ℝ)) = submatrixNorm W I J := by
    intro p r W I J
    exact statopia_math_node_4100876486_05c1a2da p r W I J
  have reindex_norm : ∀ {m n m' n' : Type} [Fintype m] [Fintype n] [DecidableEq n]
      [Fintype m'] [Fintype n'] [DecidableEq n'] (ee : m' ≃ m) (ff : n' ≃ n)
      (A : Matrix m n ℝ), matOpNorm (A.submatrix ee ff) = matOpNorm A := by
    intro m n m' n' _ _ _ _ _ _ ee ff A
    have h := statopia_math_node_3274047771_a3b24dd4 m n m' n' ee.symm ff.symm A
    rw [← h]
    congr 1
  have bd_norm : ∀ {m₁ m₂ n₁ n₂ : Type} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
      [DecidableEq n₁] [DecidableEq n₂] (A : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ),
      matOpNorm (Matrix.fromBlocks A 0 0 C) ≤ max (matOpNorm A) (matOpNorm C) := by
    intro m₁ m₂ n₁ n₂ _ _ _ _ _ _ A C
    have hsum : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α ⊕ β → ℝ),
        ∑ s : α ⊕ β, f s = ∑ a : α, f (Sum.inl a) + ∑ b : β, f (Sum.inr b) := by
      intro α β _ _ f
      exact Fintype.sum_sum_type f
    have hM0 : 0 ≤ max (matOpNorm A) (matOpNorm C) :=
      le_trans (norm_nonneg (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)))
        (le_max_left _ _)
    have hsq_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := by
      intro a b ha hb hab
      by_contra hcon
      push_neg at hcon
      have hp : 0 < (a - b) * (a + b) := by
        have h1 : 0 < a - b := by linarith
        have h2 : 0 < a + b := by linarith
        exact mul_pos h1 h2
      have h3 : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      rw [h3] at hp
      linarith
    have hTA : ∀ y : EuclideanSpace ℝ n₁,
        ‖(Matrix.toEuclideanLin A) y‖ ≤ matOpNorm A * ‖y‖ :=
      (ContinuousLinearMap.opNorm_le_iff
        (f := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))
        (M := matOpNorm A) (norm_nonneg _)).mp le_rfl
    have hTC : ∀ y : EuclideanSpace ℝ n₂,
        ‖(Matrix.toEuclideanLin C) y‖ ≤ matOpNorm C * ‖y‖ :=
      (ContinuousLinearMap.opNorm_le_iff
        (f := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin C))
        (M := matOpNorm C) (norm_nonneg _)).mp le_rfl
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 (fun x => ?_)
    set y₁ : EuclideanSpace ℝ n₁ := WithLp.toLp 2 (x.ofLp ∘ Sum.inl) with hy₁def
    set y₂ : EuclideanSpace ℝ n₂ := WithLp.toLp 2 (x.ofLp ∘ Sum.inr) with hy₂def
    show ‖(Matrix.toEuclideanLin (Matrix.fromBlocks A 0 0 C)) x‖
        ≤ max (matOpNorm A) (matOpNorm C) * ‖x‖
    set z : EuclideanSpace ℝ (m₁ ⊕ m₂) :=
      (Matrix.toEuclideanLin (Matrix.fromBlocks A 0 0 C)) x with hz
    have hy₁ : y₁.ofLp = x.ofLp ∘ Sum.inl := by
      rw [hy₁def]
    have hy₂ : y₂.ofLp = x.ofLp ∘ Sum.inr := by
      rw [hy₂def]
    have hval : z.ofLp
        = Sum.elim (A.mulVec (x.ofLp ∘ Sum.inl)) (C.mulVec (x.ofLp ∘ Sum.inr)) := by
      rw [hz, Matrix.ofLp_toEuclideanLin_apply, Matrix.fromBlocks_mulVec]
      simp
    have hsplitL : ‖z‖ ^ 2
        = ‖(Matrix.toEuclideanLin A) y₁‖ ^ 2 + ‖(Matrix.toEuclideanLin C) y₂‖ ^ 2 := by
      conv_lhs => rw [EuclideanSpace.norm_sq_eq]
      rw [hsum (fun s => ‖z.ofLp s‖ ^ 2), hval,
        EuclideanSpace.norm_sq_eq (x := (Matrix.toEuclideanLin A) y₁),
        EuclideanSpace.norm_sq_eq (x := (Matrix.toEuclideanLin C) y₂)]
      simp [Matrix.ofLp_toEuclideanLin_apply, hy₁, hy₂]
    have hx : ‖x‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq (x := x), hsum (fun s => ‖x.ofLp s‖ ^ 2),
        EuclideanSpace.norm_sq_eq (x := y₁), EuclideanSpace.norm_sq_eq (x := y₂)]
      have e1 : ∀ a : n₁, ‖y₁.ofLp a‖ ^ 2 = ‖x.ofLp (Sum.inl a)‖ ^ 2 := by
        intro a
        rw [hy₁, Function.comp_apply]
      have e2 : ∀ b : n₂, ‖y₂.ofLp b‖ ^ 2 = ‖x.ofLp (Sum.inr b)‖ ^ 2 := by
        intro b
        rw [hy₂, Function.comp_apply]
      simp only [e1, e2]
    have hb1 : ‖(Matrix.toEuclideanLin A) y₁‖ ^ 2
        ≤ (max (matOpNorm A) (matOpNorm C)) ^ 2 * ‖y₁‖ ^ 2 := by
      calc ‖(Matrix.toEuclideanLin A) y₁‖ ^ 2
          ≤ (matOpNorm A * ‖y₁‖) ^ 2 := by
            rw [pow_two, pow_two]
            exact mul_le_mul (hTA y₁) (hTA y₁) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (matOpNorm A) ^ 2 * ‖y₁‖ ^ 2 := mul_pow _ _ _
        _ ≤ (max (matOpNorm A) (matOpNorm C)) ^ 2 * ‖y₁‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hA' : matOpNorm A ≤ max (matOpNorm A) (matOpNorm C) := le_max_left _ _
            have hmA : (0 : ℝ) ≤ matOpNorm A := norm_nonneg _
            rw [pow_two, pow_two]
            exact mul_le_mul hA' hA' hmA (le_trans hmA hA')
    have hb2 : ‖(Matrix.toEuclideanLin C) y₂‖ ^ 2
        ≤ (max (matOpNorm A) (matOpNorm C)) ^ 2 * ‖y₂‖ ^ 2 := by
      calc ‖(Matrix.toEuclideanLin C) y₂‖ ^ 2
          ≤ (matOpNorm C * ‖y₂‖) ^ 2 := by
            rw [pow_two, pow_two]
            exact mul_le_mul (hTC y₂) (hTC y₂) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (matOpNorm C) ^ 2 * ‖y₂‖ ^ 2 := mul_pow _ _ _
        _ ≤ (max (matOpNorm A) (matOpNorm C)) ^ 2 * ‖y₂‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hC' : matOpNorm C ≤ max (matOpNorm A) (matOpNorm C) := le_max_right _ _
            have hmC : (0 : ℝ) ≤ matOpNorm C := norm_nonneg _
            rw [pow_two, pow_two]
            exact mul_le_mul hC' hC' hmC (le_trans hmC hC')
    have hbound : ‖z‖ ^ 2 ≤ (max (matOpNorm A) (matOpNorm C) * ‖x‖) ^ 2 := by
      rw [hsplitL]
      calc ‖(Matrix.toEuclideanLin A) y₁‖ ^ 2 + ‖(Matrix.toEuclideanLin C) y₂‖ ^ 2
          ≤ (max (matOpNorm A) (matOpNorm C)) ^ 2 * ‖y₁‖ ^ 2
            + (max (matOpNorm A) (matOpNorm C)) ^ 2 * ‖y₂‖ ^ 2 := add_le_add hb1 hb2
        _ = (max (matOpNorm A) (matOpNorm C)) ^ 2 * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := by ring
        _ = (max (matOpNorm A) (matOpNorm C)) ^ 2 * ‖x‖ ^ 2 := by rw [hx]
        _ = (max (matOpNorm A) (matOpNorm C) * ‖x‖) ^ 2 := by rw [mul_pow]
    exact hsq_le ‖z‖ (max (matOpNorm A) (matOpNorm C) * ‖x‖) (norm_nonneg _)
      (mul_nonneg hM0 (norm_nonneg x)) hbound
  have matOpNorm_le : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
      (B : Matrix m n ℝ) (y : EuclideanSpace ℝ n),
      ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) y‖ ≤ matOpNorm B * ‖y‖ := by
    intro m n _ _ _ B y
    exact (ContinuousLinearMap.opNorm_le_iff
      (f := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B))
      (M := matOpNorm B) (norm_nonneg _)).mp le_rfl y
  have smul_norm : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (c : ℝ)
      (A : Matrix m n ℝ), 0 ≤ c → matOpNorm (c • A) ≤ c * matOpNorm A := by
    intro m n _ _ _ c A hc
    show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (c • A))‖ ≤ c * matOpNorm A
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg _)) (fun x => ?_)
    have hx : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (c • A))) x
        = c • (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x := by
      simp [map_smul]
    rw [hx, norm_smul, Real.norm_of_nonneg hc]
    calc c * ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x‖
        ≤ c * (matOpNorm A * ‖x‖) := mul_le_mul_of_nonneg_left (matOpNorm_le A x) hc
      _ = (c * matOpNorm A) * ‖x‖ := by ring
  set D : Finset (Fin N) := Finset.univ.filter (fun b => e.symm (Sum.inr b) ∈ I) with hDdef
  set E : Finset (Fin N) := Finset.univ.filter (fun g => f.symm (Sum.inr g) ∈ J) with hEdef
  set P : Matrix (Fin (Theta.dim (j + 1))) (Fin (Theta.dim j)) ℝ :=
    (fun i q => if i ∈ I ∧ q ∈ J then Theta.weight j i q else 0) with hPdef
  set Q₁ : Matrix (Fin (Theta0.dim (j + 1))) (Fin (Theta0.dim j)) ℝ :=
    (fun i q => if i ∈ Iin ∧ q ∈ Jin then Theta0.weight j i q else 0) with hQ₁def
  set Q₂ : Matrix (Fin N) (Fin N) ℝ :=
    (fun i q => if i ∈ D ∧ q ∈ E then (if i = q then (1 : ℝ) else 0) else 0) with hQ₂def
  have hblocks : P.submatrix e.symm f.symm = Matrix.fromBlocks (al j • Q₁) 0 0 (mu j • Q₂) := by
    have hIin_mem : ∀ a : Fin (Theta0.dim (j + 1)), a ∈ Iin ↔ e.symm (Sum.inl a) ∈ I := by
      intro a; rw [hIin]; simp
    have hJin_mem : ∀ c : Fin (Theta0.dim j), c ∈ Jin ↔ f.symm (Sum.inl c) ∈ J := by
      intro c; rw [hJin]; simp
    have hD_mem : ∀ b : Fin N, b ∈ D ↔ e.symm (Sum.inr b) ∈ I := by
      intro b; rw [hDdef]; simp
    have hE_mem : ∀ g : Fin N, g ∈ E ↔ f.symm (Sum.inr g) ∈ J := by
      intro g; rw [hEdef]; simp
    ext x y
    rcases x with a | b <;> rcases y with c | g
    · show (if e.symm (Sum.inl a) ∈ I ∧ f.symm (Sum.inl c) ∈ J then
              Theta.weight j (e.symm (Sum.inl a)) (f.symm (Sum.inl c)) else 0)
          = al j * (if a ∈ Iin ∧ c ∈ Jin then Theta0.weight j a c else 0)
      rw [hwt j hj (Nat.succ_le_succ hj) (e.symm (Sum.inl a)) (f.symm (Sum.inl c))]
      simp only [← he, ← hf, Equiv.apply_symm_apply, (hIin_mem a).symm, (hJin_mem c).symm]
      by_cases h : a ∈ Iin ∧ c ∈ Jin <;> simp [h]
    · show (if e.symm (Sum.inl a) ∈ I ∧ f.symm (Sum.inr g) ∈ J then
              Theta.weight j (e.symm (Sum.inl a)) (f.symm (Sum.inr g)) else 0) = 0
      rw [hwt j hj (Nat.succ_le_succ hj) (e.symm (Sum.inl a)) (f.symm (Sum.inr g))]
      simp only [← he, ← hf, Equiv.apply_symm_apply]
      by_cases h : e.symm (Sum.inl a) ∈ I ∧ f.symm (Sum.inr g) ∈ J <;> simp [h]
    · show (if e.symm (Sum.inr b) ∈ I ∧ f.symm (Sum.inl c) ∈ J then
              Theta.weight j (e.symm (Sum.inr b)) (f.symm (Sum.inl c)) else 0) = 0
      rw [hwt j hj (Nat.succ_le_succ hj) (e.symm (Sum.inr b)) (f.symm (Sum.inl c))]
      simp only [← he, ← hf, Equiv.apply_symm_apply]
      by_cases h : e.symm (Sum.inr b) ∈ I ∧ f.symm (Sum.inl c) ∈ J <;> simp [h]
    · show (if e.symm (Sum.inr b) ∈ I ∧ f.symm (Sum.inr g) ∈ J then
              Theta.weight j (e.symm (Sum.inr b)) (f.symm (Sum.inr g)) else 0)
          = mu j * (if b ∈ D ∧ g ∈ E then (if b = g then (1 : ℝ) else 0) else 0)
      rw [hwt j hj (Nat.succ_le_succ hj) (e.symm (Sum.inr b)) (f.symm (Sum.inr g))]
      simp only [← he, ← hf, Equiv.apply_symm_apply, (hD_mem b).symm, (hE_mem g).symm]
      by_cases h : b ∈ D ∧ g ∈ E <;> by_cases h2 : b = g <;> simp [h, h2]
  rw [← pad_norm (Theta.dim (j + 1)) (Theta.dim j) (Theta.weight j) I J, ← hPdef]
  rw [← reindex_norm e.symm f.symm P]
  rw [hblocks]
  refine le_trans (bd_norm (al j • Q₁) (mu j • Q₂)) ?_
  have hA : matOpNorm (al j • Q₁) ≤ al j * submatrixNorm (Theta0.weight j) Iin Jin := by
    have hQ1 : matOpNorm Q₁ = submatrixNorm (Theta0.weight j) Iin Jin := by
      rw [hQ₁def, pad_norm (Theta0.dim (j + 1)) (Theta0.dim j) (Theta0.weight j) Iin Jin]
    calc matOpNorm (al j • Q₁) ≤ al j * matOpNorm Q₁ := smul_norm (al j) Q₁ (le_of_lt (halpos j hj))
      _ = al j * submatrixNorm (Theta0.weight j) Iin Jin := by rw [hQ1]
  have hB : matOpNorm (mu j • Q₂) ≤ mu j := by
    have hQ2n : matOpNorm Q₂ ≤ 1 := by
      show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q₂)‖ ≤ 1
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
      rw [one_mul]
      have hofLp : ∀ b : Fin N,
          ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q₂)) x).ofLp b
            = if b ∈ D ∧ b ∈ E then x.ofLp b else 0 := by
        intro b
        show ((Matrix.toEuclideanLin Q₂) x).ofLp b = if b ∈ D ∧ b ∈ E then x.ofLp b else 0
        rw [Matrix.ofLp_toEuclideanLin_apply]
        simp only [hQ₂def, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single b]
        · by_cases hb : b ∈ D ∧ b ∈ E <;> simp [hb]
        · intro q _ hq
          rw [if_neg (Ne.symm hq)]
          by_cases h2 : b ∈ D ∧ q ∈ E <;> simp [h2]
        · intro hb
          exact absurd (Finset.mem_univ b) hb
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      refine Finset.sum_le_sum (fun b _ => ?_)
      rw [hofLp b]
      split_ifs with hb
      · simp
      · have h0 : (0 : ℝ) ≤ ‖x.ofLp b‖ ^ 2 := by positivity
        simpa using h0
    calc matOpNorm (mu j • Q₂) ≤ mu j * matOpNorm Q₂ := smul_norm (mu j) Q₂ (le_of_lt (hmupos j hj))
      _ ≤ mu j * 1 := mul_le_mul_of_nonneg_left hQ2n (le_of_lt (hmupos j hj))
      _ = mu j := mul_one _
  exact max_le_max hA hB
  /- @proof-region region.target-node.session.01a0057c230b55e0 end -/

end
end Statlib.Imported

