import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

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
theorem statopia_math_node_4216339630_c544ce9f : ∀ (Θ : SSNN) (q : ℕ)
    (M : Matrix (Fin q) (Fin (Θ.dim (Θ.depth + 1))) ℝ) (b : Fin q → ℝ),
    ∃ (Θ' : SSNN) (hd : Θ'.depth = Θ.depth) (hin : Θ'.dim 0 = Θ.dim 0)
      (hmid : ∀ j : ℕ, 1 ≤ j → j ≤ Θ.depth → Θ'.dim j = Θ.dim j)
      (hout : Θ'.dim (Θ'.depth + 1) = q),
      Θ'.dim (Θ.depth + 1) = q ∧
        (∀ (x : Fin (Θ.dim 0) → ℝ) (i : Fin q),
          Θ'.eval (fun k => x (Fin.cast hin k)) (Fin.cast hout.symm i) =
            (∑ j : Fin (Θ.dim (Θ.depth + 1)), M i j * Θ.eval x j) + b i) ∧
        SSNN.splitNormProduct Θ' ≤ SSNN.splitNormProduct Θ * SSNN.matOpNorm M := by
  /- @proof-region region.target-node.session.a8b0228a756de2c1 begin -/
  intro Θ q M b
  classical
  let D := Θ.depth
  let dim' : ℕ → ℕ := fun j => if j = D + 1 then q else Θ.dim j
  have dim'0 : dim' 0 = Θ.dim 0 := by
    show (if (0 : ℕ) = D + 1 then q else Θ.dim 0) = Θ.dim 0
    rw [if_neg (by omega)]
  have dim'D1 : dim' (D + 1) = q := by
    show (if (D + 1) = D + 1 then q else Θ.dim (D + 1)) = q
    rw [if_pos rfl]
  have dim'D : dim' D = Θ.dim D := by
    show (if D = D + 1 then q else Θ.dim D) = Θ.dim D
    rw [if_neg (by omega)]
  have dim'lt : ∀ j, j < D → dim' (j + 1) = Θ.dim (j + 1) := by
    intro j hj
    show (if (j + 1) = D + 1 then q else Θ.dim (j + 1)) = Θ.dim (j + 1)
    rw [if_neg (by omega)]
  have dim'lt' : ∀ j, j < D → dim' j = Θ.dim j := by
    intro j hj
    show (if j = D + 1 then q else Θ.dim j) = Θ.dim j
    rw [if_neg (by omega)]
  let weight' : (j : ℕ) → Matrix (Fin (dim' (j + 1))) (Fin (dim' j)) ℝ :=
    fun j =>
      if h : j < D then
        (Θ.weight j).submatrix (Fin.cast (dim'lt j h)) (Fin.cast (dim'lt' j h))
      else if h2 : j = D then
        (M * Θ.weight D).submatrix
          (Fin.cast (by rw [h2]; exact dim'D1))
          (Fin.cast (by rw [h2]; exact dim'D))
      else 0
  let bias' : (j : ℕ) → Fin (dim' (j + 1)) → ℝ :=
    fun j =>
      if h : j < D then
        fun i => Θ.bias j (Fin.cast (dim'lt j h) i)
      else if h2 : j = D then
        fun i =>
          (∑ p : Fin (Θ.dim (D + 1)),
              M (Fin.cast (by rw [h2]; exact dim'D1) i) p * Θ.bias D p)
            + b (Fin.cast (by rw [h2]; exact dim'D1) i)
      else fun _ => 0
  let Θ' : SSNN := ⟨D, dim', weight', bias'⟩
  have hd : Θ'.depth = Θ.depth := rfl
  have hin : Θ'.dim 0 = Θ.dim 0 := dim'0
  have hout : Θ'.dim (Θ'.depth + 1) = q := dim'D1
  have hmid : ∀ j : ℕ, 1 ≤ j → j ≤ Θ.depth → Θ'.dim j = Θ.dim j := by
    intro j hj1 hjD
    have hjD' : j ≤ D := hjD
    have hh : j ≠ D + 1 := by omega
    show (if j = D + 1 then q else Θ.dim j) = Θ.dim j
    rw [if_neg hh]
  refine ⟨Θ', hd, hin, hmid, hout, dim'D1, ?_, ?_⟩
  · intro x i
    have dim'le : ∀ j, j ≤ D → dim' j = Θ.dim j := by
      intro j hj
      have hh : j ≠ D + 1 := by omega
      show (if j = D + 1 then q else Θ.dim j) = Θ.dim j
      rw [if_neg hh]
    let x' : Fin (dim' 0) → ℝ := fun k => x (Fin.cast hin k)
    have cirr : ∀ {a b : ℕ} (h1 h2 : a = b) (k : Fin a), Fin.cast h1 k = Fin.cast h2 k :=
      fun h1 h2 k => Fin.ext rfl
    have cast_finCongr : ∀ {a b : ℕ} (e : a = b), (Fin.cast e : Fin a → Fin b) = ⇑(finCongr e) := by
      intro a b e
      funext k
      exact Fin.ext rfl
    have reindex : ∀ {m n : ℕ} (e : m = n) (g : Fin n → ℝ),
        (∑ k : Fin m, g (Fin.cast e k)) = ∑ k : Fin n, g k := by
      intro m n e g
      rw [cast_finCongr e]
      exact Equiv.sum_comp (finCongr e) g
    have key : ∀ j, ∀ hj : j ≤ D, evalAux Θ' j x' = fun (k : Fin (dim' j)) => Θ.evalAux j x (Fin.cast (dim'le j hj) k) := by
      intro j
      induction j with
      | zero =>
        intro hj
        funext k
        show x (Fin.cast hin k) = x (Fin.cast (dim'le 0 hj) k)
        rw [cirr hin (dim'le 0 hj) k]
      | succ n ih =>
        intro hn
        have hn' : n ≤ D := by omega
        have hnD : n < D := by omega
        have ih' := ih hn'
        have hw : ∀ (i' : Fin (dim' (n + 1))) (q' : Fin (dim' n)),
            weight' n i' q' = Θ.weight n (Fin.cast (dim'lt n hnD) i') (Fin.cast (dim'lt' n hnD) q') := by
          intro i' q'
          simp only [weight', Matrix.submatrix, dif_pos hnD]
          rfl
        have hb : ∀ (i' : Fin (dim' (n + 1))),
            bias' n i' = Θ.bias n (Fin.cast (dim'lt n hnD) i') := by
          intro i'
          simp only [bias', dif_pos hnD]
        funext k
        change (if n < Θ'.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q' : Fin (dim' n), weight' n k q' * evalAux Θ' n x' q') + bias' n k)
          = (if n < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q'' : Fin (Θ.dim n), Θ.weight n (Fin.cast (dim'le (n + 1) hn) k) q'' * Θ.evalAux n x q'') + Θ.bias n (Fin.cast (dim'le (n + 1) hn) k))
        rw [if_pos (show n < Θ'.depth from hnD)]
        congr 1
        simp only [hw, hb, ih']
        rw [cirr (dim'lt n hnD) (dim'le (n + 1) hn) k]
        rw [show (Fin.cast (dim'le n hn') : Fin (dim' n) → Fin (Θ.dim n)) = Fin.cast (dim'lt' n hnD) from by
              funext q'; exact cirr (dim'le n hn') (dim'lt' n hnD) q']
        rw [reindex (dim'lt' n hnD) (fun c => Θ.weight n (Fin.cast (dim'le (n + 1) hn) k) c * Θ.evalAux n x c)]
    have hev : ∀ (j : Fin (Θ.dim (Θ.depth + 1))),
        Θ.eval x j = (∑ c : Fin (Θ.dim D), Θ.weight D j c * Θ.evalAux D x c) + Θ.bias D j := by
      intro j
      show (if D < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          ((∑ c : Fin (Θ.dim D), Θ.weight D j c * Θ.evalAux D x c) + Θ.bias D j)
        = (∑ c : Fin (Θ.dim D), Θ.weight D j c * Θ.evalAux D x c) + Θ.bias D j
      rw [if_neg (show ¬ (D < Θ.depth) from by simp [D])]
    have eR : (∑ j : Fin (Θ.dim (Θ.depth + 1)), M i j * Θ.eval x j)
        = (∑ c : Fin (Θ.dim D), (∑ p : Fin (Θ.dim (Θ.depth + 1)), M i p * Θ.weight D p c) * Θ.evalAux D x c)
          + (∑ p : Fin (Θ.dim (Θ.depth + 1)), M i p * Θ.bias D p) := by
      simp only [hev]
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
    have hwD : ∀ (a : Fin (dim' (D + 1))) (c : Fin (dim' D)),
        weight' D a c = (M * Θ.weight D) (Fin.cast dim'D1 a) (Fin.cast dim'D c) := by
      intro a c
      show (if h : D < D then (Θ.weight D).submatrix (Fin.cast (dim'lt D h)) (Fin.cast (dim'lt' D h))
            else if h2 : D = D then
              (M * Θ.weight D).submatrix
                (Fin.cast (by rw [h2]; exact dim'D1)) (Fin.cast (by rw [h2]; exact dim'D))
            else 0) a c
          = (M * Θ.weight D) (Fin.cast dim'D1 a) (Fin.cast dim'D c)
      rw [dif_neg (show ¬ (D < D) from by omega)]
      rw [dif_pos (show D = D from rfl)]
      simp only [Matrix.submatrix]
      rfl
    have hbD : ∀ (a : Fin (dim' (D + 1))),
        bias' D a = (∑ p : Fin (Θ.dim (D + 1)), M (Fin.cast dim'D1 a) p * Θ.bias D p) + b (Fin.cast dim'D1 a) := by
      intro a
      show (if h : D < D then (fun i => Θ.bias D (Fin.cast (dim'lt D h) i))
            else if h2 : D = D then
              (fun i => (∑ p : Fin (Θ.dim (D + 1)),
                  M (Fin.cast (by rw [h2]; exact dim'D1) i) p * Θ.bias D p)
                + b (Fin.cast (by rw [h2]; exact dim'D1) i))
            else fun _ => 0) a
          = (∑ p : Fin (Θ.dim (D + 1)), M (Fin.cast dim'D1 a) p * Θ.bias D p) + b (Fin.cast dim'D1 a)
      rw [dif_neg (show ¬ (D < D) from by omega)]
      rw [dif_pos (show D = D from rfl)]
    have hkeyD := key D (le_refl D)
    have hii : Fin.cast dim'D1 (Fin.cast hout.symm i) = i := Fin.ext rfl
    have hL0 : evalAux Θ' (D + 1) x' (Fin.cast hout.symm i)
        = (∑ q' : Fin (dim' D), weight' D (Fin.cast hout.symm i) q' * evalAux Θ' D x' q') + bias' D (Fin.cast hout.symm i) := by
      show (if D < Θ'.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          ((∑ q' : Fin (dim' D), weight' D (Fin.cast hout.symm i) q' * evalAux Θ' D x' q') + bias' D (Fin.cast hout.symm i))
        = (∑ q' : Fin (dim' D), weight' D (Fin.cast hout.symm i) q' * evalAux Θ' D x' q') + bias' D (Fin.cast hout.symm i)
      rw [if_neg (show ¬ (D < Θ'.depth) from by simp [Θ'])]
    have eL : evalAux Θ' (D + 1) x' (Fin.cast hout.symm i)
        = (∑ c : Fin (Θ.dim D), (∑ p : Fin (Θ.dim (Θ.depth + 1)), M i p * Θ.weight D p c) * Θ.evalAux D x c)
          + (∑ p : Fin (Θ.dim (Θ.depth + 1)), M i p * Θ.bias D p) + b i := by
      rw [hL0]
      simp only [hwD, hbD, hkeyD, hii]
      rw [show (Fin.cast (dim'le D (le_refl D)) : Fin (dim' D) → Fin (Θ.dim D)) = Fin.cast dim'D from by
            funext q'; exact cirr (dim'le D (le_refl D)) dim'D q']
      rw [reindex dim'D (fun c => (M * Θ.weight D) i c * Θ.evalAux D x c)]
      simp only [Matrix.mul_apply]
      rw [← add_assoc]
    show evalAux Θ' (D + 1) x' (Fin.cast hout.symm i) = (∑ j : Fin (Θ.dim (Θ.depth + 1)), M i j * Θ.eval x j) + b i
    rw [eL, eR]
  ·
    have hprod' : SSNN.splitNormProduct Θ' = (∏ j ∈ Finset.range D, SSNN.ssnpFactor Θ' j) * SSNN.ssnpFactor Θ' D := by
      unfold SSNN.splitNormProduct
      exact Finset.prod_range_succ (fun j => SSNN.ssnpFactor Θ' j) D
    have hprodΘ : SSNN.splitNormProduct Θ = (∏ j ∈ Finset.range D, SSNN.ssnpFactor Θ j) * SSNN.ssnpFactor Θ D := by
      unfold SSNN.splitNormProduct
      exact Finset.prod_range_succ (fun j => SSNN.ssnpFactor Θ j) D
    rw [hprod', hprodΘ]
    have hsub_nonneg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p)) (J : Finset (Fin q)),
        0 ≤ submatrixNorm W I J := by
      intro p q W I J
      unfold submatrixNorm
      split_ifs with h
      · exact norm_nonneg _
      · exact le_refl 0
    have hM0 : 0 ≤ SSNN.matOpNorm M := by
      unfold SSNN.matOpNorm
      exact norm_nonneg _
    have hadmD : ∀ (I : Finset (Fin (Θ'.dim (D + 1)))), I ∈ SSNN.admSet Θ' (D + 1) ↔ I = Finset.univ := by
      have h : SSNN.admSet Θ' (D + 1) = {J : Finset (Fin (Θ'.dim (D + 1))) | J = Finset.univ} := by
        show (if D = Θ'.depth then {J : Finset (Fin (Θ'.dim (D + 1))) | J = Finset.univ}
          else {J : Finset (Fin (Θ'.dim (D + 1))) | ∀ i ∈ J, ∀ k ∈ J, i ≠ k → SSNN.rowPair Θ' D i ≠ -(SSNN.rowPair Θ' D k)})
          = {J : Finset (Fin (Θ'.dim (D + 1))) | J = Finset.univ}
        rw [if_pos (show D = Θ'.depth from rfl)]
      intro I
      rw [h]
      exact Iff.rfl
    have admSet_nonempty : ∀ (Ψ : SSNN) (n : ℕ), (SSNN.admSet Ψ n).Nonempty := by
      intro Ψ n
      cases n with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ m =>
        show (if m = Ψ.depth then {I : Finset (Fin (Ψ.dim (m + 1))) | I = Finset.univ}
          else {I : Finset (Fin (Ψ.dim (m + 1))) | ∀ i ∈ I, ∀ k ∈ I, i ≠ k → SSNN.rowPair Ψ m i ≠ -(SSNN.rowPair Ψ m k)}).Nonempty
        split_ifs with h
        · exact ⟨Finset.univ, rfl⟩
        · exact ⟨∅, by simp⟩
    have hmem_le_ssnp : ∀ (Ψ : SSNN) (j : ℕ) (I : Finset (Fin (Ψ.dim (j + 1)))) (J : Finset (Fin (Ψ.dim j))),
        I ∈ SSNN.admSet Ψ (j + 1) → J ∈ SSNN.admSet Ψ j →
        SSNN.submatrixNorm (Ψ.weight j) I J ≤ SSNN.ssnpFactor Ψ j := by
      intro Ψ j I J hI hJ
      unfold SSNN.ssnpFactor
      set S : Set ℝ := {c : ℝ | ∃ (I : Finset (Fin (Ψ.dim (j + 1)))) (J : Finset (Fin (Ψ.dim j))),
          I ∈ SSNN.admSet Ψ (j + 1) ∧ J ∈ SSNN.admSet Ψ j ∧ c = SSNN.submatrixNorm (Ψ.weight j) I J}
      have hne : S.Nonempty := by
        obtain ⟨I', hI'⟩ := admSet_nonempty Ψ (j + 1)
        obtain ⟨J', hJ'⟩ := admSet_nonempty Ψ j
        exact ⟨_, I', J', hI', hJ', rfl⟩
      have hbdd : BddAbove S := by
        let fs : Finset ℝ := ((Finset.univ : Finset (Fin (Ψ.dim (j + 1)))).powerset.product
            (Finset.univ : Finset (Fin (Ψ.dim j))).powerset).image
            (fun p : Finset (Fin (Ψ.dim (j + 1))) × Finset (Fin (Ψ.dim j)) =>
              SSNN.submatrixNorm (Ψ.weight j) p.1 p.2)
        have hfin : (↑fs : Set ℝ).Finite := Finset.finite_toSet fs
        refine BddAbove.mono ?_ hfin.bddAbove
        intro c hc
        obtain ⟨I', J', -, -, rfl⟩ := hc
        rw [Finset.mem_coe]
        simp only [fs]
        rw [Finset.mem_image]
        exact ⟨(I', J'), by simp, rfl⟩
      have hupper : ∀ x ∈ S, x ≤ sSup S := (Real.isLUB_sSup hne hbdd).1
      exact hupper _ ⟨I, J, hI, hJ, rfl⟩
    have hssnp_nn : ∀ (Ψ : SSNN) (j : ℕ), 0 ≤ SSNN.ssnpFactor Ψ j := by
      intro Ψ j
      unfold SSNN.ssnpFactor
      set S : Set ℝ := {c : ℝ | ∃ (I : Finset (Fin (Ψ.dim (j + 1)))) (J : Finset (Fin (Ψ.dim j))),
          I ∈ SSNN.admSet Ψ (j + 1) ∧ J ∈ SSNN.admSet Ψ j ∧ c = SSNN.submatrixNorm (Ψ.weight j) I J}
      have hne : S.Nonempty := by
        obtain ⟨I, hI⟩ := admSet_nonempty Ψ (j + 1)
        obtain ⟨J, hJ⟩ := admSet_nonempty Ψ j
        exact ⟨_, I, J, hI, hJ, rfl⟩
      have hbdd : BddAbove S := by
        let fs : Finset ℝ := ((Finset.univ : Finset (Fin (Ψ.dim (j + 1)))).powerset.product
            (Finset.univ : Finset (Fin (Ψ.dim j))).powerset).image
            (fun p : Finset (Fin (Ψ.dim (j + 1))) × Finset (Fin (Ψ.dim j)) =>
              SSNN.submatrixNorm (Ψ.weight j) p.1 p.2)
        have hfin : (↑fs : Set ℝ).Finite := Finset.finite_toSet fs
        refine BddAbove.mono ?_ hfin.bddAbove
        intro c hc
        obtain ⟨I, J, -, -, rfl⟩ := hc
        rw [Finset.mem_coe]
        simp only [fs]
        rw [Finset.mem_image]
        exact ⟨(I, J), by simp, rfl⟩
      have hupper : ∀ x ∈ S, x ≤ sSup S := (Real.isLUB_sSup hne hbdd).1
      obtain ⟨I, hI⟩ := admSet_nonempty Ψ (j + 1)
      obtain ⟨J, hJ⟩ := admSet_nonempty Ψ j
      have hmem : SSNN.submatrixNorm (Ψ.weight j) I J ∈ S := ⟨I, J, hI, hJ, rfl⟩
      exact le_trans (hsub_nonneg (Ψ.weight j) I J) (hupper _ hmem)
    have hssnpD : SSNN.ssnpFactor Θ' D
        = sSup {c : ℝ | ∃ J : Finset (Fin (Θ'.dim D)), J ∈ SSNN.admSet Θ' D ∧ c = SSNN.submatrixNorm (weight' D) Finset.univ J} := by
      unfold SSNN.ssnpFactor
      congr 1
      ext c
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨I, J, hI, hJ, hc⟩
        rw [hadmD I] at hI
        rw [hI] at hc
        exact ⟨J, hJ, hc⟩
      · rintro ⟨J, hJ, hc⟩
        exact ⟨Finset.univ, J, (hadmD Finset.univ).mpr rfl, hJ, hc⟩
    have hmat_mul : ∀ {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ),
        SSNN.matOpNorm (A * B) ≤ SSNN.matOpNorm A * SSNN.matOpNorm B := by
      intro m n p A B
      unfold SSNN.matOpNorm
      rw [Statlib.HighDim.MatrixAnalysis.toEuclideanLin_mul]
      have hcomp : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B)
          = (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).comp
              (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) := by
        ext x
        rfl
      rw [hcomp]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    have hmat_mul_gen : ∀ {m n l : Type} [Fintype m] [Fintype n] [DecidableEq n]
        [Fintype l] [DecidableEq l] (A : Matrix m n ℝ) (B : Matrix n l ℝ),
        SSNN.matOpNorm (A * B) ≤ SSNN.matOpNorm A * SSNN.matOpNorm B := by
      intro m n l _ _ _ _ _ A B
      have h1 : SSNN.matOpNorm (A * B) = _ := (Matrix.l2_opNorm_def (A * B)).symm
      have h2 : SSNN.matOpNorm A = _ := (Matrix.l2_opNorm_def A).symm
      have h3 : SSNN.matOpNorm B = _ := (Matrix.l2_opNorm_def B).symm
      rw [h1, h2, h3]
      exact Matrix.l2_opNorm_mul A B
    have hmat_row : ∀ {m' m N : Type} [Fintype m'] [Fintype m] [Fintype N] [DecidableEq N]
        (A : Matrix m N ℝ) (e : m' ≃ m),
        SSNN.matOpNorm (A.submatrix (⇑e) id) = SSNN.matOpNorm A := by
      intro m' m N _ _ _ _ A e
      unfold SSNN.matOpNorm
      let P : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m' := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
      have hPofLp : ∀ (z : EuclideanSpace ℝ m), (P z).ofLp = fun i' => z.ofLp (e i') := by
        intro z
        funext i'
        change ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm) z).ofLp i' = z.ofLp (e i')
        rw [LinearIsometryEquiv.piLpCongrLeft_apply]
        rfl
      have hconj : Matrix.toEuclideanLin (A.submatrix (⇑e) id)
          = (P : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m') ∘ₗ Matrix.toEuclideanLin A := by
        apply LinearMap.ext
        intro x
        refine WithLp.ofLp_injective 2 ?_
        funext i'
        rw [LinearMap.comp_apply]
        show (Matrix.toEuclideanLin (A.submatrix (⇑e) id) x).ofLp i' = (P (Matrix.toEuclideanLin A x)).ofLp i'
        rw [Matrix.ofLp_toEuclideanLin_apply, hPofLp, Matrix.ofLp_toEuclideanLin_apply]
        simp [Matrix.mulVec, Matrix.submatrix]
      rw [hconj]
      have hcomp : LinearMap.toContinuousLinearMap
            ((P : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m') ∘ₗ Matrix.toEuclideanLin A)
          = (LinearMap.toContinuousLinearMap (P : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m')).comp
              (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) := by
        ext x
        rfl
      rw [hcomp]
      apply ContinuousLinearMap.opNorm_ext _ _
      intro x
      rw [ContinuousLinearMap.comp_apply]
      exact P.norm_map _
    have hmat_col : ∀ {M N' N : Type} [Fintype M] [Fintype N'] [Fintype N] [DecidableEq N']
        [DecidableEq N] (A : Matrix M N ℝ) (e : N' ≃ N),
        SSNN.matOpNorm (A.submatrix id (⇑e)) = SSNN.matOpNorm A := by
      intro M N' N _ _ _ _ _ A e
      unfold SSNN.matOpNorm
      let Q : EuclideanSpace ℝ N' ≃ₗᵢ[ℝ] EuclideanSpace ℝ N := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
      have hQofLp : ∀ (z : EuclideanSpace ℝ N'), (Q z).ofLp = fun k => z.ofLp (e.symm k) := by
        intro z
        funext k
        change ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) z).ofLp k = z.ofLp (e.symm k)
        rw [LinearIsometryEquiv.piLpCongrLeft_apply]
        rfl
      have hconj : Matrix.toEuclideanLin (A.submatrix id (⇑e))
          = (Matrix.toEuclideanLin A) ∘ₗ (Q : EuclideanSpace ℝ N' →ₗ[ℝ] EuclideanSpace ℝ N) := by
        apply LinearMap.ext
        intro x
        refine WithLp.ofLp_injective 2 ?_
        funext i
        rw [LinearMap.comp_apply]
        show (Matrix.toEuclideanLin (A.submatrix id (⇑e)) x).ofLp i = (Matrix.toEuclideanLin A (Q x)).ofLp i
        simp only [Matrix.ofLp_toEuclideanLin_apply, hQofLp, Matrix.mulVec, Matrix.submatrix]
        show ∑ j' : N', A (id i) (e j') * x.ofLp j' = ∑ k : N, A i k * x.ofLp (e.symm k)
        rw [← Equiv.sum_comp e (fun k => A i k * x.ofLp (e.symm k))]
        apply Finset.sum_congr rfl
        intro j' _
        rw [Equiv.symm_apply_apply]
        rfl
      rw [hconj]
      have hcomp : LinearMap.toContinuousLinearMap
            (Matrix.toEuclideanLin A ∘ₗ (Q : EuclideanSpace ℝ N' →ₗ[ℝ] EuclideanSpace ℝ N))
          = (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).comp
              (LinearMap.toContinuousLinearMap (Q : EuclideanSpace ℝ N' →ₗ[ℝ] EuclideanSpace ℝ N)) := by
        ext x
        rfl
      rw [hcomp]
      rw [show LinearMap.toContinuousLinearMap (Q : EuclideanSpace ℝ N' →ₗ[ℝ] EuclideanSpace ℝ N)
            = Q.toLinearIsometry.toContinuousLinearMap from rfl]
      rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    have hmat_rowcol : ∀ {m' m n' n : Type} [Fintype m'] [Fintype m] [Fintype n'] [Fintype n]
        [DecidableEq n'] [DecidableEq n] (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n),
        SSNN.matOpNorm (A.submatrix (⇑e₁) (⇑e₂)) = SSNN.matOpNorm A := by
      intro m' m n' n _ _ _ _ _ _ A e₁ e₂
      have hcomp : A.submatrix (⇑e₁) (⇑e₂) = (A.submatrix (⇑e₁) id).submatrix id (⇑e₂) := by
        ext i j
        rfl
      rw [hcomp, hmat_col (A.submatrix (⇑e₁) id) e₂, hmat_row A e₁]

    have hwD' : ∀ (a : Fin (dim' (D + 1))) (c : Fin (dim' D)),
        weight' D a c = (M * Θ.weight D) (Fin.cast dim'D1 a) (Fin.cast dim'D c) := by
      intro a c
      show (if h : D < D then (Θ.weight D).submatrix (Fin.cast (dim'lt D h)) (Fin.cast (dim'lt' D h))
            else if h2 : D = D then
              (M * Θ.weight D).submatrix
                (Fin.cast (by rw [h2]; exact dim'D1)) (Fin.cast (by rw [h2]; exact dim'D))
            else 0) a c
          = (M * Θ.weight D) (Fin.cast dim'D1 a) (Fin.cast dim'D c)
      rw [dif_neg (show ¬ (D < D) from by omega)]
      rw [dif_pos (show D = D from rfl)]
      simp only [Matrix.submatrix]
      rfl
    have hsubper : ∀ (J : Finset (Fin (dim' D))),
        submatrixNorm (weight' D) Finset.univ J
          = (if (Finset.univ : Finset (Fin (dim' (D + 1)))).Nonempty ∧ J.Nonempty
              then matOpNorm (fun (i : ↥(Finset.univ : Finset (Fin (dim' (D + 1))))) (j : ↥J) =>
                (M * Θ.weight D) (Fin.cast dim'D1 i) (Fin.cast dim'D j))
              else 0) := by
      intro J
      unfold submatrixNorm
      by_cases h : (Finset.univ : Finset (Fin (dim' (D + 1)))).Nonempty ∧ J.Nonempty
      · rw [if_pos h, if_pos h]
        have hfeq : (fun (i : ↥(Finset.univ : Finset (Fin (dim' (D + 1))))) (j : ↥J) => weight' D i j)
            = (fun (i : ↥(Finset.univ : Finset (Fin (dim' (D + 1))))) (j : ↥J) =>
                (M * Θ.weight D) (Fin.cast dim'D1 i) (Fin.cast dim'D j)) := by
          funext i j
          exact hwD' i j
        rw [hfeq]
      · rw [if_neg h, if_neg h]
    have univ_mem_admD : (Finset.univ : Finset (Fin (Θ.dim (D + 1)))) ∈ SSNN.admSet Θ (D + 1) := by
      show (Finset.univ : Finset (Fin (Θ.dim (D + 1)))) ∈
        (if D = Θ.depth then {J : Finset (Fin (Θ.dim (D + 1))) | J = Finset.univ}
          else {J : Finset (Fin (Θ.dim (D + 1))) | ∀ i ∈ J, ∀ k ∈ J, i ≠ k → SSNN.rowPair Θ D i ≠ -(SSNN.rowPair Θ D k)})
      rw [if_pos (show D = Θ.depth from rfl)]
      simp
    have hWle : ∀ (J'' : Finset (Fin (Θ.dim D))), J'' ∈ SSNN.admSet Θ D →
        SSNN.submatrixNorm (Θ.weight D) Finset.univ J'' ≤ SSNN.ssnpFactor Θ D := by
      intro J'' hJ''
      exact hmem_le_ssnp Θ D Finset.univ J'' univ_mem_admD hJ''
    let Mre : Matrix (↥(Finset.univ : Finset (Fin (dim' (D + 1))))) (Fin (Θ.dim (D + 1))) ℝ :=
      fun i k => M (Fin.cast dim'D1 (i : Fin (dim' (D + 1)))) k
    have hMre : SSNN.matOpNorm Mre = SSNN.matOpNorm M := by
      let e₁ : ↥(Finset.univ : Finset (Fin (dim' (D + 1)))) ≃ Fin q :=
        { toFun := fun i => Fin.cast dim'D1 (i : Fin (dim' (D + 1)))
          invFun := fun l => ⟨Fin.cast dim'D1.symm l, Finset.mem_univ _⟩
          left_inv := fun i => Subtype.ext (Fin.ext rfl)
          right_inv := fun l => Fin.ext rfl }
      have hrw : Mre = M.submatrix (⇑e₁) id := rfl
      rw [hrw, hmat_row M e₁]
    have hw' : ∀ (j : ℕ) (hj : j < D) (i : Fin (dim' (j + 1))) (q : Fin (dim' j)),
        weight' j i q = Θ.weight j (Fin.cast (dim'lt j hj) i) (Fin.cast (dim'lt' j hj) q) := by
      intro j hj i q
      simp only [weight', Matrix.submatrix, dif_pos hj]
      rfl
    have hb' : ∀ (j : ℕ) (hj : j < D) (i : Fin (dim' (j + 1))),
        bias' j i = Θ.bias j (Fin.cast (dim'lt j hj) i) := by
      intro j hj i
      simp only [bias', dif_pos hj]
    have e_row_univ : Fin (Θ.dim (D + 1)) ≃ ↥(Finset.univ : Finset (Fin (Θ.dim (D + 1)))) :=
      { toFun := fun k => ⟨k, Finset.mem_univ k⟩
        invFun := fun i => i.1
        left_inv := fun k => rfl
        right_inv := fun i => Subtype.ext rfl }
    have hrowPair : ∀ (j : ℕ) (hj : j < D) (i : Fin (dim' (j + 1))),
        SSNN.rowPair Θ' j i =
          (fun q => (SSNN.rowPair Θ j (Fin.cast (dim'lt j hj) i)).1 (Fin.cast (dim'lt' j hj) q),
           (SSNN.rowPair Θ j (Fin.cast (dim'lt j hj) i)).2) := by
      intro j hj i
      unfold SSNN.rowPair
      refine Prod.ext ?_ ?_
      · funext q
        exact hw' j hj i q
      · exact hb' j hj i
    have hrowNeg : ∀ (j : ℕ) (hj : j < D) (i k : Fin (dim' (j + 1))),
        SSNN.rowPair Θ j (Fin.cast (dim'lt j hj) i) = -(SSNN.rowPair Θ j (Fin.cast (dim'lt j hj) k)) →
        SSNN.rowPair Θ' j i = -(SSNN.rowPair Θ' j k) := by
      intro j hj i k h
      rw [hrowPair j hj i, hrowPair j hj k, h]
      refine Prod.ext ?_ ?_
      · funext q; rfl
      · rfl
    have hcast_inj : Function.Injective (Fin.cast dim'D) :=
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
    have hcast_surj : Function.Surjective (Fin.cast dim'D) :=
      fun b => ⟨Fin.cast dim'D.symm b, Fin.ext rfl⟩
    have hfin_image_univ :
        (Finset.univ : Finset (Fin (dim' D))).image (Fin.cast dim'D)
          = (Finset.univ : Finset (Fin (Θ.dim D))) := by
      ext a
      constructor
      · intro _; exact Finset.mem_univ a
      · intro _
        obtain ⟨b, hb⟩ := hcast_surj a
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
    have htranspSucc : ∀ (m : ℕ) (hm : m < D) (J : Finset (Fin (dim' (m + 1)))),
        J ∈ SSNN.admSet Θ' (m + 1) → J.image (Fin.cast (dim'lt m hm)) ∈ SSNN.admSet Θ (m + 1) := by
      intro m hm J hJ
      have hJc : ∀ i ∈ J, ∀ k ∈ J, i ≠ k → SSNN.rowPair Θ' m i ≠ -(SSNN.rowPair Θ' m k) := by
        have h := hJ
        simp only [SSNN.admSet] at h
        rw [if_neg (show ¬ (m = Θ'.depth) from by
          have hm' : m < Θ.depth := hm
          rw [show Θ'.depth = Θ.depth from rfl]
          omega)] at h
        exact h
      have hne : ¬ (m = Θ.depth) := by have hm' : m < Θ.depth := hm; omega
      simp only [SSNN.admSet]
      rw [if_neg hne]
      intro i hi k hk hik
      rw [Finset.mem_image] at hi hk
      obtain ⟨i0, hi0, rfl⟩ := hi
      obtain ⟨k0, hk0, rfl⟩ := hk
      intro heq
      exact hJc i0 hi0 k0 hk0 (fun h => hik (by rw [h])) (hrowNeg m hm i0 k0 heq)
    have htranspCol : ∀ (j : ℕ) (hj : j < D) (K : Finset (Fin (dim' j))),
        K ∈ SSNN.admSet Θ' j → K.image (Fin.cast (dim'lt' j hj)) ∈ SSNN.admSet Θ j := by
      intro j
      rcases j with _ | m
      · intro hj K hK
        have hKu : K = Finset.univ := by
          have h := hK
          simp only [SSNN.admSet] at h
          exact h
        subst hKu
        change (Finset.univ : Finset (Fin (dim' 0))).image (Fin.cast (dim'lt' 0 hj))
          = (Finset.univ : Finset (Fin (Θ.dim 0)))
        ext a
        constructor
        · intro _; exact Finset.mem_univ a
        · intro _
          exact Finset.mem_image.mpr ⟨Fin.cast (dim'lt' 0 hj).symm a, Finset.mem_univ _, Fin.ext rfl⟩
      · intro hj K hK
        have hm : m < D := by omega
        rw [show (Fin.cast (dim'lt' (m + 1) hj)) = (Fin.cast (dim'lt m hm)) from by
          funext k; exact Fin.ext rfl]
        exact htranspSucc m hm K hK
    have htranspGen : ∀ (n : ℕ) (hn : n ≤ D) (e : dim' n = Θ.dim n) (J : Finset (Fin (dim' n))),
        J ∈ SSNN.admSet Θ' n → J.image (Fin.cast e) ∈ SSNN.admSet Θ n := by
      intro n
      rcases n with _ | m
      · intro hn e J hJ
        have hJ' : J = Finset.univ := by
          have h := hJ
          simp only [SSNN.admSet] at h
          exact h
        subst hJ'
        change (Finset.univ : Finset (Fin (dim' 0))).image (Fin.cast e)
          = (Finset.univ : Finset (Fin (Θ.dim 0)))
        ext a
        constructor
        · intro _; exact Finset.mem_univ a
        · intro _
          exact Finset.mem_image.mpr ⟨Fin.cast e.symm a, Finset.mem_univ _, Fin.ext rfl⟩
      · intro hn e J hJ
        have hm : m < D := by omega
        rw [show (Fin.cast e : Fin (dim' (m + 1)) → Fin (Θ.dim (m + 1))) = Fin.cast (dim'lt m hm) from by
          funext k; exact Fin.ext rfl]
        exact htranspSucc m hm J hJ
    have hmatOpNorm_empty : ∀ {m N : Type} [Fintype m] [Fintype N] [DecidableEq N]
        (A : Matrix m N ℝ), (∀ i : m, False) → SSNN.matOpNorm A = 0 := by
      intro m N _ _ _ A hem
      unfold SSNN.matOpNorm
      have hf : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) = 0 := by
        ext x
        rename_i i
        exact (hem i).elim
      rw [hf, norm_zero]

    suffices h : (∏ j ∈ Finset.range D, SSNN.ssnpFactor Θ' j) ≤ (∏ j ∈ Finset.range D, SSNN.ssnpFactor Θ j) ∧
        (∀ J : Finset (Fin (Θ'.dim D)), J ∈ SSNN.admSet Θ' D → J.Nonempty →
          matOpNorm (fun (i : ↥(Finset.univ : Finset (Fin (dim' (D + 1))))) (j : ↥J) =>
            (M * Θ.weight D) (Fin.cast dim'D1 i) (Fin.cast dim'D j)) ≤ SSNN.matOpNorm M * SSNN.ssnpFactor Θ D) from by
      obtain ⟨hA, hPerOp⟩ := h
      have hPer : ∀ J : Finset (Fin (Θ'.dim D)), J ∈ SSNN.admSet Θ' D →
          SSNN.submatrixNorm (weight' D) Finset.univ J ≤ SSNN.matOpNorm M * SSNN.ssnpFactor Θ D := by
        intro J hJ
        rw [hsubper J]
        by_cases hc : (Finset.univ : Finset (Fin (dim' (D + 1)))).Nonempty ∧ J.Nonempty
        · rw [if_pos hc]
          exact hPerOp J hJ hc.2
        · rw [if_neg hc]
          exact mul_nonneg hM0 (hssnp_nn Θ D)
      have hB : SSNN.ssnpFactor Θ' D ≤ SSNN.matOpNorm M * SSNN.ssnpFactor Θ D := by
        rw [hssnpD]
        exact Real.sSup_le (fun x hx => by
          obtain ⟨J, hJ, rfl⟩ := hx
          exact hPer J hJ) (mul_nonneg hM0 (hssnp_nn Θ D))
      calc (∏ j ∈ Finset.range D, SSNN.ssnpFactor Θ' j) * SSNN.ssnpFactor Θ' D
          ≤ (∏ j ∈ Finset.range D, SSNN.ssnpFactor Θ j) * (SSNN.matOpNorm M * SSNN.ssnpFactor Θ D) :=
            mul_le_mul hA hB (hssnp_nn Θ' D) (Finset.prod_nonneg (fun j _ => hssnp_nn Θ j))
        _ = ((∏ j ∈ Finset.range D, SSNN.ssnpFactor Θ j) * SSNN.ssnpFactor Θ D) * SSNN.matOpNorm M := by ring
    refine ⟨?_, ?_⟩
    · by_cases hD0 : D = 0
      · simp [hD0]
      · apply Finset.prod_le_prod
        · intro j _
          exact hssnp_nn Θ' j
        · intro j hj
          have hj' : j < D := Finset.mem_range.mp hj
          unfold SSNN.ssnpFactor
          apply Real.sSup_le
          · intro x hx
            obtain ⟨I, K, hI, hK, rfl⟩ := hx
            unfold submatrixNorm
            by_cases hc : I.Nonempty ∧ K.Nonempty
            · rw [if_pos hc]
              rw [show (fun (i : ↥I) (j_1 : ↥K) => weight' j ↑i ↑j_1)
                  = (fun (i : ↥I) (j_1 : ↥K) =>
                      Θ.weight j (Fin.cast (dim'lt j hj') ↑i)
                        (Fin.cast (dim'lt' j hj') ↑j_1)) from by
                funext i j_1
                exact hw' j hj' ↑i ↑j_1]
              have hc1_inj : Function.Injective (Fin.cast (dim'lt j hj')) :=
                fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
              have hc2_inj : Function.Injective (Fin.cast (dim'lt' j hj')) :=
                fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
              have hne : (I.image (Fin.cast (dim'lt j hj'))).Nonempty ∧ (K.image (Fin.cast (dim'lt' j hj'))).Nonempty := by
                refine ⟨?_, ?_⟩
                · obtain ⟨a, ha⟩ := hc.1
                  exact ⟨Fin.cast (dim'lt j hj') a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
                · obtain ⟨a, ha⟩ := hc.2
                  exact ⟨Fin.cast (dim'lt' j hj') a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
              have hreind : matOpNorm (fun (i : ↥I) (j_1 : ↥K) => Θ.weight j (Fin.cast (dim'lt j hj') ↑i) (Fin.cast (dim'lt' j hj') ↑j_1))
                  = submatrixNorm (Θ.weight j) (I.image (Fin.cast (dim'lt j hj'))) (K.image (Fin.cast (dim'lt' j hj'))) := by
                let B : Matrix ↥(I.image (Fin.cast (dim'lt j hj'))) ↥(K.image (Fin.cast (dim'lt' j hj'))) ℝ :=
                  fun i' j' => Θ.weight j ↑i' ↑j'
                let f1 : ↥I → ↥(I.image (Fin.cast (dim'lt j hj'))) :=
                  fun i => ⟨Fin.cast (dim'lt j hj') ↑i, Finset.mem_image.mpr ⟨↑i, i.2, rfl⟩⟩
                have hf1 : Function.Bijective f1 := by
                  refine ⟨?_, ?_⟩
                  · intro a b hab
                    apply Subtype.ext
                    exact hc1_inj (congrArg (fun z : ↥(I.image (Fin.cast (dim'lt j hj'))) => (z : Fin (Θ.dim (j + 1)))) hab)
                  · intro b
                    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp b.2
                    exact ⟨⟨a, ha⟩, Subtype.ext hae⟩
                let f2 : ↥K → ↥(K.image (Fin.cast (dim'lt' j hj'))) :=
                  fun k => ⟨Fin.cast (dim'lt' j hj') ↑k, Finset.mem_image.mpr ⟨↑k, k.2, rfl⟩⟩
                have hf2 : Function.Bijective f2 := by
                  refine ⟨?_, ?_⟩
                  · intro a b hab
                    apply Subtype.ext
                    exact hc2_inj (congrArg (fun z : ↥(K.image (Fin.cast (dim'lt' j hj'))) => (z : Fin (Θ.dim j))) hab)
                  · intro b
                    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp b.2
                    exact ⟨⟨a, ha⟩, Subtype.ext hae⟩
                let e1 : ↥I ≃ ↥(I.image (Fin.cast (dim'lt j hj'))) := Equiv.ofBijective f1 hf1
                let e2 : ↥K ≃ ↥(K.image (Fin.cast (dim'lt' j hj'))) := Equiv.ofBijective f2 hf2
                have hS : submatrixNorm (Θ.weight j) (I.image (Fin.cast (dim'lt j hj'))) (K.image (Fin.cast (dim'lt' j hj'))) = matOpNorm B := by
                  unfold submatrixNorm
                  rw [if_pos hne]
                rw [hS]
                have hsub : B.submatrix (⇑e1) (⇑e2) = (fun (i : ↥I) (j_1 : ↥K) => Θ.weight j (Fin.cast (dim'lt j hj') ↑i) (Fin.cast (dim'lt' j hj') ↑j_1)) := by
                  ext i j_1
                  rfl
                rw [← hsub]
                exact hmat_rowcol B e1 e2
              exact le_trans (le_of_eq hreind) (hmem_le_ssnp Θ j (I.image (Fin.cast (dim'lt j hj'))) (K.image (Fin.cast (dim'lt' j hj'))) (htranspSucc j hj' I hI) (htranspCol j hj' K hK))
            · rw [if_neg hc]
              exact hssnp_nn Θ j
          · exact hssnp_nn Θ j
    · intro J hJ hJn
      let W : Matrix (Fin (Θ.dim (D + 1))) ↥J ℝ := fun k j => Θ.weight D k (Fin.cast dim'D ↑j)
      have hJimg_ne : (J.image (Fin.cast dim'D)).Nonempty := by
        obtain ⟨j, hj⟩ := hJn
        exact ⟨Fin.cast dim'D j, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
      have hsubeq : (fun (i : ↥(Finset.univ : Finset (Fin (dim' (D + 1))))) (j : ↥J) =>
          (M * Θ.weight D) (Fin.cast dim'D1 ↑i) (Fin.cast dim'D ↑j)) = Mre * W := by
        ext i j
        simp only [Matrix.mul_apply]
        rfl
      rw [hsubeq]
      have hWbound : SSNN.matOpNorm W ≤ SSNN.ssnpFactor Θ D := by
        by_cases huniv : (Finset.univ : Finset (Fin (Θ.dim (D + 1)))).Nonempty
        · have hJD : J.image (Fin.cast dim'D) ∈ SSNN.admSet Θ D :=
            htranspGen D (le_refl D) dim'D J hJ
          let B : Matrix ↥(Finset.univ : Finset (Fin (Θ.dim (D + 1)))) ↥(J.image (Fin.cast dim'D)) ℝ :=
            fun i j => Θ.weight D ↑i ↑j
          let f1 : Fin (Θ.dim (D + 1)) → ↥(Finset.univ : Finset (Fin (Θ.dim (D + 1)))) :=
            fun k => ⟨k, Finset.mem_univ k⟩
          have hf1 : Function.Bijective f1 := by
            refine ⟨?_, ?_⟩
            · intro a b hab
              simpa [f1] using congrArg (fun z : ↥(Finset.univ : Finset (Fin (Θ.dim (D + 1)))) => (z : Fin (Θ.dim (D + 1)))) hab
            · intro b
              exact ⟨b.1, Subtype.ext rfl⟩
          let e1 : Fin (Θ.dim (D + 1)) ≃ ↥(Finset.univ : Finset (Fin (Θ.dim (D + 1)))) := Equiv.ofBijective f1 hf1
          let f2 : ↥J → ↥(J.image (Fin.cast dim'D)) :=
            fun j => ⟨Fin.cast dim'D ↑j, Finset.mem_image.mpr ⟨↑j, j.2, rfl⟩⟩
          have hf2 : Function.Bijective f2 := by
            refine ⟨?_, ?_⟩
            · intro a b hab
              apply Subtype.ext
              exact hcast_inj (congrArg (fun z : ↥(J.image (Fin.cast dim'D)) => (z : Fin (Θ.dim D))) hab)
            · intro b
              obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp b.2
              exact ⟨⟨a, ha⟩, Subtype.ext hae⟩
          let e2 : ↥J ≃ ↥(J.image (Fin.cast dim'D)) := Equiv.ofBijective f2 hf2
          have hS : submatrixNorm (Θ.weight D) Finset.univ (J.image (Fin.cast dim'D)) = matOpNorm B := by
            unfold submatrixNorm
            rw [if_pos ⟨huniv, hJimg_ne⟩]
          have hsub : B.submatrix (⇑e1) (⇑e2) = W := by
            ext k j
            rfl
          have hWre : SSNN.matOpNorm W = submatrixNorm (Θ.weight D) Finset.univ (J.image (Fin.cast dim'D)) := by
            rw [hS, ← hsub]
            exact hmat_rowcol B e1 e2
          rw [hWre]
          exact hWle (J.image (Fin.cast dim'D)) hJD
        · rw [hmatOpNorm_empty W (fun i => huniv ⟨i, Finset.mem_univ i⟩)]
          exact hssnp_nn Θ D
      calc SSNN.matOpNorm (Mre * W)
          ≤ SSNN.matOpNorm Mre * SSNN.matOpNorm W := hmat_mul_gen Mre W
        _ = SSNN.matOpNorm M * SSNN.matOpNorm W := by rw [hMre]
        _ ≤ SSNN.matOpNorm M * SSNN.ssnpFactor Θ D :=
            mul_le_mul_of_nonneg_left hWbound hM0
  /- @proof-region region.target-node.session.a8b0228a756de2c1 end -/

end
end Statlib.Imported

