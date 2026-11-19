import Lean
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Vocabulary
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Base
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.ExternalNodes.Node_3223223069214a329e7e

namespace PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Statlib.Imported
open scoped BigOperators
open scoped Matrix
open PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_3628823972_4d366f5b : ∀ (k L : ℕ)
    (N : Net L) (h0 : N.dims 0 = k) (h1 : N.dims (L + 1) = 1)
    (W : (n : ℕ) → Matrix (Fin (N.dims (n + 1))) (Fin (N.dims n)) ℝ)
    (b : (n : ℕ) → Fin (N.dims (n + 1)) → ℝ)
    (hW : ∀ (n : ℕ) (hn : n < L + 1), W n = N.W ⟨n, hn⟩)
    (hb : ∀ (n : ℕ) (hn : n < L + 1), b n = N.b ⟨n, hn⟩),
    FNNRep.ssnpRho { p := N.dims, p_zero := h0, p_last := h1, W := W, b := b } ≤
      rho N := by
  /- @proof-region region.target-node.session.a0cc0d406156bec2 begin -/
  intro k L N h0 h1 W b hW hb
  let net : FNNRep k L := { p := N.dims, p_zero := h0, p_last := h1, W := W, b := b }
  change FNNRep.ssnpRho net ≤ rho N
  have hnorm_equiv : ∀ {m : Type} [Fintype m] (v : m → ℝ),
      ‖(EuclideanSpace.equiv m ℝ).symm v‖ = l2Norm v := by
    intro m _ v
    rw [EuclideanSpace.norm_eq]
    simp [l2Norm, Real.norm_eq_abs, sq_abs]
  have hmat_le : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
      (A : Matrix m n ℝ),
      matOpNorm A ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := by
    intro m n _ _ _ A
    unfold matOpNorm
    apply Real.sSup_le
    · rintro r ⟨x, hx, rfl⟩
      let C : ℝ := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖
      have hC : 0 ≤ C := norm_nonneg _
      have h' : l2Norm (A.mulVec x) ≤ C * l2Norm x := by
        have h := Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv n ℝ).symm x)
        have hleft : ‖(EuclideanSpace.equiv m ℝ).symm
            (A.mulVec ((EuclideanSpace.equiv n ℝ).symm x).ofLp)‖ = l2Norm (A.mulVec x) := by
          simpa using hnorm_equiv (A.mulVec x)
        have hright : ‖(EuclideanSpace.equiv n ℝ).symm x‖ = l2Norm x := hnorm_equiv x
        rw [hleft, hright, Matrix.l2_opNorm_def A] at h
        simpa [C] using h
      calc
        l2Norm (A.mulVec x) ≤ C * l2Norm x := h'
        _ ≤ C * 1 := by gcongr
        _ = C := mul_one _
    · let C : ℝ := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖
      have hC : 0 ≤ C := norm_nonneg _
      simpa [C] using hC
  have hadm : ∀ {r q : ℕ} (W : Matrix (Fin r) (Fin q) ℝ) (b : Fin r → ℝ),
      admissible W b = Iadm W b := by
    intro r q W b
    rfl
  have hIrows : ∀ n (hn : n ≤ L), Irows N n hn = net.Ifam (n + 1) := by
    intro n hn
    unfold Irows
    by_cases h : n = L
    · subst h
      simp [FNNRep.Ifam, net]
    · have hlt : n < L := lt_of_le_of_ne hn h
      have hlt' : n < L + 1 := Nat.lt_succ_of_le hn
      simp only [h, if_false, FNNRep.Ifam, hlt, if_true, net]
      rw [← hW n hlt', ← hb n hlt', hadm]
      simp
  have hIcols : ∀ n (hn : n ≤ L), Icols N n hn = net.Ifam n := by
    intro n hn
    cases n with
    | zero =>
        simp [Icols, FNNRep.Ifam, net]
    | succ m =>
        have hm : m < L := by omega
        have hm' : m < L + 1 := by omega
        unfold Icols
        simp only [FNNRep.Ifam, hm, if_true, net]
        rw [← hW m hm', ← hb m hm', hadm]
  have hlayer : ∀ t : Fin (L + 1), net.ssnpNorm ↑t ≤ ssnpAt N t := by
    intro t
    obtain ⟨n, hn⟩ := t
    have hnle : n ≤ L := Nat.le_of_lt_succ hn
    unfold FNNRep.ssnpNorm ssnpAt
    unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
    simp only [Fin.val_mk]
    set S : Set ℝ := {y : ℝ | ∃ I : Finset (Fin (N.dims (n + 1))),
        ∃ (_ : I ∈ Irows N n hnle), ∃ J : Finset (Fin (N.dims n)),
        ∃ (_ : J ∈ Icols N n hnle),
        y = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin ((N.W ⟨n, hn⟩).submatrix
          (fun i : {k // k ∈ I} => i.1) (fun j : {k // k ∈ J} => j.1)))‖}
    change sSup {y : ℝ | ∃ I : Finset (Fin (N.dims (n + 1))), ∃ J : Finset (Fin (N.dims n)),
        I ∈ net.Ifam (n + 1) ∧ J ∈ net.Ifam n ∧
        y = matOpNorm ((net.W n).submatrix (fun i : {k // k ∈ I} => i.1) (fun j : {k // k ∈ J} => j.1))} ≤ sSup S
    apply Real.sSup_le
    · rintro y ⟨I, J, hI, hJ, rfl⟩
      have hI' : I ∈ Irows N n hnle := by
        rw [hIrows n hnle]
        exact hI
      have hJ' : J ∈ Icols N n hnle := by
        rw [hIcols n hnle]
        exact hJ
      have hWn : net.W n = N.W ⟨n, hn⟩ := by
        change W n = N.W ⟨n, hn⟩
        exact hW n hn
      rw [hWn]
      let A : Matrix {k // k ∈ I} {k // k ∈ J} ℝ :=
        (N.W ⟨n, hn⟩).submatrix (fun i => i.1) (fun j => j.1)
      change matOpNorm A ≤ sSup S
      let C : ℝ := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖
      have hmem : C ∈ S := by
        refine ⟨I, hI', J, hJ', ?_⟩
        simp [C, A]
      have hnonempty : S.Nonempty := ⟨C, hmem⟩
      let f : Finset (Fin (N.dims (n + 1))) × Finset (Fin (N.dims n)) → ℝ :=
        fun p => ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin ((N.W ⟨n, hn⟩).submatrix
          (fun i : {k // k ∈ p.1} => i.1) (fun j : {k // k ∈ p.2} => j.1)))‖
      have hbdd_range : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
      have hS_sub : S ⊆ Set.range f := by
        rintro z ⟨I', hI'', J', hJ'', rfl⟩
        exact ⟨(I', J'), rfl⟩
      have hbdd : BddAbove S := hbdd_range.mono hS_sub
      have hle : matOpNorm A ≤ sSup S := by
        rw [Real.le_sSup_iff hbdd hnonempty]
        intro ε hε
        refine ⟨C, hmem, ?_⟩
        have hmat := hmat_le (A := A)
        dsimp [C]
        linarith
      exact hle
    · exact Real.sSup_nonneg (by
        rintro z ⟨I, hI, J, hJ, rfl⟩
        exact norm_nonneg _)
  have hnonneg : ∀ t : Fin (L + 1), 0 ≤ net.ssnpNorm ↑t := by
    have hmat_nonneg : ∀ {m n : Type} [Fintype m] [Fintype n]
        (A : Matrix m n ℝ), 0 ≤ matOpNorm A := by
      intro m n _ _ A
      unfold matOpNorm
      exact Real.sSup_nonneg (by
        rintro r ⟨x, hx, rfl⟩
        exact Real.sqrt_nonneg _)
    intro t
    unfold FNNRep.ssnpNorm
    exact Real.sSup_nonneg (by
      rintro y ⟨I, J, hI, hJ, rfl⟩
      exact hmat_nonneg _)
  rw [FNNRep.ssnpRho, rho]
  rw [← Fin.prod_univ_eq_prod_range (fun n => net.ssnpNorm n) (L + 1)]
  exact Finset.prod_le_prod (fun t _ => hnonneg t) (fun t _ => hlayer t)
  /- @proof-region region.target-node.session.a0cc0d406156bec2 end -/

end Statlib.Imported

