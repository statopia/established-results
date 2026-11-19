import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep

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
theorem statopia_math_node_2549644642_708d9ccb : ∀ (d L : ℕ) (N : LNN.FNNRep d L) (hzero : N.rho=0),
    ∀ x y : Fin d → ℝ, N.toFun x=N.toFun y := by
  /- @proof-region region.target-node.session.ebc18c7e872bfc2f begin -/
  intro d L N hzero
  classical
  have hzero_subOpNorm : ∀ {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ), M = 0 →
      ∀ (I : Finset (Fin n)) (J : Finset (Fin m)), LNN.subOpNorm M I J = 0 := by
    intro n m M hM I J
    subst hM
    unfold LNN.subOpNorm
    have hmv : ∀ x : Fin m → ℝ, Matrix.mulVec (0 : Matrix (Fin n) (Fin m) ℝ) x = 0 := by
      intro x
      funext i
      simp
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ le_rfl
      rintro y ⟨x, -, rfl⟩
      simp [hmv x]
    · refine Real.sSup_nonneg ?_
      rintro y ⟨x, -, rfl⟩
      exact Real.sqrt_nonneg _
  have hsubOpNorm_nonneg : ∀ {m p : ℕ} (W : Matrix (Fin m) (Fin p) ℝ) (I : Finset (Fin m))
      (J : Finset (Fin p)), 0 ≤ LNN.subOpNorm W I J := by
    intro m p W I J
    unfold LNN.subOpNorm
    exact Real.sSup_nonneg (by rintro y ⟨x, -, rfl⟩; exact Real.sqrt_nonneg _)
  have hssnp_nonneg : ∀ {D : ℕ} (N : LNN.FNNRep d D) (l : ℕ), 0 ≤ N.ssnpLayer l := by
    intro D N l
    simp only [LNN.FNNRep.ssnpLayer]
    exact Real.sSup_nonneg (by rintro c ⟨I, -, J, -, rfl⟩; exact hsubOpNorm_nonneg (N.W l) I J)
  have hssnp_le : ∀ {D : ℕ} (N : LNN.FNNRep d D) (l : ℕ) (a : ℝ),
      (∀ I ∈ N.rowFamAbove l, ∀ J ∈ N.rowFam l, LNN.subOpNorm (N.W l) I J ≤ a) → 0 ≤ a →
      N.ssnpLayer l ≤ a := by
    intro D N l a h ha
    simp only [LNN.FNNRep.ssnpLayer]
    exact Real.sSup_le (by rintro c ⟨I, hI, J, hJ, rfl⟩; exact h I hI J hJ) ha
  have hzero_ssnp : ∀ {D : ℕ} (N : LNN.FNNRep d D), (∀ l, N.W l = 0) →
      ∀ l, N.ssnpLayer l = 0 := by
    intro D N hW l
    have hle : N.ssnpLayer l ≤ 0 :=
      hssnp_le N l 0 (fun I _ J _ => le_of_eq (hzero_subOpNorm (N.W l) (hW l) I J)) le_rfl
    have hge : 0 ≤ N.ssnpLayer l := hssnp_nonneg N l
    linarith
  have hzero_rho : ∀ {D : ℕ} (N : LNN.FNNRep d D), (∀ l, N.W l = 0) → N.rho = 0 := by
    intro D N hW
    simp [LNN.FNNRep.rho, hzero_ssnp N hW]
  have hrho_le_prod : ∀ {D : ℕ} (N : LNN.FNNRep d D) (g : ℕ → ℝ),
      (∀ l, N.ssnpLayer l ≤ g l) → (∀ l, 0 ≤ g l) →
      N.rho ≤ ∏ l ∈ Finset.range (D + 1), g l := by
    intro D N g hle hg
    simp only [LNN.FNNRep.rho]
    exact Finset.prod_le_prod (fun l _ => hssnp_nonneg N l) (fun l _ => hle l)
  have hsqrt_le : ∀ {m q : ℕ} (W : Matrix (Fin m) (Fin q) ℝ) (I : Finset (Fin m))
      (x : Fin q → ℝ), (∀ j : Fin q, |x j| ≤ 1) →
      Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2) ≤
        Real.sqrt (∑ i ∈ I, (∑ j, |W i j|) ^ 2) := by
    intro m q W I x hxle
    refine Real.sqrt_le_sqrt ?_
    refine Finset.sum_le_sum ?_
    intro i _
    have hmv : Matrix.mulVec W x i = ∑ j, W i j * x j := rfl
    have h1 : |Matrix.mulVec W x i| ≤ ∑ j, |W i j| := by
      calc |Matrix.mulVec W x i| = |∑ j, W i j * x j| := by rw [hmv]
        _ ≤ ∑ j, |W i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |W i j| * |x j| := by simp [abs_mul]
        _ ≤ ∑ j, |W i j| * 1 := by
            refine Finset.sum_le_sum ?_
            intro j _
            exact mul_le_mul_of_nonneg_left (hxle j) (abs_nonneg _)
        _ = ∑ j, |W i j| := by simp
    nlinarith [sq_abs (Matrix.mulVec W x i), sq_abs (∑ j, |W i j|),
      abs_nonneg (Matrix.mulVec W x i), abs_nonneg (∑ j, |W i j|)]
  have hxle_of : ∀ {q : ℕ} (J : Finset (Fin q)) (x : Fin q → ℝ),
      (∑ j ∈ J, (x j) ^ 2) ≤ 1 → (∀ j, j ∉ J → x j = 0) → ∀ j : Fin q, |x j| ≤ 1 := by
    intro q J x hx1 hx2 j
    by_cases hj : j ∈ J
    · have hterm : (x j) ^ 2 ≤ ∑ j' ∈ J, (x j') ^ 2 :=
        Finset.single_le_sum (f := fun j' => (x j') ^ 2) (fun j' _ => by positivity) hj
      have h1 : (x j) ^ 2 ≤ 1 := le_trans hterm hx1
      nlinarith [sq_abs (x j), abs_nonneg (x j)]
    · rw [hx2 j hj]
      simp
  have hBddAbove_subOpNorm : ∀ {m q : ℕ} (W : Matrix (Fin m) (Fin q) ℝ) (I : Finset (Fin m))
      (J : Finset (Fin q)),
      BddAbove ((fun x : Fin q → ℝ => Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2)) ''
        {x : Fin q → ℝ | (∑ j ∈ J, (x j) ^ 2) ≤ 1 ∧ ∀ j, j ∉ J → x j = 0}) := by
    intro m q W I J
    refine ⟨Real.sqrt (∑ i ∈ I, (∑ j, |W i j|) ^ 2), ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact hsqrt_le W I x (hxle_of J x hx.1 hx.2)
  have hsubOpNorm_crude : ∀ {m q : ℕ} (W : Matrix (Fin m) (Fin q) ℝ) (I : Finset (Fin m))
      (J : Finset (Fin q)),
      LNN.subOpNorm W I J ≤ Real.sqrt (∑ i ∈ I, (∑ j, |W i j|) ^ 2) := by
    intro m q W I J
    unfold LNN.subOpNorm
    refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
    rintro y ⟨x, hx, rfl⟩
    exact hsqrt_le W I x (hxle_of J x hx.1 hx.2)
  have hcube : ∀ x ∈ LNN.cube d, ∀ j : Fin d, 0 ≤ x j ∧ x j ≤ 1 := by
    intro x hx j
    have h := hx
    simp only [LNN.cube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc] at h
    exact h j
  have hrelu_of_nonneg : ∀ a : ℝ, 0 ≤ a → max a 0 = a := by
    intro a ha
    exact max_eq_left ha
  have hBddAbove_ssnp : ∀ {D : ℕ} (N : LNN.FNNRep d D) (l : ℕ),
      BddAbove {c : ℝ | ∃ I ∈ N.rowFamAbove l, ∃ J ∈ N.rowFam l,
        c = LNN.subOpNorm (N.W l) I J} := by
    intro D N l
    refine ⟨Real.sqrt (∑ i : Fin (N.p (l + 1)), (∑ j : Fin (N.p l), |N.W l i j|) ^ 2), ?_⟩
    rintro c ⟨I, -, J, -, rfl⟩
    refine le_trans (hsubOpNorm_crude (N.W l) I J) (Real.sqrt_le_sqrt ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun i _ _ => by positivity)
  have hle_ssnp : ∀ {D : ℕ} (N : LNN.FNNRep d D) (l : ℕ) (I : Finset (Fin (N.p (l + 1))))
      (J : Finset (Fin (N.p l))), I ∈ N.rowFamAbove l → J ∈ N.rowFam l →
      LNN.subOpNorm (N.W l) I J ≤ N.ssnpLayer l := by
    intro D N l I J hI hJ
    exact le_csSup (hBddAbove_ssnp N l) ⟨I, hI, J, hJ, rfl⟩
  have hsingle {m q : ℕ} (W : Matrix (Fin m) (Fin q) ℝ) (b : Fin m → ℝ)
      (i : Fin m) : {i} ∈ LNN.admissibleRows W b := by
    simp only [LNN.admissibleRows, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    intro a ha c hc hne
    have ha' : a=i := by simpa using ha
    have hc' : c=i := by simpa using hc
    exact (hne (ha'.trans hc'.symm)).elim
  have hrow (l : ℕ) (j : Fin (N.p l)) : ∃ J ∈ N.rowFam l, j ∈ J := by
    cases l with
    | zero => exact ⟨Finset.univ, by simp [rowFam], Finset.mem_univ _⟩
    | succ l =>
      refine ⟨{j}, ?_, by simp⟩
      simpa [rowFam] using hsingle (N.W l) (N.b l) j
  have hcol (l : ℕ) (i : Fin (N.p (l+1))) : ∃ I ∈ N.rowFamAbove l, i ∈ I := by
    by_cases hl : l=L
    · exact ⟨Finset.univ, by simp [rowFamAbove, hl], Finset.mem_univ _⟩
    · exact ⟨{i}, by simpa [rowFamAbove, hl] using hsingle (N.W l) (N.b l) i, by simp⟩
  have hentry {m q : ℕ} (W : Matrix (Fin m) (Fin q) ℝ) (I : Finset (Fin m))
      (J : Finset (Fin q)) (i : Fin m) (j : Fin q) (hi : i∈I) (hj : j∈J) :
      |W i j| ≤ LNN.subOpNorm W I J := by
    let x : Fin q → ℝ := fun k => if k=j then 1 else 0
    have hx : x ∈ {x : Fin q → ℝ | (∑ k ∈ J, (x k)^2) ≤ 1 ∧ ∀ k, k∉J → x k=0} := by
      constructor
      · simp [x, hj]
      · intro k hk
        have hne : k≠j := by rintro rfl; contradiction
        simp [x,hne]
    have hval : Matrix.mulVec W x i = W i j := by simp [Matrix.mulVec,dotProduct,x]
    have hsum : (W i j)^2 ≤ ∑ k∈I, (Matrix.mulVec W x k)^2 := by
      rw [←hval]
      exact Finset.single_le_sum (fun _ _ => sq_nonneg _) hi
    calc |W i j| = Real.sqrt ((W i j)^2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∑ k∈I, (Matrix.mulVec W x k)^2) := Real.sqrt_le_sqrt hsum
      _ ≤ LNN.subOpNorm W I J := le_csSup (hBddAbove_subOpNorm W I J) ⟨x,hx,rfl⟩
  have hWzero : ∀ l, N.ssnpLayer l=0 → N.W l=0 := by
    intro l hl
    ext i j
    obtain ⟨I,hI,hi⟩ := hcol l i
    obtain ⟨J,hJ,hj⟩ := hrow l j
    have h := (hentry (N.W l) I J i j hi hj).trans (hle_ssnp N l I J hI hJ)
    rw [hl] at h
    exact abs_nonpos_iff.mp h
  have hz : ∃ l ∈ Finset.range (L+1), N.ssnpLayer l=0 := by
    apply Finset.prod_eq_zero_iff.mp
    exact hzero
  obtain ⟨l,hl,hzeroL⟩ := hz
  have hL : l≤L := by have := Finset.mem_range.mp hl; omega
  have hW : N.W l=0 := hWzero l hzeroL
  intro x y
  by_cases he : l=L
  · subst l
    simp [LNN.FNNRep.toFun,hW]
  · have hlt : l<L := lt_of_le_of_ne hL he
    have hbase : N.evalAux (l+1) (fun j => x (Fin.cast N.hp_zero j)) =
        N.evalAux (l+1) (fun j => y (Fin.cast N.hp_zero j)) := by
      funext i
      simp [LNN.FNNRep.evalAux,hW]
    have hsucc (k : ℕ) (z : Fin (N.p 0) → ℝ) : N.evalAux (k+1) z =
        fun i => max ((N.W k).mulVec (N.evalAux k z) i + N.b k i) 0 := rfl
    have hprop : ∀ n, N.evalAux (l+1+n) (fun j => x (Fin.cast N.hp_zero j)) =
        N.evalAux (l+1+n) (fun j => y (Fin.cast N.hp_zero j)) := by
      intro n
      induction n with
      | zero => simpa using hbase
      | succ n ih =>
        rw [show l+1+(n+1)=(l+1+n)+1 by omega, hsucc, hsucc, ih]
    have hi := hprop (L-(l+1))
    have heq : l+1+(L-(l+1))=L := Nat.add_sub_of_le (by omega)
    rw [heq] at hi
    simp only [LNN.FNNRep.toFun,hi]
  /- @proof-region region.target-node.session.ebc18c7e872bfc2f end -/

end

end Statlib.Imported

