import Lean
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Vocabulary
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Base

namespace PaperProofTasks.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem projected_design_rip_transfer_ac00201d : ∀ (n L k : ℕ) (hn : 0 < n) (hL : 0 < L) (hk : 0 < k)
    (Z : Matrix (Fin n) (Fin L) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ_symm : Q.transpose = Q)
    (hQ_idem : Q * Q = Q),
    ripUpper ((1 - Q) * Z) k ≤ ripUpper Z k ∧
      ripLower ((1 - Q) * Z) k ≥
        ripLower Z k - ripUpper (Q * Z) k := by
  /- @proof-region region.target-node.session.4fad031de3213639 begin -/
  intro n L k hn hL hk Z Q hQ_symm hQ_idem
  have l2_nonneg :
      ∀ {m : ℕ} (v : Fin m → ℝ),
        0 ≤ Statlib.HighDim.Vocabulary.l2NormSq v := by
    intro m v
    simp only [Statlib.HighDim.Vocabulary.l2NormSq]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  have l2_pos :
      ∀ {m : ℕ} (v : Fin m → ℝ), v ≠ 0 →
        0 < Statlib.HighDim.Vocabulary.l2NormSq v := by
    intro m v hv
    have hex : ∃ i : Fin m, v i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (funext h)
    obtain ⟨j, hj⟩ := hex
    simp only [Statlib.HighDim.Vocabulary.l2NormSq]
    have hterm : 0 < (v j) ^ 2 := sq_pos_of_ne_zero hj
    have hle : (v j) ^ 2 ≤ ∑ i : Fin m, (v i) ^ 2 := by
      refine Finset.single_le_sum
        (f := fun i : Fin m => (v i) ^ 2) ?_ (Finset.mem_univ j)
      intro i _
      exact sq_nonneg (v i)
    linarith
  have dot_adj :
      ∀ (u w : Fin n → ℝ),
        (∑ i : Fin n, (Q.mulVec u i) * w i) =
          ∑ i : Fin n, u i * (Q.transpose.mulVec w i) := by
    intro u w
    calc
      (∑ i : Fin n, (Q.mulVec u i) * w i)
          = ∑ i : Fin n, ∑ j : Fin n, (Q i j * u j) * w i := by
              apply Finset.sum_congr rfl
              intro i _
              change (∑ j : Fin n, Q i j * u j) * w i =
                ∑ j : Fin n, (Q i j * u j) * w i
              rw [Finset.sum_mul]
      _ = ∑ j : Fin n, ∑ i : Fin n, (Q i j * u j) * w i := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, u j * (Q i j * w i) := by
              apply Finset.sum_congr rfl
              intro j _
              apply Finset.sum_congr rfl
              intro i _
              ring
      _ = ∑ j : Fin n, u j * (Q.transpose.mulVec w j) := by
              apply Finset.sum_congr rfl
              intro j _
              change (∑ i : Fin n, u j * (Q i j * w i)) =
                u j * (∑ i : Fin n, Q.transpose j i * w i)
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [Matrix.transpose_apply]
  have norm_split :
      ∀ v : Fin n → ℝ,
        Statlib.HighDim.Vocabulary.l2NormSq v =
          Statlib.HighDim.Vocabulary.l2NormSq (Q.mulVec v) +
            Statlib.HighDim.Vocabulary.l2NormSq ((1 - Q).mulVec v) := by
    intro v
    let q : Fin n → ℝ := Q.mulVec v
    let p : Fin n → ℝ := (1 - Q).mulVec v
    have hp : p = v - q := by
      simp [p, q, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hvp : v = q + p := by
      rw [hp]
      funext i
      simp
    have hdot_eq : ∑ i : Fin n, q i * v i = ∑ i : Fin n, q i * q i := by
      have hleft : ∑ i : Fin n, q i * v i = ∑ i : Fin n, v i * q i := by
        calc
          ∑ i : Fin n, q i * v i
              = ∑ i : Fin n, v i * (Q.transpose.mulVec v i) := by
                  simpa [q] using dot_adj v v
          _ = ∑ i : Fin n, v i * q i := by rw [hQ_symm]
      have hright : ∑ i : Fin n, q i * q i = ∑ i : Fin n, v i * q i := by
        calc
          ∑ i : Fin n, q i * q i
              = ∑ i : Fin n, v i * (Q.transpose.mulVec q i) := by
                  simpa [q] using dot_adj v q
          _ = ∑ i : Fin n, v i * ((Q.transpose * Q).mulVec v i) := by
                  have hm : Q.transpose.mulVec q = (Q.transpose * Q).mulVec v := by
                    simpa [q] using Matrix.mulVec_mulVec v Q.transpose Q
                  rw [hm]
          _ = ∑ i : Fin n, v i * (Q.mulVec v i) := by
                  have hmat : Q.transpose * Q = Q := by
                    rw [hQ_symm, hQ_idem]
                  rw [hmat]
          _ = ∑ i : Fin n, v i * q i := rfl
      exact hleft.trans hright.symm
    have horth : ∑ i : Fin n, q i * p i = 0 := by
      rw [hp]
      simp only [Pi.sub_apply]
      calc
        ∑ i : Fin n, q i * (v i - q i)
            = ∑ i : Fin n, (q i * v i - q i * q i) := by
                apply Finset.sum_congr rfl
                intro i _
                ring
        _ = (∑ i : Fin n, q i * v i) - ∑ i : Fin n, q i * q i := by
              rw [Finset.sum_sub_distrib]
        _ = 0 := by rw [hdot_eq, sub_self]
    calc
      Statlib.HighDim.Vocabulary.l2NormSq v
          = ∑ i : Fin n, (v i) ^ 2 := rfl
      _ = ∑ i : Fin n, (q i + p i) ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _
              have hvi : v i = q i + p i := congr_fun hvp i
              rw [hvi]
      _ = ∑ i : Fin n, ((q i) ^ 2 + (p i) ^ 2 + 2 * (q i * p i)) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
      _ = (∑ i : Fin n, (q i) ^ 2) + (∑ i : Fin n, (p i) ^ 2) +
            2 * ∑ i : Fin n, q i * p i := by
              simp [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = Statlib.HighDim.Vocabulary.l2NormSq (Q.mulVec v) +
            Statlib.HighDim.Vocabulary.l2NormSq ((1 - Q).mulVec v) := by
              simp [q, p, horth, Statlib.HighDim.Vocabulary.l2NormSq]
  have norm_A_eq :
      ∀ a : Fin L → ℝ,
        Statlib.HighDim.Vocabulary.l2NormSq (((1 - Q) * Z).mulVec a) =
          Statlib.HighDim.Vocabulary.l2NormSq (Z.mulVec a) -
            Statlib.HighDim.Vocabulary.l2NormSq ((Q * Z).mulVec a) := by
    intro a
    have hA : ((1 - Q) * Z).mulVec a = (1 - Q).mulVec (Z.mulVec a) :=
      (Matrix.mulVec_mulVec a (1 - Q) Z).symm
    have hB : ((Q * Z).mulVec a = Q.mulVec (Z.mulVec a)) :=
      (Matrix.mulVec_mulVec a Q Z).symm
    rw [hA, hB, norm_split (Z.mulVec a)]
    ring
  have hBddBelow :
      ∀ {m L k : ℕ} (M : Matrix (Fin m) (Fin L) ℝ),
        BddBelow (ripSet M k) := by
    intro m L k M
    refine ⟨0, ?_⟩
    rintro r ⟨a, ha0, hsp, rfl⟩
    exact div_nonneg (l2_nonneg (M.mulVec a)) (l2_nonneg a)
  have hBddAbove :
      ∀ {m L k : ℕ} (M : Matrix (Fin m) (Fin L) ℝ),
        BddAbove (ripSet M k) := by
    intro m L k M
    refine ⟨∑ i : Fin m, ∑ j : Fin L, (M i j) ^ 2, ?_⟩
    rintro r ⟨a, ha0, hsp, rfl⟩
    have hden_pos : 0 < Statlib.HighDim.Vocabulary.l2NormSq a := l2_pos a ha0
    have hrow :
        ∀ i : Fin m,
          (∑ j : Fin L, M i j * a j) ^ 2 ≤
            (∑ j : Fin L, (M i j) ^ 2) *
              Statlib.HighDim.Vocabulary.l2NormSq a := by
      intro i
      simpa [Statlib.HighDim.Vocabulary.l2NormSq] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j : Fin L => M i j) a)
    have hnum :
        Statlib.HighDim.Vocabulary.l2NormSq (M.mulVec a) ≤
          (∑ i : Fin m, ∑ j : Fin L, (M i j) ^ 2) *
            Statlib.HighDim.Vocabulary.l2NormSq a := by
      rw [Statlib.HighDim.CovarianceMatrix.matrix_mulVec_l2NormSq_eq_sum_row_dot_sq]
      calc
        ∑ i : Fin m, (∑ j : Fin L, M i j * a j) ^ 2
            ≤ ∑ i : Fin m,
                ((∑ j : Fin L, (M i j) ^ 2) *
                  Statlib.HighDim.Vocabulary.l2NormSq a) :=
                Finset.sum_le_sum (fun i _ => hrow i)
        _ = (∑ i : Fin m, ∑ j : Fin L, (M i j) ^ 2) *
              Statlib.HighDim.Vocabulary.l2NormSq a := by
                rw [Finset.sum_mul]
    exact (div_le_iff₀ hden_pos).2 hnum
  have hNonempty :
      ∀ {m L k : ℕ} (M : Matrix (Fin m) (Fin L) ℝ),
        0 < L → 0 < k → (ripSet M k).Nonempty := by
    intro m L k M hL' hk'
    let j0 : Fin L := ⟨0, hL'⟩
    let a : Fin L → ℝ := fun j => if j = j0 then 1 else 0
    have ha0 : a ≠ 0 := by
      intro h
      have hcoord := congr_fun h j0
      simp [a] at hcoord
    have hsub : (Finset.univ.filter (fun j : Fin L => a j ≠ 0)) ⊆ {j0} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_singleton]
      by_contra hne
      exact hj (by simp [a, hne])
    have hcard : supportCard a ≤ 1 := by
      classical
      unfold supportCard
      calc
        (Finset.univ.filter (fun j : Fin L => a j ≠ 0)).card
            ≤ ({j0} : Finset (Fin L)).card := Finset.card_le_card hsub
        _ = 1 := by simp
    have hsp : supportCard a ≤ k := by
      have hk1 : 1 ≤ k := Nat.succ_le_of_lt hk'
      exact le_trans hcard hk1
    refine ⟨Statlib.HighDim.Vocabulary.l2NormSq (M.mulVec a) /
        Statlib.HighDim.Vocabulary.l2NormSq a, ?_⟩
    exact ⟨a, ha0, hsp, rfl⟩
  have hneA : (ripSet ((1 - Q) * Z) k).Nonempty := hNonempty _ hL hk
  have hupper :
      ripUpper ((1 - Q) * Z) k ≤ ripUpper Z k := by
    unfold ripUpper
    refine csSup_le hneA ?_
    rintro r ⟨a, ha0, hsp, rfl⟩
    have hden_pos : 0 < Statlib.HighDim.Vocabulary.l2NormSq a := l2_pos a ha0
    have hnum_le :
        Statlib.HighDim.Vocabulary.l2NormSq (((1 - Q) * Z).mulVec a) ≤
          Statlib.HighDim.Vocabulary.l2NormSq (Z.mulVec a) := by
      have h := norm_A_eq a
      have hq_nonneg :
          0 ≤ Statlib.HighDim.Vocabulary.l2NormSq ((Q * Z).mulVec a) :=
        l2_nonneg _
      linarith
    have hquot_le :
        Statlib.HighDim.Vocabulary.l2NormSq (((1 - Q) * Z).mulVec a) /
            Statlib.HighDim.Vocabulary.l2NormSq a ≤
          Statlib.HighDim.Vocabulary.l2NormSq (Z.mulVec a) /
            Statlib.HighDim.Vocabulary.l2NormSq a :=
      div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
    have hZmem :
        Statlib.HighDim.Vocabulary.l2NormSq (Z.mulVec a) /
            Statlib.HighDim.Vocabulary.l2NormSq a ∈ ripSet Z k :=
      ⟨a, ha0, hsp, rfl⟩
    have hZle :
        Statlib.HighDim.Vocabulary.l2NormSq (Z.mulVec a) /
            Statlib.HighDim.Vocabulary.l2NormSq a ≤ ripUpper Z k := by
      unfold ripUpper
      exact le_csSup (hBddAbove Z) hZmem
    exact le_trans hquot_le hZle
  have hlower :
      ripLower ((1 - Q) * Z) k ≥
        ripLower Z k - ripUpper (Q * Z) k := by
    change ripLower Z k - ripUpper (Q * Z) k ≤
      sInf (ripSet ((1 - Q) * Z) k)
    refine le_csInf hneA ?_
    rintro r ⟨a, ha0, hsp, rfl⟩
    have hZmem :
        Statlib.HighDim.Vocabulary.l2NormSq (Z.mulVec a) /
            Statlib.HighDim.Vocabulary.l2NormSq a ∈ ripSet Z k :=
      ⟨a, ha0, hsp, rfl⟩
    have hQmem :
        Statlib.HighDim.Vocabulary.l2NormSq ((Q * Z).mulVec a) /
            Statlib.HighDim.Vocabulary.l2NormSq a ∈ ripSet (Q * Z) k :=
      ⟨a, ha0, hsp, rfl⟩
    have hZlower :
        ripLower Z k ≤
          Statlib.HighDim.Vocabulary.l2NormSq (Z.mulVec a) /
            Statlib.HighDim.Vocabulary.l2NormSq a := by
      unfold ripLower
      exact csInf_le (hBddBelow Z) hZmem
    have hQupper :
        Statlib.HighDim.Vocabulary.l2NormSq ((Q * Z).mulVec a) /
            Statlib.HighDim.Vocabulary.l2NormSq a ≤
          ripUpper (Q * Z) k := by
      unfold ripUpper
      exact le_csSup (hBddAbove (Q * Z)) hQmem
    have hAeq :
        Statlib.HighDim.Vocabulary.l2NormSq (((1 - Q) * Z).mulVec a) /
            Statlib.HighDim.Vocabulary.l2NormSq a =
          Statlib.HighDim.Vocabulary.l2NormSq (Z.mulVec a) /
              Statlib.HighDim.Vocabulary.l2NormSq a -
            Statlib.HighDim.Vocabulary.l2NormSq ((Q * Z).mulVec a) /
              Statlib.HighDim.Vocabulary.l2NormSq a := by
      rw [norm_A_eq a, sub_div]
    rw [hAeq]
    linarith
  exact ⟨hupper, hlower⟩
  /- @proof-region region.target-node.session.4fad031de3213639 end -/

end Statlib.Imported

