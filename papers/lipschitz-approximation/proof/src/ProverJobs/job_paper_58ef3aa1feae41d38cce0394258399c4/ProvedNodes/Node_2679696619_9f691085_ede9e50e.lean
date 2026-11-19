import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1723033659_7ae14849_50495e33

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
theorem statopia_math_node_2679696619_9f691085 : ∀ (m D N_in : ℕ) (hm : 1 ≤ m)
    (Theta : Fin m → SSNN) (Ndim W : Fin m → ℕ)
    (hdepth : ∀ j : Fin m, (Theta j).depth = D)
    (hdim0 : ∀ j : Fin m, (Theta j).dim 0 = N_in)
    (hdimD : ∀ j : Fin m, (Theta j).dim (D + 1) = Ndim j)
    (hwidth : ∀ (j : Fin m) (i : ℕ), (Theta j).dim i ≤ W j)
    (hP : (⨆ j : Fin m, SSNN.splitNormProduct (Theta j)) = 0),
    ∃ (Theta' : SSNN) (hdepthOut : Theta'.depth = D) (hdim0Out : Theta'.dim 0 = N_in)
      (hdimDOut : Theta'.dim (D + 1) = ∑ j : Fin m, Ndim j),
      (∀ i : ℕ, Theta'.dim i ≤ ∑ j : Fin m, W j) ∧
        (∀ (x : Fin N_in → ℝ) (j : Fin m) (i : Fin (Ndim j)),
          Theta'.eval (fun k => x (Fin.cast hdim0Out k))
            (Fin.cast (congrArg (fun n => Theta'.dim (n + 1)) hdepthOut).symm
              (Fin.cast hdimDOut.symm
                (finSigmaFinEquiv (⟨j, i⟩ : Sigma fun j : Fin m => Fin (Ndim j)))))
          = (Theta j).eval (fun k => x (Fin.cast (hdim0 j) k))
              (Fin.cast (congrArg (fun n => (Theta j).dim (n + 1)) (hdepth j)).symm
                (Fin.cast (hdimD j).symm i))) ∧
          SSNN.splitNormProduct Theta' = 0 ∧
            SSNN.ssnpFactor Theta' 0 ≤
                Real.sqrt (m : ℝ) * (⨆ j : Fin m, SSNN.ssnpFactor (Theta j) 0) ∧
              (∀ (l : ℕ), 1 ≤ l → l ≤ D →
                SSNN.ssnpFactor Theta' l ≤
                  (⨆ j : Fin m, SSNN.ssnpFactor (Theta j) l)) := by
  /- @proof-region region.target-node.session.63887445155b6948 begin -/
  classical
  intro m D N_in hm Theta Ndim W hdepth hdim0 hdimD hwidth hP
  have hm0 : 0 < m := by omega
  let Ntot : ℕ := ∑ j : Fin m, Ndim j
  let dim' : ℕ → ℕ := fun i => if i = 0 then N_in else if i = D + 1 then Ntot else 0
  have hdim0' : dim' 0 = N_in := by simp [dim']
  have hdimD' : dim' (D + 1) = Ntot := by simp [dim']
  let cval : (j : Fin m) → Fin (Ndim j) → ℝ := fun j i =>
    (Theta j).eval (fun _ => (0 : ℝ))
      (Fin.cast (congrArg (fun n => (Theta j).dim (n + 1)) (hdepth j)).symm
        (Fin.cast (hdimD j).symm i))
  let bfin : Fin (dim' (D + 1)) → ℝ := fun k =>
    (fun s : (j : Fin m) × Fin (Ndim j) => cval s.1 s.2)
      (finSigmaFinEquiv.symm (Fin.cast hdimD' k))
  let bias' : (k : ℕ) → Fin (dim' (k + 1)) → ℝ := fun k i =>
    if h : k = D then bfin (Fin.cast (by rw [h]) i) else 0
  let weight' : (k : ℕ) → Matrix (Fin (dim' (k + 1))) (Fin (dim' k)) ℝ := fun _ => 0
  let Theta' : SSNN := { depth := D, dim := dim', weight := weight', bias := bias' }
  have hwidth' : ∀ i : ℕ, Theta'.dim i ≤ ∑ j : Fin m, W j := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : Theta'.dim 0 = N_in := hdim0'
      rw [h1]
      have h2 : (Theta ⟨0, hm0⟩).dim 0 = N_in := hdim0 ⟨0, hm0⟩
      have h3 : (Theta ⟨0, hm0⟩).dim 0 ≤ W ⟨0, hm0⟩ := hwidth ⟨0, hm0⟩ 0
      have h4 : W ⟨0, hm0⟩ ≤ ∑ j : Fin m, W j := by
        simpa using Finset.single_le_sum (f := W) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (⟨0, hm0⟩ : Fin m))
      omega
    · by_cases hiD : i = D + 1
      · subst hiD
        have h1 : Theta'.dim (D + 1) = Ntot := hdimD'
        rw [h1]
        have h2 : Ntot = ∑ j : Fin m, (Theta j).dim (D + 1) := by
          show (∑ j : Fin m, Ndim j) = ∑ j : Fin m, (Theta j).dim (D + 1)
          exact Finset.sum_congr rfl (fun j _ => (hdimD j).symm)
        rw [h2]
        exact Finset.sum_le_sum (fun j _ => hwidth j (D + 1))
      · have h0 : Theta'.dim i = 0 := by
          show dim' i = 0
          simp [dim', hi0, hiD]
        rw [h0]
        exact Nat.zero_le _
  have hmatnorm_zero : ∀ (p q : ℕ), matOpNorm (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := by
    intro p q
    simp [matOpNorm]
  have hsub0 : ∀ (p q : ℕ) (I : Finset (Fin p)) (J : Finset (Fin q)),
      submatrixNorm (0 : Matrix (Fin p) (Fin q) ℝ) I J = 0 := by
    intro p q I J
    simp only [submatrixNorm]
    split
    · have hmat : (fun (i : ↥I) (j : ↥J) => (0 : Matrix (Fin p) (Fin q) ℝ) i j) = 0 := by
        ext i j
        rfl
      rw [hmat]
      simp [matOpNorm]
    · rfl
  have hsubw : ∀ (l : ℕ) (I : Finset (Fin (Theta'.dim (l + 1))))
      (J : Finset (Fin (Theta'.dim l))),
      submatrixNorm (Theta'.weight l) I J = 0 := by
    intro l I J
    exact hsub0 (Theta'.dim (l + 1)) (Theta'.dim l) I J
  have hadm_ne : ∀ (n : ℕ), (admSet Theta' n).Nonempty := by
    intro n
    cases n with
    | zero => exact ⟨Finset.univ, by simp [admSet]⟩
    | succ k =>
      by_cases hk : k = D
      · exact ⟨Finset.univ, by simp [admSet, hk, Theta']⟩
      · exact ⟨∅, by simp [admSet, hk, Theta']⟩
  have hfaczero : ∀ l : ℕ, SSNN.ssnpFactor Theta' l = 0 := by
    intro l
    have hle : SSNN.ssnpFactor Theta' l ≤ 0 := by
      simp only [SSNN.ssnpFactor]
      apply csSup_le
      · obtain ⟨I, hI⟩ := hadm_ne (l + 1)
        obtain ⟨J, hJ⟩ := hadm_ne l
        exact ⟨0, I, J, hI, hJ, by rw [hsubw]⟩
      · rintro c ⟨I, J, hI, hJ, rfl⟩
        rw [hsubw]
    have hge : 0 ≤ SSNN.ssnpFactor Theta' l := by
      simp only [SSNN.ssnpFactor]
      apply Real.sSup_nonneg
      rintro c ⟨I, J, hI, hJ, rfl⟩
      rw [hsubw]
    linarith
  have hsplit : SSNN.splitNormProduct Theta' = 0 := by
    simp only [SSNN.splitNormProduct]
    simp only [hfaczero]
    rw [Finset.prod_const]
    exact zero_pow (by simp [Theta'])
  have hfacnn : ∀ (j : Fin m) (l : ℕ), 0 ≤ SSNN.ssnpFactor (Theta j) l := by
    intro j l
    simp only [SSNN.ssnpFactor]
    apply Real.sSup_nonneg
    rintro c ⟨I, J, hI, hJ, rfl⟩
    simp only [submatrixNorm]
    split
    · simp only [matOpNorm]
      exact norm_nonneg _
    · exact le_refl 0
  refine ⟨Theta', rfl, hdim0', hdimD', hwidth', ?_, hsplit, ?_, ?_⟩
  · intro x j i
    have hle : SSNN.splitNormProduct (Theta j) ≤ 0 := by
      have h0 := Finite.le_ciSup (fun j' : Fin m => SSNN.splitNormProduct (Theta j')) j
      rw [hP] at h0
      exact h0
    have hprodnp : (∏ l ∈ Finset.range (D + 1), SSNN.ssnpFactor (Theta j) l) ≤ 0 := by
      simpa [SSNN.splitNormProduct, hdepth j] using hle
    have hex : ∃ l, l ≤ D ∧ SSNN.ssnpFactor (Theta j) l = 0 := by
      by_contra h
      push_neg at h
      have hpos : 0 < ∏ l ∈ Finset.range (D + 1), SSNN.ssnpFactor (Theta j) l := by
        apply Finset.prod_pos
        intro l hl
        have hl' : l ≤ D := by
          have hmem := Finset.mem_range.mp hl
          omega
        exact lt_of_le_of_ne (hfacnn j l) (Ne.symm (h l hl'))
      linarith
    obtain ⟨l, hlD, hfacl⟩ := hex
    obtain ⟨_, hevc⟩ :=
      statopia_math_node_1723033659_7ae14849 D l (Theta j) (hdepth j) hlD hfacl
    have hevalfun : ∀ (y : Fin N_in → ℝ),
        Theta'.eval (fun k => y (Fin.cast hdim0' k)) = bias' D := by
      intro y
      funext idx
      have hid : ¬ (D < Theta'.depth) := by simp [Theta']
      have hsum : (∑ q : Fin (Theta'.dim D),
          Theta'.weight D idx q * evalAux Theta' D (fun k => y (Fin.cast hdim0' k)) q) = 0 := by
        apply Finset.sum_eq_zero
        intro q _
        show (0 : ℝ) * evalAux Theta' D (fun k => y (Fin.cast hdim0' k)) q = 0
        rw [zero_mul]
      show evalAux Theta' (D + 1) (fun k => y (Fin.cast hdim0' k)) idx = bias' D idx
      show (if D < Theta'.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          ((∑ q : Fin (Theta'.dim D),
            Theta'.weight D idx q * evalAux Theta' D (fun k => y (Fin.cast hdim0' k)) q)
            + Theta'.bias D idx) = bias' D idx
      rw [hsum, zero_add, if_neg hid]
    rw [hevalfun x]
    have hR : (Theta j).eval (fun k => x (Fin.cast (hdim0 j) k))
        (Fin.cast (congrArg (fun n => (Theta j).dim (n + 1)) (hdepth j)).symm
          (Fin.cast (hdimD j).symm i)) = cval j i := by
      rw [hevc (fun k => x (Fin.cast (hdim0 j) k)) (fun _ => (0 : ℝ))]
    rw [hR]
    have hb : ∀ (idx : Fin (dim' (D + 1))),
        idx.val = (finSigmaFinEquiv (⟨j, i⟩ : Sigma fun j : Fin m => Fin (Ndim j))).val →
        bias' D idx = cval j i := by
      intro idx hidxval
      have hb1 : bias' D idx = bfin idx := by
        show (if h : D = D then bfin (Fin.cast (by rw [h]) idx) else 0) = bfin idx
        rw [dif_pos rfl]
        congr 1
      rw [hb1]
      show (fun s : (j : Fin m) × Fin (Ndim j) => cval s.1 s.2)
          (finSigmaFinEquiv.symm (Fin.cast hdimD' idx)) = cval j i
      have hku : finSigmaFinEquiv.symm (Fin.cast hdimD' idx)
          = (⟨j, i⟩ : Sigma fun j : Fin m => Fin (Ndim j)) := by
        rw [show Fin.cast hdimD' idx
              = finSigmaFinEquiv (⟨j, i⟩ : Sigma fun j : Fin m => Fin (Ndim j))
            from Fin.ext hidxval]
        simp
      rw [hku]
    exact hb _ rfl
  · rw [hfaczero 0]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg (fun j => hfacnn j 0))
  · intro l _ _
    rw [hfaczero l]
    exact Real.iSup_nonneg (fun j => hfacnn j l)
  /- @proof-region region.target-node.session.63887445155b6948 end -/

end
end Statlib.Imported

