import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_1686142488_06135b24_5df2c846
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2107152695_e125b1dd_5d101689
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_3091622321_e0e86d06_fb442c72
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_3288077502_7f4466dc_39c821c3
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_3708324043_e4e29ab8_4805e2b7
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_97128302_b476d2fe_cb7ece69

namespace PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce




open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNP then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNP))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_970437916_5c09dcf9 : ∀ (D1 D2 : ℕ) (p1 p2 : ℕ → ℕ)
    (Theta1 : Representation D1 p1) (Theta2 : Representation D2 p2)
    (hcomp : p1 (D1 + 1) = p2 0)
    (p : ℕ → ℕ) (Theta : Representation (D1 + D2) p)
    (hple : ∀ k : ℕ, k ≤ D1 → p k = p1 k)
    (hpgt : ∀ k : ℕ, ¬ k ≤ D1 → p k = p2 (k - D1))
    (hWlow : ∀ (l : Fin (D1 + D2 + 1)) (hlow : l.val < D1),
      Theta.W l = (Theta1.W ⟨l.val, by omega⟩).submatrix
        (Fin.cast (hple (l.val + 1) (by omega)))
        (Fin.cast (hple l.val (by omega))))
    (hblow : ∀ (l : Fin (D1 + D2 + 1)) (hlow : l.val < D1),
      Theta.b l = fun i => Theta1.b ⟨l.val, by omega⟩
        (Fin.cast (hple (l.val + 1) (by omega)) i))
    (hWmid : ∀ (l : Fin (D1 + D2 + 1)) (hl : l.val = D1),
      Theta.W l =
        (((Theta2.W ⟨0, by omega⟩).submatrix id (Fin.cast hcomp)) *
          (Theta1.W ⟨D1, by omega⟩)).submatrix
          (Fin.cast (by
            have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
            have h2 : l.val + 1 - D1 = 0 + 1 := by omega
            rw [h1, h2]))
          (Fin.cast (by
            rw [hl]
            exact hple D1 (by omega))))
    (hBmid : ∀ (l : Fin (D1 + D2 + 1)) (hl : l.val = D1),
      Theta.b l = fun i =>
        ((((Theta2.W (⟨0, Nat.succ_pos D2⟩ : Fin (D2 + 1))).submatrix id (Fin.cast hcomp)).mulVec
            (Theta1.b ⟨D1, by omega⟩)) + (Theta2.b (⟨0, Nat.succ_pos D2⟩ : Fin (D2 + 1))))
          ((Fin.cast (by
            have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
            have h2 : l.val + 1 - D1 = 0 + 1 := by omega
            rw [h1, h2])) i)), ∀ (a : D1 < D1 + D2 + 1) (b : D1 < D1 + 1) (c : 0 < D2 + 1),
      ssnp Theta ⟨D1, a⟩ ≤ ssnp Theta1 ⟨D1, b⟩ * ssnp Theta2 ⟨0, c⟩ := by
  /- @proof-region region.target-node.session.3aca20397b43d947 begin -/
  intro D1 D2 p1 p2 Theta1 Theta2 hcomp p Theta hple hpgt hWlow hblow hWmid hBmid a b c
  have hΘ := statopia_math_node_97128302_b476d2fe (D1 + D2) p Theta ⟨D1, a⟩
  have hΘ1 := statopia_math_node_97128302_b476d2fe D1 p1 Theta1 ⟨D1, b⟩
  have hΘ2 := statopia_math_node_97128302_b476d2fe D2 p2 Theta2 ⟨0, c⟩
  have hmulsub : ∀ (r q n r' n' : ℕ) (M : Matrix (Fin r) (Fin q) ℝ) (N : Matrix (Fin q) (Fin n) ℝ)
      (rr : Fin r' → Fin r) (cc : Fin n' → Fin n),
      (M * N).submatrix rr cc = M.submatrix rr id * N.submatrix id cc := by
    intro r q n r' n' M N rr cc
    ext i j
    simp [Matrix.submatrix_apply, Matrix.mul_apply]
  let W2' : Matrix (Fin (p2 1)) (Fin (p1 (D1 + 1))) ℝ :=
    (Theta2.W ⟨0, by omega⟩).submatrix id (Fin.cast hcomp)
  let W1 : Matrix (Fin (p1 (D1 + 1))) (Fin (p1 D1)) ℝ := Theta1.W ⟨D1, by omega⟩
  have key : ∀ (I : Finset (Fin (p (D1 + 1)))) (J : Finset (Fin (p D1))),
      I ∈ Ifam Theta (⟨D1, a⟩ : Fin (D1 + D2 + 1)).succ →
      J ∈ Ifam Theta (⟨D1, a⟩ : Fin (D1 + D2 + 1)).castSucc →
      Statlib.HighDim.MatrixAnalysis.opNorm
          ((Theta.W ⟨D1, a⟩).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))
        ≤ Statlib.HighDim.MatrixAnalysis.opNorm
            (W2'.submatrix (Fin.cast (by
                have h1 : p (D1 + 1) = p2 (D1 + 1 - D1) := hpgt (D1 + 1) (by omega)
                have h2 : D1 + 1 - D1 = 0 + 1 := by omega
                rw [h1, h2]) ∘ I.orderEmbOfFin rfl) id)
          * Statlib.HighDim.MatrixAnalysis.opNorm
            (W1.submatrix id (Fin.cast (by exact hple D1 (by omega)) ∘ J.orderEmbOfFin rfl)) := by
    intro I J hI hJ
    rw [hWmid ⟨D1, a⟩ rfl, Matrix.submatrix_submatrix, hmulsub]
    exact (statopia_math_node_2107152695_e125b1dd (p1 (D1 + 1)) (p1 D1)
      (Theta1.W ⟨D1, by omega⟩)).2.2.1 I.card (p1 (D1 + 1)) J.card _ _
  rw [hΘ.2.2.2.1, hΘ1.2.2.2.1, hΘ2.2.2.2.1]
  set A : Set ℝ := {v : ℝ | ∃ I : Finset (Fin (p (D1 + 1))),
      I ∈ Ifam Theta (⟨D1, a⟩ : Fin (D1 + D2 + 1)).succ ∧
      v = Statlib.HighDim.MatrixAnalysis.opNorm
        (W2'.submatrix (Fin.cast (by
            have h1 : p (D1 + 1) = p2 (D1 + 1 - D1) := hpgt (D1 + 1) (by omega)
            have h2 : D1 + 1 - D1 = 0 + 1 := by omega
            rw [h1, h2]) ∘ I.orderEmbOfFin rfl) id)} with hA
  set B : Set ℝ := {v : ℝ | ∃ J : Finset (Fin (p D1)),
      J ∈ Ifam Theta (⟨D1, a⟩ : Fin (D1 + D2 + 1)).castSucc ∧
      v = Statlib.HighDim.MatrixAnalysis.opNorm
        (W1.submatrix id (Fin.cast (hple D1 (by omega)) ∘ J.orderEmbOfFin rfl))} with hB
  let S : Set ℝ := {v : ℝ | ∃ I ∈ Ifam Theta (⟨D1, a⟩ : Fin (D1 + D2 + 1)).succ,
    ∃ J ∈ Ifam Theta (⟨D1, a⟩ : Fin (D1 + D2 + 1)).castSucc,
    v = Statlib.HighDim.MatrixAnalysis.opNorm
      ((Theta.W ⟨D1, a⟩).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))}
  have hA_ne : A.Nonempty := by
    obtain ⟨v, I, hI, J, hJ, hv⟩ := hΘ.1
    refine ⟨Statlib.HighDim.MatrixAnalysis.opNorm (W2'.submatrix (Fin.cast (by
          show p (D1 + 1) = p2 1
          have h1 : p (D1 + 1) = p2 (D1 + 1 - D1) := hpgt (D1 + 1) (by omega)
          have h2 : D1 + 1 - D1 = 0 + 1 := by omega
          rw [h1, h2]) ∘ I.orderEmbOfFin rfl) id), ?_⟩
    rw [hA]; exact ⟨I, hI, rfl⟩
  have hB_ne : B.Nonempty := by
    obtain ⟨v, I, hI, J, hJ, hv⟩ := hΘ.1
    refine ⟨Statlib.HighDim.MatrixAnalysis.opNorm
        (W1.submatrix id (Fin.cast (hple D1 (by omega)) ∘ J.orderEmbOfFin rfl)), ?_⟩
    rw [hB]; exact ⟨J, hJ, rfl⟩
  have hA_bdd : BddAbove A := by
    classical
    let f : Finset (Fin (p (D1 + 1))) → ℝ := fun I =>
      Statlib.HighDim.MatrixAnalysis.opNorm (W2'.submatrix (Fin.cast (by
        have h1 : p (D1 + 1) = p2 (D1 + 1 - D1) := hpgt (D1 + 1) (by omega)
        have h2 : D1 + 1 - D1 = 0 + 1 := by omega
        rw [h1, h2]) ∘ I.orderEmbOfFin rfl) id)
    let F : Finset (Finset (Fin (p (D1 + 1)))) := Ifam Theta (⟨D1, a⟩ : Fin (D1 + D2 + 1)).succ
    have hiff : ∀ x : ℝ, x ∈ Finset.image f F ↔ x ∈ A := by
      intro x
      rw [hA, Finset.mem_image, Set.mem_setOf_eq]
      exact ⟨fun ⟨I, hI, hx⟩ => ⟨I, hI, hx.symm⟩, fun ⟨I, hI, hx⟩ => ⟨I, hI, hx.symm⟩⟩
    exact (Set.Finite.ofFinset (p := A) (Finset.image f F) hiff).bddAbove
  have hB_bdd : BddAbove B := by
    classical
    let g : Finset (Fin (p D1)) → ℝ := fun J =>
      Statlib.HighDim.MatrixAnalysis.opNorm
        (W1.submatrix id (Fin.cast (hple D1 (by omega)) ∘ J.orderEmbOfFin rfl))
    let G : Finset (Finset (Fin (p D1))) := Ifam Theta (⟨D1, a⟩ : Fin (D1 + D2 + 1)).castSucc
    have hiff : ∀ x : ℝ, x ∈ Finset.image g G ↔ x ∈ B := by
      intro x
      rw [hB, Finset.mem_image, Set.mem_setOf_eq]
      exact ⟨fun ⟨J, hJ, hx⟩ => ⟨J, hJ, hx.symm⟩, fun ⟨J, hJ, hx⟩ => ⟨J, hJ, hx.symm⟩⟩
    exact (Set.Finite.ofFinset (p := B) (Finset.image g G) hiff).bddAbove
  have hA_nn : ∀ x ∈ A, 0 ≤ x := by
    intro x hx
    rw [hA] at hx
    simp only [Set.mem_setOf_eq] at hx
    obtain ⟨I, -, rfl⟩ := hx
    exact (statopia_math_node_2107152695_e125b1dd _ _ _).1
  have hB_nn : ∀ x ∈ B, 0 ≤ x := by
    intro x hx
    rw [hB] at hx
    simp only [Set.mem_setOf_eq] at hx
    obtain ⟨J, -, rfl⟩ := hx
    exact (statopia_math_node_2107152695_e125b1dd _ _ _).1
  have hS_le : ∀ s ∈ S, ∃ x ∈ A, ∃ y ∈ B, s ≤ x * y := by
    intro s hs
    obtain ⟨I, hI, J, hJ, rfl⟩ := hs
    refine ⟨Statlib.HighDim.MatrixAnalysis.opNorm (W2'.submatrix (Fin.cast (by
          show p (D1 + 1) = p2 1
          have h1 : p (D1 + 1) = p2 (D1 + 1 - D1) := hpgt (D1 + 1) (by omega)
          have h2 : D1 + 1 - D1 = 0 + 1 := by omega
          rw [h1, h2]) ∘ I.orderEmbOfFin rfl) id), ?_,
      Statlib.HighDim.MatrixAnalysis.opNorm
        (W1.submatrix id (Fin.cast (hple D1 (by omega)) ∘ J.orderEmbOfFin rfl)), ?_,
      key I J hI hJ⟩
    · rw [hA]; exact ⟨I, hI, rfl⟩
    · rw [hB]; exact ⟨J, hJ, rfl⟩
  have hprod : sSup S ≤ sSup A * sSup B :=
    (statopia_math_node_3091622321_e0e86d06 A B S hA_ne hB_ne hA_bdd hB_bdd hA_nn hB_nn
      hΘ.1 hS_le).2.1
  have hA_bound : sSup A ≤ ssnp Theta2 ⟨0, c⟩ := by
    rw [hA]
    exact statopia_math_node_3708324043_e4e29ab8 D1 D2 p1 p2 Theta1 Theta2 hcomp p Theta
      hple hpgt hWmid hBmid c
  have hB_bound : sSup B ≤ ssnp Theta1 ⟨D1, b⟩ := by
    rw [hB]
    exact statopia_math_node_3288077502_7f4466dc D1 D2 p1 p2 Theta1 Theta2 hcomp p Theta
      hple hpgt hWlow hblow hWmid hBmid b
  have hB_nonneg : 0 ≤ sSup B := by
    obtain ⟨bb, hbb⟩ := hB_ne
    exact le_trans (hB_nn bb hbb) (le_csSup hB_bdd hbb)
  calc sSup S ≤ sSup A * sSup B := hprod
    _ ≤ ssnp Theta2 ⟨0, c⟩ * ssnp Theta1 ⟨D1, b⟩ :=
        mul_le_mul hA_bound hB_bound hB_nonneg hΘ2.2.2.2.2
    _ = ssnp Theta1 ⟨D1, b⟩ * ssnp Theta2 ⟨0, c⟩ := mul_comm _ _
  /- @proof-region region.target-node.session.3aca20397b43d947 end -/

end Statlib.Imported

