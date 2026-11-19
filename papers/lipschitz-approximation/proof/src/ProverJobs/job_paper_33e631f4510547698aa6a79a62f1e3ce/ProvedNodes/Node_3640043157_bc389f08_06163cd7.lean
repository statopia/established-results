import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_147798224_78a819f5_fc2688ae
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_1686142488_06135b24_5df2c846
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2107152695_e125b1dd_5d101689
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_3091622321_e0e86d06_fb442c72
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_3922942111_e4783a41_2f5a9b5d
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_970437916_5c09dcf9_1a3a498d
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
theorem statopia_math_node_3640043157_bc389f08 : ∀ (D1 D2 : ℕ) (p1 p2 : ℕ → ℕ)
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
            rw [h1, h2])) i))
    (hWhigh : ∀ (l : Fin (D1 + D2 + 1)) (hge : ¬ l.val < D1) (hne : ¬ l.val = D1),
      Theta.W l = (Theta2.W ⟨l.val - (D1 + 1) + 1, by omega⟩).submatrix
        (Fin.cast (by
          have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
          have h2 : l.val + 1 - D1 = l.val - (D1 + 1) + 1 + 1 := by omega
          rw [h1, h2]))
        (Fin.cast (by
          have h1 : p l.val = p2 (l.val - D1) := hpgt l.val (by omega)
          have h2 : l.val - D1 = l.val - (D1 + 1) + 1 := by omega
          rw [h1, h2])))
    (hBhigh : ∀ (l : Fin (D1 + D2 + 1)) (hge : ¬ l.val < D1) (hne : ¬ l.val = D1),
      Theta.b l = fun i => Theta2.b ⟨l.val - (D1 + 1) + 1, by omega⟩
        ((Fin.cast (by
          have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
          have h2 : l.val + 1 - D1 = l.val - (D1 + 1) + 1 + 1 := by omega
          rw [h1, h2])) i)),
    rho Theta ≤ rho Theta2 * rho Theta1 := by
  /- @proof-region region.target-node.session.42feadb0aa039126 begin -/
  intro D1 D2 p1 p2 Theta1 Theta2 hcomp p Theta hple hpgt hWlow hblow hWmid hBmid hWhigh hBhigh
  classical
  have hlow : ∀ (k : ℕ) (hk : k < D1) (a : k < D1 + D2 + 1) (b : k < D1 + 1),
      ssnp Theta ⟨k, a⟩ = ssnp Theta1 ⟨k, b⟩ :=
    statopia_math_node_3922942111_e4783a41 D1 D2 p1 Theta1 p Theta hple hWlow hblow
  have hhigh : ∀ (k : ℕ) (hk : k < D2) (a : D1 + 1 + k < D1 + D2 + 1) (b : k + 1 < D2 + 1),
      ssnp Theta ⟨D1 + 1 + k, a⟩ ≤ ssnp Theta2 ⟨k + 1, b⟩ :=
    statopia_math_node_147798224_78a819f5 D1 D2 p1 p2 Theta1 Theta2 hcomp p Theta
      hple hpgt hWmid hBmid hWhigh hBhigh
  have hmid : ∀ (a : D1 < D1 + D2 + 1) (b : D1 < D1 + 1) (c : 0 < D2 + 1),
      ssnp Theta ⟨D1, a⟩ ≤ ssnp Theta1 ⟨D1, b⟩ * ssnp Theta2 ⟨0, c⟩ :=
    statopia_math_node_970437916_5c09dcf9 D1 D2 p1 p2 Theta1 Theta2 hcomp p Theta
      hple hpgt hWlow hblow hWmid hBmid
  have hTnn : ∀ j : Fin (D1 + D2 + 1), 0 ≤ ssnp Theta j :=
    fun j => (statopia_math_node_97128302_b476d2fe (D1 + D2) p Theta j).2.2.2.2
  have h1nn : ∀ j : Fin (D1 + 1), 0 ≤ ssnp Theta1 j :=
    fun j => (statopia_math_node_97128302_b476d2fe D1 p1 Theta1 j).2.2.2.2
  have h2nn : ∀ j : Fin (D2 + 1), 0 ≤ ssnp Theta2 j :=
    fun j => (statopia_math_node_97128302_b476d2fe D2 p2 Theta2 j).2.2.2.2
  set G : ℕ → ℝ := fun k => if h : k < D1 + D2 + 1 then ssnp Theta ⟨k, h⟩ else 0 with hG
  set G1 : ℕ → ℝ := fun k => if h : k < D1 + 1 then ssnp Theta1 ⟨k, h⟩ else 0 with hG1
  set G2 : ℕ → ℝ := fun k => if h : k < D2 + 1 then ssnp Theta2 ⟨k, h⟩ else 0 with hG2
  have hGk : ∀ (k : ℕ) (hk : k < D1 + D2 + 1), G k = ssnp Theta ⟨k, hk⟩ := by
    intro k hk
    rw [hG]
    exact dif_pos hk
  have hG1k : ∀ (k : ℕ) (hk : k < D1 + 1), G1 k = ssnp Theta1 ⟨k, hk⟩ := by
    intro k hk
    rw [hG1]
    exact dif_pos hk
  have hG2k : ∀ (k : ℕ) (hk : k < D2 + 1), G2 k = ssnp Theta2 ⟨k, hk⟩ := by
    intro k hk
    rw [hG2]
    exact dif_pos hk
  have hconvT : (∏ j : Fin (D1 + D2 + 1), ssnp Theta j) =
      ∏ k ∈ Finset.range (D1 + D2 + 1), G k := by
    rw [← Fin.prod_univ_eq_prod_range G (D1 + D2 + 1)]
    exact Finset.prod_congr rfl (fun j _ => (hGk (j : ℕ) j.isLt).symm)
  have hconv1 : (∏ j : Fin (D1 + 1), ssnp Theta1 j) =
      ∏ k ∈ Finset.range (D1 + 1), G1 k := by
    rw [← Fin.prod_univ_eq_prod_range G1 (D1 + 1)]
    exact Finset.prod_congr rfl (fun j _ => (hG1k (j : ℕ) j.isLt).symm)
  have hconv2 : (∏ j : Fin (D2 + 1), ssnp Theta2 j) =
      ∏ k ∈ Finset.range (D2 + 1), G2 k := by
    rw [← Fin.prod_univ_eq_prod_range G2 (D2 + 1)]
    exact Finset.prod_congr rfl (fun j _ => (hG2k (j : ℕ) j.isLt).symm)
  have hsplit : ∀ (n m : ℕ) (g : ℕ → ℝ),
      (∏ k ∈ Finset.range (n + m), g k)
        = (∏ k ∈ Finset.range n, g k) * (∏ k ∈ Finset.range m, g (n + k)) := by
    intro n m g
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : n + (m + 1) = n + m + 1 := by omega
      rw [h1, Finset.prod_range_succ, ih, Finset.prod_range_succ, mul_assoc]
  have hGnn : ∀ k : ℕ, 0 ≤ G k := by
    intro k
    by_cases hk : k < D1 + D2 + 1
    · rw [hGk k hk]; exact hTnn ⟨k, hk⟩
    · simp only [hG, dif_neg hk]; exact le_refl 0
  have hG1nn : ∀ k : ℕ, 0 ≤ G1 k := by
    intro k
    by_cases hk : k < D1 + 1
    · rw [hG1k k hk]; exact h1nn ⟨k, hk⟩
    · simp only [hG1, dif_neg hk]; exact le_refl 0
  have hG2nn : ∀ k : ℕ, 0 ≤ G2 k := by
    intro k
    by_cases hk : k < D2 + 1
    · rw [hG2k k hk]; exact h2nn ⟨k, hk⟩
    · simp only [hG2, dif_neg hk]; exact le_refl 0
  have hlowG : ∀ k ∈ Finset.range D1, G k ≤ G1 k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h1 : k < D1 + D2 + 1 := by omega
    have h2 : k < D1 + 1 := by omega
    rw [hGk k h1, hG1k k h2, hlow k hk h1 h2]
  have hhighG : ∀ k ∈ Finset.range D2, G (D1 + 1 + k) ≤ G2 (k + 1) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h1 : D1 + 1 + k < D1 + D2 + 1 := by omega
    have h2 : k + 1 < D2 + 1 := by omega
    rw [hGk (D1 + 1 + k) h1, hG2k (k + 1) h2]
    exact hhigh k hk h1 h2
  have hmidG : G D1 ≤ G1 D1 * G2 0 := by
    have h1 : D1 < D1 + D2 + 1 := by omega
    have h2 : D1 < D1 + 1 := by omega
    have h3 : 0 < D2 + 1 := by omega
    rw [hGk D1 h1, hG1k D1 h2, hG2k 0 h3]
    exact hmid h1 h2 h3
  have hGmid : (∏ k ∈ Finset.range (D1 + 1), G k) = (∏ k ∈ Finset.range D1, G k) * G D1 := by
    rw [hsplit D1 1 G, Finset.prod_range_one, Nat.add_zero]
  have hG1mid : (∏ k ∈ Finset.range (D1 + 1), G1 k) = (∏ k ∈ Finset.range D1, G1 k) * G1 D1 := by
    rw [hsplit D1 1 G1, Finset.prod_range_one, Nat.add_zero]
  have hG2mid : (∏ k ∈ Finset.range (D2 + 1), G2 k)
      = G2 0 * (∏ k ∈ Finset.range D2, G2 (k + 1)) := by
    rw [show D2 + 1 = 1 + D2 from by omega, hsplit 1 D2 G2, Finset.prod_range_one]
    rw [Finset.prod_congr rfl
      (fun k (_ : k ∈ Finset.range D2) => by rw [Nat.add_comm 1 k])]
  have hGsplit : (∏ k ∈ Finset.range (D1 + D2 + 1), G k)
      = (∏ k ∈ Finset.range D1, G k) * G D1 * (∏ k ∈ Finset.range D2, G (D1 + 1 + k)) := by
    rw [show D1 + D2 + 1 = (D1 + 1) + D2 from by omega, hsplit (D1 + 1) D2 G, hGmid]
  have hTprod : rho Theta = ∏ k ∈ Finset.range (D1 + D2 + 1), G k := by
    show (∏ j : Fin (D1 + D2 + 1), ssnp Theta j) = ∏ k ∈ Finset.range (D1 + D2 + 1), G k
    exact hconvT
  have hRHS : rho Theta2 * rho Theta1
      = (∏ k ∈ Finset.range D1, G1 k) * (G1 D1 * G2 0) * (∏ k ∈ Finset.range D2, G2 (k + 1)) := by
    have h2 : rho Theta2 = G2 0 * (∏ k ∈ Finset.range D2, G2 (k + 1)) := by
      show (∏ j : Fin (D2 + 1), ssnp Theta2 j) = G2 0 * (∏ k ∈ Finset.range D2, G2 (k + 1))
      rw [hconv2, hG2mid]
    have h1 : rho Theta1 = (∏ k ∈ Finset.range D1, G1 k) * G1 D1 := by
      show (∏ j : Fin (D1 + 1), ssnp Theta1 j) = (∏ k ∈ Finset.range D1, G1 k) * G1 D1
      rw [hconv1, hG1mid]
    rw [h2, h1]
    ring
  rw [hTprod, hRHS, hGsplit]
  have hA : (∏ k ∈ Finset.range D1, G k) ≤ (∏ k ∈ Finset.range D1, G1 k) := by
    apply Finset.prod_le_prod
    · intro k _
      exact hGnn k
    · intro k hk
      exact hlowG k hk
  have hA' : 0 ≤ (∏ k ∈ Finset.range D1, G1 k) := Finset.prod_nonneg (fun k _ => hG1nn k)
  have hB : (∏ k ∈ Finset.range D2, G (D1 + 1 + k)) ≤ (∏ k ∈ Finset.range D2, G2 (k + 1)) := by
    apply Finset.prod_le_prod
    · intro k _
      exact hGnn (D1 + 1 + k)
    · intro k hk
      exact hhighG k hk
  have hAB : (∏ k ∈ Finset.range D1, G k) * G D1
      ≤ (∏ k ∈ Finset.range D1, G1 k) * (G1 D1 * G2 0) :=
    mul_le_mul hA hmidG (hGnn D1) hA'
  have hAB' : 0 ≤ (∏ k ∈ Finset.range D1, G1 k) * (G1 D1 * G2 0) :=
    mul_nonneg hA' (mul_nonneg (hG1nn D1) (hG2nn 0))
  exact mul_le_mul hAB hB (Finset.prod_nonneg (fun k _ => hGnn (D1 + 1 + k))) hAB'
  /- @proof-region region.target-node.session.42feadb0aa039126 end -/

end Statlib.Imported

