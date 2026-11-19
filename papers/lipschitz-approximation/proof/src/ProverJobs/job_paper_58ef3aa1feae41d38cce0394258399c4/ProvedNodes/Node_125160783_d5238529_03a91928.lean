import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2375902559_1979b8df_f2bb97a4
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2396825819_ee738d60_97b0e6a1
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3513597306_9733da31_8baa5d23
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_788868173_d3fce9fe_c0b1e79b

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
theorem statopia_math_node_125160783_d5238529 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f) (ℓ : Fin d → ℕ) (beta : Fin d → ℝ)
    (hbeta_nonneg : ∀ k, 0 ≤ beta k) (hbeta_le_two : ∀ k, beta k ≤ 2)
    (hbeta_sum_gt : 2 < ∑ k, beta k) (hbeta_sum_lt : (∑ k, beta k) < s),
    ∀ (a : (k : Fin d) → Fin (levK ℓ k)),
      |dCoeff f ℓ a| ≤ (2 : ℝ) ^ d * ∏ k, (mesh ℓ k) ^ (beta k) := by
  /- @proof-region region.target-node.session.98e037a8dd9924fd begin -/
  intro d hd s hs f hf ℓ beta hbeta_nonneg hbeta_le_two hbeta_sum_gt hbeta_sum_lt a
  have hs2 : 2 < s := lt_trans hbeta_sum_gt hbeta_sum_lt
  have hmesh_pos : ∀ k, 0 < mesh ℓ k := by
    intro k
    unfold mesh
    have h1 : (1 : ℝ) ≤ ((levK ℓ k : ℕ) : ℝ) := by
      unfold levK
      push_cast
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le (ℓ k))
    exact inv_pos.mpr (by linarith)
  have hmesh_le_one : ∀ k, mesh ℓ k ≤ 1 := by
    intro k
    have h1 : (1 : ℝ) ≤ ((levK ℓ k : ℕ) : ℝ) := by
      unfold levK
      push_cast
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le (ℓ k))
    have hpos : (0 : ℝ) < ((levK ℓ k : ℕ) : ℝ) := by linarith
    calc mesh ℓ k = 1 / ((levK ℓ k : ℕ) : ℝ) := by
          unfold mesh
          rw [one_div]
      _ ≤ 1 := by rw [div_le_one hpos]; exact h1
  have hn2 : 2 ≤ holderOrder s := by
    have hc : (2 : ℤ) < Int.ceil s := by
      by_contra hcon
      have hle : Int.ceil s ≤ 2 := by omega
      have h1 : s ≤ ((Int.ceil s : ℤ) : ℝ) := Int.le_ceil s
      have h2 : ((Int.ceil s : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hle
      linarith
    have hc' : (2 : ℤ) ≤ Int.ceil s - 1 := by omega
    have h0 : (0 : ℤ) ≤ Int.ceil s - 1 := by omega
    unfold holderOrder
    have h3 : ((2 : ℤ) ≤ (((Int.ceil s - 1).toNat : ℕ) : ℤ)) := by
      rw [Int.toNat_of_nonneg h0]
      exact hc'
    exact_mod_cast h3
  have hP1 := hf.1
  have hP2 := hf.2.1
  have hP3 := hf.2.2
  have hpt : ∀ w : Fin d → ℕ, (∑ k, w k) ≤ holderOrder s → ∀ x ∈ unitCube d,
      |partialDeriv w f x| ≤ 1 := by
    intro w hw x hx
    have h1 : ENNReal.ofReal |partialDeriv w f x| ≤ cubeSup d (partialDeriv w f) := by
      unfold cubeSup
      exact le_iSup (fun y : ↥(unitCube d) => ENNReal.ofReal (|partialDeriv w f y.val|)) ⟨x, hx⟩
    have h2 : ENNReal.ofReal |partialDeriv w f x| ≤ 1 := le_trans h1 (hP2 w hw)
    exact ENNReal.ofReal_le_one.mp h2

  obtain ⟨-, -, -, hdc, hmesh, hmargin, -⟩ :=
    statopia_math_node_2396825819_ee738d60 d hd f ℓ a
  rw [hdc]
  exact statopia_math_node_3513597306_9733da31 d hd s hs f hf beta hbeta_nonneg hbeta_le_two
    hbeta_sum_gt hbeta_sum_lt (mesh ℓ) (fun k => (hmesh k).1) (fun k => (hmesh k).2)
    (fun k => ((a k : ℝ) + 1 / 2) * mesh ℓ k)
    (fun k => (hmargin k (a k)).1) (fun k => (hmargin k (a k)).2)




  /- @proof-region region.target-node.session.98e037a8dd9924fd end -/

end
end Statlib.Imported

