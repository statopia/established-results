import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
open Statlib.Imported (vTentLvl vTent)
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported (tent mesh levK nodeCoord DiffSign)

theorem safe_cross_tent_eq_vTentLvl (d : ℕ) (ℓ : Fin d→ℕ) (k : Fin d)
    (a : Fin (levK ℓ k)) (x : ℝ) : tent ℓ k a x=vTentLvl (ℓ k) (a:ℕ) x := by
  have hpos : (0:ℝ) < mesh ℓ k := by unfold mesh levK;positivity
  have htent : ∀ c : Fin (levK ℓ k), ∀ x : ℝ,
      tent ℓ k c x = max 0 (mesh ℓ k / 2 - |x - nodeCoord ℓ k c DiffSign.zero|) := by
    intro c x
    unfold tent
    simp only [nodeCoord]
    have hz : ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) - ((c:ℕ):ℝ) * mesh ℓ k = mesh ℓ k / 2 := by ring
    have hp : ((((c:ℕ):ℝ) + 1) * mesh ℓ k) - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) = mesh ℓ k / 2 := by ring
    by_cases h1 : x ∈ Set.Icc (((c:ℕ):ℝ) * mesh ℓ k) ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k)
    · rw [if_pos h1]
      obtain ⟨hx1, hx2⟩ := h1
      have habs : |x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k)| = ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) - x := by
        rw [abs_of_nonpos (by linarith : x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) ≤ 0)]; ring
      rw [habs, max_eq_right (by linarith [hz] : (0:ℝ) ≤ mesh ℓ k / 2 - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k - x))]
      linarith [hz]
    · by_cases h2 : x ∈ Set.Icc ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) ((((c:ℕ):ℝ) + 1) * mesh ℓ k)
      · rw [if_neg h1, if_pos h2]
        obtain ⟨hx1, hx2⟩ := h2
        have habs : |x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k)| = x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) := by
          rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k))]
        rw [habs, max_eq_right (by linarith [hp] : (0:ℝ) ≤ mesh ℓ k / 2 - (x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k)))]
        linarith [hp]
      · rw [if_neg h1, if_neg h2]
        have h1' : x < ((c:ℕ):ℝ) * mesh ℓ k ∨ ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) < x := by
          simpa only [Set.mem_Icc, not_and_or, not_le] using h1
        have h2' : x < ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) ∨ ((((c:ℕ):ℝ) + 1) * mesh ℓ k) < x := by
          simpa only [Set.mem_Icc, not_and_or, not_le] using h2
        have hoff : x < ((c:ℕ):ℝ) * mesh ℓ k ∨ ((((c:ℕ):ℝ) + 1) * mesh ℓ k) < x := by
          rcases h1' with hh | hh
          · exact Or.inl hh
          · rcases h2' with hh2 | hh2
            · exact absurd hh2 (by linarith)
            · exact Or.inr hh2
        have hle : mesh ℓ k / 2 - |x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k)| ≤ 0 := by
          rcases hoff with hlt | hgt
          · have habs : |x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k)| = ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) - x := by
              rw [abs_of_neg (by linarith : x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) < 0)]; ring
            rw [habs]; linarith [hz]
          · have habs : |x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k)| = x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k) := by
              rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - ((((c:ℕ):ℝ) + 1/2) * mesh ℓ k))]
            rw [habs]; linarith [hp]
        rw [max_eq_left hle]
  rw [htent a x,vTentLvl,vTent,zpow_neg,zpow_natCast]
  have hmesh : mesh ℓ k=((2:ℝ)^(ℓ k))⁻¹ := by simp only[mesh,levK,Nat.cast_pow,Nat.cast_ofNat]
  rw [hmesh]
  simp only [nodeCoord,hmesh]
  exact max_comm _ _

end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.safe_cross_tent_eq_vTentLvl

