import Lean
import ProverJobs.job_paper_32b118b64eef422e8d4461aec6a4f567.Vocabulary
import ProverJobs.job_paper_32b118b64eef422e8d4461aec6a4f567.Base
import ProverJobs.job_paper_32b118b64eef422e8d4461aec6a4f567.ProvedNodes.Node_1316805960_8794e381_fe66c76a

namespace PaperProofTasks.job_paper_32b118b64eef422e8d4461aec6a4f567

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32b118b64eef422e8d4461aec6a4f567.Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem empirical_first_crossing_20f4319c : ∀ {n : ℕ}
    (x w : Fin (n + 1) → ℝ)
    (hNonneg : ∀ j : Fin (n + 1), 0 ≤ w j)
    (hSum : (∑ j : Fin (n + 1), w j) = 1)
    (alpha : ℝ) (hAlphaPos : 0 < alpha) (hAlphaLe : alpha ≤ 1),
    let a : Fin (n + 1) → EReal := fun j => (x j : EReal)
    let G : Measure EReal := lcpA1EmpiricalLaw w a
    ∃ i : Fin (n + 1),
      lcpA1Quantile alpha G = a i ∧ alpha ≤ G.real (Set.Iic (a i)) := by
  /- @proof-region region.target-node.session.2f2084f635824be2 begin -/
  classical
  intro n x w hNonneg hSum alpha hAlphaPos hAlphaLe a G
  have hMass (t : EReal) : G.real (Set.Iic t) =
      ∑ j : Fin (n + 1), (if a j ≤ t then w j else 0) :=
    empirical_lower_ray_mass_8794e381 w a hNonneg t
  let S : Finset EReal := Finset.univ.image a
  have ha (j : Fin (n + 1)) : a j ∈ S :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hS : S.Nonempty := ⟨a (Fin.last n), ha (Fin.last n)⟩
  let m := S.max' hS
  have hm : m ∈ S := Finset.max'_mem S hS
  have hAll (j : Fin (n + 1)) : a j ≤ m := Finset.le_max' S (a j) (ha j)
  have hmMass : G.real (Set.Iic m) = 1 := by
    rw [hMass]
    simpa only [if_pos (hAll _)] using hSum
  let R := S.filter (fun s => alpha ≤ G.real (Set.Iic s))
  have hR : R.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, hmMass ▸ hAlphaLe⟩⟩
  let r := R.min' hR
  have hr := Finset.mem_filter.mp (Finset.min'_mem R hR)
  have hLower (t : EReal) (ht : alpha ≤ G.real (Set.Iic t)) : r ≤ t := by
    let U := S.filter (fun s => s ≤ t)
    by_cases hU : U.Nonempty
    · let u := U.max' hU
      have hu := Finset.mem_filter.mp (Finset.max'_mem U hU)
      have hSame : G.real (Set.Iic t) = G.real (Set.Iic u) := by
        rw [hMass, hMass]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : a j ≤ t
        · have hju : a j ≤ u :=
            Finset.le_max' U (a j) (Finset.mem_filter.mpr ⟨ha j, hj⟩)
          simp only [if_pos hj, if_pos hju]
        · have hju : ¬ a j ≤ u := fun h => hj (le_trans h hu.2)
          simp only [if_neg hj, if_neg hju]
      have huR : u ∈ R := Finset.mem_filter.mpr ⟨hu.1, hSame ▸ ht⟩
      exact le_trans (Finset.min'_le R u huR) hu.2
    · have hNone (j : Fin (n + 1)) : ¬ a j ≤ t :=
        fun hj => hU ⟨a j, Finset.mem_filter.mpr ⟨ha j, hj⟩⟩
      have hZero : G.real (Set.Iic t) = 0 := by
        rw [hMass]
        simp [hNone]
      exact False.elim (not_le_of_gt hAlphaPos (hZero ▸ ht))
  have hQuant : lcpA1Quantile alpha G = r := by
    unfold lcpA1Quantile
    apply le_antisymm
    · exact sInf_le (s := {t : EReal | alpha ≤ G.real (Set.Iic t)}) hr.2
    · exact le_sInf hLower
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr.1
  exact ⟨i, hQuant.trans hi.symm, hi.symm ▸ hr.2⟩
  /- @proof-region region.target-node.session.2f2084f635824be2 end -/

end Statlib.Imported

