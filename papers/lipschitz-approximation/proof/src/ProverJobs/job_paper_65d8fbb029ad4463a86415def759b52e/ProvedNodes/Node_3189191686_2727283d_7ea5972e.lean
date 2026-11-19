import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_1517503582_c9f86add_0f61a6f2
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2191325594_81b244b5_dee84d2b
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2802703682_072e53e2_538cffb9
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3032003639_d84ac981_252a0dd1
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3353083403_2932e544_476602db

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e





open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3189191686_2727283d : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s) (B : ℝ) (hB : 0 ≤ B)
    (f : (Fin d → ℝ) → ℝ) (hf : Statlib.Imported.IntermediateMixed.MemHolderWithin d s B f)
    (h : Fin d → ℝ) (hh : ∀ k : Fin d, 0 < h k ∧ h k ≤ 1)
    (x0 : Fin d → ℝ)
    (hx0 : ∀ k : Fin d, h k / 2 ≤ x0 k ∧ x0 k ≤ 1 - h k / 2)
    (w : Fin d → ℕ) (ell : Fin d) (q : ℝ) (hq_pos : 0 < q) (hq_lt : q < 2)
    (hws : (∑ k : Fin d, (w k : ℝ)) + q < s)
    (y : Fin d → ℝ) (hy : ∀ k : Fin d, |y k - x0 k| ≤ h k / 2)
    (hy_ell : h ell / 2 ≤ y ell ∧ y ell ≤ 1 - h ell / 2),
    |Statlib.Imported.IntermediateMixed.holderDelta h ell (fun z => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f z) y|
      ≤ B * Real.rpow (h ell) q := by
  /- @proof-region region.target-node.session.f5f0b00de970b616 begin -/
  intro d hd s hs B hB f hf h hh x0 hx0 w ell q hq_pos hq_lt hws y hy hy_ell
  let g : (Fin d → ℝ) → ℝ := fun z => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f z
  have hell_pos : 0 < h ell := (hh ell).1
  have ht_pos : 0 < h ell / 2 := by linarith
  have ht_abs : |h ell / 2| = h ell / 2 := abs_of_pos ht_pos
  have ht_le_one : |h ell / 2| ≤ 1 := by rw [ht_abs]; linarith [(hh ell).2]
  have hy_nonneg : ∀ k : Fin d, 0 ≤ y k := by
    intro k
    have h1 := (abs_le.mp (hy k)).1
    have h2 := (hx0 k).1
    linarith
  have hy_le_one : ∀ k : Fin d, y k ≤ 1 := by
    intro k
    have h1 := (abs_le.mp (hy k)).2
    have h2 := (hx0 k).2
    linarith
  have hyU : y ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
    rw [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc]
    exact ⟨hy_nonneg, hy_le_one⟩
  have hcoord_add_self : ∀ σ : ℝ,
      (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) ell = y ell + σ := by
    intro σ
    simp [Pi.add_apply, Pi.smul_apply]
  have hcoord_add_other : ∀ (σ : ℝ) (k : Fin d), k ≠ ell →
      (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) k = y k := by
    intro σ k hk
    simp [Pi.add_apply, Pi.smul_apply, Pi.single_apply, hk]
  have hcoord_sub_self : ∀ σ : ℝ,
      (y - σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) ell = y ell - σ := by
    intro σ
    simp [Pi.sub_apply, Pi.smul_apply]
  have hcoord_sub_other : ∀ (σ : ℝ) (k : Fin d), k ≠ ell →
      (y - σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) k = y k := by
    intro σ k hk
    simp [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, hk]
  have hplus_nonneg :
      ∀ k : Fin d, 0 ≤ (y + (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) k := by
    intro k
    by_cases hk : k = ell
    · subst hk
      rw [hcoord_add_self]
      linarith [ht_pos, hy_ell.1]
    · rw [hcoord_add_other (h ell / 2) k hk]
      exact hy_nonneg k
  have hplus_le_one :
      ∀ k : Fin d, (y + (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) k ≤ 1 := by
    intro k
    by_cases hk : k = ell
    · subst hk
      rw [hcoord_add_self]
      linarith [hy_ell.2]
    · rw [hcoord_add_other (h ell / 2) k hk]
      exact hy_le_one k
  have hmem_plus :
      (y + (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
    rw [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc]
    exact ⟨hplus_nonneg, hplus_le_one⟩
  have hminus_nonneg :
      ∀ k : Fin d, 0 ≤ (y - (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) k := by
    intro k
    by_cases hk : k = ell
    · subst hk
      rw [hcoord_sub_self]
      linarith [hy_ell.1]
    · rw [hcoord_sub_other (h ell / 2) k hk]
      exact hy_nonneg k
  have hminus_le_one :
      ∀ k : Fin d, (y - (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) k ≤ 1 := by
    intro k
    by_cases hk : k = ell
    · subst hk
      rw [hcoord_sub_self]
      linarith [hy_ell.2, ht_pos]
    · rw [hcoord_sub_other (h ell / 2) k hk]
      exact hy_le_one k
  have hmem_minus :
      (y - (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
    rw [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc]
    exact ⟨hminus_nonneg, hminus_le_one⟩
  by_cases hq1 : q ≤ 1
  · have hinc_plus : |g (y + (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) - g y|
        ≤ B * Real.rpow (h ell / 2) q := by
      have h :=
        statopia_math_node_2802703682_072e53e2 d hd s hs B hB f hf w ell q hq_pos hq1 hws
          y (y + (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) hyU hmem_plus
          (h ell / 2) ht_le_one rfl
      simpa [ht_abs] using h
    have hinc_minus : |g (y - (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) - g y|
        ≤ B * Real.rpow (h ell / 2) q := by
      have h :=
        statopia_math_node_2802703682_072e53e2 d hd s hs B hB f hf w ell q hq_pos hq1 hws
          y (y - (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) hyU hmem_minus
          (-(h ell / 2)) (by rw [abs_neg]; exact ht_le_one) (by rw [neg_smul, sub_eq_add_neg])
      simpa [ht_abs] using h
    have hb1 : |g y - g (y - (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ))|
        ≤ B * Real.rpow (h ell / 2) q := by
      rw [abs_sub_comm]
      exact hinc_minus
    have hb2 : |g y - g (y + (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ))|
        ≤ B * Real.rpow (h ell / 2) q := by
      rw [abs_sub_comm]
      exact hinc_plus
    have key :
        |g y - (1 / 2) * g (y - (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ))
          - (1 / 2) * g (y + (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ))|
          ≤ B * Real.rpow (h ell / 2) q := by
      have hrw :
          g y - (1 / 2) * g (y - (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ))
            - (1 / 2) * g (y + (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ))
            = (1 / 2) * ((g y - g (y - (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
              + (g y - g (y + (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))) := by
        ring
      have hmul :
          abs ((1 / 2 : ℝ) * ((g y - g (y - (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
              + (g y - g (y + (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))))
            = (1 / 2) * abs ((g y - g (y - (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
              + (g y - g (y + (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))) := by
        rw [abs_mul]
        norm_num
      rw [hrw, hmul]
      have hsum :
          abs ((g y - g (y - (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
              + (g y - g (y + (h ell / 2) • (Pi.single ell (1 : ℝ) : Fin d → ℝ))))
            ≤ 2 * (B * Real.rpow (h ell / 2) q) := by
        have h1 := abs_le.mp hb1
        have h2 := abs_le.mp hb2
        rw [abs_le]
        constructor <;> linarith
      nlinarith [hsum]
    have hrpow_le : Real.rpow (h ell / 2) q ≤ Real.rpow (h ell) q :=
      Real.rpow_le_rpow (le_of_lt ht_pos) (by linarith) (le_of_lt hq_pos)
    exact le_trans key (mul_le_mul_of_nonneg_left hrpow_le hB)
  · exact statopia_math_node_2191325594_81b244b5 d hd s hs B hB f hf h hh x0 hx0 w ell q
      hq_pos (lt_of_not_ge hq1) hq_lt hws y hy hy_ell
  /- @proof-region region.target-node.session.f5f0b00de970b616 end -/

end Statlib.Imported
end

