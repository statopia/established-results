import Lean
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Vocabulary
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Base
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.ProvedNodes.Node_1350523777_4d19f358_25b46032
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.ProvedNodes.Node_2792041254_852727d7_4572d620
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.ProvedNodes.Node_967210377_f5633a64_1384d9b5

namespace PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3546815664_7bf71993 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s) (B : ℝ) (hB : 0 ≤ B)
    (f : (Fin d → ℝ) → ℝ) (hf : MemHolderWithin d s B f)
    (w : Fin d → ℕ) (ell : Fin d) (p : ℝ) (hp_pos : 0 < p) (hp_le : p ≤ 1)
    (hws : (∑ k : Fin d, (w k : ℝ)) + p < s)
    (y y' : Fin d → ℝ) (hy : y ∈ unitCube d) (hy' : y' ∈ unitCube d)
    (t : ℝ) (ht : |t| ≤ 1)
    (hshift : y' = y + t • (Pi.single ell (1 : ℝ) : Fin d → ℝ)),
    |mixedPartialWithin d w f y' - mixedPartialWithin d w f y| ≤ B * Real.rpow |t| p := by
  /- @proof-region region.target-node.session.5c6cd03b0e793f3f begin -/
  intro d hd s hs B hB f hf w l p hp_pos hp_le hws y y' hy hy' t ht hshift
  obtain ⟨halpha_pos, halpha_le, hs_le⟩ :=
    (statopia_math_node_967210377_f5633a64 d hd s hs B hB f (fun _ => 1)
      (fun _ => by norm_num) (fun _ => (1 : ℝ) / 2) (fun _ => by norm_num)
      (fun _ => (0 : ℝ))).1
  obtain ⟨hdich, -⟩ :=
    (statopia_math_node_967210377_f5633a64 d hd s hs B hB f (fun _ => 1)
      (fun _ => by norm_num) (fun _ => (1 : ℝ) / 2) (fun _ => by norm_num)
      (fun _ => (0 : ℝ))).2
  obtain ⟨hWle, hWcase⟩ := hdich w p hp_pos hp_le hws
  have hzero : t = 0 → |mixedPartialWithin d w f y' - mixedPartialWithin d w f y| ≤ B * Real.rpow |t| p := by
    intro htz
    have hyy : y' = y := by rw [hshift, htz, zero_smul, add_zero]
    rw [hyy, sub_self, abs_zero]
    simp [htz, hp_pos.ne']
  by_cases ht0 : t = 0
  · exact hzero ht0
  · have hsingle : ∀ k : Fin d, (Pi.single l (1 : ℝ) : Fin d → ℝ) k = if k = l then 1 else 0 := by
      intro k
      by_cases hk : k = l
      · rw [if_pos hk, hk]
        simp
      · rw [if_neg hk]
        simp [hk]
    have hcoord : ∀ k : Fin d, y' k - y k = if k = l then t else 0 := by
      intro k
      have h2 : y' k = y k + t * (Pi.single l (1 : ℝ) : Fin d → ℝ) k := by
        have h1 := congrFun hshift k
        simpa using h1
      by_cases hk : k = l
      · have h3 : (Pi.single l (1 : ℝ) : Fin d → ℝ) k = 1 := by
          rw [hsingle k, if_pos hk]
        rw [h3, mul_one] at h2
        rw [if_pos hk]
        linarith
      · have h3 : (Pi.single l (1 : ℝ) : Fin d → ℝ) k = 0 := by
          rw [hsingle k, if_neg hk]
        rw [h3, mul_zero, add_zero] at h2
        rw [if_neg hk]
        linarith
    have hne : y' ≠ y := by
      intro h
      apply ht0
      have hl := hcoord l
      rw [h, sub_self, if_pos rfl] at hl
      exact hl.symm
    have holder_case : (∑ k : Fin d, w k) = smoothOrder s → p < s - (smoothOrder s : ℝ) →
        |mixedPartialWithin d w f y' - mixedPartialWithin d w f y| ≤ B * Real.rpow |t| p := by
      intro hWeq hp_lt
      have hdist : l2Norm (y' - y) = |t| := by
        have hterm : ∀ i : Fin d, (y' - y) i ^ 2 = if i = l then t ^ 2 else 0 := by
          intro i
          have hi : (y' - y) i = if i = l then t else 0 := by
            have h := hcoord i
            simpa using h
          rw [hi]
          by_cases hil : i = l
          · rw [if_pos hil, if_pos hil]
          · rw [if_neg hil, if_neg hil]
            norm_num
        have hsum : (∑ i : Fin d, (y' - y) i ^ 2) = t ^ 2 := by
          calc ∑ i : Fin d, (y' - y) i ^ 2
              = ∑ i : Fin d, (if i = l then t ^ 2 else 0) :=
                Finset.sum_congr rfl (fun i _ => hterm i)
            _ = t ^ 2 := by
                rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
                · rw [if_pos rfl]
                · intro b _ hbl
                  rw [if_neg hbl]
        rw [l2Norm, hsum, Real.sqrt_sq_eq_abs]
      have hholder := hf.2.2 w hWeq y' hy' y hy hne
      have hmono : Real.rpow |t| (s - (smoothOrder s : ℝ)) ≤ Real.rpow |t| p :=
        Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ht0) ht (le_of_lt hp_lt)
      calc |mixedPartialWithin d w f y' - mixedPartialWithin d w f y|
          ≤ B * Real.rpow (l2Norm (y' - y)) (s - (smoothOrder s : ℝ)) := hholder
        _ = B * Real.rpow |t| (s - (smoothOrder s : ℝ)) := by rw [hdist]
        _ ≤ B * Real.rpow |t| p := mul_le_mul_of_nonneg_left hmono hB
    rcases hWcase with ⟨hWeq, hp_lt⟩ | hWle'
    · exact holder_case hWeq hp_lt
    · by_cases hW1 : (∑ k : Fin d, w k) + 1 ≤ smoothOrder s
      · have hb : |mixedPartialWithin d w f y' - mixedPartialWithin d w f y| ≤ B * |t| :=
          statopia_math_node_2792041254_852727d7 d hd s hs B hB f hf w l hW1 y y' hy hy' t hshift
        have hpow : |t| ≤ Real.rpow |t| p := by
          have h1 : Real.rpow |t| (1 : ℝ) ≤ Real.rpow |t| p :=
            Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ht0) ht hp_le
          have h2 : Real.rpow |t| (1 : ℝ) = |t| := Real.rpow_one |t|
          rw [h2] at h1
          exact h1
        calc |mixedPartialWithin d w f y' - mixedPartialWithin d w f y|
            ≤ B * |t| := hb
          _ ≤ B * Real.rpow |t| p := mul_le_mul_of_nonneg_left hpow hB
      · have hWeq2 : (∑ k : Fin d, w k) = smoothOrder s := by omega
        have hsum_eq : (∑ k : Fin d, (w k : ℝ)) = ((smoothOrder s : ℕ) : ℝ) := by
          have h := congrArg (fun x : ℕ => (x : ℝ)) hWeq2
          simpa using h
        have h2 : ((smoothOrder s : ℕ) : ℝ) + p < s := by
          rw [← hsum_eq]
          exact hws
        exact holder_case hWeq2 (by linarith)
  /- @proof-region region.target-node.session.5c6cd03b0e793f3f end -/

end Statlib.Imported

