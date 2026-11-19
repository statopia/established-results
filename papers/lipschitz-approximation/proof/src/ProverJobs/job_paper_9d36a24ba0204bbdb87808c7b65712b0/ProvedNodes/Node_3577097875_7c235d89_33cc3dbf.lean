import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_3577097875_7c235d89 : ∀ (n : ℕ) (b : Fin n → ℝ),
    admissibleIdx (Matrix.of fun r s : Fin n => (if r = s then (1 : ℝ) else 0)) b =
        (Finset.univ : Finset (Fin n)).powerset ∧
      (∀ Irows Jcols : Finset (Finset (Fin n)),
        ssnpNorm Irows Jcols
          (Matrix.of fun r s : Fin n => (if r = s then (1 : ℝ) else 0)) ≤ 1) ∧
      (∀ Jcols : Finset (Finset (Fin n)),
        ssnpNorm
            (admissibleIdx
              (Matrix.of fun r s : Fin n => (if r = s then (1 : ℝ) else 0)) b)
            Jcols
            (Matrix.of fun r s : Fin n => (if r = s then (1 : ℝ) else 0)) ≤ 1) := by
  /- @proof-region region.target-node.session.5b0f2b07973b735d begin -/
  intro n b
  classical
  have hI : admissibleIdx (Matrix.of (fun r s : Fin n => if r = s then (1 : ℝ) else 0)) b
      = (Finset.univ : Finset (Fin n)).powerset := by
    unfold admissibleIdx
    apply Finset.filter_true_of_mem
    intro I hI i hi j hj hij hp
    have h1 : ((Matrix.of (fun r s : Fin n => if r = s then (1 : ℝ) else 0)) i) i = 1 := by
      simp
    have h2 : (-(Matrix.of (fun r s : Fin n => if r = s then (1 : ℝ) else 0)) j) i = 0 := by
      simp [show ¬ ((j : Fin n) = i) from fun h => hij h.symm]
    have hval : ((Matrix.of (fun r s : Fin n => if r = s then (1 : ℝ) else 0)) i) i
        = (-(Matrix.of (fun r s : Fin n => if r = s then (1 : ℝ) else 0)) j) i := by
      simpa using congrArg (fun p : (Fin n → ℝ) × ℝ => p.1 i) hp
    rw [h1, h2] at hval
    norm_num at hval
  have hOp : ∀ (Irows Jcols : Finset (Finset (Fin n))),
      ssnpNorm Irows Jcols (Matrix.of (fun r s : Fin n => if r = s then (1 : ℝ) else 0)) ≤ 1 := by
    intro Irows Jcols
    unfold ssnpNorm
    apply Real.sSup_le
    · intro c hc
      obtain ⟨I, hI, J, hJ, hcE⟩ := hc
      rw [hcE]
      unfold opNormSpectral
      apply Real.sSup_le
      · intro d hd
        obtain ⟨x, hx, hdeq⟩ := hd
        rw [hdeq]
        simp only [Matrix.submatrix_apply, Matrix.of_apply]
        let g : Fin n → ℝ := fun k => ∑ j : ↥J, (if (j : Fin n) = k then (1:ℝ) else 0) * x j
        have hg : ∀ k : Fin n, g k = ∑ j : ↥J, (if (j : Fin n) = k then (1:ℝ) else 0) * x j :=
          fun k => rfl
        have hg_mem : ∀ (k : Fin n) (hk : k ∈ J), g k = x ⟨k, hk⟩ := by
          intro k hk
          rw [hg k]
          have hstep : ∀ j : ↥J, (if (↑j : Fin n) = k then (1:ℝ) else 0) * x j
              = (if (⟨k, hk⟩ : ↥J) = j then (1:ℝ) else 0) * x j := by
            intro j
            have hiff : ((↑j : Fin n) = k) ↔ ((⟨k, hk⟩ : ↥J) = j) := by
              rw [Subtype.ext_iff]
              exact ⟨fun h => h.symm, fun h => h.symm⟩
            by_cases h : (↑j : Fin n) = k
            · rw [if_pos h, if_pos (hiff.mp h)]
            · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]
          rw [Finset.sum_congr rfl (fun j _ => hstep j)]
          rw [Finset.sum_boole_mul (Finset.univ : Finset ↥J) x ⟨k, hk⟩]
          simp
        have hg_off : ∀ k : Fin n, k ∉ J → g k = 0 := by
          intro k hk
          rw [hg k]
          apply Finset.sum_eq_zero
          intro j _
          have hjk : ¬ ((↑j : Fin n) = k) := fun h => hk (h ▸ j.property)
          simp [hjk]
        have hInner : ∀ i : ↥I,
            (∑ j : ↥J, (if (↑i : Fin n) = (↑j : Fin n) then (1:ℝ) else 0) * x j) = g (↑i) := by
          intro i
          rw [hg (↑i)]
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : (↑i : Fin n) = (↑j : Fin n)
          · rw [if_pos h, if_pos h.symm]
          · rw [if_neg h, if_neg (fun h' => h h'.symm)]
        have hseq : (∑ i : ↥I, (∑ j : ↥J, (if (↑i : Fin n) = (↑j : Fin n) then (1:ℝ) else 0) * x j) ^ 2)
            = ∑ i : ↥I, (g (↑i))^2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hInner i]
        have hD : ∑ i : ↥I, (g (↑i))^2 ≤ ∑ k : Fin n, (g k)^2 := by
          rw [Finset.univ_eq_attach I]
          rw [Finset.sum_attach I (fun k : Fin n => (g k)^2)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
            (fun k _ _ => sq_nonneg (g k))
        have hE1 : ∑ k : Fin n, (g k)^2 = ∑ k ∈ J, (g k)^2 := by
          symm
          apply Finset.sum_subset (Finset.subset_univ J)
          intro k _ hk
          rw [hg_off k hk]
          simp
        have hE2 : ∑ k ∈ J, (g k)^2 = ∑ j : ↥J, x j^2 := by
          rw [← Finset.sum_attach J (fun k : Fin n => (g k)^2)]
          rw [Finset.univ_eq_attach J]
          apply Finset.sum_congr rfl
          intro a _
          have hga : g (↑a) = x a := by
            have h1 := hg_mem (↑a) a.property
            rwa [show (⟨(↑a : Fin n), a.property⟩ : ↥J) = a from Subtype.ext rfl] at h1
          rw [hga]
        have hS1 : (∑ i : ↥I, (∑ j : ↥J, (if (↑i : Fin n) = (↑j : Fin n) then (1:ℝ) else 0) * x j) ^ 2) ≤ 1 := by
          rw [hseq]
          calc ∑ i : ↥I, (g (↑i))^2 ≤ ∑ k : Fin n, (g k)^2 := hD
            _ = ∑ k ∈ J, (g k)^2 := hE1
            _ = ∑ j : ↥J, x j^2 := hE2
            _ = 1 := hx
        have hsqrt := Real.sqrt_le_sqrt hS1
        rw [Real.sqrt_one] at hsqrt
        exact hsqrt
      · norm_num
    · norm_num
  exact ⟨hI, hOp, fun Jcols =>
    hOp (admissibleIdx (Matrix.of (fun r s : Fin n => if r = s then (1 : ℝ) else 0)) b) Jcols⟩
  /- @proof-region region.target-node.session.5b0f2b07973b735d end -/

end Statlib.Imported

