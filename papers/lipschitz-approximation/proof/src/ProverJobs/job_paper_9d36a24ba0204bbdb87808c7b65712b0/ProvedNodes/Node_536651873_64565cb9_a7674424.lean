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
theorem statopia_math_node_536651873_64565cb9 : ∀ (nrows ncols : ℕ) (W : Matrix (Fin nrows) (Fin ncols) ℝ) (c : ℝ) (hc : 0 ≤ c),
    opNormSpectral (Matrix.of fun (r : Fin nrows) (s : Fin ncols) => c * W r s) =
        c * opNormSpectral W ∧
      ∀ (Irows : Finset (Finset (Fin nrows))) (Jcols : Finset (Finset (Fin ncols))),
        ssnpNorm Irows Jcols
            (Matrix.of fun (r : Fin nrows) (s : Fin ncols) => c * W r s) =
          c * ssnpNorm Irows Jcols W := by
  /- @proof-region region.target-node.session.4d0d0c6b5f170145 begin -/
  intro nrows ncols W c hc
  have scale_sSup : ∀ (T : Set ℝ), (∀ y ∈ T, 0 ≤ y) → ∀ (c : ℝ), 0 ≤ c →
      sSup ((fun y => c * y) '' T) = c * sSup T := by
    intro T hT c hc
    by_cases hc0 : c = 0
    · subst hc0
      have hle : sSup ((fun y => (0:ℝ) * y) '' T) ≤ 0 :=
        Real.sSup_le (fun w hw => by obtain ⟨y, _, hwy⟩ := hw; rw [← hwy]; simp) (le_refl 0)
      have hge : 0 ≤ sSup ((fun y => (0:ℝ) * y) '' T) :=
        Real.sSup_nonneg (fun w hw => by obtain ⟨y, _, hwy⟩ := hw; rw [← hwy]; simp)
      rw [le_antisymm hle hge, zero_mul]
    · have hnn : ∀ w ∈ (fun y => c * y) '' T, 0 ≤ w := fun w hw => by
        obtain ⟨y, hy, hwy⟩ := hw; rw [← hwy]; exact mul_nonneg hc (hT y hy)
      by_cases hBdd : BddAbove T
      · have hBdd' : BddAbove ((fun y => c * y) '' T) :=
          ⟨c * sSup T, fun w hw => by
            obtain ⟨y, hy, hwy⟩ := hw; rw [← hwy]
            exact mul_le_mul_of_nonneg_left (le_csSup hBdd hy) hc⟩
        refine le_antisymm ?_ ?_
        · exact Real.sSup_le (fun w hw => by
            obtain ⟨y, hy, hwy⟩ := hw; rw [← hwy]
            exact mul_le_mul_of_nonneg_left (le_csSup hBdd hy) hc)
            (mul_nonneg hc (Real.sSup_nonneg hT))
        · have hle : sSup T ≤ c⁻¹ * sSup ((fun y => c * y) '' T) := by
            apply Real.sSup_le
            · intro y hy
              have hmem : c * y ∈ (fun y => c * y) '' T := ⟨y, hy, rfl⟩
              have h := le_csSup hBdd' hmem
              have hy' : y = c⁻¹ * (c * y) := by
                rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
              rw [hy']
              exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc)
            · exact mul_nonneg (inv_nonneg.mpr hc) (Real.sSup_nonneg hnn)
          calc c * sSup T ≤ c * (c⁻¹ * sSup ((fun y => c * y) '' T)) :=
                mul_le_mul_of_nonneg_left hle hc
            _ = sSup ((fun y => c * y) '' T) := by
                rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      · have hT0 : sSup T = 0 := Real.sSup_of_not_bddAbove hBdd
        have hnb : ¬ BddAbove ((fun y => c * y) '' T) := by
          intro hb
          obtain ⟨M, hM⟩ := hb
          apply hBdd
          refine ⟨c⁻¹ * M, fun y hy => ?_⟩
          have hmem : c * y ∈ (fun y => c * y) '' T := ⟨y, hy, rfl⟩
          have h := hM hmem
          have hy' : y = c⁻¹ * (c * y) := by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
          rw [hy']
          exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc)
        rw [Real.sSup_of_not_bddAbove hnb, hT0, mul_zero]
  have H1gen : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (c : ℝ),
      0 ≤ c → opNormSpectral (Matrix.of (fun r s => c * A r s)) = c * opNormSpectral A := by
    intro ι κ _ _ A c hc
    have key : ∀ (x : κ → ℝ), Real.sqrt (∑ i, (∑ j, c * A i j * x j) ^ 2)
        = c * Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) := by
      intro x
      have hrow : ∀ i, (∑ j, c * A i j * x j) = c * (∑ j, A i j * x j) := by
        intro i
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have hRc : (∑ i, (∑ j, c * A i j * x j) ^ 2) = c ^ 2 * (∑ i, (∑ j, A i j * x j) ^ 2) := by
        have h1 : (∑ i, (∑ j, c * A i j * x j) ^ 2) = ∑ i, c ^ 2 * (∑ j, A i j * x j) ^ 2 :=
          Finset.sum_congr rfl (fun i _ => by rw [hrow i]; ring)
        rw [h1, Finset.mul_sum]
      rw [hRc, Real.sqrt_mul (show (0 : ℝ) ≤ c ^ 2 by positivity), Real.sqrt_sq hc]
    have hset : ({v : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
        v = Real.sqrt (∑ i, (∑ j, c * A i j * x j) ^ 2)} : Set ℝ)
        = (fun y => c * y) '' ({v : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
        v = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} : Set ℝ) := by
      ext v
      rw [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨x, hx, hv⟩
        exact ⟨_, ⟨x, hx, rfl⟩, by rw [hv, key x]⟩
      · rintro ⟨y, ⟨x, hx, hy⟩, hvy⟩
        exact ⟨x, hx, by rw [← hvy, hy, key x]⟩
    calc opNormSpectral (Matrix.of (fun r s => c * A r s))
        = sSup ({v : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
          v = Real.sqrt (∑ i, (∑ j, c * A i j * x j) ^ 2)} : Set ℝ) := rfl
      _ = sSup ((fun y => c * y) '' ({v : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
          v = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} : Set ℝ)) := by rw [hset]
      _ = c * sSup ({v : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
          v = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} : Set ℝ) :=
          scale_sSup _ (fun y hy => by obtain ⟨x, _, hxy⟩ := hy; rw [hxy]; exact Real.sqrt_nonneg _) c hc
      _ = c * opNormSpectral A := rfl
  constructor
  · simpa using H1gen W c hc
  · intro Irows Jcols
    have hsub : ∀ (I : Finset (Fin nrows)) (J : Finset (Fin ncols)),
        (Matrix.of (fun r s => c * W r s)).submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J => (j : Fin ncols))
        = Matrix.of (fun i : ↥I => fun j : ↥J =>
            c * (W.submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J => (j : Fin ncols))) i j) := by
      intro I J
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply]
    have hIJscale : ∀ (I : Finset (Fin nrows)) (J : Finset (Fin ncols)),
        opNormSpectral ((Matrix.of (fun r s => c * W r s)).submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J => (j : Fin ncols)))
        = c * opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J => (j : Fin ncols))) := by
      intro I J
      rw [hsub I J]
      exact H1gen (W.submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J => (j : Fin ncols))) c hc
    have hTeq : ({v : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols, v = opNormSpectral
        ((Matrix.of (fun r s => c * W r s)).submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J => (j : Fin ncols)))} : Set ℝ)
        = (fun y => c * y) '' ({v : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols, v = opNormSpectral
        (W.submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J => (j : Fin ncols)))} : Set ℝ) := by
      ext v
      rw [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨I, hI, J, hJ, hv⟩
        exact ⟨_, ⟨I, hI, J, hJ, rfl⟩, by rw [hv, hIJscale I J]⟩
      · rintro ⟨y, ⟨I, hI, J, hJ, hy⟩, hvy⟩
        exact ⟨I, hI, J, hJ, by rw [← hvy, hy]; exact (hIJscale I J).symm⟩
    calc ssnpNorm Irows Jcols (Matrix.of (fun r s => c * W r s))
        = sSup ({v : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols, v = opNormSpectral
          ((Matrix.of (fun r s => c * W r s)).submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J => (j : Fin ncols)))} : Set ℝ) := rfl
      _ = sSup ((fun y => c * y) '' ({v : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols, v = opNormSpectral
          (W.submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J => (j : Fin ncols)))} : Set ℝ)) := by rw [hTeq]
      _ = c * sSup ({v : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols, v = opNormSpectral
          (W.submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J => (j : Fin ncols)))} : Set ℝ) :=
          scale_sSup _ (fun y hy => by
            obtain ⟨I, _, J, _, hy'⟩ := hy
            rw [hy']
            exact Real.sSup_nonneg (fun w hw => by obtain ⟨x, _, hwx⟩ := hw; rw [hwx]; exact Real.sqrt_nonneg _)) c hc
      _ = c * ssnpNorm Irows Jcols W := rfl
  /- @proof-region region.target-node.session.4d0d0c6b5f170145 end -/

end Statlib.Imported

