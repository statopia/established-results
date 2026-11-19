import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_3335277894_d3d60f64 : ∀ {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin p)),
    LNN.subOpNorm (A * B) I J ≤
      LNN.subOpNorm A I Finset.univ * LNN.subOpNorm B Finset.univ J := by
  /- @proof-region region.target-node.session.a9fce04d9da37e6f begin -/
  intro m n p A B I J
  have hnonneg : ∀ {m' p' : ℕ} (W : Matrix (Fin m') (Fin p') ℝ) (I' : Finset (Fin m'))
      (J' : Finset (Fin p')), 0 ≤ LNN.subOpNorm W I' J' := by
    intro m' p' W I' J'
    unfold LNN.subOpNorm
    refine Real.sSup_nonneg ?_
    rintro _ ⟨x, -, rfl⟩
    exact Real.sqrt_nonneg _
  have hbdd : ∀ {m' p' : ℕ} (W : Matrix (Fin m') (Fin p') ℝ) (I' : Finset (Fin m'))
      (J' : Finset (Fin p')),
      BddAbove ((fun x : Fin p' → ℝ => Real.sqrt (∑ i ∈ I', (W.mulVec x i) ^ 2)) ''
        {x : Fin p' → ℝ | (∑ j ∈ J', (x j) ^ 2) ≤ 1 ∧ ∀ j, j ∉ J' → x j = 0}) := by
    intro m' p' W I' J'
    refine ⟨Real.sqrt (∑ i ∈ I', ∑ j ∈ J', (W i j) ^ 2), ?_⟩
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _ => ?_))
    have h0 : W.mulVec x i = ∑ j, W i j * x j := by
      simp [Matrix.mulVec, dotProduct]
    have hsplit : ∑ j, W i j * x j = ∑ j ∈ J', W i j * x j :=
      (Finset.sum_subset (Finset.subset_univ J') (fun j _ hj => by simp [hx2 j hj])).symm
    rw [h0, hsplit]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq J' (fun j => W i j) x
    have hnn : 0 ≤ ∑ j ∈ J', (W i j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left hx1 hnn
    linarith [hcs, h2]
  have key : ∀ {m' p' : ℕ} (W : Matrix (Fin m') (Fin p') ℝ) (I' : Finset (Fin m'))
      (J' : Finset (Fin p')) (x : Fin p' → ℝ), (∀ j, j ∉ J' → x j = 0) →
      Real.sqrt (∑ i ∈ I', (W.mulVec x i) ^ 2) ≤
        LNN.subOpNorm W I' J' * Real.sqrt (∑ j ∈ J', (x j) ^ 2) := by
    intro m' p' W I' J' x hx
    rcases eq_or_lt_of_le (Finset.sum_nonneg (fun j _ => sq_nonneg (x j)) :
        (0 : ℝ) ≤ ∑ j ∈ J', (x j) ^ 2) with hzero | hpos
    · have hxzero : ∀ j, x j = 0 := by
        intro j
        by_cases hj : j ∈ J'
        · have hle : (x j) ^ 2 ≤ ∑ k ∈ J', (x k) ^ 2 :=
            Finset.single_le_sum (fun k _ => sq_nonneg (x k)) hj
          rw [← hzero] at hle
          exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
        · exact hx j hj
      rw [← hzero, funext hxzero]
      simp [Matrix.mulVec]
    · obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt (∑ j ∈ J', (x j) ^ 2) :=
        ⟨Real.sqrt (∑ j ∈ J', (x j) ^ 2), rfl⟩
      have ht2 : t ^ 2 = ∑ j ∈ J', (x j) ^ 2 := by
        rw [ht]
        exact Real.sq_sqrt (le_of_lt hpos)
      have ht0 : 0 ≤ t := by
        rw [ht]
        exact Real.sqrt_nonneg _
      have hu1 : (∑ j ∈ J', (x j / t) ^ 2) ≤ 1 := by
        have h1 : (∑ j ∈ J', (x j / t) ^ 2) = (∑ j ∈ J', (x j) ^ 2) / t ^ 2 := by
          simp only [div_pow]
          rw [Finset.sum_div]
        rw [h1, ht2]
        exact le_of_eq (div_self (ne_of_gt hpos))
      have hu2 : ∀ j, j ∉ J' → x j / t = 0 := by
        intro j hj
        rw [hx j hj, zero_div]
      have hmem : Real.sqrt (∑ i ∈ I', (W.mulVec (fun j => x j / t) i) ^ 2) ∈
          ((fun x : Fin p' → ℝ => Real.sqrt (∑ i ∈ I', (W.mulVec x i) ^ 2)) ''
            {x : Fin p' → ℝ | (∑ j ∈ J', (x j) ^ 2) ≤ 1 ∧ ∀ j, j ∉ J' → x j = 0}) :=
        ⟨fun j => x j / t, ⟨hu1, hu2⟩, rfl⟩
      have hle : Real.sqrt (∑ i ∈ I', (W.mulVec (fun j => x j / t) i) ^ 2) ≤
          LNN.subOpNorm W I' J' := by
        unfold LNN.subOpNorm
        exact le_csSup (hbdd W I' J') hmem
      have hmv : ∀ i, W.mulVec (fun j => x j / t) i = (W.mulVec x i) / t := by
        intro i
        have h0 : W.mulVec x i = ∑ j, W i j * x j := by
          simp [Matrix.mulVec, dotProduct]
        have h1 : W.mulVec (fun j => x j / t) i = ∑ j, W i j * (x j / t) := by
          simp [Matrix.mulVec, dotProduct]
        have h2 : (∑ j, W i j * (x j / t)) = ∑ j, W i j * x j / t :=
          Finset.sum_congr rfl (fun j _ => by ring)
        rw [h0, h1, h2, ← Finset.sum_div]
      have hsum : (∑ i ∈ I', (W.mulVec (fun j => x j / t) i) ^ 2) =
          (∑ i ∈ I', (W.mulVec x i) ^ 2) / t ^ 2 := by
        rw [Finset.sum_congr rfl (fun i _ => by rw [hmv i])]
        simp only [div_pow]
        rw [Finset.sum_div]
      have hSnn : 0 ≤ ∑ i ∈ I', (W.mulVec x i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have hrn : Real.sqrt (∑ i ∈ I', (W.mulVec (fun j => x j / t) i) ^ 2) =
          Real.sqrt (∑ i ∈ I', (W.mulVec x i) ^ 2) / t := by
        rw [hsum, Real.sqrt_div hSnn (t ^ 2), Real.sqrt_sq ht0]
      have heq : Real.sqrt (∑ i ∈ I', (W.mulVec x i) ^ 2) =
          t * Real.sqrt (∑ i ∈ I', (W.mulVec (fun j => x j / t) i) ^ 2) := by
        have htne : t ≠ 0 := by
          intro h
          rw [h] at ht2
          simp at ht2
          exact (ne_of_gt hpos) ht2.symm
        rw [hrn]
        field_simp
      have hfin : Real.sqrt (∑ i ∈ I', (W.mulVec x i) ^ 2) ≤ LNN.subOpNorm W I' J' * t := by
        rw [heq]
        calc t * Real.sqrt (∑ i ∈ I', (W.mulVec (fun j => x j / t) i) ^ 2)
            ≤ t * LNN.subOpNorm W I' J' := mul_le_mul_of_nonneg_left hle ht0
          _ = LNN.subOpNorm W I' J' * t := by ring
      calc Real.sqrt (∑ i ∈ I', (W.mulVec x i) ^ 2)
          ≤ LNN.subOpNorm W I' J' * t := hfin
        _ = LNN.subOpNorm W I' J' * Real.sqrt (∑ j ∈ J', (x j) ^ 2) := by rw [ht]
  refine Real.sSup_le ?_ (mul_nonneg (hnonneg A I Finset.univ) (hnonneg B Finset.univ J))
  rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
  have hcomp : (A * B).mulVec v = A.mulVec (B.mulVec v) := (Matrix.mulVec_mulVec v A B).symm
  change Real.sqrt (∑ i ∈ I, ((A * B).mulVec v i) ^ 2) ≤
    LNN.subOpNorm A I Finset.univ * LNN.subOpNorm B Finset.univ J
  rw [hcomp]
  have hA := key A I Finset.univ (B.mulVec v) (fun j hj => absurd (Finset.mem_univ j) hj)
  have hB := key B Finset.univ J v hv2
  have hsq : Real.sqrt (∑ j ∈ J, (v j) ^ 2) ≤ 1 := by
    have h := Real.sqrt_le_sqrt hv1
    rwa [Real.sqrt_one] at h
  have hβ : Real.sqrt (∑ k ∈ Finset.univ, (B.mulVec v k) ^ 2) ≤
      LNN.subOpNorm B Finset.univ J := by
    calc Real.sqrt (∑ k ∈ Finset.univ, (B.mulVec v k) ^ 2)
        ≤ LNN.subOpNorm B Finset.univ J * Real.sqrt (∑ j ∈ J, (v j) ^ 2) := hB
      _ ≤ LNN.subOpNorm B Finset.univ J * 1 :=
          mul_le_mul_of_nonneg_left hsq (hnonneg B Finset.univ J)
      _ = LNN.subOpNorm B Finset.univ J := mul_one _
  calc Real.sqrt (∑ i ∈ I, (A.mulVec (B.mulVec v) i) ^ 2)
      ≤ LNN.subOpNorm A I Finset.univ * Real.sqrt (∑ k ∈ Finset.univ, (B.mulVec v k) ^ 2) := hA
    _ ≤ LNN.subOpNorm A I Finset.univ * LNN.subOpNorm B Finset.univ J :=
        mul_le_mul_of_nonneg_left hβ (hnonneg A I Finset.univ)
  /- @proof-region region.target-node.session.a9fce04d9da37e6f end -/

end

end Statlib.Imported

