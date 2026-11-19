import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_387de9b3c1e94973a7f5
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.F367_Node_728112388_4997a1bc_92c55b76

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
namespace Statlib.Imported.SharpSerialManual
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SharpSerialManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SharpSerialManual))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem sharp_statopia_math_node_1709382442_6a66eba4 : ∀ (d D : ℕ) (w : ℕ → ℕ) (Θ : PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet d D w)
    (hD : 1 ≤ D) (hwout : w (D + 1) = 1)
    (Γ a : ℝ) (hΓ : 0 < Γ) (ha : 0 ≤ a)
    (hBal : Θ.Balanced Γ),
    ∀ I : Finset (Fin (w 1)), I ∈ Θ.levelIdx ⟨1, by omega⟩ →
      PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm (PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet.block1 (w 1) (w 0) (Θ.W ⟨0, Nat.succ_pos D⟩) a I)
        ≤ Real.sqrt (1 + a * Γ) := by
  /- @proof-region region.native.F367_Node_1709382442_6a66eba4_4d00e19c begin -/
  intro d D w Θ hD hwout Γ a hΓ ha hBal I hI
  let A : Matrix (Fin (w 1)) (Fin (w 0)) ℝ := Θ.W ⟨0, Nat.succ_pos D⟩
  let b : Fin (w 1) → ℝ := Θ.b ⟨0, Nat.succ_pos D⟩
  have hmem : I ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota A b := by
    simpa [levelIdx, A, b] using hI
  have hJ : (Finset.univ : Finset (Fin (w 0))) ∈ Θ.levelIdx ⟨0, Nat.succ_pos D⟩ := by
    simp [levelIdx]
  have hssnp : ssnp A b (Θ.levelIdx ⟨0, Nat.succ_pos D⟩) ≤ Real.sqrt Γ := hBal.1
  let B : Matrix ↥I ↥(Finset.univ : Finset (Fin (w 0))) ℝ :=
    A.submatrix (Subtype.val : ↥I → Fin (w 1))
      (Subtype.val : ↥(Finset.univ : Finset (Fin (w 0))) → Fin (w 0))
  have hBle : PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm B ≤ Real.sqrt Γ := by
    have h := sharp_statopia_math_node_728112388_4997a1bc A b (Θ.levelIdx ⟨0, Nat.succ_pos D⟩)
    exact le_trans (h.2.2.2.2 I hmem Finset.univ hJ) hssnp
  let P : Matrix ((Fin 1 ⊕ Fin (w 0)) ⊕ ↥I) (Fin 1 ⊕ Fin (w 0)) ℝ :=
    block1 (w 1) (w 0) A a I
  change PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm P ≤ Real.sqrt (1 + a * Γ)
  have hnorm : ∀ {ι : Type} [Fintype ι] (z : EuclideanSpace ℝ ι),
      ‖z‖ = Real.sqrt (∑ i, (z.ofLp i) ^ 2) := by
    intro ι _ z
    rw [EuclideanSpace.norm_eq]
    simp
  have hle_opNorm : ∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (M : Matrix m n ℝ) (x : n → ℝ),
      Real.sqrt (∑ i, (M.mulVec x i) ^ 2) ≤ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm M * Real.sqrt (∑ j, (x j) ^ 2) := by
    intro m n _ _ _ _ M x
    have h := ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M))
      (WithLp.toLp 2 x)
    have h3 : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) (WithLp.toLp 2 x)‖
        = Real.sqrt (∑ i, (M.mulVec x i) ^ 2) := by
      show ‖(Matrix.toEuclideanLin M) (WithLp.toLp 2 x)‖ = Real.sqrt (∑ i, (M.mulVec x i) ^ 2)
      rw [Matrix.toEuclideanLin_apply_piLp_toLp, hnorm]
    have h4 : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ = Real.sqrt (∑ j, (x j) ^ 2) := by
      rw [hnorm]
    rw [h3, h4] at h
    exact h
  have sq_of_sqrt : ∀ {S R c : ℝ}, 0 ≤ S → 0 ≤ R →
      Real.sqrt S ≤ c * Real.sqrt R → S ≤ c ^ 2 * R := by
    intro S R c hS hR h
    calc S = Real.sqrt S * Real.sqrt S := (Real.mul_self_sqrt hS).symm
      _ ≤ (c * Real.sqrt R) * (c * Real.sqrt R) := mul_self_le_mul_self (Real.sqrt_nonneg S) h
      _ = c ^ 2 * (Real.sqrt R * Real.sqrt R) := by ring
      _ = c ^ 2 * R := by rw [Real.mul_self_sqrt hR]
  have hPmv_inl : ∀ (u : Fin 1 ⊕ Fin (w 0) → ℝ) (s : Fin 1),
      (P.mulVec u) (Sum.inl (Sum.inl s)) = u (Sum.inl 0) := by
    intro u s
    show (block1 (w 1) (w 0) A a I).mulVec u (Sum.inl (Sum.inl s)) = u (Sum.inl 0)
    simp [Matrix.mulVec, dotProduct, block1, Fintype.sum_sum_type, Fin.sum_univ_one]
  have hPmv_inr : ∀ (u : Fin 1 ⊕ Fin (w 0) → ℝ) (i : Fin (w 0)),
      (P.mulVec u) (Sum.inl (Sum.inr i)) = u (Sum.inr i) := by
    intro u i
    show (block1 (w 1) (w 0) A a I).mulVec u (Sum.inl (Sum.inr i)) = u (Sum.inr i)
    simp [Matrix.mulVec, dotProduct, block1, Fintype.sum_sum_type]
  have hPmv_I : ∀ (u : Fin 1 ⊕ Fin (w 0) → ℝ) (k : ↥I),
      (P.mulVec u) (Sum.inr k)
        = Real.sqrt a * (A.mulVec (fun j => u (Sum.inr j))) k.val := by
    intro u k
    show (block1 (w 1) (w 0) A a I).mulVec u (Sum.inr k)
        = Real.sqrt a * (A.mulVec (fun j => u (Sum.inr j))) k.val
    simp [Matrix.mulVec, dotProduct, block1, Fintype.sum_sum_type, Finset.mul_sum, mul_assoc]
  have hSU_gen : ∀ (u : Fin 1 ⊕ Fin (w 0) → ℝ),
      (∑ r : (Fin 1 ⊕ Fin (w 0)) ⊕ ↥I, ((P.mulVec u) r) ^ 2)
        = (∑ i : Fin 1 ⊕ Fin (w 0), (u i) ^ 2)
          + a * (∑ k : ↥I, ((A.mulVec (fun j => u (Sum.inr j))) k.val) ^ 2) := by
    intro u
    rw [Fintype.sum_sum_type]
    have hleft : (∑ x : Fin 1 ⊕ Fin (w 0), ((P.mulVec u) (Sum.inl x)) ^ 2)
        = ∑ i : Fin 1 ⊕ Fin (w 0), (u i) ^ 2 := by
      simp only [Fintype.sum_sum_type, Fin.sum_univ_one, hPmv_inl, hPmv_inr]
    rw [hleft]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hPmv_I, mul_pow, Real.sq_sqrt ha]
  have key : ∀ v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (w 0)),
      ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)) v‖
        ≤ Real.sqrt (1 + a * Γ) * ‖v‖ := by
    intro v
    have h1 : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)) v‖
        = Real.sqrt (∑ r : (Fin 1 ⊕ Fin (w 0)) ⊕ ↥I, ((P.mulVec v.ofLp) r) ^ 2) := by
      show ‖(Matrix.toEuclideanLin P) v‖
        = Real.sqrt (∑ r : (Fin 1 ⊕ Fin (w 0)) ⊕ ↥I, ((P.mulVec v.ofLp) r) ^ 2)
      rw [Matrix.toEuclideanLin_apply, hnorm]
    rw [h1, hnorm v]
    have hSU_le : (∑ r : (Fin 1 ⊕ Fin (w 0)) ⊕ ↥I, ((P.mulVec v.ofLp) r) ^ 2)
        ≤ (1 + a * Γ) * (∑ i : Fin 1 ⊕ Fin (w 0), (v.ofLp i) ^ 2) := by
      have hmain := hSU_gen v.ofLp
      have hSx_nonneg : 0 ≤ ∑ j : Fin (w 0), (v.ofLp (Sum.inr j)) ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have hT_le : (∑ k : ↥I, ((A.mulVec (fun j => v.ofLp (Sum.inr j))) k.val) ^ 2)
          ≤ Γ * (∑ j : Fin (w 0), (v.ofLp (Sum.inr j)) ^ 2) := by
        let y : ↥(Finset.univ : Finset (Fin (w 0))) → ℝ := fun j => v.ofLp (Sum.inr j.val)
        have hy : ∀ k : ↥I,
            (A.mulVec (fun j => v.ofLp (Sum.inr j))) k.val = (B.mulVec y) k := by
          intro k
          simp only [B, y, Matrix.mulVec, dotProduct]
          simp
        have hTeq : (∑ k : ↥I, ((A.mulVec (fun j => v.ofLp (Sum.inr j))) k.val) ^ 2)
            = ∑ k : ↥I, ((B.mulVec y) k) ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [hy k]
        rw [hTeq]
        have hB := hle_opNorm B y
        have hSy : (∑ j : ↥(Finset.univ : Finset (Fin (w 0))), (y j) ^ 2)
            = ∑ j : Fin (w 0), (v.ofLp (Sum.inr j)) ^ 2 := by
          simp only [y]
          simp
        rw [hSy] at hB
        have hTnn : 0 ≤ ∑ k : ↥I, ((B.mulVec y) k) ^ 2 :=
          Finset.sum_nonneg fun k _ => sq_nonneg _
        have hsq : (∑ k : ↥I, ((B.mulVec y) k) ^ 2)
            ≤ (PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm B) ^ 2 * (∑ j : Fin (w 0), (v.ofLp (Sum.inr j)) ^ 2) :=
          sq_of_sqrt hTnn hSx_nonneg hB
        have hb2 : (PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm B) ^ 2 ≤ Γ := by
          have h0 : 0 ≤ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm B := norm_nonneg _
          have h := mul_self_le_mul_self h0 hBle
          simpa [sq, Real.mul_self_sqrt hΓ.le] using h
        calc (∑ k : ↥I, ((B.mulVec y) k) ^ 2)
            ≤ (PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm B) ^ 2 * (∑ j : Fin (w 0), (v.ofLp (Sum.inr j)) ^ 2) := hsq
          _ ≤ Γ * (∑ j : Fin (w 0), (v.ofLp (Sum.inr j)) ^ 2) :=
              mul_le_mul_of_nonneg_right hb2 hSx_nonneg
      have hSV_split : (∑ i : Fin 1 ⊕ Fin (w 0), (v.ofLp i) ^ 2)
          = (v.ofLp (Sum.inl 0)) ^ 2 + ∑ j : Fin (w 0), (v.ofLp (Sum.inr j)) ^ 2 := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_one]
      have hstep1 : a * (∑ k : ↥I, ((A.mulVec (fun j => v.ofLp (Sum.inr j))) k.val) ^ 2)
          ≤ a * (Γ * (∑ j : Fin (w 0), (v.ofLp (Sum.inr j)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hT_le ha
      have hstep2 : a * (Γ * (∑ j : Fin (w 0), (v.ofLp (Sum.inr j)) ^ 2))
          ≤ a * (Γ * (∑ i : Fin 1 ⊕ Fin (w 0), (v.ofLp i) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hΓ.le) ha
        nlinarith [hSV_split, sq_nonneg (v.ofLp (Sum.inl 0))]
      nlinarith [hmain, hstep1, hstep2]
    calc Real.sqrt (∑ r : (Fin 1 ⊕ Fin (w 0)) ⊕ ↥I, ((P.mulVec v.ofLp) r) ^ 2)
        ≤ Real.sqrt ((1 + a * Γ) * (∑ i : Fin 1 ⊕ Fin (w 0), (v.ofLp i) ^ 2)) :=
          Real.sqrt_le_sqrt hSU_le
      _ = Real.sqrt (1 + a * Γ) * Real.sqrt (∑ i : Fin 1 ⊕ Fin (w 0), (v.ofLp i) ^ 2) :=
          Real.sqrt_mul (by nlinarith) _
  have hfin : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖
      ≤ Real.sqrt (1 + a * Γ) :=
    (ContinuousLinearMap.opNorm_le_iff
      (f := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P))
      (Real.sqrt_nonneg (1 + a * Γ))).2 key
  exact hfin
  /- @proof-region region.native.F367_Node_1709382442_6a66eba4_4d00e19c end -/

#print axioms sharp_statopia_math_node_1709382442_6a66eba4
end
end Statlib.Imported.SharpSerialManual

