import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_da8a828e262d467f91bd
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.CrossBundles.CrossBundle2

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
noncomputable section
private theorem native_cross_statopia_math_node_4042412331_12f7e441 : (∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0),
        ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
          (hin : Theta.dim 0 = Theta1.dim 0)
          (hmid : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
          (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1)),
          (∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j) ∧
          (∀ t : ℕ, t ≤ Theta2.depth →
            Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1)) ∧
          (∀ j : ℕ, j ≤ Theta.depth + 1 →
            Theta.dim j ≤ max ((Finset.range (Theta1.depth + 2)).sup Theta1.dim)
              ((Finset.range (Theta2.depth + 2)).sup Theta2.dim)) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2 ∧
          (∀ (x : Fin (Theta1.dim 0) → ℝ) (i : Fin (Theta2.dim (Theta2.depth + 1))),
            Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                (Fin.cast hout.symm i) =
              Theta2.eval (fun q : Fin (Theta2.dim 0) =>
                Theta1.eval x (Fin.cast h12.symm q)) i)) ∧
      (∀ (m W : ℕ) (hW : m ≤ W) (Theta0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
          (h0 : Theta0.dim 0 = m) (hout0 : Theta0.dim (Theta0.depth + 1) = m)
          (hw0 : ∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta0.dim j ≤ W)
          (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
        ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta0.depth)
          (hin : Theta.dim 0 = W)
          (hout : Theta.dim (Theta.depth + 1) = W),
          (∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta.dim j = Theta0.dim j + (W - m)) ∧
          (∀ j : ℕ,
            Theta.dim j ≤ W + ((Finset.range (Theta0.depth + 2)).sup Theta0.dim - m)) ∧
          (∀ j : ℕ, j ≤ Theta0.depth →
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j ≤ max (1 : ℝ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j)) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ max (1 : ℝ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta0) ∧
          (∀ (x : Fin W → ℝ), (∀ t : Fin (W - m), 0 ≤ x (e.symm (Sum.inr t))) →
            ∀ i : Fin W,
              Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                  (Fin.cast hout.symm i) =
                (match e i with
                  | Sum.inl a =>
                    Theta0.eval
                      (fun i' : Fin (Theta0.dim 0) => x (e.symm (Sum.inl (Fin.cast h0 i'))))
                      (Fin.cast hout0.symm a)
                  | Sum.inr t => x (e.symm (Sum.inr t))))) := native_cross_bundle_2.1
private theorem native_cross_statopia_math_node_2227831066_4665857d : ∀ (m W : ℕ) (hmW : m ≤ W)
    (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
    (∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (_hdepth : Θ.depth = 0) (h0 : Θ.dim 0 = m) (h1 : Θ.dim 1 = W)
        (hout : Θ.dim (Θ.depth + 1) = W),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ 1 ∧
          ∀ x : Fin m → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube m →
            (fun j : Fin W =>
                Θ.eval (fun k : Fin (Θ.dim 0) => x (Fin.cast h0 k)) (Fin.cast hout.symm j)) =
              fun j : Fin W => match e j with
                | Sum.inl i => x i
                | Sum.inr _ => 0) ∧
      (∃ (Θ' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (_hdepth : Θ'.depth = 0) (h0 : Θ'.dim 0 = W) (h1 : Θ'.dim 1 = m)
        (hout : Θ'.dim (Θ'.depth + 1) = m),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ' ≤ 1 ∧
          ∀ y : Fin W → ℝ, (∀ i : Fin m, 0 ≤ y (e.symm (Sum.inl i))) →
            (fun i : Fin m =>
                Θ'.eval (fun k : Fin (Θ'.dim 0) => y (Fin.cast h0 k)) (Fin.cast hout.symm i)) =
              fun i : Fin m => y (e.symm (Sum.inl i))) := native_cross_bundle_2.2.2.2.2.2.1

set_option maxHeartbeats 400000

theorem zero_rectangular_passive_lift
    (r S W B : ℕ) (hrS : r ≤ S) (hSW : S ≤ W) (hBW : B ≤ W)
    (Theta0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin0 : Theta0.dim 0 = r)
    (hout0 : Theta0.dim (Theta0.depth+1) = S)
    (hwidth0 : ∀ j, j ≤ Theta0.depth+1 → Theta0.dim j ≤ B)
    (er : Fin S ≃ Fin r ⊕ Fin (S-r))
    (ep : Fin W ≃ Fin S ⊕ Fin (W-S)) :
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Theta.dim 0 = W)
      (hout : Theta.dim (Theta.depth+1) = W),
      Theta.depth = Theta0.depth ∧
      (∀ j, j ≤ Theta.depth+1 → Theta.dim j ≤ max S B + (W-S)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta0) ∧
      (∀ (x : Fin W → ℝ),
        (∀ a : Fin r, 0 ≤ x (ep.symm (Sum.inl (er.symm (Sum.inl a))))) →
        (∀ t : Fin (W-S), 0 ≤ x (ep.symm (Sum.inr t))) →
        ∀ i : Fin W,
          Theta.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
          match ep i with
          | Sum.inl a => Theta0.eval
              (fun j => x (ep.symm (Sum.inl (er.symm (Sum.inl (Fin.cast hin0 j))))))
              (Fin.cast hout0.symm a)
          | Sum.inr t => x (ep.symm (Sum.inr t))) := by
  classical
  obtain ⟨P,hPd,hPin,hP1,hPout,hPrho,hPeval⟩ :=
    (native_cross_statopia_math_node_2227831066_4665857d r S hrS er).2
  have hP0 : P.dim (P.depth+1) = Theta0.dim 0 := hPout.trans hin0.symm
  obtain ⟨Q,hQd,hQin,hQmid,hQout,hQdim1,hQdim2,hQwidth,hQrho,hQeval⟩ :=
    (native_cross_statopia_math_node_4042412331_12f7e441).1 P Theta0 hP0
  have hQdepth : Q.depth = Theta0.depth := by simpa [hPd] using hQd
  have hQ0 : Q.dim 0 = S := hQin.trans hPin
  have hQlast : Q.dim (Q.depth+1) = S := hQout.trans hout0
  have hThetaRho0 : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta0 := by
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
    exact Finset.prod_nonneg (fun j _ => by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      apply Real.sSup_nonneg
      rintro y ⟨I,J,hI,hJ,rfl⟩
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl)
  have hQrho' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Q ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta0 :=
    le_trans hQrho (by simpa using mul_le_mul_of_nonneg_right hPrho hThetaRho0)
  have hPwidth : (Finset.range (P.depth+2)).sup P.dim ≤ S := by
    apply Finset.sup_le
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    rw [hPd] at hjlt
    have hjcases : j=0 ∨ j=1 := by omega
    rcases hjcases with rfl | rfl
    · exact hPin.le
    · exact hP1.le.trans hrS
  have hThetaWidth : (Finset.range (Theta0.depth+2)).sup Theta0.dim ≤ B := by
    apply Finset.sup_le
    intro j hj
    exact hwidth0 j (by have := Finset.mem_range.mp hj; omega)
  have hQwidth' : ∀ j, j ≤ Q.depth+1 → Q.dim j ≤ max S B := by
    intro j hj
    exact le_trans (hQwidth j hj) (max_le_max hPwidth hThetaWidth)
  have hQwidthW : ∀ j, j ≤ Q.depth+1 → Q.dim j ≤ W := by
    intro j hj
    exact (hQwidth' j hj).trans (max_le hSW hBW)
  obtain ⟨T,hTd,hTin,hTout,hTdim,hTwidth,hTfac,hTrho,hTeval⟩ :=
    (native_cross_statopia_math_node_4042412331_12f7e441).2 S W hSW Q hQ0 hQlast hQwidthW ep
  refine ⟨T,hTin,hTout,hTd.trans hQdepth,?_,?_,?_⟩
  · intro j hj
    rw [hTdim j (by omega)]
    exact Nat.add_le_add_right (hQwidth' j (by omega)) _
  · exact hTrho.trans (max_le_max_left 1 hQrho')
  · intro x hx hp i
    rw [hTeval x hp i]
    cases hi : ep i with
    | inr t => rfl
    | inl a =>
      have heval := hQeval (fun j : Fin (P.dim 0) =>
        x (ep.symm (Sum.inl (Fin.cast hPin j)))) (Fin.cast hout0.symm a)
      have hProj := hPeval (fun i : Fin S => x (ep.symm (Sum.inl i))) hx
      have hfun : (fun q : Fin (Theta0.dim 0) =>
          P.eval (fun j : Fin (P.dim 0) => x (ep.symm (Sum.inl (Fin.cast hPin j))))
            (Fin.cast hP0.symm q)) =
          (fun q : Fin (Theta0.dim 0) =>
            x (ep.symm (Sum.inl (er.symm (Sum.inl (Fin.cast hin0 q)))))) := by
        funext q
        exact congrFun hProj (Fin.cast hin0 q)
      rw [hfun] at heval
      exact heval
end
end Statlib.Imported

