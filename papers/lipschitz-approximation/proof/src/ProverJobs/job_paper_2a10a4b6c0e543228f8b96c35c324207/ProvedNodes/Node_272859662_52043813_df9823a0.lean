import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1697526779_66a5f775_786fe9ac
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_50643542_73101b92_06704531
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_918316665_a0e3b392_8753903d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_92df20b4f917458da66b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_973268f8a33841f6bb4e

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207






open scoped BigOperators
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_272859662_52043813 : ∀ (n k m B M : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hM : 1 ≤ M)
    (S : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS : S.dim 0 = n)
    (hwidthS : ∀ j, j ≤ S.depth+1 → S.dim j ≤ B)
    (Nmat : Matrix (Fin (m*k)) (Fin (S.dim (S.depth+1))) ℝ)
    (bias : Fin (m*k) → ℝ) (a : Fin m → ℝ),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = n) (hout : T.dim (T.depth+1) = 1),
      T.depth = S.depth + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k M ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ max B (m*(10*k))) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat *
        (6 * Real.sqrt (2 * Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k) *
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_:Fin 1) (j:Fin m) => a j) ∧
      ∀ (x : Fin n → ℝ),
        let z : Fin (m*k) → ℝ := fun t =>
          (∑ q, Nmat t q * S.eval (fun j => x (Fin.cast hinS j)) q) + bias t
        (∀ t, z t ∈ Set.Icc (0:ℝ) 1) →
        |T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0) -
            ∑ cop : Fin m, a cop * ∏ j : Fin k, z (finProdFinEquiv (cop,j))| ≤
          (∑ cop : Fin m, |a cop|) *
            (9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k)-1)*(2:ℝ)^(-(2*(M:ℤ)))) := by
  /- @proof-region region.target-node.session.c8a9ce52c70c4fa1 begin -/
  have native_cross_statopia_math_node_3274047771_a3b24dd4 : ∀ (m n m' n' : Type) [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (e : m ≃ m') (e' : n ≃ n') (A : Matrix m n ℝ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
    exact statopia_math_node_918316665_a0e3b392.1
  have native_cross_statopia_math_node_4216339630_c544ce9f : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (q : ℕ)
    (M : Matrix (Fin q) (Fin (Θ.dim (Θ.depth + 1))) ℝ) (b : Fin q → ℝ),
    ∃ (Θ' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hd : Θ'.depth = Θ.depth) (hin : Θ'.dim 0 = Θ.dim 0)
      (hmid : ∀ j : ℕ, 1 ≤ j → j ≤ Θ.depth → Θ'.dim j = Θ.dim j)
      (hout : Θ'.dim (Θ'.depth + 1) = q),
      Θ'.dim (Θ.depth + 1) = q ∧
        (∀ (x : Fin (Θ.dim 0) → ℝ) (i : Fin q),
          Θ'.eval (fun k => x (Fin.cast hin k)) (Fin.cast hout.symm i) =
            (∑ j : Fin (Θ.dim (Θ.depth + 1)), M i j * Θ.eval x j) + b i) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ' ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M := by
    exact statopia_math_node_50643542_73101b92.2.2.2.2.2.2.1
  have native_cross_statopia_math_node_3894018995_d717a934 : ∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hDepth2 : 1 ≤ Theta2.depth)
    (hDim : Theta2.dim 0 = Theta1.dim (Theta1.depth + 1)),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Theta.dim 0 = Theta1.dim 0)
      (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1)),
      Theta.depth = Theta1.depth + Theta2.depth ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ Theta1.depth → Theta.dim j = Theta1.dim j) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ Theta2.depth + 1 →
        Theta.dim (Theta1.depth + j) = Theta2.dim j) ∧
      (∀ x : Fin (Theta1.dim 0) → ℝ, ∀ i : Fin (Theta.dim (Theta.depth + 1)),
        Theta.eval (fun k => x (Fin.cast h0 k)) i =
          Theta2.eval (fun k => Theta1.eval x (Fin.cast hDim k)) (Fin.cast hout i)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2 := by
    exact statopia_math_node_1697526779_66a5f775.1
  have native_cross_statopia_math_node_2458608351_cad156b5 : ∀ (k : ℕ) (hk : 2 ≤ k) (D : ℕ) (hD : 1 ≤ D),
    ∃ φ : (Fin k → ℝ) → ℝ,
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.InSSNNClass k (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D) (10 * k)
        ((6 * Real.sqrt (2 * Real.exp 1)) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k)) φ ∧
        ∀ x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube k,
          |φ x - ∏ j : Fin k, x j| ≤
            9 * ((2.1 : ℝ) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k) - 1) * (2 : ℝ) ^ (-(2 * (D : ℤ))) := by
    exact statopia_math_node_1697526779_66a5f775.2.1
  have native_cross_statopia_math_node_1704191734_1da17f98 : ∀ (m D dd : ℕ) (hm : 1 ≤ m) (hD : 1 ≤ D) (hdd : 1 ≤ dd)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hThetaDepth : Theta.depth = D) (hThetaDim : Theta.dim 0 = dd),
    ∃ (Pi : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hPiDepth : Pi.depth = D)
      (hPiDim : ∀ i : ℕ, i ≤ D + 1 → Pi.dim i = m * Theta.dim i),
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Pi ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ∧
        ∀ (x : Fin (m * dd) → ℝ) (j : Fin m) (i : Fin (Theta.dim (Theta.depth + 1))),
          Pi.eval
              (fun t : Fin (Pi.dim 0) =>
                x (Fin.cast (by rw [hPiDim 0 (Nat.zero_le (D + 1)), hThetaDim]) t))
              (Fin.cast (by rw [hPiDepth, hThetaDepth];
                            exact (hPiDim (D + 1) (le_refl (D + 1))).symm)
                (finProdFinEquiv (j, i)))
            = Theta.eval (fun k : Fin (Theta.dim 0) =>
                x (finProdFinEquiv (j, Fin.cast hThetaDim k))) i := by
    exact statopia_math_node_1697526779_66a5f775.2.2.2.1
  have zero_generic_product_readout : ∀ (n k m B M : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hM : 1 ≤ M)
    (S : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS : S.dim 0 = n)
    (hwidthS : ∀ j, j ≤ S.depth+1 → S.dim j ≤ B)
    (Nmat : Matrix (Fin (m*k)) (Fin (S.dim (S.depth+1))) ℝ)
    (bias : Fin (m*k) → ℝ) (a : Fin m → ℝ),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = n) (hout : T.dim (T.depth+1) = 1),
      T.depth = S.depth + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k M ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ max B (m*(10*k))) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat *
        (6 * Real.sqrt (2 * Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k) *
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_:Fin 1) (j:Fin m) => a j) ∧
      ∀ (x : Fin n → ℝ),
        let z : Fin (m*k) → ℝ := fun t =>
          (∑ q, Nmat t q * S.eval (fun j => x (Fin.cast hinS j)) q) + bias t
        (∀ t, z t ∈ Set.Icc (0:ℝ) 1) →
        |T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0) -
            ∑ cop : Fin m, a cop * ∏ j : Fin k, z (finProdFinEquiv (cop,j))| ≤
          (∑ cop : Fin m, |a cop|) *
            (9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k)-1)*(2:ℝ)^(-(2*(M:ℤ)))) := by
    intro n k m B M hk hm hM S hinS hwidthS Nmat bias a
    classical
    obtain ⟨phi,hphiClass,hphiErr⟩ := native_cross_statopia_math_node_2458608351_cad156b5 k hk M hM
    obtain ⟨P,hPd,hPin,hPout,hPw,hPrho,hPeval⟩ := hphiClass
    have hmd : 1 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k := by
      have hpow : 2 ≤ 2 ^ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k := hk.trans (Nat.le_pow_clog (by norm_num) k)
      cases hc : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k with
      | zero => rw [hc] at hpow; norm_num at hpow
      | succ r => omega
    have hDD : 1 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k M := by unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd; omega
    have hdepth : 1 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k M := Nat.mul_pos hmd hDD
    obtain ⟨Pi,hPid,hPidim,hPirho,hPieval⟩ :=
      native_cross_statopia_math_node_1704191734_1da17f98 m (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k M) k hm hdepth (by omega)
        P hPd hPin
    have hPiin : Pi.dim 0 = m*k := by rw [hPidim 0 (by omega),hPin]
    have hPiout : Pi.dim (Pi.depth+1) = m := by
      rw [hPid,hPidim _ (by omega),← hPd,hPout,mul_one]
    have hPiwidth : ∀ j, j ≤ Pi.depth+1 → Pi.dim j ≤ m*(10*k) := by
      intro j hj
      rw [hPidim j (by omega)]
      exact Nat.mul_le_mul_left m (hPw j (by omega))
    obtain ⟨SN,hSNd,hSNin,hSNmid,hSNout,hSNlast,hSNeval,hSNrho⟩ :=
      native_cross_statopia_math_node_4216339630_c544ce9f S (m*k) Nmat bias
    have hmpos : 0 < m := by omega
    have hkpos : 0 < k := by omega
    have hbig : m*k ≤ m*(10*k) := Nat.mul_le_mul_left m (by omega)
    have hSNwidth : ∀ j, j ≤ SN.depth+1 → SN.dim j ≤ max B (m*(10*k)) := by
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with hj|hj
      · rw [hj,hSNout]
        exact hbig.trans (le_max_right ..)
      · rcases Nat.eq_zero_or_pos j with rfl|hjp
        · rw [hSNin]
          exact (hwidthS 0 (by omega)).trans (le_max_left ..)
        · rw [hSNmid j hjp (by omega)]
          exact (hwidthS j (by omega)).trans (le_max_left ..)
    have hcomp : Pi.dim 0 = SN.dim (SN.depth+1) := hPiin.trans hSNout.symm
    obtain ⟨Q,hQin,hQout,hQd,hQdim1,hQdim2,hQeval,hQrho⟩ :=
      native_cross_statopia_math_node_3894018995_d717a934 SN Pi (by omega) hcomp
    have hQwidth : ∀ j, j ≤ Q.depth+1 → Q.dim j ≤ max B (m*(10*k)) := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl|hjp
      · rw [hQin,hSNin]
        exact (hwidthS 0 (by omega)).trans (le_max_left ..)
      · by_cases hjS : j ≤ SN.depth
        · rw [hQdim1 j hjp hjS]
          exact hSNwidth j (by omega)
        · have heq : j = SN.depth+(j-SN.depth) := by omega
          rw [heq,hQdim2 (j-SN.depth) (by omega) (by omega)]
          exact (hPiwidth _ (by omega)).trans (le_max_right ..)
    let R : Matrix (Fin 1) (Fin m) ℝ := fun _ j => a j
    let RR : Matrix (Fin 1) (Fin (Q.dim (Q.depth+1))) ℝ :=
      fun i j => R i (Fin.cast hPiout (Fin.cast hQout j))
    obtain ⟨T,hTd,hTin,hTmid,hTout,hTlast,hTeval,hTrho⟩ :=
      native_cross_statopia_math_node_4216339630_c544ce9f Q 1 RR (fun _ => 0)
    have hTout0 : T.dim 0 = n := hTin.trans (hQin.trans (hSNin.trans hinS))
    have hTrhoNonneg : ∀ X : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct X := by
      intro X
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      exact Finset.prod_nonneg (fun j _ => by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        apply Real.sSup_nonneg
        rintro y ⟨I,J,hI,hJ,rfl⟩
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl)
    have hRnorm : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm RR = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm R := by
      have h := native_cross_statopia_math_node_3274047771_a3b24dd4
        (Fin 1) (Fin m) (Fin 1) (Fin (Q.dim (Q.depth+1)))
        (Equiv.refl _) (Fin.castOrderIso (hQout.trans hPiout)).toEquiv.symm R
      exact h
    have hnormPi : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Pi := hTrhoNonneg Pi
    have hnormN : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat := norm_nonneg _
    have hnormR : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm R := norm_nonneg _
    refine ⟨T,hTout0,hTout,?_,?_,?_,?_⟩
    · rw [hTd,hQd,hSNd,hPid]
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with heq|hjlt
      · rw [heq,hTout]
        have hbase : 1 ≤ m*(10*k) := Nat.mul_pos hmpos (Nat.mul_pos (by norm_num) hkpos)
        exact hbase.trans (le_max_right ..)
      · rcases Nat.eq_zero_or_pos j with rfl|hjp
        · rw [hTin]
          exact hQwidth 0 (by omega)
        · rw [hTmid j hjp (by omega)]
          exact hQwidth j (by omega)
    · rw [hRnorm] at hTrho
      calc
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm R := hTrho
        _ ≤ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct SN * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Pi) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm R :=
          mul_le_mul_of_nonneg_right hQrho hnormR
        _ ≤ ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Pi) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm R :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSNrho hnormPi) hnormR
        _ ≤ ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat) *
            (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k)) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm R :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hPirho.trans hPrho) (mul_nonneg (hTrhoNonneg S) hnormN)) hnormR
    · intro x z hz
      let inputQ : Fin (Q.dim 0) → ℝ := fun j =>
        x (Fin.cast (hQin.trans (hSNin.trans hinS)) j)
      have hEvalReadout := hTeval inputQ 0
      have hsumcast : ∀ {u v : ℕ} (h : u=v) (f : Fin v → ℝ),
        (∑ j : Fin u, f (Fin.cast h j)) = ∑ j : Fin v,f j := by
        intro u v h f
        subst h
        rfl
      have hPiEval : ∀ cop : Fin m,
          Pi.eval (fun j => z (Fin.cast hPiin j)) (Fin.cast hPiout.symm cop) =
            phi (fun j : Fin k => z (finProdFinEquiv (cop,j))) := by
        intro cop
        have he := hPieval z cop (Fin.cast hPout.symm 0)
        rw [← hPeval (fun j : Fin k => z (finProdFinEquiv (cop,j)))] at he
        have hfin : ∀ (hh : m * P.dim (P.depth+1) = Pi.dim (Pi.depth+1)),
            Fin.cast hh (finProdFinEquiv (cop, Fin.cast hPout.symm 0)) = Fin.cast hPiout.symm cop := by
          intro hh
          exact Fin.ext (by simp [hPout])
        rw [hfin _] at he
        exact he
      have hSNeval' : ∀ j : Fin (SN.dim (SN.depth+1)),
          SN.eval (fun q => x (Fin.cast (hSNin.trans hinS) q)) j = z (Fin.cast hSNout j) := by
        intro j
        exact hSNeval (fun q => x (Fin.cast hinS q)) (Fin.cast hSNout j)
      have hQeval' : ∀ j : Fin (Q.dim (Q.depth+1)),
          Q.eval inputQ j = phi (fun t : Fin k =>
            z (finProdFinEquiv ((Fin.cast hPiout (Fin.cast hQout j)),t))) := by
        intro j
        change Q.eval (fun q => x (Fin.cast (hSNin.trans hinS) (Fin.cast hQin q))) j = _
        rw [hQeval (fun q => x (Fin.cast (hSNin.trans hinS) q)) j]
        have he := hPiEval (Fin.cast hPiout (Fin.cast hQout j))
        simpa only [hSNeval'] using he
      have hTformula : T.eval (fun j => x (Fin.cast hTout0 j)) (Fin.cast hTout.symm 0) =
          ∑ cop : Fin m,a cop * phi (fun t : Fin k => z (finProdFinEquiv (cop,t))) := by
        change T.eval (fun j => inputQ (Fin.cast hTin j)) (Fin.cast hTout.symm 0) = _
        rw [hEvalReadout]
        simp only [add_zero,hQeval']
        exact hsumcast (hQout.trans hPiout) (fun cop => a cop * phi (fun t => z (finProdFinEquiv (cop,t))))
      rw [hTformula,← Finset.sum_sub_distrib]
      calc
        |∑ cop : Fin m, (a cop * phi (fun t : Fin k => z (finProdFinEquiv (cop,t))) -
            a cop * ∏ t : Fin k,z (finProdFinEquiv (cop,t)))| ≤
          ∑ cop : Fin m, |a cop * phi (fun t : Fin k => z (finProdFinEquiv (cop,t))) -
            a cop * ∏ t : Fin k,z (finProdFinEquiv (cop,t))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ cop : Fin m, |a cop| *
            (9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k)-1)*(2:ℝ)^(-(2*(M:ℤ)))) := by
          apply Finset.sum_le_sum
          intro cop _
          rw [← mul_sub,abs_mul]
          exact mul_le_mul_of_nonneg_left (hphiErr _ (fun t => hz _)) (abs_nonneg _)
        _ = _ := (Finset.sum_mul ..).symm
  exact zero_generic_product_readout
  /- @proof-region region.target-node.session.c8a9ce52c70c4fa1 end -/

end

end Statlib.Imported

