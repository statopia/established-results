import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3806503853_caf4aab1_bdadce87
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_50643542_73101b92_06704531
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_892742872_b900c550_bab1ad2e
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
theorem statopia_math_node_3005873811_bebbd99f : ∀ (r S B W : ℕ) (hBW : B ≤ W)
    (T0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin0 : T0.dim 0 = r)
    (hout0 : T0.dim (T0.depth+1) = S)
    (hw0 : ∀ j, j ≤ T0.depth+1 → T0.dim j ≤ B)
    (er : Fin B ≃ Fin r ⊕ Fin (B-r))
    (eo : Fin B ≃ Fin S ⊕ Fin (B-S))
    (ep : Fin W ≃ Fin B ⊕ Fin (W-B)),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = W) (hout : T.dim (T.depth+1) = W),
      T.depth = T0.depth ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ W) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T0 * Real.sqrt ((B:ℝ)*(S:ℝ))) ∧
      ∀ (x : Fin W → ℝ),
        (∀ a : Fin r, 0 ≤ x (ep.symm (Sum.inl (er.symm (Sum.inl a))))) →
        (∀ t : Fin (W-B), 0 ≤ x (ep.symm (Sum.inr t))) →
        ∀ i : Fin W,
          T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
          match ep i with
          | Sum.inr t => x (ep.symm (Sum.inr t))
          | Sum.inl b => match eo b with
            | Sum.inr _ => 0
            | Sum.inl a => T0.eval
                (fun j => x (ep.symm (Sum.inl (er.symm (Sum.inl (Fin.cast hin0 j))))))
                (Fin.cast hout0.symm a) := by
  /- @proof-region region.target-node.session.bbe55de8487ed35c begin -/
  have zero_rectangular_passive_lift : ∀ (r S W B : ℕ) (hrS : r ≤ S) (hSW : S ≤ W) (hBW : B ≤ W)
    (Theta0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin0 : Theta0.dim 0 = r)
    (hout0 : Theta0.dim (Theta0.depth+1) = S)
    (hwidth0 : ∀ j, j ≤ Theta0.depth+1 → Theta0.dim j ≤ B)
    (er : Fin S ≃ Fin r ⊕ Fin (S-r))
    (ep : Fin W ≃ Fin S ⊕ Fin (W-S)),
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
          | Sum.inr t => x (ep.symm (Sum.inr t))) := statopia_math_node_3806503853_caf4aab1
  have zero_matOpNorm_entries : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ≤ Real.sqrt ((m:ℝ)*(n:ℝ))*C := statopia_math_node_892742872_b900c550.2.1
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
  have zero_arbitrary_passive_lift : ∀ (r S B W : ℕ) (hBW : B ≤ W)
    (T0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin0 : T0.dim 0 = r)
    (hout0 : T0.dim (T0.depth+1) = S)
    (hw0 : ∀ j, j ≤ T0.depth+1 → T0.dim j ≤ B)
    (er : Fin B ≃ Fin r ⊕ Fin (B-r))
    (eo : Fin B ≃ Fin S ⊕ Fin (B-S))
    (ep : Fin W ≃ Fin B ⊕ Fin (W-B)),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = W) (hout : T.dim (T.depth+1) = W),
      T.depth = T0.depth ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ W) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T0 * Real.sqrt ((B:ℝ)*(S:ℝ))) ∧
      ∀ (x : Fin W → ℝ),
        (∀ a : Fin r, 0 ≤ x (ep.symm (Sum.inl (er.symm (Sum.inl a))))) →
        (∀ t : Fin (W-B), 0 ≤ x (ep.symm (Sum.inr t))) →
        ∀ i : Fin W,
          T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
          match ep i with
          | Sum.inr t => x (ep.symm (Sum.inr t))
          | Sum.inl b => match eo b with
            | Sum.inr _ => 0
            | Sum.inl a => T0.eval
                (fun j => x (ep.symm (Sum.inl (er.symm (Sum.inl (Fin.cast hin0 j))))))
                (Fin.cast hout0.symm a) := by
    intro r S B W hBW T0 hin0 hout0 hw0 er eo ep
    classical
    let J : Matrix (Fin B) (Fin (T0.dim (T0.depth+1))) ℝ :=
      fun b a => if eo b = Sum.inl (Fin.cast hout0 a) then 1 else 0
    have hJentry : ∀ b a, |J b a| ≤ 1 := by
      intro b a
      dsimp only [J]
      split_ifs <;> norm_num
    have hJnorm : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm J ≤ Real.sqrt ((B:ℝ)*(S:ℝ)) := by
      have hh := zero_matOpNorm_entries B (T0.dim (T0.depth+1)) J 1 (by norm_num) hJentry
      simpa only [hout0,mul_one] using hh
    obtain ⟨Q,hQd,hQin,hQmid,hQout,hQlast,hQeval,hQrho⟩ :=
      native_cross_statopia_math_node_4216339630_c544ce9f T0 B J (fun _ => 0)
    have hQwidth : ∀ j, j ≤ Q.depth+1 → Q.dim j ≤ B := by
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with heq|hlt
      · rw [heq,hQout]
      · rcases Nat.eq_zero_or_pos j with rfl|hjp
        · rw [hQin]
          exact hw0 0 (by omega)
        · rw [hQmid j hjp (by omega)]
          exact hw0 j (by omega)
    have hRho0 : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T0 := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      exact Finset.prod_nonneg (fun j _ => by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        apply Real.sSup_nonneg
        rintro y ⟨I,J,hI,hJ,rfl⟩
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl)
    have hQr : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Q ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T0 * Real.sqrt ((B:ℝ)*(S:ℝ)) :=
      hQrho.trans (mul_le_mul_of_nonneg_left hJnorm hRho0)
    have hrB : r ≤ B := by simpa [hin0] using hw0 0 (by omega)
    obtain ⟨T,hin,hout,hTd,hTw,hTr,hTeval⟩ :=
      zero_rectangular_passive_lift r B W B hrB hBW hBW Q (hQin.trans hin0) hQout hQwidth er ep
    refine ⟨T,hin,hout,hTd.trans hQd,?_,hTr.trans (max_le_max_left 1 hQr),?_⟩
    · intro j hj
      have hh := hTw j hj
      simpa only [max_self,Nat.add_sub_of_le hBW] using hh
    · intro x hx hp i
      rw [hTeval x hx hp i]
      cases hi : ep i with
      | inr t => rfl
      | inl b =>
        have he := hQeval (fun j : Fin (T0.dim 0) =>
          x (ep.symm (Sum.inl (er.symm (Sum.inl (Fin.cast hin0 j)))))) b
        change Q.eval (fun j => x (ep.symm (Sum.inl (er.symm
          (Sum.inl (Fin.cast hin0 (Fin.cast hQin j))))))) (Fin.cast hQout.symm b) = _
        rw [he]
        simp only [add_zero]
        cases hb : eo b with
        | inr t =>
          apply Finset.sum_eq_zero
          intro a _
          simp [J,hb]
        | inl a =>
          have hsum : ∀ f : Fin (T0.dim (T0.depth+1)) → ℝ,
            (∑ j, J b j * f j) = f (Fin.cast hout0.symm a) := by
            intro f
            simp only [J,hb,Sum.inl.injEq]
            rw [Finset.sum_eq_single (Fin.cast hout0.symm a)]
            · simp
            · intro j _ hja
              have hneq : a ≠ Fin.cast hout0 j := by
                intro hh
                apply hja
                exact Fin.ext (congrArg Fin.val hh).symm
              simp [hneq]
            · simp
          exact hsum _
  exact zero_arbitrary_passive_lift
  /- @proof-region region.target-node.session.bbe55de8487ed35c end -/

end

end Statlib.Imported

