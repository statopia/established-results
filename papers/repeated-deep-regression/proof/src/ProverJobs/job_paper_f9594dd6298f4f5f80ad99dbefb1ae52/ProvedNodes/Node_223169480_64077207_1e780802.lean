import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_1654158370_8dbb5c2c_bc1dbf1a

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_223169480_64077207 : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} (G : Finset F) (hne : G.Nonempty)
    (u : F → ι → ℝ) (c : ι → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hc : ∀ p : ι, |c p| ≤ K),
    (Fintype.card (ι → Bool) : ℝ)⁻¹ *
        ∑ σ : ι → Bool,
          G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c p * u f p|)
      ≤ K * ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
        ∑ σ : ι → Bool,
          G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * u f p|)) := by
  /- @proof-region region.target-node.session.895aa4169b438009 begin -/
  intro ι _ _ F G hne u c K hK hc
  have hcardpos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  suffices hmain :
      (∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c p * u f p|))
        ≤ K * (∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * u f p|)) by
    calc (Fintype.card (ι → Bool) : ℝ)⁻¹ * (∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c p * u f p|))
        ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ * (K * (∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * u f p|))) := by
          apply mul_le_mul_of_nonneg_left hmain (le_of_lt (inv_pos.mpr hcardpos))
      _ = K * ((Fintype.card (ι → Bool) : ℝ)⁻¹ * (∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * u f p|))) := by ring
  rcases eq_or_lt_of_le hK with hK0 | hKpos
  · have hc0 : ∀ p, c p = 0 := by
      intro p
      have h : |c p| ≤ 0 := by
        have h' := hc p
        rw [← hK0] at h'
        exact h'
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg (c p)))
    have hSc : (∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c p * u f p|)) ≤ 0 := by
      have hterm : ∀ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c p * u f p|) ≤ 0 := by
        intro σ
        have hfun : (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c p * u f p|) = (fun _ => (0:ℝ)) := by
          funext f
          have hz : (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c p * u f p) = 0 := by
            apply Finset.sum_eq_zero
            intro p _
            rw [hc0 p]
            ring
          simp [hz]
        rw [hfun]
        rw [Finset.sup'_le_iff]
        intro f _
        simp
      calc (∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c p * u f p|))
          ≤ ∑ σ : ι → Bool, (0:ℝ) := Finset.sum_le_sum (fun σ _ => hterm σ)
        _ = 0 := by simp
    rw [← hK0, zero_mul]
    exact hSc
  · obtain ⟨lam, hlam_nn, hlam_sum, hmoment⟩ := statopia_math_node_1654158370_8dbb5c2c ι c K hKpos hc
    have hmoment' : ∀ p : ι, c p = K * ∑ ρ : ι → Bool, lam ρ * repeatedMeasuresRademacherSign (ρ p) := by
      intro p
      have hsum : (∑ ρ : ι → Bool, lam ρ * (if ρ p then (1:ℝ) else -1)) = ∑ ρ : ι → Bool, lam ρ * repeatedMeasuresRademacherSign (ρ p) := by
        apply Finset.sum_congr rfl
        intro ρ _
        simp only [repeatedMeasuresRademacherSign]
      rw [hmoment p, hsum]
    have hper : ∀ σ : ι → Bool,
        G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c p * u f p|)
          ≤ ∑ ρ : ι → Bool, lam ρ * (K * G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p|)) := by
      intro σ
      rw [Finset.sup'_le_iff]
      intro f hf
      have hpt : (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c p * u f p)
          = ∑ ρ : ι → Bool, K * lam ρ * (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p) := by
        calc (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c p * u f p)
            = ∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (K * ∑ ρ : ι → Bool, lam ρ * repeatedMeasuresRademacherSign (ρ p)) * u f p := by
                apply Finset.sum_congr rfl; intro p _; rw [hmoment' p]
          _ = ∑ p : ι, ∑ ρ : ι → Bool, K * lam ρ * repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p := by
                apply Finset.sum_congr rfl; intro p _
                rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro ρ _; ring
          _ = ∑ ρ : ι → Bool, ∑ p : ι, K * lam ρ * repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p := Finset.sum_comm
          _ = ∑ ρ : ι → Bool, K * lam ρ * (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p) := by
                apply Finset.sum_congr rfl; intro ρ _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro p _; ring
      calc |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c p * u f p|
          = |∑ ρ : ι → Bool, K * lam ρ * (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p)| := by rw [hpt]
        _ ≤ ∑ ρ : ι → Bool, |K * lam ρ * (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p)| := Finset.abs_sum_le_sum_abs (fun ρ => K * lam ρ * (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p)) Finset.univ
        _ = ∑ ρ : ι → Bool, K * lam ρ * |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p| := by
              apply Finset.sum_congr rfl; intro ρ _
              rw [abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt hKpos) (hlam_nn ρ))]
        _ ≤ ∑ ρ : ι → Bool, lam ρ * (K * G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p|)) := by
              apply Finset.sum_le_sum; intro ρ _
              have hB : |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p| ≤ G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p|) := Finset.le_sup' (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p|) hf
              calc K * lam ρ * |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p|
                  ≤ K * lam ρ * G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p|) := mul_le_mul_of_nonneg_left hB (mul_nonneg (le_of_lt hKpos) (hlam_nn ρ))
                _ = lam ρ * (K * G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p|)) := by ring
    have hreindex : ∀ ρ : ι → Bool,
        (∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p|))
          = ∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * u f p|) := by
      intro ρ
      have hsign : ∀ a b : Bool, repeatedMeasuresRademacherSign (decide (a = b)) = repeatedMeasuresRademacherSign a * repeatedMeasuresRademacherSign b := by
        intro a b
        cases a <;> cases b <;> simp [repeatedMeasuresRademacherSign]
      let e : (ι → Bool) ≃ (ι → Bool) :=
        { toFun := fun σ p => decide (σ p = ρ p)
          invFun := fun τ p => decide (τ p = ρ p)
          left_inv := by
            intro σ
            funext p
            show decide (decide (σ p = ρ p) = ρ p) = σ p
            cases σ p <;> cases ρ p <;> rfl
          right_inv := by
            intro τ
            funext p
            show decide (decide (τ p = ρ p) = ρ p) = τ p
            cases τ p <;> cases ρ p <;> rfl }
      calc (∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p|))
          = ∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign ((e σ) p) * u f p|) := by
              apply Finset.sum_congr rfl
              intro σ _
              have hfun : (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p|)
                  = (fun f => |∑ p : ι, repeatedMeasuresRademacherSign ((e σ) p) * u f p|) := by
                funext f
                congr 1
                apply Finset.sum_congr rfl
                intro p _
                have hep : (e σ) p = decide (σ p = ρ p) := rfl
                rw [hep, ← hsign (σ p) (ρ p)]
              rw [hfun]
        _ = ∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * u f p|) := Equiv.sum_comp e (fun τ => G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (τ p) * u f p|))
    calc (∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c p * u f p|))
        ≤ ∑ σ : ι → Bool, ∑ ρ : ι → Bool, lam ρ * (K * G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p|)) := Finset.sum_le_sum (fun σ _ => hper σ)
      _ = ∑ ρ : ι → Bool, lam ρ * (K * ∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (ρ p) * u f p|)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro ρ _
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ ρ : ι → Bool, lam ρ * (K * ∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * u f p|)) := by
            apply Finset.sum_congr rfl; intro ρ _
            rw [hreindex ρ]
      _ = K * ∑ σ : ι → Bool, G.sup' hne (fun f => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * u f p|) := by
            rw [← Finset.sum_mul, hlam_sum]
            ring
  /- @proof-region region.target-node.session.895aa4169b438009 end -/

end
end Statlib.Imported

