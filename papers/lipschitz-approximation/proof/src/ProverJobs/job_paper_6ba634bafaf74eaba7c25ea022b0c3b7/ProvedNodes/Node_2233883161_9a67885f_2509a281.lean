import Lean
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Vocabulary
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Base
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.ProvedNodes.Node_3993978877_871e932a_8f166693

namespace PaperProofTasks.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2233883161_9a67885f : ∀ (D : ℕ) (hD : 0 < D) (f : ℝ → ℝ)
    (h_node : ∀ j : ℕ, j ≤ 2 ^ D →
      f ((j : ℝ) * ((2 : ℝ) ^ D)⁻¹) = ((j : ℝ) * ((2 : ℝ) ^ D)⁻¹) ^ 2)
    (h_lin : ∀ (j : ℕ), j < 2 ^ D → ∀ x : ℝ,
      (j : ℝ) * ((2 : ℝ) ^ D)⁻¹ < x → x < ((j : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ →
      f x = (2 * (j : ℝ) + 1) * x * ((2 : ℝ) ^ D)⁻¹
              - (j : ℝ) * ((j : ℝ) + 1) * (((2 : ℝ) ^ D)⁻¹) ^ 2),
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → f a + f b ≤ f (a + b) := by
  /- @proof-region region.target-node.session.af2d960428351d30 begin -/
  intro D hD f h_node h_lin a b ha hb hab
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f :=
    statopia_math_node_3993978877_871e932a D hD f h_node h_lin
  have hf0 : f 0 = 0 := by
    simpa using h_node 0 (Nat.zero_le (2 ^ D))
  set s : ℝ := a + b with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  by_cases hsz : s = 0
  · have hab0 : a + b = 0 := by linarith [hs, hsz]
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, hsz, hf0]
  · have hla : 0 ≤ a / s := div_nonneg ha hs0
    have hlb : 0 ≤ b / s := div_nonneg hb hs0
    have hsum : a / s + b / s = 1 := by
      field_simp
      linarith [hs]
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, hs1⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, by norm_num⟩
    have h1 : f a ≤ (a / s) * f s := by
      have key := hconv.2 hs_mem h0_mem hla hlb hsum
      simp only [smul_eq_mul, mul_zero, add_zero, hf0] at key
      have harg : a / s * s = a := by field_simp
      rwa [harg] at key
    have h2 : f b ≤ (b / s) * f s := by
      have key := hconv.2 hs_mem h0_mem hlb hla (by linarith [hsum])
      simp only [smul_eq_mul, mul_zero, add_zero, hf0] at key
      have harg : b / s * s = b := by field_simp
      rwa [harg] at key
    have hstep : (a / s) * f s + (b / s) * f s = f s := by
      rw [← add_mul, hsum, one_mul]
    calc f a + f b ≤ (a / s) * f s + (b / s) * f s := by linarith
      _ = f s := hstep
  /- @proof-region region.target-node.session.af2d960428351d30 end -/

end Statlib.Imported

