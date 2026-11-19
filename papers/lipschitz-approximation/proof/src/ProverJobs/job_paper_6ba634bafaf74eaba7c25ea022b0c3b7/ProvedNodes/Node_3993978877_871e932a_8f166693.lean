import Lean
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Vocabulary
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Base
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.ProvedNodes.Node_1833846285_2a32ec27_4ed49102
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.ProvedNodes.Node_2272406350_14da0f00_7eb44ef5
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.ProvedNodes.Node_3314916751_d58521d5_dac70927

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
theorem statopia_math_node_3993978877_871e932a : ∀ (D : ℕ) (hD : 0 < D) (f : ℝ → ℝ)
    (h_node : ∀ j : ℕ, j ≤ 2 ^ D →
      f ((j : ℝ) * ((2 : ℝ) ^ D)⁻¹) = ((j : ℝ) * ((2 : ℝ) ^ D)⁻¹) ^ 2)
    (h_lin : ∀ (j : ℕ), j < 2 ^ D → ∀ x : ℝ,
      (j : ℝ) * ((2 : ℝ) ^ D)⁻¹ < x → x < ((j : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ →
      f x = (2 * (j : ℝ) + 1) * x * ((2 : ℝ) ^ D)⁻¹
              - (j : ℝ) * ((j : ℝ) + 1) * (((2 : ℝ) ^ D)⁻¹) ^ 2),
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f := by
  /- @proof-region region.target-node.session.05729528e96bde24 begin -/
  intro D hD f h_node h_lin
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  simp only [smul_eq_mul]
  have hz0 : 0 ≤ a * x + b * y := by
    have h1 : 0 ≤ a * x := mul_nonneg ha hx0
    have h2 : 0 ≤ b * y := mul_nonneg hb hy0
    linarith
  have hz1 : a * x + b * y ≤ 1 := by
    have h1 : a * x ≤ a := by simpa using mul_le_mul_of_nonneg_left hx1 ha
    have h2 : b * y ≤ b := by simpa using mul_le_mul_of_nonneg_left hy1 hb
    linarith
  have hfz := statopia_math_node_1833846285_2a32ec27 D hD f h_node h_lin (a * x + b * y) hz0 hz1
  have hfx := statopia_math_node_1833846285_2a32ec27 D hD f h_node h_lin x hx0 hx1
  have hfy := statopia_math_node_1833846285_2a32ec27 D hD f h_node h_lin y hy0 hy1
  have hk_le : Nat.floor ((a * x + b * y) * (2 : ℝ) ^ D) ≤ 2 ^ D :=
    (statopia_math_node_3314916751_d58521d5 D hD (a * x + b * y) hz0 hz1).1
  have cbx := statopia_math_node_2272406350_14da0f00 D hD x hx0 hx1
    (Nat.floor ((a * x + b * y) * (2 : ℝ) ^ D)) hk_le
  have cby := statopia_math_node_2272406350_14da0f00 D hD y hy0 hy1
    (Nat.floor ((a * x + b * y) * (2 : ℝ) ^ D)) hk_le
  generalize hd : ((2 : ℝ) ^ D)⁻¹ = d at hfz hfx hfy cbx cby
  generalize hK : Nat.floor ((a * x + b * y) * (2 : ℝ) ^ D) = K at hfz hk_le cbx cby
  generalize hKx : Nat.floor (x * (2 : ℝ) ^ D) = Kx at hfx cbx
  generalize hKy : Nat.floor (y * (2 : ℝ) ^ D) = Ky at hfy cby
  rw [hfz, hfx, hfy]
  have haff : (2 * (K : ℝ) + 1) * (a * x + b * y) * d - (K : ℝ) * ((K : ℝ) + 1) * d ^ 2
      = a * ((2 * (K : ℝ) + 1) * x * d - (K : ℝ) * ((K : ℝ) + 1) * d ^ 2)
        + b * ((2 * (K : ℝ) + 1) * y * d - (K : ℝ) * ((K : ℝ) + 1) * d ^ 2) := by
    linear_combination ((K : ℝ) * ((K : ℝ) + 1) * d ^ 2) * hab
  have hAx : (2 * (K : ℝ) + 1) * x * d - (K : ℝ) * ((K : ℝ) + 1) * d ^ 2
      ≤ (2 * (Kx : ℝ) + 1) * x * d - (Kx : ℝ) * ((Kx : ℝ) + 1) * d ^ 2 := by
    nlinarith [cbx]
  have hAy : (2 * (K : ℝ) + 1) * y * d - (K : ℝ) * ((K : ℝ) + 1) * d ^ 2
      ≤ (2 * (Ky : ℝ) + 1) * y * d - (Ky : ℝ) * ((Ky : ℝ) + 1) * d ^ 2 := by
    nlinarith [cby]
  have hstep := add_le_add (mul_le_mul_of_nonneg_left hAx ha) (mul_le_mul_of_nonneg_left hAy hb)
  rw [haff]
  exact hstep
  /- @proof-region region.target-node.session.05729528e96bde24 end -/

end Statlib.Imported

