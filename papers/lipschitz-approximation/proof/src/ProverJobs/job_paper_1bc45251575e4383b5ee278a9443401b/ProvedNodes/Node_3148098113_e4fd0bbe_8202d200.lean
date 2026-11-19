import Lean
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Vocabulary
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Base
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.ProvedNodes.Node_3414639992_143d9355_bdd07965

namespace PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b.Statlib.Imported
open scoped Matrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Matrix

set_option autoImplicit false in
theorem statopia_math_node_3148098113_e4fd0bbe : ∀ (u v : ℝ),
    max u v = (Real.sqrt 2)⁻¹ *
      (relu ((u + v) / Real.sqrt 2) - relu (-((u + v) / Real.sqrt 2)) +
        relu ((u - v) / Real.sqrt 2) + relu ((v - u) / Real.sqrt 2)) := by
  /- @proof-region region.target-node.session.5e967bef412cb9e3 begin -/
  intro u v
  obtain ⟨hrelu1, -, -, -⟩ := statopia_math_node_3414639992_143d9355
  have hbracket : relu ((u + v) / Real.sqrt 2) - relu (-((u + v) / Real.sqrt 2)) +
        relu ((u - v) / Real.sqrt 2) + relu ((v - u) / Real.sqrt 2)
      = (u + v) / Real.sqrt 2 + |(u - v) / Real.sqrt 2| := by
    have hA := (hrelu1 ((u + v) / Real.sqrt 2)).1
    have hB := (hrelu1 ((u - v) / Real.sqrt 2)).2
    rw [show -((u - v) / Real.sqrt 2) = (v - u) / Real.sqrt 2 by ring] at hB
    linarith
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinvsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
    rw [← pow_two, inv_pow, hs2, inv_eq_one_div]
  have hkey : ∀ r : ℝ, (Real.sqrt 2)⁻¹ * (r / Real.sqrt 2) = r / 2 := by
    intro r
    calc (Real.sqrt 2)⁻¹ * (r / Real.sqrt 2)
        = (Real.sqrt 2)⁻¹ * (r * (Real.sqrt 2)⁻¹) := by rw [div_eq_mul_inv]
      _ = r * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) := by ring
      _ = r * ((1 : ℝ) / 2) := by rw [hinvsq]
      _ = r / 2 := by ring
  have hspos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have habs : |(u - v) / Real.sqrt 2| = |u - v| / Real.sqrt 2 := by
    rw [abs_div, abs_of_pos hspos]
  have hstep : (Real.sqrt 2)⁻¹ * ((u + v) / Real.sqrt 2 + |(u - v) / Real.sqrt 2|)
      = (u + v) / 2 + |u - v| / 2 := by
    rw [habs, mul_add]
    simp only [hkey]

  rw [hbracket, hstep]
  rcases le_total u v with h | h
  · have hmax : max u v = v := le_antisymm (max_le h le_rfl) (le_max_right u v)
    rw [hmax, abs_of_nonpos (by linarith : u - v ≤ 0)]
    ring
  · have hmax : max u v = u := le_antisymm (max_le le_rfl h) (le_max_left u v)
    rw [hmax, abs_of_nonneg (by linarith : (0 : ℝ) ≤ u - v)]
    ring

  /- @proof-region region.target-node.session.5e967bef412cb9e3 end -/

end Statlib.Imported

