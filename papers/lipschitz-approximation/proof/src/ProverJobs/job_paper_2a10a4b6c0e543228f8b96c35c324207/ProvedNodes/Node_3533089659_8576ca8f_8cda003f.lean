import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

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
theorem statopia_math_node_3533089659_8576ca8f : ∀ (B T K X : ℝ) (hB : 0<B) (hT : 0<T) (hTK : T ≤ K)
    (hX : 4*B*K ≤ X),
    let M := Nat.floor (X/(2*B*T))
    2 ≤ M ∧ B*K+B*T*((M:ℝ)+1) ≤ X ∧
      Real.rpow 2 (-(2*(M:ℝ))) ≤ 4*Real.rpow 2 (-(X/(B*T))) := by
  /- @proof-region region.target-node.session.80327a1790c1d1a8 begin -/
  classical
  intro B T K X hB hT hTK hX
  dsimp only
  let M := Nat.floor (X/(2*B*T))
  have hK : 0<K := lt_of_lt_of_le hT hTK
  have hX0 : 0<X := lt_of_lt_of_le (by positivity) hX
  have hden : 0<2*B*T := by positivity
  have hx : 2 ≤ X/(2*B*T) := (le_div_iff₀ hden).mpr (by nlinarith [mul_le_mul_of_nonneg_left hTK hB.le])
  have hM : 2 ≤ M := Nat.le_floor hx
  have hMle : (M:ℝ) ≤ X/(2*B*T) := Nat.floor_le (by positivity)
  have hMgt : X/(2*B*T)<(M:ℝ)+1 := Nat.lt_floor_add_one _
  have hMul : B*T*(M:ℝ) ≤ X/2 := by
    have hh := (le_div_iff₀ hden).mp hMle
    nlinarith
  have hgap : X/(B*T) < 2*(M:ℝ)+2 := by
    have hh := (div_lt_iff₀ hden).mp hMgt
    apply (div_lt_iff₀ (mul_pos hB hT)).mpr
    nlinarith
  refine ⟨hM,?_,?_⟩
  · have hBT : B*T ≤ B*K := mul_le_mul_of_nonneg_left hTK hB.le
    nlinarith
  · calc
      Real.rpow 2 (-(2*(M:ℝ))) ≤ Real.rpow 2 (2-X/(B*T)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4*Real.rpow 2 (-(X/(B*T))) := by
        change (2:ℝ)^((2:ℝ)+(-(X/(B*T))))=4*(2:ℝ)^(-(X/(B*T)))
        rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
        norm_num
  /- @proof-region region.target-node.session.80327a1790c1d1a8 end -/

end

end Statlib.Imported

