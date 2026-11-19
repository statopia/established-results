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
theorem statopia_math_node_1092786669_2c060fbd : ∀ (B : ℕ) (hB : 1 ≤ B),
    let K : ℝ := (2 : ℝ) ^ B;
    let c : ℝ := Real.rpow 2 (-(2 * (B : ℝ)));
    let F : ℝ → ℝ := fun u => u ^ 2 + c * Int.fract (u * K) * (1 - Int.fract (u * K));
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ F u ∧ F u ≤ 1) ∧
      F 0 = 0 ∧
      F 1 = 1 ∧
      (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |F u - u ^ 2| ≤ c) ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → F a + F b ≤ F (a + b)) ∧
      (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        F u - u ^ 2 = c * Int.fract (u * K) * (1 - Int.fract (u * K))) := by
  /- @proof-region region.target-node.session.c01b060e646e7bce begin -/
  intro B hB
  dsimp only
  let K : ℝ := (2 : ℝ)^B
  let c : ℝ := Real.rpow 2 (-(2*(B:ℝ)))
  let F : ℝ → ℝ := fun u => u^2 + c * Int.fract (u*K) * (1-Int.fract (u*K))
  change (∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ F u ∧ F u ≤ 1) ∧ F 0 = 0 ∧ F 1 = 1 ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |F u-u^2| ≤ c) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ 1 → F a+F b ≤ F (a+b)) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → F u-u^2=c*Int.fract (u*K)*(1-Int.fract (u*K)))
  have hK : 0 < K := by dsimp [K]; positivity
  have hc : c = (K^2)⁻¹ := by
    dsimp [c,K]
    rw [show -(2*(B:ℝ)) = -((B*2:ℕ):ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcK : c*K^2=1 := by rw [hc]; field_simp
  have hKn : K = ((2^B:ℕ):ℝ) := by simp [K]
  have hfract_le : ∀ u : ℝ, 0 ≤ u → Int.fract (u*K) ≤ u*K := by
    intro u hu
    have hf : (0:ℤ) ≤ ⌊u*K⌋ := Int.floor_nonneg.mpr (mul_nonneg hu hK.le)
    have hf' : (0:ℝ) ≤ (⌊u*K⌋:ℝ) := by exact_mod_cast hf
    rw [Int.fract]
    linarith
  have hFnonneg : ∀ u : ℝ, 0 ≤ F u := by
    intro u
    have hr := Int.fract_nonneg (u*K)
    have hr1 := Int.fract_lt_one (u*K)
    exact add_nonneg (sq_nonneg u) (mul_nonneg (mul_nonneg hc0 hr) (by linarith))
  have hFK : Int.fract K = 0 := by rw [hKn]; exact Int.fract_natCast _
  have hF1 : F 1 = 1 := by simp only [F, one_mul, one_pow, hFK, mul_zero, zero_mul, add_zero]
  have hFle : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → F u ≤ u := by
    intro u hu hu1
    by_cases he : u=1
    · subst u; rw [hF1]
    have hut : u<1 := lt_of_le_of_ne hu1 he
    have hf : ⌊u*K⌋ < (2^B:ℕ) := Int.floor_lt.mpr (by
      push_cast
      change u*K<K
      exact (mul_lt_mul_of_pos_right hut hK).trans_eq (one_mul K))
    have hf' : (⌊u*K⌋:ℝ) ≤ K-1 := by
      have hi : ⌊u*K⌋ ≤ (2^B:ℕ)-1 := by omega
      have hi' : (⌊u*K⌋:ℝ) ≤ ((2^B:ℕ):ℝ)-1 := by exact_mod_cast hi
      simpa only [← hKn] using hi'
    have hr : 0 ≤ Int.fract (u*K) := Int.fract_nonneg _
    have hr1 : 0 ≤ 1-Int.fract (u*K) := le_of_lt (sub_pos.mpr (Int.fract_lt_one _))
    have hright : 1-Int.fract (u*K) ≤ K*(1-u) := by
      rw [Int.fract]
      nlinarith
    have hm := mul_le_mul (hfract_le u hu) hright hr1 (mul_nonneg hu hK.le)
    have hm' := mul_le_mul_of_nonneg_left hm hc0
    have heq : c*((u*K)*(K*(1-u)))=u*(1-u) := by
      calc c*((u*K)*(K*(1-u))) = (c*K^2)*(u*(1-u)) := by ring
        _ = u*(1-u) := by rw [hcK,one_mul]
    rw [heq] at hm'
    dsimp only [F]
    nlinarith [hm']
  refine ⟨(fun u hu hu1 => ⟨hFnonneg u, (hFle u hu hu1).trans hu1⟩), ?_, hF1, ?_, ?_, ?_⟩
  · simp [F]
  · intro u hu hu1
    have hr := Int.fract_nonneg (u*K)
    have hr1 := Int.fract_lt_one (u*K)
    have hp : 0 ≤ c*Int.fract (u*K)*(1-Int.fract (u*K)) := mul_nonneg (mul_nonneg hc0 hr) (by linarith)
    have hp1 : Int.fract (u*K)*(1-Int.fract (u*K)) ≤ 1 := by nlinarith
    dsimp only [F]
    rw [add_sub_cancel_left, abs_of_nonneg hp]
    nlinarith [mul_le_mul_of_nonneg_left hp1 hc0]
  · intro a b ha hb hab
    let r := Int.fract (a*K)
    let s := Int.fract (b*K)
    let t := Int.fract ((a+b)*K)
    have hr0 : 0 ≤ r := Int.fract_nonneg _
    have hs0 : 0 ≤ s := Int.fract_nonneg _
    have ht0 : 0 ≤ t := Int.fract_nonneg _
    have hr1 : r<1 := Int.fract_lt_one _
    have hs1 : s<1 := Int.fract_lt_one _
    have ht1 : t<1 := Int.fract_lt_one _
    have hm := mul_le_mul (hfract_le a ha) (hfract_le b hb) hs0 (mul_nonneg ha hK.le)
    have hcs := mul_le_mul_of_nonneg_left hm hc0
    have habrs : c*r*s ≤ a*b := by
      have heq : c*((a*K)*(b*K))=a*b := by
        calc c*((a*K)*(b*K)) = (c*K^2)*(a*b) := by ring
          _ = a*b := by rw [hcK,one_mul]
      rw [heq] at hcs
      dsimp only [r,s]
      nlinarith [hcs]
    obtain ⟨z,hz⟩ := Int.fract_add (a*K) (b*K)
    rw [← add_mul] at hz
    change t-r-s=(z:ℝ) at hz
    have hzlo : (-2:ℝ)<(z:ℝ) := by linarith
    have hzhi : (z:ℝ)<1 := by linarith
    have hzlo' : (-2:ℤ)<z := by exact_mod_cast hzlo
    have hzhi' : z<1 := by exact_mod_cast hzhi
    have hzcase : z=0 ∨ z= -1 := by omega
    dsimp only [F]
    change a^2+c*r*(1-r)+(b^2+c*s*(1-s)) ≤ (a+b)^2+c*t*(1-t)
    rcases hzcase with he | he
    · rw [he, Int.cast_zero] at hz
      have ht : t=r+s := by linarith
      rw [ht]
      nlinarith
    · rw [he, Int.cast_neg, Int.cast_one] at hz
      have ht : t=r+s-1 := by linarith
      have hrs : 1 ≤ r+s := by linarith
      have hcrs := mul_nonneg hc0 (sub_nonneg.mpr hrs)
      rw [ht]
      nlinarith
  · intro u _ _
    simp [F]
  /- @proof-region region.target-node.session.c01b060e646e7bce end -/

end

end Statlib.Imported

