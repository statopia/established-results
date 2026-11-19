import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3205697717_7c1c6952_e5974597
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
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
theorem statopia_math_node_3825998749_6a119e2a : ∀ (d : ℕ) (hd : 2 ≤ d)
    (A : Finset (Fin d)) (lev : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ)
    (c : ℝ) (x : Fin d → ℝ) (hx : x∈unitCube d),
    let bd := {k : Fin d // k∉A} → Fin 2
    let ext : bd → Fin d → Fin 2 := fun eps k => if hk : k∈A then 0 else eps ⟨k,hk⟩
    ULambda d A lev f x/c =
      ∑ eps : bd,
        (∑ a : ((k : Fin d) → Fin (2^levEff d A lev k)),
          (mixedCenterDiff d A lev f (epsVal (ext eps)) (fun k => (a k).val)/c)*
            ∏ k : Fin d,if k∈A then
              max (1-|(2:ℝ)^(lev k+1)*x k-((2:ℝ)*((a k).val:ℝ)+1)|) 0 else 1)*
          ∏ k : Fin d,if k∈A then 1 else rhoEndpoint (ext eps k) (x k) := by
  /- @proof-region region.target-node.session.f2c0f529d9aebd1e begin -/
  classical
  have zero_inactive_boundary_sum : ∀ (d : ℕ) (A : Finset (Fin d))
    (g : ({k : Fin d // k ∉ A} → Fin 2) → ℝ),
    ((2:ℝ)^A.card)⁻¹ * ∑ eps : Fin d → Fin 2, g (fun k => eps k.val) =
      ∑ eps : {k : Fin d // k ∉ A} → Fin 2, g eps := by
    intro d A g
    classical
    let split : (Fin d → Fin 2) ≃
        ({k : Fin d // k ∈ A} → Fin 2) × ({k : Fin d // k ∉ A} → Fin 2) :=
      { toFun := fun eps => (fun k => eps k.val,fun k => eps k.val)
        invFun := fun v k => if hk:k ∈ A then v.1 ⟨k,hk⟩ else v.2 ⟨k,hk⟩
        left_inv := by intro eps; funext k; dsimp only; split_ifs <;> rfl
        right_inv := by
          intro v
          apply Prod.ext
          · funext k; simp only [dif_pos k.property]
          · funext k; simp only [dif_neg k.property] }
    have hs : (∑ eps : Fin d → Fin 2, g (fun k => eps k.val)) =
        (2:ℝ)^A.card * ∑ eps : {k : Fin d // k ∉ A} → Fin 2, g eps := by
      change (∑ eps : Fin d → Fin 2, g (split eps).2) = _
      rw [split.sum_comp (fun v => g v.2)]
      rw [Fintype.sum_prod_type]
      simp [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,nsmul_eq_mul]
    rw [hs,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2:ℝ)≠0)),one_mul]
  intro d hd A lev f c x hx
  classical
  dsimp only
  let bd := {k : Fin d // k∉A} → Fin 2
  let ext : bd → Fin d → Fin 2 := fun eps k => if hk : k∈A then 0 else eps ⟨k,hk⟩
  let restrict : (Fin d → Fin 2) → bd := fun eps k => eps k.val
  let V : ((k : Fin d) → Fin (2^levEff d A lev k)) → ℝ := fun a =>
    ∏ k : Fin d,if k∈A then
      max (1-|(2:ℝ)^(lev k+1)*x k-((2:ℝ)*((a k).val:ℝ)+1)|) 0 else 1
  let P : bd → ℝ := fun eps => ∏ k : Fin d,if k∈A then 1 else rhoEndpoint (ext eps k) (x k)
  let H : bd → ℝ := fun eps =>
    (∑ a : ((k : Fin d) → Fin (2^levEff d A lev k)),
      (mixedCenterDiff d A lev f (epsVal (ext eps)) (fun k => (a k).val)/c)*V a)*P eps
  have hCoef : ∀ (eps : Fin d → Fin 2) (a : Fin d → ℕ),
      mixedCenterDiff d A lev f (epsVal eps) a =
        mixedCenterDiff d A lev f (epsVal (ext (restrict eps))) a := by
    intro eps a
    unfold mixedCenterDiff
    apply Finset.sum_congr rfl
    intro nu _
    congr 1
    apply congrArg f
    funext k
    by_cases hk:k∈A
    · simp [hk]
    · simp [hk,epsVal,ext,restrict]
  have hFactor : ∀ (eps : Fin d → Fin 2)
      (a : ((k : Fin d) → Fin (2^levEff d A lev k))),
      (∏ k : Fin d, if k∈A then
        max (1-|(2:ℝ)^(lev k+1)*x k-((2:ℝ)*((a k).val:ℝ)+1)|) 0
        else rhoEndpoint (eps k) (x k)) = V a*P (restrict eps) := by
    intro eps a
    dsimp only [V,P]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk:k∈A
    · simp [hk]
    · simp [hk,ext,restrict]
  rw [statopia_math_node_3205697717_7c1c6952 d hd A lev f x hx]
  have hwhole :
      (∑ eps : Fin d → Fin 2,
        ∑ a : ((k : Fin d) → Fin (2^levEff d A lev k)),
          mixedCenterDiff d A lev f (epsVal eps) (fun k => (a k).val)*
            (∏ k : Fin d, if k∈A then
              max (1-|(2:ℝ)^(lev k+1)*x k-((2:ℝ)*((a k).val:ℝ)+1)|) 0
              else rhoEndpoint (eps k) (x k)))/c =
        ∑ eps : Fin d → Fin 2,H (restrict eps) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro eps _
    rw [Finset.sum_div]
    dsimp only [H]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [hCoef eps,hFactor eps]
    ring
  rw [mul_div_assoc,hwhole]
  exact zero_inactive_boundary_sum d A H
  /- @proof-region region.target-node.session.f2c0f529d9aebd1e end -/

end

end Statlib.Imported

