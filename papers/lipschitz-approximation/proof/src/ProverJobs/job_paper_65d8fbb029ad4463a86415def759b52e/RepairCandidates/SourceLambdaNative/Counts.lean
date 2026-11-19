import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000

theorem native_source_lambda_passiveCells_card (m J : ℕ) (lam : passiveLambda m J) :
    Fintype.card (passiveCells m J lam)=∏j,passiveCellCount J (lam j) := by
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro j hj
  cases he : lam j <;> simp [he,passiveCellCount,hierarchicalCell]

theorem native_source_lambda_dyadic_level_sum (J : ℕ) : (∑l:Fin J,2^(l:ℕ))+1=2^J := by
  rw [Fin.sum_univ_eq_sum_range]
  induction J with
  | zero=>simp
  | succ J ih=>rw [Finset.sum_range_succ,pow_succ];omega

theorem native_source_lambda_passiveCellCount_sum (J : ℕ) : (∑t:Fin 2 ⊕ Fin J,passiveCellCount J t)=2^J+1 := by
  rw [Fintype.sum_sum_type]
  have hleft : (∑e:Fin 2,passiveCellCount J (Sum.inl e))=2 := by simp [passiveCellCount]
  rw [hleft]
  change 2+(∑l:Fin J,2^(l:ℕ))=2^J+1
  have := native_source_lambda_dyadic_level_sum J
  omega

theorem native_source_lambda_passiveCells_total (m J : ℕ) :
    (∑lam:passiveLambda m J,Fintype.card (passiveCells m J lam))=(2^J+1)^m := by
  classical
  simp_rw [native_source_lambda_passiveCells_card]
  rw [←Fintype.prod_sum (fun (_j:Fin m)(t:Fin 2 ⊕ Fin J)=>passiveCellCount J t)]
  simp_rw [native_source_lambda_passiveCellCount_sum]
  simp

theorem native_source_lambda_intermediate_cell_count_total (d q J : ℕ) :
    (∑lam:passiveLambda (d-q) J,2^(J*q)*Fintype.card (passiveCells (d-q) J lam))=
      2^(J*q)*(2^J+1)^(d-q) := by
  rw [←Finset.mul_sum,native_source_lambda_passiveCells_total]
end
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

theorem native_source_lambda_scale_sum (m J : ℕ) (κ : ℝ) (hk : 0<κ) :
    (∑lam : passiveLambda m J,∏i : passiveDetailSet m J lam,
      (Sum.elim (fun _ : Fin 2=>(1:ℝ)) (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam i))^κ)≤
      (2+(1-(2:ℝ)^(-κ))⁻¹)^m := by
  classical
  let v : Fin 2⊕Fin J→ℝ:=fun t=>(Sum.elim (fun _ : Fin 2=>(1:ℝ))
    (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) t)^κ
  have hv0 : ∀t,0≤ v t := by intro t;cases t <;> dsimp [v] <;> positivity
  have hproj (lam : passiveLambda m J) :
      (∏i : passiveDetailSet m J lam,
        (Sum.elim (fun _ : Fin 2=>(1:ℝ)) (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam i))^κ)=
        ∏j : Fin m,v (lam j) := by
    change (∏i : passiveDetailSet m J lam,v (lam i))=∏j : Fin m,v (lam j)
    rw [Finset.prod_coe_sort (passiveDetailSet m J lam) (fun i=>v (lam i))]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i hi hnot
    cases he : lam i with
    | inl e=>simp [v,he]
    | inr l=>exact False.elim (hnot (by simp [passiveDetailSet,he]))
  simp_rw [hproj]
  rw [←Fintype.prod_sum (fun (_ : Fin m) (t : Fin 2⊕Fin J)=>v t)]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply pow_le_pow_left₀ (Finset.sum_nonneg (fun t _=>hv0 t))
  rw [Fintype.sum_sum_type]
  have he : (∑i : Fin 2,v (Sum.inl i))=2 := by simp [v]
  rw [he]
  gcongr 1
  let a : ℝ:=(2:ℝ)^(-κ)
  have ha : 0< a := Real.rpow_pos_of_pos (by norm_num) _
  have ha1 : a<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hv (i : Fin J) : v (Sum.inr i)=a^(i:ℕ) := by
    dsimp only [v,a,Sum.elim_inr]
    rw [←Real.rpow_neg_eq_inv_rpow]
    rw [←Real.rpow_natCast (2:ℝ),←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    rw [mul_comm,Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  simp_rw [hv]
  rw [Fin.sum_univ_eq_sum_range]
  change (∑i∈Finset.range J,a^i)≤(1-a)⁻¹
  rw [←one_div]
  apply (le_div_iff₀ (by linarith : 0<1-a)).2
  have hg:=geom_sum_mul a J
  have hpow : 0≤ a^J := pow_nonneg ha.le _
  nlinarith
end
end Statlib.Imported
#print axioms Statlib.Imported.native_source_lambda_scale_sum
#print axioms Statlib.Imported.native_source_lambda_intermediate_cell_count_total

