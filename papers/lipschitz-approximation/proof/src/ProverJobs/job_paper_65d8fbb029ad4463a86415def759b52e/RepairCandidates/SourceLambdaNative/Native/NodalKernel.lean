import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceLambdaNative.Native.NodalCentered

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
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem native_source_lambda_hierarchical_nodal_kernel : (∀ (J : ℕ) (a : Fin (2^J+1)) (y : ℝ),
psi (((2:ℝ)^J)*max 0 (min 1 y)-((a:ℕ):ℝ))=
      ∑u:hierarchicalIndex J,(∑v:Fin 3,hierarchicalWeight J u v*
        (if a=hierarchicalNode J u v then 1 else 0))*hierarchicalBasis J u y) := by
  /- @proof-region region.native.SourceLambda.NodalKernel begin -/
  classical
  have native_source_lambda_hierarchicalNodeNat_le : ∀ (J : ℕ) (u : hierarchicalIndex J) (v : Fin 3),
    hierarchicalNodeNat J u v≤2^J := by
    intro J u v
    cases u with
    | inl e =>
      have he : (e:ℕ)≤1 := by omega
      simpa [hierarchicalNodeNat] using Nat.mul_le_mul_right (2^J) he
    | inr lp =>
      have hv : centeredNumerator v≤2 := by fin_cases v <;> norm_num [centeredNumerator]
      have hl : (lp.1:ℕ)+1≤J := by have := lp.1.isLt;omega
      have hp : (lp.2:ℕ)<2^(lp.1:ℕ) := lp.2.isLt
      have hn : 2*(lp.2:ℕ)+centeredNumerator v≤2^((lp.1:ℕ)+1) := by rw [pow_succ];omega
      calc _ ≤ 2^((lp.1:ℕ)+1)*2^(J-((lp.1:ℕ)+1)) := Nat.mul_le_mul_right _ hn
        _ = 2^J := by rw [←pow_add,Nat.add_sub_of_le hl]
  have native_source_lambda_hierarchicalNode_real : ∀ (J : ℕ) (lp : Σl:Fin J,Fin (2^(l:ℕ))) (v : Fin 3),
    ((hierarchicalNode J (Sum.inr lp) v:ℕ):ℝ)/((2:ℝ)^J)=
          (((lp.2:ℕ):ℝ)+(centeredNumerator v:ℝ)/2)*((2:ℝ)^(lp.1:ℕ))⁻¹ := by
    intro J lp v
    have hl : (lp.1:ℕ)+1≤J := by have := lp.1.isLt;omega
    have hpow : (2:ℝ)^J=(2:ℝ)^((lp.1:ℕ)+1)*(2:ℝ)^(J-((lp.1:ℕ)+1)) := by
      rw [←pow_add,Nat.add_sub_of_le hl]
    change (((2*(lp.2:ℕ)+centeredNumerator v)*2^(J-((lp.1:ℕ)+1)):ℕ):ℝ)/((2:ℝ)^J)=_
    push_cast
    rw [hpow,pow_succ]
    field_simp
    <;> ring
  have native_source_lambda_psi_nat_grid : ∀ (J : ℕ) (a n : Fin (2^J+1)),
    psi (((2:ℝ)^J)*((n:ℕ):ℝ)/((2:ℝ)^J)-((a:ℕ):ℝ))=if a=n then 1 else 0 := by
    intro J a n
    have hk : (2:ℝ)^J≠0 := by positivity
    rw [mul_div_cancel_left₀ _ hk]
    by_cases he : a=n
    · subst a
      norm_num [psi,relu]
    · have hv : 1≤|((n:ℕ):ℝ)-((a:ℕ):ℝ)| := by
        have hne : (a:ℕ)≠(n:ℕ) := fun hh=>he (Fin.ext hh)
        rcases lt_or_gt_of_ne hne with h | h
        · have hc : ((a:ℕ):ℝ)+1≤((n:ℕ):ℝ) := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have hc : ((n:ℕ):ℝ)+1≤((a:ℕ):ℝ) := by exact_mod_cast h
          rw [abs_of_nonpos (by linarith)]
          linarith
      rw [if_neg he]
      unfold psi relu
      exact max_eq_right (by linarith)
  intro J a y
  classical
  let F : ℝ→ℝ := fun t=>psi (((2:ℝ)^J)*max 0 (min 1 t)-((a:ℕ):ℝ))
  have hgrid (u : hierarchicalIndex J) (v : Fin 3) :
      F (((hierarchicalNode J u v:ℕ):ℝ)/((2:ℝ)^J))=if a=hierarchicalNode J u v then 1 else 0 := by
    have hk : (0:ℝ)<(2:ℝ)^J := by positivity
    have hbound : (0:ℝ)≤((hierarchicalNode J u v:ℕ):ℝ)/((2:ℝ)^J) ∧
        ((hierarchicalNode J u v:ℕ):ℝ)/((2:ℝ)^J)≤1 := by
      constructor
      · positivity
      · apply (div_le_one hk).mpr
        exact_mod_cast native_source_lambda_hierarchicalNodeNat_le J u v
    dsimp only [F]
    rw [min_eq_right hbound.2,max_eq_right hbound.1]
    simpa only [mul_div_assoc] using native_source_lambda_psi_nat_grid J a (hierarchicalNode J u v)
  have hdelta (u : hierarchicalIndex J) :
      (∑v:Fin 3,hierarchicalWeight J u v*(if a=hierarchicalNode J u v then 1 else 0))=
      ∑v:Fin 3,hierarchicalWeight J u v*F (((hierarchicalNode J u v:ℕ):ℝ)/((2:ℝ)^J)) := by
    simp_rw [hgrid]
  simp_rw [hdelta]
  have hend : (∑e:Fin 2,(∑v:Fin 3,hierarchicalWeight J (Sum.inl e) v*
      F (((hierarchicalNode J (Sum.inl e) v:ℕ):ℝ)/((2:ℝ)^J)))*hierarchicalBasis J (Sum.inl e) y)=
      F 0*rhoEnd 0 y+F 1*rhoEnd 1 y := by
    rw [Fin.sum_univ_two]
    norm_num [hierarchicalWeight,hierarchicalNode,hierarchicalNodeNat,hierarchicalBasis,
      Fin.sum_univ_succ,Fin.sum_univ_one]
  have hdet (lp : Σl:Fin J,Fin (2^(l:ℕ))) :
      (∑v:Fin 3,hierarchicalWeight J (Sum.inr lp) v*
        F (((hierarchicalNode J (Sum.inr lp) v:ℕ):ℝ)/((2:ℝ)^J)))*hierarchicalBasis J (Sum.inr lp) y=
      hierarchicalCoefficient F (lp.1:ℕ) (lp.2:ℕ)*vTentLvl (lp.1:ℕ) (lp.2:ℕ) y := by
    simp_rw [native_source_lambda_hierarchicalNode_real]
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    norm_num [hierarchicalWeight,hierarchicalBasis,centeredNumerator,LipschitzIntermediateRepair.centeredWeight,
      hierarchicalCoefficient]
    ring
  rw [Fintype.sum_sum_type,hend]
  simp_rw [hdet]
  rw [Fintype.sum_sigma]
  have hn := native_source_lambda_nodal_hierarchical_centered J (a:ℕ) y
  dsimp only at hn
  have hi (l : Fin J) : (∑p:Fin (2^(l:ℕ)),hierarchicalCoefficient F (l:ℕ) (p:ℕ)*vTentLvl (l:ℕ) (p:ℕ) y)=
      ∑p∈Finset.range (2^(l:ℕ)),hierarchicalCoefficient F (l:ℕ) p*vTentLvl (l:ℕ) p y :=
    Fin.sum_univ_eq_sum_range (fun p=>hierarchicalCoefficient F (l:ℕ) p*vTentLvl (l:ℕ) p y) _
  simp_rw [hi]
  rw [Fin.sum_univ_eq_sum_range (fun l:ℕ=>∑p∈Finset.range (2^l),hierarchicalCoefficient F l p*vTentLvl l p y) J]
  exact hn
  /- @proof-region region.native.SourceLambda.NodalKernel end -/
end
end Statlib.Imported

