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
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem native_source_parameter_budget_generic : (∀ {I : Type} [Fintype I] [DecidableEq I]
    (q r : ℕ) (hq : 1≤ q) (h : ℝ) (hh : 0< h) (hh1 : h≤1)
    (H : I→ℝ) (hH : ∀i,0< H i) (hH1 : ∀i,H i≤1) (hhH : ∀i,h≤ H i)
    (κ D C : ℝ) (hκ : 0≤κ) (hD : 0≤ D) (hC : 1≤ C)
    (hGain : h^((r:ℝ)-1-(q:ℝ)/2)*D≤((2:ℝ)^q*C)*∏i,(H i)^(1/2+2*κ)),
let A:=((2:ℝ)^q)⁻¹*h^r/(∏i,(H i)^κ)*D
    let mesh : Fin q⊕I→ℝ:=Sum.elim (fun _=>h) H
    0≤ A ∧ A≤ C ∧
      (∀i : Fin q⊕I,A^2≤ C^2*(mesh i)^2*∏j,mesh j) ∧
      (∀i : Fin q⊕I,A/((mesh i)^(3/2:ℝ)/2)≤2*C) ∧
      A/((2*h)^(3/2:ℝ)/2)≤2*C) := by
  /- @proof-region region.native.SourceParameters.GenericBudget begin -/
  classical
  intro I _ _ q r hq h hh hh1 H hH hH1 hhH κ D C hκ hD hC hGain
  classical
  intro A mesh
  have hC0 : 0≤ C := by linarith
  have hc : 0<∏i,(H i)^κ := Finset.prod_pos (fun i _=>Real.rpow_pos_of_pos (hH i) _)
  have hA : 0≤ A := by dsimp only [A];positivity
  have hweak : h^((r:ℝ)-1-(q:ℝ)/2)*D≤((2:ℝ)^q*C)*∏i,(H i)^(1/2+κ) := by
    apply hGain.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.prod_le_prod (fun i _=>Real.rpow_nonneg (hH i).le _)
      (fun i _=>Real.rpow_le_rpow_of_exponent_ge (hH i) (hH1 i) (by linarith))
  have hp : h^r=h^((r:ℝ)-1-(q:ℝ)/2)*h^((1:ℝ)+(q:ℝ)/2) := by
    rw [←Real.rpow_add hh,←Real.rpow_natCast]
    congr 1
    ring
  have hprod : (∏i,(H i)^(1/2+κ))=(∏i,(H i)^(1/2:ℝ))*(∏i,(H i)^κ) := by
    simp_rw [Real.rpow_add (hH _)]
    exact Finset.prod_mul_distrib
  have hAB : A≤ C*h^((1:ℝ)+(q:ℝ)/2)*∏i,(H i)^(1/2:ℝ) := by
    have ht : 0≤((2:ℝ)^q)⁻¹*h^((1:ℝ)+(q:ℝ)/2)/(∏i,(H i)^κ) := by positivity
    calc
      _=(((2:ℝ)^q)⁻¹*h^((1:ℝ)+(q:ℝ)/2)/(∏i,(H i)^κ))*(h^((r:ℝ)-1-(q:ℝ)/2)*D) := by
        dsimp only [A]
        rw [hp]
        ring
      _≤(((2:ℝ)^q)⁻¹*h^((1:ℝ)+(q:ℝ)/2)/(∏i,(H i)^κ))*(((2:ℝ)^q*C)*∏i,(H i)^(1/2+κ)) :=
        mul_le_mul_of_nonneg_left hweak ht
      _=_ := by rw [hprod];field_simp
  have hpow : (h^((1:ℝ)+(q:ℝ)/2))^2=h^2*h^q := by
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul hh.le]
    have he : ((1:ℝ)+(q:ℝ)/2)*2=(2:ℝ)+(q:ℝ) := by ring
    norm_num only [Nat.cast_ofNat]
    rw [he,Real.rpow_add hh,Real.rpow_two,Real.rpow_natCast]
  have hPH : (∏i,(H i)^(1/2:ℝ))^2=∏i,H i := by
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i hi
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul (hH i).le]
    norm_num
  have hrootprod : 0≤∏i,(H i)^(1/2:ℝ) := Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (hH i).le _)
  have hHprod0 : 0≤∏i,H i := Finset.prod_nonneg (fun i _=>(hH i).le)
  have hbase : A^2≤ C^2*h^2*(h^q*∏i,H i) := by
    have hs:=(sq_le_sq₀ hA (by positivity : 0≤ C*h^((1:ℝ)+(q:ℝ)/2)*∏i,(H i)^(1/2:ℝ))).2 hAB
    simpa only [mul_pow,hpow,hPH,mul_assoc] using hs
  have hmesh0 : ∀i : Fin q⊕I,0< mesh i := by intro i;cases i <;> simp only [mesh,Sum.elim_inl,Sum.elim_inr];exact hh;exact hH _
  have hmesh1 : ∀i : Fin q⊕I,mesh i≤1 := by intro i;cases i <;> simp only [mesh,Sum.elim_inl,Sum.elim_inr];exact hh1;exact hH1 _
  have hmeshh : ∀i : Fin q⊕I,h≤ mesh i := by intro i;cases i <;> simp only [mesh,Sum.elim_inl,Sum.elim_inr];exact le_rfl;exact hhH _
  have hprodmesh : (∏i : Fin q⊕I,mesh i)=h^q*∏i,H i := by rw [Fintype.prod_sum_type];simp [mesh]
  have hsq : ∀i : Fin q⊕I,A^2≤ C^2*(mesh i)^2*∏j,mesh j := by
    intro i
    rw [hprodmesh]
    exact hbase.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hh.le (hmesh0 i).le).2 (hmeshh i)) (sq_nonneg C)) (by positivity))
  have hgeo : ∀i : Fin q⊕I,A≤ C*(mesh i)^(3/2:ℝ) := by
    intro i
    have hmi:=hmesh0 i
    have hpi : (∏j : Fin q⊕I,mesh j)≤ mesh i := by
      rw [←Finset.mul_prod_erase Finset.univ mesh (Finset.mem_univ i)]
      exact mul_le_of_le_one_right (hmesh0 i).le
        (Finset.prod_le_one (fun j _=>(hmesh0 j).le) (fun j _=>hmesh1 j))
    have hsq' : A^2≤ C^2*(mesh i)^3 := by
      exact (hsq i).trans (by nlinarith [mul_le_mul_of_nonneg_left hpi (mul_nonneg (sq_nonneg C) (sq_nonneg (mesh i)))])
    have he : ((mesh i)^(3/2:ℝ))^2=(mesh i)^3 := by
      rw [←Real.rpow_natCast _ 2,←Real.rpow_mul (hmesh0 i).le]
      norm_num [Real.rpow_natCast]
    apply (sq_le_sq₀ hA (by positivity : 0≤ C*(mesh i)^(3/2:ℝ))).1
    simpa only [mul_pow,he] using hsq'
  have hAcap : A≤ C := by
    let i : Fin q⊕I:=Sum.inl ⟨0,hq⟩
    exact (hgeo i).trans (mul_le_of_le_one_right hC0 (Real.rpow_le_one (hmesh0 i).le (hmesh1 i) (by norm_num)))
  have hratio : ∀i : Fin q⊕I,A/((mesh i)^(3/2:ℝ)/2)≤2*C := by
    intro i
    have hmi:=hmesh0 i
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(mesh i)^(3/2:ℝ)/2)).2
    have hg:=hgeo i
    nlinarith
  refine ⟨hA,hAcap,hsq,hratio,?_⟩
  have hg:=hgeo (Sum.inl (⟨0,hq⟩ : Fin q))
  change A≤ C*h^(3/2:ℝ) at hg
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(2*h)^(3/2:ℝ)/2)).2
  have hp2 : h^(3/2:ℝ)≤(2*h)^(3/2:ℝ) := Real.rpow_le_rpow hh.le (by linarith) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hp2 hC0]
  /- @proof-region region.native.SourceParameters.GenericBudget end -/
end
end Statlib.Imported

