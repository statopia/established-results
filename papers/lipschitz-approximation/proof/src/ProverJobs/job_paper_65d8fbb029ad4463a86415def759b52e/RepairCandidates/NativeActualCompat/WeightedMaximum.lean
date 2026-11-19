import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.OperatorBridge

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.LipschitzIntermediateRepair
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem intermediate_weighted_coefficient_maximum : ∀ (d q J : ℕ) (hqd : q ≤ d) (s : ℝ) (f : (Fin d → ℝ) → ℝ) (hf : f∈HolderClass d s 1) (α : Fin d → ℕ) (hα : midxNorm α ≤ Nat.ceil s-1) (η : Fin q → ℕ) (lam : passiveLambda (d-q) J) (w C : ℝ) (hbound : ∀(k : Fin q → Fin (2^J)) (b : passiveCells (d-q) J lam),
      w*|intermediateTensorCoefficient d q J hqd α f η lam k b| ≤ C),
    ∃dstar : ℝ,0 ≤ dstar ∧ dstar ≤ (2:ℝ)^d ∧
      (∀(k : Fin q → Fin (2^J)) (b : passiveCells (d-q) J lam),
        |intermediateTensorCoefficient d q J hqd α f η lam k b| ≤ dstar) ∧
      (∃(k : Fin q → Fin (2^J)) (b : passiveCells (d-q) J lam),
        |intermediateTensorCoefficient d q J hqd α f η lam k b|=dstar) ∧ w*dstar ≤ C := by
  /- @proof-region region.native.WeightedMaximum begin -/
  have hierarchicalCellNonempty : ∀ (J : ℕ) (t : Fin 2 ⊕ Fin J), Nonempty (hierarchicalCell J t) := by
    intro J t
    cases t with
    | inl e => exact ⟨⟨0, by simp [hierarchicalCell]⟩⟩
    | inr l => exact ⟨⟨0, by simpa [hierarchicalCell] using (pow_pos (by decide : 0 < (2 : ℕ)) (l : ℕ))⟩⟩
  intro d q J hqd s f hf α hα η lam w C hbound
  have hierarchicalNodeNat_le : ∀ (J : ℕ) (u : hierarchicalIndex J) (v : Fin 3),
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
  have hierarchicalWeight_l1 : ∀ (J : ℕ) (u : hierarchicalIndex J),
      (∑v:Fin 3,|hierarchicalWeight J u v|)≤2 := by
    intro J u
    cases u <;> norm_num [hierarchicalWeight,LipschitzIntermediateRepair.centeredWeight,
      Fin.sum_univ_succ,Fin.sum_univ_one]
  have passiveTensorCoefficient_envelope : ∀ (m J : ℕ) (a : (Fin m→ℝ)→ℝ) (B : ℝ) (hB : 0≤B) (ha : ∀z∈unitCube m,|a z|≤B) (u : Fin m→hierarchicalIndex J),
      |passiveTensorCoefficient m J a u|≤(2:ℝ)^m*B := by
    intro m J a B hB ha u
    classical
    have hnode (v : Fin m→Fin 3) : (fun j=>((hierarchicalNode J (u j) (v j):ℕ):ℝ)/((2:ℝ)^J))∈unitCube m := by
      constructor
      · intro j;positivity
      · intro j
        apply (div_le_one (by positivity : (0:ℝ)<(2:ℝ)^J)).mpr
        exact_mod_cast hierarchicalNodeNat_le J (u j) (v j)
    have hw : (∑v:Fin m→Fin 3,∏j,|hierarchicalWeight J (u j) (v j)|)≤(2:ℝ)^m := by
      rw [←Fintype.prod_sum (fun (j:Fin m)(v:Fin 3)=>|hierarchicalWeight J (u j) v|)]
      calc _ ≤ ∏_j:Fin m,(2:ℝ) := by
            apply Finset.prod_le_prod
            · intro j _;positivity
            · intro j _;exact hierarchicalWeight_l1 J (u j)
        _ = _ := by simp
    unfold passiveTensorCoefficient
    calc _ ≤ ∑v:Fin m→Fin 3,|(∏j,hierarchicalWeight J (u j) (v j))*
            a (fun j=>((hierarchicalNode J (u j) (v j):ℕ):ℝ)/((2:ℝ)^J))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑v:Fin m→Fin 3,(∏j,|hierarchicalWeight J (u j) (v j)|)*B := by
        apply Finset.sum_le_sum
        intro v _
        rw [abs_mul,Finset.abs_prod]
        exact mul_le_mul_of_nonneg_left (ha _ (hnode v)) (Finset.prod_nonneg (fun _ _=>abs_nonneg _))
      _ = (∑v:Fin m→Fin 3,∏j,|hierarchicalWeight J (u j) (v j)|)*B := by rw [Finset.sum_mul]
      _ ≤ (2:ℝ)^m*B := mul_le_mul_of_nonneg_right hw hB
  have intermediate_coefficient_envelope : ∀ (d q J : ℕ) (hqd : q≤d) (s : ℝ) (f : (Fin d→ℝ)→ℝ) (hf : f∈HolderClass d s 1) (alpha : Fin d→ℕ) (halpha : midxNorm alpha≤Nat.ceil s-1) (eta : Fin q→ℕ) (k : Fin q→Fin (2^J)) (z : Fin (d-q)→ℝ) (hz : z∈unitCube (d-q)),
      |coefA q (((2:ℝ)^J)⁻¹) (fun w:Fin d→ℝ=>partialDeriv f alpha w/(midxFact alpha:ℝ))
        (fun i:Fin q=>alpha ⟨(i:ℕ),lt_of_lt_of_le i.isLt hqd⟩) eta (fun i=>(k i:ℕ)) z|≤(2:ℝ)^q := by
    intro d q J hqd s f hf alpha halpha eta k z hz
    classical
    have hK : (0:ℝ)<(2:ℝ)^J := by positivity
    have hKh : (2:ℝ)^J * (((2:ℝ)^J)⁻¹)=1 := mul_inv_cancel₀ (ne_of_gt hK)
    have hgrid : ∀nu:Fin q→Fin 2,
        splitPt (d:=d) q (((2:ℝ)^J)⁻¹) (fun i=>(k i:ℕ)) (fun i=>(nu i:ℕ)) z ∈ unitCube d := by
      intro nu
      have hcoord : ∀i:Fin d,
        0≤splitPt (d:=d) q (((2:ℝ)^J)⁻¹) (fun i=>(k i:ℕ)) (fun i=>(nu i:ℕ)) z i ∧
        splitPt (d:=d) q (((2:ℝ)^J)⁻¹) (fun i=>(k i:ℕ)) (fun i=>(nu i:ℕ)) z i≤1 := by
        intro i
        unfold splitPt
        split_ifs with hi
        · have hk0 : (0:ℝ)≤(k ⟨(i:ℕ),hi⟩:ℝ) := by positivity
          have hnu0 : (0:ℝ)≤(nu ⟨(i:ℕ),hi⟩:ℝ) := by positivity
          have hsum : (k ⟨(i:ℕ),hi⟩:ℕ)+(nu ⟨(i:ℕ),hi⟩:ℕ)≤2^J := by
            have := (k ⟨(i:ℕ),hi⟩).isLt
            have := (nu ⟨(i:ℕ),hi⟩).isLt
            omega
          have hsumR : (k ⟨(i:ℕ),hi⟩:ℝ)+(nu ⟨(i:ℕ),hi⟩:ℝ)≤(2:ℝ)^J := by exact_mod_cast hsum
          constructor
          · positivity
          · calc _ ≤ (((2:ℝ)^J)⁻¹)*(2:ℝ)^J := mul_le_mul_of_nonneg_left hsumR (by positivity)
              _ = 1 := inv_mul_cancel₀ (ne_of_gt hK)
        · exact ⟨hz.1 _,hz.2 _⟩
      exact ⟨fun i=>(hcoord i).1,fun i=>(hcoord i).2⟩
    have hfactN : 1 ≤ midxFact alpha := by
      apply Nat.one_le_iff_ne_zero.mpr
      unfold midxFact
      exact Finset.prod_ne_zero_iff.mpr (fun i _=>Nat.factorial_ne_zero _)
    have hfact : (1:ℝ)≤(midxFact alpha:ℝ) := by exact_mod_cast hfactN
    have hfact0 : (0:ℝ)<(midxFact alpha:ℝ) := lt_of_lt_of_le zero_lt_one hfact
    have hg : ∀nu:Fin q→Fin 2,
        |partialDeriv f alpha (splitPt q (((2:ℝ)^J)⁻¹) (fun i=>(k i:ℕ)) (fun i=>(nu i:ℕ)) z)/(midxFact alpha:ℝ)|≤1 := by
      intro nu
      rw [abs_div,abs_of_pos hfact0]
      apply (div_le_one hfact0).mpr
      exact le_trans (hf.2.1 alpha halpha _ (hgrid nu)) hfact
    unfold coefA
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    calc _ ≤ ∑nu:Fin q→Fin 2,
        |(-1:ℝ)^(∑i,eta i*(nu i:ℕ))*
          (partialDeriv f alpha (splitPt q (((2:ℝ)^J)⁻¹) (fun i=>(k i:ℕ)) (fun i=>(nu i:ℕ)) z)/(midxFact alpha:ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑_nu:Fin q→Fin 2,(1:ℝ) := by
        apply Finset.sum_le_sum
        intro nu _
        rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact hg nu
      _ = (2:ℝ)^q := by simp [Fintype.card_fun]
  have intermediate_passive_tensor_coefficient_envelope : ∀ (d q J : ℕ) (hqd : q≤d) (s : ℝ) (f : (Fin d→ℝ)→ℝ) (hf : f∈HolderClass d s 1) (alpha : Fin d→ℕ) (halpha : midxNorm alpha≤Nat.ceil s-1) (eta : Fin q→ℕ) (k : Fin q→Fin (2^J)) (u : Fin (d-q)→hierarchicalIndex J),
      |passiveTensorCoefficient (d-q) J
        (fun z=>coefA q (((2:ℝ)^J)⁻¹) (fun w:Fin d→ℝ=>partialDeriv f alpha w/(midxFact alpha:ℝ))
          (fun i:Fin q=>alpha ⟨(i:ℕ),lt_of_lt_of_le i.isLt hqd⟩) eta (fun i=>(k i:ℕ)) z) u|≤(2:ℝ)^d := by
    intro d q J hqd s f hf alpha halpha eta k u
    have hc := passiveTensorCoefficient_envelope (d-q) J
      (fun z=>coefA q (((2:ℝ)^J)⁻¹) (fun w:Fin d→ℝ=>partialDeriv f alpha w/(midxFact alpha:ℝ))
        (fun i:Fin q=>alpha ⟨(i:ℕ),lt_of_lt_of_le i.isLt hqd⟩) eta (fun i=>(k i:ℕ)) z)
      ((2:ℝ)^q) (by positivity)
      (fun z hz=>intermediate_coefficient_envelope d q J hqd s f hf alpha halpha eta k z hz) u
    simpa only [←pow_add,Nat.sub_add_cancel hqd] using hc
  have intermediate_tensor_coefficient_maximum : ∀ (d q J : ℕ) (hqd : q≤d) (s : ℝ) (f : (Fin d→ℝ)→ℝ) (hf : f∈HolderClass d s 1) (alpha : Fin d→ℕ) (halpha : midxNorm alpha≤Nat.ceil s-1) (eta : Fin q→ℕ) (lam : passiveLambda (d-q) J),
      ∃dstar:ℝ, 0≤dstar ∧ dstar≤(2:ℝ)^d ∧
        (∀ (k : Fin q→Fin (2^J)) (b : passiveCells (d-q) J lam),
          |intermediateTensorCoefficient d q J hqd alpha f eta lam k b|≤dstar) ∧
        (∃ (k : Fin q→Fin (2^J)) (b : passiveCells (d-q) J lam),
          |intermediateTensorCoefficient d q J hqd alpha f eta lam k b|=dstar) := by
    intro d q J hqd s f hf alpha halpha eta lam
    classical
    let IX := (Fin q→Fin (2^J)) × passiveCells (d-q) J lam
    let C : IX→ℝ := fun ix=>|intermediateTensorCoefficient d q J hqd alpha f eta lam ix.1 ix.2|
    have hne : (Finset.univ:Finset IX).Nonempty := by
      exact ⟨⟨fun _=>⟨0,by positivity⟩,fun j=>Classical.choice (hierarchicalCellNonempty J (lam j))⟩,Finset.mem_univ _⟩
    obtain ⟨ix,hix,hmax⟩ := Finset.exists_max_image (Finset.univ:Finset IX) C hne
    refine ⟨C ix,abs_nonneg _,?_,?_,ix.1,ix.2,rfl⟩
    · simpa only [C,intermediateTensorCoefficient,intermediate_sourcePartial_eq,midxFact,Nat.cast_prod] using
        intermediate_passive_tensor_coefficient_envelope d q J hqd s f hf alpha halpha eta ix.1
          (passiveAssemble (d-q) J lam ix.2)
    · intro k b
      exact hmax ⟨k,b⟩ (Finset.mem_univ _)
  obtain ⟨D,hD0,hDmax,hD,hatt⟩ := intermediate_tensor_coefficient_maximum d q J hqd s f hf α hα η lam
  refine ⟨D,hD0,hDmax,hD,hatt,?_⟩
  obtain ⟨k,b,hkb⟩ := hatt
  rw [←hkb]
  exact hbound k b
  /- @proof-region region.native.WeightedMaximum end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_weighted_coefficient_maximum

