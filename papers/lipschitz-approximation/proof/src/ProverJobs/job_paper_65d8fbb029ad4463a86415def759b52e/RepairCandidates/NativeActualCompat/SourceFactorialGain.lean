import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_781578336_ee55985a_35af4f42
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.RawPassiveHolder

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Topology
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
theorem intermediate_source_normalized_gain_factorial : ∀ (d p q : ℕ) (hp : 1 ≤ p) (hqp : q+p ≤ d) (e : Fin p → Fin d) (L : (Fin p → ℝ) →L[ℝ] (Fin d → ℝ)) (anchor : (Fin q → Fin 2) → Fin d → ℝ) (hbasis : ∀j,L (dirVec j)=dirVec (e j)) (hmaps : ∀i,Set.MapsTo (fun x=>L x+anchor i) (unitCube p) (unitCube d)) (hcontract : ∀i,∀x y : Fin p → ℝ,l2norm ((L x+anchor i)-(L y+anchor i)) ≤ l2norm (x-y)) (s θ : ℝ) (hs : 0<s) (hθ : 0 ≤ θ ∧ θ ≤ 2) (hmargin : (p:ℝ)*θ+(q:ℝ)/2+1<s) (f : (Fin d → ℝ) → ℝ) (hf : f∈HolderClass d s 1) (α : Fin d → ℕ) (hα : midxNorm α ≤ Nat.ceil s-1) (hr : 2 ≤ midxNorm α) (hqr : q ≤ midxNorm α) (sign : (Fin q → Fin 2) → ℝ) (hsign : ∀i,|sign i| ≤ 1) (H x0 : Fin p → ℝ) (hH : ∀j,0<H j ∧ H j ≤ 1) (hx0 : ∀j,H j/2 ≤ x0 j ∧ x0 j ≤ 1-H j/2) (h : ℝ) (hh : 0<h ∧ h ≤ 1) (hhH : ∀j,h ≤ H j),
    h^((midxNorm α:ℝ)-1-(q:ℝ)/2)*
      |IntermediateMixed.mixedCenteredDiff (fun x=>∑i : Fin q → Fin 2,sign i*(partialDeriv f α (L x+anchor i)/(midxFact α:ℝ))) H x0| ≤
      ((2:ℝ)^d/(midxFact α:ℝ))*∏j : Fin p,(H j)^θ := by
  /- @proof-region region.native.SourceFactorialGain begin -/
  have intermediate_weighted_mesh_transfer : ∀ (p : ℕ) (h a θ β : ℝ) (H : Fin p → ℝ) (hh : 0<h ∧ h ≤ 1) (hH : ∀j,h ≤ H j) (hδ : 0 ≤ θ-β) (ha : (p:ℝ)*(θ-β) ≤ a),
      h^a*(∏j : Fin p,(H j)^β) ≤ ∏j : Fin p,(H j)^θ := by
    intro p h a θ β H hh hH hδ ha
    have he : (∏j : Fin p,h^(θ-β))=h^((p:ℝ)*(θ-β)) := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [←Real.rpow_natCast,←Real.rpow_mul hh.1.le]
      congr 1
      ring
    have hhpow : h^a ≤ ∏j : Fin p,h^(θ-β) := by
      rw [he]
      exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 ha
    have hprod : 0 ≤ ∏j : Fin p,(H j)^β :=
      Finset.prod_nonneg (fun j hj=>Real.rpow_nonneg (hh.1.le.trans (hH j)) _)
    apply (mul_le_mul_of_nonneg_right hhpow hprod).trans
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro j hj
      exact mul_nonneg (Real.rpow_nonneg hh.1.le _) (Real.rpow_nonneg (hh.1.le.trans (hH j)) _)
    · intro j hj
      have hHp : 0<H j := hh.1.trans_le (hH j)
      calc h^(θ-β)*(H j)^β ≤ (H j)^(θ-β)*(H j)^β :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hh.1.le (hH j) hδ) (Real.rpow_nonneg hHp.le _)
        _ = (H j)^θ := by rw [←Real.rpow_add hHp]; congr 1; ring
  have intermediate_adaptive_beta : ∀ (p : ℕ) (hp : 1 ≤ p) (a θ σ : ℝ) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hσ : 0<σ) (hmargin : (p:ℝ)*θ-a<σ),
      let β := max 0 (θ-a/(p:ℝ))
      0 ≤ β ∧ β ≤ θ ∧ (p:ℝ)*β<σ ∧ 0 ≤ θ-β ∧ (p:ℝ)*(θ-β) ≤ a := by
    intro p hp a θ σ ha hθ hσ hmargin
    dsimp only
    have hpR : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
    have hpne : (p:ℝ)≠0 := hpR.ne'
    have had : 0 ≤ a/(p:ℝ) := div_nonneg ha hpR.le
    have he : (p:ℝ)*(a/(p:ℝ))=a := by field_simp
    by_cases hb : 0 ≤ θ-a/(p:ℝ)
    · rw [max_eq_right hb]
      refine ⟨hb,by linarith,?_,by linarith,?_⟩ <;> nlinarith
    · rw [max_eq_left (le_of_not_ge hb)]
      simp only [mul_zero,sub_zero]
      refine ⟨le_rfl,hθ,hσ,hθ,?_⟩
      nlinarith
  have intermediate_mixed_linear_family : ∀ (p : ℕ) (ι : Type) [Fintype ι] (g : ι → (Fin p → ℝ) → ℝ) (a : ι → ℝ) (H x0 : Fin p → ℝ),
      IntermediateMixed.mixedCenteredDiff (fun x=>∑i : ι,a i*g i x) H x0 =
        ∑i : ι,a i*IntermediateMixed.mixedCenteredDiff (g i) H x0 := by
    intro p ι _ g a H x0
    classical
    unfold IntermediateMixed.mixedCenteredDiff
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro ν hν
    ring
  have intermediate_weighted_mixed_family : ∀ (p : ℕ) (hp : 1 ≤ p) (ι : Type) [Fintype ι] (σ : ℝ) (hσ : 0<σ) (g : ι → (Fin p → ℝ) → ℝ) (hg : ∀i,IntermediateMixed.MemHolderWithin p σ 1 (g i)) (c : ι → ℝ) (hc : ∀i,|c i| ≤ 1) (H x0 : Fin p → ℝ) (hH : ∀j,0<H j ∧ H j ≤ 1) (hx0 : ∀j,H j/2 ≤ x0 j ∧ x0 j ≤ 1-H j/2) (β θ a h : ℝ) (hβ : 0 ≤ β ∧ β ≤ 2) (hβσ : (p:ℝ)*β<σ) (hh : 0<h ∧ h ≤ 1) (hhH : ∀j,h ≤ H j) (hδ : 0 ≤ θ-β) (ha : (p:ℝ)*(θ-β) ≤ a),
      h^a*|IntermediateMixed.mixedCenteredDiff (fun x=>∑i : ι,c i*g i x) H x0| ≤
        (Fintype.card ι:ℝ)*(2:ℝ)^p*∏j : Fin p,(H j)^θ := by
    intro p hp ι _ σ hσ g hg c hc H x0 hH hx0 β θ a h hβ hβσ hh hhH hδ ha
    classical
    let C := (2:ℝ)^p*∏j : Fin p,(H j)^β
    have hC : 0 ≤ C := mul_nonneg (by positivity) (Finset.prod_nonneg (fun j hj=>Real.rpow_nonneg (hH j).1.le _))
    have hb : ∀i,|IntermediateMixed.mixedCenteredDiff (g i) H x0| ≤ C := by
      intro i
      have hh := statopia_math_node_781578336_ee55985a p hp σ hσ 1 zero_le_one (g i) (hg i) H hH x0 hx0
        (fun _=>β) (fun _=>hβ) (by simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hβσ)
      simpa only [mul_one] using hh
    have hb' : |IntermediateMixed.mixedCenteredDiff (fun x=>∑i : ι,c i*g i x) H x0| ≤ (Fintype.card ι:ℝ)*C := by
      rw [intermediate_mixed_linear_family]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        (∑i : ι,|c i*IntermediateMixed.mixedCenteredDiff (g i) H x0|) ≤ ∑i : ι,C := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)).trans
            ((mul_le_mul_of_nonneg_right (hc i) hC).trans_eq (one_mul _))
        _ = (Fintype.card ι:ℝ)*C := by simp
    have hw := intermediate_weighted_mesh_transfer p h a θ β H hh hhH hδ ha
    calc
      h^a*|IntermediateMixed.mixedCenteredDiff (fun x=>∑i : ι,c i*g i x) H x0| ≤ h^a*((Fintype.card ι:ℝ)*C) :=
        mul_le_mul_of_nonneg_left hb' (Real.rpow_nonneg hh.1.le _)
      _ = ((Fintype.card ι:ℝ)*(2:ℝ)^p)*(h^a*(∏j : Fin p,(H j)^β)) := by dsimp [C]; ring
      _ ≤ ((Fintype.card ι:ℝ)*(2:ℝ)^p)*(∏j : Fin p,(H j)^θ) :=
        mul_le_mul_of_nonneg_left hw (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      _ = _ := by ring
  have intermediate_weighted_mixed_r_ge_two : ∀ (d p q r : ℕ) (hp : 1 ≤ p) (hr : 2 ≤ r) (hqr : q ≤ r) (s θ : ℝ) (hσ : 0<s-(r:ℝ)) (hθ : 0 ≤ θ ∧ θ ≤ 2) (hmargin : (p:ℝ)*θ+(q:ℝ)/2+1<s) (g : (Fin q → Fin 2) → (Fin p → ℝ) → ℝ) (hg : ∀i,IntermediateMixed.MemHolderWithin p (s-(r:ℝ)) 1 (g i)) (c : (Fin q → Fin 2) → ℝ) (hc : ∀i,|c i| ≤ 1) (H x0 : Fin p → ℝ) (hH : ∀j,0<H j ∧ H j ≤ 1) (hx0 : ∀j,H j/2 ≤ x0 j ∧ x0 j ≤ 1-H j/2) (h : ℝ) (hh : 0<h ∧ h ≤ 1) (hhH : ∀j,h ≤ H j),
      h^((r:ℝ)-1-(q:ℝ)/2)*|IntermediateMixed.mixedCenteredDiff (fun x=>∑i : Fin q → Fin 2,c i*g i x) H x0| ≤
        (2:ℝ)^(q+p)*∏j : Fin p,(H j)^θ := by
    intro d p q r hp hr hqr s θ hσ hθ hmargin g hg c hc H x0 hH hx0 h hh hhH
    have hrR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
    have hqrR : (q:ℝ) ≤ (r:ℝ) := by exact_mod_cast hqr
    let a := (r:ℝ)-1-(q:ℝ)/2
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hm : (p:ℝ)*θ-a<s-(r:ℝ) := by dsimp [a]; linarith
    have hb := intermediate_adaptive_beta p hp a θ (s-(r:ℝ)) ha hθ.1 hσ hm
    let β := max 0 (θ-a/(p:ℝ))
    change 0 ≤ β ∧ β ≤ θ ∧ (p:ℝ)*β<s-(r:ℝ) ∧ 0 ≤ θ-β ∧ (p:ℝ)*(θ-β) ≤ a at hb
    have hh' := intermediate_weighted_mixed_family p hp (Fin q → Fin 2) (s-(r:ℝ)) hσ g hg c hc
      H x0 hH hx0 β θ a h ⟨hb.1,hb.2.1.trans hθ.2⟩ hb.2.2.1 hh hhH hb.2.2.2.1 hb.2.2.2.2
    simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,pow_add] using hh'
  intro d p q hp hqp e L anchor hbasis hmaps hcontract s θ hs hθ hmargin f hf α hα hr hqr sign hsign H x0 hH hx0 h hh hhH
  have hceilpos : 0<Nat.ceil s := Nat.ceil_pos.mpr hs
  have hσ : 0<s-(midxNorm α:ℝ) := by
    have hh : (midxNorm α:ℝ)+1 ≤ (Nat.ceil s:ℝ) := by
      exact_mod_cast (show midxNorm α+1 ≤ Nat.ceil s by omega)
    linarith [Nat.ceil_lt_add_one hs.le]
  have hg : ∀i : Fin q → Fin 2,IntermediateMixed.MemHolderWithin p (s-(midxNorm α:ℝ)) 1
      (fun x=>partialDeriv f α (L x+anchor i)) := by
    intro i
    exact intermediate_raw_passive_MemHolder d p e L (anchor i) hbasis (hmaps i) (hcontract i) s 1 hs f hf α hα
  have hb := intermediate_weighted_mixed_r_ge_two d p q (midxNorm α) hp hr hqr s θ hσ hθ hmargin
    (fun i x=>partialDeriv f α (L x+anchor i)) hg sign hsign H x0 hH hx0 h hh hhH
  have hbr : h^((midxNorm α:ℝ)-1-(q:ℝ)/2)*
      |IntermediateMixed.mixedCenteredDiff (fun x=>∑i : Fin q → Fin 2,sign i*partialDeriv f α (L x+anchor i)) H x0| ≤
      (2:ℝ)^d*∏j : Fin p,(H j)^θ := hb.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hqp)
          (Finset.prod_nonneg (fun j hj=>Real.rpow_nonneg (hH j).1.le _)))
  have he : IntermediateMixed.mixedCenteredDiff (fun x=>∑i : Fin q → Fin 2,sign i*(partialDeriv f α (L x+anchor i)/(midxFact α:ℝ))) H x0=
      IntermediateMixed.mixedCenteredDiff (fun x=>∑i : Fin q → Fin 2,sign i*partialDeriv f α (L x+anchor i)) H x0/(midxFact α:ℝ) := by
    unfold IntermediateMixed.mixedCenteredDiff
    simp only [Finset.sum_div,Finset.mul_sum,mul_div_assoc]
  have hfact : (0:ℝ) < midxFact α := by
    exact_mod_cast (show 0 < midxFact α from Finset.prod_pos (fun i hi=>Nat.factorial_pos _))
  rw [he,abs_div,abs_of_pos hfact]
  calc
    _ = (h^((midxNorm α:ℝ)-1-(q:ℝ)/2)*
      |IntermediateMixed.mixedCenteredDiff (fun x=>∑i : Fin q → Fin 2,sign i*partialDeriv f α (L x+anchor i)) H x0|)/(midxFact α:ℝ) := by ring
    _ ≤ ((2:ℝ)^d*∏j : Fin p,(H j)^θ)/(midxFact α:ℝ) := div_le_div_of_nonneg_right hbr hfact.le
    _ = ((2:ℝ)^d/(midxFact α:ℝ))*∏j : Fin p,(H j)^θ := by ring
  /- @proof-region region.native.SourceFactorialGain end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_source_normalized_gain_factorial

