import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_781578336_ee55985a_35af4f42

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
theorem intermediate_weighted_mixed_r_one : ∀ (d p : ℕ) (hp : 1 ≤ p) (hpd : p+1 ≤ d) (s θ : ℝ) (hσ : 0<s-2) (hθ : 1/2 ≤ θ ∧ θ ≤ 2) (hmargin : (p:ℝ)*θ-1/2<s-2) (g : ℝ → (Fin p → ℝ) → ℝ) (hg : ∀t∈Set.Icc (0:ℝ) 1,IntermediateMixed.MemHolderWithin p (s-2) 1 (g t)) (hgint : ∀z∈IntermediateMixed.unitCube p,IntervalIntegrable (fun t=>g t z) MeasureTheory.volume (0:ℝ) 1) (H x0 : Fin p → ℝ) (hH : ∀j,0<H j ∧ H j ≤ 1) (hx0 : ∀j,H j/2 ≤ x0 j ∧ x0 j ≤ 1-H j/2) (h : ℝ) (hh : 0<h ∧ h ≤ 1) (hhH : ∀j,h ≤ H j),
    h^(-(1/2:ℝ))*|IntermediateMixed.mixedCenteredDiff (fun z=> -2*h*(∫t : ℝ in (0:ℝ)..1,g t z)) H x0| ≤
      (2:ℝ)^d*∏j : Fin p,(H j)^θ := by
  /- @proof-region region.native.IntegratedFirstGain begin -/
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
  have intermediate_mixed_shift_cube : ∀ (p : ℕ) (H x0 : Fin p → ℝ) (hH : ∀j,0<H j ∧ H j ≤ 1) (hx0 : ∀j,H j/2 ≤ x0 j ∧ x0 j ≤ 1-H j/2) (ν : Fin p → Fin 3),
      IntermediateMixed.holderXshift H x0 ν∈IntermediateMixed.unitCube p := by
    intro p H x0 hH hx0 ν
    have he : ∀j, -1 ≤ IntermediateMixed.holderEps (ν j) ∧ IntermediateMixed.holderEps (ν j) ≤ 1 := by
      intro j
      generalize hk : ν j = k
      fin_cases k <;> norm_num [IntermediateMixed.holderEps]
    constructor <;> intro j <;> dsimp [IntermediateMixed.holderXshift]
    · nlinarith [(he j).1,(he j).2,(hH j).1,(hx0 j).1,(hx0 j).2]
    · nlinarith [(he j).1,(he j).2,(hH j).1,(hx0 j).1,(hx0 j).2]
  have intermediate_mixed_integral_bound : ∀ (p : ℕ) (hp : 1 ≤ p) (σ : ℝ) (hσ : 0<σ) (g : ℝ → (Fin p → ℝ) → ℝ) (hg : ∀t∈Set.Icc (0:ℝ) 1,IntermediateMixed.MemHolderWithin p σ 1 (g t)) (hgint : ∀z∈IntermediateMixed.unitCube p,IntervalIntegrable (fun t=>g t z) MeasureTheory.volume (0:ℝ) 1) (H x0 : Fin p → ℝ) (hH : ∀j,0<H j ∧ H j ≤ 1) (hx0 : ∀j,H j/2 ≤ x0 j ∧ x0 j ≤ 1-H j/2) (β : ℝ) (hβ : 0 ≤ β ∧ β ≤ 2) (hβσ : (p:ℝ)*β<σ),
      |IntermediateMixed.mixedCenteredDiff (fun z=>∫t : ℝ in (0:ℝ)..1,g t z) H x0| ≤
        (2:ℝ)^p*∏j : Fin p,(H j)^β := by
    intro p hp σ hσ g hg hgint H x0 hH hx0 β hβ hβσ
    classical
    have hint : ∀ν∈(Finset.univ : Finset (Fin p → Fin 3)),
        IntervalIntegrable (fun t=>IntermediateMixed.holderWprod ν*g t (IntermediateMixed.holderXshift H x0 ν)) MeasureTheory.volume (0:ℝ) 1 := by
      intro ν hν
      exact (hgint _ (intermediate_mixed_shift_cube p H x0 hH hx0 ν)).const_mul _
    have he : IntermediateMixed.mixedCenteredDiff (fun z=>∫t : ℝ in (0:ℝ)..1,g t z) H x0 =
        ∫t : ℝ in (0:ℝ)..1,IntermediateMixed.mixedCenteredDiff (g t) H x0 := by
      symm
      unfold IntermediateMixed.mixedCenteredDiff
      rw [intervalIntegral.integral_finset_sum hint]
      apply Finset.sum_congr rfl
      intro ν hν
      exact intervalIntegral.integral_const_mul _ _
    rw [he]
    have hb : ∀t∈Set.uIoc (0:ℝ) 1,‖IntermediateMixed.mixedCenteredDiff (g t) H x0‖ ≤ (2:ℝ)^p*∏j : Fin p,(H j)^β := by
      intro t ht
      have ht' : t∈Set.Ioc (0:ℝ) 1 := by simpa only [Set.uIoc_of_le zero_le_one] using ht
      have hh := statopia_math_node_781578336_ee55985a p hp σ hσ 1 zero_le_one (g t)
        (hg t ⟨ht'.1.le,ht'.2⟩) H hH x0 hx0 (fun _=>β) (fun _=>hβ)
        (by simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hβσ)
      simpa only [Real.norm_eq_abs,mul_one] using hh
    simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb
  intro d p hp hpd s θ hσ hθ hmargin g hg hgint H x0 hH hx0 h hh hhH
  let β := max 0 (θ-(1/2)/(p:ℝ))
  have hb := intermediate_adaptive_beta p hp (1/2) θ (s-2) (by norm_num) (by linarith) hσ hmargin
  change 0 ≤ β ∧ β ≤ θ ∧ (p:ℝ)*β<s-2 ∧ 0 ≤ θ-β ∧ (p:ℝ)*(θ-β) ≤ 1/2 at hb
  have hi := intermediate_mixed_integral_bound p hp (s-2) hσ g hg hgint H x0 hH hx0 β
    ⟨hb.1,hb.2.1.trans hθ.2⟩ hb.2.2.1
  have he : IntermediateMixed.mixedCenteredDiff (fun z=> -2*h*(∫t : ℝ in (0:ℝ)..1,g t z)) H x0 =
      -2*h*IntermediateMixed.mixedCenteredDiff (fun z=>∫t : ℝ in (0:ℝ)..1,g t z) H x0 := by
    unfold IntermediateMixed.mixedCenteredDiff
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν hν
    ring
  rw [he,abs_mul]
  have ha : |-2*h|=2*h := by rw [abs_mul,abs_of_pos hh.1]; norm_num
  rw [ha]
  have hpow : h^(-(1/2:ℝ))*(2*h)=2*h^((1/2:ℝ)) := by
    calc
      h^(-(1/2:ℝ))*(2*h)=2*(h^(-(1/2:ℝ))*h^(1:ℝ)) := by simp only [Real.rpow_one]; ring
      _ = 2*h^(-(1/2:ℝ)+1) := by rw [Real.rpow_add hh.1]
      _ = 2*h^((1/2:ℝ)) := by norm_num
  rw [←mul_assoc,hpow]
  have hmesh := intermediate_weighted_mesh_transfer p h (1/2) θ β H hh hhH hb.2.2.2.1 hb.2.2.2.2
  calc (2*h^(1/2:ℝ))*|IntermediateMixed.mixedCenteredDiff (fun z=>∫t : ℝ in (0:ℝ)..1,g t z) H x0| ≤
      (2*h^(1/2:ℝ))*((2:ℝ)^p*∏j : Fin p,(H j)^β) :=
        mul_le_mul_of_nonneg_left hi (mul_nonneg (by norm_num) (Real.rpow_nonneg hh.1.le _))
    _ = (2:ℝ)^(p+1)*(h^(1/2:ℝ)*∏j : Fin p,(H j)^β) := by rw [pow_succ]; ring
    _ ≤ (2:ℝ)^(p+1)*∏j : Fin p,(H j)^θ := mul_le_mul_of_nonneg_left hmesh (by positivity)
    _ ≤ (2:ℝ)^d*∏j : Fin p,(H j)^θ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hpd)
        (Finset.prod_nonneg (fun j hj=>Real.rpow_nonneg (hH j).1.le _))
  /- @proof-region region.native.IntegratedFirstGain end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_weighted_mixed_r_one

