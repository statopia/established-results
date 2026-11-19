import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.RawPassiveHolder
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.SourceFTC
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.IntegratedFirstGain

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
theorem intermediate_source_first_coefficient_gain_sharp : ∀ (d p : ℕ) (hp : 1 ≤ p) (hpd : p+1 ≤ d) (s θ : ℝ) (hs : 2<s) (hθ : 1/2 ≤ θ ∧ θ ≤ 2) (hmargin : (p:ℝ)*θ-1/2<s-2) (f : (Fin d → ℝ) → ℝ) (hf : f∈HolderClass d s 1) (j : Fin d) (e : Fin p → Fin d) (L : (Fin p → ℝ) →L[ℝ] (Fin d → ℝ)) (c : Fin d → ℝ) (hbasis : ∀i,L (dirVec i)=dirVec (e i)) (h : ℝ) (hh : 0<h ∧ h ≤ 1) (hmaps : ∀t∈Set.Icc (0:ℝ) 1,Set.MapsTo (fun z=>L z+(c+t•(h•dirVec j))) (unitCube p) (unitCube d)) (hcontract : ∀x y : Fin p → ℝ,l2norm (L x-L y) ≤ l2norm (x-y)) (H x0 : Fin p → ℝ) (hH : ∀i,0<H i ∧ H i ≤ 1) (hx0 : ∀i,H i/2 ≤ x0 i ∧ x0 i ≤ 1-H i/2) (hhH : ∀i,h ≤ H i),
    h^(-(1/2:ℝ))*|IntermediateMixed.mixedCenteredDiff
      (fun z=>partialDeriv f (fun i=>([j] : List (Fin d)).count i) (L z+c)-
        partialDeriv f (fun i=>([j] : List (Fin d)).count i) (L z+c+h•dirVec j)) H x0| ≤
      ((2:ℝ)^d/2)*∏i : Fin p,(H i)^θ := by
  /- @proof-region region.native.SharpFirstGain begin -/

  intro d p hp hpd s θ hs hθ hmargin f hf j e L c hbasis h hh hmaps hcontract H x0 hH hx0 hhH
  classical
  let α : Fin d → ℕ := fun i=>([j,j] : List (Fin d)).count i
  have hα : midxNorm α=2 := by dsimp [α]; simp [midxNorm,List.count_cons,Finset.sum_add_distrib]
  have hceil : 2<Nat.ceil s := by exact_mod_cast hs.trans_le (Nat.le_ceil s)
  have hαord : midxNorm α ≤ Nat.ceil s-1 := by omega
  let F : (Fin d → ℝ) → ℝ := fun x=>partialDeriv f α x
  have hF : IntermediateMixed.MemHolderWithin d (s-2) 1 F := by
    have hF' := intermediate_raw_passive_MemHolder d d id (ContinuousLinearMap.id ℝ _) 0
      (by intro i; rfl) (by simpa using (Set.mapsTo_id (unitCube d)))
      (by intro x y; simp) s 1 (by linarith) f hf α hαord
    simpa only [hα,ContinuousLinearMap.id_apply,add_zero] using hF'
  let g : ℝ → (Fin p → ℝ) → ℝ := fun t z=>F (L z+(c+t•(h•dirVec j)))
  have hg : ∀t∈Set.Icc (0:ℝ) 1,IntermediateMixed.MemHolderWithin p (s-2) 1 (g t) := by
    intro t ht
    have hcontr : ∀x y : Fin p → ℝ,l2norm ((L x+(c+t•(h•dirVec j)))-(L y+(c+t•(h•dirVec j)))) ≤ l2norm (x-y) := by
      intro x y
      simpa only [add_sub_add_right_eq_sub] using hcontract x y
    simpa only [hα] using intermediate_raw_passive_MemHolder d p e L (c+t•(h•dirVec j)) hbasis (hmaps t ht) hcontr s 1 (by linarith) f hf α hαord
  have hgint : ∀z∈IntermediateMixed.unitCube p,IntervalIntegrable (fun t=>g t z) MeasureTheory.volume (0:ℝ) 1 := by
    intro z hz
    have hcurve : Continuous (fun t : ℝ=>L z+(c+t•(h•dirVec j))) := by fun_prop
    have hmc : Set.MapsTo (fun t : ℝ=>L z+(c+t•(h•dirVec j))) (Set.Icc (0:ℝ) 1) (unitCube d) := by
      intro t ht
      exact hmaps t ht hz
    have hc := hF.1.continuousOn.comp hcurve.continuousOn hmc
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le zero_le_one] using hc
  have heq : ∀z∈IntermediateMixed.unitCube p,
      partialDeriv f (fun i=>([j] : List (Fin d)).count i) (L z+c)-
        partialDeriv f (fun i=>([j] : List (Fin d)).count i) (L z+c+h•dirVec j) =
        -h*∫t : ℝ in (0:ℝ)..1,g t z := by
    intro z hz
    have hmc : Set.MapsTo (fun t : ℝ=>L z+c+t•(h•dirVec j)) (Set.Icc (0:ℝ) 1) (unitCube d) := by
      intro t ht
      simpa only [add_assoc] using hmaps t ht hz
    have hfact : midxFact α=2 := by
      have he (i : Fin d) : ((α i).factorial)=(if i=j then 2 else 1) := by
        by_cases hi : i=j
        · subst i; norm_num [α]
        · simp [α,List.count_cons,hi,Ne.symm hi]
      simp only [midxFact,he]
      simp
    have hftc := intermediate_source_first_derivative_FTC hs hf j (L z+c) h hmc
    change _ = -2*h*∫t : ℝ in (0:ℝ)..1,partialDeriv f α (L z+c+t•(h•dirVec j))/(midxFact α:ℝ) at hftc
    rw [hfact,Nat.cast_ofNat] at hftc
    simp_rw [div_eq_mul_inv] at hftc
    rw [intervalIntegral.integral_mul_const] at hftc
    change _ = -h*∫t : ℝ in (0:ℝ)..1,partialDeriv f α (L z+(c+t•(h•dirVec j)))
    simp only [add_assoc]
    simp_rw [add_assoc] at hftc
    norm_num at hftc
    nlinarith
  have he : IntermediateMixed.mixedCenteredDiff
      (fun z=>partialDeriv f (fun i=>([j] : List (Fin d)).count i) (L z+c)-
        partialDeriv f (fun i=>([j] : List (Fin d)).count i) (L z+c+h•dirVec j)) H x0 =
      IntermediateMixed.mixedCenteredDiff (fun z=> -h*∫t : ℝ in (0:ℝ)..1,g t z) H x0 := by
    unfold IntermediateMixed.mixedCenteredDiff
    apply Finset.sum_congr rfl
    intro ν hν
    dsimp only
    rw [heq _ (by
      have heps : ∀i,-1 ≤ IntermediateMixed.holderEps (ν i) ∧ IntermediateMixed.holderEps (ν i) ≤ 1 := by
        intro i; generalize hk : ν i=k; fin_cases k <;> norm_num [IntermediateMixed.holderEps]
      constructor <;> intro i <;> dsimp [IntermediateMixed.holderXshift] <;>
        nlinarith [(heps i).1,(heps i).2,(hH i).1,(hx0 i).1,(hx0 i).2])]
  rw [he]
  have hb := intermediate_weighted_mixed_r_one d p hp hpd s θ (by linarith) hθ hmargin g hg hgint H x0 hH hx0 h hh hhH
  have hlinear : IntermediateMixed.mixedCenteredDiff (fun z=> -2*h*∫t : ℝ in (0:ℝ)..1,g t z) H x0=
      2*IntermediateMixed.mixedCenteredDiff (fun z=> -h*∫t : ℝ in (0:ℝ)..1,g t z) H x0 := by
    unfold IntermediateMixed.mixedCenteredDiff
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν hν
    ring
  rw [hlinear,abs_mul] at hb
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hb
  nlinarith
  /- @proof-region region.native.SharpFirstGain end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_source_first_coefficient_gain_sharp

