import Statlib.StatFoundation.Concentration.MomentType.efron_stein_inequality
import Lean
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Vocabulary
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Base

namespace PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem one_sided_efron_stein_bounded_box_eed9d6be : ∀ {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : I → Ω → ℝ) (hU_measurable : ∀ i : I, Measurable (U i))
    (hU_independent : iIndepFun U μ)
    (B : ℝ) (hB : 0 ≤ B) (hU_bound : ∀ (i : I) (ω : Ω), |U i ω| ≤ B)
    (f : (I → ℝ) → ℝ) (hf_measurable : Measurable f)
    (K : ℝ) (hf_bound : ∀ u : I → ℝ, (∀ i : I, u i ∈ Set.Icc (-B) B) → |f u| ≤ K),
    letI : DecidableEq I := Classical.decEq I
    let X (ω : Ω) (i : I) : ℝ := U i ω
    let Xreplace (i : I) (p : Ω × Ω) : I → ℝ := Function.update (X p.1) i (U i p.2)
    (∫ ω : Ω, (f (X ω) - (∫ z : Ω, f (X z) ∂μ)) ^ (2 : ℕ) ∂μ) ≤
      (∫ p : Ω × Ω, ∑ i : I, (max (f (X p.1) - f (Xreplace i p)) 0) ^ (2 : ℕ)
        ∂(μ.prod μ)) := by
  /- @proof-region region.target-node.session.88efcf64308486e3 begin -/
  intro I Ω _ _ μ _ U hU_measurable hU_independent B hB hU_bound f hf_measurable K hf_bound
  classical
  let ρ := μ.prod μ
  let A (i : I) (p : Ω × Ω) := U i p.1
  let C (i : I) (p : Ω × Ω) := U i p.2
  have hA : ∀ i, Measurable (A i) := fun i => (hU_measurable i).comp measurable_fst
  have hC : ∀ i, Measurable (C i) := fun i => (hU_measurable i).comp measurable_snd
  have hfst : Measure.map Prod.fst ρ = μ := by
    simp [ρ, Measure.map_fst_prod]
  have hsnd : Measure.map Prod.snd ρ = μ := by
    simp [ρ, Measure.map_snd_prod]
  have hfsti (g : Ω → ℝ) (hg : Measurable g) :
      (∫ p, g p.1 ∂ρ) = ∫ ω, g ω ∂μ := by
    calc
      _ = ∫ ω, g ω ∂Measure.map Prod.fst ρ :=
        (integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable).symm
      _ = _ := by rw [hfst]
  have hbox (ω : Ω) (i : I) : U i ω ∈ Set.Icc (-B) B := abs_le.mp (hU_bound i ω)
  let G (ω : Ω) := f (fun i => U i ω)
  have hG : Measurable G := hf_measurable.comp (measurable_pi_lambda _ hU_measurable)
  have hGK (ω : Ω) : |G ω| ≤ K := hf_bound _ (hbox ω)
  let D (i : I) (p : Ω × Ω) := G p.1 - f (Function.update (fun j => U j p.1) i (U i p.2))
  have hD (i : I) : Measurable (D i) := by
    apply (hG.comp measurable_fst).sub
    apply hf_measurable.comp
    apply measurable_pi_lambda
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using hC i
    · simpa only [Function.update_of_ne hj] using hA j
  have hDb (i : I) (p : Ω × Ω) : |D i p| ≤ K + K := by
    have hb : |f (Function.update (fun j => U j p.1) i (U i p.2))| ≤ K := by
      apply hf_bound
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hbox p.2 i
      · simpa only [Function.update_of_ne hj] using hbox p.1 j
    exact (abs_sub _ _).trans (add_le_add (hGK p.1) hb)
  let W : I ⊕ I → Ω × Ω → ℝ := Sum.elim A C
  let ν (i : I) := Measure.map (U i) μ
  let ν₂ : I ⊕ I → Measure ℝ := Sum.elim ν ν
  have hW : ∀ j, Measurable (W j) := by
    intro j
    cases j with
    | inl i => exact hA i
    | inr i => exact hC i
  letI (i : I) : IsProbabilityMeasure (ν i) :=
    ⟨by simp [ν, Measure.map_apply (hU_measurable i) MeasurableSet.univ]⟩
  letI (j : I ⊕ I) : SigmaFinite (ν₂ j) := by
    cases j with
    | inl i => change SigmaFinite (ν i); infer_instance
    | inr i => change SigmaFinite (ν i); infer_instance
  have hvec : MeasurePreserving (fun (ω : Ω) i => U i ω) μ (Measure.pi ν) :=
    ⟨measurable_pi_lambda _ hU_measurable,
      (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hU_measurable i).aemeasurable)).mp
        hU_independent⟩
  have hjoint : Measure.map (fun p j => W j p) ρ = Measure.pi ν₂ := by
    have hp := (measurePreserving_sumPiEquivProdPi_symm ν₂).comp (hvec.prod hvec)
    convert hp.map_eq using 2
    funext p j
    cases j <;> rfl
  have hWlaw (j : I ⊕ I) : Measure.map (W j) ρ = ν₂ j := by
    cases j with
    | inl i =>
      change Measure.map (U i ∘ Prod.fst) ρ = ν i
      rw [← Measure.map_map (hU_measurable i) measurable_fst, hfst]
    | inr i =>
      change Measure.map (U i ∘ Prod.snd) ρ = ν i
      rw [← Measure.map_map (hU_measurable i) measurable_snd, hsnd]
  have hWind : iIndepFun W ρ := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hW j).aemeasurable)).mpr
    simpa only [hWlaw] using hjoint
  change (∫ ω, (G ω - ∫ z, G z ∂μ) ^ 2 ∂μ) ≤
    ∫ p, ∑ i : I, (max (D i p) 0) ^ 2 ∂ρ
  have htwo : (∫ ω, (G ω - ∫ z, G z ∂μ) ^ 2 ∂μ) ≤
      1 / 2 * ∑ i : I, ∫ p, (D i p) ^ 2 ∂ρ := by
    let e := (Fintype.equivFin I).symm
    let A' (i : Fin (Fintype.card I)) := A (e i)
    let C' (i : Fin (Fintype.card I)) := C (e i)
    let f' (x : Fin (Fintype.card I) → ℝ) := f (fun i => x (e.symm i))
    have hf' : Measurable f' := hf_measurable.comp (measurable_pi_lambda _ (fun _ => measurable_pi_apply _))
    have hg' (p : Ω × Ω) : f' (fun i => A' i p) = G p.1 := by
      simp [f', A', A, G]
    have hmem : MemLp (fun p => f' (fun i => A' i p)) 2 ρ := by
      apply MemLp.of_bound (hf'.comp (measurable_pi_lambda _ (fun i => hA (e i)))).aestronglyMeasurable K
      exact Filter.Eventually.of_forall (fun p => by
        change ‖f' (fun i => A' i p)‖ ≤ K
        rw [hg', Real.norm_eq_abs]
        exact hGK p.1)
    have hind : iIndepFun (Sum.elim A' C') ρ := by
      have hh := hWind.precomp (e.sumCongr e).injective
      convert hh using 1
      funext j
      cases j <;> rfl
    have hiA : iIndepFun A' ρ := hind.precomp Sum.inl_injective
    have hiC : iIndepFun C' ρ := hind.precomp Sum.inr_injective
    have hid (i) : IdentDistrib (A' i) (C' i) ρ ρ :=
      ⟨(hA (e i)).aemeasurable, (hC (e i)).aemeasurable,
        (hWlaw (Sum.inl (e i))).trans (hWlaw (Sum.inr (e i))).symm⟩
    have hlib := Statlib.StatFoundation.Concentration.MomentType.efron_stein_inequality
      ρ A' C' (fun i => hA (e i)) (fun i => hC (e i)) hiA hiC hind hid f' hf' hmem
    have hd' (i) (p : Ω × Ω) :
        f' (fun j => A' j p) - f' (fun j => if j = i then C' i p else A' j p) = D (e i) p := by
      rw [hg']
      congr 1
      apply congrArg f
      funext j
      by_cases hj : j = e i
      · subst j
        simp [C', C]
      · have hn : e.symm j ≠ i := fun h => hj (by simpa using congrArg e h)
        simp [A', A, hn, Function.update_of_ne hj]
    simp_rw [hd', hg', hfsti G hG] at hlib
    rw [hfsti _ ( (hG.sub measurable_const).pow_const 2)] at hlib
    have he : (∑ i : Fin (Fintype.card I), ∫ p, (D (e i) p) ^ 2 ∂ρ) =
        ∑ i : I, ∫ p, (D i p) ^ 2 ∂ρ :=
      Finset.sum_equiv e (fun _ => by simp) (fun _ _ => rfl)
    rw [he] at hlib
    exact hlib
  have hsym (i : I) : (∫ p, (max (D i p) 0) ^ 2 ∂ρ) =
      ∫ p, (max (-D i p) 0) ^ 2 ∂ρ := by
    let s : I ⊕ I ≃ I ⊕ I := Equiv.swap (Sum.inl i) (Sum.inr i)
    have hl : s (Sum.inl i) = Sum.inr i := Equiv.swap_apply_left _ _
    have hr : s (Sum.inr i) = Sum.inl i := Equiv.swap_apply_right _ _
    have ho (j : I) (hj : j ≠ i) : s (Sum.inl j) = Sum.inl j :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hj (Sum.inl.inj h)) (by simp)
    have hν (j : I ⊕ I) : ν₂ (s j) = ν₂ j := by
      by_cases ha : j = Sum.inl i
      · subst j; rw [hl]; rfl
      by_cases hb : j = Sum.inr i
      · subst j; rw [hr]; rfl
      exact congrArg ν₂ (Equiv.swap_apply_of_ne_of_ne ha hb)
    have hmap : Measure.map (fun p j => W (s j) p) ρ =
        Measure.map (fun p j => W j p) ρ := by
      rw [hjoint, (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hW (s j)).aemeasurable)).mp
        (hWind.precomp s.injective)]
      simp only [hWlaw, hν]
    let L (x : I ⊕ I → ℝ) : I → ℝ := fun j => x (Sum.inl j)
    let R (x : I ⊕ I → ℝ) : I → ℝ := fun j => if j = i then x (Sum.inr i) else x (Sum.inl j)
    have hL : Measurable L := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
    have hR : Measurable R := by
      apply measurable_pi_lambda
      intro j
      by_cases hj : j = i <;> simp [R, hj, measurable_pi_apply]
    let H (x : I ⊕ I → ℝ) := (max (f (L x) - f (R x)) 0) ^ (2 : ℕ)
    have hH : Measurable H :=
      (((hf_measurable.comp hL).sub (hf_measurable.comp hR)).max measurable_const).pow_const 2
    have hR0 (p : Ω × Ω) : R (fun j => W j p) =
        Function.update (fun j => U j p.1) i (U i p.2) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [R, W, C]
      · simp [R, W, A, hj]
    have hLswap (p : Ω × Ω) : L (fun j => W (s j) p) = R (fun j => W j p) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [L, R, hl]
      · simp [L, R, hj, ho j hj]
    have hRswap (p : Ω × Ω) : R (fun j => W (s j) p) = L (fun j => W j p) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [L, R, hr]
      · simp [L, R, hj, ho j hj]
    have h0 (p : Ω × Ω) : H (fun j => W j p) = (max (D i p) 0) ^ 2 := by
      simp only [H, hR0]
      rfl
    have h1 (p : Ω × Ω) : H (fun j => W (s j) p) = (max (-D i p) 0) ^ 2 := by
      simp only [H, hLswap, hRswap, hR0, D, neg_sub]
      rfl
    calc
      _ = ∫ x, H x ∂Measure.map (fun p j => W j p) ρ := by
        rw [integral_map (measurable_pi_lambda _ hW).aemeasurable hH.aestronglyMeasurable]
        exact congrArg (integral ρ) (funext fun p => (h0 p).symm)
      _ = ∫ x, H x ∂Measure.map (fun p j => W (s j) p) ρ := by rw [hmap]
      _ = _ := by
        rw [integral_map (measurable_pi_lambda _ (fun j => hW (s j))).aemeasurable hH.aestronglyMeasurable]
        exact congrArg (integral ρ) (funext h1)
  have hpos (i : I) (ε : ℝ) (he : |ε| = 1) :
      Integrable (fun p => (max (ε * D i p) 0) ^ (2 : ℕ)) ρ := by
    apply (integrable_const ((K + K) ^ (2 : ℕ))).mono'
      (((measurable_const.mul (hD i)).max measurable_const).pow_const 2).aestronglyMeasurable
    filter_upwards [] with p
    have hb : |ε * D i p| ≤ K + K := by rw [abs_mul, he, one_mul]; exact hDb i p
    have hz : 0 ≤ max (ε * D i p) 0 := le_max_right _ _
    have hm : max (ε * D i p) 0 ≤ K + K :=
      max_le (abs_le.mp hb).2 ((abs_nonneg _).trans hb)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    gcongr
  have hp (i : I) : Integrable (fun p => (max (D i p) 0) ^ (2 : ℕ)) ρ := by
    simpa using hpos i 1 (by norm_num)
  have hn (i : I) : Integrable (fun p => (max (-D i p) 0) ^ (2 : ℕ)) ρ := by
    simpa using hpos i (-1) (by norm_num)
  have hadd (i : I) : (∫ p, (D i p) ^ 2 ∂ρ) =
      2 * ∫ p, (max (D i p) 0) ^ 2 ∂ρ := by
    have he (p : Ω × Ω) : D i p ^ 2 = (max (D i p) 0) ^ 2 + (max (-D i p) 0) ^ 2 := by
      rcases le_total 0 (D i p) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith : -D i p ≤ 0)]
        ring
      · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -D i p)]
        ring
    simp_rw [he]
    rw [integral_add (hp i) (hn i), ← hsym i]
    ring
  rw [integral_finset_sum _ (fun i _ => hp i)]
  simp_rw [hadd] at htwo
  rw [← Finset.mul_sum] at htwo
  linarith
  /- @proof-region region.target-node.session.88efcf64308486e3 end -/

end Statlib.Imported

