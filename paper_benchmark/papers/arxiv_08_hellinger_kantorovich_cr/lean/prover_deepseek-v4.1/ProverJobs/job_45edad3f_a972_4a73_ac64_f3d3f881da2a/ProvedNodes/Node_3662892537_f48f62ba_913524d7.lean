import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2732097080_514a4274_601e994b
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3558336608_6140c396_bf824caa

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem hk_directional_energy_scalar_integrable_f48f62ba : ∀ {d p : ℕ} (hp : 0 < p)
    (Θ : Set (ParamSpace p))
    (P : ParamSpace p → Measure (DataSpace d))
    (hP : ∀ ϑ ∈ Θ, InP2ac (P ϑ))
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (φ : ParamSpace p → Fin p → DataSpace d → ℝ)
    (hHK : HKRegular lam P Θ φ)
    (θ : ParamSpace p) (hθ : θ ∈ Θ)
    (h : ParamSpace p)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ + t • h ∈ Θ),
    Integrable (fun t : ℝ =>
      ∫ x : DataSpace d,
        (lam * (∑ j : Fin p,
            h j * hkRep (P (θ + t • h)) (φ (θ + t • h) j) x) ^ 2 +
          (1 - lam) * gradSq
            (fun y : DataSpace d =>
              ∑ j : Fin p,
                h j * hkRep (P (θ + t • h)) (φ (θ + t • h) j) y) x)
        ∂(P (θ + t • h)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  /- @proof-region region.target-node.session.1d11157e18c8f23a begin -/
  intro d p hp Θ P hP lam hlam0 hlam1 φ hHK θ hθ h hseg
  rcases hHK with ⟨hMem, hzero, hSeg⟩
  rcases hSeg θ hθ h hseg with ⟨hLocInt, hWeakDiff, hWeak⟩
  rcases hWeak with ⟨hWeakMem, hWeakDeriv⟩
  let μ : ℝ → Measure (DataSpace d) := fun t => P (θ + t • h)
  let g : ℝ → Fin p → DataSpace d → ℝ := fun t j => hkRep (μ t) (φ (θ + t • h) j)
  let G : ℝ → DataSpace d → ℝ := fun t y => ∑ j : Fin p, h j * g t j y
  let ψ : ℝ → DataSpace d → ℝ := fun t x => ∑ j : Fin p, h j * φ (θ + t • h) j x
  let F : ℝ → ℝ := fun t => ∫ x : DataSpace d,
    (lam * (G t x) ^ 2 + (1 - lam) * gradSq (G t) x) ∂(μ t)
  have hkRep_spec : ∀ (μ' : Measure (DataSpace d)) (f : DataSpace d → ℝ),
      (∃ g0 : DataSpace d → ℝ, LocallyLipschitz g0 ∧ f =ᵐ[μ'] g0) →
      LocallyLipschitz (hkRep μ' f) ∧ f =ᵐ[μ'] hkRep μ' f := by
    intro μ' f hex
    have heq : hkRep μ' f = Classical.choose hex := by
      unfold hkRep
      exact dif_pos hex
    rw [heq]
    exact Classical.choose_spec hex
  have hcoord : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin p,
      LocallyLipschitz (g t j) ∧
      (φ (θ + t • h) j =ᵐ[μ t] g t j) ∧
      Integrable (fun x => lam * (g t j x) ^ 2 + (1 - lam) * gradSq (g t j) x) (μ t) ∧
      ∀ᵐ x ∂(μ t), DifferentiableAt ℝ (g t j) x := by
    intro t ht j
    have hmem : MemHK1 lam (P (θ + t • h)) (φ (θ + t • h) j) := hMem (θ + t • h) (hseg t ht) j
    rcases hmem with ⟨g0, hg0_lip, hg0_ae, hg0_int⟩
    have hex : ∃ g1 : DataSpace d → ℝ, LocallyLipschitz g1 ∧ φ (θ + t • h) j =ᵐ[P (θ + t • h)] g1 :=
      ⟨g0, hg0_lip, hg0_ae⟩
    rcases hkRep_spec (P (θ + t • h)) (φ (θ + t • h) j) hex with ⟨hg_lip, hf_eq⟩
    have hg0_eq_g : g0 =ᵐ[P (θ + t • h)] g t j := hg0_ae.symm.trans hf_eq
    have hac : P (θ + t • h) ≪ (volume : Measure (DataSpace d)) := (hP (θ + t • h) (hseg t ht)).2.1
    have hder := locally_lipschitz_fderiv_ae_eq_of_ae_eq_6140c396 d (P (θ + t • h)) g0 (g t j) hg0_lip hg_lip hac hg0_eq_g
    refine ⟨hg_lip, hf_eq, ?_, ?_⟩
    · have hgrad_eq : gradSq g0 =ᵐ[P (θ + t • h)] gradSq (g t j) := by
        filter_upwards [hder] with x hx
        exact hx.2.2.2.2.2
      have henergy_eq : (fun x => lam * (g0 x) ^ 2 + (1 - lam) * gradSq g0 x)
          =ᵐ[P (θ + t • h)] (fun x => lam * (g t j x) ^ 2 + (1 - lam) * gradSq (g t j) x) := by
        filter_upwards [hg0_eq_g, hgrad_eq] with x h1 h2
        rw [h1, h2]
      exact hg0_int.congr henergy_eq
    · filter_upwards [hder] with x hx
      exact hx.2.1
  have hC_int : ∀ j : Fin p,
      Integrable (fun t : ℝ => hkNormSq lam (μ t) (φ (θ + t • h) j))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro j
    exact (hLocInt j).integrableOn_isCompact isCompact_Icc
  have hsumC_int : Integrable
      (fun t : ℝ => ∑ j : Fin p, hkNormSq lam (μ t) (φ (θ + t • h) j))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    simpa using MeasureTheory.integrable_finset_sum (Finset.univ : Finset (Fin p))
      (fun j _ => hC_int j)
  have hM_int : Integrable
      (fun t : ℝ => (∑ j : Fin p, (h j) ^ 2) *
        ∑ j : Fin p, hkNormSq lam (μ t) (φ (θ + t • h) j))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    exact hsumC_int.const_mul (∑ j : Fin p, (h j) ^ 2)
  have hG_eq_psi : ∀ t ∈ Set.Icc (0 : ℝ) 1, G t =ᵐ[μ t] ψ t := by
    intro t ht
    have hpt : ∀ᵐ x ∂(μ t), ∀ j : Fin p, h j * g t j x = h j * φ (θ + t • h) j x := by
      rw [Filter.eventually_all]
      intro j
      filter_upwards [(hcoord t ht j).2.1] with x hx
      rw [← hx]
    filter_upwards [hpt] with x hx
    simp only [G, ψ]
    exact Finset.sum_congr rfl (fun j _ => hx j)
  have hG_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1, LocallyLipschitz (G t) := by
    intro t ht
    have hscalar : ∀ j : Fin p, LocallyLipschitz (fun y : DataSpace d => h j * g t j y) := by
      intro j
      let L : ℝ →L[ℝ] ℝ := h j • ContinuousLinearMap.id ℝ ℝ
      have hL : LocallyLipschitz (⇑L) := (ContinuousLinearMap.lipschitz L).locallyLipschitz
      have hcomp := hL.comp (hcoord t ht j).1
      simpa [Function.comp, L] using hcomp
    have hsum : ∀ s : Finset (Fin p),
        LocallyLipschitz (fun y : DataSpace d => ∑ j ∈ s, h j * g t j y) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using (LocallyLipschitz.const (0 : ℝ) :
            LocallyLipschitz (fun _ : DataSpace d => (0 : ℝ)))
      | insert a s ha ih =>
          have hfun : (fun y : DataSpace d => ∑ j ∈ insert a s, h j * g t j y)
              = (fun y : DataSpace d => h a * g t a y + ∑ j ∈ s, h j * g t j y) := by
            funext y
            rw [Finset.sum_insert ha]
          rw [hfun]
          exact (hscalar a).add ih
    have hGfun : G t = fun y : DataSpace d => ∑ j ∈ (Finset.univ : Finset (Fin p)), h j * g t j y := by
      funext y
      simp [G]
    rw [hGfun]
    exact hsum Finset.univ
  have hF_nonneg : ∀ t : ℝ, 0 ≤ F t := by
    intro t
    refine MeasureTheory.integral_nonneg ?_
    intro x
    have hgrad : 0 ≤ gradSq (G t) x := by
      simp only [gradSq]
      exact Finset.sum_nonneg (fun a _ => sq_nonneg (pderiv (G t) x a))
    exact add_nonneg (mul_nonneg hlam0.le (sq_nonneg (G t x)))
      (mul_nonneg (sub_nonneg.mpr hlam1) hgrad)
  have hF_bound : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      F t ≤ (∑ j : Fin p, (h j) ^ 2) *
        ∑ j : Fin p, hkNormSq lam (μ t) (φ (θ + t • h) j) := by
    filter_upwards [hWeakMem, MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht_mem ht_Icc
    rcases ht_mem with ⟨gstar0, hgstar0_lip, hgstar0_ae, hgstar0_int⟩
    have hex_star : ∃ g1 : DataSpace d → ℝ, LocallyLipschitz g1 ∧ ψ t =ᵐ[μ t] g1 :=
      ⟨gstar0, hgstar0_lip, hgstar0_ae⟩
    rcases hkRep_spec (μ t) (ψ t) hex_star with ⟨hstar_lip, hstar_ae⟩
    have hstar_eq0 : gstar0 =ᵐ[μ t] hkRep (μ t) (ψ t) := hgstar0_ae.symm.trans hstar_ae
    have hac : μ t ≪ (volume : Measure (DataSpace d)) := (hP (θ + t • h) (hseg t ht_Icc)).2.1
    have hder_star := locally_lipschitz_fderiv_ae_eq_of_ae_eq_6140c396 d (μ t) gstar0 (hkRep (μ t) (ψ t)) hgstar0_lip hstar_lip hac hstar_eq0
    have hstar_grad_eq : gradSq gstar0 =ᵐ[μ t] gradSq (hkRep (μ t) (ψ t)) := by
      filter_upwards [hder_star] with x hx
      exact hx.2.2.2.2.2
    have hstar_energy_eq : (fun x => lam * (gstar0 x) ^ 2 + (1 - lam) * gradSq gstar0 x)
        =ᵐ[μ t] (fun x => lam * (hkRep (μ t) (ψ t) x) ^ 2 + (1 - lam) * gradSq (hkRep (μ t) (ψ t)) x) := by
      filter_upwards [hstar_eq0, hstar_grad_eq] with x h1 h2
      rw [h1, h2]
    have hstar_int : Integrable
        (fun x => lam * (hkRep (μ t) (ψ t) x) ^ 2 + (1 - lam) * gradSq (hkRep (μ t) (ψ t)) x) (μ t) :=
      hgstar0_int.congr hstar_energy_eq
    have hG_eq_hstar : G t =ᵐ[μ t] hkRep (μ t) (ψ t) := (hG_eq_psi t ht_Icc).trans hstar_ae
    have hG_lip_t := hG_lip t ht_Icc
    have hder_G := locally_lipschitz_fderiv_ae_eq_of_ae_eq_6140c396 d (μ t) (G t) (hkRep (μ t) (ψ t)) hG_lip_t hstar_lip hac hG_eq_hstar
    have hG_grad_eq : gradSq (G t) =ᵐ[μ t] gradSq (hkRep (μ t) (ψ t)) := by
      filter_upwards [hder_G] with x hx
      exact hx.2.2.2.2.2
    have hG_energy_eq : (fun x => lam * (G t x) ^ 2 + (1 - lam) * gradSq (G t) x)
        =ᵐ[μ t] (fun x => lam * (hkRep (μ t) (ψ t) x) ^ 2 + (1 - lam) * gradSq (hkRep (μ t) (ψ t)) x) := by
      filter_upwards [hG_eq_hstar, hG_grad_eq] with x h1 h2
      rw [h1, h2]
    have hLHS_int : Integrable (fun x => lam * (G t x) ^ 2 + (1 - lam) * gradSq (G t) x) (μ t) :=
      hstar_int.congr hG_energy_eq.symm
    have hsum_int : Integrable (fun x => ∑ j : Fin p,
        (lam * (g t j x) ^ 2 + (1 - lam) * gradSq (g t j) x)) (μ t) := by
      simpa using MeasureTheory.integrable_finset_sum (Finset.univ : Finset (Fin p))
        (fun j _ => (hcoord t ht_Icc j).2.2.1)
    have hRHS_int : Integrable (fun x =>
        (∑ j : Fin p, (h j) ^ 2) * ∑ j : Fin p,
          (lam * (g t j x) ^ 2 + (1 - lam) * gradSq (g t j) x)) (μ t) :=
      hsum_int.const_mul (∑ j : Fin p, (h j) ^ 2)
    have hG_diff : ∀ᵐ x ∂(μ t), DifferentiableAt ℝ (G t) x := by
      filter_upwards [hder_G] with x hx
      exact hx.1
    have hgj_diff : ∀ᵐ x ∂(μ t), ∀ j : Fin p, DifferentiableAt ℝ (g t j) x := by
      rw [Filter.eventually_all]
      intro j
      exact (hcoord t ht_Icc j).2.2.2
    have hdiff_all : ∀ᵐ x ∂(μ t),
        DifferentiableAt ℝ (G t) x ∧ ∀ j : Fin p, DifferentiableAt ℝ (g t j) x := by
      filter_upwards [hG_diff, hgj_diff] with x h1 h2
      exact ⟨h1, h2⟩
    have hpt_bound : ∀ᵐ x ∂(μ t),
        lam * (G t x) ^ 2 + (1 - lam) * gradSq (G t) x
          ≤ (∑ j : Fin p, (h j) ^ 2) * ∑ j : Fin p,
            (lam * (g t j x) ^ 2 + (1 - lam) * gradSq (g t j) x) := by
      filter_upwards [hdiff_all] with x hx
      rcases hx with ⟨hxG, hxg⟩
      have hfderiv_sum : fderiv ℝ (G t) x = ∑ j : Fin p, h j • fderiv ℝ (g t j) x := by
        have hA : ∀ j ∈ (Finset.univ : Finset (Fin p)),
            DifferentiableAt ℝ (fun y : DataSpace d => h j * g t j y) x := by
          intro j _
          exact (hxg j).const_mul (h j)
        have hsum_fderiv := fderiv_fun_sum (𝕜 := ℝ) (x := x)
          (u := (Finset.univ : Finset (Fin p)))
          (A := fun j : Fin p => fun y : DataSpace d => h j * g t j y) hA
        have hGt_eq : G t = fun y : DataSpace d =>
            ∑ j ∈ (Finset.univ : Finset (Fin p)), h j * g t j y := by
          funext y
          simp [G]
        rw [hGt_eq, hsum_fderiv]
        refine Finset.sum_congr rfl ?_
        intro j _
        exact fderiv_const_mul (hxg j) (h j)
      have hpderiv_eq : ∀ a : Fin d,
          pderiv (G t) x a = ∑ j : Fin p, h j * pderiv (g t j) x a := by
        intro a
        unfold pderiv
        rw [hfderiv_sum]
        simp [Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      have hGsq_le : (G t x) ^ 2 ≤
          (∑ j : Fin p, (h j) ^ 2) * ∑ j : Fin p, (g t j x) ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset (Fin p)) (fun j : Fin p => h j) (fun j : Fin p => g t j x)
        simpa [G] using hcs
      have hgrad_le : gradSq (G t) x ≤
          (∑ j : Fin p, (h j) ^ 2) * ∑ j : Fin p, gradSq (g t j) x := by
        have hstep1 : gradSq (G t) x =
            ∑ a : Fin d, (∑ j : Fin p, h j * pderiv (g t j) x a) ^ 2 := by
          simp only [gradSq]
          refine Finset.sum_congr rfl ?_
          intro a _
          rw [hpderiv_eq a]
        have hstep2 : ∑ a : Fin d, (∑ j : Fin p, h j * pderiv (g t j) x a) ^ 2
            ≤ ∑ a : Fin d, (∑ j : Fin p, (h j) ^ 2) *
                ∑ j : Fin p, (pderiv (g t j) x a) ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro a _
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq
            (Finset.univ : Finset (Fin p)) (fun j : Fin p => h j)
            (fun j : Fin p => pderiv (g t j) x a)
          simpa using hcs
        have hstep3 : ∑ a : Fin d, (∑ j : Fin p, (h j) ^ 2) *
              ∑ j : Fin p, (pderiv (g t j) x a) ^ 2
            = (∑ j : Fin p, (h j) ^ 2) * ∑ j : Fin p, gradSq (g t j) x := by
          simp only [gradSq, Finset.mul_sum]
          rw [Finset.sum_comm]
        exact hstep1.trans_le (hstep2.trans_eq hstep3)
      have hsum_energy_eq : ∑ j : Fin p,
            (lam * (g t j x) ^ 2 + (1 - lam) * gradSq (g t j) x)
          = lam * (∑ j : Fin p, (g t j x) ^ 2) +
            (1 - lam) * (∑ j : Fin p, gradSq (g t j) x) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left hGsq_le hlam0.le
      have h2 := mul_le_mul_of_nonneg_left hgrad_le (sub_nonneg.mpr hlam1)
      calc
        lam * (G t x) ^ 2 + (1 - lam) * gradSq (G t) x
            ≤ lam * ((∑ j : Fin p, (h j) ^ 2) * ∑ j : Fin p, (g t j x) ^ 2) +
              (1 - lam) * ((∑ j : Fin p, (h j) ^ 2) * ∑ j : Fin p, gradSq (g t j) x) :=
                add_le_add h1 h2
        _ = (∑ j : Fin p, (h j) ^ 2) * ∑ j : Fin p,
              (lam * (g t j x) ^ 2 + (1 - lam) * gradSq (g t j) x) := by
              rw [hsum_energy_eq]
              ring
    have hmono := MeasureTheory.integral_mono_ae hLHS_int hRHS_int hpt_bound
    calc
      F t = ∫ x : DataSpace d,
          (lam * (G t x) ^ 2 + (1 - lam) * gradSq (G t) x) ∂(μ t) := rfl
      _ ≤ ∫ x : DataSpace d,
          (∑ j : Fin p, (h j) ^ 2) * ∑ j : Fin p,
            (lam * (g t j x) ^ 2 + (1 - lam) * gradSq (g t j) x) ∂(μ t) := hmono
      _ = (∑ j : Fin p, (h j) ^ 2) * ∑ j : Fin p,
            hkNormSq lam (μ t) (φ (θ + t • h) j) := by
          rw [MeasureTheory.integral_const_mul]
          congr 1
          rw [MeasureTheory.integral_finset_sum (Finset.univ : Finset (Fin p))
            (fun j _ => (hcoord t ht_Icc j).2.2.1)]
          refine Finset.sum_congr rfl ?_
          intro j _
          simp [hkNormSq, g]
  have hWeakSol : IsWeakSolution lam P θ h ψ := ⟨hWeakMem, hWeakDeriv⟩
  have hChild := weak_solution_hk_norm_sq_aestrongly_measurable_514a4274
    d p hp Θ P hP lam hlam0 hlam1 θ hθ h hseg ψ hWeakSol
  rcases hChild with ⟨hψ_meas, hq_eq⟩
  have hG_good : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (G t) ∧ G t =ᵐ[P (θ + t • h)] ψ t := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
    exact ⟨hG_lip t ht, hG_eq_psi t ht⟩
  have hF_eq : F =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      (fun t : ℝ => hkNormSq lam (P (θ + t • h)) (ψ t)) := by
    filter_upwards [hq_eq G hG_good] with t ht
    simpa [F, μ] using ht
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hψ_meas.congr hF_eq.symm
  have hF_abs : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ‖F t‖ ≤ (∑ j : Fin p, (h j) ^ 2) *
        ∑ j : Fin p, hkNormSq lam (μ t) (φ (θ + t • h) j) := by
    filter_upwards [hF_bound] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg t)]
    exact ht
  have hF_int : Integrable F (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    MeasureTheory.Integrable.mono' hM_int hF_meas hF_abs
  simpa [F, μ, G, g] using hF_int
  /- @proof-region region.target-node.session.1d11157e18c8f23a end -/

end Statlib.Imported

