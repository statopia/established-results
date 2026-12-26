import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1002929247_7c440292_aed86e90
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1856139189_4bebedd7_d2c786ef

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
theorem hk_directional_score_centering_760ebb28 : ∀ (d p : ℕ) (hp : 0 < p)
    (Θ : Set (ParamSpace p))
    (P : ParamSpace p → Measure (DataSpace d))
    (hP : ∀ ϑ ∈ Θ, InP2ac (P ϑ))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (φ : ParamSpace p → Fin p → DataSpace d → ℝ)
    (hHK : HKRegular lam P Θ φ)
    (hint1 : ∀ ϑ ∈ Θ, ∀ ℓ k : Fin p,
      Integrable (fun x : DataSpace d => φ ϑ ℓ x * φ ϑ k x) (P ϑ))
    (hint2 : ∀ ϑ ∈ Θ, ∀ ℓ k : Fin p,
      Integrable (fun x : DataSpace d =>
        gradInner (hkRep (P ϑ) (φ ϑ ℓ)) (hkRep (P ϑ) (φ ϑ k)) x) (P ϑ))
    (θ : ParamSpace p) (hθ : θ ∈ Θ)
    (h : ParamSpace p)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, θ + s • h ∈ Θ),
    (∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∫ x : DataSpace d, (∑ j : Fin p, h j * φ (θ + s • h) j x)
        ∂(P (θ + s • h)) = 0) ∧
    (∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∫ x : DataSpace d, (∑ j : Fin p, h j * φ (θ + s • h) j x)
        ∂(P (θ + s • h)) = 0) := by
  /- @proof-region region.target-node.session.5586adcf1d1290d1 begin -/
  intro d p hp Θ P hP lam hlam0 hlam1 φ hHK hint1 hint2 θ hθ h hseg
  have hcoord_rep : ∀ ϑ ∈ Θ, ∀ j : Fin p,
      LocallyLipschitz (hkRep (P ϑ) (φ ϑ j)) ∧
        φ ϑ j =ᵐ[P ϑ] hkRep (P ϑ) (φ ϑ j) := by
    intro ϑ hϑ j
    rcases hHK.1 ϑ hϑ j with ⟨g, hgLL, hgEq, _⟩
    have hex : ∃ g : DataSpace d → ℝ,
        LocallyLipschitz g ∧ φ ϑ j =ᵐ[P ϑ] g := ⟨g, hgLL, hgEq⟩
    unfold hkRep
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hprob_all : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsProbabilityMeasure (P (θ + s • h)) := by
    intro s hs
    exact (hP (θ + s • h) (hseg s hs)).1
  have hsecond_all : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Integrable euclidNormSq (P (θ + s • h)) := by
    intro s hs
    exact (hP (θ + s • h) (hseg s hs)).2.2
  have hae_Icc : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∫ x : DataSpace d, (∑ j : Fin p, h j * φ (θ + s • h) j x)
        ∂(P (θ + s • h)) = 0 := by
    by_cases hlam0_eq : lam = 0
    · have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ∫ x : DataSpace d, (∑ j : Fin p, h j * φ (θ + s • h) j x)
            ∂(P (θ + s • h)) = 0 := by
        intro s hs
        let ϑ : ParamSpace p := θ + s • h
        let μ : Measure (DataSpace d) := P ϑ
        have hϑ : ϑ ∈ Θ := hseg s hs
        have hzero_j : ∀ j : Fin p,
            Integrable (hkRep μ (φ ϑ j)) μ ∧
              (∫ x, hkRep μ (φ ϑ j) x ∂μ) = 0 := by
          intro j
          exact hHK.2.1 hlam0_eq ϑ hϑ j
        have hAe : ∀ j : Fin p, φ ϑ j =ᵐ[μ] hkRep μ (φ ϑ j) := by
          intro j
          exact (hcoord_rep ϑ hϑ j).2
        have hint_j : ∀ j : Fin p,
            Integrable (fun x : DataSpace d => h j * φ ϑ j x) μ := by
          intro j
          exact ((hzero_j j).1.congr (hAe j).symm).const_mul (h j)
        have hint_zero : ∀ j : Fin p,
            ∫ x : DataSpace d, h j * φ ϑ j x ∂μ = 0 := by
          intro j
          calc
            ∫ x : DataSpace d, h j * φ ϑ j x ∂μ
                = ∫ x : DataSpace d, h j * hkRep μ (φ ϑ j) x ∂μ := by
                    apply MeasureTheory.integral_congr_ae
                    filter_upwards [hAe j] with x hx
                    rw [hx]
            _ = h j * (∫ x : DataSpace d, hkRep μ (φ ϑ j) x ∂μ) := by
                    exact MeasureTheory.integral_const_mul (h j) (fun x => hkRep μ (φ ϑ j) x)
            _ = 0 := by rw [(hzero_j j).2, mul_zero]
        calc
          ∫ x : DataSpace d, (∑ j : Fin p, h j * φ ϑ j x) ∂μ
              = ∑ j : Fin p, ∫ x : DataSpace d, h j * φ ϑ j x ∂μ := by
                  exact MeasureTheory.integral_finset_sum Finset.univ
                    (fun j _ => hint_j j)
          _ = 0 := by simp [hint_zero]
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
      exact hpoint s hs
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam0_eq)
      let μ : ℝ → Measure (DataSpace d) := fun t => P (θ + t • h)
      let ψ : ℝ → DataSpace d → ℝ := fun t x =>
        ∑ j : Fin p, h j * φ (θ + t • h) j x
      let ψt : ℝ → DataSpace d → ℝ := fun t x =>
        ∑ j : Fin p, h j * hkRep (P (θ + t • h)) (φ (θ + t • h) j) x
      have hprep := hk_directional_energy_preparation_4bebedd7
        (d := d) (p := p) hp Θ P hP lam hlam_pos hlam1 φ hHK
        hint1 hint2 θ hθ h hseg
      rcases hprep with ⟨hrep0, henergy0, hweak0⟩
      have hrep : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          LocallyLipschitz (ψt t) ∧ ψ t =ᵐ[μ t] ψt t ∧
            Integrable (fun x : DataSpace d =>
              lam * (ψt t x) ^ 2 + (1 - lam) * gradSq (ψt t) x) (μ t) := by
        simpa [μ, ψ, ψt] using hrep0
      have henergy : Integrable
          (fun t : ℝ => ∫ x : DataSpace d,
            (lam * (ψt t x) ^ 2 + (1 - lam) * gradSq (ψt t) x) ∂(μ t))
          (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
        simpa [μ, ψ, ψt] using henergy0
      have hweak : ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
          AbsolutelyContinuousOnInterval (fun t : ℝ => ∫ x, f x ∂(μ t)) 0 1 ∧
          ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
            HasDerivAt (fun s : ℝ => ∫ x, f x ∂(μ s))
              ((1 - lam) * (∫ x, gradInner f (ψt t) x ∂(μ t)) +
                lam * (∫ x, f x * ψ t x ∂(μ t))) t := by
        simpa [μ, ψ, ψt] using hweak0
      have hcent := hk_score_centering_7c440292 d lam hlam_pos hlam1
        μ ψ ψt hprob_all hsecond_all hrep henergy hweak
      simpa [μ, ψ] using hcent
  constructor
  · exact hae_Icc
  · exact MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self hae_Icc
  /- @proof-region region.target-node.session.5586adcf1d1290d1 end -/

end Statlib.Imported

