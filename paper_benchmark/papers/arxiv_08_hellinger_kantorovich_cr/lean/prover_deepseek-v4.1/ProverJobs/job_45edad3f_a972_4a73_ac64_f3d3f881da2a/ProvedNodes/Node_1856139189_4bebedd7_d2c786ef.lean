import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3558336608_6140c396_bf824caa
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3662892537_f48f62ba_913524d7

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
theorem hk_directional_energy_preparation_4bebedd7 : ∀ {d p : ℕ} (hp : 0 < p)
    (Theta : Set (ParamSpace p))
    (P : ParamSpace p → Measure (DataSpace d))
    (hP : ∀ vartheta ∈ Theta, InP2ac (P vartheta))
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (varphi : ParamSpace p → Fin p → DataSpace d → ℝ)
    (hHK : HKRegular lam P Theta varphi)
    (hint1 : ∀ vartheta ∈ Theta, ∀ l k : Fin p,
      Integrable (fun x : DataSpace d => varphi vartheta l x * varphi vartheta k x)
        (P vartheta))
    (hint2 : ∀ vartheta ∈ Theta, ∀ l k : Fin p,
      Integrable (fun x : DataSpace d =>
        gradInner (hkRep (P vartheta) (varphi vartheta l))
          (hkRep (P vartheta) (varphi vartheta k)) x) (P vartheta))
    (theta : ParamSpace p) (htheta : theta ∈ Theta)
    (h : ParamSpace p)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, theta + t • h ∈ Theta),
    (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (fun x : DataSpace d =>
        ∑ j : Fin p, h j * hkRep (P (theta + t • h)) (varphi (theta + t • h) j) x) ∧
      (fun x : DataSpace d => ∑ j : Fin p, h j * varphi (theta + t • h) j x)
        =ᵐ[P (theta + t • h)]
      (fun x : DataSpace d =>
        ∑ j : Fin p, h j * hkRep (P (theta + t • h)) (varphi (theta + t • h) j) x) ∧
      Integrable (fun x : DataSpace d =>
        lam * (∑ j : Fin p,
          h j * hkRep (P (theta + t • h)) (varphi (theta + t • h) j) x) ^ 2 +
        (1 - lam) * gradSq (fun y : DataSpace d =>
          ∑ j : Fin p,
            h j * hkRep (P (theta + t • h)) (varphi (theta + t • h) j) y) x)
        (P (theta + t • h))) ∧
    Integrable (fun t : ℝ =>
      ∫ x : DataSpace d,
        lam * (∑ j : Fin p,
          h j * hkRep (P (theta + t • h)) (varphi (theta + t • h) j) x) ^ 2 +
        (1 - lam) * gradSq (fun y : DataSpace d =>
          ∑ j : Fin p,
            h j * hkRep (P (theta + t • h)) (varphi (theta + t • h) j) y) x
        ∂(P (theta + t • h)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
      AbsolutelyContinuousOnInterval
          (fun t : ℝ => ∫ x : DataSpace d, f x ∂(P (theta + t • h))) 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s : ℝ => ∫ x : DataSpace d, f x ∂(P (theta + s • h)))
          ((1 - lam) * (∫ x : DataSpace d,
              gradInner f (fun y : DataSpace d =>
                ∑ j : Fin p,
                  h j * hkRep (P (theta + t • h)) (varphi (theta + t • h) j) y) x
              ∂(P (theta + t • h))) +
           lam * (∫ x : DataSpace d,
              f x * (∑ j : Fin p, h j * varphi (theta + t • h) j x)
              ∂(P (theta + t • h)))) t) := by
  /- @proof-region region.target-node.session.963b2a0567b0adb1 begin -/
  intro d p hp Theta P hP lam hlam0 hlam1 varphi hHK hint1 hint2 theta htheta h hseg
  have hmemHK : ∀ v ∈ Theta, ∀ j : Fin p, MemHK1 lam (P v) (varphi v j) := hHK.1
  have hsegData := hHK.2.2 theta htheta h hseg
  have hcoordLI : ∀ j : Fin p,
      LocallyIntegrableOn
        (fun t : ℝ => hkNormSq lam (P (theta + t • h)) (varphi (theta + t • h) j))
        (Set.Icc (0 : ℝ) 1) volume := hsegData.1
  have hweak : IsWeakSolution lam P theta h
      (fun t x => ∑ j : Fin p, h j * varphi (theta + t • h) j x) := hsegData.2.2
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hweak.1] with t ht hmemDir
    have htTheta : theta + t • h ∈ Theta := hseg t ht
    have hrep_prop : ∀ j : Fin p,
        LocallyLipschitz (hkRep (P (theta + t • h)) (varphi (theta + t • h) j)) ∧
        varphi (theta + t • h) j =ᵐ[P (theta + t • h)]
          hkRep (P (theta + t • h)) (varphi (theta + t • h) j) := by
      intro j
      rcases hmemHK (theta + t • h) htTheta j with ⟨gg, hgL, hgae, _⟩
      have hex : ∃ g : DataSpace d → ℝ,
          LocallyLipschitz g ∧ varphi (theta + t • h) j =ᵐ[P (theta + t • h)] g :=
        ⟨gg, hgL, hgae⟩
      have hchoose : hkRep (P (theta + t • h)) (varphi (theta + t • h) j)
          = Classical.choose hex := by
        unfold hkRep
        rw [dif_pos hex]
      rw [hchoose]
      exact Classical.choose_spec hex
    let g : Fin p → DataSpace d → ℝ := fun j =>
      hkRep (P (theta + t • h)) (varphi (theta + t • h) j)
    let gsum : DataSpace d → ℝ := fun x => ∑ j : Fin p, h j * g j x
    have hsumL : LocallyLipschitz gsum := by
      have hsum : ∀ s : Finset (Fin p),
          LocallyLipschitz (fun x : DataSpace d => ∑ j ∈ s, h j * g j x) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simpa using (LipschitzWith.const (0 : ℝ)).locallyLipschitz
        | insert a s ha ih =>
            have hlin : LocallyLipschitz (fun y : ℝ => h a * y) :=
              (ContinuousLinearMap.lipschitz
                (h a • (ContinuousLinearMap.id ℝ ℝ))).locallyLipschitz
            have hterm : LocallyLipschitz (fun x : DataSpace d => h a * g a x) :=
              hlin.comp (hrep_prop a).1
            have hadd := hterm.add ih
            simpa [Finset.sum_insert ha] using hadd
      simpa [gsum, g] using hsum Finset.univ
    have hphi_gsum :
        (fun x : DataSpace d => ∑ j : Fin p, h j * varphi (theta + t • h) j x)
          =ᵐ[P (theta + t • h)] gsum := by
      have hall : ∀ᵐ x ∂(P (theta + t • h)), ∀ j : Fin p,
          varphi (theta + t • h) j x =
            hkRep (P (theta + t • h)) (varphi (theta + t • h) j) x :=
        Filter.eventually_all.2 (fun j => (hrep_prop j).2)
      filter_upwards [hall] with x hx
      exact Finset.sum_congr rfl (fun j _ => by rw [hx j])
    rcases hmemDir with ⟨gdir, hgdirL, hphi_gdir, hgdirInt⟩
    have hsum_gdir : gsum =ᵐ[P (theta + t • h)] gdir :=
      hphi_gsum.symm.trans hphi_gdir
    have hμac : P (theta + t • h) ≪ (volume : Measure (DataSpace d)) :=
      (hP (theta + t • h) htTheta).2.1
    have hdep := locally_lipschitz_fderiv_ae_eq_of_ae_eq_6140c396 d
      (P (theta + t • h)) gsum gdir hsumL hgdirL hμac hsum_gdir
    have henergy_eq :
        (fun x : DataSpace d => lam * (gsum x) ^ 2 + (1 - lam) * gradSq gsum x)
          =ᵐ[P (theta + t • h)]
        (fun x : DataSpace d => lam * (gdir x) ^ 2 + (1 - lam) * gradSq gdir x) := by
      filter_upwards [hsum_gdir, hdep] with x hxg hd
      obtain ⟨_, _, _, _, _, hgrad⟩ := hd
      rw [hxg, hgrad]
    have henergy_int : Integrable
        (fun x : DataSpace d => lam * (gsum x) ^ 2 + (1 - lam) * gradSq gsum x)
        (P (theta + t • h)) :=
      hgdirInt.congr henergy_eq.symm
    refine ⟨?_, hphi_gsum, ?_⟩
    · simpa [gsum, g] using hsumL
    · simpa [gsum, g] using henergy_int
  · exact hk_directional_energy_scalar_integrable_f48f62ba hp Theta P hP lam hlam0
      hlam1 varphi hHK theta htheta h hseg
  · intro f hf
    obtain ⟨hAC, hderiv⟩ := hweak.2 f hf
    refine ⟨hAC, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hweak.1, hderiv]
      with t ht hmemDir hHas
    have htTheta : theta + t • h ∈ Theta := hseg t ht
    have hrep_prop : ∀ j : Fin p,
        LocallyLipschitz (hkRep (P (theta + t • h)) (varphi (theta + t • h) j)) ∧
        varphi (theta + t • h) j =ᵐ[P (theta + t • h)]
          hkRep (P (theta + t • h)) (varphi (theta + t • h) j) := by
      intro j
      rcases hmemHK (theta + t • h) htTheta j with ⟨gg, hgL, hgae, _⟩
      have hex : ∃ g : DataSpace d → ℝ,
          LocallyLipschitz g ∧ varphi (theta + t • h) j =ᵐ[P (theta + t • h)] g :=
        ⟨gg, hgL, hgae⟩
      have hchoose : hkRep (P (theta + t • h)) (varphi (theta + t • h) j)
          = Classical.choose hex := by
        unfold hkRep
        rw [dif_pos hex]
      rw [hchoose]
      exact Classical.choose_spec hex
    let g : Fin p → DataSpace d → ℝ := fun j =>
      hkRep (P (theta + t • h)) (varphi (theta + t • h) j)
    let gsum : DataSpace d → ℝ := fun x => ∑ j : Fin p, h j * g j x
    have hsumL : LocallyLipschitz gsum := by
      have hsum : ∀ s : Finset (Fin p),
          LocallyLipschitz (fun x : DataSpace d => ∑ j ∈ s, h j * g j x) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simpa using (LipschitzWith.const (0 : ℝ)).locallyLipschitz
        | insert a s ha ih =>
            have hlin : LocallyLipschitz (fun y : ℝ => h a * y) :=
              (ContinuousLinearMap.lipschitz
                (h a • (ContinuousLinearMap.id ℝ ℝ))).locallyLipschitz
            have hterm : LocallyLipschitz (fun x : DataSpace d => h a * g a x) :=
              hlin.comp (hrep_prop a).1
            have hadd := hterm.add ih
            simpa [Finset.sum_insert ha] using hadd
      simpa [gsum, g] using hsum Finset.univ
    have hphi_gsum :
        (fun x : DataSpace d => ∑ j : Fin p, h j * varphi (theta + t • h) j x)
          =ᵐ[P (theta + t • h)] gsum := by
      have hall : ∀ᵐ x ∂(P (theta + t • h)), ∀ j : Fin p,
          varphi (theta + t • h) j x =
            hkRep (P (theta + t • h)) (varphi (theta + t • h) j) x :=
        Filter.eventually_all.2 (fun j => (hrep_prop j).2)
      filter_upwards [hall] with x hx
      exact Finset.sum_congr rfl (fun j _ => by rw [hx j])
    let μ := P (theta + t • h)
    let gd : DataSpace d → ℝ :=
      hkRep μ (fun x : DataSpace d => ∑ j : Fin p, h j * varphi (theta + t • h) j x)
    have hgd_spec : LocallyLipschitz gd ∧
        (fun x : DataSpace d => ∑ j : Fin p, h j * varphi (theta + t • h) j x)
          =ᵐ[μ] gd := by
      rcases hmemDir with ⟨graw, hgrawL, hψ_graw, _⟩
      have hexdir : ∃ g : DataSpace d → ℝ,
          LocallyLipschitz g ∧
            (fun x : DataSpace d => ∑ j : Fin p, h j * varphi (theta + t • h) j x)
              =ᵐ[μ] g :=
        ⟨graw, hgrawL, hψ_graw⟩
      have hchoose : gd = Classical.choose hexdir := by
        dsimp only [gd]
        unfold hkRep
        rw [dif_pos hexdir]
      rw [hchoose]
      exact Classical.choose_spec hexdir
    have hsum_gd : gsum =ᵐ[μ] gd := hphi_gsum.symm.trans hgd_spec.2
    have hμac : μ ≪ (volume : Measure (DataSpace d)) :=
      (hP (theta + t • h) htTheta).2.1
    have hdep := locally_lipschitz_fderiv_ae_eq_of_ae_eq_6140c396 d
      μ gsum gd hsumL hgd_spec.1 hμac hsum_gd
    have hinner_eq :
        (fun x : DataSpace d => gradInner f gsum x)
          =ᵐ[μ] (fun x : DataSpace d => gradInner f gd x) := by
      filter_upwards [hdep] with x hd
      obtain ⟨_, _, _, _, hpder, _⟩ := hd
      unfold gradInner
      exact Finset.sum_congr rfl (fun a _ => by rw [hpder a])
    have hint_eq :
        (∫ x : DataSpace d, gradInner f gsum x ∂μ)
          = ∫ x : DataSpace d, gradInner f gd x ∂μ :=
      integral_congr_ae hinner_eq
    simpa [μ, gd, gsum, g, hint_eq] using hHas
  /- @proof-region region.target-node.session.963b2a0567b0adb1 end -/

end Statlib.Imported

