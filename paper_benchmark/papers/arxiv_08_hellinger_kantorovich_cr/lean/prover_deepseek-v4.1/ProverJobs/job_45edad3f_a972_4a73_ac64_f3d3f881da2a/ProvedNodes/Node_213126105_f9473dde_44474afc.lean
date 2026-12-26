import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2457441266_cc499448_da6b6bbd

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
theorem hk_ac2_from_tangent_weak_energy_f9473dde : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : ℝ → Measure (DataSpace d))
    (hmu : ∀ t ∈ Set.Icc (0 : ℝ) 1, InP2ac (mu t))
    (psi psiTilde : ℝ → DataSpace d → ℝ)
    (hreg : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (psiTilde t) ∧ psi t =ᵐ[mu t] psiTilde t)
    (hEmeas : AEMeasurable
      (fun t : ℝ =>
        ∫⁻ x, ENNReal.ofReal
          (lam * (psiTilde t x) ^ 2 +
            (1 - lam) * gradSq (psiTilde t) x) ∂(mu t))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hEint :
      (∫⁻ t, (∫⁻ x, ENNReal.ofReal
          (lam * (psiTilde t x) ^ 2 +
            (1 - lam) * gradSq (psiTilde t) x) ∂(mu t))
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) < ⊤)
    (nu : ℝ → Measure (Fin n → DataSpace d))
    (hnu : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      nu t = Measure.pi (fun _ : Fin n => mu t))
    (Psi : ℝ → (Fin n → DataSpace d) → ℝ)
    (hPsi : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : Fin n → DataSpace d,
      Psi t z = ∑ i : Fin n, psi t (z i))
    (V : ℝ → (Fin n → DataSpace d) → (Fin n → DataSpace d))
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : Fin n → DataSpace d,
      ∀ i : Fin n, ∀ a : Fin d,
        V t z i a = pderiv (psiTilde t) (z i) a)
    (hweak : ∀ F : (Fin n → DataSpace d) → ℝ,
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ HasCompactSupport F) →
      AbsolutelyContinuousOnInterval (fun t : ℝ => ∫ z, F z ∂(nu t)) 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s : ℝ => ∫ z, F z ∂(nu s))
          ((1 - lam) * (∫ z,
              (∑ i : Fin n, ∑ a : Fin d,
                fderiv ℝ (fun y : DataSpace d => F (Function.update z i y))
                  (z i) (Pi.single a (1 : ℝ)) * V t z i a) ∂(nu t)) +
            lam * (∫ z, F z * Psi t z ∂(nu t))) t)
    (htangent : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ ε : ℝ, 0 < ε →
        ∃ φ : (Fin n → DataSpace d) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
          (∫⁻ z, ENNReal.ofReal
              (lam * (Psi t z - φ z) ^ 2 +
                (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                  (V t z i a -
                    fderiv ℝ (fun y : DataSpace d => φ (Function.update z i y))
                      (z i) (Pi.single a (1 : ℝ))) ^ 2) ∂(nu t))
            < ENNReal.ofReal ε)
    (henergy :
      (∫⁻ t, (∫⁻ z, ENNReal.ofReal
          (lam * (Psi t z) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (V t z i a) ^ 2) ∂(nu t))
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) < ⊤),
    ∃ g : ℝ → ℝ,
      Measurable g ∧
      MemLp g (2 : ENNReal) (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
        let dSq : ENNReal :=
          sInf { A : ENNReal |
            ∃ (muPath : ℝ → Measure (Fin n → DataSpace d))
              (xi : ℝ → (Fin n → DataSpace d) → ℝ)
              (v : ℝ → (Fin n → DataSpace d) → (Fin n → DataSpace d)),
              muPath 0 = nu s ∧ muPath 1 = nu t ∧
              (∀ u ∈ Set.Icc (0 : ℝ) 1, IsFiniteMeasure (muPath u)) ∧
              (∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
                ∀ ε : ℝ, 0 < ε →
                  ∃ φ : (Fin n → DataSpace d) → ℝ,
                    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
                    (∫⁻ z, ENNReal.ofReal
                        (lam * (xi u z - φ z) ^ 2 +
                          (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                            (v u z i a -
                              fderiv ℝ (fun y : DataSpace d =>
                                  φ (Function.update z i y))
                                (z i) (Pi.single a (1 : ℝ))) ^ 2)
                      ∂(muPath u))
                      < ENNReal.ofReal ε) ∧
              (∀ f : (Fin n → DataSpace d) → ℝ,
                (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f) →
                AbsolutelyContinuousOnInterval
                  (fun u : ℝ => ∫ z, f z ∂(muPath u)) 0 1 ∧
                ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
                  HasDerivAt (fun u' : ℝ => ∫ z, f z ∂(muPath u'))
                    ((1 - lam) * (∫ z,
                        (∑ i : Fin n, ∑ a : Fin d,
                          fderiv ℝ (fun y : DataSpace d =>
                              f (Function.update z i y))
                            (z i) (Pi.single a (1 : ℝ)) * v u z i a)
                        ∂(muPath u)) +
                      lam * (∫ z, f z * xi u z ∂(muPath u))) u) ∧
              A = (∫⁻ u, (∫⁻ z, ENNReal.ofReal
                  (lam * (xi u z) ^ 2 +
                    (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (v u z i a) ^ 2)
                  ∂(muPath u))
                ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) };
        dSq < ⊤ ∧
          Real.sqrt dSq.toReal ≤ ∫ u in s..t, g u := by
  /- @proof-region region.target-node.session.a64adc004ad26dc8 begin -/
  intro d n hn lam hlam0 hlam1 mu hmu psi psiTilde hreg hEmeas hEint nu hnu Psi hPsi V hV hweak htangent henergy
  classical
  let Eenn : ℝ → ENNReal := fun t => ∫⁻ x, ENNReal.ofReal
    (lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x) ∂(mu t)
  let E0 : ℝ → ENNReal := AEMeasurable.mk Eenn hEmeas
  have hE0_meas : Measurable E0 := AEMeasurable.measurable_mk hEmeas
  have hE0_eq : Eenn =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] E0 :=
    AEMeasurable.ae_eq_mk hEmeas
  have hE0_lt_top : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), E0 t < ⊤ := by
    have hEenn_lt_top : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), Eenn t < ⊤ :=
      MeasureTheory.ae_lt_top' hEmeas (ne_of_lt hEint)
    filter_upwards [hEenn_lt_top, hE0_eq] with t ht heq
    rw [← heq]
    exact ht
  let Ereal : ℝ → ℝ := fun t => (E0 t).toReal
  let h : ℝ → ℝ := fun t => (n : ℝ) * Real.sqrt (Ereal t)
  have hEreal_meas : Measurable Ereal := ENNReal.measurable_toReal.comp hE0_meas
  have hh_meas : Measurable h := by
    change Measurable (fun t => (n : ℝ) * Real.sqrt (Ereal t))
    exact measurable_const.mul (Real.continuous_sqrt.measurable.comp hEreal_meas)
  have hh_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h u := by
    intro u hu
    exact mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)
  have hh_L2 : MemLp h (2 : ENNReal) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    let μ0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    have hEreal_nonneg : ∀ t, 0 ≤ Ereal t := fun t => ENNReal.toReal_nonneg
    have hOfReal_eq : (fun t => ENNReal.ofReal (Ereal t)) =ᵐ[μ0] E0 := by
      filter_upwards [hE0_lt_top] with t ht
      exact ENNReal.ofReal_toReal (ne_of_lt ht)
    have hE0_lintegral_lt : ∫⁻ t, E0 t ∂μ0 < ⊤ := by
      have heqint : (∫⁻ t, E0 t ∂μ0) = ∫⁻ t, Eenn t ∂μ0 :=
        (MeasureTheory.lintegral_congr_ae hE0_eq).symm
      rw [heqint]
      exact hEint
    have hEreal_lintegral_lt :
        ∫⁻ t, ENNReal.ofReal (Ereal t) ∂μ0 < ⊤ := by
      calc
        ∫⁻ t, ENNReal.ofReal (Ereal t) ∂μ0 = ∫⁻ t, E0 t ∂μ0 :=
          MeasureTheory.lintegral_congr_ae hOfReal_eq
        _ < ⊤ := hE0_lintegral_lt
    have hEreal_fin : HasFiniteIntegral Ereal μ0 :=
      (MeasureTheory.hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall hEreal_nonneg)).mpr hEreal_lintegral_lt
    have hEreal_integrable : Integrable Ereal μ0 :=
      ⟨hEreal_meas.aestronglyMeasurable, hEreal_fin⟩
    have h_sq_eq : (fun t => h t ^ 2) = fun t => ((n : ℝ) ^ 2) * Ereal t := by
      funext t
      change ((n : ℝ) * Real.sqrt (Ereal t)) ^ 2 = (n : ℝ) ^ 2 * Ereal t
      calc
        ((n : ℝ) * Real.sqrt (Ereal t)) ^ 2
            = (n : ℝ) ^ 2 * (Real.sqrt (Ereal t)) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 * Ereal t := by rw [Real.sq_sqrt (hEreal_nonneg t)]
    have hsq_integrable : Integrable (fun t => h t ^ 2) μ0 := by
      rw [h_sq_eq]
      exact hEreal_integrable.const_mul ((n : ℝ) ^ 2)
    exact (MeasureTheory.memLp_two_iff_integrable_sq hh_meas.aestronglyMeasurable).mpr
      hsq_integrable
  have hh_sq : Integrable (fun t => (h t) ^ 2)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (MeasureTheory.memLp_two_iff_integrable_sq hh_meas.aestronglyMeasurable).mp hh_L2
  have hh_bound : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∫⁻ z, ENNReal.ofReal
          (lam * (Psi u z) ^ 2 +
           (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (V u z i a) ^ 2) ∂(nu u))
        ≤ ENNReal.ofReal ((h u) ^ 2) := by
    filter_upwards [hE0_eq, hE0_lt_top, hreg,
      MeasureTheory.ae_restrict_mem measurableSet_Icc]
      with u hEeq_u hElt_u hreg_u hu_mem
    haveI hμ_prob : IsProbabilityMeasure (mu u) := (hmu u hu_mem).1
    have hν_pi : nu u = Measure.pi (fun _ : Fin n => mu u) := hnu u hu_mem
    haveI hν_prob : IsProbabilityMeasure (nu u) := by
      rw [hν_pi]
      infer_instance
    let sfun : DataSpace d → ℝ := fun x =>
      lam * (psiTilde u x) ^ 2 + (1 - lam) * gradSq (psiTilde u) x
    let gfun : DataSpace d → ENNReal := fun x => ENNReal.ofReal (sfun x)
    have hpsi_meas : Measurable (psiTilde u) := hreg_u.1.continuous.measurable
    have hderiv_meas : ∀ a : Fin d,
        Measurable (fun x : DataSpace d => pderiv (psiTilde u) x a) := by
      intro a
      have hfderiv_meas : Measurable (fderiv ℝ (psiTilde u)) :=
        measurable_fderiv ℝ (psiTilde u)
      have happ_cont : Continuous
          (fun L : DataSpace d →L[ℝ] ℝ => L (Pi.single a (1 : ℝ))) := by
        continuity
      exact happ_cont.measurable.comp hfderiv_meas
    have hgrad_meas : Measurable (fun x : DataSpace d => gradSq (psiTilde u) x) := by
      change Measurable (fun x : DataSpace d =>
        ∑ a : Fin d, (pderiv (psiTilde u) x a) ^ 2)
      refine Finset.measurable_sum Finset.univ ?_
      intro a ha
      simpa [pow_two] using (hderiv_meas a).mul (hderiv_meas a)
    have hsfun_meas : Measurable sfun := by
      change Measurable (fun x : DataSpace d =>
        lam * (psiTilde u x) ^ 2 + (1 - lam) * gradSq (psiTilde u) x)
      have hpsi_sq : Measurable (fun x : DataSpace d => (psiTilde u x) ^ 2) := by
        simpa [pow_two] using hpsi_meas.mul hpsi_meas
      exact (measurable_const.mul hpsi_sq).add (measurable_const.mul hgrad_meas)
    have hg_meas : Measurable gfun := ENNReal.measurable_ofReal.comp hsfun_meas
    have hE_u : ∫⁻ x, gfun x ∂(mu u) = E0 u := by
      have h1 : Eenn u = ∫⁻ x, gfun x ∂(mu u) := rfl
      exact h1.symm.trans hEeq_u
    have hmp_eval : ∀ i : Fin n,
        MeasurePreserving (Function.eval i) (nu u) (mu u) := by
      intro i
      rw [hν_pi]
      exact measurePreserving_eval (fun _ : Fin n => mu u) i
    have hcoord_eq : ∀ i : Fin n,
        (fun z : Fin n → DataSpace d => psi u (z i)) =ᵐ[nu u]
          (fun z => psiTilde u (z i)) := by
      intro i
      exact (hmp_eval i).quasiMeasurePreserving.ae_eq hreg_u.2
    have hall : ∀ᵐ z ∂(nu u), ∀ i : Fin n,
        psi u (z i) = psiTilde u (z i) :=
      Filter.eventually_all.mpr hcoord_eq
    have hPsi_eq : ∀ᵐ z ∂(nu u),
        Psi u z = ∑ i : Fin n, psiTilde u (z i) := by
      filter_upwards [hall] with z hz
      rw [hPsi u hu_mem z]
      exact Finset.sum_congr rfl (fun i _ => hz i)
    have hpoint_ae : ∀ᵐ z ∂(nu u),
        ENNReal.ofReal
          (lam * (Psi u z) ^ 2 +
           (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (V u z i a) ^ 2)
        ≤ ENNReal.ofReal (n : ℝ) * ∑ i : Fin n, gfun (z i) := by
      filter_upwards [hPsi_eq] with z hPsi_z
      let Ssq : ℝ := ∑ i : Fin n, (psiTilde u (z i)) ^ 2
      let Sgrad : ℝ := ∑ i : Fin n, gradSq (psiTilde u) (z i)
      have hsum_sq : (∑ i : Fin n, psiTilde u (z i)) ^ 2 ≤ (n : ℝ) * Ssq := by
        have hsq := sq_sum_le_card_mul_sum_sq
          (s := (Finset.univ : Finset (Fin n)))
          (f := fun i : Fin n => psiTilde u (z i))
        simpa [Ssq] using hsq
      have hV_sum : (∑ i : Fin n, ∑ a : Fin d, (V u z i a) ^ 2) = Sgrad := by
        dsimp [Sgrad]
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [gradSq]
        refine Finset.sum_congr rfl ?_
        intro a ha
        rw [hV u hu_mem z i a]
      have hsum_sfun : (∑ i : Fin n, sfun (z i)) =
          lam * Ssq + (1 - lam) * Sgrad := by
        dsimp [Ssq, Sgrad]
        simp only [sfun]
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      have hs_nonneg : ∀ i : Fin n, 0 ≤ sfun (z i) := by
        intro i
        dsimp [sfun]
        have hgrad_nonneg : 0 ≤ gradSq (psiTilde u) (z i) := by
          rw [gradSq]
          exact Finset.sum_nonneg (fun a _ => sq_nonneg _)
        exact add_nonneg (mul_nonneg hlam0 (sq_nonneg _))
          (mul_nonneg (sub_nonneg.mpr hlam1) hgrad_nonneg)
      have hSgrad_nonneg : 0 ≤ Sgrad := by
        dsimp [Sgrad]
        exact Finset.sum_nonneg (fun i _ => by
          rw [gradSq]
          exact Finset.sum_nonneg (fun a _ => sq_nonneg _))
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by
        have h1n_nat : 1 ≤ n := hn
        exact_mod_cast h1n_nat
      have hA : lam * (∑ i : Fin n, psiTilde u (z i)) ^ 2 ≤
          (n : ℝ) * (lam * Ssq) := by
        calc
          lam * (∑ i : Fin n, psiTilde u (z i)) ^ 2
              ≤ lam * ((n : ℝ) * Ssq) :=
                mul_le_mul_of_nonneg_left hsum_sq hlam0
          _ = (n : ℝ) * (lam * Ssq) := by ring
      have hBterm_nonneg : 0 ≤ (1 - lam) * Sgrad :=
        mul_nonneg (sub_nonneg.mpr hlam1) hSgrad_nonneg
      have hB : (1 - lam) * Sgrad ≤ (n : ℝ) * ((1 - lam) * Sgrad) :=
        le_mul_of_one_le_left hBterm_nonneg h1n
      have hpoint_real :
          lam * (∑ i : Fin n, psiTilde u (z i)) ^ 2 + (1 - lam) * Sgrad
            ≤ (n : ℝ) * ∑ i : Fin n, sfun (z i) := by
        rw [hsum_sfun]
        calc
          lam * (∑ i : Fin n, psiTilde u (z i)) ^ 2 + (1 - lam) * Sgrad
              ≤ (n : ℝ) * (lam * Ssq) + (n : ℝ) * ((1 - lam) * Sgrad) :=
                add_le_add hA hB
          _ = (n : ℝ) * (lam * Ssq + (1 - lam) * Sgrad) := by ring
      calc
        ENNReal.ofReal
            (lam * (Psi u z) ^ 2 +
             (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (V u z i a) ^ 2)
            = ENNReal.ofReal
                (lam * (∑ i : Fin n, psiTilde u (z i)) ^ 2 +
                 (1 - lam) * Sgrad) := by
              rw [hPsi_z, hV_sum]
        _ ≤ ENNReal.ofReal ((n : ℝ) * ∑ i : Fin n, sfun (z i)) :=
              ENNReal.ofReal_le_ofReal hpoint_real
        _ = ENNReal.ofReal (n : ℝ) * ∑ i : Fin n, gfun (z i) := by
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg n),
                ENNReal.ofReal_sum_of_nonneg (fun i _ => hs_nonneg i)]
    have hcomp_meas : ∀ i : Fin n,
        Measurable (fun z : Fin n → DataSpace d => gfun (z i)) := by
      intro i
      exact hg_meas.comp (measurable_pi_apply i)
    have hsum_meas_z : Measurable
        (fun z : Fin n → DataSpace d => ∑ i : Fin n, gfun (z i)) :=
      Finset.measurable_sum Finset.univ (fun i _ => hcomp_meas i)
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsquare : (h u) ^ 2 = ((n : ℝ) * (n : ℝ)) * Ereal u := by
      dsimp [h]
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      ring
    have hRHS : ENNReal.ofReal ((h u) ^ 2) =
        (ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (n : ℝ)) * E0 u := by
      calc
        ENNReal.ofReal ((h u) ^ 2)
            = ENNReal.ofReal (((n : ℝ) * (n : ℝ)) * Ereal u) := by rw [hsquare]
        _ = ENNReal.ofReal ((n : ℝ) * (n : ℝ)) * ENNReal.ofReal (Ereal u) :=
              ENNReal.ofReal_mul (mul_nonneg hn0 hn0)
        _ = (ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (n : ℝ)) * E0 u := by
              rw [ENNReal.ofReal_mul hn0, ENNReal.ofReal_toReal (ne_of_lt hElt_u)]
    calc
      ∫⁻ z, ENNReal.ofReal
          (lam * (Psi u z) ^ 2 +
           (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (V u z i a) ^ 2) ∂(nu u)
          ≤ ∫⁻ z, ENNReal.ofReal (n : ℝ) * ∑ i : Fin n, gfun (z i) ∂(nu u) :=
            MeasureTheory.lintegral_mono_ae hpoint_ae
      _ = ENNReal.ofReal (n : ℝ) *
            ∫⁻ z, ∑ i : Fin n, gfun (z i) ∂(nu u) := by
            rw [MeasureTheory.lintegral_const_mul (ENNReal.ofReal (n : ℝ)) hsum_meas_z]
      _ = ENNReal.ofReal (n : ℝ) *
            ∑ i : Fin n, ∫⁻ z, gfun (z i) ∂(nu u) := by
            congr 1
            exact MeasureTheory.lintegral_finset_sum Finset.univ
              (fun i _ => hcomp_meas i)
      _ = ENNReal.ofReal (n : ℝ) * ∑ i : Fin n, ∫⁻ x, gfun x ∂(mu u) := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact MeasureTheory.MeasurePreserving.lintegral_comp (hmp_eval i) hg_meas
      _ = ENNReal.ofReal (n : ℝ) * ∑ i : Fin n, E0 u := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact hE_u
      _ = ENNReal.ofReal (n : ℝ) * ((n : ENNReal) * E0 u) := by
            congr 1
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (n : ℝ)) * E0 u := by
            have hCast : (n : ENNReal) = ENNReal.ofReal (n : ℝ) := by simp
            rw [hCast, ← mul_assoc]
      _ = ENNReal.ofReal ((h u) ^ 2) := hRHS.symm
  have hν : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsFiniteMeasure (nu u) := by
    intro u hu
    haveI : IsProbabilityMeasure (mu u) := (hmu u hu).1
    haveI : IsProbabilityMeasure (nu u) := by
      rw [hnu u hu]
      infer_instance
    infer_instance
  have hcomp := reparameterized_competitor_energy_bound_cc499448
    (d := d) (n := n) hn lam hlam0 hlam1 nu hν Psi V hweak htangent h hh_nonneg
    hh_meas.aestronglyMeasurable hh_sq hh_bound
  refine ⟨h, hh_meas, hh_L2, ?_⟩
  intro s t hs hst ht
  dsimp only
  have hcomp_st := hcomp s t hs hst ht
  have hfin := lt_of_le_of_lt hcomp_st.1 ENNReal.ofReal_lt_top
  refine ⟨hfin, ?_⟩
  let H : ℝ := ∫ u in s..t, h u
  have hH_nonneg : 0 ≤ H :=
    intervalIntegral.integral_nonneg hst (fun u hu =>
      hh_nonneg u ⟨le_trans hs hu.1, le_trans hu.2 ht⟩)
  have hto := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp_st.1).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg H))
  refine (Real.sqrt_le_sqrt hto).trans_eq ?_
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hH_nonneg]
  /- @proof-region region.target-node.session.a64adc004ad26dc8 end -/

end Statlib.Imported

