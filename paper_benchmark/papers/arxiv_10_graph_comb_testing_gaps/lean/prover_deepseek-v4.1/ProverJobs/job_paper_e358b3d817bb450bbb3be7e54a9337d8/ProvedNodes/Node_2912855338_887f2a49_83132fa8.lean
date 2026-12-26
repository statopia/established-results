import Lean
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Vocabulary
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Base
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.ProvedNodes.Node_1341811498_c8c9e64c_57796036
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.ProvedNodes.Node_3818024833_a1df48c0_e67362fe
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_paper_e358b3d817bb450bbb3be7e54a9337d8


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem second_moment_pointwise_exp_bound_887f2a49 : ∀ (m k : ℕ) (μ : ℝ) (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m),
    secondMoment m k μ ≤
      ENNReal.ofReal
        (Real.exp ((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) *
          (Real.exp ((k : ℝ) * μ ^ 2) - 1))) := by
  /- @proof-region region.target-node.session.53238416530c1a4f begin -/
  intro m k μ hm hk hkm
  classical
  let ν : Measure (Set (Edge m)) :=
    (Fintype.card (Equiv.Perm (Fin m)) : ENNReal)⁻¹ •
      ∑ π : Equiv.Perm (Fin m), Measure.dirac (cliqueEdges m k π)
  have hν : IsProbabilityMeasure ν := by
    constructor
    have hcard : (Fintype.card (Equiv.Perm (Fin m)) : ENNReal) ≠ 0 := by simp
    have hcard_top : (Fintype.card (Equiv.Perm (Fin m)) : ENNReal) ≠ ⊤ := by simp
    simp only [ν, Measure.smul_apply, Measure.finset_sum_apply, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Measure.dirac_apply, Set.indicator_univ,
      Pi.one_apply, mul_one]
    rw [smul_eq_mul, ENNReal.inv_mul_cancel hcard hcard_top]
  have hP : ∀ s : Set (Edge m → ℝ), MeasurableSet s →
      mixtureMeasure m k μ s =
        ∫⁻ S, (Measure.pi (fun e : Edge m => by
          classical
          exact if e ∈ S then gaussianReal μ (1 : NNReal)
            else gaussianReal 0 (1 : NNReal))) s ∂ν := by
    intro s hs
    simp only [mixtureMeasure, ν, Measure.smul_apply, Measure.finset_sum_apply,
      lintegral_smul_measure, lintegral_finset_sum_measure, lintegral_dirac,
      smul_eq_mul, conditionalMeasure]
  have hcoord : ∀ a : ℝ, gaussianReal a (1 : NNReal) ≪ gaussianReal 0 (1 : NNReal) := by
    intro a
    exact (gaussianReal_absolutelyContinuous a (by norm_num : (1 : NNReal) ≠ 0)).trans
      (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0))
  have hac : mixtureMeasure m k μ ≪ nullMeasure m := by
    have hsumac : ∀ π : Equiv.Perm (Fin m),
        conditionalMeasure m k μ π ≪ nullMeasure m := by
      intro π
      let A : Set (Edge m) := cliqueEdges m k π
      let μe : Edge m → Measure ℝ := fun e =>
        if e ∈ A then gaussianReal μ (1 : NNReal) else gaussianReal 0 (1 : NNReal)
      let ρe : Edge m → Measure ℝ := fun _ => gaussianReal 0 (1 : NNReal)
      have hμe_ac : ∀ e : Edge m, μe e ≪ ρe e := by
        intro e
        by_cases he : e ∈ A
        · simp [μe, he]
          exact hcoord μ
        · simp [μe, ρe, he]
          intro s hs
          exact hs
      have hμe_sigma : ∀ e : Edge m, SigmaFinite (μe e) := by
        intro e
        by_cases he : e ∈ A
        · simp [μe, he]
          infer_instance
        · simp [μe, ρe, he]
          infer_instance
      have hρe_sigma : ∀ e : Edge m, SigmaFinite (ρe e) := fun _ => inferInstance
      have hρe_prob : ∀ e : Edge m, IsProbabilityMeasure (ρe e) := fun _ => inferInstance
      have hpi_fin_ac : ∀ (n : ℕ) (a : Fin n → Measure ℝ),
          (∀ i : Fin n, SigmaFinite (a i)) →
          (∀ i : Fin n, a i ≪ gaussianReal 0 (1 : NNReal)) →
          Measure.pi a ≪ Measure.pi (fun _ : Fin n => gaussianReal 0 (1 : NNReal)) := by
        intro n
        induction n with
        | zero =>
            intro a hsf ha
            have hEq : Measure.pi a =
                Measure.pi (fun _ : Fin 0 => gaussianReal 0 (1 : NNReal)) := by
              haveI := hsf
              apply Measure.pi_eq
              intro s hs
              rw [Measure.pi_pi]
              simp
            rw [hEq]
        | succ n ih =>
            intro a hsf ha
            haveI := hsf
            let atail : Fin n → Measure ℝ := fun j => a j.succ
            have htail : Measure.pi atail ≪
                Measure.pi (fun _ : Fin n => gaussianReal 0 (1 : NNReal)) := by
              exact ih atail (fun j => hsf j.succ) (fun j => ha j.succ)
            have hprod := (ha 0).prod htail
            let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))
            have hmap_a : Measure.map (e : (Fin (n + 1) → ℝ) → (ℝ × (Fin n → ℝ))) (Measure.pi a) =
                (a 0).prod (Measure.pi atail) := by
              exact (measurePreserving_piFinSuccAbove a 0).map_eq
            have hmap_b : Measure.map (e : (Fin (n + 1) → ℝ) → (ℝ × (Fin n → ℝ)))
                (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 (1 : NNReal))) =
                (gaussianReal 0 (1 : NNReal)).prod
                  (Measure.pi (fun _ : Fin n => gaussianReal 0 (1 : NNReal))) := by
              exact (measurePreserving_piFinSuccAbove
                (fun _ : Fin (n + 1) => gaussianReal 0 (1 : NNReal)) 0).map_eq
            have hback := hprod.map e.symm.measurable
            rw [← hmap_a, ← hmap_b] at hback
            simpa [Measure.map_map, e.symm_comp_self] using hback
      let eidx : Edge m ≃ Fin (Fintype.card (Edge m)) := Fintype.equivFin (Edge m)
      let μfin : Fin (Fintype.card (Edge m)) → Measure ℝ := fun i => μe (eidx.symm i)
      have hμfin_ac : ∀ i, μfin i ≪ gaussianReal 0 (1 : NNReal) := by
        intro i
        simpa [μfin] using hμe_ac (eidx.symm i)
      have hfin : Measure.pi μfin ≪
          Measure.pi (fun _ : Fin (Fintype.card (Edge m)) => gaussianReal 0 (1 : NNReal)) :=
        hpi_fin_ac _ μfin (fun i => hμe_sigma (eidx.symm i)) hμfin_ac
      let efun := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card (Edge m)) => ℝ) eidx
      have hmap_mu : Measure.map (efun : (Edge m → ℝ) → (Fin (Fintype.card (Edge m)) → ℝ))
          (Measure.pi μe) = Measure.pi μfin := by
        simpa [μfin, efun] using
          (Measure.pi_map_piCongrLeft eidx μfin)
      have hmap_rho : Measure.map (efun : (Edge m → ℝ) → (Fin (Fintype.card (Edge m)) → ℝ))
          (Measure.pi ρe) =
          Measure.pi (fun _ : Fin (Fintype.card (Edge m)) => gaussianReal 0 (1 : NNReal)) := by
        simpa [ρe, efun] using
          (Measure.pi_map_piCongrLeft eidx
            (fun _ : Fin (Fintype.card (Edge m)) => gaussianReal 0 (1 : NNReal)))
      have hback := hfin.map efun.symm.measurable
      rw [← hmap_mu, ← hmap_rho] at hback
      have hpi_ac : Measure.pi μe ≪ Measure.pi ρe := by
        simpa [Measure.map_map, efun.symm_comp_self] using hback
      simpa [conditionalMeasure, nullMeasure, μe, ρe, A] using hpi_ac
    have hsum : (∑ π : Equiv.Perm (Fin m), conditionalMeasure m k μ π) ≪ nullMeasure m := by
      intro s hs
      rw [Measure.finset_sum_apply]
      exact Finset.sum_eq_zero (fun π _ => hsumac π hs)
    intro s hs
    rw [mixtureMeasure, Measure.smul_apply]
    have hs0 := hsum hs
    simp [hs0]
  have hrep := ext_proposition_1_overlap_representation_of_the_6515c10a
    m hm μ ν hν (mixtureMeasure m k μ) hP hac
  have hsecond :
      secondMoment m k μ =
        ∫⁻ S, ∫⁻ S',
          ENNReal.ofReal (Real.exp (μ ^ 2 * (S ∩ S').ncard)) ∂ν ∂ν := by
    simpa [secondMoment, likelihoodRatio, nullMeasure] using hrep
  rw [hsecond]
  let Nn : ℕ := Fintype.card (Equiv.Perm (Fin m))
  have hNfac : Nn = Nat.factorial m := by
    dsimp [Nn]
    rw [Fintype.card_perm, Fintype.card_fin]
  have hNpos : 0 < Nn := by
    rw [hNfac]
    exact Nat.factorial_pos m
  have hNposR : (0 : ℝ) < (Nn : ℝ) := by exact_mod_cast hNpos
  have hint :
      (∫⁻ S, ∫⁻ S',
          ENNReal.ofReal (Real.exp (μ ^ 2 * (S ∩ S').ncard)) ∂ν ∂ν)
        = (Nn : ENNReal)⁻¹ *
            ∑ π : Equiv.Perm (Fin m),
              ((Nn : ENNReal)⁻¹ *
                ∑ π' : Equiv.Perm (Fin m),
                  ENNReal.ofReal
                    (Real.exp (μ ^ 2 *
                      ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard)))) := by
    simp only [ν, Nn, lintegral_smul_measure, lintegral_finset_sum_measure,
      lintegral_dirac, smul_eq_mul]
  have hpull :
      (Nn : ENNReal)⁻¹ *
            ∑ π : Equiv.Perm (Fin m),
              ((Nn : ENNReal)⁻¹ *
                ∑ π' : Equiv.Perm (Fin m),
                  ENNReal.ofReal
                    (Real.exp (μ ^ 2 *
                      ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard))))
        = (Nn : ENNReal)⁻¹ * (Nn : ENNReal)⁻¹ *
            ∑ π : Equiv.Perm (Fin m),
              ∑ π' : Equiv.Perm (Fin m),
                ENNReal.ofReal
                  (Real.exp (μ ^ 2 *
                    ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard))) := by
    rw [← Finset.mul_sum]
    rw [← mul_assoc]
  have hsumE :
      (∑ π : Equiv.Perm (Fin m),
              ∑ π' : Equiv.Perm (Fin m),
                ENNReal.ofReal
                  (Real.exp (μ ^ 2 *
                    ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard))))
        = ENNReal.ofReal
            (∑ π : Equiv.Perm (Fin m),
              ∑ π' : Equiv.Perm (Fin m),
                Real.exp (μ ^ 2 *
                  ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard))) := by
    have hinner : ∀ π : Equiv.Perm (Fin m),
        (∑ π' : Equiv.Perm (Fin m),
          ENNReal.ofReal
            (Real.exp (μ ^ 2 *
              ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard))))
        = ENNReal.ofReal
            (∑ π' : Equiv.Perm (Fin m),
              Real.exp (μ ^ 2 *
                ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard))) := by
      intro π
      exact (ENNReal.ofReal_sum_of_nonneg (fun π' _ => (Real.exp_pos _).le)).symm
    simp_rw [hinner]
    exact (ENNReal.ofReal_sum_of_nonneg
      (fun π _ => Finset.sum_nonneg (fun π' _ => (Real.exp_pos _).le))).symm
  have hc : (Nn : ENNReal)⁻¹ = ENNReal.ofReal ((Nn : ℝ)⁻¹) := by
    have hcast : (Nn : ENNReal) = ENNReal.ofReal (Nn : ℝ) := by simp
    rw [hcast, ← ENNReal.ofReal_inv_of_pos hNposR]
  have hcc :
      (Nn : ENNReal)⁻¹ * (Nn : ENNReal)⁻¹ =
        ENNReal.ofReal (1 / ((Nat.factorial m : ℝ) ^ 2)) := by
    rw [hc]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hNposR.le)]
    congr 1
    rw [hNfac]
    have hfac : (Nat.factorial m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos m).ne'
    field_simp [hfac]
  have havgE :
      (∫⁻ S, ∫⁻ S',
          ENNReal.ofReal (Real.exp (μ ^ 2 * (S ∩ S').ncard)) ∂ν ∂ν)
        = ENNReal.ofReal
            ((1 / ((Nat.factorial m : ℝ) ^ 2)) *
              ∑ π : Equiv.Perm (Fin m),
                ∑ π' : Equiv.Perm (Fin m),
                  Real.exp (μ ^ 2 *
                    ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard))) := by
    rw [hint, hpull, hcc, hsumE]
    exact (ENNReal.ofReal_mul (by positivity)).symm
  rw [havgE]
  rw [permutation_double_average_hypergeom_identity_c8c9e64c m k hm hk hkm μ]
  apply ENNReal.ofReal_le_ofReal
  by_cases hk2 : 2 ≤ k
  · simpa [Nat.cast_mul] using
      hypergeom_exp_binom_bound_a1df48c0 k m μ hk2 hkm
  · have hk1 : k = 1 := by omega
    subst k
    have hmax : max 0 (2 * 1 - m) = 0 := by omega
    have hH :
        (∑ h ∈ Finset.Icc (max 0 (2 * 1 - m)) 1,
          (((Nat.choose 1 h : ℝ) * (Nat.choose (m - 1) (1 - h) : ℝ)) /
            (Nat.choose m 1 : ℝ)) *
          Real.exp (μ ^ 2 * ((h : ℝ) * ((h : ℝ) - 1) / 2))) = 1 := by
      rw [hmax]
      have hset : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
      rw [hset]
      have hm1 : (1 : ℕ) ≤ m := by omega
      norm_num [Finset.sum_insert, Nat.choose_one_right, Nat.cast_sub hm1,
        Nat.cast_one]
      have hmpos : (0 : ℕ) < m := by omega
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
      field_simp [hm0]
      ring
    rw [hH]
    apply Real.one_le_exp
    have hmu2 : 0 ≤ μ ^ 2 := sq_nonneg μ
    have hexp : 1 ≤ Real.exp (((1 : ℕ) : ℝ) * μ ^ 2) := by
      simpa using Real.one_le_exp hmu2
    have hcoef : 0 ≤ ((1 : ℕ) : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) := by positivity
    exact mul_nonneg hcoef (sub_nonneg.mpr hexp)
  /- @proof-region region.target-node.session.53238416530c1a4f end -/

end Statlib.Imported

