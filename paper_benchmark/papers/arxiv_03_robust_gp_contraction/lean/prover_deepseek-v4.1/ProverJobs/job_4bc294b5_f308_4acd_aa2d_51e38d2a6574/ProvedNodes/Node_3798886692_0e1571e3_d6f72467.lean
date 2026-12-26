import Lean
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Vocabulary
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Base
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.ProvedNodes.Node_623759189_a65d177b_3d454785

namespace PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem clean_numerator_renyi_tensorization_0e1571e3 : ∀ (d : ℕ) (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set ((Fin d → ℝ) → ℝ))
    (hF : ∀ f ∈ F, Continuous f)
    (prior : Measure ↥F) [IsProbabilityMeasure prior]
    (f0 : ↥F)
    (n : ℕ) (hn : 1 ≤ n)
    (J : Finset (Fin n))
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (S : Set ↥F) (hS : MeasurableSet S),
    (∫ data : SampleSpace d n,
      (∫ f in S,
        Real.exp
          ((lam / (2 * sigma ^ 2)) *
            ∑ i ∈ (Finset.univ \ J),
              ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)
                - (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)))
        ∂prior)
      ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n))
    =
    ∫ f in S,
      Real.exp
        (-(1 - lam) * ((n - J.card : ℕ) : ℝ) *
          renyiDivergence lam
            (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
            (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma))
      ∂prior := by
  /- @proof-region region.target-node.session.8d77db450b7f3b41 begin -/
  classical
  intro d P_X _ sigma hsigma F hF prior _ f0 n hn J lam hlam_pos hlam_lt S hS
  have hf0_cont : Continuous (f0 : (Fin d → ℝ) → ℝ) := hF f0.1 f0.2
  have hobs_cont : Continuous
      (fun p : (Fin d → ℝ) × ℝ =>
        (p.1, (f0 : (Fin d → ℝ) → ℝ) p.1 + sigma * p.2)) := by
    exact continuous_fst.prodMk
      ((hf0_cont.comp continuous_fst).add (continuous_const.mul continuous_snd))
  haveI : IsProbabilityMeasure
      (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) := by
    unfold observationLaw
    exact MeasureTheory.Measure.isProbabilityMeasure_map hobs_cont.measurable.aemeasurable
  haveI : IsProbabilityMeasure
      (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
    unfold cleanSampleLaw
    infer_instance
  let w : SampleSpace d n → ↥F → ℝ := fun data f =>
    Real.exp
      ((lam / (2 * sigma ^ 2)) *
        ∑ i ∈ (Finset.univ \ J),
          ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)
            - (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)))
  let r : ↥F → ℝ := fun f =>
    Real.exp
      (-(1 - lam) * ((n - J.card : ℕ) : ℝ) *
        renyiDivergence lam
          (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
          (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma))
  have hE_cont : ∀ f : ↥F, Continuous
      (fun data : SampleSpace d n =>
        (lam / (2 * sigma ^ 2)) *
          ∑ i ∈ (Finset.univ \ J),
            ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)
              - (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2))) := by
    intro f
    have hf_cont : Continuous (f : (Fin d → ℝ) → ℝ) := hF f.1 f.2
    have hterm : ∀ i : Fin n, Continuous
        (fun data : SampleSpace d n =>
          ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)
            - (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2))) := by
      intro i
      have hdata_i : Continuous (fun data : SampleSpace d n => data i) :=
        continuous_apply i
      have hx : Continuous (fun data : SampleSpace d n => (data i).1) :=
        continuous_fst.comp hdata_i
      have hy : Continuous (fun data : SampleSpace d n => (data i).2) :=
        continuous_snd.comp hdata_i
      have hf0x : Continuous
          (fun data : SampleSpace d n => (f0 : (Fin d → ℝ) → ℝ) (data i).1) :=
        hf0_cont.comp hx
      have hfx : Continuous
          (fun data : SampleSpace d n => (f : (Fin d → ℝ) → ℝ) (data i).1) :=
        hf_cont.comp hx
      exact ((hf0x.sub hy).pow 2).sub ((hfx.sub hy).pow 2)
    have hsum : Continuous
        (fun data : SampleSpace d n =>
          ∑ i ∈ (Finset.univ \ J),
            ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)
              - (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2))) := by
      classical
      induction (Finset.univ \ J) using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous fun _ : SampleSpace d n => (0 : ℝ))
      | insert a s ha ih =>
          simpa only [Finset.sum_insert ha] using (hterm a).add ih
    exact continuous_const.mul hsum
  have hE_meas : ∀ data : SampleSpace d n, Measurable
      (fun f : ↥F =>
        (lam / (2 * sigma ^ 2)) *
          ∑ i ∈ (Finset.univ \ J),
            ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)
              - (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2))) := by
    intro data
    have heval : ∀ x : Fin d → ℝ, Measurable
        (fun f : ↥F => (f : (Fin d → ℝ) → ℝ) x) := by
      intro x
      exact (measurable_pi_apply x).comp measurable_subtype_coe
    have hterm : ∀ i ∈ (Finset.univ \ J), Measurable
        (fun f : ↥F =>
          ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)
            - (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2))) := by
      intro i _
      have hfi : Measurable
          (fun f : ↥F => (f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) :=
        (heval (data i).1).sub measurable_const
      have hfisq : Measurable
          (fun f : ↥F => ((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2) := by
        simpa [sq] using hfi.mul hfi
      have hcisq : Measurable
          (fun _ : ↥F => (((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)) :=
        measurable_const
      exact hcisq.sub hfisq
    have hsum := Finset.measurable_sum (Finset.univ \ J) hterm
    exact measurable_const.mul hsum
  have hE_joint : Measurable
      (Function.uncurry
        (fun data : SampleSpace d n => fun f : ↥F =>
          (lam / (2 * sigma ^ 2)) *
            ∑ i ∈ (Finset.univ \ J),
              ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)
                - (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)))) :=
    measurable_uncurry_of_continuous_of_measurable hE_cont hE_meas
  have hmeas_w : Measurable (Function.uncurry w) := by
    have := Real.continuous_exp.measurable.comp hE_joint
    simpa [w, Function.uncurry] using this
  let κ₀ := observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma
  haveI : IsProbabilityMeasure κ₀ := by
    dsimp [κ₀]
    infer_instance
  have hpi_family : ∀ (m : ℕ)
      (g : Fin m → ((Fin d → ℝ) × ℝ) → ENNReal),
      (∀ i, Measurable (g i)) →
      ∫⁻ data : Fin m → ((Fin d → ℝ) × ℝ),
        ∏ i : Fin m, g i (data i) ∂(Measure.pi (fun _ : Fin m => κ₀))
      = ∏ i : Fin m, ∫⁻ p, g i p ∂κ₀ := by
    intro m
    induction m with
    | zero =>
        intro g _
        simp
    | succ m ih =>
        intro g hg
        let O := (Fin d → ℝ) × ℝ
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => O) 0
        let hp := MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) => κ₀) 0
        let H : (Fin (m + 1) → O) → ENNReal :=
          fun data => ∏ i : Fin (m + 1), g i (data i)
        have hchange : ∫⁻ data : Fin (m + 1) → O, H data
              ∂(Measure.pi (fun _ : Fin (m + 1) => κ₀))
            = ∫⁻ z : O × (Fin m → O), H (e.symm z)
              ∂(κ₀.prod (Measure.pi (fun _ : Fin m => κ₀))) := by
          have h := hp.lintegral_map_equiv
            (fun z : O × (Fin m → O) => H (e.symm z)) e
          simpa [Function.comp_def, e.symm_apply_apply] using h.symm
        have hcomp : (fun z : O × (Fin m → O) => H (e.symm z))
            = fun z => g 0 z.1 * ∏ j : Fin m, g j.succ (z.2 j) := by
          funext z
          simp [H, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
            Fin.insertNth_apply_succAbove, Fin.prod_univ_succ]
        have htail_meas : Measurable
            (fun tail : Fin m → O => ∏ j : Fin m, g j.succ (tail j)) := by
          exact Finset.measurable_prod Finset.univ (fun j _ =>
            (hg j.succ).comp (measurable_pi_apply j))
        have hprod_meas : Measurable
            (fun z : O × (Fin m → O) =>
              g 0 z.1 * ∏ j : Fin m, g j.succ (z.2 j)) := by
          exact ((hg 0).comp measurable_fst).mul (htail_meas.comp measurable_snd)
        calc
          ∫⁻ data : Fin (m + 1) → O, (∏ i : Fin (m + 1), g i (data i))
              ∂(Measure.pi (fun _ : Fin (m + 1) => κ₀))
              = ∫⁻ z : O × (Fin m → O), H (e.symm z)
                  ∂(κ₀.prod (Measure.pi (fun _ : Fin m => κ₀))) := hchange
          _ = ∫⁻ z : O × (Fin m → O),
                (g 0 z.1 * ∏ j : Fin m, g j.succ (z.2 j))
                  ∂(κ₀.prod (Measure.pi (fun _ : Fin m => κ₀))) := by
                rw [hcomp]
          _ = ∫⁻ x : O, ∫⁻ tail : Fin m → O,
                (g 0 x * ∏ j : Fin m, g j.succ (tail j))
                  ∂(Measure.pi (fun _ : Fin m => κ₀)) ∂κ₀ := by
                exact MeasureTheory.lintegral_prod _ hprod_meas.aemeasurable
          _ = ∫⁻ x : O,
                (g 0 x * ∫⁻ tail : Fin m → O,
                  (∏ j : Fin m, g j.succ (tail j))
                  ∂(Measure.pi (fun _ : Fin m => κ₀))) ∂κ₀ := by
                apply MeasureTheory.lintegral_congr
                intro x
                exact MeasureTheory.lintegral_const_mul (g 0 x) htail_meas
          _ = (∫⁻ x : O, g 0 x ∂κ₀) *
                (∫⁻ tail : Fin m → O,
                  (∏ j : Fin m, g j.succ (tail j))
                  ∂(Measure.pi (fun _ : Fin m => κ₀))) := by
                exact MeasureTheory.lintegral_mul_const _ (hg 0)
          _ = (∫⁻ x : O, g 0 x ∂κ₀) *
                (∏ j : Fin m, ∫⁻ p, g j.succ p ∂κ₀) := by
                rw [ih (fun j => g j.succ) (fun j => hg j.succ)]
          _ = ∏ i : Fin (m + 1), ∫⁻ p, g i p ∂κ₀ := by
                rw [Fin.prod_univ_succ]
  have hlfixed : ∀ f : ↥F,
      ∫⁻ data : SampleSpace d n, ENNReal.ofReal (w data f)
        ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)
      = ENNReal.ofReal (r f) := by
    intro f
    let O := (Fin d → ℝ) × ℝ
    let φ : O → ENNReal := fun p =>
      ENNReal.ofReal
        (Real.exp
          ((lam / (2 * sigma ^ 2)) *
            ((((f0 : (Fin d → ℝ) → ℝ) p.1 - p.2) ^ 2)
              - (((f : (Fin d → ℝ) → ℝ) p.1 - p.2) ^ 2))))
    have hf_cont : Continuous (f : (Fin d → ℝ) → ℝ) := hF f.1 f.2
    have hφ_exp_meas : Measurable
        (fun p : O =>
          (lam / (2 * sigma ^ 2)) *
            ((((f0 : (Fin d → ℝ) → ℝ) p.1 - p.2) ^ 2)
              - (((f : (Fin d → ℝ) → ℝ) p.1 - p.2) ^ 2))) := by
      have hf0O : Continuous
          (fun p : O => (f0 : (Fin d → ℝ) → ℝ) p.1) :=
        hf0_cont.comp continuous_fst
      have hfO : Continuous
          (fun p : O => (f : (Fin d → ℝ) → ℝ) p.1) :=
        hf_cont.comp continuous_fst
      exact (continuous_const.mul
        (((hf0O.sub continuous_snd).pow 2).sub
          ((hfO.sub continuous_snd).pow 2))).measurable
    have hφ_meas : Measurable φ := by
      exact ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp hφ_exp_meas)
    let u : O → ℝ := fun p =>
      ((Measure.rnDeriv
        (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
        (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) p).toReal) ^ lam
    have hdep := one_coordinate_gaussian_likelihood_a65d177b d P_X sigma hsigma
      (f0 : (Fin d → ℝ) → ℝ) (f : (Fin d → ℝ) → ℝ) hf0_cont hf_cont
      lam hlam_pos hlam_lt
    rcases hdep with ⟨_, hae, hint_u, _, _, hEq_u⟩
    have hae_e : (fun p : O => ENNReal.ofReal (u p)) =ᵐ[κ₀] φ := by
      filter_upwards [hae] with p hp
      have hpow :
          (Real.exp
              (((p.2 - (f0 : (Fin d → ℝ) → ℝ) p.1) ^ 2
                - (p.2 - (f : (Fin d → ℝ) → ℝ) p.1) ^ 2) /
                  (2 * sigma ^ 2))) ^ lam
            = Real.exp
                ((lam / (2 * sigma ^ 2)) *
                  ((((f0 : (Fin d → ℝ) → ℝ) p.1 - p.2) ^ 2)
                    - (((f : (Fin d → ℝ) → ℝ) p.1 - p.2) ^ 2))) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1
        ring
      simp only [φ, u]
      rw [hp, hpow]
    have hφ_int :
        ∫⁻ p : O, φ p ∂κ₀
          = ENNReal.ofReal
              (Real.exp
                (-(1 - lam) *
                  renyiDivergence lam
                    (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma) κ₀)) := by
      have hphi_eq_u : ∫⁻ p : O, φ p ∂κ₀
          = ∫⁻ p : O, ENNReal.ofReal (u p) ∂κ₀ :=
        (MeasureTheory.lintegral_congr_ae hae_e).symm
      have hu_nonneg : 0 ≤ᶠ[ae κ₀] u :=
        Eventually.of_forall (fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg lam)
      have h_ofReal_u : ENNReal.ofReal (∫ p : O, u p ∂κ₀)
          = ∫⁻ p : O, ENNReal.ofReal (u p) ∂κ₀ :=
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_u hu_nonneg
      rw [hphi_eq_u, ← h_ofReal_u, hEq_u]
    have hw_prod : ∀ data : SampleSpace d n,
        ENNReal.ofReal (w data f)
          = ∏ i ∈ (Finset.univ \ J), φ (data i) := by
      intro data
      have hexp : w data f
          = ∏ i ∈ (Finset.univ \ J),
              Real.exp
                ((lam / (2 * sigma ^ 2)) *
                  ((((f0 : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2)
                    - (((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2))) := by
        simp only [w]
        rw [Finset.mul_sum, Real.exp_sum]
      rw [hexp]
      exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)
    let g : Fin n → O → ENNReal :=
      fun i p => if i ∈ (Finset.univ \ J) then φ p else 1
    have hg : ∀ i : Fin n, Measurable (g i) := by
      intro i
      by_cases hi : i ∈ (Finset.univ \ J)
      · simp only [g, if_pos hi]
        exact hφ_meas
      · simp only [g, if_neg hi]
        exact measurable_const
    have hw_g : ∀ data : SampleSpace d n,
        ENNReal.ofReal (w data f) = ∏ i : Fin n, g i (data i) := by
      intro data
      rw [hw_prod data]
      simp only [g]
      rw [← Finset.prod_filter (s := Finset.univ)
        (p := fun i : Fin n => i ∈ (Finset.univ \ J))
        (fun i => φ (data i))]
      have hfilter :
          Finset.univ.filter (fun i : Fin n => i ∈ (Finset.univ \ J))
            = Finset.univ \ J := by
        ext i
        simp
      rw [hfilter]
    have hsingle : ∀ i : Fin n,
        ∫⁻ p : O, g i p ∂κ₀
          = if i ∈ (Finset.univ \ J) then
              ∫⁻ p : O, φ p ∂κ₀
            else 1 := by
      intro i
      by_cases hi : i ∈ (Finset.univ \ J)
      · rw [if_pos hi]
        simp only [g, if_pos hi]
      · rw [if_neg hi]
        simp only [g, if_neg hi]
        rw [MeasureTheory.lintegral_const]
        simp
    have hcard : (Finset.univ \ J).card = n - J.card := by
      simp [Finset.card_sdiff]
    have h_int_eq :
        ∫⁻ data : SampleSpace d n, ENNReal.ofReal (w data f)
          ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)
          = (∫⁻ p : O, φ p ∂κ₀) ^ (Finset.univ \ J).card := by
      simp_rw [hw_g]
      simp only [cleanSampleLaw, κ₀]
      rw [hpi_family n g hg]
      have hprod_single : (∏ i : Fin n, ∫⁻ p : O, g i p ∂κ₀)
          = ∏ i : Fin n,
              (if i ∈ (Finset.univ \ J) then
                ∫⁻ p : O, φ p ∂κ₀
              else 1) :=
        Finset.prod_congr rfl (fun i _ => hsingle i)
      rw [hprod_single]
      rw [← Finset.prod_filter (s := Finset.univ)
        (p := fun i : Fin n => i ∈ (Finset.univ \ J))
        (fun _ => ∫⁻ p : O, φ p ∂κ₀)]
      have hfilter :
          Finset.univ.filter (fun i : Fin n => i ∈ (Finset.univ \ J))
            = Finset.univ \ J := by
        ext i
        simp
      rw [hfilter]
      exact Finset.prod_const _
    rw [h_int_eq, hφ_int]
    simp only [r]
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hcard]
    ring
  have hfixed : ∀ f : ↥F,
      ∫ data : SampleSpace d n, w data f
        ∂(cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) = r f := by
    intro f
    have hw_aesm : AEStronglyMeasurable (fun data : SampleSpace d n => w data f)
        (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
      have hpair : Measurable (fun data : SampleSpace d n => (data, f)) :=
        measurable_id.prodMk measurable_const
      exact (hmeas_w.comp hpair).aestronglyMeasurable
    have hw_nonneg_ae : 0 ≤ᶠ[ae (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)]
        fun data : SampleSpace d n => w data f :=
      Eventually.of_forall (fun _ => (Real.exp_pos _).le)
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hw_nonneg_ae hw_aesm,
      hlfixed f]
    exact ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hprod_int :
      Integrable (Function.uncurry w)
        ((cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n).prod
          (prior.restrict S)) := by
    let μ := cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n
    let ν := prior.restrict S
    have hr_le_one : ∀ f : ↥F, r f ≤ 1 := by
      intro f
      have hf_cont : Continuous (f : (Fin d → ℝ) → ℝ) := hF f.1 f.2
      have hdep := one_coordinate_gaussian_likelihood_a65d177b d P_X sigma hsigma
        (f0 : (Fin d → ℝ) → ℝ) (f : (Fin d → ℝ) → ℝ) hf0_cont hf_cont
        lam hlam_pos hlam_lt
      rcases hdep with ⟨_, _, _, _, hle_u, hEq_u⟩
      have hD_nonneg :
          0 ≤ renyiDivergence lam
            (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
            (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) := by
        have hExp_le_one :
            Real.exp
              (-(1 - lam) *
                renyiDivergence lam
                  (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
                  (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)) ≤ 1 := by
          rw [← hEq_u]
          exact hle_u
        have harg :
            -(1 - lam) *
              renyiDivergence lam
                (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
                (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) ≤ 0 :=
          Real.exp_le_one_iff.mp hExp_le_one
        have h1mlam : 0 < 1 - lam := by linarith
        by_contra hDneg
        push_neg at hDneg
        have hprod_neg :
            (1 - lam) *
              renyiDivergence lam
                (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
                (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) < 0 :=
          mul_neg_of_pos_of_neg h1mlam hDneg
        linarith
      simp only [r]
      apply Real.exp_le_one_iff.mpr
      have hk_nonneg : (0 : ℝ) ≤ ((n - J.card : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1mlam_nonneg : (0 : ℝ) ≤ 1 - lam := by linarith
      have hprod_nonneg :
          (0 : ℝ) ≤ (1 - lam) * ((n - J.card : ℕ) : ℝ) *
            renyiDivergence lam
              (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
              (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) :=
        mul_nonneg (mul_nonneg h1mlam_nonneg hk_nonneg) hD_nonneg
      linarith
    have hnorm_lin :
        ∫⁻ p : SampleSpace d n × ↥F,
          ENNReal.ofReal ‖Function.uncurry w p‖
          ∂(μ.prod ν)
          = ∫⁻ f : ↥F, ENNReal.ofReal (r f) ∂ν := by
      have hpoint : (fun p : SampleSpace d n × ↥F =>
          ENNReal.ofReal ‖Function.uncurry w p‖)
          = fun p => ENNReal.ofReal (w p.1 p.2) := by
        funext p
        change ENNReal.ofReal ‖w p.1 p.2‖ = ENNReal.ofReal (w p.1 p.2)
        rw [Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ w p.1 p.2 from (Real.exp_pos _).le)]
      rw [hpoint]
      have hw_enn_meas : Measurable
          (fun p : SampleSpace d n × ↥F => ENNReal.ofReal (w p.1 p.2)) :=
        ENNReal.measurable_ofReal.comp hmeas_w
      rw [MeasureTheory.lintegral_prod_symm _ hw_enn_meas.aemeasurable]
      apply MeasureTheory.lintegral_congr
      intro f
      exact hlfixed f
    have hlin_le_one :
        ∫⁻ p : SampleSpace d n × ↥F,
          ENNReal.ofReal ‖Function.uncurry w p‖
          ∂(μ.prod ν) ≤ 1 := by
      rw [hnorm_lin]
      calc
        (∫⁻ f : ↥F, ENNReal.ofReal (r f) ∂ν)
            ≤ ∫⁻ _f : ↥F, (1 : ENNReal) ∂ν := by
              apply MeasureTheory.lintegral_mono
              intro f
              exact ENNReal.ofReal_le_one.mpr (hr_le_one f)
        _ = ν Set.univ := by
              rw [MeasureTheory.lintegral_const]
              simp only [one_mul]
        _ = prior S := MeasureTheory.Measure.restrict_apply_univ S
        _ ≤ (1 : ENNReal) := by
              calc
                prior S ≤ prior Set.univ :=
                  MeasureTheory.measure_mono (Set.subset_univ S)
                _ = 1 := by simp
    refine ⟨hmeas_w.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_norm]
    exact lt_of_le_of_lt hlin_le_one ENNReal.one_lt_top
  have hswap := MeasureTheory.integral_integral_swap
    (μ := cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)
    (ν := prior.restrict S) hprod_int
  simp_rw [hfixed] at hswap
  exact hswap
  /- @proof-region region.target-node.session.8d77db450b7f3b41 end -/

end

end Statlib.Imported

