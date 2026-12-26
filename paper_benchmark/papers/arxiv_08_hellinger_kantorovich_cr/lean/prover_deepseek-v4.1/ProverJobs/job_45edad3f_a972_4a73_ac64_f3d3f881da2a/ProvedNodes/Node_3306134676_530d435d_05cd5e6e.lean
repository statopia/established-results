import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_112809501_4a1356de_182385b0
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1992305270_4ce3a243_4bc64c08
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3224926316_86570fa7_dbc8e2f3

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported
open Topology

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem variational_supremum_countable_family_530d435d : ∀ (d : ℕ) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (F : ℕ → DataSpace d → ℝ)
    (hA : ∀ m : ℕ, SmoothCompactSupport (F m))
    (hB : ∀ (μ : Measure (DataSpace d)), IsProbabilityMeasure μ →
      ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
        ∃ mseq : ℕ → ℕ,
          Tendsto (fun k : ℕ => ∫ x : DataSpace d, (F (mseq k) x - f x) ^ 2 ∂μ)
            atTop (𝓝 (0 : ℝ)) ∧
          Tendsto (fun k : ℕ => ∫ x : DataSpace d,
              gradSq (fun y : DataSpace d => F (mseq k) y - f y) x ∂μ)
            atTop (𝓝 (0 : ℝ)))
    (μ : Measure (DataSpace d)) (hμ : IsProbabilityMeasure μ)
    (hac : μ ≪ (volume : Measure (DataSpace d)))
    (g : DataSpace d → ℝ) (hg : LocallyLipschitz g)
    (hint : Integrable (fun x : DataSpace d =>
      lam * (g x) ^ 2 + (1 - lam) * gradSq g x) μ),
    let H : ℕ → ℝ := fun m =>
      lam * ∫ x : DataSpace d, (F m x) ^ 2 ∂μ +
        (1 - lam) * ∫ x : DataSpace d, gradSq (F m) x ∂μ
    let L : ℕ → ℝ := fun m =>
      (1 - lam) * ∫ x : DataSpace d, gradInner (F m) g x ∂μ +
        lam * ∫ x : DataSpace d, F m x * g x ∂μ
    ENNReal.ofReal (∫ x : DataSpace d,
        lam * (g x) ^ 2 + (1 - lam) * gradSq g x ∂μ) =
      ⨆ m : ℕ, (if H m = 0 then (0 : ENNReal) else ENNReal.ofReal (L m ^ 2 / H m)) := by
  /- @proof-region region.target-node.session.5fd06aa29eae8561 begin -/
  intro d lam hlam0 hlam1 F hA hB μ hμ hac g hg hint
  haveI : IsProbabilityMeasure μ := hμ
  dsimp only
  let H : (DataSpace d → ℝ) → ℝ := fun u =>
    lam * ∫ x : DataSpace d, (u x) ^ 2 ∂μ +
      (1 - lam) * ∫ x : DataSpace d, gradSq u x ∂μ
  let L : (DataSpace d → ℝ) → ℝ := fun u =>
    (1 - lam) * ∫ x : DataSpace d, gradInner u g x ∂μ +
      lam * ∫ x : DataSpace d, u x * g x ∂μ
  let E : ℝ := ∫ x : DataSpace d,
    lam * (g x) ^ 2 + (1 - lam) * gradSq g x ∂μ
  change ENNReal.ofReal E = ⨆ m : ℕ,
    (if H (F m) = 0 then (0 : ENNReal) else ENNReal.ofReal (L (F m) ^ 2 / H (F m)))
  have hE_nonneg : 0 ≤ E := by
    dsimp only [E]
    refine integral_nonneg (μ := μ) (fun x => ?_)
    have hgsq : 0 ≤ gradSq g x := by
      dsimp only [gradSq]
      positivity
    exact add_nonneg (mul_nonneg hlam0.le (sq_nonneg (g x)))
      (mul_nonneg (sub_nonneg.mpr hlam1) hgsq)
  have hae_diff : ∀ᵐ x : DataSpace d ∂μ, DifferentiableAt ℝ g x :=
    (locally_lipschitz_ae_differentiable_86570fa7 d μ hac g hg).2.2
  have smooth_lip : ∀ u : DataSpace d → ℝ, SmoothCompactSupport u → LocallyLipschitz u := by
    intro u hu
    exact (hu.1.of_le (by simp)).locallyLipschitz
  have smooth_energy : ∀ u : DataSpace d → ℝ, SmoothCompactSupport u →
      Integrable (fun x : DataSpace d =>
        lam * (u x) ^ 2 + (1 - lam) * gradSq u x) μ := by
    intro u hu
    have huc : Continuous u := hu.1.continuous
    obtain ⟨C0, hC0⟩ := huc.bounded_above_of_compact_support hu.2
    let C0' : ℝ := max C0 0
    have hC0' : ∀ x : DataSpace d, |u x| ≤ C0' := fun x =>
      (hC0 x).trans (le_max_left _ _)
    have hfc : Continuous (fderiv ℝ u) := hu.1.continuous_fderiv (by simp)
    have hpd : ∀ a : Fin d, Continuous (fun x : DataSpace d => pderiv u x a) := by
      intro a
      exact hfc.clm_apply continuous_const
    have hpd_cs : ∀ a : Fin d, HasCompactSupport (fun x : DataSpace d => pderiv u x a) := by
      intro a
      simpa [pderiv] using hu.2.fderiv_apply ℝ (Pi.single a (1 : ℝ))
    have hpd_bdd : ∀ a : Fin d, ∃ C : ℝ, ∀ x : DataSpace d, |pderiv u x a| ≤ C := by
      intro a
      exact (hpd a).bounded_above_of_compact_support (hpd_cs a)
    choose Cp_raw hCp_raw using hpd_bdd
    let Cp : Fin d → ℝ := fun a => max (Cp_raw a) 0
    have hCp : ∀ a : Fin d, ∀ x : DataSpace d, |pderiv u x a| ≤ Cp a := fun a x =>
      (hCp_raw a x).trans (le_max_left _ _)
    have hgsq_cont : Continuous (fun x : DataSpace d => gradSq u x) := by
      dsimp only [gradSq]
      exact continuous_finset_sum _ (fun a _ => (hpd a).pow 2)
    have h_cont : Continuous (fun x : DataSpace d =>
        lam * (u x) ^ 2 + (1 - lam) * gradSq u x) :=
      (continuous_const.mul (huc.pow 2)).add
        (continuous_const.mul hgsq_cont)
    let C : ℝ := lam * (C0' ^ 2) +
      (1 - lam) * ∑ a : Fin d, (Cp a) ^ 2
    refine Integrable.of_bound h_cont.aestronglyMeasurable C (Eventually.of_forall ?_)
    intro x
    have hgsq_nonneg : 0 ≤ gradSq u x := by
      dsimp only [gradSq]
      positivity
    have hfun_nonneg : 0 ≤ lam * (u x) ^ 2 + (1 - lam) * gradSq u x :=
      add_nonneg (mul_nonneg hlam0.le (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hlam1) hgsq_nonneg)
    rw [Real.norm_eq_abs, abs_of_nonneg hfun_nonneg]
    have hu2 : (u x) ^ 2 ≤ C0' ^ 2 := by
      have h0' : 0 ≤ C0' := le_max_right _ _
      exact (sq_le_sq.mpr (by simpa [abs_of_nonneg h0'] using hC0' x))
    have hg_bound : gradSq u x ≤ ∑ a : Fin d, (Cp a) ^ 2 := by
      dsimp only [gradSq]
      refine Finset.sum_le_sum (fun a _ => ?_)
      have h0 : 0 ≤ Cp a := le_max_right _ _
      exact (sq_le_sq.mpr (by simpa [abs_of_nonneg h0] using hCp a x))
    have hcoef1 : 0 ≤ lam := hlam0.le
    have hcoef2 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
    exact add_le_add (mul_le_mul_of_nonneg_left hu2 hcoef1)
      (mul_le_mul_of_nonneg_left hg_bound hcoef2)
  have hCS_gen : ∀ v : DataSpace d → ℝ, LocallyLipschitz v →
      Integrable (fun x : DataSpace d =>
        lam * (v x) ^ 2 + (1 - lam) * gradSq v x) μ →
      (L v) ^ 2 ≤ H v * E := by
    intro v hv hvint
    have hchild :=
      weighted_energy_cauchy_schwarz_4a1356de d lam hlam0 hlam1 μ hμ hac g v hg hv hint hvint
    dsimp only at hchild
    rcases hchild with ⟨_, _, hv2int, hg2int, hvgint, hgradint, hbound⟩
    have hH_eq : H v =
        ∫ x : DataSpace d, lam * (v x) ^ 2 + (1 - lam) * gradSq v x ∂μ := by
      by_cases hlam_one : lam = 1
      · simp [H, hlam_one]
      · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hlam_one
        have hvgradint : Integrable (fun x : DataSpace d => gradSq v x) μ :=
          (hgradint hlam_lt).1
        have hsplit : ∫ x : DataSpace d,
              lam * (v x) ^ 2 + (1 - lam) * gradSq v x ∂μ =
            (∫ x : DataSpace d, lam * (v x) ^ 2 ∂μ) +
              ∫ x : DataSpace d, (1 - lam) * gradSq v x ∂μ := by
          refine integral_add (hv2int.const_mul lam) (hvgradint.const_mul (1 - lam))
        rw [hsplit, integral_const_mul, integral_const_mul]
    have hL_eq : L v =
        (if lam = 1 then (∫ x : DataSpace d, v x * g x ∂μ)
          else lam * (∫ x : DataSpace d, v x * g x ∂μ) +
            (1 - lam) * (∫ x : DataSpace d, gradInner v g x ∂μ)) := by
      by_cases hlam_one : lam = 1
      · simp [L, hlam_one]
      · simp [L, hlam_one]
        ring
    rw [← hL_eq, ← hH_eq] at hbound
    exact hbound
  have hCS : ∀ u : DataSpace d → ℝ, SmoothCompactSupport u → (L u) ^ 2 ≤ H u * E := by
    intro u hu
    exact hCS_gen u (smooth_lip u hu) (smooth_energy u hu)
  have weighted_H_int : ∀ v : DataSpace d → ℝ, LocallyLipschitz v →
      Integrable (fun x : DataSpace d =>
        lam * (v x) ^ 2 + (1 - lam) * gradSq v x) μ →
      H v = ∫ x : DataSpace d,
        lam * (v x) ^ 2 + (1 - lam) * gradSq v x ∂μ := by
    intro v hv hvint
    have hchild :=
      weighted_energy_cauchy_schwarz_4a1356de d lam hlam0 hlam1 μ hμ hac g v hg hv hint hvint
    dsimp only at hchild
    rcases hchild with ⟨_, _, hv2int, _, _, hgradint, _⟩
    by_cases hlam_one : lam = 1
    · simp [H, hlam_one]
    · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hlam_one
      have hvgradint : Integrable (fun x : DataSpace d => gradSq v x) μ :=
        (hgradint hlam_lt).1
      have hsplit : ∫ x : DataSpace d,
            lam * (v x) ^ 2 + (1 - lam) * gradSq v x ∂μ =
          (∫ x : DataSpace d, lam * (v x) ^ 2 ∂μ) +
            ∫ x : DataSpace d, (1 - lam) * gradSq v x ∂μ := by
        refine integral_add (hv2int.const_mul lam) (hvgradint.const_mul (1 - lam))
      rw [hsplit, integral_const_mul, integral_const_mul]
  have weighted_H_nonneg : ∀ v : DataSpace d → ℝ, LocallyLipschitz v →
      Integrable (fun x : DataSpace d =>
        lam * (v x) ^ 2 + (1 - lam) * gradSq v x) μ → 0 ≤ H v := by
    intro v hv hvint
    rw [weighted_H_int v hv hvint]
    refine integral_nonneg (μ := μ) (fun x => ?_)
    have hgsq : 0 ≤ gradSq v x := by
      dsimp only [gradSq]
      positivity
    exact add_nonneg (mul_nonneg hlam0.le (sq_nonneg (v x)))
      (mul_nonneg (sub_nonneg.mpr hlam1) hgsq)
  have hae_pderiv_sub : ∀ u : DataSpace d → ℝ, SmoothCompactSupport u → ∀ a : Fin d,
      ∀ᵐ x : DataSpace d ∂μ,
        pderiv (fun y : DataSpace d => u y - g y) x a = pderiv u x a - pderiv g x a := by
    intro u hu a
    filter_upwards [hae_diff] with x hx
    have hu_diff : DifferentiableAt ℝ u x :=
      (hu.1.differentiable (by simp)) x
    have hfsub : fderiv ℝ (fun y : DataSpace d => u y - g y) x =
        fderiv ℝ u x - fderiv ℝ g x :=
      fderiv_sub hu_diff hx
    dsimp only [pderiv]
    rw [hfsub]
    rfl
  have hae_gradSq_sub : ∀ u : DataSpace d → ℝ, SmoothCompactSupport u →
      (fun x : DataSpace d => gradSq (fun y : DataSpace d => u y - g y) x) =ᵐ[μ]
        (fun x : DataSpace d => gradSq u x + gradSq g x - 2 * gradInner u g x) := by
    intro u hu
    filter_upwards [ae_all_iff.mpr (hae_pderiv_sub u hu)] with x hx
    dsimp only [gradSq, gradInner]
    simp_rw [hx]
    calc
      (∑ a : Fin d, (pderiv u x a - pderiv g x a) ^ 2)
          = ∑ a : Fin d, ((pderiv u x a) ^ 2 -
              2 * (pderiv u x a * pderiv g x a) + (pderiv g x a) ^ 2) := by
            refine Finset.sum_congr rfl (fun a _ => by ring)
      _ = (∑ a : Fin d, (pderiv u x a) ^ 2) -
            ∑ a : Fin d, 2 * (pderiv u x a * pderiv g x a) +
            ∑ a : Fin d, (pderiv g x a) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ a : Fin d, (pderiv u x a) ^ 2) + (∑ a : Fin d, (pderiv g x a) ^ 2) -
            2 * ∑ a : Fin d, pderiv u x a * pderiv g x a := by
            rw [← Finset.mul_sum]
            ring
  have hae_gradInner_sub : ∀ u : DataSpace d → ℝ, SmoothCompactSupport u →
      (fun x : DataSpace d => gradInner (fun y : DataSpace d => u y - g y) g x) =ᵐ[μ]
        (fun x : DataSpace d => gradInner u g x - gradSq g x) := by
    intro u hu
    filter_upwards [ae_all_iff.mpr (hae_pderiv_sub u hu)] with x hx
    dsimp only [gradSq, gradInner]
    simp_rw [hx]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => by ring)
  have gradSq_sub_at : ∀ (u v : DataSpace d → ℝ) (x : DataSpace d),
      DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
      gradSq (fun y : DataSpace d => u y - v y) x =
        gradSq u x + gradSq v x - 2 * gradInner u v x := by
    intro u v x hu hv
    have hfsub : fderiv ℝ (fun y : DataSpace d => u y - v y) x =
        fderiv ℝ u x - fderiv ℝ v x := fderiv_sub hu hv
    have hpd : ∀ a : Fin d,
        pderiv (fun y : DataSpace d => u y - v y) x a =
          pderiv u x a - pderiv v x a := by
      intro a
      dsimp only [pderiv]
      rw [hfsub]
      rfl
    dsimp only [gradSq, gradInner]
    simp_rw [hpd]
    calc
      (∑ a : Fin d, (pderiv u x a - pderiv v x a) ^ 2)
          = ∑ a : Fin d, ((pderiv u x a) ^ 2 -
              2 * (pderiv u x a * pderiv v x a) + (pderiv v x a) ^ 2) := by
            refine Finset.sum_congr rfl (fun a _ => by ring)
      _ = (∑ a : Fin d, (pderiv u x a) ^ 2) -
            ∑ a : Fin d, 2 * (pderiv u x a * pderiv v x a) +
            ∑ a : Fin d, (pderiv v x a) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ a : Fin d, (pderiv u x a) ^ 2) + (∑ a : Fin d, (pderiv v x a) ^ 2) -
            2 * ∑ a : Fin d, pderiv u x a * pderiv v x a := by
            rw [← Finset.mul_sum]
            ring
  have gradSq_add_at : ∀ (u v : DataSpace d → ℝ) (x : DataSpace d),
      DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
      gradSq (fun y : DataSpace d => u y + v y) x =
        gradSq u x + 2 * gradInner u v x + gradSq v x := by
    intro u v x hu hv
    have hfadd : fderiv ℝ (fun y : DataSpace d => u y + v y) x =
        fderiv ℝ u x + fderiv ℝ v x := fderiv_add hu hv
    have hpd : ∀ a : Fin d,
        pderiv (fun y : DataSpace d => u y + v y) x a =
          pderiv u x a + pderiv v x a := by
      intro a
      dsimp only [pderiv]
      rw [hfadd]
      rfl
    dsimp only [gradSq, gradInner]
    simp_rw [hpd]
    calc
      (∑ a : Fin d, (pderiv u x a + pderiv v x a) ^ 2)
          = ∑ a : Fin d, ((pderiv u x a) ^ 2 +
              2 * (pderiv u x a * pderiv v x a) + (pderiv v x a) ^ 2) := by
            refine Finset.sum_congr rfl (fun a _ => by ring)
      _ = (∑ a : Fin d, (pderiv u x a) ^ 2) +
            ∑ a : Fin d, 2 * (pderiv u x a * pderiv v x a) +
            ∑ a : Fin d, (pderiv v x a) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ a : Fin d, (pderiv u x a) ^ 2) +
            2 * ∑ a : Fin d, pderiv u x a * pderiv v x a +
            (∑ a : Fin d, (pderiv v x a) ^ 2) := by
            rw [← Finset.mul_sum]
  have gradInner_add_left_at : ∀ (u v h : DataSpace d → ℝ) (x : DataSpace d),
      DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
      gradInner (fun y : DataSpace d => u y + v y) h x =
        gradInner u h x + gradInner v h x := by
    intro u v h x hu hv
    have hfadd : fderiv ℝ (fun y : DataSpace d => u y + v y) x =
        fderiv ℝ u x + fderiv ℝ v x := fderiv_add hu hv
    have hpd : ∀ a : Fin d,
        pderiv (fun y : DataSpace d => u y + v y) x a =
          pderiv u x a + pderiv v x a := by
      intro a
      dsimp only [pderiv]
      rw [hfadd]
      rfl
    dsimp only [gradInner]
    simp_rw [hpd]
    calc
      (∑ a : Fin d, (pderiv u x a + pderiv v x a) * pderiv h x a)
          = ∑ a : Fin d, (pderiv u x a * pderiv h x a +
              pderiv v x a * pderiv h x a) := by
            refine Finset.sum_congr rfl (fun a _ => by ring)
      _ = (∑ a : Fin d, pderiv u x a * pderiv h x a) +
            ∑ a : Fin d, pderiv v x a * pderiv h x a := by
            rw [Finset.sum_add_distrib]
  have diff_energy : ∀ u : DataSpace d → ℝ, SmoothCompactSupport u →
      Integrable (fun x : DataSpace d =>
        lam * (u x - g x) ^ 2 +
          (1 - lam) * gradSq (fun y : DataSpace d => u y - g y) x) μ := by
    intro u hu
    have hchildu :=
      weighted_energy_cauchy_schwarz_4a1356de d lam hlam0 hlam1 μ hμ hac g u hg
        (smooth_lip u hu) hint (smooth_energy u hu)
    dsimp only at hchildu
    rcases hchildu with ⟨_, _, hu2int, hg2int, hugint, hgradint, _⟩
    have hv2int : Integrable (fun x : DataSpace d => (u x - g x) ^ 2) μ := by
      have hEq : (fun x : DataSpace d => (u x - g x) ^ 2) =
          fun x : DataSpace d => (u x) ^ 2 - 2 * (u x * g x) + (g x) ^ 2 := by
        ext x
        ring
      rw [hEq]
      exact (hu2int.sub (hugint.const_mul 2)).add hg2int
    by_cases hlam_one : lam = 1
    · have hEq : (fun x : DataSpace d =>
            lam * (u x - g x) ^ 2 +
              (1 - lam) * gradSq (fun y : DataSpace d => u y - g y) x) =
          fun x : DataSpace d => (u x - g x) ^ 2 := by
        ext x
        simp [hlam_one]
      rw [hEq]
      exact hv2int
    · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hlam_one
      rcases hgradint hlam_lt with ⟨hugradint, hggradint, huinnerint⟩
      have hgraderhs : Integrable (fun x : DataSpace d =>
          gradSq u x + gradSq g x - 2 * gradInner u g x) μ :=
        (hugradint.add hggradint).sub (huinnerint.const_mul 2)
      have hvgradint : Integrable
          (fun x : DataSpace d => gradSq (fun y : DataSpace d => u y - g y) x) μ :=
        hgraderhs.congr (hae_gradSq_sub u hu).symm
      exact (hv2int.const_mul lam).add (hvgradint.const_mul (1 - lam))
  have hE_def : E = lam * (∫ x : DataSpace d, (g x) ^ 2 ∂μ) +
      (1 - lam) * (∫ x : DataSpace d, gradSq g x ∂μ) := by
    simpa [E, H] using (weighted_H_int g hg hint).symm
  have smooth_relations : ∀ u : DataSpace d → ℝ, SmoothCompactSupport u →
      L u = L (fun x : DataSpace d => u x - g x) + E ∧
      H u = H (fun x : DataSpace d => u x - g x) +
        2 * L (fun x : DataSpace d => u x - g x) + E := by
    intro u hu
    let v : DataSpace d → ℝ := fun x : DataSpace d => u x - g x
    change L u = L v + E ∧ H u = H v + 2 * L v + E
    have hv_lip : LocallyLipschitz v := (smooth_lip u hu).sub hg
    have hv_energy : Integrable (fun x : DataSpace d =>
        lam * (v x) ^ 2 + (1 - lam) * gradSq v x) μ := diff_energy u hu
    have hu_lip : LocallyLipschitz u := smooth_lip u hu
    have hu_energy : Integrable (fun x : DataSpace d =>
        lam * (u x) ^ 2 + (1 - lam) * gradSq u x) μ := smooth_energy u hu
    have hcu :=
      weighted_energy_cauchy_schwarz_4a1356de d lam hlam0 hlam1 μ hμ hac g u hg
        hu_lip hint hu_energy
    dsimp only at hcu
    rcases hcu with ⟨_, _, hu2int, hg2int, hugint, hgrad_u, _⟩
    have hcv :=
      weighted_energy_cauchy_schwarz_4a1356de d lam hlam0 hlam1 μ hμ hac g v hg
        hv_lip hint hv_energy
    dsimp only at hcv
    rcases hcv with ⟨_, _, hv2int, _, hvgint, hgrad_v, _⟩
    have h_scalar : ∫ x : DataSpace d, u x * g x ∂μ =
        (∫ x : DataSpace d, v x * g x ∂μ) +
          ∫ x : DataSpace d, (g x) ^ 2 ∂μ := by
      have hpt : (fun x : DataSpace d => u x * g x) =
          fun x : DataSpace d => v x * g x + (g x) ^ 2 := by
        ext x
        dsimp only [v]
        ring
      change ∫ x : DataSpace d, (fun y : DataSpace d => u y * g y) x ∂μ = _
      rw [hpt]
      exact integral_add hvgint hg2int
    have h_sq_int : ∫ x : DataSpace d, (u x) ^ 2 ∂μ =
        (∫ x : DataSpace d, (v x) ^ 2 ∂μ) +
          2 * (∫ x : DataSpace d, v x * g x ∂μ) +
          ∫ x : DataSpace d, (g x) ^ 2 ∂μ := by
      have hpt : (fun x : DataSpace d => (u x) ^ 2) =
          fun x : DataSpace d => ((v x) ^ 2 + 2 * (v x * g x)) + (g x) ^ 2 := by
        ext x
        dsimp only [v]
        ring
      change ∫ x : DataSpace d, (fun y : DataSpace d => (u y) ^ 2) x ∂μ = _
      rw [hpt]
      have h1 : Integrable
          (fun x : DataSpace d => (v x) ^ 2 + 2 * (v x * g x)) μ :=
        hv2int.add (hvgint.const_mul 2)
      rw [integral_add h1 hg2int, integral_add hv2int (hvgint.const_mul 2),
        integral_const_mul]
    have h_grad_rel : lam < 1 →
        ∫ x : DataSpace d, gradInner u g x ∂μ =
          (∫ x : DataSpace d, gradInner v g x ∂μ) +
            ∫ x : DataSpace d, gradSq g x ∂μ := by
      intro hlam_lt
      rcases hgrad_u hlam_lt with ⟨_, hggradint, _⟩
      rcases hgrad_v hlam_lt with ⟨_, _, hvinnerint⟩
      have h_ae : (fun x : DataSpace d => gradInner u g x) =ᵐ[μ]
          fun x : DataSpace d => gradInner v g x + gradSq g x := by
        filter_upwards [hae_gradInner_sub u hu] with x hx
        dsimp only [v] at hx ⊢
        linarith
      rw [integral_congr_ae h_ae]
      exact integral_add hvinnerint hggradint
    have h_grad_sq_rel : lam < 1 →
        ∫ x : DataSpace d, gradSq u x ∂μ =
          (∫ x : DataSpace d, gradSq v x ∂μ) +
            2 * (∫ x : DataSpace d, gradInner v g x ∂μ) +
            ∫ x : DataSpace d, gradSq g x ∂μ := by
      intro hlam_lt
      rcases hgrad_u hlam_lt with ⟨_, hggradint, _⟩
      rcases hgrad_v hlam_lt with ⟨hvgradint, _, hvinnerint⟩
      have h_ae : (fun x : DataSpace d => gradSq u x) =ᵐ[μ]
          fun x : DataSpace d =>
            (gradSq v x + 2 * gradInner v g x) + gradSq g x := by
        filter_upwards [hae_gradSq_sub u hu, hae_gradInner_sub u hu] with x h1 h2
        dsimp only [v] at h1 h2 ⊢
        linarith
      rw [integral_congr_ae h_ae]
      have h1 : Integrable
          (fun x : DataSpace d => gradSq v x + 2 * gradInner v g x) μ :=
        hvgradint.add (hvinnerint.const_mul 2)
      rw [integral_add h1 hggradint, integral_add hvgradint (hvinnerint.const_mul 2),
        integral_const_mul]
    constructor
    · by_cases hlam_one : lam = 1
      · simpa [L, E, hlam_one] using h_scalar
      · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hlam_one
        rw [show L u = (1 - lam) * (∫ x : DataSpace d, gradInner u g x ∂μ) +
            lam * (∫ x : DataSpace d, u x * g x ∂μ) by rfl]
        rw [h_scalar, h_grad_rel hlam_lt]
        dsimp only [L]
        rw [hE_def]
        ring
    · by_cases hlam_one : lam = 1
      · simpa [H, L, E, hlam_one] using h_sq_int
      · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hlam_one
        rw [show H u = lam * (∫ x : DataSpace d, (u x) ^ 2 ∂μ) +
            (1 - lam) * (∫ x : DataSpace d, gradSq u x ∂μ) by rfl]
        rw [h_sq_int, h_grad_sq_rel hlam_lt]
        dsimp only [H, L]
        rw [hE_def]
        ring
  have smooth_diff_energy : ∀ (a b : DataSpace d → ℝ),
      SmoothCompactSupport a → SmoothCompactSupport b →
      Integrable (fun x : DataSpace d =>
        lam * (a x - b x) ^ 2 +
          (1 - lam) * gradSq (fun y : DataSpace d => a y - b y) x) μ := by
    intro a b ha hb
    have hchild :=
      weighted_energy_cauchy_schwarz_4a1356de d lam hlam0 hlam1 μ hμ hac b a
        (smooth_lip b hb) (smooth_lip a ha) (smooth_energy b hb) (smooth_energy a ha)
    dsimp only at hchild
    rcases hchild with ⟨_, _, ha2int, hb2int, habint, hgradint, _⟩
    have hw2int : Integrable
        (fun x : DataSpace d => (a x - b x) ^ 2) μ := by
      have hEq : (fun x : DataSpace d => (a x - b x) ^ 2) =
          fun x : DataSpace d => (a x) ^ 2 - 2 * (a x * b x) + (b x) ^ 2 := by
        ext x
        ring
      rw [hEq]
      exact (ha2int.sub (habint.const_mul 2)).add hb2int
    by_cases hlam_one : lam = 1
    · have hEq : (fun x : DataSpace d =>
            lam * (a x - b x) ^ 2 +
              (1 - lam) * gradSq (fun y : DataSpace d => a y - b y) x) =
          fun x : DataSpace d => (a x - b x) ^ 2 := by
        ext x
        simp [hlam_one]
      rw [hEq]
      exact hw2int
    · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hlam_one
      rcases hgradint hlam_lt with ⟨hagradint, hbgradint, habinnerint⟩
      have hgrad_point : (fun x : DataSpace d =>
            gradSq (fun y : DataSpace d => a y - b y) x) =
          fun x : DataSpace d => gradSq a x + gradSq b x - 2 * gradInner a b x := by
        funext x
        have ha_diff : DifferentiableAt ℝ a x :=
          (ha.1.differentiable (by simp)) x
        have hb_diff : DifferentiableAt ℝ b x :=
          (hb.1.differentiable (by simp)) x
        exact gradSq_sub_at a b x ha_diff hb_diff
      have hgraderhs : Integrable (fun x : DataSpace d =>
          gradSq a x + gradSq b x - 2 * gradInner a b x) μ :=
        (hagradint.add hbgradint).sub (habinnerint.const_mul 2)
      have hwgradint : Integrable
          (fun x : DataSpace d => gradSq (fun y : DataSpace d => a y - b y) x) μ := by
        rw [hgrad_point]
        exact hgraderhs
      exact (hw2int.const_mul lam).add (hwgradint.const_mul (1 - lam))
  have smooth_H_add : ∀ (a b : DataSpace d → ℝ),
      SmoothCompactSupport a → SmoothCompactSupport b →
      H (fun x : DataSpace d => a x + b x) = H a + 2 *
        (if lam = 1 then (∫ x : DataSpace d, a x * b x ∂μ)
          else lam * (∫ x : DataSpace d, a x * b x ∂μ) +
            (1 - lam) * (∫ x : DataSpace d, gradInner a b x ∂μ)) + H b := by
    intro a b ha hb
    have hchild :=
      weighted_energy_cauchy_schwarz_4a1356de d lam hlam0 hlam1 μ hμ hac b a
        (smooth_lip b hb) (smooth_lip a ha) (smooth_energy b hb) (smooth_energy a ha)
    dsimp only at hchild
    rcases hchild with ⟨_, _, ha2int, hb2int, habint, hgradint, _⟩
    have hsum_sq : ∫ x : DataSpace d, (a x + b x) ^ 2 ∂μ =
        (∫ x : DataSpace d, (a x) ^ 2 ∂μ) +
          2 * (∫ x : DataSpace d, a x * b x ∂μ) +
          ∫ x : DataSpace d, (b x) ^ 2 ∂μ := by
      have hpt : (fun x : DataSpace d => (a x + b x) ^ 2) =
          fun x : DataSpace d =>
            ((a x) ^ 2 + 2 * (a x * b x)) + (b x) ^ 2 := by
        ext x
        ring
      change ∫ x : DataSpace d,
          (fun y : DataSpace d => (a y + b y) ^ 2) x ∂μ = _
      rw [hpt]
      have h1 : Integrable
          (fun x : DataSpace d => (a x) ^ 2 + 2 * (a x * b x)) μ :=
        ha2int.add (habint.const_mul 2)
      rw [integral_add h1 hb2int, integral_add ha2int (habint.const_mul 2),
        integral_const_mul]
    have hgrad_sum : lam < 1 →
        ∫ x : DataSpace d, gradSq (fun y : DataSpace d => a y + b y) x ∂μ =
          (∫ x : DataSpace d, gradSq a x ∂μ) +
            2 * (∫ x : DataSpace d, gradInner a b x ∂μ) +
            ∫ x : DataSpace d, gradSq b x ∂μ := by
      intro hlam_lt
      rcases hgradint hlam_lt with ⟨hagradint, hbgradint, habinnerint⟩
      have hpt : (fun x : DataSpace d =>
            gradSq (fun y : DataSpace d => a y + b y) x) =
          fun x : DataSpace d =>
            (gradSq a x + 2 * gradInner a b x) + gradSq b x := by
        funext x
        have ha_diff : DifferentiableAt ℝ a x :=
          (ha.1.differentiable (by simp)) x
        have hb_diff : DifferentiableAt ℝ b x :=
          (hb.1.differentiable (by simp)) x
        exact gradSq_add_at a b x ha_diff hb_diff
      change ∫ x : DataSpace d,
          (fun y : DataSpace d => gradSq (fun z : DataSpace d => a z + b z) y) x ∂μ = _
      rw [hpt]
      have h1 : Integrable
          (fun x : DataSpace d => gradSq a x + 2 * gradInner a b x) μ :=
        hagradint.add (habinnerint.const_mul 2)
      rw [integral_add h1 hbgradint, integral_add hagradint (habinnerint.const_mul 2),
        integral_const_mul]
    by_cases hlam_one : lam = 1
    · simpa [H, hlam_one] using hsum_sq
    · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hlam_one
      rw [show H (fun x : DataSpace d => a x + b x) =
          lam * (∫ x : DataSpace d, (a x + b x) ^ 2 ∂μ) +
            (1 - lam) * (∫ x : DataSpace d,
              gradSq (fun y : DataSpace d => a y + b y) x ∂μ) by rfl]
      rw [hsum_sq, hgrad_sum hlam_lt]
      dsimp only [H]
      simp only [hlam_one, if_false]
      ring
  have smooth_L_add : ∀ (a b : DataSpace d → ℝ),
      SmoothCompactSupport a → SmoothCompactSupport b →
      L (fun x : DataSpace d => a x + b x) = L a + L b := by
    intro a b ha hb
    have hca :=
      weighted_energy_cauchy_schwarz_4a1356de d lam hlam0 hlam1 μ hμ hac g a hg
        (smooth_lip a ha) hint (smooth_energy a ha)
    have hcb :=
      weighted_energy_cauchy_schwarz_4a1356de d lam hlam0 hlam1 μ hμ hac g b hg
        (smooth_lip b hb) hint (smooth_energy b hb)
    dsimp only at hca hcb
    rcases hca with ⟨_, _, _, _, hagin, hgrad_a, _⟩
    rcases hcb with ⟨_, _, _, _, hbgin, hgrad_b, _⟩
    have hscalar : ∫ x : DataSpace d, (a x + b x) * g x ∂μ =
        (∫ x : DataSpace d, a x * g x ∂μ) +
          ∫ x : DataSpace d, b x * g x ∂μ := by
      have hpt : (fun x : DataSpace d => (a x + b x) * g x) =
          fun x : DataSpace d => a x * g x + b x * g x := by
        ext x
        ring
      change ∫ x : DataSpace d, (fun y : DataSpace d => (a y + b y) * g y) x ∂μ = _
      rw [hpt]
      exact integral_add hagin hbgin
    have hgrad_inner : lam < 1 →
        ∫ x : DataSpace d,
            gradInner (fun y : DataSpace d => a y + b y) g x ∂μ =
          (∫ x : DataSpace d, gradInner a g x ∂μ) +
            ∫ x : DataSpace d, gradInner b g x ∂μ := by
      intro hlam_lt
      rcases hgrad_a hlam_lt with ⟨_, _, hainner⟩
      rcases hgrad_b hlam_lt with ⟨_, _, hbinner⟩
      have hpt : (fun x : DataSpace d =>
            gradInner (fun y : DataSpace d => a y + b y) g x) =
          fun x : DataSpace d => gradInner a g x + gradInner b g x := by
        funext x
        have ha_diff : DifferentiableAt ℝ a x :=
          (ha.1.differentiable (by simp)) x
        have hb_diff : DifferentiableAt ℝ b x :=
          (hb.1.differentiable (by simp)) x
        exact gradInner_add_left_at a b g x ha_diff hb_diff
      change ∫ x : DataSpace d,
          (fun y : DataSpace d =>
            gradInner (fun z : DataSpace d => a z + b z) g y) x ∂μ = _
      rw [hpt]
      exact integral_add hainner hbinner
    by_cases hlam_one : lam = 1
    · simp only [L, hlam_one, sub_self, zero_mul, zero_add]
      simpa using hscalar
    · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hlam_one
      simp only [L]
      rw [hscalar, hgrad_inner hlam_lt]
      ring
  have H_add_gen : ∀ (a b : DataSpace d → ℝ),
      (∀ x : DataSpace d, DifferentiableAt ℝ a x) →
      (∀ x : DataSpace d, DifferentiableAt ℝ b x) →
      LocallyLipschitz a → LocallyLipschitz b →
      Integrable (fun x : DataSpace d =>
        lam * (a x) ^ 2 + (1 - lam) * gradSq a x) μ →
      Integrable (fun x : DataSpace d =>
        lam * (b x) ^ 2 + (1 - lam) * gradSq b x) μ →
      H (fun x : DataSpace d => a x + b x) = H a + 2 *
        (if lam = 1 then (∫ x : DataSpace d, a x * b x ∂μ)
          else lam * (∫ x : DataSpace d, a x * b x ∂μ) +
            (1 - lam) * (∫ x : DataSpace d, gradInner a b x ∂μ)) + H b := by
    intro a b ha_diff hb_diff ha_lip hb_lip ha_energy hb_energy
    have hchild :=
      weighted_energy_cauchy_schwarz_4a1356de d lam hlam0 hlam1 μ hμ hac b a
        hb_lip ha_lip hb_energy ha_energy
    dsimp only at hchild
    rcases hchild with ⟨_, _, ha2int, hb2int, habint, hgradint, _⟩
    have hsum_sq : ∫ x : DataSpace d, (a x + b x) ^ 2 ∂μ =
        (∫ x : DataSpace d, (a x) ^ 2 ∂μ) +
          2 * (∫ x : DataSpace d, a x * b x ∂μ) +
          ∫ x : DataSpace d, (b x) ^ 2 ∂μ := by
      have hpt : (fun x : DataSpace d => (a x + b x) ^ 2) =
          fun x : DataSpace d =>
            ((a x) ^ 2 + 2 * (a x * b x)) + (b x) ^ 2 := by
        ext x
        ring
      change ∫ x : DataSpace d,
          (fun y : DataSpace d => (a y + b y) ^ 2) x ∂μ = _
      rw [hpt]
      have h1 : Integrable
          (fun x : DataSpace d => (a x) ^ 2 + 2 * (a x * b x)) μ :=
        ha2int.add (habint.const_mul 2)
      rw [integral_add h1 hb2int, integral_add ha2int (habint.const_mul 2),
        integral_const_mul]
    have hgrad_sum : lam < 1 →
        ∫ x : DataSpace d, gradSq (fun y : DataSpace d => a y + b y) x ∂μ =
          (∫ x : DataSpace d, gradSq a x ∂μ) +
            2 * (∫ x : DataSpace d, gradInner a b x ∂μ) +
            ∫ x : DataSpace d, gradSq b x ∂μ := by
      intro hlam_lt
      rcases hgradint hlam_lt with ⟨hagradint, hbgradint, habinnerint⟩
      have hpt : (fun x : DataSpace d =>
            gradSq (fun y : DataSpace d => a y + b y) x) =
          fun x : DataSpace d =>
            (gradSq a x + 2 * gradInner a b x) + gradSq b x := by
        funext x
        exact gradSq_add_at a b x (ha_diff x) (hb_diff x)
      change ∫ x : DataSpace d,
          (fun y : DataSpace d => gradSq (fun z : DataSpace d => a z + b z) y) x ∂μ = _
      rw [hpt]
      have h1 : Integrable
          (fun x : DataSpace d => gradSq a x + 2 * gradInner a b x) μ :=
        hagradint.add (habinnerint.const_mul 2)
      rw [integral_add h1 hbgradint, integral_add hagradint (habinnerint.const_mul 2),
        integral_const_mul]
    by_cases hlam_one : lam = 1
    · simpa [H, hlam_one] using hsum_sq
    · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hlam_one
      rw [show H (fun x : DataSpace d => a x + b x) =
          lam * (∫ x : DataSpace d, (a x + b x) ^ 2 ∂μ) +
            (1 - lam) * (∫ x : DataSpace d,
              gradSq (fun y : DataSpace d => a y + b y) x ∂μ) by rfl]
      rw [hsum_sq, hgrad_sum hlam_lt]
      dsimp only [H]
      simp only [hlam_one, if_false]
      ring
  have L_add_gen : ∀ (a b : DataSpace d → ℝ),
      (∀ x : DataSpace d, DifferentiableAt ℝ a x) →
      (∀ x : DataSpace d, DifferentiableAt ℝ b x) →
      LocallyLipschitz a → LocallyLipschitz b →
      Integrable (fun x : DataSpace d =>
        lam * (a x) ^ 2 + (1 - lam) * gradSq a x) μ →
      Integrable (fun x : DataSpace d =>
        lam * (b x) ^ 2 + (1 - lam) * gradSq b x) μ →
      L (fun x : DataSpace d => a x + b x) = L a + L b := by
    intro a b ha_diff hb_diff ha_lip hb_lip ha_energy hb_energy
    have hca :=
      weighted_energy_cauchy_schwarz_4a1356de d lam hlam0 hlam1 μ hμ hac g a hg
        ha_lip hint ha_energy
    have hcb :=
      weighted_energy_cauchy_schwarz_4a1356de d lam hlam0 hlam1 μ hμ hac g b hg
        hb_lip hint hb_energy
    dsimp only at hca hcb
    rcases hca with ⟨_, _, _, _, hagin, hgrad_a, _⟩
    rcases hcb with ⟨_, _, _, _, hbgin, hgrad_b, _⟩
    have hscalar : ∫ x : DataSpace d, (a x + b x) * g x ∂μ =
        (∫ x : DataSpace d, a x * g x ∂μ) +
          ∫ x : DataSpace d, b x * g x ∂μ := by
      have hpt : (fun x : DataSpace d => (a x + b x) * g x) =
          fun x : DataSpace d => a x * g x + b x * g x := by
        ext x
        ring
      change ∫ x : DataSpace d, (fun y : DataSpace d => (a y + b y) * g y) x ∂μ = _
      rw [hpt]
      exact integral_add hagin hbgin
    have hgrad_inner : lam < 1 →
        ∫ x : DataSpace d,
            gradInner (fun y : DataSpace d => a y + b y) g x ∂μ =
          (∫ x : DataSpace d, gradInner a g x ∂μ) +
            ∫ x : DataSpace d, gradInner b g x ∂μ := by
      intro hlam_lt
      rcases hgrad_a hlam_lt with ⟨_, _, hainner⟩
      rcases hgrad_b hlam_lt with ⟨_, _, hbinner⟩
      have hpt : (fun x : DataSpace d =>
            gradInner (fun y : DataSpace d => a y + b y) g x) =
          fun x : DataSpace d => gradInner a g x + gradInner b g x := by
        funext x
        exact gradInner_add_left_at a b g x (ha_diff x) (hb_diff x)
      change ∫ x : DataSpace d,
          (fun y : DataSpace d =>
            gradInner (fun z : DataSpace d => a z + b z) g y) x ∂μ = _
      rw [hpt]
      exact integral_add hainner hbinner
    by_cases hlam_one : lam = 1
    · simp only [L, hlam_one, sub_self, zero_mul, zero_add]
      simpa using hscalar
    · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hlam_one
      simp only [L]
      rw [hscalar, hgrad_inner hlam_lt]
      ring
  obtain ⟨f, hfSmooth, hfdense⟩ :=
    weighted_sobolev_density_smooth_compact_4ce3a243 d lam hlam0 hlam1 μ hμ hac g hg hint
  have hHdiff_tend : Tendsto
      (fun n : ℕ => H (fun x : DataSpace d => f n x - g x)) atTop (𝓝 0) := by
    have hEq : (fun n : ℕ => H (fun x : DataSpace d => f n x - g x)) =
        fun n : ℕ => ∫ x : DataSpace d,
          lam * (f n x - g x) ^ 2 +
            (1 - lam) * gradSq (fun y : DataSpace d => f n y - g y) x ∂μ := by
      funext n
      exact weighted_H_int (fun x : DataSpace d => f n x - g x)
        ((smooth_lip (f n) (hfSmooth n)).sub hg) (diff_energy (f n) (hfSmooth n))
    rw [hEq]
    exact hfdense
  have hLdiff_sq_tend : Tendsto
      (fun n : ℕ => (L (fun x : DataSpace d => f n x - g x)) ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto
        (fun n : ℕ => H (fun x : DataSpace d => f n x - g x) * E) atTop (𝓝 0) := by
      simpa using hHdiff_tend.mul (tendsto_const_nhds (x := E))
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) hupper
    exact hCS_gen (fun x : DataSpace d => f n x - g x)
      ((smooth_lip (f n) (hfSmooth n)).sub hg) (diff_energy (f n) (hfSmooth n))
  have hLdiff_tend : Tendsto
      (fun n : ℕ => L (fun x : DataSpace d => f n x - g x)) atTop (𝓝 0) := by
    have habs : Tendsto
        (fun n : ℕ => |L (fun x : DataSpace d => f n x - g x)|) atTop (𝓝 0) := by
      have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hLdiff_sq_tend
      have hcomp' : Tendsto
          (fun n : ℕ => Real.sqrt ((L (fun x : DataSpace d => f n x - g x)) ^ 2))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using hcomp
      simpa [Real.sqrt_sq_eq_abs] using hcomp'
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  have hLf_tend : Tendsto (fun n : ℕ => L (f n)) atTop (𝓝 E) := by
    have htmp := hLdiff_tend.add (tendsto_const_nhds (x := E))
    have hEq : (fun n : ℕ => L (f n)) =
        fun n : ℕ => L (fun x : DataSpace d => f n x - g x) + E := by
      funext n
      exact (smooth_relations (f n) (hfSmooth n)).1
    rw [hEq]
    simpa using htmp
  have hHf_tend : Tendsto (fun n : ℕ => H (f n)) atTop (𝓝 E) := by
    have htwo : Tendsto
        (fun n : ℕ => 2 * L (fun x : DataSpace d => f n x - g x)) atTop (𝓝 (2 * 0)) :=
      hLdiff_tend.const_mul 2
    have htmp := (hHdiff_tend.add htwo).add (tendsto_const_nhds (x := E))
    have hEq : (fun n : ℕ => H (f n)) =
        fun n : ℕ => H (fun x : DataSpace d => f n x - g x) +
          2 * L (fun x : DataSpace d => f n x - g x) + E := by
      funext n
      exact (smooth_relations (f n) (hfSmooth n)).2
    rw [hEq]
    simpa using htmp
  have hSup_le : (⨆ m : ℕ,
      (if H (F m) = 0 then (0 : ENNReal) else ENNReal.ofReal (L (F m) ^ 2 / H (F m))))
      ≤ ENNReal.ofReal E := by
    refine iSup_le (fun m => ?_)
    by_cases hzero : H (F m) = 0
    · simp [hzero]
    · rw [if_neg hzero]
      have hHnonneg : 0 ≤ H (F m) :=
        weighted_H_nonneg (F m) (smooth_lip (F m) (hA m)) (smooth_energy (F m) (hA m))
      have hHpos : 0 < H (F m) := lt_of_le_of_ne hHnonneg (Ne.symm hzero)
      have hdiv : L (F m) ^ 2 / H (F m) ≤ E := by
        rw [div_le_iff₀ hHpos]
        simpa [mul_comm] using hCS (F m) (hA m)
      exact ENNReal.ofReal_le_ofReal hdiv
  by_cases hEzero : E = 0
  · symm
    apply le_antisymm
    · simpa [hEzero] using hSup_le
    · simpa [hEzero] using
        (zero_le (⨆ m : ℕ,
          (if H (F m) = 0 then (0 : ENNReal) else ENNReal.ofReal (L (F m) ^ 2 / H (F m)))) :
            (0 : ENNReal) ≤ ⨆ m : ℕ,
          (if H (F m) = 0 then (0 : ENNReal) else ENNReal.ofReal (L (F m) ^ 2 / H (F m))))
  · have hEpos : 0 < E := lt_of_le_of_ne hE_nonneg (Ne.symm hEzero)
    let S : ENNReal := ⨆ m : ℕ,
      (if H (F m) = 0 then (0 : ENNReal) else ENNReal.ofReal (L (F m) ^ 2 / H (F m)))
    change ENNReal.ofReal E = S
    have hQf_tend : Tendsto
        (fun n : ℕ => L (f n) ^ 2 / H (f n)) atTop (𝓝 E) := by
      have hdiv_tend := (hLf_tend.pow 2).div hHf_tend hEzero
      have hlim : E ^ 2 / E = E := by
        field_simp [hEzero]
      simpa [hlim] using hdiv_tend
    have hHf_pos_ev : ∀ᶠ n in atTop, 0 < H (f n) :=
      hHf_tend.eventually (Ioi_mem_nhds hEpos)
    have hpoint_le : ∀ n : ℕ, 0 < H (f n) →
        ENNReal.ofReal (L (f n) ^ 2 / H (f n)) ≤ S := by
      intro n hHnpos
      obtain ⟨mseq, hm1, hm2⟩ := hB μ hμ (f n) (hfSmooth n)
      let u : DataSpace d → ℝ := f n
      let w : ℕ → DataSpace d → ℝ := fun (k : ℕ) (x : DataSpace d) => F (mseq k) x - u x
      have hw_lip : ∀ k : ℕ, LocallyLipschitz (w k) := by
        intro k
        exact (smooth_lip (F (mseq k)) (hA (mseq k))).sub (smooth_lip u (hfSmooth n))
      have hw_energy : ∀ k : ℕ, Integrable (fun x : DataSpace d =>
          lam * (w k x) ^ 2 + (1 - lam) * gradSq (w k) x) μ := by
        intro k
        exact smooth_diff_energy (F (mseq k)) u (hA (mseq k)) (hfSmooth n)
      have hHw_tend : Tendsto (fun k : ℕ => H (w k)) atTop (𝓝 0) := by
        have h1 := hm1.const_mul lam
        have h2 := hm2.const_mul (1 - lam)
        have hsum := h1.add h2
        simpa [H, w, u] using hsum
      have hLw_sq_tend : Tendsto (fun k : ℕ => (L (w k)) ^ 2) atTop (𝓝 0) := by
        have hupper : Tendsto (fun k : ℕ => H (w k) * E) atTop (𝓝 0) := by
          simpa using hHw_tend.mul (tendsto_const_nhds (x := E))
        refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) hupper
        exact hCS_gen (w k) (hw_lip k) (hw_energy k)
      have hLw_tend : Tendsto (fun k : ℕ => L (w k)) atTop (𝓝 0) := by
        have habs : Tendsto (fun k : ℕ => |L (w k)|) atTop (𝓝 0) := by
          have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hLw_sq_tend
          have hcomp' : Tendsto (fun k : ℕ => Real.sqrt ((L (w k)) ^ 2)) atTop (𝓝 0) := by
            simpa [Function.comp_def] using hcomp
          simpa [Real.sqrt_sq_eq_abs] using hcomp'
        exact tendsto_zero_iff_norm_tendsto_zero.mpr
          (by simpa [Real.norm_eq_abs] using habs)
      let Bseq : (DataSpace d → ℝ) → ℝ := fun a =>
        if lam = 1 then (∫ x : DataSpace d, a x * u x ∂μ)
        else lam * (∫ x : DataSpace d, a x * u x ∂μ) +
          (1 - lam) * (∫ x : DataSpace d, gradInner a u x ∂μ)
      have hB_bound : ∀ k : ℕ, (Bseq (w k)) ^ 2 ≤ H (w k) * H u := by
        intro k
        have hch :=
          weighted_energy_cauchy_schwarz_4a1356de d lam hlam0 hlam1 μ hμ hac u (w k)
            (smooth_lip u (hfSmooth n)) (hw_lip k) (smooth_energy u (hfSmooth n))
            (hw_energy k)
        dsimp only at hch
        rcases hch with ⟨_, _, _, _, _, _, hbound⟩
        rw [← weighted_H_int (w k) (hw_lip k) (hw_energy k),
          ← weighted_H_int u (smooth_lip u (hfSmooth n)) (smooth_energy u (hfSmooth n))] at hbound
        simpa [Bseq] using hbound
      have hBu_tend : Tendsto (fun k : ℕ => Bseq (w k)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun k : ℕ => (Bseq (w k)) ^ 2) atTop (𝓝 0) := by
          have hupper : Tendsto (fun k : ℕ => H (w k) * H u) atTop (𝓝 0) := by
            simpa using hHw_tend.mul (tendsto_const_nhds (x := H u))
          exact squeeze_zero (fun k => sq_nonneg _) hB_bound hupper
        have habs : Tendsto (fun k : ℕ => |Bseq (w k)|) atTop (𝓝 0) := by
          have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
          have hcomp' : Tendsto
              (fun k : ℕ => Real.sqrt ((Bseq (w k)) ^ 2)) atTop (𝓝 0) := by
            simpa [Function.comp_def] using hcomp
          simpa [Real.sqrt_sq_eq_abs] using hcomp'
        exact tendsto_zero_iff_norm_tendsto_zero.mpr
          (by simpa [Real.norm_eq_abs] using habs)
      have hw_diff : ∀ k : ℕ, ∀ x : DataSpace d,
          DifferentiableAt ℝ (w k) x := by
        intro k x
        have hFd : DifferentiableAt ℝ (F (mseq k)) x :=
          ((hA (mseq k)).1.differentiable (by simp)) x
        have hud : DifferentiableAt ℝ u x :=
          ((hfSmooth n).1.differentiable (by simp)) x
        exact hFd.sub hud
      have hu_diff : ∀ x : DataSpace d, DifferentiableAt ℝ u x :=
        fun x => ((hfSmooth n).1.differentiable (by simp)) x
      have hHF_tend : Tendsto (fun k : ℕ => H (F (mseq k))) atTop (𝓝 (H u)) := by
        have htwo := hBu_tend.const_mul 2
        have htmp := (hHw_tend.add htwo).add (tendsto_const_nhds (x := H u))
        have hEq : (fun k : ℕ => H (F (mseq k))) =
            fun k : ℕ => H (w k) + 2 * Bseq (w k) + H u := by
          funext k
          have hadd := H_add_gen (w k) u (hw_diff k) hu_diff (hw_lip k)
            (smooth_lip u (hfSmooth n)) (hw_energy k) (smooth_energy u (hfSmooth n))
          have hfun : (fun x : DataSpace d => w k x + u x) = F (mseq k) := by
            ext x
            dsimp only [w, u]
            ring
          rw [← hfun]
          simpa [Bseq] using hadd
        rw [hEq]
        simpa using htmp
      have hLF_tend : Tendsto (fun k : ℕ => L (F (mseq k))) atTop (𝓝 (L u)) := by
        have htmp := hLw_tend.add (tendsto_const_nhds (x := L u))
        have hEq : (fun k : ℕ => L (F (mseq k))) =
            fun k : ℕ => L (w k) + L u := by
          funext k
          have hadd := L_add_gen (w k) u (hw_diff k) hu_diff (hw_lip k)
            (smooth_lip u (hfSmooth n)) (hw_energy k) (smooth_energy u (hfSmooth n))
          have hfun : (fun x : DataSpace d => w k x + u x) = F (mseq k) := by
            ext x
            dsimp only [w, u]
            ring
          rw [← hfun]
          exact hadd
        rw [hEq]
        simpa using htmp
      have hH_Fk_pos_ev : ∀ᶠ k in atTop, 0 < H (F (mseq k)) :=
        hHF_tend.eventually (Ioi_mem_nhds hHnpos)
      have hquot_tend : Tendsto
          (fun k : ℕ => L (F (mseq k)) ^ 2 / H (F (mseq k)))
          atTop (𝓝 (L u ^ 2 / H u)) :=
        (hLF_tend.pow 2).div hHF_tend (ne_of_gt hHnpos)
      have hENNReal_tend : Tendsto
          (fun k : ℕ => ENNReal.ofReal (L (F (mseq k)) ^ 2 / H (F (mseq k))))
          atTop (𝓝 (ENNReal.ofReal (L u ^ 2 / H u))) := by
        have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hquot_tend
        simpa [Function.comp_def] using hcomp
      have hSeqEq : (fun k : ℕ =>
            (if H (F (mseq k)) = 0 then (0 : ENNReal)
              else ENNReal.ofReal (L (F (mseq k)) ^ 2 / H (F (mseq k)))))
            =ᶠ[atTop] fun k : ℕ =>
              ENNReal.ofReal (L (F (mseq k)) ^ 2 / H (F (mseq k))) := by
        filter_upwards [hH_Fk_pos_ev] with k hk
        simp [ne_of_gt hk]
      have hSeqTend : Tendsto
          (fun k : ℕ =>
            (if H (F (mseq k)) = 0 then (0 : ENNReal)
              else ENNReal.ofReal (L (F (mseq k)) ^ 2 / H (F (mseq k)))))
          atTop (𝓝 (ENNReal.ofReal (L u ^ 2 / H u))) :=
        hENNReal_tend.congr' hSeqEq.symm
      have hterms_le : ∀ k : ℕ,
          (if H (F (mseq k)) = 0 then (0 : ENNReal)
            else ENNReal.ofReal (L (F (mseq k)) ^ 2 / H (F (mseq k)))) ≤ S := by
        intro k
        exact le_iSup (fun m : ℕ =>
          if H (F m) = 0 then (0 : ENNReal)
          else ENNReal.ofReal (L (F m) ^ 2 / H (F m))) (mseq k)
      have hle_S : ENNReal.ofReal (L u ^ 2 / H u) ≤ S :=
        le_of_tendsto hSeqTend (Eventually.of_forall hterms_le)
      simpa [u] using hle_S
    have hENNReal_Qf_tend : Tendsto
        (fun n : ℕ => ENNReal.ofReal (L (f n) ^ 2 / H (f n)))
        atTop (𝓝 (ENNReal.ofReal E)) := by
      have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hQf_tend
      simpa [Function.comp_def] using hcomp
    have hpoint_ev : ∀ᶠ n in atTop,
        ENNReal.ofReal (L (f n) ^ 2 / H (f n)) ≤ S := by
      filter_upwards [hHf_pos_ev] with n hn
      exact hpoint_le n hn
    have hLower : ENNReal.ofReal E ≤ S :=
      le_of_tendsto hENNReal_Qf_tend hpoint_ev
    exact le_antisymm hLower hSup_le
  /- @proof-region region.target-node.session.5fd06aa29eae8561 end -/

end Statlib.Imported

