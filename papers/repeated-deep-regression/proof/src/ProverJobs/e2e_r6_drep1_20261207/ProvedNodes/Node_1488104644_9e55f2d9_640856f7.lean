import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_1611395685_d4ad9fe9_2a3fda2e
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_3049548689_1856158b_b4fb4c1f

namespace PaperProofTasks.e2e_r6_drep1_20261207


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported
open Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1488104644_9e55f2d9 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
    (Px : Measure 𝒳) [IsProbabilityMeasure Px]
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (b2 b3 : ℝ)
    (X : Ωp → Fin n → Fin m → 𝒳) (U : Ωp → Fin n → 𝒳 → ℝ)
    (ε Y : Ωp → Fin n → Fin m → ℝ) (f0 : 𝒳 → ℝ)
    (hmodel : RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0),
    (∀ i : Fin n,
      Integrable (fun p : Ωp × 𝒳 => (U p.1 i p.2) ^ 2) (μ.prod Px) ∧
      ∫ p : Ωp × 𝒳, (U p.1 i p.2) ^ 2 ∂(μ.prod Px) ≤ b2 ^ 2) ∧
    (∀ i i' : Fin n, i ≠ i' →
      Integrable (fun p : Ωp × 𝒳 => U p.1 i p.2 * U p.1 i' p.2) (μ.prod Px) ∧
      ∫ p : Ωp × 𝒳, U p.1 i p.2 * U p.1 i' p.2 ∂(μ.prod Px) = 0) := by
  /- @proof-region region.target-node.session.400874dfb2d6d872 begin -/
  intro 𝒳 _ _ Px _ n m hn hm Ωp _ μ _ b2 b3 X U ε Y f0 hmodel
  obtain ⟨-, -, hXmeas, hUint, hUcenter, hUiIndep, -, -, hUjoint, hUslice, -, -, -,
    hXlaw, hb2nn, hUXmeas, hUXexpint, hUXexple, hb2zero, -, -, -, -, -, -, -, -,
    hIndep⟩ := hmodel
  classical
  have hm0 : 0 < m := by omega
  let j₀ : Fin m := ⟨0, hm0⟩
  have hDmeas : ∀ i : Fin n, Measurable (fun ω => X ω i j₀) := fun i => hXmeas i j₀
  have hdiag : ∀ i : Fin n, Integrable (fun p : Ωp × 𝒳 => (U p.1 i p.2) ^ 2) (μ.prod Px) ∧
      ∫ p : Ωp × 𝒳, (U p.1 i p.2) ^ 2 ∂(μ.prod Px) ≤ b2 ^ 2 := by
    intro i
    have hZmeas : Measurable (fun ω => U ω i (X ω i j₀)) := hUXmeas i j₀
    have hdm : Measurable (fun ω => X ω i j₀) := hDmeas i
    have hZ : Integrable (fun ω => (U ω i (X ω i j₀)) ^ 2) μ ∧
        (∫ ω, (U ω i (X ω i j₀)) ^ 2 ∂μ) ≤ b2 ^ 2 := by
      rcases eq_or_lt_of_le hb2nn with hb2e | hb2pos
      · have hb2eq : b2 = 0 := hb2e.symm
        have haezero : (fun ω => U ω i (X ω i j₀)) =ᵐ[μ] 0 := hb2zero hb2eq i j₀
        have hcongr : (fun ω => (U ω i (X ω i j₀)) ^ 2) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
          filter_upwards [haezero] with ω hω
          simp [hω]
        have hzero : (∫ ω, (U ω i (X ω i j₀)) ^ 2 ∂μ) = 0 := by
          rw [MeasureTheory.integral_congr_ae hcongr]
          simp
        constructor
        · exact (MeasureTheory.integrable_const (0 : ℝ)).congr hcongr.symm
        · rw [hzero, hb2eq]
          simp
      · have hexp_nn : 0 ≤ᶠ[ae μ] (fun ω => Real.exp (|U ω i (X ω i j₀)| / b2)) :=
          Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le)
        have hExpLint : (∫⁻ ω, ENNReal.ofReal (Real.exp (|U ω i (X ω i j₀)| / b2)) ∂μ)
            ≤ ENNReal.ofReal 2 := by
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hUXexpint i j₀) hexp_nn]
          exact ENNReal.ofReal_le_ofReal (hUXexple i j₀)
        exact statopia_math_node_3049548689_1856158b μ
          (fun ω => U ω i (X ω i j₀)) b2 hb2pos hZmeas hExpLint
    have hFmeas := ENNReal.measurable_ofReal.comp ((hUslice i).mul (hUslice i))
    have hIndepFun : IndepFun (fun ω => fun x => U ω i x) (fun ω => X ω i j₀) μ := by
      have h02 : IndepFun (fun ω => fun p : Fin n × Fin m => X ω p.1 p.2)
          (fun ω => fun i' : Fin n => fun x => U ω i' x) μ := by
        simpa [triple] using hIndep.indep (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide)
      have hφ : Measurable (fun (v : Fin n × Fin m → 𝒳) => v (i, j₀)) :=
        measurable_pi_apply (i, j₀)
      have hψ : Measurable (fun (w : Fin n → 𝒳 → ℝ) => w i) := measurable_pi_apply i
      have hc := h02.comp (φ := fun (v : Fin n × Fin m → 𝒳) => v (i, j₀))
        (ψ := fun (w : Fin n → 𝒳 → ℝ) => w i) hφ hψ
      simpa only [Function.comp_def] using hc.symm
    have hIndepSet : ∀ S : Set Ωp,
        MeasurableSet[MeasurableSpace.comap (fun ω => fun x => U ω i x)
          (inferInstance : MeasurableSpace (𝒳 → ℝ))] S →
        ∀ B : Set 𝒳, MeasurableSet B →
          μ (S ∩ (fun ω => X ω i j₀) ⁻¹' B) = μ S * μ ((fun ω => X ω i j₀) ⁻¹' B) := by
      intro S hS B hB
      have hB' : MeasurableSet[MeasurableSpace.comap (fun ω => X ω i j₀)
          (inferInstance : MeasurableSpace 𝒳)] ((fun ω => X ω i j₀) ⁻¹' B) := by
        first
          | exact ⟨B, hB, rfl⟩
          | (rw [MeasurableSpace.comap_eq_generateFrom]
             exact MeasurableSpace.measurableSet_generateFrom ⟨B, hB, rfl⟩)
          | measurability
      first
        | exact hIndepFun.meas_inter hS hB'
        | exact hIndepFun S ((fun ω => X ω i j₀) ⁻¹' B) hS hB'
    have hΦmeas : Measurable (fun ω => fun x => U ω i x) := by
      rw [measurable_pi_iff]
      intro x
      have hpair : Measurable (fun ω : Ωp => (ω, x)) := measurable_prodMk_right
      exact (hUjoint i).comp hpair
    have hDmap : Measurable (fun p : Ωp × 𝒳 => ((fun ω => fun x => U ω i x) p.1, p.2)) := by
      measurability
    have hsub : MeasurableSpace.prod
        (MeasurableSpace.comap (fun ω => fun x => U ω i x)
          (inferInstance : MeasurableSpace (𝒳 → ℝ))) (inferInstance : MeasurableSpace 𝒳)
        ≤ MeasurableSpace.prod (inferInstance : MeasurableSpace Ωp)
          (inferInstance : MeasurableSpace 𝒳) := by
      have hle : MeasurableSpace.comap
            (Prod.map (fun ω => fun x => U ω i x) (id : 𝒳 → 𝒳))
          (MeasurableSpace.prod (inferInstance : MeasurableSpace (𝒳 → ℝ))
            (inferInstance : MeasurableSpace 𝒳))
          ≤ MeasurableSpace.prod (inferInstance : MeasurableSpace Ωp)
            (inferInstance : MeasurableSpace 𝒳) :=
        measurable_iff_comap_le.mp hDmap
      rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id] at hle
      exact hle
    have htransfer : ∫⁻ p : Ωp × 𝒳, ENNReal.ofReal (U p.1 i p.2 * U p.1 i p.2) ∂(μ.prod Px)
        = ∫⁻ ω, ENNReal.ofReal (U ω i (X ω i j₀) * U ω i (X ω i j₀)) ∂μ :=
      (statopia_math_node_1611395685_d4ad9fe9 μ Px (fun ω => fun x => U ω i x)
        (fun ω => X ω i j₀) hdm (hXlaw (i, j₀)) hIndepSet (hUslice i) hsub
        (fun p : Ωp × 𝒳 => ENNReal.ofReal (U p.1 i p.2 * U p.1 i p.2)) hFmeas).1
    have hZint' : Integrable (fun ω => U ω i (X ω i j₀) * U ω i (X ω i j₀)) μ := by
      simpa only [pow_two] using hZ.1
    have hZbound : (∫ ω, U ω i (X ω i j₀) * U ω i (X ω i j₀) ∂μ) ≤ b2 ^ 2 := by
      simpa only [pow_two] using hZ.2
    have hZmul_nn : 0 ≤ᶠ[ae μ] (fun ω => U ω i (X ω i j₀) * U ω i (X ω i j₀)) :=
      Filter.Eventually.of_forall (fun ω => mul_self_nonneg _)
    have hZlin : (∫⁻ ω, ENNReal.ofReal (U ω i (X ω i j₀) * U ω i (X ω i j₀)) ∂μ)
        = ENNReal.ofReal (∫ ω, U ω i (X ω i j₀) * U ω i (X ω i j₀) ∂μ) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hZint' hZmul_nn).symm
    have hmul_meas : Measurable (fun p : Ωp × 𝒳 => U p.1 i p.2 * U p.1 i p.2) :=
      (hUjoint i).mul (hUjoint i)
    have hmul_aes : AEStronglyMeasurable
        (fun p : Ωp × 𝒳 => U p.1 i p.2 * U p.1 i p.2) (μ.prod Px) :=
      hmul_meas.aestronglyMeasurable
    have hlin_ne_top :
        (∫⁻ p : Ωp × 𝒳, ENNReal.ofReal (U p.1 i p.2 * U p.1 i p.2) ∂(μ.prod Px)) ≠ ⊤ := by
      rw [htransfer, hZlin]
      exact ENNReal.ofReal_ne_top
    have hT_int' : Integrable (fun p : Ωp × 𝒳 => U p.1 i p.2 * U p.1 i p.2) (μ.prod Px) :=
      (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hmul_aes
        (Filter.Eventually.of_forall (fun p => mul_self_nonneg _))).mp hlin_ne_top
    have hT_int : Integrable (fun p : Ωp × 𝒳 => (U p.1 i p.2) ^ 2) (μ.prod Px) := by
      simpa only [pow_two] using hT_int'
    refine ⟨hT_int, ?_⟩
    have hval : (∫ p : Ωp × 𝒳, U p.1 i p.2 * U p.1 i p.2 ∂(μ.prod Px))
        = (∫⁻ p : Ωp × 𝒳, ENNReal.ofReal (U p.1 i p.2 * U p.1 i p.2) ∂(μ.prod Px)).toReal :=
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall (fun p => mul_self_nonneg _)) hmul_aes
    have hgoal : (∫ p : Ωp × 𝒳, (U p.1 i p.2) ^ 2 ∂(μ.prod Px))
        = ∫ p : Ωp × 𝒳, U p.1 i p.2 * U p.1 i p.2 ∂(μ.prod Px) := by
      simp only [pow_two]
    rw [hgoal, hval, htransfer, hZlin,
      ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg (fun ω => mul_self_nonneg _))]
    exact hZbound
  constructor
  · exact hdiag
  · intro i i' hne
    have hx : ∀ x : 𝒳, (∫ ω, U ω i x * U ω i' x ∂μ) = 0 := by
      intro x
      have hind : IndepFun (fun ω => U ω i x) (fun ω => U ω i' x) μ := by
        have h0 := hUiIndep.indepFun hne
        have hφ : Measurable (fun (w : 𝒳 → ℝ) => w x) := measurable_pi_apply x
        have hc := h0.comp (φ := fun (w : 𝒳 → ℝ) => w x) (ψ := fun (w : 𝒳 → ℝ) => w x)
          hφ hφ
        simpa only [Function.comp_def] using hc
      have hmul := hind.integral_mul_eq_mul_integral
        (hUint i x).aestronglyMeasurable (hUint i' x).aestronglyMeasurable
      simpa [Pi.mul_apply, hUcenter i x, hUcenter i' x] using hmul
    have hbound : ∀ p : Ωp × 𝒳,
        ‖U p.1 i p.2 * U p.1 i' p.2‖ ≤ 2⁻¹ * (U p.1 i p.2) ^ 2 + 2⁻¹ * (U p.1 i' p.2) ^ 2 := by
      intro p
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|U p.1 i p.2| - |U p.1 i' p.2|), sq_abs (U p.1 i p.2),
        sq_abs (U p.1 i' p.2), abs_nonneg (U p.1 i p.2), abs_nonneg (U p.1 i' p.2)]
    have hprod_int : Integrable (fun p : Ωp × 𝒳 => U p.1 i p.2 * U p.1 i' p.2) (μ.prod Px) := by
      refine (((hdiag i).1.const_mul (2⁻¹)).add ((hdiag i').1.const_mul (2⁻¹))).mono' ?_ ?_
      · exact ((hUjoint i).mul (hUjoint i')).aestronglyMeasurable
      · filter_upwards with p using hbound p
    refine ⟨hprod_int, ?_⟩
    rw [MeasureTheory.integral_prod_symm
      (fun p : Ωp × 𝒳 => U p.1 i p.2 * U p.1 i' p.2) hprod_int]
    simp only [hx, MeasureTheory.integral_zero]
  /- @proof-region region.target-node.session.400874dfb2d6d872 end -/

end

end Statlib.Imported

