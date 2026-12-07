import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_3267877767_c1abf523_4027ba21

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
theorem statopia_math_node_890507745_2140b4eb : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
    (Px : Measure 𝒳) [IsProbabilityMeasure Px]
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (b2 b3 : ℝ) (f0 : 𝒳 → ℝ)
    (X : Ωp → Fin n → Fin m → 𝒳) (U : Ωp → Fin n → 𝒳 → ℝ)
    (ε Y : Ωp → Fin n → Fin m → ℝ)
    (hmodel : RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0)
    (β : ℝ) (hβ : 0 ≤ β) (ψ : 𝒳 → ℝ) (hψ : Measurable ψ)
    (C : ℝ) (hC : 0 ≤ C) (hψC : ∀ x, |ψ x| ≤ C),
    let w : Ωp → Fin n → 𝒳 → ℝ := fun ω i x => Real.sign (U ω i x) * min |U ω i x| β;
    let mm : Ωp → Fin n → ℝ := fun ω i => ∫ x, w ω i x * ψ x ∂Px;
    ∀ i : Fin n, ∀ j : Fin m,
      (Measurable (fun ω => mm ω i) ∧
        Measurable (fun ω => w ω i (X ω i j) * ψ (X ω i j)) ∧
        (∀ ω, |mm ω i| ≤ β * C) ∧
        (∀ ω, |w ω i (X ω i j) * ψ (X ω i j)| ≤ β * C)) ∧
      (Integrable (fun ω => mm ω i) μ ∧
        Integrable (fun ω => w ω i (X ω i j) * ψ (X ω i j)) μ ∧
        ∫ ω, w ω i (X ω i j) * ψ (X ω i j) ∂μ = ∫ ω, mm ω i ∂μ) ∧
      (Integrable (fun ω => (w ω i (X ω i j) * ψ (X ω i j) - mm ω i) ^ 2) μ ∧
        ∫ ω, (w ω i (X ω i j) * ψ (X ω i j) - mm ω i) ^ 2 ∂μ
          ≤ β ^ 2 * ∫ x, (ψ x) ^ 2 ∂Px) := by
  /- @proof-region region.target-node.session.7ada09de5862bd7d begin -/
  intro 𝒳 _ _ Px _ n m hn hm Ωp _ μ _ b2 b3 f0 X U ε Y hmodel β hβ ψ hψ C hC hψC w mm i j
  obtain ⟨-, -, hX_meas, -, -, -, -, -, hU_meas, hU_slice, -, -, -, hX_law, hrest⟩ := hmodel
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hIndep3⟩ := hrest
  have hUjoint : Measurable (fun p : Ωp × 𝒳 => U p.1 i p.2) := hU_meas i
  have hsign : Measurable (fun t : ℝ => Real.sign t) := by
    have h : (fun t : ℝ => Real.sign t)
        = fun t => if t < 0 then (-1 : ℝ) else if 0 < t then 1 else 0 := by
      funext t
      rcases lt_trichotomy t 0 with h | h | h
      · rw [if_pos h, Real.sign_of_neg h]
      · subst h
        rw [if_neg (lt_irrefl (0 : ℝ)), if_neg (lt_irrefl (0 : ℝ)), Real.sign_zero]
      · rw [if_neg (not_lt.mpr h.le), if_pos h, Real.sign_of_pos h]
    rw [h]
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hclip : Measurable (fun t : ℝ => Real.sign t * min |t| β) :=
    hsign.mul (measurable_id.abs.min measurable_const)
  have hsec : ∀ x : 𝒳, Measurable (fun ω : Ωp => U ω i x) := by
    intro x
    exact hUjoint.comp (measurable_prodMk_right (y := x))
  have hband_meas : Measurable (fun ω : Ωp => fun x : 𝒳 => U ω i x) :=
    measurable_pi_iff.2 hsec
  have hm_le : MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
      (inferInstance : MeasurableSpace (𝒳 → ℝ)) ≤ ‹MeasurableSpace Ωp› :=
    measurable_iff_comap_le.1 hband_meas
  have htrip2 : ∀ (a b c : MeasurableSpace Ωp), triple a b c (2 : Fin 3) = c := by
    intro a b c
    show (if (2 : Fin 3) = (0 : Fin 3) then a
      else if (2 : Fin 3) = (1 : Fin 3) then b else c) = c
    rw [if_neg (show ¬ ((2 : Fin 3) = (0 : Fin 3)) from by decide),
      if_neg (show ¬ ((2 : Fin 3) = (1 : Fin 3)) from by decide)]
  have htrip0 : ∀ (a b c : MeasurableSpace Ωp), triple a b c (0 : Fin 3) = a := by
    intro a b c
    show (if (0 : Fin 3) = (0 : Fin 3) then a
      else if (0 : Fin 3) = (1 : Fin 3) then b else c) = a
    rw [if_pos rfl]
  have hind_pair : Indep
      (MeasurableSpace.comap (fun ω => fun k : Fin n => fun x => U ω k x)
        (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)))
      (MeasurableSpace.comap (fun ω => fun p : Fin n × Fin m => X ω p.1 p.2)
        (inferInstance : MeasurableSpace (Fin n × Fin m → 𝒳))) μ := by
    have h := hIndep3.indep (i := (2 : Fin 3)) (j := (0 : Fin 3)) (by decide)
    rwa [htrip2, htrip0] at h
  have hmU' : MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
      (inferInstance : MeasurableSpace (𝒳 → ℝ))
      ≤ MeasurableSpace.comap (fun ω => fun k : Fin n => fun x => U ω k x)
        (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)) := by
    have h1 : MeasurableSpace.comap (fun (v : Fin n → 𝒳 → ℝ) => v i)
        (inferInstance : MeasurableSpace (𝒳 → ℝ))
        ≤ (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)) :=
      measurable_iff_comap_le.1 (measurable_pi_iff.1 measurable_id i)
    have key : MeasurableSpace.comap ((fun (v : Fin n → 𝒳 → ℝ) => v i) ∘ (fun ω k x => U ω k x))
        (inferInstance : MeasurableSpace (𝒳 → ℝ))
        ≤ MeasurableSpace.comap (fun ω => fun k : Fin n => fun x => U ω k x)
          (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)) := by
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono h1
    exact key
  have hmA' : MeasurableSpace.comap (fun ω => X ω i j) ‹MeasurableSpace 𝒳›
      ≤ MeasurableSpace.comap (fun ω => fun p : Fin n × Fin m => X ω p.1 p.2)
        (inferInstance : MeasurableSpace (Fin n × Fin m → 𝒳)) := by
    have h1 : MeasurableSpace.comap (fun (v : Fin n × Fin m → 𝒳) => v (i, j))
        (inferInstance : MeasurableSpace 𝒳)
        ≤ (inferInstance : MeasurableSpace (Fin n × Fin m → 𝒳)) :=
      measurable_iff_comap_le.1 (measurable_pi_iff.1 measurable_id (i, j))
    have key : MeasurableSpace.comap
        ((fun (v : Fin n × Fin m → 𝒳) => v (i, j)) ∘ (fun ω p => X ω p.1 p.2))
        (inferInstance : MeasurableSpace 𝒳)
        ≤ MeasurableSpace.comap (fun ω => fun p : Fin n × Fin m => X ω p.1 p.2)
          (inferInstance : MeasurableSpace (Fin n × Fin m → 𝒳)) := by
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono h1
    exact key
  have hZ : Measurable (fun ω => X ω i j) := hX_meas i j
  have hZlaw : Measure.map (fun ω => X ω i j) μ = Px := hX_law (i, j)
  have hind : Indep
      (MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
        (inferInstance : MeasurableSpace (𝒳 → ℝ)))
      (MeasurableSpace.comap (fun ω => X ω i j) ‹MeasurableSpace 𝒳›) μ := by
    intro s t hs ht
    exact hind_pair s t (hmU' s hs) (hmA' t ht)
  have hsign_le : ∀ t : ℝ, |Real.sign t| ≤ 1 := by
    intro t
    obtain hs | hs0 | hs1 := Real.sign_apply_eq t
    · rw [hs]; norm_num
    · rw [hs0]; norm_num
    · rw [hs1]; norm_num
  have hmin_le : ∀ t : ℝ, |min |t| β| ≤ β := by
    intro t
    rw [abs_of_nonneg (le_min (abs_nonneg t) hβ)]
    exact min_le_right _ _
  have hw_bound : ∀ ω k x, |w ω k x| ≤ β := by
    intro ω k x
    show |Real.sign (U ω k x) * min |U ω k x| β| ≤ β
    rw [abs_mul]
    calc |Real.sign (U ω k x)| * |min |U ω k x| β| ≤ 1 * β :=
          mul_le_mul (hsign_le _) (hmin_le _) (abs_nonneg _) zero_le_one
      _ = β := one_mul β
  have hK₁ : ∀ ω x, |w ω i x * ψ x| ≤ β * C := by
    intro ω x
    rw [abs_mul]
    exact mul_le_mul (hw_bound ω i x) (hψC x) (abs_nonneg _) hβ
  have hGamb : Measurable (fun p : Ωp × 𝒳 => w p.1 i p.2 * ψ p.2) := by
    have h1 : Measurable (fun p : Ωp × 𝒳 => w p.1 i p.2) := by
      show Measurable (fun p : Ωp × 𝒳 => Real.sign (U p.1 i p.2) * min |U p.1 i p.2| β)
      exact hclip.comp hUjoint
    exact h1.mul (hψ.comp measurable_snd)
  have hξ_meas : Measurable (fun ω => w ω i (X ω i j) * ψ (X ω i j)) :=
    hGamb.comp (Measurable.prodMk measurable_id hZ)
  have hG₁ : @Measurable (Ωp × 𝒳) ℝ
      ((MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
        (inferInstance : MeasurableSpace (𝒳 → ℝ))).prod ‹MeasurableSpace 𝒳›)
      (inferInstance : MeasurableSpace ℝ)
      (fun p : Ωp × 𝒳 => w p.1 i p.2 * ψ p.2) := by
    letI : MeasurableSpace Ωp := MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
      (inferInstance : MeasurableSpace (𝒳 → ℝ))
    have hU' : Measurable (fun p : Ωp × 𝒳 => U p.1 i p.2) := hU_slice i
    have h1 : Measurable (fun p : Ωp × 𝒳 => w p.1 i p.2) := by
      show Measurable (fun p : Ωp × 𝒳 => Real.sign (U p.1 i p.2) * min |U p.1 i p.2| β)
      exact hclip.comp hU'
    exact h1.mul (hψ.comp measurable_snd)
  have hmain1 := statopia_math_node_3267877767_c1abf523
    (m := MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
      (inferInstance : MeasurableSpace (𝒳 → ℝ)))
    hm_le (fun ω => X ω i j) hZ hZlaw hind
    (fun p : Ωp × 𝒳 => w p.1 i p.2 * ψ p.2) hG₁ (β * C) hK₁
  obtain ⟨hint1, hbd1, hmm_m, hmm_meas, hmm_bd, hmm_int, hid1, hfin1⟩ := hmain1
  have hG₂ : @Measurable (Ωp × 𝒳) ℝ
      ((MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
        (inferInstance : MeasurableSpace (𝒳 → ℝ))).prod ‹MeasurableSpace 𝒳›)
      (inferInstance : MeasurableSpace ℝ)
      (fun p : Ωp × 𝒳 => (w p.1 i p.2 * ψ p.2) ^ 2) := by
    simpa only [pow_two] using hG₁.mul hG₁
  have hK₂ : ∀ ω x, |(w ω i x * ψ x) ^ 2| ≤ (β * C) ^ 2 := by
    intro ω x
    rw [abs_pow]
    nlinarith [hK₁ ω x, abs_nonneg (w ω i x * ψ x), mul_nonneg hβ hC]
  have hG₃ : @Measurable (Ωp × 𝒳) ℝ
      ((MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
        (inferInstance : MeasurableSpace (𝒳 → ℝ))).prod ‹MeasurableSpace 𝒳›)
      (inferInstance : MeasurableSpace ℝ)
      (fun p : Ωp × 𝒳 => (w p.1 i p.2 * ψ p.2) * mm p.1 i) := by
    letI : MeasurableSpace Ωp := MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
      (inferInstance : MeasurableSpace (𝒳 → ℝ))
    have h1 : Measurable (fun p : Ωp × 𝒳 => mm p.1 i) := hmm_m.comp measurable_fst
    exact hG₁.mul h1
  have hK₃ : ∀ ω x, |(w ω i x * ψ x) * mm ω i| ≤ (β * C) * (β * C) := by
    intro ω x
    rw [abs_mul]
    exact mul_le_mul (hK₁ ω x) (hmm_bd ω) (abs_nonneg _) (mul_nonneg hβ hC)
  have hmain2 := statopia_math_node_3267877767_c1abf523
    (m := MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
      (inferInstance : MeasurableSpace (𝒳 → ℝ)))
    hm_le (fun ω => X ω i j) hZ hZlaw hind
    (fun p : Ωp × 𝒳 => (w p.1 i p.2 * ψ p.2) ^ 2) hG₂ ((β * C) ^ 2) hK₂
  have hmain3 := statopia_math_node_3267877767_c1abf523
    (m := MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
      (inferInstance : MeasurableSpace (𝒳 → ℝ)))
    hm_le (fun ω => X ω i j) hZ hZlaw hind
    (fun p : Ωp × 𝒳 => (w p.1 i p.2 * ψ p.2) * mm p.1 i) hG₃ ((β * C) * (β * C)) hK₃
  obtain ⟨hint2, -, -, -, -, -, hid2, -⟩ := hmain2
  obtain ⟨hint3, -, -, -, -, -, hid3, -⟩ := hmain3
  refine ⟨⟨hmm_meas, hξ_meas, hmm_bd, hbd1⟩, ⟨hmm_int, hint1, hid1⟩, ?_, ?_⟩
  · have hG₄ : @Measurable (Ωp × 𝒳) ℝ
        ((MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
          (inferInstance : MeasurableSpace (𝒳 → ℝ))).prod ‹MeasurableSpace 𝒳›)
        (inferInstance : MeasurableSpace ℝ)
        (fun p : Ωp × 𝒳 => (w p.1 i p.2 * ψ p.2 - mm p.1 i) ^ 2) := by
      letI : MeasurableSpace Ωp := MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
        (inferInstance : MeasurableSpace (𝒳 → ℝ))
      have h1 : Measurable (fun p : Ωp × 𝒳 => mm p.1 i) := hmm_m.comp measurable_fst
      simpa only [pow_two] using (hG₁.sub h1).mul (hG₁.sub h1)
    have hK₄ : ∀ ω x, |(w ω i x * ψ x - mm ω i) ^ 2| ≤ (2 * (β * C)) ^ 2 := by
      intro ω x
      rw [abs_pow]
      have h2 : |w ω i x * ψ x - mm ω i| ≤ 2 * (β * C) := by
        have h3 : |w ω i x * ψ x - mm ω i| ≤ |w ω i x * ψ x| + |mm ω i| := by
          simpa using abs_add_le (w ω i x * ψ x) (-(mm ω i))
        linarith [h3, hK₁ ω x, hmm_bd ω]
      nlinarith [h2, abs_nonneg (w ω i x * ψ x - mm ω i), mul_nonneg hβ hC]
    have hmain4 := statopia_math_node_3267877767_c1abf523
      (m := MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
        (inferInstance : MeasurableSpace (𝒳 → ℝ)))
      hm_le (fun ω => X ω i j) hZ hZlaw hind
      (fun p : Ωp × 𝒳 => (w p.1 i p.2 * ψ p.2 - mm p.1 i) ^ 2) hG₄ ((2 * (β * C)) ^ 2) hK₄
    exact hmain4.1
  · have hξ2_int : Integrable (fun ω => (w ω i (X ω i j) * ψ (X ω i j)) ^ 2) μ := hint2
    have hξmm_int : Integrable (fun ω => (w ω i (X ω i j) * ψ (X ω i j)) * mm ω i) μ := hint3
    have hmm2_meas : Measurable (fun ω => (mm ω i) ^ 2) := by
      simpa only [pow_two] using hmm_meas.mul hmm_meas
    have hmm2_int : Integrable (fun ω => (mm ω i) ^ 2) μ := by
      refine MeasureTheory.Integrable.of_bound hmm2_meas.aestronglyMeasurable ((β * C) ^ 2) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      obtain ⟨h1, h2⟩ := abs_le.mp (hmm_bd ω)
      nlinarith [h1, h2, mul_nonneg hβ hC]
    have hid3' : ∫ ω, (w ω i (X ω i j) * ψ (X ω i j)) * mm ω i ∂μ
        = ∫ ω, (mm ω i) ^ 2 ∂μ := by
      rw [hid3]
      apply integral_congr_ae
      filter_upwards with ω
      rw [MeasureTheory.integral_mul_const]
      ring
    have hpt : ∀ ω, (w ω i (X ω i j) * ψ (X ω i j) - mm ω i) ^ 2
        = ((w ω i (X ω i j) * ψ (X ω i j)) ^ 2
            - 2 * ((w ω i (X ω i j) * ψ (X ω i j)) * mm ω i)) + (mm ω i) ^ 2 := by
      intro ω; ring
    have hi1 : Integrable (fun ω => (w ω i (X ω i j) * ψ (X ω i j)) ^ 2
        - 2 * ((w ω i (X ω i j) * ψ (X ω i j)) * mm ω i)) μ :=
      hξ2_int.sub (hξmm_int.const_mul 2)
    have hexp : ∫ ω, (w ω i (X ω i j) * ψ (X ω i j) - mm ω i) ^ 2 ∂μ
        = ∫ ω, (w ω i (X ω i j) * ψ (X ω i j)) ^ 2 ∂μ - ∫ ω, (mm ω i) ^ 2 ∂μ := by
      calc ∫ ω, (w ω i (X ω i j) * ψ (X ω i j) - mm ω i) ^ 2 ∂μ
          = ∫ ω, ((w ω i (X ω i j) * ψ (X ω i j)) ^ 2
              - 2 * ((w ω i (X ω i j) * ψ (X ω i j)) * mm ω i)) + (mm ω i) ^ 2 ∂μ := by
            congr 1
            funext ω
            exact hpt ω
        _ = (∫ ω, ((w ω i (X ω i j) * ψ (X ω i j)) ^ 2
              - 2 * ((w ω i (X ω i j) * ψ (X ω i j)) * mm ω i)) ∂μ) + ∫ ω, (mm ω i) ^ 2 ∂μ :=
            integral_add hi1 hmm2_int
        _ = ((∫ ω, (w ω i (X ω i j) * ψ (X ω i j)) ^ 2 ∂μ)
              - ∫ ω, 2 * ((w ω i (X ω i j) * ψ (X ω i j)) * mm ω i) ∂μ) + ∫ ω, (mm ω i) ^ 2 ∂μ := by
            rw [integral_sub hξ2_int (hξmm_int.const_mul 2)]
        _ = ((∫ ω, (w ω i (X ω i j) * ψ (X ω i j)) ^ 2 ∂μ)
              - 2 * ∫ ω, (w ω i (X ω i j) * ψ (X ω i j)) * mm ω i ∂μ) + ∫ ω, (mm ω i) ^ 2 ∂μ := by
            rw [integral_const_mul]
        _ = ((∫ ω, (w ω i (X ω i j) * ψ (X ω i j)) ^ 2 ∂μ)
              - 2 * ∫ ω, (mm ω i) ^ 2 ∂μ) + ∫ ω, (mm ω i) ^ 2 ∂μ := by
            rw [hid3']
        _ = ∫ ω, (w ω i (X ω i j) * ψ (X ω i j)) ^ 2 ∂μ - ∫ ω, (mm ω i) ^ 2 ∂μ := by ring
    have hInt_g : Integrable (fun x : 𝒳 => β ^ 2 * (ψ x) ^ 2) Px := by
      have hgm : Measurable (fun x : 𝒳 => β ^ 2 * (ψ x) ^ 2) := by
        simpa only [← pow_two] using (hψ.mul hψ).const_mul (β ^ 2)
      refine MeasureTheory.Integrable.of_bound hgm.aestronglyMeasurable (β ^ 2 * C ^ 2) ?_
      filter_upwards with x
      have h1 : (ψ x) ^ 2 ≤ C ^ 2 := by
        obtain ⟨h2, h3⟩ := abs_le.mp (hψC x)
        nlinarith [h2, h3, hC]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [h1, sq_nonneg β]
    have hstep : ∀ ω, (∫ x, (w ω i x * ψ x) ^ 2 ∂Px) ≤ β ^ 2 * ∫ x, (ψ x) ^ 2 ∂Px := by
      intro ω
      calc ∫ x, (w ω i x * ψ x) ^ 2 ∂Px
          ≤ ∫ x, β ^ 2 * (ψ x) ^ 2 ∂Px := by
            refine integral_mono_of_nonneg (f := fun x => (w ω i x * ψ x) ^ 2)
              (g := fun x => β ^ 2 * (ψ x) ^ 2) ?_ hInt_g ?_
            · filter_upwards with x
              exact sq_nonneg _
            · filter_upwards with x
              obtain ⟨h1, h2⟩ := abs_le.mp (hw_bound ω i x)
              have h3 : 0 ≤ (β + w ω i x) * (β - w ω i x) :=
                mul_nonneg (by linarith) (by linarith)
              nlinarith [h3, sq_nonneg (ψ x)]
        _ = β ^ 2 * ∫ x, (ψ x) ^ 2 ∂Px := integral_const_mul _ _
    have hbound2 : ∫ ω, (w ω i (X ω i j) * ψ (X ω i j)) ^ 2 ∂μ ≤ β ^ 2 * ∫ x, (ψ x) ^ 2 ∂Px := by
      rw [hid2]
      calc ∫ ω, (∫ x, (w ω i x * ψ x) ^ 2 ∂Px) ∂μ
          ≤ ∫ ω, (β ^ 2 * ∫ x, (ψ x) ^ 2 ∂Px) ∂μ := by
            refine integral_mono_of_nonneg
              (f := fun ω => ∫ x, (w ω i x * ψ x) ^ 2 ∂Px)
              (g := fun _ => β ^ 2 * ∫ x, (ψ x) ^ 2 ∂Px) ?_ (integrable_const _) ?_
            · filter_upwards with ω
              exact integral_nonneg (fun x => sq_nonneg _)
            · filter_upwards with ω
              exact hstep ω
        _ = β ^ 2 * ∫ x, (ψ x) ^ 2 ∂Px := by
            rw [integral_const]
            simp
    have hmm2_nonneg : 0 ≤ ∫ ω, (mm ω i) ^ 2 ∂μ :=
      integral_nonneg (fun ω => sq_nonneg (mm ω i))
    rw [hexp]
    linarith [hbound2, hmm2_nonneg]
  /- @proof-region region.target-node.session.7ada09de5862bd7d end -/

end

end Statlib.Imported

