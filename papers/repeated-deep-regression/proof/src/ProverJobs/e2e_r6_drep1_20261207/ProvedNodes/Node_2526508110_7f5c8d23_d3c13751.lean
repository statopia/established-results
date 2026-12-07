import Statlib.Nonparametric.Approximation.Metric
import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_1692328963_d4d34168_bfad7988
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_3637666432_57f47d35_5451e183
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_4208409860_8aeb55c6_721c3f8c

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
theorem statopia_math_node_2526508110_7f5c8d23 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
    (Px : Measure 𝒳) (hPx : IsProbabilityMeasure Px)
    (𝓕 : FunctionClass 𝒳) (h𝓕 : IsMeasurableClass 𝓕)
    (f0 : 𝒳 → ℝ) (hf0 : Measurable f0)
    (b1 : ℝ) (hb1_pos : 0 < b1)
    (hb1_f0 : ∀ x, |f0 x| ≤ b1)
    (hb1_class : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ b1)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (X : Ωp → Fin n → Fin m → 𝒳)
    (hX_meas : ∀ p : Fin n × Fin m, Measurable (fun ω => X ω p.1 p.2))
    (hX_indep : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
    (φ : ℝ → ℝ) (rstar : ℝ)
    (hfix : IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X)
    (S : Set (𝒳 → ℝ)) (hScount : S.Countable) (hSF : S ⊆ 𝓕)
    (β : ℝ) (hβ : 0 ≤ β)
    (Rr : ℝ) (hRr_pos : 0 < Rr) (hRr_ge : b1 ^ 2 * rstar ≤ Rr),
    ∀ (u : Fin n → 𝒳 → ℝ), (∀ i : Fin n, Measurable (u i)) →
      ∫ xarr : Fin n → Fin m → 𝒳,
        (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
            |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  (SignType.sign (u i (xarr i j)) * min |u i (xarr i j)| β) *
                    (g.1 (xarr i j) - f0 (xarr i j))
              - (n : ℝ)⁻¹ *
                  ∑ i : Fin n,
                    ∫ x, (SignType.sign (u i x) * min |u i x| β) * (g.1 x - f0 x) ∂Px|
            / (integratedSquaredError Px g.1 f0 + Rr))
        ∂(μ.map X) ≤ 16 * β * b1 * φ (Rr / b1 ^ 2) / Rr := by
  /- @proof-region region.target-node.session.faf644aec1a98561 begin -/
  intro 𝒳 inst_meas inst_top Px hPx 𝓕 h𝓕 f0 hf0 b1 hb1_pos hb1_f0 hb1_class n m hn hm Ωp inst_measΩ μ hμ
    X hX_meas hX_indep hX_law φ rstar hfix S hScount hSF β hβ Rr hRr_pos hRr_ge u hu
  classical
  have hrstar_pos : 0 < rstar := hfix.1
  have hsubroot : IsSubRootFrom φ rstar := hfix.2.2.1
  have hφ_nonneg : ∀ r, rstar ≤ r → 0 ≤ φ r := by
    intro r hr
    have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 (lt_of_lt_of_le hrstar_pos hr)
    rcases div_nonneg_iff.mp (hsubroot.1 r hr) with ⟨h1, _⟩ | ⟨-, h2⟩
    · exact h1
    · linarith
  have hrd : ∀ g : 𝒳 → ℝ, 0 ≤ integratedSquaredError Px g f0 := fun g =>
    Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px g f0
  set W : Fin n → 𝒳 → ℝ := fun i x => ((SignType.sign (u i x) : SignType) : ℝ) * min |u i x| β with hW
  set V : (𝒳 → ℝ) → (Fin n → Fin m → 𝒳) → ℝ := fun g xarr =>
      ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, W i (xarr i j) * (g (xarr i j) - f0 (xarr i j))
        - (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, W i x * (g x - f0 x) ∂Px with hV
  set A : (𝒳 → ℝ) → (Fin n → Fin m → 𝒳) → ℝ := fun g xarr =>
      |V g xarr| / (integratedSquaredError Px g f0 + Rr) with hA
  haveI hPxfin : IsFiniteMeasure Px := ⟨by rw [hPx.measure_univ]; exact ENNReal.one_lt_top⟩
  have hcls : ∀ g ∈ 𝓕, Measurable g := fun g hg => h𝓕 g hg
  have hsign_abs : ∀ z : ℝ, |((SignType.sign z : SignType) : ℝ)| ≤ 1 := by
    intro z
    cases h : SignType.sign z <;> simp <;> norm_num
  have hsign_meas : ∀ i : Fin n, Measurable (fun x : 𝒳 => ((SignType.sign (u i x) : SignType) : ℝ)) := by
    intro i
    have hpiece : (fun x : 𝒳 => ((SignType.sign (u i x) : SignType) : ℝ))
        = fun x : 𝒳 => if u i x < 0 then (-1:ℝ) else if u i x = 0 then 0 else 1 := by
      funext x
      rcases lt_trichotomy (u i x) 0 with h | h | h
      · rw [if_pos h, sign_neg h]; simp
      · rw [if_neg (not_lt.mpr (le_of_eq h.symm)), if_pos h, h, sign_zero]; simp
      · rw [if_neg (not_lt.mpr (le_of_lt h)), if_neg (ne_of_gt h), sign_pos h]; simp
    rw [hpiece]
    refine Measurable.ite (measurableSet_lt (hu i) measurable_const) measurable_const ?_
    exact Measurable.ite ((hu i) (measurableSet_singleton 0)) measurable_const measurable_const
  have hWle : ∀ (i : Fin n) (x : 𝒳), |W i x| ≤ β := by
    intro i x
    have hm : |min |u i x| β| ≤ β := by
      rw [abs_of_nonneg (le_min (abs_nonneg _) hβ)]
      exact min_le_right _ _
    calc |W i x| = |((SignType.sign (u i x) : SignType) : ℝ)| * |min |u i x| β| := by
          simp only [hW, abs_mul]
      _ ≤ 1 * β := mul_le_mul (hsign_abs _) hm (abs_nonneg _) (by norm_num)
      _ = β := one_mul β
  have hWmeas : ∀ i : Fin n, Measurable (W i) := by
    intro i
    have hm : Measurable (fun x : 𝒳 => min |u i x| β) :=
      (continuous_abs.measurable.comp (hu i)).min measurable_const
    exact (hsign_meas i).mul hm
  have hterm_meas : ∀ (g : 𝒳 → ℝ), Measurable g → ∀ (i : Fin n) (j : Fin m),
      Measurable (fun xarr : Fin n → Fin m → 𝒳 => W i (xarr i j) * (g (xarr i j) - f0 (xarr i j))) := by
    intro g hg i j
    have hproj : Measurable (fun xarr : Fin n → Fin m → 𝒳 => xarr i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact ((hWmeas i).comp hproj).mul ((hg.sub hf0).comp hproj)
  have hVmeas : ∀ (g : 𝒳 → ℝ), Measurable g → Measurable (fun xarr : Fin n → Fin m → 𝒳 => V g xarr) := by
    intro g hg
    have hS : Measurable (fun xarr : Fin n → Fin m → 𝒳 =>
        ∑ i : Fin n, ∑ j : Fin m, W i (xarr i j) * (g (xarr i j) - f0 (xarr i j))) := by
      refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
      exact Finset.measurable_sum Finset.univ (fun j _ => hterm_meas g hg i j)
    exact (measurable_const.mul hS).sub measurable_const
  have hAmeas : ∀ g ∈ 𝓕, Measurable (fun xarr : Fin n → Fin m → 𝒳 => A g xarr) := by
    intro g hg
    have h1 : Measurable (fun xarr : Fin n → Fin m → 𝒳 => |V g xarr|) :=
      continuous_abs.measurable.comp (hVmeas g (hcls g hg))
    exact h1.div_const _
  have hInt_bound : ∀ (g : 𝒳 → ℝ) (hg : g ∈ 𝓕) (i : Fin n),
      |∫ x, W i x * (g x - f0 x) ∂Px| ≤ 2 * β * b1 := by
    intro g hg i
    have hgm : Measurable (fun x : 𝒳 => W i x * (g x - f0 x)) :=
      (hWmeas i).mul ((hcls g hg).sub hf0)
    have hb : ∀ x : 𝒳, |W i x * (g x - f0 x)| ≤ 2 * β * b1 := by
      intro x
      have h1 : |g x - f0 x| ≤ 2 * b1 := by
        calc |g x - f0 x| ≤ |g x| + |f0 x| := abs_sub _ _
          _ ≤ b1 + b1 := by linarith [hb1_class g hg x, hb1_f0 x]
          _ = 2 * b1 := by ring
      rw [abs_mul]
      calc |W i x| * |g x - f0 x| ≤ β * (2 * b1) := mul_le_mul (hWle i x) h1 (abs_nonneg _) hβ
        _ = 2 * β * b1 := by ring
    have hInt : MeasureTheory.Integrable (fun x : 𝒳 => W i x * (g x - f0 x)) Px :=
      MeasureTheory.Integrable.of_bound hgm.aestronglyMeasurable (2 * β * b1)
        (by filter_upwards with x; rw [Real.norm_eq_abs]; exact hb x)
    calc |∫ x, W i x * (g x - f0 x) ∂Px| ≤ ∫ x, |W i x * (g x - f0 x)| ∂Px :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ x, (2 * β * b1) ∂Px := by
          refine MeasureTheory.integral_mono hInt.abs (MeasureTheory.integrable_const _) (fun x => hb x)
      _ = 2 * β * b1 := by
          rw [MeasureTheory.integral_const, smul_eq_mul]
          have huniv : Px.real Set.univ = 1 := by
            rw [MeasureTheory.measureReal_def, hPx.measure_univ]
            simp
          rw [huniv, one_mul]
  have hVle : ∀ (g : 𝒳 → ℝ) (hg : g ∈ 𝓕) (xarr : Fin n → Fin m → 𝒳), |V g xarr| ≤ 4 * β * b1 := by
    intro g hg xarr
    have hψ : ∀ x : 𝒳, |g x - f0 x| ≤ 2 * b1 := by
      intro x
      calc |g x - f0 x| ≤ |g x| + |f0 x| := abs_sub _ _
        _ ≤ b1 + b1 := by linarith [hb1_class g hg x, hb1_f0 x]
        _ = 2 * b1 := by ring
    have hterm : ∀ (i : Fin n) (j : Fin m), |W i (xarr i j) * (g (xarr i j) - f0 (xarr i j))| ≤ 2 * β * b1 := by
      intro i j
      rw [abs_mul]
      calc |W i (xarr i j)| * |g (xarr i j) - f0 (xarr i j)| ≤ β * (2 * b1) :=
            mul_le_mul (hWle i _) (hψ _) (abs_nonneg _) hβ
        _ = 2 * β * b1 := by ring
    have hS : |∑ i : Fin n, ∑ j : Fin m, W i (xarr i j) * (g (xarr i j) - f0 (xarr i j))|
        ≤ (n:ℝ) * (m:ℝ) * (2 * β * b1) := by
      calc |∑ i : Fin n, ∑ j : Fin m, W i (xarr i j) * (g (xarr i j) - f0 (xarr i j))|
          ≤ ∑ i : Fin n, |∑ j : Fin m, W i (xarr i j) * (g (xarr i j) - f0 (xarr i j))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin m, |W i (xarr i j) * (g (xarr i j) - f0 (xarr i j))| := by
            apply Finset.sum_le_sum
            intro i _
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin m, (2 * β * b1) := by
            apply Finset.sum_le_sum
            intro i _
            apply Finset.sum_le_sum
            intro j _
            exact hterm i j
        _ = (n:ℝ) * (m:ℝ) * (2 * β * b1) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
    have hnm : (0:ℝ) < (n:ℝ) * (m:ℝ) := by
      have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hm' : (0:ℝ) < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
      positivity
    have hfirst : |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m, W i (xarr i j) * (g (xarr i j) - f0 (xarr i j)))| ≤ 2 * β * b1 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hnm)]
      calc ((n:ℝ)*(m:ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m, W i (xarr i j) * (g (xarr i j) - f0 (xarr i j))|
          ≤ ((n:ℝ)*(m:ℝ))⁻¹ * ((n:ℝ)*(m:ℝ)*(2 * β * b1)) :=
            mul_le_mul_of_nonneg_left hS (le_of_lt (inv_pos.mpr hnm))
        _ = 2 * β * b1 := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnm), one_mul]
    have hsecond : |((n:ℝ))⁻¹ * (∑ i : Fin n, ∫ x, W i x * (g x - f0 x) ∂Px)| ≤ 2 * β * b1 := by
      have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsum : |∑ i : Fin n, ∫ x, W i x * (g x - f0 x) ∂Px| ≤ (n:ℝ) * (2 * β * b1) := by
        calc |∑ i : Fin n, ∫ x, W i x * (g x - f0 x) ∂Px|
            ≤ ∑ i : Fin n, |∫ x, W i x * (g x - f0 x) ∂Px| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, (2 * β * b1) := by
              apply Finset.sum_le_sum
              intro i _
              exact hInt_bound g hg i
          _ = (n:ℝ) * (2 * β * b1) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn0)]
      calc ((n:ℝ))⁻¹ * |∑ i : Fin n, ∫ x, W i x * (g x - f0 x) ∂Px|
          ≤ ((n:ℝ))⁻¹ * ((n:ℝ) * (2 * β * b1)) :=
            mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hn0))
        _ = 2 * β * b1 := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hn0), one_mul]
    have hVunfold : V g xarr =
        ((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m, W i (xarr i j) * (g (xarr i j) - f0 (xarr i j)))
          - (n:ℝ)⁻¹ * (∑ i : Fin n, ∫ x, W i x * (g x - f0 x) ∂Px) := rfl
    rw [hVunfold]
    calc |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m, W i (xarr i j) * (g (xarr i j) - f0 (xarr i j)))
            - (n:ℝ)⁻¹ * (∑ i : Fin n, ∫ x, W i x * (g x - f0 x) ∂Px)|
        ≤ |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m, W i (xarr i j) * (g (xarr i j) - f0 (xarr i j)))| + |(n:ℝ)⁻¹ * (∑ i : Fin n, ∫ x, W i x * (g x - f0 x) ∂Px)| := abs_sub _ _
      _ ≤ 2 * β * b1 + 2 * β * b1 := add_le_add hfirst hsecond
      _ = 4 * β * b1 := by ring
  have hAle : ∀ g ∈ 𝓕, ∀ xarr : Fin n → Fin m → 𝒳, A g xarr ≤ 4 * β * b1 / Rr := by
    intro g hg xarr
    have hVb : |V g xarr| ≤ 4 * β * b1 := hVle g hg xarr
    have hd1 : 0 ≤ integratedSquaredError Px g f0 := hrd g
    have hden : Rr ≤ integratedSquaredError Px g f0 + Rr := by linarith
    have hpos : 0 < integratedSquaredError Px g f0 + Rr := by linarith
    calc A g xarr = |V g xarr| / (integratedSquaredError Px g f0 + Rr) := rfl
      _ ≤ (4 * β * b1) / Rr := by
          have h4 : 0 ≤ 4 * β * b1 := by positivity
          have hinv : (integratedSquaredError Px g f0 + Rr)⁻¹ ≤ Rr⁻¹ := by
            rw [inv_le_inv₀ hpos hRr_pos]
            exact hden
          calc |V g xarr| / (integratedSquaredError Px g f0 + Rr)
              = |V g xarr| * (integratedSquaredError Px g f0 + Rr)⁻¹ := div_eq_mul_inv _ _
            _ ≤ (4 * β * b1) * Rr⁻¹ :=
                mul_le_mul hVb hinv (le_of_lt (inv_pos.mpr hpos)) h4
            _ = (4 * β * b1) / Rr := (div_eq_mul_inv _ _).symm
  have hmain : ∫ xarr : Fin n → Fin m → 𝒳, (⨆ g : {g : 𝒳 → ℝ // g ∈ S}, A g.1 xarr) ∂(μ.map X)
      ≤ 16 * β * b1 * φ (Rr / b1 ^ 2) / Rr := by
    haveI hμprob : IsProbabilityMeasure μ := hμ
    haveI hμfin : IsFiniteMeasure μ := ⟨by rw [hμ.measure_univ]; exact ENNReal.one_lt_top⟩
    haveI hmapfin : IsFiniteMeasure (μ.map X) := inferInstance
    haveI hcount : Countable {g : 𝒳 → ℝ // g ∈ S} := hScount
    refine statopia_math_node_4208409860_8aeb55c6 (μ := μ.map X)
      (ι := {g : 𝒳 → ℝ // g ∈ S})
      (f := fun (g : {g : 𝒳 → ℝ // g ∈ S}) (xarr : Fin n → Fin m → 𝒳) => A g.1 xarr)
      (M := 4 * β * b1 / Rr) (C := 16 * β * b1 * φ (Rr / b1 ^ 2) / Rr) ?_ ?_ ?_ ?_
    · intro g
      exact hAmeas g.1 (hSF g.2)
    · intro g xarr
      have hpos : 0 < integratedSquaredError Px g.1 f0 + Rr := by linarith [hrd g.1, hRr_pos]
      exact div_nonneg (abs_nonneg _) (le_of_lt hpos)
    · intro g xarr
      exact hAle g.1 (hSF g.2) xarr
    · intro t
      have hpeel := statopia_math_node_3637666432_57f47d35 Px hPx 𝓕 f0 b1 n m hn hm μ hμ X φ rstar
        h𝓕 hf0 hb1_pos hb1_f0 hb1_class hX_meas hX_indep hX_law hfix S hSF β hβ Rr hRr_pos hRr_ge u hu t
      simpa only [A, V, W, integratedSquaredError] using hpeel
  simpa only [hW, hV, hA] using hmain
  /- @proof-region region.target-node.session.faf644aec1a98561 end -/

end

end Statlib.Imported

