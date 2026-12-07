import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_3065369570_1a5d2098_b601b122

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
theorem statopia_math_node_1359906686_f4a4a7a5 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [hμ : IsProbabilityMeasure μ]
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) [hP : IsProbabilityMeasure P]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Ω → Fin n → Fin m → 𝒳)
    (hX : ∀ (i : Fin n) (j : Fin m), Measurable (fun ω => X ω i j))
    (f0 : 𝒳 → ℝ) (hf0 : Measurable f0)
    (fhat : Ω × 𝒳 → ℝ) (hjoint : Measurable fhat)
    (c801 c802 b1 rstar B : ℝ)
    (hc801 : 0 ≤ c801) (hc802 : 0 < c802) (hb1 : 0 < b1) (hrstar : 0 ≤ rstar)
    (hBnn : 0 ≤ B)
    (hB : ∀ (ω : Ω) (x : 𝒳), |fhat (ω, x) - f0 x| ≤ B)
    (hint : Integrable (fun ω => ∫ x, (fhat (ω, x) - f0 x) ^ 2 ∂P) μ)
    (hdev : ∀ t : ℝ, 0 ≤ t →
      μ.real {ω : Ω |
        |(∫ x, (fhat (ω, x) - f0 x) ^ 2 ∂P)
            - ((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
                (fhat (ω, X ω i j) - f0 (X ω i j)) ^ 2)|
          ≤ (1 / 2 : ℝ) * (∫ x, (fhat (ω, x) - f0 x) ^ 2 ∂P)
              + c801 * b1 ^ 2 * rstar
              + c802 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ))}
        ≥ 1 - Real.exp (-t)),
    (∫ ω, ∫ x, (fhat (ω, x) - f0 x) ^ 2 ∂P ∂μ) ≤
      2 * (∫ ω, ((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
              (fhat (ω, X ω i j) - f0 (X ω i j)) ^ 2) ∂μ)
        + 2 * c801 * b1 ^ 2 * rstar
        + 2 * c802 * b1 ^ 2 / ((n : ℝ) * (m : ℝ)) := by
  /- @proof-region region.target-node.session.09bd0346892858c5 begin -/
  intro Ω _ μ hμ 𝒳 _ P hP n m hn hm X hX f0 hf0 fhat hjoint c801 c802 b1 rstar B hc801 hc802 hb1 hrstar hBnn hB hint hdev
  classical
  have hnr : (0:ℝ) < (n:ℝ) := by
    have h : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  have hmr : (0:ℝ) < (m:ℝ) := by
    have h : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    linarith
  have hnm_pos : (0:ℝ) < (n:ℝ) * (m:ℝ) := mul_pos hnr hmr
  set c_fn : Ω → ℝ := fun ω => ∫ x, (fhat (ω, x) - f0 x) ^ 2 ∂P with hcdef
  set S_fn : Ω → ℝ := fun ω => ((n:ℝ) * (m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (fhat (ω, X ω i j) - f0 (X ω i j)) ^ 2 with hSdef
  set β : ℝ := 2 * c802 * b1 ^ 2 / ((n:ℝ) * (m:ℝ)) with hβdef
  have hβpos : 0 < β := by
    rw [hβdef]
    have h1 : (0:ℝ) < 2 * c802 * b1 ^ 2 := by positivity
    exact div_pos h1 hnm_pos
  have hgdiff : Measurable (fun p : Ω × 𝒳 => fhat p - f0 p.2) :=
    hjoint.sub (hf0.comp measurable_snd)
  have hg_meas : Measurable (fun p : Ω × 𝒳 => (fhat p - f0 p.2) ^ 2) := by
    have h := hgdiff.mul hgdiff
    simpa [pow_two] using h
  have hc_meas : Measurable c_fn := by
    rw [hcdef]
    have hsm := StronglyMeasurable.integral_prod_right' (ν := P)
      (f := fun p : Ω × 𝒳 => (fhat p - f0 p.2) ^ 2) hg_meas.stronglyMeasurable
    exact hsm.measurable
  have hS_meas : Measurable S_fn := by
    rw [hSdef]
    refine measurable_const.mul ?_
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    have hcomp : Measurable (fun ω => fhat (ω, X ω i j) - f0 (X ω i j)) :=
      hgdiff.comp (measurable_id.prod (hX i j))
    have h := hcomp.mul hcomp
    simpa [pow_two] using h
  set C : ℝ := c801 * b1 ^ 2 * rstar with hCdef
  have hCnn : 0 ≤ C := by rw [hCdef]; positivity
  have hsq_nonneg : ∀ (ω : Ω) (x : 𝒳), 0 ≤ (fhat (ω, x) - f0 x) ^ 2 := fun ω x => sq_nonneg _
  have hsq_le : ∀ (ω : Ω) (x : 𝒳), (fhat (ω, x) - f0 x) ^ 2 ≤ B ^ 2 := by
    intro ω x
    have h1 := abs_le.mp (hB ω x)
    nlinarith [h1.1, h1.2, hBnn]
  have hc_bdd : ∀ ω, 0 ≤ c_fn ω ∧ c_fn ω ≤ B ^ 2 := by
    intro ω
    have hmk : Measurable (fun x : 𝒳 => (ω, x)) :=
      (measurable_const : Measurable (fun _ : 𝒳 => ω)).prod measurable_id
    have hmeas_ω : Measurable (fun x : 𝒳 => (fhat (ω, x) - f0 x) ^ 2) := hg_meas.comp hmk
    have hInt_ω : Integrable (fun x : 𝒳 => (fhat (ω, x) - f0 x) ^ 2) P :=
      Integrable.of_bound hmeas_ω.aestronglyMeasurable (B ^ 2) (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hsq_le ω x))
    have hInt_const : Integrable (fun x : 𝒳 => B ^ 2) P := integrable_const (B ^ 2)
    have hfun : c_fn ω = ∫ x, (fhat (ω, x) - f0 x) ^ 2 ∂P := by rw [hcdef]
    rw [hfun]
    refine ⟨integral_nonneg (fun x => sq_nonneg _), ?_⟩
    calc ∫ x, (fhat (ω, x) - f0 x) ^ 2 ∂P
        ≤ ∫ x, B ^ 2 ∂P := integral_mono_ae hInt_ω hInt_const (ae_of_all _ (fun x => hsq_le ω x))
      _ = P.real Set.univ * B ^ 2 := by rw [integral_const, smul_eq_mul]
      _ ≤ 1 * B ^ 2 := mul_le_mul_of_nonneg_right measureReal_le_one (sq_nonneg B)
      _ = B ^ 2 := by ring
  have hS_int : Integrable S_fn μ := by
    rw [hSdef]
    refine Integrable.const_mul ?_ ((n:ℝ) * (m:ℝ))⁻¹
    refine MeasureTheory.integrable_finset_sum (s := Finset.univ) ?_
    intro i _
    refine MeasureTheory.integrable_finset_sum (s := Finset.univ) ?_
    intro j _
    have hmeas : Measurable (fun ω : Ω => (fhat (ω, X ω i j) - f0 (X ω i j)) ^ 2) := by
      have hcomp : Measurable (fun ω => fhat (ω, X ω i j) - f0 (X ω i j)) :=
        hgdiff.comp (measurable_id.prod (hX i j))
      have h := hcomp.mul hcomp
      simpa [pow_two] using h
    exact Integrable.of_bound hmeas.aestronglyMeasurable (B ^ 2) (ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hsq_le ω (X ω i j)))
  have hS_nonneg : ∀ ω, 0 ≤ S_fn ω := by
    intro ω
    rw [hSdef]
    exact mul_nonneg (le_of_lt (inv_pos.mpr hnm_pos))
      (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))
  set Z : Ω → ℝ := fun ω => c_fn ω - 2 * S_fn ω - 2 * C with hZdef
  have hZ_meas : Measurable Z := by
    rw [hZdef]
    exact (hc_meas.sub (measurable_const.mul hS_meas)).sub measurable_const
  have hZ_ub : ∀ ω, Z ω ≤ B ^ 2 := by
    intro ω
    rw [hZdef]
    have h1 := (hc_bdd ω).2
    have h2 := hS_nonneg ω
    nlinarith [h1, h2, hCnn]
  have hZpos_meas : Measurable (fun ω => max (Z ω) 0) := hZ_meas.max measurable_const
  have hZpos_int : Integrable (fun ω => max (Z ω) 0) μ :=
    Integrable.of_bound hZpos_meas.aestronglyMeasurable (B ^ 2) (ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (hZ_ub ω) (sq_nonneg B)))
  have hZ_int : Integrable Z μ := by
    rw [hZdef]
    exact (hint.sub (hS_int.const_mul 2)).sub (integrable_const (2 * C))
  have htail : ∀ t : ℝ, 0 < t → μ.real {ω : Ω | β * t < Z ω} ≤ Real.exp (-t) := by
    intro t ht
    have hdevt := hdev t (le_of_lt ht)
    set Gt : Set Ω := {ω : Ω | |(∫ x, (fhat (ω, x) - f0 x) ^ 2 ∂P) - ((n:ℝ) * (m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (fhat (ω, X ω i j) - f0 (X ω i j)) ^ 2| ≤ 1 / 2 * (∫ x, (fhat (ω, x) - f0 x) ^ 2 ∂P) + C + c802 * b1 ^ 2 * t / ((n:ℝ) * (m:ℝ))} with hGtdef
    have hdevGt : 1 - Real.exp (-t) ≤ μ.real Gt := hdevt
    have hGt_meas : MeasurableSet Gt := by
      rw [hGtdef]
      apply measurableSet_le
      · exact (hc_meas.sub hS_meas).abs
      · exact ((measurable_const.mul hc_meas).add measurable_const).add measurable_const
    have hsub : {ω : Ω | β * t < Z ω} ⊆ Gtᶜ := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω
      simp only [Set.mem_compl_iff]
      intro hgood
      rw [hGtdef] at hgood
      simp only [Set.mem_setOf_eq] at hgood
      have hZle : Z ω ≤ β * t := by
        rw [hZdef]
        simp only [hcdef, hSdef]
        have hβt : β * t = 2 * (c802 * b1 ^ 2 * t / ((n:ℝ) * (m:ℝ))) := by rw [hβdef]; ring
        rw [hβt]
        have hle := le_abs_self ((∫ x, (fhat (ω, x) - f0 x) ^ 2 ∂P) - ((n:ℝ) * (m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (fhat (ω, X ω i j) - f0 (X ω i j)) ^ 2)
        have hstep : (∫ x, (fhat (ω, x) - f0 x) ^ 2 ∂P) - ((n:ℝ) * (m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (fhat (ω, X ω i j) - f0 (X ω i j)) ^ 2 ≤ 1 / 2 * (∫ x, (fhat (ω, x) - f0 x) ^ 2 ∂P) + C + c802 * b1 ^ 2 * t / ((n:ℝ) * (m:ℝ)) := le_trans hle hgood
        linarith [hstep]
      linarith [hω, hZle]
    calc μ.real {ω : Ω | β * t < Z ω}
        ≤ μ.real Gtᶜ := measureReal_mono hsub
      _ = μ.real Set.univ - μ.real Gt := measureReal_compl hGt_meas
      _ ≤ 1 - μ.real Gt := by
          have h1 : μ.real Set.univ ≤ 1 := measureReal_le_one
          linarith [h1]
      _ ≤ 1 - (1 - Real.exp (-t)) := by linarith [hdevGt]
      _ = Real.exp (-t) := by ring
  have hZpos_le : ∫ ω, max (Z ω) 0 ∂μ ≤ β :=
    statopia_math_node_3065369570_1a5d2098 μ hβpos hZ_meas hZpos_int htail
  have hG_int : Integrable (fun ω => max (Z ω) 0 + 2 * S_fn ω + 2 * C) μ :=
    (hZpos_int.add (hS_int.const_mul 2)).add (integrable_const (2 * C))
  have hptwise : ∀ ω, c_fn ω ≤ max (Z ω) 0 + 2 * S_fn ω + 2 * C := by
    intro ω
    have hZeq : c_fn ω = Z ω + 2 * S_fn ω + 2 * C := by rw [hZdef]; ring
    have hmax : Z ω ≤ max (Z ω) 0 := le_max_left _ _
    linarith [hZeq, hmax]
  have hmono : ∫ ω, c_fn ω ∂μ ≤ ∫ ω, (max (Z ω) 0 + 2 * S_fn ω + 2 * C) ∂μ :=
    integral_mono_ae hint hG_int (ae_of_all _ hptwise)
  have hG_val : ∫ ω, (max (Z ω) 0 + 2 * S_fn ω + 2 * C) ∂μ = ∫ ω, max (Z ω) 0 ∂μ + 2 * ∫ ω, S_fn ω ∂μ + 2 * C * μ.real Set.univ := by
    have hAi : Integrable (fun ω => max (Z ω) 0 + 2 * S_fn ω) μ := hZpos_int.add (hS_int.const_mul 2)
    rw [integral_add hAi (integrable_const (2 * C))]
    rw [integral_add hZpos_int (hS_int.const_mul 2)]
    rw [integral_const_mul]
    rw [integral_const, smul_eq_mul]
    ring
  have hmain : ∫ ω, c_fn ω ∂μ ≤ 2 * ∫ ω, S_fn ω ∂μ + 2 * C + β := by
    have hGle : ∫ ω, (max (Z ω) 0 + 2 * S_fn ω + 2 * C) ∂μ ≤ β + 2 * ∫ ω, S_fn ω ∂μ + 2 * C := by
      rw [hG_val]
      have h1 : 2 * C * μ.real Set.univ ≤ 2 * C := by
        have h2 : μ.real Set.univ ≤ 1 := measureReal_le_one
        have h3 : (0:ℝ) ≤ 2 * C := by positivity
        exact mul_le_of_le_one_right h3 h2
      linarith [hZpos_le, h1]
    linarith [hmono, hGle]
  have hCeq2 : 2 * C = 2 * c801 * b1 ^ 2 * rstar := by rw [hCdef]; ring
  rw [hCeq2] at hmain
  exact hmain
  /- @proof-region region.target-node.session.09bd0346892858c5 end -/

end

end Statlib.Imported

