import Statlib.Nonparametric.Approximation.Metric
import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_1692328963_d4d34168_bfad7988
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_4261890760_cab409cb_dd8998b8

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

set_option maxHeartbeats 8000000 in
set_option autoImplicit false in
theorem statopia_math_node_3637666432_57f47d35 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
    (Px : Measure 𝒳) (hPx : IsProbabilityMeasure Px)
    (𝓕 : FunctionClass 𝒳) (f0 : 𝒳 → ℝ) (b1 : ℝ)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (X : Ωp → Fin n → Fin m → 𝒳) (φ : ℝ → ℝ) (rstar : ℝ)
    (h𝓕 : IsMeasurableClass 𝓕) (hf0 : Measurable f0)
    (hb1_pos : 0 < b1) (hb1_f0 : ∀ x, |f0 x| ≤ b1)
    (hb1_class : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ b1)
    (hX_meas : ∀ p : Fin n × Fin m, Measurable (fun ω => X ω p.1 p.2))
    (hX_indep : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
    (hfix : IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X)
    (S : Set (𝒳 → ℝ)) (hSF : S ⊆ 𝓕)
    (β : ℝ) (hβ : 0 ≤ β)
    (Rr : ℝ) (hRr_pos : 0 < Rr) (hRr_ge : b1 ^ 2 * rstar ≤ Rr)
    (u : Fin n → 𝒳 → ℝ) (hu : ∀ i, Measurable (u i))
    (t : Finset {g : 𝒳 → ℝ // g ∈ S}),
    ∫ xarr : Fin n → Fin m → 𝒳,
        (if h : t.Nonempty then
          t.sup' h (fun g =>
            |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  (SignType.sign (u i (xarr i j)) * min |u i (xarr i j)| β) *
                    (g.1 (xarr i j) - f0 (xarr i j))
              - (n : ℝ)⁻¹ * ∑ i : Fin n,
                  ∫ x, (SignType.sign (u i x) * min |u i x| β) * (g.1 x - f0 x) ∂Px|
            / (∫ x, (g.1 x - f0 x) ^ 2 ∂Px + Rr))
        else 0) ∂(μ.map X)
      ≤ 16 * β * b1 * φ (Rr / b1 ^ 2) / Rr := by
  /- @proof-region region.target-node.session.814ed46f94f61507 begin -/
  intro 𝒳 hms𝒳 hTop Px hPx 𝓕 f0 b1 n m hn hm Ωp hmsΩ μ hμ X φ rstar h𝓕 hf0 hb1_pos
    hb1_f0 hb1_class hX_meas hX_indep hX_law hfix S hSF β hβ Rr hRr_pos hRr_ge u hu t
  classical
  obtain ⟨hrstar, hb1pos, hsubroot, hphistar, hfixbound⟩ := hfix
  have hb1_nonneg : (0 : ℝ) ≤ b1 := hb1_pos.le
  have hb1sq_pos : (0 : ℝ) < b1 ^ 2 := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hRr_nonneg : (0 : ℝ) ≤ Rr := hRr_pos.le
  have hs_ge : rstar ≤ Rr / b1 ^ 2 := by
    rw [le_div_iff₀ hb1sq_pos]
    calc rstar * b1 ^ 2 = b1 ^ 2 * rstar := by ring
      _ ≤ Rr := hRr_ge
  have hs_pos : (0 : ℝ) < Rr / b1 ^ 2 := lt_of_lt_of_le hrstar hs_ge
  have hφ_nonneg : (0 : ℝ) ≤ φ (Rr / b1 ^ 2) := by
    have h1 : (0 : ℝ) ≤ φ (Rr / b1 ^ 2) / Real.sqrt (Rr / b1 ^ 2) := hsubroot.1 _ hs_ge
    have h2 : (0 : ℝ) < Real.sqrt (Rr / b1 ^ 2) := Real.sqrt_pos.2 hs_pos
    have h3 : φ (Rr / b1 ^ 2) / Real.sqrt (Rr / b1 ^ 2) * Real.sqrt (Rr / b1 ^ 2)
        = φ (Rr / b1 ^ 2) := div_mul_cancel₀ _ h2.ne'
    nlinarith [h1, h2, h3]
  have hC_nonneg : (0 : ℝ) ≤ 2 * β * b1 := by nlinarith [hβ, hb1_nonneg]
  set V : (Fin n → Fin m → 𝒳) → (𝒳 → ℝ) → ℝ := fun xarr f =>
      ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          (↑(SignType.sign (u i (xarr i j))) * min |u i (xarr i j)| β) * (f (xarr i j) - f0 (xarr i j))
        - (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (f x - f0 x) ∂Px with hV
  have hsign_val : ∀ y : ℝ,
      (↑(SignType.sign y) : ℝ) = if y < 0 then (-1 : ℝ) else if y = 0 then 0 else 1 := by
    intro y
    rcases lt_trichotomy y 0 with h | h | h
    · have hy : (↑(SignType.sign y) : ℝ) = (-1 : ℝ) := by
        show (↑(if 0 < y then (1 : SignType) else if y < 0 then (-1) else 0) : ℝ) = -1
        rw [if_neg (not_lt.mpr h.le), if_pos h]
        simp
      rw [hy, if_pos h]
    · rw [h]
      have hy : (↑(SignType.sign (0 : ℝ)) : ℝ) = (0 : ℝ) := by
        show (↑(if 0 < (0 : ℝ) then (1 : SignType) else if (0 : ℝ) < 0 then (-1) else 0) : ℝ) = 0
        simp
      rw [hy]
      simp
    · have hy : (↑(SignType.sign y) : ℝ) = (1 : ℝ) := by
        show (↑(if 0 < y then (1 : SignType) else if y < 0 then (-1) else 0) : ℝ) = 1
        rw [if_pos h]
        simp
      rw [hy, if_neg (not_lt.mpr h.le), if_neg h.ne']
  have hsign_abs : ∀ y : ℝ, |(↑(SignType.sign y) : ℝ)| ≤ 1 := by
    intro y
    rw [hsign_val y]
    split_ifs <;> norm_num
  have hsign_meas : Measurable (fun y : ℝ => (↑(SignType.sign y) : ℝ)) := by
    have h : (fun y : ℝ => (↑(SignType.sign y) : ℝ))
        = fun y => if y < 0 then (-1 : ℝ) else if y = 0 then 0 else 1 := funext hsign_val
    rw [h]
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const measurable_const)
  have hmin_abs : ∀ y : ℝ, |min |y| β| ≤ β := by
    intro y
    rw [abs_le]
    have h1 : (0 : ℝ) ≤ min |y| β := le_min (abs_nonneg y) hβ
    exact ⟨by linarith, min_le_right _ _⟩
  have hcoef : ∀ (i : Fin n) (x : 𝒳),
      |(↑(SignType.sign (u i x)) * min |u i x| β)| ≤ β := by
    intro i x
    rw [abs_mul]
    calc |(SignType.sign (u i x) : ℝ)| * |min |u i x| β| ≤ 1 * β :=
          mul_le_mul (hsign_abs _) (hmin_abs _) (abs_nonneg _) (by norm_num)
      _ = β := one_mul β
  have hψ : ∀ (f : 𝒳 → ℝ), f ∈ 𝓕 → ∀ x : 𝒳, |f x - f0 x| ≤ 2 * b1 := by
    intro f hf x
    have h3 : |f x - f0 x| ≤ |f x| + |f0 x| := by
      rw [sub_eq_add_neg]
      calc |f x + -f0 x| ≤ |f x| + |-f0 x| := abs_add_le _ _
        _ = |f x| + |f0 x| := by rw [abs_neg]
    linarith [hb1_class f hf x, hb1_f0 x]
  have hemp_bound : ∀ (xs : Fin n → Fin m → 𝒳) (c : Fin n → Fin m → ℝ) (K : ℝ),
      0 ≤ K → (∀ i j, |c i j| ≤ K) → ∀ (f : 𝒳 → ℝ), f ∈ 𝓕 →
      |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m, c i j * (f (xs i j) - f0 (xs i j))| ≤ K * (2 * b1) := by
    intro xs c K hK hc f hf
    have hψb : ∀ i j, |f (xs i j) - f0 (xs i j)| ≤ 2 * b1 := fun i j => hψ f hf _
    have hstep : ∀ i : Fin n,
        |∑ j : Fin m, c i j * (f (xs i j) - f0 (xs i j))| ≤ (m : ℝ) * (K * (2 * b1)) := by
      intro i
      calc |∑ j : Fin m, c i j * (f (xs i j) - f0 (xs i j))|
          ≤ ∑ j : Fin m, |c i j * (f (xs i j) - f0 (xs i j))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, (K * (2 * b1)) := by
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul]
            exact mul_le_mul (hc i j) (hψb i j) (abs_nonneg _) (le_trans (abs_nonneg _) (hc i j))
        _ = (m : ℝ) * (K * (2 * b1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hstep2 : |∑ i : Fin n, ∑ j : Fin m, c i j * (f (xs i j) - f0 (xs i j))|
        ≤ (n : ℝ) * ((m : ℝ) * (K * (2 * b1))) := by
      calc |∑ i : Fin n, ∑ j : Fin m, c i j * (f (xs i j) - f0 (xs i j))|
          ≤ ∑ i : Fin n, |∑ j : Fin m, c i j * (f (xs i j) - f0 (xs i j))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ((m : ℝ) * (K * (2 * b1))) := Finset.sum_le_sum (fun i _ => hstep i)
        _ = (n : ℝ) * ((m : ℝ) * (K * (2 * b1))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnmne : ((n : ℝ) * (m : ℝ)) ≠ 0 := mul_ne_zero (ne_of_gt hnR) (ne_of_gt hmR)
    have hinv : (0 : ℝ) ≤ ((n : ℝ) * (m : ℝ))⁻¹ := inv_nonneg.mpr (le_of_lt (mul_pos hnR hmR))
    calc |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m, c i j * (f (xs i j) - f0 (xs i j))|
        = ((n : ℝ) * (m : ℝ))⁻¹ *
            |∑ i : Fin n, ∑ j : Fin m, c i j * (f (xs i j) - f0 (xs i j))| := by
          rw [abs_mul, abs_of_nonneg hinv]
      _ ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * ((m : ℝ) * (K * (2 * b1)))) :=
          mul_le_mul_of_nonneg_left hstep2 hinv
      _ = ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ)) * (K * (2 * b1)) := by ring
      _ = K * (2 * b1) := by
          rw [inv_mul_cancel₀ (mul_ne_zero (ne_of_gt hnR) (ne_of_gt hmR)), one_mul]
  have hPx_int : ∀ (H : 𝒳 → ℝ), Measurable H → (∀ x, |H x| ≤ 2 * β * b1) →
      |∫ x, H x ∂Px| ≤ 2 * β * b1 := by
    intro H hH hHbd
    have hIntH : Integrable H Px := by
      refine Integrable.mono (integrable_const (2 * β * b1)) hH.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC_nonneg]
      exact hHbd x
    have hIntabs : Integrable (fun x => |H x|) Px := hIntH.abs
    have hzero : ∀ (g : 𝒳 → ℝ), Integrable g Px → (∀ x, 0 ≤ g x) → 0 ≤ ∫ x, g x ∂Px := by
      intro g hg hgpos
      have h := integral_mono_of_nonneg (f := fun _ : 𝒳 => (0 : ℝ)) (g := g)
        (ae_of_all _ (fun _ => le_refl 0)) hg (ae_of_all _ hgpos)
      simpa using h
    have h3 : ∫ x, |H x| ∂Px ≤ 2 * β * b1 := by
      have hc : ∫ x, (2 * β * b1) ∂Px = 2 * β * b1 := by
        rw [integral_const]
        simp
      rw [← hc]
      exact integral_mono_of_nonneg (ae_of_all _ (fun x => abs_nonneg (H x)))
        (integrable_const _) (ae_of_all _ hHbd)
    have h1 : ∫ x, H x ∂Px ≤ 2 * β * b1 := by
      have h0 := hzero (fun x => |H x| - H x) (hIntabs.sub hIntH) (fun x => by
        have := le_abs_self (H x); linarith)
      rw [integral_sub hIntabs hIntH] at h0
      linarith
    have h2 : -(∫ x, H x ∂Px) ≤ 2 * β * b1 := by
      have h0 := hzero (fun x => |H x| + H x) (hIntabs.add hIntH) (fun x => by
        have := neg_le_abs (H x); linarith)
      rw [integral_add hIntabs hIntH] at h0
      linarith
    rw [abs_le]
    exact ⟨by linarith, h1⟩
  have hV_bound : ∀ (xs : Fin n → Fin m → 𝒳) (f : 𝒳 → ℝ), f ∈ 𝓕 → |V xs f| ≤ 4 * β * b1 := by
    intro xs f hf
    have hemp : |((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          (↑(SignType.sign (u i (xs i j))) * min |u i (xs i j)| β) * (f (xs i j) - f0 (xs i j))|
        ≤ β * (2 * b1) :=
      hemp_bound xs (fun i j => ↑(SignType.sign (u i (xs i j))) * min |u i (xs i j)| β) β hβ
        (fun i j => hcoef i _) f hf
    have hmean : |(n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (f x - f0 x) ∂Px| ≤ 2 * β * b1 := by
      have h1 : ∀ i : Fin n,
          |∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (f x - f0 x) ∂Px| ≤ 2 * β * b1 := by
        intro i
        refine hPx_int _ ?_ ?_
        · have hfm : Measurable f := h𝓕 f hf
          have hu' : Measurable (fun x : 𝒳 => u i x) := hu i
          have hs : Measurable (fun x : 𝒳 => (↑(SignType.sign (u i x)) : ℝ)) :=
            hsign_meas.comp hu'
          have hm : Measurable (fun x : 𝒳 => min |u i x| β) :=
            (continuous_abs.measurable.comp hu').min measurable_const
          exact (hs.mul hm).mul (hfm.sub hf0)
        · intro x
          rw [abs_mul]
          calc |(↑(SignType.sign (u i x)) * min |u i x| β)| * |f x - f0 x| ≤ β * (2 * b1) :=
                mul_le_mul (hcoef i x) (hψ f hf x) (abs_nonneg _) hβ
            _ = 2 * β * b1 := by ring
      have hS : |∑ i : Fin n,
          ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (f x - f0 x) ∂Px|
          ≤ (n : ℝ) * (2 * β * b1) := by
        calc |∑ i : Fin n, ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (f x - f0 x) ∂Px|
            ≤ ∑ i : Fin n,
                |∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (f x - f0 x) ∂Px| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, (2 * β * b1) := Finset.sum_le_sum (fun i _ => h1 i)
          _ = (n : ℝ) * (2 * β * b1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnR.le
      calc |(n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (f x - f0 x) ∂Px|
          = (n : ℝ)⁻¹ * |∑ i : Fin n,
              ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (f x - f0 x) ∂Px| := by
            rw [abs_mul, abs_of_nonneg hinv]
        _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (2 * β * b1)) := mul_le_mul_of_nonneg_left hS hinv
        _ = 2 * β * b1 := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnR), one_mul]
    have htri : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := by
      intro a b
      rw [abs_sub_le_iff]
      constructor <;> nlinarith [le_abs_self a, neg_le_abs a, le_abs_self b, neg_le_abs b]
    have hAB : |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            (↑(SignType.sign (u i (xs i j))) * min |u i (xs i j)| β) * (f (xs i j) - f0 (xs i j))
        - (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (f x - f0 x) ∂Px|
        ≤ β * (2 * b1) + (2 * β * b1) := by
      refine le_trans (htri _ _) ?_
      exact add_le_add hemp hmean
    have hVunfold : V xs f = ((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            (↑(SignType.sign (u i (xs i j))) * min |u i (xs i j)| β) * (f (xs i j) - f0 (xs i j))
        - (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (f x - f0 x) ∂Px := by
      simp only [hV]
    rw [hVunfold]
    linarith
  -- (2) crude bound for the Rademacher finite averages (needed to extract each term of the supremum)
  have hRsign : ∀ b : Bool, |repeatedMeasuresRademacherSign b| = 1 := by
    intro b; cases b <;> simp [repeatedMeasuresRademacherSign]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → Fin m → Bool) : ℝ) := by
    have h : 0 < Fintype.card (Fin n → Fin m → Bool) :=
      Fintype.card_pos_iff.mpr ⟨fun _ _ => true⟩
    exact_mod_cast h
  have hsupN : ∀ {s : Finset {g : 𝒳 → ℝ // g ∈ S}} (h : s.Nonempty)
      (g : {g : 𝒳 → ℝ // g ∈ S} → ℝ), (∀ b ∈ s, 0 ≤ g b) → 0 ≤ s.sup' h g := by
    intro s h g hg
    obtain ⟨b, hb⟩ := h
    exact le_trans (hg b hb) (Finset.le_sup' g hb)
  have hsupL : ∀ {s : Finset {g : 𝒳 → ℝ // g ∈ S}} (h : s.Nonempty)
      (g : {g : 𝒳 → ℝ // g ∈ S} → ℝ) (c : ℝ), (∀ b ∈ s, g b ≤ c) → s.sup' h g ≤ c := by
    intro s h g c hg
    exact (Finset.sup'_le_iff h g).mpr hg
  have hloc_bounds : ∀ (xs : Fin n → Fin m → 𝒳) (ρ' : ℝ)
      (s : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'}),
      0 ≤ localizedRademacherFiniteAverage Px 𝓕 f0 ρ' xs s ∧
        localizedRademacherFiniteAverage Px 𝓕 f0 ρ' xs s ≤ 2 * b1 := by
    intro xs ρ' s
    have hN : ∀ {s' : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'}}
        (h : s'.Nonempty)
        (g : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'} → ℝ),
        (∀ b ∈ s', 0 ≤ g b) → 0 ≤ s'.sup' h g := by
      intro s' h g hg
      obtain ⟨b, hb⟩ := h
      exact le_trans (hg b hb) (Finset.le_sup' g hb)
    have hL : ∀ {s' : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'}}
        (h : s'.Nonempty)
        (g : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'} → ℝ) (c : ℝ),
        (∀ b ∈ s', g b ≤ c) → s'.sup' h g ≤ c := by
      intro s' h g c hg
      exact (Finset.sup'_le_iff h g).mpr hg
    set F : (Fin n → Fin m → Bool) → ℝ := fun σ =>
      if h : s.Nonempty then s.sup' h (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (f.1 (xs i j) - f0 (xs i j))|) else 0 with hF
    have hbody : localizedRademacherFiniteAverage Px 𝓕 f0 ρ' xs s
        = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ, F σ := by
      unfold localizedRademacherFiniteAverage
      rfl
    have hbound : ∀ σ : Fin n → Fin m → Bool, 0 ≤ F σ ∧ F σ ≤ 2 * b1 := by
      intro σ
      simp only [hF]
      by_cases hs : s.Nonempty
      · rw [dif_pos hs]
        exact ⟨hN hs _ (fun f _ => abs_nonneg _), hL hs _ (2 * b1) (fun f hf => by
          have h := hemp_bound xs (fun i j => repeatedMeasuresRademacherSign (σ i j)) 1
            (by norm_num) (fun i j => by rw [hRsign]) f.1 f.2.1
          simpa using h)⟩
      · rw [dif_neg hs]
        exact ⟨le_refl 0, by linarith [hb1_nonneg]⟩
    rw [hbody]
    refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun σ _ => (hbound σ).1)), ?_⟩
    have h2 : ∑ σ : Fin n → Fin m → Bool, F σ ≤ ∑ _σ : Fin n → Fin m → Bool, (2 * b1) :=
      Finset.sum_le_sum (fun σ _ => (hbound σ).2)
    have h3 : ∑ _σ : Fin n → Fin m → Bool, (2 * b1)
        = (Fintype.card (Fin n → Fin m → Bool) : ℝ) * (2 * b1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ, F σ
        ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
            ((Fintype.card (Fin n → Fin m → Bool) : ℝ) * (2 * b1)) := by
          rw [← h3]
          exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 2 * b1 := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard_pos), one_mul]
  have hfix' : ∀ (ρ' : ℝ), b1 ^ 2 * rstar ≤ ρ' →
      ∀ s : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'},
        ∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ' (X ω) s ∂μ ≤ b1 * φ (ρ' / b1 ^ 2) := by
    intro ρ' hρ' s
    have hr' : rstar ≤ ρ' / b1 ^ 2 := by
      rw [le_div_iff₀ hb1sq_pos]
      calc rstar * b1 ^ 2 = b1 ^ 2 * rstar := by ring
        _ ≤ ρ' := hρ'
    have hbound := hfixbound (ρ' / b1 ^ 2) hr'
    have harg : b1 ^ 2 * (ρ' / b1 ^ 2) = ρ' := by
      field_simp
    rw [harg] at hbound
    have hbdd : BddAbove (Set.range (fun s : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧
        integratedSquaredError Px f f0 ≤ ρ'} =>
          ∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ' (X ω) s ∂μ)) := by
      refine ⟨2 * b1, ?_⟩
      rintro _ ⟨s', rfl⟩
      calc ∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ' (X ω) s' ∂μ
          ≤ ∫ _ω, (2 * b1) ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ (fun ω => (hloc_bounds (X ω) ρ' s').1))
              (integrable_const _) (ae_of_all _ (fun ω => (hloc_bounds (X ω) ρ' s').2))

        _ = 2 * b1 := by
            rw [integral_const]
            simp
    have hle_sup : ∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ' (X ω) s ∂μ
        ≤ localizedRademacherExpectation μ Px 𝓕 f0 ρ' X := by
      rw [localizedRademacherExpectation]
      exact le_ciSup hbdd s
    have hb1ne : b1 ≠ 0 := ne_of_gt hb1_pos
    calc ∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ' (X ω) s ∂μ
        ≤ localizedRademacherExpectation μ Px 𝓕 f0 ρ' X := hle_sup
      _ = b1 * (b1⁻¹ * localizedRademacherExpectation μ Px 𝓕 f0 ρ' X) := by
          field_simp
      _ ≤ b1 * φ (ρ' / b1 ^ 2) := mul_le_mul_of_nonneg_left hbound hb1_nonneg
  -- (3) dyadic scaffolding
  set cf : {g : 𝒳 → ℝ // g ∈ S} → ℝ := fun g => integratedSquaredError Px g.1 f0 with hcf
  have hise_eq : ∀ (f : 𝒳 → ℝ), integratedSquaredError Px f f0 = ∫ x, (f x - f0 x) ^ 2 ∂Px := by
    intro f; rfl
  have hcf_nonneg : ∀ g : {g : 𝒳 → ℝ // g ∈ S}, 0 ≤ cf g := fun g =>
    Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px g.1 f0
  have hcf_le : ∀ g : {g : 𝒳 → ℝ // g ∈ S}, cf g ≤ 4 * b1 ^ 2 := by
    intro g
    have h := Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_le_of_pointwise_bound Px g.1 f0 (h𝓕 g.1 (hSF g.2)) hf0
      (2 * b1) (by linarith) (fun x => hψ g.1 (hSF g.2) x)
    have h1 : (Px Set.univ).toReal = 1 := by simp [hPx.measure_univ]
    rw [h1, one_mul] at h
    nlinarith [h]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 4 * b1 ^ 2 ≤ 4 ^ (K + 1) * Rr := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b1 ^ 2 / Rr) (by norm_num : (1 : ℝ) < 4)
    refine ⟨k, ?_⟩
    have h2 : (4 : ℝ) ^ (k + 1) = 4 * 4 ^ k := by ring
    have h3 : b1 ^ 2 / Rr < 4 ^ k := hk
    have h4 : b1 ^ 2 < 4 ^ k * Rr := by
      rw [div_lt_iff₀ hRr_pos] at h3
      linarith
    nlinarith [h2, h4, hRr_pos]
  set A : ℕ → Finset {g : 𝒳 → ℝ // g ∈ S} :=
    fun k => t.filter (fun g => cf g ≤ 4 ^ (k + 1) * Rr) with hA
  set M : ℕ → (Fin n → Fin m → 𝒳) → ℝ := fun k xs =>
    if h : (A k).Nonempty then (A k).sup' h (fun g => |V xs g.1|) else 0 with hM
  have hM_nonneg : ∀ (k : ℕ) (xs : Fin n → Fin m → 𝒳), 0 ≤ M k xs := by
    intro k xs
    simp only [hM]
    by_cases h : (A k).Nonempty
    · rw [dif_pos h]
      exact hsupN h (fun g => |V xs g.1|) (fun g _ => abs_nonneg _)
    · rw [dif_neg h]
  -- (4) sub-root dyadic scaling
  have hscale : ∀ k : ℕ, φ (4 ^ (k + 1) * Rr / b1 ^ 2) ≤ (2 : ℝ) ^ (k + 1) * φ (Rr / b1 ^ 2) := by
    intro k
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (k + 1) := by positivity
    have harg : (4 : ℝ) ^ (k + 1) * Rr / b1 ^ 2 = (4 : ℝ) ^ (k + 1) * (Rr / b1 ^ 2) := by
      field_simp
    have hge : Rr / b1 ^ 2 ≤ (4 : ℝ) ^ (k + 1) * (Rr / b1 ^ 2) := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
        calc (1 : ℝ) = 4 ^ 0 := by norm_num
          _ ≤ 4 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.zero_le _)
      nlinarith [hs_pos, h1]
    have hmono := hsubroot.2 (Rr / b1 ^ 2) ((4 : ℝ) ^ (k + 1) * (Rr / b1 ^ 2)) hs_ge hge
    have hspos : (0 : ℝ) < Real.sqrt (Rr / b1 ^ 2) := Real.sqrt_pos.2 hs_pos
    have h4spos : (0 : ℝ) < Real.sqrt ((4 : ℝ) ^ (k + 1) * (Rr / b1 ^ 2)) :=
      Real.sqrt_pos.2 (by nlinarith [hs_pos, h4pos])
    have hsq : Real.sqrt ((4 : ℝ) ^ (k + 1)) = (2 : ℝ) ^ (k + 1) := by
      have h2 : ((4 : ℝ) ^ (k + 1)) = ((2 : ℝ) ^ (k + 1)) ^ 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        ring
      rw [h2, Real.sqrt_sq (by positivity)]
    have hexp : Real.sqrt ((4 : ℝ) ^ (k + 1) * (Rr / b1 ^ 2))
        = (2 : ℝ) ^ (k + 1) * Real.sqrt (Rr / b1 ^ 2) := by
      rw [Real.sqrt_mul (le_of_lt h4pos), hsq]
    rw [harg]
    have hstep : φ ((4 : ℝ) ^ (k + 1) * (Rr / b1 ^ 2))
        = φ ((4 : ℝ) ^ (k + 1) * (Rr / b1 ^ 2)) /
            Real.sqrt ((4 : ℝ) ^ (k + 1) * (Rr / b1 ^ 2)) *
            Real.sqrt ((4 : ℝ) ^ (k + 1) * (Rr / b1 ^ 2)) := (div_mul_cancel₀ _ h4spos.ne').symm
    calc φ ((4 : ℝ) ^ (k + 1) * (Rr / b1 ^ 2))
        ≤ (φ (Rr / b1 ^ 2) / Real.sqrt (Rr / b1 ^ 2)) *
            Real.sqrt ((4 : ℝ) ^ (k + 1) * (Rr / b1 ^ 2)) := by
          rw [hstep]
          exact mul_le_mul_of_nonneg_right hmono (le_of_lt h4spos)
      _ = (2 : ℝ) ^ (k + 1) * φ (Rr / b1 ^ 2) := by
          rw [hexp]
          have hsq' : (φ (Rr / b1 ^ 2) / Real.sqrt (Rr / b1 ^ 2)) * Real.sqrt (Rr / b1 ^ 2)
              = φ (Rr / b1 ^ 2) := div_mul_cancel₀ _ hspos.ne'
          calc (φ (Rr / b1 ^ 2) / Real.sqrt (Rr / b1 ^ 2)) *
                ((2 : ℝ) ^ (k + 1) * Real.sqrt (Rr / b1 ^ 2))
              = ((φ (Rr / b1 ^ 2) / Real.sqrt (Rr / b1 ^ 2)) * Real.sqrt (Rr / b1 ^ 2)) *
                  (2 : ℝ) ^ (k + 1) := by ring
            _ = φ (Rr / b1 ^ 2) * (2 : ℝ) ^ (k + 1) := by rw [hsq']
            _ = (2 : ℝ) ^ (k + 1) * φ (Rr / b1 ^ 2) := by ring
  -- (5) measurability of the empirical-process functional
  have hproj : ∀ (i : Fin n) (j : Fin m), Measurable (fun xs : Fin n → Fin m → 𝒳 => xs i j) :=
    fun i j => (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hV_meas : ∀ (f : 𝒳 → ℝ), Measurable f → Measurable (fun xs : Fin n → Fin m → 𝒳 =>
      ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        (↑(SignType.sign (u i (xs i j))) * min |u i (xs i j)| β) * (f (xs i j) - f0 (xs i j))
      - (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (f x - f0 x) ∂Px) := by
    intro f hf
    have hterm : ∀ (i : Fin n) (j : Fin m), Measurable (fun xs : Fin n → Fin m → 𝒳 =>
        (↑(SignType.sign (u i (xs i j))) * min |u i (xs i j)| β) * (f (xs i j) - f0 (xs i j))) := by
      intro i j
      have hp := hproj i j
      have hui : Measurable (fun xs : Fin n → Fin m → 𝒳 => u i (xs i j)) := (hu i).comp hp
      have h1 : Measurable (fun xs : Fin n → Fin m → 𝒳 =>
          ↑(SignType.sign (u i (xs i j))) * min |u i (xs i j)| β) :=
        (hsign_meas.comp hui).mul ((continuous_abs.measurable.comp hui).min measurable_const)
      exact h1.mul ((hf.comp hp).sub (hf0.comp hp))
    have hemp_m : Measurable (fun xs : Fin n → Fin m → 𝒳 =>
        ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          (↑(SignType.sign (u i (xs i j))) * min |u i (xs i j)| β) * (f (xs i j) - f0 (xs i j))) :=
      measurable_const.mul
        (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hterm i j)))
    exact hemp_m.sub measurable_const
  have hV_measV : ∀ (f : 𝒳 → ℝ), Measurable f →
      Measurable (fun xs : Fin n → Fin m → 𝒳 => V xs f) := by
    intro f hf
    have h := hV_meas f hf
    simpa only [hV] using h
  have hM_meas : ∀ k : ℕ, Measurable (M k) := by
    intro k
    by_cases h : (A k).Nonempty
    · have hfun : M k = fun xs : Fin n → Fin m → 𝒳 => (A k).sup' h (fun g => |V xs g.1|) := by
        funext xs
        simp only [hM]
        exact dif_pos h
      rw [hfun]
      have hsup_m : Measurable ((A k).sup' h (fun g (y : Fin n → Fin m → 𝒳) => |V y g.1|)) :=
        Finset.measurable_sup' h
          (fun g _ => continuous_abs.measurable.comp (hV_measV g.1 (h𝓕 g.1 (hSF g.2))))
      have heq : (fun xs : Fin n → Fin m → 𝒳 => (A k).sup' h (fun g => |V xs g.1|))
          = (A k).sup' h (fun g (y : Fin n → Fin m → 𝒳) => |V y g.1|) := by
        funext xs
        exact (Finset.sup'_apply h (fun g (y : Fin n → Fin m → 𝒳) => |V y g.1|) xs).symm
      rw [heq]
      exact hsup_m
    · have hfun : M k = fun _ : Fin n → Fin m → 𝒳 => (0 : ℝ) := by
        funext xs
        simp only [hM]
        exact dif_neg h
      rw [hfun]
      exact measurable_const
  -- (6) the goal integrand
  set G : (Fin n → Fin m → 𝒳) → ℝ := fun xarr =>
      (if h : t.Nonempty then
        t.sup' h (fun g =>
          |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m,
                (↑(SignType.sign (u i (xarr i j))) * min |u i (xarr i j)| β) *
                  (g.1 (xarr i j) - f0 (xarr i j))
            - (n : ℝ)⁻¹ * ∑ i : Fin n,
                ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (g.1 x - f0 x) ∂Px|
          / (∫ x, (g.1 x - f0 x) ^ 2 ∂Px + Rr))
      else 0) with hG
  have hG_meas : Measurable G := by
    have hcoef_meas : ∀ (g : {g : 𝒳 → ℝ // g ∈ S}), Measurable (fun xs : Fin n → Fin m → 𝒳 =>
        |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              (↑(SignType.sign (u i (xs i j))) * min |u i (xs i j)| β) *
                (g.1 (xs i j) - f0 (xs i j))
          - (n : ℝ)⁻¹ * ∑ i : Fin n,
              ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (g.1 x - f0 x) ∂Px|
        / (∫ x, (g.1 x - f0 x) ^ 2 ∂Px + Rr)) := by
      intro g
      exact (continuous_abs.measurable.comp (hV_meas g.1 (h𝓕 g.1 (hSF g.2)))).div_const _
    by_cases h : t.Nonempty
    · have hfun : G = fun xs : Fin n → Fin m → 𝒳 =>
          t.sup' h (fun g =>
            |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  (↑(SignType.sign (u i (xs i j))) * min |u i (xs i j)| β) *
                    (g.1 (xs i j) - f0 (xs i j))
              - (n : ℝ)⁻¹ * ∑ i : Fin n,
                  ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (g.1 x - f0 x) ∂Px|
            / (∫ x, (g.1 x - f0 x) ^ 2 ∂Px + Rr)) := by
        funext xs
        exact dif_pos h
      rw [hfun]
      have hsup_m : Measurable (t.sup' h (fun g (y : Fin n → Fin m → 𝒳) =>
          |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m,
                (↑(SignType.sign (u i (y i j))) * min |u i (y i j)| β) *
                  (g.1 (y i j) - f0 (y i j))
            - (n : ℝ)⁻¹ * ∑ i : Fin n,
                ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (g.1 x - f0 x) ∂Px|
          / (∫ x, (g.1 x - f0 x) ^ 2 ∂Px + Rr))) :=
        Finset.measurable_sup' h (fun g _ => hcoef_meas g)
      have heq : (fun xs : Fin n → Fin m → 𝒳 => t.sup' h (fun g =>
            |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  (↑(SignType.sign (u i (xs i j))) * min |u i (xs i j)| β) *
                    (g.1 (xs i j) - f0 (xs i j))
              - (n : ℝ)⁻¹ * ∑ i : Fin n,
                  ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (g.1 x - f0 x) ∂Px|
            / (∫ x, (g.1 x - f0 x) ^ 2 ∂Px + Rr)))
          = t.sup' h (fun g (y : Fin n → Fin m → 𝒳) =>
            |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  (↑(SignType.sign (u i (y i j))) * min |u i (y i j)| β) *
                    (g.1 (y i j) - f0 (y i j))
              - (n : ℝ)⁻¹ * ∑ i : Fin n,
                  ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (g.1 x - f0 x) ∂Px|
            / (∫ x, (g.1 x - f0 x) ^ 2 ∂Px + Rr)) := by
        funext xs
        exact (Finset.sup'_apply h (fun g (y : Fin n → Fin m → 𝒳) =>
          |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m,
                (↑(SignType.sign (u i (y i j))) * min |u i (y i j)| β) *
                  (g.1 (y i j) - f0 (y i j))
            - (n : ℝ)⁻¹ * ∑ i : Fin n,
                ∫ x, (↑(SignType.sign (u i x)) * min |u i x| β) * (g.1 x - f0 x) ∂Px|
          / (∫ x, (g.1 x - f0 x) ^ 2 ∂Px + Rr)) xs).symm
      rw [heq]
      exact hsup_m
    · have hfun : G = fun _ : Fin n → Fin m → 𝒳 => (0 : ℝ) := by
        funext xs
        exact dif_neg h
      rw [hfun]
      exact measurable_const
  have hX_meas' : Measurable (fun ω : Ωp => X ω) := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    exact hX_meas (i, j)
  -- (6) pointwise dyadic domination of the goal integrand
  have hmemA : ∀ (k : ℕ) (g : {g : 𝒳 → ℝ // g ∈ S}), g ∈ A k ↔ g ∈ t ∧ cf g ≤ 4 ^ (k + 1) * Rr := by
    intro k g
    rw [hA]
    exact Finset.mem_filter
  have hAK : ∀ g ∈ t, g ∈ A K := by
    intro g hg
    exact (hmemA K g).2 ⟨hg, le_trans (hcf_le g) hK⟩
  have hcoverAux : ∀ k, k ≤ K → ∀ g ∈ A k, ∃ j, j ≤ k ∧ g ∈ A j ∧ 4 ^ j * Rr ≤ cf g + Rr := by
    intro k
    induction k with
    | zero =>
        intro _ g hg0
        exact ⟨0, le_rfl, hg0, by
          simp only [pow_zero, one_mul]
          linarith [hcf_nonneg g]⟩
    | succ k ih =>
        intro hkS g hg
        by_cases hgk : g ∈ A k
        · obtain ⟨j, hj1, hj2, hj3⟩ := ih (Nat.le_of_succ_le hkS) g hgk
          exact ⟨j, Nat.le_succ_of_le hj1, hj2, hj3⟩
        · have hgt : g ∈ t := ((hmemA (k + 1) g).1 hg).1
          have hcfk : ¬ cf g ≤ 4 ^ (k + 1) * Rr := by
            intro hc
            exact hgk ((hmemA k g).2 ⟨hgt, hc⟩)
          refine ⟨k + 1, le_rfl, hg, ?_⟩
          have hlt : 4 ^ (k + 1) * Rr < cf g := not_le.1 hcfk
          linarith
  have hcover : ∀ g ∈ t, ∃ j, j ≤ K ∧ g ∈ A j ∧ 4 ^ j * Rr ≤ cf g + Rr :=
    fun g hg => hcoverAux K le_rfl g (hAK g hg)
  have hratio_le : ∀ (xs : Fin n → Fin m → 𝒳) (g : {g : 𝒳 → ℝ // g ∈ S}), g ∈ t →
      |V xs g.1| / (cf g + Rr) ≤ ∑ k ∈ Finset.range (K + 1), (4 ^ k * Rr)⁻¹ * M k xs := by
    intro xs g hg
    obtain ⟨j, hjK, hjA, hjcf⟩ := hcover g hg
    have h4pos : (0 : ℝ) < 4 ^ j * Rr := mul_pos (pow_pos (by norm_num) j) hRr_pos
    have hcfpos : (0 : ℝ) < cf g + Rr := by linarith [hcf_nonneg g]
    have hinv : (cf g + Rr)⁻¹ ≤ (4 ^ j * Rr)⁻¹ := inv_anti₀ h4pos hjcf
    have hstep1 : |V xs g.1| / (cf g + Rr) ≤ |V xs g.1| * (4 ^ j * Rr)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
    have hAj : (A j).Nonempty := ⟨g, hjA⟩
    have hVle : |V xs g.1| ≤ M j xs := by
      rw [hM]
      simp only [dif_pos hAj]
      exact Finset.le_sup' (f := fun h => |V xs h.1|) hjA
    have hnonneg : ∀ k ∈ Finset.range (K + 1), 0 ≤ (4 ^ k * Rr)⁻¹ * M k xs := by
      intro k _
      have h1 : (0 : ℝ) < 4 ^ k * Rr := mul_pos (pow_pos (by norm_num) k) hRr_pos
      exact mul_nonneg (le_of_lt (inv_pos.2 h1)) (hM_nonneg k xs)
    have hmemj : j ∈ Finset.range (K + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hjK)
    calc |V xs g.1| / (cf g + Rr) ≤ |V xs g.1| * (4 ^ j * Rr)⁻¹ := hstep1
      _ ≤ M j xs * (4 ^ j * Rr)⁻¹ :=
          mul_le_mul_of_nonneg_right hVle (le_of_lt (inv_pos.2 h4pos))
      _ = (4 ^ j * Rr)⁻¹ * M j xs := by ring
      _ ≤ ∑ k ∈ Finset.range (K + 1), (4 ^ k * Rr)⁻¹ * M k xs :=
          Finset.single_le_sum hnonneg hmemj
  have hsum_nonneg : ∀ xs : Fin n → Fin m → 𝒳,
      0 ≤ ∑ k ∈ Finset.range (K + 1), (4 ^ k * Rr)⁻¹ * M k xs := by
    intro xs
    refine Finset.sum_nonneg (fun k _ => ?_)
    have h1 : (0 : ℝ) < 4 ^ k * Rr := mul_pos (pow_pos (by norm_num) k) hRr_pos
    exact mul_nonneg (le_of_lt (inv_pos.2 h1)) (hM_nonneg k xs)
  have hG_le_sum : ∀ xs : Fin n → Fin m → 𝒳,
      G xs ≤ ∑ k ∈ Finset.range (K + 1), (4 ^ k * Rr)⁻¹ * M k xs := by
    intro xs
    by_cases ht : t.Nonempty
    · have hGval : G xs = t.sup' ht (fun g => |V xs g.1| / (cf g + Rr)) := by
        simp only [hG]
        exact dif_pos ht
      rw [hGval]
      exact hsupL ht (fun g => |V xs g.1| / (cf g + Rr))
        (∑ k ∈ Finset.range (K + 1), (4 ^ k * Rr)⁻¹ * M k xs)
        (fun g hg => hratio_le xs g hg)
    · have hGval : G xs = 0 := by
        simp only [hG]
        exact dif_neg ht
      rw [hGval]
      exact hsum_nonneg xs
  -- (7) boundedness, integrability and the integral comparison
  have hC4_nonneg : (0 : ℝ) ≤ 4 * β * b1 :=
    mul_nonneg (mul_nonneg (by norm_num) hβ) hb1_nonneg
  have hG_nonneg : ∀ xs : Fin n → Fin m → 𝒳, 0 ≤ G xs := by
    intro xs
    by_cases ht : t.Nonempty
    · have hval : G xs = t.sup' ht (fun g => |V xs g.1| / (cf g + Rr)) := by
        simp only [hG]
        exact dif_pos ht
      rw [hval]
      refine hsupN ht (fun g => |V xs g.1| / (cf g + Rr)) (fun g _ => ?_)
      exact div_nonneg (abs_nonneg _) (by linarith [hcf_nonneg g, hRr_pos])
    · have hval : G xs = 0 := by
        simp only [hG]
        exact dif_neg ht
      rw [hval]
  have hG_bound : ∀ xs : Fin n → Fin m → 𝒳, G xs ≤ 4 * β * b1 / Rr := by
    intro xs
    by_cases ht : t.Nonempty
    · have hval : G xs = t.sup' ht (fun g => |V xs g.1| / (cf g + Rr)) := by
        simp only [hG]
        exact dif_pos ht
      rw [hval]
      refine hsupL ht (fun g => |V xs g.1| / (cf g + Rr)) (4 * β * b1 / Rr) (fun g _ => ?_)
      have h2 : |V xs g.1| ≤ 4 * β * b1 := hV_bound xs g.1 (hSF g.2)
      have h3 : Rr ≤ cf g + Rr := by linarith [hcf_nonneg g]
      have h4 : (cf g + Rr)⁻¹ ≤ Rr⁻¹ := inv_anti₀ hRr_pos h3
      have h5 : (0 : ℝ) ≤ (cf g + Rr)⁻¹ := inv_nonneg.2 (by linarith [hcf_nonneg g, hRr_pos])
      calc |V xs g.1| / (cf g + Rr) = |V xs g.1| * (cf g + Rr)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (4 * β * b1) * (cf g + Rr)⁻¹ := mul_le_mul_of_nonneg_right h2 h5
        _ ≤ (4 * β * b1) * Rr⁻¹ := mul_le_mul_of_nonneg_left h4 hC4_nonneg
        _ = 4 * β * b1 / Rr := by rw [div_eq_mul_inv]
    · have hval : G xs = 0 := by
        simp only [hG]
        exact dif_neg ht
      rw [hval]
      exact div_nonneg hC4_nonneg (le_of_lt hRr_pos)
  have hM_bound : ∀ (k : ℕ) (xs : Fin n → Fin m → 𝒳), |M k xs| ≤ 4 * β * b1 := by
    intro k xs
    by_cases h : (A k).Nonempty
    · have hval : M k xs = (A k).sup' h (fun g => |V xs g.1|) := by
        simp only [hM]
        exact dif_pos h
      have hnn : 0 ≤ (A k).sup' h (fun g => |V xs g.1|) :=
        hsupN h (fun g => |V xs g.1|) (fun g _ => abs_nonneg _)
      rw [hval, abs_of_nonneg hnn]
      exact hsupL h (fun g => |V xs g.1|) (4 * β * b1)
        (fun g hg => hV_bound xs g.1 (hSF g.2))
    · have hval : M k xs = 0 := by
        simp only [hM]
        exact dif_neg h
      rw [hval, abs_zero]
      exact hC4_nonneg
  haveI hfin : IsFiniteMeasure (μ.map X) := MeasureTheory.Measure.isFiniteMeasure_map μ X
  have hM_int : ∀ k : ℕ, Integrable (M k) (μ.map X) := by
    intro k
    refine Integrable.of_bound (hM_meas k).aestronglyMeasurable (4 * β * b1) ?_
    filter_upwards with xs
    rw [Real.norm_eq_abs]
    exact hM_bound k xs
  have hterm_int : ∀ k : ℕ, Integrable (fun xs => (4 ^ k * Rr)⁻¹ * M k xs) (μ.map X) :=
    fun k => (hM_int k).const_mul _
  have hsum_int : Integrable
      (fun xs => ∑ k ∈ Finset.range (K + 1), (4 ^ k * Rr)⁻¹ * M k xs) (μ.map X) :=
    MeasureTheory.integrable_finset_sum (Finset.range (K + 1))
      (f := fun k (xs : Fin n → Fin m → 𝒳) => (4 ^ k * Rr)⁻¹ * M k xs)
      (fun k _ => hterm_int k)
  have hG_int : Integrable G (μ.map X) := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable (4 * β * b1 / Rr) ?_
    filter_upwards with xs
    rw [Real.norm_eq_abs, abs_of_nonneg (hG_nonneg xs)]
    exact hG_bound xs
  have hint_le : ∫ xs, G xs ∂(μ.map X) ≤
      ∫ xs, (∑ k ∈ Finset.range (K + 1), (4 ^ k * Rr)⁻¹ * M k xs) ∂(μ.map X) :=
    integral_mono hG_int hsum_int hG_le_sum
  have hsum_int_eq : (∫ xs, (∑ k ∈ Finset.range (K + 1), (4 ^ k * Rr)⁻¹ * M k xs) ∂(μ.map X))
      = ∑ k ∈ Finset.range (K + 1), (4 ^ k * Rr)⁻¹ * ∫ xs, M k xs ∂(μ.map X) := by
    have h1 := MeasureTheory.integral_finset_sum (μ := μ.map X) (Finset.range (K + 1))
      (f := fun k (xs : Fin n → Fin m → 𝒳) => (4 ^ k * Rr)⁻¹ * M k xs)
      (fun k _ => hterm_int k)
    rw [h1]
    exact Finset.sum_congr rfl (fun k _ => MeasureTheory.integral_const_mul _ _)
  have hshell : ∀ k ∈ Finset.range (K + 1),
      ∫ xs, M k xs ∂(μ.map X) ≤ 4 * β * b1 * φ ((4 : ℝ) ^ (k + 1) * Rr / b1 ^ 2) := by
    intro k hk
    have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
      calc (1 : ℝ) = 4 ^ 0 := by norm_num
        _ ≤ 4 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.zero_le _)
    have hρ : b1 ^ 2 * rstar ≤ (4 : ℝ) ^ (k + 1) * Rr := by
      nlinarith [hRr_ge, h4ge, hRr_pos]
    have hs : ∀ g ∈ A k, integratedSquaredError Px g.1 f0 ≤ (4 : ℝ) ^ (k + 1) * Rr :=
      fun g hg => ((hmemA k g).1 hg).2
    exact statopia_math_node_4261890760_cab409cb Px hPx 𝓕 f0 b1 n m hn hm μ hμ X φ rstar
      h𝓕 hf0 hb1_pos hb1_f0 hb1_class hX_meas hX_indep hX_law
      ⟨hrstar, hb1pos, hsubroot, hphistar, hfixbound⟩ S hSF β hβ u hu
      ((4 : ℝ) ^ (k + 1) * Rr) hρ (A k) hs
  have hgeom : (∑ k ∈ Finset.range (K + 1),
      (4 ^ k * Rr)⁻¹ * (4 * β * b1 * φ ((4 : ℝ) ^ (k + 1) * Rr / b1 ^ 2)))
      ≤ 16 * β * b1 * φ (Rr / b1 ^ 2) / Rr := by
    have hgeom_aux : ∀ n : ℕ, (∑ k ∈ Finset.range n, (2 : ℝ) * (1 / 2 : ℝ) ^ k) ≤ 4 := by
      intro n
      have hgeo : (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Finset.sum_range_succ, ih, pow_succ]
            ring
      calc (∑ k ∈ Finset.range n, (2 : ℝ) * (1 / 2 : ℝ) ^ k)
          = 2 * (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) := by rw [Finset.mul_sum]
        _ = 2 * (2 - 2 * (1 / 2 : ℝ) ^ n) := by rw [hgeo]
        _ ≤ 4 := by
            have h : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
            linarith
    have hid : ∀ k : ℕ, (4 : ℝ) ^ k * (2 * (1 / 2 : ℝ) ^ k) = (2 : ℝ) ^ (k + 1) := by
      intro k
      rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow],
          show (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ by
            rw [one_div, inv_pow],
          pow_succ]
      have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
      field_simp
    have hfac : (∑ k ∈ Finset.range (K + 1),
        (4 ^ k * Rr)⁻¹ * (4 * β * b1 * φ ((4 : ℝ) ^ (k + 1) * Rr / b1 ^ 2)))
        = (4 * β * b1 / Rr) * ∑ k ∈ Finset.range (K + 1),
            ((4 : ℝ) ^ k)⁻¹ * φ ((4 : ℝ) ^ (k + 1) * Rr / b1 ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [hfac]
    have hsum_le : (∑ k ∈ Finset.range (K + 1),
        ((4 : ℝ) ^ k)⁻¹ * φ ((4 : ℝ) ^ (k + 1) * Rr / b1 ^ 2))
        ≤ ∑ k ∈ Finset.range (K + 1), (2 * (1 / 2 : ℝ) ^ k) * φ (Rr / b1 ^ 2) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      have h1 : ((4 : ℝ) ^ k) * (2 * (1 / 2 : ℝ) ^ k) = (2 : ℝ) ^ (k + 1) := hid k
      have hφk : φ ((4 : ℝ) ^ (k + 1) * Rr / b1 ^ 2)
          ≤ ((4 : ℝ) ^ k * (2 * (1 / 2 : ℝ) ^ k)) * φ (Rr / b1 ^ 2) := by
        rw [h1]
        exact hscale k
      calc ((4 : ℝ) ^ k)⁻¹ * φ ((4 : ℝ) ^ (k + 1) * Rr / b1 ^ 2)
          ≤ ((4 : ℝ) ^ k)⁻¹ * (((4 : ℝ) ^ k * (2 * (1 / 2 : ℝ) ^ k)) * φ (Rr / b1 ^ 2)) :=
            mul_le_mul_of_nonneg_left hφk (by positivity)
        _ = (2 * (1 / 2 : ℝ) ^ k) * φ (Rr / b1 ^ 2) := by
            have h4k : ((4 : ℝ) ^ k) ≠ 0 := by positivity
            field_simp
    calc (4 * β * b1 / Rr) * (∑ k ∈ Finset.range (K + 1),
          ((4 : ℝ) ^ k)⁻¹ * φ ((4 : ℝ) ^ (k + 1) * Rr / b1 ^ 2))
        ≤ (4 * β * b1 / Rr) * (∑ k ∈ Finset.range (K + 1),
            (2 * (1 / 2 : ℝ) ^ k) * φ (Rr / b1 ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg hC4_nonneg hRr_pos.le)
      _ = (4 * β * b1 / Rr) * ((∑ k ∈ Finset.range (K + 1), (2 : ℝ) * (1 / 2 : ℝ) ^ k)
            * φ (Rr / b1 ^ 2)) := by
          rw [← Finset.sum_mul]
      _ ≤ (4 * β * b1 / Rr) * (4 * φ (Rr / b1 ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hC4_nonneg hRr_pos.le)
          exact mul_le_mul_of_nonneg_right (hgeom_aux (K + 1)) hφ_nonneg
      _ = 16 * β * b1 * φ (Rr / b1 ^ 2) / Rr := by
          have hRr : Rr ≠ 0 := ne_of_gt hRr_pos
          field_simp
          ring
  calc ∫ xs, G xs ∂(μ.map X)
      ≤ ∫ xs, (∑ k ∈ Finset.range (K + 1), (4 ^ k * Rr)⁻¹ * M k xs) ∂(μ.map X) := hint_le
    _ = ∑ k ∈ Finset.range (K + 1), (4 ^ k * Rr)⁻¹ * ∫ xs, M k xs ∂(μ.map X) := hsum_int_eq
    _ ≤ ∑ k ∈ Finset.range (K + 1),
          (4 ^ k * Rr)⁻¹ * (4 * β * b1 * φ ((4 : ℝ) ^ (k + 1) * Rr / b1 ^ 2)) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have h1 : (0 : ℝ) < 4 ^ k * Rr := mul_pos (pow_pos (by norm_num) k) hRr_pos
        exact mul_le_mul_of_nonneg_left (hshell k hk) (le_of_lt (inv_pos.2 h1))
    _ ≤ 16 * β * b1 * φ (Rr / b1 ^ 2) / Rr := hgeom
  /- @proof-region region.target-node.session.814ed46f94f61507 end -/

end

end Statlib.Imported

