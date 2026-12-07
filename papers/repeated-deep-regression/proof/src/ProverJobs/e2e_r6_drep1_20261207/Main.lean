import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.e2e_r6_drep1_20261207.ExternalNodes.Node_3af2af7736d446499f65
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes
import ProverJobs.e2e_r6_drep1_20261207.Base

namespace PaperProofTasks.e2e_r6_drep1_20261207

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

theorem Theorem_1_thm_thm1_Deep_Regression_for_Repeated_Measurements :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (Ωs : Set (Fin d → ℝ)),
        Ωs ⊆ unitCubeSet d →
        MeasurableSet Ωs →
        ∀ (Px : Measure Ωs), IsProbabilityMeasure Px →
          Px ≪ Measure.comap (Subtype.val : Ωs → (Fin d → ℝ))
                  ((volume : Measure (Fin d → ℝ)).restrict Ωs) →
          ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
            ∀ {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp), IsProbabilityMeasure μ →
              ∀ (f0 : Ωs → ℝ) (𝓕 : FunctionClass Ωs) (b1 b2 b3 rstar : ℝ) (φ : ℝ → ℝ)
                (X : Ωp → Fin n → Fin m → Ωs) (U : Ωp → Fin n → Ωs → ℝ)
                (ε : Ωp → Fin n → Fin m → ℝ) (Y : Ωp → Fin n → Fin m → ℝ)
                (fhat : Ωp → Ωs → ℝ),
                RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0 →
                SupNormBoundAssumption 𝓕 f0 b1 →
                IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X →
                IsEmpiricalRiskMinimizer Y X 𝓕 fhat →
                Measurable f0 →
                IsMeasurableClass 𝓕 →
                HasCountablePointwiseDenseSubclass 𝓕 →
                Integrable (fun ω => ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) μ →
                Measurable (fun p : Ωp × Ωs => fhat p.1 p.2) →
                (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ) ≤
                  c * (classApproximationError Px 𝓕 f0
                        + (b1 ^ 2 + b2 ^ 2) / (n : ℝ)
                        + (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                            (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
                              + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2))
:= by
  /- @proof-region region.root.fa347f0cfc18 begin -/
  obtain ⟨c801, c802, hc801, hc802, hdevT⟩ := statopia_math_node_1255532641_98230217
  obtain ⟨KU, hKUpos, hUch⟩ := statopia_math_node_2688691659_5b61b32a
  obtain ⟨Keps, hKepspos, hEch⟩ := statopia_math_node_656693970_1ad2cd17 0 0
  refine ⟨4 + (64 + 8 * KU) + (16 * max KU Keps + 4 * c801 + 4 * c802), ?_, ?_⟩
  · have h1 : (0 : ℝ) < max KU Keps := lt_of_lt_of_le hKUpos (le_max_left _ _)
    linarith only [hKUpos, hc801, hc802, h1]
  · intro d Ωs hΩs hΩmeas Px hPx hPxac n m hn hm Ωp instΩp μ hμ f0 𝓕 b1 b2 b3 rstar φ X U ε Y
      fhat hmodel hsup hfix herm hf0 hclass hSC hint hjoint
    haveI hPx' : IsProbabilityMeasure Px := hPx
    haveI hμ' : IsProbabilityMeasure μ := hμ
    have hdev := hdevT d Ωs hΩs hΩmeas Px hPx hPxac n m hn hm μ hμ f0 𝓕 b1 b2 b3 rstar φ X U ε Y
      fhat hmodel hsup hfix herm hf0 hclass hSC hint hjoint
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith only [hn1]
    have hmpos : (0 : ℝ) < (m : ℝ) := by linarith only [hm1]
    have hnmpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by nlinarith only [hnpos, hmpos]
    have hninv : (0 : ℝ) ≤ ((n : ℝ))⁻¹ := inv_nonneg.mpr (le_of_lt hnpos)
    have hinvnn : (0 : ℝ) ≤ 1 / ((n : ℝ) * (m : ℝ)) := le_of_lt (one_div_pos.mpr hnmpos)
    have hBnn : (0 : ℝ) ≤ rstar + 1 / ((n : ℝ) * (m : ℝ)) :=
      add_nonneg (le_of_lt hfix.1) hinvnn
    have hBge : rstar ≤ rstar + 1 / ((n : ℝ) * (m : ℝ)) := le_add_of_nonneg_right hinvnn
    have hinvB : 1 / ((n : ℝ) * (m : ℝ)) ≤ rstar + 1 / ((n : ℝ) * (m : ℝ)) :=
      le_add_of_nonneg_left (le_of_lt hfix.1)
    have hb1sq : (0 : ℝ) ≤ b1 ^ 2 := sq_nonneg b1
    have hb2sq : (0 : ℝ) ≤ b2 ^ 2 := sq_nonneg b2
    have hL2 : (0 : ℝ) ≤ b2 ^ 2 * (Real.log (n : ℝ)) ^ 2 := by positivity
    have hL3 : (0 : ℝ) ≤ b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2 := by positivity
    have hPhinn : (0 : ℝ) ≤ b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
        + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2 := by linarith only [hb1sq, hL2, hL3]
    have hqnn : (0 : ℝ) ≤ (b1 ^ 2 + b2 ^ 2) / (n : ℝ) :=
      div_nonneg (by linarith only [hb1sq, hb2sq]) (le_of_lt hnpos)
    have hq2 : b2 ^ 2 / (n : ℝ) ≤ (b1 ^ 2 + b2 ^ 2) / (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_right (by linarith only [hb1sq] : b2 ^ 2 ≤ b1 ^ 2 + b2 ^ 2) hninv
      simpa [div_eq_mul_inv] using h
    have hc0nn : (0 : ℝ) ≤ c801 := by linarith only [hc801]
    have hc8nn : (0 : ℝ) ≤ c802 := le_of_lt hc802
    have hKUnn : (0 : ℝ) ≤ KU := le_of_lt hKUpos
    have hKepnn : (0 : ℝ) ≤ Keps := le_of_lt hKepspos
    have hMnn : (0 : ℝ) ≤ max KU Keps := le_trans hKUnn (le_max_left _ _)
    have hKUle : KU ≤ max KU Keps := le_max_left _ _
    have hKele : Keps ≤ max KU Keps := le_max_right _ _
    have hc4 : (4 : ℝ) ≤ 4 + (64 + 8 * KU) + (16 * max KU Keps + 4 * c801 + 4 * c802) := by
      linarith only [hKUnn, hc0nn, hc8nn, hMnn]
    have hck1 : (64 + 8 * KU) ≤ 4 + (64 + 8 * KU) + (16 * max KU Keps + 4 * c801 + 4 * c802) := by
      linarith only [hMnn, hc0nn, hc8nn]
    have hck2 : (16 * max KU Keps + 4 * c801 + 4 * c802) ≤
        4 + (64 + 8 * KU) + (16 * max KU Keps + 4 * c801 + 4 * c802) := by
      linarith only [hKUnn]
    have hmid : b1 ^ 2 * (rstar + 1 / ((n : ℝ) * (m : ℝ))) ≤
        (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
          (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
            + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := by
      nlinarith only [hb1sq, hL2, hL3, hBnn]
    have hb1rstar : b1 ^ 2 * rstar ≤
        (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
          (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
            + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := by
      have hstep : b1 ^ 2 * rstar ≤ b1 ^ 2 * (rstar + 1 / ((n : ℝ) * (m : ℝ))) := by
        nlinarith only [hb1sq, hBge]
      linarith only [hstep, hmid]
    have hinvphi : b1 ^ 2 / ((n : ℝ) * (m : ℝ)) ≤
        (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
          (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
            + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := by
      have hstep : b1 ^ 2 * (1 / ((n : ℝ) * (m : ℝ))) ≤
          b1 ^ 2 * (rstar + 1 / ((n : ℝ) * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hinvB hb1sq
      have hstep2 : b1 ^ 2 / ((n : ℝ) * (m : ℝ)) ≤
          b1 ^ 2 * (rstar + 1 / ((n : ℝ) * (m : ℝ))) := by
        simpa [div_eq_mul_inv, one_div] using hstep
      linarith only [hstep2, hmid]
    rcases lt_or_ge (n * m) 2 with hlt | hge
    · have hnm1 : n * m = 1 := by
        have h1 : 1 ≤ n * m := by
          calc 1 = 1 * 1 := by norm_num
            _ ≤ n * m := Nat.mul_le_mul hn hm
        omega
      have hB1 : ∀ ω x, |fhat ω x - f0 x| ≤ 2 * b1 := by
        intro ω x
        have h1 : |fhat ω x| ≤ b1 := hsup.2.2 (fhat ω) (herm ω).1 x
        have h2 : |f0 x| ≤ b1 := hsup.2.1 x
        have h3 : |fhat ω x - f0 x| ≤ |fhat ω x| + |f0 x| := by
          simpa using abs_add_le (fhat ω x) (-(f0 x))
        linarith only [h3, h1, h2]
      have hA0h : (0 : ℝ) ≤ classApproximationError Px 𝓕 f0 := by
        unfold classApproximationError
        by_cases hne : ((fun f : ↑Ωs → ℝ => integratedSquaredError Px f f0) '' 𝓕).Nonempty
        · refine le_csInf hne ?_
          rintro _ ⟨f, -, rfl⟩
          unfold integratedSquaredError
          exact integral_nonneg (fun x => by positivity)
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          rw [hne, Real.sInf_empty]
      have hP4 : (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ) ≤ 4 * b1 ^ 2 := by
        have hinner : ∀ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ≤ 4 * b1 ^ 2 := by
          intro ω
          have hle : ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ≤ ∫ _ : ↑Ωs, 4 * b1 ^ 2 ∂Px := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => sq_nonneg _))
              (integrable_const (μ := Px) (4 * b1 ^ 2)) (Filter.Eventually.of_forall (fun x => ?_))
            have habs := abs_le.mp (hB1 ω x)
            have h1 : 0 ≤ 2 * b1 - (fhat ω x - f0 x) := by linarith only [habs.2]
            have h2 : 0 ≤ 2 * b1 + (fhat ω x - f0 x) := by linarith only [habs.1]
            have hmul : 0 ≤ (2 * b1 - (fhat ω x - f0 x)) * (2 * b1 + (fhat ω x - f0 x)) :=
              mul_nonneg h1 h2
            nlinarith only [hmul]
          have hconst : (∫ _ : ↑Ωs, 4 * b1 ^ 2 ∂Px) = 4 * b1 ^ 2 := by simp
          rw [hconst] at hle
          exact hle
        have hstep := integral_mono_ae hint (integrable_const (μ := μ) (4 * b1 ^ 2))
          (Filter.Eventually.of_forall hinner)
        have hconst : (∫ _ : Ωp, 4 * b1 ^ 2 ∂μ) = 4 * b1 ^ 2 := by simp
        rw [hconst] at hstep
        exact hstep
      have hBFnn : (0 : ℝ) ≤ (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
          (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
            + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := mul_nonneg hBnn hPhinn
      have hphi : b1 ^ 2 ≤ b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
          + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2 := by linarith only [hL2, hL3]
      have hnmcast : (n : ℝ) * (m : ℝ) = 1 := by
        rw [← Nat.cast_mul, hnm1]
        norm_num
      have hone : 1 / ((n : ℝ) * (m : ℝ)) = 1 := by
        rw [hnmcast]
        norm_num
      have hBge1 : (1 : ℝ) ≤ rstar + 1 / ((n : ℝ) * (m : ℝ)) := by
        rw [hone]
        linarith only [hfix.1]
      have hBphi : b1 ^ 2 ≤ (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
          (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
            + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := by
        have h1 : 1 * b1 ^ 2 ≤ (rstar + 1 / ((n : ℝ) * (m : ℝ))) * b1 ^ 2 :=
          mul_le_mul_of_nonneg_right hBge1 hb1sq
        have h2 : (rstar + 1 / ((n : ℝ) * (m : ℝ))) * b1 ^ 2 ≤
            (rstar + 1 / ((n : ℝ) * (m : ℝ))) * (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
              + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left hphi hBnn
        linarith only [h1, h2]
      refine le_trans hP4 ?_
      have hCnn : (0 : ℝ) ≤ 4 + (64 + 8 * KU) + (16 * max KU Keps + 4 * c801 + 4 * c802) := by
        linarith only [hc4]
      have h1 : 4 * b1 ^ 2 ≤ 4 * ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
          (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
            + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) := by
        nlinarith only [hBphi]
      have h2 : 4 * ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
          (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
            + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) ≤
          (4 + (64 + 8 * KU) + (16 * max KU Keps + 4 * c801 + 4 * c802)) *
          ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
            (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
              + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) :=
        mul_le_mul_of_nonneg_right hc4 hBFnn
      have h3 : (4 + (64 + 8 * KU) + (16 * max KU Keps + 4 * c801 + 4 * c802)) *
          ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
            (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
              + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) ≤
          (4 + (64 + 8 * KU) + (16 * max KU Keps + 4 * c801 + 4 * c802)) *
            (classApproximationError Px 𝓕 f0 + (b1 ^ 2 + b2 ^ 2) / (n : ℝ) +
              (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
                  + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hCnn
        linarith only [hA0h, hqnn, hBFnn]
      linarith only [h1, h2, h3]
    · have hU := hUch Px 𝓕 f0 hclass hSC hf0 b1 rstar φ hsup n m hn hm μ b2 b3 X U ε Y fhat
        hmodel hfix herm hjoint hint
      have hH := statopia_math_node_4175484744_b6d35fb5 Px 𝓕 f0 b1 n m hn hm μ b2 b3 X U ε Y fhat
        hmodel hsup hf0 hclass herm hint hjoint
      have hE := hEch d Ωs hΩs hΩmeas Px hPx hPxac n m hn hm hge μ hμ f0 𝓕 b1 b2 b3 rstar φ X U ε Y
        fhat hmodel hsup hfix herm hf0 hclass hSC hint hjoint
      simp only [← one_div] at hH hE
      have hB : ∀ ω x, |fhat ω x - f0 x| ≤ 2 * b1 := by
        intro ω x
        have h1 : |fhat ω x| ≤ b1 := hsup.2.2 (fhat ω) (herm ω).1 x
        have h2 : |f0 x| ≤ b1 := hsup.2.1 x
        have h3 : |fhat ω x - f0 x| ≤ |fhat ω x| + |f0 x| := by
          simpa using abs_add_le (fhat ω x) (-(f0 x))
        linarith only [h3, h1, h2]
      have hR1 :
          (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
            ≤ 2 * (∫ ω, 1 / ((n : ℝ) * (m : ℝ)) * ∑ i : Fin n, ∑ j : Fin m,
                    (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ)
              + 2 * c801 * b1 ^ 2 * rstar + 2 * c802 * b1 ^ 2 / ((n : ℝ) * (m : ℝ)) := by
        have h := statopia_math_node_1359906686_f4a4a7a5 μ Px hn hm X hmodel.2.2.1
          f0 hf0 (fun p : Ωp × Ωs => fhat p.1 p.2) hjoint c801 c802 b1 rstar (2 * b1)
          (by linarith only [hc801]) hc802 hsup.1 (le_of_lt hfix.1) (by linarith only [hsup.1])
          hB hint hdev
        simpa using h
      have hA0 : (0 : ℝ) ≤ classApproximationError Px 𝓕 f0 := by
        clear hdevT hUch hEch hdev hmodel hsup hfix herm hf0 hclass hSC hint hjoint hge
        unfold classApproximationError
        by_cases hne : ((fun f : ↑Ωs → ℝ => integratedSquaredError Px f f0) '' 𝓕).Nonempty
        · refine le_csInf hne ?_
          rintro _ ⟨f, -, rfl⟩
          unfold integratedSquaredError
          exact integral_nonneg (fun x => by positivity)
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          rw [hne, Real.sInf_empty]
      have hU2 : 2 * |(1 / ((n : ℝ) * (m : ℝ))) * ∫ ω, ∑ i : Fin n, ∑ j : Fin m,
            U ω i (X ω i j) * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ| ≤
          2 * ((1 / 16) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
            + 8 * b2 ^ 2 / (n : ℝ)
            + KU * ((b1 ^ 2 + b2 ^ 2) / (n : ℝ))
            + KU * (rstar + 1 / ((n : ℝ) * (m : ℝ))) * (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hU (by norm_num)
      have hE2 : 2 * |(1 / ((n : ℝ) * (m : ℝ))) * ∫ ω, ∑ i : Fin n, ∑ j : Fin m,
            ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ| ≤
          2 * (((1 : ℝ) / 16) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
            + Keps * (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) :=
        mul_le_mul_of_nonneg_left hE (by norm_num)
      have hH3 : (∫ ω, 1 / ((n : ℝ) * (m : ℝ)) * ∑ i : Fin n, ∑ j : Fin m,
            (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ) ≤
          classApproximationError Px 𝓕 f0
            + 2 * ((1 / 16) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
                + 8 * b2 ^ 2 / (n : ℝ)
                + KU * ((b1 ^ 2 + b2 ^ 2) / (n : ℝ))
                + KU * (rstar + 1 / ((n : ℝ) * (m : ℝ))) * (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2))
            + 2 * (((1 : ℝ) / 16) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
                + Keps * (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                    (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) := by
        linarith only [hH, hU2, hE2]
      have htail : 2 * KU * (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
            (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2)
          + 2 * Keps * (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
              (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)
          ≤ 4 * max KU Keps * ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
              (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
                + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) := by
        have hBL : (0 : ℝ) ≤ (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
            (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2) :=
          mul_nonneg hBnn (by linarith only [hb1sq, hL2])
        have hCL : (0 : ℝ) ≤ (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
            (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) :=
          mul_nonneg hBnn (by linarith only [hb1sq, hL3])
        have h1 : KU * ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
              (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2))
            ≤ max KU Keps * ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
              (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_right hKUle hBL
        have h2 : Keps * ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
              (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2))
            ≤ max KU Keps * ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
              (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) :=
          mul_le_mul_of_nonneg_right hKele hCL
        have h4 : (0 : ℝ) ≤ max KU Keps * ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
            (b2 ^ 2 * (Real.log (n : ℝ)) ^ 2)) :=
          mul_nonneg hMnn (mul_nonneg hBnn hL2)
        have h5 : (0 : ℝ) ≤ max KU Keps * ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
            (b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) :=
          mul_nonneg hMnn (mul_nonneg hBnn hL3)
        nlinarith only [h1, h2, h4, h5]
      have hH2 : (∫ ω, 1 / ((n : ℝ) * (m : ℝ)) * ∑ i : Fin n, ∑ j : Fin m,
            (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ) ≤
          classApproximationError Px 𝓕 f0
            + (1 / 4) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
            + 16 * b2 ^ 2 / (n : ℝ)
            + 2 * KU * ((b1 ^ 2 + b2 ^ 2) / (n : ℝ))
            + 4 * max KU Keps * ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
                  + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) := by
        have hA1 : 2 * |(1 / ((n : ℝ) * (m : ℝ))) * ∫ ω, ∑ i : Fin n, ∑ j : Fin m,
              U ω i (X ω i j) * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ| ≤
            (1 / 8) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
              + 16 * b2 ^ 2 / (n : ℝ)
              + 2 * KU * ((b1 ^ 2 + b2 ^ 2) / (n : ℝ))
              + 2 * KU * (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                  (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2) := by
          have h := hU2
          ring_nf at h ⊢
          linarith only [h]
        have hA2 : 2 * |(1 / ((n : ℝ) * (m : ℝ))) * ∫ ω, ∑ i : Fin n, ∑ j : Fin m,
              ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ| ≤
            (1 / 8) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
              + 2 * Keps * (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                  (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := by
          linarith only [hE2]
        have hA3 : (∫ ω, 1 / ((n : ℝ) * (m : ℝ)) * ∑ i : Fin n, ∑ j : Fin m,
              (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ) ≤
            classApproximationError Px 𝓕 f0
              + ((1 / 8) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
                + 16 * b2 ^ 2 / (n : ℝ)
                + 2 * KU * ((b1 ^ 2 + b2 ^ 2) / (n : ℝ))
                + 2 * KU * (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                    (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2))
              + ((1 / 8) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
                + 2 * Keps * (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                    (b1 ^ 2 + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) := by
          linarith only [hH, hA1, hA2]
        linarith only [hA3, htail]
      have hhalf : (1 / 2) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ) ≤
          2 * classApproximationError Px 𝓕 f0
            + 32 * b2 ^ 2 / (n : ℝ)
            + 4 * KU * ((b1 ^ 2 + b2 ^ 2) / (n : ℝ))
            + 8 * max KU Keps * ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
                  + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2))
            + 2 * c801 * b1 ^ 2 * rstar
            + 2 * c802 * b1 ^ 2 / ((n : ℝ) * (m : ℝ)) := by
        have h1 := hR1
        have h2 := hH2
        ring_nf at h1 h2 ⊢
        linarith only [h1, h2]
      have hBFnn : (0 : ℝ) ≤ (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
          (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
            + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2) := mul_nonneg hBnn hPhinn
      have hgoal2 : (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ) ≤
          4 * classApproximationError Px 𝓕 f0
            + (64 * (b2 ^ 2 / (n : ℝ)) + 8 * KU * ((b1 ^ 2 + b2 ^ 2) / (n : ℝ)))
            + (16 * max KU Keps * ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                  (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
                    + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2))
                + 4 * c801 * (b1 ^ 2 * rstar)
                + 4 * c802 * (b1 ^ 2 / ((n : ℝ) * (m : ℝ)))) := by
        have h1 := hhalf
        ring_nf at h1 ⊢
        linarith only [h1]
      have hab1 : 4 * classApproximationError Px 𝓕 f0 ≤
          (4 + (64 + 8 * KU) + (16 * max KU Keps + 4 * c801 + 4 * c802)) *
            classApproximationError Px 𝓕 f0 := by
        have h1 := hA0
        have h2 := hc4
        ring_nf at h1 h2 ⊢
        nlinarith only [h1, h2]
      have hab2 : 64 * (b2 ^ 2 / (n : ℝ)) + 8 * KU * ((b1 ^ 2 + b2 ^ 2) / (n : ℝ)) ≤
          (4 + (64 + 8 * KU) + (16 * max KU Keps + 4 * c801 + 4 * c802)) *
            ((b1 ^ 2 + b2 ^ 2) / (n : ℝ)) := by
        have h64 : 64 * (b2 ^ 2 / (n : ℝ)) ≤ 64 * ((b1 ^ 2 + b2 ^ 2) / (n : ℝ)) := by
          have h1 := hq2
          ring_nf at h1 ⊢
          linarith only [h1]
        have h1 := h64
        have h2 := hck1
        have h3 := hqnn
        ring_nf at h1 h2 h3 ⊢
        nlinarith only [h1, h2, h3]
      have hm1 : 4 * c801 * (b1 ^ 2 * rstar) ≤ 4 * c801 *
          ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
            (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
              + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) := by
        have h1 := hb1rstar
        have h2 := hc0nn
        ring_nf at h1 h2 ⊢
        nlinarith only [h1, h2]
      have hm2 : 4 * c802 * (b1 ^ 2 / ((n : ℝ) * (m : ℝ))) ≤ 4 * c802 *
          ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
            (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
              + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) := by
        have h1 := hinvphi
        have h2 := hc8nn
        ring_nf at h1 h2 ⊢
        nlinarith only [h1, h2]
      have hab3 : 16 * max KU Keps * ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
            (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
              + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2))
          + 4 * c801 * (b1 ^ 2 * rstar)
          + 4 * c802 * (b1 ^ 2 / ((n : ℝ) * (m : ℝ)))
          ≤ (4 + (64 + 8 * KU) + (16 * max KU Keps + 4 * c801 + 4 * c802)) *
            ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
              (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
                + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) := by
        have hsum : 16 * max KU Keps * ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
              (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
                + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2))
            + 4 * c801 * (b1 ^ 2 * rstar)
            + 4 * c802 * (b1 ^ 2 / ((n : ℝ) * (m : ℝ)))
            ≤ (16 * max KU Keps + 4 * c801 + 4 * c802) *
              ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
                  + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) := by
          linarith only [hm1, hm2]
        have hsc : (16 * max KU Keps + 4 * c801 + 4 * c802) *
              ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
                  + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2))
            ≤ (4 + (64 + 8 * KU) + (16 * max KU Keps + 4 * c801 + 4 * c802)) *
              ((rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
                  + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) := by
          have h1 := hck2
          have h2 := hBFnn
          ring_nf at h1 h2 ⊢
          nlinarith only [h1, h2]
        have h1 := hsum
        have h2 := hsc
        ring_nf at h1 h2 ⊢
        linarith only [h1, h2]
      have hfinal : (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ) ≤
          (4 + (64 + 8 * KU) + (16 * max KU Keps + 4 * c801 + 4 * c802)) *
            (classApproximationError Px 𝓕 f0 + (b1 ^ 2 + b2 ^ 2) / (n : ℝ) +
              (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2
                  + b3 ^ 2 * (Real.log ((n : ℝ) * (m : ℝ))) ^ 2)) := by
        have h1 := hgoal2
        have h2 := hab1
        have h3 := hab2
        have h4 := hab3
        ring_nf at h1 h2 h3 h4 ⊢
        linarith only [h1, h2, h3, h4]
      exact hfinal
  /- @proof-region region.root.fa347f0cfc18 end -/

end

end Statlib.Imported

-- Paper root revision ccd04266-9665-43a4-ac86-29e11014dafd

