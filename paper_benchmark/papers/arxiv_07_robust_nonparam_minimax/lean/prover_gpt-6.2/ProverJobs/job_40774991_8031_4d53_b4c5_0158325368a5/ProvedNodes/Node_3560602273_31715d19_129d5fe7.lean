import Lean
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Vocabulary
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Base

namespace PaperProofTasks.job_40774991_8031_4d53_b4c5_0158325368a5

open MeasureTheory ProbabilityTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_40774991_8031_4d53_b4c5_0158325368a5.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem t311_weighted_noise_second_moment_31715d19 : ∀ {A : Type*} [MeasurableSpace A]
    (PX : Measure A) [IsProbabilityMeasure PX] (P : Measure (A × ℝ))
    (sigma : ℝ) (hNoise : T311NoiseLaw PX sigma P)
    (k : A → ℝ) (hk : Measurable k) (hkLp : MemLp k 2 PX),
    let N : A × ℝ → ℝ := fun z => k z.1 * z.2
    MemLp N 2 P ∧
      (∫ z, N z ^ (2 : ℕ) ∂P) ≤ sigma ^ (2 : ℕ) * (∫ x, k x ^ (2 : ℕ) ∂PX) := by
  /- @proof-region region.target-node.session.1197f1eae59d99a9 begin -/
  intro A mA PX hPX P sigma hNoise k hk hkLp
  rcases hNoise with ⟨hP, hmap, hξ, _, hσ⟩
  letI : IsProbabilityMeasure P := hP
  let G : MeasurableSpace (A × ℝ) := MeasurableSpace.comap (Prod.fst : A × ℝ → A) mA
  let W : A × ℝ → ℝ := fun z => k z.1 ^ 2
  let V : A × ℝ → ℝ := fun z => z.2 ^ 2
  let H := condExp G P V
  have hf : @Measurable (A × ℝ) A Prod.instMeasurableSpace mA Prod.fst := measurable_fst
  have hG : G ≤ (Prod.instMeasurableSpace : MeasurableSpace (A × ℝ)) :=
    MeasurableSpace.comap_le_iff_le_map.mpr hf
  have hWm : @Measurable _ _ Prod.instMeasurableSpace _ W := (hk.comp hf).pow_const 2
  have hVm : @Measurable _ _ Prod.instMeasurableSpace _ V := measurable_snd.pow_const 2
  have hV : Integrable V P := hξ.integrable_sq
  have hH : Integrable H P := integrable_condExp
  have hWV : (∫ z, W z ∂P) = ∫ x, k x ^ (2 : ℕ) ∂PX := by
    have hi := integral_map (μ := P) (φ := (Prod.fst : A × ℝ → A))
      measurable_fst.aemeasurable (f := fun x => k x ^ (2 : ℕ))
      (hk.pow_const 2).aestronglyMeasurable
    rw [hmap] at hi
    exact hi.symm
  have hW : Integrable W P := by
    apply (integrable_map_measure (g := fun x => k x ^ (2 : ℕ))
      (hk.pow_const 2).aestronglyMeasurable hf.aemeasurable).mp
    rw [hmap]
    exact hkLp.integrable_sq
  let b : ℕ → A × ℝ → ℝ := fun n z => min (W z) (n : ℝ)
  have hb0 (n : ℕ) (z : A × ℝ) : 0 ≤ b n z := by
    exact le_min (sq_nonneg _) (by positivity)
  have hbm (n : ℕ) : @Measurable _ _ Prod.instMeasurableSpace _ (b n) := hWm.min measurable_const
  have hbg (n : ℕ) : @StronglyMeasurable _ _ _ G (b n) := by
    have hfG : @Measurable (A × ℝ) A G mA Prod.fst := Measurable.of_comap_le le_rfl
    exact (((hk.comp hfG).pow_const 2).min measurable_const).stronglyMeasurable
  have hbn (n : ℕ) : ∀ᵐ z ∂P, ‖b n z‖ ≤ (n : ℝ) := by
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hb0 n z)]
    exact min_le_right _ _
  have hbound (n : ℕ) : (∫ z, b n z * V z ∂P) ≤
      sigma ^ (2 : ℕ) * (∫ x, k x ^ (2 : ℕ) ∂PX) := by
    have hBV : Integrable (b n * V) P := hV.bdd_mul (hbm n).aestronglyMeasurable (hbn n)
    have hBH : Integrable (b n * H) P := hH.bdd_mul (hbm n).aestronglyMeasurable (hbn n)
    calc
      (∫ z, b n z * V z ∂P) = ∫ z, condExp G P (b n * V) z ∂P :=
        (integral_condExp hG).symm
      _ = ∫ z, b n z * H z ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (hbg n) hBV hV)
      _ ≤ ∫ z, sigma ^ (2 : ℕ) * W z ∂P := by
        apply integral_mono_ae hBH (hW.const_mul _)
        filter_upwards [hσ] with z hz
        change H z ≤ sigma ^ (2 : ℕ) at hz
        change b n z * H z ≤ sigma ^ (2 : ℕ) * W z
        calc
          b n z * H z ≤ b n z * sigma ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hz (hb0 n z)
          _ = sigma ^ (2 : ℕ) * b n z := mul_comm _ _
          _ ≤ sigma ^ (2 : ℕ) * W z := mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
      _ = _ := by rw [integral_const_mul, hWV]
  let N : A × ℝ → ℝ := fun z => k z.1 * z.2
  let C := sigma ^ (2 : ℕ) * (∫ x, k x ^ (2 : ℕ) ∂PX)
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (integral_nonneg fun x => sq_nonneg (k x))
  have hNm : @Measurable _ _ Prod.instMeasurableSpace _ N := (hk.comp hf).mul measurable_snd
  let F : ℕ → A × ℝ → ℝ≥0∞ := fun n z => ENNReal.ofReal (b n z * V z)
  have hFm (n : ℕ) : @Measurable _ _ Prod.instMeasurableSpace _ (F n) :=
    ((hbm n).mul hVm).ennreal_ofReal
  have hFmono : Monotone F := by
    intro i j hij
    apply Pi.le_def.mpr
    intro z
    apply ENNReal.ofReal_mono
    exact mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hij)) (sq_nonneg _)
  have hFle (n : ℕ) (z : A × ℝ) : F n z ≤ ENNReal.ofReal (W z * V z) :=
    ENNReal.ofReal_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have hFsup (z : A × ℝ) : ENNReal.ofReal (N z ^ (2 : ℕ)) = ⨆ n, F n z := by
    have heq : N z ^ (2 : ℕ) = W z * V z := by
      dsimp [N, W, V]
      ring
    rw [heq]
    apply le_antisymm _ (iSup_le fun n => hFle n z)
    obtain ⟨n, hn⟩ := exists_nat_ge (W z)
    calc
      ENNReal.ofReal (W z * V z) = F n z := by simp [F, b, min_eq_left hn]
      _ ≤ ⨆ n, F n z := le_iSup (fun n => F n z) n
  have hL : (∫⁻ z, ENNReal.ofReal (N z ^ (2 : ℕ)) ∂P) ≤ ENNReal.ofReal C := by
    calc
      (∫⁻ z, ENNReal.ofReal (N z ^ (2 : ℕ)) ∂P) = ∫⁻ z, ⨆ n, F n z ∂P :=
        lintegral_congr hFsup
      _ = ⨆ n, ∫⁻ z, F n z ∂P := lintegral_iSup hFm hFmono
      _ ≤ ENNReal.ofReal C := by
        apply iSup_le
        intro n
        have hInt : Integrable (fun z => b n z * V z) P :=
          hV.bdd_mul (hbm n).aestronglyMeasurable (hbn n)
        have hNN : 0 ≤ᶠ[ae P] fun z => b n z * V z := by
          filter_upwards [] with z
          exact mul_nonneg (hb0 n z) (sq_nonneg _)
        change (∫⁻ z, ENNReal.ofReal (b n z * V z) ∂P) ≤ ENNReal.ofReal C
        rw [← ofReal_integral_eq_lintegral_ofReal hInt hNN]
        exact ENNReal.ofReal_mono (hbound n)
  have hN0 : 0 ≤ᶠ[ae P] fun z => N z ^ (2 : ℕ) := by
    filter_upwards [] with z
    exact sq_nonneg _
  have hNsm := (hNm.pow_const (2 : ℕ)).aestronglyMeasurable (μ := P)
  have hNI : Integrable (fun z => N z ^ (2 : ℕ)) P :=
    ⟨hNsm, (hasFiniteIntegral_iff_ofReal hN0).mpr (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  change MemLp N 2 P ∧ (∫ z, N z ^ (2 : ℕ) ∂P) ≤ C
  refine ⟨(memLp_two_iff_integrable_sq hNm.aestronglyMeasurable).mpr hNI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hN0 hNsm, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hL
  /- @proof-region region.target-node.session.1197f1eae59d99a9 end -/

end Statlib.Imported

