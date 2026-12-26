import Lean
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Vocabulary
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Base


namespace PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711

open Statlib.Imported
open MeasureTheory
open scoped BigOperators
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))

open MeasureTheory
open scoped BigOperators
open LocalGaussianRegret

set_option autoImplicit false in
theorem local_support_regret_regular_4d3a7e57 : ∀ (d : ℕ) (Omega : Set (Vec d)) (hOmegaNonempty : Omega.Nonempty)
    (hOmegaCompact : IsCompact Omega)
    (n : ℕ) (hn : 1 ≤ n) (M : ℝ) (hM : 0 < M) (mu : Vec d),
    Continuous (fun p : Vec d × Vec d => regret Omega (localMean n mu p.1) p.2) ∧
      (∀ (t : Vec d), ‖t‖ ≤ M → ∀ (w : Vec d), w ∈ Omega →
        0 ≤ regret Omega (localMean n mu t) w ∧
          regret Omega (localMean n mu t) w ≤
            2 * (⨆ v : {v : Vec d // v ∈ Omega}, ‖(v : Vec d)‖) *
              (‖mu‖ + M / Real.sqrt (n : ℝ))) := by
  /- @proof-region region.target-node.session.3a83892f28f6b423 begin -/
  intro d Omega hOmegaNonempty hOmegaCompact n hn M hM mu
  obtain ⟨v₀, hv₀⟩ := hOmegaNonempty
  letI : Nonempty {v : Vec d // v ∈ Omega} := ⟨⟨v₀, hv₀⟩⟩
  let R : ℝ := ⨆ v : {v : Vec d // v ∈ Omega}, ‖(v : Vec d)‖
  have hRbdd : BddAbove (Set.range (fun v : {v : Vec d // v ∈ Omega} => ‖(v : Vec d)‖)) := by
    have hb : BddAbove ((fun v : Vec d => ‖v‖) '' Omega) :=
      (hOmegaCompact.image continuous_norm).bddAbove
    obtain ⟨C, hC⟩ := hb
    refine ⟨C, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact hC ⟨v.val, v.property, rfl⟩
  have hR (v : {v : Vec d // v ∈ Omega}) : ‖(v : Vec d)‖ ≤ R := le_ciSup hRbdd v
  have hR0 : 0 ≤ R := (norm_nonneg v₀).trans (hR ⟨v₀, hv₀⟩)
  have hInner (v : {v : Vec d // v ∈ Omega}) (z : Vec d) :
      |inner ℝ (v : Vec d) z| ≤ R * ‖z‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hR v) (norm_nonneg z))
  have hUpper (z : Vec d) : support Omega z ≤ R * ‖z‖ := by
    unfold support
    exact ciSup_le (fun v => (le_abs_self _).trans (hInner v z))
  have hLower (v : {v : Vec d // v ∈ Omega}) (z : Vec d) :
      inner ℝ (v : Vec d) z ≤ support Omega z := by
    unfold support
    refine le_ciSup (f := fun u : {u : Vec d // u ∈ Omega} => inner ℝ (u : Vec d) z) ?_ v
    refine ⟨R * ‖z‖, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact (le_abs_self _).trans (hInner u z)
  have hDiff (z z' : Vec d) : support Omega z - support Omega z' ≤ R * ‖z - z'‖ := by
    apply sub_le_iff_le_add.mpr
    unfold support at ⊢
    apply ciSup_le
    intro v
    have hh := (le_abs_self _).trans (hInner v (z - z'))
    rw [inner_sub_right] at hh
    have hv := hLower v z'
    unfold support at hv
    linarith
  have hSupport : Continuous (support Omega) := by
    apply (LipschitzWith.of_dist_le_mul (K := (⟨R, hR0⟩ : NNReal)) (f := support Omega) ?_).continuous
    intro z z'
    rw [Real.dist_eq, dist_eq_norm]
    change |support Omega z - support Omega z'| ≤ R * ‖z - z'‖
    refine abs_le.mpr ⟨?_, hDiff z z'⟩
    have hh := hDiff z' z
    rw [norm_sub_rev z' z] at hh
    linarith
  constructor
  · have hm : Continuous (fun p : Vec d × Vec d => localMean n mu p.1) := by
      unfold localMean
      exact continuous_const.add (continuous_fst.const_smul _)
    unfold regret
    exact (hSupport.comp hm).sub (continuous_snd.inner hm)
  · intro t ht w hw
    have hInv : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hm : ‖localMean n mu t‖ ≤ ‖mu‖ + M / Real.sqrt (n : ℝ) := by
      unfold localMean
      calc
        _ ≤ ‖mu‖ + ‖(Real.sqrt (n : ℝ))⁻¹ • t‖ := norm_add_le _ _
        _ = ‖mu‖ + (Real.sqrt (n : ℝ))⁻¹ * ‖t‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hInv]
        _ ≤ ‖mu‖ + M / Real.sqrt (n : ℝ) := by
          rw [div_eq_mul_inv, mul_comm M]
          gcongr
    unfold regret
    refine ⟨sub_nonneg.mpr (hLower ⟨w, hw⟩ _), ?_⟩
    change support Omega (localMean n mu t) - inner ℝ w (localMean n mu t) ≤
      2 * R * (‖mu‖ + M / Real.sqrt (n : ℝ))
    have hu := hUpper (localMean n mu t)
    have hl := (neg_le_abs _).trans (hInner ⟨w, hw⟩ (localMean n mu t))
    change -inner ℝ w (localMean n mu t) ≤ R * ‖localMean n mu t‖ at hl
    calc
      _ ≤ 2 * R * ‖localMean n mu t‖ := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  /- @proof-region region.target-node.session.3a83892f28f6b423 end -/

end Statlib.Imported

end PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711
