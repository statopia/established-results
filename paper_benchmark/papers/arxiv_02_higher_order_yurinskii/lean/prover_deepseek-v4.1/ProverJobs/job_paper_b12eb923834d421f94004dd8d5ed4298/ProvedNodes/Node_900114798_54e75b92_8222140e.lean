import Lean
import ProverJobs.job_paper_b12eb923834d421f94004dd8d5ed4298.Vocabulary
import ProverJobs.job_paper_b12eb923834d421f94004dd8d5ed4298.Base
import ProverJobs.job_paper_b12eb923834d421f94004dd8d5ed4298.ProvedNodes.Node_3060187398_74450fff_141a7621

namespace PaperProofTasks.job_paper_b12eb923834d421f94004dd8d5ed4298
open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_b12eb923834d421f94004dd8d5ed4298.Statlib.Imported

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem std_gaussian_sharp_real_moment_54e75b92 : ∀ (q : ℝ) (hq : 1 ≤ q),
    Integrable (fun x : ℝ => |x| ^ q) (ProbabilityTheory.gaussianReal 0 1) ∧
      ∫ x : ℝ, |x| ^ q ∂(ProbabilityTheory.gaussianReal 0 1) ≤ q ^ (q / 2) := by
  /- @proof-region region.target-node.session.33a0e97c2f47d488 begin -/
  intro q hq
  constructor
  · set n : ℕ := Nat.ceil q
    have hq_le_n : q ≤ (n : ℝ) := Nat.le_ceil q
    have hq_nonneg : 0 ≤ q := by linarith
    have hmem : MemLp (fun x : ℝ => x ^ n) (1 : ENNReal)
        (ProbabilityTheory.gaussianReal 0 1) :=
      Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
        (μ₀ := 0) (v := 1) n (1 : ENNReal) ENNReal.one_ne_top
    have hint_pow : Integrable (fun x : ℝ => x ^ n) (ProbabilityTheory.gaussianReal 0 1) :=
      memLp_one_iff_integrable.mp hmem
    have hint_abs_pow : Integrable (fun x : ℝ => |x| ^ (n : ℝ))
        (ProbabilityTheory.gaussianReal 0 1) := by
      have h := hint_pow.abs
      simpa [abs_pow, Real.rpow_natCast] using h
    have hbound : ∀ x : ℝ, |x| ^ q ≤ 1 + |x| ^ (n : ℝ) := by
      intro x
      by_cases hx : |x| ≤ 1
      · have h1 : |x| ^ q ≤ (1 : ℝ) ^ q :=
          Real.rpow_le_rpow (abs_nonneg x) hx hq_nonneg
        have h2 : (1 : ℝ) ^ q = 1 := Real.one_rpow q
        have h3 : 0 ≤ |x| ^ (n : ℝ) := Real.rpow_nonneg (abs_nonneg x) _
        linarith
      · have hx1 : 1 ≤ |x| := le_of_not_ge hx
        have h1 : |x| ^ q ≤ |x| ^ (n : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 hq_le_n
        have h2 : 0 ≤ |x| ^ (n : ℝ) := Real.rpow_nonneg (abs_nonneg x) _
        linarith
    have hint_bound : Integrable (fun x : ℝ => 1 + |x| ^ (n : ℝ))
        (ProbabilityTheory.gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).add hint_abs_pow
    have hbound_norm : ∀ x : ℝ, ‖|x| ^ q‖ ≤ ‖1 + |x| ^ (n : ℝ)‖ := by
      intro x
      have h1 : 0 ≤ |x| ^ q := Real.rpow_nonneg (abs_nonneg x) q
      have h2 : 0 ≤ 1 + |x| ^ (n : ℝ) := by
        have h3 : 0 ≤ |x| ^ (n : ℝ) := Real.rpow_nonneg (abs_nonneg x) _
        linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2]
      exact hbound x
    have hcont : Continuous (fun x : ℝ => |x| ^ q) :=
      (Real.continuous_rpow_const hq_nonneg).comp continuous_abs
    exact hint_bound.mono hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound_norm)
  · let m : ℝ → ℝ := fun s => ∫ x : ℝ, |x| ^ s ∂(ProbabilityTheory.gaussianReal 0 1)
    change m q ≤ q ^ (q / 2)
    have hrec : ∀ s : ℝ, 0 ≤ s → m (s + 2) = (s + 1) * m s := by
      intro s hs
      have h := gaussian_abs_rpow_recurrence_74450fff s hs
      simpa [m] using h.2.2
    have hm0 : m 0 = 1 := by
      simp [m]
    have hm2 : m 2 = 1 := by
      have h := hrec 0 (by norm_num)
      simpa [hm0] using h
    have hm_base : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → m s ≤ 1 := by
      intro s hs0 hs2
      have hpoint : ∀ x : ℝ, |x| ^ s ≤ (s / 2) * |x| ^ (2 : ℝ) + (1 - s / 2) := by
        intro x
        have hpow : (|x| ^ (2 : ℝ)) ^ (s / 2) = |x| ^ s := by
          have h := Real.rpow_mul (abs_nonneg x) (2 : ℝ) (s / 2)
          have h2 : (2 : ℝ) * (s / 2) = s := by ring
          rw [h2] at h
          exact h.symm
        have hamgm := Real.geom_mean_le_arith_mean2_weighted
          (w₁ := s / 2) (w₂ := 1 - s / 2)
          (p₁ := |x| ^ (2 : ℝ)) (p₂ := 1)
          (by linarith) (by linarith)
          (Real.rpow_nonneg (abs_nonneg x) _) (by norm_num) (by ring)
        rw [hpow] at hamgm
        simpa [Real.one_rpow] using hamgm
      have hrec0 := gaussian_abs_rpow_recurrence_74450fff 0 (le_refl 0)
      have hs_int : Integrable (fun x : ℝ => |x| ^ s)
          (ProbabilityTheory.gaussianReal 0 1) :=
        (gaussian_abs_rpow_recurrence_74450fff s hs0).1
      have h2_int : Integrable (fun x : ℝ => |x| ^ (2 : ℝ))
          (ProbabilityTheory.gaussianReal 0 1) := by
        simpa using hrec0.2.1
      have hrhs_int : Integrable
          (fun x : ℝ => (s / 2) * |x| ^ (2 : ℝ) + (1 - s / 2))
          (ProbabilityTheory.gaussianReal 0 1) :=
        (h2_int.const_mul (s / 2)).add (integrable_const (1 - s / 2))
      have hmono := integral_mono hs_int hrhs_int hpoint
      have hrhs_eval : ∫ x : ℝ,
          ((s / 2) * |x| ^ (2 : ℝ) + (1 - s / 2))
            ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
        rw [integral_add (h2_int.const_mul (s / 2)) (integrable_const (1 - s / 2))]
        rw [integral_const_mul]
        have hm2' : ∫ x : ℝ, |x| ^ (2 : ℝ)
            ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
          simpa [m] using hm2
        have hconst : ∫ _ : ℝ, (1 - s / 2)
            ∂(ProbabilityTheory.gaussianReal 0 1) = 1 - s / 2 := by
          rw [integral_const]
          simp
        rw [hm2', hconst]
        ring
      rw [hrhs_eval] at hmono
      simpa [m] using hmono
    have hbase13 : ∀ s : ℝ, 1 ≤ s → s ≤ 3 → m s ≤ s ^ (s / 2) := by
      intro s hs1 hs3
      by_cases hs2 : s ≤ 2
      · have hb := hm_base s (by linarith) hs2
        have hpow : (1 : ℝ) ≤ s ^ (s / 2) := by
          have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hs1 (by linarith : 0 ≤ s / 2)
          simpa using h
        exact le_trans hb hpow
      · have hs2' : 2 ≤ s := le_of_not_ge hs2
        have hs0 : 0 ≤ s - 2 := by linarith
        have hreval : m s = (s - 1) * m (s - 2) := by
          have h := hrec (s - 2) hs0
          have h1 : (s - 2) + 2 = s := by ring
          have h2 : (s - 2) + 1 = s - 1 := by ring
          rw [h1, h2] at h
          exact h
        have hb := hm_base (s - 2) hs0 (by linarith)
        have hmul : (s - 1) * m (s - 2) ≤ s - 1 := by
          have h := mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ s - 1)
          simpa using h
        have hpow : s ≤ s ^ (s / 2) := by
          have h := Real.rpow_le_rpow_of_exponent_le hs1 (by linarith : (1 : ℝ) ≤ s / 2)
          simpa using h
        linarith
    have hstep : ∀ t : ℝ, 1 ≤ t →
        m t ≤ t ^ (t / 2) → m (t + 2) ≤ (t + 2) ^ ((t + 2) / 2) := by
      intro t ht hmt
      have ht0 : 0 ≤ t := by linarith
      have hmt2 : m (t + 2) = (t + 1) * m t := hrec t ht0
      have h1 : (t + 1) * m t ≤ (t + 1) * t ^ (t / 2) :=
        mul_le_mul_of_nonneg_left hmt (by linarith)
      have h2 : t ^ (t / 2) ≤ (t + 2) ^ (t / 2) :=
        Real.rpow_le_rpow ht0 (by linarith) (by linarith)
      have h3 : (t + 1) * t ^ (t / 2) ≤ (t + 1) * (t + 2) ^ (t / 2) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have h4 : (t + 1) * (t + 2) ^ (t / 2) ≤ (t + 2) * (t + 2) ^ (t / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
      have h5 : (t + 2) * (t + 2) ^ (t / 2) = (t + 2) ^ ((t + 2) / 2) := by
        have hpos : 0 < t + 2 := by linarith
        calc
          (t + 2) * (t + 2) ^ (t / 2)
              = (t + 2) ^ (1 : ℝ) * (t + 2) ^ (t / 2) := by rw [Real.rpow_one]
          _ = (t + 2) ^ (1 + t / 2) := by rw [← Real.rpow_add hpos]
          _ = (t + 2) ^ ((t + 2) / 2) := by congr 1; ring
      rw [hmt2]
      exact le_trans h1 (le_trans h3 (le_trans h4 (le_of_eq h5)))
    have hiterate : ∀ (k : ℕ) (r : ℝ), 1 ≤ r →
        m r ≤ r ^ (r / 2) →
          m (r + 2 * (k : ℝ)) ≤ (r + 2 * (k : ℝ)) ^ ((r + 2 * (k : ℝ)) / 2) := by
      intro k
      induction k with
      | zero =>
          intro r hr hmr
          simpa using hmr
      | succ k ih =>
          intro r hr hmr
          have hk := ih r hr hmr
          have ht : 1 ≤ r + 2 * (k : ℝ) := by
            have hk0 : (0 : ℝ) ≤ k := by positivity
            linarith
          have harg : r + 2 * ((Nat.succ k : ℕ) : ℝ) = (r + 2 * (k : ℝ)) + 2 := by
            push_cast
            ring
          rw [harg]
          exact hstep (r + 2 * (k : ℝ)) ht hk
    let k : ℕ := Nat.floor ((q - 1) / 2)
    let r : ℝ := q - 2 * (k : ℝ)
    have hxnonneg : 0 ≤ (q - 1) / 2 := by linarith
    have hk_le : (k : ℝ) ≤ (q - 1) / 2 := Nat.floor_le hxnonneg
    have hk_lt : (q - 1) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one ((q - 1) / 2)
    have hr1 : 1 ≤ r := by
      dsimp [r]
      linarith
    have hr3 : r ≤ 3 := by
      dsimp [r]
      linarith
    have hqr := hbase13 r hr1 hr3
    have hqeq : q = r + 2 * (k : ℝ) := by
      dsimp [r]
      ring
    rw [hqeq]
    exact hiterate k r hr1 hqr
  /- @proof-region region.target-node.session.33a0e97c2f47d488 end -/

end Statlib.Imported

