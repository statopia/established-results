import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_177985459_ea1ac9ca_f42ce9b1
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ExternalNodes.Node_4e38c0b212aeaf238af1

namespace PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem gaussian_cutoff_jet_eb2c68de : ∀ (d : ℕ) (hd : 0 < d)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (eta sigma : ℝ) (heta : 0 < eta) (hsigma : 0 < sigma),
    let g := yurinskiiCutoff A p eta
    let f := yurinskiiSmooth A p eta sigma
    let H : ℕ → ℝ → ℝ := fun j t =>
      (-1 : ℝ) ^ j * Real.exp (t ^ (2 : ℕ) / 2) *
        iteratedDeriv j (fun u : ℝ => Real.exp (-(u ^ (2 : ℕ)) / 2)) t
    let multiH : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun a z =>
      ∏ j : Fin d, H (a j) (z j)
    let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun a x =>
      (sigma ^ yurinskiiDegree a)⁻¹ *
        (∫ z : Fin d → ℝ, g (x + sigma • z) * multiH a z ∂(yurinskiiStdGaussian d))
    let axis : Fin d → (Fin d → ℝ) := fun j => Pi.single j (1 : ℝ)
    let coordLine : (Fin d → ℝ) → Fin d → ℝ → (Fin d → ℝ) :=
      fun x j t => x + t • axis j
    let mixedPartial : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun a =>
      (List.ofFn (fun j : Fin d => j)).foldr
        (fun (j : Fin d) (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) =>
          iteratedDeriv (a j) (fun t : ℝ => F (coordLine x j t)) 0) f
    (∀ x : Fin d → ℝ, g x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x y : Fin d → ℝ, |g (x + y) - g x| ≤ min 1 (yurinskiiNormP p y / eta)) ∧
    (∀ a : Fin d → ℕ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (D a)) ∧
    D 0 = f ∧
    (∀ (a : Fin d → ℕ) (j : Fin d) (x : Fin d → ℝ),
      HasDerivAt (fun t : ℝ => D a (coordLine x j t)) (D (a + Pi.single j (1 : ℕ)) x) 0) ∧
    (∀ a : Fin d → ℕ, D a = mixedPartial a) ∧
    (∀ (a : Fin d → ℕ) (x : Fin d → ℝ),
      |D a x| ≤ (sigma ^ yurinskiiDegree a)⁻¹ * Real.sqrt (yurinskiiMultiFactorial a : ℝ)) := by
  /- @proof-region region.target-node.session.1d75e3956941dad1 begin -/
  intro d hd A hA p hp eta sigma heta hsigma g f H multiH D axis coordLine mixedPartial
  have hrange (x : Fin d → ℝ) : g x ∈ Set.Icc (0 : ℝ) 1 := by
    change yurinskiiCutoff A p eta x ∈ Set.Icc (0 : ℝ) 1
    unfold yurinskiiCutoff
    dsimp only
    split
    · constructor <;> norm_num
    · constructor
      · exact le_max_right _ _
      · apply max_le
        · have hn : 0 ≤ (yurinskiiDistP p x (yurinskiiEnlargement A p eta)).toReal / eta :=
            div_nonneg ENNReal.toReal_nonneg heta.le
          linarith
        · norm_num
  have hH0 (t : ℝ) : H 0 t = 1 := by
    change (-1 : ℝ) ^ 0 * Real.exp (t ^ 2 / 2) *
        iteratedDeriv 0 (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) t = 1
    simp only [pow_zero, one_mul, iteratedDeriv_zero]
    rw [← Real.exp_add]
    rw [show t ^ 2 / 2 + -(t ^ 2) / 2 = 0 by ring, Real.exp_zero]
  have hD0 : D 0 = f := by
    funext x
    change (sigma ^ yurinskiiDegree (0 : Fin d → ℕ))⁻¹ *
        (∫ z : Fin d → ℝ, g (x + sigma • z) * multiH 0 z ∂(yurinskiiStdGaussian d)) = _
    have hdegree : yurinskiiDegree (0 : Fin d → ℕ) = 0 := by simp [yurinskiiDegree]
    have hm (z : Fin d → ℝ) : multiH 0 z = 1 := by
      change (∏ j : Fin d, H 0 (z j)) = 1
      simp [hH0]
    simp [hdegree, hm, f, g, yurinskiiSmooth]
  have horth (a : Fin d → ℕ) :
      (∫ z : Fin d → ℝ, multiH a z * multiH a z ∂(yurinskiiStdGaussian d)) =
        (yurinskiiMultiFactorial a : ℝ) := by
    have ho := ext_hermite_orthogonality_samworth_and_shah_2026_4e38c0b2 d hd a a
    change (∫ z : Fin d → ℝ, multiH a z * multiH a z ∂(yurinskiiStdGaussian d)) =
      (yurinskiiMultiFactorial a : ℝ) * (if a = a then 1 else 0) at ho
    simpa using ho
  letI : Fact (1 ≤ p) := ⟨hp⟩
  have hnorm (x : Fin d → ℝ) : yurinskiiNormP p x = ‖(WithLp.toLp p x : PiLp p (fun _ : Fin d => ℝ))‖ := by
    by_cases h : p = ⊤
    · subst p
      rw [yurinskiiNormP, if_pos (show (⊤ : ℝ≥0∞) = ⊤ from rfl), PiLp.norm_toLp]
    · rw [yurinskiiNormP, if_neg h, PiLp.norm_eq_sum (ENNReal.toReal_pos (by
        intro hz
        rw [hz] at hp
        norm_num at hp) h)]
      simp only [Real.norm_eq_abs]
      rfl
  have hbound (x : Fin d → ℝ) : |g x| ≤ 1 := by
    rw [abs_of_nonneg (hrange x).1]
    exact (hrange x).2
  have hnorm_nonneg (x : Fin d → ℝ) : 0 ≤ yurinskiiNormP p x := by
    rw [hnorm]; exact norm_nonneg _
  have hinc (x y : Fin d → ℝ) : |g (x + y) - g x| ≤ min 1 (yurinskiiNormP p y / eta) := by
    apply le_min
    · apply abs_le.mpr
      have hx := hrange x
      have hxy := hrange (x + y)
      exact ⟨by linarith [hx.2, hxy.1], by linarith [hx.1, hxy.2]⟩
    · let B := yurinskiiEnlargement A p eta
      change |(if yurinskiiDistP p (x + y) B = ⊤ then 0 else
          max (1 - (yurinskiiDistP p (x + y) B).toReal / eta) 0) -
        (if yurinskiiDistP p x B = ⊤ then 0 else
          max (1 - (yurinskiiDistP p x B).toReal / eta) 0)| ≤ _
      by_cases hB : Nonempty B
      · letI : Nonempty B := hB
        have hfinite (w : Fin d → ℝ) : yurinskiiDistP p w B ≠ ⊤ := by
          obtain ⟨b⟩ := hB
          exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ b)
        have hreal (w : Fin d → ℝ) : (yurinskiiDistP p w B).toReal =
            ⨅ b : B, yurinskiiNormP p (w - b.val) := by
          unfold yurinskiiDistP
          rw [ENNReal.toReal_iInf (fun _ => ENNReal.ofReal_ne_top)]
          simp only [ENNReal.toReal_ofReal (hnorm_nonneg _)]
        have hdist (u v : Fin d → ℝ) : (yurinskiiDistP p u B).toReal ≤
            (yurinskiiDistP p v B).toReal + yurinskiiNormP p (u - v) := by
          rw [hreal v]
          apply sub_le_iff_le_add.mp
          apply le_ciInf
          intro b
          have hle : (yurinskiiDistP p u B).toReal ≤ yurinskiiNormP p (u - b.val) := by
            rw [← ENNReal.toReal_ofReal (hnorm_nonneg (u - b.val))]
            exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (iInf_le _ b)
          have htri : yurinskiiNormP p (u - b.val) ≤
              yurinskiiNormP p (v - b.val) + yurinskiiNormP p (u - v) := by
            rw [show u - b.val = (v - b.val) + (u - v) by abel]
            simp only [hnorm, WithLp.toLp_add]
            exact norm_add_le _ _
          linarith
        have h₁ := hdist (x + y) x
        have h₂ := hdist x (x + y)
        rw [show x + y - x = y by abel] at h₁
        rw [show x - (x + y) = -y by abel, hnorm, WithLp.toLp_neg, norm_neg, ← hnorm] at h₂
        have h₃ := div_le_div_of_nonneg_right h₁ heta.le
        have h₄ := div_le_div_of_nonneg_right h₂ heta.le
        rw [add_div] at h₃ h₄
        rw [if_neg (hfinite _), if_neg (hfinite _)]
        rw [abs_le]
        have hy := div_nonneg (hnorm_nonneg y) heta.le
        rcases le_total (1 - (yurinskiiDistP p (x + y) B).toReal / eta) 0 with h | h <;>
          rcases le_total (1 - (yurinskiiDistP p x B).toReal / eta) 0 with k | k <;>
          simp only [max_eq_right, max_eq_left, h, k] <;> constructor <;> linarith
      · have hempty (w : Fin d → ℝ) : yurinskiiDistP p w B = ⊤ := by
          unfold yurinskiiDistP
          apply top_le_iff.mp
          apply le_iInf
          intro b
          exact (hB ⟨b⟩).elim
        rw [if_pos (hempty _), if_pos (hempty _), sub_self, abs_zero]
        exact div_nonneg (hnorm_nonneg y) heta.le
  have hg : Continuous g := by
    rw [Metric.continuous_iff]
    intro b ε hε
    have hc : Continuous (fun y : Fin d → ℝ => yurinskiiNormP p (y - b) / eta) := by
      simp only [hnorm]
      exact (((PiLp.continuous_toLp p (fun _ : Fin d => ℝ)).comp
        (continuous_id.sub continuous_const)).norm).div_const eta
    have hb : yurinskiiNormP p (b - b) / eta = 0 := by simp [hnorm]
    obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousAt_iff.mp hc.continuousAt) ε hε
    refine ⟨δ, hδ, fun u hu => ?_⟩
    have h := hclose hu
    rw [hb, Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hnorm_nonneg _) heta.le)] at h
    have hi := (hinc b (u - b)).trans (min_le_right _ _)
    rw [show b + (u - b) = u by abel] at hi
    rw [Real.dist_eq]
    exact hi.trans_lt h
  have hjet (a : Fin d → ℕ) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (D a) ∧
      ∀ (j : Fin d) (x : Fin d → ℝ),
        HasDerivAt (fun t : ℝ => D a (coordLine x j t)) (D (a + Pi.single j (1 : ℕ)) x) 0 :=
    bounded_continuous_gaussian_kernel_jet_ea1ac9ca d hd sigma hsigma g hg hbound a
  have hline (b : Fin d → ℕ) (j : Fin d) (x : Fin d → ℝ) (t : ℝ) :
      HasDerivAt (fun s : ℝ => D b (coordLine x j s))
        (D (b + Pi.single j (1 : ℕ)) (coordLine x j t)) t := by
    have hh := (hjet b).2 j (coordLine x j t)
    rw [← add_neg_cancel t] at hh
    have hh' := hh.comp_add_const t (-t)
    have harg (s : ℝ) : coordLine (coordLine x j t) j (s + -t) = coordLine x j s := by
      change (x + t • axis j) + (s + -t) • axis j = x + s • axis j
      rw [add_assoc, ← add_smul, show t + (s + -t) = s by ring]
    simpa only [harg] using hh'
  have hiter (b : Fin d → ℕ) (j : Fin d) (x : Fin d → ℝ) (n : ℕ) :
      iteratedDeriv n (fun t : ℝ => D b (coordLine x j t)) =
        fun t : ℝ => D (b + Pi.single j n) (coordLine x j t) := by
    induction n with
    | zero => simp [iteratedDeriv_zero]
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have he : b + Pi.single j n + Pi.single j 1 = b + Pi.single j (n + 1) := by
        rw [add_assoc, Pi.single_add]
      exact (hline (b + Pi.single j n) j x t).deriv.trans (congrArg (fun c => D c (coordLine x j t)) he)
  have hmixed (a : Fin d → ℕ) : D a = mixedPartial a := by
    let F : List (Fin d) → (Fin d → ℝ) → ℝ := fun l =>
      l.foldr (fun j G x => iteratedDeriv (a j) (fun t : ℝ => G (coordLine x j t)) 0) f
    let I : List (Fin d) → (Fin d → ℕ) := fun l => (l.map (fun j => Pi.single j (a j))).sum
    have hfold (l : List (Fin d)) : F l = D (I l) := by
      induction l with
      | nil => exact hD0.symm
      | cons j l ih =>
        funext x
        change iteratedDeriv (a j) (fun t : ℝ => F l (coordLine x j t)) 0 = _
        rw [ih, hiter]
        change D (I l + Pi.single j (a j)) (x + (0 : ℝ) • axis j) =
          D (Pi.single j (a j) + I l) x
        rw [zero_smul, add_zero, add_comm (I l)]
    have hs : I (List.ofFn (fun j : Fin d => j)) = a := by
      unfold I
      rw [List.map_ofFn, List.sum_ofFn]
      funext i
      rw [Finset.sum_apply]
      exact Fintype.sum_pi_single i a
    change D a = F (List.ofFn (fun j : Fin d => j))
    rw [hfold, hs]
  refine ⟨hrange, hinc, fun a => (hjet a).1, hD0, fun a => (hjet a).2, hmixed, ?_⟩
  intro a x
  let μ := yurinskiiStdGaussian d
  letI : IsProbabilityMeasure μ := by
    dsimp [μ, yurinskiiStdGaussian]
    infer_instance
  have hmf : 0 < yurinskiiMultiFactorial a := by
    unfold yurinskiiMultiFactorial
    positivity
  have hsq : Integrable (fun z => multiH a z * multiH a z) μ := by
    by_contra hn
    have hz := integral_undef hn
    rw [show (∫ z, multiH a z * multiH a z ∂μ) = (yurinskiiMultiFactorial a : ℝ) from horth a] at hz
    exact (show (0 : ℝ) < yurinskiiMultiFactorial a by exact_mod_cast hmf).ne' hz
  have hH (n : ℕ) : Continuous (H n) := by
    have hq : ContDiff ℝ (⊤ : WithTop ENat) (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) := by
      fun_prop
    have hc := hq.continuous_iteratedDeriv n (by simp)
    change Continuous (fun t : ℝ => (-1 : ℝ) ^ n * Real.exp (t ^ 2 / 2) *
      iteratedDeriv n (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) t)
    exact (show Continuous (fun t : ℝ => (-1 : ℝ) ^ n * Real.exp (t ^ 2 / 2)) by fun_prop).mul hc
  have hm : Continuous (multiH a) := by
    change Continuous (fun z : Fin d → ℝ => ∏ j : Fin d, H (a j) (z j))
    exact continuous_finset_prod _ (fun j _ => (hH (a j)).comp (continuous_apply j))
  have hLp : MemLp (multiH a) 2 μ :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (by simpa only [pow_two] using hsq)
  have hone : MemLp (fun _ : Fin d → ℝ => (1 : ℝ)) 2 μ := by
    apply MemLp.of_bound (C := 1)
    · exact continuous_const.aestronglyMeasurable
    · simp
  have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hone)
    (by simpa only [ENNReal.ofReal_ofNat] using hLp)
  have hnormsq : (∫ z, ‖multiH a z‖ ^ (2 : ℝ) ∂μ) = (yurinskiiMultiFactorial a : ℝ) := by
    calc
      _ = ∫ z, multiH a z * multiH a z ∂μ := by
        congr 1
        funext z
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, pow_two]
      _ = _ := horth a
  have hnormint : (∫ z, ‖multiH a z‖ ∂μ) ≤ Real.sqrt (yurinskiiMultiFactorial a : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    rw [hnormsq] at hCS
    simpa [integral_const] using hCS
  have hint : |∫ z, g (x + sigma • z) * multiH a z ∂μ| ≤ Real.sqrt (yurinskiiMultiFactorial a : ℝ) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg ?_ ?_ ?_).trans hnormint)
    · exact Filter.Eventually.of_forall (fun z => norm_nonneg _)
    · exact (hLp.integrable (by norm_num)).norm
    · apply Filter.Eventually.of_forall
      intro z
      change ‖g (x + sigma • z) * multiH a z‖ ≤ ‖multiH a z‖
      rw [norm_mul, Real.norm_eq_abs (g (x + sigma • z))]
      exact mul_le_of_le_one_left (norm_nonneg _) (hbound _)
  change |(sigma ^ yurinskiiDegree a)⁻¹ * (∫ z, g (x + sigma • z) * multiH a z ∂μ)| ≤ _
  have hσ : 0 ≤ (sigma ^ yurinskiiDegree a)⁻¹ := by positivity
  rw [abs_mul, abs_of_nonneg hσ]
  exact mul_le_mul_of_nonneg_left hint hσ
  /- @proof-region region.target-node.session.1d75e3956941dad1 end -/

end Statlib.Imported

