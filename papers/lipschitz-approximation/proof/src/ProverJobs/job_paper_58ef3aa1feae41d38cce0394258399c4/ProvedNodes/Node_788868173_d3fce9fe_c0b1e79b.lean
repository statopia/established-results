import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_788868173_d3fce9fe : ∀ (φ : ℝ → ℝ) (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hcont : ContinuousOn φ (Set.Icc (-a) a))
    (hdiff : ∀ x ∈ Set.Ioo (-a) a, DifferentiableAt ℝ φ x)
    (hdiff2 : ∀ x ∈ Set.Ioo (-a) a, DifferentiableAt ℝ (deriv φ) x)
    (hbound : ∀ x ∈ Set.Ioo (-a) a, |deriv (deriv φ) x| ≤ K),
    |φ (-a) - 2 * φ 0 + φ a| ≤ K * a ^ 2 ∧
      |φ 0 - (1 / 2) * φ (-a) - (1 / 2) * φ a| ≤ K * a ^ 2 / 2 := by
  /- @proof-region region.target-node.session.02db7f2553736bae begin -/
  intro φ a K ha hK hcont hdiff hdiff2 hbound
  rcases eq_or_lt_of_le ha with h0 | ha'
  · have ha0 : a = 0 := h0.symm
    rw [ha0]
    constructor
    · have h : φ (-(0 : ℝ)) - 2 * φ 0 + φ 0 = 0 := by
        rw [neg_zero]
        ring
      have hK0 : K * (0 : ℝ) ^ 2 = 0 := by ring
      simp only [h, abs_zero, hK0]
      norm_num
    · have h : φ 0 - (1 / 2) * φ (-(0 : ℝ)) - (1 / 2) * φ 0 = 0 := by
        rw [neg_zero]
        ring
      have hK0 : K * (0 : ℝ) ^ 2 / 2 = 0 := by ring
      simp only [h, abs_zero, hK0]
      norm_num
  · set G : ℝ → ℝ := fun x => φ x - 2 * φ 0 + φ (-x) with hGdef
    have hG0 : G 0 = 0 := by
      simp only [hGdef, neg_zero]
      ring
    have hnegcont : ContinuousOn (fun x : ℝ => φ (-x)) (Set.Icc (-a) a) := by
      have hmap : Set.MapsTo (fun x : ℝ => -x) (Set.Icc (-a) a) (Set.Icc (-a) a) := by
        intro x hx
        simp only [Set.mem_Icc] at hx ⊢
        constructor <;> linarith [hx.1, hx.2]
      have h := hcont.comp continuous_neg.continuousOn hmap
      simpa [Function.comp_def] using h
    have hGcont : ContinuousOn G (Set.Icc (-a) a) := by
      rw [hGdef]
      have hc : ContinuousOn (fun x : ℝ => φ x - 2 * φ 0) (Set.Icc (-a) a) := by
        have hcc : ContinuousOn (fun _ : ℝ => 2 * φ 0) (Set.Icc (-a) a) := continuousOn_const
        exact hcont.sub hcc
      exact hc.add hnegcont
    have hnegHasDeriv : ∀ t ∈ Set.Ioo (-a) a,
        HasDerivAt (fun x : ℝ => φ (-x)) (-(deriv φ (-t))) t := by
      intro t ht
      have ht' : -t ∈ Set.Ioo (-a) a := by
        simp only [Set.mem_Ioo] at ht ⊢
        constructor <;> linarith [ht.1, ht.2]
      have h1 : HasDerivAt (fun x : ℝ => -x) (-1) t := hasDerivAt_neg t
      have h2 : HasDerivAt φ (deriv φ (-t)) (-t) := (hdiff (-t) ht').hasDerivAt
      have h3 := h2.comp t h1
      simpa [Function.comp_def] using h3
    have hGHasDeriv : ∀ t ∈ Set.Ioo (-a) a,
        HasDerivAt G (deriv φ t - deriv φ (-t)) t := by
      intro t ht
      have h1 : HasDerivAt (fun x : ℝ => φ x - 2 * φ 0) (deriv φ t) t := by
        have hc : HasDerivAt (fun _ : ℝ => 2 * φ 0) 0 t := hasDerivAt_const t (2 * φ 0)
        have h := (hdiff t ht).hasDerivAt.sub hc
        simpa only [sub_zero] using h
      have h2 := h1.add (hnegHasDeriv t ht)
      rw [hGdef]
      simpa using h2
    have hGderiv : ∀ t ∈ Set.Ioo (-a) a, deriv G t = deriv φ t - deriv φ (-t) :=
      fun t ht => (hGHasDeriv t ht).deriv
    have hGdiff : ∀ t ∈ Set.Ioo (-a) a, DifferentiableAt ℝ G t :=
      fun t ht => (hGHasDeriv t ht).differentiableAt
    have hψdiffOn : DifferentiableOn ℝ (deriv φ) (Set.Ioo (-a) a) :=
      fun x hx => (hdiff2 x hx).differentiableWithinAt
    have hψcont : ContinuousOn (deriv φ) (Set.Ioo (-a) a) := hψdiffOn.continuousOn
    have hboundG : ∀ t ∈ Set.Ioo (0 : ℝ) a, |deriv G t| ≤ 2 * K * t := by
      intro t ht
      have ht0 : (0 : ℝ) < t := ht.1
      have hta : t < a := ht.2
      have hsub : Set.Icc (-t) t ⊆ Set.Ioo (-a) a := by
        intro y hy
        simp only [Set.mem_Icc] at hy
        simp only [Set.mem_Ioo]
        constructor <;> linarith [hy.1, hy.2, ht0, hta]
      have hcontψ : ContinuousOn (deriv φ) (Set.Icc (-t) t) := hψcont.mono hsub
      have hdiffψ : DifferentiableOn ℝ (deriv φ) (Set.Ioo (-t) t) := by
        intro y hy
        simp only [Set.mem_Ioo] at hy
        have hy' : y ∈ Set.Ioo (-a) a := by
          simp only [Set.mem_Ioo]
          constructor <;> linarith [hy.1, hy.2, ht0, hta]
        exact (hdiff2 y hy').differentiableWithinAt
      obtain ⟨c, hc, hce⟩ :=
        exists_deriv_eq_slope (deriv φ) (by linarith : -t < t) hcontψ hdiffψ
      have hcIoo : c ∈ Set.Ioo (-t) t := hc
      have hcIn : c ∈ Set.Ioo (-a) a := by
        simp only [Set.mem_Ioo] at hcIoo ⊢
        constructor <;> linarith [hcIoo.1, hcIoo.2, ht0, hta]
      have hKc : |deriv (deriv φ) c| ≤ K := hbound c hcIn
      have hne : t - (-t) ≠ 0 := by linarith
      have hdeq : deriv φ t - deriv φ (-t) = deriv (deriv φ) c * (t - (-t)) := by
        rw [hce, div_mul_cancel₀ _ hne]
      have htabs : |t - (-t)| = 2 * t := by
        rw [abs_of_pos (by linarith : (0 : ℝ) < t - (-t))]
        ring
      have hmemG : t ∈ Set.Ioo (-a) a := by
        simp only [Set.mem_Ioo]
        exact ⟨by linarith, by linarith⟩
      calc |deriv G t| = |deriv φ t - deriv φ (-t)| := by simp only [hGderiv t hmemG]
        _ = |deriv (deriv φ) c| * (2 * t) := by simp only [hdeq, abs_mul, htabs]
        _ ≤ K * (2 * t) := mul_le_mul_of_nonneg_right hKc (by linarith)
        _ = 2 * K * t := by ring
    have hcontG' : ContinuousOn G (Set.Icc (0 : ℝ) a) := by
      refine hGcont.mono ?_
      intro x hx
      simp only [Set.mem_Icc] at hx ⊢
      constructor <;> linarith [hx.1, hx.2]
    have hdiffG' : DifferentiableOn ℝ G (Set.Ioo (0 : ℝ) a) := by
      intro t ht
      simp only [Set.mem_Ioo] at ht
      have ht' : t ∈ Set.Ioo (-a) a := by
        simp only [Set.mem_Ioo]
        constructor <;> linarith [ht.1, ht.2]
      exact (hGdiff t ht').differentiableWithinAt
    have hcontSq : ContinuousOn (fun x : ℝ => x ^ 2) (Set.Icc (0 : ℝ) a) :=
      fun t _ => (hasDerivAt_pow 2 t).differentiableAt.continuousAt.continuousWithinAt
    have hdiffSq : DifferentiableOn ℝ (fun x : ℝ => x ^ 2) (Set.Ioo (0 : ℝ) a) := by
      intro t ht
      exact (hasDerivAt_pow 2 t).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hce⟩ := exists_ratio_deriv_eq_ratio_slope G ha' hcontG' hdiffG'
      (fun x : ℝ => x ^ 2) hcontSq hdiffSq
    have hSqderiv : deriv (fun x : ℝ => x ^ 2) c = 2 * c := by
      have h := (hasDerivAt_pow 2 c).deriv
      simpa using h
    have hmainEq : a ^ 2 * deriv G c = G a * (2 * c) := by
      have h := hce
      simp only [hSqderiv] at h
      simpa [hG0] using h
    have hkey : |G a| ≤ K * a ^ 2 := by
      have hb : |deriv G c| ≤ 2 * K * c := hboundG c hc
      have h1 : |G a| * (2 * c) = a ^ 2 * |deriv G c| := by
        have h2 : |G a * (2 * c)| = |a ^ 2 * deriv G c| := by
          simp only [hmainEq]
        simp only [abs_mul] at h2
        simp only [abs_of_pos hc.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (sq_nonneg a)] at h2
        exact h2
      have h2 : |G a| * (2 * c) ≤ K * a ^ 2 * (2 * c) := by
        calc |G a| * (2 * c) = a ^ 2 * |deriv G c| := h1
          _ ≤ a ^ 2 * (2 * K * c) := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
          _ = K * a ^ 2 * (2 * c) := by ring
      exact le_of_mul_le_mul_right h2 (by linarith [hc.1])
    have hsym : φ (-a) - 2 * φ 0 + φ a = G a := by
      simp only [hGdef]
      ring
    constructor
    · simp only [hsym]
      exact hkey
    · have heq : φ 0 - (1 / 2) * φ (-a) - (1 / 2) * φ a
          = (-(1 / 2)) * (φ (-a) - 2 * φ 0 + φ a) := by ring
      have hc12 : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
      simp only [heq, hsym, abs_mul, hc12]
      calc (1 / 2) * |G a| ≤ (1 / 2) * (K * a ^ 2) :=
            mul_le_mul_of_nonneg_left hkey (by norm_num)
        _ = K * a ^ 2 / 2 := by ring
  /- @proof-region region.target-node.session.02db7f2553736bae end -/

end
end Statlib.Imported

