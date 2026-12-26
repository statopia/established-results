import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base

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
theorem gaussian_derivative_kernel_integrable_envelope_19eefdfd : ∀ (d : ℕ) (hd : 0 < d) (sigma : ℝ) (hsigma : 0 < sigma)
    (b : Fin d → ℕ) (x0 : Fin d → ℝ),
    let E : ℝ → ℝ := fun s => Real.exp (-(s ^ (2 : ℕ)) / 2)
    let K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x u =>
      ∏ j : Fin d, ((-1 : ℝ) / sigma) ^ (b j) *
        iteratedDeriv (b j) E ((u j - x j) / sigma)
    ∃ B : (Fin d → ℝ) → ℝ,
      Integrable B (volume : Measure (Fin d → ℝ)) ∧
        ∀ (x u : Fin d → ℝ), ‖x - x0‖ < 1 → |K x u| ≤ B u := by
  /- @proof-region region.target-node.session.5bb21dd7ba7da00b begin -/
  intro d hd sigma hsigma b x0 E K
  have hE (s : ℝ) : HasDerivAt E (-s * E s) s := by
    have h : HasDerivAt (fun t : ℝ => -(t ^ (2 : ℕ)) / 2) (-s) s := by
      convert (((hasDerivAt_id s).pow 2).neg.div_const 2) using 1 <;> simp only [id_eq] <;> ring
    convert h.exp using 1 <;> (change _ = _; ring)
  have hpoly (n : ℕ) : ∃ p : Polynomial ℝ,
      iteratedDeriv n E = fun s => p.eval s * E s := by
    induction n with
    | zero =>
        refine ⟨1, ?_⟩
        rw [iteratedDeriv_zero]
        funext s
        simp
    | succ n ih =>
        obtain ⟨p, hp⟩ := ih
        refine ⟨p.derivative - Polynomial.X * p, ?_⟩
        rw [iteratedDeriv_succ, hp]
        funext s
        have h := ((p.hasDerivAt s).mul (hE s)).deriv
        change deriv (fun t => p.eval t * E t) s = _ at h
        rw [h]
        simp <;> ring
  have hpower (s : ℝ) (n : ℕ) : |s| ^ n ≤
      (1 + (4 : ℝ) ^ n * (n.factorial : ℝ)) * Real.exp (s ^ 2 / 4) := by
    have he : 1 ≤ Real.exp (s ^ 2 / 4) := by
      calc
        1 = Real.exp 0 := by simp
        _ ≤ _ := Real.exp_le_exp.mpr (by positivity)
    have hc : 0 ≤ (4 : ℝ) ^ n * (n.factorial : ℝ) := by positivity
    by_cases h : |s| ≤ 1
    · calc
        |s| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg s) h
        _ ≤ 1 * Real.exp (s ^ 2 / 4) := by simpa using he
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)
    · have hab : |s| ≤ s ^ 2 := by
        have h1 : 1 ≤ |s| := by linarith only [h]
        rw [← sq_abs s]
        nlinarith only [mul_nonneg (abs_nonneg s) (sub_nonneg.mpr h1)]
      have hn : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      have hm := (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp (s ^ 2 / 4)
        (by positivity) n)
      calc
        |s| ^ n ≤ (s ^ 2) ^ n := pow_le_pow_left₀ (abs_nonneg s) hab n
        _ = (4 : ℝ) ^ n * (s ^ 2 / 4) ^ n := by rw [← mul_pow]; congr 1 <;> ring
        _ ≤ (4 : ℝ) ^ n * (Real.exp (s ^ 2 / 4) * (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
        _ = ((4 : ℝ) ^ n * (n.factorial : ℝ)) * Real.exp (s ^ 2 / 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
  have hbound (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧
      ∀ s : ℝ, |iteratedDeriv n E s| ≤ c * Real.exp (-(s ^ 2) / 4) := by
    obtain ⟨p, hp⟩ := hpoly n
    let a (i : ℕ) : ℝ := |p.coeff i| * (1 + (4 : ℝ) ^ i * (i.factorial : ℝ))
    let c : ℝ := ∑ i ∈ Finset.range (p.natDegree + 1), a i
    have hc : 0 ≤ c := Finset.sum_nonneg (by intro i hi; dsimp [a]; positivity)
    refine ⟨c, hc, fun s => ?_⟩
    have hps : |p.eval s| ≤ c * Real.exp (s ^ 2 / 4) := by
      rw [Polynomial.eval_eq_sum_range, show c = ∑ i ∈ Finset.range (p.natDegree + 1), a i from rfl,
        Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_pow]
      dsimp only [a]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpower s i) (abs_nonneg _)
    rw [hp, abs_mul]
    change |p.eval s| * |Real.exp (-(s ^ 2) / 2)| ≤ _
    rw [abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (c * Real.exp (s ^ 2 / 4)) * Real.exp (-(s ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right hps (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2 <;> ring
  let R : ℝ := ‖x0‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hxR (x : Fin d → ℝ) (hx : ‖x - x0‖ < 1) (j : Fin d) : |x j| ≤ R := by
    have h1 : |x j - x0 j| ≤ ‖x - x0‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - x0) j
    have h2 : |x0 j| ≤ ‖x0‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x0 j
    calc
      |x j| = |(x j - x0 j) + x0 j| := by ring_nf
      _ ≤ |x j - x0 j| + |x0 j| := abs_add_le _ _
      _ ≤ R := by dsimp [R]; linarith only [h1, h2, hx]
  let q : ℝ := 1 / (8 * sigma ^ 2)
  have hq : 0 < q := by dsimp [q]; positivity
  have hshift (t y : ℝ) (hy : |y| ≤ R) :
      Real.exp (-(((t - y) / sigma) ^ 2) / 4) ≤
        Real.exp (R ^ 2 / (4 * sigma ^ 2)) * Real.exp (-q * t ^ 2) := by
    have hy2 : y ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg y) hy 2
    have hsq : t ^ 2 / 2 - R ^ 2 ≤ (t - y) ^ 2 := by
      nlinarith only [hy2, sq_nonneg (t - 2 * y)]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hpos : 0 < 4 * sigma ^ 2 := by positivity
    calc
      -(((t - y) / sigma) ^ 2) / 4 = (-(t - y) ^ 2) / (4 * sigma ^ 2) := by
        rw [div_pow]; ring
      _ ≤ (R ^ 2 - t ^ 2 / 2) / (4 * sigma ^ 2) := by
        exact div_le_div_of_nonneg_right (by linarith only [hsq]) hpos.le
      _ = _ := by dsimp [q]; ring
  choose c hc hcs using hbound
  let C (j : Fin d) : ℝ :=
    (|((-1 : ℝ) / sigma) ^ (b j)| * c (b j)) * Real.exp (R ^ 2 / (4 * sigma ^ 2))
  let f (j : Fin d) (t : ℝ) : ℝ := C j * Real.exp (-q * t ^ 2)
  refine ⟨fun u => ∏ j, f j (u j), ?_, ?_⟩
  · rw [volume_pi]
    exact Integrable.fintype_prod (f := f) (fun j => (integrable_exp_neg_mul_sq hq).const_mul (C j))
  · intro x u hx
    dsimp only [K]
    rw [Finset.abs_prod]
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro j hj
    rw [abs_mul]
    calc
      _ ≤ |((-1 : ℝ) / sigma) ^ (b j)| *
          (c (b j) * Real.exp (-(((u j - x j) / sigma) ^ 2) / 4)) :=
        mul_le_mul_of_nonneg_left (hcs (b j) _) (abs_nonneg _)
      _ ≤ _ := by
        dsimp only [f, C]
        rw [← mul_assoc, mul_assoc (|((-1 : ℝ) / sigma) ^ (b j)| * c (b j))]
        exact mul_le_mul_of_nonneg_left (hshift _ _ (hxR x hx j))
          (mul_nonneg (abs_nonneg _) (hc _))
  /- @proof-region region.target-node.session.5bb21dd7ba7da00b end -/

end Statlib.Imported

