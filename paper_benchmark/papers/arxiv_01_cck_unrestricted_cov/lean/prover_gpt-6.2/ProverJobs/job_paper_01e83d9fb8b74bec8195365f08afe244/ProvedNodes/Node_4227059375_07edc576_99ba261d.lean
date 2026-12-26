import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_1243836043_1198a406_6f7867d4

namespace PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem gram_fourier_box_bound_07edc576 : ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (d : ℕ) (Z : Ω → g2Space d) (ell : ℝ) (y : g2Space d)
        (M : Matrix (Fin d) (Fin d) ℝ),
        (d = 1 ∨ d = 2) → Measurable Z → 0 < ell → M.IsSymm →
        (∀ a : Fin d, M a a = 1) →
        (∀ a b : Fin d, a ≠ b → |M a b| < 1) →
        (∀ t : g2Space d, ‖t.ofLp‖ ≤ 1 / ell →
          ‖∫ ω, Complex.exp (Complex.I * (g2Dot t (Z ω) : ℂ)) ∂P‖ ≤
            Real.exp (-(∑ a : Fin d, ∑ b : Fin d, t a * M a b * t b) / 16)) →
        P.real {ω | ‖(Z ω - y).ofLp‖ ≤ ell} ≤ C * ell ^ d / Real.sqrt M.det := by
  /- @proof-region region.target-node.session.c1ea002b564c2314 begin -/
  let A : ℝ := 8 * Real.sqrt Real.pi
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨16 * (2 * A + A ^ 2), by positivity, ?_⟩
  intro Ω _ P _ d Z ell y M hd hZ hell hsym hdiag hoff hchar
  let J (q : ℝ) : ℝ := ∫ s : ℝ in Set.Icc (-1) 1, Real.exp (-q * s ^ 2)
  have hG (b : ℝ) (hb : 0 < b) : J (b / (64 * ell ^ 2)) ≤ A * ell / Real.sqrt b := by
    let q := b / (64 * ell ^ 2)
    have hq : 0 < q := by dsimp [q]; positivity
    change J q ≤ _
    calc
      J q ≤ ∫ s : ℝ, Real.exp (-q * s ^ 2) :=
        setIntegral_le_integral (integrable_exp_neg_mul_sq hq)
          (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le)
      _ = A * ell / Real.sqrt b := by
        rw [integral_gaussian, Real.sqrt_div Real.pi_pos.le]
        have hden : 64 * ell ^ 2 = (8 * ell) ^ 2 := by ring
        rw [show q = b / (64 * ell ^ 2) from rfl, Real.sqrt_div hb.le, hden,
          Real.sqrt_sq (by positivity : 0 ≤ 8 * ell)]
        dsimp [A]
        field_simp [ne_of_gt hell, Real.sqrt_ne_zero'.mpr hb]
        <;> ring
  have hcoord (ω : Ω) (hω : ‖(Z ω - y).ofLp‖ ≤ ell) (i : Fin d) :
      |Z ω i - y i| ≤ ell := by
    exact (norm_le_pi_norm (Z ω - y).ofLp i).trans hω
  have hZc (i : Fin d) : Measurable (fun ω => Z ω i) :=
    (PiLp.continuous_apply _ (fun _ : Fin d => ℝ) i).measurable.comp hZ
  have hcenter (w : g2Space d) :
      ‖∫ ω, Complex.exp (Complex.I * ((g2Dot w (Z ω) - g2Dot w y : ℝ) : ℂ)) ∂P‖ =
        ‖∫ ω, Complex.exp (Complex.I * (g2Dot w (Z ω) : ℂ)) ∂P‖ := by
    have hf (ω : Ω) :
        Complex.exp (Complex.I * ((g2Dot w (Z ω) - g2Dot w y : ℝ) : ℂ)) =
          Complex.exp ((-(g2Dot w y) : ℝ) * Complex.I) *
            Complex.exp (Complex.I * (g2Dot w (Z ω) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [hf, integral_const_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hJ0 : J 0 = 2 := by
    simp [J, integral_const, measureReal_def, Real.volume_Icc]
    norm_num
  have hJ1 : J (1 / (64 * ell ^ 2)) ≤ A * ell := by simpa using hG 1 zero_lt_one
  have hD : 0 < 2 * ell := by positivity
  have hwidth : 1 / ell * (2 * ell) = 2 := by
    field_simp [hell.ne']
    <;> ring
  rcases hd with hd | hd
  · subst d
    let U (ω : Ω) : ℝ := (Z ω 0 - y 0) / (2 * ell)
    have hU : Measurable U := ((hZc 0).sub measurable_const).div_const _
    have hF (s t : ℝ) (hs : |s| ≤ 1) (_ht : |t| ≤ 1) :
        ‖∫ ω, Complex.exp (Complex.I * ((s * U ω + t * (0 : ℝ) : ℝ) : ℂ)) ∂P‖ ≤
          Real.exp (-(1 / (64 * ell ^ 2)) * s ^ 2) * Real.exp (-(0 : ℝ) * t ^ 2) := by
      let w : g2Space 1 := WithLp.toLp _ (fun _ : Fin 1 => s / (2 * ell))
      have hw : ‖w.ofLp‖ ≤ 1 / ell := by
        apply (pi_norm_le_iff_of_nonneg (by positivity)).2
        intro i
        change ‖s / (2 * ell)‖ ≤ 1 / ell
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hD]
        apply (div_le_iff₀ hD).2
        calc
          |s| ≤ 1 := hs
          _ ≤ 1 / ell * (2 * ell) := by rw [hwidth]; norm_num
      have hphase (ω : Ω) : s * U ω + t * 0 = g2Dot w (Z ω) - g2Dot w y := by
        simp only [U, g2Dot, Fin.sum_univ_one]
        change s * ((Z ω 0 - y 0) / (2 * ell)) + t * 0 =
          s / (2 * ell) * Z ω 0 - s / (2 * ell) * y 0
        ring
      have hq : -(∑ a : Fin 1, ∑ b : Fin 1, w a * M a b * w b) / 16 =
          -(1 / (64 * ell ^ 2)) * s ^ 2 := by
        simp only [Fin.sum_univ_one, hdiag]
        change -(s / (2 * ell) * 1 * (s / (2 * ell))) / 16 = _
        field_simp [hell.ne']
        <;> ring
      simpa only [hphase, hcenter, hq, neg_zero, zero_mul, Real.exp_zero, mul_one] using hchar w hw
    have hbox : {ω : Ω | ‖(Z ω - y).ofLp‖ ≤ ell} ⊆
        {ω : Ω | |U ω| ≤ 1 ∧ |(0 : ℝ)| ≤ 1} := by
      intro ω hω
      change |(Z ω 0 - y 0) / (2 * ell)| ≤ 1 ∧ |(0 : ℝ)| ≤ 1
      refine ⟨?_, by norm_num⟩
      rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
      exact (hcoord ω hω 0).trans (by linarith)
    have hsmooth := scalar_pair_fourier_smoothing_1198a406 P U (fun _ => 0)
      (1 / (64 * ell ^ 2)) 0 hU measurable_const hF
    change _ ≤ 16 * J (1 / (64 * ell ^ 2)) * J 0 at hsmooth
    rw [Matrix.det_fin_one, hdiag, Real.sqrt_one, div_one, pow_one]
    calc
      _ ≤ P.real {ω : Ω | |U ω| ≤ 1 ∧ |(0 : ℝ)| ≤ 1} := measureReal_mono hbox
      _ ≤ 16 * J (1 / (64 * ell ^ 2)) * J 0 := hsmooth
      _ ≤ 16 * (2 * A + A ^ 2) * ell := by
        rw [hJ0]
        have hm := mul_le_mul_of_nonneg_right hJ1 (by norm_num : (0 : ℝ) ≤ 32)
        nlinarith [mul_nonneg (sq_nonneg A) hell.le]
  · subst d
    let ρ := M 0 1
    let b := 1 - ρ ^ 2
    have hρ : |ρ| < 1 := hoff 0 1 (by decide)
    have hb : 0 < b := by
      have hh : ρ ^ 2 < (1 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa using hρ)
      dsimp [b]
      linarith
    have hsymm : M 1 0 = ρ := hsym.apply 0 1
    have hdet : M.det = b := by
      rw [Matrix.det_fin_two, hdiag, hdiag, hsymm]
      change 1 * 1 - ρ * ρ = 1 - ρ ^ 2
      ring
    let U (ω : Ω) : ℝ := (Z ω 0 - y 0) / (2 * ell)
    let V (ω : Ω) : ℝ := ((Z ω 1 - y 1) - ρ * (Z ω 0 - y 0)) / (2 * ell)
    have hU : Measurable U := ((hZc 0).sub measurable_const).div_const _
    have hV : Measurable V :=
      (((hZc 1).sub measurable_const).sub
        (measurable_const.mul ((hZc 0).sub measurable_const))).div_const _
    have hF (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
        ‖∫ ω, Complex.exp (Complex.I * ((s * U ω + t * V ω : ℝ) : ℂ)) ∂P‖ ≤
          Real.exp (-(1 / (64 * ell ^ 2)) * s ^ 2) *
            Real.exp (-(b / (64 * ell ^ 2)) * t ^ 2) := by
      let w : g2Space 2 := WithLp.toLp _ (fun i : Fin 2 =>
        if i = 0 then (s - ρ * t) / (2 * ell) else t / (2 * ell))
      have hw0 : w 0 = (s - ρ * t) / (2 * ell) := by
        change (if (0 : Fin 2) = 0 then (s - ρ * t) / (2 * ell) else t / (2 * ell)) = _
        rw [if_pos rfl]
      have hw1 : w 1 = t / (2 * ell) := by
        change (if (1 : Fin 2) = 0 then (s - ρ * t) / (2 * ell) else t / (2 * ell)) = _
        rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
      have hw : ‖w.ofLp‖ ≤ 1 / ell := by
        apply (pi_norm_le_iff_of_nonneg (by positivity)).2
        intro i
        fin_cases i
        · change ‖w 0‖ ≤ 1 / ell
          rw [hw0, Real.norm_eq_abs, abs_div, abs_of_pos hD, div_le_iff₀ hD, hwidth]
          calc
            |s - ρ * t| ≤ |s| + |ρ * t| := abs_sub _ _
            _ = |s| + |ρ| * |t| := by rw [abs_mul]
            _ ≤ 1 + 1 * 1 := add_le_add hs (mul_le_mul hρ.le ht (abs_nonneg _) zero_le_one)
            _ = 2 := by norm_num
        · change ‖w 1‖ ≤ 1 / ell
          rw [hw1, Real.norm_eq_abs, abs_div, abs_of_pos hD, div_le_iff₀ hD, hwidth]
          exact ht.trans (by norm_num)
      have hphase (ω : Ω) : s * U ω + t * V ω = g2Dot w (Z ω) - g2Dot w y := by
        simp only [U, V, g2Dot, Fin.sum_univ_two, hw0, hw1]
        ring
      have hq : -(∑ i : Fin 2, ∑ j : Fin 2, w i * M i j * w j) / 16 =
          -(1 / (64 * ell ^ 2)) * s ^ 2 + -(b / (64 * ell ^ 2)) * t ^ 2 := by
        simp only [Fin.sum_univ_two, hdiag, hsymm, hw0, hw1]
        have hρdef : M 0 1 = ρ := rfl
        rw [hρdef]
        dsimp only [b]
        field_simp [hell.ne']
        <;> ring
      rw [← Real.exp_add]
      simpa only [hphase, hcenter, hq] using hchar w hw
    have hbox : {ω : Ω | ‖(Z ω - y).ofLp‖ ≤ ell} ⊆
        {ω : Ω | |U ω| ≤ 1 ∧ |V ω| ≤ 1} := by
      intro ω hω
      change |(Z ω 0 - y 0) / (2 * ell)| ≤ 1 ∧
        |((Z ω 1 - y 1) - ρ * (Z ω 0 - y 0)) / (2 * ell)| ≤ 1
      simp only [abs_div, abs_of_pos hD, div_le_iff₀ hD, one_mul]
      refine ⟨(hcoord ω hω 0).trans (by linarith), ?_⟩
      calc
        _ ≤ |Z ω 1 - y 1| + |ρ * (Z ω 0 - y 0)| := abs_sub _ _
        _ = |Z ω 1 - y 1| + |ρ| * |Z ω 0 - y 0| := by rw [abs_mul]
        _ ≤ ell + 1 * ell := add_le_add (hcoord ω hω 1)
          (mul_le_mul hρ.le (hcoord ω hω 0) (abs_nonneg _) zero_le_one)
        _ = 2 * ell := by ring
    have hsmooth := scalar_pair_fourier_smoothing_1198a406 P U V
      (1 / (64 * ell ^ 2)) (b / (64 * ell ^ 2)) hU hV hF
    change _ ≤ 16 * J (1 / (64 * ell ^ 2)) * J (b / (64 * ell ^ 2)) at hsmooth
    have hJnonneg (q : ℝ) : 0 ≤ J q := integral_nonneg fun _ => (Real.exp_pos _).le
    rw [hdet]
    calc
      _ ≤ P.real {ω : Ω | |U ω| ≤ 1 ∧ |V ω| ≤ 1} := measureReal_mono hbox
      _ ≤ 16 * J (1 / (64 * ell ^ 2)) * J (b / (64 * ell ^ 2)) := hsmooth
      _ ≤ 16 * (A * ell) * (A * ell / Real.sqrt b) := by
        gcongr
        exact hG b hb
      _ = 16 * A ^ 2 * ell ^ 2 / Real.sqrt b := by ring
      _ ≤ 16 * (2 * A + A ^ 2) * ell ^ 2 / Real.sqrt b := by
        apply (div_le_div_iff_of_pos_right (Real.sqrt_pos.2 hb)).2
        have hn : 0 ≤ 16 * (2 * A) * ell ^ 2 := by positivity
        nlinarith
  /- @proof-region region.target-node.session.c1ea002b564c2314 end -/

end Statlib.Imported

