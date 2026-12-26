import ProverJobs.job_1b4d3732_edda_4495_ac1e_a4f3bdff09c7.Vocabulary
import ProverJobs.job_1b4d3732_edda_4495_ac1e_a4f3bdff09c7.Base

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported

set_option autoImplicit false in
theorem normalized_cosh_product_f5622d7c : ∀ (z : ℝ),
    Filter.Tendsto
      (fun N : ℕ => (Finset.range N).prod (fun n : ℕ =>
        1 + z ^ 2 / (Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2)))
      Filter.atTop (nhds (Real.cosh z)) := by
  /- @proof-region region.target-node.session.5728865f7ae4ba0b begin -/
  intro z
  by_cases hz : z = 0
  · subst z
    simp
  let A (x : ℝ) (n : ℕ) : ℝ := 1 + x ^ 2 / (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)
  let B (n : ℕ) : ℝ := 1 + z ^ 2 / (Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2)
  have hp : ∀ x : ℝ, x ≠ 0 → Filter.Tendsto
      (fun N => (Finset.range N).prod (A x)) Filter.atTop (nhds (Real.sinh x / x)) := by
    intro x hx
    let w : ℂ := (x : ℂ) * Complex.I / (Real.pi : ℂ)
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hw : (Real.pi : ℂ) * w = (x : ℂ) * Complex.I := by
      dsimp [w]
      field_simp
    have hfactor (n : ℕ) : 1 - w ^ 2 / ((n : ℂ) + 1) ^ 2 = (A x n : ℂ) := by
      push_cast [A]
      have hw2 : w ^ 2 = -((x : ℂ) ^ 2 / (Real.pi : ℂ) ^ 2) := by
        simp [w, div_pow, mul_pow, Complex.I_sq] <;> ring
      rw [hw2]
      have hn : ((n : ℂ) + 1) ≠ 0 := by
        exact_mod_cast (show n + 1 ≠ 0 by omega)
      field_simp [hπ, hn] <;> ring
    have h := Complex.tendsto_euler_sin_prod w
    rw [hw, Complex.sin_mul_I, ← Complex.ofReal_sinh] at h
    simp only [hfactor, ← Complex.ofReal_prod] at h
    have hxI : (x : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) Complex.I_ne_zero
    have hd := h.const_mul (((x : ℂ) * Complex.I)⁻¹)
    have he : ((x : ℂ) * Complex.I)⁻¹ * ((Real.sinh x : ℂ) * Complex.I) =
        (↑(Real.sinh x / x) : ℂ) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hx, Complex.I_ne_zero]
    rw [he] at hd
    simp only [← mul_assoc, inv_mul_cancel₀ hxI, one_mul] at hd
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.continuousAt.tendsto.comp hd)
  have hsplit (N : ℕ) : (Finset.range (2 * N)).prod (A (2 * z)) =
      (Finset.range N).prod (A z) * (Finset.range N).prod B := by
    have hEven (n : ℕ) : A (2 * z) (2 * n + 1) = A z n := by
      dsimp [A]
      push_cast
      have hn : (0 : ℝ) ≤ n := by positivity
      field_simp [Real.pi_ne_zero] <;> ring
    have hOdd (n : ℕ) : A (2 * z) (2 * n) = B n := by
      dsimp [A, B]
      push_cast
      have hn : (0 : ℝ) ≤ n := by positivity
      field_simp [Real.pi_ne_zero] <;> ring
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
        Finset.prod_range_succ (A (2 * z)) (2 * N + 1),
        Finset.prod_range_succ (A (2 * z)) (2 * N), ih, hOdd N, hEven N,
        Finset.prod_range_succ (A z) N, Finset.prod_range_succ B N]
      ring
  have hpos (N : ℕ) : 0 < (Finset.range N).prod (A z) := by
    apply Finset.prod_pos
    intro n _
    dsimp [A]
    positivity
  have hsub : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_atTop.mpr
    intro b
    exact ⟨b, fun a ha => by omega⟩
  have hs : Real.sinh z ≠ 0 := fun h => hz (Real.sinh_eq_zero.mp h)
  have hq := ((hp (2 * z) (by positivity : 2 * z ≠ 0)).comp hsub).div
    (hp z hz) (div_ne_zero hs hz)
  have hlim : (Real.sinh (2 * z) / (2 * z)) / (Real.sinh z / z) = Real.cosh z := by
    rw [Real.sinh_two_mul]
    field_simp [hs, hz]
  rw [hlim] at hq
  convert hq using 1
  ext N
  change (Finset.range N).prod B =
    (Finset.range (2 * N)).prod (A (2 * z)) / (Finset.range N).prod (A z)
  rw [hsplit]
  field_simp [(hpos N).ne']
  /- @proof-region region.target-node.session.5728865f7ae4ba0b end -/

end Statlib.Imported
