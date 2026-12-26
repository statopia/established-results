import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem cosh_half_euler_product_b3644a7b : ∀ (psi : ℝ),
    (∀ k : ℕ,
      0 < 1 + psi ^ 2 / (Real.pi ^ 2 * (((2 * k + 1 : ℕ) : ℝ) ^ 2))) ∧
    Filter.Tendsto
      (fun N : ℕ =>
        ∏ k ∈ Finset.range N,
          (1 + psi ^ 2 / (Real.pi ^ 2 * (((2 * k + 1 : ℕ) : ℝ) ^ 2))))
      Filter.atTop (nhds (Real.cosh (psi / 2))) ∧
    0 < Real.cosh (psi / 2) := by
  /- @proof-region region.target-node.session.b62ddd7b458788da begin -/
  intro psi
  refine ⟨?_, ?_, ?_⟩
  · intro k
    positivity
  · have hprod :
        Filter.Tendsto
          (fun N : ℕ =>
            ∏ k ∈ Finset.range N,
              (1 + psi ^ 2 / (Real.pi ^ 2 * (((2 * k + 1 : ℕ) : ℝ) ^ 2))))
          Filter.atTop (nhds (Real.cosh (psi / 2))) := by
      by_cases hpsi : psi = 0
      · subst psi
        simp
      · have hmul :
            Multipliable (fun i : ℕ => 1 + sineTerm (Complex.I * (psi : ℂ) / Real.pi) i) :=
          multipliable_sineTerm _
        have hx :
            Complex.I * (psi : ℂ) / Real.pi ∈ Complex.integerComplement := by
          intro hm
          rcases hm with ⟨m, hm⟩
          have him := congrArg Complex.im hm
          simp at him
          have hzero : psi = 0 := (div_eq_zero_iff.mp him.symm).resolve_right Real.pi_ne_zero
          exact hpsi hzero
        have hpsi_sq_nonneg : 0 ≤ psi ^ 2 := by positivity
        have hsine0 :
            sineTerm (Complex.I * (psi : ℂ) / Real.pi) 0 =
              (psi : ℂ) ^ 2 / Real.pi ^ 2 := by
          have hI : Complex.I ^ 2 = -1 := by
            rw [sq, Complex.I_mul_I]
          simp [sineTerm]
          ring_nf
          rw [hI]
          ring
        have hbase : Summable (fun n : ℕ => (((n : ℝ) ^ 2))⁻¹) :=
          (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
        have hshift : Summable (fun k : ℕ => ((((k + 1 : ℕ) : ℝ) ^ 2))⁻¹) := by
          simpa using (summable_nat_add_iff (f := fun n : ℕ => (((n : ℝ) ^ 2))⁻¹) 1).2 hbase
        have hoddInv : Summable (fun k : ℕ => ((((2 * k + 1 : ℕ) : ℝ) ^ 2))⁻¹) := by
          refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ hshift
          intro k
          have hle : (((k + 1 : ℕ) : ℝ) ^ 2) ≤ (((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
            gcongr
            omega
          gcongr
        have hoddComplex : Summable (fun k : ℕ => ((((2 * k + 1 : ℕ) : ℂ) ^ 2))⁻¹) := by
          have h := (Complex.summable_ofReal).2 hoddInv
          simpa [Complex.ofReal_pow] using h
        have hsum_even :
            Summable (fun k : ℕ => sineTerm (Complex.I * (psi : ℂ) / Real.pi) (2 * k)) := by
          have h := Summable.mul_left (-(Complex.I * (psi : ℂ) / Real.pi) ^ 2) hoddComplex
          convert h using 1 with k
          simp [sineTerm, div_eq_mul_inv]
        have hmul_even :
            Multipliable (fun k : ℕ =>
              1 + sineTerm (Complex.I * (psi : ℂ) / Real.pi) (2 * k)) :=
          Complex.multipliable_one_add_of_summable hsum_even
        let x : ℂ := Complex.I * (psi : ℂ) / Real.pi
        have hodd_fun :
            (fun k : ℕ => 1 + sineTerm x (2 * k + 1)) =
              (fun k : ℕ => 1 + sineTerm (x / 2) k) := by
          funext k
          simp [sineTerm]
          ring_nf
          have hden : (4 + (k : ℂ) * 8 + (k : ℂ) ^ 2 * 4) =
              4 * (1 + (k : ℂ) * 2 + (k : ℂ) ^ 2) := by ring
          rw [hden, mul_inv]
          norm_num
          ring
        have hmul_odd : Multipliable (fun k : ℕ => 1 + sineTerm x (2 * k + 1)) := by
          rw [hodd_fun]
          exact multipliable_sineTerm (x / 2)
        have hx2 : x / 2 ∈ Complex.integerComplement := by
          intro hm
          rcases hm with ⟨m, hm⟩
          have him := congrArg Complex.im hm
          dsimp [x] at him
          simp at him
          have hzero : psi = 0 := by
            have hpi2 : Real.pi * 2 ≠ 0 := by positivity
            field_simp [hpi2] at him
            simpa using him.symm
          exact hpsi hzero
        have hfull :
            ∏' i : ℕ, (1 + sineTerm x i) =
              Complex.sin (Real.pi * x) / (Real.pi * x) :=
          euler_sineTerm_tprod hx
        have hhalf :
            ∏' i : ℕ, (1 + sineTerm (x / 2) i) =
              Complex.sin (Real.pi * (x / 2)) / (Real.pi * (x / 2)) :=
          euler_sineTerm_tprod hx2
        have hhalf_odd :
            ∏' k : ℕ, (1 + sineTerm x (2 * k + 1)) =
              Complex.sin (Real.pi * (x / 2)) / (Real.pi * (x / 2)) := by
          rw [hodd_fun]
          exact hhalf
        have hsplit :
            (∏' k : ℕ, (1 + sineTerm x (2 * k))) *
                (∏' k : ℕ, (1 + sineTerm x (2 * k + 1))) =
              ∏' i : ℕ, (1 + sineTerm x i) :=
          tprod_even_mul_odd (f := fun i : ℕ => 1 + sineTerm x i) hmul_even hmul_odd
        have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have hpsiC : (psi : ℂ) ≠ 0 := by exact_mod_cast hpsi
        have hx_pi : (Real.pi : ℂ) * x = Complex.I * (psi : ℂ) := by
          dsimp [x]
          field_simp [hpiC]
        have hx_half_pi : (Real.pi : ℂ) * (x / 2) = Complex.I * ((psi / 2 : ℝ) : ℂ) := by
          dsimp [x]
          field_simp [hpiC]
          push_cast
          ring
        have hsin_full :
            Complex.sin (Complex.I * (psi : ℂ)) =
              Complex.I * (Real.sinh psi : ℂ) := by
          simpa [Complex.ofReal_sinh, mul_comm] using Complex.sin_mul_I (x := (psi : ℂ))
        have hsin_half :
            Complex.sin (Complex.I * ((psi / 2 : ℝ) : ℂ)) =
              Complex.I * (Real.sinh (psi / 2) : ℂ) := by
          simpa [Complex.ofReal_sinh, mul_comm] using Complex.sin_mul_I (x := ((psi / 2 : ℝ) : ℂ))
        have hfull_value :
            Complex.sin (Real.pi * x) / (Real.pi * x) =
              ((Real.sinh psi / psi : ℝ) : ℂ) := by
          rw [hx_pi, hsin_full]
          field_simp [Complex.I_ne_zero, hpsiC]
          rw [← Complex.ofReal_mul]
          congr 1
          field_simp [hpsi]
        have hhalf_value :
            Complex.sin (Real.pi * (x / 2)) / (Real.pi * (x / 2)) =
              ((Real.sinh (psi / 2) / (psi / 2) : ℝ) : ℂ) := by
          rw [hx_half_pi, hsin_half]
          have hhalf_ne : psi / 2 ≠ 0 := by
            intro h0
            apply hpsi
            linarith
          have hhalfC : ((psi / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hhalf_ne
          field_simp [Complex.I_ne_zero, hhalfC]
          rw [← Complex.ofReal_mul]
          congr 1
          field_simp [hpsi]
        have hhalf_ne : psi / 2 ≠ 0 := by
          intro h0
          apply hpsi
          linarith
        have hsinh_half_ne : Real.sinh (psi / 2) ≠ 0 :=
          (Real.sinh_ne_zero).2 hhalf_ne
        have hB_ne_real : Real.sinh (psi / 2) / (psi / 2) ≠ 0 :=
          div_ne_zero hsinh_half_ne hhalf_ne
        have hB_ne :
            ((Real.sinh (psi / 2) / (psi / 2) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast hB_ne_real
        have hsinh_two : Real.sinh psi = 2 * Real.sinh (psi / 2) * Real.cosh (psi / 2) := by
          have h2 : 2 * (psi / 2) = psi := by ring
          simpa [h2] using Real.sinh_two_mul (psi / 2)
        have hratio_real_mul :
            Real.sinh psi / psi =
              (Real.sinh (psi / 2) / (psi / 2)) * Real.cosh (psi / 2) := by
          rw [hsinh_two]
          field_simp [hpsi, hhalf_ne]
        have hratio_cast :
            ((Real.sinh psi / psi : ℝ) : ℂ) =
              ((Real.sinh (psi / 2) / (psi / 2) : ℝ) : ℂ) *
                (Real.cosh (psi / 2) : ℂ) := by
          exact_mod_cast hratio_real_mul
        have hsplit' := hsplit
        rw [hhalf_odd, hfull, hhalf_value, hfull_value] at hsplit'
        rw [hratio_cast, mul_comm] at hsplit'
        have hAeq :
            (∏' k : ℕ, (1 + sineTerm x (2 * k))) =
              (Real.cosh (psi / 2) : ℂ) :=
          mul_left_cancel₀ hB_ne hsplit'
        let r : ℕ → ℝ := fun k =>
          1 + psi ^ 2 / (Real.pi ^ 2 * (((2 * k + 1 : ℕ) : ℝ) ^ 2))
        have hsum_r :
            Summable (fun k : ℕ => psi ^ 2 / (Real.pi ^ 2 * (((2 * k + 1 : ℕ) : ℝ) ^ 2))) := by
          have h := Summable.mul_left (psi ^ 2 / Real.pi ^ 2) hoddInv
          simpa [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
        have hmul_r : Multipliable r := by
          have h : Multipliable (fun k : ℕ =>
              1 + psi ^ 2 / (Real.pi ^ 2 * (((2 * k + 1 : ℕ) : ℝ) ^ 2))) :=
            Real.multipliable_one_add_of_summable hsum_r
          simpa [r] using h
        have hcast_point (k : ℕ) : (r k : ℂ) = 1 + sineTerm x (2 * k) := by
          dsimp [r, x]
          have hI : Complex.I ^ 2 = -1 := by
            rw [sq, Complex.I_mul_I]
          push_cast
          simp [sineTerm]
          ring_nf
          rw [hI]
          have hden :
              ((Complex.ofReal Real.pi) ^ 2 + (Complex.ofReal Real.pi) ^ 2 * (k : ℂ) * 4 +
                  (Complex.ofReal Real.pi) ^ 2 * (k : ℂ) ^ 2 * 4) =
                (Complex.ofReal Real.pi) ^ 2 * (1 + (k : ℂ) * 4 + (k : ℂ) ^ 2 * 4) := by
            ring
          rw [hden, mul_inv, inv_pow]
          ring
        have hmul_even_x :
            Multipliable (fun k : ℕ => 1 + sineTerm x (2 * k)) := hmul_even
        have hcomplex_tendsto :
            Filter.Tendsto
              (fun N : ℕ => ∏ k ∈ Finset.range N, (1 + sineTerm x (2 * k)))
              Filter.atTop (nhds ((Real.cosh (psi / 2) : ℝ) : ℂ)) := by
          have h := (Multipliable.hasProd_iff_tendsto_nat hmul_even_x).mp
            hmul_even_x.hasProd
          simpa [hAeq] using h
        have hfinite_cast (N : ℕ) :
            ((∏ k ∈ Finset.range N, r k : ℝ) : ℂ) =
              ∏ k ∈ Finset.range N, (1 + sineTerm x (2 * k)) := by
          push_cast
          exact Finset.prod_congr rfl (fun k _ => hcast_point k)
        have hcast_tendsto :
            Filter.Tendsto
              (fun N : ℕ => ((∏ k ∈ Finset.range N, r k : ℝ) : ℂ))
              Filter.atTop (nhds ((Real.cosh (psi / 2) : ℝ) : ℂ)) := by
          simpa only [← hfinite_cast] using hcomplex_tendsto
        have hreal_tendsto :
            Filter.Tendsto
              (fun N : ℕ => ∏ k ∈ Finset.range N, r k)
              Filter.atTop (nhds (Real.cosh (psi / 2))) := by
          have hre := (Complex.continuous_re.tendsto _).comp hcast_tendsto
          simpa only [Function.comp_apply, Complex.ofReal_re] using hre
        simpa [r] using hreal_tendsto
    exact hprod
  · positivity
  /- @proof-region region.target-node.session.b62ddd7b458788da end -/

end Statlib.Imported
