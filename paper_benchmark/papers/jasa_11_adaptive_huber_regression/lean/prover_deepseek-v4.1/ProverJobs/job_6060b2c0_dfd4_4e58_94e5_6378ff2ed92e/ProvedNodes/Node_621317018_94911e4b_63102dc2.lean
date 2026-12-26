import Lean
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Vocabulary
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Base
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.ProvedNodes.Node_1237622084_6d96adb7_4fe337a8

namespace PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem huber_truncated_score_coordinate_tail_94911e4b : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (j : Fin d)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → Fin d → ℝ) (betaStar : Fin d → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hiid : iIndepFun (fun i ω => (Y i ω, X i ω)) μ)
    (hint : ∀ i, Integrable (fun ω => resid (Y i ω) (X i ω) betaStar) μ)
    (hcenter : ∀ i, condExp (MeasurableSpace.comap (X i)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ω => resid (Y i ω) (X i ω) betaStar) =ᵐ[μ] 0)
    (beta : ℝ) (hbeta1 : 1 < beta) (hbeta2 : beta ≤ 2)
    (t : ℝ) (ht : 0 < t)
    (tau : ℝ) (htau : 0 < tau)
    (hmoment : avgErrMoment μ Y X betaStar beta < ⊤)
    (hthreshold : (avgErrMoment μ Y X betaStar beta).toReal * (n : ℝ) / t ≤ tau ^ beta),
    μ.real {ω | maxInfNorm (fun i r => X i ω r) > 0 ∧
      2 * maxInfNorm (fun i r => X i ω r) * tau * t / (n : ℝ) ≤
        |(-((n : ℝ)⁻¹ * ∑ i : Fin n,
          X i ω j * (tau * max (-1) (min
            ((resid (Y i ω) (X i ω) betaStar) / tau) 1))))|} ≤
      2 * Real.exp (-t) := by
  /- @proof-region region.target-node.session.7dd6d3f4c94bc966 begin -/
  intro Ω _ μ _ n d hn hd j Y X betaStar hY hX hiid hint hcenter beta hbeta1 hbeta2 t ht tau htau hmoment hthreshold
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hmax_eq : ∀ x : Fin n → Fin d → ℝ,
      maxInfNorm x = (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty
        (fun i => (Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty
          (fun r => |x i r|)) := by
    intro x
    rw [maxInfNorm, dif_pos (inferInstance : Nonempty (Fin n))]
    congr 1
    funext i
    rw [ellInfNorm, dif_pos (inferInstance : Nonempty (Fin d))]
  have hmaxMeas : Measurable (fun x : Fin n → Fin d → ℝ => maxInfNorm x) := by
    have hEq : (fun x : Fin n → Fin d → ℝ => maxInfNorm x) =
        fun x => (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty
          (fun i => (Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty
            (fun r => |x i r|)) := by
      funext x
      exact hmax_eq x
    rw [hEq]
    have hinner : ∀ i : Fin n,
        Measurable (fun x : Fin n → Fin d → ℝ =>
          (Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty
            (fun r => |x i r|)) := by
      intro i
      have htmp : Measurable ((Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty
          (fun r => fun x : Fin n → Fin d → ℝ => |x i r|)) := by
        refine Finset.measurable_sup' Finset.univ_nonempty ?_
        intro r _
        exact ((measurable_pi_apply r).comp (measurable_pi_apply i)).abs
      convert htmp using 1
      ext x
      rw [Finset.sup'_apply]
    have houter : Measurable ((Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty
        (fun i => fun x : Fin n → Fin d → ℝ =>
          (Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty
            (fun r => |x i r|))) := by
      refine Finset.measurable_sup' Finset.univ_nonempty ?_
      intro i _
      exact hinner i
    convert houter using 1
    ext x
    rw [Finset.sup'_apply]
  have hAbsLe : ∀ (x : Fin n → Fin d → ℝ) (i : Fin n) (r : Fin d),
      |x i r| ≤ maxInfNorm x := by
    intro x i r
    rw [hmax_eq x]
    calc
      |x i r| ≤ (Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty
          (fun r' => |x i r'|) :=
            Finset.le_sup' (fun r' => |x i r'|) (Finset.mem_univ r)
      _ ≤ (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty
          (fun i' => (Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty
            (fun r' => |x i' r'|)) := by
            exact Finset.le_sup'
              (fun i' => (Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty
                (fun r' => |x i' r'|)) (Finset.mem_univ i)
  let A : (Fin n → Fin d → ℝ) → (Fin n → ℝ) := fun x i => x i j / maxInfNorm x
  have hA : Measurable A := by
    rw [measurable_pi_iff]
    intro i
    exact (((measurable_pi_apply j).comp (measurable_pi_apply i))).div hmaxMeas
  have hAbound : ∀ (x : Fin n → Fin d → ℝ) (i : Fin n), |A x i| ≤ 1 := by
    intro x i
    have hnonneg : 0 ≤ maxInfNorm x := le_trans (abs_nonneg (x i j)) (hAbsLe x i j)
    change |x i j / maxInfNorm x| ≤ 1
    rw [abs_div, abs_of_nonneg hnonneg]
    by_cases hpos : 0 < maxInfNorm x
    · exact (div_le_one hpos).mpr (hAbsLe x i j)
    · have hzero : maxInfNorm x = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
      simp [hzero]
  have hmgf := conditional_mgf_bound_for_centered_independent_6d96adb7
    μ n d hn hd Y X betaStar hY hX hiid hint hcenter beta tau hbeta1 hbeta2 htau hmoment A hA hAbound
  let psi : Ω → Fin n → ℝ := fun ω i =>
    max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1)
  let L : Ω → ℝ := fun ω => maxInfNorm (fun i r => X i ω r)
  let Psi : Ω → ℝ := fun ω =>
    (n : ℝ)⁻¹ * ∑ i : Fin n, A (fun k => X k ω) i * psi ω i
  let Fp : Ω → ℝ := fun ω =>
    Real.exp (∑ i : Fin n, A (fun k => X k ω) i * psi ω i)
  let Fn : Ω → ℝ := fun ω =>
    Real.exp (∑ i : Fin n, (-(A (fun k => X k ω) i)) * psi ω i)
  have hIntP : Integrable Fp μ := by
    simpa only [Fp, psi] using hmgf.1.1
  have hIntN : Integrable Fn μ := by
    simpa only [Fn, psi] using hmgf.2.1
  have hIntBoundP : (∫ ω, Fp ω ∂μ) ≤
      Real.exp ((n : ℝ) * (avgErrMoment μ Y X betaStar beta).toReal / tau ^ beta) := by
    simpa only [Fp, psi] using hmgf.1.2
  have hIntBoundN : (∫ ω, Fn ω ∂μ) ≤
      Real.exp ((n : ℝ) * (avgErrMoment μ Y X betaStar beta).toReal / tau ^ beta) := by
    simpa only [Fn, psi] using hmgf.2.2
  have htauBetaPos : 0 < tau ^ beta := Real.rpow_pos_of_pos htau beta
  have hmn_le : (avgErrMoment μ Y X betaStar beta).toReal * (n : ℝ) ≤ tau ^ beta * t :=
    (div_le_iff₀ ht).mp hthreshold
  have hthreshold' : (n : ℝ) * (avgErrMoment μ Y X betaStar beta).toReal / tau ^ beta ≤ t := by
    rw [div_le_iff₀ htauBetaPos]
    nlinarith
  have hExpBound :
      Real.exp ((n : ℝ) * (avgErrMoment μ Y X betaStar beta).toReal / tau ^ beta) ≤
        Real.exp t := Real.exp_le_exp.mpr hthreshold'
  let plusSet : Set Ω := {ω | Real.exp (2 * t) ≤ Fp ω}
  let minusSet : Set Ω := {ω | Real.exp (2 * t) ≤ Fn ω}
  have hMarkP : Real.exp (2 * t) * μ.real plusSet ≤ ∫ ω, Fp ω ∂μ := by
    exact MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => (Real.exp_pos _).le) hIntP (Real.exp (2 * t))
  have hMarkN : Real.exp (2 * t) * μ.real minusSet ≤ ∫ ω, Fn ω ∂μ := by
    exact MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => (Real.exp_pos _).le) hIntN (Real.exp (2 * t))
  have hplus_bound : μ.real plusSet ≤ Real.exp (-t) := by
    have htmp : Real.exp (2 * t) * μ.real plusSet ≤ Real.exp t :=
      le_trans hMarkP (le_trans hIntBoundP hExpBound)
    have hpos : 0 < Real.exp (2 * t) := Real.exp_pos _
    have hdiv : μ.real plusSet ≤ Real.exp t / Real.exp (2 * t) := by
      rw [le_div_iff₀ hpos]
      simpa [mul_comm] using htmp
    have hratio : Real.exp t / Real.exp (2 * t) = Real.exp (-t) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rwa [hratio] at hdiv
  have hminus_bound : μ.real minusSet ≤ Real.exp (-t) := by
    have htmp : Real.exp (2 * t) * μ.real minusSet ≤ Real.exp t :=
      le_trans hMarkN (le_trans hIntBoundN hExpBound)
    have hpos : 0 < Real.exp (2 * t) := Real.exp_pos _
    have hdiv : μ.real minusSet ≤ Real.exp t / Real.exp (2 * t) := by
      rw [le_div_iff₀ hpos]
      simpa [mul_comm] using htmp
    have hratio : Real.exp t / Real.exp (2 * t) = Real.exp (-t) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rwa [hratio] at hdiv
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_eq : ∀ ω : Ω,
      (∑ i : Fin n, A (fun k => X k ω) i * psi ω i) = (n : ℝ) * Psi ω := by
    intro ω
    simp only [Psi]
    rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  have hsubset :
      {ω | maxInfNorm (fun i r => X i ω r) > 0 ∧
        2 * maxInfNorm (fun i r => X i ω r) * tau * t / (n : ℝ) ≤
          |(-((n : ℝ)⁻¹ * ∑ i : Fin n,
            X i ω j * (tau * max (-1) (min
              ((resid (Y i ω) (X i ω) betaStar) / tau) 1))))|}
      ⊆ plusSet ∪ minusSet := by
    intro ω hω
    rcases hω with ⟨hLpos, hineq⟩
    change L ω > 0 at hLpos
    change 2 * L ω * tau * t / (n : ℝ) ≤
      |(-((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j * (tau * psi ω i)))| at hineq
    have hsumX :
        (∑ i : Fin n, X i ω j * (tau * psi ω i)) =
          L ω * tau * (∑ i : Fin n, A (fun k => X k ω) i * psi ω i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hLne : L ω ≠ 0 := ne_of_gt hLpos
      change X i ω j * (tau * psi ω i) =
        L ω * tau * ((X i ω j / L ω) * psi ω i)
      field_simp [hLne]
    have hscore :
        (-((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j * (tau * psi ω i))) =
          -(L ω * tau * Psi ω) := by
      rw [hsumX]
      simp only [Psi]
      ring
    have hLtau_pos : 0 < L ω * tau := mul_pos hLpos htau
    have hPsi_abs : 2 * t / (n : ℝ) ≤ |Psi ω| := by
      have hineq' : L ω * tau * (2 * t / (n : ℝ)) ≤ L ω * tau * |Psi ω| := by
        calc
          L ω * tau * (2 * t / (n : ℝ)) = 2 * L ω * tau * t / (n : ℝ) := by ring
          _ ≤ |(-((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j * (tau * psi ω i)))| := hineq
          _ = |(-(L ω * tau * Psi ω))| := by rw [hscore]
          _ = L ω * tau * |Psi ω| := by
            rw [abs_neg, abs_mul, abs_of_pos hLtau_pos]
      have hineq'' : (2 * t / (n : ℝ)) * (L ω * tau) ≤ |Psi ω| * (L ω * tau) := by
        rw [mul_comm (2 * t / (n : ℝ)) (L ω * tau), mul_comm |Psi ω| (L ω * tau)]
        exact hineq'
      exact (mul_le_mul_iff_left₀ hLtau_pos).mp hineq''
    by_cases hPsi_nonneg : 0 ≤ Psi ω
    · left
      have hPsi_ge : 2 * t / (n : ℝ) ≤ Psi ω := by
        simpa only [abs_of_nonneg hPsi_nonneg] using hPsi_abs
      have hmul : 2 * t ≤ (n : ℝ) * Psi ω := by
        have h := (div_le_iff₀ hnpos).mp hPsi_ge
        simpa only [mul_comm] using h
      change Real.exp (2 * t) ≤ Real.exp
        (∑ i : Fin n, A (fun k => X k ω) i * psi ω i)
      apply Real.exp_le_exp.mpr
      rw [hsum_eq ω]
      exact hmul
    · right
      have hPsi_neg : Psi ω < 0 := lt_of_not_ge hPsi_nonneg
      have hPsi_ge : 2 * t / (n : ℝ) ≤ -Psi ω := by
        simpa only [abs_of_neg hPsi_neg] using hPsi_abs
      have hmul : 2 * t ≤ (n : ℝ) * (-Psi ω) := by
        have h := (div_le_iff₀ hnpos).mp hPsi_ge
        simpa only [mul_comm] using h
      have hsumNeg :
          (∑ i : Fin n, (-(A (fun k => X k ω) i)) * psi ω i) =
            -(∑ i : Fin n, A (fun k => X k ω) i * psi ω i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      change Real.exp (2 * t) ≤ Real.exp
        (∑ i : Fin n, (-(A (fun k => X k ω) i)) * psi ω i)
      apply Real.exp_le_exp.mpr
      rw [hsumNeg, hsum_eq ω]
      nlinarith
  calc
    μ.real {ω | maxInfNorm (fun i r => X i ω r) > 0 ∧
      2 * maxInfNorm (fun i r => X i ω r) * tau * t / (n : ℝ) ≤
        |(-((n : ℝ)⁻¹ * ∑ i : Fin n,
          X i ω j * (tau * max (-1) (min
            ((resid (Y i ω) (X i ω) betaStar) / tau) 1))))|}
        ≤ μ.real (plusSet ∪ minusSet) := MeasureTheory.measureReal_mono hsubset
    _ ≤ μ.real plusSet + μ.real minusSet := MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.exp (-t) + Real.exp (-t) := add_le_add hplus_bound hminus_bound
    _ = 2 * Real.exp (-t) := by ring
  /- @proof-region region.target-node.session.7dd6d3f4c94bc966 end -/

end Statlib.Imported

