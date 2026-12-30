import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base

namespace PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41
open Efficiency41

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41

set_option autoImplicit false in
theorem histogram_count_fluctuation_f3b6aeb8 : ∀ {X : Type*} [MeasurableSpace X] (P0 : Measure X)
    (part : PositivePartition P0) (Q : ProbabilityMeasure X) (n : ℕ),
    let mu : Measure (Fin n → X) :=
      Measure.pi (fun _ : Fin n => (Q : Measure X))
    let p : Fin part.size → ℝ :=
      fun j => (Q : Measure X).real (part.label ⁻¹' {j})
    let F : (Fin n → X) → ℝ := fun x =>
      ∑ j : Fin part.size, |(Efficiency41.counts part x j : ℝ) - (n : ℝ) * p j|
    (∀ x : Fin n → X, 0 ≤ F x) ∧ Measurable F ∧ Integrable F mu ∧
      (∫ x, F x ∂mu) ≤ (part.size : ℝ) * Real.sqrt (n : ℝ) := by
  /- @proof-region region.target-node.session.d2c5ddcbfd7f7222 begin -/
  classical
  intro X _ P0 part Q n mu p F
  let q : Measure X := Q
  haveI : IsProbabilityMeasure mu := by
    dsimp [mu]
    infer_instance
  have bounded (f : (Fin n → X) → ℝ) (hf : Measurable f) (C : ℝ)
      (hb : ∀ x, |f x| ≤ C) : Integrable f mu :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)
  let D (j : Fin part.size) (x : Fin n → X) : ℝ :=
    (Efficiency41.counts part x j : ℝ) - (n : ℝ) * p j
  have hcell (j : Fin part.size) : Measurable (fun x => |D j x|) ∧
      Integrable (fun x => |D j x|) mu ∧ (∫ x, |D j x| ∂mu) ≤ Real.sqrt (n : ℝ) := by
    let B : Set X := part.label ⁻¹' {j}
    have hB : MeasurableSet B := part.measurable_label (measurableSet_singleton j)
    let A (i : Fin n) : Set (Fin n → X) := (fun x => x i) ⁻¹' B
    have hA (i : Fin n) : MeasurableSet (A i) := measurable_pi_apply i hB
    let Y (i : Fin n) : (Fin n → X) → ℝ := (A i).indicator (fun _ => 1)
    have hY (i : Fin n) : Measurable (Y i) := measurable_const.indicator (hA i)
    have hYval (i : Fin n) (x : Fin n → X) : Y i x = 0 ∨ Y i x = 1 := by
      by_cases hx : x ∈ A i <;> simp [Y, Set.indicator, hx]
    have hcount (x : Fin n → X) : (Efficiency41.counts part x j : ℝ) = ∑ i, Y i x := by
      unfold Efficiency41.counts
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      have hx : x ∈ A i ↔ part.label (x i) = j := Iff.rfl
      by_cases h : x ∈ A i
      · simp [Y, Set.indicator, h, hx.mp h]
      · have hh : part.label (x i) ≠ j := fun he => h (hx.mpr he)
        simp [Y, Set.indicator, h, hh]
    let Z (i : Fin n) (x : Fin n → X) : ℝ := Y i x - p j
    have hZ (i : Fin n) : Measurable (Z i) := (hY i).sub measurable_const
    have hD (x : Fin n → X) : D j x = ∑ i, Z i x := by
      simp [D, hcount, Z, Finset.sum_sub_distrib]
    have hmD : Measurable (D j) := by
      simp_rw [show D j = (fun x => ∑ i, Z i x) from funext hD]
      fun_prop
    have hp0 : 0 ≤ p j := ENNReal.toReal_nonneg
    have hp1 : p j ≤ 1 := by
      change (q B).toReal ≤ 1
      have h : q B ≤ 1 := calc
        q B ≤ q Set.univ := measure_mono (Set.subset_univ B)
        _ = 1 := measure_univ
      simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) h
    have hbZ (i : Fin n) (x : Fin n → X) : |Z i x| ≤ 1 := by
      rw [abs_le]
      rcases hYval i x with hi | hi <;> dsimp [Z] <;> rw [hi] <;> constructor <;> linarith
    have hbD (x : Fin n → X) : |D j x| ≤ (n : ℝ) := by
      rw [hD x]
      calc
        |∑ i, Z i x| ≤ ∑ i, |Z i x| := by exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hbZ i x
        _ = (n : ℝ) := by simp
    let C (i k : Fin n) : Set X := if i = k then B else Set.univ
    have hrect (i : Fin n) : A i = Set.univ.pi (C i) := by
      ext x
      rw [Set.mem_univ_pi]
      change x i ∈ B ↔ ∀ k, x k ∈ C i k
      constructor
      · intro hx k
        by_cases h : i = k
        · subst k
          simpa [C] using hx
        · simp [C, h]
      · intro h
        simpa [C] using h i
    have hprod (i : Fin n) : (∏ k, q (C i k)) = q B := by
      have hq (k : Fin n) : q (C i k) = if i = k then q B else 1 := by
        by_cases h : i = k <;> simp [C, h]
      simp only [hq, Finset.prod_ite_eq, Finset.mem_univ, if_true]
    have hsingle (i : Fin n) : mu (A i) = q B := by
      rw [hrect, show mu = Measure.pi (fun _ : Fin n => q) from rfl, Measure.pi_pi]
      exact hprod i
    have hpair (i l : Fin n) (hil : i ≠ l) : mu (A i ∩ A l) = q B * q B := by
      have he : A i ∩ A l = Set.univ.pi (fun k => C i k ∩ C l k) := by
        rw [hrect i, hrect l]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_univ_pi]
        exact ⟨fun ⟨hi, hl⟩ k => ⟨hi k, hl k⟩, fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩⟩
      rw [he, show mu = Measure.pi (fun _ : Fin n => q) from rfl, Measure.pi_pi]
      have hf (k : Fin n) : q (C i k ∩ C l k) = q (C i k) * q (C l k) := by
        by_cases hi : i = k
        · have hl : l ≠ k := fun h => hil (hi.trans h.symm)
          simp [C, hi, hl]
        · simp [C, hi]
      simp only [hf, Finset.prod_mul_distrib, hprod]
    have hind (S : Set (Fin n → X)) (hS : MeasurableSet S) :
        (∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂mu) = mu.real S := by
      rw [integral_indicator hS, setIntegral_const]
      simp
    have hmean (i : Fin n) : (∫ x, Y i x ∂mu) = p j := by
      change (∫ x, (A i).indicator (fun _ => (1 : ℝ)) x ∂mu) = _
      rw [hind _ (hA i), Measure.real_def, hsingle]
      rfl
    have hYY (i l : Fin n) (hil : i ≠ l) : (∫ x, Y i x * Y l x ∂mu) = p j * p j := by
      have he (x : Fin n → X) : Y i x * Y l x = (A i ∩ A l).indicator (fun _ => (1 : ℝ)) x := by
        by_cases hi : x ∈ A i <;> by_cases hl : x ∈ A l <;> simp [Y, hi, hl]
      simp_rw [he]
      rw [hind _ ((hA i).inter (hA l)), Measure.real_def, hpair _ _ hil, ENNReal.toReal_mul]
      rfl
    have hiY (i : Fin n) : Integrable (Y i) mu := by
      apply bounded _ (hY i) 1
      intro x
      rcases hYval i x with h | h <;> simp [h]
    have hiYY (i l : Fin n) : Integrable (fun x => Y i x * Y l x) mu := by
      apply bounded _ ((hY i).mul (hY l)) 1
      intro x
      rcases hYval i x with hi | hi <;> rcases hYval l x with hl | hl <;> simp [hi, hl]
    have hYYdiag (i : Fin n) : (∫ x, Y i x * Y i x ∂mu) = p j := by
      have h (x : Fin n → X) : Y i x * Y i x = Y i x := by
        rcases hYval i x with hx | hx <;> simp [hx]
      simp_rw [h]
      exact hmean i
    have hiconst (c : ℝ) : (∫ _x, c ∂mu) = c := by
      rw [integral_const, measureReal_univ_eq_one, one_smul]
    have hZZ (i l : Fin n) : (∫ x, Z i x * Z l x ∂mu) =
        if i = l then p j - p j * p j else 0 := by
      have he (x : Fin n → X) : Z i x * Z l x =
          Y i x * Y l x - p j * Y i x - p j * Y l x + p j * p j := by
        dsimp [Z]
        ring
      simp_rw [he]
      have ha (a : Fin n) : Integrable (fun x => p j * Y a x) mu :=
        (hiY a).const_mul _
      have hsub₁ : Integrable (fun x => Y i x * Y l x - p j * Y i x) mu :=
        (hiYY i l).sub (ha i)
      have hsub₂ : Integrable (fun x => Y i x * Y l x - p j * Y i x - p j * Y l x) mu :=
        hsub₁.sub (ha l)
      rw [integral_add hsub₂ (integrable_const (p j * p j)),
        integral_sub hsub₁ (ha l), integral_sub (hiYY i l) (ha i)]
      simp only [integral_const_mul, hmean, hiconst]
      by_cases h : i = l
      · subst l
        rw [if_pos rfl, hYYdiag]
        ring
      · rw [if_neg h, hYY _ _ h]
        ring
    have hiZZ (i l : Fin n) : Integrable (fun x => Z i x * Z l x) mu := by
      apply bounded _ ((hZ i).mul (hZ l)) 1
      intro x
      rw [abs_mul]
      simpa using mul_le_mul (hbZ i x) (hbZ l x) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hvar : (∫ x, (D j x)^2 ∂mu) = (n : ℝ) * (p j - p j * p j) := by
      have he (x : Fin n → X) : (D j x)^2 = ∑ i, ∑ l, Z i x * Z l x := by
        rw [hD, pow_two, Finset.sum_mul]
        simp only [Finset.mul_sum]
      have hinner (i : Fin n) : (∫ x, ∑ l, Z i x * Z l x ∂mu) = p j - p j * p j := by
        rw [integral_finset_sum _ (fun l _ => hiZZ i l)]
        simp only [hZZ, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp_rw [he]
      rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun l _ => hiZZ i l))]
      simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hvar_le : (∫ x, (D j x)^2 ∂mu) ≤ (n : ℝ) := by
      rw [hvar]
      calc
        _ ≤ (n : ℝ) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith only [hp1, sq_nonneg (p j)]
        _ = _ := mul_one _
    have hiabs : Integrable (fun x => |D j x|) mu :=
      bounded _ hmD.abs n (fun x => by simpa using hbD x)
    have hisq : Integrable (fun x => (D j x)^2) mu := by
      apply bounded _ (hmD.pow_const 2) ((n : ℝ)^2)
      intro x
      rw [abs_pow, pow_two, pow_two]
      exact mul_le_mul (hbD x) (hbD x) (abs_nonneg _) (by positivity)
    refine ⟨hmD.abs, hiabs, ?_⟩
    let m : ℝ := ∫ x, |D j x| ∂mu
    have hm : 0 ≤ m := integral_nonneg (fun x => abs_nonneg (D j x))
    have hineq : 2 * m * m ≤ (∫ x, (D j x)^2 ∂mu) + m^2 := by
      have hb : Integrable (fun x => (D j x)^2 + m^2) mu := hisq.add (integrable_const _)
      have h := integral_mono (hiabs.const_mul (2 * m)) hb
        (show (fun x => 2 * m * |D j x|) ≤ (fun x => (D j x)^2 + m^2) from by
          intro x
          have hsq := sq_nonneg (|D j x| - m)
          have he := sq_abs (D j x)
          nlinarith only [hsq, he])
      rw [integral_const_mul, integral_add hisq (integrable_const _), hiconst] at h
      exact h
    have hmsq : m^2 ≤ (n : ℝ) := by nlinarith only [hineq, hvar_le]
    calc
      m = Real.sqrt (m^2) := (Real.sqrt_sq hm).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hmsq
  refine ⟨fun x => Finset.sum_nonneg (fun j _ => abs_nonneg (D j x)), ?_, ?_, ?_⟩
  · change Measurable (fun x => ∑ j, |D j x|)
    exact Finset.measurable_sum _ (fun j _ => (hcell j).1)
  · exact integrable_finset_sum _ (fun j _ => (hcell j).2.1)
  · change (∫ x, ∑ j, |D j x| ∂mu) ≤ _
    rw [integral_finset_sum _ (fun j _ => (hcell j).2.1)]
    calc
      _ ≤ ∑ _j : Fin part.size, Real.sqrt (n : ℝ) :=
        Finset.sum_le_sum (fun j _ => (hcell j).2.2)
      _ = _ := by simp
  /- @proof-region region.target-node.session.d2c5ddcbfd7f7222 end -/

end Statlib.Imported

