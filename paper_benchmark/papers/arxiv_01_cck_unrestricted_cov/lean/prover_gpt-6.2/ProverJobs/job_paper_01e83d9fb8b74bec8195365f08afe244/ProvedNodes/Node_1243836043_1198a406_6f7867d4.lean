import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base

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
theorem scalar_pair_fourier_smoothing_1198a406 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U V : Ω → ℝ) (a b : ℝ) (hU : Measurable U) (hV : Measurable V)
    (hFourier : ∀ s t : ℝ, |s| ≤ 1 → |t| ≤ 1 →
      ‖∫ ω : Ω, Complex.exp (Complex.I * Complex.ofReal (s * U ω + t * V ω)) ∂P‖ ≤
        Real.exp (-a * s ^ (2 : ℕ)) * Real.exp (-b * t ^ (2 : ℕ))),
    let J (q : ℝ) : ℝ :=
      ∫ x in Set.Icc (-1 : ℝ) 1, Real.exp (-q * x ^ (2 : ℕ)) ∂volume
    P.real {ω : Ω | |U ω| ≤ 1 ∧ |V ω| ≤ 1} ≤ 16 * J a * J b := by
  /- @proof-region region.target-node.session.60ef802d4288adea begin -/
  intro Ω _ P _ U V a b hU hV hFourier J
  let I := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let μ : Measure ℝ := volume.restrict I
  have hI : MeasurableSet I := measurableSet_Icc
  letI : IsProbabilityMeasure μ := ⟨by
    norm_num [μ, I, Real.volume_Icc]⟩
  let E : ℝ → ℂ := fun v => Complex.exp ((v : ℂ) * Complex.I)
  have hEc : Continuous E := by dsimp [E]; fun_prop
  have hEn : ∀ v, ‖E v‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hEa (v w : ℝ) : E (v + w) = E v * E w := by
    simp only [E, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hEs (v : ℝ) : E (-v) = (starRingEnd ℂ) (E v) := by
    rw [← Complex.exp_conj]
    simp [E]
  have hEint (v : ℝ) : Integrable (fun x : ℝ => E (x * v)) μ :=
    Integrable.of_bound (hEc.measurable.comp (show Measurable (fun x : ℝ => x * v) by fun_prop)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (hEn (x * v)).le)
  let H (v : ℝ) : ℂ := ∫ x, E (x * v) ∂μ
  let K (v : ℝ) : ℝ := Complex.normSq (H v)
  have hKnon (v : ℝ) : 0 ≤ K v := Complex.normSq_nonneg _
  have hKlow (v : ℝ) (hv : |v| ≤ 1) : 1 / 4 ≤ K v := by
    have hRe : (1 / 2 : ℝ) ≤ (H v).re := by
      rw [show (H v).re = ∫ x, (E (x * v)).re ∂μ from
        (integral_re (hEint v)).symm]
      calc
        (1 / 2 : ℝ) = ∫ _ : ℝ, (1 / 2 : ℝ) ∂μ := by simp [integral_const, measureReal_def]
        _ ≤ _ := by
          apply integral_mono_ae (integrable_const _) (hEint v).re
          filter_upwards [ae_restrict_mem (μ := volume) hI] with x hx
          have hx' : |x| ≤ 1 / 2 := abs_le.mpr (by
            simpa [I, neg_div] using hx)
          have hxv : |x * v| ≤ 1 / 2 := by
            rw [abs_mul]
            nlinarith [mul_le_mul hx' hv (abs_nonneg v) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hh := Real.one_sub_sq_div_two_le_cos (x := x * v)
          change (1 / 2 : ℝ) ≤ (Complex.exp (↑(x * v) * Complex.I)).re
          rw [Complex.exp_ofReal_mul_I_re]
          have hsq : (x * v) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            rw [← sq_abs (x * v)]
            nlinarith [mul_self_le_mul_self (abs_nonneg (x * v)) hxv]
          linarith
    have hnorm : (1 / 2 : ℝ) ≤ ‖H v‖ := hRe.trans (Complex.re_le_norm _)
    change 1 / 4 ≤ Complex.normSq (H v)
    rw [← Complex.sq_norm]
    nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) hnorm]
  let ν : Measure (ℝ × ℝ) := μ.prod μ
  let D (p : ℝ × ℝ) : ℝ := p.1 - p.2
  have hDm : Measurable D := by dsimp [D]; fun_prop
  have hKId (v : ℝ) : (K v : ℂ) = ∫ p, E (D p * v) ∂ν := by
    calc
      (K v : ℂ) = H v * (starRingEnd ℂ) (H v) := (Complex.mul_conj _).symm
      _ = ∫ p : ℝ × ℝ, E (p.1 * v) * (starRingEnd ℂ) (E (p.2 * v)) ∂ν := by
        rw [show ν = μ.prod μ from rfl,
          integral_prod_mul (fun x : ℝ => E (x * v)) (fun y : ℝ => (starRingEnd ℂ) (E (y * v))),
          integral_conj]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with p
        rw [← hEs, ← hEa]
        congr 1
        dsimp [D]
        ring
  let τ := ν.prod ν
  let F (ω : Ω) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
    E (D p.1 * U ω + D p.2 * V ω)
  have hFm : Measurable (fun z : Ω × ((ℝ × ℝ) × (ℝ × ℝ)) => F z.1 z.2) := by
    dsimp [F]
    exact hEc.measurable.comp (by fun_prop)
  have hFi : Integrable (fun z : Ω × ((ℝ × ℝ) × (ℝ × ℝ)) => F z.1 z.2) (P.prod τ) :=
    Integrable.of_bound hFm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => (hEn _).le)
  have hFsi : Integrable (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × Ω => F z.2 z.1) (τ.prod P) := by
    apply Integrable.of_bound _ 1 (Filter.Eventually.of_forall fun z => (hEn _).le)
    dsimp [F]
    exact (hEc.measurable.comp (by fun_prop)).aestronglyMeasurable
  have hFK (ω : Ω) : (∫ p, F ω p ∂τ) = ((K (U ω) * K (V ω) : ℝ) : ℂ) := by
    change (∫ p, E (D p.1 * U ω + D p.2 * V ω) ∂ν.prod ν) = _
    simp only [hEa, Complex.ofReal_mul, hKId]
    exact integral_prod_mul (fun p => E (D p * U ω)) (fun p => E (D p * V ω))
  have hKi : Integrable (fun ω => K (U ω) * K (V ω)) P := by
    simpa only [hFK, Complex.ofReal_re] using hFi.integral_prod_left.re
  let C (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ := ∫ ω, F ω p ∂P
  have hCi : Integrable C τ := hFsi.integral_prod_left
  have hSwap : (∫ p, C p ∂τ) = Complex.ofReal (∫ ω, K (U ω) * K (V ω) ∂P) := by
    calc
      (∫ p, C p ∂τ) = ∫ z : ((ℝ × ℝ) × (ℝ × ℝ)) × Ω, F z.2 z.1 ∂τ.prod P :=
        (integral_prod _ hFsi).symm
      _ = ∫ z : Ω × ((ℝ × ℝ) × (ℝ × ℝ)), F z.1 z.2 ∂P.prod τ :=
        integral_prod_swap (μ := P) (ν := τ) (fun z => F z.1 z.2)
      _ = (∫ ω, ∫ p, F ω p ∂τ ∂P) := integral_prod _ hFi
      _ = _ := by simpa only [hFK] using (integral_ofReal (𝕜 := ℂ) (μ := P)
        (f := fun ω => K (U ω) * K (V ω)))
  have hKbound : (∫ ω, K (U ω) * K (V ω) ∂P) ≤ ∫ p, ‖C p‖ ∂τ := by
    calc
      _ = ‖∫ p, C p ∂τ‖ := by
        rw [hSwap, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        exact integral_nonneg (fun ω => mul_nonneg (hKnon _) (hKnon _))
      _ ≤ _ := norm_integral_le_integral_norm C
  let B : Set Ω := {ω | |U ω| ≤ 1 ∧ |V ω| ≤ 1}
  have hB : MeasurableSet B := by
    change MeasurableSet ({ω | |U ω| ≤ 1} ∩ {ω | |V ω| ≤ 1})
    exact (measurableSet_le hU.abs measurable_const).inter (measurableSet_le hV.abs measurable_const)
  have hBox : P.real B ≤ 16 * (∫ ω, K (U ω) * K (V ω) ∂P) := by
    rw [← integral_const_mul]
    rw [show P.real B = ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω ∂P by
      rw [integral_indicator_const 1 hB]; simp]
    apply integral_mono_ae ((integrable_const (μ := P) (1 : ℝ)).indicator hB) (hKi.const_mul 16)
    filter_upwards with ω
    by_cases hw : ω ∈ B
    · change |U ω| ≤ 1 ∧ |V ω| ≤ 1 at hw
      rw [Set.indicator_of_mem (show ω ∈ B from hw)]
      have h := mul_le_mul (hKlow _ hw.1) (hKlow _ hw.2) (by norm_num) (hKnon _)
      linarith
    · rw [Set.indicator_of_notMem hw]
      exact mul_nonneg (by norm_num) (mul_nonneg (hKnon _) (hKnon _))
  have hDiff {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : |x - y| ≤ 1 := by
    change (-1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2 at hx
    change (-1 / 2 : ℝ) ≤ y ∧ y ≤ 1 / 2 at hy
    exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hDae : ∀ᵐ p ∂ν, |D p| ≤ 1 := by
    have hprod : ∀ᵐ p ∂ν, p ∈ I ×ˢ I := by
      change ∀ᵐ p ∂μ.prod μ, p ∈ I ×ˢ I
      apply (Measure.ae_prod_mem_iff_ae_ae_mem (hI.prod hI)).mpr
      filter_upwards [ae_restrict_mem (μ := volume) hI] with x hx
      filter_upwards [ae_restrict_mem (μ := volume) hI] with y hy
      exact ⟨hx, hy⟩
    filter_upwards [hprod] with p hp
    exact hDiff hp.1 hp.2
  let g (q x : ℝ) : ℝ := Real.exp (-q * x ^ 2)
  have hg (q : ℝ) : Continuous (g q) := by dsimp [g]; fun_prop
  have hg0 (q x : ℝ) : 0 ≤ g q x := (Real.exp_pos _).le
  have hJ0 (q : ℝ) : 0 ≤ J q := integral_nonneg (hg0 q)
  have hSection (q y : ℝ) (hy : y ∈ I) : (∫ x, g q (x - y) ∂μ) ≤ J q := by
    let T := Set.Icc (y - 1) (y + 1)
    have hT : MeasurableSet T := measurableSet_Icc
    have hsub : I ⊆ T := by
      intro x hx
      obtain ⟨hl, hu⟩ := abs_le.mp (hDiff hx hy)
      exact ⟨by linarith, by linarith⟩
    have hTInt : IntegrableOn (fun x => g q (x - y)) T volume :=
      ContinuousOn.integrableOn_compact isCompact_Icc (show Continuous (fun x => g q (x - y)) by fun_prop).continuousOn
    have hInd (x : ℝ) : T.indicator (fun x => g q (x - y)) x =
        (Set.Icc (-1 : ℝ) 1).indicator (g q) (x - y) := by
      have he : x ∈ T ↔ x - y ∈ Set.Icc (-1 : ℝ) 1 := by
        change (y - 1 ≤ x ∧ x ≤ y + 1) ↔ (-1 ≤ x - y ∧ x - y ≤ 1)
        constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hx : x ∈ T
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (he.mp hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (he.mpr h))]
    calc
      (∫ x, g q (x - y) ∂μ) ≤ ∫ x in T, g q (x - y) ∂volume :=
        setIntegral_mono_set hTInt (Filter.Eventually.of_forall fun x => hg0 q (x - y))
          (Filter.Eventually.of_forall hsub)
      _ = ∫ x, (Set.Icc (-1 : ℝ) 1).indicator (g q) (x - y) ∂volume := by
        rw [← integral_indicator hT]
        simp only [hInd]
      _ = J q := by
        rw [integral_sub_right_eq_self, integral_indicator measurableSet_Icc]
  have hgInt (q : ℝ) : Integrable (fun p => g q (D p)) ν := by
    apply Integrable.of_bound ((hg q).measurable.comp hDm).aestronglyMeasurable (Real.exp |q|)
    filter_upwards [hDae] with p hp
    change ‖g q (D p)‖ ≤ Real.exp |q|
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 q (D p))]
    change Real.exp (-q * D p ^ 2) ≤ Real.exp |q|
    apply Real.exp_le_exp.mpr
    have hp2 : D p ^ 2 ≤ 1 := by
      rw [← sq_abs (D p)]
      nlinarith [mul_self_le_mul_self (abs_nonneg (D p)) hp]
    calc
      -q * D p ^ 2 ≤ |q| * D p ^ 2 := mul_le_mul_of_nonneg_right (neg_le_abs q) (sq_nonneg _)
      _ ≤ |q| := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp2 (abs_nonneg q)
  have hPair (q : ℝ) : (∫ p, g q (D p) ∂ν) ≤ J q := by
    have hi : Integrable (fun p : ℝ × ℝ => g q (p.1 - p.2)) (μ.prod μ) := hgInt q
    calc
      (∫ p, g q (D p) ∂ν) = ∫ y, ∫ x, g q (x - y) ∂μ ∂μ := integral_prod_symm _ hi
      _ ≤ ∫ _ : ℝ, J q ∂μ := by
        apply integral_mono_ae hi.integral_prod_right (integrable_const _)
        filter_upwards [ae_restrict_mem (μ := volume) hI] with y hy
        exact hSection q y hy
      _ = J q := by simp [integral_const, measureReal_def]
  let S : Set (ℝ × ℝ) := {p | |D p| ≤ 1}
  have hS : MeasurableSet S := measurableSet_le hDm.abs measurable_const
  have hτS : ∀ᵐ p ∂τ, p ∈ S ×ˢ S := by
    change ∀ᵐ p ∂ν.prod ν, p ∈ S ×ˢ S
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hS.prod hS)).mpr
    filter_upwards [hDae] with x hx
    filter_upwards [hDae] with y hy
    exact ⟨hx, hy⟩
  have hCbound : (∫ p, ‖C p‖ ∂τ) ≤ J a * J b := by
    calc
      (∫ p, ‖C p‖ ∂τ) ≤ ∫ p, g a (D p.1) * g b (D p.2) ∂τ := by
        apply integral_mono_ae hCi.norm ((hgInt a).mul_prod (hgInt b))
        filter_upwards [hτS] with p hp
        simpa only [C, F, E, g, mul_comm Complex.I] using hFourier (D p.1) (D p.2) hp.1 hp.2
      _ = (∫ p, g a (D p) ∂ν) * (∫ p, g b (D p) ∂ν) :=
        integral_prod_mul (fun p => g a (D p)) (fun p => g b (D p))
      _ ≤ J a * J b :=
        mul_le_mul (hPair a) (hPair b) (integral_nonneg fun p => hg0 b (D p)) (hJ0 a)
  change P.real B ≤ 16 * J a * J b
  rw [mul_assoc]
  exact hBox.trans (mul_le_mul_of_nonneg_left (hKbound.trans hCbound) (by norm_num))
  /- @proof-region region.target-node.session.60ef802d4288adea end -/

end Statlib.Imported

