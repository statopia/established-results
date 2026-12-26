import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base

namespace PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix
open LogisticMatrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix

set_option autoImplicit false in
theorem logistic_threshold_mixture_975f9e1c : ∀ (d m ell : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hell : 1 ≤ ell)
    (u : Matrix (Fin m) (Fin d) ℝ) (a : Fin m → ℝ) (h : ℝ) (hh : 0 < h)
    (fallback : ((Fin m → ℝ) × ℝ) → Fin m → ℝ),
    let dot : Fin m → Support d → ℝ := fun j x =>
      ∑ q : Fin d, u j q * EuclideanSpace.equiv (Fin d) ℝ x q
    let F : Support d → ℝ → ℝ := fun x s =>
      (1 + ∑ j : Fin m, Real.exp ((dot j x - a j - s) / h))⁻¹
    let P : Measure ((Fin m → ℝ) × ℝ) :=
      (Measure.pi (fun _ : Fin m => expMeasure 1)).prod (gammaMeasure (ell : ℝ) 1)
    let c : ((Fin m → ℝ) × ℝ) → Fin m → ℝ := fun z j =>
      if 0 < z.2 ∧ (∀ i : Fin m, 0 < z.1 i) then
        a j + h * Real.log (z.1 j / z.2)
      else fallback z j
    ∀ (x : Support d) (s : ℝ),
      F x s ^ ell = P.real {z : (Fin m → ℝ) × ℝ | ∀ j : Fin m, dot j x ≤ c z j + s} := by
  /- @proof-region region.target-node.session.17ee5a553f1c9d09 begin -/
  classical
  intro d m ell hd hm hell u a h hh fallback dot F P c x s
  let μ : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => expMeasure 1)
  let ν : Measure ℝ := gammaMeasure (ell : ℝ) 1
  have hshape : (0 : ℝ) < (ell : ℝ) := by exact_mod_cast hell
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure hshape (by norm_num)
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let w : Fin m → ℝ := fun j => Real.exp ((dot j x - a j - s) / h)
  let B : ℝ := ∑ j, w j
  have hw (j : Fin m) : 0 < w j := Real.exp_pos _
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => (hw j).le)
  let E : Set ((Fin m → ℝ) × ℝ) := {z | ∀ j, z.2 * w j ≤ z.1 j}
  have hloc (z : (Fin m → ℝ) × ℝ) (ht : 0 < z.2) (hp : ∀ i, 0 < z.1 i) :
      (∀ j, dot j x ≤ c z j + s) ↔ z ∈ E := by
    change (∀ j, dot j x ≤ c z j + s) ↔ ∀ j, z.2 * w j ≤ z.1 j
    have hj (j : Fin m) : dot j x ≤ c z j + s ↔ z.2 * w j ≤ z.1 j := by
      have hc : c z j = a j + h * Real.log (z.1 j / z.2) := by
        dsimp only [c]
        rw [if_pos ⟨ht, hp⟩]
      rw [hc]
      calc
        _ ↔ (dot j x - a j - s) / h ≤ Real.log (z.1 j / z.2) := by
          rw [div_le_iff₀ hh]
          constructor <;> intro H <;> linarith
        _ ↔ w j ≤ z.1 j / z.2 := Real.le_log_iff_exp_le (div_pos (hp j) ht)
        _ ↔ _ := by rw [le_div_iff₀ ht, mul_comm]
    exact forall_congr' hj
  have hME : MeasurableSet E := by
    have heq : E = ⋂ j : Fin m, {z : (Fin m → ℝ) × ℝ | z.2 * w j ≤ z.1 j} := by
      ext z
      simp [E]
    rw [heq]
    apply MeasurableSet.iInter
    intro j
    have h1 : Measurable (fun z : (Fin m → ℝ) × ℝ => z.2 * w j) := by fun_prop
    have h2 : Measurable (fun z : (Fin m → ℝ) × ℝ => z.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    measurability
  have hexp_tail_real (t : ℝ) (ht : 0 ≤ t) : (expMeasure 1).real (Set.Ioi t) = Real.exp (-t) := by
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one,
      ← cdf_eq_real, cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1), if_pos ht]
    simp
  have hξ : ∀ᵐ t ∂expMeasure 1, 0 < t := by
    rw [ae_iff]
    have heq : {t : ℝ | ¬ 0 < t} = Set.Iic 0 := by ext t; simp
    rw [heq, ← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) (Set.Iic 0))]
    change ENNReal.ofReal ((expMeasure 1).real (Set.Iic 0)) = 0
    rw [← cdf_eq_real, cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1)]
    simp
  have hμ : ∀ᵐ p ∂μ, ∀ j, 0 < p j := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval (fun _ : Fin m => expMeasure 1) j).quasiMeasurePreserving.ae hξ
  have hn (t : ℝ) : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ t := by
    rw [ae_iff]
    simpa using (NoAtoms.measure_singleton (μ := (volume : Measure ℝ)) t)
  have hν : ∀ᵐ t ∂ν, 0 < t := by
    rw [ae_iff]
    have heq : {t : ℝ | ¬ 0 < t} = Set.Iic 0 := by ext t; simp
    rw [heq]
    change ((volume : Measure ℝ).withDensity (gammaPDF (ell : ℝ) 1)) (Set.Iic 0) = 0
    rw [withDensity_apply _ measurableSet_Iic, ← lintegral_zero]
    apply lintegral_congr_ae
    have hne : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Iic 0), t ≠ 0 :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le (hn 0)
    filter_upwards [hne, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Iic] with t ht hmem
    exact gammaPDF_of_neg (lt_of_le_of_ne (Set.mem_Iic.mp hmem) ht)
  have hP : P.real {z : (Fin m → ℝ) × ℝ | ∀ j, dot j x ≤ c z j + s} = (μ.prod ν).real E := by
    change (μ.prod ν).real _ = (μ.prod ν).real E
    apply measureReal_congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ, Measure.quasiMeasurePreserving_snd.ae hν] with z hz ht
    exact propext (hloc z ht hz)
  have hexp_tail (t : ℝ) (ht : 0 ≤ t) : expMeasure 1 (Set.Ici t) = ENNReal.ofReal (Real.exp (-t)) := by
    have habs : expMeasure 1 ≪ (volume : Measure ℝ) := by
      unfold expMeasure
      apply withDensity_absolutelyContinuous
    have heq : Set.Ici t =ᶠ[ae (expMeasure 1)] Set.Ioi t := by
      filter_upwards [habs.ae_le (hn t)] with y hy
      exact propext (show t ≤ y ↔ t < y from ⟨fun H => lt_of_le_of_ne H (Ne.symm hy), le_of_lt⟩)
    rw [measure_congr heq, ← hexp_tail_real t ht, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hslice (t : ℝ) (ht : 0 < t) :
      μ ((fun p => (p, t)) ⁻¹' E) = ENNReal.ofReal (Real.exp (-(t * B))) := by
    have heq : ((fun p => (p, t)) ⁻¹' E) = Set.univ.pi (fun j => Set.Ici (t * w j)) := by
      ext p
      rw [Set.mem_univ_pi]
      rfl
    rw [heq, Measure.pi_pi]
    simp only [hexp_tail _ (mul_nonneg ht.le (hw _).le)]
    have hsum : -(t * B) = ∑ j, -(t * w j) := by simp [B, Finset.mul_sum]
    rw [hsum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  have hmix : (μ.prod ν).real E = (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(t * B))) ∂ν).toReal := by
    rw [measureReal_def, Measure.prod_apply_symm hME]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hν] with t ht
    exact hslice t ht
  let k : ℝ := (Real.Gamma (ell : ℝ))⁻¹
  let g : ℝ → ℝ := fun t => k * (t ^ ((ell : ℝ) - 1) * Real.exp (-((1 + B) * t)))
  have hk : 0 < k := inv_pos.mpr (Real.Gamma_pos_of_pos hshape)
  have hgM : Measurable g := by dsimp only [g]; fun_prop
  have hgpos {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t :=
    mul_nonneg hk.le (mul_nonneg (Real.rpow_nonneg ht _) (Real.exp_pos _).le)
  have hdens : Measurable (gammaPDF (ell : ℝ) 1) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  have htest : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(t * B)))) := by fun_prop
  have hweighted :
      (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(t * B))) ∂ν) =
      ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (g t) := by
    change (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(t * B)))
      ∂(volume : Measure ℝ).withDensity (gammaPDF (ell : ℝ) 1)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens htest, ← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr_ae
    filter_upwards [hn 0] with t ht
    rcases lt_or_gt_of_ne ht with ht | ht
    · have hnt : t ∉ Set.Ioi (0 : ℝ) := not_lt.mpr ht.le
      simp [gammaPDF_of_neg ht, hnt]
    · have hmem : t ∈ Set.Ioi (0 : ℝ) := ht
      change gammaPDF (ell : ℝ) 1 t * ENNReal.ofReal (Real.exp (-(t * B))) = _
      rw [Set.indicator_of_mem hmem, gammaPDF_of_nonneg ht.le]
      simp only [Real.one_rpow, one_mul, one_div]
      change ENNReal.ofReal (k * t ^ ((ell : ℝ) - 1) * Real.exp (-t)) * _ = _
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hk.le (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le)]
      congr 1
      dsimp only [g]
      rw [show -((1 + B) * t) = -t + -(t * B) by ring, Real.exp_add]
      ring
  have hgint : (∫ t : ℝ in Set.Ioi 0, g t) = (1 + B)⁻¹ ^ ell := by
    have hr : 0 < 1 + B := by linarith
    dsimp only [g]
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hshape hr, Real.rpow_natCast, one_div]
    dsimp only [k]
    field_simp [(Real.Gamma_pos_of_pos hshape).ne']
  have hgAE : 0 ≤ᶠ[ae ((volume : Measure ℝ).restrict (Set.Ioi 0))] g := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact hgpos (le_of_lt ht)
  rw [hP, hmix, hweighted, ← integral_eq_lintegral_of_nonneg_ae hgAE hgM.aestronglyMeasurable, hgint]
  /- @proof-region region.target-node.session.17ee5a553f1c9d09 end -/

end

end Statlib.Imported

