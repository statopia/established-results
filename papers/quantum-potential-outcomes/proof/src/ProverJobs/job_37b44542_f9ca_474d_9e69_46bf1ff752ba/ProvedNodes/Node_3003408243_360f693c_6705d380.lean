import Lean
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Vocabulary
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Base
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.ProvedNodes.Node_2523873166_640ab7c1_a3174944
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.ProvedNodes.Node_846368664_08f37efb_2a02a978

namespace PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba


open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ATETrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ATETrial))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported.ATETrial

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem ate_arm_mean_tail_bound_360f693c : ∀ {S R Ω : Type*} [DecidableEq S] [DecidableEq R] [MeasurableSpace Ω]
    {arms : Finset (S × R)} {Y : R → Type*} [∀ r : R, Fintype (Y r)]
    {n : ℕ} (E : ATETrial arms Y n Ω)
    (m : ATEArm arms → ℕ) (hmPos : ∀ h : ATEArm arms, 0 < m h)
    (hmSum : (∑ h : ATEArm arms, m h) = n)
    (hcomplete : E.completeRandomization m)
    (hrandomized : E.randomizedAssignment)
    (hconsistent : E.quantumConsistency)
    (hindep : E.conditionallyIndependent)
    (g : ATEArm arms) (hg : 2 ≤ m g)
    (b : (h : ATEArm arms) → Y h.val.2 → ℝ)
    (B : ℝ) (hB : 0 < B) (hb : ∀ y : Y g.val.2, |b g y| ≤ B)
    (δ : ℝ) (hδ : 0 < δ),
    let P := E.law.toMeasure
    let a := fun i : Fin n =>
      ateWeightedMean (fun y : Y g.val.2 => P.real (E.potentialEvent i g y)) (b g)
    let aBar := atePopMean a
    P.real {ω : Ω | δ < |E.armMean m b g ω - aBar|} ≤
      18 * B ^ (2 : ℕ) / ((m g : ℝ) * δ ^ (2 : ℕ)) := by
  /- @proof-region region.target-node.session.ce5e560ae5269433 begin -/
  classical
  intro S R Ω _ _ mΩ arms Y _ n E m hmPos hmSum hcomplete hrandomized
    hconsistent hindep g hg b B hB hb δ hδ
  dsimp only
  let P := E.law.toMeasure
  let p := fun (i : Fin n) (h : ATEArm arms) (y : Y h.val.2) =>
    P.real (E.potentialEvent i h y)
  let a : Fin n → ℝ := fun i => ateWeightedMean (p i g) (b g)
  let aBar := atePopMean a
  change P.real {ω : Ω | δ < |E.armMean m b g ω - aBar|} ≤ _
  letI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure E.law.toMeasure)
  have hmn : m g ≤ n := by
    rw [← hmSum]
    exact Finset.single_le_sum (fun h _ => Nat.zero_le (m h)) (Finset.mem_univ g)
  have hn : 2 ≤ n := hg.trans hmn
  have hmR : (0 : ℝ) < m g := by exact_mod_cast hmPos g
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp_nonneg (i : Fin n) (h : ATEArm arms) (y : Y h.val.2) : 0 ≤ p i h y :=
    measureReal_nonneg
  have hp_sum (i : Fin n) (h : ATEArm arms) : ∑ y, p i h y = 1 := by
    have hcover : (⋃ y : Y h.val.2, E.potentialEvent i h y) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨E.potential i h ω, rfl⟩
    have hdis : Pairwise (Function.onFun Disjoint (E.potentialEvent i h)) := by
      intro y z hyz
      exact Set.disjoint_left.mpr (fun ω (hy : E.potential i h ω = y)
        (hz : E.potential i h ω = z) => hyz (hy.symm.trans hz))
    have hmeas (y : Y h.val.2) : MeasurableSet (E.potentialEvent i h y) := by
      change MeasurableSet (E.potential i h ⁻¹' {y})
      exact E.measurablePotential i h MeasurableSpace.measurableSet_top
    have heq := measure_iUnion (μ := P) hdis hmeas
    rw [hcover, tsum_fintype] at heq
    change ∑ y : Y h.val.2, (P (E.potentialEvent i h y)).toReal = 1
    rw [← ENNReal.toReal_sum (fun y _ => measure_ne_top P (E.potentialEvent i h y)), ← heq]
    exact probReal_univ (μ := P)
  have ha (i : Fin n) : |a i| ≤ B := by
    change |∑ y, b g y * p i g y| ≤ B
    calc
      _ ≤ ∑ y, |b g y * p i g y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, B * p i g y := by
        apply Finset.sum_le_sum
        intro y _
        rw [abs_mul, abs_of_nonneg (hp_nonneg i g y)]
        exact mul_le_mul_of_nonneg_right (hb y) (hp_nonneg i g y)
      _ = B := by rw [← Finset.mul_sum, hp_sum, mul_one]
  have haBar : |aBar| ≤ B := by
    change |(∑ i, a i) / (n : ℝ)| ≤ B
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < n)).2
    calc
      _ ≤ ∑ i, |a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum (fun i _ => ha i)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  let L : Ω → ℝ := fun ω => (∑ i ∈ assigned (E.alloc ω) g, a i) / (m g : ℝ)
  have hdesignEq : (∫ ω, (L ω - aBar)^2 ∂P) =
      (1 / (m g : ℝ) - 1 / (n : ℝ)) * atePopCov a a := by
    simpa only [if_pos rfl, ← pow_two] using
      (ate_randomization_arm_moments_08f37efb E hn m hmPos hmSum hcomplete (fun _ => a)).2 g g
  have hdesign : (∫ ω, (L ω - aBar)^2 ∂P) ≤ 8 * B^2 / (m g : ℝ) := by
    have hnc : 0 < (n : ℝ) - 1 := by linarith
    have hcov : atePopCov a a ≤ 8 * B^2 := by
      unfold atePopCov
      change (∑ i, (a i - aBar) * (a i - aBar)) / ((n : ℝ) - 1) ≤ _
      apply (div_le_iff₀ hnc).2
      calc
        _ ≤ ∑ _i : Fin n, 4 * B^2 := by
          apply Finset.sum_le_sum
          intro i _
          have hi : |a i - aBar| ≤ 2 * B := by
            linarith [abs_sub (a i) aBar, ha i, haBar]
          have hs := mul_le_mul hi hi (abs_nonneg (a i - aBar)) (by positivity : 0 ≤ 2 * B)
          rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)] at hs
          nlinarith
        _ = (n : ℝ) * (4 * B^2) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) (sq_nonneg B)]
    rw [hdesignEq, div_eq_mul_inv (8 * B^2)]
    have hfac : 0 ≤ 1 / (m g : ℝ) - 1 / (n : ℝ) := by
      have hmnR : (m g : ℝ) ≤ n := by exact_mod_cast hmn
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hmR hmnR)
    calc
      _ ≤ (1 / (m g : ℝ) - 1 / (n : ℝ)) * (8 * B^2) := mul_le_mul_of_nonneg_left hcov hfac
      _ ≤ (1 / (m g : ℝ)) * (8 * B^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [show 0 ≤ 1 / (n : ℝ) by positivity]
      _ = _ := by ring
  have hcenter (i : Fin n) (h : ATEArm arms) (hh : h = g) :
      (∑ y, p i h y * (b h y - a i)) = 0 := by
    subst h
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    change (∑ y, p i g y * b g y) - (∑ y, b g y * p i g y) = 0
    simp only [mul_comm (p i g _), sub_self]
  have hcenterSq (i : Fin n) (h : ATEArm arms) (hh : h = g) :
      (∑ y, p i h y * (b h y - a i)^2) ≤ B^2 := by
    subst h
    have hmean : (∑ y, p i g y * b g y) = a i := by
      change _ = ∑ y, b g y * p i g y
      simp only [mul_comm (p i g _)]
    have hsq : (∑ y, p i g y * (b g y)^2) ≤ B^2 := by
      calc
        _ ≤ ∑ y, p i g y * B^2 := by
          apply Finset.sum_le_sum
          intro y _
          apply mul_le_mul_of_nonneg_left _ (hp_nonneg i g y)
          have h := abs_le.mp (hb y)
          nlinarith [mul_nonneg (show 0 ≤ B - b g y by linarith [h.2])
            (show 0 ≤ B + b g y by linarith [h.1])]
        _ = _ := by rw [← Finset.sum_mul, hp_sum, one_mul]
    have heq : (∑ y, p i g y * (b g y - a i)^2) =
        (∑ y, p i g y * (b g y)^2) - (a i)^2 := by
      calc
        _ = ∑ y, (p i g y * (b g y)^2 - (p i g y * b g y) * (2 * a i) +
            p i g y * (a i)^2) := by
          apply Finset.sum_congr rfl
          intro y _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            ← Finset.sum_mul, hmean, hp_sum]
          ring
    rw [heq]
    linarith [sq_nonneg (a i)]
  have hfinite (γ : Fin n → ATEArm arms) (hc : (assigned γ g).card = m g) :
      (∑ y : ((i : Fin n) → Y (γ i).val.2),
        (∏ i, p i (γ i) (y i)) *
          ((∑ i ∈ assigned γ g, (b (γ i) (y i) - a i)) / (m g : ℝ))^2) ≤
        B^2 / (m g : ℝ) := by
    let T := (i : Fin n) → Y (γ i).val.2
    letI : Fintype T := inferInstanceAs (Fintype ((i : Fin n) → Y (γ i).val.2))
    let s := assigned γ g
    let w : T → ℝ := fun y => ∏ i, p i (γ i) (y i)
    let d : (i : Fin n) → Y (γ i).val.2 → ℝ := fun i z => b (γ i) z - a i
    let f (i j : Fin n) (z : Y (γ j).val.2) := if j = i then d j z else 1
    have hf (i : Fin n) (y : T) : (∏ j, f i j (y j)) = d i (y i) := by
      rw [Finset.prod_eq_single i (fun j _ hji => if_neg hji) (by simp)]
      simp
    have hpair (i j : Fin n) :
        (∑ y : T, w y * (d i (y i) * d j (y j))) =
          ∏ k, ∑ z, p k (γ k) z * (f i k z * f j k z) := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hf, hf]
    have hmem (i : Fin n) (hi : i ∈ s) : γ i = g := by
      simpa [s, assigned] using hi
    have hoff (i j : Fin n) (hi : i ∈ s) (hij : i ≠ j) :
        (∑ y : T, w y * (d i (y i) * d j (y j))) = 0 := by
      rw [hpair]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simpa [f, d, hij] using hcenter i (γ i) (hmem i hi)
    have hdiag (i : Fin n) (hi : i ∈ s) :
        (∑ y : T, w y * (d i (y i) * d i (y i))) ≤ B^2 := by
      rw [hpair]
      rw [Finset.prod_eq_single i]
      · simpa [f, d, pow_two] using hcenterSq i (γ i) (hmem i hi)
      · intro j _ hji
        simp [f, hji, hp_sum]
      · simp
    have hsq : (∑ y : T, w y * (∑ i ∈ s, d i (y i))^2) ≤ (m g : ℝ) * B^2 := by
      calc
        _ = ∑ y : T, ∑ i ∈ s, ∑ j ∈ s, w y * (d i (y i) * d j (y j)) := by
          apply Finset.sum_congr rfl
          intro y _
          simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        _ = ∑ i ∈ s, ∑ j ∈ s, ∑ y : T, w y * (d i (y i) * d j (y j)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ ≤ ∑ _i ∈ s, B^2 := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.sum_eq_single i (fun j _ hji => hoff i j hi (Ne.symm hji)) (by simp [hi])]
          exact hdiag i hi
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, s, hc]
    change (∑ y : T, w y * ((∑ i ∈ s, d i (y i)) / (m g : ℝ))^2) ≤ _
    simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div]
    apply (div_le_iff₀ (sq_pos_of_pos hmR)).2
    calc
      _ ≤ (m g : ℝ) * B^2 := hsq
      _ = _ := by field_simp [ne_of_gt hmR]
  let Rec := Fin n → (Σ h : ATEArm arms, Y h.val.2)
  letI : Fintype Rec := inferInstanceAs (Fintype (Fin n → (Σ h : ATEArm arms, Y h.val.2)))
  have hrec : @Measurable Ω Rec mΩ ⊤ E.record := E.measurableRecord
  have hrec_meas (F : Rec → ℝ) : Measurable (F ∘ E.record) := by
    have hF : @Measurable Rec ℝ ⊤ _ F := fun _ _ => MeasurableSpace.measurableSet_top
    exact hF.comp hrec
  have hrec_int (F : Rec → ℝ) : Integrable (F ∘ E.record) P := by
    apply (integrable_const (∑ r : Rec, ‖F r‖)).mono' (hrec_meas F).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω =>
      Finset.single_le_sum (fun r _ => norm_nonneg (F r)) (Finset.mem_univ (E.record ω)))
  let M₀ : Rec → ℝ := fun r =>
    (∑ i ∈ assigned (fun j => (r j).1) g, b (r i).1 (r i).2) / (m g : ℝ)
  let L₀ : Rec → ℝ := fun r =>
    (∑ i ∈ assigned (fun j => (r j).1) g, a i) / (m g : ℝ)
  let U : Ω → ℝ := fun ω => (E.armMean m b g ω - L ω)^2
  let V : Ω → ℝ := fun ω => (L ω - aBar)^2
  let Z : Ω → ℝ := fun ω => (E.armMean m b g ω - aBar)^2
  have hU : Integrable U P := hrec_int (fun r => (M₀ r - L₀ r)^2)
  have hV : Integrable V P := hrec_int (fun r => (L₀ r - aBar)^2)
  have hZ : Integrable Z P := hrec_int (fun r => (M₀ r - aBar)^2)
  have hscore : Measurable (E.score b) := by
    let sc : Rec → Fin n → ℝ := fun r i => b (r i).1 (r i).2
    have hsc : @Measurable Rec (Fin n → ℝ) ⊤ _ sc :=
      fun _ _ => MeasurableSpace.measurableSet_top
    exact hsc.comp hrec
  let H := E.allocEvent
  have hH (γ : Fin n → ATEArm arms) : MeasurableSet (H γ) := by
    change MeasurableSet (E.record ⁻¹' {r : Rec | (fun i => (r i).1) = γ})
    exact hrec MeasurableSpace.measurableSet_top
  have hrestrict (γ : Fin n → ATEArm arms) :
      (∫ ω, U ω ∂P.restrict (H γ)) ≤ P.real (H γ) * (B^2 / (m g : ℝ)) := by
    by_cases hzero : P (H γ) = 0
    · rw [Measure.restrict_eq_zero.mpr hzero]
      simp [Measure.real, hzero]
    have hpos : 0 < P (H γ) := pos_iff_ne_zero.mpr hzero
    have hmass : 0 < P.real (H γ) := ENNReal.toReal_pos hzero (measure_ne_top P _)
    have hc : (assigned γ g).card = m g := by
      by_contra hncard
      have hbad : ¬ ∀ h : ATEArm arms, (assigned γ h).card = m h := fun hv => hncard (hv g)
      have heq := hcomplete γ
      simp only [if_neg hbad] at heq
      exact (ne_of_gt hmass) heq
    let Q := (P (H γ))⁻¹ • P.restrict (H γ)
    let F : (Fin n → ℝ) → ℝ := fun x =>
      ((∑ i ∈ assigned γ g, (x i - a i)) / (m g : ℝ))^2
    have hF : Measurable F := by
      unfold F
      apply Measurable.pow_const
      apply Measurable.div_const
      exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).sub measurable_const)
    have hmatch : U =ᶠ[ae (P.restrict (H γ))] fun ω => F (E.score b ω) := by
      filter_upwards [ae_restrict_mem (μ := P) (hH γ)] with ω hω
      have halloc : E.alloc ω = γ := hω
      change (((∑ i ∈ assigned (E.alloc ω) g, E.score b ω i) / (m g : ℝ)) -
        ((∑ i ∈ assigned (E.alloc ω) g, a i) / (m g : ℝ)))^2 = _
      rw [halloc, ← sub_div, ← Finset.sum_sub_distrib]
    let T := (i : Fin n) → Y (γ i).val.2
    letI : Fintype T := inferInstanceAs (Fintype ((i : Fin n) → Y (γ i).val.2))
    let w : T → ENNReal := fun y => ∏ i, P (E.potentialEvent i (γ i) (y i))
    let v : T → Fin n → ℝ := fun y i => b (γ i) (y i)
    have hw (y : T) : w y ≠ ⊤ :=
      ENNReal.prod_ne_top (fun i _ => measure_ne_top P (E.potentialEvent i (γ i) (y i)))
    have hmap : Measure.map (E.score b) Q = ∑ y : T, w y • Measure.dirac (v y) :=
      ate_conditional_score_law_640ab7c1 E hrandomized hconsistent hindep b γ hpos
    have hcond : (P.real (H γ))⁻¹ * (∫ ω, U ω ∂P.restrict (H γ)) ≤ B^2 / (m g : ℝ) := by
      calc
        _ = ∫ ω, F (E.score b ω) ∂Q := by
          unfold Q
          rw [integral_smul_measure, ENNReal.toReal_inv, integral_congr_ae hmatch]
          rfl
        _ = ∫ x, F x ∂Measure.map (E.score b) Q :=
          (integral_map hscore.aemeasurable hF.aestronglyMeasurable).symm
        _ = ∑ y : T, (w y).toReal * F (v y) := by
          rw [hmap, integral_finset_sum_measure]
          · apply Finset.sum_congr rfl
            intro y _
            rw [integral_smul_measure, integral_dirac]
            rfl
          · intro y _
            exact (integrable_dirac (by simp : ‖F (v y)‖ₑ < ⊤)).smul_measure (hw y)
        _ ≤ _ := by
          simpa only [w, ENNReal.toReal_prod, F, v, p, Measure.real] using hfinite γ hc
    rw [mul_comm (P.real (H γ))]
    apply (div_le_iff₀ hmass).mp
    simpa only [div_eq_mul_inv, mul_comm] using hcond
  have hcover : (⋃ γ, H γ) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨E.alloc ω, rfl⟩
  have hdis : Pairwise (Function.onFun Disjoint H) := by
    intro γ η hne
    exact Set.disjoint_left.mpr (fun ω (hγ : E.alloc ω = γ) (hη : E.alloc ω = η) =>
      hne (hγ.symm.trans hη))
  have hweights : ∑ γ, P.real (H γ) = 1 := by
    have heq := measure_iUnion (μ := P) hdis hH
    rw [hcover, tsum_fintype] at heq
    unfold Measure.real
    rw [← ENNReal.toReal_sum (fun γ _ => measure_ne_top P (H γ)), ← heq]
    exact probReal_univ (μ := P)
  have hsplit : P = ∑ γ, P.restrict (H γ) := by
    rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hdis hH, hcover, Measure.restrict_univ]
  have hnoise : (∫ ω, U ω ∂P) ≤ B^2 / (m g : ℝ) := by
    calc
      _ = ∑ γ, ∫ ω, U ω ∂P.restrict (H γ) := by
        conv_lhs => rw [hsplit]
        exact integral_finset_sum_measure (fun γ _ => hU.mono_measure Measure.restrict_le_self)
      _ ≤ ∑ γ, P.real (H γ) * (B^2 / (m g : ℝ)) :=
        Finset.sum_le_sum (fun γ _ => hrestrict γ)
      _ = _ := by rw [← Finset.sum_mul, hweights, one_mul]
  have hZbound : (∫ ω, Z ω ∂P) ≤ 18 * B^2 / (m g : ℝ) := by
    calc
      _ ≤ ∫ ω, (2 * U ω + 2 * V ω) ∂P := by
        apply integral_mono hZ ((hU.const_mul 2).add (hV.const_mul 2))
        intro ω
        change (E.armMean m b g ω - aBar)^2 ≤
          2 * (E.armMean m b g ω - L ω)^2 + 2 * (L ω - aBar)^2
        nlinarith only [sq_nonneg ((E.armMean m b g ω - L ω) - (L ω - aBar))]
      _ = 2 * (∫ ω, U ω ∂P) + 2 * (∫ ω, V ω ∂P) := by
        rw [integral_add (hU.const_mul 2) (hV.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ _ := by
        calc
          _ ≤ 2 * (B^2 / (m g : ℝ)) + 2 * (8 * B^2 / (m g : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hnoise (by norm_num))
              (mul_le_mul_of_nonneg_left hdesign (by norm_num))
          _ = _ := by ring
  have hsub : {ω : Ω | δ < |E.armMean m b g ω - aBar|} ⊆ {ω : Ω | δ^2 ≤ Z ω} := by
    intro ω hω
    change δ < |E.armMean m b g ω - aBar| at hω
    change δ^2 ≤ (E.armMean m b g ω - aBar)^2
    have h := mul_le_mul (le_of_lt hω) (le_of_lt hω) hδ.le (abs_nonneg _)
    rwa [← abs_mul, abs_of_nonneg (mul_self_nonneg _), ← pow_two, ← pow_two] at h
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun ω => sq_nonneg (E.armMean m b g ω - aBar))) hZ (δ^2)
  calc
    _ ≤ P.real {ω : Ω | δ^2 ≤ Z ω} := measureReal_mono hsub
    _ ≤ (∫ ω, Z ω ∂P) / δ^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hδ)).2
      rwa [mul_comm]
    _ ≤ (18 * B^2 / (m g : ℝ)) / δ^2 :=
      div_le_div_of_nonneg_right hZbound (sq_nonneg δ)
    _ = _ := by ring
  /- @proof-region region.target-node.session.ce5e560ae5269433 end -/

end

end Statlib.Imported

