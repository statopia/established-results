import Lean
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Vocabulary
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Base
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.ProvedNodes.Node_1013360576_8a736a71_d1117de4

namespace PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
noncomputable section

set_option autoImplicit false in
theorem fixed_allocation_moments_a1d67dca : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R] (arms : Finset (S × R))
    (n : ℕ) (hn : 2 ≤ n) (m : ATEArm arms → ℕ)
    (hmPos : ∀ g : ATEArm arms, 0 < m g)
    (hmSum : (∑ g : ATEArm arms, m g) = n)
    (A : @ProbabilityMeasure (Fin n → ATEArm arms) ⊤)
    (hUniform : @ProbabilityMeasure.toMeasure (Fin n → ATEArm arms) ⊤ A =
      @ProbabilityTheory.uniformOn (Fin n → ATEArm arms) ⊤
        {a : Fin n → ATEArm arms | ∀ g : ATEArm arms, (ATETrial.assigned a g).card = m g})
    (x : ATEArm arms → Fin n → ℝ),
    letI : MeasurableSpace (Fin n → ATEArm arms) := ⊤
    let Z := fun (i : Fin n) (g : ATEArm arms) (a : Fin n → ATEArm arms) =>
      if a i = g then (1 : ℝ) else 0
    let H := fun (g : ATEArm arms) (a : Fin n → ATEArm arms) =>
      (∑ i : Fin n, Z i g a * x g i) / (m g : ℝ)
    (∀ (i : Fin n) (g : ATEArm arms),
      (∫ a, Z i g a ∂A.toMeasure) = (m g : ℝ) / (n : ℝ)) ∧
    (∀ g : ATEArm arms, (∫ a, H g a ∂A.toMeasure) = atePopMean (x g)) ∧
    (∀ g h : ATEArm arms,
      ProbabilityTheory.covariance (H g) (H h) A.toMeasure =
        ((if g = h then (1 : ℝ) else 0) / (m g : ℝ) - 1 / (n : ℝ)) *
          atePopCov (x g) (x h)) := by
  /- @proof-region region.target-node.session.e631072895f5039c begin -/
  intro S R _ _ arms n hn m hmPos hmSum A hUniform x
  letI : MeasurableSpace (Fin n → ATEArm arms) := ⊤
  let Z := fun (i : Fin n) (g : ATEArm arms) (a : Fin n → ATEArm arms) =>
    if a i = g then (1 : ℝ) else 0
  let H := fun (g : ATEArm arms) (a : Fin n → ATEArm arms) =>
    (∑ i : Fin n, Z i g a * x g i) / (m g : ℝ)
  change (∀ i g, (∫ a, Z i g a ∂A.toMeasure) = (m g : ℝ) / (n : ℝ)) ∧
    (∀ g, (∫ a, H g a ∂A.toMeasure) = atePopMean (x g)) ∧ _
  have hInt (f : (Fin n → ATEArm arms) → ℝ) : Integrable f A.toMeasure :=
    Integrable.of_finite
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hm0 (g : ATEArm arms) : (m g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hmPos g))
  obtain ⟨hFirst, hPair⟩ :=
    fixed_allocation_indicator_moments_8a736a71 arms n hn m hmPos hmSum A hUniform
  change (∀ i g, (∫ a, Z i g a ∂A.toMeasure) = (m g : ℝ) / (n : ℝ)) at hFirst
  change (∀ i j g h, i ≠ j → (∫ a, Z i g a * Z j h a ∂A.toMeasure) =
    (m g : ℝ) * ((m h : ℝ) - (if g = h then 1 else 0)) /
      ((n : ℝ) * ((n : ℝ) - 1))) at hPair
  have hMean (g : ATEArm arms) : (∫ a, H g a ∂A.toMeasure) = atePopMean (x g) := by
    dsimp only [H]
    rw [integral_div, integral_finset_sum _ (fun i _ => hInt (fun a => Z i g a * x g i))]
    simp_rw [integral_mul_const, hFirst, ← Finset.mul_sum]
    unfold atePopMean
    field_simp [hn0, hm0 g]
  refine ⟨hFirst, hMean, ?_⟩
  intro g h
  change covariance (H g) (H h) A.toMeasure = _
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let d : ℝ := if g = h then 1 else 0
  let k : ℝ := (d / (m g : ℝ) - 1 / (n : ℝ)) / ((n : ℝ) - 1)
  let b : ℝ := 1 / (n : ℝ)^2 - k / (n : ℝ)
  have hDiag (i : Fin n) : (∫ a, Z i g a * Z i h a ∂A.toMeasure) =
      d * ((m g : ℝ) / (n : ℝ)) := by
    by_cases e : g = h
    · subst h
      have he : (fun a => Z i g a * Z i g a) = Z i g := by
        funext a
        by_cases ha : a i = g <;> simp [Z, ha]
      rw [he, hFirst]
      simp [d]
    · have he : (fun a => Z i g a * Z i h a) = (fun _ => 0) := by
        funext a
        by_cases ha : a i = g <;> simp [Z, ha, e]
      rw [he, integral_zero]
      simp [d, e]
  have hCoeff (i j : Fin n) :
      (∫ a, Z i g a * Z j h a ∂A.toMeasure) / ((m g : ℝ) * (m h : ℝ)) =
        b + (if i = j then k else 0) := by
    by_cases hij : i = j
    · subst j
      rw [hDiag]
      simp only [ite_true, b, k, d]
      by_cases e : g = h
      · subst h
        simp only [ite_true]
        field_simp [hm0 g, hn0, hn1] <;> ring
      · simp only [if_neg e]
        field_simp [hm0 g, hm0 h, hn0, hn1] <;> ring
    · rw [hPair _ _ _ _ hij]
      simp only [if_neg hij, add_zero, b, k, d]
      by_cases e : g = h
      · subst h
        simp only [ite_true]
        field_simp [hm0 g, hn0, hn1] <;> ring
      · simp only [if_neg e]
        field_simp [hm0 g, hm0 h, hn0, hn1] <;> ring
  have hProd : (∫ a, H g a * H h a ∂A.toMeasure) =
      ∑ i : Fin n, ∑ j : Fin n, (b + (if i = j then k else 0)) * (x g i * x h j) := by
    have hp : (fun a => H g a * H h a) = fun a =>
        (∑ i : Fin n, ∑ j : Fin n, (Z i g a * Z j h a) * (x g i * x h j)) /
          ((m g : ℝ) * (m h : ℝ)) := by
      funext a
      dsimp only [H]
      rw [div_mul_div_comm, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hp, integral_div, integral_finset_sum _ (fun i _ => hInt _), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => hInt _), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_mul_const, mul_comm _ (x g i * x h j), mul_div_assoc, hCoeff, mul_comm]
  let s := ∑ i : Fin n, x g i
  let t := ∑ i : Fin n, x h i
  let D := ∑ i : Fin n, x g i * x h i
  let u := atePopMean (x g)
  let v := atePopMean (x h)
  have hu : u = s / (n : ℝ) := rfl
  have hv : v = t / (n : ℝ) := rfl
  have hRow (i : Fin n) :
      (∑ j : Fin n, (b + (if i = j then k else 0)) * (x g i * x h j)) =
        (b * x g i) * t + k * (x g i * x h i) := by
    calc
      _ = ∑ j : Fin n, ((b * x g i) * x h j +
          (if i = j then k * (x g i * x h j) else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j <;> simp only [hij, ite_true, ite_false] <;> ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
        simp [t]
  have hProd' : (∫ a, H g a * H h a ∂A.toMeasure) = b * (s * t) + k * D := by
    rw [hProd]
    simp_rw [hRow, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    change (b * s) * t + k * D = _
    ring
  have hCov : covariance (H g) (H h) A.toMeasure =
      (∫ a, H g a * H h a ∂A.toMeasure) - u * v := by
    unfold covariance
    rw [hMean, hMean]
    change (∫ a, (H g a - u) * (H h a - v) ∂A.toMeasure) = _
    have he : (fun a => (H g a - u) * (H h a - v)) =
        fun a => H g a * H h a - H g a * v - u * H h a + u * v := by
      funext a
      ring
    rw [he, integral_add (hInt _) (hInt _), integral_sub (hInt _) (hInt _),
      integral_sub (hInt _) (hInt _), integral_mul_const, integral_const_mul,
      integral_const, probReal_univ, one_smul, hMean, hMean]
    change _ - u * v - u * v + u * v = _
    ring
  have hCentered : (∑ i : Fin n, (x g i - u) * (x h i - v)) =
      D - s * t / (n : ℝ) := by
    calc
      _ = ∑ i : Fin n, (x g i * x h i - x g i * v - u * x h i + u * v) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = D - s * v - u * t + (n : ℝ) * (u * v) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul _ (x g) v, ← Finset.mul_sum _ (x h) u,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by rw [hu, hv]; field_simp [hn0] <;> ring
  have hPop : atePopCov (x g) (x h) = (D - s * t / (n : ℝ)) / ((n : ℝ) - 1) := by
    unfold atePopCov
    change (∑ i : Fin n, (x g i - u) * (x h i - v)) / ((n : ℝ) - 1) = _
    rw [hCentered]
  rw [hCov, hProd', hPop, hu, hv]
  change b * (s * t) + k * D - s / (n : ℝ) * (t / (n : ℝ)) =
    (d / (m g : ℝ) - 1 / (n : ℝ)) * ((D - s * t / (n : ℝ)) / ((n : ℝ) - 1))
  dsimp only [b, k]
  field_simp [hm0 g, hn0, hn1] <;> ring
  /- @proof-region region.target-node.session.e631072895f5039c end -/

end

end Statlib.Imported

