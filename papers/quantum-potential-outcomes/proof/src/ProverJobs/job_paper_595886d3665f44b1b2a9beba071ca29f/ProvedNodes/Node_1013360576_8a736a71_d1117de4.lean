import Lean
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Vocabulary
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Base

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
theorem fixed_allocation_indicator_moments_8a736a71 : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    (arms : Finset (S × R)) (n : ℕ) (hn : 2 ≤ n)
    (m : ATEArm arms → ℕ) (hmPos : ∀ g : ATEArm arms, 0 < m g)
    (hmSum : (∑ g : ATEArm arms, m g) = n)
    (A : @ProbabilityMeasure (Fin n → ATEArm arms) ⊤)
    (hUniform :
      letI : MeasurableSpace (Fin n → ATEArm arms) := ⊤
      A.toMeasure = ProbabilityTheory.uniformOn
        {a : Fin n → ATEArm arms | ∀ g : ATEArm arms, (ATETrial.assigned a g).card = m g}),
    letI : MeasurableSpace (Fin n → ATEArm arms) := ⊤
    let Z := fun (i : Fin n) (g : ATEArm arms) (a : Fin n → ATEArm arms) =>
      if a i = g then (1 : ℝ) else 0
    (∀ (i : Fin n) (g : ATEArm arms),
      (∫ a, Z i g a ∂A.toMeasure) = (m g : ℝ) / (n : ℝ)) ∧
    (∀ (i j : Fin n) (g h : ATEArm arms), i ≠ j →
      (∫ a, Z i g a * Z j h a ∂A.toMeasure) =
        (m g : ℝ) * ((m h : ℝ) - (if g = h then (1 : ℝ) else 0)) /
          ((n : ℝ) * ((n : ℝ) - 1))) := by
  /- @proof-region region.target-node.session.16b19f402b22dd3f begin -/
  intro S R _ _ arms n hn m hmPos hmSum A hUniform
  classical
  letI : MeasurableSpace (Fin n → ATEArm arms) := ⊤
  let D : Set (Fin n → ATEArm arms) :=
    {a | ∀ g : ATEArm arms, (ATETrial.assigned a g).card = m g}
  let Z (i : Fin n) (g : ATEArm arms) (a : Fin n → ATEArm arms) : ℝ :=
    if a i = g then 1 else 0
  have hA : A.toMeasure = uniformOn D := hUniform
  change (∀ i g, (∫ a, Z i g a ∂A.toMeasure) = (m g : ℝ) / (n : ℝ)) ∧
    (∀ i j g h, i ≠ j → (∫ a, Z i g a * Z j h a ∂A.toMeasure) =
      (m g : ℝ) * ((m h : ℝ) - (if g = h then 1 else 0)) / ((n : ℝ) * ((n : ℝ) - 1)))
  have hcard (a : Fin n → ATEArm arms) (g : ATEArm arms) :
      ∑ i, Z i g a = ((ATETrial.assigned a g).card : ℝ) := by
    unfold Z ATETrial.assigned
    simp
  have htotal (a : Fin n → ATEArm arms) (ha : a ∈ D) (g : ATEArm arms) :
      ∑ i, Z i g a = (m g : ℝ) := by
    rw [hcard, ha g]
  have hsupport : ∀ᵐ a ∂A.toMeasure, a ∈ D := by
    rw [hA, ae_iff]
    unfold uniformOn
    rw [cond_apply MeasurableSet.of_discrete]
    have he : D ∩ {a | a ∉ D} = ∅ := by ext a; simp
    rw [he, measure_empty, mul_zero]
  have hperm (σ : Equiv.Perm (Fin n)) (a : Fin n → ATEArm arms) :
      a ∘ σ ∈ D ↔ a ∈ D := by
    have hc (g : ATEArm arms) : (ATETrial.assigned (a ∘ σ) g).card =
        (ATETrial.assigned a g).card := by
      have hs : (∑ i, Z i g (a ∘ σ)) = ∑ i, Z i g a :=
        Equiv.sum_comp σ (fun i => Z i g a)
      rw [hcard, hcard] at hs
      exact_mod_cast hs
    change (∀ g, (ATETrial.assigned (a ∘ σ) g).card = m g) ↔
      (∀ g, (ATETrial.assigned a g).card = m g)
    simp only [hc]
  have hinv (σ : Equiv.Perm (Fin n)) (f : (Fin n → ATEArm arms) → ℝ) :
      (∫ a, f (a ∘ σ) ∂A.toMeasure) = ∫ a, f a ∂A.toMeasure := by
    let e : (Fin n → ATEArm arms) ≃ (Fin n → ATEArm arms) :=
      { toFun := fun a => a ∘ σ
        invFun := fun a => a ∘ σ.symm
        left_inv := by intro a; funext i; simp [Function.comp_def]
        right_inv := by intro a; funext i; simp [Function.comp_def] }
    have he : Measurable e := Measurable.of_discrete
    have hmap : Measure.map e A.toMeasure = A.toMeasure := by
      rw [hA]
      apply Measure.ext_of_singleton
      intro a
      rw [Measure.map_apply he MeasurableSet.of_discrete]
      have hp : e ⁻¹' {a} = {e.symm a} := by
        ext b
        change e b = a ↔ b = e.symm a
        constructor
        · intro h
          simpa only [e.symm_apply_apply] using congrArg e.symm h
        · rintro rfl
          exact e.apply_symm_apply _
      rw [hp]
      have hd : e.symm a ∈ D ↔ a ∈ D := hperm σ.symm a
      unfold uniformOn
      rw [cond_apply (MeasurableSet.of_discrete : MeasurableSet D),
        cond_apply (MeasurableSet.of_discrete : MeasurableSet D)]
      congr 1
      by_cases ha : a ∈ D
      · have hb := hd.mpr ha
        have hsing (x : Fin n → ATEArm arms) (hx : x ∈ D) : D ∩ {x} = {x} := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          exact ⟨And.right, fun h => ⟨h ▸ hx, h⟩⟩
        rw [hsing _ ha, hsing _ hb]
        simp [Measure.count_apply, MeasurableSet.of_discrete]
      · have hb : e.symm a ∉ D := fun h => ha (hd.mp h)
        have hsing (x : Fin n → ATEArm arms) (hx : x ∉ D) : D ∩ {x} = ∅ := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]
          rintro ⟨hy, rfl⟩
          exact hx hy
        rw [hsing _ ha, hsing _ hb]
    have hemb : MeasurableEmbedding e := ⟨e.injective, he, fun _ _ => MeasurableSet.of_discrete⟩
    exact (MeasurePreserving.mk he hmap).integral_comp hemb f
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hFirst (i : Fin n) (g : ATEArm arms) :
      (∫ a, Z i g a ∂A.toMeasure) = (m g : ℝ) / (n : ℝ) := by
    have heq (j : Fin n) : (∫ a, Z j g a ∂A.toMeasure) = ∫ a, Z i g a ∂A.toMeasure := by
      simpa only [Z, Function.comp_def, Equiv.swap_apply_left] using
        hinv (Equiv.swap i j) (Z i g)
    have hs : (∑ j : Fin n, ∫ a, Z j g a ∂A.toMeasure) = (m g : ℝ) := by
      rw [← integral_finset_sum Finset.univ (fun j _ => Integrable.of_finite)]
      calc
        (∫ a, ∑ j, Z j g a ∂A.toMeasure) = ∫ _a, (m g : ℝ) ∂A.toMeasure := by
          apply integral_congr_ae
          filter_upwards [hsupport] with a ha
          exact htotal a ha g
        _ = (m g : ℝ) := by simp [integral_const, Measure.real]
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    apply (eq_div_iff hn0).mpr
    rw [mul_comm, hs]
  refine ⟨hFirst, ?_⟩
  intro i j g h hij
  let C : ℝ := (m h : ℝ) - (if g = h then 1 else 0)
  let T : Finset (Fin n) := Finset.univ.erase i
  let P (k : Fin n) (a : Fin n → ATEArm arms) : ℝ := Z i g a * Z k h a
  change (∫ a, P j a ∂A.toMeasure) = (m g : ℝ) * C / ((n : ℝ) * ((n : ℝ) - 1))
  have heq (k : Fin n) (hk : k ∈ T) :
      (∫ a, P k a ∂A.toMeasure) = ∫ a, P j a ∂A.toMeasure := by
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hfix : Equiv.swap j k i = i := Equiv.swap_apply_of_ne_of_ne hij (Ne.symm hki)
    simpa only [P, Z, Function.comp_def, hfix, Equiv.swap_apply_left] using
      hinv (Equiv.swap j k) (P j)
  have hpoint (a : Fin n → ATEArm arms) (ha : a ∈ D) :
      (∑ k ∈ T, P k a) = Z i g a * C := by
    have hsum : (∑ k ∈ T, Z k h a) = (m h : ℝ) - Z i h a := by
      have he := Finset.sum_erase_add Finset.univ (fun k => Z k h a) (Finset.mem_univ i)
      rw [htotal a ha h] at he
      exact (eq_sub_iff_add_eq).mpr he
    change (∑ k ∈ T, Z i g a * Z k h a) = Z i g a * C
    rw [← Finset.mul_sum, hsum]
    by_cases hg : a i = g
    · simp [Z, hg, C]
    · simp [Z, hg]
  have hs : (∑ k ∈ T, ∫ a, P k a ∂A.toMeasure) = ((m g : ℝ) / (n : ℝ)) * C := by
    rw [← integral_finset_sum T (fun k _ => Integrable.of_finite)]
    calc
      (∫ a, ∑ k ∈ T, P k a ∂A.toMeasure) = ∫ a, Z i g a * C ∂A.toMeasure := by
        apply integral_congr_ae
        filter_upwards [hsupport] with a ha
        exact hpoint a ha
      _ = _ := by rw [integral_mul_const, hFirst]
  have hT : T.card = n - 1 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hs' : ((n : ℝ) - 1) * (∫ a, P j a ∂A.toMeasure) = ((m g : ℝ) / (n : ℝ)) * C := by
    rw [← hs]
    calc
      _ = ∑ _k ∈ T, ∫ a, P j a ∂A.toMeasure := by
        rw [Finset.sum_const, nsmul_eq_mul, hT, Nat.cast_sub (by omega : 1 ≤ n)]
        norm_num
      _ = _ := Finset.sum_congr rfl (fun k hk => (heq k hk).symm)
  calc
    (∫ a, P j a ∂A.toMeasure) = (((m g : ℝ) / (n : ℝ)) * C) / ((n : ℝ) - 1) := by
      apply (eq_div_iff hn1).mpr
      rw [mul_comm, hs']
    _ = _ := by
      rw [mul_comm ((m g : ℝ) / (n : ℝ)) C, ← mul_div_assoc, div_div, mul_comm C]
  /- @proof-region region.target-node.session.16b19f402b22dd3f end -/

end

end Statlib.Imported

