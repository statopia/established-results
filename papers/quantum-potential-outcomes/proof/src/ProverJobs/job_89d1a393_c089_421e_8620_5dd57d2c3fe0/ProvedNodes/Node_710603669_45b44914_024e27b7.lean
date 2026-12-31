import Lean
import ProverJobs.job_89d1a393_c089_421e_8620_5dd57d2c3fe0.Vocabulary
import ProverJobs.job_89d1a393_c089_421e_8620_5dd57d2c3fe0.Base

namespace PaperProofTasks.job_89d1a393_c089_421e_8620_5dd57d2c3fe0

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_89d1a393_c089_421e_8620_5dd57d2c3fe0.Statlib.Imported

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
theorem bonferroni_endpoint_arm_statistics_45b44914 : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    {Y : R → Type*} [∀ r : R, Fintype (Y r)] {arms : Finset (S × R)}
    {n : ℕ} (hnTwo : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (trial : ATETrial arms Y n Ω)
    (size : ATEArm arms → ℕ)
    (hsizePos : ∀ g : ATEArm arms, 0 < size g)
    (hsizeSum : (∑ g : ATEArm arms, size g) = n)
    (hcomplete : trial.completeRandomization size)
    (hconsistent : trial.quantumConsistency)
    (hrandomized : trial.randomizedAssignment)
    (a : ATEArm arms) (haTwo : 2 ≤ size a) (y : Y a.val.2),
    let P := trial.law.toMeasure
    let p : ℝ := atePopMean (fun i : Fin n => P.real (trial.potentialEvent i a y))
    p = 0 ∨ p = 1 →
      ∀ᵐ ω : Ω ∂P,
        trial.armMean size (bonferroniBinaryScore a y) a ω = p ∧
        trial.sampleVar size (bonferroniBinaryScore a y) a ω = 0 := by
  /- @proof-region region.target-node.session.0f4ec580778875e4 begin -/
  classical
  intro S R _ _ Y _ arms n hnTwo Ω _ trial size hsizePos hsizeSum hcomplete hconsistent hrandomized a haTwo y P p hp
  let score := bonferroniBinaryScore (Y := Y) a y
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hsum : (∑ i : Fin n, P.real (trial.potentialEvent i a y)) = (n : ℝ) * p := by
    unfold p atePopMean
    field_simp
  have hunit : ∀ i : Fin n, P.real (trial.potentialEvent i a y) = p := by
    rcases hp with hp0 | hp1
    · rw [hp0] at hsum ⊢
      rw [mul_zero] at hsum
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => measureReal_nonneg)).mp hsum i (by simp)
    · rw [hp1] at hsum ⊢
      have hsum' : (∑ i : Fin n, (1 - P.real (trial.potentialEvent i a y))) = 0 := by
        simp [Finset.sum_sub_distrib, hsum]
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun (j : Fin n) (_ : j ∈ Finset.univ) =>
          sub_nonneg.mpr (measureReal_le_one (μ := P) (s := trial.potentialEvent j a y)))).mp hsum' i (by simp)
      linarith
  unfold ATETrial.completeRandomization at hcomplete
  unfold ATETrial.quantumConsistency at hconsistent
  unfold ATETrial.randomizedAssignment at hrandomized
  have hzero (E : Set Ω) (h : P.real E = 0) : P E = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P E)).mp h
  have hcard (γ : Fin n → ATEArm arms) (hγ : 0 < P.real (trial.allocEvent γ)) :
      ∀ g, (ATETrial.assigned γ g).card = size g := by
    by_contra h
    have hc := hcomplete γ
    dsimp only at hc
    rw [if_neg h] at hc
    change 0 < (trial.law.toMeasure).real (trial.allocEvent γ) at hγ
    linarith
  have hjoint (γ : Fin n → ATEArm arms) (i : Fin n) (hi : γ i = a)
      (hγ : 0 < P.real (trial.allocEvent γ)) :
      P.real (trial.allocEvent γ ∩ {ω | trial.record ω i = ⟨a, y⟩}) =
        P.real (trial.allocEvent γ) * p := by
    have hc : trial.condProb {ω | trial.record ω i = ⟨a, y⟩} (trial.allocEvent γ) =
        trial.condProb (trial.potentialEvent i a y) (trial.allocEvent γ) := by
      cases hi
      exact hconsistent γ hγ i y
    unfold ATETrial.condProb at hc
    rw [inter_comm {ω | trial.record ω i = ⟨a, y⟩},
      inter_comm (trial.potentialEvent i a y)] at hc
    have hh := (div_left_inj' (ne_of_gt hγ)).mp hc
    have hr := hrandomized i a y γ
    change P.real (trial.allocEvent γ ∩ trial.potentialEvent i a y) =
      P.real (trial.allocEvent γ) * P.real (trial.potentialEvent i a y) at hr
    rw [hunit i] at hr
    exact hh.trans hr
  have halloc : ∀ᵐ ω ∂P, 0 < P.real (trial.allocEvent (trial.alloc ω)) := by
    have hall : ∀ᵐ ω ∂P, ∀ γ : Fin n → ATEArm arms,
        trial.alloc ω = γ → 0 < P.real (trial.allocEvent γ) := by
      apply Filter.eventually_all.mpr
      intro γ
      by_cases hγ : 0 < P.real (trial.allocEvent γ)
      · exact Filter.Eventually.of_forall (fun _ _ => hγ)
      · apply ae_iff.mpr
        apply measure_mono_null _ (hzero (trial.allocEvent γ) (le_antisymm (le_of_not_gt hγ) measureReal_nonneg))
        intro ω hω
        have he : trial.alloc ω = γ := by
          by_contra hne
          exact hω (fun he => (hne he).elim)
        exact he
    exact hall.mono (fun ω hω => hω (trial.alloc ω) rfl)
  have hsMeas (γ : Fin n → ATEArm arms) (i : Fin n) :
      MeasurableSet (trial.allocEvent γ ∩ {ω | trial.record ω i = ⟨a, y⟩}) := by
    let Rec := Fin n → Σ g : ATEArm arms, Y g.val.2
    letI : MeasurableSpace Rec := ⊤
    have hm : Measurable (fun ω : Ω => (trial.record ω : Rec)) := trial.measurableRecord
    let T : Set Rec := {z | (fun j => (z j).1) = γ ∧ z i = ⟨a, y⟩}
    have hT : MeasurableSet T := trivial
    exact hT.preimage hm
  have hscore (ω : Ω) (i : Fin n) :
      trial.score score ω i = if trial.record ω i = ⟨a, y⟩ then 1 else 0 := by
    unfold ATETrial.score score bonferroniBinaryScore ATETrial.record
    split <;> rfl
  have hloc : ∀ᵐ ω ∂P, ∀ (γ : Fin n → ATEArm arms) (i : Fin n),
      trial.alloc ω = γ → γ i = a → 0 < P.real (trial.allocEvent γ) →
        trial.score score ω i = p := by
    apply Filter.eventually_all.mpr
    intro γ
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : γ i = a
    swap
    · exact Filter.Eventually.of_forall (fun _ _ h _ => (hi h).elim)
    by_cases hγ : 0 < P.real (trial.allocEvent γ)
    swap
    · exact Filter.Eventually.of_forall (fun _ _ _ h => (hγ h).elim)
    have hj := hjoint γ i hi hγ
    let E : Set Ω := trial.allocEvent γ
    let F : Set Ω := {ω | trial.record ω i = ⟨a, y⟩}
    change P.real (E ∩ F) = P.real E * p at hj
    apply ae_iff.mpr
    rcases hp with hp0 | hp1
    · have hz : P (E ∩ F) = 0 := hzero _ (by simpa only [hp0, mul_zero] using hj)
      apply measure_mono_null _ hz
      intro ω hω
      by_contra hnot
      apply hω
      intro he _ _
      rw [hscore, hp0, if_neg]
      intro hf
      exact hnot ⟨he, hf⟩
    · have hz : P (E \ (E ∩ F)) = 0 := by
        apply hzero
        rw [measureReal_diff inter_subset_left (hsMeas γ i), hj, hp1, mul_one, sub_self]
      apply measure_mono_null _ hz
      intro ω hω
      by_contra hnot
      apply hω
      intro he _ _
      rw [hscore, hp1, if_pos]
      by_contra hf
      exact hnot ⟨he, fun h => hf h.2⟩
  filter_upwards [halloc, hloc] with ω hγ hlocω
  have hCa := hcard (trial.alloc ω) hγ a
  have hs (i : Fin n) (hi : i ∈ ATETrial.assigned (trial.alloc ω) a) :
      trial.score score ω i = p := by
    apply hlocω (trial.alloc ω) i rfl _ hγ
    exact (Finset.mem_filter.mp hi).2
  have hm : trial.armMean size score a ω = p := by
    unfold ATETrial.armMean
    rw [Finset.sum_congr rfl hs, Finset.sum_const, hCa, nsmul_eq_mul]
    apply mul_div_cancel_left₀
    exact_mod_cast (show size a ≠ 0 by omega)
  refine ⟨hm, ?_⟩
  unfold ATETrial.sampleVar
  rw [hm]
  have hz : (∑ i ∈ ATETrial.assigned (trial.alloc ω) a, (trial.score score ω i - p) ^ 2) = 0 := by
    calc
      _ = ∑ _i ∈ ATETrial.assigned (trial.alloc ω) a, (0 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [hs i hi]
      _ = 0 := by simp
  rw [hz, zero_div]
  /- @proof-region region.target-node.session.0f4ec580778875e4 end -/

end

end Statlib.Imported

