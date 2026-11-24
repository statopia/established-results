import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported
open scoped Classical

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_3873261158_4a0788e5 : ∀ {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → H) (hXmeas : Measurable X) (hXae : AEStronglyMeasurable X mu)
    (C : ℝ) (hC : ∀ ω : Ω, ‖X ω‖ ≤ C),
    ∃ (c : ℕ → H) (D : ℕ → ℕ → Set H),
      (∀ (n i : ℕ), MeasurableSet (D n i)) ∧
      (∀ (n : ℕ) (ω : Ω),
        ‖∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0)‖ ≤ |C| + 1) ∧
      (∀ᵐ ω ∂mu,
        Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0))
          atTop (nhds (X ω))) := by
  /- @proof-region region.target-node.session.1b7a4e23c2c9fd13 begin -/
  classical
  intro H instNACG instMSH instBH Ω instMSΩ mu instProb X hXmeas hXae C hC
  obtain ⟨S, hSsep, hSae⟩ := MeasureTheory.AEStronglyMeasurable.isSeparable_ae_range hXae
  obtain ⟨T, hTcount, hST⟩ := hSsep
  obtain ⟨c, hc⟩ : ∃ c : ℕ → H, T ⊆ Set.range c := by
    obtain ⟨f, hf⟩ := hTcount
    refine ⟨fun n => (if h : ∃ s : T, f s = n then ((h.choose : T) : H) else 0), ?_⟩
    intro t ht
    refine ⟨f ⟨t, ht⟩, ?_⟩
    have hex : ∃ s : T, f s = f ⟨t, ht⟩ := ⟨⟨t, ht⟩, rfl⟩
    show (if h : ∃ s : T, f s = f ⟨t, ht⟩ then ((h.choose : T) : H) else 0) = t
    rw [dif_pos hex]
    have hchoose : f hex.choose = f ⟨t, ht⟩ := hex.choose_spec
    have hthis : hex.choose = ⟨t, ht⟩ := hf hchoose
    rw [hthis]
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → ℕ → Set H,
      ∀ n i, D n i = {y : H |
        dist y (c i) ≤ 1 ∧
          (∀ j ∈ Finset.range i, dist y (c j) > dist y (c i)) ∧
            (∀ j ∈ Finset.range (n + 1), i < j → dist y (c i) ≤ dist y (c j))} :=
    ⟨fun n i => {y : H |
      dist y (c i) ≤ 1 ∧
        (∀ j ∈ Finset.range i, dist y (c j) > dist y (c i)) ∧
          (∀ j ∈ Finset.range (n + 1), i < j → dist y (c i) ≤ dist y (c j))},
     fun n i => rfl⟩
  have hDmem : ∀ (n i : ℕ) (y : H),
      y ∈ D n i ↔ dist y (c i) ≤ 1 ∧
        (∀ j ∈ Finset.range i, dist y (c j) > dist y (c i)) ∧
          (∀ j ∈ Finset.range (n + 1), i < j → dist y (c i) ≤ dist y (c j)) := by
    intro n i y; rw [hDdef, Set.mem_setOf_eq]
  have hmeas : ∀ (n i : ℕ), MeasurableSet (D n i) := by
    intro n i
    rw [hDdef n i]
    have hball : MeasurableSet (Metric.closedBall (c i) 1) :=
      Metric.isClosed_closedBall.measurableSet
    have hlt : ∀ j : ℕ, MeasurableSet {y : H | dist y (c j) > dist y (c i)} := by
      intro j
      have hf : Measurable (fun y : H => dist y (c j)) :=
        (continuous_id.dist continuous_const).measurable
      have hg : Measurable (fun y : H => dist y (c i)) :=
        (continuous_id.dist continuous_const).measurable
      exact measurableSet_lt hg hf
    have hle : ∀ j : ℕ, MeasurableSet {y : H | dist y (c i) ≤ dist y (c j)} := by
      intro j
      have hf : Measurable (fun y : H => dist y (c i)) :=
        (continuous_id.dist continuous_const).measurable
      have hg : Measurable (fun y : H => dist y (c j)) :=
        (continuous_id.dist continuous_const).measurable
      exact measurableSet_le hf hg
    have hEq : {y : H | dist y (c i) ≤ 1 ∧
          (∀ j ∈ Finset.range i, dist y (c j) > dist y (c i)) ∧
            (∀ j ∈ Finset.range (n + 1), i < j → dist y (c i) ≤ dist y (c j))} =
        Metric.closedBall (c i) 1 ∩
          ((⋂ j : ℕ, if j < i then {y : H | dist y (c j) > dist y (c i)} else Set.univ) ∩
            (⋂ j : ℕ,
              if i < j ∧ j ≤ n then {y : H | dist y (c i) ≤ dist y (c j)} else Set.univ)) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Metric.mem_closedBall]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, fun j => ?_, fun j => ?_⟩
        · by_cases hj : j < i
          · rw [if_pos hj]; exact h2 j (Finset.mem_range.mpr hj)
          · rw [if_neg hj]; exact trivial
        · by_cases hj : i < j ∧ j ≤ n
          · rw [if_pos hj]
            exact h3 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)) hj.1
          · rw [if_neg hj]; exact trivial
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, fun j hj => ?_, fun j hj hij => ?_⟩
        · have := h2 j
          rw [if_pos (Finset.mem_range.mp hj)] at this
          exact this
        · have := h3 j
          rw [if_pos (show i < j ∧ j ≤ n from
            ⟨hij, Nat.le_of_lt_succ (Finset.mem_range.mp hj)⟩)] at this
          exact this
    rw [hEq]
    refine MeasurableSet.inter hball (MeasurableSet.inter ?_ ?_)
    · exact MeasurableSet.iInter (fun j => by
        by_cases hj : j < i
        · rw [if_pos hj]; exact hlt j
        · rw [if_neg hj]; exact MeasurableSet.univ)
    · exact MeasurableSet.iInter (fun j => by
        by_cases hj : i < j ∧ j ≤ n
        · rw [if_pos hj]; exact hle j
        · rw [if_neg hj]; exact MeasurableSet.univ)
  have hDdisj : ∀ (n : ℕ) (y : H) (i i' : ℕ), i ∈ Finset.range (n + 1) →
      i' ∈ Finset.range (n + 1) → y ∈ D n i → y ∈ D n i' → i = i' := by
    intro n y i i' hi hi' h1 h2
    have h1' := (hDmem n i y).mp h1
    have h2' := (hDmem n i' y).mp h2
    rcases lt_trichotomy i i' with h | h | h
    · exfalso
      have hle : dist y (c i) ≤ dist y (c i') := h1'.2.2 i' hi' h
      have hlt : dist y (c i') < dist y (c i) := h2'.2.1 i (Finset.mem_range.mpr h)
      linarith
    · exact h
    · exfalso
      have hle : dist y (c i') ≤ dist y (c i) := h2'.2.2 i hi h
      have hlt : dist y (c i) < dist y (c i') := h1'.2.1 i' (Finset.mem_range.mpr h)
      linarith
  have hsum_single : ∀ (n : ℕ) (y : H) (i : ℕ), i ∈ Finset.range (n + 1) → y ∈ D n i →
      ∑ j ∈ Finset.range (n + 1), (if y ∈ D n j then c j else 0) = c i := by
    intro n y i hi hiD
    have h0 : ∀ b ∈ Finset.range (n + 1), b ≠ i → (if y ∈ D n b then c b else 0) = 0 := by
      intro b hb hbi
      have hbD : ¬ (y ∈ D n b) := fun hmem => hbi (hDdisj n y b i hb hi hmem hiD)
      simp [hbD]
    have h1 : i ∉ Finset.range (n + 1) → (if y ∈ D n i then c i else 0) = 0 := by
      intro hni
      exact absurd hi hni
    exact (Finset.sum_eq_single (a := i) h0 h1).trans (if_pos hiD)
  have hexists : ∀ (n : ℕ) (y : H), (∃ j ∈ Finset.range (n + 1), dist y (c j) ≤ 1) →
      ∃ i ∈ Finset.range (n + 1), y ∈ D n i := by
    intro n y h
    obtain ⟨a, ha_mem, ha_min⟩ :=
      Finset.exists_min_image (Finset.range (n + 1)) (fun j => dist y (c j))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    let p : ℕ → Prop := fun j =>
      j ∈ Finset.range (n + 1) ∧ ∀ k ∈ Finset.range (n + 1), dist y (c j) ≤ dist y (c k)
    have hp : ∃ j, p j := ⟨a, ha_mem, ha_min⟩
    refine ⟨Nat.find hp, (Nat.find_spec hp).1, ?_⟩
    have hmin : ∀ k ∈ Finset.range (n + 1), dist y (c (Nat.find hp)) ≤ dist y (c k) :=
      (Nat.find_spec hp).2
    rw [hDmem]
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨j, hj, hjle⟩ := h
      exact le_trans (hmin a ha_mem) (le_trans (ha_min j hj) hjle)
    · intro j hj
      have hjrange : j ∈ Finset.range (n + 1) := by
        have h1 := Finset.mem_range.mp hj
        have h2 := Finset.mem_range.mp (Nat.find_spec hp).1
        exact Finset.mem_range.mpr (by omega)
      have hle : dist y (c (Nat.find hp)) ≤ dist y (c j) := hmin j hjrange
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hpj : p j := ⟨hjrange, fun k hk => heq ▸ hmin k hk⟩
        have hle' : Nat.find hp ≤ j := Nat.find_min' hp hpj
        have hlt' : j < Nat.find hp := Finset.mem_range.mp hj
        omega
    · intro j hjrange hij
      exact hmin j hjrange
  have hbound : ∀ (n : ℕ) (ω : Ω),
      ‖∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0)‖ ≤ |C| + 1 := by
    intro n ω
    by_cases h : ∃ i ∈ Finset.range (n + 1), X ω ∈ D n i
    · obtain ⟨i, hi, hiD⟩ := h
      have hsum := hsum_single n (X ω) i hi hiD
      rw [hsum]
      have hdist : dist (X ω) (c i) ≤ 1 := ((hDmem n i (X ω)).mp hiD).1
      have hstep : ‖c i‖ ≤ ‖X ω‖ + dist (X ω) (c i) := by
        have htri := dist_triangle (c i) (X ω) (0 : H)
        rw [dist_zero_right, dist_zero_right, dist_comm (c i) (X ω)] at htri
        linarith
      calc ‖c i‖ ≤ ‖X ω‖ + dist (X ω) (c i) := hstep
        _ ≤ C + 1 := by linarith [hC ω, hdist]
        _ ≤ |C| + 1 := by linarith [le_abs_self C]
    · push_neg at h
      have hzero : ∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0) = 0 := by
        have h0 : ∀ b ∈ Finset.range (n + 1), b ≠ 0 →
            (if X ω ∈ D n b then c b else 0) = 0 := by
          intro b hb _
          rw [if_neg (h b hb)]
        have h1 : 0 ∉ Finset.range (n + 1) → (if X ω ∈ D n 0 then c 0 else 0) = 0 := by
          intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
        rw [Finset.sum_eq_single (a := 0) h0 h1,
          if_neg (h 0 (Finset.mem_range.mpr (Nat.succ_pos n)))]
      rw [hzero, norm_zero]
      linarith [abs_nonneg C]
  have hconv : ∀ᵐ ω ∂mu,
      Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0))
        atTop (nhds (X ω)) := by
    refine hSae.mono (fun ω hω => ?_)
    have hcl : X ω ∈ closure (Set.range c) := closure_mono hc (hST hω)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨i, hi⟩ : ∃ i, dist (X ω) (c i) < min ε 1 := by
      obtain ⟨b, hb, hdist⟩ :=
        Metric.mem_closure_iff.mp hcl (min ε 1) (lt_min hε one_pos)
      obtain ⟨i, rfl⟩ := hb
      exact ⟨i, hdist⟩
    refine ⟨i, fun n hn => ?_⟩
    have hi_range : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have hi1 : dist (X ω) (c i) ≤ 1 := le_of_lt (lt_of_lt_of_le hi (min_le_right ε 1))
    obtain ⟨j, hjmem, hjD⟩ := hexists n (X ω) ⟨i, hi_range, hi1⟩
    have hsum := hsum_single n (X ω) j hjmem hjD
    have hjD' := (hDmem n j (X ω)).mp hjD
    have hjle : dist (X ω) (c j) ≤ dist (X ω) (c i) := by
      rcases lt_trichotomy j i with hlt | heq | hgt
      · exact hjD'.2.2 i hi_range hlt
      · rw [heq]
      · exact le_of_lt (hjD'.2.1 i (Finset.mem_range.mpr hgt))
    rw [hsum, dist_comm]
    exact lt_of_le_of_lt hjle (lt_of_lt_of_le hi (min_le_left ε 1))
  exact ⟨c, D, hmeas, hbound, hconv⟩
  /- @proof-region region.target-node.session.1b7a4e23c2c9fd13 end -/

end Statlib.Imported
end

