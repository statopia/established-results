import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9

open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem closed_boxes_control_rectangle_distance_a5776517 : ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ℕ} (W : Ω → Fin p → ℝ) (Z : ΩG → Fin p → ℝ)
    (hW : Measurable W) (hZ : Measurable Z) (D : ℝ) (hD : 0 ≤ D)
    (hbox : ∀ l u : Fin p → ℝ,
      let B : Set (Fin p → ℝ) := Set.pi Set.univ (fun j : Fin p => Set.Icc (l j) (u j))
      |P.real (W ⁻¹' B) - Q.real (Z ⁻¹' B)| ≤ D),
    Statlib.Imported.theorem1RectangleDistance P Q W Z ≤ D := by
  /- @proof-region region.target-node.session.777b2b20f71e36d3 begin -/
  classical
  intro Ω ΩG _ _ P Q _ _ p W Z hW hZ D hD hbox
  unfold theorem1RectangleDistance
  apply csSup_le
  · refine ⟨_, ⟨Set.pi Set.univ (fun _ : Fin p => (Set.univ : Set ℝ)), ?_, rfl⟩⟩
    exact ⟨_, fun _ => Set.ordConnected_univ, rfl⟩
  rintro _ ⟨A, ⟨I, hI, rfl⟩, rfl⟩
  by_cases hA : (Set.pi Set.univ I).Nonempty
  · obtain ⟨c, hc⟩ := hA
    have hseq : ∀ j : Fin p, ∃ f : ℕ → ℝ, (∀ n, f n ∈ I j) ∧
        (∀ x ∈ I j, (∃ n, f n ≤ x) ∧ (∃ n, x ≤ f n)) := by
      intro j
      let S := I j
      have hS : S.OrdConnected := hI j
      have hcj : c j ∈ S := Set.mem_pi.mp hc j (by simp)
      let L : Set ℝ := {x ∈ S | ∀ y ∈ S, x ≤ y}
      let U : Set ℝ := {x ∈ S | ∀ y ∈ S, y ≤ x}
      let R : Set ℝ := Set.range (fun q : ℚ => (q : ℝ)) ∩ S
      let E := insert (c j) ((R ∪ L) ∪ U)
      have hL : L.Subsingleton := by
        intro a ha b hb
        exact le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)
      have hU : U.Subsingleton := by
        intro a ha b hb
        exact le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)
      have hR : R.Countable := (Set.countable_range _).mono (fun _ hx => hx.1)
      have hE : E.Countable := ((hR.union hL.countable).union hU.countable).insert _
      have hES : E ⊆ S := by
        rintro y (rfl | ((hy | hy) | hy))
        · exact hcj
        · exact hy.2
        · exact hy.1
        · exact hy.1
      obtain ⟨f, hf⟩ := hE.exists_eq_range ⟨c j, by simp [E]⟩
      refine ⟨f, fun n => hES (by rw [hf]; exact ⟨n, rfl⟩), ?_⟩
      intro x hx
      have hbracket : (∃ y ∈ E, y ≤ x) ∧ (∃ y ∈ E, x ≤ y) := by
        constructor
        · by_cases hl : x ∈ L
          · exact ⟨x, Or.inr (Or.inl (Or.inr hl)), le_rfl⟩
          · have he : ∃ y ∈ S, y < x := by
              by_contra hn
              exact hl ⟨hx, fun y hy => le_of_not_gt (fun h => hn ⟨y, hy, h⟩)⟩
            obtain ⟨y, hy, hyx⟩ := he
            obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn hyx
            exact ⟨q, Or.inr (Or.inl (Or.inl ⟨⟨q, rfl⟩,
              hS.out hy hx ⟨hyq.le, hqx.le⟩⟩)), hqx.le⟩
        · by_cases hu : x ∈ U
          · exact ⟨x, Or.inr (Or.inr hu), le_rfl⟩
          · have he : ∃ y ∈ S, x < y := by
              by_contra hn
              exact hu ⟨hx, fun y hy => le_of_not_gt (fun h => hn ⟨y, hy, h⟩)⟩
            obtain ⟨y, hy, hxy⟩ := he
            obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
            exact ⟨q, Or.inr (Or.inl (Or.inl ⟨⟨q, rfl⟩,
              hS.out hx hy ⟨hxq.le, hqy.le⟩⟩)), hxq.le⟩
      rw [hf] at hbracket
      obtain ⟨⟨_, ⟨a, rfl⟩, ha⟩, ⟨_, ⟨b, rfl⟩, hb⟩⟩ := hbracket
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    choose f hf hbr using hseq
    let l (j : Fin p) (n : ℕ) : ℝ := Nat.rec (f j 0) (fun k r => min r (f j (k + 1))) n
    let u (j : Fin p) (n : ℕ) : ℝ := Nat.rec (f j 0) (fun k r => max r (f j (k + 1))) n
    have hl (j : Fin p) : Antitone (l j) := by
      intro m n hmn
      exact monotone_nat_of_le_succ (α := ℝᵒᵈ) (f := l j)
        (fun k => min_le_left (l j k) (f j (k + 1))) hmn
    have hu (j : Fin p) : Monotone (u j) := by
      apply monotone_nat_of_le_succ
      intro n
      exact le_max_iff.mpr (Or.inl le_rfl)
    have hlmem (j : Fin p) (n : ℕ) : l j n ∈ I j := by
      induction n with
      | zero => exact hf j 0
      | succ n ih =>
        change min (l j n) (f j (n + 1)) ∈ I j
        rw [min_def]
        split
        · exact ih
        · exact hf j (n + 1)
    have humem (j : Fin p) (n : ℕ) : u j n ∈ I j := by
      induction n with
      | zero => exact hf j 0
      | succ n ih =>
        change max (u j n) (f j (n + 1)) ∈ I j
        rw [max_def]
        split
        · exact hf j (n + 1)
        · exact ih
    have hbounds (j : Fin p) (n : ℕ) : l j n ≤ f j n ∧ f j n ≤ u j n := by
      cases n with
      | zero => exact ⟨le_rfl, le_rfl⟩
      | succ n => exact ⟨min_le_right _ _, le_max_iff.mpr (Or.inr le_rfl)⟩
    let B (n : ℕ) : Set (Fin p → ℝ) := Set.pi Set.univ (fun j => Set.Icc (l j n) (u j n))
    have hmono : Monotone B := by
      intro m n hmn x hx
      apply Set.mem_pi.mpr
      intro j hj
      obtain ⟨hlo, hhi⟩ := Set.mem_pi.mp hx j hj
      exact ⟨(hl j hmn).trans hlo, hhi.trans (hu j hmn)⟩
    have hcover : (⋃ n, B n) = Set.pi Set.univ I := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_pi.mpr fun j hj =>
          (hI j).out (hlmem j n) (humem j n) (Set.mem_pi.mp hn j hj)
      · intro x hx
        have he (j : Fin p) : ∃ a b : ℕ, f j a ≤ x j ∧ x j ≤ f j b := by
          obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hbr j _ (Set.mem_pi.mp hx j (Set.mem_univ j))
          exact ⟨a, b, ha, hb⟩
        choose a b ha hb using he
        let N := (Finset.univ : Finset (Fin p)).sup (fun j => max (a j) (b j))
        apply Set.mem_iUnion.mpr
        refine ⟨N, Set.mem_pi.mpr fun j _ => ?_⟩
        have hj : max (a j) (b j) ≤ N :=
          Finset.le_sup (f := fun k => max (a k) (b k)) (Finset.mem_univ j)
        have haN : a j ≤ N := (le_max_iff.mpr (Or.inl le_rfl)).trans hj
        have hbN : b j ≤ N := (le_max_iff.mpr (Or.inr le_rfl)).trans hj
        exact ⟨(hl j haN).trans ((hbounds j (a j)).1.trans (ha j)),
          (hb j).trans ((hbounds j (b j)).2.trans (hu j hbN))⟩
    have hlimP : Filter.Tendsto (fun n => P.real (W ⁻¹' B n)) Filter.atTop
        (nhds (P.real (W ⁻¹' Set.pi Set.univ I))) := by
      have hM : Monotone (fun n => W ⁻¹' B n) := fun _ _ hmn => Set.preimage_mono (hmono hmn)
      have h := tendsto_measure_iUnion_atTop (μ := P) hM
      rw [← Set.preimage_iUnion, hcover] at h
      exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp h
    have hlimQ : Filter.Tendsto (fun n => Q.real (Z ⁻¹' B n)) Filter.atTop
        (nhds (Q.real (Z ⁻¹' Set.pi Set.univ I))) := by
      have hM : Monotone (fun n => Z ⁻¹' B n) := fun _ _ hmn => Set.preimage_mono (hmono hmn)
      have h := tendsto_measure_iUnion_atTop (μ := Q) hM
      rw [← Set.preimage_iUnion, hcover] at h
      exact (ENNReal.tendsto_toReal (measure_ne_top Q _)).comp h
    change |P.real (W ⁻¹' Set.pi Set.univ I) - Q.real (Z ⁻¹' Set.pi Set.univ I)| ≤ D
    exact le_of_tendsto' ((hlimP.sub hlimQ).abs) (fun n => hbox (fun j => l j n) (fun j => u j n))
  · have he : Set.pi Set.univ I = ∅ := by
      ext x
      exact iff_of_false (fun hx => hA ⟨x, hx⟩) (by simp)
    simpa [he] using hD
  /- @proof-region region.target-node.session.777b2b20f71e36d3 end -/

end Statlib.Imported

