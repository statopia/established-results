import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem euclidean_unit_sphere_net_card_8c6ff2f9 : ∀ (k : ℕ) (eps : ℝ) (hEps : 0 < eps),
    ∃ T : Finset (EuclideanSpace ℝ (Fin k)),
      (∀ t : EuclideanSpace ℝ (Fin k), t ∈ T → ‖t‖ = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 →
        ∃ t : EuclideanSpace ℝ (Fin k), t ∈ T ∧ ‖x - t‖ ≤ eps) ∧
      (T.card : ℝ) ≤ (1 + 2 / eps) ^ k := by
  /- @proof-region region.target-node.session.ab85cba65311a573 begin -/
  classical
  intro k eps hEps
  cases k with
  | zero =>
    refine ⟨∅, by simp, ?_, by simp⟩
    intro x hx
    have hx0 : x = 0 := Subsingleton.elim _ _
    simp [hx0] at hx
  | succ n =>
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let Good (P : Finset E) : Prop :=
      (∀ t ∈ P, ‖t‖ = 1) ∧ (↑P : Set E).Pairwise (fun x y => eps < dist x y)
    let B : ℝ := (1 + 2 / eps) ^ (n + 1)
    have hpack (P : Finset E) (hP : Good P) : (P.card : ℝ) ≤ B := by
      let r : ℝ := eps / 2
      have hr : 0 < r := by dsimp [r]; positivity
      let μ : Measure E := Measure.addHaar
      let D : Set E := Metric.ball 0 (1 + r)
      let U : Set E := ⋃ t ∈ P, Metric.ball t r
      have hdis : (↑P : Set E).PairwiseDisjoint (fun t => Metric.ball t r) := by
        intro a ha b hb hab
        apply Metric.ball_disjoint_ball
        have hd := hP.2 ha hb hab
        dsimp [r]
        linarith
      have hsub : U ⊆ D := by
        intro y hy
        change y ∈ ⋃ t ∈ P, Metric.ball t r at hy
        simp only [Set.mem_iUnion] at hy
        obtain ⟨t, ht, hy⟩ := hy
        change y ∈ Metric.ball 0 (1 + r)
        have hyt := Metric.mem_ball.mp hy
        have ht0 : dist t 0 = 1 := (dist_zero_right t).trans (hP.1 t ht)
        exact Metric.mem_ball.mpr ((dist_triangle y t 0).trans_lt (by linarith))
      have hunion : μ U = ∑ _t ∈ P, μ (Metric.ball 0 r) := by
        change μ (⋃ t ∈ P, Metric.ball t r) = _
        rw [measure_biUnion_finset hdis (fun _ _ => Metric.isOpen_ball.measurableSet)]
        simp only [Measure.addHaar_ball_center μ]
      have hle : (P.card : ENNReal) * μ (Metric.ball 0 r) ≤ μ D := by
        simpa only [hunion, Finset.sum_const, nsmul_eq_mul] using
          (measure_mono (μ := μ) hsub)
      have hfin : μ D ≠ ⊤ := measure_ball_lt_top.ne
      have hfinr : μ (Metric.ball 0 r) ≠ ⊤ := measure_ball_lt_top.ne
      have hv : 0 < (μ (Metric.ball 0 r)).toReal :=
        ENNReal.toReal_pos
          (Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self hr⟩).ne' hfinr
      have hscale : μ D = ENNReal.ofReal B * μ (Metric.ball 0 r) := by
        have heq : 1 + r = (1 + 2 / eps) * r := by
          dsimp [r]
          field_simp [hEps.ne']
          <;> ring
        change μ (Metric.ball 0 (1 + r)) = _
        rw [heq, μ.addHaar_ball_mul 0 (by positivity), show Module.finrank ℝ E = n + 1 from
          finrank_euclideanSpace_fin]
      have hreal := ENNReal.toReal_mono hfin hle
      rw [hscale, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (show 0 ≤ B by dsimp [B]; positivity)] at hreal
      nlinarith
    let A (m : ℕ) : Prop := ∃ P : Finset E, Good P ∧ P.card = m
    have hA0 : A 0 := ⟨∅, by simp [Good, Set.Pairwise], rfl⟩
    obtain ⟨T, hT, hcT⟩ : A (Nat.findGreatest A ⌈B⌉₊) :=
      Nat.findGreatest_spec (Nat.zero_le _) hA0
    have hmax (P : Finset E) (hP : Good P) : P.card ≤ T.card := by
      rw [hcT]
      apply Nat.le_findGreatest _ ⟨P, hP, rfl⟩
      exact_mod_cast (hpack P hP).trans (Nat.le_ceil B)
    refine ⟨T, hT.1, ?_, hpack T hT⟩
    intro x hx
    by_contra! hcover
    have hxT : x ∉ T := by
      intro h
      have hn := hcover x h
      simp [hEps.not_gt] at hn
    have hins : Good (insert x T) := by
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hx
        · exact hT.1 t ht
      · intro a ha b hb hab
        change a ∈ insert x T at ha
        change b ∈ insert x T at hb
        change eps < dist a b
        rcases Finset.mem_insert.mp ha with rfl | haT
        · rcases Finset.mem_insert.mp hb with rfl | hbT
          · exact (hab rfl).elim
          · simpa only [dist_eq_norm] using hcover b hbT
        · rcases Finset.mem_insert.mp hb with rfl | hbT
          · simpa only [dist_comm a b, dist_eq_norm] using hcover a haT
          · exact hT.2 haT hbT hab
    have hh := hmax (insert x T) hins
    rw [Finset.card_insert_of_notMem hxT] at hh
    omega
  /- @proof-region region.target-node.session.ab85cba65311a573 end -/

end

end Statlib.Imported

