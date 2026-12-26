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
theorem euclidean_unit_sphere_finset_net_9e6907d5 : ∀ (d : ℕ) (eps : ℝ) (hEps : 0 < eps),
    ∃ T : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ u : EuclideanSpace ℝ (Fin d), u ∈ T → ‖u‖ = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
        ∃ u : EuclideanSpace ℝ (Fin d), u ∈ T ∧ ‖x - u‖ ≤ eps) ∧
      (T.card : ℝ) ≤ (1 + 2 / eps) ^ d := by
  /- @proof-region region.target-node.session.d9bfba00c64be340 begin -/
  intro d eps hEps
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let r : ℝ := eps / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let μ : Measure E := Measure.addHaar
  let c : ℝ := (μ (Metric.ball 0 1)).toReal
  have hcfinite : μ (Metric.ball 0 1) < ⊤ := measure_ball_lt_top
  have hcpos : 0 < μ (Metric.ball 0 1) := Metric.measure_ball_pos μ 0 (by norm_num)
  have hball (x : E) (s : ℝ) (hs : 0 < s) :
      (μ (Metric.ball x s)).toReal = s ^ d * c := by
    rw [Measure.addHaar_ball_of_pos μ x hs, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le _)]
  let Good (T : Finset E) : Prop :=
    (∀ x ∈ T, ‖x‖ = 1) ∧ (↑T : Set E).Pairwise (fun x y => eps < dist x y)
  have hbound (T : Finset E) (hT : Good T) : (T.card : ℝ) ≤ (1 + 2 / eps) ^ d := by
    have hdis : (↑T : Set E).PairwiseDisjoint (fun x => Metric.ball x r) := by
      intro x hx y hy hxy
      refine Set.disjoint_left.mpr ?_
      intro z hz₁ hz₂
      have hzx : dist z x < r := hz₁
      have hzy : dist z y < r := hz₂
      have ht := dist_triangle x z y
      rw [dist_comm x z] at ht
      have hsep := hT.2 hx hy hxy
      dsimp [r] at hzx hzy
      linarith
    have hsub : (⋃ x ∈ T, Metric.ball x r) ⊆ Metric.ball (0 : E) (1 + r) := by
      intro z hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨x, hx, hzx⟩ := hz
      change dist z 0 < 1 + r
      have hzx' : dist z x < r := hzx
      have hx' : dist x 0 = 1 := by simpa using hT.1 x hx
      linarith [dist_triangle z x 0]
    have hsum := measure_biUnion_finset (μ := μ) hdis (fun _ _ => measurableSet_ball)
    have hle := ENNReal.toReal_mono measure_ball_ne_top (measure_mono (μ := μ) hsub)
    rw [hsum, ENNReal.toReal_sum (fun _ _ => measure_ball_ne_top),
      hball 0 (1 + r) (by positivity)] at hle
    simp only [hball _ r hr, Finset.sum_const, nsmul_eq_mul] at hle
    have hc : 0 < c := ENNReal.toReal_pos hcpos.ne' hcfinite.ne
    have hmul : (T.card : ℝ) * r ^ d ≤ (1 + r) ^ d :=
      le_of_mul_le_mul_right (by simpa only [mul_assoc] using hle) hc
    have hratio : (1 + r) / r = 1 + 2 / eps := by
      dsimp [r]
      field_simp [hEps.ne']
      <;> ring
    rw [← hratio, div_pow]
    exact (le_div_iff₀ (pow_pos hr _)).2 hmul
  let N : ℕ := ⌊(1 + 2 / eps) ^ d⌋₊
  let P (n : ℕ) : Prop := ∃ T : Finset E, Good T ∧ T.card = n
  have hzero : P 0 := by
    refine ⟨∅, ⟨?_, ?_⟩, rfl⟩
    · intro x hx
      exact (Finset.notMem_empty x hx).elim
    · intro x hx
      exact (Finset.notMem_empty x hx).elim
  let n := Nat.findGreatest P N
  have hn : P n := Nat.findGreatest_spec (Nat.zero_le N) hzero
  obtain ⟨T, hT, hcard⟩ := hn
  have hmax (U : Finset E) (hU : Good U) : U.card ≤ n :=
    Nat.le_findGreatest (Nat.le_floor (hbound U hU)) ⟨U, hU, rfl⟩
  refine ⟨T, hT.1, ?_, hbound T hT⟩
  intro x hx
  by_contra hmiss
  have hfar (u : E) (hu : u ∈ T) : eps < dist x u := by
    rw [dist_eq_norm]
    exact lt_of_not_ge (fun h => hmiss ⟨u, hu, h⟩)
  have hxT : x ∉ T := by
    intro h
    have hh := hfar x h
    simp at hh
    linarith
  have hins : Good (insert x T) := by
    constructor
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hx
      · exact hT.1 u hu
    · intro u hu v hv huv
      change u ∈ insert x T at hu
      change v ∈ insert x T at hv
      rcases Finset.mem_insert.mp hu with hux | hu
      · subst u
        rcases Finset.mem_insert.mp hv with hvx | hv
        · exact (huv hvx.symm).elim
        · exact hfar v hv
      · rcases Finset.mem_insert.mp hv with hvx | hv
        · subst v
          rw [dist_comm]
          exact hfar u hu
        · exact hT.2 hu hv huv
  have hh := hmax (insert x T) hins
  rw [Finset.card_insert_of_notMem hxT, hcard] at hh
  omega
  /- @proof-region region.target-node.session.d9bfba00c64be340 end -/

end

end Statlib.Imported

