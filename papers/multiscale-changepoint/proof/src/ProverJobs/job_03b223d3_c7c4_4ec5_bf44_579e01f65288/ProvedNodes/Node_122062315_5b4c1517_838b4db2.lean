import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem iid_terminal_sum_fourth_moment_5b4c1517 : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (h : ℕ) (Y : Fin h → Omega → ℝ)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hYMeas : ∀ i : Fin h, Measurable (Y i))
    (hYIndep : iIndepFun Y P)
    (hYLaw : ∀ i : Fin h, Measure.map (Y i) P = F)
    (hMean : (∫ x : ℝ, x ∂F) = 0)
    (hSecond : (∫ x : ℝ, x ^ (2 : ℕ) ∂F) = 1)
    (hFourthInt : Integrable (fun x : ℝ => |x| ^ (4 : ℕ)) F)
    (C : ℝ) (hC : 3 ≤ C)
    (hFourthBound : (∫ x : ℝ, |x| ^ (4 : ℕ) ∂F) ≤ C),
    let T : Omega → ℝ := fun w => ∑ i : Fin h, Y i w
    Integrable (fun w : Omega => T w ^ (4 : ℕ)) P ∧
      (∫ w : Omega, T w ^ (4 : ℕ) ∂P) ≤ C * (h : ℝ) ^ (2 : ℕ) := by
  /- @proof-region region.target-node.session.fb6fb58647458c4d begin -/
  classical
  intro Omega mOmega P instP h Y F instF hYMeas hYIndep hYLaw hMean hSecond
    hFourthInt C hC hFourthBound
  let S (s : Finset (Fin h)) (w : Omega) : ℝ := ∑ i ∈ s, Y i w
  have habs4 (x : ℝ) : |x| ^ (4 : ℕ) = x ^ (4 : ℕ) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]
      ring
  have hpowMeas (k : ℕ) : Measurable (fun x : ℝ => x ^ k) := measurable_id.pow_const k
  have htransport (i : Fin h) (k : ℕ) :
      (∫ w, Y i w ^ k ∂P) = ∫ x : ℝ, x ^ k ∂F := by
    rw [← hYLaw i]
    exact (integral_map (hYMeas i).aemeasurable (hpowMeas k).aestronglyMeasurable).symm
  have hYi4 (i : Fin h) : Integrable (fun w => Y i w ^ (4 : ℕ)) P := by
    have hi : Integrable (fun x : ℝ => x ^ (4 : ℕ)) (Measure.map (Y i) P) := by
      rw [hYLaw i]
      simpa only [habs4] using hFourthInt
    exact (integrable_map_measure (hpowMeas 4).aestronglyMeasurable
      (hYMeas i).aemeasurable).mp hi
  have hYi1 (i : Fin h) : (∫ w, Y i w ∂P) = 0 := by
    simpa only [pow_one, hMean] using htransport i 1
  have hYi2 (i : Fin h) : (∫ w, Y i w ^ (2 : ℕ) ∂P) = 1 :=
    (htransport i 2).trans hSecond
  have hYi4bound (i : Fin h) : (∫ w, Y i w ^ (4 : ℕ) ∂P) ≤ C := by
    rw [htransport]
    simpa only [habs4] using hFourthBound
  have hlower (f : Omega → ℝ) (hf : Measurable f)
      (hf4 : Integrable (fun w => f w ^ (4 : ℕ)) P) (k : ℕ) (hk : k ≤ 4) :
      Integrable (fun w => f w ^ k) P := by
    refine ((integrable_const (μ := P) (1 : ℝ)).add hf4).mono
      (hf.pow_const k).aestronglyMeasurable ?_
    filter_upwards with w
    change ‖f w ^ k‖ ≤ ‖1 + f w ^ (4 : ℕ)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + f w ^ (4 : ℕ)), ← habs4]
    rcases le_total |f w| 1 with hw | hw
    · have hb : |f w| ^ k ≤ 1 := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ]
          calc
            |f w| ^ k * |f w| ≤ 1 * 1 := by gcongr; exact ih (by omega)
            _ = 1 := by ring
      calc
        |f w ^ k| = |f w| ^ k := by exact abs_pow (f w) k
        _ ≤ 1 := hb
        _ ≤ 1 + |f w| ^ (4 : ℕ) := by linarith [show 0 ≤ |f w| ^ (4 : ℕ) by positivity]
    · rw [abs_pow]
      have hb : |f w| ^ k ≤ |f w| ^ (4 : ℕ) := by gcongr <;> assumption
      linarith
  have hSMeas (s : Finset (Fin h)) : Measurable (S s) :=
    Finset.measurable_sum s (fun i _ => hYMeas i)
  have hSInsert (s : Finset (Fin h)) (i : Fin h) (hi : i ∉ s) (w : Omega) :
      S (insert i s) w = S s w + Y i w := by
    simp only [S, Finset.sum_insert hi, add_comm]
  have hsteps (s : Finset (Fin h)) :
      Integrable (fun w => S s w ^ (4 : ℕ)) P ∧
      (∫ w, S s w ∂P) = 0 ∧
      (∫ w, S s w ^ (2 : ℕ) ∂P) = (s.card : ℝ) ∧
      (∫ w, S s w ^ (4 : ℕ) ∂P) ≤ C * (s.card : ℝ) ^ (2 : ℕ) := by
    induction s using Finset.induction_on with
    | empty => simp [S]
    | @insert i s hi ih =>
      obtain ⟨hs4, hs1, hs2, hs4bound⟩ := ih
      have hInd : IndepFun (S s) (Y i) P := by
        have heq : (∑ j ∈ s, Y j) = S s := by
          funext w
          exact Finset.sum_apply w s Y
        rw [← heq]
        exact hYIndep.indepFun_finset_sum_of_notMem hYMeas hi
      have hsP (a : ℕ) (ha : a ≤ 4) : Integrable (fun w => S s w ^ a) P :=
        hlower (S s) (hSMeas s) hs4 a ha
      have hyP (b : ℕ) (hb : b ≤ 4) : Integrable (fun w => Y i w ^ b) P :=
        hlower (Y i) (hYMeas i) (hYi4 i) b hb
      have hIndP (a b : ℕ) : IndepFun (fun w => S s w ^ a) (fun w => Y i w ^ b) P :=
        hInd.comp (hpowMeas a) (hpowMeas b)
      have hmix (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) :
          Integrable (fun w => S s w ^ a * Y i w ^ b) P :=
        (hIndP a b).integrable_mul (hsP a ha) (hyP b hb)
      have hEmix (a b : ℕ) :
          (∫ w, S s w ^ a * Y i w ^ b ∂P) =
            (∫ w, S s w ^ a ∂P) * (∫ w, Y i w ^ b ∂P) :=
        (hIndP a b).integral_mul_eq_mul_integral
          ((hSMeas s).pow_const a).aestronglyMeasurable
          ((hYMeas i).pow_const b).aestronglyMeasurable
      have h11 : (∫ w, S s w ^ (1 : ℕ) * Y i w ^ (1 : ℕ) ∂P) = 0 := by
        rw [hEmix]
        simp only [pow_one, hs1, zero_mul]
      have h31 : (∫ w, S s w ^ (3 : ℕ) * Y i w ^ (1 : ℕ) ∂P) = 0 := by
        rw [hEmix]
        simp only [pow_one, hYi1, mul_zero]
      have h22 : (∫ w, S s w ^ (2 : ℕ) * Y i w ^ (2 : ℕ) ∂P) = (s.card : ℝ) := by
        rw [hEmix, hs2, hYi2, mul_one]
      have h13 : (∫ w, S s w ^ (1 : ℕ) * Y i w ^ (3 : ℕ) ∂P) = 0 := by
        rw [hEmix]
        simp only [pow_one, hs1, zero_mul]
      have hp31 := (hmix 3 1 (by decide) (by decide)).const_mul 4
      have hp22 := (hmix 2 2 (by decide) (by decide)).const_mul 6
      have hp13 := (hmix 1 3 (by decide) (by decide)).const_mul 4
      have hpoly4 : (fun w => S (insert i s) w ^ (4 : ℕ)) = fun w =>
          ((S s w ^ (4 : ℕ) + 4 * (S s w ^ (3 : ℕ) * Y i w ^ (1 : ℕ))) +
            6 * (S s w ^ (2 : ℕ) * Y i w ^ (2 : ℕ))) +
            4 * (S s w ^ (1 : ℕ) * Y i w ^ (3 : ℕ)) + Y i w ^ (4 : ℕ) := by
        funext w
        rw [hSInsert s i hi]
        ring
      have hs31 : Integrable (fun w => S s w ^ (4 : ℕ) +
          4 * (S s w ^ (3 : ℕ) * Y i w ^ (1 : ℕ))) P := hs4.add hp31
      have hs22 : Integrable (fun w => S s w ^ (4 : ℕ) +
          4 * (S s w ^ (3 : ℕ) * Y i w ^ (1 : ℕ)) +
          6 * (S s w ^ (2 : ℕ) * Y i w ^ (2 : ℕ))) P := hs31.add hp22
      have hs13 : Integrable (fun w => S s w ^ (4 : ℕ) +
          4 * (S s w ^ (3 : ℕ) * Y i w ^ (1 : ℕ)) +
          6 * (S s w ^ (2 : ℕ) * Y i w ^ (2 : ℕ)) +
          4 * (S s w ^ (1 : ℕ) * Y i w ^ (3 : ℕ))) P := hs22.add hp13
      have hE4 : (∫ w, S (insert i s) w ^ (4 : ℕ) ∂P) =
          (∫ w, S s w ^ (4 : ℕ) ∂P) + 6 * (s.card : ℝ) +
            ∫ w, Y i w ^ (4 : ℕ) ∂P := by
        rw [hpoly4, integral_add hs13 (hYi4 i), integral_add hs22 hp13,
          integral_add hs31 hp22, integral_add hs4 hp31]
        simp only [integral_const_mul, h31, h22, h13, mul_zero, add_zero]
      have hcast : ((insert i s).card : ℝ) = (s.card : ℝ) + 1 := by
        simp [Finset.card_insert_of_notMem hi]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpoly4]
        exact hs13.add (hYi4 i)
      · simp only [hSInsert s i hi]
        have hs := hsP 1 (by decide)
        have hy := hyP 1 (by decide)
        simp only [pow_one] at hs hy
        rw [integral_add hs hy, hs1, hYi1, add_zero]
      · have hpoly2 : (fun w => S (insert i s) w ^ (2 : ℕ)) = fun w =>
            S s w ^ (2 : ℕ) + 2 * (S s w ^ (1 : ℕ) * Y i w ^ (1 : ℕ)) +
              Y i w ^ (2 : ℕ) := by
          funext w
          rw [hSInsert s i hi]
          ring
        have hp11 := (hmix 1 1 (by decide) (by decide)).const_mul 2
        have hs := hsP 2 (by decide)
        have hs11 : Integrable (fun w => S s w ^ (2 : ℕ) +
            2 * (S s w ^ (1 : ℕ) * Y i w ^ (1 : ℕ))) P := hs.add hp11
        rw [hpoly2, integral_add hs11 (hyP 2 (by decide)), integral_add hs hp11,
          integral_const_mul, hs2, h11, hYi2, hcast] <;> ring
      · rw [hE4, hcast]
        have hc : 0 ≤ (s.card : ℝ) := by positivity
        have hcross : 0 ≤ (C - 3) * (s.card : ℝ) := mul_nonneg (by linarith) hc
        nlinarith [hYi4bound i]
  change Integrable (fun w => S Finset.univ w ^ (4 : ℕ)) P ∧
    (∫ w, S Finset.univ w ^ (4 : ℕ) ∂P) ≤ C * (h : ℝ) ^ (2 : ℕ)
  obtain ⟨hInt, _, _, hBound⟩ := hsteps Finset.univ
  exact ⟨hInt, by simpa only [Finset.card_univ, Fintype.card_fin] using hBound⟩
  /- @proof-region region.target-node.session.fb6fb58647458c4d end -/

end Statlib.Imported

