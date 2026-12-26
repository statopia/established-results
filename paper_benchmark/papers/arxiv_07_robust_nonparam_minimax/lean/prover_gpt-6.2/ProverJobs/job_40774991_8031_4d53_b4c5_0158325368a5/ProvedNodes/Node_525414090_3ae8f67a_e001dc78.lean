import Lean
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Vocabulary
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Base

import Mathlib.Analysis.Convex.Star
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace PaperProofTasks.job_40774991_8031_4d53_b4c5_0158325368a5
open MeasureTheory ProbabilityTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_40774991_8031_4d53_b4c5_0158325368a5.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_525414090_3ae8f67a : ∀ (p : ℕ) (X : Set (EuclideanSpace ℝ (Fin p))) (hX : MeasurableSet X)
    (PX : Measure (T311X X)) [IsProbabilityMeasure PX]
    (F : Set (T311X X → ℝ)) (hStar : T311Star F)
    (hF : ∀ (f : T311X X → ℝ), f ∈ F → Measurable f ∧ MemLp f 2 PX)
    (c r R : ℝ) (hc : 0 < c) (hr : 0 < r) (hrR : r ≤ R),
    t311LocalPacking (t311Dist PX) F R c ≤ t311LocalPacking (t311Dist PX) F r c := by
  /- @proof-region region.external.b011eaad1bb6d081cc248339392a4d1d begin -/
  classical
  intro p X hX PX inst F hStar hF c r R hc hr hrR
  obtain ⟨fc, hfc, hscale⟩ := hStar
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  let t : ℝ := r / R
  have ht : 0 < t := div_pos hr hR
  have htR : t * R = r := div_mul_cancel₀ r hR.ne'
  have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.le, (div_le_one hR).2 hrR⟩
  let S : (T311X X → ℝ) ↪ (T311X X → ℝ) :=
    ⟨fun f x => (1 - t) * fc x + t * f x, by
      intro f g h
      funext x
      have hx : (1 - t) * fc x + t * f x = (1 - t) * fc x + t * g x := congrFun h x
      apply mul_left_cancel₀ ht.ne'
      linarith only [hx]⟩
  have hSF (f : T311X X → ℝ) (hf : f ∈ F) : S f ∈ F := hscale f hf t htI
  have hD (f g : T311X X → ℝ) :
      t311Dist PX (S f) (S g) = t * t311Dist PX f g := by
    have heq : (fun x => (S f x - S g x) ^ (2 : ℕ)) =
        (fun x => t ^ (2 : ℕ) * (f x - g x) ^ (2 : ℕ)) := by
      funext x
      change ((1 - t) * fc x + t * f x - ((1 - t) * fc x + t * g x)) ^ 2 = _
      ring
    unfold t311Dist
    rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  unfold t311LocalPacking
  refine iSup_le (fun u => iSup_le (fun P => ?_))
  let u' : {f : T311X X → ℝ // f ∈ F} := ⟨S u.val, hSF u.val u.property⟩
  have hP : T311Packing (t311Dist PX) (t311Ball (t311Dist PX) F u'.val r) (r / c)
      (P.val.map S) := by
    constructor
    · intro v hv
      change v ∈ P.val.map S at hv
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hv
      have hfB : f ∈ t311Ball (t311Dist PX) F u.val R := P.property.1 hf
      change f ∈ F ∧ t311Dist PX u.val f ≤ R at hfB
      change S f ∈ F ∧ t311Dist PX (S u.val) (S f) ≤ r
      refine ⟨hSF f hfB.1, ?_⟩
      rw [hD, ← htR]
      exact mul_le_mul_of_nonneg_left hfB.2 ht.le
    · intro v w hv hw hvw
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hw
      have hfg : f ≠ g := by
        intro h
        exact hvw (congrArg (fun a => S a) h)
      calc
        r / c = t * (R / c) := by rw [← mul_div_assoc, htR]
        _ ≤ t * t311Dist PX f g := mul_le_mul_of_nonneg_left (P.property.2 f g hf hg hfg) ht.le
        _ = t311Dist PX (S f) (S g) := (hD f g).symm
  refine le_iSup_of_le u' (le_iSup_of_le ⟨P.val.map S, hP⟩ ?_)
  change (P.val.card : ℕ∞) ≤ ((P.val.map S).card : ℕ∞)
  rw [Finset.card_map]
  /- @proof-region region.external.b011eaad1bb6d081cc248339392a4d1d end -/

end Statlib.Imported

