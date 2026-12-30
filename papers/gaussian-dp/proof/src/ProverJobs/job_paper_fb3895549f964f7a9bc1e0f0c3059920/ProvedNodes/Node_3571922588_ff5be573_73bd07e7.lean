import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_3285079938_40f52182_a2c4e656

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem product_tradeoff_factor_invariance_ff5be573 : ∀ {n : ℕ} (hn : 0 < n)
    {Ω Ω' : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Ω' i)]
    (P Q : (i : Fin n) → Measure (Ω i))
    (R S : (i : Fin n) → Measure (Ω' i))
    (hP : ∀ i, IsProbabilityMeasure (P i))
    (hQ : ∀ i, IsProbabilityMeasure (Q i))
    (hR : ∀ i, IsProbabilityMeasure (R i))
    (hS : ∀ i, IsProbabilityMeasure (S i))
    (h : ∀ i : Fin n, ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 →
      tradeOff (P i) (Q i) a = tradeOff (R i) (S i) a),
    ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 →
      tradeOff (Measure.pi P) (Measure.pi Q) a =
        tradeOff (Measure.pi R) (Measure.pi S) a := by
  /- @proof-region region.target-node.session.f6df57c352cb1bef begin -/
  intro n
  induction n with
  | zero =>
      intro hn
      omega
  | succ n ih =>
      intro hn Ω Ω' instΩ instΩ' P Q R S hP hQ hR hS h a ha
      haveI : ∀ i, IsProbabilityMeasure (P i) := hP
      haveI : ∀ i, IsProbabilityMeasure (Q i) := hQ
      haveI : ∀ i, IsProbabilityMeasure (R i) := hR
      haveI : ∀ i, IsProbabilityMeasure (S i) := hS
      have htrade_mapP : ∀ {A B : Type _} [MeasurableSpace A] [MeasurableSpace B]
          (e : A ≃ᵐ B) (μ ν : Measure A) (t : ℝ),
          tradeOff (Measure.map (⇑e) μ) (Measure.map (⇑e) ν) t =
            tradeOff μ ν t := by
        intro A B mA mB e μ ν t
        unfold tradeOff
        congr 1
        ext y
        constructor
        · rintro ⟨φ, hφm, hbound, hPle, rfl⟩
          refine ⟨fun x => φ (e x), hφm.comp e.measurable, fun x => hbound (e x), ?_, ?_⟩
          · have hμ : (∫ x, φ (e x) ∂μ) = ∫ y, φ y ∂Measure.map (⇑e) μ :=
              (MeasureTheory.integral_map_equiv e φ).symm
            rw [hμ]
            exact hPle
          · have hν : (∫ x, φ (e x) ∂ν) = ∫ y, φ y ∂Measure.map (⇑e) ν :=
              (MeasureTheory.integral_map_equiv e φ).symm
            rw [hν]
        · rintro ⟨φ, hφm, hbound, hPle, rfl⟩
          refine ⟨fun y => φ (e.symm y), hφm.comp e.symm.measurable, ?_, ?_, ?_⟩
          · intro y
            exact hbound (e.symm y)
          · have hμ : (∫ y, φ (e.symm y) ∂Measure.map (⇑e) μ) = ∫ x, φ x ∂μ := by
              simpa using (MeasureTheory.integral_map_equiv e (fun y => φ (e.symm y)))
            rw [hμ]
            exact hPle
          · have hν : (∫ y, φ (e.symm y) ∂Measure.map (⇑e) ν) = ∫ x, φ x ∂ν := by
              simpa using (MeasureTheory.integral_map_equiv e (fun y => φ (e.symm y)))
            rw [hν]
      have htrade_mapR : ∀ {A B : Type _} [MeasurableSpace A] [MeasurableSpace B]
          (e : A ≃ᵐ B) (μ ν : Measure A) (t : ℝ),
          tradeOff (Measure.map (⇑e) μ) (Measure.map (⇑e) ν) t =
            tradeOff μ ν t := by
        intro A B mA mB e μ ν t
        unfold tradeOff
        congr 1
        ext y
        constructor
        · rintro ⟨φ, hφm, hbound, hPle, rfl⟩
          refine ⟨fun x => φ (e x), hφm.comp e.measurable, fun x => hbound (e x), ?_, ?_⟩
          · have hμ : (∫ x, φ (e x) ∂μ) = ∫ y, φ y ∂Measure.map (⇑e) μ :=
              (MeasureTheory.integral_map_equiv e φ).symm
            rw [hμ]
            exact hPle
          · have hν : (∫ x, φ (e x) ∂ν) = ∫ y, φ y ∂Measure.map (⇑e) ν :=
              (MeasureTheory.integral_map_equiv e φ).symm
            rw [hν]
        · rintro ⟨φ, hφm, hbound, hPle, rfl⟩
          refine ⟨fun y => φ (e.symm y), hφm.comp e.symm.measurable, ?_, ?_, ?_⟩
          · intro y
            exact hbound (e.symm y)
          · have hμ : (∫ y, φ (e.symm y) ∂Measure.map (⇑e) μ) = ∫ x, φ x ∂μ := by
              simpa using (MeasureTheory.integral_map_equiv e (fun y => φ (e.symm y)))
            rw [hμ]
            exact hPle
          · have hν : (∫ y, φ (e.symm y) ∂Measure.map (⇑e) ν) = ∫ x, φ x ∂ν := by
              simpa using (MeasureTheory.integral_map_equiv e (fun y => φ (e.symm y)))
            rw [hν]
      cases n with
      | zero =>
          letI : Unique (Fin (0 + 1)) := Fin.instUnique
          let e := MeasurableEquiv.piUnique Ω
          let e' := MeasurableEquiv.piUnique Ω'
          have hmapP : Measure.map (⇑e) (Measure.pi P) = P default := by
            simpa [e] using (measurePreserving_piUnique P).map_eq
          have hmapQ : Measure.map (⇑e) (Measure.pi Q) = Q default := by
            simpa [e] using (measurePreserving_piUnique Q).map_eq
          have hmapR : Measure.map (⇑e') (Measure.pi R) = R default := by
            simpa [e'] using (measurePreserving_piUnique R).map_eq
          have hmapS : Measure.map (⇑e') (Measure.pi S) = S default := by
            simpa [e'] using (measurePreserving_piUnique S).map_eq
          calc
            tradeOff (Measure.pi P) (Measure.pi Q) a =
                tradeOff (P default) (Q default) a := by
              rw [← hmapP, ← hmapQ]
              exact (htrade_mapP e (Measure.pi P) (Measure.pi Q) a).symm
            _ = tradeOff (R default) (S default) a := h default a ha
            _ = tradeOff (Measure.pi R) (Measure.pi S) a := by
              rw [← hmapR, ← hmapS]
              exact htrade_mapR e' (Measure.pi R) (Measure.pi S) a
      | succ k =>
          let Ptail : Measure ((j : Fin (k + 1)) → Ω j.succ) :=
            Measure.pi (fun j : Fin (k + 1) => P j.succ)
          let Qtail : Measure ((j : Fin (k + 1)) → Ω j.succ) :=
            Measure.pi (fun j : Fin (k + 1) => Q j.succ)
          let Rtail : Measure ((j : Fin (k + 1)) → Ω' j.succ) :=
            Measure.pi (fun j : Fin (k + 1) => R j.succ)
          let Stail : Measure ((j : Fin (k + 1)) → Ω' j.succ) :=
            Measure.pi (fun j : Fin (k + 1) => S j.succ)
          have htail : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
              tradeOff Ptail Qtail t = tradeOff Rtail Stail t := by
            intro t ht
            exact ih (Nat.succ_pos k)
              (Ω := fun j : Fin (k + 1) => Ω j.succ)
              (Ω' := fun j : Fin (k + 1) => Ω' j.succ)
              (P := fun j : Fin (k + 1) => P j.succ)
              (Q := fun j : Fin (k + 1) => Q j.succ)
              (R := fun j : Fin (k + 1) => R j.succ)
              (S := fun j : Fin (k + 1) => S j.succ)
              (hP := fun j => hP j.succ)
              (hQ := fun j => hQ j.succ)
              (hR := fun j => hR j.succ)
              (hS := fun j => hS j.succ)
              (h := fun j t ht => h j.succ t ht) t ht
          have hprod : tradeOff (Measure.prod (P 0) Ptail)
                (Measure.prod (Q 0) Qtail) a =
              tradeOff (Measure.prod (R 0) Rtail)
                (Measure.prod (S 0) Stail) a := by
            refine binary_product_tradeoff_invariance_40f52182
              (P₁ := P 0) (Q₁ := Q 0) (P₂ := Ptail) (Q₂ := Qtail)
              (R₁ := R 0) (S₁ := S 0) (R₂ := Rtail) (S₂ := Stail)
              ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (h 0) htail a ha
            · exact hP 0
            · exact hQ 0
            · infer_instance
            · infer_instance
            · exact hR 0
            · exact hS 0
            · infer_instance
            · infer_instance
          let e := MeasurableEquiv.piFinSuccAbove Ω (0 : Fin (k + 2))
          let e' := MeasurableEquiv.piFinSuccAbove Ω' (0 : Fin (k + 2))
          have hmapP : Measure.map (⇑e) (Measure.pi P) = Measure.prod (P 0) Ptail := by
            simpa [e, Ptail, Fin.succAbove_zero] using
              (measurePreserving_piFinSuccAbove P (0 : Fin (k + 2))).map_eq
          have hmapQ : Measure.map (⇑e) (Measure.pi Q) = Measure.prod (Q 0) Qtail := by
            simpa [e, Qtail, Fin.succAbove_zero] using
              (measurePreserving_piFinSuccAbove Q (0 : Fin (k + 2))).map_eq
          have hmapR : Measure.map (⇑e') (Measure.pi R) = Measure.prod (R 0) Rtail := by
            simpa [e', Rtail, Fin.succAbove_zero] using
              (measurePreserving_piFinSuccAbove R (0 : Fin (k + 2))).map_eq
          have hmapS : Measure.map (⇑e') (Measure.pi S) = Measure.prod (S 0) Stail := by
            simpa [e', Stail, Fin.succAbove_zero] using
              (measurePreserving_piFinSuccAbove S (0 : Fin (k + 2))).map_eq
          calc
            tradeOff (Measure.pi P) (Measure.pi Q) a =
                tradeOff (Measure.prod (P 0) Ptail)
                  (Measure.prod (Q 0) Qtail) a := by
              rw [← hmapP, ← hmapQ]
              exact (htrade_mapP e (Measure.pi P) (Measure.pi Q) a).symm
            _ = tradeOff (Measure.prod (R 0) Rtail)
                  (Measure.prod (S 0) Stail) a := hprod
            _ = tradeOff (Measure.pi R) (Measure.pi S) a := by
              rw [← hmapR, ← hmapS]
              exact htrade_mapR e' (Measure.pi R) (Measure.pi S) a
  /- @proof-region region.target-node.session.f6df57c352cb1bef end -/

end Statlib.Imported

