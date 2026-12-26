import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem pi_probability_measure_tv_bound_67b86552 : ∀ {α : Type*} [MeasurableSpace α]
    (n : ℕ) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    let D : ℝ :=
      sSup { y : ℝ | ∃ B : Set α, MeasurableSet B ∧ y = |μ.real B - ν.real B| };
    let μn : Measure (Fin n → α) := Measure.pi (fun _ : Fin n => μ);
    let νn : Measure (Fin n → α) := Measure.pi (fun _ : Fin n => ν);
    (∀ A : Set (Fin n → α), MeasurableSet A →
        |μn.real A - νn.real A| ≤ (n : ℝ) * D) ∧
      sSup { y : ℝ | ∃ A : Set (Fin n → α), MeasurableSet A ∧
        y = |μn.real A - νn.real A| } ≤ (n : ℝ) * D := by
  /- @proof-region region.target-node.session.7d0e7cfdcf7eda19 begin -/
  intro α _ n μ ν hμ hν
  dsimp only
  let E : Set ℝ := { y : ℝ | ∃ B : Set α, MeasurableSet B ∧ y = |μ.real B - ν.real B| }
  let D : ℝ := sSup E
  have hE_bdd : BddAbove E := by
    refine ⟨1, ?_⟩
    rintro y ⟨B, hB, rfl⟩
    have hμ0 : 0 ≤ μ.real B := measureReal_nonneg
    have hν0 : 0 ≤ ν.real B := measureReal_nonneg
    have hμ1 : μ.real B ≤ 1 := by
      have h := measureReal_mono (μ := μ) (s₁ := B) (s₂ := Set.univ) (Set.subset_univ B)
      simpa [Measure.real] using h
    have hν1 : ν.real B ≤ 1 := by
      have h := measureReal_mono (μ := ν) (s₁ := B) (s₂ := Set.univ) (Set.subset_univ B)
      simpa [Measure.real] using h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hzeroE : (0 : ℝ) ∈ E := ⟨∅, MeasurableSet.empty, by simp [Measure.real]⟩
  have hD_nonneg : 0 ≤ D := le_csSup hE_bdd hzeroE
  have hD_bound : ∀ B : Set α, MeasurableSet B → |μ.real B - ν.real B| ≤ D := by
    intro B hB
    exact le_csSup hE_bdd ⟨B, hB, rfl⟩
  have hEnn_le :
      ∀ (C : ℝ), 0 ≤ C → ∀ (a b : ENNReal), a ≠ ⊤ → b ≠ ⊤ →
        |a.toReal - b.toReal| ≤ C → a ≤ b + ENNReal.ofReal C := by
    intro C hC a b ha hb hab
    have hle : a.toReal ≤ b.toReal + C := by
      linarith [(abs_le.mp hab).2]
    have hb0 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
    calc
      a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
      _ ≤ ENNReal.ofReal (b.toReal + C) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal b.toReal + ENNReal.ofReal C := ENNReal.ofReal_add hb0 hC
      _ = b + ENNReal.ofReal C := by rw [ENNReal.ofReal_toReal hb]
  have hprod : ∀ (m : ℕ) (A : Set (Fin m → α)), MeasurableSet A →
      |(Measure.pi (fun _ : Fin m => μ)).real A -
        (Measure.pi (fun _ : Fin m => ν)).real A| ≤ (m : ℝ) * D := by
    intro m
    induction m with
    | zero =>
        intro A hA
        have hpair : A = ∅ ∨ A = Set.univ := by
          rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
          · exact Or.inl h
          · refine Or.inr ?_
            apply Set.eq_univ_of_forall
            intro y
            have hyx : y = x := Subsingleton.elim y x
            rw [hyx]
            exact hx
        rcases hpair with hA0 | hAu
        · subst A
          simp [Measure.real]
        · subst A
          simp [Measure.real]
    | succ m ih =>
        intro A hA
        let μr : Measure (Fin m → α) := Measure.pi (fun _ : Fin m => μ)
        let νr : Measure (Fin m → α) := Measure.pi (fun _ : Fin m => ν)
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) 0
        let S : Set (α × (Fin m → α)) := e.symm ⁻¹' A
        have hS : MeasurableSet S := e.symm.measurable hA
        have hpre : e ⁻¹' S = A := by
          ext x
          have hx : e.symm (e x) = x := e.symm_apply_apply x
          change (e.symm (e x) ∈ A) ↔ x ∈ A
          rw [hx]
        have hpreA : A = e ⁻¹' S := hpre.symm
        have hμmap :
            Measure.map e (Measure.pi (fun _ : Fin (m + 1) => μ)) = μ.prod μr :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).map_eq
        have hνmap :
            Measure.map e (Measure.pi (fun _ : Fin (m + 1) => ν)) = ν.prod νr :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0).map_eq
        have hμA : (Measure.pi (fun _ : Fin (m + 1) => μ)) A = (μ.prod μr) S := by
          rw [hpreA, ← Measure.map_apply e.measurable hS, hμmap]
        have hνA : (Measure.pi (fun _ : Fin (m + 1) => ν)) A = (ν.prod νr) S := by
          rw [hpreA, ← Measure.map_apply e.measurable hS, hνmap]
        have hμAr : (Measure.pi (fun _ : Fin (m + 1) => μ)).real A =
            (μ.prod μr).real S := by
          simpa [Measure.real] using congrArg ENNReal.toReal hμA
        have hνAr : (Measure.pi (fun _ : Fin (m + 1) => ν)).real A =
            (ν.prod νr).real S := by
          simpa [Measure.real] using congrArg ENNReal.toReal hνA
        have hrest :
            |(μ.prod μr).real S - (μ.prod νr).real S| ≤ (m : ℝ) * D := by
          have hC : 0 ≤ (m : ℝ) * D := mul_nonneg (Nat.cast_nonneg m) hD_nonneg
          have hptσ : ∀ y : α,
              μr (Prod.mk y ⁻¹' S) ≤
                νr (Prod.mk y ⁻¹' S) + ENNReal.ofReal ((m : ℝ) * D) := by
            intro y
            have hy : MeasurableSet (Prod.mk y ⁻¹' S) :=
              (measurable_const.prodMk measurable_id) hS
            exact hEnn_le ((m : ℝ) * D) hC _ _
              (measure_ne_top μr _) (measure_ne_top νr _) (ih _ hy)
          have hptτ : ∀ y : α,
              νr (Prod.mk y ⁻¹' S) ≤
                μr (Prod.mk y ⁻¹' S) + ENNReal.ofReal ((m : ℝ) * D) := by
            intro y
            have hy : MeasurableSet (Prod.mk y ⁻¹' S) :=
              (measurable_const.prodMk measurable_id) hS
            exact hEnn_le ((m : ℝ) * D) hC _ _
              (measure_ne_top νr _) (measure_ne_top μr _)
              (by simpa [abs_sub_comm] using ih _ hy)
          have hσint : (μ.prod μr) S ≤ (μ.prod νr) S + ENNReal.ofReal ((m : ℝ) * D) := by
            rw [Measure.prod_apply hS, Measure.prod_apply hS]
            calc
              ∫⁻ y, μr (Prod.mk y ⁻¹' S) ∂μ
                  ≤ ∫⁻ y, (νr (Prod.mk y ⁻¹' S) +
                      ENNReal.ofReal ((m : ℝ) * D)) ∂μ :=
                    lintegral_mono hptσ
              _ = (∫⁻ y, νr (Prod.mk y ⁻¹' S) ∂μ) +
                    ∫⁻ _ : α, ENNReal.ofReal ((m : ℝ) * D) ∂μ :=
                    lintegral_add_right (fun y => νr (Prod.mk y ⁻¹' S)) measurable_const
              _ = (∫⁻ y, νr (Prod.mk y ⁻¹' S) ∂μ) +
                    ENNReal.ofReal ((m : ℝ) * D) := by
                    simp
          have hτint : (μ.prod νr) S ≤ (μ.prod μr) S + ENNReal.ofReal ((m : ℝ) * D) := by
            rw [Measure.prod_apply hS, Measure.prod_apply hS]
            calc
              ∫⁻ y, νr (Prod.mk y ⁻¹' S) ∂μ
                  ≤ ∫⁻ y, (μr (Prod.mk y ⁻¹' S) +
                      ENNReal.ofReal ((m : ℝ) * D)) ∂μ :=
                    lintegral_mono hptτ
              _ = (∫⁻ y, μr (Prod.mk y ⁻¹' S) ∂μ) +
                    ∫⁻ _ : α, ENNReal.ofReal ((m : ℝ) * D) ∂μ :=
                    lintegral_add_right (fun y => μr (Prod.mk y ⁻¹' S)) measurable_const
              _ = (∫⁻ y, μr (Prod.mk y ⁻¹' S) ∂μ) +
                    ENNReal.ofReal ((m : ℝ) * D) := by
                    simp
          have hfinμr : (μ.prod μr) S ≠ ⊤ := measure_ne_top _ _
          have hfinνr : (μ.prod νr) S ≠ ⊤ := measure_ne_top _ _
          have hAle : (μ.prod μr).real S ≤
              (μ.prod νr).real S + (m : ℝ) * D := by
            have htop : (μ.prod νr) S + ENNReal.ofReal ((m : ℝ) * D) ≠ ⊤ := by
              intro h
              rw [ENNReal.add_eq_top] at h
              rcases h with h | h
              · exact hfinνr h
              · exact ENNReal.ofReal_ne_top h
            have h := ENNReal.toReal_mono htop hσint
            rw [ENNReal.toReal_add hfinνr ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal hC] at h
            simpa [Measure.real] using h
          have hBle : (μ.prod νr).real S ≤
              (μ.prod μr).real S + (m : ℝ) * D := by
            have htop : (μ.prod μr) S + ENNReal.ofReal ((m : ℝ) * D) ≠ ⊤ := by
              intro h
              rw [ENNReal.add_eq_top] at h
              rcases h with h | h
              · exact hfinμr h
              · exact ENNReal.ofReal_ne_top h
            have h := ENNReal.toReal_mono htop hτint
            rw [ENNReal.toReal_add hfinμr ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal hC] at h
            simpa [Measure.real] using h
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hcoord :
            |(μ.prod νr).real S - (ν.prod νr).real S| ≤ D := by
          have hptσ : ∀ y : Fin m → α,
              μ ((fun x : α => (x, y)) ⁻¹' S) ≤
                ν ((fun x : α => (x, y)) ⁻¹' S) + ENNReal.ofReal D := by
            intro y
            have hy : MeasurableSet ((fun x : α => (x, y)) ⁻¹' S) :=
              (measurable_id.prodMk measurable_const) hS
            exact hEnn_le D hD_nonneg _ _
              (measure_ne_top μ _) (measure_ne_top ν _) (hD_bound _ hy)
          have hptτ : ∀ y : Fin m → α,
              ν ((fun x : α => (x, y)) ⁻¹' S) ≤
                μ ((fun x : α => (x, y)) ⁻¹' S) + ENNReal.ofReal D := by
            intro y
            have hy : MeasurableSet ((fun x : α => (x, y)) ⁻¹' S) :=
              (measurable_id.prodMk measurable_const) hS
            exact hEnn_le D hD_nonneg _ _
              (measure_ne_top ν _) (measure_ne_top μ _)
              (by simpa [abs_sub_comm] using hD_bound _ hy)
          have h₁int : (μ.prod νr) S ≤ (ν.prod νr) S + ENNReal.ofReal D := by
            rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hS]
            calc
              ∫⁻ y, μ ((fun x : α => (x, y)) ⁻¹' S) ∂νr
                  ≤ ∫⁻ y, (ν ((fun x : α => (x, y)) ⁻¹' S) +
                      ENNReal.ofReal D) ∂νr :=
                    lintegral_mono hptσ
              _ = (∫⁻ y, ν ((fun x : α => (x, y)) ⁻¹' S) ∂νr) +
                    ∫⁻ _ : Fin m → α, ENNReal.ofReal D ∂νr :=
                    lintegral_add_right
                      (fun y => ν ((fun x : α => (x, y)) ⁻¹' S)) measurable_const
              _ = (∫⁻ y, ν ((fun x : α => (x, y)) ⁻¹' S) ∂νr) +
                    ENNReal.ofReal D := by
                    simp
          have h₂int : (ν.prod νr) S ≤ (μ.prod νr) S + ENNReal.ofReal D := by
            rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hS]
            calc
              ∫⁻ y, ν ((fun x : α => (x, y)) ⁻¹' S) ∂νr
                  ≤ ∫⁻ y, (μ ((fun x : α => (x, y)) ⁻¹' S) +
                      ENNReal.ofReal D) ∂νr :=
                    lintegral_mono hptτ
              _ = (∫⁻ y, μ ((fun x : α => (x, y)) ⁻¹' S) ∂νr) +
                    ∫⁻ _ : Fin m → α, ENNReal.ofReal D ∂νr :=
                    lintegral_add_right
                      (fun y => μ ((fun x : α => (x, y)) ⁻¹' S)) measurable_const
              _ = (∫⁻ y, μ ((fun x : α => (x, y)) ⁻¹' S) ∂νr) +
                    ENNReal.ofReal D := by
                    simp
          have hfinμ : (μ.prod νr) S ≠ ⊤ := measure_ne_top _ _
          have hfinν : (ν.prod νr) S ≠ ⊤ := measure_ne_top _ _
          have hAle : (μ.prod νr).real S ≤ (ν.prod νr).real S + D := by
            have htop : (ν.prod νr) S + ENNReal.ofReal D ≠ ⊤ := by
              simp [hfinν]
            have h := ENNReal.toReal_mono htop h₁int
            rw [ENNReal.toReal_add hfinν ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal hD_nonneg] at h
            simpa [Measure.real] using h
          have hBle : (ν.prod νr).real S ≤ (μ.prod νr).real S + D := by
            have htop : (μ.prod νr) S + ENNReal.ofReal D ≠ ⊤ := by
              simp [hfinμ]
            have h := ENNReal.toReal_mono htop h₂int
            rw [ENNReal.toReal_add hfinμ ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal hD_nonneg] at h
            simpa [Measure.real] using h
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have htri :
            |(μ.prod μr).real S - (ν.prod νr).real S| ≤ (m : ℝ) * D + D := by
          calc
            |(μ.prod μr).real S - (ν.prod νr).real S|
                ≤ |(μ.prod μr).real S - (μ.prod νr).real S| +
                    |(μ.prod νr).real S - (ν.prod νr).real S| :=
                  abs_sub_le _ _ _
            _ ≤ (m : ℝ) * D + D := add_le_add hrest hcoord
        rw [hμAr, hνAr]
        calc
          |(μ.prod μr).real S - (ν.prod νr).real S| ≤ (m : ℝ) * D + D := htri
          _ = ((m + 1 : ℕ) : ℝ) * D := by push_cast; ring
  constructor
  · intro A hA
    exact hprod n A hA
  · apply csSup_le
    · exact ⟨0, ∅, MeasurableSet.empty, by simp [Measure.real]⟩
    · rintro y ⟨A, hA, rfl⟩
      exact hprod n A hA
  /- @proof-region region.target-node.session.7d0e7cfdcf7eda19 end -/

end Statlib.Imported

