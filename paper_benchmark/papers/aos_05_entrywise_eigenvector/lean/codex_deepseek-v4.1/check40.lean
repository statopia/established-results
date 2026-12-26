import Mathlib
open MeasureTheory ProbabilityTheory

lemma ofReal_one_sub_le_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} {ε : ℝ} (h : P.real s ≥ 1 - ε) :
    P s ≥ ENNReal.ofReal (1 - ε) := by
  by_cases hε : 0 ≤ 1 - ε
  · have hfin : P s ≠ ⊤ := measure_ne_top _ _
    have hreal : ENNReal.ofReal (P.real s) = P s := ofReal_measureReal hfin
    rw [← hreal]
    exact ENNReal.ofReal_le_ofReal h
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hε)]
    exact zero_le _

lemma indep_measureReal_ge {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (hIndep : X ⟂ᵢ[P] Y)
    {R : α → β → Prop} (hR : MeasurableSet {p : α × β | R p.1 p.2})
    {ε : ℝ}
    (h : ∀ y : β, P.real {ω | R (X ω) y} ≥ 1 - ε) :
    P.real {ω | R (X ω) (Y ω)} ≥ 1 - ε := by
  classical
  let S : Set (α × β) := {p | R p.1 p.2}
  let μ : Measure α := P.map X
  let ν : Measure β := P.map Y
  have hpair : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
  have h_indep_map : P.map (fun ω => (X ω, Y ω)) = μ.prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hIndep
  have hpre : {ω | R (X ω) (Y ω)} = (fun ω => (X ω, Y ω)) ⁻¹' S := rfl
  have hprob_eq : P {ω | R (X ω) (Y ω)} = (μ.prod ν) S := by
    rw [hpre, ← h_indep_map, Measure.map_apply hpair hR]
  have hprob_ge : P {ω | R (X ω) (Y ω)} ≥ ENNReal.ofReal (1 - ε) := by
    rw [hprob_eq]
    rw [Measure.prod_apply_symm hR]
    calc
      ∫⁻ y, μ ((fun x => (x, y)) ⁻¹' S) ∂ν
          ≥ ∫⁻ _y, ENNReal.ofReal (1 - ε) ∂ν := by
            refine lintegral_mono (fun y => ?_)
            have hsec : MeasurableSet ((fun x => (x, y)) ⁻¹' S) :=
              hR.preimage (measurable_id.prodMk measurable_const)
            have hmap : μ ((fun x => (x, y)) ⁻¹' S) = P {ω | R (X ω) y} := by
              rw [Measure.map_apply hX hsec]
              rfl
            rw [hmap]
            exact ofReal_one_sub_le_measure (h y)
      _ = ENNReal.ofReal (1 - ε) := by
            rw [lintegral_const, Measure.map_apply hY MeasurableSet.univ]
            simp
  by_cases hε : 0 ≤ 1 - ε
  · have hfin : P {ω | R (X ω) (Y ω)} ≠ ⊤ := measure_ne_top _ _
    have h2 := ENNReal.toReal_mono hfin hprob_ge
    rw [ENNReal.toReal_ofReal hε] at h2
    simpa [Measure.real] using h2
  · exact le_trans (le_of_not_ge hε) measureReal_nonneg
