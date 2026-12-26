import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1519061332_3aa10eee_b20ca53a

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem support_scaled_symm_diff_tendsto_zero_af838b5e : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hF_smooth : ContDiffWithinAt ℝ (p + 1)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν) x)
    (hf_pos : 0 < densityAt ν x)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n : ℕ, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ))),
    ∃ I : Set ℝ,
      (I = Set.Icc (-1 : ℝ) 1 ∨ I = Set.Icc (0 : ℝ) 1 ∨ I = Set.Icc (-1 : ℝ) 0) ∧
      MeasurableSet I ∧
      Filter.Tendsto
        (fun n : ℕ =>
          volume (((scaledSupport ν x (h n) ∩ Set.Icc (-1 : ℝ) 1) \ I) ∪
            (I \ (scaledSupport ν x (h n) ∩ Set.Icc (-1 : ℝ) 1))))
        Filter.atTop (nhds (0 : ENNReal)) ∧
      (((∀ ε : ℝ, 0 < ε → ∃ y : ℝ, y ∈ MeasureTheory.Measure.support ν ∧ x - ε < y ∧ y < x) ∧
         (∀ ε : ℝ, 0 < ε → ∃ y : ℝ, y ∈ MeasureTheory.Measure.support ν ∧ x < y ∧ y < x + ε)) →
        I = Set.Icc (-1 : ℝ) 1) ∧
      (((∀ ε : ℝ, 0 < ε → ∃ y : ℝ, y ∈ MeasureTheory.Measure.support ν ∧ x < y ∧ y < x + ε) ∧
         ¬ (∀ ε : ℝ, 0 < ε → ∃ y : ℝ, y ∈ MeasureTheory.Measure.support ν ∧ x - ε < y ∧ y < x)) →
        I = Set.Icc (0 : ℝ) 1) ∧
      ((¬ (∀ ε : ℝ, 0 < ε → ∃ y : ℝ, y ∈ MeasureTheory.Measure.support ν ∧ x < y ∧ y < x + ε) ∧
         (∀ ε : ℝ, 0 < ε → ∃ y : ℝ, y ∈ MeasureTheory.Measure.support ν ∧ x - ε < y ∧ y < x)) →
        I = Set.Icc (-1 : ℝ) 0) := by
  /- @proof-region region.target-node.session.9d4d19a29ca605f8 begin -/
  intro ν hν p hp x hx_support hF_cont hF_smooth hf_pos h hh_pos hh_zero
  classical
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let rightAcc : Prop := ∀ ε : ℝ, 0 < ε →
    ∃ y : ℝ, y ∈ MeasureTheory.Measure.support ν ∧ x < y ∧ y < x + ε
  let leftAcc : Prop := ∀ ε : ℝ, 0 < ε →
    ∃ y : ℝ, y ∈ MeasureTheory.Measure.support ν ∧ x - ε < y ∧ y < x
  have hpos_ball : ∀ ε : ℝ, 0 < ε → 0 < ν (Metric.ball x ε) := by
    intro ε hε
    exact (Filter.HasBasis.mem_measureSupport (μ := ν)
      (Metric.nhds_basis_ball (x := x))).mp hx_support ε hε
  have hRL : rightAcc ∨ leftAcc := by
    by_contra hnot
    have hnotR : ¬ rightAcc := fun hR => hnot (Or.inl hR)
    have hnotL : ¬ leftAcc := fun hL => hnot (Or.inr hL)
    dsimp [rightAcc] at hnotR
    dsimp [leftAcc] at hnotL
    push_neg at hnotR hnotL
    rcases hnotR with ⟨εR, hεR, hRno⟩
    rcases hnotL with ⟨εL, hεL, hLno⟩
    let δ : ℝ := min εR εL
    have hδ : 0 < δ := lt_min hεR hεL
    have hSball : S ∩ Metric.ball x δ ⊆ {x} := by
      intro y hy
      rcases hy with ⟨hyS, hyball⟩
      have hyclose : |y - x| < δ := by
        simpa [Real.dist_eq] using hyball
      simp only [Set.mem_singleton_iff]
      by_contra hyne
      rcases lt_or_gt_of_ne hyne with hylt | hygt
      · have hδL : δ ≤ εL := min_le_right εR εL
        have hcloseL : x - y < εL := by
          rw [abs_of_neg (sub_neg.mpr hylt)] at hyclose
          linarith
        have hxley : x ≤ y := hLno y hyS (by linarith)
        linarith
      · have hδR : δ ≤ εR := min_le_left εR εL
        have hcloseR : y - x < εR := by
          rw [abs_of_pos (sub_pos.mpr hygt)] at hyclose
          linarith
        have hxepsy : x + εR ≤ y := hRno y hyS hygt
        linarith
    have hballsub : Metric.ball x δ ⊆ {x} ∪ Sᶜ := by
      intro y hy
      by_cases hyS : y ∈ S
      · exact Or.inl (hSball ⟨hyS, hy⟩)
      · exact Or.inr hyS
    have hcompl : ν Sᶜ = 0 := by
      simpa [S] using (MeasureTheory.Measure.measure_compl_support (μ := ν))
    have hle : ν (Metric.ball x δ) ≤ ν ({x} : Set ℝ) := by
      calc
        ν (Metric.ball x δ) ≤ ν ({x} ∪ Sᶜ) := MeasureTheory.measure_mono hballsub
        _ ≤ ν ({x} : Set ℝ) + ν Sᶜ := MeasureTheory.measure_union_le _ _
        _ = ν ({x} : Set ℝ) := by rw [hcompl, add_zero]
    have hAtomPos : 0 < ν ({x} : Set ℝ) :=
      lt_of_lt_of_le (hpos_ball δ hδ) hle
    have hAtomZero : ν ({x} : Set ℝ) = 0 := by
      let F := Statlib.StatFoundation.Convergence.populationCDF ν
      let t : ℕ → ℝ := fun n => x - (1 : ℝ) / ((n : ℝ) + 1)
      have hdiv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
          Filter.atTop (nhds (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      have htend : Filter.Tendsto t Filter.atTop (nhds x) := by
        have hconst : Filter.Tendsto (fun _ : ℕ => x) Filter.atTop (nhds x) :=
          tendsto_const_nhds
        have := hconst.sub hdiv
        simpa [t] using this
      let s : ℕ → Set ℝ := fun n => Set.Ioc (t n) x
      have hF_nonneg : ∀ y : ℝ, 0 ≤ F y := by
        intro y
        rw [show F y = (ν (Set.Iic y)).toReal by rfl]
        exact ENNReal.toReal_nonneg
      have hIic_ofReal : ∀ y : ℝ, ν (Set.Iic y) = ENNReal.ofReal (F y) := by
        intro y
        rw [show F y = (ν (Set.Iic y)).toReal by rfl]
        exact (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
      have hmeasure_eq : ∀ n : ℕ,
          ν (s n) = ENNReal.ofReal (F x - F (t n)) := by
        intro n
        have htx : t n ≤ x := by
          dsimp [t]
          have hpos : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
          linarith
        have hsub : Set.Iic (t n) ⊆ Set.Iic x := by
          intro y hy
          exact le_trans hy htx
        calc
          ν (s n) = ν (Set.Iic x \ Set.Iic (t n)) := by
            congr 1
            ext y
            simp only [s, Set.mem_Ioc, Set.mem_diff, Set.mem_Iic]
            constructor
            · rintro ⟨hyt, hyx⟩
              exact ⟨hyx, not_le.mpr hyt⟩
            · rintro ⟨hyx, hnot⟩
              exact ⟨lt_of_not_ge hnot, hyx⟩
          _ = ν (Set.Iic x) - ν (Set.Iic (t n)) := by
            exact MeasureTheory.measure_diff hsub measurableSet_Iic.nullMeasurableSet
              (measure_ne_top ν _)
          _ = ENNReal.ofReal (F x) - ENNReal.ofReal (F (t n)) := by
            rw [hIic_ofReal x, hIic_ofReal (t n)]
          _ = ENNReal.ofReal (F x - F (t n)) := by
            exact (ENNReal.ofReal_sub (F x) (hF_nonneg (t n))).symm
      have hs_antitone : Antitone s := by
        intro m n hmn y hy
        rcases hy with ⟨hyt, hyx⟩
        refine ⟨?_, hyx⟩
        dsimp [s, t] at hyt ⊢
        have hposm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        have hdivle : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((m : ℝ) + 1) := by
          exact one_div_le_one_div_of_le hposm hcast
        linarith
      have hInter_tend : Filter.Tendsto (fun n : ℕ => ν (s n)) Filter.atTop
          (nhds (ν (⋂ n, s n))) := by
        apply MeasureTheory.tendsto_measure_iInter_atTop
        · intro n
          exact measurableSet_Ioc.nullMeasurableSet
        · exact hs_antitone
        · exact ⟨0, measure_ne_top ν _⟩
      have hs_tend_zero : Filter.Tendsto (fun n : ℕ => ν (s n)) Filter.atTop (nhds 0) := by
        have hF_t : Filter.Tendsto (fun n : ℕ => F (t n)) Filter.atTop (nhds (F x)) :=
          (hF_cont.tendsto x).comp htend
        have hdiff_real : Filter.Tendsto (fun n : ℕ => F x - F (t n))
            Filter.atTop (nhds (0 : ℝ)) := by
          have hconst : Filter.Tendsto (fun _ : ℕ => F x) Filter.atTop (nhds (F x)) :=
            tendsto_const_nhds
          have := hconst.sub hF_t
          simpa using this
        have hdiff_enn : Filter.Tendsto
            (fun n : ℕ => ENNReal.ofReal (F x - F (t n)))
            Filter.atTop (nhds (0 : ENNReal)) := by
          have hcomp := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hdiff_real
          simpa using hcomp
        simpa [hmeasure_eq] using hdiff_enn
      have hInterZero : ν (⋂ n, s n) = 0 :=
        tendsto_nhds_unique hInter_tend hs_tend_zero
      have hset : ({x} : Set ℝ) = ⋂ n, s n := by
        ext y
        constructor
        · intro hy
          have hyx : y = x := Set.mem_singleton_iff.mp hy
          subst y
          apply Set.mem_iInter.mpr
          intro n
          refine ⟨?_, le_rfl⟩
          dsimp [s, t]
          have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
          linarith
        · intro hy
          have hy_le : y ≤ x := (Set.mem_iInter.mp hy 0).2
          by_contra hyne
          have hylt : y < x := lt_of_le_of_ne hy_le hyne
          have hev : ∀ᶠ n : ℕ in Filter.atTop, y < t n :=
            htend.eventually (isOpen_Ioi.mem_nhds hylt)
          rcases Filter.Eventually.exists hev with ⟨n, hn⟩
          have hnot : t n < y := (Set.mem_iInter.mp hy n).1
          linarith
      rw [hset]
      exact hInterZero
    exact (ne_of_gt hAtomPos) hAtomZero
  have hdens := one_sided_support_density_estimate_3aa10eee ν p hp x hx_support hF_cont hF_smooth hf_pos h hh_pos hh_zero
  have hEvSmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, h n < δ := by
    intro δ hδ
    have hb := hh_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ)
    filter_upwards [hb] with n hn
    have habs : |h n| < δ := by simpa [Real.dist_eq] using hn
    rwa [abs_of_pos (hh_pos n)] at habs
  have hAbsL : ¬ leftAcc → ∀ᶠ n : ℕ in Filter.atTop,
      (scaledSupport ν x (h n) ∩ Set.Icc (-1 : ℝ) 0) ⊆ {0} := by
    intro hnot
    dsimp [leftAcc] at hnot
    push_neg at hnot
    rcases hnot with ⟨δ, hδ, hno⟩
    filter_upwards [hEvSmall δ hδ] with n hnlt u hu
    rcases hu with ⟨huS, huI⟩
    simp only [Set.mem_singleton_iff]
    by_contra hune
    have hu_neg : u < 0 := lt_of_le_of_ne huI.2 hune
    have hyS : x + h n * u ∈ MeasureTheory.Measure.support ν := by
      simpa [scaledSupport] using huS
    have hprod : -h n ≤ h n * u := by
      nlinarith [hh_pos n, huI.1]
    have hy_gt : x - δ < x + h n * u := by linarith
    have hy_lt : x + h n * u < x := by nlinarith [hh_pos n, hu_neg]
    have hxley : x ≤ x + h n * u := hno (x + h n * u) hyS hy_gt
    linarith
  have hAbsR : ¬ rightAcc → ∀ᶠ n : ℕ in Filter.atTop,
      (scaledSupport ν x (h n) ∩ Set.Icc (0 : ℝ) 1) ⊆ {0} := by
    intro hnot
    dsimp [rightAcc] at hnot
    push_neg at hnot
    rcases hnot with ⟨δ, hδ, hno⟩
    filter_upwards [hEvSmall δ hδ] with n hnlt u hu
    rcases hu with ⟨huS, huI⟩
    simp only [Set.mem_singleton_iff]
    by_contra hune
    have hu_pos : 0 < u := lt_of_le_of_ne huI.1 (Ne.symm hune)
    have hyS : x + h n * u ∈ MeasureTheory.Measure.support ν := by
      simpa [scaledSupport] using huS
    have hy_gt : x < x + h n * u := by nlinarith [hh_pos n, hu_pos]
    have hprod : h n * u ≤ h n := by
      nlinarith [hh_pos n, huI.2]
    have hxepsy : x + δ ≤ x + h n * u := hno (x + h n * u) hyS hy_gt
    linarith
  by_cases hR : rightAcc
  · by_cases hL : leftAcc
    · refine ⟨Set.Icc (-1 : ℝ) 1, Or.inl rfl, measurableSet_Icc, ?_,
        (fun _ => rfl), (fun h => False.elim (h.2 hL)),
        (fun h => False.elim (h.1 hR))⟩
      have hconvR := hdens.1 hR
      have hconvL := hdens.2 hL
      have hsum : Filter.Tendsto
          (fun n : ℕ =>
            volume (Set.Icc (0 : ℝ) 1 \ scaledSupport ν x (h n)) +
              volume (Set.Icc (-1 : ℝ) 0 \ scaledSupport ν x (h n)))
          Filter.atTop (nhds (0 : ENNReal)) := by
        have hadd := hconvR.add hconvL
        simpa using hadd
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun _ : ℕ => (0 : ENNReal))
        (h := fun n : ℕ =>
          volume (Set.Icc (0 : ℝ) 1 \ scaledSupport ν x (h n)) +
            volume (Set.Icc (-1 : ℝ) 0 \ scaledSupport ν x (h n)))
        tendsto_const_nhds hsum ?_ ?_
      · exact Filter.Eventually.of_forall (fun _ => bot_le)
      · apply Filter.Eventually.of_forall
        intro n
        calc
          volume (((scaledSupport ν x (h n) ∩ Set.Icc (-1 : ℝ) 1) \
              Set.Icc (-1 : ℝ) 1) ∪
            (Set.Icc (-1 : ℝ) 1 \ (scaledSupport ν x (h n) ∩ Set.Icc (-1 : ℝ) 1)))
              ≤ volume ((Set.Icc (0 : ℝ) 1 \ scaledSupport ν x (h n)) ∪
                (Set.Icc (-1 : ℝ) 0 \ scaledSupport ν x (h n))) := by
            apply MeasureTheory.measure_mono
            intro u hu
            rcases hu with ⟨huA, huNI⟩ | ⟨huI, huNA⟩
            · rcases huA with ⟨huS, huAint⟩
              exact False.elim (huNI huAint)
            · have huSnot : u ∉ scaledSupport ν x (h n) := by
                intro huS
                exact huNA ⟨huS, huI⟩
              rcases le_total (0 : ℝ) u with hupos | huneg
              · exact Or.inl ⟨⟨hupos, huI.2⟩, huSnot⟩
              · exact Or.inr ⟨⟨huI.1, huneg⟩, huSnot⟩
          _ ≤ volume (Set.Icc (0 : ℝ) 1 \ scaledSupport ν x (h n)) +
              volume (Set.Icc (-1 : ℝ) 0 \ scaledSupport ν x (h n)) :=
            MeasureTheory.measure_union_le _ _
    · refine ⟨Set.Icc (0 : ℝ) 1, Or.inr (Or.inl rfl), measurableSet_Icc, ?_,
        (fun h => False.elim (hL h.1)), (fun _ => rfl),
        (fun h => False.elim (h.1 hR))⟩
      have hconvR := hdens.1 hR
      have hactual := hAbsL hL
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun _ : ℕ => (0 : ENNReal))
        (h := fun n : ℕ => volume (Set.Icc (0 : ℝ) 1 \ scaledSupport ν x (h n)))
        tendsto_const_nhds hconvR ?_ ?_
      · exact Filter.Eventually.of_forall (fun _ => bot_le)
      · filter_upwards [hactual] with n hnAbs
        apply MeasureTheory.measure_mono
        intro u hu
        rcases hu with ⟨huA, huNI⟩ | ⟨huI, huNA⟩
        · rcases huA with ⟨huS, huAint⟩
          have hu_neg : u < 0 := by
            rcases lt_or_ge u 0 with hlt | hge
            · exact hlt
            · exact False.elim (huNI ⟨hge, huAint.2⟩)
          have hu0 : u = 0 := by
            apply Set.mem_singleton_iff.mp
            exact hnAbs ⟨huS, ⟨huAint.1, le_of_lt hu_neg⟩⟩
          exact False.elim (by linarith)
        · have huSnot : u ∉ scaledSupport ν x (h n) := by
            intro huS
            exact huNA ⟨huS, ⟨by linarith [huI.1], huI.2⟩⟩
          exact ⟨huI, huSnot⟩
  · have hL : leftAcc := hRL.resolve_left hR
    refine ⟨Set.Icc (-1 : ℝ) 0, Or.inr (Or.inr rfl), measurableSet_Icc, ?_,
      (fun h => False.elim (hR h.2)), (fun h => False.elim (hR h.1)),
      (fun _ => rfl)⟩
    have hconvL := hdens.2 hL
    have hactual := hAbsR hR
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℕ => (0 : ENNReal))
      (h := fun n : ℕ => volume (Set.Icc (-1 : ℝ) 0 \ scaledSupport ν x (h n)))
      tendsto_const_nhds hconvL ?_ ?_
    · exact Filter.Eventually.of_forall (fun _ => bot_le)
    · filter_upwards [hactual] with n hnAbs
      apply MeasureTheory.measure_mono
      intro u hu
      rcases hu with ⟨huA, huNI⟩ | ⟨huI, huNA⟩
      · rcases huA with ⟨huS, huAint⟩
        have hu_pos : 0 < u := by
          rcases lt_or_ge 0 u with hgt | hle
          · exact hgt
          · have huI' : u ∈ Set.Icc (-1 : ℝ) 0 := ⟨huAint.1, hle⟩
            exact False.elim (huNI huI')
        have hu0 : u = 0 := by
          apply Set.mem_singleton_iff.mp
          exact hnAbs ⟨huS, ⟨le_of_lt hu_pos, huAint.2⟩⟩
        exact False.elim (by linarith)
      · have huSnot : u ∉ scaledSupport ν x (h n) := by
          intro huS
          exact huNA ⟨huS, ⟨huI.1, by linarith [huI.2]⟩⟩
        exact ⟨huI, huSnot⟩
  /- @proof-region region.target-node.session.9d4d19a29ca605f8 end -/

end Statlib.Imported

