import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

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
theorem within_support_first_order_local_estimate_a00cf959 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx : x ∈ MeasureTheory.Measure.support ν)
    (f : ℝ)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hF_smooth : ContDiffWithinAt ℝ (p + 1)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν) x)
    (hf : HasDerivWithinAt (Statlib.StatFoundation.Convergence.populationCDF ν) f
      (MeasureTheory.Measure.support ν) x)
    (hf_pos : 0 < f),
    (∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ y : ℝ, y ∈ MeasureTheory.Measure.support ν → |y - x| < η →
        HasDerivWithinAt (Statlib.StatFoundation.Convergence.populationCDF ν)
          (derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) y)
          (MeasureTheory.Measure.support ν) y ∧
        |derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) y - f| ≤ C * |y - x|) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, y ∈ MeasureTheory.Measure.support ν → |y - x| < δ →
        HasDerivWithinAt (Statlib.StatFoundation.Convergence.populationCDF ν)
          (derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) y)
          (MeasureTheory.Measure.support ν) y ∧
        |derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) y - f| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, y ∈ MeasureTheory.Measure.support ν → |y - x| < δ →
        |Statlib.StatFoundation.Convergence.populationCDF ν y -
          Statlib.StatFoundation.Convergence.populationCDF ν x - f * (y - x)| ≤
            ε * |y - x|) := by
  /- @proof-region region.target-node.session.6ad6fdbfd591227e begin -/
  intro ν hν p hp x hx f hF_cont hF_smooth hf hf_pos
  have hUniqueDiff : UniqueDiffOn ℝ (MeasureTheory.Measure.support ν) := by
    intro y hy
    rw [uniqueDiffWithinAt_iff_accPt, accPt_iff_nhds]
    intro U hU
    by_contra hno
    push_neg at hno
    obtain ⟨r, hr, hballU⟩ := Metric.mem_nhds_iff.mp hU
    have hy_open : ∀ {V : Set ℝ}, y ∈ V → IsOpen V → 0 < ν V := by
      have hy' : y ∈ {z : ℝ | ∀ V : Set ℝ, z ∈ V → IsOpen V → 0 < ν V} := by
        simpa [MeasureTheory.Measure.support_eq_forall_isOpen] using hy
      exact fun {V} hV hVopen => hy' V hV hVopen
    have hBpos : 0 < ν (Metric.ball y r) := hy_open (Metric.mem_ball_self hr) Metric.isOpen_ball
    let S : Set ℝ := MeasureTheory.Measure.support ν
    have hsub : Metric.ball y r ⊆ ({y} : Set ℝ) ∪ Sᶜ := by
      intro z hz
      by_cases hzS : z ∈ S
      · left
        have hzU : z ∈ U := hballU hz
        exact hno z ⟨hzU, hzS⟩
      · exact Or.inr hzS
    have hScomp0 : ν Sᶜ = 0 := MeasureTheory.Measure.measure_compl_support
    have hleB : ν (Metric.ball y r) ≤ ν {y} := by
      have h1 : ν (Metric.ball y r) ≤ ν (({y} : Set ℝ) ∪ Sᶜ) := measure_mono hsub
      have h2 : ν (({y} : Set ℝ) ∪ Sᶜ) ≤ ν ({y} : Set ℝ) + ν Sᶜ := measure_union_le _ _
      simpa [hScomp0] using h1.trans h2
    have h_y_pos : 0 < ν {y} := lt_of_lt_of_le hBpos hleB
    have hc_pos : 0 < (ν {y}).toReal :=
      ENNReal.toReal_pos h_y_pos.ne' (measure_ne_top ν {y})
    let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
    have hcontAt : ContinuousAt F y := hF_cont.continuousAt
    obtain ⟨δ, hδpos, hδ⟩ :=
      Metric.continuousAt_iff.mp hcontAt ((ν {y}).toReal / 2) (half_pos hc_pos)
    let z : ℝ := y - δ / 2
    have hz_lt : z < y := by dsimp [z]; linarith
    have hdist : dist z y < δ := by
      rw [Real.dist_eq]
      have hzy : z - y = -δ / 2 := by dsimp [z]; ring
      rw [hzy, abs_of_neg (by linarith)]
      linarith
    have hclose : dist (F z) (F y) < (ν {y}).toReal / 2 := hδ hdist
    have hdisj : Disjoint (Set.Iic z) ({y} : Set ℝ) := by
      rw [Set.disjoint_left]
      intro t htA htB
      rw [Set.mem_singleton_iff] at htB
      subst t
      exact (not_le_of_gt hz_lt) (Set.mem_Iic.mp htA)
    have hunion_sub : Set.Iic z ∪ ({y} : Set ℝ) ⊆ Set.Iic y := by
      intro t ht
      rcases ht with htz | hty
      · exact le_trans (Set.mem_Iic.mp htz) (le_of_lt hz_lt)
      · rw [Set.mem_singleton_iff] at hty
        subst t
        exact Set.mem_Iic.mpr le_rfl
    have hsum_le : ν (Set.Iic z) + ν {y} ≤ ν (Set.Iic y) := by
      have heq : ν (Set.Iic z ∪ ({y} : Set ℝ)) = ν (Set.Iic z) + ν {y} := by
        rw [measure_union hdisj (measurableSet_singleton y)]
      rw [← heq]
      exact measure_mono hunion_sub
    have hsum_real : (ν (Set.Iic z)).toReal + (ν {y}).toReal ≤ (ν (Set.Iic y)).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top ν (Set.Iic z)) (measure_ne_top ν {y})]
      exact ENNReal.toReal_mono (measure_ne_top ν (Set.Iic y)) hsum_le
    have hle_real : F z + (ν {y}).toReal ≤ F y := by
      simpa [F, Statlib.StatFoundation.Convergence.populationCDF] using hsum_real
    have hclose' : |F z - F y| < (ν {y}).toReal / 2 := by
      simpa [Real.dist_eq] using hclose
    have hlt : F y - (ν {y}).toReal / 2 < F z := by
      have := (abs_lt.mp hclose').1
      linarith
    linarith
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let G : ℝ → ℝ := derivWithin F S
  have hp_le : (1 : WithTop ℕ∞) ≤ (p : WithTop ℕ∞) := by exact_mod_cast hp
  have hle : (1 : WithTop ℕ∞) + 1 ≤ (p : WithTop ℕ∞) + 1 :=
    add_le_add hp_le le_rfl
  have hGsmooth : ContDiffWithinAt ℝ (1 : WithTop ℕ∞) G S x := by
    dsimp [G]
    exact hF_smooth.derivWithin hUniqueDiff hle hx
  have hGdiff : DifferentiableWithinAt ℝ G S x :=
    hGsmooth.differentiableWithinAt (by simp)
  have hGderiv : HasDerivWithinAt G (derivWithin G S x) S x :=
    hGdiff.hasDerivWithinAt
  let lam : ℝ := derivWithin G S x
  have hGlo : (fun y : ℝ => G y - G x - lam * (y - x)) =o[nhdsWithin x S] (fun y : ℝ => y - x) := by
    have h := hasDerivWithinAt_iff_isLittleO.mp hGderiv
    convert h using 2 with y
    simp [lam, smul_eq_mul]
    rw [mul_comm]
  have hGbound : ∀ᶠ y in nhdsWithin x S, |G y - G x - lam * (y - x)| ≤ |y - x| := by
    have h := hGlo.bound (by norm_num : (0 : ℝ) < 1)
    refine h.mono ?_
    intro y hy
    simpa [Real.norm_eq_abs] using hy
  have hFev_smooth : ∀ᶠ y in nhdsWithin x S, ContDiffWithinAt ℝ ((p : WithTop ℕ∞) + 1) F S y := by
    have h := hF_smooth.eventually (by simp)
    have hins : insert x S = S := Set.insert_eq_of_mem hx
    simpa [F, S, hins] using h
  have hFdiff_ev : ∀ᶠ y in nhdsWithin x S, DifferentiableWithinAt ℝ F S y := by
    refine hFev_smooth.mono ?_
    intro y hy
    exact hy.differentiableWithinAt (by simp)
  have hderiv_x : derivWithin F S x = f :=
    hf.derivWithin (hUniqueDiff.uniqueDiffWithinAt hx)
  let C : ℝ := |lam| + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hev_common : ∀ᶠ y in nhdsWithin x S,
      HasDerivWithinAt F (derivWithin F S y) S y ∧
      |derivWithin F S y - f| ≤ C * |y - x| := by
    filter_upwards [hFdiff_ev, hGbound] with y hdiff hbound
    refine ⟨hdiff.hasDerivWithinAt, ?_⟩
    have htri : |G y - f| ≤ |G y - G x - lam * (y - x)| + |lam * (y - x)| := by
      rw [← hderiv_x]
      calc
        |G y - G x| = |(G y - G x - lam * (y - x)) + lam * (y - x)| := by
          congr 1
          ring
        _ ≤ |G y - G x - lam * (y - x)| + |lam * (y - x)| := abs_add_le _ _
    have hlen : |G y - f| ≤ C * |y - x| := by
      calc
        |G y - f| ≤ |G y - G x - lam * (y - x)| + |lam * (y - x)| := htri
        _ ≤ |y - x| + |lam| * |y - x| := by
          rw [abs_mul]
          linarith
        _ = C * |y - x| := by dsimp [C]; ring
    exact hlen
  rw [eventually_nhdsWithin_iff] at hev_common
  obtain ⟨η, hηpos, hηball⟩ := Metric.mem_nhds_iff.mp hev_common
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨η, hηpos, C, hCpos, ?_⟩
    intro y hy hdist
    have hyball : y ∈ Metric.ball x η := by
      simpa [Real.dist_eq] using hdist
    exact hηball hyball hy
  · intro ε hε
    let δ : ℝ := min η (ε / C)
    have hδpos : 0 < δ := by
      exact lt_min hηpos (div_pos hε hCpos)
    refine ⟨δ, hδpos, ?_⟩
    intro y hy hdist
    have hηy : |y - x| < η := lt_of_lt_of_le hdist (min_le_left _ _)
    have hεy : |y - x| < ε / C := lt_of_lt_of_le hdist (min_le_right _ _)
    have hyball : y ∈ Metric.ball x η := by
      simpa [Real.dist_eq] using hηy
    obtain ⟨hderiv, hbound⟩ := hηball hyball hy
    refine ⟨hderiv, ?_⟩
    have hmul : C * |y - x| < C * (ε / C) :=
      mul_lt_mul_of_pos_left hεy hCpos
    have hcalc : C * (ε / C) = ε := by
      field_simp [hCpos.ne']
    linarith
  · intro ε hε
    let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
    let S : Set ℝ := MeasureTheory.Measure.support ν
    have hlo : (fun y : ℝ => F y - F x - f * (y - x)) =o[nhdsWithin x S] (fun y : ℝ => y - x) := by
      have h := hasDerivWithinAt_iff_isLittleO.mp hf
      convert h using 2 with y
      simp [F, S, smul_eq_mul]
      rw [mul_comm]
    have hev : ∀ᶠ y in nhdsWithin x S, |F y - F x - f * (y - x)| ≤ ε * |y - x| := by
      have hεev := hlo.bound hε
      refine hεev.mono ?_
      intro y hy
      simpa [Real.norm_eq_abs] using hy
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨δ, hδ, ?_⟩
    intro y hy hdist
    have hyball : y ∈ Metric.ball x δ := by
      simpa [Real.dist_eq] using hdist
    exact hball hyball hy
  /- @proof-region region.target-node.session.6ad6fdbfd591227e end -/

end Statlib.Imported

