import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory
open Filter Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem local_cdf_derivative_lipschitz_00c08625 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x : ℝ) (hx : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (δ : ℝ) (hδ : 0 < δ)
    (m : ℕ) (hm : 2 ≤ m)
    (hA_ord : (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)).OrdConnected)
    (hF_smooth : ContDiffOn ℝ (m : ℕ∞)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ))),
    ∃ ρ L : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ 0 ≤ L ∧
      ∀ t ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ) (x + ρ),
        DifferentiableWithinAt ℝ (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) t ∧
          |derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
                (MeasureTheory.Measure.support ν) t -
              derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
                (MeasureTheory.Measure.support ν) x| ≤
            L * |t - x| := by
  /- @proof-region region.target-node.session.875cb63bade4a4ef begin -/
  intro ν _ x hx hF_cont δ hδ m hm hA_ord hF_smooth
  have hcdf : ∀ z : ℝ,
      Statlib.StatFoundation.Convergence.populationCDF ν z = (ν (Set.Iic z)).toReal := by
    intro z
    rfl
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  have hAtomAll : ∀ z : ℝ, ν ({z} : Set ℝ) = 0 := by
    intro z
    let a : ℕ → ℝ := fun n => z - (1 / ((n : ℝ) + 1))
    have ha_lt : ∀ n, a n < z := by
      intro n
      have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      dsimp [a]
      linarith
    have ha_tendsto : Filter.Tendsto a Filter.atTop (𝓝 z) := by
      have hzero : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) := by
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      have hconst : Filter.Tendsto (fun _ : ℕ => z) Filter.atTop (𝓝 z) := tendsto_const_nhds
      simpa [a] using hconst.sub hzero
    have hsum : ∀ n, (ν (Set.Ioc (a n) z)).toReal = F z - F (a n) := by
      intro n
      have hdecomp : Set.Iic z = Set.Iic (a n) ∪ Set.Ioc (a n) z := by
        ext w
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hw
          by_cases hwa : w ≤ a n
          · exact Or.inl hwa
          · exact Or.inr ⟨lt_of_not_ge hwa, hw⟩
        · rintro (h | h)
          · exact h.trans (le_of_lt (ha_lt n))
          · exact h.2
      have hdisj : Disjoint (Set.Iic (a n)) (Set.Ioc (a n) z) := by
        rw [Set.disjoint_left]
        intro w hw1 hw2
        exact (not_lt_of_ge hw1) hw2.1
      have hrealdecomp : (ν (Set.Iic z)).toReal =
          (ν (Set.Iic (a n))).toReal + (ν (Set.Ioc (a n) z)).toReal := by
        rw [hdecomp, MeasureTheory.measure_union hdisj measurableSet_Ioc,
          ENNReal.toReal_add]
        · exact measure_ne_top ν (Set.Iic (a n))
        · exact measure_ne_top ν (Set.Ioc (a n) z)
      have hFz : F z = (ν (Set.Iic z)).toReal := hcdf z
      have hFa : F (a n) = (ν (Set.Iic (a n))).toReal := hcdf (a n)
      linarith
    have hcontAt : Filter.Tendsto F (𝓝 z) (𝓝 (F z)) := hF_cont.continuousAt
    have hlimF : Filter.Tendsto (fun n => F (a n)) Filter.atTop (𝓝 (F z)) :=
      hcontAt.comp ha_tendsto
    have hlimd : Filter.Tendsto (fun n => F z - F (a n)) Filter.atTop (𝓝 0) := by
      have hconstF : Filter.Tendsto (fun _ : ℕ => F z) Filter.atTop (𝓝 (F z)) :=
        tendsto_const_nhds
      simpa using hconstF.sub hlimF
    have hmono : ∀ n, (ν ({z} : Set ℝ)).toReal ≤ F z - F (a n) := by
      intro n
      have hsub : ({z} : Set ℝ) ⊆ Set.Ioc (a n) z := by
        intro w hw
        rw [Set.mem_singleton_iff] at hw
        subst w
        exact ⟨ha_lt n, le_rfl⟩
      have hle : ν ({z} : Set ℝ) ≤ ν (Set.Ioc (a n) z) := measure_mono hsub
      have hleR : (ν ({z} : Set ℝ)).toReal ≤ (ν (Set.Ioc (a n) z)).toReal :=
        ENNReal.toReal_mono (measure_ne_top ν (Set.Ioc (a n) z)) hle
      rw [hsum n] at hleR
      exact hleR
    have hlezero : (ν ({z} : Set ℝ)).toReal ≤ 0 := by
      have hconstC : Filter.Tendsto (fun _ : ℕ => (ν ({z} : Set ℝ)).toReal)
          Filter.atTop (𝓝 (ν ({z} : Set ℝ)).toReal) := tendsto_const_nhds
      exact le_of_tendsto_of_tendsto hconstC hlimd (Filter.Eventually.of_forall hmono)
    have hrealzero : (ν ({z} : Set ℝ)).toReal = 0 :=
      le_antisymm hlezero ENNReal.toReal_nonneg
    by_contra hne
    have hpos := ENNReal.toReal_pos hne (measure_ne_top ν ({z} : Set ℝ))
    linarith
  have hAtom : ν ({x} : Set ℝ) = 0 := hAtomAll x
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let A : Set ℝ := S ∩ Set.Ioo (x - δ) (x + δ)
  have hA_ordA : A.OrdConnected := hA_ord
  have hF_smoothA : ContDiffOn ℝ (m : ℕ∞) F A := hF_smooth
  have hcompl_zero : ν Sᶜ = 0 := by
    simpa [S] using (MeasureTheory.Measure.measure_compl_support (μ := ν))
  have hpos_nhds : ∀ z ∈ S, ∀ U : Set ℝ, U ∈ 𝓝 z → 0 < ν U := by
    intro z hz U hU
    have hfreq : ∃ᶠ u in (𝓝 z).smallSets, 0 < ν u :=
      MeasureTheory.Measure.mem_support_iff.mp hz
    have hev : ∀ᶠ u in (𝓝 z).smallSets, u ⊆ U :=
      Filter.eventually_smallSets_subset.mpr hU
    have hboth : ∃ᶠ u in (𝓝 z).smallSets, 0 < ν u ∧ u ⊆ U :=
      hfreq.and_eventually hev
    rcases hboth.exists with ⟨u, hpU, hsub⟩
    exact lt_of_lt_of_le hpU (measure_mono hsub)
  have hnonisolated : ∀ z ∈ S, ∀ ε > 0, ∃ y ∈ S, y ≠ z ∧ |y - z| < ε := by
    intro z hz ε hε
    let U : Set ℝ := Set.Ioo (z - ε) (z + ε)
    have hzU : z ∈ U := ⟨by linarith, by linarith⟩
    have hU_nhds : U ∈ 𝓝 z := isOpen_Ioo.mem_nhds hzU
    have hposU : 0 < ν U := hpos_nhds z hz U hU_nhds
    have hy_exists : ∃ y ∈ S ∩ U, y ≠ z := by
      by_contra hno
      have hsub : U ⊆ ({z} : Set ℝ) ∪ Sᶜ := by
        intro w hwU
        by_cases hwS : w ∈ S
        · left
          by_contra hwz
          exact hno ⟨w, ⟨hwS, hwU⟩, hwz⟩
        · exact Or.inr hwS
      have hUnionZero : ν (({z} : Set ℝ) ∪ Sᶜ) = 0 := by
        have hle : ν (({z} : Set ℝ) ∪ Sᶜ) ≤ ν ({z} : Set ℝ) + ν Sᶜ :=
          measure_union_le _ _
        have hzero : ν (({z} : Set ℝ) ∪ Sᶜ) ≤ 0 := by
          simpa [hAtomAll z, hcompl_zero] using hle
        exact le_antisymm hzero (zero_le _)
      have hUzero : ν U = 0 := measure_mono_null hsub hUnionZero
      rw [hUzero] at hposU
      exact (lt_irrefl (0 : ENNReal)) hposU
    rcases hy_exists with ⟨y, hySU, hyz⟩
    rcases hySU with ⟨hyS, hyU⟩
    refine ⟨y, hyS, hyz, ?_⟩
    exact abs_lt.mpr ⟨by linarith [hyU.1], by linarith [hyU.2]⟩
  have hxS : x ∈ S := hx
  have hA_unique : UniqueDiffOn ℝ A := by
    intro z hzA
    rw [uniqueDiffWithinAt_iff_accPt, accPt_iff_frequently]
    intro hnotEventually
    rcases Metric.mem_nhds_iff.mp hnotEventually with ⟨ε₁, hε₁, hballNot⟩
    have hzlow : x - δ < z := hzA.2.1
    have hzhigh : z < x + δ := hzA.2.2
    let ε₂ : ℝ := min (z - (x - δ)) ((x + δ) - z) / 2
    have hε₂ : 0 < ε₂ := by
      have hmin : 0 < min (z - (x - δ)) ((x + δ) - z) :=
        lt_min (by linarith) (by linarith)
      dsimp [ε₂]
      linarith
    have hε₂_left : ε₂ < z - (x - δ) := by
      have hle : min (z - (x - δ)) ((x + δ) - z) ≤ z - (x - δ) := min_le_left _ _
      dsimp [ε₂]
      linarith
    have hε₂_right : ε₂ < (x + δ) - z := by
      have hle : min (z - (x - δ)) ((x + δ) - z) ≤ (x + δ) - z := min_le_right _ _
      dsimp [ε₂]
      linarith
    let ε : ℝ := min ε₁ ε₂
    have hε_pos : 0 < ε := lt_min hε₁ hε₂
    have hε_le₁ : ε ≤ ε₁ := min_le_left _ _
    have hε_le₂ : ε ≤ ε₂ := min_le_right _ _
    rcases hnonisolated z hzA.1 ε hε_pos with ⟨w, hwS, hwz, hwdist⟩
    have hwball : w ∈ Metric.ball z ε₁ := by
      simp only [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le hwdist hε_le₁
    have hwabs : |w - z| < ε₂ := lt_of_lt_of_le hwdist hε_le₂
    have hwabs' := abs_lt.mp hwabs
    have hwA : w ∈ A := by
      refine ⟨hwS, ?_⟩
      constructor <;> linarith [hwabs'.1, hwabs'.2, hε₂_left, hε₂_right, hzlow, hzhigh]
    exact (hballNot hwball) ⟨hwz, hwA⟩
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt_delta : r < δ := by dsimp [r]; linarith
  have hm_deriv : (1 : WithTop ℕ∞) + 1 ≤ (m : WithTop ℕ∞) := by
    norm_num
    exact_mod_cast hm
  have hm_ne_zero : (m : WithTop ℕ∞) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 by omega)
  let f : ℝ → ℝ := derivWithin F A
  have hf_smooth : ContDiffOn ℝ (1 : WithTop ℕ∞) f A := by
    simpa [f] using hF_smoothA.derivWithin hA_unique hm_deriv
  have hf_diff : DifferentiableOn ℝ f A := hf_smooth.differentiableOn (by simp)
  have hf_deriv_cont : ContinuousOn (derivWithin f A) A :=
    hf_smooth.continuousOn_derivWithin hA_unique (by simp)
  have hF_diff : DifferentiableOn ℝ F A := hF_smoothA.differentiableOn hm_ne_zero
  let K : Set ℝ := S ∩ Set.Icc (x - r) (x + r)
  have hK_sub_A : K ⊆ A := by
    intro z hz
    rcases hz with ⟨hzS, hzI⟩
    refine ⟨hzS, ?_⟩
    constructor <;> linarith [hzI.1, hzI.2, hr_lt_delta]
  have hK_ord : K.OrdConnected := by
    refine ⟨fun a ha b hb c hc => ?_⟩
    rcases ha with ⟨haS, haI⟩
    rcases hb with ⟨hbS, hbI⟩
    have haA : a ∈ A := hK_sub_A ⟨haS, haI⟩
    have hbA : b ∈ A := hK_sub_A ⟨hbS, hbI⟩
    have hcA : c ∈ A := hA_ordA.out haA hbA hc
    have hcS : c ∈ S := hcA.1
    rw [Set.mem_Icc] at hc
    refine ⟨hcS, ?_⟩
    constructor <;> linarith [haI.1, hc.1, hc.2, hbI.2]
  have hK_convex : Convex ℝ K := (convex_iff_ordConnected).mpr hK_ord
  have hS_closed : IsClosed S := by
    simpa [S] using (MeasureTheory.Measure.isClosed_support (μ := ν))
  have hIcc_compact : IsCompact (Set.Icc (x - r) (x + r)) := isCompact_Icc
  have hK_compact : IsCompact K := by
    have h := hIcc_compact.inter_right hS_closed
    simpa [K, Set.inter_comm] using h
  have hxK : x ∈ K := by
    refine ⟨hxS, ?_⟩
    constructor <;> linarith [hr_pos]
  have hg_cont_K : ContinuousOn (derivWithin f A) K := hf_deriv_cont.mono hK_sub_A
  rcases hK_compact.exists_bound_of_continuousOn hg_cont_K with ⟨M₀, hM₀⟩
  let L : ℝ := max M₀ 0
  have hL_nonneg : 0 ≤ L := le_max_right _ _
  have hg_bound : ∀ z ∈ K, ‖derivWithin f A z‖ ≤ L := by
    intro z hz
    exact le_trans (hM₀ z hz) (le_max_left _ _)
  have hS_unique : UniqueDiffOn ℝ S := by
    intro z hz
    rw [uniqueDiffWithinAt_iff_accPt, accPt_iff_frequently]
    intro hnot
    rcases Metric.mem_nhds_iff.mp hnot with ⟨ε, hε, hballNot⟩
    rcases hnonisolated z hz ε hε with ⟨w, hwS, hwz, hwdist⟩
    have hwball : w ∈ Metric.ball z ε := by
      simp only [Metric.mem_ball, Real.dist_eq]
      exact hwdist
    exact (hballNot hwball) ⟨hwz, hwS⟩
  have hMVT : ∀ t ∈ K, |f t - f x| ≤ L * |t - x| := by
    intro t htK
    have hhas : ∀ z ∈ K, HasDerivWithinAt f (derivWithin f A z) K z := by
      intro z hzK
      have hzA := hK_sub_A hzK
      exact (hf_diff z hzA).hasDerivWithinAt.mono hK_sub_A
    have hres := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (𝕜 := ℝ) hhas hg_bound hK_convex hxK htK
    simpa [Real.norm_eq_abs] using hres
  have hderiv_S : ∀ w ∈ A,
      DifferentiableWithinAt ℝ F S w ∧ derivWithin F S w = f w := by
    intro w hwA
    have hwV : w ∈ Set.Ioo (x - δ) (x + δ) := hwA.2
    have hfilter : nhdsWithin w S = nhdsWithin w A := by
      exact nhdsWithin_eq_nhdsWithin (a := w)
        (s := Set.Ioo (x - δ) (x + δ)) (t := S) (u := A)
        hwV isOpen_Ioo (by ext z; simp [A])
    have hhasA : HasDerivWithinAt F (f w) A w :=
      (hF_diff w hwA).hasDerivWithinAt
    have hhasS : HasDerivWithinAt F (f w) S w := by
      unfold HasDerivWithinAt at hhasA ⊢
      rw [← hfilter] at hhasA
      exact hhasA
    have hdiffS : DifferentiableWithinAt ℝ F S w := hhasS.differentiableWithinAt
    have hderiv : derivWithin F S w = f w :=
      hhasS.derivWithin (hS_unique w hwA.1)
    exact ⟨hdiffS, hderiv⟩
  have hxA : x ∈ A := by
    refine ⟨hxS, ?_⟩
    constructor <;> linarith [hδ]
  refine ⟨r, L, hr_pos, le_of_lt hr_lt_delta, hL_nonneg, ?_⟩
  intro t ht
  rcases ht with ⟨htS, htI⟩
  have htA : t ∈ A := by
    refine ⟨htS, ?_⟩
    constructor <;> linarith [htI.1, htI.2, hr_lt_delta]
  have htK : t ∈ K := ⟨htS, ⟨le_of_lt htI.1, le_of_lt htI.2⟩⟩
  rcases hderiv_S t htA with ⟨hDiff_t, hDeriv_t⟩
  rcases hderiv_S x hxA with ⟨_, hDeriv_x⟩
  refine ⟨hDiff_t, ?_⟩
  have hmvt := hMVT t htK
  change |derivWithin F S t - derivWithin F S x| ≤ L * |t - x|
  simpa [hDeriv_t, hDeriv_x] using hmvt
  /- @proof-region region.target-node.session.875cb63bade4a4ef end -/

end Statlib.Imported

