import Lean
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Vocabulary
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Base
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ProvedNodes.Node_2437510390_00d546a9_e5ee4328
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ExternalNodes.Node_9286fec30d0548c29675

namespace PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem all_moments_bulk_edge_def9f3ba : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_ident : ∀ p : UpperTriIndex,
      ProbabilityTheory.IdentDistrib (upperTriX ε p)
        (upperTriX ε ⟨(0, 1), by norm_num⟩) μ μ)
    (hε_mem : ∀ (p : UpperTriIndex) (m : ℕ), 1 ≤ m →
      MeasureTheory.MemLp (upperTriX ε p) (m : ENNReal) μ)
    (hε_mean : ∀ p : UpperTriIndex, ∫ ω, upperTriX ε p ω ∂μ = 0)
    (hε_second : ∀ p : UpperTriIndex, ∫ ω, (upperTriX ε p ω) ^ 2 ∂μ = (1 : ℝ))
    (r : ℕ) (τ : Fin r → ℝ)
    (hτ_pos : ∀ q : Fin r, 0 < τ q)
    (hτ_anti : Antitone τ)
    (u v : (n : ℕ) → Fin r → Fin n → ℝ)
    (h_ortho : ∀ n : ℕ, 2 * r ≤ n → IsOrthonormalPair (u n) (v n)),
    ∀ᵐ ω ∂μ,
      ∀ k : ℕ, 1 ≤ k →
        Tendsto
          (fun n => matrixEigenvalueProcess τ u v ε n
            (supercriticalCount (1 : ℝ) τ + k) ω)
          atTop (𝓝 (2 : ℝ)) := by
  /- @proof-region region.target-node.session.83a1d2f4f1c51950 begin -/
  intro Ω _ μ _ ε hε_meas hε_indep hε_ident hε_mem hε_mean hε_second
    r τ hτ_pos hτ_anti u v h_ortho
  have hOut := all_moments_outliers_and_bulk_bound_00d546a9
    ε hε_meas hε_indep hε_ident hε_mem hε_mean hε_second
    r τ hτ_pos hτ_anti u v h_ortho
  let p0 : UpperTriIndex := ⟨(0, 1), by norm_num⟩
  let ν : Measure ℝ := Measure.map (upperTriX ε p0) μ
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    dsimp only [ν]
    rw [Measure.map_apply (hε_meas p0) MeasurableSet.univ]
    simp
  have hν_mean : ∫ x, x ∂ν = 0 := by
    change ∫ x, x ∂Measure.map (upperTriX ε p0) μ = 0
    have hint := MeasureTheory.integral_map (μ := μ) (φ := upperTriX ε p0)
      (f := fun x : ℝ => x) (hε_meas p0).aemeasurable
      measurable_id.aestronglyMeasurable
    exact hint.trans (hε_mean p0)
  have hν_second : ∫ x, x ^ 2 ∂ν = (1 : ℝ) := by
    change ∫ x, x ^ 2 ∂Measure.map (upperTriX ε p0) μ = (1 : ℝ)
    have hint := MeasureTheory.integral_map (μ := μ) (φ := upperTriX ε p0)
      (f := fun x : ℝ => x ^ 2) (hε_meas p0).aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable
    exact hint.trans (hε_second p0)
  have hν_mom : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν := by
    intro k
    change Integrable (fun x : ℝ => |x| ^ k)
      (Measure.map (upperTriX ε p0) μ)
    rw [MeasureTheory.integrable_map_measure
      (continuous_abs.pow k).measurable.aestronglyMeasurable
      (hε_meas p0).aemeasurable]
    by_cases hk : k = 0
    · subst k
      simpa [Function.comp_def] using
        (MeasureTheory.integrable_const (μ := μ) (1 : ℝ))
    · have hk1 : 1 ≤ k := by omega
      have hInt := MeasureTheory.MemLp.integrable_norm_pow
        (hε_mem p0 k hk1) hk
      simpa only [Function.comp_def, Real.norm_eq_abs] using hInt
  have hν_map : ∀ p : UpperTriIndex, Measure.map (upperTriX ε p) μ = ν := by
    intro p
    exact (hε_ident p).map_eq
  have hExt := PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.paper_50cb5d4118fe442f8b084f6b51bd5c0b
    ν hν_mean hν_second hν_mom ε hε_meas hε_indep hν_map
  have hConv := hExt.2.2.2.2 r τ u v hτ_pos hτ_anti h_ortho
  filter_upwards [hOut, hConv] with ω hOutω hConvω
  intro k hk
  unfold Statlib.StatFoundation.Convergence.WeakConvergence at hConvω
  have hSemiMeasure :
      (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.semicircleProbMeasure : Measure ℝ) =
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure := by
    rfl
  have hSemiDensity_pos : ∀ x : ℝ, 0 < x → x < 2 →
      0 < Statlib.RandomMatrix.Vocabulary.semicircleDensity x := by
    intro x hx hx2
    unfold Statlib.RandomMatrix.Vocabulary.semicircleDensity
    split_ifs with hxabs
    · have hxlt2 : |x| < 2 := by
        rw [abs_lt]
        constructor <;> linarith
      have h4 : 0 < 4 - x ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      have hsqrt : 0 < Real.sqrt (4 - x ^ 2) := Real.sqrt_pos.2 h4
      positivity
    · exfalso
      apply hxabs
      constructor <;> linarith
  have hDensMeas : Measurable (fun x : ℝ =>
      ENNReal.ofReal (Statlib.RandomMatrix.Vocabulary.semicircleDensity x)) := by
    unfold Statlib.RandomMatrix.Vocabulary.semicircleDensity
    have hcond : MeasurableSet {x : ℝ | -2 ≤ x ∧ x ≤ 2} := by measurability
    have hpiece : Measurable (fun x : ℝ =>
        if -2 ≤ x ∧ x ≤ 2 then Real.sqrt (4 - x ^ 2) / (2 * Real.pi) else 0) := by
      refine Measurable.ite hcond ?_ measurable_const
      measurability
    exact ENNReal.measurable_ofReal.comp hpiece
  have hSemi_pos : ∀ a : ℝ, 0 < a → a < 2 →
      0 < Statlib.RandomMatrix.Vocabulary.semicircleMeasure (Set.Ioi a) := by
    intro a ha ha2
    unfold Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    rw [MeasureTheory.withDensity_apply' _ (Set.Ioi a)]
    rw [MeasureTheory.setLIntegral_pos_iff hDensMeas]
    have hsubset : Set.Ioo a 2 ⊆
        Function.support (fun x : ℝ =>
          ENNReal.ofReal (Statlib.RandomMatrix.Vocabulary.semicircleDensity x)) ∩
          Set.Ioi a := by
      intro x hx
      constructor
      · exact (ENNReal.ofReal_pos.mpr
          (hSemiDensity_pos x (by linarith [hx.1]) hx.2)).ne'
      · exact hx.1
    have hvol : 0 < volume (Set.Ioo a (2 : ℝ)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact lt_of_lt_of_le hvol (MeasureTheory.measure_mono hsubset)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let η := min (δ / 2) 1
  have hη_pos : 0 < η := lt_min (by linarith) zero_lt_one
  have hη_lt2 : η < 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let a := 2 - η
  have ha0 : 0 < a := by linarith
  have ha2 : a < 2 := by linarith
  haveI : IsProbabilityMeasure Statlib.RandomMatrix.Vocabulary.semicircleMeasure :=
    Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure
  have hc_pos : 0 < Statlib.RandomMatrix.Vocabulary.semicircleMeasure (Set.Ioi a) :=
    hSemi_pos a ha0 ha2
  have hc_top : Statlib.RandomMatrix.Vocabulary.semicircleMeasure (Set.Ioi a) ≠ ⊤ := by
    have hle : Statlib.RandomMatrix.Vocabulary.semicircleMeasure (Set.Ioi a) ≤ (1 : ENNReal) := by
      simpa using MeasureTheory.measure_mono
        (μ := Statlib.RandomMatrix.Vocabulary.semicircleMeasure)
        (Set.subset_univ (Set.Ioi a))
    exact ne_top_of_le_ne_top (by simp) hle
  have hlim : Statlib.RandomMatrix.Vocabulary.semicircleMeasure (Set.Ioi a) ≤
      Filter.liminf
        (fun n => (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.observedESM τ u v ε n ω : Measure ℝ) (Set.Ioi a))
        atTop := by
    have hp := MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      hConvω (G := Set.Ioi a) isOpen_Ioi
    simpa [hSemiMeasure] using hp
  have hmass_ev : ∀ᶠ n in atTop,
      (Statlib.RandomMatrix.Vocabulary.semicircleMeasure (Set.Ioi a)) / 2 <
        (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.observedESM τ u v ε n ω : Measure ℝ) (Set.Ioi a) := by
    have hget := (Filter.le_liminf_iff (f := atTop)
      (u := fun n =>
        (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.observedESM τ u v ε n ω : Measure ℝ) (Set.Ioi a))).mp hlim
    exact hget (Statlib.RandomMatrix.Vocabulary.semicircleMeasure (Set.Ioi a) / 2)
      (ENNReal.half_lt_self hc_pos.ne' hc_top)
  have hEmp : ∀ n : ℕ, 0 < n →
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.observedESM τ u v ε n ω (Set.Ioi a) =
        ((Finset.univ.filter (fun i : Fin n =>
          a < descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) i)).card : ENNReal) /
          (n : ENNReal) := by
    intro n hn
    unfold PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.observedESM
    unfold PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.hermitianEmpiricalSpectralMeasure
    dsimp only
    rw [MeasureTheory.FiniteMeasure.normalize_eq_of_nonzero]
    · dsimp only [MeasureTheory.FiniteMeasure.mass]
      simp only [MeasureTheory.FiniteMeasure.coeFn_mk,
        MeasureTheory.Measure.coe_finset_sum, Finset.sum_apply,
        MeasureTheory.Measure.dirac_apply, Set.indicator_apply,
        Set.mem_univ, Set.mem_Ioi, Pi.one_apply, if_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_ite, mul_zero, add_zero,
        ENNReal.toNNReal_natCast]
      have hn0 : (n : NNReal) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt hn)
      rw [ENNReal.coe_mul, ENNReal.coe_inv hn0]
      simp only [ENNReal.coe_natCast]
      rw [div_eq_mul_inv, mul_comm]
      rfl
    · intro hzero
      have h : (((⟨∑ i : Fin n,
          Measure.dirac (descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) i),
            by infer_instance⟩ : FiniteMeasure ℝ) : Measure ℝ)) Set.univ = 0 := by
        simpa using congrArg (fun ν : FiniteMeasure ℝ =>
          ((ν : Measure ℝ) Set.univ)) hzero
      simp [MeasureTheory.FiniteMeasure.coeFn_mk,
        MeasureTheory.Measure.coe_finset_sum, Finset.sum_apply,
        MeasureTheory.Measure.dirac_apply, Set.indicator_apply,
        Set.mem_univ, Pi.one_apply, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        ENNReal.toNNReal_natCast, Nat.ne_of_gt hn] at h
  have hcount_ev : ∀ᶠ n in atTop,
      (Statlib.RandomMatrix.Vocabulary.semicircleMeasure (Set.Ioi a)) / 2 <
        ((Finset.univ.filter (fun i : Fin n =>
          a < descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) i)).card : ENNReal) /
          (n : ENNReal) := by
    filter_upwards [hmass_ev, Filter.eventually_ge_atTop (1 : ℕ)] with n hnMass hn1
    rw [← MeasureTheory.ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hnMass
    rw [hEmp n (by omega)] at hnMass
    exact hnMass
  let c : ENNReal := Statlib.RandomMatrix.Vocabulary.semicircleMeasure (Set.Ioi a) / 2
  have hc2pos : 0 < c := by
    dsimp only [c]
    rw [ENNReal.div_pos_iff]
    exact ⟨hc_pos.ne', by norm_num⟩
  have hc2top : c ≠ ⊤ := ne_top_of_lt (ENNReal.half_lt_self hc_pos.ne' hc_top)
  let θ : ℝ := c.toReal
  have hθpos : 0 < θ := ENNReal.toReal_pos hc2pos.ne' hc2top
  let j := supercriticalCount (1 : ℝ) τ + k
  obtain ⟨N, hN⟩ := exists_nat_gt ((j : ℝ) / θ)
  have hcard_ev : ∀ᶠ n in atTop,
      j ≤ (Finset.univ.filter (fun i : Fin n =>
        a < descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) i)).card := by
    filter_upwards [hcount_ev, Filter.eventually_ge_atTop (max N 1)] with n hncard hnN
    have hn1 : 0 < n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hleN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_max_le_left hnN)
    have hnrat : (j : ℝ) / θ < (n : ℝ) := lt_of_lt_of_le hN hleN
    have hjlt : (j : ℝ) < (n : ℝ) * θ := (div_lt_iff₀ hθpos).mp hnrat
    have hratio : (j : ℝ) / (n : ℝ) < θ := by
      rw [div_lt_iff₀ hnpos]
      linarith
    have hfinite : ((Finset.univ.filter (fun i : Fin n =>
        a < descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) i)).card : ENNReal) /
          (n : ENNReal) ≠ ⊤ := by
      exact ENNReal.div_ne_top (by simp) (by simp [hn1.ne'])
    have hcard_real : θ <
        (((Finset.univ.filter (fun i : Fin n =>
          a < descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) i)).card : ℝ) /
            (n : ℝ)) := by
      have hto := (ENNReal.toReal_lt_toReal hc2top hfinite).2 (by simpa [c] using hncard)
      simpa [θ, ENNReal.toReal_div, ENNReal.toReal_natCast] using hto
    by_contra hnot
    have hcard_lt : ((Finset.univ.filter (fun i : Fin n =>
        a < descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) i)).card : ℝ) < j := by
      exact_mod_cast (Nat.lt_of_not_ge hnot)
    have hdivlt : (((Finset.univ.filter (fun i : Fin n =>
        a < descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) i)).card : ℝ) / (n : ℝ)) <
          (j : ℝ) / (n : ℝ) := div_lt_div_of_pos_right hcard_lt hnpos
    linarith
  have hdist_ev : ∀ᶠ n in atTop,
      dist (matrixEigenvalueProcess τ u v ε n j ω) (2 : ℝ) < δ := by
    filter_upwards [hcard_ev, hOutω.2 η hη_pos] with n hcard hup
    have hjle : j ≤ n := by
      have hle : (Finset.univ.filter (fun i : Fin n =>
          a < descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) i)).card ≤ n := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n =>
          a < descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) i))
      exact le_trans hcard hle
    let hHerm := observedHermitian_isHermitian τ u v ε n ω
    let e : Fin n → ℝ := descendingEigenvalues hHerm
    have hAnti : Antitone e := by
      intro x y hxy
      exact hHerm.eigenvalues₀_antitone (by
        simpa [e, descendingEigenvalues] using hxy)
    have hidx : a < e ⟨j - 1, by omega⟩ := by
      by_contra hnot
      have hnotle : e ⟨j - 1, by omega⟩ ≤ a := le_of_not_gt hnot
      have hsub : (Finset.univ.filter (fun i : Fin n => a < e i)) ⊆
          Finset.univ.filter (fun i : Fin n => (i : ℕ) < j - 1) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hge
        have hge' : j - 1 ≤ (i : ℕ) := by omega
        have hidxle : (⟨j - 1, by omega⟩ : Fin n) ≤ i := Fin.le_def.mpr hge'
        have hle := hAnti hidxle
        linarith
      have hcardlt : (Finset.univ.filter (fun i : Fin n => a < e i)).card ≤ j - 1 := by
        let s := Finset.univ.filter (fun i : Fin n => (i : ℕ) < j - 1)
        have hsle : s.card ≤ j - 1 := by
          have himg : s.image (fun i : Fin n => (i : ℕ)) ⊆ Finset.range (j - 1) := by
            intro q hq
            rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
            exact Finset.mem_range.mpr (by simpa [s] using hi)
          have hc := Finset.card_le_card himg
          have hinj : Function.Injective (fun i : Fin n => (i : ℕ)) := fun x y hxy => Fin.ext hxy
          rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hc
          exact hc
        exact le_trans (Finset.card_le_card hsub) hsle
      have hcard' : j ≤ (Finset.univ.filter (fun i : Fin n => a < e i)).card := by
        simpa only [e] using hcard
      omega
    have hlamLower : 2 - η < matrixEigenvalueProcess τ u v ε n j ω := by
      have hLamDef : matrixEigenvalueProcess τ u v ε n j ω =
          descendingEigenvalues hHerm ⟨j - 1, by omega⟩ := by
        dsimp [matrixEigenvalueProcess, jthEigenvalue]
        rw [dif_pos (show 1 ≤ j ∧ j ≤ n by omega)]
      rw [hLamDef]
      simpa [a] using hidx
    have hlamUpper : matrixEigenvalueProcess τ u v ε n j ω ≤
        matrixEigenvalueProcess τ u v ε n (supercriticalCount (1 : ℝ) τ + 1) ω := by
      dsimp [matrixEigenvalueProcess, jthEigenvalue]
      rw [dif_pos (show 1 ≤ j ∧ j ≤ n by omega),
        dif_pos (show 1 ≤ supercriticalCount (1 : ℝ) τ + 1 ∧
          supercriticalCount (1 : ℝ) τ + 1 ≤ n by omega)]
      apply hAnti
      exact Fin.le_def.mpr (by dsimp [j]; omega)
    have hlamUpper2 : matrixEigenvalueProcess τ u v ε n j ω ≤ 2 + η :=
      le_trans hlamUpper hup.2
    rw [Real.dist_eq, abs_lt]
    have hηle : η ≤ δ / 2 := min_le_left _ _
    constructor <;> linarith
  exact Filter.eventually_atTop.mp hdist_ev
  /- @proof-region region.target-node.session.83a1d2f4f1c51950 end -/

end Statlib.Imported

