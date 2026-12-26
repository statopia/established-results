import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

theorem Theorem_1
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ)
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (K : ℝ → ℝ)
    (h : ℕ → ℝ)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) ν μ)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (hK_nonneg : ∀ u, 0 ≤ K u)
    (hK_symm : ∀ u, K (-u) = K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1)
    (hh_pos : ∀ n, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (hh_bal : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) Filter.atTop Filter.atTop)
    (hh_rate : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (n : ℝ) * (h n) ^ (2 * p + 1))
      (fun _ : ℕ => (1 : ℝ)))
    (hZ_meas : ∀ n,
      AEMeasurable (standardizedEstimator ν X p K x h n) μ) :
    Statlib.StatFoundation.Convergence.WeakConvergence
      (lawSequence μ (standardizedEstimator ν X p K x h) hZ_meas)
      standardNormalLaw
:= by
  /- @proof-region region.root.d10c208cf200 begin -/
  classical
  have hh_nh : Filter.Tendsto (fun n : ℕ => (n : ℝ) * h n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop] at hh_bal ⊢
    intro A
    filter_upwards [hh_bal A, hh_zero.eventually (Iio_mem_nhds zero_lt_one)] with n hn hlt
    have hle : (n : ℝ) * (h n) ^ 2 ≤ (n : ℝ) * h n := by
      have hp := hh_pos n
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hsq : (h n) ^ 2 ≤ h n := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq hn0
    exact le_trans hn hle
  have hX_support : ∀ i : ℕ, ∀ᵐ ω ∂μ, X i ω ∈ MeasureTheory.Measure.support ν := by
    intro i
    have hae_support : ∀ᵐ y ∂ν, y ∈ MeasureTheory.Measure.support ν := by
      rw [MeasureTheory.ae_iff]
      exact MeasureTheory.Measure.measure_compl_support (μ := ν)
    have hclosed : IsClosed (MeasureTheory.Measure.support ν) := by
      have hopen : IsOpen (MeasureTheory.Measure.support ν)ᶜ := by
        rw [MeasureTheory.Measure.compl_support_eq_sUnion]
        exact isOpen_sUnion (fun t ht => ht.1)
      simpa using hopen.isClosed_compl
    have hsup_meas : MeasurableSet (MeasureTheory.Measure.support ν) := hclosed.measurableSet
    have hnull : μ ((X i) ⁻¹' (MeasureTheory.Measure.support ν)ᶜ) = 0 := by
      rw [← MeasureTheory.Measure.map_apply (hX_meas i) hsup_meas.compl,
        (hX_law i).map_eq]
      exact MeasureTheory.Measure.measure_compl_support
    rw [MeasureTheory.ae_iff]
    simpa only [Set.mem_compl_iff] using hnull
  obtain ⟨hE_ob, hSing, Δ, hΔ_meas, hΔ_ob, hΔ_formula⟩ :=
    gram_matrix_concentration_inverse_4ecee895 μ ν X p hp x hx_support h_support_smooth K h hX_meas hX_indep hX_ident hX_law hX_support hF_cont hf_pos hK_nonneg hK_cont hK_support hh_pos hh_zero hh_nh
  obtain ⟨hBS_rem, hBS_ob⟩ :=
    smoothing_bias_rate_c07b4881 μ ν X p hp x hx_support h_support_smooth K h hX_meas hX_indep hX_ident hX_law hF_cont hf_pos hK_nonneg hK_cont hK_support hh_pos hh_zero hh_nh hh_rate
  let H : ℕ → ℝ → Fin (p + 1) → ℝ := fun n z i =>
    ∫ y : ℝ, (((if z ≤ y then (1 : ℝ) else (0 : ℝ)) -
        Statlib.StatFoundation.Convergence.populationCDF ν y) *
      K ((y - x) / h n) *
      polyBasis p ((y - x) / h n) i) ∂ν
  have hK_meas : Measurable K := by
    let s : Set ℝ := Set.Icc (-1 : ℝ) 1
    have hs_closed : IsClosed s := isClosed_Icc
    have hs_meas : MeasurableSet s := hs_closed.measurableSet
    have hKZero : ∀ u : ℝ, u ∉ s → K u = 0 := by
      intro u hu
      have hnot : u ∉ closure (Function.support K) := by
        simpa [s, hK_support] using hu
      by_contra hne
      exact hnot (subset_closure hne)
    have hsub : Measurable (fun u : s => K (u : ℝ)) :=
      (continuousOn_iff_continuous_restrict.mp hK_cont).measurable
    have hemb : MeasurableEmbedding (Subtype.val : s → ℝ) :=
      MeasurableEmbedding.subtype_coe hs_meas
    intro t ht
    let A : Set s := {u : s | K (u : ℝ) ∈ t}
    have hA : MeasurableSet A := hsub ht
    have hA' : MeasurableSet ((Subtype.val : s → ℝ) '' A) :=
      hemb.measurableSet_image.mpr hA
    let B : Set ℝ := if (0 : ℝ) ∈ t then sᶜ else ∅
    have hB : MeasurableSet B := by
      by_cases h0 : (0 : ℝ) ∈ t
      · simp [B, h0, hs_meas.compl]
      · simp [B, h0]
    have hEq : {u : ℝ | K u ∈ t} = B ∪ ((Subtype.val : s → ℝ) '' A) := by
      ext u
      by_cases hu : u ∈ s
      · have hnotB : u ∉ B := by
          by_cases h0 : (0 : ℝ) ∈ t <;> simp [B, h0, hu]
        simp only [Set.mem_setOf_eq, Set.mem_union, hnotB, false_or]
        constructor
        · intro hKu
          exact ⟨⟨u, hu⟩, hKu, rfl⟩
        · rintro ⟨v, hv, hvval⟩
          subst hvval
          exact hv
      · have huB : u ∈ B ↔ (0 : ℝ) ∈ t := by
          by_cases h0 : (0 : ℝ) ∈ t <;> simp [B, h0, hu]
        have hnotA : u ∉ ((Subtype.val : s → ℝ) '' A) := by
          rintro ⟨v, _, hvval⟩
          exact hu (hvval ▸ v.2)
        simp only [Set.mem_setOf_eq, hKZero u hu, Set.mem_union, huB, hnotA, or_false]
    change MeasurableSet {u : ℝ | K u ∈ t}
    rw [hEq]
    exact hB.union hA'
  have hH_eq : ∀ (n : ℕ) (z : ℝ) (i : Fin (p + 1)),
      H n z i =
        ∫ y : ℝ, (((if z ≤ y then (1 : ℝ) else (0 : ℝ)) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) *
          K ((y - x) / h n) *
          polyBasis p ((y - x) / h n) i) ∂ν := by
    intro n z i
    rfl
  have hH_coord_meas : ∀ (n : ℕ) (i : Fin (p + 1)),
      Measurable (fun z : ℝ => H n z i) := by
    intro n i
    have hprod_meas : Measurable (fun u : ℝ × ℝ =>
        (((if u.1 ≤ u.2 then (1 : ℝ) else (0 : ℝ)) -
            Statlib.StatFoundation.Convergence.populationCDF ν u.2) *
          K ((u.2 - x) / h n) *
          polyBasis p ((u.2 - x) / h n) i)) := by
      have hle : MeasurableSet {u : ℝ × ℝ | u.1 ≤ u.2} :=
        (isClosed_le continuous_fst continuous_snd).measurableSet
      have hind : Measurable (fun u : ℝ × ℝ =>
          if u.1 ≤ u.2 then (1 : ℝ) else (0 : ℝ)) :=
        Measurable.ite hle measurable_const measurable_const
      have hF : Measurable (fun u : ℝ × ℝ =>
          Statlib.StatFoundation.Convergence.populationCDF ν u.2) :=
        hF_cont.measurable.comp measurable_snd
      have hu : Measurable (fun u : ℝ × ℝ => (u.2 - x) / h n) :=
        (measurable_snd.sub measurable_const).div measurable_const
      have hKc : Measurable (fun u : ℝ × ℝ => K ((u.2 - x) / h n)) :=
        hK_meas.comp hu
      have hpoly : Measurable (fun u : ℝ × ℝ =>
          polyBasis p ((u.2 - x) / h n) i) := by
        simpa [polyBasis] using (continuous_pow (i : ℕ)).measurable.comp hu
      exact ((hind.sub hF).mul hKc).mul hpoly
    have hsm : StronglyMeasurable (fun z : ℝ =>
        ∫ y : ℝ, (((if z ≤ y then (1 : ℝ) else (0 : ℝ)) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) *
          K ((y - x) / h n) *
          polyBasis p ((y - x) / h n) i) ∂ν) :=
      StronglyMeasurable.integral_prod_right (ν := ν) hprod_meas.stronglyMeasurable
    exact stronglyMeasurable_iff_measurable.mp hsm
  rcases support_mass_design_invertibility_variance_f04cb9e0
      ν p hp x hx_support h_support_smooth K h hF_cont hf_pos hK_nonneg hK_symm
      hK_cont hK_support hh_pos hh_zero hh_bal hh_rate with
    ⟨hH_raw, M_A, hMA_nonneg, n_A, hA_raw, c_V_aux, C_V_aux, hcV_aux_pos,
      hcV_aux_le, n_V_aux, hAnV_aux, hV_raw⟩
  have hH_bound : ∃ C_H : ℝ, 0 ≤ C_H ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℝ, ‖H n z‖ ≤ C_H * h n := by
    rcases hH_raw with ⟨C_H, hCH_nonneg, hH_event⟩
    refine ⟨C_H, hCH_nonneg, ?_⟩
    filter_upwards [hH_event] with n hn z
    simpa [H, polyBasis] using hn z
  have hA_inv : ∃ M_A : ℝ, 0 ≤ M_A ∧ ∃ n_A : ℕ, ∀ n : ℕ, n_A ≤ n →
      IsUnit (asymptoticA ν p K x (h n)) ∧
        ‖(asymptoticA ν p K x (h n))⁻¹‖ ≤ M_A := by
    exact ⟨M_A, hMA_nonneg, n_A, hA_raw⟩
  let q : ℕ → Fin (p + 1) → ℝ := fun n =>
    (asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p)
  have hq_def : ∀ n : ℕ,
      q n = (asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p) := by
    intro n
    rfl
  let V : ℕ → ℝ := fun n =>
    ∑ i : Fin (p + 1), q n i * ((asymptoticB ν p K x (h n)).mulVec (q n)) i
  have hV_def : ∀ n : ℕ,
      V n = ∑ i : Fin (p + 1),
        q n i * ((asymptoticB ν p K x (h n)).mulVec (q n)) i := by
    intro n
    rfl
  have hV_bounds : ∃ c_V C_V : ℝ, ∃ n_V : ℕ,
      0 < c_V ∧ c_V ≤ C_V ∧ ∀ n : ℕ, n_V ≤ n →
        c_V ≤ V n ∧ V n ≤ C_V := by
    refine ⟨c_V_aux, C_V_aux, n_V_aux, hcV_aux_pos, hcV_aux_le, ?_⟩
    intro n hn
    have hVeq : V n =
        ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          (((asymptoticA ν p K x (h n))⁻¹).mulVec (slopeSelector p)) i *
            asymptoticB ν p K x (h n) i j *
          (((asymptoticA ν p K x (h n))⁻¹).mulVec (slopeSelector p)) j := by
      rw [hV_def n]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [q]
      ring
    rw [hVeq]
    exact hV_raw n hn
  let Z : ℕ → ℕ → Ω → ℝ := fun n j ω =>
    ∑ i : Fin (p + 1), q n i * H n (X j ω) i
  have hH_meas : ∀ n : ℕ, Measurable (fun z : ℝ => H n z) := by
    intro n
    exact measurable_pi_iff.mpr (hH_coord_meas n)
  have hZ_meas_each : ∀ n j : ℕ, Measurable (fun ω : Ω => Z n j ω) := by
    intro n j
    dsimp [Z]
    refine Finset.measurable_sum Finset.univ ?_
    intro i _
    exact measurable_const.mul ((hH_coord_meas n i).comp (hX_meas j))
  have hproj :=
    projection_variance_expansion_74f84ef8 μ ν X p hp x hx_support h_support_smooth K h hX_meas hX_indep hX_ident hX_law hF_cont hf_pos hK_nonneg hK_cont hK_support hh_pos hh_zero H hH_eq hH_bound hA_inv q hq_def V hV_def hV_bounds
  rcases hproj with ⟨hZ_basic, hZ_indep, hZ_var, hVarRatio, hSumZ_ob⟩
  rcases hZ_basic with ⟨C_Z, hCZ_nonneg, N_Z, hZ_basic⟩
  rcases hZ_indep with ⟨N_id, hZ_indep⟩
  rcases hZ_var with ⟨N_var, C_var, hCvar_nonneg, hZ_var⟩
  have hV_bounds_keep := hV_bounds
  rcases hV_bounds with ⟨c_V, C_V, n_V, hcV_pos, hcV_le_CV, hV_boundN⟩
  have hδpos : 0 < c_V / (2 * (C_var + 1)) := by positivity
  have hev_hsmall : ∀ᶠ n : ℕ in Filter.atTop, h n < c_V / (2 * (C_var + 1)) :=
    hh_zero.eventually (Iio_mem_nhds hδpos)
  rcases Filter.eventually_atTop.mp hev_hsmall with ⟨N_h, hN_h⟩
  let M : ℕ := max (max N_Z N_id) (max N_var n_V)
  let N0 : ℕ := max M (max N_h 1)
  have hN0_Z : N_Z ≤ N0 := by
    exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hN0_id : N_id ≤ N0 := by
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hN0_var : N_var ≤ N0 := by
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hN0_nV : n_V ≤ N0 := by
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hN0_h : N_h ≤ N0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN0_pos : 1 ≤ N0 := le_trans (le_max_right _ _) (le_max_right _ _)
  let Y : (n : ℕ) → Fin n → Ω → ℝ := fun n j ω =>
    if hn : n < N0 then
      Z N0 (j : ℕ) ω
    else Z n (j : ℕ) ω
  let s : ℕ → ℝ := fun n =>
    Real.sqrt (∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ 2 ∂μ)
  have hY_meas : ∀ (n : ℕ) (j : Fin n), Measurable (Y n j) := by
    intro n j
    dsimp [Y]
    split_ifs with hn
    · exact hZ_meas_each N0 _
    · exact hZ_meas_each n (j : ℕ)
  have hY_center : ∀ (n : ℕ), 1 ≤ n → ∀ j : Fin n,
      ∫ ω : Ω, Y n j ω ∂μ = 0 := by
    intro n hn j
    dsimp [Y]
    split_ifs with hnlt
    · let j0 : Fin N0 := ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt hnlt)⟩
      exact (hZ_basic N0 hN0_Z j0).2.1
    · have hN0le : N0 ≤ n := Nat.le_of_not_gt hnlt
      exact (hZ_basic n (le_trans hN0_Z hN0le) j).2.1
  have hY_four : ∀ (n : ℕ), 1 ≤ n → ∀ j : Fin n,
      Integrable (fun ω : Ω => |Y n j ω| ^ (4 : ℕ)) μ := by
    intro n hn j
    dsimp [Y]
    split_ifs with hnlt
    · let j0 : Fin N0 := ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt hnlt)⟩
      have hb := (hZ_basic N0 hN0_Z j0).2.2
      have hmeas4 : Measurable (fun ω : Ω => |Z N0 (j : ℕ) ω| ^ (4 : ℕ)) :=
        (continuous_pow (4 : ℕ)).measurable.comp (hZ_meas_each N0 (j : ℕ)).abs
      have hBN : 0 ≤ C_Z * h N0 := mul_nonneg hCZ_nonneg (le_of_lt (hh_pos N0))
      refine MeasureTheory.Integrable.of_bound hmeas4.aestronglyMeasurable
        ((C_Z * h N0) ^ (4 : ℕ)) ?_
      filter_upwards [hb] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 4
    · have hN0le : N0 ≤ n := Nat.le_of_not_gt hnlt
      have hb := (hZ_basic n (le_trans hN0_Z hN0le) j).2.2
      have hmeas4 : Measurable (fun ω : Ω => |Z n (j : ℕ) ω| ^ (4 : ℕ)) :=
        (continuous_pow (4 : ℕ)).measurable.comp (hZ_meas_each n (j : ℕ)).abs
      have hBN : 0 ≤ C_Z * h n := mul_nonneg hCZ_nonneg (le_of_lt (hh_pos n))
      refine MeasureTheory.Integrable.of_bound hmeas4.aestronglyMeasurable
        ((C_Z * h n) ^ (4 : ℕ)) ?_
      filter_upwards [hb] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 4
  have iIndepFun_subset : ∀ {N n : ℕ} (hle : n ≤ N)
      (f : Fin N → Ω → ℝ), ProbabilityTheory.iIndepFun f μ →
      ProbabilityTheory.iIndepFun
        (fun j : Fin n => f ⟨j.val, lt_of_lt_of_le j.isLt hle⟩) μ := by
    intro N n hle f hf
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
    intro S sets hsets
    let emb : Fin n ↪ Fin N :=
      ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hle⟩, by
        intro a b hab
        have hval : a.val = b.val :=
          congrArg (fun x : Fin N => x.val) hab
        exact Fin.ext hval⟩
    let T : Finset (Fin N) := S.map emb
    let setsT : Fin N → Set ℝ := fun i =>
      if h : ∃ j ∈ S, emb j = i then sets (Classical.choose h) else Set.univ
    have hsetsT : ∀ i ∈ T, MeasurableSet (setsT i) := by
      intro i hi
      dsimp [setsT]
      split_ifs with h
      · exact hsets _ (Classical.choose_spec h).1
      · exact MeasurableSet.univ
    have hsetsT_emb : ∀ i ∈ S, setsT (emb i) = sets i := by
      intro i hi
      have hex : ∃ j ∈ S, emb j = emb i := ⟨i, hi, rfl⟩
      dsimp [setsT]
      rw [dif_pos hex]
      have hc := Classical.choose_spec hex
      have hjeq : Classical.choose hex = i := emb.injective hc.2
      rw [hjeq]
    have hInter : (⋂ i ∈ S, (f (emb i)) ⁻¹' sets i) =
        (⋂ i ∈ T, f i ⁻¹' setsT i) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro hω i hiT
        have hiT' : i ∈ S.map emb := hiT
        rcases Finset.mem_map.mp hiT' with ⟨j, hj, rfl⟩
        rw [hsetsT_emb j hj]
        exact hω j hj
      · intro hω i hi
        have hmem : emb i ∈ T := Finset.mem_map.mpr ⟨i, hi, rfl⟩
        have h := hω (emb i) hmem
        rw [hsetsT_emb i hi] at h
        exact h
    have hProd : (∏ i ∈ S, μ ((f (emb i)) ⁻¹' sets i)) =
        (∏ i ∈ T, μ (f i ⁻¹' setsT i)) := by
      dsimp [T]
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl (fun i hi => by rw [hsetsT_emb i hi])
    have hmain := hf T hsetsT
    rw [← hInter, ← hProd] at hmain
    exact hmain
  have hY_indep : ∀ (n : ℕ), 1 ≤ n → ProbabilityTheory.iIndepFun (Y n) μ := by
    intro n hn
    by_cases hnlt : n < N0
    · have hYeq : Y n = (fun j : Fin n => fun ω => Z N0 (j : ℕ) ω) := by
        funext j ω
        dsimp [Y]
        exact dif_pos hnlt
      rw [hYeq]
      have hle : n ≤ N0 := Nat.le_of_lt hnlt
      exact iIndepFun_subset hle (fun j : Fin N0 => fun ω => Z N0 (j : ℕ) ω)
        (hZ_indep N0 hN0_id).1
    · have hN0le : N0 ≤ n := Nat.le_of_not_gt hnlt
      have hYeq : Y n = (fun j : Fin n => fun ω => Z n (j : ℕ) ω) := by
        funext j ω
        dsimp [Y]
        exact dif_neg hnlt
      rw [hYeq]
      exact (hZ_indep n (le_trans hN0_id hN0le)).1
  have hY_sq_int_eq : ∀ (n : ℕ), 1 ≤ n → ∀ j : Fin n,
      ∫ ω : Ω, (Y n j ω) ^ 2 ∂μ =
        ∫ ω : Ω, (Z (if n < N0 then N0 else n) 0 ω) ^ 2 ∂μ := by
    intro n hn j
    by_cases hnlt : n < N0
    · have hYeq : Y n j = (fun ω : Ω => Z N0 (j : ℕ) ω) := by
        funext ω
        dsimp [Y]
        exact dif_pos hnlt
      rw [hYeq]
      have hj : N0 ≤ N0 := le_refl N0
      let j0 : Fin N0 := ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt hnlt)⟩
      let z0 : Fin N0 := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hN0_pos⟩
      have hId : ProbabilityTheory.IdentDistrib
          (fun ω : Ω => Z N0 (j0 : ℕ) ω)
          (fun ω : Ω => Z N0 (z0 : ℕ) ω) μ μ :=
        (hZ_indep N0 hN0_id).2 j0 z0
      have hId2 := hId.comp (continuous_pow (2 : ℕ)).measurable
      have hint := hId2.integral_eq
      simpa [j0, z0, hnlt] using hint
    · have hN0le : N0 ≤ n := Nat.le_of_not_gt hnlt
      have hYeq : Y n j = (fun ω : Ω => Z n (j : ℕ) ω) := by
        funext ω
        dsimp [Y]
        exact dif_neg hnlt
      rw [hYeq]
      let z0 : Fin n := ⟨0, lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one hN0_pos) hN0le⟩
      have hId : ProbabilityTheory.IdentDistrib
          (fun ω : Ω => Z n (j : ℕ) ω)
          (fun ω : Ω => Z n (z0 : ℕ) ω) μ μ :=
        (hZ_indep n (le_trans hN0_id hN0le)).2 j z0
      have hId2 := hId.comp (continuous_pow (2 : ℕ)).measurable
      have hint := hId2.integral_eq
      simpa [hnlt, z0] using hint
  have hrow_var_lower : ∀ N : ℕ, N0 ≤ N →
      (c_V / 2) * (h N) ^ 3 ≤ ∫ ω : Ω, (Z N 0 ω) ^ 2 ∂μ := by
    intro N hN
    have hvarN := hZ_var N (le_trans hN0_var hN)
    rcases hvarN with ⟨hintN, heqN, hcloseN⟩
    have hV_N := (hV_boundN N (le_trans hN0_nV hN)).1
    have hsmallN : h N < c_V / (2 * (C_var + 1)) := hN_h N (le_trans hN0_h hN)
    have hlin : h N * (C_var + 1) < c_V / 2 := by
      have hpos1 : 0 < C_var + 1 := by positivity
      have hm := mul_lt_mul_of_pos_right hsmallN hpos1
      have hcalc : c_V / (2 * (C_var + 1)) * (C_var + 1) = c_V / 2 := by
        field_simp
      simpa [hcalc] using hm
    have hCsmall : C_var * h N < c_V / 2 := by
      have hmul : C_var * h N ≤ (C_var + 1) * h N := by
        nlinarith [hh_pos N]
      linarith [hlin, hmul]
    have hpow3 : 0 < (h N) ^ 3 := pow_pos (hh_pos N) 3
    have hclose_l := (abs_le.mp hcloseN).1
    have hCpow : C_var * (h N) ^ (4 : ℕ) ≤ (c_V / 2) * (h N) ^ 3 := by
      have hpow_eq : (h N) ^ (4 : ℕ) = h N * (h N) ^ 3 := by ring
      rw [hpow_eq]
      have hm := mul_le_mul_of_nonneg_right (le_of_lt hCsmall) (le_of_lt hpow3)
      nlinarith [hm]
    have hVpow : c_V * (h N) ^ 3 ≤ V N * (h N) ^ 3 :=
      mul_le_mul_of_nonneg_right hV_N (le_of_lt hpow3)
    have hvar_lower : (c_V / 2) * (h N) ^ 3 ≤ ProbabilityTheory.variance (fun ω : Ω => Z N 0 ω) μ := by
      have hpow_eq2 : (h N) ^ 3 * V N = V N * (h N) ^ 3 := by ring
      nlinarith [hpow_eq2]
    rw [heqN]
    exact hvar_lower
  have hrow_var_pos : ∀ N : ℕ, N0 ≤ N →
      0 < ∫ ω : Ω, (Z N 0 ω) ^ 2 ∂μ := by
    intro N hN
    have hcoef : 0 < c_V / 2 := by linarith [hcV_pos]
    exact lt_of_lt_of_le (mul_pos hcoef (pow_pos (hh_pos N) 3)) (hrow_var_lower N hN)
  have hs_sq : ∀ (n : ℕ), 1 ≤ n →
      s n ^ (2 : ℕ) =
        ∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ 2 ∂μ := by
    intro n hn
    dsimp [s]
    rw [Real.sq_sqrt]
    exact Finset.sum_nonneg (fun j _ =>
      MeasureTheory.integral_nonneg (fun ω : Ω => sq_nonneg (Y n j ω)))
  have hs_pos : ∀ (n : ℕ), 1 ≤ n → 0 < s n := by
    intro n hn
    have hsum_pos : 0 < ∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ 2 ∂μ := by
      haveI : Nonempty (Fin n) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩⟩
      refine Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
      rw [hY_sq_int_eq n hn j]
      exact hrow_var_pos (if n < N0 then N0 else n) (by
        by_cases hnlt : n < N0
        · simp [hnlt]
        · have hN0le : N0 ≤ n := Nat.le_of_not_gt hnlt
          simp [hnlt, hN0le])
    dsimp [s]
    exact Real.sqrt_pos.mpr hsum_pos
  have hlyap : Filter.Tendsto
      (fun n : ℕ =>
        (∑ j : Fin n, ∫ ω : Ω, |Y n j ω| ^ (4 : ℕ) ∂μ) /
          (∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ))
      Filter.atTop (nhds (0 : ℝ)) := by
    let Kconst : ℝ := C_Z ^ (4 : ℕ) / (c_V / 2) ^ (2 : ℕ)
    have hKconst_nonneg : 0 ≤ Kconst := by
      dsimp [Kconst]
      positivity
    have hbound_eventually : ∀ᶠ n : ℕ in Filter.atTop,
        (∑ j : Fin n, ∫ ω : Ω, |Y n j ω| ^ (4 : ℕ) ∂μ) /
            (∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ) ≤
          Kconst / ((n : ℝ) * (h n) ^ 2) := by
      filter_upwards [Filter.eventually_ge_atTop N0] with n hN0le
      have hnpos_nat : 0 < n :=
        lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hN0_pos) hN0le
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hnpos_nat
      have hn1 : 1 ≤ n := Nat.succ_le_of_lt hnpos_nat
      have hnotlt : ¬ n < N0 := Nat.not_lt.mpr hN0le
      have hnum_bound : (∑ j : Fin n, ∫ ω : Ω, |Y n j ω| ^ (4 : ℕ) ∂μ) ≤
          (n : ℝ) * (C_Z * h n) ^ (4 : ℕ) := by
        calc
          (∑ j : Fin n, ∫ ω : Ω, |Y n j ω| ^ (4 : ℕ) ∂μ)
              ≤ ∑ j : Fin n, (C_Z * h n) ^ (4 : ℕ) := by
                refine Finset.sum_le_sum (fun j _ => ?_)
                have hb := (hZ_basic n (le_trans hN0_Z hN0le) j).2.2
                have hYeq : Y n j = (fun ω : Ω => Z n (j : ℕ) ω) := by
                  funext ω
                  dsimp [Y]
                  exact dif_neg hnotlt
                have hbY : ∀ᵐ ω : Ω ∂μ, |Y n j ω| ^ (4 : ℕ) ≤ (C_Z * h n) ^ (4 : ℕ) := by
                  filter_upwards [hb] with ω hω
                  have hYval : Y n j ω = Z n (j : ℕ) ω := congrFun hYeq ω
                  rw [hYval]
                  have hc_nonneg : 0 ≤ C_Z * h n :=
                    mul_nonneg hCZ_nonneg (le_of_lt (hh_pos n))
                  exact pow_le_pow_left₀ (abs_nonneg _) hω 4
                have hInt := MeasureTheory.integral_mono_ae (hY_four n hn1 j)
                  (MeasureTheory.integrable_const ((C_Z * h n) ^ (4 : ℕ))) hbY
                simpa using hInt
          _ = (n : ℝ) * (C_Z * h n) ^ (4 : ℕ) := by simp
      have hsum_low : (n : ℝ) * ((c_V / 2) * (h n) ^ 3) ≤
          ∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ (2 : ℕ) ∂μ := by
        calc
          (n : ℝ) * ((c_V / 2) * (h n) ^ 3)
              = ∑ j : Fin n, ((c_V / 2) * (h n) ^ 3) := by simp
          _ ≤ ∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ (2 : ℕ) ∂μ := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            rw [hY_sq_int_eq n hn1 j]
            simpa [hnotlt] using hrow_var_lower n hN0le
      have hcoefpos : 0 < c_V / 2 := by linarith [hcV_pos]
      have hpow3pos : 0 < (h n) ^ 3 := pow_pos (hh_pos n) 3
      let Dlow : ℝ := (n : ℝ) * ((c_V / 2) * (h n) ^ 3)
      have hDlow_pos : 0 < Dlow := by
        dsimp [Dlow]
        exact mul_pos hnpos (mul_pos hcoefpos hpow3pos)
      have hden_ge : Dlow ^ (2 : ℕ) ≤
          (∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt hDlow_pos) hsum_low 2
      have hden_pos : 0 < (∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ) :=
        lt_of_lt_of_le (pow_pos hDlow_pos 2) hden_ge
      have hnum_nonneg : 0 ≤ ∑ j : Fin n, ∫ ω : Ω, |Y n j ω| ^ (4 : ℕ) ∂μ := by
        refine Finset.sum_nonneg (fun j _ => ?_)
        exact MeasureTheory.integral_nonneg
          (fun ω : Ω => pow_nonneg (abs_nonneg (Y n j ω)) 4)
      have hB_nonneg : 0 ≤ (n : ℝ) * (C_Z * h n) ^ (4 : ℕ) := by
        have hc_nonneg : 0 ≤ C_Z * h n := mul_nonneg hCZ_nonneg (le_of_lt (hh_pos n))
        exact mul_nonneg (le_of_lt hnpos) (pow_nonneg hc_nonneg 4)
      have hratio_le_B : (∑ j : Fin n, ∫ ω : Ω, |Y n j ω| ^ (4 : ℕ) ∂μ) /
            (∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ) ≤
          ((n : ℝ) * (C_Z * h n) ^ (4 : ℕ)) / Dlow ^ (2 : ℕ) := by
        have h1 : (∑ j : Fin n, ∫ ω : Ω, |Y n j ω| ^ (4 : ℕ) ∂μ) /
              (∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ) ≤
            (∑ j : Fin n, ∫ ω : Ω, |Y n j ω| ^ (4 : ℕ) ∂μ) / Dlow ^ (2 : ℕ) :=
          div_le_div_of_nonneg_left hnum_nonneg (pow_pos hDlow_pos 2) hden_ge
        have h2 : (∑ j : Fin n, ∫ ω : Ω, |Y n j ω| ^ (4 : ℕ) ∂μ) / Dlow ^ (2 : ℕ) ≤
            ((n : ℝ) * (C_Z * h n) ^ (4 : ℕ)) / Dlow ^ (2 : ℕ) :=
          div_le_div_of_nonneg_right hnum_bound (le_of_lt (pow_pos hDlow_pos 2))
        exact le_trans h1 h2
      have halg : ((n : ℝ) * (C_Z * h n) ^ (4 : ℕ)) / Dlow ^ (2 : ℕ) =
          Kconst / ((n : ℝ) * (h n) ^ 2) := by
        dsimp [Dlow, Kconst]
        have hpow10 : (C_Z * h n) ^ (4 : ℕ) = C_Z ^ (4 : ℕ) * (h n) ^ (4 : ℕ) := by ring
        rw [hpow10]
        field_simp [ne_of_gt hnpos, ne_of_gt (hh_pos n)]
      exact le_trans hratio_le_B (le_of_eq halg)
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hbound_eventually
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
      ((Filter.tendsto_atTop.mp hh_bal) (Kconst / (ε / 2)))
    refine ⟨max (max N0 N1) N2, ?_⟩
    intro n hn
    have hN0le : N0 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hN1le : N1 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hN2le : N2 ≤ n := le_trans (le_max_right _ _) hn
    have hR_le :
        (∑ j : Fin n, ∫ ω : Ω, |Y n j ω| ^ (4 : ℕ) ∂μ) /
            (∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ) ≤
          Kconst / ((n : ℝ) * (h n) ^ 2) := hN2 n hN2le
    have hden_ge : Kconst / (ε / 2) ≤ (n : ℝ) * (h n) ^ 2 := hN1 n hN1le
    have hnpos_nat : 0 < n :=
      lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hN0_pos) hN0le
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hnpos_nat
    have hden_pos : 0 < (n : ℝ) * (h n) ^ 2 :=
      mul_pos hnpos (pow_pos (hh_pos n) 2)
    have hK_mul : Kconst ≤ ((n : ℝ) * (h n) ^ 2) * (ε / 2) :=
      (div_le_iff₀ hε2).mp hden_ge
    have hK_mul' : Kconst ≤ (ε / 2) * ((n : ℝ) * (h n) ^ 2) := by
      simpa [mul_comm] using hK_mul
    have hfrac_le : Kconst / ((n : ℝ) * (h n) ^ 2) ≤ ε / 2 :=
      (div_le_iff₀ hden_pos).mpr hK_mul'
    have hR_le_ε2 :
        (∑ j : Fin n, ∫ ω : Ω, |Y n j ω| ^ (4 : ℕ) ∂μ) /
            (∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ) ≤
          ε / 2 := le_trans hR_le hfrac_le
    have hnum_nonneg : 0 ≤ ∑ j : Fin n, ∫ ω : Ω, |Y n j ω| ^ (4 : ℕ) ∂μ := by
      refine Finset.sum_nonneg (fun j _ => ?_)
      exact MeasureTheory.integral_nonneg
        (fun ω : Ω => pow_nonneg (abs_nonneg (Y n j ω)) 4)
    have hden_nonneg :
        0 ≤ (∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ) := sq_nonneg _
    have hR_nonneg :
        0 ≤ (∑ j : Fin n, ∫ ω : Ω, |Y n j ω| ^ (4 : ℕ) ∂μ) /
            (∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ) :=
      div_nonneg hnum_nonneg hden_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hR_nonneg]
    linarith
  have hCLT_exact :=
    statopia_math_node_4126259943_f5592974 μ Y s hY_meas hY_indep hY_center hY_four hs_pos hs_sq hlyap
  have hSlutsky :
      ∀ (Xseq Yseq : ℕ → Ω → ℝ)
        (hX : ∀ n : ℕ, AEMeasurable (Xseq n) μ)
        (hY : ∀ n : ℕ, AEMeasurable (Yseq n) μ),
        Statlib.StatFoundation.Convergence.WeakConvergence
            (lawSequence μ Yseq hY) standardNormalLaw →
          (∀ ε : ℝ, 0 < ε → Filter.Tendsto
            (fun n : ℕ => μ.real {ω : Ω | ε < |Xseq n ω - Yseq n ω|})
            Filter.atTop (nhds (0 : ℝ))) →
          Statlib.StatFoundation.Convergence.WeakConvergence
            (lawSequence μ Xseq hX) standardNormalLaw := by
    intro Xseq Yseq hX hY hYweak hdiff
    let γ : ProbabilityMeasure ℝ := standardNormalLaw
    let μ' : Measure (Ω × ℝ) := μ.prod (γ : Measure ℝ)
    haveI : IsProbabilityMeasure μ' := by infer_instance
    let X' : ℕ → Ω × ℝ → ℝ := fun n q => Xseq n q.1
    let Y' : ℕ → Ω × ℝ → ℝ := fun n q => Yseq n q.1
    let Z : Ω × ℝ → ℝ := fun q => q.2
    have hmapfst : Measure.map (Prod.fst : Ω × ℝ → Ω) μ' = μ := by
      dsimp [μ']
      rw [Measure.map_fst_prod]
      simp
    have hX' : ∀ n, AEMeasurable (X' n) μ' := by
      intro n
      have hx : AEMeasurable (Xseq n) (Measure.map (Prod.fst : Ω × ℝ → Ω) μ') := by
        rw [hmapfst]
        exact hX n
      exact hx.comp_measurable measurable_fst
    have hY' : ∀ n, AEMeasurable (Y' n) μ' := by
      intro n
      have hy : AEMeasurable (Yseq n) (Measure.map (Prod.fst : Ω × ℝ → Ω) μ') := by
        rw [hmapfst]
        exact hY n
      exact hy.comp_measurable measurable_fst
    have hZaem : AEMeasurable Z μ' := measurable_snd.aemeasurable
    have hmapZ : Measure.map Z μ' = (γ : Measure ℝ) := by
      dsimp [μ', Z]
      rw [Measure.map_snd_prod]
      simp
    have hmapY : ∀ n, Measure.map (Y' n) μ' = Measure.map (Yseq n) μ := by
      intro n
      dsimp [Y', μ']
      change Measure.map (Yseq n ∘ Prod.fst) (μ.prod (γ : Measure ℝ)) =
        Measure.map (Yseq n) μ
      have hy : AEMeasurable (Yseq n) (Measure.map (Prod.fst : Ω × ℝ → Ω) μ') := by
        rw [hmapfst]
        exact hY n
      have hcomp := hy.map_map_of_aemeasurable (f := (Prod.fst : Ω × ℝ → Ω))
        measurable_fst.aemeasurable
      rw [← hcomp, hmapfst]
    have hmapX : ∀ n, Measure.map (X' n) μ' = Measure.map (Xseq n) μ := by
      intro n
      dsimp [X', μ']
      change Measure.map (Xseq n ∘ Prod.fst) (μ.prod (γ : Measure ℝ)) =
        Measure.map (Xseq n) μ
      have hx : AEMeasurable (Xseq n) (Measure.map (Prod.fst : Ω × ℝ → Ω) μ') := by
        rw [hmapfst]
        exact hX n
      have hcomp := hx.map_map_of_aemeasurable (f := (Prod.fst : Ω × ℝ → Ω))
        measurable_fst.aemeasurable
      rw [← hcomp, hmapfst]
    have heq_lawY : lawSequence μ' Y' hY' = lawSequence μ Yseq hY := by
      funext n
      apply Subtype.ext
      exact hmapY n
    have heq_lawX : lawSequence μ' X' hX' = lawSequence μ Xseq hX := by
      funext n
      apply Subtype.ext
      exact hmapX n
    have hYweak' : Statlib.StatFoundation.Convergence.WeakConvergence
        (lawSequence μ' Y' hY') standardNormalLaw := by
      rw [heq_lawY]
      exact hYweak
    have hTIDY := Statlib.StatFoundation.Convergence.tendstoInDistribution_of_weakConvergence_law
      μ' Y' Z hY' hZaem (by simpa [lawSequence, hmapZ, γ] using hYweak')
    let W : ℕ → Ω × ℝ → ℝ := fun n q => X' n q - Y' n q
    have hWmeas : ∀ n, AEMeasurable (W n) μ' := by
      intro n
      exact (hX' n).sub (hY' n)
    have hW_inprob :
        Statlib.StatFoundation.Convergence.InProbabilityConvergence μ' W (fun _ => 0) := by
      unfold Statlib.StatFoundation.Convergence.InProbabilityConvergence
      intro ε hε
      let A : ℕ → Set Ω := fun n =>
        Statlib.StatFoundation.Convergence.InProbabilityTailEvent (Xseq n) (Yseq n) ε
      have hA_null : ∀ n : ℕ, NullMeasurableSet (A n) μ := by
        intro n
        have hdiff_aem : AEMeasurable (fun ω : Ω => Xseq n ω - Yseq n ω) μ :=
          (hX n).sub (hY n)
        have hset : A n = (fun ω : Ω => Xseq n ω - Yseq n ω) ⁻¹'
            {y : ℝ | ε < dist y (0 : ℝ)} := by
          ext ω
          simp [A, Statlib.StatFoundation.Convergence.InProbabilityTailEvent, Real.dist_eq,
            sub_zero]
        rw [hset]
        exact hdiff_aem.nullMeasurableSet_preimage
          (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
      have htail : ∀ n : ℕ,
          μ' (Statlib.StatFoundation.Convergence.InProbabilityTailEvent
            (W n) (fun _ => 0) ε) = μ (A n) := by
        intro n
        have hset : Statlib.StatFoundation.Convergence.InProbabilityTailEvent
            (W n) (fun _ => 0) ε =
            (Prod.fst : Ω × ℝ → Ω) ⁻¹' A n := by
          ext q
          simp [W, X', Y', A, Statlib.StatFoundation.Convergence.InProbabilityTailEvent,
            Real.dist_eq, sub_zero]
        rw [hset]
        have hfst : AEMeasurable (Prod.fst : Ω × ℝ → Ω) μ' := measurable_fst.aemeasurable
        have hnull : NullMeasurableSet (A n) (Measure.map (Prod.fst : Ω × ℝ → Ω) μ') := by
          simpa [hmapfst] using hA_null n
        exact (Measure.map_apply₀ hfst hnull).symm.trans (by rw [hmapfst])
      have hrealEq : ∀ n : ℕ, μ (A n) = ENNReal.ofReal (μ.real (A n)) := by
        intro n
        rw [Measure.real]
        exact (ENNReal.ofReal_toReal (measure_ne_top μ (A n))).symm
      have hENN : Filter.Tendsto (fun n : ℕ => μ (A n))
          Filter.atTop (nhds (0 : ENNReal)) := by
        have hcont := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp (hdiff ε hε)
        have hcont' : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (μ.real (A n)))
            Filter.atTop (nhds (0 : ENNReal)) := by
          simpa only [A, Statlib.StatFoundation.Convergence.InProbabilityTailEvent,
            Function.comp_apply, Real.dist_eq, sub_zero, ENNReal.ofReal_zero, gt_iff_lt] using hcont
        simpa only [hrealEq] using hcont'
      simpa only [htail] using hENN
    have hW_tendsto : MeasureTheory.TendstoInMeasure μ' W Filter.atTop (fun _ => 0) :=
      Statlib.StatFoundation.Convergence.tendstoInMeasure_of_inProbabilityConvergence hW_inprob
    have hsumTID := Statlib.StatFoundation.Convergence.slutsky_add
      (μ := μ') (X := Y') (Y := W) (Z := Z) (c := 0) hTIDY hW_tendsto hWmeas
    have hfun : (fun n => Y' n + W n) = X' := by
      funext n q
      dsimp [W, X', Y']
      ring
    have hXTID : MeasureTheory.TendstoInDistribution X' Filter.atTop Z μ' := by
      simpa [hfun] using hsumTID
    have hXweak' := Statlib.StatFoundation.Convergence.weakConvergence_law_of_tendstoInDistribution
      μ' hXTID
    have hZpm : (⟨Measure.map Z μ', Measure.isProbabilityMeasure_map hZaem⟩ : ProbabilityMeasure ℝ) =
        standardNormalLaw := by
      apply Subtype.ext
      simpa [γ] using hmapZ
    have hXweak'std : Statlib.StatFoundation.Convergence.WeakConvergence
        (lawSequence μ' X' hX') standardNormalLaw := by
      simpa [lawSequence, hZpm] using hXweak'
    rw [← heq_lawX]
    exact hXweak'std
  let Pseq : ℕ → Ω → ℝ := fun n ω =>
    (∑ j : Fin n, Y n j ω) / s n
  have hP_meas : ∀ n : ℕ, AEMeasurable (Pseq n) μ := by
    intro n
    have hsum : Measurable (fun ω : Ω => ∑ j : Fin n, Y n j ω) := by
      simpa using
        (Finset.measurable_sum (Finset.univ : Finset (Fin n))
          (fun j (_ : j ∈ Finset.univ) => hY_meas n j))
    exact (hsum.div_const (s n)).aemeasurable
  have hPweak : Statlib.StatFoundation.Convergence.WeakConvergence
      (lawSequence μ Pseq hP_meas) standardNormalLaw := by
    simpa [Pseq] using hCLT_exact
  let Rseq : ℕ → Ω → ℝ := fun n ω =>
    (∑ j : Fin n, Z n (j : ℕ) ω) /
      Real.sqrt ((n : ℝ) * (h n) ^ (3 : ℕ) * V n)
  have hR_meas : ∀ n : ℕ, AEMeasurable (Rseq n) μ := by
    intro n
    have hsum : Measurable (fun ω : Ω => ∑ j : Fin n, Z n (j : ℕ) ω) := by
      simpa using
        (Finset.measurable_sum (Finset.univ : Finset (Fin n))
          (fun j (_ : j ∈ Finset.univ) => hZ_meas_each n (j : ℕ)))
    exact (hsum.div_const _).aemeasurable
  have hP_diff : ∀ ε : ℝ, 0 < ε → Filter.Tendsto
      (fun n : ℕ => μ.real {ω : Ω | ε < |Rseq n ω - Pseq n ω|})
      Filter.atTop (nhds (0 : ℝ)) := by
    intro ε hε
    rw [Metric.tendsto_atTop]
    intro η hη
    let r : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ) * (h n) ^ (3 : ℕ) * V n)
    let varZ : ℕ → ℝ := fun n => ProbabilityTheory.variance (fun ω : Ω => Z n 0 ω) μ
    have hs_eq_sqrt : ∀ n : ℕ, N0 ≤ n →
        s n = Real.sqrt ((n : ℝ) * ∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ) := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans hN0_pos hn
      have hterm : ∀ j : Fin n,
          ∫ ω : Ω, (Y n j ω) ^ 2 ∂μ = ∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ := by
        intro j
        rw [hY_sq_int_eq n hn1 j]
        simp [Nat.not_lt.mpr hn]
      have hsum_eq : ∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ 2 ∂μ =
          (n : ℝ) * ∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ := by
        rw [Finset.sum_congr rfl (fun j _ => hterm j)]
        simp [Finset.sum_const, nsmul_eq_mul]
      calc
        s n = Real.sqrt ((s n) ^ 2) :=
          (Real.sqrt_sq (le_of_lt (hs_pos n hn1))).symm
        _ = Real.sqrt (∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ 2 ∂μ) := by
          rw [hs_sq n hn1]
        _ = Real.sqrt ((n : ℝ) * ∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ) := by
          rw [hsum_eq]
    have hs_sq_var : ∀ n : ℕ, N0 ≤ n →
        (s n) ^ 2 = (n : ℝ) * varZ n := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans hN0_pos hn
      have hNvarle : N_var ≤ n := le_trans hN0_var hn
      have hterm : ∀ j : Fin n,
          ∫ ω : Ω, (Y n j ω) ^ 2 ∂μ = varZ n := by
        intro j
        rw [hY_sq_int_eq n hn1 j]
        simpa [Nat.not_lt.mpr hn, varZ] using (hZ_var n hNvarle).2.1
      rw [hs_sq n hn1, Finset.sum_congr rfl (fun j _ => hterm j)]
      simp [Finset.sum_const, nsmul_eq_mul]
    have h_rs : Filter.Tendsto (fun n : ℕ => r n / s n) Filter.atTop (nhds (1 : ℝ)) := by
      have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (varZ n / ((h n) ^ 3 * V n)))
          Filter.atTop (nhds (1 : ℝ)) := by
        simpa [one_div] using hVarRatio.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
      have hsqrt := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hinv
      have hsqrt_lim : Filter.Tendsto
          (fun n : ℕ => Real.sqrt ((1 : ℝ) / (varZ n / ((h n) ^ 3 * V n))))
          Filter.atTop (nhds (1 : ℝ)) := by
        simpa using hsqrt
      refine hsqrt_lim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      have hn1 : 1 ≤ n := le_trans hN0_pos hn
      have hNvarle : N_var ≤ n := le_trans hN0_var hn
      have hVpos : 0 < V n := lt_of_lt_of_le hcV_pos (hV_boundN n (le_trans hN0_nV hn)).1
      have hvarpos : 0 < varZ n := by
        have hEqInt := (hZ_var n hNvarle).2.1
        dsimp [varZ]
        rw [← hEqInt]
        exact hrow_var_pos n hn
      have hspos := hs_pos n hn1
      have hnpos_nat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans hN0_pos hn)
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hnpos_nat
      have hpow3_nonneg : 0 ≤ (h n) ^ (3 : ℕ) := pow_nonneg (le_of_lt (hh_pos n)) 3
      have hprod_nonneg : 0 ≤ (n : ℝ) * (h n) ^ (3 : ℕ) * V n :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hpow3_nonneg) (le_of_lt hVpos)
      have hr_sq : (r n) ^ 2 = (n : ℝ) * (h n) ^ (3 : ℕ) * V n := by
        dsimp [r]
        exact Real.sq_sqrt hprod_nonneg
      have hinvarg_nonneg : 0 ≤ (varZ n / ((h n) ^ 3 * V n))⁻¹ := by
        refine inv_nonneg.mpr (div_nonneg (le_of_lt hvarpos) ?_)
        exact mul_nonneg hpow3_nonneg (le_of_lt hVpos)
      have hsq : (r n / s n) ^ 2 =
          (Real.sqrt ((1 : ℝ) / (varZ n / ((h n) ^ 3 * V n)))) ^ 2 := by
        have harg : (1 : ℝ) / (varZ n / ((h n) ^ 3 * V n)) =
            (varZ n / ((h n) ^ 3 * V n))⁻¹ := by
          rw [one_div]
        rw [harg, Real.sq_sqrt hinvarg_nonneg, div_pow, hr_sq, hs_sq_var n hn]
        field_simp [ne_of_gt hnpos, ne_of_gt hvarpos, ne_of_gt hVpos,
          pow_ne_zero 3 (ne_of_gt (hh_pos n))]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
      · exact heq.symm
      · have hzero : Real.sqrt ((1 : ℝ) / (varZ n / ((h n) ^ 3 * V n))) = 0 := by
          have hnonneg : 0 ≤ r n / s n :=
            div_nonneg (Real.sqrt_nonneg _) (le_of_lt hspos)
          have hright_nonneg :
              0 ≤ Real.sqrt ((1 : ℝ) / (varZ n / ((h n) ^ 3 * V n))) :=
            Real.sqrt_nonneg _
          nlinarith
        rw [hzero, neg_zero] at heq
        rw [hzero]
        exact heq.symm
    unfold Statlib.StatFoundation.Vocabulary.IsBigOInProbability at hSumZ_ob
    obtain ⟨Csum, hCsum_pos, hev_sum⟩ := hSumZ_ob (η / 2) (half_pos hη)
    let M : ℝ := (Csum + 1) / Real.sqrt c_V
    have hMpos : 0 < M := by
      have hsqrtc : 0 < Real.sqrt c_V := Real.sqrt_pos.mpr hcV_pos
      have hcnn : 0 < Csum + 1 := by linarith
      exact div_pos hcnn hsqrtc
    have hδpos : 0 < ε / (2 * M) := by positivity
    have hev_close : ∀ᶠ n : ℕ in Filter.atTop, |r n / s n - 1| < ε / (2 * M) := by
      have hball := (Metric.ball_mem_nhds (1 : ℝ) hδpos)
      have hcl := h_rs.eventually hball
      filter_upwards [hcl] with n hn
      simpa [Real.dist_eq] using hn
    rw [← Filter.eventually_atTop]
    filter_upwards [hev_sum, hev_close, Filter.eventually_ge_atTop N0,
      Filter.eventually_ge_atTop n_V] with n hsum_bad hclose hN0le hNVle
    let SZn : Ω → ℝ := fun ω => ∑ j : Fin n, Z n (j : ℕ) ω
    let rate : ℝ := Real.sqrt (n : ℝ) * Real.sqrt ((h n) ^ (3 : ℕ))
    have hYnum : ∀ ω : Ω, (∑ j : Fin n, Y n j ω) = SZn ω := by
      intro ω
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp [Y]
      rw [if_neg (Nat.not_lt.mpr hN0le)]
    have hrpos : 0 < r n := by
      have hVpos : 0 < V n := lt_of_lt_of_le hcV_pos (hV_boundN n hNVle).1
      have hnpos_nat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans hN0_pos hN0le)
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hnpos_nat
      apply Real.sqrt_pos.mpr
      exact mul_pos (mul_pos hnpos (pow_pos (hh_pos n) 3)) hVpos
    have hspos : 0 < s n := hs_pos n (le_trans hN0_pos hN0le)
    have hrate_ne : 0 ≤ rate := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hrate_sq : rate ^ 2 = (n : ℝ) * (h n) ^ (3 : ℕ) := by
      dsimp [rate]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        Real.sq_sqrt (pow_nonneg (le_of_lt (hh_pos n)) 3)]
    have hVpos : 0 < V n := lt_of_lt_of_le hcV_pos (hV_boundN n hNVle).1
    have hprod_nonneg : 0 ≤ (n : ℝ) * (h n) ^ (3 : ℕ) * V n :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (le_of_lt (hh_pos n)) 3))
        (le_of_lt hVpos)
    have hr_sq : (r n) ^ 2 = (n : ℝ) * (h n) ^ (3 : ℕ) * V n := by
      dsimp [r]
      exact Real.sq_sqrt hprod_nonneg
    have hVge : c_V ≤ V n := (hV_boundN n hNVle).1
    have hsq_le : (Real.sqrt c_V * rate) ^ 2 ≤ (r n) ^ 2 := by
      rw [hr_sq]
      have : (Real.sqrt c_V * rate) ^ 2 = c_V * rate ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hcV_pos)]
      rw [this, hrate_sq]
      have hbase_nonneg : 0 ≤ (n : ℝ) * (h n) ^ (3 : ℕ) :=
        mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (le_of_lt (hh_pos n)) 3)
      nlinarith [mul_le_mul_of_nonneg_left hVge hbase_nonneg]
    have hsqr_le : Real.sqrt c_V * rate ≤ r n := by
      have hleft_nonneg : 0 ≤ Real.sqrt c_V * rate :=
        mul_nonneg (Real.sqrt_nonneg _) hrate_ne
      have := Real.sqrt_le_sqrt hsq_le
      simpa [Real.sqrt_sq hleft_nonneg, Real.sqrt_sq (le_of_lt hrpos)] using this
    have hrate_div : rate / r n ≤ 1 / Real.sqrt c_V := by
      have hsqrtc_pos : 0 < Real.sqrt c_V := Real.sqrt_pos.mpr hcV_pos
      rw [div_le_iff₀ hrpos]
      have h1 : rate * Real.sqrt c_V ≤ r n := by
        simpa [mul_comm] using hsqr_le
      calc rate = (rate * Real.sqrt c_V) / Real.sqrt c_V := by
            field_simp [ne_of_gt hsqrtc_pos]
        _ ≤ r n / Real.sqrt c_V := div_le_div_of_nonneg_right h1 (le_of_lt hsqrtc_pos)
        _ = (1 / Real.sqrt c_V) * r n := by ring
    have hsubset : {ω : Ω | ε < |Rseq n ω - Pseq n ω|} ⊆
        {ω : Ω | Csum * |rate| < ‖SZn ω‖} := by
      intro ω hω
      by_contra hnot
      have hle : ‖SZn ω‖ ≤ Csum * |rate| := le_of_not_gt hnot
      have hSZn_abs : |SZn ω| ≤ Csum * rate := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hrate_ne] using hle
      have hP_val : Pseq n ω = SZn ω / s n := by
        dsimp [Pseq]
        rw [hYnum ω]
      have hR_val : Rseq n ω = SZn ω / r n := by
        dsimp [Rseq, r]
      have hdiff_eq : Rseq n ω - Pseq n ω = (SZn ω / r n) * (1 - r n / s n) := by
        rw [hR_val, hP_val]
        field_simp [ne_of_gt hrpos, ne_of_gt hspos]
      have hbound_div : |SZn ω| / r n ≤ M := by
        have h1 : |SZn ω| / r n ≤ (Csum * rate) / r n :=
          div_le_div_of_nonneg_right hSZn_abs (le_of_lt hrpos)
        have h2 : (Csum * rate) / r n = Csum * (rate / r n) := by ring
        have h3 : Csum * (rate / r n) ≤ Csum / Real.sqrt c_V := by
          have hCnonneg : 0 ≤ Csum := le_of_lt hCsum_pos
          have h := mul_le_mul_of_nonneg_left hrate_div hCnonneg
          simpa [mul_one_div] using h
        have h4 : Csum / Real.sqrt c_V ≤ M := by
          dsimp [M]
          have hsqrtc : 0 < Real.sqrt c_V := Real.sqrt_pos.mpr hcV_pos
          rw [div_le_div_iff₀ hsqrtc hsqrtc]
          nlinarith [hsqrtc]
        exact le_trans (le_trans h1 (le_of_eq h2)) (le_trans h3 h4)
      have habs := abs_mul (SZn ω / r n) (1 - r n / s n)
      have hdiv_abs : |SZn ω / r n| = |SZn ω| / r n := by
        rw [abs_div, abs_of_pos hrpos]
      have hclose' : |1 - r n / s n| < ε / (2 * M) := by
        simpa [abs_sub_comm] using hclose
      have hlt : |Rseq n ω - Pseq n ω| < ε := by
        rw [hdiff_eq]
        calc |(SZn ω / r n) * (1 - r n / s n)|
          _ = |SZn ω / r n| * |1 - r n / s n| := abs_mul _ _
          _ = (|SZn ω| / r n) * |1 - r n / s n| := by rw [hdiv_abs]
          _ ≤ M * |1 - r n / s n| :=
            mul_le_mul_of_nonneg_right hbound_div (abs_nonneg _)
          _ < M * (ε / (2 * M)) := by
            exact mul_lt_mul_of_pos_left hclose' hMpos
          _ = ε / 2 := by field_simp [ne_of_gt hMpos]
          _ < ε := by linarith
      exact (not_lt_of_gt hω) hlt
    have hmeas_sub : μ {ω : Ω | ε < |Rseq n ω - Pseq n ω|} ≤
        μ {ω : Ω | Csum * |rate| < ‖SZn ω‖} :=
      MeasureTheory.measure_mono hsubset
    have htail_lt : μ {ω : Ω | ε < |Rseq n ω - Pseq n ω|} < ENNReal.ofReal η := by
      have hle_tail : μ {ω : Ω | ε < |Rseq n ω - Pseq n ω|} ≤
          μ {ω : Ω | Csum * |rate| < ‖SZn ω‖} := hmeas_sub
      have hbad_lt := hsum_bad
      have hlt2 : μ {ω : Ω | Csum * |rate| < ‖SZn ω‖} < ENNReal.ofReal (η / 2) := by
        simpa [rate, SZn, Real.norm_eq_abs] using hbad_lt
      have hof : ENNReal.ofReal (η / 2) ≤ ENNReal.ofReal η :=
        ENNReal.ofReal_le_ofReal (by linarith)
      exact lt_of_lt_of_le (lt_of_le_of_lt hle_tail hlt2) hof
    have hreal_lt : μ.real {ω : Ω | ε < |Rseq n ω - Pseq n ω|} < η := by
      rw [Measure.real]
      have hto : (μ {ω : Ω | ε < |Rseq n ω - Pseq n ω|}).toReal <
          (ENNReal.ofReal η).toReal :=
        (ENNReal.toReal_lt_toReal (measure_ne_top μ _) (by finiteness)).mpr htail_lt
      rw [ENNReal.toReal_ofReal (le_of_lt hη)] at hto
      exact hto
    rw [Real.dist_eq, sub_zero, abs_of_nonneg]
    · exact hreal_lt
    · rw [Measure.real]
      exact ENNReal.toReal_nonneg
  have hRatioWeak := hSlutsky Rseq Pseq hR_meas hP_meas hPweak hP_diff
  have hK_zero : ∀ u : ℝ, 1 < |u| → K u = 0 := by
    intro u hu
    have hnotIcc : u ∉ Set.Icc (-1 : ℝ) 1 := by
      intro hmem
      have habs : |u| ≤ 1 := abs_le.mpr hmem
      linarith
    have hnotSupp : u ∉ Function.support K := by
      intro hmem
      have hclosure : u ∈ closure (Function.support K) := subset_closure hmem
      rw [hK_support] at hclosure
      exact hnotIcc hclosure
    by_contra hne
    exact hnotSupp (Function.mem_support.mpr hne)
  have hH_bound_arith : ∃ C_H : ℝ, 0 ≤ C_H ∧ ∃ n_H : ℕ, ∀ n : ℕ, n_H ≤ n →
      ∀ z : ℝ, ‖H n z‖ ≤ C_H * h n := by
    rcases hH_bound with ⟨C_H, hCH_nonneg, hHev⟩
    obtain ⟨n_H, hnH⟩ := Filter.eventually_atTop.mp hHev
    exact ⟨C_H, hCH_nonneg, n_H, hnH⟩
  have hCompare := standardized_estimator_projection_comparison_40ebe71d
    μ ν X p hp x hx_support h_support_smooth K h hX_meas hX_indep hX_ident hX_law
    hX_support hF_cont hf_pos hK_nonneg hK_zero hK_cont hK_support hh_pos hh_zero
    hh_bal hh_rate H hH_eq hH_bound_arith q hq_def V hV_def hA_inv hV_bounds_keep hZ_meas
  have hStd_diff : ∀ ε : ℝ, 0 < ε → Filter.Tendsto
      (fun n : ℕ => μ.real {ω : Ω | ε < |standardizedEstimator ν X p K x h n ω - Rseq n ω|})
      Filter.atTop (nhds (0 : ℝ)) := by
    intro ε hε
    simpa [Rseq, Z] using hCompare ε hε
  exact hSlutsky (standardizedEstimator ν X p K x h) Rseq hZ_meas hR_meas hRatioWeak hStd_diff
  /- @proof-region region.root.d10c208cf200 end -/

end Statlib.Imported

-- Paper root revision e4c287ec-1968-43ca-bed2-3ae655a84e56

