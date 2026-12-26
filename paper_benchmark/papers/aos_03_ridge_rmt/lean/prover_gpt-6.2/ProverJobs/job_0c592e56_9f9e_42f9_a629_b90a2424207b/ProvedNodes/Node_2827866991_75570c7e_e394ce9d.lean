import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.ProvedNodes.Node_3443596198_72f635ef_bd03cf81
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.ProvedNodes.Node_3894742718_2fd8c5c8_1dfbf96a

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ridge_deterministic_weak_laws_75570c7e : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ → ℕ) (gamma : ℝ)
    (hn : ∀ k : ℕ, 0 < n k) (hp : ∀ k : ℕ, 0 < p k)
    (hgamma : 0 < gamma)
    (haspect : Tendsto (fun k : ℕ => (p k : ℝ) / (n k : ℝ)) atTop (𝓝 gamma))
    (A : (k : ℕ) → Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ)
    (ell : {q : ℚ // 0 < q} → ℝ)
    (hjoint : ∀ᵐ ω ∂μ,
      (∃ B : ℝ, ∀ k : ℕ, (∫ t : ℝ, t ∂(ridgeCompanionSpectral (A k ω))) ≤ B) ∧
      (∀ lam : {q : ℚ // 0 < q},
        Tendsto (fun k : ℕ => (ridgeStieltjes (ridgeCompanionSpectral (A k ω))
          (-((lam.val : ℝ) : ℂ))).re) atTop (𝓝 (ell lam)))),
    ∃ P G : ProbabilityMeasure ℝ,
      (P : Measure ℝ) (Set.Iio (0 : ℝ)) = 0 ∧
      (G : Measure ℝ) (Set.Iio (0 : ℝ)) = 0 ∧
      (∀ᵐ ω ∂μ,
        ridgeWeakConverges (fun k : ℕ => ridgeSampleSpectral (A k ω)) P ∧
        ridgeWeakConverges (fun k : ℕ => ridgeCompanionSpectral (A k ω)) G) := by
  /- @proof-region region.target-node.session.0266be14391c8bd8 begin -/
  classical
  intro Ω _ μ _ n p gamma hn hp hgamma haspect A ell hjoint
  have hspectral {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
      (hd : 0 < d) (hM : M.PosSemidef) :
      IsProbabilityMeasure (ridgeSpectralMeasure hM.isHermitian) ∧
        ridgeSpectralMeasure hM.isHermitian (Set.Iio 0) = 0 := by
    constructor
    · constructor
      rw [ridgeSpectralMeasure, Measure.smul_apply, Measure.finset_sum_apply]
      have hd0 : (d : ENNReal) ≠ 0 := by exact_mod_cast hd.ne'
      simpa using ENNReal.inv_mul_cancel hd0 (ENNReal.natCast_ne_top d)
    · rw [ridgeSpectralMeasure, Measure.smul_apply, Measure.finset_sum_apply]
      have hz (j : Fin d) : Measure.dirac (hM.isHermitian.eigenvalues j) (Set.Iio 0) = 0 := by
        rw [Measure.dirac_apply' _ measurableSet_Iio]
        have hj : hM.isHermitian.eigenvalues j ∉ Set.Iio (0 : ℝ) :=
          not_lt.mpr (hM.eigenvalues_nonneg j)
        exact Set.indicator_of_notMem hj _
      simp [hz]
  have hsample (k : ℕ) (ω : Ω) :
      IsProbabilityMeasure (ridgeSampleSpectral (A k ω)) ∧
        ridgeSampleSpectral (A k ω) (Set.Iio 0) = 0 :=
    hspectral (hp k) ((Matrix.posSemidef_conjTranspose_mul_self (A k ω)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg (n k) : (0 : ℝ) ≤ (n k : ℝ))))
  have hcompanion (k : ℕ) (ω : Ω) :
      IsProbabilityMeasure (ridgeCompanionSpectral (A k ω)) ∧
        ridgeCompanionSpectral (A k ω) (Set.Iio 0) = 0 :=
    hspectral (hn k) ((Matrix.posSemidef_self_mul_conjTranspose (A k ω)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg (n k) : (0 : ℝ) ≤ (n k : ℝ))))
  let Pk (ω : Ω) (k : ℕ) : ProbabilityMeasure ℝ := ⟨_, (hsample k ω).1⟩
  let Gk (ω : Ω) (k : ℕ) : ProbabilityMeasure ℝ := ⟨_, (hcompanion k ω).1⟩
  let kernel (a : ℝ) (ha : 0 < a) : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun t => (max t 0 + a)⁻¹, by
        apply Continuous.inv₀ (by fun_prop)
        intro x
        exact ne_of_gt (lt_of_lt_of_le ha (by linarith [le_max_right x (0 : ℝ)]))⟩ (a⁻¹ + a⁻¹) (by
        intro x y
        have hb (t : ℝ) : 0 ≤ (max t 0 + a)⁻¹ ∧ (max t 0 + a)⁻¹ ≤ a⁻¹ := by
          have ht : a ≤ max t 0 + a := by linarith [le_max_right t (0 : ℝ)]
          exact ⟨by positivity, by gcongr⟩
        change dist (max x 0 + a)⁻¹ (max y 0 + a)⁻¹ ≤ _
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(hb x).1, (hb x).2, (hb y).1, (hb y).2])
  have hkernel (Q : ProbabilityMeasure ℝ) (hQ : (Q : Measure ℝ) (Set.Iio 0) = 0)
      (a : ℝ) (ha : 0 < a) :
      ridgeStieltjes (Q : Measure ℝ) (-(a : ℂ)) =
        (((∫ t, kernel a ha t ∂(Q : Measure ℝ)) : ℝ) : ℂ) := by
    have hmem : ∀ᵐ t ∂(Q : Measure ℝ), t ∈ Set.Ici (0 : ℝ) := by
      rw [ae_iff]
      simpa only [Set.mem_Ici, not_le] using hQ
    rw [ridgeStieltjes, Measure.restrict_eq_self_of_ae_mem hmem]
    have hEq : (fun t : ℝ => ((t : ℂ) - -(a : ℂ))⁻¹) =ᶠ[ae (Q : Measure ℝ)]
        fun t => Complex.ofRealCLM (kernel a ha t) := by
      filter_upwards [hmem] with t ht
      change ((t : ℂ) - -(a : ℂ))⁻¹ = (((max t 0 + a)⁻¹ : ℝ) : ℂ)
      rw [max_eq_left (show 0 ≤ t from ht), Complex.ofReal_inv, Complex.ofReal_add, sub_neg_eq_add]
    calc
      _ = ∫ t, Complex.ofRealCLM (kernel a ha t) ∂(Q : Measure ℝ) := integral_congr_ae hEq
      _ = Complex.ofRealCLM (∫ t, kernel a ha t ∂(Q : Measure ℝ)) :=
        Complex.ofRealCLM.integral_comp_comm ((kernel a ha).integrable (Q : Measure ℝ))
  have hintdirac (x : ℝ) : Integrable (fun t : ℝ => t) (Measure.dirac x) :=
    integrable_dirac (by simp)
  have hmoment {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
      Integrable (fun t : ℝ => t) (ridgeSpectralMeasure hM) ∧
        (∫ t : ℝ, t ∂(ridgeSpectralMeasure hM)) = (d : ℝ)⁻¹ * M.trace := by
    unfold ridgeSpectralMeasure
    constructor
    · have hi : Integrable (fun t : ℝ => t) (∑ j : Fin d, Measure.dirac (hM.eigenvalues j)) :=
        integrable_finset_sum_measure.mpr (fun j _ => hintdirac (hM.eigenvalues j))
      by_cases hd : d = 0
      · subst d
        simp
      · have hd0 : (d : ENNReal) ≠ 0 := by exact_mod_cast hd
        have hfin : (d : ENNReal)⁻¹ ≠ ⊤ := by simpa using hd0
        have hnz : (d : ENNReal)⁻¹ ≠ 0 := by simp
        exact (integrable_smul_measure hnz hfin).mpr hi
    · rw [integral_smul_measure, integral_finset_sum_measure (fun j _ => hintdirac (hM.eigenvalues j)),
        hM.trace_eq_sum_eigenvalues]
      simp [integral_dirac]
  have hmoment_relation (ω : Ω) (k : ℕ) :
      ((p k : ℝ) / (n k : ℝ)) * (∫ t : ℝ, t ∂(Pk ω k : Measure ℝ)) =
        ∫ t : ℝ, t ∂(Gk ω k : Measure ℝ) := by
    change (p k : ℝ) / (n k : ℝ) * (∫ t : ℝ, t ∂(ridgeSampleSpectral (A k ω))) =
      ∫ t : ℝ, t ∂(ridgeCompanionSpectral (A k ω))
    unfold ridgeSampleSpectral ridgeCompanionSpectral
    rw [(hmoment _).2, (hmoment _).2, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_mul_comm (A k ω).conjTranspose (A k ω)]
    have hn0 : (n k : ℝ) ≠ 0 := by exact_mod_cast (hn k).ne'
    have hp0 : (p k : ℝ) ≠ 0 := by exact_mod_cast (hp k).ne'
    simp only [smul_eq_mul]
    field_simp
  have hcompact (Q : ℕ → ProbabilityMeasure ℝ)
      (hs : ∀ k, (Q k : Measure ℝ) (Set.Iio 0) = 0)
      (hi : ∀ k, Integrable (fun t : ℝ => t) (Q k : Measure ℝ))
      (B : ℝ) (hB : ∀ᶠ k in atTop, (∫ t : ℝ, t ∂(Q k : Measure ℝ)) ≤ B) :
      ∃ S : Set (ProbabilityMeasure ℝ), IsCompact S ∧ ∀ᶠ k in atTop, Q k ∈ S := by
    let u (j : ℕ) : NNReal := ⟨max B 0 / ((j : ℝ) + 1), by positivity⟩
    let K (j : ℕ) := Set.Icc (0 : ℝ) ((j : ℝ) + 1)
    have hu : Tendsto u atTop (𝓝 0) := by
      apply NNReal.tendsto_coe.mp
      change Tendsto (fun j : ℕ => max B 0 / ((j : ℝ) + 1)) atTop (𝓝 (0 : ℝ))
      simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
        (tendsto_const_div_atTop_nhds_zero_nat (max B 0)).comp
          (show Tendsto (fun j : ℕ => j + 1) atTop atTop from by
            exact tendsto_atTop.mpr (fun j => (eventually_ge_atTop j).mono (fun i hi => by omega)))
    refine ⟨{ν | ∀ j, ν (K j)ᶜ ≤ u j},
      isCompact_setOf_probabilityMeasure_mass_eq_compl_isCompact_le hu
        (fun _ => isCompact_Icc) (Or.inl inferInstance), ?_⟩
    filter_upwards [hB] with k hk
    intro j
    let L : ℝ := (j : ℝ) + 1
    have hL : 0 < L := by dsimp [L]; positivity
    have ht : ∀ᵐ t ∂(Q k : Measure ℝ), 0 ≤ t := by
      rw [ae_iff]
      simpa only [not_le] using hs k
    have hm : (Q k : Measure ℝ) (Set.Ioi L) ≤
        ENNReal.ofReal (∫ t : ℝ, L⁻¹ * t ∂(Q k : Measure ℝ)) := by
      apply ((hi k).const_mul L⁻¹).measure_le_integral
      · filter_upwards [ht] with t ht'
        exact mul_nonneg (inv_nonneg.mpr hL.le) ht'
      · intro t ht'
        change L < t at ht'
        rw [← div_eq_inv_mul, le_div_iff₀ hL, one_mul]
        exact ht'.le
    have hset : (K j)ᶜ = Set.Iio 0 ∪ Set.Ioi L := by
      ext t
      change (¬ (0 ≤ t ∧ t ≤ L)) ↔ t < 0 ∨ L < t
      rw [not_and_or, not_le, not_le]
    apply ENNReal.coe_le_coe.mp
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    rw [hset]
    calc
      _ ≤ (Q k : Measure ℝ) (Set.Iio 0) + (Q k : Measure ℝ) (Set.Ioi L) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (∫ t : ℝ, L⁻¹ * t ∂(Q k : Measure ℝ)) := by simpa [hs k] using hm
      _ ≤ (u j : ENNReal) := by
        rw [← ENNReal.ofReal_eq_coe_nnreal (show 0 ≤ max B 0 / L from by positivity), integral_const_mul]
        apply ENNReal.ofReal_le_ofReal
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hk.trans (le_max_left _ _)) (inv_nonneg.mpr hL.le)
  have htst {Q : ℕ → ProbabilityMeasure ℝ} {R : ProbabilityMeasure ℝ}
      (hR : MapClusterPt R atTop Q) (f : BoundedContinuousFunction ℝ ℝ) (v : ℝ)
      (hv : Tendsto (fun k => ∫ t, f t ∂(Q k : Measure ℝ)) atTop (𝓝 v)) :
      (∫ t, f t ∂(R : Measure ℝ)) = v := by
    let L := 𝓝 R ⊓ Filter.map Q atTop
    haveI : L.NeBot := ClusterPt.neBot hR
    have h₁ : Tendsto (fun S : ProbabilityMeasure ℝ => ∫ t, f t ∂(S : Measure ℝ)) L
        (𝓝 (∫ t, f t ∂(R : Measure ℝ))) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).continuousAt.mono_left inf_le_left
    have h₂ : Tendsto (fun S : ProbabilityMeasure ℝ => ∫ t, f t ∂(S : Measure ℝ)) L (𝓝 v) := by
      apply Tendsto.mono_left _ (show L ≤ Filter.map Q atTop from inf_le_right)
      change Filter.map _ (Filter.map Q atTop) ≤ 𝓝 v
      rw [Filter.map_map]
      exact hv
    exact tendsto_nhds_unique h₁ h₂
  let cut : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun t => min 1 (max (-t) 0), by fun_prop⟩ 1 (by
      intro x y
      change dist (min 1 (max (-x) 0)) (min 1 (max (-y) 0)) ≤ 1
      rw [Real.dist_eq, abs_le]
      have hb (t : ℝ) : 0 ≤ min 1 (max (-t) 0) ∧ min 1 (max (-t) 0) ≤ 1 :=
        ⟨le_min (by norm_num) (le_max_right _ _), min_le_left _ _⟩
      constructor <;> linarith [(hb x).1, (hb x).2, (hb y).1, (hb y).2])
  have hcut (Q : ProbabilityMeasure ℝ) :
      (∫ t, cut t ∂(Q : Measure ℝ)) = 0 ↔ (Q : Measure ℝ) (Set.Iio 0) = 0 := by
    have hnonneg : ∀ᵐ t ∂(Q : Measure ℝ), 0 ≤ cut t :=
      Eventually.of_forall (fun t => le_min (by norm_num) (le_max_right _ _))
    rw [integral_eq_zero_iff_of_nonneg_ae hnonneg (cut.integrable (Q : Measure ℝ))]
    have hzero (t : ℝ) : cut t = 0 ↔ 0 ≤ t := by
      change min 1 (max (-t) 0) = 0 ↔ 0 ≤ t
      by_cases ht : 0 ≤ t
      · simp [ht]
      · have hpos : 0 < max (-t) 0 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hpos' : 0 < min 1 (max (-t) 0) := lt_min (by norm_num) hpos
        exact iff_of_false hpos'.ne' ht
    change (∀ᵐ t ∂(Q : Measure ℝ), cut t = 0) ↔ _
    rw [ae_iff]
    change (Q : Measure ℝ) {t | ¬ cut t = 0} = 0 ↔ _
    simp only [hzero, not_le]
    rfl
  have hlimit (Q : ℕ → ProbabilityMeasure ℝ)
      (hs : ∀ k, (Q k : Measure ℝ) (Set.Iio 0) = 0)
      (hK : ∃ S : Set (ProbabilityMeasure ℝ), IsCompact S ∧ ∀ᶠ k in atTop, Q k ∈ S)
      (profile : {q : ℚ // 0 < q} → ℝ)
      (hv : ∀ q, Tendsto (fun k => (ridgeStieltjes (Q k : Measure ℝ)
        (-((q.val : ℝ) : ℂ))).re) atTop (𝓝 (profile q))) :
      ∃ R : ProbabilityMeasure ℝ, (R : Measure ℝ) (Set.Iio 0) = 0 ∧
        (∀ q : {q : ℚ // 0 < q}, (ridgeStieltjes (R : Measure ℝ)
          (-((q.val : ℝ) : ℂ))).re = profile q) ∧ Tendsto Q atTop (𝓝 R) := by
    rcases hK with ⟨S, hS, hQS⟩
    have hmaps : Filter.map Q atTop ≤ Filter.principal S :=
      Filter.le_principal_iff.mpr (Filter.mem_map.mpr hQS)
    obtain ⟨R, _, hR⟩ := hS.exists_mapClusterPt hmaps
    have hidentify (U : ProbabilityMeasure ℝ) (hU : MapClusterPt U atTop Q) :
        (U : Measure ℝ) (Set.Iio 0) = 0 ∧
        ∀ q : {q : ℚ // 0 < q}, (ridgeStieltjes (U : Measure ℝ)
          (-((q.val : ℝ) : ℂ))).re = profile q := by
      have h0 := (hcut U).mp (htst hU cut 0 (by
        simpa only [funext (fun k => (hcut (Q k)).mpr (hs k))] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))))
      refine ⟨h0, fun q => ?_⟩
      have hq : 0 < (q.val : ℝ) := by exact_mod_cast q.property
      have he (k : ℕ) : (ridgeStieltjes (Q k : Measure ℝ) (-((q.val : ℝ) : ℂ))).re =
          ∫ t, kernel (q.val : ℝ) hq t ∂(Q k : Measure ℝ) := by
        rw [hkernel (Q k) (hs k) _ hq, Complex.ofReal_re]
      rw [hkernel U h0 _ hq, Complex.ofReal_re]
      exact htst hU _ _ ((hv q).congr' (Eventually.of_forall he))
    have hR' := hidentify R hR
    refine ⟨R, hR'.1, hR'.2, hS.tendsto_nhds_of_unique_mapClusterPt hQS ?_⟩
    intro U _ hU
    have hU' := hidentify U hU
    apply ridge_stieltjes_pos_rat_unique_2fd8c5c8 U R hU'.1 hR'.1
    intro q hq
    simpa only [Complex.ofReal_ratCast] using (hU'.2 ⟨q, hq⟩).trans (hR'.2 ⟨q, hq⟩).symm
  let ratio (k : ℕ) : ℝ := (p k : ℝ) / (n k : ℝ)
  have hrpos (k : ℕ) : 0 < ratio k := by
    exact div_pos (by exact_mod_cast hp k) (by exact_mod_cast hn k)
  have hr : Tendsto ratio atTop (𝓝 gamma) := haspect
  let pProfile (q : {q : ℚ // 0 < q}) :=
    (ell q - (q.val : ℝ)⁻¹) / gamma + (q.val : ℝ)⁻¹
  have htransfer (ω : Ω) (q : {q : ℚ // 0 < q}) (k : ℕ) :
      (ridgeStieltjes (Pk ω k : Measure ℝ) (-((q.val : ℝ) : ℂ))).re =
      ((ridgeStieltjes (Gk ω k : Measure ℝ) (-((q.val : ℝ) : ℂ))).re -
        (q.val : ℝ)⁻¹) / ratio k + (q.val : ℝ)⁻¹ := by
    let a : ℝ := q.val
    have ha : 0 < a := by
      change 0 < (q.val : ℝ)
      exact_mod_cast q.property
    have hz : -(a : ℂ) ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := by
      rintro ⟨x, hx, he⟩
      have hx' : 0 ≤ x := hx
      have he' := congrArg Complex.re he
      simp only [Complex.ofReal_re, Complex.neg_re] at he'
      linarith
    have he := ridge_companion_transform_finite_72f635ef (A k ω) (hn k) (hp k) _ hz
    change ((p k : ℂ) / (n k : ℂ)) *
        (ridgeStieltjes (Pk ω k : Measure ℝ) (-(a : ℂ)) + 1 / -(a : ℂ)) =
      ridgeStieltjes (Gk ω k : Measure ℝ) (-(a : ℂ)) + 1 / -(a : ℂ) at he
    have hsum : ratio k *
        ((∫ t, kernel a ha t ∂(Pk ω k : Measure ℝ)) - a⁻¹) =
      (∫ t, kernel a ha t ∂(Gk ω k : Measure ℝ)) - a⁻¹ := by
      apply Complex.ofReal_inj.mp
      push_cast
      rw [hkernel (Pk ω k) (hsample k ω).2 a ha,
        hkernel (Gk ω k) (hcompanion k ω).2 a ha] at he
      simpa [ratio, one_div, sub_eq_add_neg] using he
    change (ridgeStieltjes (Pk ω k : Measure ℝ) (-(a : ℂ))).re =
      ((ridgeStieltjes (Gk ω k : Measure ℝ) (-(a : ℂ))).re - a⁻¹) / ratio k + a⁻¹
    rw [hkernel (Pk ω k) (hsample k ω).2 a ha,
        hkernel (Gk ω k) (hcompanion k ω).2 a ha, Complex.ofReal_re, Complex.ofReal_re]
    have hdiv : (∫ t, kernel a ha t ∂(Pk ω k : Measure ℝ)) - a⁻¹ =
        ((∫ t, kernel a ha t ∂(Gk ω k : Measure ℝ)) - a⁻¹) / ratio k := by
      apply (eq_div_iff (hrpos k).ne').mpr
      rw [mul_comm]
      exact hsum
    linarith only [hdiv]
  have hpaths (ω : Ω) (B : ℝ)
      (hB : ∀ k : ℕ, (∫ t : ℝ, t ∂(Gk ω k : Measure ℝ)) ≤ B)
      (hG : ∀ q : {q : ℚ // 0 < q}, Tendsto (fun k => (ridgeStieltjes (Gk ω k : Measure ℝ)
        (-((q.val : ℝ) : ℂ))).re) atTop (𝓝 (ell q))) :
      ∃ P G : ProbabilityMeasure ℝ,
        ((P : Measure ℝ) (Set.Iio 0) = 0 ∧
          (∀ q : {q : ℚ // 0 < q}, (ridgeStieltjes (P : Measure ℝ)
            (-((q.val : ℝ) : ℂ))).re = pProfile q) ∧ Tendsto (Pk ω) atTop (𝓝 P)) ∧
        ((G : Measure ℝ) (Set.Iio 0) = 0 ∧
          (∀ q : {q : ℚ // 0 < q}, (ridgeStieltjes (G : Measure ℝ)
            (-((q.val : ℝ) : ℂ))).re = ell q) ∧ Tendsto (Gk ω) atTop (𝓝 G)) := by
    have hPB : ∀ᶠ k in atTop, (∫ t : ℝ, t ∂(Pk ω k : Measure ℝ)) ≤ B / (gamma / 2) := by
      filter_upwards [hr.eventually_const_le (show gamma / 2 < gamma by linarith)] with k hk
      have hM : 0 ≤ ∫ t : ℝ, t ∂(Pk ω k : Measure ℝ) := by
        apply integral_nonneg_of_ae
        change ∀ᵐ t ∂(Pk ω k : Measure ℝ), 0 ≤ t
        rw [ae_iff]
        simpa only [not_le] using (hsample k ω).2
      apply (le_div_iff₀ (show 0 < gamma / 2 by positivity)).mpr
      calc
        _ ≤ ratio k * (∫ t : ℝ, t ∂(Pk ω k : Measure ℝ)) := by
          rw [mul_comm (∫ t : ℝ, t ∂(Pk ω k : Measure ℝ))]
          exact mul_le_mul_of_nonneg_right hk hM
        _ = ∫ t : ℝ, t ∂(Gk ω k : Measure ℝ) := hmoment_relation ω k
        _ ≤ B := hB k
    have hP (q : {q : ℚ // 0 < q}) : Tendsto (fun k => (ridgeStieltjes (Pk ω k : Measure ℝ)
        (-((q.val : ℝ) : ℂ))).re) atTop (𝓝 (pProfile q)) := by
      have h := (((hG q).sub_const (q.val : ℝ)⁻¹).div hr hgamma.ne').add
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (q.val : ℝ)⁻¹) atTop (𝓝 (q.val : ℝ)⁻¹))
      exact h.congr' (Eventually.of_forall (fun k => (htransfer ω q k).symm))
    have hpK := hcompact (Pk ω) (fun k => (hsample k ω).2) (fun k => (hmoment _).1) _ hPB
    have hgK := hcompact (Gk ω) (fun k => (hcompanion k ω).2) (fun k => (hmoment _).1) _
      (Eventually.of_forall hB)
    obtain ⟨P, hP'⟩ := hlimit (Pk ω) (fun k => (hsample k ω).2) hpK pProfile hP
    obtain ⟨G, hG'⟩ := hlimit (Gk ω) (fun k => (hcompanion k ω).2) hgK ell hG
    exact ⟨P, G, hP', hG'⟩
  obtain ⟨ω₀, ⟨B₀, hB₀⟩, hG₀⟩ := hjoint.exists
  obtain ⟨P, G, ⟨hP0, hPprofile, _⟩, ⟨hG0, hGprofile, _⟩⟩ := hpaths ω₀ B₀ hB₀ hG₀
  refine ⟨P, G, hP0, hG0, ?_⟩
  filter_upwards [hjoint] with ω hω
  obtain ⟨⟨B, hB⟩, hG⟩ := hω
  obtain ⟨P', G', ⟨hP'0, hP'profile, hP'lim⟩, ⟨hG'0, hG'profile, hG'lim⟩⟩ := hpaths ω B hB hG
  have hPeq : P' = P := by
    apply ridge_stieltjes_pos_rat_unique_2fd8c5c8 P' P hP'0 hP0
    intro q hq
    simpa only [Complex.ofReal_ratCast] using (hP'profile ⟨q, hq⟩).trans (hPprofile ⟨q, hq⟩).symm
  have hGeq : G' = G := by
    apply ridge_stieltjes_pos_rat_unique_2fd8c5c8 G' G hG'0 hG0
    intro q hq
    simpa only [Complex.ofReal_ratCast] using (hG'profile ⟨q, hq⟩).trans (hGprofile ⟨q, hq⟩).symm
  rw [hPeq] at hP'lim
  rw [hGeq] at hG'lim
  exact ⟨ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP'lim,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hG'lim⟩
  /- @proof-region region.target-node.session.0266be14391c8bd8 end -/

end Statlib.Imported

