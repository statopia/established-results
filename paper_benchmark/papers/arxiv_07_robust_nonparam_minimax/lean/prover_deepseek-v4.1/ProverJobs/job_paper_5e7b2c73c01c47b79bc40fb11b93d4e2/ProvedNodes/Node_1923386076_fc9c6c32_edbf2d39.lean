import Lean
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Vocabulary
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Base
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.ProvedNodes.Node_1067186430_943a6730_82650e0e
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.ProvedNodes.Node_1130457431_d39191c8_adbefc5d

namespace PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

set_option autoImplicit false in
theorem clean_truncated_sum_bernstein_tail_fc9c6c32 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 1 ≤ N)
    (Z : Fin N → Ω → ℝ)
    (hZ_meas : ∀ i : Fin N, Measurable (Z i))
    (hZ_mem : ∀ i : Fin N, MemLp (Z i) 2 μ)
    (hZ_indep : iIndepFun Z μ)
    (hZ_ident : ∀ i j : Fin N, IdentDistrib (Z i) (Z j) μ μ)
    (V0 : ℝ) (hV0 : 0 < V0)
    (hZ_mean : ∀ i : Fin N, ∫ ω, Z i ω ∂μ = 0)
    (hZ_sq : ∀ i : Fin N, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V0)
    (t : ℝ) (ht : 0 < t)
    (q : ℝ) (hq_def : q = t ^ 2 / V0)
    (hq_pos : 0 < q)
    (hq_le : q ≤ (1 : ℝ) / 36)
    (eta : ℝ) (heta_nonneg : 0 ≤ eta)
    (heta_le : eta ≤ q / ((10 : ℝ) ^ 8))
    (A0 : ℝ) (hA0_pos : 0 < A0)
    (hA0_le : A0 ≤ (1 : ℝ) / 192)
    (tau : ℝ) (htau : tau = 8 * eta + 96 * A0 * q)
    (p : ℝ) (hp : p = (3 / 2 : ℝ) * tau)
    (ell : ℝ) (hell : ell = 2 * Real.sqrt (V0 / tau))
    (v : ℝ) (hv_lower : -ell ≤ v)
    (hv_ge : p ≤ μ.real {ω | v ≤ Z ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩ ω})
    (hv_gt : μ.real {ω | v < Z ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩ ω} ≤ p),
    let X : Fin N → Ω → ℝ := fun i ω => truncateAB (-ell) v (Z i ω)
    let mX : ℝ := ∫ ω, X ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩ ω ∂μ
    let D : ℝ := ∫ ω, max (Z ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩ ω - v) 0 ∂μ
    let b : ℝ := D / t
    let delta1 : ℝ := 6 * eta / Real.sqrt (tau * q)
    let s0 : ℝ := 1 - b - delta1
    μ.real {ω | (1 / (N : ℝ)) * (∑ i : Fin N, X i ω) - mX ≤ -(t * s0)}
      ≤ Real.exp (-(8 * A0 * (N : ℝ) * q)) := by
  /- @proof-region region.target-node.session.9b132e21b57e2942 begin -/
  intro Ω _ μ _ N hN Z hZ_meas hZ_mem hZ_indep hZ_ident
    V0 hV0 hZ_mean hZ_sq t ht q hq_def hq_pos hq_le
    eta heta_nonneg heta_le A0 hA0_pos hA0_le tau htau p hp
    ell hell v hv_lower hv_ge hv_gt
  classical
  let i0 : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  let Xf : Fin N → Ω → ℝ := fun i ω => truncateAB (-ell) v (Z i ω)
  let mXf : ℝ := ∫ ω, Xf i0 ω ∂μ
  let Df : ℝ := ∫ ω, max (Z i0 ω - v) 0 ∂μ
  let bf : ℝ := Df / t
  let thetaf : ℝ := if 0 ≤ v then 1 else 1 - 2 * p
  let M0f : ℝ := (101 / 100 : ℝ) * ell
  let Wf : Fin N → Ω → ℝ := fun i ω => -Xf i ω + mXf
  let sf : ℝ := 1 - bf
  let delta1f : ℝ := 6 * eta / Real.sqrt (tau * q)
  let s0f : ℝ := sf - delta1f
  have hscalar := truncated_variable_moments_and_bound_943a6730
    μ (Z i0) (hZ_meas i0) (hZ_mem i0) V0 hV0 (hZ_mean i0) (hZ_sq i0)
    t ht q hq_def hq_pos hq_le eta heta_nonneg heta_le A0 hA0_pos hA0_le
    tau htau p hp ell hell v hv_lower hv_ge hv_gt
  rcases hscalar with ⟨hmX_eq, hDlow, hD, hVar, hW0ae, hδs⟩
  have htrunc_eq : (fun x : ℝ => truncateAB (-ell) v x) = fun x => max (-ell) (min v x) := by
    funext x
    unfold truncateAB
    by_cases hx : x ≤ -ell
    · have hxv : x ≤ v := le_trans hx hv_lower
      simp [hx, hxv, min_def, max_def]
    · by_cases hxv : x ≤ v
      · have hx' : -ell ≤ x := le_of_lt (lt_of_not_ge hx)
        simp [hx, hxv, hx', min_def, max_def]
      · have hx' : -ell ≤ x := le_of_lt (lt_of_not_ge hx)
        have hvx : v ≤ x := le_of_lt (lt_of_not_ge hxv)
        simp [hx, hxv, hx', hvx, hv_lower, min_def, max_def]
  have htrunc_meas : Measurable (fun x : ℝ => truncateAB (-ell) v x) := by
    rw [htrunc_eq]
    fun_prop
  have hX_meas : ∀ i : Fin N, Measurable (Xf i) := by
    intro i
    simpa [Xf] using htrunc_meas.comp (hZ_meas i)
  have hW_meas : ∀ i : Fin N, Measurable (Wf i) := by
    intro i
    simpa [Wf] using (hX_meas i).neg.add_const mXf
  have hu_meas : Measurable (fun x : ℝ => -truncateAB (-ell) v x + mXf) :=
    (htrunc_meas.neg).add_const mXf
  have hW_ident : ∀ i : Fin N, IdentDistrib (Wf i) (Wf i0) μ μ := by
    intro i
    have hcomp := (hZ_ident i i0).comp
      (u := fun x : ℝ => -truncateAB (-ell) v x + mXf) hu_meas
    simpa [Wf, Xf, Function.comp] using hcomp
  have hW_ae : ∀ i : Fin N, ∀ᵐ ω ∂μ, |Wf i ω| ≤ M0f := by
    intro i
    rw [ae_iff]
    have hzero : μ {ω | ¬ |Wf i0 ω| ≤ M0f} = 0 := ae_iff.mp hW0ae
    have hset : MeasurableSet {x : ℝ | ¬ |x| ≤ M0f} := by measurability
    calc
      μ {ω | ¬ |Wf i ω| ≤ M0f}
          = μ (Wf i ⁻¹' {x : ℝ | ¬ |x| ≤ M0f}) := rfl
      _ = μ (Wf i0 ⁻¹' {x : ℝ | ¬ |x| ≤ M0f}) :=
            (hW_ident i).measure_preimage_eq hset
      _ = 0 := hzero
  let Avar : ℝ := V0 - thetaf * Df ^ 2 / p
  have htau_pos : 0 < tau := by
    rw [htau]
    nlinarith [hA0_pos, hq_pos, heta_nonneg]
  have hell_pos : 0 < ell := by
    rw [hell]
    have hsqpos : 0 < Real.sqrt (V0 / tau) := Real.sqrt_pos.mpr (div_pos hV0 htau_pos)
    linarith
  have hM0_pos : 0 < M0f := by
    change 0 < (101 / 100 : ℝ) * ell
    nlinarith [hell_pos]
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hs0_pos : 0 < s0f := hδs.2.2
  have hb_nonneg : 0 ≤ bf := hD.2.1
  have hb_lt : bf < (89 / 100 : ℝ) := lt_of_le_of_lt hD.2.2.1 hD.2.2.2
  have hsf_le_one : sf ≤ 1 := by
    change 1 - bf ≤ 1
    linarith
  have hsf_pos : (11 / 100 : ℝ) < sf := by
    change (11 / 100 : ℝ) < 1 - bf
    linarith
  have hdelta_nonneg : 0 ≤ delta1f := hδs.1
  have hdelta_lt : delta1f < (11 : ℝ) / 50000 := hδs.2.1
  have hs0_le_s : s0f ≤ sf := by
    change sf - delta1f ≤ sf
    linarith
  have htrunc_bounds : ∀ x : ℝ,
      -ell ≤ truncateAB (-ell) v x ∧ truncateAB (-ell) v x ≤ v := by
    intro x
    rw [congrFun htrunc_eq x]
    constructor
    · exact le_max_left _ _
    · exact max_le hv_lower (min_le_left _ _)
  have hX0_bdd : ∀ ω : Ω, |Xf i0 ω| ≤ |ell| + |v| := by
    intro ω
    have hb := htrunc_bounds (Z i0 ω)
    change |truncateAB (-ell) v (Z i0 ω)| ≤ |ell| + |v|
    rw [abs_le]
    constructor
    · calc
        -(|ell| + |v|) ≤ -|ell| := by linarith [abs_nonneg v]
        _ ≤ -ell := neg_le_neg (le_abs_self ell)
        _ ≤ truncateAB (-ell) v (Z i0 ω) := hb.1
    · calc
        truncateAB (-ell) v (Z i0 ω) ≤ v := hb.2
        _ ≤ |v| := le_abs_self v
        _ ≤ |ell| + |v| := by linarith [abs_nonneg ell]
  have hX0_integrable : Integrable (Xf i0) μ := by
    refine Integrable.of_bound (hX_meas i0).aestronglyMeasurable (|ell| + |v|) ?_
    exact Filter.Eventually.of_forall (fun ω => by
      simpa [Xf, Real.norm_eq_abs] using hX0_bdd ω)
  have hW0_integral : ∫ ω, Wf i0 ω ∂μ = 0 := by
    have hneg_int : Integrable (fun ω => -Xf i0 ω) μ := hX0_integrable.neg
    have hconst_int : Integrable (fun _ : Ω => mXf) μ := integrable_const mXf
    calc
      ∫ ω, Wf i0 ω ∂μ = ∫ ω, (-Xf i0 ω + mXf) ∂μ := rfl
      _ = ∫ ω, -Xf i0 ω ∂μ + ∫ ω, mXf ∂μ :=
            integral_add hneg_int hconst_int
      _ = -∫ ω, Xf i0 ω ∂μ + mXf := by
            rw [integral_neg, integral_const]
            simp [mXf]
      _ = 0 := by simp [mXf]
  have hW_mean : ∀ i : Fin N, ∫ ω, Wf i ω ∂μ = 0 := by
    intro i
    rw [(hW_ident i).integral_eq]
    exact hW0_integral
  have hW_sq_intEq : ∀ i : Fin N,
      ∫ ω, (Wf i ω) ^ 2 ∂μ = ∫ ω, (Xf i0 ω - mXf) ^ 2 ∂μ := by
    intro i
    have hsq_ident : IdentDistrib (fun ω => (Wf i ω) ^ 2)
        (fun ω => (Wf i0 ω) ^ 2) μ μ :=
      (hW_ident i).comp (u := fun x : ℝ => x ^ 2) (by fun_prop)
    calc
      ∫ ω, (Wf i ω) ^ 2 ∂μ = ∫ ω, (Wf i0 ω) ^ 2 ∂μ := hsq_ident.integral_eq
      _ = ∫ ω, (Xf i0 ω - mXf) ^ 2 ∂μ := by
        have hfun : (fun ω => (Wf i0 ω) ^ 2) = fun ω => (Xf i0 ω - mXf) ^ 2 := by
          funext ω
          simp [Wf]
          ring
        rw [hfun]
  have hW_sq_upper : ∀ i : Fin N, ∫ ω, (Wf i ω) ^ 2 ∂μ ≤ Avar := by
    intro i
    rw [hW_sq_intEq i]
    exact le_trans hVar.1 hVar.2
  have hsum_sq :
      ∑ i : Fin N, ∫ ω, (Wf i ω) ^ 2 ∂μ ≤ (N : ℝ) * Avar := by
    calc
      ∑ i : Fin N, ∫ ω, (Wf i ω) ^ 2 ∂μ
          ≤ ∑ _i : Fin N, Avar := Finset.sum_le_sum (fun i _ => hW_sq_upper i)
      _ = (N : ℝ) * Avar := by simp
  have hAvar_nonneg : 0 ≤ Avar := by
    have hcenter_nonneg : 0 ≤ ∫ ω, (Xf i0 ω - mXf) ^ 2 ∂μ :=
      integral_nonneg (fun ω => sq_nonneg _)
    have hle : ∫ ω, (Xf i0 ω - mXf) ^ 2 ∂μ ≤ Avar := le_trans hVar.1 hVar.2
    linarith
  have hW_sq_integrable : ∀ i : Fin N, Integrable (fun ω => (Wf i ω) ^ 2) μ := by
    intro i
    have hsq_meas : Measurable (fun ω => (Wf i ω) ^ 2) := by
      simpa [pow_two] using (hW_meas i).mul (hW_meas i)
    refine Integrable.of_bound hsq_meas.aestronglyMeasurable (M0f ^ 2) ?_
    filter_upwards [hW_ae i] with ω hω
    have hmul := mul_le_mul hω hω (abs_nonneg (Wf i ω)) (le_of_lt hM0_pos)
    simpa [pow_two, abs_mul, Real.norm_eq_abs] using hmul
  have hW_indep : iIndepFun Wf μ := by
    have hcomp := hZ_indep.comp
      (g := fun (_ : Fin N) (x : ℝ) => -truncateAB (-ell) v x + mXf)
      (fun _ => hu_meas)
    simpa [Wf, Xf, Function.comp] using hcomp
  have htau_upper : tau ≤ (501 / 1000 : ℝ) * q := by
    rw [htau]
    have h8eta : 8 * eta ≤ 8 * (q / (10 : ℝ) ^ 8) :=
      mul_le_mul_of_nonneg_left heta_le (by norm_num)
    have hA0q : 96 * A0 * q ≤ (1 / 2 : ℝ) * q :=
      mul_le_mul_of_nonneg_right (by linarith [hA0_le]) hq_pos.le
    have hcoeff : (1 / 2 : ℝ) + 8 / (10 : ℝ) ^ 8 < (501 / 1000 : ℝ) := by norm_num
    have hmul : ((1 / 2 : ℝ) + 8 / (10 : ℝ) ^ 8) * q < (501 / 1000 : ℝ) * q :=
      mul_lt_mul_of_pos_right hcoeff hq_pos
    have h8eq : 8 * (q / (10 : ℝ) ^ 8) = (8 / (10 : ℝ) ^ 8) * q := by ring
    linarith only [h8eta, hA0q, hmul, h8eq]
  have hqterm : (501 / 1000 : ℝ) * q ≤ (501 / 1000 : ℝ) * (1 / 36) :=
    mul_le_mul_of_nonneg_left hq_le (by norm_num)
  have hsmall : (501 / 1000 : ℝ) * (1 / 36) < (1 : ℝ) / 60 := by norm_num
  have htau_lt : tau < (1 : ℝ) / 60 :=
    lt_of_le_of_lt (le_trans htau_upper hqterm) hsmall
  have hp_lt : p < (1 : ℝ) / 40 := by
    rw [hp]
    calc
      (3 / 2 : ℝ) * tau < (3 / 2 : ℝ) * (1 / 60) :=
        mul_lt_mul_of_pos_left htau_lt (by norm_num)
      _ = (1 : ℝ) / 40 := by norm_num
  have htheta_ge : (19 / 20 : ℝ) ≤ thetaf := by
    by_cases hv : 0 ≤ v
    · norm_num [thetaf, hv]
    · have htheta_eq : thetaf = 1 - 2 * p := by simp [thetaf, hv]
      rw [htheta_eq]
      linarith only [hp_lt]
  have hAlg := clean_truncated_bernstein_denominator_algebra_d39191c8
    V0 t q eta A0 tau p ell Df bf thetaf delta1f sf s0f M0f Avar
    hV0 ht hq_pos hq_def hq_le heta_nonneg heta_le hA0_pos hA0_le
    htau hp hell rfl hb_nonneg hb_lt hdelta_nonneg hdelta_lt rfl rfl
    htheta_ge rfl rfl hAvar_nonneg
  let r0 : ℝ := tau / q
  let G : ℝ := 1 - thetaf * bf ^ 2 / ((3 / 2 : ℝ) * r0) +
    (101 / 150 : ℝ) * sf / Real.sqrt r0
  rcases hAlg with ⟨hDen_le, hG_pos, hSlack⟩
  have hGlet_pos : 0 < G := by simpa [G] using hG_pos
  change μ.real {ω | (1 / (N : ℝ)) * (∑ i : Fin N, Xf i ω) - mXf ≤ -(t * s0f)}
      ≤ Real.exp (-(8 * A0 * (N : ℝ) * q))
  have hsumW : ∀ ω : Ω, ∑ i : Fin N, Wf i ω =
      -(∑ i : Fin N, Xf i ω) + (N : ℝ) * mXf := by
    intro ω
    simp [Wf, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Fintype.card_fin]
  have hthr_pos : 0 < (N : ℝ) * (t * s0f) :=
    mul_pos hNpos (mul_pos ht hs0_pos)
  have hsubset :
      {ω | (1 / (N : ℝ)) * (∑ i : Fin N, Xf i ω) - mXf ≤ -(t * s0f)} ⊆
        {ω | (N : ℝ) * (t * s0f) ≤ ∑ i : Fin N, Wf i ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [hsumW ω]
    have hmul := mul_le_mul_of_nonneg_left hω hNpos.le
    have hleft : (N : ℝ) * ((1 / (N : ℝ)) * (∑ i : Fin N, Xf i ω) - mXf) =
        (∑ i : Fin N, Xf i ω) - (N : ℝ) * mXf := by
      field_simp [hNpos.ne'] <;> ring
    have hright : (N : ℝ) * (-(t * s0f)) = -(N : ℝ) * (t * s0f) := by ring
    rw [hleft, hright] at hmul
    linarith only [hmul]
  have hMterm_pos : 0 < M0f * t * s0f / 3 := by
    have hprod : 0 < M0f * t * s0f := mul_pos (mul_pos hM0_pos ht) hs0_pos
    exact div_pos hprod (by norm_num)
  let DenPart : ℝ := Avar + M0f * t * s0f / 3
  have hDenPart_pos : 0 < DenPart := by
    change 0 < Avar + M0f * t * s0f / 3
    linarith only [hAvar_nonneg, hMterm_pos]
  have hDenPart_le : DenPart ≤ V0 * G := hDen_le
  have hV0G_pos : 0 < V0 * G := lt_of_lt_of_le hDenPart_pos hDenPart_le
  have ht_sq : t ^ 2 = V0 * q := by
    rw [hq_def]
    field_simp [hV0.ne']
  by_cases hAvar_pos : 0 < Avar
  · have hv_pos : 0 < (N : ℝ) * Avar := mul_pos hNpos hAvar_pos
    have hBernRaw :=
      Statlib.StatFoundation.Concentration.ExponentialType.bernstein_bounded_sum_meas_ge_le_exp
        μ N Wf M0f ((N : ℝ) * Avar) ((N : ℝ) * (t * s0f))
        hM0_pos hv_pos hthr_pos hW_indep hW_meas hW_mean hW_ae hsum_sq
    have hu_nonneg : 0 ≤ (N : ℝ) * t ^ 2 * s0f ^ 2 := by positivity
    have hDenBern_eq : (N : ℝ) * Avar + M0f * ((N : ℝ) * (t * s0f)) / 3 =
        (N : ℝ) * DenPart := by
      change (N : ℝ) * Avar + M0f * ((N : ℝ) * (t * s0f)) / 3 =
        (N : ℝ) * (Avar + M0f * t * s0f / 3)
      ring
    let BernExp : ℝ := ((N : ℝ) * (t * s0f)) ^ 2 /
      (2 * ((N : ℝ) * Avar + M0f * ((N : ℝ) * (t * s0f)) / 3))
    have hBern : μ {ω | (N : ℝ) * (t * s0f) ≤ ∑ i : Fin N, Wf i ω} ≤
        ENNReal.ofReal (Real.exp (-BernExp)) := by
      have hneg : (-((N : ℝ) * (t * s0f)) ^ 2 /
          (2 * ((N : ℝ) * Avar +
            M0f * ((N : ℝ) * (t * s0f)) / 3))) = -BernExp := by
        dsimp [BernExp]
        ring
      simpa [hneg] using hBernRaw
    have h2DenPart_pos : 0 < 2 * DenPart := by positivity
    have h2DenPart_le : 2 * DenPart ≤ 2 * (V0 * G) := by linarith only [hDenPart_le]
    have hratio1 :
        (N : ℝ) * t ^ 2 * (16 * A0 * G) / (2 * (V0 * G)) =
          8 * A0 * (N : ℝ) * q := by
      rw [ht_sq]
      field_simp [hGlet_pos.ne', hV0.ne'] <;> ring
    have hNt2_pos : 0 < (N : ℝ) * t ^ 2 := mul_pos hNpos (sq_pos_of_pos ht)
    have hnum_lt : (N : ℝ) * t ^ 2 * (16 * A0 * G) <
        (N : ℝ) * t ^ 2 * s0f ^ 2 := by
      exact mul_lt_mul_of_pos_left hSlack hNt2_pos
    have hstep1 : (N : ℝ) * t ^ 2 * (16 * A0 * G) / (2 * (V0 * G)) <
        (N : ℝ) * t ^ 2 * s0f ^ 2 / (2 * (V0 * G)) :=
      div_lt_div_of_pos_right hnum_lt (by positivity)
    have hstep2 : (N : ℝ) * t ^ 2 * s0f ^ 2 / (2 * (V0 * G)) ≤
        (N : ℝ) * t ^ 2 * s0f ^ 2 / (2 * DenPart) :=
      div_le_div_of_nonneg_left hu_nonneg h2DenPart_pos h2DenPart_le
    have hmag_gt : 8 * A0 * (N : ℝ) * q < BernExp := by
      dsimp [BernExp]
      rw [hDenBern_eq]
      have hrewrite :
          ((N : ℝ) * (t * s0f)) ^ 2 / (2 * ((N : ℝ) * DenPart)) =
            (N : ℝ) * t ^ 2 * s0f ^ 2 / (2 * DenPart) := by
        field_simp [hNpos.ne', hDenPart_pos.ne'] <;> ring
      rw [hrewrite]
      calc
        8 * A0 * (N : ℝ) * q
            = (N : ℝ) * t ^ 2 * (16 * A0 * G) / (2 * (V0 * G)) := hratio1.symm
        _ < (N : ℝ) * t ^ 2 * s0f ^ 2 / (2 * (V0 * G)) := hstep1
        _ ≤ (N : ℝ) * t ^ 2 * s0f ^ 2 / (2 * DenPart) := hstep2
    have hexp_le : -BernExp ≤ -(8 * A0 * (N : ℝ) * q) := by
      linarith only [hmag_gt]
    have hBern_real :
        μ.real {ω | (N : ℝ) * (t * s0f) ≤ ∑ i : Fin N, Wf i ω} ≤
          Real.exp (-BernExp) := by
      rw [MeasureTheory.measureReal_def]
      calc
        (μ {ω | (N : ℝ) * (t * s0f) ≤ ∑ i : Fin N, Wf i ω}).toReal
            ≤ (ENNReal.ofReal (Real.exp (-BernExp))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hBern
        _ = Real.exp (-BernExp) :=
          ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))
    calc
      μ.real {ω | (1 / (N : ℝ)) * (∑ i : Fin N, Xf i ω) - mXf ≤ -(t * s0f)}
          ≤ μ.real {ω | (N : ℝ) * (t * s0f) ≤ ∑ i : Fin N, Wf i ω} :=
        measureReal_mono hsubset
      _ ≤ Real.exp (-BernExp) := hBern_real
      _ ≤ Real.exp (-(8 * A0 * (N : ℝ) * q)) := Real.exp_le_exp.mpr hexp_le
  · have hAvar_le : Avar ≤ 0 := le_of_not_gt hAvar_pos
    have hWi_sq_zero_int : ∀ i : Fin N, ∫ ω, (Wf i ω) ^ 2 ∂μ = 0 := by
      intro i
      have hnonneg : 0 ≤ ∫ ω, (Wf i ω) ^ 2 ∂μ :=
        integral_nonneg (fun ω => sq_nonneg _)
      have hle : ∫ ω, (Wf i ω) ^ 2 ∂μ ≤ Avar := hW_sq_upper i
      linarith only [hnonneg, hle, hAvar_le]
    have hWi_zero_ae : ∀ i : Fin N, ∀ᵐ ω ∂μ, Wf i ω = 0 := by
      intro i
      have hsq_ae :=
        (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (Wf i ω))
          (hW_sq_integrable i)).mp (hWi_sq_zero_int i)
      filter_upwards [hsq_ae] with ω hω
      exact sq_eq_zero_iff.mp hω
    have hW_zero_all : ∀ᵐ ω ∂μ, ∀ i : Fin N, Wf i ω = 0 :=
      Filter.eventually_all.mpr hWi_zero_ae
    have hsum_zero_ae : ∀ᵐ ω ∂μ, (∑ i : Fin N, Wf i ω) = 0 := by
      filter_upwards [hW_zero_all] with ω hω
      exact Finset.sum_eq_zero (fun i _ => hω i)
    have hB_null : μ {ω | (N : ℝ) * (t * s0f) ≤ ∑ i : Fin N, Wf i ω} = 0 := by
      apply measure_mono_null _ (ae_iff.mp hsum_zero_ae)
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      have hpos : 0 < ∑ i : Fin N, Wf i ω := lt_of_lt_of_le hthr_pos hω
      exact ne_of_gt hpos
    have hB_real_zero :
        μ.real {ω | (N : ℝ) * (t * s0f) ≤ ∑ i : Fin N, Wf i ω} = 0 := by
      rw [MeasureTheory.measureReal_def, hB_null]
      simp
    calc
      μ.real {ω | (1 / (N : ℝ)) * (∑ i : Fin N, Xf i ω) - mXf ≤ -(t * s0f)}
          ≤ μ.real {ω | (N : ℝ) * (t * s0f) ≤ ∑ i : Fin N, Wf i ω} :=
        measureReal_mono hsubset
      _ = 0 := hB_real_zero
      _ ≤ Real.exp (-(8 * A0 * (N : ℝ) * q)) := le_of_lt (Real.exp_pos _)
  /- @proof-region region.target-node.session.9b132e21b57e2942 end -/

end

end Statlib.Imported
-- Main formalization revision 5009f740ac3effbdc31a60e6
-- Main formalization revision ff8f7b4be0e3933b50560ddb

