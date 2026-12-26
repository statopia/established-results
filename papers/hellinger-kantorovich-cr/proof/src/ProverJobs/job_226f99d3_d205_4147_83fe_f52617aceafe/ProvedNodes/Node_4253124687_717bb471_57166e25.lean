import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base

namespace PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe

open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe.Statlib.Imported

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem hk_reconstruct_countable_slice_field_717bb471 : ∀ (d : ℕ)
    (kappa : ProbabilityTheory.Kernel (Set.Icc (0 : ℝ) 1) (HKSpace d))
    [ProbabilityTheory.IsMarkovKernel kappa]
    (Z : Set.Icc (0 : ℝ) 1 → HKSpace d → HKSpace (d + 1))
    (G : ℕ → HKSpace d → HKSpace (d + 1))
    (hZ : ∀ t : Set.Icc (0 : ℝ) 1, MemLp (Z t) 2 (kappa t))
    (hG_borel : ∀ j : ℕ, Measurable (G j))
    (hG : ∀ (t : Set.Icc (0 : ℝ) 1) (j : ℕ), MemLp (G j) 2 (kappa t))
    (hpair : ∀ j : ℕ,
      AEMeasurable
        (fun t : Set.Icc (0 : ℝ) 1 =>
          ∫ x, Inner.inner ℝ (Z t x) (G j x) ∂(kappa t))
        ((volume : Measure ℝ).comap (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ))))
    (hspan : ∀ᵐ t ∂((volume : Measure ℝ).comap (fun s : Set.Icc (0 : ℝ) 1 => (s : ℝ))),
      (hZ t).toLp (Z t) ∈
        (Submodule.span ℝ (Set.range (fun j : ℕ => (hG t j).toLp (G j)))).topologicalClosure),
    ∃ H : (Set.Icc (0 : ℝ) 1 × HKSpace d) → HKSpace (d + 1),
      Measurable H ∧
        ∀ᵐ t ∂((volume : Measure ℝ).comap (fun s : Set.Icc (0 : ℝ) 1 => (s : ℝ))),
          (fun x : HKSpace d => H (t, x)) =ᵐ[kappa t] Z t := by
  /- @proof-region region.target-node.session.ccd53b29f4563355 begin -/
  classical
  intro d kappa hκ Z G hZ hG_borel hG hpair hspan
  let T := Set.Icc (0 : ℝ) 1
  let ν : Measure T := (volume : Measure ℝ).comap (fun t : T => (t : ℝ))
  let m (j : ℕ) : T → ℝ := (hpair j).mk _
  have hm (j : ℕ) : Measurable (m j) := (hpair j).measurable_mk
  have hm_ae : ∀ᵐ t ∂ν, ∀ j : ℕ,
      m j t = ∫ x, Inner.inner ℝ (Z t x) (G j x) ∂(kappa t) := by
    rw [ae_all_iff]
    intro j
    exact (hpair j).ae_eq_mk.symm
  let C := List (ℚ × ℕ)
  let F : C → HKSpace d → HKSpace (d + 1) :=
    fun c => c.foldr (fun a f => (a.1 : ℝ) • G a.2 + f) 0
  let M : C → T → ℝ :=
    fun c => c.foldr (fun a f => (a.1 : ℝ) • m a.2 + f) 0
  have hF_meas (c : C) : Measurable (F c) := by
    induction c with
    | nil => exact measurable_const
    | cons a c ih => exact ((measurable_const (a := (a.1 : ℝ))).smul (hG_borel a.2)).add ih
  have hM_meas (c : C) : Measurable (M c) := by
    induction c with
    | nil => exact measurable_const
    | cons a c ih => exact ((measurable_const (a := (a.1 : ℝ))).smul (hm a.2)).add ih
  have hF (t : T) (c : C) : MemLp (F c) 2 (kappa t) := by
    induction c with
    | nil => exact MemLp.zero
    | cons a c ih => exact ((hG t a.2).const_smul (a.1 : ℝ)).add ih
  let z (t : T) : Lp (HKSpace (d + 1)) 2 (kappa t) := (hZ t).toLp (Z t)
  let g (t : T) (j : ℕ) : Lp (HKSpace (d + 1)) 2 (kappa t) := (hG t j).toLp (G j)
  let f (t : T) (c : C) : Lp (HKSpace (d + 1)) 2 (kappa t) := (hF t c).toLp (F c)
  have hbase (t : T) (j : ℕ) : Inner.inner ℝ (z t) (g t j) =
      ∫ x, Inner.inner ℝ (Z t x) (G j x) ∂(kappa t) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hZ t).coeFn_toLp, (hG t j).coeFn_toLp] with x hx hy
    change (z t) x = Z t x at hx
    change (g t j) x = G j x at hy
    rw [hx, hy]
  have hf_nil (t : T) : f t [] = 0 := MemLp.toLp_zero _
  have hf_cons (t : T) (a : ℚ × ℕ) (c : C) :
      f t (a :: c) = (a.1 : ℝ) • g t a.2 + f t c := by
    change (hF t (a :: c)).toLp ((a.1 : ℝ) • G a.2 + F c) = _
    rw [MemLp.toLp_add ((hG t a.2).const_smul (a.1 : ℝ)) (hF t c),
      MemLp.toLp_const_smul]
  have hinner (t : T) (ht : ∀ j, m j t =
      ∫ x, Inner.inner ℝ (Z t x) (G j x) ∂(kappa t)) (c : C) :
      Inner.inner ℝ (z t) (f t c) = M c t := by
    induction c with
    | nil =>
      rw [hf_nil t]
      change Inner.inner ℝ (z t) 0 = (0 : ℝ)
      exact inner_zero_right _
    | cons a c ih =>
      change _ = (a.1 : ℝ) * m a.2 t + M c t
      rw [hf_cons, inner_add_right, real_inner_smul_right, hbase, ← ht, ih]
  let A (c : C) (t : T) : ℝ := (∫ x, ‖F c x‖ ^ 2 ∂(kappa t)) - 2 * M c t
  have hA_meas (c : C) : Measurable (A c) := by
    exact (((hF_meas c).norm.pow_const 2).stronglyMeasurable.integral_kernel (κ := kappa)).measurable.sub
      ((measurable_const (a := (2 : ℝ))).mul (hM_meas c))
  have hf_sq (t : T) (c : C) : ‖f t c‖ ^ 2 = ∫ x, ‖F c x‖ ^ 2 ∂(kappa t) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hF t c).coeFn_toLp] with x hx
    change (f t c) x = F c x at hx
    rw [hx, real_inner_self_eq_norm_sq]
  have hA (t : T) (ht : ∀ j, m j t =
      ∫ x, Inner.inner ℝ (Z t x) (G j x) ∂(kappa t)) (c : C) :
      A c t = ‖z t - f t c‖ ^ 2 - ‖z t‖ ^ 2 := by
    rw [norm_sub_sq_real, hinner t ht]
    unfold A
    rw [← hf_sq]
    ring
  have hf_append (t : T) (c b : C) : f t (c ++ b) = f t c + f t b := by
    induction c with
    | nil => rw [List.nil_append, hf_nil t, zero_add]
    | cons a c ih => rw [List.cons_append, hf_cons, ih, hf_cons, add_assoc]
  have hf_scale (t : T) (q : ℚ) (c : C) :
      f t (c.map (fun a => (q * a.1, a.2))) = (q : ℝ) • f t c := by
    induction c with
    | nil => rw [List.map_nil, hf_nil t, smul_zero]
    | cons a c ih =>
      rw [List.map_cons, hf_cons, ih, hf_cons, smul_add, smul_smul, Rat.cast_mul]
  have hdense (t : T) (ht : z t ∈ (Submodule.span ℝ (Set.range (g t))).topologicalClosure) :
      z t ∈ closure (Set.range (f t)) := by
    let E := Lp (HKSpace (d + 1)) 2 (kappa t)
    let S : Set E := Set.range (f t)
    have hcl : IsClosed (closure S) := isClosed_closure
    have hadd (u v : E) (hu : u ∈ closure S) (hv : v ∈ closure S) : u + v ∈ closure S := by
      have hfix (c : C) : u + f t c ∈ closure S := by
        refine closure_minimal (t := (fun y : E => y + f t c) ⁻¹' closure S) ?_ ?_ hu
        · rintro _ ⟨b, rfl⟩
          exact subset_closure ⟨b ++ c, hf_append t b c⟩
        · exact hcl.preimage (continuous_id.add continuous_const)
      refine closure_minimal (t := (fun y : E => u + y) ⁻¹' closure S) ?_ ?_ hv
      · rintro _ ⟨c, rfl⟩
        exact hfix c
      · exact hcl.preimage (continuous_const.add continuous_id)
    have hsmul (r : ℝ) (u : E) (hu : u ∈ closure S) : r • u ∈ closure S := by
      have hq (q : ℚ) : (q : ℝ) • u ∈ closure S := by
        refine closure_minimal (t := (fun y : E => (q : ℝ) • y) ⁻¹' closure S) ?_ ?_ hu
        · rintro _ ⟨c, rfl⟩
          exact subset_closure ⟨_, hf_scale t q c⟩
        · exact hcl.preimage (continuous_id.const_smul (q : ℝ))
      have hr : r ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
        rw [Rat.denseRange_cast.closure_range]
        exact Set.mem_univ _
      refine closure_minimal (t := (fun a : ℝ => a • u) ⁻¹' closure S) ?_ ?_ hr
      · rintro _ ⟨q, rfl⟩
        exact hq q
      · exact hcl.preimage (continuous_id.smul continuous_const)
    have hs : (↑(Submodule.span ℝ (Set.range (g t))) : Set E) ⊆ closure S := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        apply subset_closure
        refine ⟨[(1, j)], ?_⟩
        rw [hf_cons, hf_nil t, add_zero, Rat.cast_one, one_smul]
      | zero => exact subset_closure ⟨[], hf_nil t⟩
      | add u v _ _ hu hv => exact hadd u v hu hv
      | smul r u _ hu => exact hsmul r u hu
    exact closure_minimal hs hcl ht
  obtain ⟨e, he⟩ := exists_surjective_nat C
  let δ (n : ℕ) : ℝ := (1 / 2) ^ n
  have hδ (n : ℕ) : 0 < δ n := pow_pos (by norm_num) _
  let B (n i : ℕ) : Set T := {t | ∀ j : ℕ, A (e i) t < A (e j) t + (δ n)^2 / 2}
  have hB (n i : ℕ) : MeasurableSet (B n i) := by
    have hEq : B n i = ⋂ j : ℕ, {t | A (e i) t < A (e j) t + (δ n)^2 / 2} := by
      ext t
      simp only [B, Set.mem_setOf_eq, Set.mem_iInter]
    rw [hEq]
    exact MeasurableSet.iInter (fun j => measurableSet_lt (hA_meas _) ((hA_meas _).add measurable_const))
  let D (n i : ℕ) : Set T := B n i \ ⋃ j : Fin i, B n j
  have hD (n i : ℕ) : MeasurableSet (D n i) :=
    (hB n i).diff (MeasurableSet.iUnion fun j => hB n j)
  let P (n i : ℕ) : Set (T × HKSpace d) := Prod.fst ⁻¹' D n i
  have hex (n : ℕ) : ∃ U : T × HKSpace d → HKSpace (d + 1), Measurable U ∧
      ∀ i : ℕ, Set.EqOn U (fun p => F (e i) p.2) (P n i) := by
    refine exists_measurable_piecewise (P n) (fun i => measurable_fst (hD n i))
      (fun i p => F (e i) p.2) (fun i => (hF_meas _).comp measurable_snd) ?_
    intro i j hij p hp
    exfalso
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hp.2.2 (Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, hp.1.1⟩)
    · exact hp.1.2 (Set.mem_iUnion.mpr ⟨⟨j, hlt⟩, hp.2.1⟩)
  choose U hU hU_eq using hex
  have hsel : ∀ᵐ t ∂ν, ∀ n : ℕ, ∃ i : ℕ,
      (∀ x : HKSpace d, U n (t, x) = F (e i) x) ∧ ‖z t - f t (e i)‖ < δ n := by
    filter_upwards [hm_ae, hspan] with t ht htspan
    intro n
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := Metric.mem_closure_iff.mp (hdense t htspan) (δ n / 2) (by linarith [hδ n])
    obtain ⟨j, rfl⟩ := he c
    rw [dist_eq_norm] at hc
    have hc_sq : ‖z t - f t (e j)‖ ^ 2 < (δ n)^2 / 2 := by
      nlinarith [norm_nonneg (z t - f t (e j)), hδ n, sq_nonneg (δ n / 2 - ‖z t - f t (e j)‖)]
    have hexB : ∃ i, t ∈ B n i := by
      refine ⟨j, ?_⟩
      intro k
      rw [hA t ht, hA t ht]
      linarith [sq_nonneg ‖z t - f t (e k)‖]
    let i := Nat.find hexB
    have hi : t ∈ B n i := Nat.find_spec hexB
    have hiD : t ∈ D n i := by
      refine ⟨hi, ?_⟩
      intro hi'
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hi'
      exact Nat.find_min hexB k.isLt hk
    refine ⟨i, fun x => hU_eq n i hiD, ?_⟩
    have hij : A (e i) t < A (e j) t + (δ n)^2 / 2 := hi j
    rw [hA t ht, hA t ht] at hij
    by_contra! hge
    nlinarith [hδ n, mul_nonneg (sub_nonneg.mpr hge) (add_nonneg (norm_nonneg (z t - f t (e i))) (hδ n).le)]
  have hsq (t : T) (v : Lp (HKSpace (d + 1)) 2 (kappa t)) :
      (∫ x, ‖v x‖ ^ 2 ∂(kappa t)) = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq v, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (real_inner_self_eq_norm_sq (v x)).symm)
  have hsqi (t : T) (v : Lp (HKSpace (d + 1)) 2 (kappa t)) :
      Integrable (fun x => ‖v x‖ ^ 2) (kappa t) := by
    simpa only [real_inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℝ) v v)
  have hs_err : ∀ᵐ t ∂ν, ∀ n : ℕ,
      ∃ v : Lp (HKSpace (d + 1)) 2 (kappa t), ‖v‖ < δ n ∧
        (fun x => v x) =ᵐ[kappa t] (fun x => Z t x - U n (t, x)) := by
    filter_upwards [hsel] with t ht
    intro n
    obtain ⟨i, hi, hn⟩ := ht n
    refine ⟨z t - f t (e i), hn, ?_⟩
    filter_upwards [Lp.coeFn_sub (z t) (f t (e i)), (hZ t).coeFn_toLp, (hF t (e i)).coeFn_toLp] with x h1 h2 h3
    change (z t - f t (e i)) x = (z t) x - (f t (e i)) x at h1
    change (z t) x = Z t x at h2
    change (f t (e i)) x = F (e i) x at h3
    rw [h1, h2, h3, hi]
  have hδ_lim : Filter.Tendsto δ Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : ∀ᵐ t ∂ν, ∀ᵐ x ∂kappa t,
      Filter.Tendsto (fun n => U n (t, x)) Filter.atTop (nhds (Z t x)) := by
    filter_upwards [hs_err] with t ht
    let S (n : ℕ) : Set (HKSpace d) := {x | δ n ≤ ‖Z t x - U n (t, x)‖ ^ 2}
    have hS (n : ℕ) : kappa t (S n) ≤ ENNReal.ofReal (δ n) := by
      obtain ⟨v, hv, hva⟩ := ht n
      let J (x : HKSpace d) := ENNReal.ofReal (‖v x‖ ^ 2)
      let b := ENNReal.ofReal (δ n)
      have hJ : AEMeasurable J (kappa t) := (hsqi t v).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      have hIncl : kappa t (S n) ≤ kappa t {x | b ≤ J x} := by
        apply measure_mono_ae
        filter_upwards [hva] with x hx
        intro hxS
        change b ≤ J x
        exact ENNReal.ofReal_le_ofReal (by simpa only [hx] using hxS)
      apply (ENNReal.mul_le_mul_left (a := b) (ENNReal.ofReal_pos.mpr (hδ n)).ne' ENNReal.ofReal_ne_top).mp
      calc
        b * kappa t (S n) ≤ b * kappa t {x | b ≤ J x} := mul_le_mul_left' hIncl b
        _ ≤ ∫⁻ x, J x ∂(kappa t) := mul_meas_ge_le_lintegral₀ hJ b
        _ = ENNReal.ofReal (‖v‖ ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hsqi t v) (Filter.Eventually.of_forall fun x => sq_nonneg ‖v x‖), hsq]
        _ ≤ b * b := by
          unfold b
          rw [← ENNReal.ofReal_mul (hδ n).le]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sub_nonneg.mpr hv.le) (add_nonneg (hδ n).le (norm_nonneg v))])
    have hsum : (∑' n, kappa t (S n)) ≠ ⊤ := by
      apply ne_of_lt
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hS) ?_
      simp only [δ, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact tsum_geometric_lt_top.mpr (by norm_num)
    filter_upwards [ae_eventually_notMem hsum] with x hx
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hδev : ∀ᶠ n in Filter.atTop, δ n < ε ^ 2 :=
      hδ_lim.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hx.and hδev)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    have hh : ‖Z t x - U n (t, x)‖ ^ 2 < δ n := lt_of_not_ge h1
    rw [dist_comm, dist_eq_norm]
    by_contra! hge
    nlinarith [mul_nonneg (sub_nonneg.mpr hge) (add_nonneg (norm_nonneg (Z t x - U n (t, x))) hε.le)]
  let L : Set (T × HKSpace d) :=
    ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {p | dist (U n p) (U N p) < δ k}
  have hL_meas : MeasurableSet L := by
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        measurableSet_lt ((hU n).dist (hU N)) measurable_const
  have hL (p : T × HKSpace d) : p ∈ L ↔ CauchySeq (fun n => U n p) := by
    rw [Metric.cauchySeq_iff']
    simp only [L, Set.mem_iInter, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro hp ε hε
      have he : ∀ᶠ k in Filter.atTop, δ k < ε := hδ_lim.eventually (gt_mem_nhds hε)
      obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp he
      obtain ⟨N, hN⟩ := hp k
      exact ⟨N, fun n hn => (hN n hn).trans (hk k le_rfl)⟩
    · intro hp k
      exact hp (δ k) (hδ k)
  let V (n : ℕ) : T × HKSpace d → HKSpace (d + 1) := L.piecewise (U n) (fun _ => 0)
  have hV_meas (n : ℕ) : Measurable (V n) := (hU n).piecewise hL_meas measurable_const
  have hVlim (p : T × HKSpace d) : ∃ w, Filter.Tendsto (fun n => V n p) Filter.atTop (nhds w) := by
    by_cases hp : p ∈ L
    · obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete ((hL p).mp hp)
      exact ⟨w, by simpa only [V, Set.piecewise_eq_of_mem L _ _ hp] using hw⟩
    · exact ⟨0, by simpa only [V, Set.piecewise_eq_of_notMem L _ _ hp] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : HKSpace (d + 1))) Filter.atTop (nhds 0))⟩
  choose H hH using hVlim
  refine ⟨H, measurable_of_tendsto_metrizable hV_meas (tendsto_pi_nhds.mpr hH), ?_⟩
  filter_upwards [hlim] with t ht
  filter_upwards [ht] with x hx
  have hp : (t, x) ∈ L := (hL _).mpr hx.cauchySeq
  have hv : Filter.Tendsto (fun n => V n (t, x)) Filter.atTop (nhds (Z t x)) := by
    simpa only [V, Set.piecewise_eq_of_mem L _ _ hp] using hx
  exact tendsto_nhds_unique (hH (t, x)) hv
  /- @proof-region region.target-node.session.ccd53b29f4563355 end -/

end

end Statlib.Imported

