import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_3348293630_8d7c2a47_c71e4dd8
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_493319575_15858247_2dca9955
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41
open Efficiency41

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41

set_option autoImplicit false in
theorem sampling_window_lower_9a4cb239 : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p m : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta) (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (P theta0 : Measure X))
    (hdqm : DQM mu density Theta theta0 score)
    (hFisher : (fisher (P theta0 : Measure X) score).PosDef)
    (psi : Vec p → Vec m) (J : Vec p →L[ℝ] Vec m)
    (hJ : HasFDerivWithinAt psi J Theta theta0)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (epsilon delta : ℕ → ℝ)
    (hprivacy : ∀ n : ℕ, 0 < n → 0 ≤ epsilon n ∧ delta n ∈ Set.Ico (0 : ℝ) 1)
    (hlambdaLimit : Tendsto (lambdaSeq epsilon delta) atTop (𝓝 (⊤ : ℝ≥0∞)))
    (R : ℕ → ℝ)
    (hR : AdmissibleWindow Theta theta0 (qZero (P theta0 : Measure X) score)
      (sigma epsilon delta) R),
    let P0 : Measure X := (P theta0 : Measure X)
    let A := derivativeMatrix J
    let scale : ℕ → ℝ := sigma epsilon delta
    let q : Vec p → ℝ := qZero P0 score
    ENNReal.ofReal (Matrix.trace (W * A * (fisher P0 score)⁻¹ * A.transpose)) ≤
      Filter.liminf (fun n : ℕ => ENNReal.ofReal ((scale n ^ 2)⁻¹) *
        Efficiency41.minimaxRisk P psi W n (epsilon n) (delta n)
          (neighborhood theta0 q (scale n) (R n))) atTop := by
  /- @proof-region region.target-node.session.7b2a9e135bc7f141 begin -/
  classical
  intro X _ _ p m Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2
    hdqm hFisher psi J hJ W hW epsilon delta hprivacy hlambdaLimit R hR
  dsimp only
  let P0 : Measure X := (P theta0 : Measure X)
  let A := derivativeMatrix J
  let scale := sigma epsilon delta
  let q := qZero P0 score
  let U := fun n : ℕ => neighborhood theta0 q (scale n) (R n)
  let b := fun n : ℕ => Efficiency41.minimaxRisk P psi W n (epsilon n) (delta n) (U n)
  let a := fun n : ℕ => ENNReal.ofReal ((scale n ^ 2)⁻¹) * b n
  change ENNReal.ofReal (Matrix.trace (W * A * (fisher P0 score)⁻¹ * A.transpose)) ≤
    Filter.liminf a atTop
  have hscaleSq (n : ℕ) : scale n ^ 2 = (n : ℝ)⁻¹ + ((tau epsilon delta n) ^ 2)⁻¹ := by
    exact Real.sq_sqrt (by positivity)
  have hscalePos (n : ℕ) (hn : 0 < n) : 0 < scale n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact Real.sqrt_pos.2 (by positivity)
  have hqnonneg (v : Vec p) : 0 ≤ q v := by
    unfold q qZero
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)
  have hqsmul (c : ℝ) (hc : 0 ≤ c) (v : Vec p) : q (c • v) = c * q v := by
    have he (x : X) : scoreEval score (c • v) x = c * scoreEval score v x := by
      simp only [scoreEval, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    unfold q qZero
    simp_rw [he, abs_mul, abs_of_nonneg hc, integral_const_mul]
    ring
  have hwindow (F : Finset (Vec p)) : ∀ᶠ n : ℕ in atTop,
      ∀ v ∈ F, theta0 + (Real.sqrt (n : ℝ))⁻¹ • v ∈ U n := by
    have hbound : ∀ᶠ n : ℕ in atTop, ∀ v ∈ F, q v ≤ R n := by
      induction F using Finset.induction_on with
      | empty => simp
      | @insert v F hv ih =>
        have hhead : ∀ᶠ n : ℕ in atTop, q v ≤ R n :=
          (tendsto_atTop.1 hR.1) (q v)
        filter_upwards [hhead, ih] with n hn hnF w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact hn
        · exact hnF _ hw
    filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with n hnF hn v hv
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs := hscalePos n hn
    have hr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
    have hprod : 1 ≤ Real.sqrt (n : ℝ) * scale n := by
      have hsq : 1 ≤ (Real.sqrt (n : ℝ) * scale n)^2 := by
        rw [mul_pow, Real.sq_sqrt hn'.le, hscaleSq, mul_add, mul_inv_cancel₀ hn'.ne']
        have : 0 ≤ (n : ℝ) * ((tau epsilon delta n)^2)⁻¹ := by positivity
        linarith
      nlinarith [mul_pos hr hs]
    let c := (Real.sqrt (n : ℝ) * scale n)⁻¹
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hc' : c ≤ 1 := by
      dsimp [c]
      exact (inv_le_one₀ (mul_pos hr hs)).2 hprod
    refine ⟨c • v, ?_, ?_⟩
    · change q (c • v) ≤ R n
      rw [hqsmul c hc]
      exact (mul_le_of_le_one_left (hqnonneg v) hc').trans (hnF v hv)
    · change theta0 + scale n • (c • v) = _
      rw [smul_smul]
      have : scale n * c = (Real.sqrt (n : ℝ))⁻¹ := by
        dsimp [c]
        field_simp [hr.ne', hs.ne']
      rw [this]
  let err := fun n : ℕ => ENNReal.ofReal (((n : ℝ)^2)⁻¹)
  have hchoose (n : ℕ) (hn : 0 < n) :
      ∃ K : {K : Kernel (Fin n → X) (Vec m) // Private (epsilon n) (delta n) K},
        (⨆ t : {t : Vec p // t ∈ U n}, risk P psi W K.val t.val) ≤ b n + err n := by
    by_cases hb : b n = ⊤
    · let μ₀ : Measure (Vec m) := Measure.dirac 0
      haveI : IsProbabilityMeasure μ₀ := by dsimp [μ₀]; infer_instance
      let K := Kernel.const (Fin n → X) μ₀
      have hK : Private (epsilon n) (delta n) K := by
        refine ⟨by dsimp [K]; infer_instance, ?_⟩
        intro x y B _ _
        simp only [K, Kernel.const_apply]
        have hx : 1 ≤ ENNReal.ofReal (Real.exp (epsilon n)) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by simpa using Real.exp_le_exp.mpr (hprivacy n hn).1)
        calc
          μ₀ B = 1 * μ₀ B := (one_mul _).symm
          _ ≤ ENNReal.ofReal (Real.exp (epsilon n)) * μ₀ B := mul_le_mul_left hx _
          _ ≤ _ := le_self_add
      exact ⟨⟨K, hK⟩, by simp [hb]⟩
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have he : err n ≠ 0 := (ENNReal.ofReal_pos.2 (show 0 < (((n : ℝ)^2)⁻¹) by positivity)).ne'
      have hb' : b n < b n + err n := ENNReal.lt_add_right hb he
      change (⨅ K : {K : Kernel (Fin n → X) (Vec m) // Private (epsilon n) (delta n) K},
        ⨆ t : {t : Vec p // t ∈ U n}, risk P psi W K.val t.val) < b n + err n at hb'
      obtain ⟨K, hK⟩ := iInf_lt_iff.mp hb'
      exact ⟨K, hK.le⟩
  have hTchoose (n : ℕ) : ∃ T : (Fin n → X) → Vec m, Measurable T ∧
      (0 < n → ∀ t ∈ U n, (∫⁻ x, loss W (T x) (psi t)
        ∂(Measure.pi (fun _ : Fin n => (P t : Measure X)))) ≤ b n + err n) := by
    by_cases hn : 0 < n
    · obtain ⟨K, hK⟩ := hchoose n hn
      obtain ⟨T, hT, hTr⟩ := quadratic_kernel_barycenter_15858247 W hW K.val K.property.1
      refine ⟨T, hT, fun _ t ht => ?_⟩
      calc
        _ ≤ risk P psi W K.val t := lintegral_mono (fun x => hTr x (psi t))
        _ ≤ _ := (le_iSup (fun t : {t : Vec p // t ∈ U n} => risk P psi W K.val t.val)
          ⟨t, ht⟩).trans hK
    · exact ⟨fun _ => 0, measurable_const, fun hn' => (hn hn').elim⟩
  choose T hT hTr using hTchoose
  let C := A * (fisher P0 score)⁻¹ * A.transpose
  have hC : C.PosSemidef := by
    simpa only [C, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hFisher.inv.posSemidef.mul_mul_conjTranspose_same A
  obtain ⟨G, hG, hGmom⟩ := matrix_gaussian_quadratic_moment_8d7c2a47 m C W hC hW
  let Q := fun z : Vec m => ∑ i : Fin m, z i * ∑ j : Fin m, W i j * z j
  have hQnn (z : Vec m) : 0 ≤ Q z := by
    simpa [Q, dotProduct, Matrix.mulVec] using hW.posSemidef.dotProduct_mulVec_nonneg (fun i => z i)
  let ell : Vec m → NNReal := fun z => ⟨Q z, hQnn z⟩
  have hQcont : Continuous Q := by
    unfold Q
    have hc (i : Fin m) : Continuous (fun z : Vec m => z i) := PiLp.continuous_apply 2 _ i
    fun_prop
  have hEll : Measurable ell := by
    have hc : Continuous ell := hQcont.subtype_mk _
    exact hc.measurable
  have hEllLoss (z y : Vec m) : (ell (z - y) : ℝ≥0∞) = loss W z y := by
    rw [← ENNReal.ofReal_eq_coe_nnreal (hQnn (z - y))]
    simp [Q, loss, PiLp.sub_apply]
  have hQsmul (c : ℝ) (z : Vec m) : Q (c • z) = c^2 * Q z := by
    unfold Q
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun j _ => by ring
  have hSym (c : NNReal) (z : Vec m) (hz : ell z ≤ c) : ell (-z) ≤ c := by
    change Q (-z) ≤ (c : ℝ)
    rw [← neg_one_smul ℝ z, hQsmul]
    simpa using (show Q z ≤ (c : ℝ) from hz)
  have hConv (c : NNReal) : Convex ℝ {z : Vec m | ell z ≤ c} := by
    intro x hx y hy s t hs ht hst
    change Q x ≤ (c : ℝ) at hx
    change Q y ≤ (c : ℝ) at hy
    change Q (s • x + t • y) ≤ (c : ℝ)
    have hid : Q (s • x + t • y) + s*t*Q (x-y) = s*Q x + t*Q y := by
      have hst' : t = 1 - s := by linarith
      rw [hst']
      unfold Q
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun j _ => by ring
    have hn : 0 ≤ s*t*Q (x-y) := mul_nonneg (mul_nonneg hs ht) (hQnn _)
    calc
      _ ≤ s * Q x + t * Q y := by linarith
      _ ≤ s * (c : ℝ) + t * (c : ℝ) := add_le_add (mul_le_mul_of_nonneg_left hx hs)
        (mul_le_mul_of_nonneg_left hy ht)
      _ = _ := by rw [← add_mul, hst, one_mul]
  have hInterior : theta0 ∈ interior Theta := by simpa [hopen.interior_eq] using hzero
  have hLAN := ext_classical_local_asymptotic_minimax_theorem_31_6515c10a
    Theta theta0 hInterior P mu density hdensity score hscoreL2 hdqm hFisher.isUnit
    psi J hJ T (fun n _ => hT n) ell hEll hConv hSym G hG
  have hMoment : (∫⁻ z, (ell z : ℝ≥0∞) ∂(G : Measure (Vec m))) =
      ENNReal.ofReal (Matrix.trace (W * A * (fisher P0 score)⁻¹ * A.transpose)) := by
    calc
      _ = ∫⁻ z, loss W z 0 ∂(G : Measure (Vec m)) := by
        congr 1
        funext z
        simpa only [sub_zero] using hEllLoss z 0
      _ = _ := by
        rw [hGmom]
        congr 2
        simp only [C, ← Matrix.mul_assoc]
  rw [hMoment] at hLAN
  have hEllScale (n : ℕ) (z y : Vec m) :
      (ell (Real.sqrt (n : ℝ) • (z - y)) : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) * loss W z y := by
    rw [← ENNReal.ofReal_eq_coe_nnreal (hQnn (Real.sqrt (n : ℝ) • (z - y))), hQsmul,
      Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by positivity), ← hEllLoss z y]
    rw [ENNReal.ofReal_eq_coe_nnreal (hQnn (z - y))]
  let d := fun n : ℕ => ENNReal.ofReal ((n : ℝ) * scale n ^ 2)
  let e := fun n : ℕ => ENNReal.ofReal ((n : ℝ)⁻¹)
  have hnorm (n : ℕ) (hn : 0 < n) :
      ENNReal.ofReal (n : ℝ) * (b n + err n) = d n * a n + e n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs := hscalePos n hn
    have hda : d n * ENNReal.ofReal ((scale n ^ 2)⁻¹) = ENNReal.ofReal (n : ℝ) := by
      dsimp [d]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [hs.ne']
    have he : ENNReal.ofReal (n : ℝ) * err n = e n := by
      dsimp [err, e]
      rw [← ENNReal.ofReal_mul hn'.le]
      congr 1
      field_simp [hn'.ne']
    rw [mul_add, he]
    change _ = d n * (ENNReal.ofReal ((scale n ^ 2)⁻¹) * b n) + e n
    rw [← mul_assoc, hda]
  let lam := fun n : ℕ => (n : ℝ) * gamma (epsilon n) (delta n)^2
  have hlam : Tendsto lam atTop atTop := by
    apply tendsto_atTop.2
    intro B
    have hev : ∀ᶠ n in atTop, ENNReal.ofReal B < lambdaSeq epsilon delta n :=
      Tendsto.eventually_const_lt (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top) hlambdaLimit
    filter_upwards [hev] with n hn
    have hc : ENNReal.ofReal B < ENNReal.ofReal (lam n) := hn
    exact (lt_of_not_ge fun h => hc.not_ge (ENNReal.ofReal_le_ofReal h)).le
  have hdr : Tendsto (fun n : ℕ => (n : ℝ) * scale n ^ 2) atTop (𝓝 (1 : ℝ)) := by
    have hi : Tendsto (fun n => (lam n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hlam
    have hbase : Tendsto (fun n => 1 + (lam n)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add hi)
    apply hbase.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have htau : tau epsilon delta n ^ 2 = (n : ℝ) * lam n := by
      simp only [tau, lam]
      ring
    change 1 + (lam n)⁻¹ = (n : ℝ) * scale n ^ 2
    rw [hscaleSq, mul_add, mul_inv_cancel₀ hn'.ne', htau]
    have hcancel (l : ℝ) : (n : ℝ) * ((n : ℝ) * l)⁻¹ = l⁻¹ := by
      rw [mul_inv_rev]
      calc
        _ = ((n : ℝ) * (n : ℝ)⁻¹) * l⁻¹ := by ring
        _ = _ := by rw [mul_inv_cancel₀ hn'.ne', one_mul]
    rw [hcancel]
  have her : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : liminf (fun n => d n * a n + e n) atTop ≤ liminf a atTop := by
    by_contra! hlt
    obtain ⟨u, hu, hu'⟩ := exists_between hlt
    have huf : u ≠ ⊤ := ne_top_of_lt hu'
    have hufr : ENNReal.ofReal u.toReal = u := ENNReal.ofReal_toReal huf
    have htt : Tendsto (fun n => d n * u + e n) atTop (𝓝 u) := by
      have hreal : Tendsto (fun n : ℕ => ((n : ℝ) * scale n ^ 2) * u.toReal + (n : ℝ)⁻¹)
          atTop (𝓝 u.toReal) := by
        simpa only [one_mul, add_zero] using ((hdr.mul tendsto_const_nhds).add her)
      have hconv := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
      rw [hufr] at hconv
      convert hconv using 1
      funext n
      change d n * u + e n = ENNReal.ofReal (((n : ℝ) * scale n ^ 2) * u.toReal + (n : ℝ)⁻¹)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), hufr]
    obtain ⟨v, hv, hv'⟩ := exists_between hu'
    have hgood : ∀ᶠ n in atTop, d n * u + e n < v := htt.eventually_lt_const hv
    have hfreq : ∃ᶠ n in atTop, a n < u := frequently_lt_of_liminf_lt (by isBoundedDefault) hu
    have hfreq' : ∃ᶠ n in atTop, d n * a n + e n ≤ v :=
      (hfreq.and_eventually hgood).mono fun n hn =>
        (add_le_add (mul_le_mul_right hn.1.le (d n)) (le_refl (e n))).trans hn.2.le
    exact (liminf_le_of_frequently_le hfreq').not_gt hv'
  refine hLAN.trans (iSup_le fun F => ?_)
  apply le_trans (liminf_le_liminf ?_) hlim
  filter_upwards [hwindow F.val, eventually_ge_atTop (1 : ℕ)] with n hnF hn
  apply iSup_le
  intro v
  dsimp only
  let t := theta0 + (Real.sqrt (n : ℝ))⁻¹ • v.val
  change (∫⁻ x, (ell (Real.sqrt (n : ℝ) • (T n x - psi t)) : ℝ≥0∞)
    ∂(Measure.pi (fun _ : Fin n => (P t : Measure X)))) ≤ d n * a n + e n
  simp_rw [hEllScale n]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hnorm n hn]
  exact mul_le_mul_right (hTr n hn t (hnF v.val v.property)) _
  /- @proof-region region.target-node.session.7b2a9e135bc7f141 end -/

end Statlib.Imported

