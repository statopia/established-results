import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base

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
theorem profile_count_bounded_loss_transfer_318537ad : ∀ {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (B : ℝ) (hB : 0 < B) (D : ℝ≥0∞) (hD : D < ⊤)
    (e : ℝ) (he : 0 < e),
    let wNorm : Vec m → ℝ := fun z =>
      Real.sqrt (∑ i : Fin m, z i * (∑ j : Fin m, W i j * z j))
    ∃ (clip : Vec m → Vec m) (r d A : ℝ),
      Measurable clip ∧ 0 < r ∧ 0 < d ∧ 0 ≤ A ∧
      (∀ z : Vec m, clip z =
        if wNorm z ≤ r then z else (r / wNorm z) • z) ∧
      ∀ {k : ℕ} (K : Kernel (CountSpace k) (Vec m)),
        profilePrivate kappa K →
        ∀ (b x : CountSpace k) (u w : Vec m),
          ‖u‖ ≤ B → ‖w - u‖ ≤ d →
          (∫⁻ z, Efficiency41.loss W z u ∂(K b)) ≤ D →
          (∫⁻ z, Efficiency41.loss W (clip z) w ∂(K x)) ≤
            D + ENNReal.ofReal e + ENNReal.ofReal A * ENNReal.ofReal (countDist x b) := by
  /- @proof-region region.target-node.session.685202f91dd8f48e begin -/
  intro m W hW kappa hkappa B hB D hD e he
  dsimp only
  classical
  obtain ⟨S, hS⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hW.posSemidef
  let T : Vec m →L[ℝ] Vec m := (Matrix.toEuclideanLin S).toContinuousLinearMap
  have hSq (z : Vec m) :
      (∑ i : Fin m, z i * (∑ j : Fin m, W i j * z j)) = ‖T z‖ ^ 2 := by
    have hmul : (T z).ofLp = S.mulVec z.ofLp := by
      change ((Matrix.toEuclideanLin S) z).ofLp = _
      exact Matrix.piLp_ofLp_toEuclideanLin S z
    have hvec : Matrix.vecMul z.ofLp S.conjTranspose = S.mulVec z.ofLp := by
      funext i
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      apply Finset.sum_congr rfl
      intro j _
      change z j * S i j = S i j * z j
      ring
    change dotProduct z.ofLp (W.mulVec z.ofLp) = _
    rw [hS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec,
      EuclideanSpace.norm_sq_eq, hmul]
    simp only [dotProduct, Real.norm_eq_abs, sq_abs, pow_two] <;>
      exact Finset.sum_congr rfl (fun i _ => by rw [← pow_two, ← pow_two, sq_abs])
  have hLoss (z u : Vec m) : loss W z u = ENNReal.ofReal (‖T (z - u)‖ ^ 2) := by
    exact congrArg ENNReal.ofReal (hSq (z - u))
  let L := ‖T‖ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let r := L * (B + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  let clip (z : Vec m) := if ‖T z‖ ≤ r then z else (r / ‖T z‖) • z
  have hc : Measurable clip := by
    exact (continuous_id.measurable).ite
      (measurableSet_le T.continuous.norm.measurable measurable_const)
      ((measurable_const.div T.continuous.norm.measurable).smul measurable_id)
  let d := min 1 (e / (8 * r * L))
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have htd (z : Vec m) : ‖T z‖ ≤ L * ‖z‖ :=
    (T.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _))
  have hclip (z : Vec m) : ‖T (clip z)‖ ≤ r := by
    by_cases hz : ‖T z‖ ≤ r
    · simpa only [clip, if_pos hz] using hz
    · have hp : 0 < ‖T z‖ := hr.trans (lt_of_not_ge hz)
      change ‖T (if ‖T z‖ ≤ r then z else (r / ‖T z‖) • z)‖ ≤ r
      rw [if_neg hz, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr.le hp.le), div_mul_cancel₀ _ hp.ne']
  have hRadial (z u : Vec m) (hu : ‖T u‖ ≤ r) :
      ‖T (clip z - u)‖ ^ 2 ≤ ‖T (z - u)‖ ^ 2 := by
    by_cases hz : ‖T z‖ ≤ r
    · simp only [clip, if_pos hz, le_refl]
    · have hp : 0 < ‖T z‖ := hr.trans (lt_of_not_ge hz)
      let a := r / ‖T z‖
      have ha : 0 ≤ a := div_nonneg hr.le hp.le
      have ha1 : a ≤ 1 := (div_le_iff₀ hp).2 (by simpa using (lt_of_not_ge hz).le)
      have har : a * ‖T z‖ = r := div_mul_cancel₀ _ hp.ne'
      have hi := (real_inner_le_norm (T z) (T u)).trans
        (mul_le_mul_of_nonneg_left hu hp.le)
      have hbr : 0 ≤ (1 + a) * ‖T z‖ ^ 2 - 2 * inner ℝ (T z) (T u) := by
        calc
          0 ≤ ‖T z‖ * (‖T z‖ - r) := mul_nonneg hp.le (sub_nonneg.mpr (lt_of_not_ge hz).le)
          _ = (1 + a) * ‖T z‖ ^ 2 - 2 * (‖T z‖ * r) := by rw [← har]; ring
          _ ≤ _ := by linarith
      have hprod := mul_nonneg (sub_nonneg.mpr ha1) hbr
      simp only [clip, if_neg hz, map_sub, map_smul]
      change ‖a • T z - T u‖ ^ 2 ≤ ‖T z - T u‖ ^ 2
      rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      linarith only [show ‖T z‖ ^ 2 - 2 * inner ℝ (T z) (T u) + ‖T u‖ ^ 2 -
          ((a * ‖T z‖) ^ 2 - 2 * (a * inner ℝ (T z) (T u)) + ‖T u‖ ^ 2) =
          (1 - a) * ((1 + a) * ‖T z‖ ^ 2 - 2 * inner ℝ (T z) (T u)) by ring, hprod]
  let U := (2 * r) ^ 2
  have hU : 0 ≤ U := sq_nonneg _
  have hBound (z v : Vec m) (hv : ‖T v‖ ≤ r) : ‖T (clip z - v)‖ ≤ 2 * r := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (by linarith [hclip z])
  have hBoundSq (z v : Vec m) (hv : ‖T v‖ ≤ r) : ‖T (clip z - v)‖ ^ 2 ≤ U := by
    dsimp [U]
    have h := hBound z v hv
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 * r + ‖T (clip z - v)‖ by positivity)]
  have hNearby (u w : Vec m) (hu : ‖u‖ ≤ B) (hw : ‖w - u‖ ≤ d) :
      ‖T u‖ ≤ r ∧ ‖T w‖ ≤ r := by
    have hwB : ‖w‖ ≤ B + 1 := by
      have hh := norm_le_norm_add_norm_sub u w
      rw [norm_sub_rev u w] at hh
      linarith
    exact ⟨(htd u).trans (mul_le_mul_of_nonneg_left (by linarith) hL.le),
      (htd w).trans (mul_le_mul_of_nonneg_left hwB hL.le)⟩
  have hStable (z u w : Vec m) (hu : ‖T u‖ ≤ r) (hw : ‖T w‖ ≤ r)
      (hdist : ‖w - u‖ ≤ d) : ‖T (clip z - w)‖ ^ 2 ≤ ‖T (clip z - u)‖ ^ 2 + e / 2 := by
    let a := ‖T (clip z - w)‖
    let b := ‖T (clip z - u)‖
    have hab : a - b ≤ L * d := calc
      a - b ≤ ‖T (clip z - w) - T (clip z - u)‖ := norm_sub_norm_le _ _
      _ = ‖T (w - u)‖ := by
        rw [← map_sub, show clip z - w - (clip z - u) = u - w by abel, map_sub,
          norm_sub_rev (T u) (T w), ← map_sub]
      _ ≤ L * d := (htd _).trans (mul_le_mul_of_nonneg_left hdist hL.le)
    have hsum : a + b ≤ 4 * r := by linarith [hBound z w hw, hBound z u hu]
    have hprod := mul_le_mul hab hsum (show 0 ≤ a + b by dsimp [a, b]; positivity)
      (mul_nonneg hL.le hd.le)
    have hsmall := (le_div_iff₀ (show 0 < 8 * r * L by positivity)).mp
      (min_le_right (1 : ℝ) (e / (8 * r * L)))
    change a ^ 2 ≤ b ^ 2 + e / 2
    nlinarith only [hprod, hsmall]
  let E (t : ℝ) := Real.exp (kappa * t)
  let F (t : ℝ) := (1 - kappa) * phi kappa t
  have hFcont : Continuous F := by
    by_cases hk : kappa = 0
    · simpa [F, phi, hk] using (continuous_id : Continuous (fun t : ℝ => t))
    · unfold F phi
      simp only [if_neg hk]
      fun_prop
  have hFnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ F t := by
    apply mul_nonneg (sub_nonneg.mpr hkappa.2)
    unfold phi
    split_ifs with hk
    · exact ht
    · have ht' : Real.exp 0 ≤ Real.exp (kappa * t) := Real.exp_le_exp.mpr (mul_nonneg hkappa.1 ht)
      rw [Real.exp_zero] at ht'
      exact div_nonneg (sub_nonneg.mpr ht') hkappa.1
  let G (t : ℝ) := E t * D.toReal + F t * U + e / 2
  have hGc : Continuous G := by
    have hEc : Continuous E := by unfold E; fun_prop
    exact ((hEc.mul continuous_const).add (hFcont.mul continuous_const)).add continuous_const
  have hG0 : G 0 < D.toReal + e := by
    by_cases hk : kappa = 0 <;> simp [G, E, F, phi, hk] <;> linarith
  obtain ⟨rho, hrho, hsmall⟩ := Metric.eventually_nhds_iff.mp
    (hGc.continuousAt.eventually_lt continuous_const.continuousAt hG0)
  let A := U / rho
  have hA : 0 ≤ A := div_nonneg hU hrho.le
  refine ⟨clip, r, d, A, hc, hr, hd, hA, ?_, ?_⟩
  · intro z
    rw [hSq, Real.sqrt_sq (norm_nonneg _)]
  intro k K hK b x u w hu hw hRisk
  letI : IsMarkovKernel K := hK.1
  obtain ⟨huT, hwT⟩ := hNearby u w hu hw
  let eta := countDist x b
  have heta : 0 ≤ eta := by unfold eta countDist; positivity
  let f (z : Vec m) := ‖T (clip z - u)‖ ^ 2
  have hf : Measurable f := (T.continuous.measurable.comp (hc.sub measurable_const)).norm.pow_const 2
  have hf0 (z : Vec m) : 0 ≤ f z := sq_nonneg _
  have hfU (z : Vec m) : f z ≤ U := hBoundSq z u huT
  have hb : (∫⁻ z, ENNReal.ofReal (f z) ∂(K b)) ≤ D := by
    refine le_trans (lintegral_mono fun z => ?_) hRisk
    rw [hLoss]
    exact ENNReal.ofReal_le_ofReal (hRadial z u huT)
  have hActualBound : (∫⁻ z, loss W (clip z) w ∂(K x)) ≤ ENNReal.ofReal U := by
    calc
      _ ≤ ∫⁻ _ : Vec m, ENNReal.ofReal U ∂(K x) := by
        apply lintegral_mono
        intro z
        change loss W (clip z) w ≤ ENNReal.ofReal U
        rw [hLoss]
        exact ENNReal.ofReal_le_ofReal (hBoundSq z w hwT)
      _ = _ := by simp
  by_cases hnear : eta < rho
  · have hx : (∫⁻ z, ENNReal.ofReal (f z) ∂(K x)) ≤
        ENNReal.ofReal (E eta) * D + ENNReal.ofReal (F eta) * ENNReal.ofReal U := by
      let tail (μ : Measure (Vec m)) (t : ℝ) := μ {z | t < f z}
      have hTail (μ : Measure (Vec m)) : Measurable (tail μ) := by
        apply Antitone.measurable
        intro s t hst
        exact measure_mono (fun _ hz => lt_of_le_of_lt hst hz)
      have hCut (μ : Measure (Vec m)) :
          (∫⁻ z, ENNReal.ofReal (f z) ∂μ) = ∫⁻ t in Set.Ioc 0 U, tail μ t := by
        rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hf0) hf.aemeasurable]
        have hs : MeasurableSet (Set.Ioc (0 : ℝ) U) := measurableSet_Ioc
        have hind : (∫⁻ t in Set.Ioi (0 : ℝ), tail μ t) =
            ∫⁻ t in Set.Ioi (0 : ℝ), (Set.Ioc 0 U).indicator (tail μ) t := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
          by_cases htU : t ≤ U
          · exact (Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) U from ⟨ht, htU⟩) (tail μ)).symm
          · rw [Set.indicator_of_notMem (show t ∉ Set.Ioc 0 U from fun h => htU h.2)]
            have hempty : {z | t < f z} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
              (fun z hz => htU ((le_of_lt (show t < f z from hz)).trans (hfU z)))
            simp [tail, hempty]
        calc
          _ = _ := hind
          _ = ∫⁻ t in Set.Ioc 0 U, tail μ t := by
            rw [lintegral_indicator hs, Measure.restrict_restrict hs,
              Set.inter_eq_left.mpr (show Set.Ioc (0 : ℝ) U ⊆ Set.Ioi 0 from fun _ ht => ht.1)]
      rw [hCut]
      calc
        _ ≤ ∫⁻ t in Set.Ioc 0 U,
            (ENNReal.ofReal (E eta) * tail (K b) t + ENNReal.ofReal (F eta)) := by
          apply lintegral_mono
          intro t
          exact hK.2 x b _ (measurableSet_lt measurable_const hf)
        _ = ENNReal.ofReal (E eta) * (∫⁻ z, ENNReal.ofReal (f z) ∂(K b)) +
            ENNReal.ofReal (F eta) * ENNReal.ofReal U := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (hTail (K b)),
            ← hCut, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
            Set.univ_inter, Real.volume_Ioc, sub_zero]
        _ ≤ _ := add_le_add (mul_le_mul_right hb _) le_rfl
    have hActual : (∫⁻ z, loss W (clip z) w ∂(K x)) ≤
        (∫⁻ z, ENNReal.ofReal (f z) ∂(K x)) + ENNReal.ofReal (e / 2) := by
      calc
        _ ≤ ∫⁻ z, (ENNReal.ofReal (f z) + ENNReal.ofReal (e / 2)) ∂(K x) := by
          apply lintegral_mono
          intro z
          change loss W (clip z) w ≤ ENNReal.ofReal (f z) + ENNReal.ofReal (e / 2)
          rw [hLoss, ← ENNReal.ofReal_add (hf0 z) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hStable z u w huT hwT hw)
        _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
    have hEtaDist : dist eta 0 < rho := by
      rwa [dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_nonneg heta]
    have hfin : ENNReal.ofReal D.toReal = D := ENNReal.ofReal_toReal hD.ne
    have hE : 0 ≤ E eta := (Real.exp_pos _).le
    have hF := hFnonneg eta heta
    have hsum : 0 ≤ E eta * D.toReal + F eta * U := by positivity
    calc
      _ ≤ (ENNReal.ofReal (E eta) * D + ENNReal.ofReal (F eta) * ENNReal.ofReal U) +
          ENNReal.ofReal (e / 2) := hActual.trans (add_le_add hx le_rfl)
      _ = ENNReal.ofReal (G eta) := by
        dsimp [G]
        rw [ENNReal.ofReal_add hsum (by positivity), ENNReal.ofReal_add (mul_nonneg hE (by positivity))
          (mul_nonneg hF hU), ENNReal.ofReal_mul hE, ENNReal.ofReal_mul hF, hfin]
      _ ≤ ENNReal.ofReal (D.toReal + e) := ENNReal.ofReal_le_ofReal (hsmall hEtaDist).le
      _ = D + ENNReal.ofReal e := by rw [ENNReal.ofReal_add (by positivity) he.le, hfin]
      _ ≤ _ := le_self_add
  · have hfar : rho ≤ eta := le_of_not_gt hnear
    have hAr : A * rho = U := div_mul_cancel₀ _ hrho.ne'
    calc
      _ ≤ ENNReal.ofReal U := hActualBound
      _ ≤ ENNReal.ofReal (A * eta) := ENNReal.ofReal_le_ofReal
        (hAr ▸ mul_le_mul_of_nonneg_left hfar hA)
      _ = ENNReal.ofReal A * ENNReal.ofReal eta := ENNReal.ofReal_mul hA
      _ ≤ _ := le_add_self
  /- @proof-region region.target-node.session.685202f91dd8f48e end -/

end Statlib.Imported

