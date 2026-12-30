import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_1844044242_818eca96_ffa9a002
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_fe2ce415812646b8b395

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
theorem first_order_dqm_749ae9aa : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta) (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x : X ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (P theta0 : Measure X))
    (hdqm : DQM mu density Theta theta0 score)
    (hFisher : (fisher (P theta0 : Measure X) score).PosDef),
    let P0 : Measure X := (P theta0 : Measure X)
    (∫ x : X, score x ∂P0) = (0 : Vec p) ∧
      _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated.L1Regularity
        mu P0 density Theta theta0 score ∧
      (∀ h : Vec p, (∀ᵐ x : X ∂P0, Efficiency41.scoreEval score h x = 0) → h = 0) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ h : Vec p, c * ‖h‖ ≤ qZero P0 score h) := by
  /- @proof-region region.target-node.session.0407eb30cc632be7 begin -/
  classical
  intro X _ _ p Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2 hdqm hFisher
  dsimp only
  have hsInt : Integrable score (P theta0 : Measure X) := hscoreL2.integrable (by norm_num)
  have heval (h : Vec p) (x : X) : scoreEval score h x = inner ℝ h (score x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [scoreEval, dotProduct, mul_comm]
  have hevalMeas (h : Vec p) : Measurable (scoreEval score h) := by
    have heq : scoreEval score h = ((innerSL ℝ) h) ∘ score := by
      funext x
      exact heval h x
    rw [heq]
    exact ((innerSL ℝ) h).continuous.measurable.comp hscore
  have hevalLp (h : Vec p) : MemLp (scoreEval score h) 2 (P theta0 : Measure X) := by
    refine (hscoreL2.norm.const_mul ‖h‖).mono (hevalMeas h).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [heval, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact abs_real_inner_le_norm _ _
  have hevalInt (h : Vec p) : Integrable (scoreEval score h) (P theta0 : Measure X) :=
    (hevalLp h).integrable (by norm_num)
  have hrem := dqm_density_l1_remainder_818eca96 Theta theta0 hzero P mu density hdensity
    score hscore hscoreL2 hdqm
  have hweight (theta : Vec p) (htheta : theta ∈ Theta) (f : X → ℝ) :
      (∫ x, f x ∂(P theta : Measure X)) = ∫ x, f x * density theta x ∂mu := by
    rw [(hdensity theta htheta).2.2]
    change (∫ x, f x ∂mu.withDensity (fun x => ↑(density theta x).toNNReal)) = _
    rw [integral_withDensity_eq_integral_smul (hdensity theta htheta).1.real_toNNReal]
    apply integral_congr_ae
    filter_upwards [(hdensity theta htheta).2.1] with x hx
    rw [Real.toNNReal_of_nonneg hx]
    change density theta x * f x = f x * density theta x
    exact mul_comm _ _
  have hweightInt (theta : Vec p) (htheta : theta ∈ Theta) (f : X → ℝ)
      (hf : Integrable f (P theta : Measure X)) :
      Integrable (fun x => f x * density theta x) mu := by
    rw [(hdensity theta htheta).2.2] at hf
    have hh := (integrable_withDensity_iff (hdensity theta htheta).1.ennreal_ofReal
      (Filter.Eventually.of_forall fun x => by simp) (g := f)).mp hf
    refine hh.congr ?_
    filter_upwards [(hdensity theta htheta).2.1] with x hx
    rw [ENNReal.toReal_ofReal hx]
  have hdInt (theta : Vec p) (htheta : theta ∈ Theta) : Integrable (density theta) mu := by
    simpa only [one_mul] using hweightInt theta htheta (fun _ => 1) (integrable_const 1)
  have hdMass (theta : Vec p) (htheta : theta ∈ Theta) : ∫ x, density theta x ∂mu = 1 := by
    simpa [integral_const] using (hweight theta htheta (fun _ => 1)).symm
  have hbound (b : ℝ) (hb : 0 < b) :
      ∀ᶠ t in nhdsWithin (0 : Vec p) {t : Vec p | theta0 + t ∈ Theta},
        |∫ x, scoreEval score t x ∂(P theta0 : Measure X)| ≤ b * ‖t‖ := by
    filter_upwards [hrem b hb, self_mem_nhdsWithin (s := {t : Vec p | theta0 + t ∈ Theta})] with t ht hmem
    let R : X → ℝ := fun x => density (theta0 + t) x - density theta0 x - scoreEval score t x * density theta0 x
    have hi := hweightInt theta0 hzero (scoreEval score t) (hevalInt t)
    have hR : Integrable R mu := ((hdInt _ hmem).sub (hdInt _ hzero)).sub hi
    have heq : ∫ x, R x ∂mu = -(∫ x, scoreEval score t x ∂(P theta0 : Measure X)) := by
      dsimp only [R]
      calc
        _ = (∫ x, (density (theta0 + t) - density theta0) x ∂mu) -
              (∫ x, scoreEval score t x * density theta0 x ∂mu) :=
          integral_sub ((hdInt _ hmem).sub (hdInt _ hzero)) hi
        _ = _ := by
          have hsub : (∫ x, (density (theta0 + t) - density theta0) x ∂mu) = 0 := by
            calc
              _ = (∫ x, density (theta0 + t) x ∂mu) - (∫ x, density theta0 x ∂mu) :=
                integral_sub (hdInt _ hmem) (hdInt _ hzero)
              _ = 0 := by rw [hdMass _ hmem, hdMass _ hzero, sub_self]
          rw [hsub, ← hweight _ hzero (scoreEval score t), zero_sub]
    have hle := norm_integral_le_integral_norm (μ := mu) R
    rw [heq, norm_neg, Real.norm_eq_abs] at hle
    refine hle.trans ?_
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => norm_nonneg (R x))
      hR.norm.aestronglyMeasurable]
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (mul_nonneg hb.le (norm_nonneg t))] using
      ENNReal.toReal_mono (by simp : ENNReal.ofReal (b * ‖t‖) ≠ ⊤) ht
  have hcenter : (∫ x, score x ∂(P theta0 : Measure X)) = (0 : Vec p) := by
    let v : Vec p := ∫ x, score x ∂(P theta0 : Measure X)
    change v = 0
    by_contra hv
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hvs : 0 < inner ℝ v v := real_inner_self_pos.mpr hv
    have hdom : {t : Vec p | theta0 + t ∈ Theta} ∈ 𝓝 (0 : Vec p) := by
      apply IsOpen.mem_nhds (hopen.preimage (continuous_const.add continuous_id))
      simpa using hzero
    let b := inner ℝ v v / (2 * ‖v‖)
    have hb : 0 < b := div_pos hvs (by positivity)
    have hh := hbound b hb
    rw [nhdsWithin_eq_nhds.mpr hdom] at hh
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hh
    let a := r / (2 * ‖v‖)
    have ha : 0 < a := div_pos hr (by positivity)
    have han : a * ‖v‖ = r / 2 := by
      dsimp [a]
      field_simp
    have hmem : a • v ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha, han]
      linarith
    have hh' : |∫ x, scoreEval score (a • v) x ∂(P theta0 : Measure X)| ≤ b * ‖a • v‖ := hball hmem
    have hpair (t : Vec p) : (∫ x, scoreEval score t x ∂(P theta0 : Measure X)) = inner ℝ t v := by
      simp only [heval]
      exact ((innerSL ℝ) t).integral_comp_comm hsInt
    rw [hpair, inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hh'
    change |a * inner ℝ v v| ≤ b * (a * ‖v‖) at hh'
    rw [abs_of_pos (mul_pos ha hvs)] at hh'
    have hcancel : inner ℝ v v ≤ b * ‖v‖ :=
      (mul_le_mul_iff_right₀ ha).mp (by simpa only [mul_left_comm a b] using hh')
    have hbval : b * ‖v‖ = inner ℝ v v / 2 := by
      dsimp [b]
      field_simp
    rw [hbval] at hcancel
    linarith
  have hident (h : Vec p) (hz : ∀ᵐ x : X ∂(P theta0 : Measure X), scoreEval score h x = 0) : h = 0 := by
    by_contra hh
    have hlp (i : Fin p) : MemLp (fun x => score x i) 2 (P theta0 : Measure X) := by
      refine hscoreL2.mono (((PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) i).measurable.comp hscore).aestronglyMeasurable) ?_
      exact Filter.Eventually.of_forall fun x => PiLp.norm_apply_le (score x) i
    have hrow (i : Fin p) : (fisher (P theta0 : Measure X) score).mulVec h.ofLp i = 0 := by
      have hin (j : Fin p) : Integrable (fun x => (score x i * score x j) * h j) (P theta0 : Measure X) := by
        exact ((hlp i).integrable_mul (hlp j)).mul_const (h j)
      calc
        _ = ∑ j : Fin p, ∫ x, (score x i * score x j) * h j ∂(P theta0 : Measure X) := by
          simp [Matrix.mulVec, dotProduct, fisher, mul_comm, integral_const_mul]
        _ = ∫ x, ∑ j : Fin p, (score x i * score x j) * h j ∂(P theta0 : Measure X) :=
          (integral_finset_sum _ (fun j _ => hin j)).symm
        _ = ∫ x, score x i * scoreEval score h x ∂(P theta0 : Measure X) := by
          congr 1
          funext x
          simp only [scoreEval, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by
          calc
            _ = ∫ _ : X, (0 : ℝ) ∂(P theta0 : Measure X) := by
              apply integral_congr_ae
              filter_upwards [hz] with x hx
              rw [hx, mul_zero]
            _ = 0 := by simp
    have hnon : h.ofLp ≠ 0 := fun hz' => hh (WithLp.ofLp_injective 2 hz')
    have hp := hFisher.dotProduct_mulVec_pos hnon
    simp [dotProduct, hrow] at hp
  refine ⟨hcenter, ⟨hevalInt, hrem⟩, hident, ?_⟩
  let q : Vec p → ℝ := qZero (P theta0 : Measure X) score
  have hq_smul (a : ℝ) (h : Vec p) : q (a • h) = |a| * q h := by
    have hfun (x : X) : |scoreEval score (a • h) x| = |a| * |scoreEval score h x| := by
      simp only [heval, inner_smul_left]
      exact abs_mul a _
    simp only [q, qZero, hfun, integral_const_mul]
    ring
  have hq_nonneg (h : Vec p) : 0 ≤ q h :=
    mul_nonneg (by norm_num) (integral_nonneg fun x => abs_nonneg (scoreEval score h x))
  have hq_pos (h : Vec p) (hh : h ≠ 0) : 0 < q h := by
    by_contra! hn
    have hz : q h = 0 := le_antisymm hn (hq_nonneg h)
    have hi : (∫ x, |scoreEval score h x| ∂(P theta0 : Measure X)) = 0 := by
      change (1 / 2 : ℝ) * (∫ x, |scoreEval score h x| ∂(P theta0 : Measure X)) = 0 at hz
      linarith
    have hf := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => abs_nonneg (scoreEval score h x)) (hevalInt h).abs).mp hi
    apply hh (hident h ?_)
    filter_upwards [hf] with x hx
    exact abs_eq_zero.mp hx
  let M : ℝ := ∫ x, ‖score x‖ ∂(P theta0 : Measure X)
  have hM : 0 ≤ M := integral_nonneg fun x => norm_nonneg (score x)
  have hq_cont : Continuous q := by
    let K : NNReal := ⟨(1 / 2 : ℝ) * M, mul_nonneg (by norm_num) hM⟩
    apply LipschitzWith.continuous (K := K)
    rw [lipschitzWith_iff_dist_le_mul]
    intro h k
    rw [Real.dist_eq, dist_eq_norm]
    change |(1 / 2 : ℝ) * (∫ x, |scoreEval score h x| ∂(P theta0 : Measure X)) -
        (1 / 2 : ℝ) * (∫ x, |scoreEval score k x| ∂(P theta0 : Measure X))| ≤
      ((1 / 2 : ℝ) * M) * ‖h - k‖
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← integral_sub (hevalInt h).abs (hevalInt k).abs]
    have hi : |∫ x, |scoreEval score h x| - |scoreEval score k x| ∂(P theta0 : Measure X)| ≤ ‖h - k‖ * M := by
      calc
        _ ≤ ∫ x, ‖|scoreEval score h x| - |scoreEval score k x|‖ ∂(P theta0 : Measure X) := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (μ := (P theta0 : Measure X))
              (fun x => |scoreEval score h x| - |scoreEval score k x|))
        _ ≤ ∫ x, ‖h - k‖ * ‖score x‖ ∂(P theta0 : Measure X) := by
          refine integral_mono_ae ((hevalInt h).abs.sub (hevalInt k).abs).norm
            (hsInt.norm.const_mul ‖h - k‖) (Filter.Eventually.of_forall fun x => ?_)
          change ‖|scoreEval score h x| - |scoreEval score k x|‖ ≤ ‖h - k‖ * ‖score x‖
          rw [Real.norm_eq_abs]
          refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
          simpa only [heval, inner_sub_left] using abs_real_inner_le_norm (h - k) (score x)
        _ = _ := integral_const_mul _ _
    linarith [mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  let S := Metric.sphere (0 : Vec p) 1
  have hnormalize (h : Vec p) (hh : h ≠ 0) : ‖h‖⁻¹ • h ∈ S := by
    have hp := norm_pos_iff.mpr hh
    change ‖h‖⁻¹ • h ∈ Metric.sphere (0 : Vec p) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  by_cases hS : S.Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Vec p) 1).exists_isMinOn hS hq_cont.continuousOn
    have hu0 : u ≠ 0 := by
      intro huz
      subst u
      simp at hu
    refine ⟨q u, hq_pos u hu0, fun h => ?_⟩
    change q u * ‖h‖ ≤ q h
    by_cases hh : h = 0
    · simpa [hh] using hq_nonneg h
    have hp := norm_pos_iff.mpr hh
    have hle : q u ≤ q (‖h‖⁻¹ • h) := hmin (hnormalize h hh)
    have heq : ‖h‖ • (‖h‖⁻¹ • h) = h := by
      rw [smul_smul, mul_comm ‖h‖, inv_mul_cancel₀ hp.ne', one_smul]
    calc
      q u * ‖h‖ ≤ q (‖h‖⁻¹ • h) * ‖h‖ := mul_le_mul_of_nonneg_right hle hp.le
      _ = q (‖h‖ • (‖h‖⁻¹ • h)) := by
        rw [hq_smul ‖h‖ (‖h‖⁻¹ • h), abs_of_pos hp, mul_comm]
      _ = q h := congrArg q heq
  · refine ⟨1, by norm_num, fun h => ?_⟩
    have hh : h = 0 := by
      by_contra hh
      exact hS ⟨_, hnormalize h hh⟩
    simpa [hh] using hq_nonneg h
  /- @proof-region region.target-node.session.0407eb30cc632be7 end -/

end Statlib.Imported

