import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_3916497143_87dc5d59_e9c296ee

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem noiseless_scalar_cluster_3af57da3 : ∀ (delta eps lam : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps)
    (hEpsLt : eps < 1) (hLam : 0 < lam)
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior)
    (noise alpha tau : ℕ → ℝ)
    (hNoise : ∀ k : ℕ, 0 < noise k ∧ noise k ≤ 1)
    (hNoiseZero : Tendsto noise atTop (𝓝 (0 : ℝ)))
    (hPositive : ∀ k : ℕ, 0 < alpha k ∧ 0 < tau k)
    (hState :
      let joint := prior.prod (gaussianReal 0 1)
      let eta (x theta : ℝ) : ℝ := Real.sign x * max (|x| - theta) 0
      let A (a t : ℝ) : ℝ := joint.real {x : ℝ × ℝ | a * t < |x.1 + t * x.2|}
      ∀ k : ℕ,
        (tau k) ^ 2 = (noise k) ^ 2 + delta⁻¹ *
          (∫ x : ℝ × ℝ, (eta (x.1 + tau k * x.2) (alpha k * tau k) - x.1) ^ 2 ∂joint) ∧
        lam = alpha k * tau k * (1 - A (alpha k) (tau k) / delta)),
    let F (a : ℝ) : ℝ := 2 * (1 - eps) * lassoPhi (-a)
    let D (a t : ℝ) : ℝ :=
      (prior.prod (gaussianReal 0 1)).real {x : ℝ × ℝ | x.1 ≠ 0 ∧ a * t < |x.1 + t * x.2|}
    ∃ (j : ℕ → ℕ) (a t : ℝ),
      StrictMono j ∧ 0 < a ∧ 0 < t ∧
      Tendsto (fun k : ℕ => (alpha (j k), tau (j k))) atTop (𝓝 (a, t)) ∧
      Tendsto (fun k : ℕ => F (alpha (j k))) atTop (𝓝 (F a)) ∧
      Tendsto (fun k : ℕ => D (alpha (j k)) (tau (j k))) atTop (𝓝 (D a t)) ∧
      0 < F a + D a t ∧ F a + D a t < delta := by
  /- @proof-region region.target-node.session.eb4c19ef4e013c5a begin -/
  intro delta eps lam hDelta hEpsPos hEpsLt hLam prior hPrior noise alpha tau
    hNoise hNoiseZero hPositive hState
  letI : IsProbabilityMeasure prior := hPrior.1
  let joint := prior.prod (gaussianReal 0 1)
  let eta (x theta : ℝ) : ℝ := Real.sign x * max (|x| - theta) 0
  let A (a t : ℝ) : ℝ := joint.real {x : ℝ × ℝ | a * t < |x.1 + t * x.2|}
  let F (a : ℝ) : ℝ := 2 * (1 - eps) * lassoPhi (-a)
  let D (a t : ℝ) : ℝ := joint.real {x : ℝ × ℝ | x.1 ≠ 0 ∧ a * t < |x.1 + t * x.2|}
  change ∃ (j : ℕ → ℕ) (a t : ℝ), StrictMono j ∧ 0 < a ∧ 0 < t ∧
    Tendsto (fun k => (alpha (j k), tau (j k))) atTop (𝓝 (a, t)) ∧
    Tendsto (fun k => F (alpha (j k))) atTop (𝓝 (F a)) ∧
    Tendsto (fun k => D (alpha (j k)) (tau (j k))) atTop (𝓝 (D a t)) ∧
    0 < F a + D a t ∧ F a + D a t < delta
  change ∀ k, (tau k) ^ 2 = (noise k) ^ 2 + delta⁻¹ *
    (∫ x : ℝ × ℝ, (eta (x.1 + tau k * x.2) (alpha k * tau k) - x.1) ^ 2 ∂joint) ∧
    lam = alpha k * tau k * (1 - A (alpha k) (tau k) / delta) at hState
  have hTheta (k : ℕ) : lam ≤ alpha k * tau k := by
    have hAn : 0 ≤ A (alpha k) (tau k) := ENNReal.toReal_nonneg
    rw [(hState k).2]
    exact mul_le_of_le_one_right (mul_nonneg (hPositive k).1.le (hPositive k).2.le)
      (sub_le_self _ (div_nonneg hAn hDelta.le))
  have hSelLt (k : ℕ) : A (alpha k) (tau k) < delta := by
    have hprod : 0 < alpha k * tau k := mul_pos (hPositive k).1 (hPositive k).2
    have h : 0 < alpha k * tau k * (1 - A (alpha k) (tau k) / delta) :=
      (hState k).2 ▸ hLam
    have hfac : 0 < 1 - A (alpha k) (tau k) / delta := pos_of_mul_pos_right h hprod.le
    apply (div_lt_one hDelta).mp
    linarith
  let C (c y : ℝ) : ℝ := min c (max (-c) y)
  have hCeq (c y : ℝ) (hc : 0 ≤ c) : eta y c = y - C c y := by
    rcases lt_trichotomy y 0 with hy | hy | hy
    · rw [show eta y c = Real.sign y * max (|y| - c) 0 by rfl,
        Real.sign_of_neg hy, abs_of_neg hy]
      unfold C
      by_cases h : y ≤ -c
      · rw [max_eq_left h, min_eq_right (by linarith : -c ≤ c),
          max_eq_left (by linarith : 0 ≤ -y - c)]
        ring
      · rw [max_eq_right (by linarith : -c ≤ y), min_eq_right (by linarith : y ≤ c),
          max_eq_right (by linarith : -y - c ≤ 0)]
        ring
    · subst y
      simp [eta, C, max_eq_right (neg_nonpos.mpr hc), min_eq_right hc, Real.sign_zero]
    · rw [show eta y c = Real.sign y * max (|y| - c) 0 by rfl,
        Real.sign_of_pos hy, abs_of_pos hy]
      unfold C
      rw [max_eq_right (by linarith : -c ≤ y)]
      by_cases h : y ≤ c
      · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_left (by linarith : c ≤ y), max_eq_left (by linarith : 0 ≤ y - c)]
        ring
  have hCbound (c y : ℝ) (hc : 0 ≤ c) : |C c y| ≤ c := by
    apply abs_le.mpr
    exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have hCabs (c y : ℝ) (hc : 0 ≤ c) : |C c y| ≤ |y| := by
    apply abs_le.mpr
    have h := abs_nonneg y
    have hl := neg_abs_le y
    have hr := le_abs_self y
    exact ⟨le_min (by linarith) (hl.trans (le_max_right _ _)),
      (min_le_right _ _).trans (max_le (by linarith) hr)⟩
  have hCself (c y : ℝ) (h : |y| ≤ c) : C c y = y := by
    obtain ⟨hl, hr⟩ := abs_le.mp h
    simp only [C, max_eq_right hl, min_eq_right hr]
  have hChom (c y t : ℝ) (ht : 0 ≤ t) : C (c * t) (t * y) = t * C c y := by
    unfold C
    rw [mul_min_of_nonneg _ _ ht, mul_max_of_nonneg _ _ ht]
    congr 1 <;> ring_nf
  have hErr (a t : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (x : ℝ × ℝ) :
      eta (x.1 + t * x.2) (a * t) - x.1 = t * (x.2 - C a (x.2 + x.1 / t)) := by
    rw [hCeq _ _ (mul_nonneg ha ht.le)]
    have hx : x.1 + t * x.2 = t * (x.2 + x.1 / t) := by field_simp; ring
    calc
      x.1 + t * x.2 - C (a * t) (x.1 + t * x.2) - x.1 =
          t * x.2 - C (a * t) (x.1 + t * x.2) := by ring
      _ = t * (x.2 - C a (x.2 + x.1 / t)) := by rw [hx, hChom _ _ _ ht.le]; ring
  let γ := gaussianReal 0 1
  have hWInt : Integrable (fun w : ℝ => w ^ 2) γ := by
    exact (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal 2 1 (by simp)).integrable (by rfl)
  have hWMean : (∫ w : ℝ, w ^ 2 ∂γ) = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simpa [γ, integral_id_gaussianReal] using hv
  have hJointWInt : Integrable (fun x : ℝ × ℝ => x.2 ^ 2) joint := hWInt.comp_snd prior
  have hJointBInt : Integrable (fun x : ℝ × ℝ => x.1 ^ 2) joint := hPrior.2.1.comp_fst γ
  have hJointW : (∫ x : ℝ × ℝ, x.2 ^ 2 ∂joint) = 1 := by
    change (∫ x : ℝ × ℝ, (fun w : ℝ => w ^ 2) x.2 ∂prior.prod γ) = 1
    rw [integral_fun_snd (fun w : ℝ => w ^ 2), measureReal_univ_eq_one, hWMean]
    simp
  let R (a b : ℝ) (x : ℝ × ℝ) : ℝ := (x.2 - C a (x.2 + b * x.1)) ^ 2
  have hRCont (a b : ℝ) : Continuous (R a b) := by
    unfold R C
    fun_prop
  have hRbound (a b : ℝ) (ha : 0 ≤ a) (x : ℝ × ℝ) :
      ‖R a b x‖ ≤ 2 * x.2 ^ 2 + 2 * a ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ R a b x by unfold R; positivity)]
    have hc := hCbound a (x.2 + b * x.1) ha
    have hc' := abs_le.mp hc
    unfold R
    nlinarith [sq_nonneg (x.2 + C a (x.2 + b * x.1)), mul_nonneg
      (sub_nonneg.mpr hc'.2) (by linarith [hc'.1] : 0 ≤ a + C a (x.2 + b * x.1))]
  have hRInt (a b : ℝ) (ha : 0 ≤ a) : Integrable (R a b) joint := by
    have hdom : Integrable (fun x : ℝ × ℝ => 2 * x.2 ^ 2 + 2 * a ^ 2) joint :=
      (hJointWInt.const_mul 2).add (integrable_const _)
    exact hdom.mono' (hRCont a b).aestronglyMeasurable (Eventually.of_forall (hRbound a b ha))
  have hRisk (k : ℕ) :
      (∫ x, R (alpha k) (tau k)⁻¹ x ∂joint) =
        delta * (1 - (noise k / tau k) ^ 2) := by
    have ht := (hPositive k).2.ne'
    have hIntEq : (∫ x : ℝ × ℝ, (eta (x.1 + tau k * x.2) (alpha k * tau k) - x.1) ^ 2 ∂joint) =
        (tau k) ^ 2 * ∫ x, R (alpha k) (tau k)⁻¹ x ∂joint := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hErr _ _ (hPositive k).1.le (hPositive k).2]
      simp only [R, div_eq_mul_inv, mul_comm (x.1)]
      ring
    have hs := (hState k).1
    rw [hIntEq] at hs
    field_simp [ht, hDelta.ne'] at hs ⊢
    linarith
  have hCabsEq (c y : ℝ) (hc : 0 ≤ c) : |C c y| = min c |y| := by
    by_cases hp : c < y
    · have hy : 0 ≤ y := hc.trans hp.le
      simp [C, max_eq_right (by linarith : -c ≤ y), min_eq_left hp.le, abs_of_nonneg hc,
        abs_of_nonneg hy]
    · by_cases hn : y < -c
      · have hy : y ≤ 0 := by linarith
        simp [C, max_eq_left hn.le, min_eq_right (by linarith : -c ≤ c), abs_neg,
          abs_of_nonneg hc, abs_of_nonpos hy, min_eq_left (by linarith : c ≤ -y)]
      · have hy : |y| ≤ c := abs_le.mpr ⟨le_of_not_gt hn, le_of_not_gt hp⟩
        rw [hCself _ _ hy, min_eq_right hy]
  let M (x : ℝ × ℝ) : ℝ := (min lam |x.1|) ^ 2
  have hMInt : Integrable M joint := by
    apply (integrable_const (lam ^ 2)).mono'
    · exact (show Continuous M by unfold M; fun_prop).aestronglyMeasurable
    · filter_upwards [] with x
      change ‖(min lam |x.1|) ^ 2‖ ≤ lam ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [min_le_left lam |x.1|, show 0 ≤ min lam |x.1| from le_min hLam.le (abs_nonneg _),
        mul_nonneg (sub_nonneg.mpr (min_le_left lam |x.1|))
          (add_nonneg hLam.le (show 0 ≤ min lam |x.1| from le_min hLam.le (abs_nonneg _)))]
  have hMPos : 0 < ∫ x, M x ∂joint := by
    have hMn : 0 ≤ M := fun x => sq_nonneg (min lam |x.1|)
    apply (integral_pos_iff_support_of_nonneg hMn hMInt).2
    have hs : Function.support M = {b : ℝ | b ≠ 0} ×ˢ (Set.univ : Set ℝ) := by
      ext x
      change (min lam |x.1|) ^ 2 ≠ 0 ↔ x.1 ≠ 0 ∧ x.2 ∈ (Set.univ : Set ℝ)
      constructor
      · intro h
        refine ⟨fun h0 => h ?_, Set.mem_univ _⟩
        simp [h0, min_eq_right hLam.le]
      · rintro ⟨h, _⟩
        exact (pow_pos (lt_min hLam (abs_pos.mpr h)) _).ne'
    rw [hs]
    change 0 < (prior.prod γ) ({b : ℝ | b ≠ 0} ×ˢ (Set.univ : Set ℝ))
    rw [Measure.prod_prod, measure_univ, mul_one, hPrior.2.2]
    exact ENNReal.ofReal_pos.mpr hEpsPos
  have hTlower : ∃ l : ℝ, 0 < l ∧ ∀ k : ℕ, l ≤ tau k := by
    let m := ∫ x, M x ∂joint
    have hm : 0 < m := hMPos
    refine ⟨Real.sqrt (m / (2 * delta + 8)), Real.sqrt_pos.2 (div_pos hm (by positivity)), ?_⟩
    intro k
    let a := alpha k
    let t := tau k
    have ha : 0 < a := (hPositive k).1
    have ht : 0 < t := (hPositive k).2
    have hh : lam ≤ a * t := hTheta k
    have hPT (x : ℝ × ℝ) : M x ≤ 2 * t ^ 2 * R a t⁻¹ x + 8 * t ^ 2 * x.2 ^ 2 := by
      let y := x.1 + t * x.2
      have hCy : |C (a * t) y| = min (a * t) |y| := hCabsEq _ _ (mul_pos ha ht).le
      have hb : |x.1| ≤ |y| + t * |x.2| := by
        have he : x.1 = y - t * x.2 := by dsimp [y]; ring
        calc
          |x.1| = |y - t * x.2| := congrArg abs he
          _ ≤ |y| + t * |x.2| := by simpa [abs_mul, abs_of_pos ht] using abs_sub y (t * x.2)
      have hmin : min lam |x.1| ≤ |C (a * t) y| + t * |x.2| := by
        rw [hCy, ← min_add_add_right]
        exact le_min ((min_le_left _ _).trans (by linarith [mul_nonneg ht.le (abs_nonneg x.2)]))
          ((min_le_right _ _).trans hb)
      have hscale : C (a * t) y = t * C a (x.2 + t⁻¹ * x.1) := by
        have he : y = t * (x.2 + t⁻¹ * x.1) := by dsimp [y]; field_simp; ring
        rw [he, hChom _ _ _ ht.le]
      let e := x.2 - C a (x.2 + t⁻¹ * x.1)
      have he : |C a (x.2 + t⁻¹ * x.1)| ≤ |x.2| + |e| := by
        simpa [e, show x.2 - (x.2 - C a (x.2 + t⁻¹ * x.1)) = C a (x.2 + t⁻¹ * x.1) by ring]
          using abs_sub x.2 e
      have hmle : min lam |x.1| ≤ t * |e| + 2 * t * |x.2| := by
        rw [hscale, abs_mul, abs_of_pos ht] at hmin
        linarith [mul_le_mul_of_nonneg_left he ht.le]
      have hm0 : 0 ≤ min lam |x.1| := le_min hLam.le (abs_nonneg _)
      have h1 := mul_nonneg (sub_nonneg.mpr hmle)
        (add_nonneg (by positivity : 0 ≤ t * |e| + 2 * t * |x.2|) hm0)
      have h2 := sq_nonneg (t * |e| - 2 * t * |x.2|)
      change (min lam |x.1|) ^ 2 ≤ 2 * t ^ 2 * e ^ 2 + 8 * t ^ 2 * x.2 ^ 2
      nlinarith only [h1, h2, sq_abs e, sq_abs x.2,
        congrArg (fun z : ℝ => 2 * t ^ 2 * z) (sq_abs e),
        congrArg (fun z : ℝ => 8 * t ^ 2 * z) (sq_abs x.2)]
    have hI1 := (hRInt a t⁻¹ ha.le).const_mul (2 * t ^ 2)
    have hI2 := hJointWInt.const_mul (8 * t ^ 2)
    have hi := integral_mono hMInt (hI1.add hI2) hPT
    change m ≤ ∫ x : ℝ × ℝ, (2 * t ^ 2 * R a t⁻¹ x + 8 * t ^ 2 * x.2 ^ 2) ∂joint at hi
    rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul, hJointW] at hi
    have hr : (∫ x, R a t⁻¹ x ∂joint) ≤ delta := by
      dsimp only [a, t]
      rw [hRisk]
      nlinarith [mul_nonneg hDelta.le (sq_nonneg (noise k / tau k))]
    have hf := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * t ^ 2 by positivity)
    have hmt : m / (2 * delta + 8) ≤ t ^ 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * delta + 8)).2
      linarith
    exact Real.sqrt_le_iff.2 ⟨ht.le, hmt⟩
  have hExtract (f : ℕ → ℝ) (hf : ¬ BddAbove (Set.range f)) :
      ∃ u : ℕ → ℕ, Tendsto (fun n => f (u n)) atTop atTop := by
    have hx (n : ℕ) : ∃ k : ℕ, (n : ℝ) < f k := by
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := not_bddAbove_iff.mp hf (n : ℝ)
      exact ⟨k, hk⟩
    choose u hu using hx
    exact ⟨u, tendsto_atTop_mono' atTop (Eventually.of_forall fun n => (hu n).le)
      tendsto_natCast_atTop_atTop⟩
  have hRiskLim (u : ℕ → ℕ) (hu : Tendsto (fun n => tau (u n)) atTop atTop) :
      Tendsto (fun n => ∫ x, R (alpha (u n)) (tau (u n))⁻¹ x ∂joint) atTop (𝓝 delta) := by
    have hv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hu
    have hn : Tendsto (fun n => noise (u n) / tau (u n)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      · exact fun n => div_nonneg (hNoise _).1.le (hPositive _).2.le
      · intro n
        simpa only [div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_right (hNoise (u n)).2 (inv_nonneg.mpr (hPositive _).2.le)
    have hh : Tendsto (fun n => delta * (1 - (noise (u n) / tau (u n)) ^ 2)) atTop (𝓝 delta) := by
      simpa using (tendsto_const_nhds (x := delta)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hn.pow 2))
    exact hh.congr' (Eventually.of_forall fun n => (hRisk (u n)).symm)
  have hRlim (a b : ℕ → ℝ) (a₀ b₀ : ℝ) (ha : Tendsto a atTop (𝓝 a₀))
      (hb : Tendsto b atTop (𝓝 b₀)) (han : ∀ n, 0 ≤ a n) :
      Tendsto (fun n => ∫ x, R (a n) (b n) x ∂joint) atTop (𝓝 (∫ x, R a₀ b₀ x ∂joint)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ × ℝ => 2 * x.2 ^ 2 + 2 * (|a₀| + 1) ^ 2)
    · exact Eventually.of_forall fun n => (hRCont _ _).aestronglyMeasurable
    · filter_upwards [(tendsto_order.mp ha).2 (|a₀| + 1) (by linarith [le_abs_self a₀])] with n hn
      exact Eventually.of_forall fun x => (hRbound _ _ (han n) x).trans (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hn.le) (add_nonneg (by positivity : 0 ≤ |a₀| + 1) (han n))])
    · exact (hJointWInt.const_mul 2).add (integrable_const _)
    · filter_upwards [] with x
      have hy : Tendsto (fun n => x.2 + b n * x.1) atTop (𝓝 (x.2 + b₀ * x.1)) :=
        tendsto_const_nhds.add (hb.mul tendsto_const_nhds)
      exact (tendsto_const_nhds.sub (ha.min (ha.neg.max hy))).pow 2
  have hRlimInf (a b : ℕ → ℝ) (ha : Tendsto a atTop atTop)
      (hb : Tendsto b atTop (𝓝 0)) :
      Tendsto (fun n => ∫ x, R (a n) (b n) x ∂joint) atTop (𝓝 0) := by
    have hb1 : ∀ᶠ n in atTop, |b n| < 1 := by
      simpa using (tendsto_order.mp hb.abs).2 1 (by norm_num)
    have hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂joint, ‖R (a n) (b n) x‖ ≤ 6 * x.2 ^ 2 + 4 * x.1 ^ 2 := by
      filter_upwards [ha.eventually_ge_atTop 0, hb1] with n hn hbn
      filter_upwards [] with x
      have hx : |x.2 + b n * x.1| ≤ |x.2| + |x.1| := by
        exact (abs_add_le _ _).trans (by rw [abs_mul]; linarith [mul_le_of_le_one_left (abs_nonneg x.1) hbn.le])
      have hc := (hCabs (a n) (x.2 + b n * x.1) hn).trans hx
      have hc2 := mul_nonneg (sub_nonneg.mpr hc) (add_nonneg (add_nonneg (abs_nonneg x.2) (abs_nonneg x.1)) (abs_nonneg (C (a n) (x.2 + b n * x.1))))
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ R (a n) (b n) x by unfold R; positivity)]
      unfold R
      nlinarith [hc2, sq_abs (C (a n) (x.2 + b n * x.1)), sq_abs x.2, sq_abs x.1,
        sq_nonneg (|x.2| - |x.1|), sq_nonneg (x.2 + C (a n) (x.2 + b n * x.1))]
    have hpt : ∀ᵐ x ∂joint, Tendsto (fun n => R (a n) (b n) x) atTop (𝓝 ((fun _ : ℝ × ℝ => (0 : ℝ)) x)) := by
      filter_upwards [] with x
      have hh : Tendsto (fun n => (-(b n * x.1)) ^ 2) atTop (𝓝 0) := by
        simpa using ((hb.mul (tendsto_const_nhds (x := x.1))).neg).pow 2
      apply hh.congr'
      filter_upwards [ha.eventually_ge_atTop (|x.2| + |x.1|), hb1] with n han hbn
      have hx : |x.2 + b n * x.1| ≤ |x.2| + |x.1| := by
        exact (abs_add_le _ _).trans (by rw [abs_mul]; linarith [mul_le_of_le_one_left (abs_nonneg x.1) hbn.le])
      simp only [R, hCself _ _ (hx.trans han)]
      ring
    have h := tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun n => (hRCont (a n) (b n)).aestronglyMeasurable)
      hbound ((hJointWInt.const_mul 6).add (hJointBInt.const_mul 4)) hpt
    simpa using h
  let S (a b : ℝ) : Set (ℝ × ℝ) := {x | a < |x.2 + b * x.1|}
  let N : Set (ℝ × ℝ) := {x | x.1 ≠ 0}
  have hSMeas (a b : ℝ) : MeasurableSet (S a b) := by
    unfold S
    exact measurableSet_lt measurable_const (by fun_prop)
  have hNMeas : MeasurableSet N := by
    unfold N
    exact (measurableSet_eq_fun measurable_fst measurable_const).compl
  have hSorig (a t : ℝ) (ht : 0 < t) :
      {x : ℝ × ℝ | a * t < |x.1 + t * x.2|} = S a t⁻¹ := by
    ext x
    have hx : x.1 + t * x.2 = t * (x.2 + t⁻¹ * x.1) := by field_simp; ring
    change a * t < |x.1 + t * x.2| ↔ a < |x.2 + t⁻¹ * x.1|
    rw [hx, abs_mul, abs_of_pos ht, mul_comm a]
    constructor <;> intro hh
    · by_contra! h
      exact (not_le_of_gt hh) (mul_le_mul_of_nonneg_left h ht.le)
    · exact mul_lt_mul_of_pos_left hh ht
  have hAeq (a t : ℝ) (ht : 0 < t) : A a t = joint.real (S a t⁻¹) := by
    unfold A
    rw [hSorig a t ht]
  have hDeq (a t : ℝ) (ht : 0 < t) : D a t = joint.real (N ∩ S a t⁻¹) := by
    unfold D
    congr 1
    ext x
    exact and_congr Iff.rfl (Set.ext_iff.mp (hSorig a t ht) x)
  letI : NoAtoms γ := noAtoms_gaussianReal (by norm_num)
  have hNoBoundary (a b : ℝ) : ∀ᵐ x ∂joint, |x.2 + b * x.1| ≠ a := by
    rw [ae_iff]
    simp only [not_ne_iff]
    change (prior.prod γ) {x : ℝ × ℝ | |x.2 + b * x.1| = a} = 0
    rw [Measure.measure_prod_null (measurableSet_eq_fun (by fun_prop) measurable_const)]
    filter_upwards [] with z
    apply measure_mono_null (t := {a - b * z} ∪ {-a - b * z}) _
      (measure_union_null (NoAtoms.measure_singleton _) (NoAtoms.measure_singleton _))
    intro w hw
    change |w + b * z| = a at hw
    by_cases h : 0 ≤ w + b * z
    · rw [abs_of_nonneg h] at hw
      exact Or.inl (show w = a - b * z by linarith)
    · rw [abs_of_neg (lt_of_not_ge h)] at hw
      exact Or.inr (show w = -a - b * z by linarith)
  have hIndLim (E : ℕ → Set (ℝ × ℝ)) (L : Set (ℝ × ℝ))
      (hE : ∀ n, MeasurableSet (E n)) (hL : MeasurableSet L)
      (hEL : ∀ᵐ x ∂joint, ∀ᶠ n in atTop, x ∈ E n ↔ x ∈ L) :
      Tendsto (fun n => joint.real (E n)) atTop (𝓝 (joint.real L)) := by
    have ht := tendsto_integral_of_dominated_convergence (μ := joint)
      (F := fun n => (E n).indicator (1 : ℝ × ℝ → ℝ)) (f := L.indicator (1 : ℝ × ℝ → ℝ))
      (fun _ => 1) (fun n => (measurable_const.indicator (hE n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun x => by
        by_cases h : x ∈ E n <;> simp [Set.indicator, h]) (by
        filter_upwards [hEL] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [hx] with n hn
        by_cases h : x ∈ L
        · simp [Set.indicator, h, hn.mpr h]
        · simp [Set.indicator, h, mt hn.mp h])
    simpa only [integral_indicator_one (hE _), integral_indicator_one hL] using ht
  have hSLim (T : Set (ℝ × ℝ)) (hT : MeasurableSet T) (a b : ℕ → ℝ) (a₀ b₀ : ℝ)
      (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
      Tendsto (fun n => joint.real (T ∩ S (a n) (b n))) atTop (𝓝 (joint.real (T ∩ S a₀ b₀))) := by
    apply hIndLim _ _ (fun n => hT.inter (hSMeas _ _)) (hT.inter (hSMeas _ _))
    filter_upwards [hNoBoundary a₀ b₀] with x hx
    have hv : Tendsto (fun n => |x.2 + b n * x.1|) atTop (𝓝 |x.2 + b₀ * x.1|) :=
      (tendsto_const_nhds.add (hb.mul tendsto_const_nhds)).abs
    rcases lt_or_gt_of_ne hx with hh | hh
    · filter_upwards [hv.eventually_lt ha hh] with n hn
      change (x ∈ T ∧ a n < |x.2 + b n * x.1|) ↔ (x ∈ T ∧ a₀ < |x.2 + b₀ * x.1|)
      simp [not_lt_of_ge hn.le, not_lt_of_ge hh.le]
    · filter_upwards [ha.eventually_lt hv hh] with n hn
      change (x ∈ T ∧ a n < |x.2 + b n * x.1|) ↔ (x ∈ T ∧ a₀ < |x.2 + b₀ * x.1|)
      simp [hn, hh]
  have hSInf (a b : ℕ → ℝ) (ha : Tendsto a atTop atTop) (bd : ℝ)
      (hb : ∀ n, |b n| ≤ bd) :
      Tendsto (fun n => joint.real (S (a n) (b n))) atTop (𝓝 0) := by
    have hh := hIndLim (fun n => S (a n) (b n)) ∅ (fun n => hSMeas _ _) MeasurableSet.empty (by
      filter_upwards [] with x
      filter_upwards [ha.eventually_ge_atTop (|x.2| + bd * |x.1|)] with n hn
      have hx : |x.2 + b n * x.1| ≤ |x.2| + bd * |x.1| :=
        (abs_add_le _ _).trans (by rw [abs_mul]; gcongr; exact hb n)
      change (a n < |x.2 + b n * x.1|) ↔ False
      exact iff_false_intro (not_lt_of_ge (hx.trans hn)))
    simpa using hh
  have hNormalInterval (L p q : ℝ) (hL : 0 ≤ L) (hp : -L ≤ p) (hq : q ≤ L) (hpq : p ≤ q) :
      gaussianPDFReal 0 1 L * (q - p) ≤ γ.real (Set.Icc p q) := by
    have hpdf : ∀ w ∈ Set.Icc p q, gaussianPDFReal 0 1 L ≤ gaussianPDFReal 0 1 w := by
      intro w hw
      obtain ⟨hl, hr⟩ := hw
      have h := mul_nonneg (sub_nonneg.mpr (hr.trans hq)) (by linarith [hp.trans hl] : 0 ≤ L + w)
      unfold gaussianPDFReal
      norm_num
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith only [h]
    have he : ENNReal.ofReal (gaussianPDFReal 0 1 L) * ENNReal.ofReal (q - p) ≤ γ (Set.Icc p q) := by
      change _ ≤ (gaussianReal 0 1) (Set.Icc p q)
      rw [gaussianReal_apply 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
      rw [← Real.volume_Icc, ← Measure.restrict_apply_univ, ← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Set.Icc p q) measurableSet_Icc] with w hw
      exact ENNReal.ofReal_le_ofReal (hpdf w hw)
    have hh := ENNReal.toReal_mono (measure_ne_top γ (Set.Icc p q)) he
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hpq),
      ENNReal.toReal_ofReal (gaussianPDFReal_pos 0 1 L (by norm_num)).le] using hh
  have hTailPos (a : ℝ) : 0 < γ.real {w : ℝ | a < |w|} := by
    let l := |a| + 1
    have hl : 0 < l := by dsimp [l]; positivity
    have hsub : Set.Icc l (l + 1) ⊆ {w : ℝ | a < |w|} := by
      intro w hw
      have h := hw.1
      change a < |w|
      have hal := le_abs_self a
      dsimp [l] at h
      linarith [le_abs_self w]
    have hb := hNormalInterval (l + 1) l (l + 1) (by positivity) (by linarith) le_rfl (by linarith)
    exact (mul_pos (gaussianPDFReal_pos 0 1 _ (by norm_num)) (by linarith : 0 < l + 1 - l)).trans_le
      (hb.trans (measureReal_mono hsub))
  have hAtom : prior.real ({0} : Set ℝ) = 1 - eps := by
    have hset : ({0} : Set ℝ) = {b : ℝ | b ≠ 0}ᶜ := by ext b; simp
    have hms : MeasurableSet {b : ℝ | b ≠ 0} := (measurableSet_eq_fun measurable_id measurable_const).compl
    rw [hset, measureReal_compl hms, probReal_univ]
    change 1 - (prior {b : ℝ | b ≠ 0}).toReal = _
    rw [hPrior.2.2, ENNReal.toReal_ofReal hEpsPos.le]
  have hSmall (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
      ((1 - eps) * (2 * gaussianPDFReal 0 1 1)) * a ≤ joint.real (S a b)ᶜ := by
    have hsub : ({0} : Set ℝ) ×ˢ Set.Icc (-a) a ⊆ (S a b)ᶜ := by
      rintro ⟨z,w⟩ ⟨hz, hw⟩
      change z = 0 at hz
      change ¬ a < |w + b * z|
      simpa [hz] using not_lt_of_ge (abs_le.mpr hw)
    have h := measureReal_mono (μ := joint) hsub
    change (prior.prod γ).real (({0} : Set ℝ) ×ˢ Set.Icc (-a) a) ≤ _ at h
    rw [measureReal_prod_prod, hAtom] at h
    have hw := hNormalInterval 1 (-a) a (by norm_num) (by linarith) ha1 (by linarith)
    have hh := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hEpsLt.le)
    linarith
  have hTailCDF (a : ℝ) (ha : 0 < a) : γ.real {w : ℝ | a < |w|} = 2 * lassoPhi (-a) := by
    have hsym : γ.real (Set.Ici a) = γ.real (Set.Iic (-a)) := by
      have hmap : Measure.map (fun x : ℝ => -x) γ = γ := by simpa [γ] using (gaussianReal_map_neg (μ := 0) (v := 1))
      have hh := Measure.map_apply (μ := γ) (show Measurable (fun x : ℝ => -x) by fun_prop)
        (s := Set.Iic (-a)) measurableSet_Iic
      rw [hmap] at hh
      have he : (fun x : ℝ => -x) ⁻¹' Set.Iic (-a) = Set.Ici a := by
        ext x
        change -x ≤ -a ↔ a ≤ x
        constructor <;> intro h <;> linarith
      rw [he] at hh
      exact congrArg ENNReal.toReal hh.symm
    have hremove (x : ℝ) (E : Set ℝ) (hx : x ∈ E) : γ.real (E \ {x}) = γ.real E := by
      rw [measureReal_diff (by simpa : ({x} : Set ℝ) ⊆ E) (measurableSet_singleton _)]
      simp [Measure.real, NoAtoms.measure_singleton]
    have hup : γ.real (Set.Ioi a) = γ.real (Set.Ici a) := by
      rw [← hremove a (Set.Ici a) (by simp)]
      congr 1
      ext x
      change a < x ↔ a ≤ x ∧ x ≠ a
      constructor
      · exact fun h => ⟨h.le, h.ne'⟩
      · rintro ⟨h, hh⟩
        exact lt_of_le_of_ne h (Ne.symm hh)
    have hlo : γ.real (Set.Iio (-a)) = γ.real (Set.Iic (-a)) := by
      rw [← hremove (-a) (Set.Iic (-a)) (by simp)]
      congr 1
      ext x
      change x < -a ↔ x ≤ -a ∧ x ≠ -a
      exact ⟨fun h => ⟨h.le, h.ne⟩, fun h => lt_of_le_of_ne h.1 h.2⟩
    have hsets : {w : ℝ | a < |w|} = Set.Ioi a ∪ Set.Iio (-a) := by
      ext w
      change a < |w| ↔ a < w ∨ w < -a
      by_cases hw : 0 ≤ w
      · rw [abs_of_nonneg hw]; constructor <;> intro h
        · exact Or.inl h
        · rcases h with h | h
          · exact h
          · linarith
      · have hw' := lt_of_not_ge hw
        rw [abs_of_neg hw']; constructor <;> intro h
        · exact Or.inr (by linarith)
        · rcases h with h | h <;> linarith
    have hd : Disjoint (Set.Ioi a) (Set.Iio (-a)) := by
      refine Set.disjoint_left.2 ?_
      intro w hw hww
      change a < w at hw
      change w < -a at hww
      linarith
    rw [hsets, measureReal_union hd measurableSet_Iio, hup, hlo, hsym]
    unfold lassoPhi
    change _ = 2 * cdf γ (-a)
    rw [cdf_eq_real]
    ring
  have hASum (a t : ℝ) (ha : 0 < a) (ht : 0 < t) : A a t = F a + D a t := by
    rw [hAeq a t ht, hDeq a t ht]
    have he := measureReal_inter_add_diff (μ := joint) (s := S a t⁻¹) hNMeas
    rw [Set.inter_comm (S a t⁻¹) N] at he
    have hs : S a t⁻¹ \ N = ({0} : Set ℝ) ×ˢ {w : ℝ | a < |w|} := by
      ext x
      change (a < |x.2 + t⁻¹ * x.1| ∧ ¬ x.1 ≠ 0) ↔ (x.1 = 0 ∧ a < |x.2|)
      constructor
      · rintro ⟨h, hn⟩
        have h0 := not_ne_iff.mp hn
        exact ⟨h0, by simpa [h0] using h⟩
      · rintro ⟨h0, h⟩
        exact ⟨by simpa [h0] using h, by simp [h0]⟩
    rw [hs] at he
    change _ + (prior.prod γ).real (({0} : Set ℝ) ×ˢ {w : ℝ | a < |w|}) = _ at he
    rw [measureReal_prod_prod, hAtom, hTailCDF a ha] at he
    unfold F
    linarith
  let Q (a b : ℝ) (x : ℝ × ℝ) : ℝ := x.2 * C a (x.2 + b * x.1)
  let V (a b : ℝ) (x : ℝ × ℝ) : ℝ := C a (x.2 + b * x.1) ^ 2
  have hVle (a b : ℝ) (ha : 0 ≤ a) (x : ℝ × ℝ) : V a b x ≤ a ^ 2 := by
    have hh := abs_le.mp (hCbound a (x.2 + b * x.1) ha)
    unfold V
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh.2) (by linarith [hh.1] : 0 ≤ a + C a (x.2 + b * x.1))]
  have hVint (a b : ℝ) (ha : 0 ≤ a) : Integrable (V a b) joint := by
    apply (integrable_const (a ^ 2)).mono'
    · exact (show Continuous (V a b) by unfold V C; fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ V a b x from sq_nonneg _)]
        exact hVle a b ha x
  have hQint (a b : ℝ) (ha : 0 ≤ a) : Integrable (Q a b) joint := by
    apply (hJointWInt.add (integrable_const (a ^ 2))).mono'
    · exact (show Continuous (Q a b) by unfold Q C; fun_prop).aestronglyMeasurable
    · filter_upwards [] with x
      have hc := hCbound a (x.2 + b * x.1) ha
      rw [Real.norm_eq_abs]
      unfold Q
      rw [abs_mul]
      have hh := mul_le_mul_of_nonneg_left hc (abs_nonneg x.2)
      change |x.2| * |C a (x.2 + b * x.1)| ≤ x.2 ^ 2 + a ^ 2
      nlinarith only [hh, sq_abs x.2, sq_nonneg (|x.2| - a), sq_nonneg (|x.2| + a)]
  have hCross (a b : ℝ) (ha : 0 < a) : (∫ x, Q a b x ∂joint) = joint.real (S a b)ᶜ := by
    let E := (S a b)ᶜ
    have hEm : MeasurableSet E := (hSMeas _ _).compl
    have hEI : Integrable (E.indicator (1 : ℝ × ℝ → ℝ)) joint :=
      (integrable_indicator_iff hEm).2 integrableOn_const
    change (∫ x, Q a b x ∂prior.prod γ) = (prior.prod γ).real E
    rw [← integral_indicator_one hEm, integral_prod _ (hQint a b ha.le), integral_prod _ hEI]
    apply integral_congr_ae
    filter_upwards [] with z
    change (∫ w, w * min a (max (-a) (w + b * z)) ∂γ) =
      ∫ w, E.indicator (1 : ℝ × ℝ → ℝ) (z, w) ∂γ
    rw [gaussian_clip_cross_moment_87dc5d59 (b * z) a ha]
    have hs : MeasurableSet {w : ℝ | |w + b * z| ≤ a} := by
      have hh : MeasurableSet {w : ℝ | a < |w + b * z|} := measurableSet_lt measurable_const (by fun_prop)
      simpa only [Set.compl_setOf, not_lt] using hh.compl
    rw [← integral_indicator_one hs]
    apply integral_congr_ae
    filter_upwards [] with w
    by_cases hh : |w + b * z| ≤ a
    · have hE : (z, w) ∈ E := not_lt_of_ge hh
      simp [Set.indicator, hh, hE]
    · have hE : (z, w) ∉ E := fun h => hh (le_of_not_gt h)
      simp [Set.indicator, hh, hE]
  have hRiskExpand (a b : ℝ) (ha : 0 < a) :
      (∫ x, R a b x ∂joint) = 1 - 2 * joint.real (S a b)ᶜ + ∫ x, V a b x ∂joint := by
    have hI := (hQint a b ha.le).const_mul 2
    have hJ := hVint a b ha.le
    calc
      (∫ x, R a b x ∂joint) = ∫ x : ℝ × ℝ, (x.2 ^ 2 - 2 * Q a b x + V a b x) ∂joint := by
        apply integral_congr_ae
        filter_upwards [] with x
        unfold R Q V
        ring
      _ = _ := by
        calc
          _ = (∫ x : ℝ × ℝ, x.2 ^ 2 - 2 * Q a b x ∂joint) + ∫ x, V a b x ∂joint :=
            integral_add (hJointWInt.sub hI) hJ
          _ = _ := by
            have he : (∫ x : ℝ × ℝ, x.2 ^ 2 - 2 * Q a b x ∂joint) =
                (∫ x : ℝ × ℝ, x.2 ^ 2 ∂joint) - ∫ x : ℝ × ℝ, 2 * Q a b x ∂joint :=
              integral_sub hJointWInt hI
            rw [he, integral_const_mul, hJointW, hCross a b ha]
  have hStrictRisk (a : ℝ) (ha : 0 < a) : (∫ x, R a 0 x ∂joint) < joint.real (S a 0) := by
    let G (x : ℝ × ℝ) : ℝ := x.2 ^ 2 - Q a 0 x - R a 0 x
    have hGint : Integrable G joint := (hJointWInt.sub (hQint _ _ ha.le)).sub (hRInt _ _ ha.le)
    have hG (x : ℝ × ℝ) : G x = a * max (|x.2| - a) 0 := by
      change x.2 ^ 2 - x.2 * C a (x.2 + 0 * x.1) - (x.2 - C a (x.2 + 0 * x.1)) ^ 2 = _
      simp only [zero_mul, add_zero]
      by_cases hp : a < x.2
      · rw [show C a x.2 = a by unfold C; rw [max_eq_right (by linarith), min_eq_left hp.le],
          abs_of_pos (lt_trans ha hp), max_eq_left (by linarith)]
        ring
      · by_cases hn : x.2 < -a
        · rw [show C a x.2 = -a by unfold C; rw [max_eq_left hn.le, min_eq_right (by linarith)],
            abs_of_neg (by linarith : x.2 < 0), max_eq_left (by linarith)]
          ring
        · have hx : |x.2| ≤ a := abs_le.mpr ⟨le_of_not_gt hn, le_of_not_gt hp⟩
          rw [hCself _ _ hx, max_eq_right (sub_nonpos.mpr hx)]
          ring
    have hGnonneg : 0 ≤ G := fun x => by rw [hG]; exact mul_nonneg ha.le (le_max_right _ _)
    have hGpos : 0 < ∫ x, G x ∂joint := by
      apply (integral_pos_iff_support_of_nonneg hGnonneg hGint).2
      have hGsup : Function.support G = (Set.univ : Set ℝ) ×ˢ {w : ℝ | a < |w|} := by
        ext x
        change G x ≠ 0 ↔ x.1 ∈ (Set.univ : Set ℝ) ∧ a < |x.2|
        rw [hG]
        by_cases h : a < |x.2|
        · simp [h, max_eq_left (sub_nonneg.mpr h.le), ha.ne', (sub_pos.mpr h).ne']
        · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
      rw [hGsup]
      change 0 < (prior.prod γ) ((Set.univ : Set ℝ) ×ˢ {w : ℝ | a < |w|})
      rw [Measure.prod_prod, measure_univ, one_mul]
      have hh := hTailPos a
      by_contra! hn
      have hz : γ {w : ℝ | a < |w|} = 0 := le_antisymm hn bot_le
      simpa [Measure.real, hz] using hh
    change 0 < ∫ x : ℝ × ℝ, (x.2 ^ 2 - Q a 0 x - R a 0 x) ∂joint at hGpos
    have h1 : (∫ x : ℝ × ℝ, (x.2 ^ 2 - Q a 0 x - R a 0 x) ∂joint) =
        (∫ x : ℝ × ℝ, (x.2 ^ 2 - Q a 0 x) ∂joint) - ∫ x, R a 0 x ∂joint :=
      integral_sub (hJointWInt.sub (hQint a 0 ha.le)) (hRInt a 0 ha.le)
    have h2 : (∫ x : ℝ × ℝ, (x.2 ^ 2 - Q a 0 x) ∂joint) =
        (∫ x : ℝ × ℝ, x.2 ^ 2 ∂joint) - ∫ x, Q a 0 x ∂joint :=
      integral_sub hJointWInt (hQint a 0 ha.le)
    rw [h1, h2, hJointW, hCross a 0 ha, measureReal_compl (hSMeas _ _), probReal_univ] at hGpos
    linarith
  have hTupper : BddAbove (Set.range tau) := by
    by_contra hbad
    obtain ⟨u, hu⟩ := hExtract tau hbad
    let f : ℕ → ℝ := fun n => alpha (u n)
    by_cases hf : BddAbove (Set.range f)
    · obtain ⟨L, hL⟩ := bddAbove_def.mp hf
      have hm (n : ℕ) : f n ∈ Set.Icc (0 : ℝ) L :=
        ⟨(hPositive (u n)).1.le, hL _ ⟨n, rfl⟩⟩
      obtain ⟨c, hc, j, hj, hjlim⟩ := (CompactIccSpace.isCompact_Icc (a := (0 : ℝ)) (b := L)).tendsto_subseq hm
      let v : ℕ → ℕ := u ∘ j
      have ht : Tendsto (fun n => tau (v n)) atTop atTop := hu.comp hj.tendsto_atTop
      have ha : Tendsto (fun n => alpha (v n)) atTop (𝓝 c) := hjlim
      have hi : Tendsto (fun n => (tau (v n))⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ht
      have hEq : delta = ∫ x, R c 0 x ∂joint :=
        tendsto_nhds_unique (hRiskLim v ht) (hRlim _ _ c 0 ha hi (fun n => (hPositive _).1.le))
      have hc0 : 0 ≤ c := hc.1
      rcases hc0.eq_or_lt with hc0 | hcpos
      · have hd : delta = 1 := by
          rw [← hc0] at hEq
          exact hEq.trans (by
            have he : R 0 0 = fun x : ℝ × ℝ => x.2 ^ 2 := by
              funext x
              have h := hCbound 0 (x.2 + 0 * x.1) le_rfl
              have hz := (abs_le.mp h)
              have hz' : C 0 (x.2 + 0 * x.1) = 0 := by linarith [hz.1, hz.2]
              change (x.2 - C 0 (x.2 + 0 * x.1)) ^ 2 = x.2 ^ 2
              rw [hz', sub_zero]
            rw [he, hJointW])
        let d := (1 - eps) * (2 * gaussianPDFReal 0 1 1)
        have hdpos : 0 < d := mul_pos (sub_pos.mpr hEpsLt)
          (mul_pos (by norm_num) (gaussianPDFReal_pos 0 1 1 (by norm_num)))
        have hsmall1 := (tendsto_order.mp ha).2 1 (by linarith)
        have hsmalld := (tendsto_order.mp ha).2 d (by linarith)
        obtain ⟨n, hn1, hnd, hnt⟩ := (hsmall1.and (hsmalld.and (ht.eventually_gt_atTop (1 / (d * lam))))).exists
        let k := v n
        let a := alpha k
        let t := tau k
        have hap : 0 < a := (hPositive k).1
        have htp : 0 < t := (hPositive k).2
        have hs := hSmall a t⁻¹ hap.le hn1.le
        have hv : (∫ x, V a t⁻¹ x ∂joint) ≤ a ^ 2 := by
          have hh := integral_mono (hVint a t⁻¹ hap.le) (integrable_const (a ^ 2)) (hVle a t⁻¹ hap.le)
          simpa using hh
        have hE := hRisk k
        change (∫ x, R a t⁻¹ x ∂joint) = delta * (1 - (noise k / t) ^ 2) at hE
        rw [hRiskExpand a t⁻¹ hap, hd] at hE
        have hquad : a ^ 2 ≤ d * a := by
          have hh : a ≤ d := hnd.le
          nlinarith only [mul_nonneg (sub_nonneg.mpr hh) hap.le]
        have hb : d * a ≤ (noise k / t) ^ 2 := by
          change d * a ≤ joint.real (S a t⁻¹)ᶜ at hs
          linarith
        have hb' := mul_le_mul_of_nonneg_right hb (sq_nonneg t)
        have he : (noise k / t) ^ 2 * t ^ 2 = (noise k) ^ 2 := by
          field_simp
        rw [he] at hb'
        have hn := mul_nonneg (sub_nonneg.mpr (hNoise k).2) (add_nonneg zero_le_one (hNoise k).1.le)
        have hle : d * lam * t ≤ 1 := by
          have hh := mul_le_mul_of_nonneg_left (hTheta k) (mul_pos hdpos htp).le
          change d * t * lam ≤ d * t * (a * t) at hh
          nlinarith only [hh, hb', hn]
        have hcontr : 1 < t * (d * lam) := (div_lt_iff₀ (mul_pos hdpos hLam)).mp hnt
        linarith only [hle, show d * lam * t = t * (d * lam) by ring, hcontr]
      · have hsl : Tendsto (fun n => joint.real (S (alpha (v n)) (tau (v n))⁻¹)) atTop (𝓝 (joint.real (S c 0))) := by
          simpa only [Set.univ_inter] using hSLim Set.univ MeasurableSet.univ _ _ c 0 ha hi
        have hle : joint.real (S c 0) ≤ delta := le_of_tendsto hsl (Eventually.of_forall fun n => by
          rw [← hAeq _ _ (hPositive (v n)).2]
          exact (hSelLt (v n)).le)
        have hlt := hStrictRisk c hcpos
        linarith
    · obtain ⟨j, hj⟩ := hExtract f hf
      let v := u ∘ j
      have ht : Tendsto (fun n => tau (v n)) atTop atTop := by
        have hju : Tendsto j atTop atTop := by
          apply tendsto_atTop.2
          intro i
          have hb : BddAbove (f '' Set.Iio i) := by
            exact ((Set.finite_lt_nat i).image f).bddAbove
          obtain ⟨m, hm⟩ := bddAbove_def.mp hb
          filter_upwards [hj.eventually_gt_atTop m] with n hn
          by_contra! hi
          exact (not_lt_of_ge (hm _ ⟨j n, hi, rfl⟩)) hn
        exact hu.comp hju
      have hi : Tendsto (fun n => (tau (v n))⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ht
      exact hDelta.ne' (tendsto_nhds_unique (hRiskLim v ht) (hRlimInf _ _ hj hi))
  obtain ⟨l, hl, hlow⟩ := hTlower
  obtain ⟨L, hL⟩ := bddAbove_def.mp hTupper
  have htup (k : ℕ) : tau k ≤ L := hL _ ⟨k, rfl⟩
  have hLp : 0 < L := (hPositive 0).2.trans_le (htup 0)
  have hAlow (k : ℕ) : lam / L ≤ alpha k := by
    apply (div_le_iff₀ hLp).2
    exact (hTheta k).trans (mul_le_mul_of_nonneg_left (htup k) (hPositive k).1.le)
  have hAupper : BddAbove (Set.range alpha) := by
    by_contra hbad
    obtain ⟨u, hu⟩ := hExtract alpha hbad
    have hbinv (n : ℕ) : |(tau (u n))⁻¹| ≤ l⁻¹ := by
      rw [abs_of_nonneg (inv_nonneg.mpr (hPositive _).2.le)]
      exact inv_anti₀ hl (hlow _)
    have hsel : Tendsto (fun n => A (alpha (u n)) (tau (u n))) atTop (𝓝 0) := by
      have h := hSInf _ _ hu l⁻¹ hbinv
      exact h.congr' (Eventually.of_forall fun n => (hAeq _ _ (hPositive (u n)).2).symm)
    have he := (tendsto_order.mp hsel).2 (delta / 2) (by positivity)
    obtain ⟨n, hs, hn⟩ := (he.and (hu.eventually_gt_atTop (2 * lam / l))).exists
    let k := u n
    have ht : 2 * lam < alpha k * l := (div_lt_iff₀ hl).mp hn
    have hp : alpha k * l ≤ alpha k * tau k := mul_le_mul_of_nonneg_left (hlow k) (hPositive k).1.le
    have hfac : (1 / 2 : ℝ) < 1 - A (alpha k) (tau k) / delta := by
      have hh : A (alpha k) (tau k) / delta < 1 / 2 := by
        apply (div_lt_iff₀ hDelta).2
        linarith
      linarith
    have hh := mul_lt_mul_of_pos_left hfac (mul_pos (hPositive k).1 (hPositive k).2)
    rw [← (hState k).2] at hh
    linarith
  obtain ⟨U, hU⟩ := bddAbove_def.mp hAupper
  let K := Set.Icc (lam / L) U ×ˢ Set.Icc l L
  have hK : IsCompact K := CompactIccSpace.isCompact_Icc.prod CompactIccSpace.isCompact_Icc
  let f (n : ℕ) := (alpha n, tau n)
  have hf (n : ℕ) : f n ∈ K := ⟨⟨hAlow n, hU _ ⟨n, rfl⟩⟩, ⟨hlow n, htup n⟩⟩
  obtain ⟨⟨a, t⟩, hat, j, hj, hjlim⟩ := hK.tendsto_subseq hf
  have ha : 0 < a := (div_pos hLam hLp).trans_le hat.1.1
  have ht : 0 < t := hl.trans_le hat.2.1
  have halim : Tendsto (fun n => alpha (j n)) atTop (𝓝 a) := continuous_fst.continuousAt.tendsto.comp hjlim
  have htlim : Tendsto (fun n => tau (j n)) atTop (𝓝 t) := continuous_snd.continuousAt.tendsto.comp hjlim
  have hilim := htlim.inv₀ ht.ne'
  have hFCont : Continuous F := by
    have hc : Continuous lassoPhi :=
      Statlib.StatFoundation.Convergence.cdf_continuous_of_noAtoms γ inferInstance inferInstance
    unfold F
    exact continuous_const.mul (hc.comp continuous_id.neg)
  have hDlim : Tendsto (fun n => D (alpha (j n)) (tau (j n))) atTop (𝓝 (D a t)) := by
    rw [hDeq _ _ ht]
    exact (hSLim N hNMeas _ _ a t⁻¹ halim hilim).congr'
      (Eventually.of_forall fun n => (hDeq _ _ (hPositive (j n)).2).symm)
  have hAlim : Tendsto (fun n => A (alpha (j n)) (tau (j n))) atTop (𝓝 (A a t)) := by
    rw [hAeq _ _ ht]
    have h : Tendsto (fun n => joint.real (S (alpha (j n)) (tau (j n))⁻¹)) atTop (𝓝 (joint.real (S a t⁻¹))) := by
      simpa only [Set.univ_inter] using hSLim Set.univ MeasurableSet.univ _ _ a t⁻¹ halim hilim
    exact h.congr' (Eventually.of_forall fun n => (hAeq _ _ (hPositive (j n)).2).symm)
  have hLcal : lam = a * t * (1 - A a t / delta) := by
    have hh : Tendsto (fun n => alpha (j n) * tau (j n) * (1 - A (alpha (j n)) (tau (j n)) / delta)) atTop
        (𝓝 (a * t * (1 - A a t / delta))) :=
      (halim.mul htlim).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hAlim.div_const delta))
    have hh' : Tendsto (fun _ : ℕ => lam) atTop (𝓝 (a * t * (1 - A a t / delta))) :=
      hh.congr' (Eventually.of_forall fun n => (hState (j n)).2.symm)
    exact tendsto_nhds_unique tendsto_const_nhds hh'
  refine ⟨j, a, t, hj, ha, ht, hjlim, hFCont.continuousAt.tendsto.comp halim, hDlim, ?_, ?_⟩
  · have hF : 0 < F a := by
      have he : F a = (1 - eps) * γ.real {w : ℝ | a < |w|} := by
        rw [hTailCDF a ha]
        unfold F
        ring
      rw [he]
      exact mul_pos (sub_pos.mpr hEpsLt) (hTailPos a)
    have hD : 0 ≤ D a t := ENNReal.toReal_nonneg
    linarith
  · rw [← hASum a t ha ht]
    have hp : 0 < a * t := mul_pos ha ht
    have hh : 0 < a * t * (1 - A a t / delta) := hLcal ▸ hLam
    have hfac : 0 < 1 - A a t / delta := pos_of_mul_pos_right hh hp.le
    apply (div_lt_one hDelta).mp
    linarith
  /- @proof-region region.target-node.session.eb4c19ef4e013c5a end -/

end

end Statlib.Imported

