import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1231746221_746f87bd_c38d113b
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_2479347584_9c3a8874_4eb27283
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ExternalNodes.Node_fe5361a482b929246a7a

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
theorem amp_clip_counts_iid_working_law_80cf76b2 : ∀ (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior) (s : ℝ≥0) (hs : 0 < s)
    (ell alphaZero alpha : ℝ) (hEll : 0 < ell)
    (hRoot : (1 + alphaZero ^ 2) * lassoPhi (-alphaZero) -
      alphaZero * lassoPhiDensity alphaZero = delta / 2)
    (hAlpha : max alphaZero 0 < alpha)
    (tau : ℕ → ℝ) (hTauPos : ∀ k : ℕ, 0 < tau k)
    (hTauInit : (tau 0) ^ 2 = (s : ℝ) ^ 2 + (∫ b : ℝ, b ^ 2 ∂prior) / delta)
    (tauStar : ℝ) (hTauStarPos : 0 < tauStar)
    (hTauLim : Tendsto tau atTop (𝓝 tauStar))
    (x : ∀ m : ℕ, ℕ → LassoSample (n m) (p m) → LassoVec (p m))
    (z : ∀ m : ℕ, ℕ → LassoSample (n m) (p m) → LassoVec (n m))
    (hInitX : ∀ (m : ℕ) (a : LassoSample (n m) (p m)), x m 0 a = 0)
    (hInitZ : ∀ (m : ℕ) (a : LassoSample (n m) (p m)), z m 0 a = lassoResponse a),
    let joint := prior.prod (gaussianReal 0 1)
    let eta := fun (u th : ℝ) =>
      (if u < 0 then -1 else if 0 < u then 1 else 0) * max (|u| - th) 0
    let etaD := fun (u th : ℝ) => if th < |u| then (1 : ℝ) else 0
    let theta := fun k : ℕ => alpha * tau k
    let q := fun (m k : ℕ) (a : LassoSample (n m) (p m)) (j : Fin (p m)) =>
      x m k a j + ∑ i : Fin (n m), a.1 i j * z m k a i
    (hTauStep : ∀ k : ℕ, (tau (k + 1)) ^ 2 = (s : ℝ) ^ 2 +
      (∫ bu : ℝ × ℝ, (eta (bu.1 + tau k * bu.2) (theta k) - bu.1) ^ 2 ∂joint) / delta) →
    (hTauStar : tauStar ^ 2 = (s : ℝ) ^ 2 +
      (∫ bu : ℝ × ℝ, (eta (bu.1 + tauStar * bu.2) (alpha * tauStar) - bu.1) ^ 2 ∂joint) /
        delta) →
    (hCal : ell = alpha * tauStar * (1 -
      joint.real {bu : ℝ × ℝ | alpha * tauStar < |bu.1 + tauStar * bu.2|} / delta)) →
    (hStepX : ∀ (m k : ℕ) (a : LassoSample (n m) (p m)) (j : Fin (p m)),
      x m (k + 1) a j = eta (q m k a j) (theta k)) →
    (hStepZ : ∀ (m k : ℕ) (a : LassoSample (n m) (p m)) (i : Fin (n m)),
      z m (k + 1) a i = lassoResponse a i -
        (∑ j : Fin (p m), a.1 i j * x m (k + 1) a j) +
        ((p m : ℝ) / (n m : ℝ)) * z m k a i *
          ((∑ j : Fin (p m), etaD (q m k a j) (theta k)) / (p m : ℝ))) →
    ∀ (t : ℕ) (gamma : ℝ), 0 < gamma → gamma < 1 →
      let C := fun (m : ℕ) (a : LassoSample (n m) (p m)) =>
        ((Finset.univ.filter (fun j : Fin (p m) =>
          1 - gamma ≤ |(q m t a j - x m (t + 1) a j) / theta t|)).card : ℝ) / (p m : ℝ)
      let c := joint.real {bu : ℝ × ℝ | (1 - gamma) * theta t ≤ |bu.1 + tau t * bu.2|}
      ∀ r : ℝ, 0 < r →
        Tendsto (fun m : ℕ => (lassoWorkingLaw (n m) (p m) prior s).real
          {a : LassoSample (n m) (p m) | r < |C m a - c|}) atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.a7f58b36759bd466 begin -/
  classical
  intro delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio
  intro prior hPrior s hs ell alphaZero alpha hEll hRoot hAlpha
  intro tau hTauPos hTauInit tauStar hTauStarPos hTauLim x z hInitX hInitZ
  intro joint eta etaD theta q hTauStep hTauStar hCal hStepX hStepZ
  intro t gamma hGamma hGammaLt C c r hr
  letI : IsProbabilityMeasure prior := hPrior.1
  have hAlphaPos : 0 < alpha := lt_of_le_of_lt (le_max_right _ _) hAlpha
  have hTheta : 0 < theta t := mul_pos hAlphaPos (hTauPos t)
  have hPriorNZ : 0 < prior {b : ℝ | b ≠ 0} := by
    rw [hPrior.2.2]
    positivity
  have hClip (u : ℝ) : |u - eta u (theta t)| = min |u| (theta t) := by
    by_cases hu : u < 0
    · by_cases hv : theta t ≤ -u
      · simp only [eta, if_pos hu, abs_of_neg hu, max_eq_left (sub_nonneg.mpr hv),
          min_eq_right hv, neg_one_mul]
        rw [show u - -(-u - theta t) = -theta t by ring, abs_neg, abs_of_pos hTheta]
      · simp [eta, hu, abs_of_neg hu, max_eq_right (by linarith : -u - theta t ≤ 0),
          min_eq_left (le_of_not_ge hv)]
    · have hu' : 0 ≤ u := le_of_not_gt hu
      by_cases hp' : 0 < u
      · by_cases hv : theta t ≤ u
        · simp only [eta, if_neg hu, if_pos hp', abs_of_nonneg hu',
            max_eq_left (sub_nonneg.mpr hv), min_eq_right hv, one_mul]
          rw [show u - (u - theta t) = theta t by ring, abs_of_pos hTheta]
        · simp [eta, hu, hp', abs_of_nonneg hu', max_eq_right (by linarith : u - theta t ≤ 0),
            min_eq_left (le_of_not_ge hv)]
      · have hz' : u = 0 := le_antisymm (le_of_not_gt hp') hu'
        subst u
        simp [eta, min_eq_left hTheta.le]
  have hc : joint.real {bu : ℝ × ℝ | 1 - gamma ≤
      |(bu.1 + tau t * bu.2) - eta (bu.1 + tau t * bu.2) (theta t)| / theta t} = c := by
    congr 1
    ext bu
    simp only [Set.mem_setOf_eq, hClip, le_div_iff₀ hTheta, le_min_iff]
    exact and_iff_left (by nlinarith : (1 - gamma) * theta t ≤ theta t)
  have hetaM (th : ℝ) : Measurable (fun u => eta u th) := by
    change Measurable (fun u : ℝ => (if u < 0 then (-1 : ℝ) else if 0 < u then 1 else 0) * max (|u| - th) 0)
    apply Measurable.mul
    · exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
    · exact (measurable_id.abs.sub measurable_const).max measurable_const
  have hetaDM (th : ℝ) : Measurable (fun u => etaD u th) := by
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id.abs) measurable_const measurable_const
  have hCal' : ell = alpha * tauStar * (1 -
      (∫ bu : ℝ × ℝ, etaD (bu.1 + tauStar * bu.2) (alpha * tauStar) ∂joint) / delta) := by
    let E : Set (ℝ × ℝ) := {bu | alpha * tauStar < |bu.1 + tauStar * bu.2|}
    have hE : MeasurableSet E := measurableSet_lt measurable_const
      (measurable_fst.add (measurable_const.mul measurable_snd)).abs
    have hEq : (fun bu : ℝ × ℝ => etaD (bu.1 + tauStar * bu.2) (alpha * tauStar)) =
        E.indicator (fun _ => (1 : ℝ)) := by
      funext bu
      by_cases hh : alpha * tauStar < |bu.1 + tauStar * bu.2| <;> simp [etaD, E, hh]
    rw [hEq]
    have hi : (∫ bu, E.indicator (fun _ => (1 : ℝ)) bu ∂joint) = joint.real E :=
      integral_indicator_one (μ := joint) hE
    rw [hi]
    exact hCal
  have hIter (m k : ℕ) :
      (∀ j, Measurable (fun a => x m k a j)) ∧ (∀ i, Measurable (fun a => z m k a i)) := by
    have hA (i : Fin (n m)) (j : Fin (p m)) : Measurable (fun a : LassoSample (n m) (p m) => a.1 i j) := by
      fun_prop
    have hy (i : Fin (n m)) : Measurable (fun a : LassoSample (n m) (p m) => lassoResponse a i) := by
      unfold lassoResponse
      fun_prop
    induction k with
    | zero =>
      constructor
      · intro j
        simpa only [hInitX] using (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : LassoSample (n m) (p m) => (0 : ℝ)))
      · intro i
        simpa only [hInitZ] using hy i
    | succ k ih =>
      have hq (j : Fin (p m)) : Measurable (fun a => q m k a j) :=
        (ih.1 j).add (Finset.measurable_sum _ fun i _ => (hA i j).mul (ih.2 i))
      have hx (j : Fin (p m)) : Measurable (fun a => x m (k + 1) a j) := by
        simpa only [hStepX] using (hetaM (theta k)).comp (hq j)
      refine ⟨hx, fun i => ?_⟩
      rw [show (fun a => z m (k + 1) a i) = (fun a => lassoResponse a i -
        (∑ j : Fin (p m), a.1 i j * x m (k + 1) a j) +
        ((p m : ℝ) / (n m : ℝ)) * z m k a i *
          ((∑ j : Fin (p m), etaD (q m k a j) (theta k)) / (p m : ℝ))) from funext fun a => hStepZ m k a i]
      exact ((hy i).sub (Finset.measurable_sum _ fun j _ => (hA i j).mul (hx j))).add
        ((measurable_const.mul (ih.2 i)).mul
          ((Finset.measurable_sum _ fun j _ => (hetaDM (theta k)).comp (hq j)).div_const _))
  have hCM (m : ℕ) : Measurable (C m) := by
    have hV (j : Fin (p m)) : Measurable (fun a => |(q m t a j - x m (t + 1) a j) / theta t|) := by
      have hq : Measurable (fun a => q m t a j) := by
        apply (hIter m t).1 j |>.add
        exact Finset.measurable_sum _ fun i _ =>
          (show Measurable (fun a : LassoSample (n m) (p m) => a.1 i j) by fun_prop).mul ((hIter m t).2 i)
      exact ((hq.sub ((hIter m (t + 1)).1 j)).div_const _).abs
    unfold C
    simp only [← Finset.sum_boole]
    exact (Finset.measurable_sum _ fun j _ =>
      Measurable.ite (measurableSet_le measurable_const (hV j)) measurable_const measurable_const).div_const _
  let W := gaussianReal 0 (s ^ 2)
  have hW2 : Integrable (fun a : ℝ => a ^ 2) W :=
    memLp_one_iff_integrable.mp (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal 2 1 (by simp))
  have hSigma : (s : ℝ) ^ 2 = ∫ a : ℝ, a ^ 2 ∂W := by
    have he := variance_eq_integral (X := (id : ℝ → ℝ)) (μ := W) measurable_id.aemeasurable
    simpa [W, variance_id_gaussianReal, integral_id_gaussianReal] using he
  have hSigmaPos : 0 < (s : ℝ) ^ 2 := by positivity
  let F : ℕ → ℝ := fun m => (lassoWorkingLaw (n m) (p m) prior s).real {a | r < |C m a - c|}
  change Tendsto F atTop (𝓝 0)
  by_contra hf
  have hBad : ∃ d : ℝ, 0 < d ∧ ∀ k : ℕ, ∃ m ≥ k, d ≤ dist (F m) 0 := by
    rw [Metric.tendsto_nhds] at hf
    push_neg at hf
    obtain ⟨d, hd, h⟩ := hf
    refine ⟨d, hd, fun k => ?_⟩
    by_contra! hh
    exact h (eventually_atTop.mpr ⟨k, fun m hm => not_le.mpr (hh m hm)⟩)
  obtain ⟨d, hd, hBad⟩ := hBad
  have hex (k l : ℕ) : ∃ m : ℕ, l ≤ m ∧ 2 ^ k ≤ n m ∧ d ≤ dist (F m) 0 := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hn (2 ^ k))
    obtain ⟨m, hm, hmd⟩ := hBad (max l N)
    exact ⟨m, (le_max_left _ _).trans hm, hN m ((le_max_right _ _).trans hm), hmd⟩
  choose next hNext hGrowth hDist using hex
  let u : ℕ → ℕ := fun k => Nat.rec (next 0 0) (fun j v => next (j + 1) (v + 1)) k
  have huStep (k : ℕ) : u k + 1 ≤ u (k + 1) := hNext (k + 1) (u k + 1)
  have hu : Tendsto u atTop atTop := by
    apply StrictMono.tendsto_atTop
    exact strictMono_nat_of_lt_succ huStep
  have huGrowth (k : ℕ) : 2 ^ k ≤ n (u k) := by
    cases k with
    | zero => exact hGrowth 0 0
    | succ k => exact hGrowth (k + 1) (u k + 1)
  have huDist (k : ℕ) : d ≤ dist (F (u k)) 0 := by
    cases k with
    | zero => exact hDist 0 0
    | succ k => exact hDist (k + 1) (u k + 1)
  have hpU : Tendsto (p ∘ u) atTop atTop := hp.comp hu
  have hnU : Tendsto (n ∘ u) atTop atTop := hn.comp hu
  have hRatU : Tendsto (fun k => (n (u k) : ℝ) / (p (u k) : ℝ)) atTop (𝓝 delta) := hRatio.comp hu
  have hAspect : ∀ᶠ k in atTop, (p (u k) : ℝ) ≤ (2 / delta) * (n (u k) : ℝ) := by
    filter_upwards [(Metric.tendsto_nhds.mp hRatU) (delta / 2) (by positivity)] with k hk
    rw [Real.dist_eq, abs_lt] at hk
    have hpk : 0 < (p (u k) : ℝ) := by exact_mod_cast hpPos (u k)
    have hlow : delta / 2 < (n (u k) : ℝ) / (p (u k) : ℝ) := by linarith [hk.1]
    have hm := (lt_div_iff₀ hpk).mp hlow
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hDelta).mpr
    linarith
  let D (k : ℕ) := LassoDesign (n (u k)) (p (u k))
  let lawD (k : ℕ) : Measure (D k) := Measure.pi (fun _ : Fin (n (u k)) =>
    Measure.pi (fun _ : Fin (p (u k)) => gaussianReal 0 ((n (u k) : ℝ≥0)⁻¹)))
  letI (k : ℕ) : IsProbabilityMeasure (lawD k) := by
    have hRow : IsProbabilityMeasure (Measure.pi (fun _ : Fin (p (u k)) =>
        gaussianReal 0 ((n (u k) : ℝ≥0)⁻¹))) := ⟨by rw [Measure.pi_univ]; simp⟩
    letI := hRow
    refine ⟨?_⟩
    have he := Measure.pi_univ (fun _ : Fin (n (u k)) =>
      Measure.pi (fun _ : Fin (p (u k)) => gaussianReal 0 ((n (u k) : ℝ≥0)⁻¹)))
    exact he.trans (by simp)
  let μD : Measure (∀ k, D k) := Measure.infinitePi lawD
  letI : IsProbabilityMeasure μD := by dsimp [μD]; infer_instance
  let A (k : ℕ) (ω : ∀ k, D k) : D k := ω k
  have hAm (k : ℕ) : Measurable (A k) := measurable_pi_apply k
  have hAlaw (k : ℕ) : Measure.map (A k) μD = lawD k := Measure.infinitePi_map_eval lawD k
  have hCols := gaussian_design_column_extrema_ae_9c3a8874 μD (n ∘ u) (p ∘ u)
    (fun k => hnPos (u k)) (fun k => hpPos (u k)) huGrowth (2 / delta) (by positivity)
    hAspect A hAm hAlaw
  let μB : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => prior)
  let μW : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => W)
  have hB := iid_real_prefix_weak_and_second_moment_ae_746f87bd prior hPrior.2.1
  have hW := iid_real_prefix_weak_and_second_moment_ae_746f87bd W hW2
  let B (k : ℕ) (b : ℕ → ℝ) : LassoVec (p (u k)) := fun j => b j.val
  let N (k : ℕ) (w : ℕ → ℝ) : LassoVec (n (u k)) := fun i => w i.val
  let S (k : ℕ) (a : (∀ k, D k) × ((ℕ → ℝ) × (ℕ → ℝ))) : LassoSample (n (u k)) (p (u k)) :=
    (A k a.1, (B k a.2.1, N k a.2.2))
  have hBm (k : ℕ) : Measurable (B k) := measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)
  have hNm (k : ℕ) : Measurable (N k) := measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  have hSm (k : ℕ) : Measurable (S k) :=
    ((hAm k).comp measurable_fst).prodMk
      (((hBm k).comp measurable_fst).prodMk ((hNm k).comp measurable_snd) |>.comp measurable_snd)
  have hSum (g : ℕ → ℝ) (l : ℕ) : (∑ j : Fin l, g j.val) = ∑ j ∈ Finset.range l, g j := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.mem_range.mp hj]
  let G (a : (∀ k, D k) × ((ℕ → ℝ) × (ℕ → ℝ))) : Prop :=
    Tendsto (fun k => C (u k) (S k a)) atTop (𝓝 c)
  have hCond : ∀ᵐ b ∂μB, ∀ᵐ w ∂μW, ∀ᵐ ω ∂μD, G (ω, (b, w)) := by
    change ∀ᵐ b ∂(Measure.infinitePi (fun _ : ℕ => prior)), _
    filter_upwards [hB] with b hb
    change ∀ᵐ w ∂(Measure.infinitePi (fun _ : ℕ => W)), _
    filter_upwards [hW] with w hw
    let X (k l : ℕ) (ω : ∀ k, D k) := x (u k) l (S k (ω, (b, w)))
    let Z (k l : ℕ) (ω : ∀ k, D k) := z (u k) l (S k (ω, (b, w)))
    have hbw (f : BoundedContinuousFunction ℝ ℝ) :
        Tendsto (fun k => (∑ j : Fin (p (u k)), f (B k b j)) / (p (u k) : ℝ)) atTop (𝓝 (∫ a, f a ∂prior)) := by
      let g : ℕ → ℝ := fun j => f (b j)
      change Tendsto (fun k => (∑ j : Fin (p (u k)), g j.val) / (p (u k) : ℝ)) atTop _
      simp only [hSum g]
      exact (hb.1 f).comp hpU
    have hww (f : BoundedContinuousFunction ℝ ℝ) :
        Tendsto (fun k => (∑ i : Fin (n (u k)), f (N k w i)) / (n (u k) : ℝ)) atTop (𝓝 (∫ a, f a ∂W)) := by
      let g : ℕ → ℝ := fun j => f (w j)
      change Tendsto (fun k => (∑ j : Fin (n (u k)), g j.val) / (n (u k) : ℝ)) atTop _
      simp only [hSum g]
      exact (hw.1 f).comp hnU
    have hbm : Tendsto (fun k => (∑ j : Fin (p (u k)), (B k b j)^2) / (p (u k) : ℝ)) atTop
        (𝓝 (∫ a, a^2 ∂prior)) := by
      let g : ℕ → ℝ := fun j => (b j)^2
      change Tendsto (fun k => (∑ j : Fin (p (u k)), g j.val) / (p (u k) : ℝ)) atTop _
      simp only [hSum g]
      exact hb.2.comp hpU
    have hwm : Tendsto (fun k => (∑ i : Fin (n (u k)), (N k w i)^2) / (n (u k) : ℝ)) atTop
        (𝓝 (∫ a, a^2 ∂W)) := by
      let g : ℕ → ℝ := fun j => (w j)^2
      change Tendsto (fun k => (∑ j : Fin (n (u k)), g j.val) / (n (u k) : ℝ)) atTop _
      simp only [hSum g]
      exact hw.2.comp hnU
    have H := ExternalRevision_9ce5adbe097aaf031b9d3b5726168df60fc6a107fb4ba2353ca6c4f7d90fb81f.citation
      μD (n ∘ u) (p ∘ u) (fun k => hnPos (u k)) (fun k => hpPos (u k)) hpU delta hDelta hRatU
      A hAm hAlaw hCols (fun k => B k b) (fun k => N k w) prior W hPrior.2.1 hW2
      hbw hww hbm hwm hPriorNZ ((s : ℝ)^2) hSigma hSigmaPos
      ell alpha alphaZero hEll hRoot hAlpha tau hTauPos hTauInit eta (fun _ _ => rfl)
      etaD (fun _ _ => rfl) hTauStep tauStar hTauStarPos hTauLim hTauStar hCal'
      X Z (fun k ω => hInitX (u k) (S k (ω, (b, w))))
      (fun k ω => hInitZ (u k) (S k (ω, (b, w))))
      (fun k l ω j => hStepX (u k) l (S k (ω, (b, w))) j)
      (fun k l ω i => hStepZ (u k) l (S k (ω, (b, w))) i)
      (t + 1) (by omega) gamma hGamma hGammaLt
    filter_upwards [H.1] with ω hω
    have hh := hω.1
    change Tendsto (fun k => C (u k) (S k (ω, (b, w)))) atTop
      (𝓝 (joint.real {bu : ℝ × ℝ | 1 - gamma ≤
        |(bu.1 + tau t * bu.2) - eta (bu.1 + tau t * bu.2) (theta t)| / theta t})) at hh
    rw [hc] at hh
    exact hh
  let μ := μD.prod (μB.prod μW)
  have hMeasC (k : ℕ) : Measurable (fun a => C (u k) (S k a)) := (hCM (u k)).comp (hSm k)
  have hG : MeasurableSet {a | G a} := measurableSet_tendsto (𝓝 c) hMeasC
  have hGoodBW : ∀ᵐ bw ∂(μB.prod μW), ∀ᵐ ω ∂μD, G (ω, bw) := by
    have hh : MeasurableSet {bw : (ℕ → ℝ) × (ℕ → ℝ) | ∀ᵐ ω ∂μD, G (ω, bw)} := by
      let E : Set (((ℕ → ℝ) × (ℕ → ℝ)) × (∀ k, D k)) := {bwω | ¬ G (bwω.2, bwω.1)}
      have hm : MeasurableSet E := (measurable_snd.prodMk measurable_fst) hG.compl
      have hM := measurable_measure_prodMk_left (ν := μD) hm
      have hset : {bw : (ℕ → ℝ) × (ℕ → ℝ) | ∀ᵐ ω ∂μD, G (ω, bw)} =
          {bw | μD (Prod.mk bw ⁻¹' E) = 0} := by
        ext bw
        exact ae_iff
      rw [hset]
      exact measurableSet_eq_fun hM measurable_const
    exact (Measure.ae_prod_iff_ae_ae hh).mpr hCond
  have hGood : ∀ᵐ a ∂μ, G a := by
    apply (Measure.ae_prod_iff_ae_ae hG).mpr
    exact (Measure.ae_ae_comm hG).mpr hGoodBW
  have hPr : Tendsto (fun k => μ.real {a | r < |C (u k) (S k a) - c|}) atTop (𝓝 0) := by
    have hm := tendstoInMeasure_of_tendsto_ae (μ := μ) (fun k => (hMeasC k).aestronglyMeasurable) hGood
    have hh := (tendstoInMeasure_iff_measureReal_dist.mp hm) r hr
    simp only [Real.dist_eq] at hh
    let L (k : ℕ) : Set ((∀ k, D k) × ((ℕ → ℝ) × (ℕ → ℝ))) :=
      {a | r < |C (u k) (S k a) - c|}
    let R (k : ℕ) : Set ((∀ k, D k) × ((ℕ → ℝ) × (ℕ → ℝ))) :=
      {a | r ≤ |C (u k) (S k a) - c|}
    have hsub (k : ℕ) : L k ⊆ R k := by
      intro a ha
      change r < |C (u k) (S k a) - c| at ha
      change r ≤ |C (u k) (S k a) - c|
      exact le_of_lt ha
    have hle (k : ℕ) : μ.real (L k) ≤ μ.real (R k) := measureReal_mono (hsub k)
    have hn0 (k : ℕ) : 0 ≤ μ.real (L k) := by unfold Measure.real; positivity
    change Tendsto (fun k => μ.real (R k)) atTop (𝓝 0) at hh
    have hfin := squeeze_zero hn0 hle hh
    exact hfin
  have hPrefix (ν : Measure ℝ) [IsProbabilityMeasure ν] (l : ℕ) :
      Measure.map (fun (b : ℕ → ℝ) (j : Fin l) => b j.val) (Measure.infinitePi (fun _ : ℕ => ν)) =
        Measure.pi (fun _ : Fin l => ν) := by
    let I := Finset.range l
    let e : (↥I) ≃ Fin l :=
      { toFun := fun j => ⟨j.val, Finset.mem_range.mp j.property⟩
        invFun := fun j => ⟨j.val, Finset.mem_range.mpr j.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let E := MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) e
    have hmap : Measure.map E (Measure.infinitePi (fun _ : ↥I => ν)) =
        Measure.infinitePi (fun _ : Fin l => ν) :=
      Measure.infinitePi_map_piCongrLeft (fun _ : Fin l => ν) e
    have he : (fun (b : ℕ → ℝ) (j : Fin l) => b j.val) = E ∘ I.restrict := by
      funext b j
      change b j.val = (Equiv.piCongrLeft (fun _ : Fin l => ℝ) e) (I.restrict b) j
      rw [Equiv.piCongrLeft_apply]
      rfl
    rw [he, ← Measure.map_map E.measurable I.measurable_restrict, Measure.infinitePi_map_restrict]
    rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi] at hmap
    exact hmap
  have hLaw (k : ℕ) : Measure.map (S k) μ = lassoWorkingLaw (n (u k)) (p (u k)) prior s := by
    have hBL : Measure.map (B k) μB = Measure.pi (fun _ : Fin (p (u k)) => prior) := hPrefix prior _
    have hNL : Measure.map (N k) μW = Measure.pi (fun _ : Fin (n (u k)) => W) := hPrefix W _
    have hpairs : Measure.map (Prod.map (B k) (N k)) (μB.prod μW) =
        (Measure.map (B k) μB).prod (Measure.map (N k) μW) :=
      (Measure.map_prod_map μB μW (hBm k) (hNm k)).symm
    have hpairM : Measurable (Prod.map (B k) (N k)) :=
      ((hBm k).comp measurable_fst).prodMk ((hNm k).comp measurable_snd)
    have hprod : Measure.map (S k) μ =
        (Measure.map (A k) μD).prod (Measure.map (Prod.map (B k) (N k)) (μB.prod μW)) :=
      (Measure.map_prod_map μD (μB.prod μW) (hAm k) hpairM).symm
    rw [hprod, hpairs, hAlaw k, hBL, hNL]
    rfl
  have hEq (k : ℕ) : F (u k) = μ.real {a | r < |C (u k) (S k a) - c|} := by
    have hE : MeasurableSet {a | r < |C (u k) a - c|} :=
      measurableSet_lt measurable_const ((hCM (u k)).sub measurable_const).abs
    dsimp only [F, Measure.real]
    rw [← hLaw k, Measure.map_apply (hSm k) hE]
    rfl
  have hConv : Tendsto (fun k => F (u k)) atTop (𝓝 0) := by
    simpa only [hEq] using hPr
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hConv) d hd).exists
  exact (not_lt_of_ge (huDist k)) hk
  /- @proof-region region.target-node.session.a7f58b36759bd466 end -/

end

end Statlib.Imported

