import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_3000259040_0a2c4364_b41cb920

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
theorem hk_uniform_c1_tensor_approximation_28c769bf : ∀ {d n : ℕ} (hn : 0 < n)
    (G : HKSample d n → ℝ) (hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G)
    (hG_compact : HasCompactSupport G),
    ∃ (m : ℕ → ℕ) (g : (k : ℕ) → Fin (m k) → Fin n → HKSpace d → ℝ),
      (∀ (k : ℕ) (a : Fin (m k)) (i : Fin n),
        ContDiff ℝ (⊤ : ℕ∞) (g k a i) ∧ HasCompactSupport (g k a i)) ∧
      let H (k : ℕ) (x : HKSample d n) : ℝ :=
        ∑ a : Fin (m k), ∏ i : Fin n, g k a i (x i)
      ∀ (k : ℕ) (x : HKSample d n),
        |H k x - G x| ≤ 1 / ((k : ℝ) + 1) ∧
        ‖fderiv ℝ (H k) x - fderiv ℝ G x‖ ≤ 1 / ((k : ℝ) + 1) := by
  /- @proof-region region.target-node.session.49055a195ca49fe5 begin -/
  classical
  intro d n hn G hGs hGc
  have approx : ∀ ε : ℝ, 0 < ε →
      ∃ (N : ℕ) (u : Fin N → Fin n → HKSpace d → ℝ),
        (∀ a i, ContDiff ℝ (⊤ : ℕ∞) (u a i) ∧ HasCompactSupport (u a i)) ∧
        (∀ x : HKSample d n,
          |(∑ a, ∏ i, u a i (x i)) - G x| ≤ ε ∧
          ‖fderiv ℝ (fun y : HKSample d n => ∑ a, ∏ i, u a i (y i)) x -
            fderiv ℝ G x‖ ≤ ε) := by
    intro ε hε
    let X := HKSample d n
    let E := HKSpace d
    let μ : Measure X := hkIIDLaw n (volume : Measure E)
    letI : IsFiniteMeasureOnCompacts μ :=
      Measure.pi.isFiniteMeasureOnCompacts (fun _ : Fin n => (volume : Measure E))
    letI : SigmaFinite μ := by
      change SigmaFinite (Measure.pi (fun _ : Fin n => (volume : Measure E)))
      infer_instance
    letI : μ.IsAddLeftInvariant := by
      change (Measure.pi (fun _ : Fin n => (volume : Measure E))).IsAddLeftInvariant
      infer_instance
    letI : μ.IsAddHaarMeasure := by
      change (Measure.pi (fun _ : Fin n => (volume : Measure E))).IsAddHaarMeasure
      infer_instance
    letI : μ.IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular μ
    let DG : X → (X →L[ℝ] ℝ) := fderiv ℝ G
    have hDGc : HasCompactSupport DG := hGc.fderiv ℝ
    have hDG : Continuous DG := by
      apply hGs.continuous_fderiv
      simp
    obtain ⟨r₁, hr₁, h₁⟩ := Metric.uniformContinuous_iff.mp
      (hGc.uniformContinuous_of_continuous hGs.continuous) (ε / 2) (by positivity)
    obtain ⟨r₂, hr₂, h₂⟩ := Metric.uniformContinuous_iff.mp
      (hDGc.uniformContinuous_of_continuous hDG) (ε / 2) (by positivity)
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    let b : ContDiffBump (0 : E) := ⟨r / 2, r, by positivity, by linarith⟩
    let ρ : E → ℝ := b.normed volume
    have hρs : ContDiff ℝ (⊤ : ℕ∞) ρ := b.contDiff_normed
    have hρc : HasCompactSupport ρ := b.hasCompactSupport_normed
    have hρsupp : Function.support ρ = Metric.ball (0 : E) r := b.support_normed_eq
    have hρnn (v : E) : 0 ≤ ρ v := by
      change 0 ≤ b.normed (volume : Measure E) v
      rw [ContDiffBump.normed_def]
      exact div_nonneg b.nonneg (integral_nonneg (fun _ => b.nonneg))
    let Φ : X → ℝ := fun x => ∏ i : Fin n, ρ (x i)
    have hproj (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (fun x : X => x i) := by
      let p : X →L[ℝ] E := ContinuousLinearMap.proj i
      exact p.contDiff
    have hcoord (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (fun x : X => ρ (x i)) :=
      hρs.comp (hproj i)
    have hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ := by
      have hs (s : Finset (Fin n)) : ContDiff ℝ (⊤ : ℕ∞) (fun x : X => ∏ i ∈ s, ρ (x i)) := by
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.prod_empty] using
            (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : X => (1 : ℝ)))
        | @insert i s hi ih =>
          simp only [Finset.prod_insert hi]
          exact (hcoord i).mul ih
      exact hs Finset.univ
    have hΦnn (y : X) : 0 ≤ Φ y := Finset.prod_nonneg (fun i _ => hρnn (y i))
    have hΦsupp {y : X} (hy : Φ y ≠ 0) : ‖y‖ < r := by
      apply (pi_norm_lt_iff hr).2
      intro i
      have hiy : y i ∈ Function.support ρ := by
        change ρ (y i) ≠ 0
        intro hz
        exact hy (Finset.prod_eq_zero (Finset.mem_univ i) hz)
      rw [hρsupp] at hiy
      simpa [Metric.mem_ball, dist_zero_right] using hiy
    have hΦc : HasCompactSupport Φ := by
      have hsub : Function.support Φ ⊆ Metric.closedBall (0 : X) r := by
        intro y hy
        simpa [Metric.mem_closedBall, dist_zero_right] using (hΦsupp hy).le
      exact (isCompact_closedBall (0 : X) r).of_isClosed_subset isClosed_closure
        (closure_minimal hsub Metric.isClosed_closedBall)
    have hΦint : (∫ y, Φ y ∂μ) = 1 := by
      change (∫ y : X, ∏ i : Fin n, ρ (y i) ∂Measure.pi (fun _ => (volume : Measure E))) = 1
      rw [integral_fintype_prod_eq_prod (fun _ : Fin n => ρ)]
      simp only [show (∫ y, ρ y ∂(volume : Measure E)) = 1 from b.integral_normed,
        Finset.prod_const_one]
    let D : X → (X →L[ℝ] ℝ) := fderiv ℝ Φ
    have hDc : HasCompactSupport D := hΦc.fderiv ℝ
    have hD : Continuous D := by
      apply hΦs.continuous_fderiv
      simp
    obtain ⟨N, z, c, hquad⟩ := hk_uniform_convolution_quadrature_0a2c4364
      hn G Φ D hGs.continuous hGc hΦs.continuous hΦc hD hDc (ε / 2) (by positivity)
    have hsmooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        (J : X → F) (hJ : Continuous J) (x : X)
        (hnear : ∀ y : X, ‖y‖ < r → ‖J (x - y) - J x‖ ≤ ε / 2) :
        ‖(∫ y, Φ y • J (x - y) ∂μ) - J x‖ ≤ ε / 2 := by
      have hΦi : Integrable Φ μ := hΦs.continuous.integrable_of_hasCompactSupport hΦc
      let A : X → F := fun y => Φ y • J (x - y)
      let B : X → F := fun y => Φ y • J x
      have hA : Continuous A := hΦs.continuous.smul (hJ.comp (continuous_const.sub continuous_id))
      have hAi : Integrable A μ := hA.integrable_of_hasCompactSupport hΦc.smul_right
      have hBi : Integrable B μ :=
        (hΦs.continuous.smul continuous_const).integrable_of_hasCompactSupport hΦc.smul_right
      have hB : (∫ y, B y ∂μ) = J x := by
        change (∫ y, Φ y • J x ∂μ) = J x
        rw [integral_smul_const, hΦint, one_smul]
      have hpoint (y : X) : ‖A y - B y‖ ≤ (ε / 2) * Φ y := by
        change ‖Φ y • J (x - y) - Φ y • J x‖ ≤ (ε / 2) * Φ y
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hΦnn y), mul_comm (ε / 2)]
        by_cases hy : Φ y = 0
        · simp only [hy, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (hnear y (hΦsupp hy)) (hΦnn y)
      change ‖(∫ y, A y ∂μ) - J x‖ ≤ ε / 2
      rw [← hB, ← integral_sub hAi hBi]
      calc
        _ ≤ ∫ y, ‖A y - B y‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ y, (ε / 2) * Φ y ∂μ := integral_mono (hAi.sub hBi).norm (hΦi.smul (ε / 2)) hpoint
        _ = ε / 2 := by
          change (∫ y, (ε / 2) • Φ y ∂μ) = _
          rw [integral_smul, hΦint]
          exact mul_one _
    have hdist (x y : X) : dist (x - y) x = ‖y‖ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    have hsmG (x : X) : |(∫ y, Φ y * G (x - y) ∂μ) - G x| ≤ ε / 2 := by
      rw [← Real.norm_eq_abs]
      apply hsmooth G hGs.continuous x
      intro y hy
      have hh := h₁ (a := x - y) (b := x) (by rw [hdist]; exact hy.trans_le (min_le_left _ _))
      rw [dist_eq_norm] at hh
      exact hh.le
    have hsmDG (x : X) : ‖(∫ y, Φ y • DG (x - y) ∂μ) - DG x‖ ≤ ε / 2 := by
      apply hsmooth DG hDG x
      intro y hy
      have hh := h₂ (a := x - y) (b := x) (by rw [hdist]; exact hy.trans_le (min_le_right _ _))
      rw [dist_eq_norm] at hh
      exact hh.le
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    have hLD (a : ℝ) (b : X →L[ℝ] ℝ) : ContinuousLinearMap.precompR X L a b = a • b := by
      ext v
      rfl
    let C : X → ℝ := fun x => ∫ y, G y * Φ (x - y) ∂μ
    have hC : convolution G Φ L μ = C := rfl
    have hCswap : convolution Φ G L μ = C := by
      funext x
      change (∫ y, Φ y * G (x - y) ∂μ) = ∫ y, G y * Φ (x - y) ∂μ
      rw [← integral_sub_left_eq_self (fun y => G y * Φ (x - y)) μ x]
      change (∫ y : X, Φ y * G (x - y) ∂μ) = ∫ y : X, G (x - y) * Φ (x - (x - y)) ∂μ
      simp only [sub_sub_cancel, mul_comm]
    have hGi : Integrable G μ := hGs.continuous.integrable_of_hasCompactSupport hGc
    have hΦi : Integrable Φ μ := hΦs.continuous.integrable_of_hasCompactSupport hΦc
    have hΦ1 : ContDiff ℝ 1 Φ := hΦs.of_le (by simp)
    have hG1 : ContDiff ℝ 1 G := hGs.of_le (by simp)
    have hCd (x : X) : fderiv ℝ C x = ∫ y, G y • D (x - y) ∂μ := by
      rw [← hC, (hΦc.hasFDerivAt_convolution_right L hGi.locallyIntegrable hΦ1 x).fderiv]
      change (∫ y, ContinuousLinearMap.precompR X L (G y) (D (x - y)) ∂μ) = _
      simp only [hLD]
    have hCdswap (x : X) : fderiv ℝ C x = ∫ y, Φ y • DG (x - y) ∂μ := by
      rw [← hCswap, (hGc.hasFDerivAt_convolution_right L hΦi.locallyIntegrable hG1 x).fderiv]
      change (∫ y, ContinuousLinearMap.precompR X L (Φ y) (DG (x - y)) ∂μ) = _
      simp only [hLD]
    have hCnear (x : X) : |C x - G x| ≤ ε / 2 := by
      rw [← hCswap]
      exact hsmG x
    have hCdnear (x : X) : ‖fderiv ℝ C x - DG x‖ ≤ ε / 2 := by
      rw [hCdswap]
      exact hsmDG x
    let i₀ : Fin n := ⟨0, hn⟩
    let q : Fin N → Fin n → E → ℝ := fun a i v => ρ (v - z a i)
    let u : Fin N → Fin n → E → ℝ :=
      fun a i v => if i = i₀ then c a * q a i v else q a i v
    have hqs (a : Fin N) (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (q a i) := by
      have hid : ContDiff ℝ (⊤ : ℕ∞) (fun v : E => v) :=
        (ContinuousLinearMap.id ℝ E).contDiff
      exact hρs.comp (hid.sub contDiff_const)
    have hqc (a : Fin N) (i : Fin n) : HasCompactSupport (q a i) := by
      have hsub : Function.support (q a i) ⊆ Metric.closedBall (z a i) r := by
        intro v hv
        have hv' : v - z a i ∈ Function.support ρ := hv
        rw [hρsupp, Metric.mem_ball, dist_zero_right] at hv'
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hv'.le
      exact (isCompact_closedBall (z a i) r).of_isClosed_subset isClosed_closure
        (closure_minimal hsub Metric.isClosed_closedBall)
    have hu (a : Fin N) (i : Fin n) :
        ContDiff ℝ (⊤ : ℕ∞) (u a i) ∧ HasCompactSupport (u a i) := by
      by_cases hi : i = i₀
      · simp only [u, if_pos hi]
        have hcst : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E => c a) := contDiff_const
        have hmul : HasCompactSupport ((fun _ : E => c a) * q a i) := (hqc a i).mul_left
        exact ⟨hcst.mul (hqs a i), hmul⟩
      · simpa only [u, if_neg hi] using And.intro (hqs a i) (hqc a i)
    have hprod (a : Fin N) (x : X) : (∏ i, u a i (x i)) = c a * Φ (x - z a) := by
      let s := (Finset.univ : Finset (Fin n)).erase i₀
      have he : (∏ i ∈ s, u a i (x i)) = ∏ i ∈ s, q a i (x i) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp only [u, if_neg hne]
      calc
        _ = u a i₀ (x i₀) * ∏ i ∈ s, u a i (x i) :=
          (Finset.mul_prod_erase Finset.univ (fun i => u a i (x i)) (Finset.mem_univ i₀)).symm
        _ = c a * (q a i₀ (x i₀) * ∏ i ∈ s, q a i (x i)) := by
          rw [he]
          simp only [u, if_pos rfl, mul_assoc]
        _ = c a * Φ (x - z a) := by
          congr 1
          exact Finset.mul_prod_erase Finset.univ (fun i => q a i (x i)) (Finset.mem_univ i₀)
    have hsum_apply (x : X) : (∑ a, ∏ i, u a i (x i)) = ∑ a, c a * Φ (x - z a) :=
      Finset.sum_congr rfl (fun a _ => hprod a x)
    have hsum : (fun x : X => ∑ a, ∏ i, u a i (x i)) =
        (fun x : X => ∑ a, c a * Φ (x - z a)) := funext hsum_apply
    have hsd (x : X) : fderiv ℝ (fun y : X => ∑ a, c a * Φ (y - z a)) x =
        ∑ a, c a • D (x - z a) := by
      have hfa (a : Fin N) : HasFDerivAt (fun y : X => c a * Φ (y - z a))
          (c a • D (x - z a)) x := by
        have ht : HasFDerivAt (fun y : X => y - z a) (ContinuousLinearMap.id ℝ X) x :=
          (hasFDerivAt_id x).sub_const (z a)
        have hp : HasFDerivAt Φ (D (x - z a)) (x - z a) :=
          (hΦs.differentiable (by simp) (x - z a)).hasFDerivAt
        have hpt : HasFDerivAt (fun y : X => Φ (y - z a)) (D (x - z a)) x := by
          simpa only [ContinuousLinearMap.comp_id] using hp.comp x ht
        exact hpt.const_smul (c a)
      have hs : HasFDerivAt (fun y : X => ∑ a, c a * Φ (y - z a))
          (∑ a, c a • D (x - z a)) x := HasFDerivAt.fun_sum (fun a _ => hfa a)
      exact hs.fderiv
    refine ⟨N, u, hu, ?_⟩
    intro x
    rw [hsum, hsd]
    obtain ⟨hv, hd⟩ := hquad x
    change |(∑ a, c a * Φ (x - z a)) - C x| ≤ ε / 2 at hv
    change ‖(∑ a, c a • D (x - z a)) - (∫ y, G y • D (x - y) ∂μ)‖ ≤ ε / 2 at hd
    rw [← hCd x] at hd
    constructor
    · rw [hsum_apply x]
      let S : ℝ := ∑ a, c a * Φ (x - z a)
      change |S - G x| ≤ ε
      calc
        |S - G x| = |(S - C x) + (C x - G x)| := by rw [sub_add_sub_cancel]
        _ ≤ |S - C x| + |C x - G x| := by
          simpa only [Real.norm_eq_abs] using norm_add_le (S - C x) (C x - G x)
        _ ≤ ε / 2 + ε / 2 := add_le_add hv (hCnear x)
        _ = ε := by ring
    · let S : X →L[ℝ] ℝ := ∑ a, c a • D (x - z a)
      change ‖S - DG x‖ ≤ ε
      calc
        ‖S - DG x‖ = ‖(S - fderiv ℝ C x) + (fderiv ℝ C x - DG x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖S - fderiv ℝ C x‖ + ‖fderiv ℝ C x - DG x‖ := norm_add_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hd (hCdnear x)
        _ = ε := by ring
  have hε (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := by positivity
  choose m g hg hbound using fun k : ℕ => approx _ (hε k)
  exact ⟨m, g, hg, hbound⟩
  /- @proof-region region.target-node.session.49055a195ca49fe5 end -/

end

end Statlib.Imported

