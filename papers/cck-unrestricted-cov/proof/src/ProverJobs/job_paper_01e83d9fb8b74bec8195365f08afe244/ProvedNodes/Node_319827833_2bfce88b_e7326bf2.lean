import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_1780364074_a72177c1_fa09a53e
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_263990347_d47b94e5_1fc866e7

namespace PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem angular_direct_pair_bound_2bfce88b : ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n m r : ℕ) (U : Fin m → g2Space r)
        (X : Fin n → Ω → g2Space r) (G : Ω → g2Space r)
        (delta ell tauSq : ℝ),
        0 < m → 0 < r →
        (∀ j : Fin m, ‖U j‖ = 1) →
        (∀ i : Fin n, Measurable (X i)) →
        (∀ i : Fin n, MemLp (X i) 2 P) →
        (∀ i : Fin n, (∫ ω, X i ω ∂P) = 0) →
        Measurable G → IsGaussian (Measure.map G P) →
        (∫ ω, G ω ∂P) = 0 →
        iIndepFun (Sum.elim X (fun _ : Unit => G)) P →
        0 ≤ delta → 0 < ell → 8 * delta ≤ ell →
        (∀ i : Fin n, ∀ᵐ ω ∂P, g2Envelope U (X i ω) ≤ 2 * delta) →
        (1 : ℝ) / 2 ≤ tauSq → tauSq ≤ 5 / 4 →
        let Y : Ω → g2Space r := fun ω => (∑ i : Fin n, X i ω) + G ω
        (∀ a c : Fin r,
          covariance (fun ω => Y ω a) (fun ω => Y ω c) P =
            if a = c then tauSq else 0) →
        ∀ (q : ℕ) (Z z w d : Fin q → Ω → g2Space r),
          (∀ i : Fin q, Measurable (Z i) ∧ Measurable (z i) ∧ Measurable (w i)) →
          IndepFun (fun (ω : Ω) (i : Fin q) => (Z i ω, z i ω, w i ω)) Y P →
          (∀ i : Fin q, ∀ᵐ ω ∂P,
            g2Envelope U (Z i ω) ≤ delta ∧ g2Envelope U (z i ω) ≤ delta ∧
              g2Envelope U (w i ω) ≤ delta) →
          (∀ i : Fin q, MemLp (z i) 2 P ∧ MemLp (w i) 2 P) →
          (∀ a c : Fin r,
            (∑ i : Fin q, ∫ ω, z i ω a * z i ω c ∂P) = (if a = c then 1 else 0) ∧
            (∑ i : Fin q, ∫ ω, w i ω a * w i ω c ∂P) = (if a = c then 1 else 0)) →
          (∀ i : Fin q, Measurable (d i)) →
          (∀ i : Fin q, ∀ᵐ ω ∂P, g2Envelope U (d i ω) ≤ 4 * delta) →
          ∀ (b : Fin m → ℝ) (j k : Fin m),
            let nu := g2Angle U j k
            let Rjk : ℝ := ∑ i : Fin q, ∫ ω,
              g2PairIntegrand U b ell j k (Y ω + d i ω) (Z i ω) (z i ω) (w i ω) ∂P
            (nu = 0 → Rjk = 0) ∧ (0 < nu → |Rjk| ≤ K * delta ^ (2 : ℕ) * nu / ell ^ (2 : ℕ)) := by
  /- @proof-region region.target-node.session.e7fa6152629580be begin -/
  obtain ⟨C, hC, hconc⟩ := logistic_weight_concentration_d47b94e5.{u_1}
  refine ⟨224 * Real.exp 3 * C, by positivity, ?_⟩
  intro Ω _ P _ n m r U X G delta ell tauSq hm hr hU hX hXlp hX0 hG hGg hG0 hi hdelta hell hwidth hXbd htlo hthi Y hcov
  intro q Z z w d hmeas hind hbd hlp hmom hd hdBd b j k nu R
  let W : g2Space r → ℝ := fun x => g2Smoother U b ell x * g2Pi U b ell j x * g2Pi U b ell k x
  obtain ⟨_, hdiff, ⟨M, hM⟩, hshift, hderiv⟩ := logistic_weight_differentials_a72177c1 U b ell hm hr hU hell
  have hconcW (hn : 0 < nu) : (∫ ω, W (Y ω) ∂P) ≤ C * ell ^ 2 / nu := by
    simpa only [add_zero] using
      (hconc P n m r U X G delta ell tauSq hm hr hU hX hXlp hX0 hG hGg hG0 hi
        hdelta hell hwidth hXbd htlo hthi hcov b 0).2 j k hn
  have hW (x : g2Space r) : 0 ≤ W x := by
    unfold W g2Pi g2Smoother g2FaceExp
    positivity
  have hdot (x y : g2Space r) : g2Dot x y = inner ℝ x y := by
    rw [PiLp.inner_apply]
    unfold g2Dot
    apply Finset.sum_congr rfl
    intro a _
    change x a * y a = y a * x a
    ring
  let rho := g2Dot (U j) (U k)
  let c := 1 - |rho|
  let eta : ℝ := if 0 ≤ rho then 1 else -1
  let v := U j - eta • U k
  have hrho : |rho| ≤ 1 := by
    simpa only [rho, hdot, hU, mul_one] using abs_real_inner_le_norm (U j) (U k)
  have hc : 0 ≤ c := sub_nonneg.mpr hrho
  have heta : |eta| = 1 ∧ eta ^ 2 = 1 ∧ eta * rho = |rho| ∧ eta * |rho| = rho := by
    by_cases h : 0 ≤ rho
    · simp [eta, h, abs_of_nonneg h]
    · simp [eta, h, abs_of_neg (lt_of_not_ge h)]
  have hv : ‖v‖ ^ 2 = 2 * c := by
    rw [show v = U j - eta • U k from rfl, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, heta.1, hU, hU,
      one_mul, ← hdot]
    change 1 ^ 2 - 2 * (eta * rho) + 1 ^ 2 = 2 * c
    rw [heta.2.2.1]
    dsimp [c]
    ring
  have hB (s t : g2Space r) : g2Bilinear U j k s t =
      eta * (c * (g2Dot (U j) s * g2Dot (U j) t + g2Dot (U k) s * g2Dot (U k) t) -
        g2Dot v s * g2Dot v t) := by
    have hvdot (y : g2Space r) : g2Dot v y = g2Dot (U j) y - eta * g2Dot (U k) y := by
      simp only [v, hdot, inner_sub_left, real_inner_smul_left]
    rw [hvdot, hvdot]
    change _ + _ - rho * (_ + _) = _
    by_cases h : 0 ≤ rho
    · simp only [eta, if_pos h, c, abs_of_nonneg h]
      ring
    · simp only [eta, if_neg h, c, abs_of_neg (lt_of_not_ge h)]
      ring
  have hnuSq : nu ^ 2 = c * (1 + |rho|) := by
    have ht : |rho| ^ 2 = rho ^ 2 := by
      by_cases hh : 0 ≤ rho
      · rw [abs_of_nonneg hh]
      · rw [abs_of_neg (lt_of_not_ge hh)]; ring
    have hnn : 0 ≤ 1 - rho ^ 2 := by
      rw [← ht]
      nlinarith [abs_nonneg rho, mul_nonneg hc (show 0 ≤ 1 + |rho| by positivity),
        show c = 1 - |rho| from rfl]
    change (Real.sqrt (1 - rho ^ 2)) ^ 2 = _
    rw [Real.sq_sqrt hnn, ← ht]
    dsimp [c]
    ring
  constructor
  · intro hn
    have hc0 : c = 0 := by
      have ht : 0 < 1 + |rho| := by positivity
      rw [hn, zero_pow (by decide)] at hnuSq
      exact (mul_eq_zero.mp hnuSq.symm).resolve_right ht.ne'
    have hv0 : v = 0 := by
      apply norm_eq_zero.mp
      rw [hc0, mul_zero] at hv
      nlinarith [norm_nonneg v]
    have hzero (s t : g2Space r) : g2Bilinear U j k s t = 0 := by
      rw [hB, hc0, hv0]
      simp [hdot]
    simp [R, g2PairIntegrand, hzero]
  · intro hn
    have hprojLp (F : Ω → g2Space r) (hF : MemLp F 2 P) (e : g2Space r) :
        MemLp (fun ω => g2Dot e (F ω)) 2 P := by
      simpa only [hdot, innerSL_apply_apply] using hF.continuousLinearMap_comp (innerSL ℝ e)
    have hsq (F : Fin q → Ω → g2Space r) (hF : ∀ i, MemLp (F i) 2 P)
        (hM : ∀ a l : Fin r, (∑ i : Fin q, ∫ ω, F i ω a * F i ω l ∂P) =
          if a = l then 1 else 0) (e : g2Space r) :
        (∑ i : Fin q, ∫ ω, (g2Dot e (F i ω)) ^ 2 ∂P) = ‖e‖ ^ 2 := by
      have hcoord (i : Fin q) (a : Fin r) : MemLp (fun ω => F i ω a) 2 P :=
        (hF i).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) a)
      let A (i : Fin q) (a l : Fin r) (ω : Ω) :=
        (e a * e l) * (F i ω a * F i ω l)
      have hA (i : Fin q) (a l : Fin r) : Integrable (A i a l) P :=
        ((hcoord i a).integrable_mul (hcoord i l)).const_mul (e a * e l)
      have hrow (i : Fin q) (a : Fin r) :
          (∫ ω, ∑ l : Fin r, A i a l ω ∂P) = ∑ l : Fin r, ∫ ω, A i a l ω ∂P :=
        integral_finset_sum _ (fun l _ => hA i a l)
      have hmat (i : Fin q) : (∫ ω, (g2Dot e (F i ω)) ^ 2 ∂P) =
          ∑ a : Fin r, ∑ l : Fin r, (e a * e l) * (∫ ω, F i ω a * F i ω l ∂P) := by
        have heq (ω : Ω) : (g2Dot e (F i ω)) ^ 2 = ∑ a : Fin r, ∑ l : Fin r, A i a l ω := by
          rw [pow_two, g2Dot, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro l _
          dsimp [A]
          ring
        simp_rw [heq]
        rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun l _ => hA i a l))]
        simp_rw [hrow, A, integral_const_mul]
      simp_rw [hmat]
      rw [Finset.sum_comm]
      calc
        _ = ∑ a : Fin r, ∑ l : Fin r, (e a * e l) * (∑ i : Fin q, ∫ ω, F i ω a * F i ω l ∂P) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
        _ = ‖e‖ ^ 2 := by
          simp_rw [hM, mul_ite, mul_one, mul_zero]
          rw [← real_inner_self_eq_norm_sq, ← hdot]
          unfold g2Dot
          simp
    have hprod (e : g2Space r) (i : Fin q) :
        Integrable (fun ω => g2Dot e (z i ω) * g2Dot e (w i ω)) P :=
      (hprojLp _ (hlp i).1 e).integrable_mul (hprojLp _ (hlp i).2 e)
    have hmass (e : g2Space r) :
        (∑ i : Fin q, ∫ ω, |g2Dot e (z i ω) * g2Dot e (w i ω)| ∂P) ≤ ‖e‖ ^ 2 := by
      have hs (F : Fin q → Ω → g2Space r) (hF : ∀ i, MemLp (F i) 2 P) (i : Fin q) :
          Integrable (fun ω => (g2Dot e (F i ω)) ^ 2) P := by
        have ht := hprojLp (F i) (hF i) e
        exact (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mp ht
      calc
        _ ≤ ∑ i : Fin q, (1 / 2 : ℝ) * ((∫ ω, (g2Dot e (z i ω)) ^ 2 ∂P) +
            (∫ ω, (g2Dot e (w i ω)) ^ 2 ∂P)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [← integral_add (hs z (fun i => (hlp i).1) i) (hs w (fun i => (hlp i).2) i),
            ← integral_const_mul]
          apply integral_mono_ae (hprod e i).abs
            (((hs z (fun i => (hlp i).1) i).add (hs w (fun i => (hlp i).2) i)).const_mul _)
          exact Filter.Eventually.of_forall fun ω => by
            change |g2Dot e (z i ω) * g2Dot e (w i ω)| ≤ _
            rw [abs_mul]
            change _ ≤ (1 / 2 : ℝ) * ((g2Dot e (z i ω)) ^ 2 + (g2Dot e (w i ω)) ^ 2)
            nlinarith [sq_nonneg (|g2Dot e (z i ω)| - |g2Dot e (w i ω)|),
              sq_abs (g2Dot e (z i ω)), sq_abs (g2Dot e (w i ω))]
        _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib,
            hsq z (fun i => (hlp i).1) (fun a l => (hmom a l).1) e,
            hsq w (fun i => (hlp i).2) (fun a l => (hmom a l).2) e]
          ring
    let A (e : g2Space r) (i : Fin q) (ω : Ω) := g2Dot e (z i ω) * g2Dot e (w i ω)
    let B (i : Fin q) (ω : Ω) := g2Bilinear U j k (z i ω) (w i ω)
    have hBi (i : Fin q) : Integrable (B i) P := by
      have h := ((((hprod (U j) i).add (hprod (U k) i)).const_mul c).sub
        (hprod v i)).const_mul eta
      simpa only [B, hB] using h
    have hBmass : (∑ i : Fin q, ∫ ω, |B i ω| ∂P) ≤ 4 * c := by
      have hb (i : Fin q) : (∫ ω, |B i ω| ∂P) ≤
          c * ((∫ ω, |A (U j) i ω| ∂P) + (∫ ω, |A (U k) i ω| ∂P)) +
            (∫ ω, |A v i ω| ∂P) := by
        have hp : Integrable (fun ω => c * (|A (U j) i ω| + |A (U k) i ω|)) P :=
          ((hprod (U j) i).abs.add (hprod (U k) i).abs).const_mul c
        have ht : Integrable (fun ω => |A v i ω|) P := (hprod v i).abs
        have heq : (∫ ω, c * (|A (U j) i ω| + |A (U k) i ω|) + |A v i ω| ∂P) =
            c * ((∫ ω, |A (U j) i ω| ∂P) + (∫ ω, |A (U k) i ω| ∂P)) +
              (∫ ω, |A v i ω| ∂P) := by
          rw [integral_add hp ht, integral_const_mul,
            integral_add (hprod (U j) i).abs (hprod (U k) i).abs]
        rw [← heq]
        apply integral_mono_ae (hBi i).abs (hp.add ht)
        exact Filter.Eventually.of_forall fun ω => by
          change |B i ω| ≤ c * (|A (U j) i ω| + |A (U k) i ω|) + |A v i ω|
          change |g2Bilinear U j k (z i ω) (w i ω)| ≤ _
          rw [hB, abs_mul, heta.1, one_mul]
          refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_mul, abs_of_nonneg hc]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hc
      calc
        _ ≤ ∑ i : Fin q, (c * ((∫ ω, |A (U j) i ω| ∂P) + (∫ ω, |A (U k) i ω| ∂P)) +
            (∫ ω, |A v i ω| ∂P)) := Finset.sum_le_sum fun i _ => hb i
        _ = c * ((∑ i : Fin q, ∫ ω, |A (U j) i ω| ∂P) + (∑ i : Fin q, ∫ ω, |A (U k) i ω| ∂P)) +
            (∑ i : Fin q, ∫ ω, |A v i ω| ∂P) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ c * (‖U j‖ ^ 2 + ‖U k‖ ^ 2) + ‖v‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hmass _) (hmass _)) hc) (hmass _)
        _ = _ := by rw [hU, hU, hv]; ring
    have hYm : Measurable Y := (Finset.measurable_sum _ (fun i _ => hX i)).add hG
    have hWc : Continuous W := (hdiff j k).continuous
    have hWnorm (x : g2Space r) : ‖W x‖ ≤ M := by
      simpa only [norm_iteratedFDeriv_zero] using (hM 0 (by decide) x).2 j k
    have hWY : Integrable (fun ω => W (Y ω)) P :=
      (integrable_const M).mono' (hWc.measurable.comp hYm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => hWnorm (Y ω))
    have hBW (i : Fin q) : Integrable (fun ω => |B i ω| * W (Y ω)) P := by
      apply ((hBi i).abs.const_mul M).mono' ((hBi i).abs.aestronglyMeasurable.mul hWY.aestronglyMeasurable)
      exact Filter.Eventually.of_forall fun ω => by
        change ‖|B i ω| * W (Y ω)‖ ≤ M * |B i ω|
        rw [norm_mul, Real.norm_eq_abs, abs_abs, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hWnorm (Y ω)) (abs_nonneg _)
    have hBc : Continuous (fun p : g2Space r × g2Space r => g2Bilinear U j k p.1 p.2) := by
      unfold g2Bilinear
      simp only [hdot]
      fun_prop
    have hfactor (i : Fin q) : (∫ ω, |B i ω| * W (Y ω) ∂P) =
        (∫ ω, |B i ω| ∂P) * (∫ ω, W (Y ω) ∂P) := by
      let F (p : Fin q → g2Space r × g2Space r × g2Space r) := |g2Bilinear U j k (p i).2.1 (p i).2.2|
      have hmF : Measurable F := by
        exact hBc.abs.measurable.comp (measurable_pi_apply i).snd
      have hh : IndepFun (fun ω => |B i ω|) (fun ω => W (Y ω)) P :=
        hind.comp hmF hWc.measurable
      exact hh.integral_mul_eq_mul_integral (hBi i).abs.aestronglyMeasurable hWY.aestronglyMeasurable
    let I (i : Fin q) (ω : Ω) :=
      g2PairIntegrand U b ell j k (Y ω + d i ω) (Z i ω) (z i ω) (w i ω)
    let L : ℝ := 56 * Real.exp 3 * delta ^ 2 / ell ^ 4
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have henv (x : g2Space r) : 0 ≤ g2Envelope U x := by
      unfold g2Envelope
      exact (abs_nonneg (g2Dot (U j) x)).trans
        (le_ciSup (Set.finite_range (fun l : Fin m => |g2Dot (U l) x|)).bddAbove j)
    have hpoint (i : Fin q) : ∀ᵐ ω ∂P, |I i ω| ≤ L * (|B i ω| * W (Y ω)) := by
      filter_upwards [hbd i, hdBd i] with ω hω hωd
      have hpow : g2Envelope U (Z i ω) ^ 2 ≤ delta ^ 2 :=
        (sq_le_sq₀ (henv _) hdelta).mpr hω.1
      have hex : Real.exp (5 * g2Envelope U (d i ω) / ell) ≤ Real.exp 3 := by
        apply Real.exp_le_exp.mpr
        apply (div_le_iff₀ hell).mpr
        linarith
      have hsh : W (Y ω + d i ω) ≤ Real.exp 3 * W (Y ω) :=
        ((hshift (Y ω) (d i ω)).2 j k).trans (mul_le_mul_of_nonneg_right hex (hW _))
      have hD : |g2Directional (Z i ω) (g2Directional (Z i ω) W) (Y ω + d i ω)| ≤
          28 * delta ^ 2 * (ell ^ 2)⁻¹ * (Real.exp 3 * W (Y ω)) := by
        refine (hderiv (Y ω + d i ω) (Z i ω) j k).trans ?_
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
        · exact hsh
        · exact hW _
        · positivity
      change |(2 / ell ^ 2) * B i ω *
        g2Directional (Z i ω) (g2Directional (Z i ω) W) (Y ω + d i ω)| ≤ _
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) / ell ^ 2 by positivity)]
      calc
        _ ≤ (2 / ell ^ 2) * |B i ω| * (28 * delta ^ 2 * (ell ^ 2)⁻¹ * (Real.exp 3 * W (Y ω))) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
        _ = _ := by dsimp [L]; field_simp [hell.ne']; ring
    have hfd : ContDiff ℝ 2 (fderiv ℝ W) := (hdiff j k).fderiv_right (by decide)
    have hDc : Continuous (fun p : g2Space r × g2Space r =>
        g2Directional p.2 (g2Directional p.2 W) p.1) := by
      have heq (p : g2Space r × g2Space r) :
          g2Directional p.2 (g2Directional p.2 W) p.1 =
            (fderiv ℝ (fderiv ℝ W) p.1 p.2) p.2 := by
        unfold g2Directional
        rw [fderiv_clm_apply ((hfd.differentiable (by decide)) p.1) (differentiableAt_const p.2)]
        change (((fderiv ℝ W p.1).comp (fderiv ℝ (Function.const (g2Space r) p.2) p.1)) + _) p.2 = _
        simp [fderiv_const, ContinuousLinearMap.flip_apply]
      simp_rw [heq]
      exact (((hfd.continuous_fderiv (by decide)).comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
    have hIi (i : Fin q) : Integrable (I i) P := by
      have hbm : Measurable (B i) := hBc.measurable.comp ((hmeas i).2.1.prodMk (hmeas i).2.2)
      have hDm : Measurable (fun ω => g2Directional (Z i ω) (g2Directional (Z i ω) W) (Y ω + d i ω)) :=
        hDc.measurable.comp ((hYm.add (hd i)).prodMk (hmeas i).1)
      have hIm : Measurable (I i) := (hbm.const_mul _).mul hDm
      exact ((hBW i).const_mul L).mono' hIm.aestronglyMeasurable (by
        simpa only [Real.norm_eq_abs] using hpoint i)
    have hbound (i : Fin q) : |∫ ω, I i ω ∂P| ≤
        L * ((∫ ω, |B i ω| ∂P) * ∫ ω, W (Y ω) ∂P) := by
      calc
        _ ≤ ∫ ω, |I i ω| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, L * (|B i ω| * W (Y ω)) ∂P :=
          integral_mono_ae (hIi i).abs ((hBW i).const_mul L) (hpoint i)
        _ = _ := by rw [integral_const_mul, hfactor]
    have hIW : 0 ≤ (∫ ω, W (Y ω) ∂P) := integral_nonneg (fun ω => hW (Y ω))
    have hcnu : c ≤ nu ^ 2 := by
      rw [hnuSq]
      nlinarith [mul_nonneg hc (abs_nonneg rho)]
    have hcdiv : c / nu ≤ nu := (div_le_iff₀ hn).mpr (by simpa only [pow_two] using hcnu)
    change |∑ i : Fin q, ∫ ω, I i ω ∂P| ≤ _
    calc
      _ ≤ ∑ i : Fin q, |∫ ω, I i ω ∂P| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin q, L * ((∫ ω, |B i ω| ∂P) * ∫ ω, W (Y ω) ∂P) :=
        Finset.sum_le_sum fun i _ => hbound i
      _ = L * ((∑ i : Fin q, ∫ ω, |B i ω| ∂P) * ∫ ω, W (Y ω) ∂P) := by
        rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ L * ((4 * c) * (C * ell ^ 2 / nu)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul hBmass (hconcW hn) hIW (by positivity)) hL
      _ = (224 * Real.exp 3 * C * delta ^ 2 / ell ^ 2) * (c / nu) := by
        dsimp [L]
        field_simp [hell.ne', hn.ne']
        ring
      _ ≤ (224 * Real.exp 3 * C * delta ^ 2 / ell ^ 2) * nu :=
        mul_le_mul_of_nonneg_left hcdiv (by positivity)
      _ = _ := by ring
  /- @proof-region region.target-node.session.e7fa6152629580be end -/

end Statlib.Imported

