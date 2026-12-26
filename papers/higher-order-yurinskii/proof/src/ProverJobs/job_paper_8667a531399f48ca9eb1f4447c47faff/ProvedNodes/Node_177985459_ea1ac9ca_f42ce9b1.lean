import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_3697457315_2b453580_0efee013
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_637773619_f0f31411_80ecf392

namespace PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem bounded_continuous_gaussian_kernel_jet_ea1ac9ca : ∀ (d : ℕ) (hd : 0 < d) (sigma : ℝ) (hsigma : 0 < sigma)
    (g : (Fin d → ℝ) → ℝ) (hg : Continuous g)
    (hgBound : ∀ u : Fin d → ℝ, |g u| ≤ 1),
    let q : ℝ → ℝ := fun t => Real.exp (-(t ^ (2 : ℕ)) / 2)
    let H : ℕ → ℝ → ℝ := fun r t =>
      (-1 : ℝ) ^ r * Real.exp (t ^ (2 : ℕ) / 2) * iteratedDeriv r q t
    let T : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun a x =>
      (sigma ^ yurinskiiDegree a)⁻¹ *
        (∫ z : Fin d → ℝ, g (x + sigma • z) * (∏ i : Fin d, H (a i) (z i))
          ∂(yurinskiiStdGaussian d))
    ∀ a : Fin d → ℕ, ContDiff ℝ (⊤ : ℕ∞) (T a) ∧
      ∀ (j : Fin d) (x : Fin d → ℝ),
        HasDerivAt (fun t : ℝ => T a (x + t • (Pi.single j 1 : Fin d → ℝ)))
          (T (a + (Pi.single j 1 : Fin d → ℕ)) x) 0 := by
  /- @proof-region region.target-node.session.1951abb40a03707e begin -/
  classical
  intro d hd sigma hsigma g hg hgBound q H T
  have hq (x : ℝ) : HasDerivAt q (-x * q x) x := by
    have h := ((((hasDerivAt_id x).pow 2).neg).div_const (2 : ℝ)).exp
    convert h using 1 <;> simp [q, id] <;> ring
  have hp (r : ℕ) : ∃ p : Polynomial ℝ, iteratedDeriv r q = fun x => p.eval x * q x := by
    induction r with
    | zero => exact ⟨1, by simp [iteratedDeriv_zero]⟩
    | succ r ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p.derivative - Polynomial.X * p, ?_⟩
      rw [iteratedDeriv_succ, hp]
      funext x
      have h : HasDerivAt (fun t => p.eval t * q t)
          (p.derivative.eval x * q x + p.eval x * (-x * q x)) x :=
        (p.hasDerivAt x).mul (hq x)
      rw [h.deriv]
      simp
      ring
  let V := Fin d → ℝ
  let μ : Measure V := volume
  let D := fun r => iteratedDeriv r q
  have hD (r : ℕ) (t : ℝ) : HasDerivAt (D r) (D (r+1) t) t := by
    obtain ⟨p, he⟩ := hp r
    have h : HasDerivAt (D r) (p.derivative.eval t * q t + p.eval t * (-t * q t)) t := by
      change HasDerivAt (iteratedDeriv r q) _ t
      rw [he]
      exact (p.hasDerivAt t).mul (hq t)
    have hs : D (r+1) t = deriv (D r) t := congrFun iteratedDeriv_succ t
    rw [hs, h.deriv]
    exact h
  have hDc (r : ℕ) : Continuous (D r) := continuous_iff_continuousAt.mpr fun t => (hD r t).continuousAt
  let A : (Fin d → ℕ) → V → V → ℝ := fun a x z =>
    g (sigma • z) * ∏ i, D (a i) (z i - x i / sigma)
  have hAc (a : Fin d → ℕ) (x : V) : Continuous (A a x) := by
    apply (hg.comp (continuous_const.smul continuous_id)).mul
    exact continuous_finset_prod _ fun i _ =>
      (hDc (a i)).comp ((continuous_apply i).sub continuous_const)
  have hbound (R : ℝ) (hR : 0 < R) (a : Fin d → ℕ) :
      ∃ b : V → ℝ, Integrable b μ ∧ (∀ z, 0 ≤ b z) ∧
        ∀ x z : V, ‖x‖ < R → ‖A a x z‖ ≤ b z := by
    obtain ⟨C, _, hI, hP, hB⟩ :=
      integrable_bound_translated_gaussian_deriv_prod_2b453580 d a sigma R hsigma hR
        (fun r => by obtain ⟨p, he⟩ := hp r; exact ⟨p, congrFun he⟩)
    refine ⟨_, by simpa only [μ, volume_pi] using hI, hP, ?_⟩
    intro x z hx
    change ‖g (sigma • z) * (∏ i, D (a i) (z i - x i / sigma))‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hgBound _)).trans (hB x z hx)
  have hAi (a : Fin d → ℕ) (x : V) : Integrable (A a x) μ := by
    obtain ⟨b, hb, hbp, hba⟩ := hbound (‖x‖ + 1) (by positivity) a
    apply hb.mono' (hAc a x).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => hba x z (by linarith)
  let e : Fin d → V →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let E : Fin d → (Fin d → ℕ) := fun j => Pi.single j 1
  let L : ℝ → ℝ := fun c => (-1 / sigma) * c
  let B : (Fin d → ℕ) → V → V → V →L[ℝ] ℝ := fun a x z =>
    ∑ i, L (A (a + E i) x z) • e i
  have hAx (a : Fin d → ℕ) (x z : V) : HasFDerivAt (fun y => A a y z) (B a x z) x := by
    let f : Fin d → V → ℝ := fun i y => D (a i) (z i - y i / sigma)
    let f' : Fin d → V →L[ℝ] ℝ := fun i => L (D (a i + 1) (z i - x i / sigma)) • e i
    have hf (i : Fin d) : HasFDerivAt (f i) (f' i) x := by
      have he : HasFDerivAt (fun y : V => z i - y i / sigma) ((-1 / sigma) • e i) x := by
        have h : HasFDerivAt (fun y : V => z i - sigma⁻¹ * e i y)
            (-(sigma⁻¹ • e i)) x := ((e i).hasFDerivAt.const_mul sigma⁻¹).const_sub _
        convert h using 1
        · funext y
          change z i - y i / sigma = z i - sigma⁻¹ * y i
          rw [div_eq_mul_inv, mul_comm (y i)]
        · rw [show (-1 : ℝ) / sigma = -(sigma⁻¹) by simp [div_eq_mul_inv]]
          exact neg_smul (sigma⁻¹ : ℝ) (e i)
      have h := (hD (a i) (z i - x i / sigma)).comp_hasFDerivAt x he
      simpa [f, f', L, smul_smul, mul_comm] using h
    have hh := (HasFDerivAt.finset_prod (u := Finset.univ) (fun i _ => hf i)).const_mul (g (sigma • z))
    convert hh using 1
    change B a x z = _
    rw [show B a x z = ∑ i, L (A (a + E i) x z) • e i from rfl, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [f', smul_smul]
    congr 1
    have hprod : (∏ j, D ((a + E i) j) (z j - x j / sigma)) =
        (∏ j ∈ Finset.univ.erase i, f j x) * D (a i + 1) (z i - x i / sigma) := by
      rw [← Finset.prod_erase_mul Finset.univ _ hi]
      simp only [Pi.add_apply, E, Pi.single_eq_same]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Pi.single_eq_of_ne hji, f]
    simp only [A, L, hprod, f]
    ring
  let I : (Fin d → ℕ) → V → ℝ := fun a x => ∫ z, A a x z ∂μ
  let J : (Fin d → ℕ) → V → V →L[ℝ] ℝ := fun a x =>
    ∑ i, L (I (a + E i) x) • e i
  have hIx (a : Fin d → ℕ) (x : V) : HasFDerivAt (I a) (J a x) x := by
    have hR : 0 < ‖x‖ + 1 := by positivity
    choose b hb hbpos hbmaj using fun i : Fin d => hbound (‖x‖ + 1) hR (a + E i)
    let w : Fin d → ℝ := fun i => ‖(-1 : ℝ) / sigma‖ * ‖e i‖
    let bound : V → ℝ := fun z => ∑ i, w i * b i z
    have hbi : Integrable bound μ := integrable_finset_sum _ (fun i _ => (hb i).const_mul (w i))
    have hterm (i : Fin d) : Integrable (fun z => L (A (a + E i) x z) • e i) μ :=
      ((hAi (a + E i) x).const_mul _).smul_const _
    have hBi : Integrable (B a x) μ := by
      change Integrable (fun z => ∑ i : Fin d, L (A (a + E i) x z) • e i) μ
      exact integrable_finset_sum Finset.univ (f := fun i z => L (A (a + E i) x z) • e i)
        (fun i _ => hterm i)
    have hB : (∫ z, B a x z ∂μ) = J a x := by
      change (∫ z, ∑ i, L (A (a + E i) x z) • e i ∂μ) = _
      rw [integral_finset_sum Finset.univ (f := fun i z => L (A (a + E i) x z) • e i)
        (fun i _ => hterm i)]
      simp only [integral_smul_const, L, integral_const_mul, J, I]
    rw [← hB]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := A a) (F' := B a)
      (bound := bound) (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1))
      (Filter.Eventually.of_forall fun y => (hAc a y).aestronglyMeasurable) (hAi a x)
      hBi.aestronglyMeasurable ?_ hbi (Filter.Eventually.of_forall fun z y _ => hAx a y z)
    refine Filter.Eventually.of_forall fun z y hy => ?_
    have hy' : ‖y‖ < ‖x‖ + 1 := by
      have h₁ : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have h₂ := norm_add_le (y - x) x
      rw [sub_add_cancel] at h₂
      linarith
    change ‖∑ i : Fin d, L (A (a + E i) y z) • e i‖ ≤ ∑ i : Fin d, w i * b i z
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => ?_)
    calc
      ‖L (A (a + E i) y z) • e i‖ ≤ ‖L (A (a + E i) y z)‖ * ‖e i‖ :=
        norm_smul_le (L (A (a + E i) y z)) (e i)
      _ = w i * ‖A (a + E i) y z‖ := by simp only [L, w, norm_mul]; ring
      _ ≤ w i * b i z := mul_le_mul_of_nonneg_left (hbmaj i y z hy') (by positivity)
  have hIs : ∀ a : Fin d → ℕ, ContDiff ℝ (⊤ : ℕ∞) (I a) := by
    have hnat : ∀ n : ℕ, ∀ a : Fin d → ℕ, ContDiff ℝ n (I a) := by
      intro n
      induction n with
      | zero =>
        intro a
        exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hIx a x).continuousAt)
      | succ n ih =>
        intro a
        have ht (i : Fin d) : ContDiff ℝ n (fun x => L (I (a + E i) x) • e i) := by
          have h₁ : ContDiff ℝ n (fun _ : V => (-1 : ℝ) / sigma) := contDiff_const
          have h₂ : ContDiff ℝ n (fun _ : V => e i) := contDiff_const
          exact (h₁.smul (ih (a + E i))).smul h₂
        have hsum (s : Finset (Fin d)) :
            ContDiff ℝ n (fun x => ∑ i ∈ s, L (I (a + E i) x) • e i) := by
          induction s using Finset.induction_on with
          | empty => simpa using (contDiff_const : ContDiff ℝ n (fun _ : V => (0 : V →L[ℝ] ℝ)))
          | insert i s hi ihs => simpa only [Finset.sum_insert hi] using (ht i).add ihs
        simpa only [Nat.cast_succ] using
          (contDiff_succ_iff_hasFDerivAt.mpr ⟨J a, hsum Finset.univ, hIx a⟩ :
            ContDiff ℝ ((n : WithTop ℕ∞) + 1) (I a))
    exact fun a => contDiff_infty.mpr fun n => hnat n a
  let c : ℝ := 1 / Real.sqrt (2 * Real.pi)
  let P : (Fin d → ℕ) → ℝ := fun a => (sigma ^ yurinskiiDegree a)⁻¹ * (c ^ d * (-1) ^ yurinskiiDegree a)
  let rho : V → ℝ := fun z => ∏ i, c * q (z i)
  have hρ (z : V) : 0 ≤ rho z := by
    exact Finset.prod_nonneg (fun i _ => mul_nonneg (by dsimp [c]; positivity) (Real.exp_pos _).le)
  have hρc : Continuous rho := by
    have hqc : Continuous q := continuous_iff_continuousAt.mpr fun t => (hq t).continuousAt
    exact continuous_finset_prod _ (fun i _ => continuous_const.mul (hqc.comp (continuous_apply i)))
  have hμ : yurinskiiStdGaussian d = μ.withDensity (fun z => ENNReal.ofReal (rho z)) := by
    simpa only [μ, volume_pi, rho, c, q] using yurinskii_std_gaussian_volume_density_f0f31411 d
  have hT (a : Fin d → ℕ) (x : V) : T a x = P a * I a x := by
    let F : V → ℝ := fun z => g (x + sigma • z) * ∏ i, H (a i) (z i)
    let Q : V → ℝ := fun z => g (x + sigma • z) * ∏ i, D (a i) (z i)
    have hQ (z : V) : rho z * F z = (c ^ d * (-1) ^ yurinskiiDegree a) * Q z := by
      have hcanc (i : Fin d) : (c * q (z i)) * H (a i) (z i) =
          (c * (-1) ^ a i) * D (a i) (z i) := by
        have he : q (z i) * Real.exp (z i ^ 2 / 2) = 1 := by
          change Real.exp (-(z i ^ 2) / 2) * Real.exp (z i ^ 2 / 2) = 1
          rw [← Real.exp_add, show -(z i ^ 2) / 2 + z i ^ 2 / 2 = 0 by ring, Real.exp_zero]
        calc
          _ = (c * (-1) ^ a i) * D (a i) (z i) * (q (z i) * Real.exp (z i ^ 2 / 2)) := by
            change (c * q (z i)) * ((-1) ^ a i * Real.exp (z i ^ 2 / 2) * D (a i) (z i)) = _
            ring
          _ = _ := by rw [he, mul_one]
      have hprod : (∏ i, c * q (z i)) * (∏ i, H (a i) (z i)) =
          (c ^ d * (-1) ^ yurinskiiDegree a) * ∏ i, D (a i) (z i) := by
        rw [← Finset.prod_mul_distrib]
        simp only [hcanc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Finset.prod_pow_eq_pow_sum, yurinskiiDegree]
      change (∏ i, c * q (z i)) * (g (x + sigma • z) * ∏ i, H (a i) (z i)) = _
      rw [mul_left_comm, hprod]
      dsimp only [Q]
      ring
    have htr : (∫ z, Q z ∂μ) = I a x := by
      change (∫ z, Q z ∂μ) = ∫ z, A a x z ∂μ
      rw [← integral_add_right_eq_self (μ := μ) (A a x) (sigma⁻¹ • x)]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun z => ?_
      have harg : sigma • (z + sigma⁻¹ • x) = x + sigma • z := by
        rw [smul_add, smul_inv_smul₀ hsigma.ne', add_comm]
      change Q z = g (sigma • (z + sigma⁻¹ • x)) *
        ∏ i, D (a i) ((z + sigma⁻¹ • x) i - x i / sigma)
      rw [harg]
      unfold Q
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      change z i = z i + sigma⁻¹ * x i - x i / sigma
      rw [div_eq_mul_inv]
      ring
    have hden : (∫ z, F z ∂(yurinskiiStdGaussian d)) = ∫ z, rho z * F z ∂μ := by
      change (∫ z, F z ∂(yurinskiiStdGaussian d)) = _
      rw [hμ]
      change (∫ z, F z ∂(μ.withDensity (fun z => (↑((rho z).toNNReal) : ℝ≥0∞)))) = _
      rw [integral_withDensity_eq_integral_smul hρc.measurable.real_toNNReal]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        change (↑((rho z).toNNReal) : ℝ) * F z = rho z * F z
        rw [Real.coe_toNNReal _ (hρ z)]
    change (sigma ^ yurinskiiDegree a)⁻¹ * (∫ z, F z ∂(yurinskiiStdGaussian d)) = _
    rw [hden, show (fun z => rho z * F z) = (fun z => (c ^ d * (-1) ^ yurinskiiDegree a) * Q z) from funext hQ,
      integral_const_mul, htr]
    unfold P
    ring
  have hdeg (a : Fin d → ℕ) (j : Fin d) : yurinskiiDegree (a + E j) = yurinskiiDegree a + 1 := by
    have he : (∑ i : Fin d, E j i) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [E]
      · intro i _ hi
        simp [E, Pi.single_eq_of_ne hi]
      · simp
    simpa only [yurinskiiDegree, Pi.add_apply, Finset.sum_add_distrib, he]
  have hP (a : Fin d → ℕ) (j : Fin d) : P (a + E j) = P a * (-1 / sigma) := by
    dsimp only [P]
    rw [hdeg, pow_succ, pow_succ, mul_inv]
    ring
  have hJ (a : Fin d → ℕ) (j : Fin d) (x : V) :
      J a x (Pi.single j 1 : V) = L (I (a + E j) x) := by
    change (∑ i : Fin d, L (I (a + E i) x) • e i) (Pi.single j 1 : V) = _
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    change (∑ i : Fin d, L (I (a + E i) x) * (Pi.single j 1 : V) i) = _
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  intro a
  have hfun (a : Fin d → ℕ) : T a = fun x => P a * I a x := funext (hT a)
  constructor
  · rw [hfun]
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun _ : V => P a) := contDiff_const
    exact hc.smul (hIs a)
  · intro j x
    let v : V := Pi.single j 1
    have hv : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa only [id, one_smul] using HasDerivAt.const_add x ((hasDerivAt_id (0 : ℝ)).smul_const v)
    have hx : HasFDerivAt (I a) (J a x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hIx a x
    have hline : HasDerivAt (fun t : ℝ => I a (x + t • v)) (L (I (a + E j) x)) 0 := by
      have h := hx.comp_hasDerivAt 0 hv
      change HasDerivAt (fun t : ℝ => I a (x + t • v)) (J a x v) 0 at h
      rwa [hJ a j x] at h
    have h := hline.const_mul (P a)
    change HasDerivAt (fun t : ℝ => T a (x + t • v)) (T (a + E j) x) 0
    rw [hfun a, hT (a + E j) x, hP]
    simpa only [L, mul_assoc] using h
  /- @proof-region region.target-node.session.1951abb40a03707e end -/

end Statlib.Imported

