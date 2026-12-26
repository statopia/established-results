import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3523334333_f95d0dcf_0b823cb9

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem sample_integral_taylor_28d0eeac : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (wstar : Vec d → Vec d)
    (hwstar_argmax : ∀ z : Vec d, wstar z ∈ Omega ∧
      ∀ w ∈ Omega, eucDot w z ≤ eucDot (wstar z) z)
    (mu : Vec d) (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ) (hM : 0 < M)
    (r : ℝ) (hr : 0 < r)
    (t : Vec d) (ht : t ∈ localBall M)
    (z : Vec d)
    (hC2 : ∃ U : Set (Vec d), IsOpen U ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        (1 - s) • (localMean n mu (t + z)) + s • (localMean n mu t) ∈ U) ∧
      (∀ v : Vec d, v ∈ U →
        ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) v)),
    (n : ℝ) * (supportFunction Omega (localMean n mu t) -
      eucDot (wstar (localMean n mu (t + z))) (localMean n mu t))
    = ∫ s in (0 : ℝ)..1,
        (1 - s) * eucDot z
          ((hessian Omega (localMean n mu (t + (1 - s) • z))).mulVec z) := by
  /- @proof-region region.target-node.session.e68c58c0a7dfd7dc begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero wstar hwstar_argmax
    mu n hn M hM r hr t ht z hC2
  classical
  rcases hC2 with ⟨U, hUopen, hUseg, hUsmooth⟩
  let a : Vec d := localMean n mu (t + z)
  let b : Vec d := localMean n mu t
  let h : Vec d := b - a
  let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hh : h = (-c) • z := by
    simp [h, a, b, c, localMean, smul_add, sub_eq_add_neg]
    abel
  have ha_mem : a ∈ U := by
    have h0 := hUseg 0 (by norm_num) (by norm_num)
    simpa [a, one_smul] using h0
  have hb_mem : b ∈ U := by
    have h1 := hUseg 1 (by norm_num) (by norm_num)
    simpa [b, one_smul] using h1
  let γ : ℝ → Vec d := fun s => a + s • h
  have hγ_eq : ∀ s : ℝ, γ s = (1 - s) • a + s • b := by
    intro s
    have hL : γ s = a + s • b - s • a := by
      simp [γ, h, smul_sub]
      abel
    have hR : (1 - s) • a + s • b = a - s • a + s • b := by
      rw [sub_smul, one_smul]
    calc
      γ s = a + s • b - s • a := hL
      _ = a - s • a + s • b := by abel
      _ = (1 - s) • a + s • b := hR.symm
  have hγ_mem : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → γ s ∈ U := by
    intro s hs0 hs1
    rw [hγ_eq s]
    exact hUseg s hs0 hs1
  have hγ_cont : Continuous γ := by
    exact continuous_const.add (continuous_id.smul continuous_const)
  let f : Vec d → ℝ := supportFunction Omega
  have hf_a_mem : a ∈ U := ha_mem
  have hf_a_smooth : ContDiffAt ℝ (2 : WithTop ℕ∞) f a := by
    simpa [f] using hUsmooth a ha_mem
  have hf_a_diff : DifferentiableAt ℝ f a :=
    hf_a_smooth.differentiableAt (by norm_num)
  have hreg := support_hessian_regularity_f95d0dcf d Omega hOmega_compact
    hOmega_convex hOmega_zero wstar hwstar_argmax
  have hsel_a : ∀ v : Vec d, eucDot (wstar a) v = (fderiv ℝ f a) v := by
    intro v
    simpa [f] using hreg.1 a (by simpa [f] using hf_a_diff) v
  have hsupport_a : f a = eucDot (wstar a) a := by
    haveI : Nonempty Omega := ⟨⟨0, hOmega_zero⟩⟩
    change (⨆ w : Omega, eucDot (w : Vec d) a) = eucDot (wstar a) a
    apply le_antisymm
    · exact ciSup_le (fun w : Omega => (hwstar_argmax a).2 (w : Vec d) w.2)
    · have hbdd : BddAbove (Set.range (fun w : Omega => eucDot (w : Vec d) a)) := by
        refine ⟨eucDot (wstar a) a, ?_⟩
        rintro _ ⟨w, rfl⟩
        exact (hwstar_argmax a).2 (w : Vec d) w.2
      exact le_ciSup hbdd ⟨wstar a, (hwstar_argmax a).1⟩
  have hlin : eucDot (wstar a) b = f a + (fderiv ℝ f a) h := by
    have hdot_add : eucDot (wstar a) (a + h) = eucDot (wstar a) a + eucDot (wstar a) h := by
      simp [eucDot, mul_add, Finset.sum_add_distrib]
    calc
      eucDot (wstar a) b = eucDot (wstar a) (a + h) := by simp [h]
      _ = eucDot (wstar a) a + eucDot (wstar a) h := hdot_add
      _ = f a + (fderiv ℝ f a) h := by rw [hsupport_a, hsel_a h]
  have hgamma_smooth : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (2 : WithTop ℕ∞) f (γ s) := by
    intro s hs
    have hmem := hγ_mem s hs.1 hs.2
    simpa [f] using hUsmooth (γ s) hmem
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ h s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => x • h) h s := by
      simpa using (hasDerivAt_id s).smul_const h
    have h0 : HasDerivAt (fun _ : ℝ => a) 0 s := hasDerivAt_const s a
    have h01 : HasDerivAt (fun x : ℝ => a + x • h) h s := by
      convert h0.add h1 using 1
      ext x
      simp
    simpa [γ] using h01
  have hF_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => f (γ x)) ((fderiv ℝ f (γ s)) h) s := by
    intro s hs
    have hdiff : DifferentiableAt ℝ f (γ s) :=
      (hgamma_smooth s hs).differentiableAt (by norm_num)
    simpa [Function.comp_def] using
      hdiff.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
  have hFp_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (fderiv ℝ f (γ x)) h)
        ((fderiv ℝ (fderiv ℝ f) (γ s)) h h) s := by
    intro s hs
    have hCf := hgamma_smooth s hs
    have hfderiv1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (fderiv ℝ f) (γ s) :=
      hCf.fderiv_right (m := 1) (by norm_num)
    have hddiff : DifferentiableAt ℝ (fderiv ℝ f) (γ s) :=
      hfderiv1.differentiableAt (by norm_num)
    have hcomp := (hddiff.hasFDerivAt).comp_hasDerivAt s (hγ_deriv s)
    have heval := hcomp.clm_apply (hasDerivAt_const s h)
    simpa [Function.comp_def] using heval
  have hsecond_cont : ContinuousOn
      (fun s : ℝ => (fderiv ℝ (fderiv ℝ f) (γ s)) h h) (Set.Icc (0 : ℝ) 1) := by
    intro s hs
    have hCf := hgamma_smooth s hs
    have hfderiv1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (fderiv ℝ f) (γ s) :=
      hCf.fderiv_right (m := 1) (by norm_num)
    have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ f)) (γ s) :=
      hfderiv1.continuousAt_fderiv (by norm_num)
    have hcomp : ContinuousAt (fun x : ℝ => fderiv ℝ (fderiv ℝ f) (γ x)) s :=
      hcont.comp hγ_cont.continuousAt
    have h1 : ContinuousAt (fun x : ℝ => (fderiv ℝ (fderiv ℝ f) (γ x)) h) s :=
      hcomp.clm_apply continuousAt_const
    have h2 : ContinuousAt (fun x : ℝ => ((fderiv ℝ (fderiv ℝ f) (γ x)) h) h) s :=
      h1.clm_apply continuousAt_const
    exact h2.continuousWithinAt
  have hweighted_cont : ContinuousOn
      (fun s : ℝ => (1 - s) * ((fderiv ℝ (fderiv ℝ f) (γ s)) h h))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((continuous_const.sub continuous_id).continuousOn).mul hsecond_cont
  have hweighted_int : IntervalIntegrable
      (fun s : ℝ => (1 - s) * ((fderiv ℝ (fderiv ℝ f) (γ s)) h h))
      volume (0 : ℝ) 1 :=
    hweighted_cont.intervalIntegrable
  let J : ℝ → ℝ := fun s =>
    (1 - s) * ((fderiv ℝ f (γ s)) h) + f (γ s) - f a
  have hJ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt J ((1 - s) * ((fderiv ℝ (fderiv ℝ f) (γ s)) h h)) s := by
    intro s hs
    have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := by
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    have hprod := h1.mul (hFp_deriv s hsIcc)
    have hsum := hprod.add (hF_deriv s hsIcc)
    have hsub := hsum.sub (hasDerivAt_const s (f a))
    dsimp [J]
    convert hsub using 1
    ring
  have hTaylor_integral :
      ∫ s in (0 : ℝ)..1,
        (1 - s) * ((fderiv ℝ (fderiv ℝ f) (γ s)) h h)
      = f b - f a - (fderiv ℝ f a) h := by
    calc
      ∫ s in (0 : ℝ)..1, (1 - s) * ((fderiv ℝ (fderiv ℝ f) (γ s)) h h)
          = J 1 - J 0 :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hJ_deriv hweighted_int
      _ = f b - f a - (fderiv ℝ f a) h := by
        simp [J, γ, h]
  have hTaylor_h :
      f b - eucDot (wstar a) b =
        ∫ s in (0 : ℝ)..1,
          (1 - s) * ((fderiv ℝ (fderiv ℝ f) (γ s)) h h) := by
    rw [hlin, hTaylor_integral]
    ring
  have hγ_localMean : ∀ s : ℝ,
      γ s = localMean n mu (t + (1 - s) • z) := by
    intro s
    ext j
    simp [γ, h, a, b, c, localMean, smul_add, mul_add, add_mul, sub_mul, mul_sub]
    ring
  have hz : z = ∑ i : Fin d, z i • standardBasis i := by
    ext j
    simp [standardBasis]
  have hhessian_apply : ∀ v : Vec d,
      (fderiv ℝ (fderiv ℝ f) v) z z =
        eucDot z ((hessian Omega v).mulVec z) := by
    intro v
    calc
      (fderiv ℝ (fderiv ℝ f) v) z z
          = (fderiv ℝ (fderiv ℝ f) v) (∑ i : Fin d, z i • standardBasis i) z := by
              exact congrArg
                (fun w : Vec d => (fderiv ℝ (fderiv ℝ f) v) w z) hz
      _ = ∑ i : Fin d, z i * ((fderiv ℝ (fderiv ℝ f) v) (standardBasis i) z) := by
              simp [map_sum, map_smul, smul_eq_mul]
      _ = ∑ i : Fin d, z i * ((fderiv ℝ (fderiv ℝ f) v) (standardBasis i)
              (∑ j : Fin d, z j • standardBasis j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              congr 1
              exact congrArg
                (fun w : Vec d => (fderiv ℝ (fderiv ℝ f) v) (standardBasis i) w) hz
      _ = ∑ i : Fin d, z i * (∑ j : Fin d, z j *
              ((fderiv ℝ (fderiv ℝ f) v) (standardBasis i) (standardBasis j))) := by
              apply Finset.sum_congr rfl
              intro i hi
              congr 1
              simp [map_sum, map_smul, smul_eq_mul]
      _ = eucDot z ((hessian Omega v).mulVec z) := by
              simp only [eucDot, Matrix.mulVec, hessian, f]
              apply Finset.sum_congr rfl
              intro i hi
              congr 1
              apply Finset.sum_congr rfl
              intro j hj
              ring
  have hh_sq : ∀ v : Vec d,
      (fderiv ℝ (fderiv ℝ f) v) h h =
        c ^ 2 * (fderiv ℝ (fderiv ℝ f) v) z z := by
    intro v
    rw [hh]
    simp [ContinuousLinearMap.map_smul, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.map_smul, smul_eq_mul]
    ring
  have hintegrand : ∀ s : ℝ,
      (fderiv ℝ (fderiv ℝ f) (γ s)) h h =
        c ^ 2 * eucDot z
          ((hessian Omega (localMean n mu (t + (1 - s) • z))).mulVec z) := by
    intro s
    rw [hh_sq (γ s), hhessian_apply (γ s), hγ_localMean s]
  have hTaylor_integrand :
      ∫ s in (0 : ℝ)..1,
          (1 - s) * ((fderiv ℝ (fderiv ℝ f) (γ s)) h h)
        = ∫ s in (0 : ℝ)..1,
            (1 - s) * (c ^ 2 * eucDot z
              ((hessian Omega (localMean n mu (t + (1 - s) • z))).mulVec z)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp
    rw [hintegrand s]
  have hTaylor_target :
      f b - eucDot (wstar a) b =
        c ^ 2 * ∫ s in (0 : ℝ)..1,
          (1 - s) * eucDot z
            ((hessian Omega (localMean n mu (t + (1 - s) • z))).mulVec z) := by
    rw [hTaylor_h, hTaylor_integrand]
    calc
      ∫ s in (0 : ℝ)..1,
          (1 - s) * (c ^ 2 * eucDot z
            ((hessian Omega (localMean n mu (t + (1 - s) • z))).mulVec z))
          = ∫ s in (0 : ℝ)..1,
              c ^ 2 * ((1 - s) * eucDot z
                ((hessian Omega (localMean n mu (t + (1 - s) • z))).mulVec z)) := by
                apply intervalIntegral.integral_congr
                intro s hs
                dsimp
                ring
      _ = c ^ 2 * ∫ s in (0 : ℝ)..1,
              (1 - s) * eucDot z
                ((hessian Omega (localMean n mu (t + (1 - s) • z))).mulVec z) := by
                rw [intervalIntegral.integral_const_mul]
  have hregret : f b - eucDot (wstar a) b =
      supportFunction Omega (localMean n mu t) -
        eucDot (wstar (localMean n mu (t + z))) (localMean n mu t) := by
    simp [f, a, b]
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hc2 : c ^ 2 = (n : ℝ)⁻¹ := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hnpos.le]
  have hnc2 : (n : ℝ) * c ^ 2 = 1 := by
    rw [hc2, mul_inv_cancel₀ (ne_of_gt hnpos)]
  calc
    (n : ℝ) * (supportFunction Omega (localMean n mu t) -
      eucDot (wstar (localMean n mu (t + z))) (localMean n mu t))
        = (n : ℝ) * (f b - eucDot (wstar a) b) := by
            rw [hregret]
    _ = (n : ℝ) * (c ^ 2 * ∫ s in (0 : ℝ)..1,
          (1 - s) * eucDot z
            ((hessian Omega (localMean n mu (t + (1 - s) • z))).mulVec z)) := by
            rw [hTaylor_target]
    _ = ((n : ℝ) * c ^ 2) * ∫ s in (0 : ℝ)..1,
          (1 - s) * eucDot z
            ((hessian Omega (localMean n mu (t + (1 - s) • z))).mulVec z) := by
            ring
    _ = ∫ s in (0 : ℝ)..1,
          (1 - s) * eucDot z
            ((hessian Omega (localMean n mu (t + (1 - s) • z))).mulVec z) := by
            rw [hnc2, one_mul]
  /- @proof-region region.target-node.session.e68c58c0a7dfd7dc end -/

end Statlib.Imported

