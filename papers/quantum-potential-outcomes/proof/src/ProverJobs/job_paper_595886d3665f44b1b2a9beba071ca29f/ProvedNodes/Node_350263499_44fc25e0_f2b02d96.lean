import Lean
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Vocabulary
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Base

namespace PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
noncomputable section

set_option autoImplicit false in
theorem bounded_independent_cf_error_44fc25e0 : ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : Measure Ω) [IsProbabilityMeasure M]
    (X : ι → Ω → ℝ) (hX : ∀ i : ι, Measurable (X i))
    (hIndep : iIndepFun X M)
    (delta : ℝ) (hDelta : 0 ≤ delta)
    (hBound : ∀ i : ι, ∀ᵐ ω ∂M, |X i ω| ≤ delta)
    (hMean : ∀ i : ι, (∫ ω, X i ω ∂M) = 0)
    (t : ℝ),
    let s : ι → ℝ := fun i => ∫ ω, (X i ω) ^ (2 : ℕ) ∂M
    let S : ℝ := ∑ i : ι, s i
    ‖(∫ ω, Complex.exp (Complex.I * (t : ℂ) * ((∑ i : ι, X i ω : ℝ) : ℂ)) ∂M) -
      Complex.exp ((-(t ^ (2 : ℕ)) * S / 2 : ℝ) : ℂ)‖ ≤
      (|t| ^ (3 : ℕ) * delta / 6 + t ^ (4 : ℕ) * delta ^ (2 : ℕ) / 8) * S := by
  /- @proof-region region.target-node.session.4a82cf262675e256 begin -/
  intro Ω ι _ _ M _ X hX hIndep delta hDelta hBound hMean t s S
  classical
  let f : ℝ → ℂ := fun x => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
  let p : ι → ℂ := fun i => ∫ ω, f (X i ω) ∂M
  let q : ι → ℂ := fun i => Complex.exp ((-(t ^ 2) * s i / 2 : ℝ) : ℂ)
  let C : ℝ := |t| ^ 3 * delta / 6 + t ^ 4 * delta ^ 2 / 8
  have hf : Measurable f := by fun_prop
  have hf_norm (x : ℝ) : ‖f x‖ = 1 := by
    simp [f, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hp (i : ι) : ‖p i‖ ≤ 1 := by
    calc
      ‖p i‖ ≤ ∫ ω, ‖f (X i ω)‖ ∂M := norm_integral_le_integral_norm _
      _ = 1 := by simp [hf_norm]
  have hs (i : ι) : 0 ≤ s i := by
    exact integral_nonneg (fun ω => sq_nonneg (X i ω))
  have hq (i : ι) : ‖q i‖ ≤ 1 := by
    change ‖Complex.exp ((-(t ^ 2) * s i / 2 : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (hs i)) (by norm_num)
  have hfactor : (∫ ω, f (∑ i, X i ω) ∂M) = ∏ i, p i := by
    calc
      _ = ∫ ω, ∏ i, f (X i ω) ∂M := by
        congr 1
        funext ω
        simp only [f, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      _ = _ := hIndep.integral_fun_prod_comp (f := fun _ => f)
        (fun i => (hX i).aemeasurable) (fun _ => hf.aestronglyMeasurable)
  have hgauss : Complex.exp ((-(t ^ 2) * S / 2 : ℝ) : ℂ) = ∏ i, q i := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [S, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_sum, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  have hcastD (r : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 r := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x := r))
  have hedge (z : ℂ) (r : ℝ) :
      HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) * z))
        (Complex.exp ((r : ℂ) * z) * z) r := by
    simpa only [one_mul] using ((hcastD r).mul_const z).cexp
  have hlin (z : ℂ) (r : ℝ) :
      HasDerivAt (fun y : ℝ => (1 - (y : ℂ)) * z) (-z) r := by
    simpa only [neg_mul, one_mul] using ((hcastD r).const_sub 1).mul_const z
  have hweight (B : ℝ) (n : ℕ) :
      (∫ r in (0 : ℝ)..1, B * (1 - r) ^ n) = B / ((n : ℝ) + 1) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ n) 1]
    simp [integral_pow, div_eq_mul_inv]
  have himag (u : ℝ) :
      ‖Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ) +
        ((u ^ 2 / 2 : ℝ) : ℂ)‖ ≤ |u| ^ 3 / 6 := by
    let z : ℂ := Complex.I * (u : ℂ)
    let L : ℝ → ℂ := fun r => (1 - (r : ℂ)) * z
    let F : ℝ → ℂ := fun r => Complex.exp ((r : ℂ) * z) * (1 + L r + L r ^ 2 / 2)
    let D : ℝ → ℂ := fun r => Complex.exp ((r : ℂ) * z) * (1 - (r : ℂ)) ^ 2 * z ^ 3 / 2
    have hD (r : ℝ) : HasDerivAt F (D r) r := by
      have hL : HasDerivAt L (-z) r := hlin z r
      convert (hedge z r).fun_mul ((hL.const_add 1).fun_add ((hL.fun_pow 2).div_const 2)) using 1
      dsimp [D, L]
      ring
    have hFTC : (∫ r in (0 : ℝ)..1, D r) = F 1 - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hD r)
        ((by fun_prop : Continuous D).intervalIntegrable 0 1)
    have hz2 : z ^ 2 = -((u ^ 2 : ℝ) : ℂ) := by
      simp [z, mul_pow, Complex.I_sq]
    have heq : F 1 - F 0 = Complex.exp z - 1 - z + ((u ^ 2 / 2 : ℝ) : ℂ) := by
      simp only [F, L, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul,
        sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, mul_one,
        Complex.exp_zero, sub_zero, hz2]
      push_cast
      ring
    rw [← show z = Complex.I * (u : ℂ) from rfl, ← heq, ← hFTC]
    calc
      _ ≤ ∫ r in (0 : ℝ)..1, (|u| ^ 3 / 2) * (1 - r) ^ 2 := by
        apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        · refine ae_of_all _ (fun r hr => ?_)
          have hnr : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
          have hexp : ‖Complex.exp ((r : ℂ) * z)‖ = 1 := by
            simp [z, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
          have hsub : ‖(1 : ℂ) - (r : ℂ)‖ = 1 - r := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hnr]
          simp only [D, norm_div, norm_mul, norm_pow, hexp, hsub, z, Complex.norm_I,
            one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
          ring_nf
          rfl
        · exact (by fun_prop : Continuous (fun r : ℝ => (|u| ^ 3 / 2) * (1 - r) ^ 2)).intervalIntegrable 0 1
      _ = _ := by rw [hweight]; ring
  have hneg (a : ℝ) (ha : 0 ≤ a) :
      ‖Complex.exp ((-a : ℝ) : ℂ) - (1 - (a : ℂ))‖ ≤ a ^ 2 / 2 := by
    let z : ℂ := ((-a : ℝ) : ℂ)
    let F : ℝ → ℂ := fun r => Complex.exp ((r : ℂ) * z) * (1 + (1 - (r : ℂ)) * z)
    let D : ℝ → ℂ := fun r => Complex.exp ((r : ℂ) * z) * (1 - (r : ℂ)) * z ^ 2
    have hD (r : ℝ) : HasDerivAt F (D r) r := by
      convert (hedge z r).fun_mul ((hlin z r).const_add 1) using 1
      dsimp [D]
      ring
    have hFTC : (∫ r in (0 : ℝ)..1, D r) = F 1 - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hD r)
        ((by fun_prop : Continuous D).intervalIntegrable 0 1)
    have heq : F 1 - F 0 = Complex.exp z - (1 - (a : ℂ)) := by
      simp [F, z, sub_eq_add_neg]
    rw [← show z = ((-a : ℝ) : ℂ) from rfl, ← heq, ← hFTC]
    calc
      _ ≤ ∫ r in (0 : ℝ)..1, a ^ 2 * (1 - r) ^ 1 := by
        apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        · refine ae_of_all _ (fun r hr => ?_)
          have hnr : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
          have hexp : ‖Complex.exp ((r : ℂ) * z)‖ ≤ 1 := by
            rw [Complex.norm_exp, Real.exp_le_one_iff]
            have hr0 : 0 ≤ r := hr.1.le
            simpa [z, Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos hr0 (neg_nonpos.mpr ha)
          have hsub : ‖(1 : ℂ) - (r : ℂ)‖ = 1 - r := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hnr]
          have hz : ‖z‖ = a := by simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
          simp only [D, norm_mul, norm_pow, hsub, hz, pow_one]
          calc
            _ ≤ 1 * (1 - r) * a ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hnr) (sq_nonneg a)
            _ = _ := by ring
        · exact (by fun_prop : Continuous (fun r : ℝ => a ^ 2 * (1 - r) ^ 1)).intervalIntegrable 0 1
      _ = _ := by rw [hweight]; norm_num
  have hlocal (i : ι) : ‖p i - q i‖ ≤ C * s i := by
    let b : ℝ := t ^ 2 * s i / 2
    let k : ℝ := |t| ^ 3 * delta / 6
    let G : Ω → ℂ := fun ω => Complex.I * (t : ℂ) * (X i ω : ℂ)
    let H : Ω → ℂ := fun ω => ((t ^ 2 / 2 : ℝ) : ℂ) * ((X i ω ^ 2 : ℝ) : ℂ)
    let R : Ω → ℂ := fun ω => f (X i ω) - 1 - G ω + H ω
    have hXi : Integrable (X i) M := by
      apply Integrable.of_bound (hX i).aestronglyMeasurable delta
      simpa only [Real.norm_eq_abs] using hBound i
    have hsqMeas : Measurable (fun ω => X i ω ^ 2) := by fun_prop
    have hsqBound : ∀ᵐ ω ∂M, X i ω ^ 2 ≤ delta ^ 2 := by
      filter_upwards [hBound i] with ω hω
      rw [← sq_abs (X i ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    have hXi2 : Integrable (fun ω => X i ω ^ 2) M := by
      apply Integrable.of_bound hsqMeas.aestronglyMeasurable (delta ^ 2)
      filter_upwards [hsqBound] with ω hω
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (X i ω))] using hω
    have hs_le : s i ≤ delta ^ 2 := by
      change (∫ ω, X i ω ^ 2 ∂M) ≤ delta ^ 2
      calc
        _ ≤ ∫ _ : Ω, delta ^ 2 ∂M := integral_mono_ae hXi2 (integrable_const _) hsqBound
        _ = _ := by simp
    have hF : Integrable (fun ω => f (X i ω)) M :=
      Integrable.of_bound (hf.comp (hX i)).aestronglyMeasurable 1
        (ae_of_all _ fun ω => (hf_norm (X i ω)).le)
    have hG : Integrable G M := by
      exact (Complex.ofRealCLM.integrable_comp hXi).const_mul _
    have hH : Integrable H M := by
      exact (Complex.ofRealCLM.integrable_comp hXi2).const_mul _
    have hR : Integrable R M := ((hF.sub (integrable_const 1)).sub hG).add hH
    have hRint : (∫ ω, R ω ∂M) = p i - (1 - (b : ℂ)) := by
      have hGi : (∫ ω, G ω ∂M) = 0 := by
        simp only [G, integral_const_mul, integral_complex_ofReal, hMean i,
          Complex.ofReal_zero, mul_zero]
      have hHi : (∫ ω, H ω ∂M) = (b : ℂ) := by
        simp only [H, integral_const_mul, integral_complex_ofReal, b, s]
        push_cast
        ring
      change (∫ ω, f (X i ω) - 1 - G ω + H ω ∂M) = _
      have hF1 : Integrable (fun ω => f (X i ω) - 1) M := hF.sub (integrable_const 1)
      have hF1G : Integrable (fun ω => f (X i ω) - 1 - G ω) M := hF1.sub hG
      rw [integral_add hF1G hH, integral_sub hF1 hG,
        integral_sub hF (integrable_const 1), hGi, hHi]
      simp only [integral_const, probReal_univ, one_smul, sub_zero]
      change p i - 1 + (b : ℂ) = _
      ring
    have hRest : ∀ᵐ ω ∂M, ‖R ω‖ ≤ k * X i ω ^ 2 := by
      filter_upwards [hBound i] with ω hω
      have heq : R ω = Complex.exp (Complex.I * ((t * X i ω : ℝ) : ℂ)) - 1 -
          Complex.I * ((t * X i ω : ℝ) : ℂ) + (((t * X i ω) ^ 2 / 2 : ℝ) : ℂ) := by
        dsimp [R, f, G, H]
        push_cast
        rw [← mul_assoc]
        ring
      calc
        _ ≤ |t * X i ω| ^ 3 / 6 := heq ▸ himag (t * X i ω)
        _ = (|t| ^ 3 / 6 * X i ω ^ 2) * |X i ω| := by
          rw [abs_mul, mul_pow, show |X i ω| ^ 3 = X i ω ^ 2 * |X i ω| by
            rw [pow_succ, sq_abs]]
          ring
        _ ≤ (|t| ^ 3 / 6 * X i ω ^ 2) * delta :=
          mul_le_mul_of_nonneg_left hω (by positivity)
        _ = _ := by dsimp [k]; ring
    have hpest : ‖p i - (1 - (b : ℂ))‖ ≤ k * s i := by
      rw [← hRint]
      calc
        _ ≤ ∫ ω, ‖R ω‖ ∂M := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, k * X i ω ^ 2 ∂M := integral_mono_ae hR.norm (hXi2.const_mul _) hRest
        _ = _ := integral_const_mul _ _
    have hb : 0 ≤ b := by
      dsimp [b]
      have := hs i
      positivity
    have hqb : q i = Complex.exp ((-b : ℝ) : ℂ) := by
      dsimp [q, b]
      congr 2 <;> ring
    have hqest : ‖(1 - (b : ℂ)) - q i‖ ≤ t ^ 4 * delta ^ 2 / 8 * s i := by
      rw [norm_sub_rev, hqb]
      calc
        _ ≤ b ^ 2 / 2 := hneg b hb
        _ = (t ^ 4 / 8 * s i) * s i := by dsimp [b]; ring
        _ ≤ (t ^ 4 / 8 * s i) * delta ^ 2 := by
          have := hs i
          exact mul_le_mul_of_nonneg_left hs_le (by positivity)
        _ = _ := by ring
    calc
      _ = ‖(p i - (1 - (b : ℂ))) + ((1 - (b : ℂ)) - q i)‖ := by congr 1 <;> ring
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ k * s i + t ^ 4 * delta ^ 2 / 8 * s i := add_le_add hpest hqest
      _ = _ := by dsimp [k, C]; ring
  have hprod (A : Finset ι) : ‖(∏ i ∈ A, p i) - ∏ i ∈ A, q i‖ ≤
      ∑ i ∈ A, C * s i := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      simp only [Finset.prod_insert hi, Finset.sum_insert hi]
      have hA : ‖∏ j ∈ A, p j‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one (fun j _ => norm_nonneg _) (fun j _ => hp j)
      calc
        _ = ‖(p i - q i) * (∏ j ∈ A, p j) +
            q i * ((∏ j ∈ A, p j) - ∏ j ∈ A, q j)‖ := by congr 1 <;> ring
        _ ≤ _ + _ := norm_add_le _ _
        _ ≤ _ := by
          simp only [norm_mul]
          exact add_le_add
            ((mul_le_of_le_one_right (norm_nonneg _) hA).trans (hlocal i))
            ((mul_le_of_le_one_left (norm_nonneg _) (hq i)).trans ih)
  change ‖(∫ ω, f (∑ i, X i ω) ∂M) -
    Complex.exp ((-(t ^ 2) * S / 2 : ℝ) : ℂ)‖ ≤ C * S
  rw [hfactor, hgauss]
  simpa only [S, Finset.mul_sum] using hprod Finset.univ
  /- @proof-region region.target-node.session.4a82cf262675e256 end -/

end

end Statlib.Imported

