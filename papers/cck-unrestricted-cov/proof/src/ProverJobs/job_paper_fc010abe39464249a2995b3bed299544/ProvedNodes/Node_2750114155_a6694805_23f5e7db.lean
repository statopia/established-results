import Lean
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Vocabulary
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Base
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.ProvedNodes.Node_2171291022_a7b31aab_3dcac805
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.ProvedNodes.Node_4024810528_87220918_6ce421ab
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.ProvedNodes.Node_760731893_1db877bd_95490709

namespace PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
open scoped Matrix.Norms.Elementwise
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PairedDerivatives then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PairedDerivatives))
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives in

set_option autoImplicit false in
theorem translated_trace_series_a6694805 : ∀ {Ω : Type*} [mOmega : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n p r k : ℕ) (hp : 0 < p) (hr : 0 < r) (hk : 0 < k)
    (Gamma : Matrix (Fin p) (Fin r) ℝ) (a : Fin (p + p) → ℝ)
    (h t K sigma : ℝ) (hh : 0 < h) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (heta : Real.exp (t / h) - 1 < 1) (hsigma : 0 < sigma)
    (H A : MeasurableSpace Ω) (hH : H ≤ mOmega) (hA : A ≤ mOmega)
    (V0 G : Ω → Support r)
    (hV0 : @Measurable Ω (Support r) H inferInstance V0)
    (hG : @Measurable Ω (Support r) mOmega inferInstance G)
    (hGaussian : IsGaussian (@Measure.map Ω (Support r) mOmega inferInstance G P))
    (hMean : (∫ omega : Ω, G omega ∂P) = 0)
    (hCov : ∀ u w : Fin r,
      @covariance Ω mOmega (fun omega : Ω => EuclideanSpace.equiv (Fin r) ℝ (G omega) u)
        (fun omega : Ω => EuclideanSpace.equiv (Fin r) ℝ (G omega) w) P =
        (1 : Matrix (Fin r) (Fin r) ℝ) u w)
    (hIndep : @Indep Ω H (MeasurableSpace.comap G inferInstance) mOmega P)
    (hCondIndep : @condIndepFields Ω mOmega P H A (MeasurableSpace.comap G inferInstance))
    (Z v : Fin n → Ω → Support r)
    (c : Fin n → (Fin k → Fin (p + p)) → Ω → ℝ)
    (hZ : ∀ i : Fin n, @Measurable Ω (Support r) A inferInstance (Z i))
    (hZLp : ∀ i : Fin n, @MemLp (Support r) inferInstance Ω mOmega inferInstance (Z i) 2 P)
    (hv : ∀ i : Fin n, @Measurable Ω (Support r) A inferInstance (v i))
    (hvBound : ∀ i : Fin n, ∀ᵐ omega : Ω ∂P, faceNorm Gamma (v i omega) ≤ t)
    (hc : ∀ (i : Fin n) (alpha : Fin k → Fin (p + p)),
      @Measurable Ω ℝ A inferInstance (c i alpha))
    (hcBound : ∀ (i : Fin n) (alpha : Fin k → Fin (p + p)),
      ∀ᵐ omega : Ω ∂P, |c i alpha omega| ≤ K),
    let F : Support r → ℝ := smoother Gamma a h
    let pi : Fin (p + p) → Support r → ℝ := fun j x =>
      F x * Real.exp ((face Gamma j x - a j) / h)
    let W (m : ℕ) (tau : Fin m → Fin (p + p)) (x : Support r) : ℝ :=
      F x * ∏ j : Fin m, pi (tau j) x
    let U : Ω → Support r := fun omega => V0 omega + sigma • G omega
    let outer (z : Support r) : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.vecMulVec (EuclideanSpace.equiv (Fin r) ℝ z)
        (EuclideanSpace.equiv (Fin r) ℝ z)
    let Q (g : Support r) : Matrix (Fin r) (Fin r) ℝ := outer g - 1
    let d (j : Fin (p + p)) (y : Support r) : ℝ := Real.exp (face Gamma j y / h) - 1
    let rho (ell : ℕ) (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p))
        (y : Support r) : ℝ :=
      Real.exp ((∑ j : Fin k, face Gamma (alpha j) y) / h) * ∏ j : Fin ell, d (beta j) y
    let Xi (ell : ℕ) (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p))
        (omega : Ω) : Matrix (Fin r) (Fin r) ℝ :=
      @condSecond Ω mOmega n r P H Z
        (fun i sample => c i alpha sample * rho ell alpha beta (v i sample)) omega
    let gamma : Measure (Support r) := @Measure.map Ω (Support r) mOmega inferInstance G P
    let M (ell : ℕ) (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p))
        (x : Support r) : Matrix (Fin r) (Fin r) ℝ :=
      ∫ g : Support r, W (k + ell) (Fin.append alpha beta) (x + sigma • g) • Q g ∂gamma
    let lhs (alpha : Fin k → Fin (p + p)) (i : Fin n) (omega : Ω) : ℝ :=
      Matrix.trace (Q (G omega) * outer (Z i omega)) * c i alpha omega *
        W k alpha (U omega + v i omega)
    let rhs (ell : ℕ) (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p))
        (omega : Ω) : ℝ :=
      Matrix.trace (Xi ell alpha beta omega * M ell alpha beta (V0 omega))
    let absSum (ell : ℕ) (omega : Ω) : ℝ :=
      ∑ alpha : Fin k → Fin (p + p), ∑ beta : Fin ell → Fin (p + p), |rhs ell alpha beta omega|
    (∀ (alpha : Fin k → Fin (p + p)) (i : Fin n), @Integrable ℝ inferInstance inferInstance Ω mOmega (lhs alpha i) P) ∧
    ((∑ alpha : Fin k → Fin (p + p), ∑ i : Fin n, ∫ omega : Ω, lhs alpha i omega ∂P) =
      ∑' ell : ℕ, (-1 : ℝ) ^ ell * (Nat.choose (k + ell) ell : ℝ) *
        (∫ omega : Ω, ∑ alpha : Fin k → Fin (p + p), ∑ beta : Fin ell → Fin (p + p),
          rhs ell alpha beta omega ∂P)) ∧
    (∀ ell : ℕ, @Integrable ℝ inferInstance inferInstance Ω mOmega (absSum ell) P) ∧
    Summable (fun ell : ℕ => (Nat.choose (k + ell) ell : ℝ) *
      (∫ omega : Ω, absSum ell omega ∂P)) := by
  /- @proof-region region.target-node.session.dc7c34b71db5a443 begin -/
  intro Ω mOmega P instP n p r k hp hr hk Gamma a h t K sigma hh ht hK heta hsigma
    H A hH hA V0 G hV0 hG hGaussian hMean hCov hIndep hCondIndep Z v c hZ hZLp hv hvBound hc hcBound
  intro F pi W U outer Q d rho Xi gamma M lhs rhs absSum
  let R : MeasurableSpace Ω := MeasurableSpace.comap G inferInstance
  have hR : R ≤ mOmega := hG.comap_le
  have hind := @conditional_gaussian_fields_87220918 Ω mOmega P instP H A R hH hA hR hIndep hCondIndep
  letI : MeasurableSpace Ω := mOmega
  let eta : ℝ := Real.exp (t / h) - 1
  have heta0 : 0 ≤ eta := by
    dsimp [eta]
    have he : Real.exp 0 ≤ Real.exp (t / h) := Real.exp_le_exp.mpr (div_nonneg ht hh.le)
    simpa using he
  have hpF (x : Support r) : 0 < F x := by
    change 0 < (1 + ∑ j : Fin (p + p), Real.exp ((face Gamma j x - a j) / h))⁻¹
    positivity
  have hpi (j : Fin (p + p)) (x : Support r) : 0 ≤ pi j x := by
    change 0 ≤ F x * Real.exp ((face Gamma j x - a j) / h)
    exact mul_nonneg (hpF x).le (Real.exp_pos _).le
  have hpiSum (x : Support r) : F x + ∑ j, pi j x = 1 := by
    change F x + ∑ j, F x * Real.exp ((face Gamma j x - a j) / h) = 1
    rw [← Finset.mul_sum, ← mul_one_add]
    change (1 + ∑ j : Fin (p + p), Real.exp ((face Gamma j x - a j) / h))⁻¹ * _ = 1
    apply inv_mul_cancel₀
    positivity
  have hW0 (m : ℕ) (tau : Fin m → Fin (p + p)) (x : Support r) : 0 ≤ W m tau x := by
    change 0 ≤ F x * ∏ j, pi (tau j) x
    exact mul_nonneg (hpF x).le (Finset.prod_nonneg fun j _ => hpi (tau j) x)
  have hW1 (m : ℕ) (tau : Fin m → Fin (p + p)) (x : Support r) : W m tau x ≤ 1 := by
    have hsum0 := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (p + p)))) (fun j _ => hpi j x)
    have hF1 : F x ≤ 1 := by linarith [hpiSum x]
    have hj (j : Fin (p + p)) : pi j x ≤ 1 := by
      have hs : pi j x ≤ ∑ j, pi j x :=
        Finset.single_le_sum (fun l _ => hpi l x) (Finset.mem_univ j)
      linarith [hpiSum x, hpF x]
    have hp : (∏ j, pi (tau j) x) ≤ 1 :=
      Finset.prod_le_one (fun j _ => hpi (tau j) x) (fun j _ => hj (tau j))
    change F x * (∏ j, pi (tau j) x) ≤ 1
    calc
      _ ≤ F x * 1 := mul_le_mul_of_nonneg_left hp (hpF x).le
      _ ≤ 1 := by simpa using hF1
  have hface : ∀ j, Continuous (face Gamma j) := by
    intro j
    unfold face
    exact continuous_finset_sum _ fun l _ => continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) l)
  have hFc : Continuous F := by
    change Continuous (fun x : Support r =>
      (1 + ∑ j : Fin (p + p), Real.exp ((face Gamma j x - a j) / h))⁻¹)
    apply Continuous.inv₀
    · exact continuous_const.add (continuous_finset_sum _ fun j _ =>
        Real.continuous_exp.comp ((hface j).sub continuous_const |>.div_const h))
    · intro x
      positivity
  have hpic (j : Fin (p + p)) : Continuous (pi j) :=
    hFc.mul (Real.continuous_exp.comp ((hface j).sub continuous_const |>.div_const h))
  have hWc (m : ℕ) (tau : Fin m → Fin (p + p)) : Continuous (W m tau) :=
    hFc.mul (continuous_finset_prod _ fun j _ => hpic (tau j))
  have hrhoc (ell : ℕ) (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p)) :
      Continuous (rho ell alpha beta) := by
    exact (Real.continuous_exp.comp ((continuous_finset_sum _ fun j _ => hface (alpha j)).div_const h)).mul
      (continuous_finset_prod _ fun j _ =>
        (Real.continuous_exp.comp ((hface (beta j)).div_const h)).sub continuous_const)
  have hfaceAdd (j : Fin (p + p)) (x y : Support r) :
      face Gamma j (x + y) = face Gamma j x + face Gamma j y := by
    simp [face, mul_add, Finset.sum_add_distrib]
  have hfaceBound (y : Support r) (hy : faceNorm Gamma y ≤ t) (j : Fin (p + p)) :
      |face Gamma j y| ≤ t :=
    (norm_le_pi_norm (fun l => face Gamma l y) j).trans hy
  have hdBound (y : Support r) (hy : faceNorm Gamma y ≤ t) (j : Fin (p + p)) :
      |d j y| ≤ eta := by
    have hj := abs_le.mp (hfaceBound y hy j)
    have hupper := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hj.2 hh.le)
    have hlower : Real.exp (-(t / h)) ≤ Real.exp (face Gamma j y / h) := by
      rw [← neg_div]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hj.1 hh.le)
    have hex : Real.exp (t / h) + Real.exp (-(t / h)) ≥ 2 := by
      have hprod : Real.exp (t / h) * Real.exp (-(t / h)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hp := Real.exp_pos (t / h)
      nlinarith [mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (div_nonneg ht hh.le) :
        Real.exp 0 ≤ Real.exp (t / h))) (show 0 ≤ 1 - Real.exp (-(t / h)) by
          rw [sub_nonneg, ← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith [div_nonneg ht hh.le]))]
    change |Real.exp (face Gamma j y / h) - 1| ≤ Real.exp (t / h) - 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let E : ℝ := Real.exp ((k : ℝ) * t / h)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hrhoBound (ell : ℕ) (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p))
      (y : Support r) (hy : faceNorm Gamma y ≤ t) : |rho ell alpha beta y| ≤ E * eta ^ ell := by
    have he : Real.exp ((∑ j : Fin k, face Gamma (alpha j) y) / h) ≤ E := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ hh.le
      calc
        _ ≤ ∑ _j : Fin k, t := Finset.sum_le_sum fun j _ => (abs_le.mp (hfaceBound y hy (alpha j))).2
        _ = (k : ℝ) * t := by simp
    have hp : (∏ j, |d (beta j) y|) ≤ eta ^ ell := by
      calc
        _ ≤ ∏ _j : Fin ell, eta := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => hdBound y hy (beta j)
        _ = _ := by simp
    change |Real.exp ((∑ j : Fin k, face Gamma (alpha j) y) / h) * ∏ j, d (beta j) y| ≤ _
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have habs : |∏ j, d (beta j) y| = ∏ j, |d (beta j) y| := by
      simp only [← Real.norm_eq_abs, norm_prod]
    rw [habs]
    exact mul_le_mul he hp (Finset.prod_nonneg fun _ _ => abs_nonneg _) hE
  have hWappend (ell : ℕ) (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p))
      (x : Support r) : W (k + ell) (Fin.append alpha beta) x = W k alpha x * ∏ j, pi (beta j) x := by
    change F x * (∏ j, pi (Fin.append alpha beta j) x) = (F x * ∏ j, pi (alpha j) x) * _
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, mul_assoc]
  have hWsum (ell : ℕ) (x : Support r) :
      (∑ alpha : Fin k → Fin (p + p), ∑ beta : Fin ell → Fin (p + p),
        W (k + ell) (Fin.append alpha beta) x) ≤ 1 := by
    let s : ℝ := ∑ j, pi j x
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => hpi j x
    have hs1 : s ≤ 1 := by linarith [show F x + s = 1 from hpiSum x, hpF x]
    have hF1 : F x ≤ 1 := by linarith [show F x + s = 1 from hpiSum x]
    calc
      _ = F x * s ^ k * s ^ ell := by
        simp only [hWappend, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [← Fintype.sum_pow (fun j => pi j x) ell]
        change (∑ alpha : Fin k → Fin (p + p), W k alpha x) * s ^ ell = _
        congr 1
        change (∑ alpha : Fin k → Fin (p + p), F x * ∏ j, pi (alpha j) x) = _
        rw [← Finset.mul_sum, ← Fintype.sum_pow (fun j => pi j x) k]
      _ ≤ 1 := by
        have hk1 : s ^ k ≤ 1 := pow_le_one₀ hs0 hs1
        have hl1 : s ^ ell ≤ 1 := pow_le_one₀ hs0 hs1
        apply mul_le_one₀ _ (pow_nonneg hs0 _) hl1
        exact mul_le_one₀ hF1 (pow_nonneg hs0 _) hk1
  let ch (ell : ℕ) : ℝ := Nat.choose (k + ell) ell
  let sgn (ell : ℕ) : ℝ := (-1 : ℝ) ^ ell * ch ell
  have hch (ell : ℕ) : ch ell = (Nat.choose (ell + k) k : ℝ) := by
    dsimp [ch]
    rw [Nat.add_comm ell k]
    exact_mod_cast (Nat.choose_symm_add (a := k) (b := ell)).symm
  have hch0 (ell : ℕ) : 0 ≤ ch ell := by dsimp [ch]; positivity
  have hchSum : Summable (fun ell => ch ell * eta ^ ell) := by
    have hs := hasSum_choose_mul_geometric_of_norm_lt_one k
      (r := eta) (by rwa [Real.norm_eq_abs, abs_of_nonneg heta0] : ‖eta‖ < 1)
    simpa only [hch] using hs.summable
  have htrans (alpha : Fin k → Fin (p + p)) (x y : Support r) (hy : faceNorm Gamma y ≤ t) :
      HasSum (fun ell : ℕ => sgn ell * ∑ beta : Fin ell → Fin (p + p),
        W (k + ell) (Fin.append alpha beta) x * rho ell alpha beta y) (W k alpha (x + y)) := by
    let z : ℝ := ∑ j, pi j x * d j y
    have hz : |z| ≤ eta := by
      calc
        _ ≤ ∑ j, |pi j x * d j y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, pi j x * eta := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (hpi j x)]
          exact mul_le_mul_of_nonneg_left (hdBound y hy j) (hpi j x)
        _ ≤ eta := by
          rw [← Finset.sum_mul]
          have h : (∑ j, pi j x) ≤ 1 := by linarith [hpiSum x, hpF x]
          simpa using mul_le_mul_of_nonneg_right h heta0
    let N (x : Support r) : ℝ := 1 + ∑ j : Fin (p + p), Real.exp ((face Gamma j x - a j) / h)
    let e (j : Fin (p + p)) : ℝ := Real.exp (face Gamma j y / h)
    let C : ℝ := Real.exp ((∑ j : Fin k, face Gamma (alpha j) y) / h)
    have hN (x : Support r) : N x ≠ 0 := by dsimp [N]; positivity
    have hfe (j : Fin (p + p)) : Real.exp ((face Gamma j (x + y) - a j) / h) =
        Real.exp ((face Gamma j x - a j) / h) * e j := by
      rw [hfaceAdd, show (face Gamma j x + face Gamma j y - a j) / h =
        (face Gamma j x - a j) / h + face Gamma j y / h by ring, Real.exp_add]
    have hNz : N (x + y) = N x * (1 + z) := by
      have hNpi (j : Fin (p + p)) : N x * pi j x = Real.exp ((face Gamma j x - a j) / h) := by
        change N x * ((N x)⁻¹ * _) = _
        rw [← mul_assoc, mul_inv_cancel₀ (hN x), one_mul]
      calc
        _ = 1 + ∑ j, Real.exp ((face Gamma j x - a j) / h) * e j := by simp only [N, hfe]
        _ = N x + ∑ j, Real.exp ((face Gamma j x - a j) / h) * d j y := by
          simp only [N, d, e, mul_sub, mul_one, Finset.sum_sub_distrib]
          ring
        _ = _ := by
          simp only [z, mul_add, mul_one, Finset.mul_sum, ← mul_assoc, hNpi]
    have hFz : F (x + y) = F x * (1 + z)⁻¹ := by
      change (N (x + y))⁻¹ = (N x)⁻¹ * (1 + z)⁻¹
      rw [hNz, mul_inv_rev, mul_comm]
    have hpiz (j : Fin (p + p)) : pi j (x + y) = (pi j x * e j) * (1 + z)⁻¹ := by
      change F (x + y) * Real.exp ((face Gamma j (x + y) - a j) / h) = _
      rw [hFz, hfe]
      change F x * (1 + z)⁻¹ * (_ * e j) = (F x * _) * e j * (1 + z)⁻¹
      ring
    have hC : (∏ j : Fin k, e (alpha j)) = C := by
      simp only [C, e, Finset.sum_div, Real.exp_sum]
    have hWz : W k alpha (x + y) = (W k alpha x * C) * (1 / (1 - (-z)) ^ (k + 1)) := by
      change F (x + y) * (∏ j, pi (alpha j) (x + y)) = _
      simp only [hFz, hpiz, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hC, sub_neg_eq_add, one_div, pow_succ]
      change F x * (1 + z)⁻¹ * ((_ * C) * (1 + z)⁻¹ ^ k) =
        (F x * _ * C) * ((1 + z) ^ k * (1 + z))⁻¹
      rw [mul_inv_rev, ← inv_pow]
      ring
    have hterm (ell : ℕ) : (∑ beta : Fin ell → Fin (p + p),
        W (k + ell) (Fin.append alpha beta) x * rho ell alpha beta y) =
        (W k alpha x * C) * z ^ ell := by
      rw [show z ^ ell = ∑ beta : Fin ell → Fin (p + p), ∏ j,
        pi (beta j) x * d (beta j) y from Fintype.sum_pow (fun j => pi j x * d j y) ell]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro beta _
      rw [hWappend, Finset.prod_mul_distrib (f := fun j : Fin ell => pi (beta j) x)
        (g := fun j : Fin ell => d (beta j) y)]
      change (W k alpha x * (∏ j, pi (beta j) x)) * (C * ∏ j, d (beta j) y) =
        (W k alpha x * C) * ((∏ j, pi (beta j) x) * ∏ j, d (beta j) y)
      ring
    have hneg : ‖-z‖ < 1 := by
      rw [norm_neg, Real.norm_eq_abs]
      exact hz.trans_lt heta
    rw [hWz]
    convert (hasSum_choose_mul_geometric_of_norm_lt_one k hneg).mul_left (W k alpha x * C) using 1
    funext ell
    rw [hterm, show -z = (-1 : ℝ) * z by ring, mul_pow]
    change (-1 : ℝ) ^ ell * ch ell * (W k alpha x * C * z ^ ell) = _
    rw [hch]
    ring
  let coord (j : Fin r) (x : Support r) : ℝ := EuclideanSpace.equiv (Fin r) ℝ x j
  have hcoord (j : Fin r) : Continuous (coord j) := PiLp.continuous_apply 2 _ j
  have hcoord_le (j : Fin r) (x : Support r) : |coord j x| ≤ ‖x‖ := PiLp.norm_apply_le x j
  have houter (x : Support r) (u w : Fin r) : outer x u w = coord u x * coord w x := rfl
  have houter_le (x : Support r) (u w : Fin r) : |outer x u w| ≤ ‖x‖ ^ 2 := by
    rw [houter, abs_mul, pow_two]
    exact mul_le_mul (hcoord_le u x) (hcoord_le w x) (abs_nonneg _) (norm_nonneg _)
  have houterM : Measurable outer := by
    apply measurable_pi_iff.mpr
    intro u
    apply measurable_pi_iff.mpr
    intro w
    exact ((hcoord u).mul (hcoord w)).measurable
  have hQM : Measurable Q := houterM.sub measurable_const
  let matGroup : NormedAddCommGroup (Matrix (Fin r) (Fin r) ℝ) := Matrix.normedAddCommGroup
  letI : NormedAddCommGroup (Matrix (Fin r) (Fin r) ℝ) := matGroup
  letI : Norm (Matrix (Fin r) (Fin r) ℝ) := matGroup.toNorm
  letI : ContinuousENorm (Matrix (Fin r) (Fin r) ℝ) :=
    @SeminormedAddGroup.toContinuousENorm _ Matrix.seminormedAddCommGroup.toSeminormedAddGroup
  letI : SecondCountableTopology (Matrix (Fin r) (Fin r) ℝ) := by
    change SecondCountableTopology (Fin r → Fin r → ℝ)
    infer_instance
  have houterNorm (x : Support r) : ‖outer x‖ ≤ ‖x‖ ^ 2 := by
    rw [Matrix.norm_le_iff (sq_nonneg ‖x‖)]
    intro u w
    rw [Real.norm_eq_abs]
    exact houter_le x u w
  haveI : IsProbabilityMeasure gamma := by
    change IsProbabilityMeasure (Measure.map G P)
    exact Measure.isProbabilityMeasure_map hG.aemeasurable
  haveI : IsGaussian gamma := hGaussian
  have hQint : Integrable Q gamma := by
    have hg2 : MemLp (id : Support r → Support r) 2 gamma := IsGaussian.memLp_two_id
    have hsq : Integrable (fun x : Support r => ‖x‖ ^ 2) gamma :=
      hg2.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have ho : Integrable outer gamma :=
      hsq.mono' houterM.aestronglyMeasurable (Filter.Eventually.of_forall houterNorm)
    exact ho.sub (integrable_const (1 : Matrix (Fin r) (Fin r) ℝ))
  have hZamb (i : Fin n) : Measurable (Z i) := (hZ i).mono hA le_rfl
  have houtZInt (i : Fin n) : Integrable (fun omega => outer (Z i omega)) P := by
    have hsq : Integrable (fun omega => ‖Z i omega‖ ^ 2) P :=
      (hZLp i).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    exact hsq.mono' (houterM.comp (hZamb i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun omega => houterNorm (Z i omega))
  let tr (i : Fin n) (omega : Ω) : ℝ := Matrix.trace (Q (G omega) * outer (Z i omega))
  have htrInt (i : Fin n) : Integrable (tr i) P := by
    have hBmeas : @Measurable Ω (Matrix (Fin r) (Fin r) ℝ) A inferInstance (fun omega => outer (Z i omega)) :=
      houterM.comp (hZ i)
    have hBint := houtZInt i
    have hadd := @trace_weight_conditional_gaussian_average_a7b31aab Ω mOmega P instP r hr
      H A hH hA V0 G hV0 hG hind.1 hind.2 (fun omega => outer (Z i omega)) hBmeas hBint
      Q hQM hQint (fun _ => 1) measurable_const (fun _ => by norm_num)
    simpa only [one_mul] using hadd.2.2.1
  have hU : Measurable U := (hV0.mono hH le_rfl).add (hG.const_smul sigma)
  have hcm (i : Fin n) (alpha : Fin k → Fin (p + p)) : Measurable (c i alpha) :=
    (hc i alpha).mono hA le_rfl
  have hvm (i : Fin n) : Measurable (v i) := (hv i).mono hA le_rfl
  have hlhsInt (alpha : Fin k → Fin (p + p)) (i : Fin n) : Integrable (lhs alpha i) P := by
    have hcint := (htrInt i).bdd_mul (hcm i alpha).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hcBound i alpha)
    have hw := hcint.bdd_mul ((hWc k alpha).measurable.comp (hU.add (hvm i))).aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun omega => by
        change ‖W k alpha (U omega + v i omega)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hW0 _ _ _)]
        exact hW1 _ _ _)
    apply hw.congr
    filter_upwards with omega
    change W k alpha (U omega + v i omega) * (c i alpha omega * tr i omega) =
      tr i omega * c i alpha omega * W k alpha (U omega + v i omega)
    ring
  let b (ell : ℕ) (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p))
      (i : Fin n) (omega : Ω) : ℝ := c i alpha omega * rho ell alpha beta (v i omega)
  have hbM (ell : ℕ) (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p)) (i : Fin n) :
      @Measurable Ω ℝ A inferInstance (b ell alpha beta i) :=
    (hc i alpha).mul ((hrhoc ell alpha beta).measurable.comp (hv i))
  have hbBound (ell : ℕ) (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p)) (i : Fin n) :
      ∀ᵐ omega ∂P, |b ell alpha beta i omega| ≤ K * (E * eta ^ ell) := by
    filter_upwards [hcBound i alpha, hvBound i] with omega hci hvi
    change |c i alpha omega * rho ell alpha beta (v i omega)| ≤ _
    rw [abs_mul]
    exact mul_le_mul hci (hrhoBound ell alpha beta _ hvi) (abs_nonneg _) hK
  let raw (ell : ℕ) (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p))
      (i : Fin n) (omega : Ω) : ℝ := tr i omega * b ell alpha beta i omega *
        W (k + ell) (Fin.append alpha beta) (U omega)
  have hrawInt (ell : ℕ) (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p)) (i : Fin n) :
      Integrable (raw ell alpha beta i) P := by
    have htb := (htrInt i).bdd_mul ((hbM ell alpha beta i).mono hA le_rfl).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hbBound ell alpha beta i)
    have hw := htb.bdd_mul ((hWc (k + ell) (Fin.append alpha beta)).measurable.comp hU).aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun omega => by
        change ‖W (k + ell) (Fin.append alpha beta) (U omega)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hW0 _ _ _)]
        exact hW1 _ _ _)
    apply hw.congr
    filter_upwards with omega
    change W (k + ell) (Fin.append alpha beta) (U omega) * (b ell alpha beta i omega * tr i omega) =
      tr i omega * b ell alpha beta i omega * W (k + ell) (Fin.append alpha beta) (U omega)
    ring
  have havg (ell : ℕ) (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p)) :
      Integrable (rhs ell alpha beta) P ∧
      (∫ omega, ∑ i, raw ell alpha beta i omega ∂P) = (∫ omega, rhs ell alpha beta omega ∂P) ∧
      (∫ omega, |rhs ell alpha beta omega| ∂P) ≤ (∫ omega, ∑ i, |raw ell alpha beta i omega| ∂P) := by
    let B0 (i : Fin n) (omega : Ω) : Matrix (Fin r) (Fin r) ℝ :=
      b ell alpha beta i omega • outer (Z i omega)
    let B (omega : Ω) : Matrix (Fin r) (Fin r) ℝ := ∑ i, B0 i omega
    have hB0M (i : Fin n) : @Measurable Ω (Matrix (Fin r) (Fin r) ℝ) A inferInstance (B0 i) :=
      (hbM ell alpha beta i).smul (houterM.comp (hZ i))
    have hB0int (i : Fin n) : Integrable (B0 i) P :=
      (houtZInt i).bdd_smul (K * (E * eta ^ ell)) ((hbM ell alpha beta i).mono hA le_rfl).aestronglyMeasurable
        (by simpa only [Real.norm_eq_abs] using hbBound ell alpha beta i)
    have hBM : @Measurable Ω (Matrix (Fin r) (Fin r) ℝ) A inferInstance B := by
      letI : MeasurableSpace Ω := A
      change Measurable (fun omega : Ω => ∑ i ∈ (Finset.univ : Finset (Fin n)), B0 i omega)
      fun_prop (disch := exact hB0M _)
    have hBint : Integrable B P := integrable_finset_sum _ fun i _ => hB0int i
    let w : Support r × Support r → ℝ := fun z => W (k + ell) (Fin.append alpha beta) (z.1 + sigma • z.2)
    have hw : Measurable w := (hWc (k + ell) (Fin.append alpha beta)).measurable.comp
      (measurable_fst.add (measurable_snd.const_smul sigma))
    have hw1 (z : Support r × Support r) : |w z| ≤ 1 := by
      change |W (k + ell) (Fin.append alpha beta) (z.1 + sigma • z.2)| ≤ 1
      rw [abs_of_nonneg (hW0 _ _ _)]
      exact hW1 _ _ _
    let BH (omega : Ω) : Matrix (Fin r) (Fin r) ℝ := fun u l =>
      condExp H P (fun sample => B sample u l) omega
    have hBH : BH =ᵐ[P] Xi ell alpha beta := by
      have he (u l : Fin r) : ∀ᵐ omega ∂P, BH omega u l = Xi ell alpha beta omega u l := by
        let f (i : Fin n) (sample : Ω) : ℝ := B0 i sample u l
        have hf (i : Fin n) : Integrable (f i) P := by
          have hm : Measurable (f i) :=
            (measurable_pi_iff.mp (measurable_pi_iff.mp ((hB0M i).mono hA le_rfl) u)) l
          apply (hB0int i).norm.mono' hm.aestronglyMeasurable
          filter_upwards with omega
          exact (Matrix.norm_le_iff (norm_nonneg (B0 i omega))).mp le_rfl u l
        have hsum : (fun sample => B sample u l) = ∑ i, f i := by
          funext sample
          change (∑ i : Fin n, B0 i sample) u l = (∑ i : Fin n, f i) sample
          rw [Matrix.sum_apply, Finset.sum_apply]
        have hh := condExp_finset_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hf i) H
        rw [← hsum] at hh
        filter_upwards [hh] with omega hw'
        change condExp H P (fun sample => B sample u l) omega = _
        rw [hw', Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        funext sample
        change (b ell alpha beta i sample • outer (Z i sample)) u l = _
        rw [Matrix.smul_apply, houter]
        change b ell alpha beta i sample * (coord u (Z i sample) * coord l (Z i sample)) = _
        exact mul_comm _ _
      filter_upwards [ae_all_iff.mpr (fun u => ae_all_iff.mpr (he u))] with omega hω
      exact funext fun u => funext fun l => hω u l
    have hT (omega : Ω) : w (V0 omega, G omega) * Matrix.trace (Q (G omega) * B omega) =
        ∑ i, raw ell alpha beta i omega := by
      change w (V0 omega, G omega) * Matrix.trace (Q (G omega) * ∑ i, B0 i omega) = _
      rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change _ * Matrix.trace (Q (G omega) * (b ell alpha beta i omega • outer (Z i omega))) = _
      rw [Matrix.mul_smul, Matrix.trace_smul]
      change W (k + ell) (Fin.append alpha beta) (U omega) * (b ell alpha beta i omega * tr i omega) = _
      change _ = tr i omega * b ell alpha beta i omega * W (k + ell) (Fin.append alpha beta) (U omega)
      ring
    have hS : (fun omega => Matrix.trace (BH omega * M ell alpha beta (V0 omega))) =ᵐ[P]
        rhs ell alpha beta := by
      filter_upwards [hBH] with omega hω
      change Matrix.trace (BH omega * _) = Matrix.trace (Xi ell alpha beta omega * _)
      rw [hω]
    have hadd := @trace_weight_conditional_gaussian_average_a7b31aab Ω mOmega P instP r hr
      H A hH hA V0 G hV0 hG hind.1 hind.2 B hBM hBint Q hQM hQint w hw hw1
    obtain ⟨_, _, _, hsint, heq, hle⟩ := hadd
    have htEq : (fun omega => w (V0 omega, G omega) * Matrix.trace (Q (G omega) * B omega)) =
        (fun omega => ∑ i, raw ell alpha beta i omega) := funext hT
    rw [htEq] at heq hle
    have hsint' : Integrable (fun omega => Matrix.trace (BH omega * M ell alpha beta (V0 omega))) P := hsint
    refine ⟨hsint'.congr hS, heq.trans (integral_congr_ae hS), ?_⟩
    have hSabs : (fun omega => |Matrix.trace (BH omega * M ell alpha beta (V0 omega))|) =ᵐ[P]
        (fun omega => |rhs ell alpha beta omega|) := hS.fun_comp abs
    rw [← integral_congr_ae hSabs]
    refine hle.trans (integral_mono_ae ((integrable_finset_sum _ fun i _ => hrawInt ell alpha beta i).abs)
      (integrable_finset_sum _ fun i _ => (hrawInt ell alpha beta i).abs) ?_)
    exact Filter.Eventually.of_forall fun omega => Finset.abs_sum_le_sum_abs _ _
  let T (ell : ℕ) (omega : Ω) : ℝ := ∑ alpha : Fin k → Fin (p + p),
    ∑ beta : Fin ell → Fin (p + p), ∑ i, raw ell alpha beta i omega
  let Araw (ell : ℕ) (omega : Ω) : ℝ := ∑ alpha : Fin k → Fin (p + p),
    ∑ beta : Fin ell → Fin (p + p), ∑ i, |raw ell alpha beta i omega|
  let Ltot (omega : Ω) : ℝ := ∑ alpha : Fin k → Fin (p + p), ∑ i, lhs alpha i omega
  let Bnd (omega : Ω) : ℝ := (K * E) * ∑ i, |tr i omega|
  have hBnd0 (omega : Ω) : 0 ≤ Bnd omega :=
    mul_nonneg (mul_nonneg hK hE) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hBndInt : Integrable Bnd P :=
    (integrable_finset_sum _ fun i _ => (htrInt i).abs).const_mul (K * E)
  have hArawInt (ell : ℕ) : Integrable (Araw ell) P :=
    integrable_finset_sum _ fun alpha _ => integrable_finset_sum _ fun beta _ =>
      integrable_finset_sum _ fun i _ => (hrawInt ell alpha beta i).abs
  have hTInt (ell : ℕ) : Integrable (T ell) P :=
    integrable_finset_sum _ fun alpha _ => integrable_finset_sum _ fun beta _ =>
      integrable_finset_sum _ fun i _ => hrawInt ell alpha beta i
  have hAbsT (ell : ℕ) (omega : Ω) : |T ell omega| ≤ Araw ell omega := by
    classical
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun alpha _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun beta _ => ?_)
    exact Finset.abs_sum_le_sum_abs _ _
  have hArawBound (ell : ℕ) : Araw ell ≤ᵐ[P] fun omega => eta ^ ell * Bnd omega := by
    classical
    have hbs := ae_all_iff.mpr (fun alpha => ae_all_iff.mpr (fun beta =>
      ae_all_iff.mpr (fun i => hbBound ell alpha beta i)))
    filter_upwards [hbs] with omega hbo
    let wt (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p)) : ℝ :=
      W (k + ell) (Fin.append alpha beta) (U omega)
    have hwt0 (alpha : Fin k → Fin (p + p)) (beta : Fin ell → Fin (p + p)) :
        0 ≤ wt alpha beta := hW0 _ _ _
    calc
      Araw ell omega ≤ ∑ alpha, ∑ beta, ∑ i,
          (|tr i omega| * (K * (E * eta ^ ell))) * wt alpha beta := by
        apply Finset.sum_le_sum; intro alpha _
        apply Finset.sum_le_sum; intro beta _
        apply Finset.sum_le_sum; intro i _
        change |tr i omega * b ell alpha beta i omega * wt alpha beta| ≤ _
        rw [abs_mul, abs_mul, abs_of_nonneg (hwt0 alpha beta)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbo alpha beta i) (abs_nonneg _)) (hwt0 _ _)
      _ = (eta ^ ell * Bnd omega) * ∑ alpha, ∑ beta, wt alpha beta := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        change ((∑ i, |tr i omega|) * (K * (E * eta ^ ell))) * (∑ alpha, ∑ beta, wt alpha beta) =
          _
        dsimp only [Bnd]
        ring
      _ ≤ eta ^ ell * Bnd omega := by
        have hh := mul_le_mul_of_nonneg_left (hWsum ell (U omega))
          (mul_nonneg (pow_nonneg heta0 ell) (hBnd0 omega))
        simpa only [mul_one] using hh
  have hAbsInt (ell : ℕ) : Integrable (absSum ell) P :=
    integrable_finset_sum _ fun alpha _ => integrable_finset_sum _ fun beta _ => (havg ell alpha beta).1.abs
  have hAbsBound (ell : ℕ) : (∫ omega, absSum ell omega ∂P) ≤ eta ^ ell * ∫ omega, Bnd omega ∂P := by
    calc
      _ ≤ ∫ omega, Araw ell omega ∂P := by
        change (∫ omega, ∑ alpha : Fin k → Fin (p + p), ∑ beta : Fin ell → Fin (p + p),
          |rhs ell alpha beta omega| ∂P) ≤ ∫ omega, ∑ alpha : Fin k → Fin (p + p),
            ∑ beta : Fin ell → Fin (p + p), ∑ i, |raw ell alpha beta i omega| ∂P
        rw [integral_finset_sum _ (fun alpha _ => integrable_finset_sum _ fun beta _ => (havg ell alpha beta).1.abs),
          integral_finset_sum _ (fun alpha _ => integrable_finset_sum _ fun beta _ =>
            integrable_finset_sum _ fun i _ => (hrawInt ell alpha beta i).abs)]
        apply Finset.sum_le_sum; intro alpha _
        rw [integral_finset_sum _ (fun beta _ => (havg ell alpha beta).1.abs),
          integral_finset_sum _ (fun beta _ => integrable_finset_sum _ fun i _ => (hrawInt ell alpha beta i).abs)]
        exact Finset.sum_le_sum fun beta _ => (havg ell alpha beta).2.2
      _ ≤ ∫ omega, eta ^ ell * Bnd omega ∂P :=
        integral_mono_ae (hArawInt ell) (hBndInt.const_mul _) (hArawBound ell)
      _ = _ := integral_const_mul _ _
  have hFinalSummable : Summable (fun ell => ch ell * ∫ omega, absSum ell omega ∂P) := by
    refine Summable.of_nonneg_of_le (f := fun ell => (ch ell * eta ^ ell) * ∫ omega, Bnd omega ∂P) ?_ ?_
      (hchSum.mul_right _)
    · intro ell
      exact mul_nonneg (hch0 ell) (integral_nonneg fun omega =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · intro ell
      change ch ell * (∫ omega, absSum ell omega ∂P) ≤ (ch ell * eta ^ ell) * ∫ omega, Bnd omega ∂P
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hAbsBound ell) (hch0 ell)
  let series (ell : ℕ) (omega : Ω) : ℝ := sgn ell * T ell omega
  have hseriesInt (ell : ℕ) : Integrable (series ell) P := (hTInt ell).const_mul (sgn ell)
  have hseriesBound (ell : ℕ) : ∀ᵐ omega ∂P, |series ell omega| ≤ (ch ell * eta ^ ell) * Bnd omega := by
    filter_upwards [hArawBound ell] with omega hbo
    have hs : |sgn ell| = ch ell := by
      simp [sgn, abs_mul, abs_pow, abs_of_nonneg (hch0 ell)]
    change |sgn ell * T ell omega| ≤ _
    rw [abs_mul, hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hAbsT ell omega).trans hbo) (hch0 ell)
  have hseriesAE : (fun omega => ∑' ell, series ell omega) =ᵐ[P] Ltot := by
    filter_upwards [ae_all_iff.mpr hvBound] with omega hvo
    have hsi (alpha : Fin k → Fin (p + p)) (i : Fin n) : HasSum
        (fun ell => sgn ell * ∑ beta : Fin ell → Fin (p + p), raw ell alpha beta i omega)
        (lhs alpha i omega) := by
      have hs := (htrans alpha (U omega) (v i omega) (hvo i)).mul_left (tr i omega * c i alpha omega)
      convert hs using 1
      funext ell
      change sgn ell * (∑ beta : Fin ell → Fin (p + p), raw ell alpha beta i omega) =
        (tr i omega * c i alpha omega) * (sgn ell * ∑ beta : Fin ell → Fin (p + p),
          W (k + ell) (Fin.append alpha beta) (U omega) * rho ell alpha beta (v i omega))
      have hrawsum : (∑ beta : Fin ell → Fin (p + p), raw ell alpha beta i omega) =
          (tr i omega * c i alpha omega) * ∑ beta : Fin ell → Fin (p + p),
            W (k + ell) (Fin.append alpha beta) (U omega) * rho ell alpha beta (v i omega) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro beta _
        change tr i omega * (c i alpha omega * rho ell alpha beta (v i omega)) *
          W (k + ell) (Fin.append alpha beta) (U omega) =
          tr i omega * c i alpha omega * (W (k + ell) (Fin.append alpha beta) (U omega) * rho ell alpha beta (v i omega))
        ring
      rw [hrawsum]
      ring
    have hs := hasSum_sum (s := (Finset.univ : Finset (Fin k → Fin (p + p))))
      (fun alpha _ => hasSum_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hsi alpha i))
    have hs' : HasSum (fun ell => series ell omega) (Ltot omega) := by
      convert hs using 1
      funext ell
      change sgn ell * (∑ alpha, ∑ beta : Fin ell → Fin (p + p), ∑ i, raw ell alpha beta i omega) = _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro alpha _
      rw [Finset.sum_comm]
    exact hs'.tsum_eq
  have htotal : (∑' ell, ∫⁻ omega, ‖series ell omega‖ₑ ∂P) ≠ ⊤ := by
    let m (ell : ℕ) : ℝ := (ch ell * eta ^ ell) * ∫ omega, Bnd omega ∂P
    have hm0 (ell : ℕ) : 0 ≤ m ell :=
      mul_nonneg (mul_nonneg (hch0 ell) (pow_nonneg heta0 ell)) (integral_nonneg hBnd0)
    have hmSum : Summable m := hchSum.mul_right _
    apply ne_of_lt
    calc
      _ ≤ ∑' ell, ENNReal.ofReal (m ell) := by
        apply ENNReal.tsum_le_tsum
        intro ell
        have hmInt := hBndInt.const_mul (ch ell * eta ^ ell)
        have hmNonneg : 0 ≤ᵐ[P] fun omega => (ch ell * eta ^ ell) * Bnd omega :=
          Filter.Eventually.of_forall fun omega => mul_nonneg (mul_nonneg (hch0 ell) (pow_nonneg heta0 ell)) (hBnd0 omega)
        have hmEq : (∫ omega, (ch ell * eta ^ ell) * Bnd omega ∂P) = m ell := integral_const_mul _ _
        rw [← hmEq, ofReal_integral_eq_lintegral_ofReal hmInt hmNonneg]
        apply lintegral_mono_ae
        filter_upwards [hseriesBound ell] with omega hω
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal hω
      _ < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hm0 hmSum]
        exact ENNReal.ofReal_lt_top
  have hTerm (ell : ℕ) : (∫ omega, T ell omega ∂P) =
      ∫ omega, ∑ alpha : Fin k → Fin (p + p), ∑ beta : Fin ell → Fin (p + p), rhs ell alpha beta omega ∂P := by
    change (∫ omega, ∑ alpha : Fin k → Fin (p + p), ∑ beta : Fin ell → Fin (p + p),
      ∑ i, raw ell alpha beta i omega ∂P) = _
    rw [integral_finset_sum _ (fun alpha _ => integrable_finset_sum _ fun beta _ =>
      integrable_finset_sum _ fun i _ => hrawInt ell alpha beta i),
      integral_finset_sum _ (fun alpha _ => integrable_finset_sum _ fun beta _ => (havg ell alpha beta).1)]
    apply Finset.sum_congr rfl; intro alpha _
    rw [integral_finset_sum _ (fun beta _ => integrable_finset_sum _ fun i _ => hrawInt ell alpha beta i),
      integral_finset_sum _ (fun beta _ => (havg ell alpha beta).1)]
    exact Finset.sum_congr rfl fun beta _ => (havg ell alpha beta).2.1
  refine ⟨hlhsInt, ?_, hAbsInt, hFinalSummable⟩
  calc
    _ = ∫ omega, Ltot omega ∂P := by
      change _ = ∫ omega, ∑ alpha : Fin k → Fin (p + p), ∑ i, lhs alpha i omega ∂P
      rw [integral_finset_sum _ (fun alpha _ => integrable_finset_sum _ fun i _ => hlhsInt alpha i)]
      exact Finset.sum_congr rfl fun alpha _ => (integral_finset_sum _ fun i _ => hlhsInt alpha i).symm
    _ = ∫ omega, ∑' ell, series ell omega ∂P := (integral_congr_ae hseriesAE).symm
    _ = ∑' ell, ∫ omega, series ell omega ∂P :=
      integral_tsum (fun ell => (hseriesInt ell).aestronglyMeasurable) htotal
    _ = _ := by
      congr 1
      funext ell
      change (∫ omega, sgn ell * T ell omega ∂P) = sgn ell * _
      rw [integral_const_mul, hTerm]
  /- @proof-region region.target-node.session.dc7c34b71db5a443 end -/

end

end Statlib.Imported

