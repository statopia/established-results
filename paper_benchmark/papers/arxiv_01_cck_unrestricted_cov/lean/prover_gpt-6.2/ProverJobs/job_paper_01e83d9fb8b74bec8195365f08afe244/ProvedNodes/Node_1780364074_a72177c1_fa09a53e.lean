import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_1326385421_d250b56d_b6614857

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
theorem logistic_weight_differentials_a72177c1 : ∀ {m r : ℕ} (U : Fin m → g2Space r) (b : Fin m → ℝ) (ell : ℝ)
    (hm : 0 < m) (hr : 0 < r) (hU : ∀ j : Fin m, ‖U j‖ = 1)
    (hell : 0 < ell),
    let f := g2Smoother U b ell
    let pi := g2Pi U b ell
    let Wsingle := fun (j : Fin m) (x : g2Space r) => f x * pi j x
    let Wpair := fun (j k : Fin m) (x : g2Space r) => f x * pi j x * pi k x
    (∀ j : Fin m, ContDiff ℝ 3 (Wsingle j)) ∧
    (∀ j k : Fin m, ContDiff ℝ 3 (Wpair j k)) ∧
    (∃ C : ℝ, ∀ (q : ℕ), q ≤ 3 → ∀ x : g2Space r,
      (∀ j : Fin m, ‖iteratedFDeriv ℝ q (Wsingle j) x‖ ≤ C) ∧
      (∀ j k : Fin m, ‖iteratedFDeriv ℝ q (Wpair j k) x‖ ≤ C)) ∧
    (∀ x d : g2Space r,
      (∀ j : Fin m,
        Wsingle j (x + d) ≤ Real.exp (3 * g2Envelope U d / ell) * Wsingle j x) ∧
      (∀ j k : Fin m,
        Wpair j k (x + d) ≤ Real.exp (5 * g2Envelope U d / ell) * Wpair j k x)) ∧
    (∀ (x Z : g2Space r) (j k : Fin m),
      |g2Directional Z (g2Directional Z (Wpair j k)) x| ≤
        28 * (g2Envelope U Z) ^ (2 : ℕ) * (ell ^ (2 : ℕ))⁻¹ * Wpair j k x) := by
  /- @proof-region region.target-node.session.0341b7b09ad1a30c begin -/
  intro m r U b ell hm hr hU hell
  dsimp only
  let L : Fin m → g2Space r →L[ℝ] ℝ := fun j => (ell⁻¹) • innerSL ℝ (U j)
  have hdot (j : Fin m) (x : g2Space r) : inner ℝ (U j) x = g2Dot (U j) x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, g2Dot, mul_comm]
  have hL (j : Fin m) (x : g2Space r) : L j x = g2Dot (U j) x / ell := by
    simp [L, hdot, div_eq_mul_inv, mul_comm]
  let E := g2FaceExp U b ell
  let f := g2Smoother U b ell
  let p := g2Pi U b ell
  let A := fun x => 1 + ∑ j, E j x
  have hE (j : Fin m) (x : g2Space r) : E j x = Real.exp (L j x - b j / ell) := by
    rw [hL, ← sub_div]; rfl
  have hEpos (j : Fin m) (x : g2Space r) : 0 < E j x := Real.exp_pos _
  have hA (x : g2Space r) : 0 < A x := by
    have hs : 0 ≤ ∑ j, E j x := Finset.sum_nonneg fun j _ => (hEpos j x).le
    dsimp [A]; linarith
  have hf (x : g2Space r) : f x = (A x)⁻¹ := rfl
  have hp (j : Fin m) (x : g2Space r) : p j x = f x * E j x := rfl
  have hfpos (x : g2Space r) : 0 < f x := inv_pos.mpr (hA x)
  have hppos (j : Fin m) (x : g2Space r) : 0 < p j x := mul_pos (hfpos x) (hEpos j x)
  have hmass (x : g2Space r) : f x + ∑ j, p j x = 1 := by
    simp_rw [hp, ← Finset.mul_sum]
    rw [← mul_one_add, hf]
    exact inv_mul_cancel₀ (hA x).ne'
  have hpsum (x : g2Space r) : ∑ j, p j x ≤ 1 := by linarith [hmass x, hfpos x]
  have hEs (j : Fin m) : ContDiff ℝ ⊤ (E j) := by
    rw [show E j = (fun x => Real.exp (L j x - b j / ell)) from funext (hE j)]
    exact ((L j).contDiff.sub contDiff_const).exp
  have hfs : ContDiff ℝ ⊤ f :=
    (contDiff_const.add (ContDiff.sum fun j _ => hEs j)).inv fun x => (hA x).ne'
  have hps (j : Fin m) : ContDiff ℝ ⊤ (p j) := hfs.mul (hEs j)
  change (∀ j, ContDiff ℝ 3 (fun x => f x * p j x)) ∧ _
  refine ⟨fun j => (hfs.mul (hps j)).of_le le_top,
    fun j k => ((hfs.mul (hps j)).mul (hps k)).of_le le_top, ?_⟩
  let R := fun d => g2Envelope U d / ell
  have hR (j : Fin m) (d : g2Space r) : |L j d| ≤ R d := by
    rw [hL, abs_div, abs_of_pos hell]
    exact div_le_div_of_nonneg_right
      (Finite.le_ciSup (fun i : Fin m => |g2Dot (U i) d|) j) hell.le
  have hR0 (d : g2Space r) : 0 ≤ R d := by
    let j : Fin m := ⟨0, hm⟩
    exact (abs_nonneg _).trans (hR j d)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, _, hC⟩ := logistic_weight_uniform_iterated_derivatives_d250b56d m ell hm hell
    obtain ⟨h₁, h₂⟩ := hC r U b hr hU
    exact ⟨C, fun q hq x => ⟨h₁ q hq x, h₂ q hq x⟩⟩
  · intro x d
    have hshift (j : Fin m) : E j (x + d) = E j x * Real.exp (L j d) := by
      rw [hE, hE, map_add, ← Real.exp_add]
      congr 1 <;> ring
    have hlow (j : Fin m) : Real.exp (-R d) * E j x ≤ E j (x + d) := by
      rw [hshift, mul_comm (Real.exp (-R d))]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ((abs_le.mp (hR j d)).1)) (hEpos j x).le
    have ha : Real.exp (-R d) * A x ≤ A (x + d) := by
      dsimp [A]
      rw [mul_add, mul_one, Finset.mul_sum]
      exact add_le_add (by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr (hR0 d)))
        (Finset.sum_le_sum fun j _ => hlow j)
    have hfshift : f (x + d) ≤ Real.exp (R d) * f x := by
      rw [hf, hf]
      have hi := (inv_le_inv₀ (hA (x + d)) (mul_pos (Real.exp_pos _) (hA x))).mpr ha
      simpa [mul_inv, ← Real.exp_neg, mul_comm] using hi
    have hupper (j : Fin m) : E j (x + d) ≤ Real.exp (R d) * E j x := by
      rw [hshift, mul_comm (Real.exp (R d))]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ((abs_le.mp (hR j d)).2)) (hEpos j x).le
    have hpshift (j : Fin m) : p j (x + d) ≤ Real.exp (2 * R d) * p j x := by
      rw [hp, hp, two_mul, Real.exp_add]
      calc
        _ ≤ (Real.exp (R d) * f x) * (Real.exp (R d) * E j x) :=
          mul_le_mul hfshift (hupper j) (hEpos j _).le (mul_nonneg (Real.exp_pos _).le (hfpos x).le)
        _ = _ := by ring
    constructor
    · intro j
      change f (x + d) * p j (x + d) ≤ _
      rw [show 3 * g2Envelope U d / ell = R d + 2 * R d by dsimp [R]; ring, Real.exp_add]
      calc
        _ ≤ (Real.exp (R d) * f x) * (Real.exp (2 * R d) * p j x) :=
          mul_le_mul hfshift (hpshift j) (hppos j _).le (mul_nonneg (Real.exp_pos _).le (hfpos x).le)
        _ = _ := by change _ = (_ * _) * (f x * p j x); ring
    · intro j k
      change f (x + d) * p j (x + d) * p k (x + d) ≤ _
      rw [show 5 * g2Envelope U d / ell = (R d + 2 * R d) + 2 * R d by dsimp [R]; ring,
        Real.exp_add, Real.exp_add]
      calc
        _ ≤ ((Real.exp (R d) * f x) * (Real.exp (2 * R d) * p j x)) *
              (Real.exp (2 * R d) * p k x) :=
          mul_le_mul (mul_le_mul hfshift (hpshift j) (hppos j _).le (mul_nonneg (Real.exp_pos _).le (hfpos x).le))
            (hpshift k) (hppos k _).le
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hfpos x).le)
              (mul_nonneg (Real.exp_pos _).le (hppos j x).le))
        _ = _ := by change _ = (_ * _) * (f x * p j x * p k x); ring
  · intro x Z j k
    let W := fun y => f y * p j y * p k y
    let B : g2Space r → g2Space r →L[ℝ] ℝ := fun y => ∑ i, E i y • L i
    let M : g2Space r → g2Space r →L[ℝ] ℝ := fun y => ∑ i, p i y • L i
    let S := fun y => M y Z
    have hS (y : g2Space r) : S y = ∑ i, p i y * L i Z := by
      simp [S, M, ContinuousLinearMap.sum_apply]
    have hDE (i : Fin m) (y : g2Space r) : HasFDerivAt (E i) (E i y • L i) y := by
      rw [show E i = (fun z => Real.exp (L i z - b i / ell)) from funext (hE i)]
      exact ((L i).hasFDerivAt.sub_const _).exp
    have hDA (y : g2Space r) : HasFDerivAt A (B y) y :=
      (HasFDerivAt.fun_sum fun i _ => hDE i y).const_add 1
    have hMB (y : g2Space r) : M y = f y • B y := by
      simp only [M, B, hp, Finset.smul_sum, smul_smul]
    have hDF (y : g2Space r) : HasFDerivAt f ((-f y) • M y) y := by
      have hh := (hasDerivAt_inv (hA y).ne').comp_hasFDerivAt y (hDA y)
      rw [hMB, smul_smul, hf, show -(A y)⁻¹ * (A y)⁻¹ = -(A y ^ 2)⁻¹ by rw [← inv_pow]; ring]
      exact hh
    have hDP (i : Fin m) (y : g2Space r) :
        HasFDerivAt (p i) (p i y • (L i - M y)) y := by
      have hh := (hDF y).fun_mul (hDE i y)
      change HasFDerivAt (p i) _ y at hh
      convert hh using 1
      ext v
      simp [hp, mul_sub]
      ring
    let DW := fun y => (f y * p j y) • (p k y • (L k - M y)) +
      p k y • (f y • (p j y • (L j - M y)) + p j y • ((-f y) • M y))
    have hDW (y : g2Space r) : HasFDerivAt W (DW y) y :=
      ((hDF y).fun_mul (hDP j y)).fun_mul (hDP k y)
    let T := fun y => L j Z + L k Z - 3 * S y
    have hWZ (y : g2Space r) : DW y Z = W y * T y := by
      simp [DW, W, T, S]
      ring
    have hdir : g2Directional Z W = fun y => W y * T y := by
      funext y
      rw [g2Directional, (hDW y).fderiv, hWZ]
    let DS := fun y => ∑ i, L i Z • (p i y • (L i - M y))
    have hDS (y : g2Space r) : HasFDerivAt S (DS y) y := by
      rw [show S = (fun z => ∑ i, p i z * L i Z) from funext hS]
      exact HasFDerivAt.fun_sum fun i _ => (hDP i y).mul_const _
    let V := (∑ i, p i x * (L i Z) ^ 2) - (S x) ^ 2
    have hV : DS x Z = V := by
      simp only [DS, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, smul_eq_mul, V]
      calc
        _ = ∑ i, (p i x * (L i Z) ^ 2 - (p i x * L i Z) * S x) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [S]; ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hS]; ring
    have hDT : HasFDerivAt T (-(3 : ℝ) • DS x) x := by
      simpa only [T, neg_smul, mul_comm (3 : ℝ)] using
        ((hDS x).mul_const (3 : ℝ)).const_sub (L j Z + L k Z)
    have hcurv : g2Directional Z (g2Directional Z W) x = W x * ((T x)^2 - 3 * V) := by
      rw [hdir, g2Directional, ((hDW x).fun_mul hDT).fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, hWZ, hV]
      ring
    change |g2Directional Z (g2Directional Z W) x| ≤ _
    rw [hcurv]
    have hSbound : |S x| ≤ R Z := by
      rw [hS]
      calc
        _ ≤ ∑ i, |p i x * L i Z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, p i x * R Z := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_of_pos (hppos i x)]
          exact mul_le_mul_of_nonneg_left (hR i Z) (hppos i x).le
        _ ≤ R Z := by
          rw [← Finset.sum_mul, ← one_mul (R Z)]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hpsum x) (hR0 Z)
    have hV0 : 0 ≤ V := by
      have hc : V = f x * (S x)^2 + ∑ i, p i x * (L i Z - S x)^2 := by
        have hs : (∑ i, p i x * (L i Z - S x)^2) =
            ∑ i, (p i x * (L i Z)^2 - (p i x * L i Z) * (2 * S x) + p i x * (S x)^2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, ← hS]
        dsimp [V]
        linear_combination - (S x)^2 * hmass x
      rw [hc]
      exact add_nonneg (mul_nonneg (hfpos x).le (sq_nonneg _))
        (Finset.sum_nonneg fun i _ => mul_nonneg (hppos i x).le (sq_nonneg _))
    have hVup : V ≤ (R Z)^2 := by
      have hs : (∑ i, p i x * (L i Z)^2) ≤ ∑ i, p i x * (R Z)^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hppos i x).le
        apply sq_le_sq.mpr
        rw [abs_of_nonneg (hR0 Z)]
        exact hR i Z
      rw [← Finset.sum_mul] at hs
      have hx := mul_le_mul_of_nonneg_right (hpsum x) (sq_nonneg (R Z))
      dsimp [V]
      linarith [sq_nonneg (S x)]
    have hTbound : |T x| ≤ 5 * R Z := by
      have hj := abs_le.mp (hR j Z)
      have hk := abs_le.mp (hR k Z)
      have hs := abs_le.mp hSbound
      apply abs_le.mpr
      dsimp [T]
      constructor <;> linarith
    have hTsq : (T x)^2 ≤ (5 * R Z)^2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (hR0 Z))]
      exact hTbound
    have habs : |(T x)^2 - 3 * V| ≤ 28 * (R Z)^2 := by
      have hh := abs_sub ((T x)^2) (3 * V)
      rw [abs_of_nonneg (sq_nonneg (T x)),
        abs_of_nonneg (mul_nonneg (show 0 ≤ (3 : ℝ) by norm_num) hV0)] at hh
      nlinarith only [hh, hTsq, hVup]
    have hW0 : 0 ≤ W x := mul_nonneg (mul_nonneg (hfpos x).le (hppos j x).le) (hppos k x).le
    rw [abs_mul, abs_of_nonneg hW0]
    calc
      _ ≤ W x * (28 * (R Z)^2) := mul_le_mul_of_nonneg_left habs hW0
      _ = _ := by
        change _ = 28 * (g2Envelope U Z)^2 * (ell^2)⁻¹ * W x
        dsimp [R]
        rw [div_pow, div_eq_mul_inv]
        ring
  /- @proof-region region.target-node.session.0341b7b09ad1a30c end -/

end Statlib.Imported

