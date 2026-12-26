import Lean
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Vocabulary
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Base
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.ProvedNodes.Node_67727916_0b822f28_e555367a

namespace PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported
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
theorem gaussian_softmax_ibp_5dca171b : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (hw : ∀ j : Fin m, ‖w j‖ = 1)
    (a : Fin m → ℝ) (beta : ℝ) (hbeta : 0 < beta)
    (Z : Ω → EuclideanSpace ℝ (Fin d)) (hZ : Measurable Z)
    (hZlaw : Measure.map (fun ω : Ω => fun k : Fin d => Z ω k) P =
      Measure.pi (fun _ : Fin d => gaussianReal 0 1))
    (psi : ℝ → ℝ) (hpsi_range : ∀ t : ℝ, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hpsi_mono : Monotone psi) (hpsi_C1 : ContDiff ℝ 1 psi)
    (hpsi_bdd : ∃ K : ℝ, ∀ t : ℝ, |deriv psi t| ≤ K),
    letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
      beta⁻¹ * Real.log (∑ j : Fin m, Real.exp (beta * (inner ℝ (w j) x - a j)))
    (∫ ω, deriv psi (F (Z ω)) * ‖gradient F (Z ω)‖ ^ 2 ∂P) ≤
      ∫ ω, max 0 (Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin m => inner ℝ (w j) (Z ω))) ∂P := by
  /- @proof-region region.target-node.session.0f3be9c06ceca544 begin -/
  intro Ω _ P _ d m hd hm w hw a beta hbeta Z hZ hZlaw psi hpsi_range hpsi_mono hpsi_C1 hpsi_bdd
  letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let E := EuclideanSpace ℝ (Fin d)
  let L (j : Fin m) (x : E) := inner ℝ (w j) x
  let B (j : Fin m) (x : E) := Real.exp (beta * (L j x - a j))
  let S (x : E) := ∑ j, B j x
  let F (x : E) := beta⁻¹ * Real.log (S x)
  let q (j : Fin m) (x : E) := B j x / S x
  let G (x : E) : E := ∑ j, q j x • w j
  change (∫ ω, deriv psi (F (Z ω)) * ‖gradient F (Z ω)‖ ^ 2 ∂P) ≤
    ∫ ω, max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m => L j (Z ω))) ∂P
  have hB (j : Fin m) (x : E) : 0 < B j x := Real.exp_pos _
  have hS (x : E) : 0 < S x := Finset.sum_pos (fun j _ => hB j x) Finset.univ_nonempty
  have hq (j : Fin m) (x : E) : 0 ≤ q j x := div_nonneg (hB j x).le (hS x).le
  have hqsum (x : E) : ∑ j, q j x = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self (hS x).ne'
  have hGnorm (x : E) : ‖G x‖ ≤ 1 := by
    calc
      ‖G x‖ ≤ ∑ j, ‖q j x • w j‖ := norm_sum_le _ _
      _ = 1 := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg, hq, hw, hqsum]
  have hLdiff (j : Fin m) (x : E) :
      HasFDerivAt (L j) ((InnerProductSpace.toDual ℝ E) (w j)) x := by
    simpa only [L, InnerProductSpace.toDual_apply] using
      ((InnerProductSpace.toDual ℝ E) (w j)).hasFDerivAt (x := x)
  have hBdiff (j : Fin m) (x : E) :
      HasFDerivAt (B j) ((B j x * beta) • (InnerProductSpace.toDual ℝ E) (w j)) x := by
    simpa only [B, smul_smul] using (((hLdiff j x).sub_const (a j)).const_mul beta).exp
  have hFdiff (x : E) : HasFDerivAt F ((InnerProductSpace.toDual ℝ E) (G x)) x := by
    have hs : HasFDerivAt S (∑ j, (B j x * beta) • (InnerProductSpace.toDual ℝ E) (w j)) x := by
      have heq : (∑ j, B j) = S := by
        funext y
        exact Finset.sum_apply y _ _
      rw [← heq]
      exact HasFDerivAt.sum (u := Finset.univ) (fun j _ => hBdiff j x)
    convert ((hs.log (hS x).ne').const_mul beta⁻¹) using 1
    ext y
    simp only [G, map_sum, map_smulₛₗ, RCLike.conj_to_real, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, q]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [(hS x).ne', hbeta.ne']
  have hgrad (x : E) : gradient F x = G x :=
    ((hasFDerivAt_iff_hasGradientAt.mp (hFdiff x))).gradient.trans (by simp)
  let T := InnerProductSpace.toDual ℝ E
  let H (j : Fin m) (x : E) := psi (F x) * q j x
  have hLsm (j : Fin m) : ContDiff ℝ 1 (L j) := by
    have hlin : ContDiff ℝ 1 (fun x : E => T (w j) x) :=
      ContinuousLinearMap.contDiff _
    simpa only [T, L, InnerProductSpace.toDual_apply] using hlin
  have hBsm (j : Fin m) : ContDiff ℝ 1 (B j) := by
    dsimp [B]
    fun_prop
  have hSsm : ContDiff ℝ 1 S := by
    dsimp [S]
    fun_prop
  have hFsm : ContDiff ℝ 1 F := by
    have hlog := hSsm.log (fun x => (hS x).ne')
    dsimp [F]
    fun_prop
  have hqsm (j : Fin m) : ContDiff ℝ 1 (q j) :=
    (hBsm j).div hSsm (fun x => (hS x).ne')
  have hHsm (j : Fin m) : ContDiff ℝ 1 (H j) := by
    dsimp [H]
    fun_prop
  have hqle (j : Fin m) (x : E) : q j x ≤ 1 := by
    rw [← hqsum x]
    exact Finset.single_le_sum (fun i _ => hq i x) (Finset.mem_univ j)
  have hHabs (j : Fin m) (x : E) : |H j x| ≤ 1 := by
    rw [show H j x = psi (F x) * q j x from rfl,
      abs_of_nonneg (mul_nonneg (hpsi_range _).1 (hq j x))]
    exact mul_le_one₀ (hpsi_range _).2 (hq j x) (hqle j x)
  have hSdiff (x : E) : HasFDerivAt S ((beta * S x) • T (G x)) x := by
    have heq : (∑ j, B j) = S := by
      funext y
      exact Finset.sum_apply y _ _
    have hs : HasFDerivAt S (∑ j, (B j x * beta) • T (w j)) x := by
      rw [← heq]
      exact HasFDerivAt.sum (u := Finset.univ) (fun j _ => hBdiff j x)
    convert hs using 1
    ext y
    simp only [T, G, map_sum, map_smulₛₗ, RCLike.conj_to_real, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, q]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [(hS x).ne']
    <;> ring
  have hqdiff (j : Fin m) (x : E) :
      HasFDerivAt (q j) ((beta * q j x) • T (w j - G x)) x := by
    have hi := (hasDerivAt_inv (hS x).ne').comp_hasFDerivAt x (hSdiff x)
    have hprod := (hBdiff j x).mul hi
    convert hprod using 1
    ext y
    simp only [T, q, Function.comp_apply, map_sub, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    field_simp [(hS x).ne']
    <;> ring
  let D (j : Fin m) (x : E) : E →L[ℝ] ℝ :=
    psi (F x) • ((beta * q j x) • T (w j - G x)) +
      q j x • (deriv psi (F x) • T (G x))
  have hD (j : Fin m) (x : E) : fderiv ℝ (H j) x = D j x := by
    have hp := ((hpsi_C1.differentiable one_ne_zero (F x)).hasDerivAt).comp_hasFDerivAt x (hFdiff x)
    exact (hp.mul (hqdiff j x)).fderiv
  obtain ⟨K, hK⟩ := hpsi_bdd
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hTnorm (v : E) : ‖T v‖ = ‖v‖ := T.norm_map v
  have hDbdd (j : Fin m) (x : E) : ‖fderiv ℝ (H j) x‖ ≤ 2 * beta + K := by
    rw [hD]
    have hp : 0 ≤ psi (F x) := (hpsi_range _).1
    have hp' : psi (F x) ≤ 1 := (hpsi_range _).2
    have hdif : ‖w j - G x‖ ≤ 2 := by
      calc
        _ ≤ ‖w j‖ + ‖G x‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [hw]; linarith [hGnorm x]
    have h1 : psi (F x) * ((beta * q j x) * ‖w j - G x‖) ≤ 2 * beta := by
      calc
        _ ≤ 1 * ((beta * 1) * 2) := by
          gcongr
          · exact hqle j x
        _ = _ := by ring
    have h2 : q j x * (|deriv psi (F x)| * ‖G x‖) ≤ K := by
      calc
        _ ≤ 1 * (K * 1) := by
          gcongr
          · exact hqle j x
          · exact hK _
          · exact hGnorm x
        _ = _ := by ring
    calc
      ‖D j x‖ ≤ ‖psi (F x) • ((beta * q j x) • T (w j - G x))‖ +
          ‖q j x • (deriv psi (F x) • T (G x))‖ := norm_add_le _ _
      _ ≤ 2 * beta + K := by
        simpa only [norm_smul, hTnorm, Real.norm_eq_abs, abs_of_nonneg hp,
          abs_of_nonneg (hq j x), abs_of_nonneg (mul_nonneg hbeta.le (hq j x))] using
          (add_le_add h1 h2)
  have hLaw : Measure.map (fun ω : Ω => WithLp.ofLp (Z ω)) P =
      Measure.pi (fun _ : Fin d => gaussianReal 0 1) := hZlaw
  have hibp (j : Fin m) := standard_gaussian_directional_ibp_0b822f28 P d hd Z hZ hLaw
    (w j) (H j) (hHsm j) 1 (2 * beta + K) (by norm_num) (by positivity)
    (hHabs j) (hDbdd j)
  have hIntL (j : Fin m) : Integrable (fun ω => L j (Z ω)) P := by
    exact (standard_gaussian_directional_ibp_0b822f28 P d hd Z hZ hLaw (w j)
      (fun _ => 1) (by fun_prop) 1 0 (by norm_num) le_rfl
      (by intro x; norm_num) (by intro x; simp)).1.congr (by
        filter_upwards [] with ω
        simp [L])
  let A (x : E) := deriv psi (F x) * ‖G x‖ ^ 2
  let U (x : E) := max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m => L j x))
  have hGsum (x y : E) : (∑ j, q j x * L j y) = inner ℝ (G x) y := by
    simp only [G, L, sum_inner, real_inner_smul_left]
  have hGG (x : E) : (∑ j, q j x * inner ℝ (G x) (w j)) = ‖G x‖ ^ 2 := by
    simpa only [L, real_inner_comm (w _) (G x), real_inner_self_eq_norm_sq] using hGsum x (G x)
  have hsumD (x : E) :
      (∑ j, fderiv ℝ (H j) x (w j)) = A x + beta * psi (F x) * (1 - ‖G x‖ ^ 2) := by
    calc
      _ = ∑ j, (beta * psi (F x) * (q j x - q j x * inner ℝ (G x) (w j)) +
          deriv psi (F x) * (q j x * inner ℝ (G x) (w j))) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [hD, D, T, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, InnerProductSpace.toDual_apply, inner_sub_left,
          real_inner_self_eq_norm_sq, hw, one_pow]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hqsum, hGG, A]
        ring
  have hsumH (x : E) : (∑ j, L j x * H j x) = psi (F x) * inner ℝ (G x) x := by
    rw [← hGsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [H]
    ring
  have hU0 (x : E) : 0 ≤ U x := le_max_left _ _
  have hLU (j : Fin m) (x : E) : L j x ≤ U x :=
    (Finset.le_sup' (fun j : Fin m => L j x) (Finset.mem_univ j)).trans (le_max_right _ _)
  have hsumH_le (x : E) : (∑ j, L j x * H j x) ≤ U x := by
    rw [hsumH, ← hGsum]
    have hproj : (∑ j, q j x * L j x) ≤ U x := by
      calc
        _ ≤ ∑ j, q j x * U x := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hLU j x) (hq j x))
        _ = _ := by rw [← Finset.sum_mul, hqsum, one_mul]
    calc
      _ ≤ psi (F x) * U x := mul_le_mul_of_nonneg_left hproj (hpsi_range _).1
      _ ≤ U x := mul_le_of_le_one_left (hU0 x) (hpsi_range _).2
  have hA_le (x : E) : A x ≤ ∑ j, fderiv ℝ (H j) x (w j) := by
    rw [hsumD]
    have hg : 0 ≤ 1 - ‖G x‖ ^ 2 := by
      have hn := hGnorm x
      nlinarith [mul_nonneg (norm_nonneg (G x)) (sub_nonneg.mpr hn)]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hbeta.le (hpsi_range _).1) hg)
  have hAint : Integrable (fun ω => A (Z ω)) P := by
    have hGc : Continuous G := by
      dsimp [G]
      have hqc (j : Fin m) := (hqsm j).continuous
      fun_prop
    have hDc := hpsi_C1.continuous_deriv le_rfl
    have hFc := hFsm.continuous
    have hAc : Continuous A := by
      dsimp [A]
      fun_prop
    apply (integrable_const K).mono' (hAc.measurable.comp hZ).aestronglyMeasurable
    filter_upwards [] with ω
    change ‖deriv psi (F (Z ω)) * ‖G (Z ω)‖ ^ 2‖ ≤ K
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖G (Z ω)‖)]
    have hn := hGnorm (Z ω)
    have hs : ‖G (Z ω)‖ ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (norm_nonneg (G (Z ω))) (sub_nonneg.mpr hn)]
    exact mul_le_of_le_one_right (abs_nonneg _) hs |>.trans (hK _)
  have hUint : Integrable (fun ω => U (Z ω)) P := by
    have hc := Continuous.finset_sup' (f := L) Finset.univ_nonempty (fun j _ => (hLsm j).continuous)
    have hUc : Continuous U := by
      simpa only [U, Finset.sup'_apply] using continuous_const.max hc
    apply (integrable_finset_sum Finset.univ (fun j _ => (hIntL j).norm)).mono'
      (hUc.measurable.comp hZ).aestronglyMeasurable
    filter_upwards [] with ω
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hU0 (Z ω))]
    apply max_le
    · exact Finset.sum_nonneg (fun j _ => norm_nonneg _)
    · apply Finset.sup'_le
      intro j hj
      exact (le_abs_self _).trans (Finset.single_le_sum (fun i _ => norm_nonneg (L i (Z ω))) hj)
  have hIntHD : Integrable (fun ω => ∑ j, fderiv ℝ (H j) (Z ω) (w j)) P :=
    integrable_finset_sum Finset.univ (fun j _ => (hibp j).2.1)
  have hIntHL : Integrable (fun ω => ∑ j, L j (Z ω) * H j (Z ω)) P :=
    integrable_finset_sum Finset.univ (fun j _ => (hibp j).1)
  simp only [hgrad]
  change (∫ ω, A (Z ω) ∂P) ≤ ∫ ω, U (Z ω) ∂P
  calc
    _ ≤ ∫ ω, ∑ j, fderiv ℝ (H j) (Z ω) (w j) ∂P :=
      integral_mono hAint hIntHD (fun ω => hA_le (Z ω))
    _ = ∫ ω, ∑ j, L j (Z ω) * H j (Z ω) ∂P := by
      rw [integral_finset_sum _ (fun j _ => (hibp j).2.1),
        integral_finset_sum _ (fun j _ => (hibp j).1)]
      exact Finset.sum_congr rfl (fun j _ => (hibp j).2.2.symm)
    _ ≤ _ := integral_mono hIntHL hUint (fun ω => hsumH_le (Z ω))
  /- @proof-region region.target-node.session.0f3be9c06ceca544 end -/

end Statlib.Imported

