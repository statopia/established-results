import Lean
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Vocabulary
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Base
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.ProvedNodes.Node_3372391737_5dca171b_34d233e2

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
theorem gaussian_hardmax_test_from_softmax_293a7873 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (hw : ∀ j : Fin m, ‖w j‖ = 1)
    (a : Fin m → ℝ)
    (Z : Ω → EuclideanSpace ℝ (Fin d)) (hZ : Measurable Z)
    (hZlaw : Measure.map (fun ω : Ω => fun k : Fin d => Z ω k) P =
      Measure.pi (fun _ : Fin d => gaussianReal 0 1))
    (htie : ∀ᵐ ω ∂P, ∀ i j : Fin m,
      inner ℝ (w i) (Z ω) - a i = inner ℝ (w j) (Z ω) - a j → w i = w j)
    (psi : ℝ → ℝ) (hpsi_range : ∀ t : ℝ, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hpsi_mono : Monotone psi) (hpsi_C1 : ContDiff ℝ 1 psi)
    (K : ℝ) (hK : 0 ≤ K) (hpsi_bdd : ∀ t : ℝ, |deriv psi t| ≤ K),
    letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    let H : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m => inner ℝ (w j) x - a j)
    (∫ ω, deriv psi (H (Z ω)) ∂P) ≤
      ∫ ω, max 0 (Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin m => inner ℝ (w j) (Z ω))) ∂P := by
  /- @proof-region region.target-node.session.f7ff805a0c7b91c3 begin -/
  intro Ω _ P _ d m hd hm w hw a Z hZ hZlaw htie psi hpsi_range hpsi_mono hpsi_C1 K hK hpsi_bdd
  letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let E := EuclideanSpace ℝ (Fin d)
  let L (j : Fin m) (x : E) := inner ℝ (w j) x
  let A (j : Fin m) (x : E) := L j x - a j
  let H (x : E) := Finset.univ.sup' Finset.univ_nonempty (fun j => A j x)
  let beta (n : ℕ) : ℝ := (n : ℝ) + 1
  have hbeta (n : ℕ) : 0 < beta n := by dsimp [beta]; positivity
  let B (n : ℕ) (j : Fin m) (x : E) := Real.exp (beta n * A j x)
  let S (n : ℕ) (x : E) := ∑ j, B n j x
  let F (n : ℕ) (x : E) := (beta n)⁻¹ * Real.log (S n x)
  let q (n : ℕ) (j : Fin m) (x : E) := B n j x / S n x
  let G (n : ℕ) (x : E) : E := ∑ j, q n j x • w j
  let f (n : ℕ) (ω : Ω) := deriv psi (F n (Z ω)) * ‖G n (Z ω)‖ ^ 2
  let R : ℝ := ∫ ω, max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m => L j (Z ω))) ∂P
  change (∫ ω, deriv psi (H (Z ω)) ∂P) ≤ R
  have hB (n : ℕ) (j : Fin m) (x : E) : 0 < B n j x := Real.exp_pos _
  have hS (n : ℕ) (x : E) : 0 < S n x := Finset.sum_pos (fun j _ => hB n j x) Finset.univ_nonempty
  have hq (n : ℕ) (j : Fin m) (x : E) : 0 ≤ q n j x := div_nonneg (hB n j x).le (hS n x).le
  have hqsum (n : ℕ) (x : E) : ∑ j, q n j x = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self (hS n x).ne'
  have hGnorm (n : ℕ) (x : E) : ‖G n x‖ ≤ 1 := by
    calc
      ‖G n x‖ ≤ ∑ j, ‖q n j x • w j‖ := norm_sum_le _ _
      _ = 1 := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg, hq, hw, hqsum]
  have hLdiff (j : Fin m) (x : E) :
      HasFDerivAt (L j) ((InnerProductSpace.toDual ℝ E) (w j)) x := by
    simpa only [L, InnerProductSpace.toDual_apply] using
      ((InnerProductSpace.toDual ℝ E) (w j)).hasFDerivAt (x := x)
  have hBdiff (n : ℕ) (j : Fin m) (x : E) :
      HasFDerivAt (B n j) ((B n j x * beta n) • (InnerProductSpace.toDual ℝ E) (w j)) x := by
    simpa only [B, A, smul_smul] using (((hLdiff j x).sub_const (a j)).const_mul (beta n)).exp
  have hFdiff (n : ℕ) (x : E) : HasFDerivAt (F n) ((InnerProductSpace.toDual ℝ E) (G n x)) x := by
    have hs : HasFDerivAt (S n) (∑ j, (B n j x * beta n) • (InnerProductSpace.toDual ℝ E) (w j)) x := by
      have heq : (∑ j, B n j) = S n := by
        funext y
        exact Finset.sum_apply y _ _
      rw [← heq]
      exact HasFDerivAt.sum (u := Finset.univ) (fun j _ => hBdiff n j x)
    convert ((hs.log (hS n x).ne').const_mul (beta n)⁻¹) using 1
    ext y
    simp only [G, map_sum, map_smulₛₗ, RCLike.conj_to_real, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, q]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [(hS n x).ne', (hbeta n).ne']
  have hgrad (n : ℕ) (x : E) : gradient (F n) x = G n x :=
    ((hasFDerivAt_iff_hasGradientAt.mp (hFdiff n x))).gradient.trans (by simp)
  have hibp (n : ℕ) : (∫ ω, f n ω ∂P) ≤ R := by
    have hh := gaussian_softmax_ibp_5dca171b P d m hd hm w hw a (beta n) (hbeta n)
      Z hZ hZlaw psi hpsi_range hpsi_mono hpsi_C1 ⟨K, hpsi_bdd⟩
    change (∫ ω, deriv psi (F n (Z ω)) * ‖gradient (F n) (Z ω)‖ ^ 2 ∂P) ≤ R at hh
    simpa only [hgrad, f] using hh
  have hmax (x : E) (j : Fin m) : A j x ≤ H x :=
    Finset.le_sup' (fun i : Fin m => A i x) (Finset.mem_univ j)
  have hex (x : E) : ∃ j, H x = A j x := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => A j x)
    exact ⟨j, hj⟩
  let b (n : ℕ) (j : Fin m) (x : E) := Real.exp (beta n * (A j x - H x))
  let D (n : ℕ) (x : E) := ∑ j, b n j x
  have hbpos (n : ℕ) (j : Fin m) (x : E) : 0 < b n j x := Real.exp_pos _
  have hDlo (n : ℕ) (x : E) : 1 ≤ D n x := by
    obtain ⟨j, hj⟩ := hex x
    have hb : b n j x = 1 := by simp [b, hj]
    rw [← hb]
    exact Finset.single_le_sum (fun i _ => (hbpos n i x).le) (Finset.mem_univ j)
  have hDhi (n : ℕ) (x : E) : D n x ≤ (m : ℝ) := by
    calc
      D n x ≤ ∑ _j : Fin m, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (hbeta n).le (sub_nonpos.mpr (hmax x j)))
      _ = (m : ℝ) := by simp
  have hfactor (n : ℕ) (j : Fin m) (x : E) :
      B n j x = Real.exp (beta n * H x) * b n j x := by
    dsimp [B, b]
    rw [← Real.exp_add]
    congr 1
    ring
  have hSfactor (n : ℕ) (x : E) : S n x = Real.exp (beta n * H x) * D n x := by
    simp only [S, hfactor, D, Finset.mul_sum]
  have hFid (n : ℕ) (x : E) : F n x = H x + (beta n)⁻¹ * Real.log (D n x) := by
    have hDp : 0 < D n x := zero_lt_one.trans_le (hDlo n x)
    change (beta n)⁻¹ * Real.log (S n x) = _
    rw [hSfactor, Real.log_mul (Real.exp_pos _).ne' hDp.ne', Real.log_exp]
    field_simp [(hbeta n).ne']
  have hbtop : Filter.Tendsto beta Filter.atTop Filter.atTop := by
    have hc : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
    exact hc.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hFlim (x : E) : Filter.Tendsto (fun n => F n x) Filter.atTop (nhds (H x)) := by
    have hinv : Filter.Tendsto (fun n => (beta n)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hbtop
    have hup : Filter.Tendsto (fun n => H x + (beta n)⁻¹ * Real.log (m : ℝ)) Filter.atTop (nhds (H x)) := by
      simpa only [zero_mul, add_zero] using
        (tendsto_const_nhds (x := H x)).add (hinv.mul_const (Real.log (m : ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => ?_) (fun n => ?_)
    · rw [hFid, le_add_iff_nonneg_right]
      exact mul_nonneg (inv_nonneg.mpr (hbeta n).le) (Real.log_nonneg (hDlo n x))
    · rw [hFid]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log (zero_lt_one.trans_le (hDlo n x)) (hDhi n x)) (inv_nonneg.mpr (hbeta n).le)) _
  have hqle (n : ℕ) (j : Fin m) (x : E) : q n j x ≤ b n j x := by
    change B n j x / S n x ≤ b n j x
    rw [hSfactor, hfactor n j x]
    calc
      (Real.exp (beta n * H x) * b n j x) / (Real.exp (beta n * H x) * D n x) =
          b n j x / D n x := by
        field_simp [(Real.exp_pos (beta n * H x)).ne', (zero_lt_one.trans_le (hDlo n x)).ne']
      _ ≤ b n j x := div_le_self (hbpos n j x).le (hDlo n x)
  have hqlim (x : E) (j : Fin m) (hj : A j x < H x) :
      Filter.Tendsto (fun n => q n j x) Filter.atTop (nhds (0 : ℝ)) := by
    have hbzero : Filter.Tendsto (fun n => b n j x) Filter.atTop (nhds (0 : ℝ)) :=
      Real.tendsto_exp_atBot.comp (hbtop.atTop_mul_const_of_neg (sub_neg.mpr hj))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbzero
      (fun n => hq n j x) (fun n => hqle n j x)
  have hGlim (x : E) (ht : ∀ i j, A i x = A j x → w i = w j) :
      Filter.Tendsto (fun n => ‖G n x‖) Filter.atTop (nhds (1 : ℝ)) := by
    obtain ⟨j, hj⟩ := hex x
    have hterm (i : Fin m) :
        Filter.Tendsto (fun n => q n i x • (w i - w j)) Filter.atTop (nhds (0 : E)) := by
      rcases (hmax x i).lt_or_eq with hi | hi
      · simpa only [zero_smul] using (hqlim x i hi).smul_const (w i - w j)
      · simpa only [ht i j (hi.trans hj), sub_self, smul_zero] using
          (tendsto_const_nhds (f := Filter.atTop) (x := (0 : E)))
    have hsum (s : Finset (Fin m)) :
        Filter.Tendsto (fun n => ∑ i ∈ s, q n i x • (w i - w j)) Filter.atTop (nhds (0 : E)) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
      | insert i s hi ih =>
        simpa only [Finset.sum_insert hi, zero_add] using (hterm i).add ih
    have hid (n : ℕ) : (∑ i, q n i x • (w i - w j)) + w j = G n x := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hqsum, one_smul, sub_add_cancel, G]
    have hvec : Filter.Tendsto (fun n => G n x) Filter.atTop (nhds (w j)) := by
      apply Filter.Tendsto.congr hid
      simpa only [zero_add] using (hsum Finset.univ).add (tendsto_const_nhds (x := w j))
    simpa only [hw j] using hvec.norm
  have hpsi' : Continuous (deriv psi) := hpsi_C1.continuous_deriv le_rfl
  have hmeas (n : ℕ) : AEStronglyMeasurable (f n) P := by
    have hBc (j : Fin m) : Continuous (B n j) := continuous_iff_continuousAt.mpr fun x => (hBdiff n j x).continuousAt
    have hSc : Continuous (S n) := by
      dsimp [S]
      fun_prop
    have hqc (j : Fin m) : Continuous (q n j) := (hBc j).div hSc fun x => (hS n x).ne'
    have hGc : Continuous (G n) := by
      dsimp [G]
      fun_prop
    have hFc : Continuous (F n) := continuous_iff_continuousAt.mpr fun x => (hFdiff n x).continuousAt
    have hc : Continuous (fun x => deriv psi (F n x) * ‖G n x‖ ^ 2) := by fun_prop
    exact (hc.measurable.comp hZ).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ ω ∂P, ‖f n ω‖ ≤ K := by
    refine Filter.Eventually.of_forall fun ω => ?_
    have hg := pow_le_one₀ (n := 2) (norm_nonneg (G n (Z ω))) (hGnorm n (Z ω))
    calc
      ‖f n ω‖ = |deriv psi (F n (Z ω))| * ‖G n (Z ω)‖ ^ 2 := by
        simp [f, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖G n (Z ω)‖)]
      _ ≤ K * 1 := mul_le_mul (hpsi_bdd _) hg (sq_nonneg _) hK
      _ = K := mul_one K
  have halim : ∀ᵐ ω ∂P, Filter.Tendsto (fun n => f n ω) Filter.atTop (nhds (deriv psi (H (Z ω)))) := by
    filter_upwards [htie] with ω hω
    have hp := (hpsi'.continuousAt (x := H (Z ω))).tendsto.comp (hFlim (Z ω))
    have hg := (hGlim (Z ω) hω).pow 2
    simpa only [f, Function.comp_def, one_pow, mul_one] using hp.mul hg
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ => K)
    hmeas (integrable_const K) hbound halim) (Filter.Eventually.of_forall hibp)
  /- @proof-region region.target-node.session.f7ff805a0c7b91c3 end -/

end Statlib.Imported

