import Statlib.HighDim.CovarianceMatrix.SampleCovariance
import Lean
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Vocabulary
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Base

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
theorem bounded_face_log_maximum_a715a3bd : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p r n : ℕ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
    (hp : 0 < p) (hr : 0 < r) (hn : 0 < n)
    (hInjective : Function.Injective (Matrix.mulVec Gamma))
    (hRows : ∀ j : Fin p, (∑ k : Fin r, (Gamma j k) ^ 2) = 1)
    (X : Fin n → Ω → Fin r → ℝ) (eta : ℝ) (hEta : 0 ≤ eta)
    (hMeasurable : ∀ i : Fin n, Measurable (X i))
    (hIndependent : iIndepFun X P)
    (hCentered : ∀ i : Fin n, (∫ ω, X i ω ∂P) = 0)
    (hBound : ∀ i : Fin n, ∀ᵐ ω ∂P, rectangleFaceNorm Gamma (X i ω) ≤ eta)
    (hVariance : ∀ alpha : Fin (2 * p),
      variance (fun ω => rectangleFaceProjection Gamma alpha (∑ i : Fin n, X i ω)) P = 1),
    let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
    (∫ ω, rectangleFaceNorm Gamma (∑ i : Fin n, X i ω) ∂P) ≤
      2 * Real.sqrt L + 2 * eta * L := by
  /- @proof-region region.target-node.session.3ebc763931af2475 begin -/
  classical
  intro Ω _ P _ p r n Gamma hp hr hn hInjective hRows X eta hEta
    hMeasurable hIndependent hCentered hBound hVariance
  dsimp only
  let A : (Fin r → ℝ) →L[ℝ] (Fin p → ℝ) := Gamma.mulVecLin.toContinuousLinearMap
  have hA (x : Fin r → ℝ) : A x = Gamma.mulVec x := rfl
  obtain ⟨K, _, hK⟩ := (LinearMap.injective_iff_antilipschitz Gamma.mulVecLin).mp hInjective
  have hXint (i : Fin n) : Integrable (X i) P := by
    refine Integrable.of_bound (hMeasurable i).aestronglyMeasurable ((K : ℝ) * eta) ?_
    filter_upwards [hBound i] with ω hω
    have hk := hK.le_mul_dist (X i ω) 0
    simp only [dist_zero_right, map_zero] at hk
    exact hk.trans (mul_le_mul_of_nonneg_left hω (by positivity))
  let F (a : Fin (2 * p)) : (Fin r → ℝ) →L[ℝ] ℝ :=
    Fin.addCases (motive := fun _ : Fin (p + p) => (Fin r → ℝ) →L[ℝ] ℝ)
      (fun j : Fin p => (ContinuousLinearMap.proj j).comp A)
      (fun j : Fin p => -((ContinuousLinearMap.proj j).comp A)) (Fin.cast (two_mul p) a)
  have hFaces (b : Fin (p + p)) (x : Fin r → ℝ) :
      F (Fin.cast (two_mul p).symm b) x =
        rectangleFaceProjection Gamma (Fin.cast (two_mul p).symm b) x ∧
      |F (Fin.cast (two_mul p).symm b) x| ≤ rectangleFaceNorm Gamma x := by
    revert b
    refine Fin.addCases (motive := fun b => F (Fin.cast (two_mul p).symm b) x =
      rectangleFaceProjection Gamma (Fin.cast (two_mul p).symm b) x ∧
      |F (Fin.cast (two_mul p).symm b) x| ≤ rectangleFaceNorm Gamma x) ?_ ?_
    · intro j
      simp [F, rectangleFaceProjection, rectangleFaceNorm, hA, ← Real.norm_eq_abs,
        norm_le_pi_norm]
    · intro j
      have hc : Fin.cast (two_mul p) (Fin.cast (two_mul p).symm (Fin.natAdd p j)) =
          Fin.natAdd p j := by simp
      simp only [F, rectangleFaceProjection, hc, Fin.addCases_right]
      change -(Gamma.mulVec x j) = -(Gamma.mulVec x j) ∧
        |-(Gamma.mulVec x j)| ≤ ‖Gamma.mulVec x‖
      exact ⟨rfl, by simpa using norm_le_pi_norm (Gamma.mulVec x) j⟩
  have hFace (a : Fin (2 * p)) (x : Fin r → ℝ) :
      F a x = rectangleFaceProjection Gamma a x ∧ |F a x| ≤ rectangleFaceNorm Gamma x := by
    simpa using hFaces (Fin.cast (two_mul p) a) x
  let Y (a : Fin (2 * p)) (i : Fin n) (ω : Ω) : ℝ := F a (X i ω)
  have hYm (a : Fin (2 * p)) (i : Fin n) : Measurable (Y a i) :=
    (F a).continuous.measurable.comp (hMeasurable i)
  have hYi (a : Fin (2 * p)) : iIndepFun (Y a) P :=
    hIndependent.comp (fun _ => F a) (fun _ => (F a).continuous.measurable)
  have hYc (a : Fin (2 * p)) (i : Fin n) : (∫ ω, Y a i ω ∂P) = 0 := by
    change (∫ ω, F a (X i ω) ∂P) = 0
    rw [(F a).integral_comp_comm (hXint i), hCentered i, map_zero]
  have hYb (a : Fin (2 * p)) (i : Fin n) : ∀ᵐ ω ∂P, |Y a i ω| ≤ eta := by
    filter_upwards [hBound i] with ω hω
    exact ((hFace a (X i ω)).2).trans hω
  have hSum (a : Fin (2 * p)) (ω : Ω) :
      (∑ i : Fin n, Y a i) ω = F a (∑ i : Fin n, X i ω) := by
    rw [Finset.sum_apply, map_sum]
  have hYv (a : Fin (2 * p)) : variance (∑ i : Fin n, Y a i) P = 1 := by
    have heq : (∑ i : Fin n, Y a i) =
        fun ω => rectangleFaceProjection Gamma a (∑ i : Fin n, X i ω) := by
      funext ω
      exact (hSum a ω).trans (hFace a _).1
    rw [heq, hVariance a]
  have hYnorm (a : Fin (2 * p)) (i : Fin n) : ∀ᵐ ω ∂P, ‖Y a i ω‖ ≤ eta := by
    simpa only [Real.norm_eq_abs] using hYb a i
  have hMom (a : Fin (2 * p)) : (∑ i : Fin n, ∫ ω, (Y a i ω) ^ 2 ∂P) = 1 := by
    have hs := IndepFun.variance_sum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => MemLp.of_bound (hYm a i).aestronglyMeasurable eta (hYnorm a i))
      (fun i _ j _ hij => (hYi a).indepFun hij)
    rw [hYv a] at hs
    rw [hs]
    apply Finset.sum_congr rfl
    intro i _
    rw [variance_eq_integral (hYm a i).aemeasurable, hYc]
    simp only [sub_zero]
  have hMgf (t : ℝ) (ht : 0 ≤ t) (htb : t * eta ≤ 1) (a : Fin (2 * p)) :
      mgf (∑ i : Fin n, Y a i) P t ≤ Real.exp (t ^ 2) := by
    rw [(hYi a).mgf_sum (hYm a), ← mul_one (t ^ 2), ← hMom a, Finset.mul_sum,
      Real.exp_sum]
    apply Finset.prod_le_prod
    · intro i _
      change 0 ≤ ∫ ω, Real.exp (t * Y a i ω) ∂P
      exact integral_nonneg (fun _ => (Real.exp_pos _).le)
    · intro i _
      change (∫ ω, Real.exp (t * Y a i ω) ∂P) ≤
        Real.exp (t ^ 2 * ∫ ω, (Y a i ω) ^ 2 ∂P)
      have hi : Integrable (Y a i) P :=
        Integrable.of_bound (hYm a i).aestronglyMeasurable eta (hYnorm a i)
      have hsq : Integrable (fun ω => (Y a i ω) ^ 2) P := by
        refine Integrable.of_bound (by fun_prop) (eta ^ 2) ?_
        filter_upwards [hYb a i] with ω hw
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        rw [← sq_abs (Y a i ω)]
        gcongr
      have he : Integrable (fun ω => Real.exp (t * Y a i ω)) P := by
        refine Integrable.of_bound (by fun_prop) (Real.exp (t * eta)) ?_
        filter_upwards [hYb a i] with ω hw
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hw) ht)
      calc
        _ ≤ ∫ ω, (1 + t * Y a i ω) + t ^ 2 * (Y a i ω) ^ 2 ∂P := by
          apply integral_mono_ae he ((integrable_const _).add (hi.const_mul t) |>.add
            (hsq.const_mul (t ^ 2)))
          filter_upwards [hYb a i] with ω hw
          have habs : |t * Y a i ω| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg ht]
            exact (mul_le_mul_of_nonneg_left hw ht).trans htb
          have hh := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le habs)
          change Real.exp (t * Y a i ω) ≤ 1 + t * Y a i ω + t ^ 2 * (Y a i ω) ^ 2
          nlinarith only [hh]
        _ = 1 + t ^ 2 * (∫ ω, (Y a i ω) ^ 2 ∂P) := by
          have hlin : Integrable (fun ω => 1 + t * Y a i ω) P :=
            (integrable_const (1 : ℝ)).add (hi.const_mul t)
          rw [integral_add hlin (hsq.const_mul (t ^ 2)),
            integral_add (integrable_const (1 : ℝ)) (hi.const_mul t), integral_const_mul,
            integral_const_mul, hYc]
          simp
        _ ≤ _ := by
          simpa only [add_comm] using (Real.add_one_le_exp (t ^ 2 * ∫ ω, (Y a i ω) ^ 2 ∂P))
  let L := Real.log (Real.exp 1 * (p : ℝ))
  change _ ≤ 2 * Real.sqrt L + 2 * eta * L
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hpOne : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [Real.log_mul (Real.exp_pos _).ne' hpR.ne', Real.log_exp]
    linarith [Real.log_nonneg hpOne]
  have hL0 : 0 ≤ L := by linarith
  have hLog : Real.log (2 * (p : ℝ)) ≤ L := by
    apply Real.log_le_log (by positivity)
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact mul_le_mul_of_nonneg_right he hpR.le
  let d := 1 / Real.sqrt L + 2 * eta
  have hs : 0 < Real.sqrt L := by positivity
  have hs2 := Real.sq_sqrt hL0
  have hd : 0 < d := by
    dsimp [d]
    positivity
  let t := 1 / d
  have ht : 0 < t := by positivity
  have htd : t * d = 1 := by
    dsimp [t]
    field_simp
  have htEta : t * eta ≤ 1 := by
    calc
      t * eta ≤ t * d := mul_le_mul_of_nonneg_left (by
        dsimp [d]
        have hi : 0 ≤ 1 / Real.sqrt L := by positivity
        linarith) ht.le
      _ = 1 := htd
  have htL : t ≤ Real.sqrt L := by
    apply (div_le_iff₀ hd).2
    dsimp [d]
    have hsi : Real.sqrt L * (1 / Real.sqrt L) = 1 := by
      field_simp
    rw [mul_add, hsi]
    have hnonneg : 0 ≤ Real.sqrt L * (2 * eta) := by positivity
    linarith
  let S (ω : Ω) : Fin r → ℝ := ∑ i : Fin n, X i ω
  let N (ω : Ω) : ℝ := rectangleFaceNorm Gamma (S ω)
  have hSm : Measurable S := by
    dsimp only [S]
    fun_prop
  have hNm : Measurable N := (A.continuous.norm.measurable.comp hSm)
  have hNb : ∀ᵐ ω ∂P, N ω ≤ (n : ℝ) * eta := by
    filter_upwards [Filter.eventually_all.mpr hBound] with ω hw
    change ‖A (∑ i : Fin n, X i ω)‖ ≤ _
    rw [map_sum]
    calc
      _ ≤ ∑ i : Fin n, ‖A (X i ω)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, eta := Finset.sum_le_sum (fun i _ => hw i)
      _ = _ := by simp
  have hN0 (ω : Ω) : 0 ≤ N ω := norm_nonneg _
  have hNi : Integrable N P := by
    refine Integrable.of_bound hNm.aestronglyMeasurable ((n : ℝ) * eta) ?_
    filter_upwards [hNb] with ω hw
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hN0 ω)] using hw
  have hExpInt (f : Ω → ℝ) (hm : Measurable f) (hb : f ≤ᶠ[ae P] N) :
      Integrable (fun ω => Real.exp (t * f ω)) P := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (t * ((n : ℝ) * eta))) ?_
    filter_upwards [hb, hNb] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h1.trans h2) ht.le)
  have hMax (x : Fin r → ℝ) : ∃ a : Fin (2 * p), rectangleFaceNorm Gamma x = F a x := by
    letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin p => |Gamma.mulVec x j|)
    have hNj : rectangleFaceNorm Gamma x = |Gamma.mulVec x j| :=
      (Statlib.HighDim.CovarianceMatrix.pi_real_norm_eq_sup_abs (Gamma.mulVec x)).trans hj
    by_cases hj0 : 0 ≤ Gamma.mulVec x j
    · refine ⟨Fin.cast (two_mul p).symm (Fin.castAdd p j), ?_⟩
      simp [hNj, abs_of_nonneg hj0, F, hA]
    · refine ⟨Fin.cast (two_mul p).symm (Fin.natAdd p j), ?_⟩
      have hc : Fin.cast (two_mul p) (Fin.cast (two_mul p).symm (Fin.natAdd p j)) =
          Fin.natAdd p j := by simp
      simp only [hNj, abs_of_nonpos (le_of_not_ge hj0), F, hc, Fin.addCases_right]
      rfl
  let B (a : Fin (2 * p)) (ω : Ω) := Real.exp (t * F a (S ω))
  have hBi (a : Fin (2 * p)) : Integrable (B a) P := by
    refine hExpInt (fun ω => F a (S ω)) ((F a).continuous.measurable.comp hSm) ?_
    exact Filter.Eventually.of_forall (fun ω => (le_abs_self _).trans (hFace a (S ω)).2)
  have hBm (a : Fin (2 * p)) : (∫ ω, B a ω ∂P) ≤ Real.exp (t ^ 2) := by
    have heq (ω : Ω) : B a ω = Real.exp (t * (∑ i : Fin n, Y a i) ω) := by
      dsimp only [B]
      rw [hSum a ω]
    simpa only [heq, mgf] using hMgf t ht.le htEta a
  have hJen := convexOn_exp.map_integral_le (μ := P) (f := fun ω => t * N ω)
    Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _ => Set.mem_univ _)) (hNi.const_mul t)
    (hExpInt N hNm (Filter.Eventually.of_forall (fun _ => le_rfl)))
  rw [integral_const_mul] at hJen
  have hExp : Real.exp (t * ∫ ω, N ω ∂P) ≤ (2 * (p : ℝ)) * Real.exp (t ^ 2) := by
    calc
      _ ≤ ∫ ω, Real.exp (t * N ω) ∂P := hJen
      _ ≤ ∫ ω, ∑ a : Fin (2 * p), B a ω ∂P := by
        apply integral_mono_ae (hExpInt N hNm (Filter.Eventually.of_forall (fun _ => le_rfl)))
          (integrable_finset_sum _ (fun a _ => hBi a))
        refine Filter.Eventually.of_forall (fun ω => ?_)
        obtain ⟨a, ha⟩ := hMax (S ω)
        change Real.exp (t * rectangleFaceNorm Gamma (S ω)) ≤ ∑ b : Fin (2 * p), B b ω
        rw [ha]
        exact Finset.single_le_sum (f := fun b => B b ω) (fun b _ => (Real.exp_pos _).le)
          (Finset.mem_univ a)
      _ = ∑ a : Fin (2 * p), ∫ ω, B a ω ∂P :=
        integral_finset_sum _ (fun a _ => hBi a)
      _ ≤ ∑ _a : Fin (2 * p), Real.exp (t ^ 2) := Finset.sum_le_sum (fun a _ => hBm a)
      _ = _ := by simp
  have hLogExp := Real.log_le_log (Real.exp_pos _) hExp
  rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hLogExp
  have hEst : (∫ ω, N ω ∂P) ≤ L * d + t := by
    suffices hh : t * (∫ ω, N ω ∂P) ≤ t * (L * d + t) by
      by_contra! hbad
      exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left hbad ht)
    calc
      _ ≤ L + t ^ 2 := by linarith only [hLogExp, hLog]
      _ = t * (L * d + t) := by
        calc
          _ = L * (t * d) + t ^ 2 := by rw [htd, mul_one]
          _ = _ := by ring
  calc
    (∫ ω, N ω ∂P) ≤ L * d + t := hEst
    _ ≤ 2 * Real.sqrt L + 2 * eta * L := by
      have hls : L * (1 / Real.sqrt L) = Real.sqrt L := by
        field_simp
        nlinarith only [hs2]
      dsimp [d]
      rw [mul_add, hls]
      linarith only [htL]
  /- @proof-region region.target-node.session.3ebc763931af2475 end -/

end Statlib.Imported

