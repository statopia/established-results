import Lean
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Vocabulary
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Base
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.ProvedNodes.Node_2104439270_48cfd28e_edbbb28b

namespace PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation
open GaussianSeedInterpolation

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
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation

set_option autoImplicit false in
theorem fixed_mask_gaussian_derivative_ab2ce69a : ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (r : ℕ) (S : Ω → Support r) (G : ΩG → Support r)
    (hSMeas : Measurable S)
    (hSBound : ∃ C : ℝ, ∀ᵐ omega ∂P, ‖S omega‖ ≤ C)
    (hGMeas : Measurable G)
    (hG : Measure.map (fun omega : ΩG => EuclideanSpace.equiv (Fin r) ℝ (G omega)) Q =
      Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r)
    (eps : ℝ) (heps : 0 ≤ eps) (gamma : ℝ → ℝ)
    (hgamma : ContDiffOn ℝ 1 gamma (Set.Ioo 0 1))
    (f : Support r → ℝ) (hf : ContDiff ℝ 2 f)
    (hfBound1 : ∃ C : ℝ, ∀ x : Support r, ‖fderiv ℝ f x‖ ≤ C)
    (hfBound2 : ∃ C : ℝ, ∀ x : Support r, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1),
    let X (v : ℝ) (omega : Ω × ΩG) : Support r :=
      gamma v • S omega.1 + Real.sqrt (v + eps) • G omega.2
    let e := EuclideanSpace.basisFun (Fin r) ℝ
    HasDerivAt (fun v : ℝ => ∫ omega, f (X v omega) ∂(P.prod Q))
      ((1 / 2 : ℝ) * (∫ omega, (∑ j : Fin r,
          iteratedFDeriv ℝ 2 f (X t omega) ![e j, e j]) ∂(P.prod Q)) +
        deriv gamma t * (∫ omega, fderiv ℝ f (X t omega) (S omega.1) ∂(P.prod Q))) t := by
  /- @proof-region region.target-node.session.aeb639864d8ff56a begin -/
  intro Ω ΩG _ _ P Q _ _ r S G hSMeas hSBound hGMeas hG eps heps gamma hgamma
    f hf hfBound1 hfBound2 t ht X e
  obtain ⟨C, hC⟩ := hSBound
  obtain ⟨B, hB⟩ := hfBound1
  obtain ⟨D, hD⟩ := hfBound2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hGcoordMeas : Measurable (fun w => EuclideanSpace.equiv (Fin r) ℝ (G w)) :=
    (EuclideanSpace.measurableEquiv (Fin r)).measurable.comp hGMeas
  have hGexp : Integrable (fun w => Real.exp ‖EuclideanSpace.equiv (Fin r) ℝ (G w)‖) Q := by
    have hm := (integrable_map_measure (μ := Q)
      (g := fun x : Fin r → ℝ => Real.exp ‖x‖)
      (by fun_prop) hGcoordMeas.aemeasurable).mp
    apply hm
    rw [hG]
    simpa using Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_norm_standardPi_of_nonneg r 1 zero_le_one
  have hGint : Integrable G Q := by
    refine (hGexp.const_mul (r : ℝ)).mono' hGMeas.aestronglyMeasurable ?_
    filter_upwards [] with w
    let a := ‖EuclideanSpace.equiv (Fin r) ℝ (G w)‖
    have ha : 0 ≤ a := norm_nonneg _
    have hsum : (∑ i : Fin r, ‖(G w).ofLp i‖ ^ 2) ≤ ∑ _i : Fin r, a ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : ‖(G w).ofLp i‖ ≤ a := norm_le_pi_norm (EuclideanSpace.equiv (Fin r) ℝ (G w)) i
      nlinarith [norm_nonneg ((G w).ofLp i)]
    have hsum' : (∑ _i : Fin r, a ^ 2) ≤ ((r : ℝ) * a) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      cases r with
      | zero => simp
      | succ n =>
        have hn : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        nlinarith [mul_nonneg (sub_nonneg.mpr hn) (mul_nonneg (show 0 ≤ (↑(n + 1) : ℝ) by positivity) (sq_nonneg a))]
    calc
      ‖G w‖ ≤ (r : ℝ) * a := by
        rw [EuclideanSpace.norm_eq]
        exact (Real.sqrt_le_sqrt (hsum.trans hsum')).trans_eq (Real.sqrt_sq (by positivity))
      _ ≤ (r : ℝ) * Real.exp a := by
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp a]) (by positivity)
  have hSint : Integrable S P := by
    exact (integrable_const C).mono' hSMeas.aestronglyMeasurable hC
  have hSP : Integrable (fun w : Ω × ΩG => S w.1) (P.prod Q) := hSint.comp_fst Q
  have hGQ : Integrable (fun w : Ω × ΩG => G w.2) (P.prod Q) := hGint.comp_snd P
  have hXm (v : ℝ) : Measurable (X v) := by
    change Measurable (fun w : Ω × ΩG => gamma v • S w.1 + Real.sqrt (v + eps) • G w.2)
    fun_prop
  have hXi (v : ℝ) : Integrable (X v) (P.prod Q) :=
    (hSP.smul (gamma v)).add (hGQ.smul (Real.sqrt (v + eps)))
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hfl : LipschitzWith ⟨B, hB0⟩ f := lipschitzWith_of_nnnorm_fderiv_le hfd hB
  have hfi (v : ℝ) : Integrable (fun w => f (X v w)) (P.prod Q) := by
    refine ((integrable_const ‖f 0‖).add ((hXi v).norm.const_mul B)).mono'
      (hf.continuous.measurable.comp (hXm v)).aestronglyMeasurable ?_
    filter_upwards [] with w
    have hh := hfl.dist_le_mul (X v w) 0
    rw [dist_eq_norm, dist_zero_right] at hh
    change ‖f (X v w) - f 0‖ ≤ B * ‖X v w‖ at hh
    calc
      ‖f (X v w)‖ ≤ ‖f (X v w) - f 0‖ + ‖f 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (f (X v w) - f 0) (f 0)
      _ ≤ _ := by change _ ≤ ‖f 0‖ + B * ‖X v w‖; linarith
  let ds (v : ℝ) := 1 / (2 * Real.sqrt (v + eps))
  have htpos : 0 < t + eps := add_pos_of_pos_of_nonneg ht.1 heps
  have hsqrt (v : ℝ) (hv : 0 < v + eps) :
      HasDerivAt (fun u : ℝ => Real.sqrt (u + eps)) (ds v) v := by
    simpa [ds, Function.comp_def] using (Real.hasDerivAt_sqrt hv.ne').comp v
      ((hasDerivAt_id v).add_const eps)
  have hgd (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt gamma (deriv gamma v) v :=
    ((hgamma.contDiffAt (isOpen_Ioo.mem_nhds hv)).differentiableAt (by norm_num)).hasDerivAt
  let F' (v : ℝ) (w : Ω × ΩG) :=
    fderiv ℝ f (X v w) (deriv gamma v • S w.1 + ds v • G w.2)
  have hFd (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) (w : Ω × ΩG) :
      HasDerivAt (fun u => f (X u w)) (F' v w) v :=
    (hfd (X v w)).hasFDerivAt.comp_hasDerivAt v
      (((hgd v hv).smul_const (S w.1)).add
        ((hsqrt v (add_pos_of_pos_of_nonneg hv.1 heps)).smul_const (G w.2)))
  have hF'm (v : ℝ) : Measurable (F' v) := by
    have hh : Measurable (fun w => fderiv ℝ f (X v w)) := hfc.measurable.comp (hXm v)
    change Measurable (fun w : Ω × ΩG =>
      fderiv ℝ f (X v w) (deriv gamma v • S w.1 + ds v • G w.2))
    fun_prop
  have hgc : ContinuousAt (deriv gamma) t := by
    have hc : ContinuousOn (deriv gamma) (Set.Ioo (0 : ℝ) 1) := by
      refine ((hgamma.continuousOn_fderivWithin (uniqueDiffOn_Ioo 0 1) le_rfl).clm_apply
        (continuousOn_const (c := (1 : ℝ)))).congr ?_
      intro v hv
      change _ = fderivWithin ℝ gamma (Set.Ioo 0 1) v 1
      rw [fderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hv), fderiv_apply_one_eq_deriv]
    exact hc.continuousAt (isOpen_Ioo.mem_nhds ht)
  have hsc : ContinuousAt ds t := by
    have hs : Continuous (fun v : ℝ => 2 * Real.sqrt (v + eps)) := by fun_prop
    exact continuousAt_const.div hs.continuousAt (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr htpos))
  let A := ‖deriv gamma t‖ + 1
  let K := ‖ds t‖ + 1
  have hgB : ∀ᶠ v in nhds t, ‖deriv gamma v‖ < A :=
    hgc.norm.eventually_lt continuousAt_const (by dsimp [A]; linarith)
  have hsB : ∀ᶠ v in nhds t, ‖ds v‖ < K :=
    hsc.norm.eventually_lt continuousAt_const (by dsimp [K]; linarith)
  let U := {v : ℝ | v ∈ Set.Ioo (0 : ℝ) 1 ∧ ‖deriv gamma v‖ < A ∧ ‖ds v‖ < K}
  have hU : U ∈ nhds t :=
    (show ∀ᶠ v in nhds t, v ∈ Set.Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds ht).and (hgB.and hsB)
  let bnd (w : Ω × ΩG) := B * (A * ‖S w.1‖ + K * ‖G w.2‖)
  have hbndi : Integrable bnd (P.prod Q) :=
    ((hSP.norm.const_mul A).add (hGQ.norm.const_mul K)).const_mul B
  have hbnd (w : Ω × ΩG) (v : ℝ) (hv : v ∈ U) : ‖F' v w‖ ≤ bnd w := by
    change v ∈ Set.Ioo (0 : ℝ) 1 ∧ ‖deriv gamma v‖ < A ∧ ‖ds v‖ < K at hv
    let y := deriv gamma v • S w.1 + ds v • G w.2
    have hy : ‖y‖ ≤ A * ‖S w.1‖ + K * ‖G w.2‖ := by
      dsimp [y]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_right hv.2.1.le (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hv.2.2.le (norm_nonneg _))
    exact ((fderiv ℝ f (X v w)).le_opNorm y).trans
      (mul_le_mul (hB _) hy (norm_nonneg _) hB0)
  have hdiff : HasDerivAt (fun v => ∫ w, f (X v w) ∂(P.prod Q))
      (∫ w, F' t w ∂(P.prod Q)) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F') hU
      (Filter.Eventually.of_forall fun v => (hf.continuous.measurable.comp (hXm v)).aestronglyMeasurable)
      (hfi t) (hF'm t).aestronglyMeasurable (Filter.Eventually.of_forall hbnd) hbndi
      (Filter.Eventually.of_forall fun w v hv => hFd v hv.1 w)).2
  let L (w : Ω × ΩG) := fderiv ℝ f (X t w) (S w.1)
  let M (w : Ω × ΩG) := fderiv ℝ f (X t w) (G w.2)
  have hLi : Integrable L (P.prod Q) := by
    refine (hSP.norm.const_mul B).mono' ?_ ?_
    · have hh : Measurable (fun w => fderiv ℝ f (X t w)) := hfc.measurable.comp (hXm t)
      dsimp [L]
      exact (show Measurable _ by fun_prop).aestronglyMeasurable
    · filter_upwards [] with w
      exact ((fderiv ℝ f (X t w)).le_opNorm (S w.1)).trans
        (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
  have hMi : Integrable M (P.prod Q) := by
    refine (hGQ.norm.const_mul B).mono' ?_ ?_
    · have hh : Measurable (fun w => fderiv ℝ f (X t w)) := hfc.measurable.comp (hXm t)
      dsimp [M]
      exact (show Measurable _ by fun_prop).aestronglyMeasurable
    · filter_upwards [] with w
      exact ((fderiv ℝ f (X t w)).le_opNorm (G w.2)).trans
        (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
  have hsplit : (∫ w, F' t w ∂(P.prod Q)) =
      deriv gamma t * (∫ w, L w ∂(P.prod Q)) + ds t * (∫ w, M w ∂(P.prod Q)) := by
    have heq (w : Ω × ΩG) : F' t w = deriv gamma t * L w + ds t * M w := by
      simp [F', L, M, map_add, map_smul]
    simp_rw [heq]
    rw [integral_add (hLi.const_mul _) (hMi.const_mul _), integral_const_mul, integral_const_mul]
  let σ := Real.sqrt (t + eps)
  have hσ : 0 < σ := Real.sqrt_pos.2 htpos
  let H (x : Support r) (j : Fin r) := iteratedFDeriv ℝ 2 f x ![e j, e j]
  let c (z : Support r) (j : Fin r) := EuclideanSpace.equiv (Fin r) ℝ z j
  have he (j : Fin r) : ‖e j‖ = 1 := e.orthonormal.norm_eq_one j
  have hH (x : Support r) (j : Fin r) : ‖H x j‖ ≤ D := by
    have hh := (iteratedFDeriv ℝ 2 f x).le_opNorm ![e j, e j]
    change ‖H x j‖ ≤ _ at hh
    simpa [Fin.prod_univ_two, he j] using hh.trans (mul_le_mul_of_nonneg_right (hD x) (by positivity))
  have hfc1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  let V (a : Support r) (z : Support r) := a + σ • z
  let J (a : Support r) (j : Fin r) (z : Support r) := fderiv ℝ f (V a z) (e j)
  have hJc (a : Support r) (j : Fin r) : ContDiff ℝ 1 (J a j) := by
    have hV : ContDiff ℝ 1 (V a) := by dsimp [V]; fun_prop
    exact (hfc1.comp hV).clm_apply contDiff_const
  have hJb (a : Support r) (j : Fin r) (z : Support r) : ‖J a j z‖ ≤ B := by
    change ‖fderiv ℝ f (V a z) (e j)‖ ≤ B
    simpa [he j] using ((fderiv ℝ f (V a z)).le_opNorm (e j)).trans
      (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
  have hJd (a : Support r) (j k : Fin r) (z : Support r) :
      fderiv ℝ (J a j) z (e k) = σ * iteratedFDeriv ℝ 2 f (V a z) ![e k, e j] := by
    let T := σ • ContinuousLinearMap.id ℝ (Support r)
    let E := ContinuousLinearMap.apply ℝ ℝ (e j)
    have hV : HasFDerivAt (V a) T z := by
      simpa [V, T] using (((ContinuousLinearMap.id ℝ (Support r)).hasFDerivAt
        (x := z)).const_smul σ).const_add a
    have hh := E.hasFDerivAt.comp z
      (((hfc1.differentiable (by norm_num)) (V a z)).hasFDerivAt.comp z hV)
    have hEq : (fun y => E (fderiv ℝ f (V a y))) = J a j := rfl
    have hdd : fderiv ℝ (J a j) z = E.comp ((fderiv ℝ (fderiv ℝ f) (V a z)).comp T) := by
      rw [← hEq]
      exact hh.fderiv
    rw [hdd]
    simp only [ContinuousLinearMap.comp_apply]
    change (fderiv ℝ (fderiv ℝ f) (V a z) (σ • e k)) (e j) = _
    rw [map_smul, iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
    rfl
  have hHc (j : Fin r) : Continuous (fun x => H x j) := by
    have hc : Continuous (fun x => iteratedFDeriv ℝ 2 f x) :=
      hf.continuous_iteratedFDeriv (by norm_num)
    exact hc.eval continuous_const
  have hcm (j : Fin r) : Measurable (fun w => c (G w) j) :=
    (measurable_pi_apply j).comp hGcoordMeas
  have hci (j : Fin r) : Integrable (fun w => c (G w) j) Q := by
    refine hGexp.mono' (hcm j).aestronglyMeasurable ?_
    filter_upwards [] with w
    exact (norm_le_pi_norm (EuclideanSpace.equiv (Fin r) ℝ (G w)) j).trans
      (by linarith [Real.add_one_le_exp ‖EuclideanSpace.equiv (Fin r) ℝ (G w)‖])
  have hprodB (a z : Support r) (j : Fin r) : ‖c z j * J a j z‖ ≤ B * ‖c z j‖ := by
    rw [norm_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hJb a j z) (norm_nonneg _)
  have hsec (a : Support r) (j : Fin r) :
      (∫ w, c (G w) j * J a j (G w) ∂Q) = σ * (∫ w, H (V a (G w)) j ∂Q) := by
    have hi (k : Fin r) : Integrable (fun w => c (G w) k * J a j (G w)) Q := by
      refine ((hci k).norm.const_mul B).mono'
        ((hcm k).mul ((hJc a j).continuous.measurable.comp hGMeas)).aestronglyMeasurable ?_
      filter_upwards [] with w
      rw [norm_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hJb a j (G w)) (norm_nonneg _)
    have hp (k : Fin r) : Integrable (fun w => fderiv ℝ (J a j) (G w) (e k)) Q := by
      have hb (z : Support r) : ‖fderiv ℝ (J a j) z (e k)‖ ≤ σ * D := by
        rw [hJd, norm_mul, Real.norm_eq_abs σ, abs_of_pos hσ]
        apply mul_le_mul_of_nonneg_left _ hσ.le
        have hh : ‖iteratedFDeriv ℝ 2 f (V a z) ![e k, e j]‖ ≤
            ‖iteratedFDeriv ℝ 2 f (V a z)‖ := by
          simpa [Fin.prod_univ_two, he j, he k] using
            (iteratedFDeriv ℝ 2 f (V a z)).le_opNorm ![e k, e j]
        exact hh.trans (hD _)
      have hc : Continuous (fun z => fderiv ℝ (J a j) z (e k)) :=
        ((hJc a j).continuous_fderiv (by norm_num)).clm_apply continuous_const
      exact (integrable_const (σ * D)).mono' (hc.measurable.comp hGMeas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => hb (G w))
    have hr : 1 ≤ r := by have := j.isLt; omega
    have hh := statopia_math_node_2104439270_48cfd28e Q r hr G hGMeas hG
      (J a j) (hJc a j) hi hp j
    change (∫ w, c (G w) j * J a j (G w) ∂Q) =
      (∫ w, fderiv ℝ (J a j) (G w) (e j) ∂Q) at hh
    simp only [hJd] at hh
    exact hh.trans (integral_const_mul σ (fun w => H (V a (G w)) j))
  let Hj (j : Fin r) (w : Ω × ΩG) := H (X t w) j
  let Mj (j : Fin r) (w : Ω × ΩG) := c (G w.2) j * J (gamma t • S w.1) j (G w.2)
  have hHji (j : Fin r) : Integrable (Hj j) (P.prod Q) := by
    exact (integrable_const D).mono' ((hHc j).measurable.comp (hXm t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => hH (X t w) j)
  have hMji (j : Fin r) : Integrable (Mj j) (P.prod Q) := by
    have hh : Measurable (fun w : Ω × ΩG => fderiv ℝ f (X t w) (e j)) :=
      (hfc.clm_apply continuous_const).measurable.comp (hXm t)
    have hm : Measurable (Mj j) := ((hcm j).comp measurable_snd).mul hh
    exact (((hci j).comp_snd P).norm.const_mul B).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => hprodB (gamma t • S w.1) (G w.2) j)
  have hMj (j : Fin r) : (∫ w, Mj j w ∂(P.prod Q)) = σ * (∫ w, Hj j w ∂(P.prod Q)) := by
    rw [integral_prod _ (hMji j), integral_prod _ (hHji j), ← integral_const_mul]
    congr 1
    funext a
    exact hsec (gamma t • S a) j
  have hMsum (w : Ω × ΩG) : M w = ∑ j : Fin r, Mj j w := by
    have hrepr : (∑ j : Fin r, c (G w.2) j • e j) = G w.2 := by
      simpa only [e, c, EuclideanSpace.basisFun_repr] using e.sum_repr (G w.2)
    change fderiv ℝ f (X t w) (G w.2) = _
    conv_lhs => rw [← hrepr]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    rfl
  have hGauss : (∫ w, M w ∂(P.prod Q)) = σ * (∫ w, ∑ j : Fin r, Hj j w ∂(P.prod Q)) := by
    simp_rw [hMsum]
    rw [integral_finset_sum _ (fun j _ => hMji j), integral_finset_sum _ (fun j _ => hHji j), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hMj j)
  have hcoef : ds t * σ = 1 / 2 := by
    change 1 / (2 * σ) * σ = 1 / 2
    field_simp [hσ.ne']
  rw [hsplit, hGauss, ← mul_assoc, hcoef, add_comm] at hdiff
  exact hdiff
  /- @proof-region region.target-node.session.aeb639864d8ff56a end -/

end

end Statlib.Imported

