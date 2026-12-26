import Lean
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Vocabulary
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Base
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.ProvedNodes.Node_2504052958_1ba701be_5397214e
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.ProvedNodes.Node_2867053863_ef645a13_1d4b83d4
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.ProvedNodes.Node_4024810528_87220918_6ce421ab

namespace PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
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
theorem paired_stein_reduction_4ba600b6 : ∀ {Ω : Type*} [mOmega : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n p r s : ℕ) (hp : 1 ≤ p) (hr : 1 ≤ r) (hs : s = 1 ∨ s = 2)
    (Gamma : Matrix (Fin p) (Fin r) ℝ) (a : Fin (p + p) → ℝ)
    (h sigma delta : ℝ) (hh : 0 < h) (hSigma : 0 < sigma) (hDelta : 0 < delta)
    (H : MeasurableSpace Ω) (hH : H ≤ mOmega) (V0 G : Ω → Support r)
    (hV0 : @Measurable Ω (Support r) H inferInstance V0)
    (hGMeas : @Measurable Ω (Support r) mOmega inferInstance G)
    (hGGaussian : IsGaussian (@Measure.map Ω (Support r) mOmega inferInstance G P))
    (hGMean : @integral Ω (Support r) inferInstance inferInstance mOmega P G = 0)
    (hGCov : ∀ k l : Fin r,
      @covariance Ω mOmega (fun omega => EuclideanSpace.equiv (Fin r) ℝ (G omega) k)
        (fun omega => EuclideanSpace.equiv (Fin r) ℝ (G omega) l) P =
          (1 : Matrix (Fin r) (Fin r) ℝ) k l)
    (hIndep : @Indep Ω H (MeasurableSpace.comap G inferInstance) mOmega P)
    (Z : Fin n → Ω → Support r) (D : Fin n → Fin s → Ω → Support r)
    (v : Fin n → Ω → Support r)
    (hArrayMeas : @Measurable Ω _ mOmega inferInstance (fun (omega : Ω) (i : Fin n) =>
      (Z i omega, (fun d : Fin s => D i d omega), v i omega)))
    (hCondIndep : @condIndepFields Ω mOmega P H
      (MeasurableSpace.comap
        (fun omega (i : Fin n) => (Z i omega, (fun d : Fin s => D i d omega), v i omega))
        inferInstance)
      (MeasurableSpace.comap G inferInstance))
    (hZ : ∀ i : Fin n, @MemLp (Support r) inferInstance Ω mOmega inferInstance (Z i) 2 P)
    (hD : ∀ᵐ omega ∂P, ∀ (i : Fin n) (d : Fin s), faceNorm Gamma (D i d omega) ≤ delta),
    let F : Support r → ℝ := smoother Gamma a h
    let pi : Fin (p + p) → Support r → ℝ :=
      fun j x => F x * Real.exp ((face Gamma j x - a j) / h)
    let W1 : Fin (p + p) → Support r → ℝ := fun j x => F x * pi j x
    let W2 : Fin (p + p) → Fin (p + p) → Support r → ℝ :=
      fun j k x => F x * pi j x * pi k x
    let U : Ω → Support r := fun omega => V0 omega + sigma • G omega
    let outer : Support r → Matrix (Fin r) (Fin r) ℝ := fun x =>
      Matrix.vecMulVec (EuclideanSpace.equiv (Fin r) ℝ x) (EuclideanSpace.equiv (Fin r) ℝ x)
    let Q : Support r → Matrix (Fin r) (Fin r) ℝ := fun g => outer g - 1
    let B : Fin n → Ω → ℝ := fun i omega => Matrix.trace (Q (G omega) * outer (Z i omega))
    let X : Fin n → Ω → Support r := fun i omega => U omega + v i omega
    let LHS : ℝ := @pairedSum Ω mOmega n r s P F U Z D v
    (∀ i : Fin n, @Integrable ℝ inferInstance inferInstance Ω mOmega (fun omega => iteratedFDeriv ℝ (2 + s) F (X i omega)
      (Fin.addCases (fun _ : Fin 2 => Z i omega) (fun d : Fin s => D i d omega))) P) ∧
    (∀ hs1 : s = 1,
      let d1 : Fin s := Fin.cast hs1.symm (0 : Fin 1)
      let t1 : Fin n → Fin (p + p) → Ω → ℝ := fun i j omega =>
        B i omega * face Gamma j (D i d1 omega) * W1 j (X i omega)
      let T1 : ℝ := ∑ i : Fin n, ∑ j : Fin (p + p), @integral Ω ℝ inferInstance inferInstance mOmega P (t1 i j)
      (∀ (i : Fin n) (j : Fin (p + p)), @Integrable ℝ inferInstance inferInstance Ω mOmega (t1 i j) P) ∧
        LHS = -((sigma ^ (2 : ℕ))⁻¹) * h⁻¹ * T1) ∧
    (∀ hs2 : s = 2,
      let d1 : Fin s := Fin.cast hs2.symm (0 : Fin 2)
      let d2 : Fin s := Fin.cast hs2.symm (1 : Fin 2)
      let t21 : Fin n → Fin (p + p) → Ω → ℝ := fun i j omega =>
        B i omega * face Gamma j (D i d1 omega) * face Gamma j (D i d2 omega) *
          W1 j (X i omega)
      let t22 : Fin n → Fin (p + p) → Fin (p + p) → Ω → ℝ := fun i j k omega =>
        B i omega * face Gamma j (D i d1 omega) * face Gamma k (D i d2 omega) *
          W2 j k (X i omega)
      let T21 : ℝ := ∑ i : Fin n, ∑ j : Fin (p + p), @integral Ω ℝ inferInstance inferInstance mOmega P (t21 i j)
      let T22 : ℝ := ∑ i : Fin n, ∑ j : Fin (p + p), ∑ k : Fin (p + p),
        @integral Ω ℝ inferInstance inferInstance mOmega P (t22 i j k)
      (∀ (i : Fin n) (j : Fin (p + p)), @Integrable ℝ inferInstance inferInstance Ω mOmega (t21 i j) P) ∧
      (∀ (i : Fin n) (j k : Fin (p + p)), @Integrable ℝ inferInstance inferInstance Ω mOmega (t22 i j k) P) ∧
        LHS = (sigma ^ (2 : ℕ))⁻¹ * (h ^ (2 : ℕ))⁻¹ * (2 * T22 - T21)) := by
  /- @proof-region region.target-node.session.23b27aa64399eb9a begin -/
  intro Ω mOmega P hP n p r s hp hr hs Gamma a h sigma delta hh hSigma hDelta
    H hH V0 G hV0 hGMeas hGGaussian hGMean hGCov hIndep Z D v hArrayMeas hCondIndep hZ hD
  intro F pi W1 W2 U outer Q B X LHS
  let A := MeasurableSpace.comap (fun (omega : Ω) (i : Fin n) =>
    (Z i omega, (fun d : Fin s => D i d omega), v i omega)) inferInstance
  have hJoin : @Indep Ω (H ⊔ A) (MeasurableSpace.comap G inferInstance) mOmega P :=
    (@conditional_gaussian_fields_87220918 Ω mOmega P hP H A (MeasurableSpace.comap G inferInstance)
      hH (measurable_iff_comap_le.mp hArrayMeas) (measurable_iff_comap_le.mp hGMeas)
      hIndep hCondIndep).1
  obtain ⟨C, hC, hCalc⟩ := smoother_derivative_bounds_1ba701be p hp h hh
  obtain ⟨hF, hW1, hW2, hBound, hFirst, hSecond⟩ := hCalc r Gamma a
  have hOrder : 2 + s ≤ 4 := by rcases hs with hs | hs <;> omega
  let Arr : Ω → (Fin n → Support r × (Fin s → Support r) × Support r) :=
    fun omega i => (Z i omega, (fun d => D i d omega), v i omega)
  let Y : Ω → Support r × (Fin n → Support r × (Fin s → Support r) × Support r) :=
    fun omega => (V0 omega, Arr omega)
  have hArrA : @Measurable Ω _ A inferInstance Arr := measurable_iff_comap_le.mpr le_rfl
  have hY : @Measurable Ω _ mOmega inferInstance Y := (hV0.mono hH le_rfl).prodMk hArrayMeas
  have hYJoin : @Measurable Ω _ (H ⊔ A) inferInstance Y :=
    (hV0.mono le_sup_left le_rfl).prodMk (hArrA.mono le_sup_right le_rfl)
  have hYG : IndepFun Y G P :=
    indep_of_indep_of_le_left hJoin (measurable_iff_comap_le.mp hYJoin)
  have hLaw := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hGMeas.aemeasurable).mp hYG
  have hZm (i : Fin n) : @Measurable Ω _ mOmega inferInstance (Z i) :=
    measurable_fst.comp ((measurable_pi_apply i).comp hArrayMeas)
  have hDm (i : Fin n) (d : Fin s) : @Measurable Ω _ mOmega inferInstance (D i d) :=
    (measurable_pi_apply d).comp (measurable_fst.comp (measurable_snd.comp
      ((measurable_pi_apply i).comp hArrayMeas)))
  have hvm (i : Fin n) : @Measurable Ω _ mOmega inferInstance (v i) :=
    measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply i).comp hArrayMeas))
  have hV0m : @Measurable Ω _ mOmega inferInstance V0 := hV0.mono hH le_rfl
  have hXm (i : Fin n) : @Measurable Ω _ mOmega inferInstance (X i) := by
    dsimp only [X, U]
    fun_prop
  have hFaceAbs (j : Fin (p + p)) (x : Support r) :
      |face Gamma j x| ≤ faceNorm Gamma x := by
    simpa only [Real.norm_eq_abs, faceNorm] using
      (norm_le_pi_norm (fun k => face Gamma k x) j)
  have hCoord (k : Fin r) : Continuous (fun x : Support r => EuclideanSpace.equiv (Fin r) ℝ x k) := by
    exact (EuclideanSpace.proj k).continuous
  have hFaceC (j : Fin (p + p)) : Continuous (face Gamma j) := by
    unfold face
    fun_prop
  let K : ℝ := ∑ j : Fin (p + p), ∑ k : Fin r, |signedNormal Gamma j k|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hFaceNorm (x : Support r) : faceNorm Gamma x ≤ K * ‖x‖ := by
    have hc (k : Fin r) : |EuclideanSpace.equiv (Fin r) ℝ x k| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x k
    unfold faceNorm
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg x))).2
    intro j
    rw [Real.norm_eq_abs]
    calc
      |face Gamma j x| ≤ ∑ k : Fin r, |signedNormal Gamma j k * EuclideanSpace.equiv (Fin r) ℝ x k| := by
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin r, |signedNormal Gamma j k| * ‖x‖ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hc k) (abs_nonneg _)
      _ ≤ K * ‖x‖ := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
        apply Finset.single_le_sum (f := fun l => ∑ k : Fin r, |signedNormal Gamma l k|)
        · intro l hl
          positivity
        · simp
  have hZsq (i : Fin n) : Integrable (fun w => ‖Z i w‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hZ i).aestronglyMeasurable).mp (hZ i)
  let muG := @Measure.map Ω (Support r) mOmega inferInstance G P
  letI : IsGaussian muG := hGGaussian
  have hpG : @MemLp (Support r) _ Ω mOmega _ G 2 P := by
    have hpId : MemLp (id : Support r → Support r) 2 muG :=
      IsGaussian.memLp_id muG 2 (by norm_num)
    exact hpId.comp_of_map (f := G) hGMeas.aemeasurable
  have hGsq : Integrable (fun w => ‖G w‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hpG.aestronglyMeasurable).mp hpG
  let wPair (z : Support r) (d : Fin s → Support r) : Fin (2 + s) → Support r :=
    Fin.addCases (fun _ : Fin 2 => z) d
  have hSlots (z : Support r) (d : Fin s → Support r) :
      (∏ l, faceNorm Gamma (wPair z d l)) = faceNorm Gamma z ^ 2 * ∏ l, faceNorm Gamma (d l) := by
    simp only [wPair, Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.prod_univ_two, pow_two]
  have hEval (m : ℕ) : Continuous (fun t : Support r × (Fin m → Support r) =>
      iteratedFDeriv ℝ m F t.1 t.2) :=
    ((hF.continuous_iteratedFDeriv (m := m) (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).comp continuous_fst).eval continuous_snd
  have hIntL (i : Fin n) : Integrable (fun w =>
      iteratedFDeriv ℝ (2 + s) F (X i w) (wPair (Z i w) (fun d => D i d w))) P := by
    have hm : @Measurable Ω _ mOmega inferInstance (fun w =>
        wPair (Z i w) (fun d => D i d w)) := by
      refine @measurable_pi_lambda Ω (Fin (2 + s)) (fun _ => Support r) mOmega _ _ ?_
      intro l
      refine Fin.addCases ?_ ?_ l
      · intro k
        simpa only [wPair, Fin.addCases_left] using hZm i
      · intro k
        simpa only [wPair, Fin.addCases_right] using hDm i k
    refine ((hZsq i).const_mul (C (2 + s) * K ^ 2 * delta ^ s)).mono'
      ((hEval (2 + s)).measurable.comp ((hXm i).prodMk hm)).aestronglyMeasurable ?_
    filter_upwards [hD] with w hw
    have hd : (∏ d : Fin s, faceNorm Gamma (D i d w)) ≤ delta ^ s := by
      calc
        _ ≤ ∏ _ : Fin s, delta := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun d _ => hw i d)
        _ = _ := by simp
    have hz : faceNorm Gamma (Z i w) ^ 2 ≤ K ^ 2 * ‖Z i w‖ ^ 2 := by
      rw [← mul_pow]
      gcongr
      all_goals first | exact hFaceNorm _ | exact norm_nonneg _
    rw [Real.norm_eq_abs]
    refine (hBound _ hOrder _ _).trans ?_
    rw [hSlots]
    calc
      _ ≤ C (2 + s) * (K ^ 2 * ‖Z i w‖ ^ 2 * delta ^ s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hz hd
          (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)) (hC _ hOrder)
      _ = _ := by ring
  let b (g z : Support r) : ℝ := (inner ℝ g z)^2 - ‖z‖^2
  have hBC (x : Support r × Support r) : b x.1 x.2 = Matrix.trace (Q x.1 * outer x.2) := by
    rcases x with ⟨g, z⟩
    have hdot (x y : Support r) : inner ℝ x y =
        (EuclideanSpace.equiv (Fin r) ℝ x) ⬝ᵥ (EuclideanSpace.equiv (Fin r) ℝ y) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      congr 1
    simp only [b, Q, outer, sub_mul, one_mul, Matrix.trace_sub, Matrix.vecMulVec_mul_vecMulVec,
      Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul, ← hdot, real_inner_self_eq_norm_sq]
    ring
  have hBpt (i : Fin n) (w : Ω) : B i w = b (G w) (Z i w) := (hBC (G w, Z i w)).symm
  have hbBound (g z : Support r) : |b g z| ≤ (‖g‖^2 + 1) * ‖z‖^2 := by
    have H : |inner ℝ g z| ≤ ‖g‖ * ‖z‖ := by
      simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) g z)
    have H2 : (inner ℝ g z)^2 ≤ ‖g‖^2 * ‖z‖^2 := by
      rw [← mul_pow, ← sq_abs (inner ℝ g z)]
      gcongr
    calc
      _ ≤ |(inner ℝ g z)^2| + |‖z‖^2| := abs_sub _ _
      _ = (inner ℝ g z)^2 + ‖z‖^2 := by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      _ ≤ _ := by nlinarith
  have hbC : Continuous (fun x : Support r × Support r => b x.1 x.2) := by
    unfold b
    fun_prop
  have hBm (i : Fin n) : @Measurable Ω ℝ mOmega inferInstance (B i) := by
    have hpair : @Measurable Ω (Support r × Support r) mOmega inferInstance
        (fun w => (G w, Z i w)) := hGMeas.prodMk (hZm i)
    have hm := hbC.measurable.comp hpair
    have he : B i = fun w => b (G w) (Z i w) := funext (hBpt i)
    rwa [he]
  have hMajor (i : Fin n) : Integrable (fun w => (‖G w‖^2 + 1) * ‖Z i w‖^2) P := by
    have hm1 : Measurable (fun y : Support r × (Fin n → Support r × (Fin s → Support r) × Support r) =>
        ‖(y.2 i).1‖^2) := by fun_prop
    have hm2 : Measurable (fun g : Support r => ‖g‖^2 + 1) := by fun_prop
    have hplus : Integrable (fun w => ‖G w‖ ^ 2 + 1) P := hGsq.add (integrable_const 1)
    have hi : IndepFun (fun w => ‖Z i w‖^2) (fun w => ‖G w‖^2 + 1) P :=
      hYG.comp hm1 hm2
    have hInt := hi.integrable_mul (hZsq i) hplus
    simpa only [Function.comp_apply, Pi.mul_apply, mul_comm] using hInt
  have hW1c (j : Fin (p + p)) : Continuous (W1 j) := by
    have hFc : Continuous F := hF.continuous
    dsimp only [W1, pi]
    fun_prop
  have hW2c (j k : Fin (p + p)) : Continuous (W2 j k) := by
    have hFc : Continuous F := hF.continuous
    dsimp only [W2, pi]
    fun_prop
  have hDabs : ∀ᵐ w ∂P, ∀ (i : Fin n) (d : Fin s) (j : Fin (p + p)),
      |face Gamma j (D i d w)| ≤ delta := by
    filter_upwards [hD] with w hw i d j
    exact (hFaceAbs _ _).trans (hw i d)
  have hIntBmul (i : Fin n) (f : Ω → ℝ) (hf : @Measurable Ω ℝ mOmega inferInstance f)
      (c : ℝ) (hc : 0 ≤ c) (hfc : ∀ᵐ w ∂P, |f w| ≤ c) :
      Integrable (fun w => B i w * f w) P := by
    refine ((hMajor i).mul_const c).mono' ((hBm i).mul hf).aestronglyMeasurable ?_
    filter_upwards [hfc] with w hw
    rw [Real.norm_eq_abs, abs_mul, hBpt]
    exact mul_le_mul (hbBound _ _) hw (abs_nonneg _) (by positivity)
  let Rhs (i : Fin n) (w : Ω) :=
    B i w * iteratedFDeriv ℝ s F (X i w) (fun d => D i d w)
  have hIntR (i : Fin n) : Integrable (Rhs i) P := by
    have hd : @Measurable Ω _ mOmega inferInstance (fun w d => D i d w) :=
      @measurable_pi_lambda Ω (Fin s) (fun _ => Support r) mOmega _ _ (hDm i)
    have hm := (hEval s).measurable.comp ((hXm i).prodMk hd)
    have hs4 : s ≤ 4 := by omega
    refine hIntBmul i _ hm (C s * delta ^ s) (mul_nonneg (hC s hs4) (pow_nonneg hDelta.le _)) ?_
    filter_upwards [hD] with w hw
    refine (hBound s hs4 _ _).trans (mul_le_mul_of_nonneg_left ?_ (hC s hs4))
    calc
      _ ≤ ∏ _ : Fin s, delta := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun d _ => hw i d)
      _ = _ := by simp
  have hIntFace (i : Fin n) (d : Fin s) (j : Fin (p + p)) :
      @Measurable Ω ℝ mOmega inferInstance (fun w => face Gamma j (D i d w)) :=
    (hFaceC j).measurable.comp (hDm i d)
  have hIt1 (i : Fin n) (d : Fin s) (j : Fin (p + p)) :
      Integrable (fun w => B i w * face Gamma j (D i d w) * W1 j (X i w)) P := by
    simp only [mul_assoc]
    refine hIntBmul i _ ((hIntFace i d j).mul ((hW1c j).measurable.comp (hXm i))) delta hDelta.le ?_
    filter_upwards [hDabs] with w hw
    rw [abs_mul]
    exact (mul_le_mul (hw i d j) (hW1 _ _) (abs_nonneg _) hDelta.le).trans_eq (mul_one _)
  have hIt2 (i : Fin n) (d e : Fin s) (j k : Fin (p + p)) (W : Support r → ℝ)
      (hWc : Continuous W) (hW : ∀ x, |W x| ≤ 1) :
      Integrable (fun w => B i w * face Gamma j (D i d w) * face Gamma k (D i e w) * W (X i w)) P := by
    simp only [mul_assoc]
    refine hIntBmul i _ ((hIntFace i d j).mul ((hIntFace i e k).mul (hWc.measurable.comp (hXm i))))
      (delta * delta) (mul_nonneg hDelta.le hDelta.le) ?_
    filter_upwards [hDabs] with w hw
    simp only [abs_mul]
    refine mul_le_mul (hw i d j) ?_ (by positivity) hDelta.le
    exact (mul_le_mul (hw i e k) (hW _) (abs_nonneg _) hDelta.le).trans_eq (mul_one _)
  have hSmooth (m : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (iteratedFDeriv ℝ m F) :=
    hF.iteratedFDeriv_right (by norm_cast)
  let sectionD (m : ℕ) (x : Support r) (d : Fin m → Support r) (g : Support r) :=
    iteratedFDeriv ℝ m F (x + sigma • g) d
  have hSecBound (m : ℕ) (hm : m ≤ 4) (x : Support r) (d : Fin m → Support r) (g : Support r) :
      |sectionD m x d g| ≤ C m * ∏ j, faceNorm Gamma (d j) := hBound m hm _ d
  have hSecSmooth (m : ℕ) (x : Support r) (d : Fin m → Support r) :
      ContDiff ℝ 1 (sectionD m x d) := by
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Support r) ℝ d
    have hev : ContDiff ℝ 1 (fun f => ev f) := by fun_prop
    have hscale : ContDiff ℝ 1 (fun g : Support r => x + sigma • g) := by fun_prop
    have hsm : ContDiff ℝ 1 (iteratedFDeriv ℝ m F) := (hSmooth m).of_le (by decide)
    exact hev.comp (hsm.comp hscale)
  have hSecDiff (m : ℕ) (x z : Support r) (d : Fin m → Support r) (g : Support r) :
      fderiv ℝ (sectionD m x d) g z = sigma * sectionD (m + 1) x (Fin.cons z d) g := by
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Support r) ℝ d
    let L : Support r →L[ℝ] Support r := sigma • ContinuousLinearMap.id ℝ (Support r)
    have hL : HasFDerivAt (fun g : Support r => x + sigma • g) L g :=
      L.hasFDerivAt.const_add x
    have hd := ((hSmooth m).differentiable (by decide) (x + sigma • g)).hasFDerivAt
    have hev := (ev.hasFDerivAt (x := iteratedFDeriv ℝ m F (x + sigma • g))).comp _ hd
    have hder := hev.comp g hL
    change HasFDerivAt (sectionD m x d) _ g at hder
    rw [hder.fderiv]
    simp only [sectionD, iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
    change ((fderiv ℝ (iteratedFDeriv ℝ m F) (x + sigma • g)) (sigma • z)) d = _
    rw [map_smul]
    rfl
  have hPairSec (m : ℕ) (hm : m = 1 ∨ m = 2) (x z : Support r)
      (d : Fin m → Support r) (g : Support r) :
      sectionD (m + 1 + 1) x (Fin.cons z (Fin.cons z d)) g =
        iteratedFDeriv ℝ (2 + m) F (x + sigma • g) (Fin.addCases (fun _ : Fin 2 => z) d) := by
    rcases hm with h | h <;> subst m <;> congr 1 <;> funext i <;> fin_cases i <;> rfl
  have hIntBoundSec (m : ℕ) (hm : m ≤ 4) (x : Support r) (d : Fin m → Support r) :
      Integrable (fun w => sectionD m x d (G w)) P := by
    have hM := (hSecSmooth m x d).continuous.measurable.comp hGMeas
    exact Integrable.of_bound hM.aestronglyMeasurable _
      (Filter.Eventually.of_forall (fun w => hSecBound m hm x d (G w)))
  let ell (z : Support r) : Support r →L[ℝ] ℝ := innerSL ℝ z
  have hEll (z g : Support r) : ell z g = inner ℝ g z := by
    change (innerSL ℝ z) g = inner ℝ g z
    rw [innerSL_apply_apply, real_inner_comm]
  have hEllBound (z g : Support r) : |ell z g| ≤ ‖z‖ * ‖g‖ := by
    simpa only [ell, innerSL_apply_apply, Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) z g)
  have hSecWeight (m : ℕ) (hm : m ≤ 4) (x z : Support r) (d : Fin m → Support r)
      (k : ℕ) (hk : k ≤ 2) :
      Integrable (fun w => (ell z (G w)) ^ k * sectionD m x d (G w)) P := by
    let M := C m * ∏ j, faceNorm Gamma (d j)
    have hM : 0 ≤ M := mul_nonneg (hC m hm) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    have hMe := (hSecSmooth m x d).continuous.measurable.comp hGMeas
    have hEllM := (ell z).continuous.measurable.comp hGMeas
    have hInt : Integrable (fun w => 1 + ‖G w‖ ^ 2) P := (integrable_const 1).add hGsq
    refine (hInt.const_mul (‖z‖ ^ k * M)).mono'
      ((hEllM.pow_const k).mul hMe).aestronglyMeasurable ?_
    filter_upwards [] with w
    have hg : ‖G w‖ ^ k ≤ 1 + ‖G w‖ ^ 2 := by
      interval_cases k <;> nlinarith [sq_nonneg (‖G w‖ - 1)]
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      _ ≤ (‖z‖ * ‖G w‖) ^ k * M :=
        mul_le_mul (by gcongr; exact hEllBound _ _) (hSecBound m hm x d (G w))
          (abs_nonneg _) (pow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _)
      _ = (‖z‖ ^ k * M) * ‖G w‖ ^ k := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (mul_nonneg (pow_nonneg (norm_nonneg _) _) hM)
  have hStein (x z : Support r) (d : Fin s → Support r) :
      (∫ w, iteratedFDeriv ℝ (2 + s) F (x + sigma • G w) (wPair z d) ∂P) =
        (sigma ^ 2)⁻¹ * (∫ w, b (G w) z * sectionD s x d (G w) ∂P) := by
    let p0 := sectionD s x d
    let p1 := sectionD (s + 1) x (Fin.cons z d)
    let p2 := sectionD (s + 1 + 1) x (Fin.cons z (Fin.cons z d))
    have hp0 : ContDiff ℝ 1 p0 := hSecSmooth _ _ _
    have hp1 : ContDiff ℝ 1 p1 := hSecSmooth _ _ _
    have h0 : ∀ g, fderiv ℝ p0 g z = sigma * p1 g := hSecDiff _ _ _ _
    have h1 : ∀ g, fderiv ℝ p1 g z = sigma * p2 g := hSecDiff _ _ _ _
    have hInt0 : Integrable (fun w => p0 (G w)) P := hIntBoundSec _ (by omega) _ _
    have hInt2 : Integrable (fun w => p2 (G w)) P := hIntBoundSec _ (by omega) _ _
    have hInt1w : Integrable (fun w => ell z (G w) * p1 (G w)) P := by
      simpa only [pow_one] using hSecWeight (s + 1) (by omega) x z (Fin.cons z d) 1 (by decide)
    have hInt0w : Integrable (fun w => ell z (G w) ^ 2 * p0 (G w)) P :=
      hSecWeight s (by omega) x z d 2 le_rfl
    have hProd : ContDiff ℝ 1 (fun g => ell z g * p0 g) := (ell z).contDiff.mul hp0
    have hProdDiff (g : Support r) : fderiv ℝ (fun g => ell z g * p0 g) g z =
        sigma * (ell z g * p1 g) + ‖z‖ ^ 2 * p0 g := by
      have hder := (ell z).hasFDerivAt.mul ((hp0.differentiable (by decide) g).hasFDerivAt)
      change (fderiv ℝ ((⇑(ell z)) * p0) g) z = _
      rw [hder.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smul_apply, h0, hEll z z, real_inner_self_eq_norm_sq]
      simp only [smul_eq_mul]
      ring
    have hD1 : Integrable (fun w => fderiv ℝ p1 (G w) z) P := by
      simpa only [h1] using hInt2.const_mul sigma
    have hD2 : Integrable (fun w => fderiv ℝ (fun g => ell z g * p0 g) (G w) z) P := by
      simpa only [hProdDiff, Pi.add_apply] using
        (hInt1w.const_mul sigma).add (hInt0.const_mul (‖z‖ ^ 2))
    have hP1 : Integrable (fun w => inner ℝ (G w) z * p1 (G w)) P := by
      simpa only [hEll] using hInt1w
    have hP2 : Integrable (fun w => inner ℝ (G w) z * (ell z (G w) * p0 (G w))) P := by
      simpa only [hEll, pow_two, mul_assoc] using hInt0w
    have ht1 := @statopia_math_node_2867053863_ef645a13 Ω mOmega P hP r hr G hGMeas hGGaussian
      hGMean hGCov z p1 hp1 hD1 hP1
    have ht2 := @statopia_math_node_2867053863_ef645a13 Ω mOmega P hP r hr G hGMeas hGGaussian
      hGMean hGCov z (fun g => ell z g * p0 g) hProd hD2 hP2
    simp only [h1, ← hEll, integral_const_mul] at ht1
    simp only [hProdDiff, ← hEll] at ht2
    rw [integral_add (hInt1w.const_mul sigma) (hInt0.const_mul (‖z‖ ^ 2)), 
      integral_const_mul, integral_const_mul, ← ht1] at ht2
    simp only [← mul_assoc, ← pow_two] at ht2
    have hb (w : Ω) : b (G w) z * sectionD s x d (G w) =
        ell z (G w) ^ 2 * p0 (G w) - ‖z‖ ^ 2 * p0 (G w) := by
      simp only [b, hEll, p0, sub_mul]
    simp only [wPair, ← hPairSec s hs x z d, hb]
    change (∫ w, p2 (G w) ∂P) = _
    rw [integral_sub hInt0w (hInt0.const_mul (‖z‖ ^ 2)), integral_const_mul]
    apply (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 hSigma.ne')).2
    calc
      _ = sigma * (sigma * (∫ w, p2 (G w) ∂P)) := by ring
      _ = _ := by linarith only [ht2]
  let E := Support r × (Fin n → Support r × (Fin s → Support r) × Support r)
  let muY := @Measure.map Ω E mOmega inferInstance Y P
  letI : IsProbabilityMeasure muY := Measure.isProbabilityMeasure_map hY.aemeasurable
  letI : IsProbabilityMeasure muG := Measure.isProbabilityMeasure_map hGMeas.aemeasurable
  have hJoint : @Measurable Ω (E × Support r) mOmega inferInstance (fun w => (Y w, G w)) :=
    hY.prodMk hGMeas
  have hIntegrate (f : E × Support r → ℝ) (hf : Measurable f)
      (hi : Integrable (fun w => f (Y w, G w)) P) :
      (∫ w, f (Y w, G w) ∂P) = ∫ y, ∫ g, f (y, g) ∂muG ∂muY := by
    have hfmap : AEStronglyMeasurable f (@Measure.map Ω (E × Support r) mOmega inferInstance (fun w => (Y w, G w)) P) :=
      hf.aestronglyMeasurable
    have hi' : Integrable f (muY.prod muG) := by
      rw [← hLaw]
      exact (integrable_map_measure hfmap hJoint.aemeasurable).2 hi
    calc
      _ = ∫ q, f q ∂muY.prod muG := by
        rw [← hLaw, integral_map hJoint.aemeasurable hfmap]
      _ = _ := integral_prod f hi'
  let base (i : Fin n) (q : E × Support r) := q.1.1 + (q.1.2 i).2.2 + sigma • q.2
  let Lf (i : Fin n) (q : E × Support r) :=
    iteratedFDeriv ℝ (2 + s) F (base i q) (wPair (q.1.2 i).1 (q.1.2 i).2.1)
  let Rf (i : Fin n) (q : E × Support r) :=
    b q.2 (q.1.2 i).1 * iteratedFDeriv ℝ s F (base i q) (q.1.2 i).2.1
  have hbaseC (i : Fin n) : Continuous (base i) := by unfold base E; fun_prop
  have hLfc (i : Fin n) : Continuous (Lf i) := by
    have hw : Continuous (fun q : E × Support r => wPair (q.1.2 i).1 (q.1.2 i).2.1) := by
      apply continuous_pi
      intro l
      refine Fin.addCases ?_ ?_ l
      · intro k
        simp only [wPair, Fin.addCases_left, E]
        fun_prop
      · intro k
        simp only [wPair, Fin.addCases_right, E]
        fun_prop
    exact (hEval (2 + s)).comp ((hbaseC i).prodMk hw)
  have hRfc (i : Fin n) : Continuous (Rf i) := by
    have hb : Continuous (fun q : E × Support r => (q.2, (q.1.2 i).1)) := by unfold E; fun_prop
    have hd : Continuous (fun q : E × Support r => (q.1.2 i).2.1) := by unfold E; fun_prop
    exact (hbC.comp hb).mul ((hEval s).comp ((hbaseC i).prodMk hd))
  have hBasePt (i : Fin n) (w : Ω) : base i (Y w, G w) = X i w := by
    change V0 w + v i w + sigma • G w = V0 w + sigma • G w + v i w
    rw [add_right_comm]
  have hLfPt (i : Fin n) (w : Ω) : Lf i (Y w, G w) =
      iteratedFDeriv ℝ (2 + s) F (X i w) (wPair (Z i w) (fun d => D i d w)) := by
    simp only [Lf, hBasePt]
    rfl
  have hRfPt (i : Fin n) (w : Ω) : Rf i (Y w, G w) = Rhs i w := by
    simp only [Rf, hBasePt, Rhs, hBpt]
    rfl
  have hAvg : LHS = (sigma ^ 2)⁻¹ * (∑ i : Fin n, ∫ w, Rhs i w ∂P) := by
    change (∑ i : Fin n, ∫ w, iteratedFDeriv ℝ (2 + s) F (X i w)
      (wPair (Z i w) (fun d => D i d w)) ∂P) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [← hLfPt i, ← hRfPt i]
    rw [hIntegrate (Lf i) (hLfc i).measurable ((hIntL i).congr
          (Filter.Eventually.of_forall (fun w => (hLfPt i w).symm))),
        hIntegrate (Rf i) (hRfc i).measurable ((hIntR i).congr
          (Filter.Eventually.of_forall (fun w => (hRfPt i w).symm))),
        ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    have hl : Measurable (fun g => Lf i (y, g)) :=
      (hLfc i).measurable.comp (measurable_const.prodMk measurable_id')
    have hr' : Measurable (fun g => Rf i (y, g)) :=
      (hRfc i).measurable.comp (measurable_const.prodMk measurable_id')
    change (∫ g, Lf i (y, g) ∂muG) = _
    rw [show muG = @Measure.map Ω (Support r) mOmega inferInstance G P from rfl,
      integral_map hGMeas.aemeasurable hl.aestronglyMeasurable,
      integral_map hGMeas.aemeasurable hr'.aestronglyMeasurable]
    exact hStein (y.1 + (y.2 i).2.2) (y.2 i).1 (y.2 i).2.1
  have hD1form (m : ℕ) (hm : m = 1) (x : Support r) (u : Fin m → Support r) :
      iteratedFDeriv ℝ m F x u = -(h⁻¹) * ∑ j : Fin (p + p),
        face Gamma j (u (Fin.cast hm.symm 0)) * W1 j x := by
    subst m
    simpa only [Fin.cast_eq_self, iteratedFDeriv_one_apply] using hFirst x (u 0)
  have hD2form (m : ℕ) (hm : m = 2) (x : Support r) (u : Fin m → Support r) :
      let u₁ := u (Fin.cast hm.symm (0 : Fin 2))
      let u₂ := u (Fin.cast hm.symm (1 : Fin 2))
      iteratedFDeriv ℝ m F x u = (h ^ 2)⁻¹ *
        (2 * (∑ j : Fin (p + p), ∑ k : Fin (p + p), face Gamma j u₁ * face Gamma k u₂ * W2 j k x) -
          ∑ j : Fin (p + p), face Gamma j u₁ * face Gamma j u₂ * W1 j x) := by
    subst m
    have hu : (![u 0, u 1] : Fin 2 → Support r) = u := by
      funext l
      fin_cases l <;> rfl
    simpa only [hu, Fin.cast_eq_self] using hSecond x (u 0) (u 1)
  refine ⟨hIntL, ?_, ?_⟩
  · intro hs1 d1 t1 T1
    have ht (i : Fin n) (j : Fin (p + p)) : Integrable (t1 i j) P := hIt1 i d1 j
    refine ⟨ht, ?_⟩
    have hEq (i : Fin n) (w : Ω) : Rhs i w = -(h⁻¹) * ∑ j, t1 i j w := by
      dsimp only [Rhs]
      rw [hD1form s hs1]
      change B i w * (-(h⁻¹) * ∑ j, face Gamma j (D i d1 w) * W1 j (X i w)) = _
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      exact (mul_assoc _ _ _).symm
    have hIntEq (i : Fin n) : (∫ w, Rhs i w ∂P) = -(h⁻¹) * ∑ j, ∫ w, t1 i j w ∂P := by
      simp only [hEq, integral_const_mul, integral_finset_sum _ (fun j _ => ht i j)]
    rw [hAvg]
    simp only [hIntEq, ← Finset.mul_sum]
    change (sigma ^ 2)⁻¹ * (-(h⁻¹) * T1) = -((sigma ^ 2)⁻¹) * h⁻¹ * T1
    ring
  · intro hs2 d1 d2 t21 t22 T21 T22
    have ht21 (i : Fin n) (j : Fin (p + p)) : Integrable (t21 i j) P :=
      hIt2 i d1 d2 j j (W1 j) (hW1c j) (fun x => hW1 x j)
    have ht22 (i : Fin n) (j k : Fin (p + p)) : Integrable (t22 i j k) P :=
      hIt2 i d1 d2 j k (W2 j k) (hW2c j k) (fun x => hW2 x j k)
    refine ⟨ht21, ht22, ?_⟩
    have hEq (i : Fin n) (w : Ω) : Rhs i w = (h ^ 2)⁻¹ *
        (2 * (∑ j, ∑ k, t22 i j k w) - ∑ j, t21 i j w) := by
      dsimp only [Rhs]
      rw [hD2form s hs2, mul_left_comm (B i w), mul_sub, mul_left_comm (B i w), Finset.mul_sum]
      congr 1
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        dsimp only [t22, d1, d2]
        ring
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        dsimp only [t21, d1, d2]
        ring
    have hi21 (i : Fin n) : Integrable (fun w => ∑ j, t21 i j w) P :=
      integrable_finset_sum _ (fun j _ => ht21 i j)
    have hi22 (i : Fin n) (j : Fin (p + p)) : Integrable (fun w => ∑ k, t22 i j k w) P :=
      integrable_finset_sum _ (fun k _ => ht22 i j k)
    have hi22' (i : Fin n) : Integrable (fun w => ∑ j, ∑ k, t22 i j k w) P :=
      integrable_finset_sum _ (fun j _ => hi22 i j)
    have hiEq (i : Fin n) : (∫ w, Rhs i w ∂P) = (h ^ 2)⁻¹ *
        (2 * (∑ j, ∑ k, ∫ w, t22 i j k w ∂P) - ∑ j, ∫ w, t21 i j w ∂P) := by
      simp only [hEq, integral_const_mul ( (h ^ 2)⁻¹)]
      rw [integral_sub ((hi22' i).const_mul 2) (hi21 i), integral_const_mul,
        integral_finset_sum _ (fun j _ => hi22 i j), integral_finset_sum _ (fun j _ => ht21 i j)]
      simp only [integral_finset_sum _ (fun k _ => ht22 i _ k)]
    rw [hAvg]
    simp only [hiEq, ← Finset.mul_sum, Finset.sum_sub_distrib]
    change (sigma ^ 2)⁻¹ * ((h ^ 2)⁻¹ * (2 * T22 - T21)) = _
    ring
  /- @proof-region region.target-node.session.23b27aa64399eb9a end -/

end

end Statlib.Imported

