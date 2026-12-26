import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ProvedNodes.Node_3674645643_41e4ecf7_45fb5476
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ExternalNodes.Node_d495b29104be40339950

namespace PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1
open Proposition1
open PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1

set_option autoImplicit false in
theorem slepian_shell_bound_0d457657 : ∃ D : ℝ, 0 < D ∧
      ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
        (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (n p r : ℕ) (delta : ℝ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
        (X : Fin n → Ω → Support r) (G : ΩG → Support r),
        0 < n → 0 < p → 0 < r → 0 ≤ delta → Gamma.rank = r →
        (∀ j : Fin p, (∑ k : Fin r, (Gamma j k)^2) = 1) →
        (∀ i : Fin n, Measurable (X i)) → iIndepFun X P →
        (∀ i : Fin n, (∫ omega, X i omega ∂P) = 0) →
        let coord := EuclideanSpace.equiv (Fin r) ℝ
        (∀ i : Fin n, ∀ᵐ omega ∂P, ∀ j : Fin (p + p),
          |∑ k : Fin r, signedNormal Gamma j k * coord (X i omega) k| ≤ delta) →
        (∀ k l : Fin r,
          (∑ i : Fin n, ∫ omega, coord (X i omega) k * coord (X i omega) l ∂P) =
            (1 : Matrix (Fin r) (Fin r) ℝ) k l) →
        Measurable G → IsGaussian (Measure.map G Q) → (∫ g, G g ∂Q) = 0 →
        (∀ k l : Fin r,
          covariance (fun g => coord (G g) k) (fun g => coord (G g) l) Q =
            (1 : Matrix (Fin r) (Fin r) ℝ) k l) →
        let S : Ω → Support r := fun omega => ∑ i : Fin n, X i omega
        let kap := kappa P Q (fun omega => Matrix.mulVec Gamma (coord (S omega)))
          (fun g => Matrix.mulVec Gamma (coord (G g)))
        ∀ (v : ℝ), 0 < v → v < 1 →
          ∀ (b : Fin (p + p) → ℝ) (w : ℝ), 0 < w →
            let a : Fin (2 * p) → ℝ := fun j => b (Fin.cast (two_mul p) j)
            (P.prod Q).real {x | coord (slepian X G v x) ∈
              rectangleShiftedRegion Gamma a w \ rectangleShiftedRegion Gamma a (-w)} ≤
              D * kap * (w + delta) := by
  /- @proof-region region.target-node.session.c569b46a9db52e44 begin -/
  suffices h : ∃ D : ℝ, 0 < D ∧
      ∀ {Ω : Type} {ΩG : Type} [MeasurableSpace Ω] [MeasurableSpace ΩG]
        (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (n p r : ℕ) (delta : ℝ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
        (X : Fin n → Ω → Support r) (G : ΩG → Support r),
        0 < n → 0 < p → 0 < r → 0 ≤ delta → Gamma.rank = r →
        (∀ j : Fin p, (∑ k : Fin r, (Gamma j k)^2) = 1) →
        (∀ i : Fin n, Measurable (X i)) → iIndepFun X P →
        (∀ i : Fin n, (∫ omega, X i omega ∂P) = 0) →
        let coord := EuclideanSpace.equiv (Fin r) ℝ
        (∀ i : Fin n, ∀ᵐ omega ∂P, ∀ j : Fin (p + p),
          |∑ k : Fin r, signedNormal Gamma j k * coord (X i omega) k| ≤ delta) →
        (∀ k l : Fin r,
          (∑ i : Fin n, ∫ omega, coord (X i omega) k * coord (X i omega) l ∂P) =
            (1 : Matrix (Fin r) (Fin r) ℝ) k l) →
        Measurable G → IsGaussian (Measure.map G Q) → (∫ g, G g ∂Q) = 0 →
        (∀ k l : Fin r,
          covariance (fun g => coord (G g) k) (fun g => coord (G g) l) Q =
            (1 : Matrix (Fin r) (Fin r) ℝ) k l) →
        let S : Ω → Support r := fun omega => ∑ i : Fin n, X i omega
        let kap := kappa P Q (fun omega => Matrix.mulVec Gamma (coord (S omega)))
          (fun g => Matrix.mulVec Gamma (coord (G g)))
        ∀ (v : ℝ), 0 < v → v < 1 →
          ∀ (b : Fin (p + p) → ℝ) (w : ℝ), 0 < w →
            let a : Fin (2 * p) → ℝ := fun j => b (Fin.cast (two_mul p) j)
            (P.prod Q).real {x | coord (slepian X G v x) ∈
              rectangleShiftedRegion Gamma a w \ rectangleShiftedRegion Gamma a (-w)} ≤
              D * kap * (w + delta) by
    obtain ⟨D, hD, hSmall⟩ := h
    refine ⟨D, hD, ?_⟩
    intro Ω ΩG _ _ P Q _ _ n p r delta Gamma X G hn hp hr hdelta hrank hrows hXm hXi hX0 coord hBound hSecond hGm hGg hG0 hCov S kap v hv hv1 b w hw a
    obtain ⟨hμ, hν, hX'm, hX'i, hX'0, hB', hSec', hG'm, hG'0, hG'g, hCov', hIntX, hIntG, hShell⟩ :=
      slepian_finite_law_transport_41e4ecf7 P Q n p r delta Gamma X G hXm hXi hX0 hBound hSecond hGm hG0 hGg hCov
    let μ := Measure.map (fun (omega : Ω) i => X i omega) P
    let ν := Measure.map G Q
    letI : IsProbabilityMeasure μ := hμ
    letI : IsProbabilityMeasure ν := hν
    have hb := hSmall μ ν n p r delta Gamma (fun i (x : Fin n → Support r) => x i) id
      hn hp hr hdelta hrank hrows hX'm hX'i hX'0 hB' hSec' hG'm hG'g hG'0 hCov' v hv hv1 b w hw
    rw [(hShell v w b).2]
    change _ ≤ D * min (Real.sqrt (Proposition1.L p))
      (1 + max (∫ omega, rectangleFaceNorm Gamma (coord (S omega)) ∂P)
        (∫ g, rectangleFaceNorm Gamma (coord (G g)) ∂Q)) * (w + delta)
    rw [hIntX, hIntG]
    exact hb
  obtain ⟨C, hC, hRect⟩ :=
    PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.paper_f343686b07f6487f805e7e9ce4f31aa1.{0}
  refine ⟨4 * max C 1, mul_pos (by norm_num) (lt_of_lt_of_le hC (le_max_left _ _)), ?_⟩
  intro Ω ΩG _ _ P Q _ _ n p r delta Gamma X G hn hp hr hdelta hrank hrows hXm hXi hX0 coord hBound hSecond hGm hGg hG0 hCov S kap v hv hv1 b w hw a
  have hwd : 0 < w + delta := by linarith
  have hCmax : C ≤ max C 1 := le_max_left _ _
  have h1max : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have hL : 0 ≤ Proposition1.L p := by
    unfold Proposition1.L
    apply Real.log_nonneg
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    nlinarith
  let E : Support r ≃L[ℝ] (Fin r → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℝ)
  have hE (x : Support r) : E x = coord x := rfl
  let Y : Fin n → Ω → Fin r → ℝ := fun i x => E (X i x)
  let H : ΩG → Fin r → ℝ := fun g => E (G g)
  let U : Ω → Fin r → ℝ := fun x => ∑ i, Y i x
  have hU (x : Ω) : U x = coord (S x) := by
    simp only [U, Y, S, ← hE, map_sum]
  have hYm (i : Fin n) : Measurable (Y i) := E.continuous.measurable.comp (hXm i)
  have hHm : Measurable H := E.continuous.measurable.comp hGm
  have hUm : Measurable U := by fun_prop
  have hker : Gamma.mulVecLin.ker = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have h := LinearMap.finrank_range_add_finrank_ker Gamma.mulVecLin
    change Module.finrank ℝ (LinearMap.range Gamma.mulVecLin) + _ = _ at h
    have hRange : Module.finrank ℝ (LinearMap.range Gamma.mulVecLin) = r := hrank
    rw [hRange, Module.finrank_fin_fun] at h
    omega
  have hInj : Function.Injective Gamma.mulVec := LinearMap.ker_eq_bot.mp hker
  obtain ⟨hSumRect, hGaussRect⟩ := hRect (P.prod Q) p r Gamma hp hr hInj hrows
  let A := Gamma.mulVecLin.toContinuousLinearMap
  let B := Gamma.mulVecLin.leftInverse.toContinuousLinearMap
  have hBY (x : Fin r → ℝ) : B (A x) = x := LinearMap.leftInverse_apply_of_inj hker x
  have hYBound (i : Fin n) : ∀ᵐ x ∂P, ‖A (Y i x)‖ ≤ delta := by
    filter_upwards [hBound i] with x hx
    apply (pi_norm_le_iff_of_nonneg hdelta).2
    intro j
    simpa [A, Y, Matrix.mulVec, dotProduct, signedNormal, Real.norm_eq_abs, hE] using hx (Fin.castAdd p j)
  have hYLp (i : Fin n) : MemLp (Y i) 2 P := by
    apply MemLp.of_bound (hYm i).aestronglyMeasurable (‖B‖ * delta)
    filter_upwards [hYBound i] with x hx
    calc
      ‖Y i x‖ = ‖B (A (Y i x))‖ := by rw [hBY]
      _ ≤ ‖B‖ * ‖A (Y i x)‖ := B.le_opNorm _
      _ ≤ ‖B‖ * delta := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have hCLp {T F J : Type} [MeasurableSpace T] {μ : Measure T}
      [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup J] [NormedSpace ℝ J]
      (f : F →L[ℝ] J) {Z : T → F} (hZ : MemLp Z 2 μ) : MemLp (fun x => f (Z x)) 2 μ := by
    exact hZ.continuousLinearMap_comp f
  have hY0 (i : Fin n) : (∫ x, Y i x ∂P) = 0 := by
    have hXlp : MemLp (X i) 2 P := by
      simpa [Y] using hCLp E.symm.toContinuousLinearMap (hYLp i)
    rw [show (fun x => Y i x) = fun x => E.toContinuousLinearMap (X i x) from rfl,
      E.toContinuousLinearMap.integral_comp_comm (hXlp.integrable (by norm_num)), hX0 i, map_zero]
  let ev (k : Fin r) : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have hYk (i : Fin n) (k : Fin r) : MemLp (fun x => Y i x k) 2 P := hCLp (ev k) (hYLp i)
  have hYk0 (i : Fin n) (k : Fin r) : (∫ x, Y i x k ∂P) = 0 := by
    change (∫ x, ev k (Y i x) ∂P) = 0
    rw [(ev k).integral_comp_comm ((hYLp i).integrable (by norm_num)), hY0, map_zero]
  have hULp : MemLp U 2 P := memLp_finset_sum _ (fun i _ => hYLp i)
  haveI : IsGaussian (Measure.map G Q) := hGg
  have hGLp : MemLp G 2 Q := (IsGaussian.memLp_two_id (μ := Measure.map G Q)).comp_of_map hGm.aemeasurable
  have hHLp : MemLp H 2 Q := hCLp E.toContinuousLinearMap hGLp
  have hUCov (k l : Fin r) : covariance (fun x => U x k) (fun x => U x l) P =
      (1 : Matrix (Fin r) (Fin r) ℝ) k l := by
    have hf (j : Fin r) : (fun x => U x j) = ∑ i : Fin n, (fun x => Y i x j) := by
      ext x
      simp [U, Finset.sum_apply]
    have hlp : MemLp (fun x => U x l) 2 P := hCLp (ev l) hULp
    rw [hf k, covariance_sum_left (fun i => hYk i k) hlp, hf l]
    simp_rw [covariance_sum_right (fun i => hYk i l) (hYk _ k)]
    rw [← hSecond k l]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [covariance_eq_sub (hYk i k) (hYk i l), hYk0 i k, zero_mul, sub_zero]
      rfl
    · intro j _ hij
      exact (((hXi.indepFun (Ne.symm hij)).comp ((ev k).continuous.measurable.comp E.continuous.measurable)
        ((ev l).continuous.measurable.comp E.continuous.measurable)).covariance_eq_zero (hYk i k) (hYk j l))
    · simp
  have hProjVar {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
      (Z : T → Fin r → ℝ) (hZm : Measurable Z) (hZ : MemLp Z 2 μ)
      (hc : ∀ k l, covariance (fun x => Z x k) (fun x => Z x l) μ =
        (1 : Matrix (Fin r) (Fin r) ℝ) k l) (j : Fin p) :
      variance (fun x => A (Z x) j) μ = 1 := by
    let F (k : Fin r) (x : T) := Gamma j k * Z x k
    have hF (k : Fin r) : MemLp (F k) 2 μ := (hCLp (ev k) hZ).const_mul _
    have heq : (fun x => A (Z x) j) = ∑ k, F k := by
      ext x
      simp [A, F, Matrix.mulVec, dotProduct, Finset.sum_apply]
    rw [heq, variance_sum hF]
    simp_rw [F, covariance_const_mul_left, covariance_const_mul_right, hc, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simpa [pow_two] using hrows j
  have hFaceVar {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
      (Z : T → Fin r → ℝ) (hZm : Measurable Z) (hZ : MemLp Z 2 μ)
      (hc : ∀ k l, covariance (fun x => Z x k) (fun x => Z x l) μ =
        (1 : Matrix (Fin r) (Fin r) ℝ) k l) (c : ℝ) (alpha : Fin (2 * p)) :
      variance (fun x => rectangleFaceProjection Gamma alpha (c • Z x)) μ = c ^ 2 := by
    unfold rectangleFaceProjection
    generalize Fin.cast (two_mul p) alpha = j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Fin.addCases_left]
      change variance (fun x => A (c • Z x) k) μ = _
      simp [map_smul, variance_const_mul, hProjVar Z hZm hZ hc]
    · simp only [Fin.addCases_right]
      change variance (fun x => -(A (c • Z x) k)) μ = _
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      simp_rw [← neg_mul, variance_const_mul, hProjVar Z hZm hZ hc, mul_one, neg_sq]
  let c := Real.sqrt (1 - v)
  let d := Real.sqrt v
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hc1 : c ≤ 1 := by simpa [c] using Real.sqrt_le_sqrt (show 1 - v ≤ 1 by linarith)
  have hd1 : d ≤ 1 := by simpa [d] using Real.sqrt_le_sqrt hv1.le
  have hc2 : c ^ 2 = 1 - v := Real.sq_sqrt (by linarith)
  have hd2 : d ^ 2 = v := Real.sq_sqrt hv.le
  let Y' : Fin n → Ω × ΩG → Fin r → ℝ := fun i x => c • Y i x.1
  let H' : Ω × ΩG → Fin r → ℝ := fun x => d • H x.2
  let U' : Ω × ΩG → Fin r → ℝ := fun x => c • U x.1
  have hY'm (i : Fin n) : Measurable (Y' i) := ((hYm i).comp measurable_fst).const_smul c
  have hH'm : Measurable H' := (hHm.comp measurable_snd).const_smul d
  have hU'm : Measurable U' := (hUm.comp measurable_fst).const_smul c
  have hSum (x : Ω × ΩG) : (∑ i, Y' i x) = U' x := by simp [Y', U', U, Finset.smul_sum]
  have hT (x : Ω × ΩG) : coord (slepian X G v x) = U' x + H' x := by
    simp [slepian, U', H', c, d, hU, H, hE, S]
  have hfmap : Measure.map Prod.fst (P.prod Q) = P := measurePreserving_fst.map_eq
  have hsmap : Measure.map Prod.snd (P.prod Q) = Q := measurePreserving_snd.map_eq
  have hIntF {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Ω → F)
      (hf : StronglyMeasurable f) : (∫ x : Ω × ΩG, f x.1 ∂P.prod Q) = ∫ x, f x ∂P := by
    simpa only [hfmap, Function.comp_def] using
      (integral_map (μ := P.prod Q) measurable_fst.aemeasurable hf.aestronglyMeasurable).symm
  have hIntS {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ΩG → F)
      (hf : StronglyMeasurable f) : (∫ x : Ω × ΩG, f x.2 ∂P.prod Q) = ∫ x, f x ∂Q := by
    simpa only [hsmap, Function.comp_def] using
      (integral_map (μ := P.prod Q) measurable_snd.aemeasurable hf.aestronglyMeasurable).symm
  have hY'0 (i : Fin n) : (∫ x, Y' i x ∂P.prod Q) = 0 := by
    change (∫ x : Ω × ΩG, c • Y i x.1 ∂P.prod Q) = 0
    rw [integral_smul, hIntF (Y i) (hYm i).stronglyMeasurable, hY0, smul_zero]
  have hH'0 : (∫ x, H' x ∂P.prod Q) = 0 := by
    change (∫ x : Ω × ΩG, d • H x.2 ∂P.prod Q) = 0
    rw [integral_smul, hIntS H hHm.stronglyMeasurable]
    change d • (∫ g, E.toContinuousLinearMap (G g) ∂Q) = 0
    rw [E.toContinuousLinearMap.integral_comp_comm (hGLp.integrable (by norm_num)), hG0, map_zero, smul_zero]
  have hH'g : IsGaussian (Measure.map H' (P.prod Q)) := by
    let F : Support r →L[ℝ] (Fin r → ℝ) := d • E.toContinuousLinearMap
    have hm : Measure.map H' (P.prod Q) = Measure.map F (Measure.map G Q) := by
      rw [Measure.map_map F.continuous.measurable hGm]
      calc
        _ = Measure.map (F ∘ G) (Measure.map Prod.snd (P.prod Q)) :=
          (Measure.map_map (F.continuous.measurable.comp hGm) measurable_snd).symm
        _ = _ := by rw [hsmap]
    rw [hm]
    exact isGaussian_map F
  have hYi : iIndepFun (fun i x => c • Y i x) P :=
    hXi.comp (fun _ z => c • E z) (fun _ => E.continuous.measurable.const_smul c)
  have hY'i : iIndepFun Y' (P.prod Q) := by
    have hm (i : Fin n) : Measurable (fun x => c • Y i x) := (hYm i).const_smul c
    have ht := measurable_pi_lambda (fun (x : Ω) i => c • Y i x) hm
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hY'm i).aemeasurable)]
    have hmain := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hYi
    change Measure.map ((fun (x : Ω) i => c • Y i x) ∘ Prod.fst) (P.prod Q) = _
    rw [← Measure.map_map ht measurable_fst, hfmap, hmain]
    congr 1
    funext i
    change _ = Measure.map ((fun x => c • Y i x) ∘ Prod.fst) (P.prod Q)
    rw [← Measure.map_map (hm i) measurable_fst, hfmap]
  have hHY : IndepFun H' (fun x i => Y' i x) (P.prod Q) :=
    (indepFun_prod (μ := P) (ν := Q) (measurable_pi_lambda (fun (x : Ω) i => c • Y i x)
      (fun i => (hYm i).const_smul c)) (hHm.const_smul d)).symm
  have hUH : IndepFun U' H' (P.prod Q) :=
    indepFun_prod (μ := P) (ν := Q) (hUm.const_smul c) (hHm.const_smul d)
  have hNorm (e : ℝ) (he : 0 ≤ e) (x : Fin r → ℝ) :
      rectangleFaceNorm Gamma (e • x) = e * rectangleFaceNorm Gamma x := by
    simp [rectangleFaceNorm, Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg he]
  have hY'B (i : Fin n) : ∀ᵐ x ∂P.prod Q, rectangleFaceNorm Gamma (Y' i x) ≤ delta := by
    have hm : MeasurableSet {x : Ω | ‖A (Y i x)‖ ≤ delta} := measurableSet_le
      (A.continuous.measurable.comp (hYm i)).norm measurable_const
    have hAE : ∀ᵐ x : Ω × ΩG ∂P.prod Q, ‖A (Y i x.1)‖ ≤ delta :=
      (ae_map_iff measurable_fst.aemeasurable hm).mp (by rw [hfmap]; exact hYBound i)
    filter_upwards [hAE] with x hx
    change rectangleFaceNorm Gamma (c • Y i x.1) ≤ delta
    rw [hNorm c hc0]
    exact (mul_le_mul_of_nonneg_left hx hc0).trans (by nlinarith)
  have hU'Var (alpha : Fin (2 * p)) :
      variance (fun x => rectangleFaceProjection Gamma alpha (∑ i, Y' i x)) (P.prod Q) = 1 - v := by
    let f (x : Ω) := rectangleFaceProjection Gamma alpha (c • U x)
    have hm : Measurable f := by
      unfold f rectangleFaceProjection
      generalize Fin.cast (two_mul p) alpha = j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simpa only [Fin.addCases_left] using (((ContinuousLinearMap.proj k : (Fin p → ℝ) →L[ℝ] ℝ).continuous.measurable).comp
          (A.continuous.measurable.comp (hUm.const_smul c)))
      · simpa only [Fin.addCases_right] using ((((ContinuousLinearMap.proj k : (Fin p → ℝ) →L[ℝ] ℝ).continuous.measurable).comp
          (A.continuous.measurable.comp (hUm.const_smul c))).neg)
    simp only [hSum]
    change variance (f ∘ Prod.fst) (P.prod Q) = _
    rw [← variance_map hm.aemeasurable measurable_fst.aemeasurable, hfmap]
    exact (hFaceVar U hUm hULp hUCov c alpha).trans hc2
  have hH'Var (alpha : Fin (2 * p)) :
      variance (fun x => rectangleFaceProjection Gamma alpha (H' x)) (P.prod Q) = v := by
    let f (x : ΩG) := rectangleFaceProjection Gamma alpha (d • H x)
    have hm : Measurable f := by
      unfold f rectangleFaceProjection
      generalize Fin.cast (two_mul p) alpha = j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simpa only [Fin.addCases_left] using (((ContinuousLinearMap.proj k : (Fin p → ℝ) →L[ℝ] ℝ).continuous.measurable).comp
          (A.continuous.measurable.comp (hHm.const_smul d)))
      · simpa only [Fin.addCases_right] using ((((ContinuousLinearMap.proj k : (Fin p → ℝ) →L[ℝ] ℝ).continuous.measurable).comp
          (A.continuous.measurable.comp (hHm.const_smul d))).neg)
    change variance (f ∘ Prod.snd) (P.prod Q) = _
    rw [← variance_map hm.aemeasurable measurable_snd.aemeasurable, hsmap]
    exact (hFaceVar H hHm hHLp hCov d alpha).trans hd2
  let eU := ∫ x, rectangleFaceNorm Gamma (U x) ∂P
  let eH := ∫ x, rectangleFaceNorm Gamma (H x) ∂Q
  have heU : 0 ≤ eU := integral_nonneg (fun _ => norm_nonneg _)
  have heH : 0 ≤ eH := integral_nonneg (fun _ => norm_nonneg _)
  have hIU : (∫ x, rectangleFaceNorm Gamma (∑ i, Y' i x) ∂P.prod Q) = c * eU := by
    simp only [hSum, U', hNorm c hc0, integral_const_mul]
    rw [hIntF (fun x => rectangleFaceNorm Gamma (U x))
      (A.continuous.measurable.comp hUm).norm.stronglyMeasurable]
  have hIH : (∫ x, rectangleFaceNorm Gamma (H' x) ∂P.prod Q) = d * eH := by
    simp only [H', hNorm d hd0, integral_const_mul]
    rw [hIntS (fun x => rectangleFaceNorm Gamma (H x))
      (A.continuous.measurable.comp hHm).norm.stronglyMeasurable]
  have hkap : kap = min (Real.sqrt (Proposition1.L p)) (1 + max eU eH) := by
    simp only [kap, kappa, eU, eH, hU, H, hE, rectangleFaceNorm]
  let M := max C 1
  let W := w + delta
  let Lp := Proposition1.L p
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hSqrt (t : ℝ) (ht : (1 : ℝ) / 2 ≤ t) : Real.sqrt (Lp / t) ≤ 2 * Real.sqrt Lp := by
    have ht0 : 0 < t := by linarith
    have hLt : Lp / t ≤ 4 * Lp := by
      apply (div_le_iff₀ ht0).2
      have hh : 0 ≤ Lp * (t - 1 / 2) := mul_nonneg hL (sub_nonneg.mpr ht)
      nlinarith only [hh, hL]
    calc
      _ ≤ Real.sqrt (4 * Lp) := Real.sqrt_le_sqrt hLt
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
  let F := (P.prod Q).real {x | coord (slepian X G v x) ∈
    rectangleShiftedRegion Gamma a w \ rectangleShiftedRegion Gamma a (-w)}
  have hBounds : F ≤ 4 * M * (1 + max eU eH) * W ∧ F ≤ 4 * M * Real.sqrt Lp * W := by
    by_cases ht : (1 : ℝ) / 2 ≤ 1 - v
    · have ht0 : 0 < 1 - v := by linarith
      have hb := hSumRect n Y' delta (1-v) hn hY'm hY'i hY'0 hY'B ht0 hU'Var H' hH'm hHY a w hw
      dsimp only at hb
      rw [hIU] at hb
      have hb' : F ≤ C * min 1 (min (W / (1-v) * (c * eU)) (W * Real.sqrt (Lp / (1-v)))) := by
        simpa only [F, hT, hSum, W, Lp, Proposition1.L] using hb
      constructor
      · have hdiv : W / (1-v) ≤ 2 * W := by
          apply (div_le_iff₀ ht0).2
          have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * W by dsimp [W]; positivity)
          linarith only [hm]
        have hce : c * eU ≤ eU := by simpa using mul_le_mul_of_nonneg_right hc1 heU
        have hnW : 0 ≤ W / (1-v) := div_nonneg hwd.le ht0.le
        have hM4 : 2 * C ≤ 4 * M := by dsimp [M]; linarith
        calc
          F ≤ C * (W / (1-v) * (c * eU)) := hb'.trans
            (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hC.le)
          _ ≤ C * ((2 * W) * eU) := mul_le_mul_of_nonneg_left
            (mul_le_mul hdiv hce (mul_nonneg hc0 heU) (by dsimp [W]; positivity)) hC.le
          _ = (2 * C) * eU * W := by ring
          _ ≤ 4 * M * (1 + max eU eH) * W := mul_le_mul_of_nonneg_right
            (mul_le_mul hM4 (by linarith [le_max_left eU eH]) heU (by positivity)) hwd.le
      · calc
          F ≤ C * (W * Real.sqrt (Lp / (1-v))) := hb'.trans
            (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hC.le)
          _ ≤ C * (W * (2 * Real.sqrt Lp)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hSqrt _ ht) hwd.le) hC.le
          _ = (2 * C) * (Real.sqrt Lp * W) := by ring
          _ ≤ (4 * M) * (Real.sqrt Lp * W) := mul_le_mul_of_nonneg_right
            (by dsimp [M]; linarith) (mul_nonneg (Real.sqrt_nonneg _) hwd.le)
          _ = _ := by ring
    · have ht' : (1 : ℝ) / 2 ≤ v := by linarith
      obtain ⟨hb, hd⟩ := hGaussRect H' v hH'm hH'g hH'0 hv hH'Var U' hU'm hUH a w hw
      rw [hIH] at hb hd
      have hb' : F ≤ min 1 (2 * w / v * (d * eH)) := by
        simpa only [F, hT, add_comm (U' _) (H' _)] using hb
      constructor
      · have hdiv : 2 * w / v ≤ 4 * W := by
          apply (div_le_iff₀ hv).2
          have hm := mul_le_mul_of_nonneg_left ht' (show 0 ≤ 4 * W by dsimp [W]; positivity)
          dsimp [W] at hm ⊢
          linarith only [hm, hdelta]
        have hde : d * eH ≤ eH := by simpa using mul_le_mul_of_nonneg_right hd1 heH
        calc
          F ≤ (2 * w / v) * (d * eH) := hb'.trans (min_le_right _ _)
          _ ≤ (4 * W) * eH := mul_le_mul hdiv hde (mul_nonneg hd0 heH) (by dsimp [W]; positivity)
          _ = 4 * eH * W := by ring
          _ ≤ 4 * M * (1 + max eU eH) * W := by
            apply mul_le_mul_of_nonneg_right _ hwd.le
            exact mul_le_mul (by dsimp [M]; linarith)
              (by linarith [le_max_right eU eH]) heH (by positivity)
      · have hb'' : F ≤ C * min 1 (w * Real.sqrt (Lp / v)) := hb'.trans hd
        calc
          F ≤ C * (w * Real.sqrt (Lp / v)) := hb''.trans
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
          _ ≤ C * (W * (2 * Real.sqrt Lp)) := mul_le_mul_of_nonneg_left
            (mul_le_mul (by dsimp [W]; linarith) (hSqrt v ht') (Real.sqrt_nonneg _) hwd.le) hC.le
          _ = (2 * C) * (Real.sqrt Lp * W) := by ring
          _ ≤ (4 * M) * (Real.sqrt Lp * W) := mul_le_mul_of_nonneg_right
            (by dsimp [M]; linarith) (mul_nonneg (Real.sqrt_nonneg _) hwd.le)
          _ = _ := by ring
  change F ≤ 4 * M * kap * W
  rw [hkap]
  rcases le_total (Real.sqrt Lp) (1 + max eU eH) with h | h
  · rw [min_eq_left h]
    exact hBounds.2
  · rw [min_eq_right h]
    exact hBounds.1
  /- @proof-region region.target-node.session.c569b46a9db52e44 end -/

end

end Statlib.Imported

