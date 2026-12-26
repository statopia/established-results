import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ProvedNodes.Node_2630558324_7863b466_3d48c1b5
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ProvedNodes.Node_2839482363_b72e0a44_37efa151
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ProvedNodes.Node_883588483_0d457657_a83fa4f2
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
theorem slepian_moment_bounds_4c908dc0 : ∃ C0 : ℝ, 0 < C0 ∧
      ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
        (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (n p r : ℕ) (hn : 0 < n) (hp : 0 < p) (hr : 0 < r)
        (delta : ℝ) (hdelta : 0 ≤ delta)
        (Gamma : Matrix (Fin p) (Fin r) ℝ) (hRank : Gamma.rank = r)
        (hUnit : ∀ j : Fin p, ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Gamma j)‖ = 1)
        (X : Fin n → Ω → Support r) (hX : ∀ i : Fin n, Measurable (X i))
        (hIndep : iIndepFun X P)
        (hCentered : ∀ i : Fin n, (∫ omega, X i omega ∂P) = 0)
        (G : ΩG → Support r) (hG : Measurable G)
        (hGaussian : IsGaussian (Measure.map G Q))
        (hGCentered : (∫ g, G g ∂Q) = 0),
        let coord : Support r → Fin r → ℝ := EuclideanSpace.equiv (Fin r) ℝ
        let proj : Fin (p + p) → Support r → ℝ := fun j x =>
          ∑ k : Fin r, signedNormal Gamma j k * coord x k
        let second : Fin n → Matrix (Fin r) (Fin r) ℝ := fun i k l =>
          ∫ omega, coord (X i omega) k * coord (X i omega) l ∂P
        (∀ i : Fin n, ∀ᵐ omega ∂P, ∀ j : Fin (p + p), |proj j (X i omega)| ≤ delta) →
        (∑ i : Fin n, second i) = 1 →
        (∀ k l : Fin r, covariance (fun g => coord (G g) k) (fun g => coord (G g) l) Q =
          (1 : Matrix (Fin r) (Fin r) ℝ) k l) →
        ∀ (s3 s4 : ℝ) (hs3 : 0 ≤ s3) (hs4 : 0 ≤ s4),
          let M3 : Fin (p + p) → Matrix (Fin r) (Fin r) ℝ := fun j k l =>
            ∑ i : Fin n, ∫ omega,
              coord (X i omega) k * coord (X i omega) l * proj j (X i omega) ∂P
          let M4 : Fin (p + p) → Matrix (Fin r) (Fin r) ℝ := fun j k l =>
            ∑ i : Fin n, ∫ omega,
              coord (X i omega) k * coord (X i omega) l * (proj j (X i omega))^2 ∂P
          let M4ind : Fin (p + p) → Matrix (Fin r) (Fin r) ℝ := fun j =>
            ∑ i : Fin n, (∫ omega, (proj j (X i omega))^2 ∂P) • second i
          (∀ j : Fin (p + p),
            ‖Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) (M3 j)‖ ≤ s3 ∧
            (s4 • (1 : Matrix (Fin r) (Fin r) ℝ) - M4 j).PosSemidef ∧
            (s4 • (1 : Matrix (Fin r) (Fin r) ℝ) - M4ind j).PosSemidef) →
          ∀ (a : Fin (p + p) → ℝ) (h : ℝ) (hh : 0 < h) (hdh : 2 * delta ≤ h)
            (v : ℝ) (hv : 0 < v) (hv1 : v < 1),
            let S : Ω → Support r := fun omega => ∑ i : Fin n, X i omega
            let kap := kappa P Q (fun omega => Gamma.mulVec (coord (S omega)))
              (fun g => Gamma.mulVec (coord (G g)))
            let F := smoother Gamma a h
            let K3 := thirdTensor P X
            |slepianMean P Q X G (cubicContract F K3) v| ≤ C0 * s3 * kap / h^2 ∧
            |initialRemainder P Q X G F v| ≤ C0 * s4 * kap / h^3 := by
  /- @proof-region region.target-node.session.b81f99a67eb2a922 begin -/
  classical
  obtain ⟨D, hD, hShellAll⟩ := slepian_shell_bound_0d457657
  let B3 : ℝ := ∑ A : OrderedFinpartition 3, (Nat.factorial A.length : ℝ)
  let B4 : ℝ := ∑ A : OrderedFinpartition 4, (Nat.factorial A.length : ℝ)
  refine ⟨Real.exp 1 * D * (1 + B3 + 3 * Real.exp 9 * B4), ?_, ?_⟩
  · have hB3 : 0 ≤ B3 := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have hB4 : 0 ≤ B4 := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    positivity
  · intro Ω ΩG _ _ P Q _ _ n p r hn hp hr delta hdelta Gamma hRank hUnit
    intro X hX hIndep hCentered G hG hGaussian hGCentered coord proj second
    intro hBound hSecond hCov s3 s4 hs3 hs4 M3 M4 M4ind hMom a h hh hdh v hv hv1
    intro S kap F K3
    let T := slepian X G v
    let u : Fin (p + p) → Support r := fun j => (EuclideanSpace.equiv (Fin r) ℝ).symm (signedNormal Gamma j)
    have hu (j : Fin (p + p)) : ‖u j‖ = 1 := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa [u, signedNormal] using hUnit j
      · change ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (signedNormal Gamma (Fin.natAdd p j))‖ = 1
        rw [signedNormal, Fin.addCases_right]
        change ‖WithLp.toLp 2 (-Gamma j)‖ = 1
        rw [WithLp.toLp_neg, norm_neg]
        exact hUnit j
    have hT : Measurable T := by
      unfold T slepian
      exact ((Finset.measurable_fun_sum _ (fun i _ => (hX i).comp measurable_fst)).const_smul
        (Real.sqrt (1 - v))).add ((hG.comp measurable_snd).const_smul (Real.sqrt v))
    obtain ⟨hWeights, hSmooth, hDerivBound⟩ :=
      logistic_partition_weights_b72e0a44 r (p + p) (by omega) u hu a h hh
    have hKap : 1 ≤ kap := by
      change 1 ≤ min (Real.sqrt (L p)) _
      apply le_min
      · have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        have hlog : 1 ≤ L p := by
          unfold L
          rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
          linarith [Real.log_nonneg hp']
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hlog
      · have hE : 0 ≤ ∫ omega, ‖Gamma.mulVec (coord (S omega))‖ ∂P :=
          integral_nonneg (fun _ => norm_nonneg _)
        linarith [le_max_left (∫ omega, ‖Gamma.mulVec (coord (S omega))‖ ∂P)
          (∫ g, ‖Gamma.mulVec (coord (G g))‖ ∂Q)]
    have hUnitSq (j : Fin p) : ∑ k : Fin r, (Gamma j k)^2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq ((EuclideanSpace.equiv (Fin r) ℝ).symm (Gamma j))
      rw [hUnit j] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hSecond' (k l : Fin r) : ∑ i : Fin n, second i k l = (1 : Matrix (Fin r) (Fin r) ℝ) k l := by
      rw [← Matrix.sum_apply, hSecond]
    have hShell :
        let A : (Fin (p + p) → ℝ) → ℝ → Set (Support r) :=
          fun b w => {x | ∀ j, proj j x ≤ b j + w}
        ∀ b w, 0 < w → (P.prod Q).real {x | T x ∈ A b w \ A b (-w)} ≤ D * kap * (w + delta) := by
      intro A b w hw
      have H := hShellAll P Q n p r delta Gamma X G hn hp hr hdelta hRank hUnitSq hX hIndep
        hCentered hBound hSecond' hG hGaussian hGCentered hCov v hv hv1 b w hw
      convert H using 2
      ext x
      change (_ ∧ ¬ _) ↔ (_ ∧ ¬ _)
      unfold A
      have hc (t : ℝ) : (∀ j : Fin (p + p), proj j (T x) ≤ b j + t) ↔
          coord (T x) ∈ PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleShiftedRegion
            Gamma (fun j => b (Fin.cast (two_mul p) j)) t := by
        change (∀ j : Fin (p + p), proj j (T x) ≤ b j + t) ↔
          (∀ j : Fin (2 * p), _ ≤ b (Fin.cast (two_mul p) j) + t)
        have hpj (j : Fin (2 * p)) :
            PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleFaceProjection
              Gamma j (coord (T x)) = proj (Fin.cast (two_mul p) j) (T x) := by
          unfold PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleFaceProjection proj signedNormal
          generalize Fin.cast (two_mul p) j = k
          refine Fin.addCases (fun i => ?_) (fun i => ?_) k
          · rw [Fin.addCases_left]
            simp only [Fin.addCases_left]
            rfl
          · rw [Fin.addCases_right]
            simp only [Fin.addCases_right, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
            rfl
        constructor
        · intro h j
          rw [hpj]
          exact h _
        · intro h j
          have hj := h (Fin.cast (two_mul p).symm j)
          rw [hpj] at hj
          simpa using hj
      exact and_congr (hc w) (not_congr (hc (-w)))
    have hAvg : (∫ x, F (T x) * (1 - F (T x)) ∂(P.prod Q)) ≤ Real.exp 1 * D * kap * h :=
      logistic_shell_average_7863b466 (P.prod Q) (p + p) r (by omega)
        (signedNormal Gamma) hu T hT delta kap D hdelta hKap hD hShell a h hh (by linarith)
    let J : Support r → ℝ := fun x => F x * (1 - F x)
    have hFpos (x : Support r) : 0 < F x := by
      change 0 < (1 + ∑ j : Fin (p + p), Real.exp ((proj j x - a j) / h))⁻¹
      positivity
    have hFle (x : Support r) : F x ≤ 1 := by
      change (1 + ∑ j : Fin (p + p), Real.exp ((proj j x - a j) / h))⁻¹ ≤ 1
      have H : 1 ≤ 1 + ∑ j : Fin (p + p), Real.exp ((proj j x - a j) / h) := by
        have hnn : 0 ≤ ∑ j : Fin (p + p), Real.exp ((proj j x - a j) / h) := by positivity
        linarith
      simpa using (inv_le_inv₀ (lt_of_lt_of_le zero_lt_one H) zero_lt_one).2 H
    have hJnn (x : Support r) : 0 ≤ J x := mul_nonneg (hFpos x).le (sub_nonneg.mpr (hFle x))
    have hJle (x : Support r) : J x ≤ 1 := by
      calc
        J x ≤ F x * 1 := mul_le_mul_of_nonneg_left (by linarith [hFpos x]) (hFpos x).le
        _ ≤ 1 := by simpa using hFle x
    have hIntJ : Integrable (J ∘ T) (P.prod Q) := by
      have hFc : Continuous F := hSmooth.continuous
      have hm : Measurable (J ∘ T) :=
        (hFc.measurable.comp hT).mul (measurable_const.sub (hFc.measurable.comp hT))
      exact Integrable.of_bound hm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun x => by simpa [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hJnn (T x))] using hJle (T x)))
    let W : (k : ℕ) → (Fin k → Fin (p + p)) → Support r → ℝ := fun k labels x =>
      F x * ∏ b : Fin k, F x * Real.exp ((proj (labels b) x - a (labels b)) / h)
    have hMass {q : ℕ} (hq : 1 ≤ q) (hq4 : q ≤ 4) (A : OrderedFinpartition q) (x : Support r) :
        ∑ labels, W A.length labels x ≤ J x := by
      change ∑ labels, W A.length labels x ≤ F x * (1 - F x)
      have heq : ∑ labels, W A.length labels x = F x * (1 - F x) ^ A.length :=
        ((hWeights q hq hq4).2 A x).1
      rw [heq]
      apply mul_le_mul_of_nonneg_left _ (hFpos x).le
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (A.length_pos hq))
      rw [hk, pow_succ]
      calc
        (1 - F x) ^ k * (1 - F x) ≤ 1 * (1 - F x) := by
          apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hFle x))
          exact pow_le_one₀ (sub_nonneg.mpr (hFle x)) (by linarith [hFpos x])
        _ = 1 - F x := one_mul _
    have hXbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ i : Fin n, ∀ᵐ x ∂P, ‖X i x‖ ≤ R := by
      let A := Gamma.mulVecLin
      have hR : Module.finrank ℝ A.range = r := by
        exact hRank
      have hDim := A.finrank_range_add_finrank_ker
      rw [hR, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hDim
      have hKer : A.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      let H := (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap.comp
        A.leftInverse.toContinuousLinearMap
      refine ⟨‖H‖ * delta, mul_nonneg (norm_nonneg _) hdelta, fun i => ?_⟩
      filter_upwards [hBound i] with x hx
      have hy : ‖Gamma.mulVec (coord (X i x))‖ ≤ delta := by
        apply (pi_norm_le_iff_of_nonneg hdelta).2
        intro j
        simpa only [proj, signedNormal, Fin.addCases_left, Real.norm_eq_abs] using hx (Fin.castAdd p j)
      have he : H (Gamma.mulVec (coord (X i x))) = X i x := by
        change (EuclideanSpace.equiv (Fin r) ℝ).symm (A.leftInverse (A (coord (X i x)))) = X i x
        rw [LinearMap.leftInverse_apply_of_inj hKer]
        exact (EuclideanSpace.equiv (Fin r) ℝ).symm_apply_apply (X i x)
      rw [← he]
      exact (H.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    let labelsAt : {q : ℕ} → (A : OrderedFinpartition q) → (Fin A.length → Fin (p + p)) → Fin q → Fin (p + p) :=
      fun A labels d => labels (A.equivSigma.symm d).1
    have hProd {q : ℕ} (A : OrderedFinpartition q) (labels : Fin A.length → Fin (p + p)) (z : Fin q → Support r) :
        (∏ b : Fin A.length, ∏ d : Fin (A.partSize b), proj (labels b) (z (A.emb b d))) =
        ∏ d : Fin q, proj (labelsAt A labels d) (z d) := by
      let f : (Σ b : Fin A.length, Fin (A.partSize b)) → ℝ :=
        fun d => proj (labels d.1) (z (A.emb d.1 d.2))
      calc
        _ = ∏ d, f d := (Fintype.prod_sigma f).symm
        _ = _ := by
          apply Fintype.prod_equiv A.equivSigma
          intro d
          simp only [labelsAt, Equiv.symm_apply_apply]
          rfl
    have hExp {q : ℕ} (hq : 1 ≤ q) (hq4 : q ≤ 4) (x : Support r) (z : Fin q → Support r) :
        iteratedFDeriv ℝ q F x z = (h ^ q)⁻¹ * ∑ A : OrderedFinpartition q,
          (-1 : ℝ) ^ A.length * (Nat.factorial A.length : ℝ) *
            (∑ labels, W A.length labels x * ∏ d : Fin q, proj (labelsAt A labels d) (z d)) := by
      calc
        _ = (h ^ q)⁻¹ * ∑ A : OrderedFinpartition q,
          (-1 : ℝ) ^ A.length * (Nat.factorial A.length : ℝ) *
            (∑ labels, W A.length labels x *
              ∏ b : Fin A.length, ∏ d : Fin (A.partSize b), proj (labels b) (z (A.emb b d))) :=
          (hWeights q hq hq4).1 x z
        _ = _ := by simp only [hProd]
    have hWnn {q : ℕ} (hq : 1 ≤ q) (hq4 : q ≤ 4) (A : OrderedFinpartition q)
        (labels : Fin A.length → Fin (p + p)) (x : Support r) : 0 ≤ W A.length labels x :=
      (((hWeights q hq hq4).2 A x).2 labels).1
    have hB3 : 0 ≤ B3 := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have hB4 : 0 ≤ B4 := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    obtain ⟨R, hR, hRbdd⟩ := hXbdd
    let U := signedNormal Gamma
    have hCoord (x : Support r) (j : Fin r) : ‖coord x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
    have hI3 (i : Fin n) (k l t : Fin r) :
        Integrable (fun x => coord (X i x) k * coord (X i x) l * coord (X i x) t) P := by
      have hm (j : Fin r) : Measurable fun x => coord (X i x) j :=
        (measurable_pi_apply j).comp (((EuclideanSpace.equiv (Fin r) ℝ).continuous.measurable).comp (hX i))
      apply Integrable.of_bound (((hm k).mul (hm l)).mul (hm t)).aestronglyMeasurable (R * R * R)
      filter_upwards [hRbdd i] with x hx
      simpa only [norm_mul] using
        mul_le_mul ((mul_le_mul ((hCoord _ _).trans hx) ((hCoord _ _).trans hx) (norm_nonneg _) hR))
          ((hCoord _ _).trans hx) (norm_nonneg _) (mul_nonneg hR hR)
    have hM3 (j : Fin (p + p)) (k l : Fin r) : M3 j k l = ∑ t : Fin r, U j t * K3 k l t := by
      change (∑ i : Fin n, ∫ x, coord (X i x) k * coord (X i x) l * proj j (X i x) ∂P) = _
      have he (i : Fin n) (x : Ω) : coord (X i x) k * coord (X i x) l * proj j (X i x) =
          ∑ t : Fin r, U j t * (coord (X i x) k * coord (X i x) l * coord (X i x) t) := by
        change _ * (∑ t : Fin r, U j t * coord (X i x) t) = _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      have hi (i : Fin n) : (∫ x, coord (X i x) k * coord (X i x) l * proj j (X i x) ∂P) =
          ∑ t : Fin r, U j t * (∫ x, coord (X i x) k * coord (X i x) l * coord (X i x) t ∂P) := by
        simp only [he]
        rw [integral_finset_sum _ (fun t _ => (hI3 i k l t).const_mul (U j t))]
        simp only [integral_const_mul]
      simp only [hi, K3, thirdTensor, Finset.mul_sum]
      exact Finset.sum_comm
    let C3 : (Fin 3 → Fin (p + p)) → ℝ := fun j =>
      ∑ k : Fin r, ∑ l : Fin r, ∑ t : Fin r, U (j 0) k * U (j 1) l * U (j 2) t * K3 k l t
    have hC3 (j : Fin 3 → Fin (p + p)) : |C3 j| ≤ s3 := by
      let A := Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) (M3 (j 2))
      have he : C3 j = inner ℝ (u (j 0)) (A (u (j 1))) := by
        have hA : A (u (j 1)) = WithLp.toLp 2 ((M3 (j 2)).mulVec (U (j 1))) := by
          change (((Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) (M3 (j 2))) :
              Support r →ₗ[ℝ] Support r) (u (j 1))) = _
          rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_apply]
          rfl
        rw [hA, EuclideanSpace.inner_eq_star_dotProduct]
        unfold C3 Matrix.mulVec dotProduct
        change (∑ k : Fin r, ∑ l : Fin r, ∑ t : Fin r,
          U (j 0) k * U (j 1) l * U (j 2) t * K3 k l t) =
          ∑ k : Fin r, (∑ l : Fin r, M3 (j 2) k l * U (j 1) l) * U (j 0) k
        simp only [hM3, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro t _
        ring
      rw [he]
      calc
        _ ≤ ‖u (j 0)‖ * ‖A (u (j 1))‖ := abs_real_inner_le_norm _ _
        _ = ‖A (u (j 1))‖ := by rw [hu, one_mul]
        _ ≤ ‖A‖ * ‖u (j 1)‖ := A.le_opNorm _
        _ ≤ s3 := by rw [hu, mul_one]; exact (hMom (j 2)).1
    let e := EuclideanSpace.basisFun (Fin r) ℝ
    have he (j : Fin (p + p)) (k : Fin r) : proj j (e k) = U j k := by
      change (∑ l : Fin r, U j l * (e k).ofLp l) = _
      simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, mul_ite]
    let f3 (x : Support r) (A : OrderedFinpartition 3) (labels : Fin A.length → Fin (p + p))
        (k l t : Fin r) : ℝ :=
      ((-1 : ℝ) ^ A.length * (Nat.factorial A.length : ℝ)) *
        (W A.length labels x * (U (labelsAt A labels 0) k * U (labelsAt A labels 1) l *
          U (labelsAt A labels 2) t)) * K3 k l t
    have h3exp (x : Support r) : cubicContract F K3 x = (h ^ 3)⁻¹ *
        ∑ A : OrderedFinpartition 3, (-1 : ℝ) ^ A.length * (Nat.factorial A.length : ℝ) *
          ∑ labels, W A.length labels x * C3 (labelsAt A labels) := by
      have hD3 (k l t : Fin r) : (iteratedFDeriv ℝ 3 F x ![e k, e l, e t]) * K3 k l t =
          (h ^ 3)⁻¹ * ∑ A : OrderedFinpartition 3, ∑ labels, f3 x A labels k l t := by
        rw [hExp (by decide) (by decide)]
        have h2 : (![e k, e l, e t] : Fin 3 → Support r) 2 = e t := rfl
        simp only [Fin.prod_univ_three, h2, Matrix.cons_val_zero, Matrix.cons_val_one, he]
        simp only [f3, ← mul_assoc, Finset.sum_mul, Finset.mul_sum]
      change (∑ k : Fin r, ∑ l : Fin r, ∑ t : Fin r,
        (iteratedFDeriv ℝ 3 F x ![e k, e l, e t]) * K3 k l t) = _
      simp only [hD3, ← Finset.mul_sum]
      congr 1
      calc
        (∑ k : Fin r, ∑ l : Fin r, ∑ t : Fin r, ∑ A : OrderedFinpartition 3, ∑ labels, f3 x A labels k l t) =
            ∑ A : OrderedFinpartition 3, ∑ labels, ∑ k : Fin r, ∑ l : Fin r, ∑ t : Fin r, f3 x A labels k l t := by
          rw [show (∑ k : Fin r, ∑ l : Fin r, ∑ t : Fin r, ∑ A : OrderedFinpartition 3, ∑ labels, f3 x A labels k l t) =
              ∑ k : Fin r, ∑ l : Fin r, ∑ A : OrderedFinpartition 3, ∑ t : Fin r, ∑ labels, f3 x A labels k l t from
                Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))]
          rw [show (∑ k : Fin r, ∑ l : Fin r, ∑ A : OrderedFinpartition 3, ∑ t : Fin r, ∑ labels, f3 x A labels k l t) =
              ∑ k : Fin r, ∑ A : OrderedFinpartition 3, ∑ l : Fin r, ∑ t : Fin r, ∑ labels, f3 x A labels k l t from
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro A _
          calc
            _ = ∑ k : Fin r, ∑ l : Fin r, ∑ labels, ∑ t : Fin r, f3 x A labels k l t :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
            _ = ∑ k : Fin r, ∑ labels, ∑ l : Fin r, ∑ t : Fin r, f3 x A labels k l t :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = _ := Finset.sum_comm
        _ = _ := by
          simp only [C3, Finset.mul_sum, f3]
          apply Finset.sum_congr rfl
          intro A _
          apply Finset.sum_congr rfl
          intro labels _
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          apply Finset.sum_congr rfl
          intro t _
          ring
    have h3pt (x : Support r) : |cubicContract F K3 x| ≤ (h^3)⁻¹ * B3 * s3 * J x := by
      rw [h3exp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (h^3)⁻¹)]
      calc
        _ ≤ (h^3)⁻¹ * ∑ A : OrderedFinpartition 3,
          |(-1 : ℝ)^A.length * (Nat.factorial A.length : ℝ) *
            ∑ labels, W A.length labels x * C3 (labelsAt A labels)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (h^3)⁻¹ * ∑ A : OrderedFinpartition 3, (Nat.factorial A.length : ℝ) * (s3 * J x) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro A _
          simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          calc
            _ ≤ ∑ labels, |W A.length labels x * C3 (labelsAt A labels)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ labels, W A.length labels x * s3 := by
              apply Finset.sum_le_sum
              intro labels _
              rw [abs_mul, abs_of_nonneg (hWnn (by decide) (by decide) A labels x)]
              exact mul_le_mul_of_nonneg_left (hC3 _) (hWnn (by decide) (by decide) A labels x)
            _ ≤ s3 * J x := by
              rw [← Finset.sum_mul, mul_comm s3]
              exact mul_le_mul_of_nonneg_right (hMass (by decide) (by decide) A x) hs3
        _ = _ := by rw [← Finset.sum_mul]; unfold B3; ring
    constructor
    · have hMeas : Measurable (fun z => cubicContract F K3 (T z)) := by
        have hc : Continuous fun x => iteratedFDeriv ℝ 3 F x :=
          ContDiff.continuous_iteratedFDeriv (by norm_num) hSmooth
        unfold cubicContract
        apply Finset.measurable_fun_sum
        intro k _
        apply Finset.measurable_fun_sum
        intro l _
        apply Finset.measurable_fun_sum
        intro t _
        have heval : Continuous fun D : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Support r) ℝ =>
            D ![e k, e l, e t] := by fun_prop
        exact (((heval.comp hc).measurable).comp hT).mul measurable_const
      let c : ℝ := (h^3)⁻¹ * B3 * s3
      have hc0 : 0 ≤ c := by dsimp [c]; positivity
      have hi : Integrable (fun z => cubicContract F K3 (T z)) (P.prod Q) := by
        apply Integrable.of_bound hMeas.aestronglyMeasurable c
        apply Filter.Eventually.of_forall
        intro z
        rw [Real.norm_eq_abs]
        exact (h3pt (T z)).trans (mul_le_of_le_one_right hc0 (hJle (T z)))
      change |∫ z, cubicContract F K3 (T z) ∂(P.prod Q)| ≤ _
      calc
        _ ≤ ∫ z, ‖cubicContract F K3 (T z)‖ ∂(P.prod Q) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
        _ ≤ ∫ z, c * J (T z) ∂(P.prod Q) := by
          apply integral_mono_ae hi.norm (hIntJ.const_mul c)
          exact Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using h3pt (T z))
        _ ≤ c * (Real.exp 1 * D * kap * h) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hAvg hc0
        _ = Real.exp 1 * D * B3 * s3 * kap / h^2 := by
          dsimp [c]
          field_simp
        _ ≤ _ := by
          have hk : 0 ≤ kap := by linarith
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hk
          apply mul_le_mul_of_nonneg_right _ hs3
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : 0 ≤ 3 * Real.exp 9 * B4 := by positivity
          linarith
    · let mu (i : Fin n) : Measure (Support r) := Measure.map (X i) P
      haveI (i : Fin n) : IsProbabilityMeasure (mu i) := Measure.isProbabilityMeasure_map (hX i).aemeasurable
      let pp : Fin (p + p) → Support r →L[ℝ] ℝ := fun j =>
        ((ContinuousLinearMap.proj j : (Fin (p + p) → ℝ) →L[ℝ] ℝ).comp
          ((Matrix.mulVecLin (U : Matrix (Fin (p + p)) (Fin r) ℝ)).toContinuousLinearMap)).comp (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap
      have hpp (j : Fin (p + p)) (y : Support r) : pp j y = proj j y := rfl
      have hpcont (j : Fin (p + p)) : Continuous (proj j) := (pp j).continuous
      have hSq (j : Fin (p + p)) : ∑ k : Fin r, U j k ^ 2 = 1 := by
        have H := EuclideanSpace.norm_sq_eq (u j)
        rw [hu j] at H
        simpa [u, U, Real.norm_eq_abs, sq_abs] using H.symm
      have hTest (j : Fin (p + p)) (M : Matrix (Fin r) (Fin r) ℝ)
          (H : (s4 • (1 : Matrix (Fin r) (Fin r) ℝ) - M).PosSemidef) :
          (∑ k : Fin r, ∑ l : Fin r, U j k * U j l * M k l) ≤ s4 := by
        have ht := H.dotProduct_mulVec_nonneg (U j)
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul] at ht
        change 0 ≤ s4 * (∑ k : Fin r, U j k * U j k) -
          ∑ k : Fin r, U j k * (∑ l : Fin r, M k l * U j l) at ht
        simp only [← pow_two, hSq, mul_one] at ht
        have heq : (∑ k : Fin r, U j k * (∑ l : Fin r, M k l * U j l)) =
            ∑ k : Fin r, ∑ l : Fin r, U j k * U j l * M k l := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          ring
        linarith
      let m4 (i : Fin n) (j : Fin (p + p)) : ℝ := ∫ y, (proj j y)^4 ∂(mu i)
      have hm4nn (i : Fin n) (j : Fin (p + p)) : 0 ≤ m4 i j :=
        integral_nonneg (fun _ => by positivity)
      have hm4 (j : Fin (p + p)) : ∑ i, m4 i j ≤ s4 := by
        have hI (i : Fin n) (k l : Fin r) :
            Integrable (fun x => coord (X i x) k * coord (X i x) l * (proj j (X i x))^2) P := by
          have hm (d : Fin r) : Measurable (fun x => coord (X i x) d) :=
            (measurable_pi_apply d).comp ((EuclideanSpace.equiv (Fin r) ℝ).continuous.measurable.comp (hX i))
          apply Integrable.of_bound (((hm k).mul (hm l)).mul (((hpcont j).pow 2).measurable.comp (hX i))).aestronglyMeasurable
            (R * R * delta^2)
          filter_upwards [hRbdd i, hBound i] with x hx hpx
          simp only [Function.comp_apply, norm_mul, norm_pow, Real.norm_eq_abs (proj j (X i x))]
          exact mul_le_mul (mul_le_mul ((hCoord _ _).trans hx) ((hCoord _ _).trans hx) (norm_nonneg _) hR)
            (pow_le_pow_left₀ (abs_nonneg _) (hpx j) _) (by positivity) (by positivity)
        have heq (y : Support r) : (proj j y)^4 = ∑ k : Fin r, ∑ l : Fin r,
            (U j k * U j l) * (coord y k * coord y l * (proj j y)^2) := by
          calc
            _ = (proj j y * proj j y) * (proj j y)^2 := by ring
            _ = _ := by
              conv_lhs => arg 1; change (∑ k : Fin r, U j k * coord y k) * (∑ k : Fin r, U j k * coord y k)
              simp only [Finset.sum_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              apply Finset.sum_congr rfl
              intro l _
              ring
        have hi (i : Fin n) : m4 i j = ∑ k : Fin r, ∑ l : Fin r,
            (U j k * U j l) * (∫ x, coord (X i x) k * coord (X i x) l * (proj j (X i x))^2 ∂P) := by
          unfold m4 mu
          rw [integral_map (hX i).aemeasurable ((hpcont j).pow 4).measurable.aestronglyMeasurable]
          simp only [heq]
          rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => (hI i k l).const_mul _))]
          apply Finset.sum_congr rfl
          intro k _
          rw [integral_finset_sum _ (fun l _ => (hI i k l).const_mul _)]
          simp only [integral_const_mul]
        simp only [hi]
        rw [Finset.sum_comm]
        have H := hTest j (M4 j) (hMom j).2.1
        refine le_trans (le_of_eq ?_) H
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
        simp only [M4, Finset.mul_sum]
      let gamma := Real.sqrt (1 - v)
      let path (i : Fin n) (s : ℝ) (x : Ω × ΩG) (z : Support r) := T x - gamma • X i x.1 + (s * gamma) • z
      have hGamma0 : 0 ≤ gamma := Real.sqrt_nonneg _
      have hGamma1 : gamma ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have hmu (i : Fin n) : ∀ᵐ z ∂(mu i), ∀ j, |proj j z| ≤ delta := by
        apply (ae_map_iff (hX i).aemeasurable ?_).2 (hBound i)
        have he : {z : Support r | ∀ j, |proj j z| ≤ delta} =
            ⋂ j : Fin (p + p), {z : Support r | |proj j z| ≤ delta} := by ext z; simp
        rw [he]
        exact MeasurableSet.iInter (fun j => measurableSet_le (hpcont j).measurable.abs measurable_const)
      have hmuR (i : Fin n) : ∀ᵐ z ∂(mu i), ‖z‖ ≤ R :=
        (ae_map_iff (hX i).aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)).2 (hRbdd i)
      have hShift (i : Fin n) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : Ω × ΩG) (z : Support r)
          (hx : ∀ j, |proj j (X i x.1)| ≤ delta) (hz : ∀ j, |proj j z| ≤ delta) :
          ∀ j, |proj j (-(gamma • X i x.1) + (s * gamma) • z)| ≤ 2 * delta := by
        intro j
        simp only [← hpp, map_add, map_neg, map_smul, smul_eq_mul]
        have hsg0 : 0 ≤ s * gamma := mul_nonneg hs0 hGamma0
        have hsg1 : s * gamma ≤ 1 := (mul_le_of_le_one_left hGamma0 hs1).trans hGamma1
        calc
          _ ≤ |-(gamma * pp j (X i x.1))| + |(s * gamma) * pp j z| := abs_add_le _ _
          _ ≤ delta + delta := by
            simp only [abs_neg, abs_mul, abs_of_nonneg hGamma0, abs_of_nonneg hsg0, hpp]
            exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hGamma1 |>.trans (hx j))
              (mul_le_of_le_one_left (abs_nonneg _) hsg1 |>.trans (hz j))
          _ = _ := by ring
      have hWshift (x w : Support r) (hw : ∀ j, |proj j w| ≤ 2 * delta)
          (A : OrderedFinpartition 4) (ls : Fin A.length → Fin (p + p)) :
          W A.length ls (x + w) ≤ Real.exp 9 * W A.length ls x := by
        have H : W A.length ls (x + w) ≤
            Real.exp ((2 * (A.length : ℝ) + 1) * (2 * delta) / h) * W A.length ls x :=
          (((hWeights 4 (by decide) (by decide)).2 A x).2 ls).2 w (2 * delta) (by positivity) hw
        refine H.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hWnn (by decide) (by decide) A ls x))
        have hk : (A.length : ℝ) ≤ 4 := by exact_mod_cast A.length_le
        apply (div_le_iff₀ hh).2
        calc
          _ ≤ 9 * (2 * delta) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ 9 * h := mul_le_mul_of_nonneg_left hdh (by norm_num)
      have hAM (f : Fin 4 → ℝ) : |∏ d, f d| ≤ (∑ d, (f d)^4) / 4 := by
        let a0 := |f 0|
        let a1 := |f 1|
        let a2 := |f 2|
        let a3 := |f 3|
        have H (x : ℝ) : |x| ^ 4 = x ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
        rw [Fin.prod_univ_four, Fin.sum_univ_four]
        simp only [abs_mul]
        rw [← H (f 0), ← H (f 1), ← H (f 2), ← H (f 3)]
        change a0 * a1 * a2 * a3 ≤ (a0^4 + a1^4 + a2^4 + a3^4) / 4
        nlinarith [sq_nonneg (a0 * a1 - a2 * a3), sq_nonneg (a0^2 - a1^2), sq_nonneg (a2^2 - a3^2)]
      let fac (A : OrderedFinpartition 4) : ℝ := A.length.factorial
      let c4 : ℝ := (h^4)⁻¹ * Real.exp 9
      have hc4 : 0 ≤ c4 := by dsimp [c4]; positivity
      let L4 (x : Support r) (z : Fin 4 → Support r) : ℝ :=
        ∑ A : OrderedFinpartition 4, fac A * ∑ ls, W A.length ls x *
          ((∑ d : Fin 4, (proj (labelsAt A ls d) (z d))^4) / 4)
      have h4pt (x w : Support r) (hw : ∀ j, |proj j w| ≤ 2 * delta) (z : Fin 4 → Support r) :
          |iteratedFDeriv ℝ 4 F (x + w) z| ≤ c4 * L4 x z := by
        rw [hExp (by decide) (by decide), abs_mul, abs_of_nonneg (by positivity : 0 ≤ (h^4)⁻¹)]
        calc
          _ ≤ (h^4)⁻¹ * ∑ A : OrderedFinpartition 4,
              |(-1 : ℝ)^A.length * (Nat.factorial A.length : ℝ) *
                ∑ ls, W A.length ls (x+w) * ∏ d : Fin 4, proj (labelsAt A ls d) (z d)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (h^4)⁻¹ * ∑ A : OrderedFinpartition 4, fac A * ∑ ls,
              Real.exp 9 * W A.length ls x * ((∑ d : Fin 4, (proj (labelsAt A ls d) (z d))^4) / 4) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum
            intro A _
            simp only [fac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
            intro ls _
            rw [abs_mul, abs_of_nonneg (hWnn (by decide) (by decide) A ls (x+w))]
            exact mul_le_mul (hWshift x w hw A ls) (hAM _) (abs_nonneg _)
              (mul_nonneg (Real.exp_pos _).le (hWnn (by decide) (by decide) A ls x))
          _ = _ := by
            unfold c4 L4
            rw [mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro A _
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ls _
            ring
      let M := P.prod Q
      let nu (i : Fin n) := M.prod ((mu i).prod (mu i))
      let V := (Ω × ΩG) × (Support r × Support r)
      let pick (b : Bool) (z : Support r × Support r) := if b then z.2 else z.1
      have hpick (b : Bool) : Measurable (pick b) := by cases b <;> simp [pick, measurable_fst, measurable_snd]
      have hWm (A : OrderedFinpartition 4) (ls : Fin A.length → Fin (p + p)) :
          Measurable (fun x => W A.length ls (T x)) := by
        have hF := hSmooth.continuous.measurable.comp hT
        unfold W
        apply hF.mul
        apply Finset.measurable_fun_prod
        intro b _
        exact hF.mul ((((hpcont (ls b)).measurable.comp hT).sub_const (a (ls b))).div_const h).exp
      have hWI (A : OrderedFinpartition 4) (ls : Fin A.length → Fin (p + p)) :
          Integrable (fun x => W A.length ls (T x)) M := by
        apply Integrable.of_bound (hWm A ls).aestronglyMeasurable 1
        apply Filter.Eventually.of_forall
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (hWnn (by decide) (by decide) A ls (T x))]
        have H : W A.length ls (T x) ≤ ∑ l, W A.length l (T x) :=
          Finset.single_le_sum (fun l _ => hWnn (by decide) (by decide) A l (T x)) (Finset.mem_univ ls)
        exact H.trans ((hMass (by decide) (by decide) A (T x)).trans (hJle (T x)))
      have hMomentInt (i : Fin n) (j : Fin (p + p)) : Integrable (fun z => (proj j z)^4) (mu i) := by
        apply Integrable.of_bound ((hpcont j).pow 4).measurable.aestronglyMeasurable (delta^4)
        filter_upwards [hmu i] with z hz
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz j) _
      have hpickInt (i : Fin n) (b : Bool) (j : Fin (p + p)) :
          Integrable (fun z => (proj j (pick b z))^4) ((mu i).prod (mu i)) := by
        cases b
        · simpa [pick] using (hMomentInt i j).mul_prod (integrable_const (1 : ℝ))
        · simpa [pick] using (integrable_const (1 : ℝ)).mul_prod (hMomentInt i j)
      have hpickEq (i : Fin n) (b : Bool) (j : Fin (p + p)) :
          (∫ z, (proj j (pick b z))^4 ∂((mu i).prod (mu i))) = m4 i j := by
        cases b
        · simpa [pick, m4] using (integral_prod_mul (μ := mu i) (ν := mu i)
            (fun z => (proj j z)^4) (fun _ => (1 : ℝ)))
        · simpa [pick, m4] using (integral_prod_mul (μ := mu i) (ν := mu i)
            (fun _ => (1 : ℝ)) (fun z => (proj j z)^4))
      let zm (b : Fin 4 → Bool) (w : V) : Fin 4 → Support r := fun d => pick (b d) w.2
      let I4 (i : Fin n) (x : Support r) : ℝ :=
        ∑ A : OrderedFinpartition 4, fac A * ∑ ls, W A.length ls x *
          ((∑ d : Fin 4, m4 i (labelsAt A ls d)) / 4)
      let B (i : Fin n) : ℝ := c4 * ∫ x, I4 i (T x) ∂M
      have hI4 (i : Fin n) : Integrable (fun x => I4 i (T x)) M := by
        apply integrable_finset_sum
        intro A _
        apply Integrable.const_mul
        apply integrable_finset_sum
        intro ls _
        exact (hWI A ls).mul_const _
      have hL4 (i : Fin n) (b : Fin 4 → Bool) :
          Integrable (fun w : V => L4 (T w.1) (zm b w)) (nu i) := by
        apply integrable_finset_sum
        intro A _
        apply Integrable.const_mul
        apply integrable_finset_sum
        intro ls _
        exact (hWI A ls).mul_prod ((integrable_finset_sum _ (fun d _ => hpickInt i (b d) (labelsAt A ls d))).div_const 4)
      have hL4eq (i : Fin n) (b : Fin 4 → Bool) :
          (∫ w : V, L4 (T w.1) (zm b w) ∂(nu i)) = ∫ x, I4 i (T x) ∂M := by
        unfold I4 L4
        rw [integral_finset_sum _ (fun A _ => (integrable_finset_sum _ (fun ls _ =>
          (hWI A ls).mul_prod ((integrable_finset_sum _ (fun d _ =>
            hpickInt i (b d) (labelsAt A ls d))).div_const 4))).const_mul (fac A))]
        rw [integral_finset_sum _ (fun A _ => (integrable_finset_sum _ (fun ls _ =>
          (hWI A ls).mul_const ((∑ d : Fin 4, m4 i (labelsAt A ls d)) / 4))).const_mul (fac A))]
        apply Finset.sum_congr rfl
        intro A _
        simp only [integral_const_mul]
        congr 1
        rw [integral_finset_sum _ (fun ls _ => (hWI A ls).mul_prod
          ((integrable_finset_sum _ (fun d _ => hpickInt i (b d) (labelsAt A ls d))).div_const 4))]
        rw [integral_finset_sum _ (fun ls _ => (hWI A ls).mul_const ((∑ d : Fin 4, m4 i (labelsAt A ls d)) / 4))]
        apply Finset.sum_congr rfl
        intro ls _
        rw [integral_mul_const]
        change (∫ w : V, W A.length ls (T w.1) *
          ((∑ d : Fin 4, proj (labelsAt A ls d) (pick (b d) w.2)^4) / 4) ∂(nu i)) = _
        rw [integral_prod_mul (μ := M) (ν := (mu i).prod (mu i))
          (fun x => W A.length ls (T x)) (fun z => (∑ d : Fin 4, proj (labelsAt A ls d) (pick (b d) z)^4) / 4),
          integral_div, integral_finset_sum _ (fun d _ => hpickInt i (b d) (labelsAt A ls d))]
        simp only [hpickEq]
      have hD4cont : Continuous fun y => iteratedFDeriv ℝ 4 F y :=
        ContDiff.continuous_iteratedFDeriv (by norm_num) hSmooth
      let Dval (i : Fin n) (s : ℝ) (b : Fin 4 → Bool) (w : V) : ℝ :=
        iteratedFDeriv ℝ 4 F (path i s w.1 w.2.1) (zm b w)
      have hDvalInt (i : Fin n) (s : ℝ) (b : Fin 4 → Bool) : Integrable (Dval i s b) (nu i) := by
        obtain ⟨C, hC⟩ := hDerivBound 4 (by decide)
        have hCnn : 0 ≤ C := (norm_nonneg _).trans (hC 0)
        have hpm : Measurable (fun w : V => path i s w.1 w.2.1) := by
          unfold path
          exact ((hT.comp measurable_fst).sub (((hX i).comp (measurable_fst.comp measurable_fst)).const_smul gamma)).add
            ((measurable_fst.comp measurable_snd).const_smul (s * gamma))
        have hzm : Measurable (zm b) := measurable_pi_iff.mpr (fun d => (hpick (b d)).comp measurable_snd)
        have heval : Continuous (fun z : Support r × (Fin 4 → Support r) => iteratedFDeriv ℝ 4 F z.1 z.2) := by
          fun_prop
        have hmPair : Measurable (fun w : V => (path i s w.1 w.2.1, zm b w)) := hpm.prodMk hzm
        have hme : Measurable (fun z : Support r × (Fin 4 → Support r) => iteratedFDeriv ℝ 4 F z.1 z.2) :=
          heval.measurable
        have hm : Measurable (Dval i s b) := by
          let f : V → Support r × (Fin 4 → Support r) := fun w => (path i s w.1 w.2.1, zm b w)
          change Measurable ((fun z : Support r × (Fin 4 → Support r) => iteratedFDeriv ℝ 4 F z.1 z.2) ∘ f)
          exact hme.comp (show Measurable f from hmPair)
        apply Integrable.of_bound hm.aestronglyMeasurable (C * ∏ _d : Fin 4, R)
        have Hz : ∀ᵐ w : V ∂(nu i), ‖w.2.1‖ ≤ R ∧ ‖w.2.2‖ ≤ R :=
          Measure.quasiMeasurePreserving_snd.ae
            ((Measure.quasiMeasurePreserving_fst.ae (hmuR i)).and (Measure.quasiMeasurePreserving_snd.ae (hmuR i)))
        filter_upwards [Hz] with w hw
        refine ((iteratedFDeriv ℝ 4 F (path i s w.1 w.2.1)).le_opNorm (zm b w)).trans ?_
        apply mul_le_mul (hC _) _ (by positivity) hCnn
        apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        intro d _
        cases hd : b d
        · simpa [zm, pick, hd] using hw.1
        · simpa [zm, pick, hd] using hw.2
      have hDvalBound (i : Fin n) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (b : Fin 4 → Bool) :
          |∫ w, Dval i s b w ∂(nu i)| ≤ B i := by
        have hx : ∀ᵐ w : V ∂(nu i), ∀ j, |proj j (X i w.1.1)| ≤ delta :=
          Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (hBound i))
        have hz : ∀ᵐ w : V ∂(nu i), ∀ j, |proj j w.2.1| ≤ delta :=
          Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (hmu i))
        calc
          _ ≤ ∫ w, ‖Dval i s b w‖ ∂(nu i) := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ w : V, c4 * L4 (T w.1) (zm b w) ∂(nu i) := by
            apply integral_mono_ae (hDvalInt i s b).norm ((hL4 i b).const_mul c4)
            filter_upwards [hx, hz] with w hx' hz'
            have he : path i s w.1 w.2.1 = T w.1 + (-(gamma • X i w.1.1) + (s * gamma) • w.2.1) := by
              simp only [path, sub_eq_add_neg, add_assoc]
            change ‖iteratedFDeriv ℝ 4 F (path i s w.1 w.2.1) (zm b w)‖ ≤ _
            rw [Real.norm_eq_abs, he]
            exact h4pt _ _ (hShift i s hs0 hs1 w.1 w.2.1 hx' hz') _
          _ = _ := by
            rw [integral_const_mul]
            exact congrArg (c4 * ·) (hL4eq i b)
      let ba : Fin 4 → Bool := ![false, false, false, false]
      let bb : Fin 4 → Bool := ![true, true, false, false]
      let bc : Fin 4 → Bool := ![true, true, true, false]
      let ka (s : ℝ) := -((1 - v) * (1 - s)^2 / 4)
      let kb (s : ℝ) := (1 - v) * (1 - s) / 2
      let kc (_s : ℝ) := (1 - v) / 4
      let Rval (i : Fin n) (s : ℝ) : ℝ := ∫ w : V,
        fourthContract F (path i s w.1 w.2.1) w.2.1 w.2.2 (ka s) (kb s) (kc s) ∂(nu i)
      have hRV (i : Fin n) (s : ℝ) : Rval i s =
          ka s * (∫ w, Dval i s ba w ∂(nu i)) + kb s * (∫ w, Dval i s bb w ∂(nu i)) +
            kc s * (∫ w, Dval i s bc w ∂(nu i)) := by
        have e1 (w : V) : zm ba w = ![w.2.1, w.2.1, w.2.1, w.2.1] := by
          funext d; fin_cases d <;> rfl
        have e2 (w : V) : zm bb w = ![w.2.2, w.2.2, w.2.1, w.2.1] := by
          funext d; fin_cases d <;> rfl
        have e3 (w : V) : zm bc w = ![w.2.2, w.2.2, w.2.2, w.2.1] := by
          funext d; fin_cases d <;> rfl
        have h1 := (hDvalInt i s ba).const_mul (ka s)
        have h2 := (hDvalInt i s bb).const_mul (kb s)
        have h3 := (hDvalInt i s bc).const_mul (kc s)
        calc
          Rval i s = ∫ w : V, ka s * Dval i s ba w + kb s * Dval i s bb w + kc s * Dval i s bc w ∂(nu i) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall (fun w => by simp only [fourthContract, Dval, e1, e2, e3])
          _ = _ := by
            have h12 : Integrable (fun w => ka s * Dval i s ba w + kb s * Dval i s bb w) (nu i) := h1.add h2
            have ha := integral_const_mul (μ := nu i) (ka s) (Dval i s ba)
            have hb := integral_const_mul (μ := nu i) (kb s) (Dval i s bb)
            have hc := integral_const_mul (μ := nu i) (kc s) (Dval i s bc)
            exact (integral_add h12 h3).trans (congrArg₂ (· + ·)
              ((integral_add h1 h2).trans (congrArg₂ (· + ·) ha hb)) hc)
      have hRval (i : Fin n) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ‖Rval i s‖ ≤ 3 * B i := by
        have ha0 : 0 ≤ 1 - v := by linarith
        have ha1 : 1 - v ≤ 1 := by linarith
        have hb0 : 0 ≤ 1 - s := by linarith
        have hb1 : 1 - s ≤ 1 := by linarith
        have hka : |ka s| ≤ 1 := by
          simp only [ka, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (1 - v) * (1 - s)^2 / 4)]
          have H := mul_le_mul ha1 (pow_le_one₀ hb0 hb1 : (1 - s)^2 ≤ 1) (sq_nonneg _) zero_le_one
          linarith
        have hkb : |kb s| ≤ 1 := by
          simp only [kb, abs_of_nonneg (by positivity : 0 ≤ (1 - v) * (1 - s) / 2)]
          have H := mul_le_mul ha1 hb1 hb0 zero_le_one
          linarith
        have hkc : |kc s| ≤ 1 := by
          simp only [kc, abs_of_nonneg (by positivity : 0 ≤ (1 - v) / 4)]
          linarith
        have hb (k : ℝ) (hk : |k| ≤ 1) (b : Fin 4 → Bool) :
            |k * (∫ w, Dval i s b w ∂(nu i))| ≤ B i := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) hk).trans (hDvalBound i s hs0 hs1 b)
        rw [Real.norm_eq_abs, hRV]
        exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
          (add_le_add (hb _ hka ba) (hb _ hkb bb))) (hb _ hkc bc)).trans (by ring_nf; rfl))
      have hRi (i : Fin n) : |∫ s in (0 : ℝ)..1, Rval i s| ≤ 3 * B i := by
        rw [← Real.norm_eq_abs]
        have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := Rval i)
          (C := 3 * B i) (fun s hs => by
            rw [Set.uIoc_of_le zero_le_one] at hs
            exact hRval i s hs.1.le hs.2)
        simpa using H
      have hSum4 (x : Support r) : ∑ i, I4 i x ≤ B4 * s4 * J x := by
        unfold I4
        rw [Finset.sum_comm]
        calc
          _ ≤ ∑ A : OrderedFinpartition 4, fac A * (s4 * J x) := by
            apply Finset.sum_le_sum
            intro A _
            rw [← Finset.mul_sum, Finset.sum_comm]
            apply mul_le_mul_of_nonneg_left _ (by exact Nat.cast_nonneg _)
            calc
              _ ≤ ∑ ls, W A.length ls x * s4 := by
                apply Finset.sum_le_sum
                intro ls _
                rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
                apply mul_le_mul_of_nonneg_left _ (hWnn (by decide) (by decide) A ls x)
                apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2
                calc
                  _ ≤ ∑ _d : Fin 4, s4 := Finset.sum_le_sum (fun d _ => hm4 (labelsAt A ls d))
                  _ = _ := by simp; ring
              _ ≤ s4 * J x := by
                rw [← Finset.sum_mul, mul_comm s4]
                exact mul_le_mul_of_nonneg_right (hMass (by decide) (by decide) A x) hs4
          _ = _ := by rw [← Finset.sum_mul]; unfold B4 fac; ring
      have hBsum : ∑ i, B i ≤ c4 * (B4 * s4 * (Real.exp 1 * D * kap * h)) := by
        unfold B
        rw [← Finset.mul_sum, ← integral_finset_sum _ (fun i _ => hI4 i)]
        apply mul_le_mul_of_nonneg_left _ hc4
        calc
          _ ≤ ∫ x, (B4 * s4) * J (T x) ∂M := by
            apply integral_mono_ae (integrable_finset_sum _ (fun i _ => hI4 i)) (hIntJ.const_mul _)
            exact Filter.Eventually.of_forall (fun x => hSum4 (T x))
          _ ≤ _ := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left hAvg (mul_nonneg hB4 hs4)
      have hRdef : initialRemainder P Q X G F v = ∑ i, ∫ s in (0 : ℝ)..1, Rval i s := by
        unfold initialRemainder fourthIntegral Rval path
        simp only [one_smul]
        rfl
      rw [hRdef]
      calc
        _ ≤ ∑ i, |∫ s in (0 : ℝ)..1, Rval i s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, 3 * B i := Finset.sum_le_sum (fun i _ => hRi i)
        _ ≤ 3 * (c4 * (B4 * s4 * (Real.exp 1 * D * kap * h))) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hBsum (by norm_num)
        _ = Real.exp 1 * D * (3 * Real.exp 9 * B4) * s4 * kap / h^3 := by
          dsimp [c4]
          field_simp
          <;> ring
        _ ≤ _ := by
          have hk : 0 ≤ kap := by linarith
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hk
          apply mul_le_mul_of_nonneg_right _ hs4
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
  /- @proof-region region.target-node.session.b81f99a67eb2a922 end -/

end

end Statlib.Imported

