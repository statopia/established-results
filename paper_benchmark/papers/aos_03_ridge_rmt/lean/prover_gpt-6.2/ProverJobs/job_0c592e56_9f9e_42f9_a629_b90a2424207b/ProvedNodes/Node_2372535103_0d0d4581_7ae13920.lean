import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.ProvedNodes.Node_3988570868_80178781_f3fd3ed5

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ridge_conditional_risk_0d0d4581 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (alphaSq lam : ℝ) (halphaSq : 0 < alphaSq) (hlam : 0 < lam)
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (hSigma : Sigma.PosSemidef)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ) (w x : Ω → Fin p → ℝ)
    (eps : Ω → Option (Fin n) → ℝ)
    (hXmeas : Measurable X) (hwmeas : Measurable w) (hxmeas : Measurable x)
    (hepsmeas : Measurable eps)
    (hWeightIndependent : IndepFun w X μ)
    (hTestIndependent : IndepFun x (fun ω : Ω => (X ω, w ω)) μ)
    (hNoiseIndependent : IndepFun eps (fun ω : Ω => (X ω, w ω, x ω)) μ)
    (hNoiseCoordinates : iIndepFun (fun (i : Option (Fin n)) (ω : Ω) => eps ω i) μ)
    (hWeightMean : ∀ i : Fin p, (∫ ω, w ω i ∂μ) = 0)
    (hWeightMoments : ∀ i j : Fin p,
      Integrable (fun ω => w ω i * w ω j) μ ∧
        (∫ ω, w ω i * w ω j ∂μ) = (if i = j then alphaSq / (p : ℝ) else 0))
    (hTestMoments : ∀ i j : Fin p,
      Integrable (fun ω => x ω i * x ω j) μ ∧
        (∫ ω, x ω i * x ω j ∂μ) = Sigma i j)
    (hNoiseMoments : ∀ i : Option (Fin n),
      Integrable (fun ω => eps ω i ^ (2 : ℕ)) μ ∧
        (∫ ω, eps ω i ∂μ) = 0 ∧ (∫ ω, eps ω i ^ (2 : ℕ) ∂μ) = 1),
    let S := fun ω : Ω => ridgeSampleCov (X ω)
    let Q := fun ω : Ω => (S ω + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹
    let gammaP := (p : ℝ) / (n : ℝ)
    let K := fun ω : Ω => (p : ℝ)⁻¹ * Matrix.trace (Sigma * Q ω)
    let L := fun ω : Ω => (p : ℝ)⁻¹ * Matrix.trace (Sigma * (Q ω) ^ (2 : ℕ))
    ∀ᵐ ω ∂μ, ridgePredictiveRisk μ X w x eps lam ω =
      1 + gammaP * K ω + (lam * alphaSq - gammaP) * lam * L ω := by
  /- @proof-region region.target-node.session.cc896f9d32abc899 begin -/
  classical
  intro Ω mΩ μ hμ n p hn hp alphaSq lam halphaSq hlam Sigma hSigma X w x eps
    hXmeas hwmeas hxmeas hepsmeas hWeightIndependent hTestIndependent hNoiseIndependent
    hNoiseCoordinates hWeightMean hWeightMoments hTestMoments hNoiseMoments
  dsimp only
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  let T := fun A : Matrix (Fin n) (Fin p) ℝ =>
    ridgeSampleCov A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)
  let R := fun A => (T A)⁻¹
  have hTpos (A : Matrix (Fin n) (Fin p) ℝ) : (T A).PosDef :=
    Matrix.PosDef.posSemidef_add
      ((Matrix.posSemidef_conjTranspose_mul_self A).smul (inv_nonneg.mpr hnR.le))
      (Matrix.PosDef.one.smul hlam)
  have hTdet (A : Matrix (Fin n) (Fin p) ℝ) : IsUnit (T A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hTpos A).isUnit
  have hTR (A : Matrix (Fin n) (Fin p) ℝ) : T A * R A = 1 :=
    Matrix.mul_nonsing_inv _ (hTdet A)
  have hRT (A : Matrix (Fin n) (Fin p) ℝ) : R A * T A = 1 :=
    Matrix.nonsing_inv_mul _ (hTdet A)
  have hRs (A : Matrix (Fin n) (Fin p) ℝ) : (R A).transpose = R A := by
    have ht : (T A).transpose = T A := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (hTpos A).isHermitian.eq
    change (T A)⁻¹.transpose = (T A)⁻¹
    rw [Matrix.transpose_nonsing_inv, ht]
  let D := fun A : Matrix (Fin n) (Fin p) ℝ => R A * A.transpose
  have hCov (A : Matrix (Fin n) (Fin p) ℝ) :
      (n : ℝ)⁻¹ • (D A * (D A).transpose) + lam • (R A * R A) = R A := by
    have hh := congrArg (fun M => M * R A) (hRT A)
    simp only [one_mul] at hh
    change (R A * (ridgeSampleCov A + lam • 1)) * R A = R A at hh
    simp only [ridgeSampleCov, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_add,
      Matrix.mul_smul, mul_one, add_mul, Matrix.smul_mul] at hh
    unfold D
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hRs]
    have he : (R A * A.transpose) * (A * R A) = (R A * (A.transpose * A)) * R A := by
      calc
        _ = ((R A * A.transpose) * A) * R A := (Matrix.mul_assoc _ _ _).symm
        _ = _ := by rw [Matrix.mul_assoc (R A) A.transpose A]
    rw [he]
    exact hh
  let J := Fin p ⊕ Fin n
  let I := Option (Fin p × J)
  let u : J → Ω → ℝ := fun
    | Sum.inl j, ω => w ω j
    | Sum.inr j, ω => eps ω (some j)
  let z : I → Ω → ℝ := fun
    | none, ω => eps ω none
    | some (i,j), ω => x ω i * u j ω
  let a := alphaSq / (p : ℝ)
  let C : J → J → ℝ := fun
    | Sum.inl j, Sum.inl l => if j = l then a else 0
    | Sum.inr j, Sum.inr l => if j = l then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl _ => 0
  let G : I → I → ℝ := fun
    | none, none => 1
    | none, some _ | some _, none => 0
    | some (i,j), some (k,l) => Sigma i k * C j l
  have hz (s t : I) : Integrable (fun ω => z s ω * z t ω) μ ∧
      IndepFun (fun ω => z s ω * z t ω) X μ ∧
      (∫ ω, z s ω * z t ω ∂μ) = G s t :=
    ridge_feature_product_moments_80178781 μ n p hn hp a Sigma X w x eps hXmeas hwmeas
      hxmeas hepsmeas hWeightIndependent hTestIndependent hNoiseIndependent hNoiseCoordinates
      hWeightMoments hTestMoments hNoiseMoments s t
  let c : I → Matrix (Fin n) (Fin p) ℝ → ℝ := fun
    | none, _ => 1
    | some (i, Sum.inl j), A => lam * R A i j
    | some (i, Sum.inr j), A => -(n : ℝ)⁻¹ * D A i j
  have hdiag (A : Matrix (Fin n) (Fin p) ℝ) (i : Fin p) :
      (n : ℝ)⁻¹ * (∑ j, D A i j ^ 2) + lam * (∑ j, R A i j ^ 2) = R A i i := by
    have hh := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i i) (hCov A)
    have hs (j : Fin p) : R A j i = R A i j :=
      congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i j) (hRs A)
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, hs, pow_two] using hh
  have hRbound (A : Matrix (Fin n) (Fin p) ℝ) (i j : Fin p) :
      |lam * R A i j| ≤ 1 := by
    have H := hdiag A i
    have hD0 : 0 ≤ ∑ k, D A i k ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have hs (k : Fin p) : R A i k ^ 2 ≤ ∑ l, R A i l ^ 2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg (R A i l)) (Finset.mem_univ k)
    have hh (k : Fin p) : lam * R A i k ^ 2 ≤ R A i i := by
      linarith [mul_le_mul_of_nonneg_left (hs k) hlam.le,
        mul_nonneg (inv_nonneg.mpr hnR.le) hD0]
    have hii : lam * R A i i ≤ 1 := by
      by_contra! h
      have hpos : 0 < R A i i := by
        by_contra! hnpos
        linarith [mul_nonpos_of_nonneg_of_nonpos hlam.le hnpos]
      nlinarith [mul_lt_mul_of_pos_right h hpos, hh i]
    have hsq : (lam * R A i j) ^ 2 ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left (hh j) hlam.le]
    rw [abs_le]
    constructor <;> nlinarith
  have hDbound (A : Matrix (Fin n) (Fin p) ℝ) (i : Fin p) (j : Fin n) :
      |-(n : ℝ)⁻¹ * D A i j| ≤ 1 + lam⁻¹ := by
    have H := hdiag A i
    have hR0 : 0 ≤ ∑ k, R A i k ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have hj : D A i j ^ 2 ≤ ∑ k, D A i k ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (D A i k)) (Finset.mem_univ j)
    have hInv : (n : ℝ)⁻¹ ≤ 1 := by
      apply (inv_le_one₀ hnR).2
      exact_mod_cast hn
    have hdiag' : R A i i ≤ lam⁻¹ := by
      have hh := mul_le_mul_of_nonneg_left (abs_le.mp (hRbound A i i)).2
        (inv_nonneg.mpr hlam.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul, mul_one] at hh
    have H' : (n : ℝ)⁻¹ * D A i j ^ 2 ≤ lam⁻¹ := by
      linarith [mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hnR.le),
        mul_nonneg hlam.le hR0]
    have H'' : (-(n : ℝ)⁻¹ * D A i j) ^ 2 ≤ lam⁻¹ := by
      have := mul_le_mul_of_nonneg_right hInv
        (mul_nonneg (inv_nonneg.mpr hnR.le) (sq_nonneg (D A i j)))
      nlinarith
    rw [abs_le]
    have h := inv_nonneg.mpr hlam.le
    constructor <;> nlinarith
  have hccont (s : I) : Continuous (c s) := by
    have hTc : Continuous T := by
      simp only [T, ridgeSampleCov, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (continuous_const.smul (continuous_id.matrix_transpose.matrix_mul continuous_id)).add
        continuous_const
    have hRc : Continuous R := by
      refine continuous_iff_continuousAt.mpr (fun A => ?_)
      have hi : ContinuousAt Ring.inverse (T A).det := by
        have he : (Ring.inverse : ℝ → ℝ) = fun t => t⁻¹ := funext Ring.inverse_eq_inv
        rw [he]
        exact continuous_id.continuousAt.inv₀ (hTdet A).ne_zero
      exact (continuousAt_matrix_inv (T A) hi).comp hTc.continuousAt
    have hDc : Continuous D := hRc.matrix_mul continuous_id.matrix_transpose
    cases s with
    | none => exact continuous_const
    | some s =>
      rcases s with ⟨i, j | j⟩
      · exact continuous_const.mul (hRc.matrix_elem i j)
      · exact continuous_const.mul (hDc.matrix_elem i j)
  let b := 1 + lam⁻¹
  have hb : 1 ≤ b := by dsimp [b]; linarith [inv_nonneg.mpr hlam.le]
  have hcb (s : I) (A : Matrix (Fin n) (Fin p) ℝ) : ‖c s A‖ ≤ b := by
    rw [Real.norm_eq_abs]
    cases s with
    | none => simpa [c] using hb
    | some s =>
      rcases s with ⟨i, j | j⟩
      · exact (hRbound A i j).trans hb
      · exact hDbound A i j
  let m := MeasurableSpace.comap X inferInstance
  have hm : m ≤ mΩ := hXmeas.comap_le
  let q : I × I → Ω → ℝ := fun st ω => c st.1 (X ω) * c st.2 (X ω)
  let f : I × I → Ω → ℝ := fun st ω => q st ω * (z st.1 ω * z st.2 ω)
  have hq (st : I × I) : @Measurable Ω ℝ m _ (q st) := by
    have hx : @Measurable Ω _ m _ X := Measurable.of_comap_le le_rfl
    exact ((hccont st.1).measurable.comp hx).mul ((hccont st.2).measurable.comp hx)
  have hf (st : I × I) : Integrable (f st) μ := by
    apply (hz st.1 st.2).1.bdd_mul (c := b * b)
    · exact ((hccont st.1).measurable.comp hXmeas |>.mul
          ((hccont st.2).measurable.comp hXmeas)).aestronglyMeasurable
    · exact Eventually.of_forall (fun ω => by
        change ‖c st.1 (X ω) * c st.2 (X ω)‖ ≤ b * b
        rw [norm_mul]
        exact mul_le_mul (hcb _ _) (hcb _ _) (norm_nonneg _) (by linarith))
  have hfit (A : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ)
      (e : Option (Fin n) → ℝ) :
      ridgeFit A (ridgeResponses A v e) lam =
        v - lam • (R A).mulVec v + (n : ℝ)⁻¹ • (D A).mulVec (fun i => e (some i)) := by
    have hn0 := hnR.ne'
    have hscale : A.transpose * A + (lam * (n : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ) =
        (n : ℝ) • T A := by
      simp only [T, ridgeSampleCov, Matrix.conjTranspose_eq_transpose_of_trivial, smul_add,
        smul_smul, mul_inv_cancel₀ hn0, one_smul, mul_comm (n : ℝ) lam]
    have hinv : ((n : ℝ) • T A)⁻¹ = (n : ℝ)⁻¹ • R A := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, hTR, smul_smul, mul_inv_cancel₀ hn0, one_smul]
    have hs : (n : ℝ)⁻¹ • (R A * (A.transpose * A)) =
        1 - lam • R A := by
      have hh := hRT A
      change R A * (ridgeSampleCov A + lam • 1) = 1 at hh
      simp only [ridgeSampleCov, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.mul_add, Matrix.mul_smul, mul_one] at hh
      exact eq_sub_of_add_eq hh
    have he : ridgeResponses A v e = A.mulVec v + (fun i => e (some i)) := rfl
    rw [ridgeFit, hscale, hinv, he]
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.smul_mul, hs,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, D]
  have hlin (ω : Ω) :
      dotProduct (x ω) (w ω) + eps ω none -
        dotProduct (ridgeFit (X ω) (ridgeResponses (X ω) (w ω) (eps ω)) lam) (x ω) =
      ∑ s : I, c s (X ω) * z s ω := by
    rw [hfit, dotProduct_comm (x ω) (w ω), add_dotProduct, sub_dotProduct]
    change _ = ∑ s : Option (Fin p × (Fin p ⊕ Fin n)), c s (X ω) * z s ω
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, c, z, u, one_mul, Finset.sum_add_distrib]
    have h1 : dotProduct (lam • (R (X ω)).mulVec (w ω)) (x ω) =
        ∑ i : Fin p, ∑ j : Fin p, lam * R (X ω) i j * (x ω i * w ω j) := by
      unfold dotProduct Matrix.mulVec
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have h2 : -dotProduct ((n : ℝ)⁻¹ • (D (X ω)).mulVec (fun i => eps ω (some i))) (x ω) =
        ∑ i : Fin p, ∑ j : Fin n, -(n : ℝ)⁻¹ * D (X ω) i j * (x ω i * eps ω (some j)) := by
      unfold dotProduct Matrix.mulVec
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [← h1, ← h2]
    ring
  have hce (st : I × I) : condExp m μ (f st) =ᶠ[ae μ]
      fun ω => q st ω * G st.1 st.2 := by
    let g : Ω → ℝ := fun ω => z st.1 ω * z st.2 ω
    have hgm : @Measurable Ω ℝ mΩ _ g := by
      have hu (j : J) : @Measurable Ω ℝ mΩ _ (u j) := by
        cases j with
        | inl j => exact measurable_pi_apply j |>.comp hwmeas
        | inr j => exact measurable_pi_apply (some j) |>.comp hepsmeas
      have hz' (s : I) : @Measurable Ω ℝ mΩ _ (z s) := by
        cases s with
        | none => exact measurable_pi_apply none |>.comp hepsmeas
        | some s => exact (measurable_pi_apply s.1 |>.comp hxmeas).mul (hu s.2)
      exact (hz' st.1).mul (hz' st.2)
    let mg := MeasurableSpace.comap g inferInstance
    have hmg : mg ≤ mΩ := hgm.comap_le
    have hgMeas : @Measurable Ω ℝ mg _ g := Measurable.of_comap_le le_rfl
    have hgInd : @Indep Ω mg m mΩ μ := (hz st.1 st.2).2.1
    have hg : condExp m μ g =ᶠ[ae μ] (fun _ => ∫ ω, g ω ∂μ) :=
      condExp_indep_eq hmg hm hgMeas.stronglyMeasurable hgInd
    have hqg : condExp m μ (f st) =ᶠ[ae μ] (q st * condExp m μ g) :=
      condExp_mul_of_stronglyMeasurable_left (hq st).stronglyMeasurable (hf st) (hz st.1 st.2).1
    refine hqg.trans ?_
    filter_upwards [hg] with ω hω
    change q st ω * condExp m μ g ω = q st ω * G st.1 st.2
    rw [hω]
    rw [(hz st.1 st.2).2.2]
  have hloss : (fun ω => (dotProduct (x ω) (w ω) + eps ω none -
        dotProduct (ridgeFit (X ω) (ridgeResponses (X ω) (w ω) (eps ω)) lam) (x ω)) ^ 2) =
      ∑ st : I × I, f st := by
    funext ω
    rw [hlin, pow_two, Finset.sum_mul_sum, Finset.sum_apply]
    change _ = ∑ st : (Option (Fin p × (Fin p ⊕ Fin n))) ×
      (Option (Fin p × (Fin p ⊕ Fin n))), f st ω
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro t ht
    dsimp only [f, q]
    ring
  have hsum : @ridgePredictiveRisk Ω mΩ n p μ X w x eps lam =ᶠ[ae μ]
      fun ω => ∑ st : I × I, q st ω * G st.1 st.2 := by
    unfold ridgePredictiveRisk
    rw [hloss]
    have hh := condExp_finset_sum (s := (Finset.univ : Finset (I × I)))
      (fun st _ => hf st) m
    refine hh.trans ?_
    have Hall : ∀ᵐ ω ∂μ, ∀ st : I × I, condExp m μ (f st) ω = q st ω * G st.1 st.2 :=
      Filter.eventually_all.mpr hce
    filter_upwards [Hall] with ω hω
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun st _ => hω st)
  have hCsum (A : Matrix (Fin n) (Fin p) ℝ) (i k : Fin p) :
      (∑ j : Fin p ⊕ Fin n, ∑ l : Fin p ⊕ Fin n,
        c (some (i,j)) A * c (some (k,l)) A * (Sigma i k * C j l)) =
      Sigma i k * ((a * lam ^ 2) * (R A * R A) i k +
        ((n : ℝ)⁻¹ ^ 2) * (D A * (D A).transpose) i k) := by
    have hW (j : Fin p) :
        (∑ l : Fin p ⊕ Fin n,
          c (some (i,Sum.inl j)) A * c (some (k,l)) A * (Sigma i k * C (Sum.inl j) l)) =
        Sigma i k * (a * lam ^ 2) * (R A i j * R A k j) := by
      rw [Fintype.sum_sum_type]
      dsimp only [C, c]
      simp only [mul_zero, Finset.sum_const_zero, add_zero, mul_ite]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ j)]
      ring
    have hE (j : Fin n) :
        (∑ l : Fin p ⊕ Fin n,
          c (some (i,Sum.inr j)) A * c (some (k,l)) A * (Sigma i k * C (Sum.inr j) l)) =
        Sigma i k * ((n : ℝ)⁻¹ ^ 2) * (D A i j * D A k j) := by
      rw [Fintype.sum_sum_type]
      dsimp only [C, c]
      simp only [mul_zero, Finset.sum_const_zero, zero_add, mul_ite]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ j)]
      ring
    rw [Fintype.sum_sum_type]
    simp only [hW, hE, ← Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply]
    have hs (j : Fin p) : R A j k = R A k j :=
      congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M k j) (hRs A)
    simp only [hs]
    ring
  have htrace (M : Matrix (Fin p) (Fin p) ℝ) :
      (∑ i : Fin p, ∑ k : Fin p, Sigma i k * M i k) = Matrix.trace (Sigma * M.transpose) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hfinal (ω : Ω) : (∑ st : I × I, q st ω * G st.1 st.2) =
      1 + ((p : ℝ) / (n : ℝ)) * ((p : ℝ)⁻¹ * Matrix.trace (Sigma * R (X ω))) +
        (lam * alphaSq - (p : ℝ) / (n : ℝ)) * lam *
          ((p : ℝ)⁻¹ * Matrix.trace (Sigma * R (X ω) ^ 2)) := by
    let A := X ω
    let F : I → I → ℝ := fun s t => c s A * c t A * G s t
    change (∑ st : (Option (Fin p × (Fin p ⊕ Fin n))) × (Option (Fin p × (Fin p ⊕ Fin n))),
      F st.1 st.2) = _
    rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_option]
    have hn0 : (∑ t : Fin p × (Fin p ⊕ Fin n), F none (some t)) = 0 := by
      simp [F, G]
    have h0n (s : Fin p × (Fin p ⊕ Fin n)) : F (some s) none = 0 := by simp [F, G]
    have h00 : F none none = 1 := by simp [F, G, c]
    rw [hn0, h00, add_zero]
    simp only [Fintype.sum_option, h0n, zero_add]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, F, G]
    have horder (i : Fin p) :
        (∑ j : Fin p ⊕ Fin n, ∑ k : Fin p, ∑ l : Fin p ⊕ Fin n,
          c (some (i,j)) A * c (some (k,l)) A * (Sigma i k * C j l)) =
        ∑ k : Fin p, ∑ j : Fin p ⊕ Fin n, ∑ l : Fin p ⊕ Fin n,
          c (some (i,j)) A * c (some (k,l)) A * (Sigma i k * C j l) := Finset.sum_comm
    simp only [horder, hCsum A]
    let M := R A * R A
    let N := D A * (D A).transpose
    change 1 + (∑ i : Fin p, ∑ k : Fin p,
      Sigma i k * ((a * lam ^ 2) * M i k + ((n : ℝ)⁻¹ ^ 2) * N i k)) = _
    have htM : M.transpose = M := by simp only [M, Matrix.transpose_mul, hRs]
    have htN : N.transpose = N := by
      simp only [N, Matrix.transpose_mul, Matrix.transpose_transpose]
    have htr : (∑ i : Fin p, ∑ k : Fin p,
        Sigma i k * ((a * lam ^ 2) * M i k + ((n : ℝ)⁻¹ ^ 2) * N i k)) =
        (a * lam ^ 2) * Matrix.trace (Sigma * M) +
          ((n : ℝ)⁻¹ ^ 2) * Matrix.trace (Sigma * N) := by
      have htm := htrace M
      have htn := htrace N
      rw [htM] at htm
      rw [htN] at htn
      rw [← htm, ← htn]
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1 <;>
        apply Finset.sum_congr rfl <;>
        intro i hi <;>
        apply Finset.sum_congr rfl <;>
        intro k hk <;> ring
    rw [htr]
    have hrel : (n : ℝ)⁻¹ * Matrix.trace (Sigma * N) +
        lam * Matrix.trace (Sigma * M) = Matrix.trace (Sigma * R A) := by
      have ht := congrArg (fun K : Matrix (Fin p) (Fin p) ℝ => Matrix.trace (Sigma * K)) (hCov A)
      simpa only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul] using ht
    have hN : (n : ℝ)⁻¹ * Matrix.trace (Sigma * N) =
        Matrix.trace (Sigma * R A) - lam * Matrix.trace (Sigma * M) := eq_sub_of_add_eq hrel
    have hN' := congrArg (fun t : ℝ => (n : ℝ)⁻¹ * t) hN
    have hN'' : ((n : ℝ)⁻¹ ^ 2) * Matrix.trace (Sigma * N) =
        (n : ℝ)⁻¹ * (Matrix.trace (Sigma * R A) - lam * Matrix.trace (Sigma * M)) := by
      simpa only [pow_two, mul_assoc] using hN'
    rw [hN'', pow_two (R (X ω))]
    change _ = 1 + ((p : ℝ) / (n : ℝ)) * ((p : ℝ)⁻¹ * Matrix.trace (Sigma * R A)) +
      (lam * alphaSq - (p : ℝ) / (n : ℝ)) * lam * ((p : ℝ)⁻¹ * Matrix.trace (Sigma * M))
    dsimp only [a]
    field_simp [hpR.ne']
    <;> ring
  exact hsum.trans (Eventually.of_forall hfinal)
  /- @proof-region region.target-node.session.cc896f9d32abc899 end -/

end Statlib.Imported

