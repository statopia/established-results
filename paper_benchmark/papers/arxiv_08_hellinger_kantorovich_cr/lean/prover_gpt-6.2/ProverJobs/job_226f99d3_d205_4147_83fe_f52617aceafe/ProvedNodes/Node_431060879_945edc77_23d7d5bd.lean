import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base

namespace PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe

open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe.Statlib.Imported

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem hk_iid_weighted_pairing_945edc77 : ∀ {d p n : ℕ} (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (nu : Measure (HKSpace d)) (hnu : IsProbabilityMeasure nu)
    (T : HKSample d n → HKSpace p) (eta : HKSpace p)
    (phi : Fin p → HKSpace d → ℝ) (a b : HKSpace p)
    (hT : LocallyLipschitz T) (hphi : ∀ j : Fin p, LocallyLipschitz (phi j))
    (hvar : HKMatrixIntegrable (hkIIDLaw n nu) (hkVarianceIntegrand T eta))
    (hsen : HKMatrixIntegrable (hkIIDLaw n nu) (hkSensitivityIntegrand T))
    (houter : HKMatrixIntegrable nu (hkScoreOuter phi))
    (hgram : HKMatrixIntegrable nu (hkScoreGram phi))
    (hcenter : 0 < lam → (∫ y, (∑ j : Fin p, b j * phi j y) ∂nu) = 0),
    let Q := hkIIDLaw n nu
    let q (y : HKSpace d) : ℝ := ∑ j : Fin p, b j * phi j y
    let U (x : HKSample d n) : ℝ := ∑ j : Fin p, a j * (T x - eta) j
    let R (x : HKSample d n) : ℝ := ∑ i : Fin n, q (x i)
    let L (x : HKSample d n) (i : Fin n) : Fin d → ℝ :=
      Matrix.mulVec (hkEstimatorJacobian T x i).transpose (fun j : Fin p => a j)
    let G (x : HKSample d n) (i : Fin n) : Fin d → ℝ :=
      Matrix.mulVec (hkScoreJacobian phi (x i)).transpose (fun j : Fin p => b j)
    let A : HKMatrix p := lam • hkVariance nu T eta + (1 - lam) • hkSensitivity nu T
    let I := hkInformation lam nu phi
    (lam * (∫ x, U x * R x ∂Q) +
      (1 - lam) * (∫ x, (∑ i : Fin n, dotProduct (L x i) (G x i)) ∂Q)) ^ (2 : ℕ) ≤
      dotProduct (fun j : Fin p => a j) (Matrix.mulVec A (fun j : Fin p => a j)) *
        (n : ℝ) * dotProduct (fun j : Fin p => b j) (Matrix.mulVec I (fun j : Fin p => b j)) := by
  /- @proof-region region.target-node.session.5e399c8ffe1a59fb begin -/
  intro d p n hn lam hlam0 hlam1 nu hnu T eta phi a b hT hphi hvar hsen houter hgram hcenter
  intro Q q U R L G A I
  let a' : Fin p → ℝ := fun j => a j
  let b' : Fin p → ℝ := fun j => b j
  let quad (v : Fin p → ℝ) (M : HKMatrix p) := dotProduct v (M.mulVec v)
  have hcoeff (v : Fin p → ℝ) (M : HKMatrix p) :
      quad v M = ∑ j : Fin p, ∑ k : Fin p, (v j * v k) * M j k := by
    simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum]
    congr 1
    funext j
    congr 1
    funext k
    ring
  have hmean {X : Type} [MeasurableSpace X] (mu : Measure X) (M : X → HKMatrix p)
      (hM : HKMatrixIntegrable mu M) (v : Fin p → ℝ) :
      Integrable (fun x => quad v (M x)) mu ∧
        (∫ x, quad v (M x) ∂mu) = quad v (hkMatrixMean mu M) := by
    simp only [hcoeff]
    have hh (j k : Fin p) : Integrable (fun x => (v j * v k) * M x j k) mu :=
      (hM j k).const_mul _
    have hj (j : Fin p) : Integrable (fun x => ∑ k : Fin p, (v j * v k) * M x j k) mu :=
      integrable_finset_sum _ (fun k _ => hh j k)
    refine ⟨integrable_finset_sum _ (fun j _ => hj j), ?_⟩
    rw [integral_finset_sum _ (fun j _ => hj j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finset_sum _ (fun k _ => hh j k)]
    simp only [integral_const_mul, hkMatrixMean]
  have hout (v z : Fin p → ℝ) : quad v (fun j k => z j * z k) =
      (∑ j : Fin p, v j * z j) ^ 2 := by
    rw [hcoeff, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hblock (v : Fin p → ℝ) (J : Matrix (Fin p) (Fin d) ℝ) :
      quad v (J * J.transpose) = ∑ k : Fin d, (J.transpose.mulVec v k) ^ 2 := by
    dsimp only [quad]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, pow_two]
  have hUeq (x : HKSample d n) : quad a' (hkVarianceIntegrand T eta x) = U x ^ 2 :=
    hout a' (fun j => (T x - eta) j)
  have hqeq (y : HKSpace d) : quad b' (hkScoreOuter phi y) = q y ^ 2 :=
    hout b' (fun j => phi j y)
  let g (y : HKSpace d) : Fin d → ℝ := (hkScoreJacobian phi y).transpose.mulVec b'
  have hLeq (x : HKSample d n) : quad a' (hkSensitivityIntegrand T x) =
      ∑ i : Fin n, ∑ k : Fin d, L x i k ^ 2 := by
    simp only [hkSensitivityIntegrand, quad, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl (fun i _ => hblock a' (hkEstimatorJacobian T x i))
  have hgeq (y : HKSpace d) : quad b' (hkScoreGram phi y) = ∑ k : Fin d, g y k ^ 2 :=
    hblock b' (hkScoreJacobian phi y)
  have hU := hmean Q (hkVarianceIntegrand T eta) hvar a'
  have hL := hmean Q (hkSensitivityIntegrand T) hsen a'
  have hq := hmean nu (hkScoreOuter phi) houter b'
  have hg := hmean nu (hkScoreGram phi) hgram b'
  simp only [hUeq] at hU
  simp only [hLeq] at hL
  simp only [hqeq] at hq
  simp only [hgeq] at hg
  have hqm : Measurable q := by
    dsimp only [q]
    apply Finset.measurable_sum
    intro j _
    exact measurable_const.mul (hphi j).continuous.measurable
  have hUm : Measurable U := by
    dsimp only [U]
    apply Finset.measurable_sum
    intro j _
    have hTm : Measurable T := hT.continuous.measurable
    fun_prop
  have hLm (i : Fin n) (k : Fin d) : Measurable (fun x => L x i k) := by
    change Measurable (fun x : HKSample d n => ∑ j : Fin p,
      (fderiv ℝ T x (fun l : Fin n => if l = i then EuclideanSpace.single k 1 else 0)) j * a j)
    apply Finset.measurable_sum
    intro j _
    have h := (ContinuousLinearMap.apply ℝ (HKSpace p)
      (fun l : Fin n => if l = i then EuclideanSpace.single k 1 else 0 : HKSample d n)).measurable.comp
        (measurable_fderiv ℝ T)
    have hc : Measurable (fun z : HKSpace p => z j) := by fun_prop
    exact (hc.comp h).mul measurable_const
  have hgm (k : Fin d) : Measurable (fun y => g y k) := by
    change Measurable (fun y : HKSpace d => ∑ j : Fin p,
      fderiv ℝ (phi j) y (EuclideanSpace.single k 1) * b j)
    apply Finset.measurable_sum
    intro j _
    exact (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).measurable).comp
      (measurable_fderiv ℝ (phi j))).mul measurable_const
  have hev (i : Fin n) : MeasurePreserving (fun x : HKSample d n => x i) Q nu :=
    measurePreserving_eval (fun _ : Fin n => nu) i
  have hqi (i : Fin n) : MemLp (fun x : HKSample d n => q (x i)) 2 Q := by
    apply (memLp_two_iff_integrable_sq ((hqm.comp (hev i).measurable).aestronglyMeasurable)).2
    exact ((hev i).integrable_comp hq.1.aestronglyMeasurable).2 hq.1
  have hUi : MemLp U 2 Q := (memLp_two_iff_integrable_sq hUm.aestronglyMeasurable).2 hU.1
  have hRi : MemLp R 2 Q := memLp_finset_sum _ (fun i _ => hqi i)
  have hmarg (i : Fin n) (f : HKSpace d → ℝ) (hf : AEStronglyMeasurable f nu) :
      (∫ x, f (x i) ∂Q) = ∫ y, f y ∂nu := by
    have hm := (hev i).map_eq
    have hf' : AEStronglyMeasurable f (Measure.map (fun x : HKSample d n => x i) Q) := hm ▸ hf
    rw [← integral_map (hev i).measurable.aemeasurable hf', hm]
  have hRmean (hc : 0 < lam) : (∫ x, R x ^ 2 ∂Q) = (n : ℝ) * quad b' (hkScoreValueMoment nu phi) := by
    have hind : ProbabilityTheory.iIndepFun (fun i (x : HKSample d n) => q (x i)) Q :=
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => nu) (fun _ => hqm.aemeasurable)
    have hh (i j : Fin n) : Integrable (fun x : HKSample d n => q (x i) * q (x j)) Q :=
      (hqi i).integrable_mul (hqi j)
    have hsum (i : Fin n) : Integrable (fun x : HKSample d n => ∑ j : Fin n, q (x i) * q (x j)) Q :=
      integrable_finset_sum _ (fun j _ => hh i j)
    have hexp : (fun x => R x ^ 2) = (fun x : HKSample d n => ∑ i : Fin n, ∑ j : Fin n, q (x i) * q (x j)) := by
      funext x
      dsimp only [R]
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    rw [hexp, integral_finset_sum _ (fun i _ => hsum i)]
    have hdiag (i : Fin n) : (∫ x, ∑ j : Fin n, q (x i) * q (x j) ∂Q) = ∫ y, q y ^ 2 ∂nu := by
      rw [integral_finset_sum _ (fun j _ => hh i j), Finset.sum_eq_single i]
      · simpa only [← pow_two] using hmarg i (fun y => q y ^ 2) hq.1.aestronglyMeasurable
      · intro j _ hji
        have hcross := (hind.indepFun hji.symm).integral_mul_eq_mul_integral
          (hqi i).aestronglyMeasurable (hqi j).aestronglyMeasurable
        change (∫ x, q (x i) * q (x j) ∂Q) = _ at hcross
        have hz : (∫ y, q y ∂nu) = 0 := hcenter hc
        rw [hcross, hmarg i q hqm.aestronglyMeasurable, hz, zero_mul]
      · simp
    simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq.2]
    rfl
  let l2 (x : HKSample d n) : ℝ := ∑ i : Fin n, ∑ k : Fin d, L x i k ^ 2
  let g2 (y : HKSpace d) : ℝ := ∑ k : Fin d, g y k ^ 2
  let G2 (x : HKSample d n) : ℝ := ∑ i : Fin n, g2 (x i)
  have hG2i (i : Fin n) : Integrable (fun x : HKSample d n => g2 (x i)) Q :=
    ((hev i).integrable_comp hg.1.aestronglyMeasurable).2 hg.1
  have hG2 : Integrable G2 Q := integrable_finset_sum _ (fun i _ => hG2i i)
  have hGmean : (∫ x, G2 x ∂Q) = (n : ℝ) * quad b' (hkScoreGradientMoment nu phi) := by
    dsimp only [G2]
    rw [integral_finset_sum _ (fun i _ => hG2i i)]
    simp only [hmarg _ g2 hg.1.aestronglyMeasurable, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [show (∫ y, g2 y ∂nu) = quad b' (hkScoreGradientMoment nu phi) from hg.2]
  have hLi (i : Fin n) (k : Fin d) : MemLp (fun x => L x i k) 2 Q := by
    apply (memLp_two_iff_integrable_sq (hLm i k).aestronglyMeasurable).2
    apply hL.1.mono' ((hLm i k).pow_const (2 : ℕ)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (Finset.single_le_sum (fun j _ => sq_nonneg (L x i j)) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun r _ => sq_nonneg (L x j r))) (Finset.mem_univ i))
  have hGi (i : Fin n) (k : Fin d) : MemLp (fun x => G x i k) 2 Q := by
    have hm : Measurable (fun x : HKSample d n => G x i k) := (hgm k).comp (hev i).measurable
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    apply (hG2i i).mono' (hm.pow_const (2 : ℕ)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (g (x i) j)) (Finset.mem_univ k)
  let C (x : HKSample d n) := ∑ i : Fin n, dotProduct (L x i) (G x i)
  have hCi : Integrable C Q := by
    dsimp only [C, dotProduct]
    exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun k _ => (hLi i k).integrable_mul (hGi i k)))
  have hpoly (f c s : HKSample d n → ℝ) (hf : Integrable f Q) (hc : Integrable c Q)
      (hs : Integrable s Q) (t : ℝ)
      (h : ∀ x, 0 ≤ t ^ 2 * f x + (2 * t) * c x + s x) :
      0 ≤ t ^ 2 * (∫ x, f x ∂Q) + (2 * t) * (∫ x, c x ∂Q) + ∫ x, s x ∂Q := by
    let F : HKSample d n → ℝ := fun x => t ^ 2 * f x
    let D : HKSample d n → ℝ := fun x => (2 * t) * c x
    have hF : Integrable F Q := hf.const_mul _
    have hD : Integrable D Q := hc.const_mul _
    have hp : 0 ≤ F + D + s := by
      intro x
      exact h x
    have h0 := integral_nonneg (μ := Q) hp
    change 0 ≤ ∫ x, (F + D) x + s x ∂Q at h0
    rw [integral_add (hF.add hD) hs] at h0
    change 0 ≤ (∫ x, F x + D x ∂Q) + ∫ x, s x ∂Q at h0
    rw [integral_add hF hD] at h0
    simpa only [F, D, integral_const_mul] using h0
  have hsrc (t : ℝ) : 0 ≤ t ^ 2 * (∫ x, U x ^ 2 ∂Q) +
      (2 * t) * (∫ x, U x * R x ∂Q) + ∫ x, R x ^ 2 ∂Q := by
    apply hpoly (fun x => U x ^ 2) (fun x => U x * R x) (fun x => R x ^ 2)
      hU.1 (hUi.integrable_mul hRi) hRi.integrable_sq t
    intro x
    change 0 ≤ t ^ 2 * U x ^ 2 + (2 * t) * (U x * R x) + R x ^ 2
    calc
      0 ≤ (t * U x + R x) ^ 2 := sq_nonneg _
      _ = _ := by ring
  have hvel (t : ℝ) : 0 ≤ t ^ 2 * (∫ x, l2 x ∂Q) +
      (2 * t) * (∫ x, C x ∂Q) + ∫ x, G2 x ∂Q := by
    apply hpoly l2 C G2 hL.1 hCi hG2
    intro x
    simp only [l2, C, G2, g2, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro k _
    change 0 ≤ t ^ 2 * L x i k ^ 2 + (2 * t) * (L x i k * G x i k) + G x i k ^ 2
    calc
      0 ≤ (t * L x i k + G x i k) ^ 2 := sq_nonneg _
      _ = _ := by ring
  let X := lam * (∫ x, U x ^ 2 ∂Q) + (1 - lam) * (∫ x, l2 x ∂Q)
  let Y := lam * (∫ x, R x ^ 2 ∂Q) + (1 - lam) * (∫ x, G2 x ∂Q)
  let Z := lam * (∫ x, U x * R x ∂Q) + (1 - lam) * (∫ x, C x ∂Q)
  have hdis : discrim X (2 * Z) Y ≤ 0 := by
    apply discrim_le_zero
    intro t
    dsimp only [X, Y, Z]
    calc
      0 ≤ _ := add_nonneg (mul_nonneg hlam0 (hsrc t)) (mul_nonneg (sub_nonneg.mpr hlam1) (hvel t))
      _ = _ := by ring
  have hcs : Z ^ 2 ≤ X * Y := by
    dsimp only [discrim] at hdis
    nlinarith only [hdis]
  have hadd (v : Fin p → ℝ) (s t : ℝ) (M N : HKMatrix p) :
      quad v (s • M + t • N) = s * quad v M + t * quad v N := by
    simp only [quad, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    rfl
  have hX : X = quad a' A := by
    dsimp only [X, A]
    rw [hadd, hU.2, show (∫ x, l2 x ∂Q) = quad a' (hkSensitivity nu T) from hL.2]
    rfl
  have hY : Y = (n : ℝ) * quad b' I := by
    dsimp only [Y, I, hkInformation]
    rw [hadd, hGmean]
    rcases eq_or_lt_of_le hlam0 with h | h
    · rw [← h]
      ring
    · rw [hRmean h]
      ring
  change Z ^ 2 ≤ quad a' A * (n : ℝ) * quad b' I
  rw [hX, hY] at hcs
  simpa only [mul_assoc] using hcs
  /- @proof-region region.target-node.session.5e399c8ffe1a59fb end -/

end

end Statlib.Imported

