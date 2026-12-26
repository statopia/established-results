import Lean
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.ExternalNodes.Node_53137b0c5caf4715b823
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Vocabulary
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.ProvedNodes
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Base

namespace PaperProofTasks.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

theorem Theorem_2 {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω)
    [IsProbabilityMeasure mu] {n L p : ℕ}
    (YRaw DRaw : Fin n → Ω → ℝ) (ZRaw : Fin n → Ω → Fin L → ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (eps : Fin n → Ω → ℝ)
    (alphaReference : Fin L → ℝ) (alphaFixedInAnalyzedUnits : Bool) (betaStar : ℝ)
    (hMeasurable : ∀ i : Fin n, Measurable (fun t : Ω => (YRaw i t, DRaw i t, ZRaw i t)))
    (hMeasurableX : ∀ i : Fin n, Measurable (X i))
    (hIndep : iIndepFun (fun (i : Fin n) (t : Ω) => (YRaw i t, DRaw i t, ZRaw i t)) mu)
    (hIdent : ∀ i j : Fin n, IdentDistrib (fun t : Ω => (YRaw i t, DRaw i t, ZRaw i t))
      (fun t : Ω => (YRaw j t, DRaw j t, ZRaw j t)) mu mu)
    (hIntegrable : ∀ i : Fin n, Integrable (eps i) mu)
    (colScale : Ω → Fin L → ℝ) (hScaleMeasurable : Measurable colScale)
    (hScalePosAE : ∀ᵐ t ∂mu, ∀ j : Fin L, 0 < colScale t j)
    (w : Ω) (hScalePos : ∀ j : Fin L, 0 < colScale w j)
    (lam : ℝ) (hLamPos : 0 < lam) (alphaHat : Fin L → ℝ) (betaHat : ℝ) :
    let xAt : Ω → Matrix (Fin n) (Fin p) ℝ := fun t i => X i t
    let yAt : Ω → (Fin n → ℝ) := fun t =>
      sisVIVEResidualize (xAt t) (fun i => YRaw i t)
    let dAt : Ω → (Fin n → ℝ) := fun t =>
      sisVIVEResidualize (xAt t) (fun i => DRaw i t)
    let zResAt : Ω → Matrix (Fin n) (Fin L) ℝ := fun t i j =>
      sisVIVEResidualize (xAt t) (fun k => ZRaw k t j) i
    let zAt : Ω → Matrix (Fin n) (Fin L) ℝ := fun t i j =>
      zResAt t i j * colScale t j
    let alphaAt : Ω → (Fin L → ℝ) := fun t j =>
      if alphaFixedInAnalyzedUnits then alphaReference j else alphaReference j / colScale t j
    let alphaStar : Fin L → ℝ := alphaAt w
    let y : Fin n → ℝ := yAt w
    let d : Fin n → ℝ := dAt w
    let z : Matrix (Fin n) (Fin L) ℝ := zAt w
    let e : Fin n → ℝ := fun i => eps i w
    let s : ℕ := (sisVIVESupport alphaStar).card
    let pZ : Matrix (Fin n) (Fin n) ℝ := sisVIVEProj z
    let dHat : Fin n → ℝ := pZ.mulVec d
    let pD : Matrix (Fin n) (Fin n) ℝ := sisVIVEVecProj dHat
    let pDPerp : Matrix (Fin n) (Fin n) ℝ := 1 - pD
    let firstTerm : ℝ := |∑ i : Fin n, dHat i * e i| / sisVIVESqNorm dHat
    ((∀ᵐ t ∂mu, colScale t = colScale w) ∨
      (∀ᵐ t ∂mu, ∀ j : Fin L,
        (fun i : Fin n => zResAt t i j) ≠ 0 →
          sisVIVEL2 (fun i : Fin n => zAt t i j) = 1)) →
    (∀ i : Fin n, Measurable (fun t : Ω => zAt t i)) →
    (∀ i : Fin n,
      condExp (MeasurableSpace.comap (fun t : Ω => zAt t i) inferInstance) mu (eps i)
        =ᵐ[mu] (0 : Ω → ℝ)) →
    (∀ᵐ t ∂mu, ∀ i : Fin n,
      yAt t i = ((zAt t).mulVec (alphaAt t)) i + dAt t i * betaStar + eps i t) →
    IsUnit ((xAt w).transpose * xAt w) →
    (∀ i : Fin n, y i = (z.mulVec alphaStar) i + d i * betaStar + e i) →
    (∑ i : Fin n, y i) = 0 →
    (∑ i : Fin n, d i) = 0 →
    (∀ j : Fin L, (∑ i : Fin n, z i j) = 0) →
    (∀ j : Fin L, sisVIVEL2 (fun i : Fin n => z i j) = 1) →
    IsUnit (z.transpose * z) →
    dHat ≠ 0 →
    3 * ‖z.transpose.mulVec (pDPerp.mulVec e)‖ ≤ lam →
    (∀ (a : Fin L → ℝ) (b : ℝ),
      sisVIVEObjective pZ y d z lam alphaHat betaHat ≤ sisVIVEObjective pZ y d z lam a b) →
    (s = 0 → |betaHat - betaStar| ≤ firstTerm) ∧
    (0 < s → ∀ deltaZLower deltaZUpper deltaDUpper : ℝ,
      sisVIVELowerRIP (2 * s) z deltaZLower →
      sisVIVEUpperRIP (2 * s) z deltaZUpper →
      sisVIVEUpperRIP (2 * s) (pD * z) deltaDUpper →
      2 * deltaZLower > deltaZUpper + 2 * deltaDUpper →
      |betaHat - betaStar| ≤ firstTerm +
        (1 / sisVIVEL2 dHat) *
          (((4 * Real.sqrt 5 / 3) * lam * Real.sqrt ((s : ℝ) * deltaDUpper)) /
            (2 * deltaZLower - deltaZUpper - 2 * deltaDUpper)))
:= by
  /- @proof-region region.root.2d5d7b74a311 begin -/
  classical
  intro xAt yAt dAt zResAt zAt alphaAt alphaStar y d z e s pZ dHat pD pDPerp firstTerm
  intro _ _ _ _ _ hModel hy hd hz hzNorm hGram hD hScore hMin
  have hProfile :=
    (PaperProofTasks.job_paper_422a0935dab441029212cab68102f3ff.Statlib.Imported.paper_422a0935dab441029212cab68102f3ff
      mu YRaw DRaw ZRaw hMeasurable hIndep hIdent w (xAt w) (colScale w) hScalePos
      hy hd hz hzNorm hGram hD lam hLamPos alphaHat betaHat).mp hMin
  obtain ⟨hProfileMin, hBeta⟩ := hProfile
  have hBeta' : betaHat = (∑ i, dHat i * (y - z *ᵥ alphaHat) i) / sisVIVESqNorm dHat := hBeta
  let M := pDPerp * z
  let B := pD * z
  let f := pDPerp *ᵥ (pZ *ᵥ e)
  have hProfileMin' (a : Fin L → ℝ) :
      (1 / 2 : ℝ) * sisVIVESqNorm (pDPerp *ᵥ (pZ *ᵥ y) - M *ᵥ alphaHat) + lam * sisVIVEL1 alphaHat ≤
      (1 / 2 : ℝ) * sisVIVESqNorm (pDPerp *ᵥ (pZ *ᵥ y) - M *ᵥ a) + lam * sisVIVEL1 a :=
    hProfileMin a
  let G := zᵀ * z
  have hGt : Gᵀ = G := by simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hGi : G⁻¹ * G = 1 :=
    Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hGram)
  have hPZt : pZᵀ = pZ := by
    change (z * G⁻¹ * zᵀ)ᵀ = z * G⁻¹ * zᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hGt, Matrix.mul_assoc]
  have hPZz : pZ * z = z := by
    change z * G⁻¹ * zᵀ * z = z
    rw [Matrix.mul_assoc (z * G⁻¹), Matrix.mul_assoc z, hGi, Matrix.mul_one]
  have hzPZ : zᵀ * pZ = zᵀ := by
    simpa only [Matrix.transpose_mul, hPZt] using congrArg Matrix.transpose hPZz
  have hPZid : pZ * pZ = pZ := by
    change pZ * (z * G⁻¹ * zᵀ) = z * G⁻¹ * zᵀ
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPZz]
  have hPZfix : pZ *ᵥ dHat = dHat := by
    change pZ *ᵥ (pZ *ᵥ d) = pZ *ᵥ d
    rw [Matrix.mulVec_mulVec, hPZid]
  let q := sisVIVESqNorm dHat
  have hq : 0 < q := by
    have hex : ∃ i, dHat i ≠ 0 := by
      by_contra! hh
      exact hD (funext hh)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => sq_nonneg (dHat j))
      ⟨i, by simp, sq_pos_of_ne_zero hi⟩
  have hPact (x : Fin n → ℝ) (i : Fin n) :
      (pD *ᵥ x) i = dHat i / q * (dHat ⬝ᵥ x) := by
    change (∑ j, (dHat i * dHat j / q) * x j) = _
    rw [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hSelf : dHat ⬝ᵥ dHat = q := by
    change (∑ i, dHat i * dHat i) = ∑ i, dHat i ^ 2
    congr 1
    funext i
    ring
  have hPt : pDᵀ = pD := by
    ext i j
    change dHat j * dHat i / q = dHat i * dHat j / q
    rw [mul_comm (dHat j)]
  have hPfix : pD *ᵥ dHat = dHat := by
    funext i
    rw [hPact, hSelf]
    field_simp [hq.ne']
  have hQfix : pDPerp *ᵥ dHat = 0 := by
    change (1 - pD) *ᵥ dHat = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPfix, sub_self]
  have hQt : pDPerpᵀ = pDPerp := by
    change (1 - pD)ᵀ = 1 - pD
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPt]
  have hPZP : pZ * pD = pD := by
    ext i j
    change (∑ k, pZ i k * (dHat k * dHat j / q)) = dHat i * dHat j / q
    have hi := congrFun hPZfix i
    change (∑ k, pZ i k * dHat k) = dHat i at hi
    calc
      (∑ k, pZ i k * (dHat k * dHat j / q)) =
          (∑ k, pZ i k * dHat k) * (dHat j / q) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = dHat i * dHat j / q := by rw [hi]; ring
  have hPPZ : pD * pZ = pD := by
    simpa only [Matrix.transpose_mul, hPt, hPZt] using congrArg Matrix.transpose hPZP
  have hQcomm : pDPerp * pZ = pZ * pDPerp := by
    change (1 - pD) * pZ = pZ * (1 - pD)
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPPZ, hPZP]
  have hPadj (A : Matrix (Fin n) (Fin n) ℝ) (ht : Aᵀ = A) (x v : Fin n → ℝ) :
      x ⬝ᵥ (A *ᵥ v) = (A *ᵥ x) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← ht, Matrix.vecMul_transpose, ht]
  have hPact' (x : Fin n → ℝ) : pD *ᵥ x = ((dHat ⬝ᵥ x) / q) • dHat := by
    funext i
    rw [hPact]
    change _ = _ * dHat i
    ring
  have hPQ (x : Fin n → ℝ) : pD *ᵥ (pDPerp *ᵥ x) = 0 := by
    have ho : dHat ⬝ᵥ (pDPerp *ᵥ x) = 0 := by
      rw [hPadj _ hQt, hQfix]
      simp [dotProduct]
    rw [hPact', ho, zero_div, zero_smul]
  have hQQ (x : Fin n → ℝ) : pDPerp *ᵥ (pDPerp *ᵥ x) = pDPerp *ᵥ x := by
    change (1 - pD) *ᵥ (pDPerp *ᵥ x) = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPQ, sub_zero]
  clear hProfileMin hBeta
  have hModel' : y = z *ᵥ alphaStar + betaStar • d + e := by
    funext i
    change y i = (z *ᵥ alphaStar) i + betaStar * d i + e i
    rw [hModel i, mul_comm betaStar]
  have hResponse : pDPerp *ᵥ (pZ *ᵥ y) = M *ᵥ alphaStar + f := by
    rw [hModel']
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
    change pDPerp *ᵥ (pZ *ᵥ (z *ᵥ alphaStar)) + betaStar • (pDPerp *ᵥ dHat) + f = _
    rw [hQfix, smul_zero, add_zero, Matrix.mulVec_mulVec alphaStar pZ z, hPZz,
      Matrix.mulVec_mulVec alphaStar pDPerp z]
  have hLasso (a : Fin L → ℝ) :
      (1 / 2 : ℝ) * sisVIVESqNorm (M *ᵥ alphaStar + f - M *ᵥ alphaHat) + lam * sisVIVEL1 alphaHat ≤
      (1 / 2 : ℝ) * sisVIVESqNorm (M *ᵥ alphaStar + f - M *ᵥ a) + lam * sisVIVEL1 a := by
    rw [← hResponse]
    exact hProfileMin' a
  have hMScore : 3 * ‖Mᵀ *ᵥ f‖ ≤ lam := by
    have heq : Mᵀ *ᵥ f = zᵀ *ᵥ (pDPerp *ᵥ e) := by
      change (pDPerp * z)ᵀ *ᵥ (pDPerp *ᵥ (pZ *ᵥ e)) = _
      rw [Matrix.transpose_mul, hQt, ← Matrix.mulVec_mulVec, hQQ,
        Matrix.mulVec_mulVec e pDPerp pZ, hQcomm, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec (pDPerp *ᵥ e) zᵀ pZ, hzPZ]
    rw [heq]
    exact hScore
  let h := alphaHat - alphaStar
  have hExposure : dHat ⬝ᵥ d = q := by
    calc
      dHat ⬝ᵥ d = (pZ *ᵥ dHat) ⬝ᵥ d := by rw [hPZfix]
      _ = dHat ⬝ᵥ (pZ *ᵥ d) := (hPadj pZ hPZt dHat d).symm
      _ = q := hSelf
  have hDotB : dHat ⬝ᵥ (B *ᵥ h) = dHat ⬝ᵥ (z *ᵥ h) := by
    change dHat ⬝ᵥ ((pD * z) *ᵥ h) = _
    rw [← Matrix.mulVec_mulVec, hPadj _ hPt, hPfix]
  have hBetaError : betaHat - betaStar = (dHat ⬝ᵥ e - dHat ⬝ᵥ (B *ᵥ h)) / q := by
    have hResidual : y - z *ᵥ alphaHat = betaStar • d + e - z *ᵥ h := by
      change y - z *ᵥ alphaHat = betaStar • d + e - z *ᵥ (alphaHat - alphaStar)
      rw [hModel', Matrix.mulVec_sub]
      abel
    change betaHat = (dHat ⬝ᵥ (y - z *ᵥ alphaHat)) / q at hBeta'
    rw [hBeta', hResidual, dotProduct_sub, dotProduct_add, hDotB]
    have hsmul : dHat ⬝ᵥ (betaStar • d) = betaStar * q := by
      rw [← hExposure]
      change (∑ i, dHat i * (betaStar * d i)) = betaStar * ∑ i, dHat i * d i
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsmul]
    field_simp [hq.ne']
    <;> ring
  have hSqNonneg {k : ℕ} (x : Fin k → ℝ) : 0 ≤ sisVIVESqNorm x := by
    unfold sisVIVESqNorm
    positivity
  have hL2sq {k : ℕ} (x : Fin k → ℝ) : sisVIVEL2 x ^ 2 = sisVIVESqNorm x :=
    Real.sq_sqrt (hSqNonneg x)
  have hL2Nonneg {k : ℕ} (x : Fin k → ℝ) : 0 ≤ sisVIVEL2 x := Real.sqrt_nonneg _
  have hL2D : 0 < sisVIVEL2 dHat := Real.sqrt_pos_of_pos hq
  have hCS (x v : Fin n → ℝ) : |x ⬝ᵥ v| ≤ sisVIVEL2 x * sisVIVEL2 v := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x v
    change (x ⬝ᵥ v) ^ 2 ≤ sisVIVESqNorm x * sisVIVESqNorm v at hsq
    by_contra! hlt
    have hdiff : 0 < (|x ⬝ᵥ v| - sisVIVEL2 x * sisVIVEL2 v) *
        (|x ⬝ᵥ v| + sisVIVEL2 x * sisVIVEL2 v) := by
      apply mul_pos (sub_pos.mpr hlt)
      have hn := mul_nonneg (hL2Nonneg x) (hL2Nonneg v)
      linarith
    have h1 := hL2sq x
    have h2 := hL2sq v
    have he : (sisVIVEL2 x * sisVIVEL2 v) ^ 2 = sisVIVESqNorm x * sisVIVESqNorm v := by
      calc
        _ = sisVIVEL2 x ^ 2 * sisVIVEL2 v ^ 2 := by ring
        _ = _ := by rw [h1, h2]
    have ha : |x ⬝ᵥ v| ^ 2 = (x ⬝ᵥ v) ^ 2 := by
      rcases le_total 0 (x ⬝ᵥ v) with hp | hn
      · rw [abs_of_nonneg hp]
      · rw [abs_of_nonpos hn]; ring
    nlinarith only [hdiff, hsq, he, ha]
  have hBridge : |betaHat - betaStar| ≤ firstTerm + (1 / sisVIVEL2 dHat) * sisVIVEL2 (B *ᵥ h) := by
    rw [hBetaError, abs_div, abs_of_pos hq]
    calc
      _ ≤ (|dHat ⬝ᵥ e| + |dHat ⬝ᵥ (B *ᵥ h)|) / q := by
        apply div_le_div_of_nonneg_right _ hq.le
        simpa [sub_eq_add_neg] using abs_add_le (dHat ⬝ᵥ e) (-(dHat ⬝ᵥ (B *ᵥ h)))
      _ ≤ (|dHat ⬝ᵥ e| + sisVIVEL2 dHat * sisVIVEL2 (B *ᵥ h)) / q :=
        div_le_div_of_nonneg_right (add_le_add_right (hCS dHat (B *ᵥ h)) _) hq.le
      _ = _ := by
        change _ = |dHat ⬝ᵥ e| / q + (1 / sisVIVEL2 dHat) * sisVIVEL2 (B *ᵥ h)
        have heq : sisVIVEL2 dHat ^ 2 = q := hL2sq dHat
        rw [← heq]
        field_simp [hL2D.ne']
        <;> ring
  have hsLe : s ≤ L := by
    change (sisVIVESupport alphaStar).card ≤ L
    simpa only [Fintype.card_fin] using Finset.card_le_univ (sisVIVESupport alphaStar)
  have hPyth (x : Fin L → ℝ) :
      sisVIVESqNorm (z *ᵥ x) = sisVIVESqNorm (M *ᵥ x) + sisVIVESqNorm (B *ᵥ x) := by
    have hsplit : z *ᵥ x = M *ᵥ x + B *ᵥ x := by
      change z *ᵥ x = (pDPerp * z) *ᵥ x + (pD * z) *ᵥ x
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change z *ᵥ x = (1 - pD) *ᵥ (z *ᵥ x) + pD *ᵥ (z *ᵥ x)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
    have hOrth : (M *ᵥ x) ⬝ᵥ (B *ᵥ x) = 0 := by
      change ((pDPerp * z) *ᵥ x) ⬝ᵥ ((pD * z) *ᵥ x) = 0
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPadj _ hPt, hPQ]
      simp [dotProduct]
    calc
      _ = ∑ i, ((M *ᵥ x) i + (B *ᵥ x) i) ^ 2 := by rw [hsplit]; rfl
      _ = ∑ i, ((M *ᵥ x) i ^ 2 + (B *ᵥ x) i ^ 2 + 2 * ((M *ᵥ x) i * (B *ᵥ x) i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        change sisVIVESqNorm (M *ᵥ x) + sisVIVESqNorm (B *ᵥ x) + 2 * ((M *ᵥ x) ⬝ᵥ (B *ᵥ x)) = _
        rw [hOrth, mul_zero, add_zero]
  constructor
  · intro hs0
    have ha0 : alphaStar = 0 := by
      have he : sisVIVESupport alphaStar = ∅ := Finset.card_eq_zero.mp hs0
      funext j
      change alphaStar j = 0
      by_contra hj
      have hm : j ∈ sisVIVESupport alphaStar :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [he] at hm
      exact Finset.notMem_empty j hm
    have hMin0 := hLasso 0
    rw [ha0, Matrix.mulVec_zero, zero_add, sub_zero] at hMin0
    have hL10 : sisVIVEL1 (0 : Fin L → ℝ) = 0 := by simp [sisVIVEL1]
    rw [hL10, mul_zero, add_zero] at hMin0
    let v := M *ᵥ alphaHat
    have hExpand : sisVIVESqNorm (f - v) = sisVIVESqNorm f + sisVIVESqNorm v - 2 * (f ⬝ᵥ v) := by
      change (∑ i, (f i - v i) ^ 2) = _
      calc
        _ = ∑ i, (f i ^ 2 + v i ^ 2 - 2 * (f i * v i)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
    change (1 / 2 : ℝ) * sisVIVESqNorm (f - v) + lam * sisVIVEL1 alphaHat ≤
      (1 / 2 : ℝ) * sisVIVESqNorm f at hMin0
    rw [hExpand] at hMin0
    have hDot : f ⬝ᵥ v = (Mᵀ *ᵥ f) ⬝ᵥ alphaHat := by
      change f ⬝ᵥ (M *ᵥ alphaHat) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose Mᵀ, Matrix.transpose_transpose]
    rw [hDot] at hMin0
    have hCoord (j : Fin L) : |(Mᵀ *ᵥ f) j| ≤ lam / 3 := by
      have hj := norm_le_pi_norm (Mᵀ *ᵥ f) j
      rw [Real.norm_eq_abs] at hj
      linarith only [hj, hMScore]
    have hDotBound : (Mᵀ *ᵥ f) ⬝ᵥ alphaHat ≤ (lam / 3) * sisVIVEL1 alphaHat := by
      change (∑ j, (Mᵀ *ᵥ f) j * alphaHat j) ≤ (lam / 3) * ∑ j, |alphaHat j|
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ |(Mᵀ *ᵥ f) j * alphaHat j| := le_abs_self _
        _ = |(Mᵀ *ᵥ f) j| * |alphaHat j| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (hCoord j) (abs_nonneg _)
    have hProd : lam * sisVIVEL1 alphaHat ≤ 0 := by
      linarith only [hMin0, hDotBound, hSqNonneg v]
    have hOne : sisVIVEL1 alphaHat = 0 := by
      have hn : 0 ≤ sisVIVEL1 alphaHat := Finset.sum_nonneg (fun j _ => abs_nonneg (alphaHat j))
      apply le_antisymm _ hn
      by_contra! hh
      exact (not_lt_of_ge hProd) (mul_pos hLamPos hh)
    have hHat0 : alphaHat = 0 := by
      funext j
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun k (_ : k ∈ Finset.univ) => abs_nonneg (alphaHat k))).mp hOne j (Finset.mem_univ j))
    have hh : h = 0 := by change alphaHat - alphaStar = 0; rw [hHat0, ha0, sub_self]
    rw [hh, Matrix.mulVec_zero] at hBridge
    have hL20 : sisVIVEL2 (0 : Fin n → ℝ) = 0 := by simp [sisVIVEL2, sisVIVESqNorm]
    rwa [hL20, mul_zero, add_zero] at hBridge
  · intro hs a U b ha hU hbR hgap
    have hUpperB : ∀ x : Fin L → ℝ, (sisVIVESupport x).card ≤ 2 * s →
        sisVIVESqNorm (B *ᵥ x) ≤ b * sisVIVESqNorm x := hbR.1
    have hb : 0 ≤ b := by
      have hnonzero : ∃ j, alphaStar j ≠ 0 := by
        by_contra! hzero
        have hcard : s = 0 := by
          change (sisVIVESupport alphaStar).card = 0
          simp [sisVIVESupport, hzero]
        omega
      have hsp : (sisVIVESupport alphaStar).card ≤ 2 * s := by change s ≤ 2 * s; omega
      have hp : 0 < sisVIVESqNorm alphaStar := by
        obtain ⟨j, hj⟩ := hnonzero
        exact Finset.sum_pos' (fun k _ => sq_nonneg (alphaStar k))
          ⟨j, by simp, sq_pos_of_ne_zero hj⟩
      exact nonneg_of_mul_nonneg_left ((hSqNonneg _).trans (hUpperB _ hsp)) hp
    have hRIP (x : Fin L → ℝ) (hx : (sisVIVESupport x).card ≤ 2 * s) :
        (a - b) * sisVIVESqNorm x ≤ sisVIVESqNorm (M *ᵥ x) ∧
        sisVIVESqNorm (M *ᵥ x) ≤ U * sisVIVESqNorm x := by
      have hlo : a * sisVIVESqNorm x ≤ sisVIVESqNorm (z *ᵥ x) := ha.1 x hx
      have hup : sisVIVESqNorm (z *ᵥ x) ≤ U * sisVIVESqNorm x := hU.1 x hx
      have hbup := hUpperB x hx
      have hbn := hSqNonneg (B *ᵥ x)
      constructor <;> linarith only [hlo, hup, hbup, hbn, hPyth x]
    have hgap' : 0 < 2 * (a - b) - U := by linarith only [hgap]
    obtain ⟨u, v, huv, hdisj, hus, hvi, hv1, hu2⟩ :=
      lasso_rip_head_bound_953fb65c (Nat.succ_le_of_lt hs) hsLe M f alphaStar alphaHat
        (Nat.le_refl s) lam hLamPos hMScore hLasso (a - b) U hRIP hgap'
    have hh : h = u + v := huv
    have ht := sparse_projected_error_transfer_642adc6b n L s (Nat.succ_le_of_lt hs) hsLe
      B b hb hUpperB u v hdisj hus hvi hv1
    have hBound : sisVIVEL2 (B *ᵥ h) ≤
        (4 * Real.sqrt 5 / 3 * lam * Real.sqrt ((s : ℝ) * b)) / (2 * a - U - 2 * b) := by
      rw [hh]
      refine ht.trans ((mul_le_mul_of_nonneg_left hu2 (Real.sqrt_nonneg _)).trans_eq ?_)
      have h5 : (0 : ℝ) ≤ 5 := by norm_num
      rw [Real.sqrt_mul h5 b, Real.sqrt_mul (Nat.cast_nonneg s) b]
      have heq : 2 * (a - b) - U = 2 * a - U - 2 * b := by ring
      rw [heq]
      ring
    exact hBridge.trans (add_le_add_right (mul_le_mul_of_nonneg_left hBound (by positivity)) _)
  /- @proof-region region.root.2d5d7b74a311 end -/

end Statlib.Imported

