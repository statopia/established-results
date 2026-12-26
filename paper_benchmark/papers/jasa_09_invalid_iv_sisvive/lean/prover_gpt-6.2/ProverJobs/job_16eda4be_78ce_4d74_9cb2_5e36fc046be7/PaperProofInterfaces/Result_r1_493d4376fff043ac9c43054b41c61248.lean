import Lean
import ProverJobs.job_paper_422a0935dab441029212cab68102f3ff.Vocabulary
import ProverJobs.job_paper_422a0935dab441029212cab68102f3ff.ProvedNodes
import ProverJobs.job_paper_422a0935dab441029212cab68102f3ff.Base

namespace PaperProofTasks.job_paper_422a0935dab441029212cab68102f3ff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

theorem paper_422a0935dab441029212cab68102f3ff {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu] {n L p : ℕ}
    (YRaw DRaw : Fin n → Ω → ℝ) (ZRaw : Fin n → Ω → Fin L → ℝ)
    (hMeasurable : ∀ i : Fin n, Measurable (fun t : Ω => (YRaw i t, DRaw i t, ZRaw i t)))
    (hIndep : iIndepFun (fun (i : Fin n) (t : Ω) => (YRaw i t, DRaw i t, ZRaw i t)) mu)
    (hIdent : ∀ i j : Fin n, IdentDistrib (fun t : Ω => (YRaw i t, DRaw i t, ZRaw i t))
      (fun t : Ω => (YRaw j t, DRaw j t, ZRaw j t)) mu mu)
    (w : Ω) (X : Matrix (Fin n) (Fin p) ℝ) (colScale : Fin L → ℝ)
    (hScalePos : ∀ j : Fin L, 0 < colScale j) :
    let Y : Fin n → ℝ := sisVIVEResidualize X (fun i : Fin n => YRaw i w)
    let D : Fin n → ℝ := sisVIVEResidualize X (fun i : Fin n => DRaw i w)
    let Z : Matrix (Fin n) (Fin L) ℝ := fun i j =>
      sisVIVEResidualize X (fun k : Fin n => ZRaw k w j) i * colScale j
    let PZ : Matrix (Fin n) (Fin n) ℝ := sisVIVEProj Z
    let dHat : Fin n → ℝ := PZ.mulVec D
    let Q : Matrix (Fin n) (Fin n) ℝ := 1 - sisVIVEVecProj dHat
    (∑ i : Fin n, Y i) = 0 →
    (∑ i : Fin n, D i) = 0 →
    (∀ j : Fin L, (∑ i : Fin n, Z i j) = 0) →
    (∀ j : Fin L, sisVIVEL2 (fun i : Fin n => Z i j) = 1) →
    IsUnit (Z.transpose * Z) →
    dHat ≠ 0 →
    ∀ (lam : ℝ), 0 < lam →
    ∀ (alphaHat : Fin L → ℝ) (betaHat : ℝ),
      (∀ (a : Fin L → ℝ) (b : ℝ),
        sisVIVEObjective PZ Y D Z lam alphaHat betaHat ≤ sisVIVEObjective PZ Y D Z lam a b) ↔
      (∀ a : Fin L → ℝ,
        sisVIVELassoObjective (Q.mulVec (PZ.mulVec Y)) (Q * Z) lam alphaHat ≤
          sisVIVELassoObjective (Q.mulVec (PZ.mulVec Y)) (Q * Z) lam a) ∧
      betaHat = (∑ i : Fin n, dHat i * (Y - Z.mulVec alphaHat) i) / sisVIVESqNorm dHat
:= by
  /- @proof-region region.root.2a201c45c1bc begin -/
  intro Y D Z PZ dHat Q _ _ _ _ hG hd lam _ alphaHat betaHat
  have hPZ : PZ * Z = Z := by
    change (Z * (Z.transpose * Z)⁻¹ * Z.transpose) * Z = Z
    rw [Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG), Matrix.mul_one]
  have hPt : PZ.transpose = PZ := by
    change (Z * (Z.transpose * Z)⁻¹ * Z.transpose).transpose = Z * (Z.transpose * Z)⁻¹ * Z.transpose
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  have hPP : PZ * PZ = PZ := by
    change PZ * (Z * (Z.transpose * Z)⁻¹ * Z.transpose) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPZ]
    rfl
  have hPd : PZ.mulVec dHat = dHat := by
    change PZ.mulVec (PZ.mulVec D) = PZ.mulVec D
    rw [Matrix.mulVec_mulVec, hPP]
  have hS : 0 < sisVIVESqNorm dHat := by
    have hn : ∃ i, dHat i ≠ 0 := by
      by_contra h
      apply hd
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hn
    unfold sisVIVESqNorm
    exact Finset.sum_pos' (fun j _ => sq_nonneg (dHat j)) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  let r (a : Fin L → ℝ) := PZ.mulVec Y - Z.mulVec a
  let c (a : Fin L → ℝ) := (∑ i, dHat i * (Y - Z.mulVec a) i) / sisVIVESqNorm dHat
  let F := sisVIVEObjective PZ Y D Z lam
  let H := sisVIVELassoObjective (Q.mulVec (PZ.mulVec Y)) (Q * Z) lam
  have hr (a : Fin L → ℝ) : PZ.mulVec (Y - Z.mulVec a) = r a := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPZ]
  have hnum (a : Fin L → ℝ) : (∑ i, dHat i * r a i) = ∑ i, dHat i * (Y - Z.mulVec a) i := by
    change dHat ⬝ᵥ r a = dHat ⬝ᵥ (Y - Z.mulVec a)
    rw [← hr, Matrix.dotProduct_mulVec, ← hPt, Matrix.vecMul_transpose, hPd]
  have hQ (a : Fin L → ℝ) : Q.mulVec (r a) = Q.mulVec (PZ.mulVec Y) - (Q * Z).mulVec a := by
    dsimp only [r]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec a Q Z]
  have hsplit (a : Fin L → ℝ) (b : ℝ) :
      F a b = H a + (sisVIVESqNorm dHat / 2) * (b - c a) ^ 2 := by
    have hs : sisVIVESqNorm (r a - b • dHat) =
        sisVIVESqNorm (Q.mulVec (r a)) + sisVIVESqNorm dHat *
          (b - (∑ i, dHat i * r a i) / sisVIVESqNorm dHat) ^ 2 :=
      sisvive_rank_one_residual_split_66c20dc9 dHat (r a) b hS
    rw [hnum, hQ] at hs
    change sisVIVEObjective PZ Y D Z lam a b = _
    unfold sisVIVEObjective
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hr]
    change (1 / 2 : ℝ) * sisVIVESqNorm (r a - b • dHat) + lam * sisVIVEL1 a = _
    rw [hs]
    dsimp only [H, c, sisVIVELassoObjective]
    ring
  have hmin (a : Fin L → ℝ) : F a (c a) = H a := by
    rw [hsplit]
    simp
  have hlower (a : Fin L → ℝ) (b : ℝ) : H a ≤ F a b := by
    rw [hsplit]
    have hnon : 0 ≤ (sisVIVESqNorm dHat / 2) * (b - c a) ^ 2 := by positivity
    linarith only [hnon]
  change (∀ a b, F alphaHat betaHat ≤ F a b) ↔
    (∀ a, H alphaHat ≤ H a) ∧ betaHat = c alphaHat
  constructor
  · intro hm
    have hb : betaHat = c alphaHat := by
      by_contra hne
      have hle := hm alphaHat (c alphaHat)
      rw [hmin, hsplit] at hle
      have hp : 0 < (sisVIVESqNorm dHat / 2) * (betaHat - c alphaHat) ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith only [hle, hp]
    refine ⟨?_, hb⟩
    intro a
    simpa only [hb, hmin] using hm a (c a)
  · rintro ⟨hm, hb⟩ a b
    rw [hb, hmin]
    exact (hm a).trans (hlower a b)
  /- @proof-region region.root.2a201c45c1bc end -/

end Statlib.Imported

