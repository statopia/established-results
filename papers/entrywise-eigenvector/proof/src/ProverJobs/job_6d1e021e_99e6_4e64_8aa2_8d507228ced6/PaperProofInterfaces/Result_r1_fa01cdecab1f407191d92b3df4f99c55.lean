import Lean
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.ExternalNodes.Node_48994e7022ef4e3e8098
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Vocabulary
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.ProvedNodes
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Base

namespace PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15

open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma3 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma3))
open _root_.PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Statlib.Imported.EigenvectorLemma3

theorem paper_2b4fb1b5708642ac9acba8b66ac88e15
    (n r s : ℕ) (hr : 0 < r) (hs : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (lam lamStar : Fin n → ℝ)
    (Q Qstar : Matrix (Fin n) (Fin n) ℝ)
    (lamWithout : Fin n → Fin n → ℝ)
    (QWithout : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hEig : OrderedEigenbasis A lam Q)
    (hEigStar : OrderedEigenbasis Astar lamStar Qstar)
    (hEigWithout : ∀ m : Fin n, OrderedEigenbasis (zeroRowCol A m) (lamWithout m) (QWithout m))
    (gamma : ℝ) (hGamma : 0 ≤ gamma) :
    let gap : ℝ := eigenGap hr hs lamStar
    let selected : Fin r → ℝ := fun j => lamStar (blockIndex hs j)
    let kappa : ℝ :=
      Finset.univ.sup' (⟨⟨0, hr⟩, Finset.mem_univ _⟩) (fun j : Fin r => |selected j|) / gap
    ∀ (hGap : 0 < gap) (hA1 : twoToInf Astar ≤ gamma * gap)
      (hSpectral : ‖A - Astar‖ ≤ gamma * gap) (hSmall : 32 * kappa * gamma ≤ 1),
      let U : Matrix (Fin n) (Fin r) ℝ := fun i j => Q i (blockIndex hs j)
      let Ustar : Matrix (Fin n) (Fin r) ℝ := fun i j => Qstar i (blockIndex hs j)
      let UWithout : Fin n → Matrix (Fin n) (Fin r) ℝ :=
        fun m i j => QWithout m i (blockIndex hs j)
      let H : Matrix (Fin r) (Fin r) ℝ := Uᵀ * Ustar
      let HWithout : Fin n → Matrix (Fin r) (Fin r) ℝ := fun m => (UWithout m)ᵀ * Ustar
      let V : Fin n → Matrix (Fin n) (Fin r) ℝ := fun m => UWithout m * HWithout m - Ustar
      (∀ m : Fin n,
        ‖U * Uᵀ - UWithout m * (UWithout m)ᵀ‖ ≤ 3 * kappa * rowNorm ((U * H) m) ∧
        rowNorm ((A * (U * H - UWithout m * HWithout m)) m) ≤
          3 * kappa * twoToInf A * rowNorm ((U * H) m) ∧
        rowNorm ((U * H) m) ≤
          (4 / gap) * (rowNorm ((A * Ustar) m) + rowNorm ((A * V m) m))) ∧
      (⨆ m : Fin n, ‖V m‖) ≤ 6 * gamma ∧
      (⨆ m : Fin n, twoToInf (V m)) ≤ 4 * kappa * twoToInf (U * H) + twoToInf Ustar
:= by
  /- @proof-region region.root.126efd3f7062 begin -/
  intro gap selected kappa hGap hA1 hSpectral hSmall U Ustar UWithout H HWithout V
  let L : ℝ := Finset.univ.sup' (⟨⟨0, hr⟩, Finset.mem_univ _⟩) (fun j : Fin r => |selected j|)
  have hk : kappa = L / gap := rfl
  have hgapL : gap ≤ L := by
    let j : Fin r := ⟨0, hr⟩
    change min _ (min _ (Finset.univ.inf' _ (fun j : Fin r => |selected j|))) ≤ L
    calc
      _ ≤ Finset.univ.inf' (⟨⟨0, hr⟩, Finset.mem_univ _⟩) (fun j : Fin r => |selected j|) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      _ ≤ |selected j| := by exact Finset.inf'_le _ (Finset.mem_univ j)
      _ ≤ L := by exact Finset.le_sup' (fun j : Fin r => |selected j|) (Finset.mem_univ j)
  have hkOne : 1 ≤ kappa := by
    rw [hk, le_div_iff₀ hGap, one_mul]
    exact hgapL
  have hGammaSmall : gamma ≤ (1 : ℝ) / 32 := by
    have h := mul_le_mul_of_nonneg_right hkOne hGamma
    nlinarith only [h, hSmall]
  have hRelative : ‖A - Astar‖ / gap ≤ (1 : ℝ) / 10 :=
    ((div_le_iff₀ hGap).2 hSpectral).trans (hGammaSmall.trans (by norm_num))
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hRowNonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ rowNorm v := Real.sqrt_nonneg _
  have hAl := aligned_row_inequality_98300e0e n r s hr hs A Astar lam lamStar Q Qstar
    hEig hEigStar hGap hRelative
  have hRowLp {d : ℕ} (v : Fin d → ℝ) :
      rowNorm v = ‖(EuclideanSpace.equiv (Fin d) ℝ).symm v‖ := by
    rw [EuclideanSpace.norm_eq]
    simp [rowNorm, Real.norm_eq_abs, sq_abs]
  have hTrans {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M
  have hRowOp {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) :
      rowNorm (M i) ≤ ‖M‖ := by
    have hb := Matrix.l2_opNorm_mulVec Mᵀ ((EuclideanSpace.equiv (Fin a) ℝ).symm (Pi.single i 1))
    have hs1 : ‖(EuclideanSpace.equiv (Fin a) ℝ).symm (Pi.single i 1)‖ = 1 := by
      rw [show ((EuclideanSpace.equiv (Fin a) ℝ).symm (Pi.single i 1)) =
        EuclideanSpace.single i (1 : ℝ) from EuclideanSpace.toLp_single i 1,
        EuclideanSpace.norm_single, norm_one]
    have he : Mᵀ.mulVec (Pi.single i 1) = M i := by
      rw [Matrix.mulVec_single]
      simp [Matrix.col]
    change ‖(EuclideanSpace.equiv (Fin b) ℝ).symm (Mᵀ.mulVec (Pi.single i 1))‖ ≤ _ at hb
    rwa [he, ← hRowLp, hs1, mul_one, hTrans] at hb
  have hRowMul {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
      (N : Matrix (Fin b) (Fin c) ℝ) (i : Fin a) :
      rowNorm ((M * N) i) ≤ rowNorm (M i) * ‖N‖ := by
    have hb := Matrix.l2_opNorm_mulVec Nᵀ ((EuclideanSpace.equiv (Fin b) ℝ).symm (M i))
    have he : Nᵀ.mulVec (M i) = (M * N) i := by
      funext j
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    change ‖(EuclideanSpace.equiv (Fin c) ℝ).symm (Nᵀ.mulVec (M i))‖ ≤ _ at hb
    simpa only [he, hTrans, ← hRowLp, mul_comm] using hb
  have hRowAdd {d : ℕ} (v w : Fin d → ℝ) : rowNorm (v + w) ≤ rowNorm v + rowNorm w := by
    simp only [hRowLp]
    exact norm_add_le ((EuclideanSpace.equiv (Fin d) ℝ).symm v)
      ((EuclideanSpace.equiv (Fin d) ℝ).symm w)
  have hRowMax {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) :
      rowNorm (M i) ≤ twoToInf M := Finite.le_ciSup (fun j => rowNorm (M j)) i
  have hArow : twoToInf A ≤ 2 * gamma * gap := by
    apply ciSup_le
    intro i
    have hi : A i = Astar i + (A - Astar) i := by
      funext j
      change A i j = Astar i j + (A i j - Astar i j)
      ring
    calc
      _ ≤ rowNorm (Astar i) + rowNorm ((A - Astar) i) := by rw [hi]; apply hRowAdd
      _ ≤ twoToInf Astar + ‖A - Astar‖ := add_le_add (hRowMax _ _) (hRowOp _ _)
      _ ≤ _ := by linarith only [hA1, hSpectral]
  have hOuter (u v : Fin n → ℝ) : ‖Matrix.vecMulVec u v‖ ≤ rowNorm u * rowNorm v := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hRowNonneg _) (hRowNonneg _))
    intro x
    let f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) (Matrix.vecMulVec u v)
    change ‖f.toLinearMap x‖ ≤ _
    dsimp only [f]
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_apply, Matrix.vecMulVec_mulVec]
    let y : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm v
    have hd : (v ⬝ᵥ x.ofLp) = inner ℝ x y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (v ⬝ᵥ x.ofLp) = (v ⬝ᵥ star x.ofLp)
      have he : star x.ofLp = x.ofLp := by funext j; rfl
      rw [he]
    have hsmul : WithLp.toLp 2 (MulOpposite.op (v ⬝ᵥ x.ofLp) • u) =
        (v ⬝ᵥ x.ofLp) • (EuclideanSpace.equiv (Fin n) ℝ).symm u := by
      congr 1
      funext j
      change u j * (v ⬝ᵥ x.ofLp) = (v ⬝ᵥ x.ofLp) * u j
      exact mul_comm _ _
    rw [hsmul, norm_smul, ← hRowLp, hd]
    calc
      _ ≤ (‖x‖ * ‖y‖) * rowNorm u :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm x y) (hRowNonneg _)
      _ = _ := by change (‖x‖ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖) * rowNorm u = _
                  rw [← hRowLp]; ring
  have hSym : Aᵀ = A := by
    have hd : (Matrix.diagonal lam)ᵀ = Matrix.diagonal lam := by
      ext i j
      by_cases h : i = j
      · subst j; rfl
      · simp [Matrix.diagonal, h, Ne.symm h]
    rw [hEig.2.2, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hd, Matrix.mul_assoc]
  have hDel (m : Fin n) : ‖A - zeroRowCol A m‖ ≤ 4 * gamma * gap := by
    let e : Fin n → ℝ := Pi.single m 1
    let c : Fin n → ℝ := fun i => if i = m then 0 else A m i
    have he : rowNorm e = 1 := by
      rw [hRowLp]
      change ‖WithLp.toLp 2 (Pi.single (M := fun _ : Fin n => ℝ) m 1)‖ = 1
      rw [EuclideanSpace.toLp_single, EuclideanSpace.norm_single, norm_one]
    have hc : rowNorm c ≤ rowNorm (A m) := by
      unfold rowNorm
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : i = m
      · simpa [c, h] using sq_nonneg (A m i)
      · simp [c, h]
    have hsplit : A - zeroRowCol A m = Matrix.vecMulVec e (A m) + Matrix.vecMulVec c e := by
      ext i j
      have hij : A i j = A j i := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i) hSym
      change A i j - (if i = m ∨ j = m then 0 else A i j) = e i * A m j + c i * e j
      by_cases hi : i = m
      · subst i
        simp [e, c]
      · by_cases hj : j = m
        · subst j
          simp [e, c, hi, hij]
        · simp [e, c, hi, hj]
    calc
      ‖A - zeroRowCol A m‖ ≤ ‖Matrix.vecMulVec e (A m)‖ + ‖Matrix.vecMulVec c e‖ := by
        rw [hsplit]; apply norm_add_le
      _ ≤ rowNorm e * rowNorm (A m) + rowNorm c * rowNorm e := add_le_add (hOuter _ _) (hOuter _ _)
      _ ≤ 4 * gamma * gap := by rw [he, one_mul, mul_one]; linarith [hRowMax A m]
  have hbIndex : Function.Injective (blockIndex hs : Fin r → Fin n) := by
    intro i j hij
    apply Fin.ext
    have h := congrArg Fin.val hij
    change s + i.val = s + j.val at h
    omega
  have hStarOrtho : Ustarᵀ * Ustar = 1 := by
    have he := Matrix.submatrix_mul Qstarᵀ Qstar (blockIndex hs) (id : Fin n → Fin n)
      (blockIndex hs) Function.bijective_id
    rw [hEigStar.2.1, Matrix.submatrix_one _ hbIndex] at he
    exact he.symm
  have hStarOp : ‖Ustar‖ ≤ 1 := by
    have hsq := Matrix.l2_opNorm_conjTranspose_mul_self Ustar
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hStarOrtho] at hsq
    have hOne : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one, ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg Ustar, sq_nonneg (‖Ustar‖ - 1)]
  let P := U * Uᵀ
  let Pm := fun m => UWithout m * (UWithout m)ᵀ
  have hProj (m : Fin n) : ‖P - Pm m‖ ≤ 3 * kappa * rowNorm ((U * H) m) := by
    have hres : ‖P - Pm m‖ ≤ (23 / 10 : ℝ) * ‖(A - zeroRowCol A m) * (U * H)‖ / gap :=
      sample_projector_residual_6ffd23ca n r s hr hs m A Astar lam lamStar (lamWithout m)
        Q Qstar (QWithout m) hEig hEigStar (hEigWithout m) gamma hGamma hGammaSmall
        hGap hSpectral (hDel m)
    have hloc : ‖(A - zeroRowCol A m) * (U * H)‖ ≤ (6 / 5 : ℝ) * rowNorm ((U * H) m) * L :=
      localized_product_bound_6f5c7bfe n r s hr hs A Astar lam lamStar Q Qstar
        hEig hEigStar hGap gamma hGamma hGammaSmall hSpectral hArow m
    calc
      _ ≤ (23 / 10 : ℝ) * ‖(A - zeroRowCol A m) * (U * H)‖ / gap := hres
      _ ≤ (23 / 10 : ℝ) * ((6 / 5 : ℝ) * rowNorm ((U * H) m) * L) / gap := by gcongr
      _ ≤ 3 * kappa * rowNorm ((U * H) m) := by
        rw [hk]
        have hpos : 0 ≤ (L / gap) * rowNorm ((U * H) m) :=
          mul_nonneg (div_nonneg (hGap.le.trans hgapL) hGap.le) (hRowNonneg _)
        calc
          _ = (69 / 25 : ℝ) * ((L / gap) * rowNorm ((U * H) m)) := by ring
          _ ≤ _ := by linarith only [hpos]
  have hAlign (m : Fin n) : U * H - UWithout m * HWithout m = (P - Pm m) * Ustar := by
    change U * (Uᵀ * Ustar) - UWithout m * ((UWithout m)ᵀ * Ustar) = _
    simp only [P, Pm, Matrix.sub_mul, Matrix.mul_assoc]
  have hContract (M : Matrix (Fin n) (Fin n) ℝ) : ‖M * Ustar‖ ≤ ‖M‖ := by
    calc
      _ ≤ ‖M‖ * ‖Ustar‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖M‖ * 1 := mul_le_mul_of_nonneg_left hStarOp (norm_nonneg _)
      _ = _ := mul_one _
  have hDiffRow (m : Fin n) : rowNorm ((A * (U * H - UWithout m * HWithout m)) m) ≤
      3 * kappa * twoToInf A * rowNorm ((U * H) m) := by
    rw [hAlign]
    calc
      _ ≤ rowNorm (A m) * ‖(P - Pm m) * Ustar‖ := hRowMul _ _ _
      _ ≤ rowNorm (A m) * ‖P - Pm m‖ := mul_le_mul_of_nonneg_left (hContract _) (hRowNonneg _)
      _ ≤ twoToInf A * (3 * kappa * rowNorm ((U * H) m)) :=
        mul_le_mul (hRowMax _ _) (hProj m) (norm_nonneg _) ((hRowNonneg _).trans (hRowMax A m))
      _ = _ := by ring
  have hSplit (m : Fin n) : U * H - Ustar = (U * H - UWithout m * HWithout m) + V m := by
    dsimp only [V]
    abel
  have hAlignedBound (m : Fin n) : rowNorm ((U * H) m) ≤
      (4 / gap) * (rowNorm ((A * Ustar) m) + rowNorm ((A * V m) m)) := by
    let t := rowNorm ((U * H) m)
    let a := rowNorm ((A * Ustar) m)
    let b := rowNorm ((A * V m) m)
    have ht : 0 ≤ t := hRowNonneg _
    have hk0 : 0 ≤ kappa := by linarith only [hkOne]
    have hcoef : 3 * kappa * twoToInf A ≤ gap / 4 := by
      calc
        _ ≤ 3 * kappa * (2 * gamma * gap) :=
          mul_le_mul_of_nonneg_left hArow (mul_nonneg (by norm_num) hk0)
        _ = (6 * kappa * gamma) * gap := by ring
        _ ≤ (1 / 4 : ℝ) * gap := by
          apply mul_le_mul_of_nonneg_right _ hGap.le
          nlinarith only [hSmall]
        _ = _ := by ring
    have hAdd : rowNorm ((A * (U * H - Ustar)) m) ≤ gap / 4 * t + b := by
      rw [hSplit m, Matrix.mul_add]
      exact (hRowAdd _ _).trans (add_le_add_left ((hDiffRow m).trans
        (mul_le_mul_of_nonneg_right hcoef ht)) _)
    have ht1 : t ≤ (2 / gap) * (a + (gap / 4 * t + b)) :=
      (hAl m).trans (mul_le_mul_of_nonneg_left (add_le_add_right hAdd _) (by positivity))
    have ht2 : t * gap ≤ 2 * (a + (gap / 4 * t + b)) := by
      apply (le_div_iff₀ hGap).1
      convert ht1 using 1 <;> ring
    change t ≤ (4 / gap) * (a + b)
    rw [show (4 / gap) * (a + b) = (4 * (a + b)) / gap by ring, le_div_iff₀ hGap]
    linarith only [ht2]
  have hVrow (m : Fin n) : twoToInf (V m) ≤ 4 * kappa * twoToInf (U * H) + twoToInf Ustar := by
    have he : V m = (Pm m - P) * Ustar + U * H + (-Ustar) := by
      have hNeg : (Pm m - P) * Ustar = -(U * H - UWithout m * HWithout m) := by
        rw [hAlign m, Matrix.sub_mul, Matrix.sub_mul, neg_sub]
      rw [hNeg]
      dsimp only [V]
      abel
    have hn : ‖Pm m - P‖ = ‖P - Pm m‖ := by rw [← norm_neg (Pm m - P), neg_sub]
    apply ciSup_le
    intro i
    rw [he]
    have hi : rowNorm ((-Ustar) i) = rowNorm (Ustar i) := by
      rw [hRowLp, hRowLp]
      change ‖-((EuclideanSpace.equiv (Fin r) ℝ).symm (Ustar i))‖ = _
      rw [norm_neg]
    have hmain : rowNorm (((Pm m - P) * Ustar) i) ≤ 3 * kappa * twoToInf (U * H) := by
      calc
        _ ≤ ‖(Pm m - P) * Ustar‖ := hRowOp _ _
        _ ≤ ‖Pm m - P‖ := hContract _
        _ ≤ 3 * kappa * rowNorm ((U * H) m) := hn.le.trans (hProj m)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hRowMax _ _) (by linarith only [hkOne])
    calc
      _ ≤ rowNorm (((Pm m - P) * Ustar + U * H) i) + rowNorm ((-Ustar) i) := hRowAdd _ _
      _ ≤ (rowNorm (((Pm m - P) * Ustar) i) + rowNorm ((U * H) i)) + rowNorm (Ustar i) := by
        rw [hi]; exact add_le_add_left (hRowAdd _ _) _
      _ ≤ (3 * kappa * twoToInf (U * H) + twoToInf (U * H)) + twoToInf Ustar :=
        add_le_add (add_le_add hmain (hRowMax _ _)) (hRowMax _ _)
      _ ≤ _ := by
        have hnn := (hRowNonneg ((U * H) i)).trans (hRowMax _ i)
        nlinarith only [mul_nonneg (sub_nonneg.2 hkOne) hnn]
  refine ⟨fun m => ⟨hProj m, hDiffRow m, hAlignedBound m⟩, ?_, ciSup_le hVrow⟩
  apply ciSup_le
  intro m
  let Am := zeroRowCol A m
  let F := Am - Astar
  have hF : ‖F‖ ≤ 5 * gamma * gap := by
    have he : F = -(A - Am) + (A - Astar) := by dsimp only [F]; abel
    calc
      _ ≤ ‖A - Am‖ + ‖A - Astar‖ := by
        rw [he, ← norm_neg (A - Am)]
        exact norm_add_le _ _
      _ ≤ _ := by linarith only [hDel m, hSpectral]
  let f := ‖F‖ / gap
  have hf : f ≤ 5 * gamma := (div_le_iff₀ hGap).2 hF
  have hfOne : f ≤ 1 := by linarith only [hf, hGammaSmall]
  have hfPos : 0 < 1 - f := by linarith only [hf, hGammaSmall]
  have hext := PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported.paper_158000960e604483908feb67dc2053ab
    n r s hr hs Am Astar (lamWithout m) lamStar (QWithout m) Qstar
    (hEigWithout m) hEigStar hGap
  let Pstar := Ustar * Ustarᵀ
  have hpop : (1 - f) * gap * ‖Pm m - Pstar‖ ≤ ‖F * Ustar‖ := by
    exact (hext.2.1 hfOne).2.1
  have hVeq : V m = (Pm m - Pstar) * Ustar := by
    change UWithout m * ((UWithout m)ᵀ * Ustar) - Ustar = _
    rw [Matrix.sub_mul]
    simp only [Pm, Pstar, Matrix.mul_assoc, hStarOrtho, Matrix.mul_one]
  have hdenPos : 0 < (1 - f) * gap := mul_pos hfPos hGap
  have hb : ‖Pm m - Pstar‖ ≤ 6 * gamma := by
    have hFop : ‖F * Ustar‖ ≤ 5 * gamma * gap := (hContract F).trans hF
    have hc : (5 : ℝ) * gamma ≤ (6 * gamma) * (1 - f) := by
      have haux : f ≤ 1 / 6 := by linarith only [hf, hGammaSmall]
      nlinarith only [mul_nonneg (sub_nonneg.2 haux) hGamma]
    apply (le_of_mul_le_mul_left _ hdenPos)
    calc
      _ ≤ 5 * gamma * gap := hpop.trans hFop
      _ ≤ ((6 * gamma) * (1 - f)) * gap := mul_le_mul_of_nonneg_right hc hGap.le
      _ = _ := by ring
  rw [hVeq]
  exact (hContract _).trans hb
  /- @proof-region region.root.126efd3f7062 end -/

end Statlib.Imported

