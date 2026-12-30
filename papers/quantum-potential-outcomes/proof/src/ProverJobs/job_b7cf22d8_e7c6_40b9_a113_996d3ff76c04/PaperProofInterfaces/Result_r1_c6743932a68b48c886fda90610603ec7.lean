import Lean
import ProverJobs.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.ExternalNodes.Node_6515c10a3b2a6920f75d
import ProverJobs.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Vocabulary
import ProverJobs.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.ProvedNodes
import ProverJobs.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Base

namespace PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DualRepresentations then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DualRepresentations))
open _root_.PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Statlib.Imported.DualRepresentations

theorem Dual_representations {d m : ℕ} {Treatment Setting : Type*}
    (arms : Set (Treatment × Setting)) (s : Treatment) (outcomes : Setting → ℕ)
    (M : (r : Setting) → Fin (outcomes r) → SquareMatrix d)
    (hPOVM : ∀ (r : Setting), (s, r) ∈ arms →
      (∀ (y : Fin (outcomes r)), (M r y).PosSemidef) ∧
        (∑ y : Fin (outcomes r), M r y) = (1 : SquareMatrix d))
    (E : Fin m → SquareMatrix d)
    (rOf : Fin m → Setting) (yOf : (j : Fin m) → Fin (outcomes (rOf j)))
    (hObserved : ∀ (j : Fin m), (s, rOf j) ∈ arms ∧ E j = M (rOf j) (yOf j))
    (hIndependent : LinearIndependent ℝ (Fin.cases (1 : SquareMatrix d) E))
    (hSpan : Submodule.span ℝ (Set.range (Fin.cases (1 : SquareMatrix d) E)) =
      Submodule.span ℝ {A : SquareMatrix d | ∃ (r : Setting) (y : Fin (outcomes r)),
        (s, r) ∈ arms ∧ A = M r y})
    (F : SquareMatrix d) (hF : F.IsHermitian)
    (p : Fin m → ℝ) (hp : p ∈ measurementMap E '' densityMatrices d) :
    IsGLB (upperDualValues E F p) (upperEndpoint E F p) ∧
    IsLUB (lowerDualValues E F p) (lowerEndpoint E F p) ∧
    IsGreatest (primalValues E F p) (upperEndpoint E F p) ∧
    IsLeast (primalValues E F p) (lowerEndpoint E F p)
:= by
  /- @proof-region region.root.5674e96a5688 begin -/
  classical
  have hE (j : Fin m) : (E j).IsHermitian := by
    rw [(hObserved j).2]
    exact ((hPOVM _ (hObserved j).1).1 _).isHermitian
  have hcont (G : SquareMatrix d) : Continuous (tracePairing G) := by
    unfold tracePairing Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply]
    fun_prop
  have hc : IsCompact (compatibleStates E p) :=
    (density_matrices_compact_116eb3a9 d).inter_right
      (isClosed_singleton.preimage (continuous_pi fun j => hcont (E j)))
  have hn : (compatibleStates E p).Nonempty := by
    obtain ⟨X, hX, hXp⟩ := hp
    exact ⟨X, hX, hXp⟩
  have hmax (G : SquareMatrix d) : IsGreatest (primalValues E G p) (upperEndpoint E G p) :=
    (hc.image (hcont G)).isGreatest_sSup (hn.image _)
  have hmin : IsLeast (primalValues E F p) (lowerEndpoint E F p) :=
    (hc.image (hcont F)).isLeast_sInf (hn.image _)
  have hu (G : SquareMatrix d) (hG : G.IsHermitian) :
      IsGLB (upperDualValues E G p) (upperEndpoint E G p) := by
    let A : Fin (m + 1) → SquareMatrix d := Fin.cases 1 E
    let b : Fin (m + 1) → ℝ := Fin.cases 1 p
    let B : SquareMatrix (m + 1) := Matrix.diagonal (fun i => (b i : ℂ))
    let phi : SquareMatrix d →ₗ[ℂ] SquareMatrix (m + 1) :=
      { toFun := fun X => Matrix.diagonal (fun i => Matrix.trace (A i * X))
        map_add' := by
          intro X Y
          ext i j
          by_cases hij : i = j
          · subst j; simp [Matrix.mul_add, Matrix.trace_add]
          · simp [Matrix.diagonal, hij]
        map_smul' := by
          intro c X
          ext i j
          by_cases hij : i = j
          · subst j; simp [Matrix.trace_smul]
          · simp [Matrix.diagonal, hij] }
    let adj : SquareMatrix (m + 1) →ₗ[ℂ] SquareMatrix d :=
      { toFun := fun Y => ∑ i, Y i i • A i
        map_add' := by
          intro X Y
          change (∑ i, (X i i + Y i i) • A i) = _
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := by
          intro c Y
          change (∑ i, (c * Y i i) • A i) = _
          simp [mul_smul, Finset.smul_sum] }
    have hA (i : Fin (m + 1)) : (A i).IsHermitian := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Matrix.isHermitian_one
      · exact hE j
    have htr (X : SquareMatrix d) (hX : X.IsHermitian) (i : Fin (m + 1)) :
        ((Matrix.trace (A i * X)).re : ℂ) = Matrix.trace (A i * X) := by
      apply Complex.conj_eq_iff_re.mp
      change star (Matrix.trace (A i * X)) = _
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX, hA i,
        Matrix.trace_mul_comm]
    have hdiag (v : Fin (m + 1) → ℝ) :
        (Matrix.diagonal (fun i => (v i : ℂ))).IsHermitian := by
      change (Matrix.diagonal (fun i => (v i : ℂ))).conjTranspose = _
      ext i j
      by_cases hij : i = j
      · subst j; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal, hij, Ne.symm hij]
    have hPhi (X : SquareMatrix d) (hX : X.IsHermitian) : (phi X).IsHermitian := by
      change (Matrix.diagonal (fun i => Matrix.trace (A i * X))).IsHermitian
      simpa only [htr X hX] using hdiag (fun i => (Matrix.trace (A i * X)).re)
    have hB : B.IsHermitian := hdiag b
    have hAdj (X : SquareMatrix d) (Y : SquareMatrix (m + 1)) :
        Matrix.trace ((phi X).conjTranspose * Y) = Matrix.trace (X.conjTranspose * adj Y) := by
      change Matrix.trace ((Matrix.diagonal (fun i => Matrix.trace (A i * X))).conjTranspose * Y) =
        Matrix.trace (X.conjTranspose * ∑ i, Y i i • A i)
      rw [Matrix.diagonal_conjTranspose, Matrix.mul_sum, Matrix.trace_sum]
      unfold Matrix.trace at ⊢
      simp only [Matrix.diag, Matrix.diagonal_mul, Matrix.mul_smul]
      apply Finset.sum_congr rfl
      intro i hi
      change star (Matrix.trace (A i * X)) * Y i i = Matrix.trace (Y i i • (X.conjTranspose * A i))
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (hA i).eq, Matrix.trace_smul]
      exact mul_comm _ _
    have hprimal : {X : SquareMatrix d | X.PosSemidef ∧ phi X = B} = compatibleStates E p := by
      ext X
      change (X.PosSemidef ∧ phi X = B) ↔
        (X.PosSemidef ∧ X.trace = 1) ∧ measurementMap E X = p
      constructor
      · rintro ⟨hX, hEq⟩
        have ht (i : Fin (m + 1)) : Matrix.trace (A i * X) = (b i : ℂ) := by
          have hh := congrArg (fun N : SquareMatrix (m + 1) => N i i) hEq
          simpa [phi, B] using hh
        refine ⟨⟨hX, ?_⟩, funext fun j => ?_⟩
        · simpa [A, b, Fin.cases_zero] using ht 0
        · simpa [A, b, measurementMap, tracePairing, Fin.cases_succ] using
            congrArg Complex.re (ht j.succ)
      · rintro ⟨⟨hX, ht⟩, hm⟩
        refine ⟨hX, ?_⟩
        have huv (i : Fin (m + 1)) : Matrix.trace (A i * X) = (b i : ℂ) := by
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [A, b, Fin.cases_zero, ht]
          · rw [← htr X hX.isHermitian j.succ]
            exact congrArg Complex.ofReal (congrFun hm j)
        change Matrix.diagonal (fun i => Matrix.trace (A i * X)) = Matrix.diagonal (fun i => (b i : ℂ))
        rw [funext huv]
    have hreal (t : ℝ) (X : SquareMatrix d) : (t : ℂ) • X = t • X := by
      ext i j
      change (t : ℂ) • X i j = t • X i j
      exact Complex.real_smul.symm
    have hda (Y : SquareMatrix (m + 1)) (hY : Y.IsHermitian) :
        adj Y = dualOperator E (Y 0 0).re (fun j => (Y j.succ j.succ).re) := by
      change (∑ i, Y i i • A i) = _
      have hh (i : Fin (m + 1)) : ((Y i i).re : ℂ) = Y i i :=
        Complex.conj_eq_iff_re.mp (hY.apply i i)
      calc
        (∑ i, Y i i • A i) = ∑ i, (Y i i).re • A i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← hreal, hh i]
        _ = _ := by simp only [Fin.sum_univ_succ, A, Fin.cases_zero, Fin.cases_succ, dualOperator]
    have hdo (Y : SquareMatrix (m + 1)) :
        tracePairing B Y = dualObjective p (Y 0 0).re (fun j => (Y j.succ j.succ).re) := by
      simp only [tracePairing, B, Matrix.trace, Matrix.diag, Matrix.diagonal_mul,
        Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
        Fin.sum_univ_succ, b, Fin.cases_zero, Fin.cases_succ, one_mul, dualObjective,
        Complex.add_re, mul_comm]
    have hw (ν : ℝ) (lam : Fin m → ℝ) :
        ∃ Y : SquareMatrix (m + 1), Y.IsHermitian ∧ adj Y = dualOperator E ν lam ∧
          tracePairing B Y = dualObjective p ν lam := by
      let v : Fin (m + 1) → ℝ := Fin.cases ν lam
      let Y : SquareMatrix (m + 1) := Matrix.diagonal (fun i => (v i : ℂ))
      have hY : Y.IsHermitian := hdiag v
      refine ⟨Y, hY, ?_, ?_⟩
      · rw [hda Y hY]
        simp [Y, v, Fin.cases_zero, Fin.cases_succ]
      · rw [hdo Y]
        simp [Y, v, Fin.cases_zero, Fin.cases_succ]
    have hdual : (tracePairing B '' {Y : SquareMatrix (m + 1) | Y.IsHermitian ∧ (adj Y - G).PosSemidef}) =
        upperDualValues E G p := by
      ext v
      constructor
      · rintro ⟨Y, ⟨hY, hs⟩, rfl⟩
        rw [hda Y hY] at hs
        exact ⟨_, _, hs, hdo Y⟩
      · rintro ⟨ν, lam, hs, rfl⟩
        obtain ⟨Y, hY, hYa, hYo⟩ := hw ν lam
        exact ⟨Y, ⟨hY, by rwa [hYa]⟩, hYo⟩
    have hStrict : ∃ Y : SquareMatrix (m + 1), Y.IsHermitian ∧ (adj Y - G).PosDef := by
      let ν : ℝ := 1 + ∑ i, |hG.eigenvalues i|
      have hν (i : Fin d) : hG.eigenvalues i < ν := by
        have hi : |hG.eigenvalues i| ≤ ∑ j, |hG.eigenvalues j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (hG.eigenvalues j)) (Finset.mem_univ i)
        have hj := le_abs_self (hG.eigenvalues i)
        dsimp [ν]
        linarith
      let U := hG.eigenvectorUnitary
      let D : SquareMatrix d := Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ))
      let C := Unitary.conjStarAlgAut ℂ (SquareMatrix d) U
      have hG' : G = C D := hG.spectral_theorem
      have hD : ((ν : ℂ) • (1 : SquareMatrix d) - D).PosDef := by
        rw [← Matrix.diagonal_one (n := Fin d) (α := ℂ), ← Matrix.diagonal_smul]
        have hconst : (ν : ℂ) • (fun _ : Fin d => (1 : ℂ)) = fun _ => (ν : ℂ) := by
          funext i
          change (ν : ℂ) * 1 = (ν : ℂ)
          exact mul_one _
        rw [hconst, show D = _ from rfl, Matrix.diagonal_sub]
        apply Matrix.posDef_diagonal_iff.mpr
        intro i
        rw [← Complex.ofReal_sub]
        exact RCLike.ofReal_pos.mpr (sub_pos.mpr (hν i))
      have hUinv : (U : SquareMatrix d) * star (U : SquareMatrix d) = 1 :=
        congrArg Subtype.val (Unitary.mul_star_self U)
      have hinj : Function.Injective (fun v => Matrix.vecMul v (U : SquareMatrix d)) := by
        intro v w hvw
        have hh := congrArg (fun x => Matrix.vecMul x (star (U : SquareMatrix d))) hvw
        simpa only [Matrix.vecMul_vecMul, hUinv, Matrix.vecMul_one] using hh
      have hpos : (C ((ν : ℂ) • 1 - D)).PosDef := by
        change (((Unitary.conjStarAlgAut ℂ (SquareMatrix d)) U) ((ν : ℂ) • 1 - D)).PosDef
        rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
        exact hD.mul_mul_conjTranspose_same hinj
      have hshift : (ν • (1 : SquareMatrix d) - G).PosDef := by
        rw [← hreal, hG']
        simpa only [map_sub, map_smul, map_one] using hpos
      obtain ⟨Y, hY, ha, _⟩ := hw ν (fun _ => 0)
      exact ⟨Y, hY, by simpa [ha, dualOperator] using hshift⟩
    have hpimage : (fun X : SquareMatrix d => (tracePairing G X : EReal)) ''
        {X : SquareMatrix d | X.PosSemidef ∧ phi X = B} =
        (fun t : ℝ => (t : EReal)) '' primalValues E G p := by
      rw [hprimal, primalValues, Set.image_image]
    have halpha : sSup ((fun X : SquareMatrix d => (tracePairing G X : EReal)) ''
        {X : SquareMatrix d | X.PosSemidef ∧ phi X = B}) = (upperEndpoint E G p : EReal) := by
      rw [hpimage]
      apply IsLUB.sSup_eq
      apply IsGreatest.isLUB
      obtain ⟨hm, hb⟩ := hmax G
      refine ⟨⟨_, hm, rfl⟩, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hb hv)
    have hFinite :
        let alpha : EReal := sSup ((fun X : SquareMatrix d => (tracePairing G X : EReal)) ''
          {X : SquareMatrix d | X.PosSemidef ∧ phi X = B})
        alpha ≠ ⊥ ∧ alpha ≠ ⊤ := by
      dsimp only
      rw [halpha]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
    obtain ⟨heq, _⟩ := ext_slater_s_theorem_for_semidefinite_programs_6515c10a
      phi hPhi adj hAdj G B hG hB hFinite hStrict
    rw [halpha, ← Set.image_image (fun t : ℝ => (t : EReal)) (tracePairing B), hdual] at heq
    have he : IsGLB ((fun t : ℝ => (t : EReal)) '' upperDualValues E G p)
        (upperEndpoint E G p : EReal) := by
      rw [heq]
      exact isGLB_sInf _
    constructor
    · intro v hv
      exact EReal.coe_le_coe_iff.mp (he.1 (Set.mem_image_of_mem _ hv))
    · intro v hv
      apply EReal.coe_le_coe_iff.mp
      apply he.2
      rintro _ ⟨t, ht, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hv ht)
  have hneg (X : SquareMatrix d) : tracePairing (-F) X = -tracePairing F X := by
    simp [tracePairing, Matrix.trace_neg]
  have hnegu : IsLeast (primalValues E F p) (-upperEndpoint E (-F) p) := by
    obtain ⟨⟨X, hX, hval⟩, hbd⟩ := hmax (-F)
    refine ⟨⟨X, hX, by rw [← hval, hneg, neg_neg]⟩, ?_⟩
    rintro v ⟨Y, hY, rfl⟩
    have h := hbd (show tracePairing (-F) Y ∈ primalValues E (-F) p from ⟨Y, hY, rfl⟩)
    rw [hneg] at h
    linarith
  have hdneg (ν : ℝ) (lam : Fin m → ℝ) :
      dualOperator E (-ν) (fun j => -lam j) = -dualOperator E ν lam := by
    simp [dualOperator, neg_smul, Finset.sum_neg_distrib, add_comm]
  have hvneg (ν : ℝ) (lam : Fin m → ℝ) :
      dualObjective p (-ν) (fun j => -lam j) = -dualObjective p ν lam := by
    simp [dualObjective, neg_mul, Finset.sum_neg_distrib, add_comm]
  have hdualneg (v : ℝ) : v ∈ lowerDualValues E F p ↔ -v ∈ upperDualValues E (-F) p := by
    constructor
    · rintro ⟨ν, lam, hs, rfl⟩
      refine ⟨-ν, fun j => -lam j, ?_, (hvneg ν lam).symm⟩
      simpa [hdneg, sub_eq_add_neg, add_comm] using hs
    · rintro ⟨ν, lam, hs, hv⟩
      refine ⟨-ν, fun j => -lam j, ?_, ?_⟩
      · simpa [hdneg, sub_eq_add_neg, add_comm] using hs
      · rw [hvneg, ← hv, neg_neg]
  refine ⟨hu F hF, ?_, hmax F, hmin⟩
  rw [hmin.unique hnegu]
  obtain ⟨hlb, hglb⟩ := hu (-F) hF.neg
  constructor
  · intro v hv
    have h := hlb ((hdualneg v).mp hv)
    change upperEndpoint E (-F) p ≤ -v at h
    linarith
  · intro b hb
    have h := hglb (show -b ∈ lowerBounds (upperDualValues E (-F) p) by
      intro v hv
      have hh := hb ((hdualneg (-v)).mpr (by simpa using hv))
      change -v ≤ b at hh
      linarith)
    change -b ≤ upperEndpoint E (-F) p at h
    change -upperEndpoint E (-F) p ≤ b
    linarith
  /- @proof-region region.root.5674e96a5688 end -/

end Statlib.Imported

