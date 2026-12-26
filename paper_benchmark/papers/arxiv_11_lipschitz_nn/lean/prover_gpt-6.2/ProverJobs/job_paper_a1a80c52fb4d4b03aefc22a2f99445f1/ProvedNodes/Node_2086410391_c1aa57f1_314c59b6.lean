import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_1582316309_8de858a7_28363092

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem weighted_affine_product_lanes_c1aa57f1 : ∀ (d p n : ℕ) (hd : 0 < d) (hp : 0 < p) (hn : 0 < n)
    (N : ReLUNet d n) (G δ : ℝ) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hNwidth : ∀ k : Fin (n + 2), N.p k.val ≤ 10 * d)
    (hNssnp : N.ssnp ≤ G)
    (hNapprox : ∀ y : UnitCube d,
      |N.eval (fun i => (y i : ℝ)) - (∏ i : Fin d, (y i : ℝ))| ≤ δ)
    (f : Fin (2 ^ d) → Fin d → Fin p)
    (a c : Fin (2 ^ d) → Fin d → ℝ) (w : Fin (2 ^ d) → ℝ)
    (E U : ℝ) (hE : 0 < E) (hU : 0 ≤ U)
    (hw : ∀ j : Fin (2 ^ d), |w j| ≤ E)
    (ha : ∀ (j : Fin (2 ^ d)) (i : Fin d), E * |a j i| ≤ U),
    let S : ℕ := 2 ^ d
    let u : (Fin p → ℝ) → Fin S → Fin d → ℝ :=
      fun z j i => a j i * z (f j i) + c j i
    ∃ P : ReLUNet p n,
      (∀ k : Fin (n + 2), P.p k.val ≤ max p (10 * d * S)) ∧
      P.ssnp ≤ (d : ℝ) * (S : ℝ) * (S : ℝ) * U * G ∧
      ∀ z : Fin p → ℝ,
        (∀ (j : Fin S) (i : Fin d), u z j i ∈ Set.Icc (0 : ℝ) 1) →
        |P.eval z - (∑ j : Fin S, w j * (∏ i : Fin d, u z j i))| ≤ (S : ℝ) * E * δ := by
  /- @proof-region region.target-node.session.f6656fd7b982ba85 begin -/
  classical
  intro d p n hd hp hn N G δ hG hδ hNwidth hNssnp hNapprox f a c w E U hE hU hw ha S u
  let V : VectorReLUNet d 1 n := ⟨N.p, N.inputWidth, N.outputWidth,
    N.positiveWidth, N.weight, N.bias⟩
  have scalarEval {b l : ℕ} (M : ReLUNet b l) (x : Fin b → ℝ) :
      (VectorReLUNet.mk M.p M.inputWidth M.outputWidth M.positiveWidth M.weight M.bias).eval x 0 = M.eval x := by
    let T : VectorReLUNet b 1 l := ⟨M.p, M.inputWidth, M.outputWidth,
      M.positiveWidth, M.weight, M.bias⟩
    have h (k : ℕ) (hk : k ≤ l) : T.hiddenEval x k hk = M.hiddenEval x k hk := by
      induction k with
      | zero => rw [VectorReLUNet.hiddenEval, ReLUNet.hiddenEval]
      | succ k ih =>
        rw [VectorReLUNet.hiddenEval, ReLUNet.hiddenEval, ih]
        rfl
    change T.eval x 0 = M.eval x
    rw [VectorReLUNet.eval, ReLUNet.eval, h]
    rfl
  have hVwidth : V.width ≤ 10 * d := by
    unfold VectorReLUNet.width
    apply Finset.sup_le
    intro k _
    exact hNwidth k
  obtain ⟨R, hReval, hRwidth, hRlayer⟩ := split_representation_operations_8de858a7.2.1
    S n (by dsimp [S]; positivity) (fun _ => d) (fun _ => 1) (fun _ => V)
  have hRwidth' : R.width ≤ 10 * d * S := by
    apply hRwidth.trans
    calc
      (∑ _ : Fin S, V.width) ≤ ∑ _ : Fin S, (10 * d) := by
        exact Finset.sum_le_sum (fun _ _ => hVwidth)
      _ = _ := by simp [Nat.mul_comm]
  have layer_nonneg {b q l : ℕ} (M : VectorReLUNet b q l) (k : Fin (l + 1)) :
      0 ≤ M.layerSSNP k := by
    apply Real.sSup_nonneg
    rintro x ⟨I, J, _, _, rfl⟩
    unfold VectorReLUNet.submatrixNorm
    split <;> positivity
  have scalarLayer {b l : ℕ} (M : ReLUNet b l) (k : Fin (l + 1)) :
      (VectorReLUNet.mk M.p M.inputWidth M.outputWidth M.positiveWidth M.weight M.bias).layerSSNP k = M.layerSSNP k := by
    let T : VectorReLUNet b 1 l := ⟨M.p, M.inputWidth, M.outputWidth,
      M.positiveWidth, M.weight, M.bias⟩
    have hadm (r : ℕ) (I : Finset (Fin (M.p r))) : T.admissible r I = M.admissible r I := by
      cases r with
      | zero => rw [VectorReLUNet.admissible, ReLUNet.admissible]
      | succ r => rw [VectorReLUNet.admissible, ReLUNet.admissible]
    change T.layerSSNP k = M.layerSSNP k
    unfold VectorReLUNet.layerSSNP ReLUNet.layerSSNP
    simp only [hadm]
    rfl
  have hRssnp : R.ssnp ≤ G := by
    refine le_trans ?_ hNssnp
    unfold VectorReLUNet.ssnp ReLUNet.ssnp
    apply Finset.prod_le_prod (fun k _ => layer_nonneg R k)
    intro k _
    apply (hRlayer k).trans
    refine Finset.sup'_le _ _ (fun j _ => ?_)
    exact le_of_eq (scalarLayer N k)
  have ssnp_nonneg {b q l : ℕ} (M : VectorReLUNet b q l) : 0 ≤ M.ssnp := by
    exact Finset.prod_nonneg (fun k _ => layer_nonneg M k)
  have matrix_bound {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ ≤
        ∑ i, ∑ j, |A i j| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    let v : ι → κ → EuclideanSpace ℝ ι :=
      fun i j => EuclideanSpace.single i (A i j * x.ofLp j)
    have heq : Matrix.toEuclideanLin A x = ∑ i, ∑ j, v i j := by
      apply PiLp.ext
      intro i
      rw [Matrix.ofLp_toEuclideanLin_apply, WithLp.ofLp_sum]
      change (∑ j, A i j * x.ofLp j) = (∑ r, fun t => (∑ j, v r j).ofLp t) i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp [v, EuclideanSpace.single_apply]
      · intro r _ hri
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp [v, EuclideanSpace.single_apply, Ne.symm hri]
      · simp
    change ‖Matrix.toEuclideanLin A x‖ ≤ _
    rw [heq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    simp only [v, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg _)
  let aff {b q : ℕ} (hb : 0 < b) (hq : 0 < q) (A : Matrix (Fin q) (Fin b) ℝ)
      (B : Fin q → ℝ) : VectorReLUNet b q 0 := {
    p := fun k => if k = 0 then b else q
    inputWidth := by simp
    outputWidth := by simp
    positiveWidth := by intro k; split <;> assumption
    weight := fun k => by
      have hk : k = 0 := by apply Fin.ext; have := k.isLt; omega
      subst k
      exact A
    bias := fun k => by
      have hk : k = 0 := by apply Fin.ext; have := k.isLt; omega
      subst k
      exact B }
  have affEval {b q : ℕ} (hb : 0 < b) (hq : 0 < q) (A : Matrix (Fin q) (Fin b) ℝ)
      (B : Fin q → ℝ) (z : Fin b → ℝ) (i : Fin q) :
      (aff hb hq A B).eval z i = (∑ j, A i j * z j) + B i := by
    rw [VectorReLUNet.eval, VectorReLUNet.hiddenEval]
    rfl
  have affWidth {b q : ℕ} (hb : 0 < b) (hq : 0 < q) (A : Matrix (Fin q) (Fin b) ℝ)
      (B : Fin q → ℝ) : (aff hb hq A B).width ≤ max b q := by
    unfold VectorReLUNet.width
    apply Finset.sup_le
    intro k _
    change (if k.val = 0 then b else q) ≤ max b q
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  have affBound {b q : ℕ} (hb : 0 < b) (hq : 0 < q) (A : Matrix (Fin q) (Fin b) ℝ)
      (B : Fin q → ℝ) : (aff hb hq A B).ssnp ≤ ∑ i, ∑ j, |A i j| := by
    let M := aff hb hq A B
    change M.ssnp ≤ _
    unfold VectorReLUNet.ssnp
    rw [Fin.prod_univ_one]
    unfold VectorReLUNet.layerSSNP
    have hout (I : Finset (Fin q)) : M.admissible 1 I ↔ I = Finset.univ := by
      rw [VectorReLUNet.admissible]
      simp
    have hin (J : Finset (Fin b)) : M.admissible 0 J ↔ J = Finset.univ := by
      rw [VectorReLUNet.admissible]
    apply csSup_le
    · exact ⟨M.submatrixNorm 0 Finset.univ Finset.univ,
        Finset.univ, Finset.univ, (hout _).mpr rfl, (hin _).mpr rfl, rfl⟩
    · rintro x ⟨I, J, hI, hJ, rfl⟩
      have eI := (hout I).mp hI
      have eJ := (hin J).mp hJ
      subst I
      subst J
      unfold VectorReLUNet.submatrixNorm
      split
      · positivity
      · refine (matrix_bound _).trans ?_
        change (∑ i : {i : Fin q // i ∈ (Finset.univ : Finset (Fin q))},
          ∑ j : {j : Fin b // j ∈ (Finset.univ : Finset (Fin b))}, |A i.val j.val|) ≤ _
        have hrow (i : Fin q) := Finset.sum_subtype
          (F := inferInstanceAs (Fintype {j : Fin b // j ∈ (Finset.univ : Finset (Fin b))}))
          (Finset.univ : Finset (Fin b))
          (fun j => (Iff.rfl : j ∈ (Finset.univ : Finset (Fin b)) ↔ j ∈ (Finset.univ : Finset (Fin b))))
          (fun j => |A i j|)
        simp only [← hrow]
        exact le_of_eq (Finset.sum_subtype
          (F := inferInstanceAs (Fintype {i : Fin q // i ∈ (Finset.univ : Finset (Fin q))}))
          (Finset.univ : Finset (Fin q))
          (fun i => (Iff.rfl : i ∈ (Finset.univ : Finset (Fin q)) ↔ i ∈ (Finset.univ : Finset (Fin q))))
          (fun i => ∑ j, |A i j|)).symm
  let D : ℕ := ∑ _ : Fin S, d
  let Q : ℕ := ∑ _ : Fin S, 1
  have hS : 0 < S := by dsimp [S]; positivity
  have hD : D = S * d := by simp [D]
  have hQ : Q = S := by simp [Q]
  have hDpos : 0 < D := by rw [hD]; positivity
  have hQpos : 0 < Q := by rwa [hQ]
  let eIn : (Σ _ : Fin S, Fin d) ≃ Fin D := finSigmaFinEquiv
  let eOut : Fin S ≃ Fin Q := {
    toFun := fun j => finSigmaFinEquiv (n := fun _ : Fin S => 1) ⟨j, 0⟩
    invFun := fun k => (finSigmaFinEquiv (n := fun _ : Fin S => 1)).symm k |>.1
    left_inv := by intro j; simp
    right_inv := by
      intro k
      let e := finSigmaFinEquiv (n := fun _ : Fin S => 1)
      change e ⟨(e.symm k).1, 0⟩ = k
      have he : (⟨(e.symm k).1, 0⟩ : Σ _ : Fin S, Fin 1) = e.symm k := by
        obtain ⟨j, i⟩ := e.symm k
        have hi : i = 0 := by apply Fin.ext; have := i.isLt; omega
        subst i
        rfl
      rw [he, e.apply_symm_apply] }
  let A : Matrix (Fin D) (Fin p) ℝ := fun r t =>
    let ji := eIn.symm r
    if t = f ji.1 ji.2 then a ji.1 ji.2 else 0
  let B : Fin D → ℝ := fun r => c (eIn.symm r).1 (eIn.symm r).2
  let I := aff hp hDpos A B
  let C : Matrix (Fin 1) (Fin Q) ℝ := fun _ r => w (eOut.symm r)
  let O := aff hQpos (by decide : 0 < 1) C (fun _ => 0)
  have hIeval (z : Fin p → ℝ) (j : Fin S) (i : Fin d) : I.eval z (eIn ⟨j, i⟩) = u z j i := by
    rw [affEval hp hDpos A B]
    simp only [A, B, eIn.symm_apply_apply]
    rw [Finset.sum_eq_single (f j i)]
    · simp [u]
    · intro b _ hb
      simp [hb]
    · simp
  have hOeval (z : Fin Q → ℝ) : O.eval z 0 = ∑ j : Fin S, w j * z (eOut j) := by
    rw [affEval hQpos (by decide : 0 < 1) C (fun _ => 0)]
    simp only [C, add_zero]
    simpa only [eOut.symm_apply_apply] using
      (eOut.sum_comp (fun r => w (eOut.symm r) * z r)).symm
  have hIw : I.width ≤ max p (10 * d * S) := by
    refine (affWidth hp hDpos A B).trans (max_le_max le_rfl ?_)
    rw [hD, Nat.mul_comm S d, Nat.mul_assoc]
    simpa only [one_mul] using Nat.mul_le_mul_right (d * S) (by decide : 1 ≤ 10)
  have hOw : O.width ≤ max p (10 * d * S) := by
    refine (affWidth hQpos (by decide : 0 < 1) C (fun _ => 0)).trans ?_
    rw [hQ]
    apply max_le
    · apply le_trans _ (le_max_right _ _)
      have h : 1 ≤ 10 * d := by omega
      simpa using Nat.mul_le_mul_right S h
    · exact le_trans hp (le_max_left _ _)
  have hIbound : I.ssnp ≤ (d : ℝ) * (S : ℝ) * (U / E) := by
    refine (affBound hp hDpos A B).trans ?_
    calc
      (∑ i : Fin D, ∑ j : Fin p, |A i j|) ≤ ∑ _ : Fin D, U / E := by
        apply Finset.sum_le_sum
        intro r _
        let ji := eIn.symm r
        change (∑ t : Fin p, |if t = f ji.1 ji.2 then a ji.1 ji.2 else 0|) ≤ U / E
        rw [Finset.sum_eq_single (f ji.1 ji.2)]
        · apply (le_div_iff₀ hE).mpr
          simpa only [mul_comm] using ha ji.1 ji.2
        · intro t _ ht
          simp [ht]
        · simp
      _ = _ := by simp [hD, Nat.cast_mul, mul_comm (S : ℝ) (d : ℝ)]
  have hObound : O.ssnp ≤ (S : ℝ) * E := by
    refine (affBound hQpos (by decide : 0 < 1) C (fun _ => 0)).trans ?_
    rw [Fin.sum_univ_one]
    calc
      (∑ i : Fin Q, |C 0 i|) ≤ ∑ _ : Fin Q, E := Finset.sum_le_sum (fun i _ => hw (eOut.symm i))
      _ = _ := by simp [hQ]
  obtain ⟨T, hTeval, hTwidth, hTssnp⟩ : ∃ T : VectorReLUNet p Q n,
      T.eval = R.eval ∘ I.eval ∧ T.width ≤ max I.width R.width ∧ T.ssnp ≤ R.ssnp * I.ssnp := by
    have hv : ∀ l : ℕ, l = n → (∃ T : VectorReLUNet p Q l,
        T.eval = R.eval ∘ I.eval ∧ T.width ≤ max I.width R.width ∧ T.ssnp ≤ R.ssnp * I.ssnp) →
        ∃ T : VectorReLUNet p Q n,
        T.eval = R.eval ∘ I.eval ∧ T.width ≤ max I.width R.width ∧ T.ssnp ≤ R.ssnp * I.ssnp := by
      intro l hl H
      subst l
      exact H
    exact hv (0 + n) (Nat.zero_add n) (split_representation_operations_8de858a7.1 p D Q 0 n I R)
  obtain ⟨F, hFeval, hFwidth, hFssnp⟩ := split_representation_operations_8de858a7.1 p Q 1 n 0 T O
  let P : ReLUNet p n := ⟨F.p, F.inputWidth, F.outputWidth, F.positiveWidth, F.weight, F.bias⟩
  have hFw : F.width ≤ max p (10 * d * S) :=
    hFwidth.trans (max_le (hTwidth.trans (max_le hIw (hRwidth'.trans (le_max_right _ _)))) hOw)
  have hPnorm : P.ssnp = F.ssnp := by
    unfold ReLUNet.ssnp VectorReLUNet.ssnp
    apply Finset.prod_congr rfl
    intro k _
    exact (scalarLayer P k).symm
  have hPS (z : Fin p → ℝ) : P.eval z = ∑ j : Fin S, w j * N.eval (u z j) := by
    rw [← scalarEval P z]
    change F.eval z 0 = _
    rw [hFeval]
    change O.eval (T.eval z) 0 = _
    rw [hOeval, hTeval]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    change R.eval (I.eval z) (finSigmaFinEquiv ⟨j, (0 : Fin 1)⟩) = N.eval (u z j)
    rw [hReval]
    change V.eval (fun i => I.eval z (eIn ⟨j, i⟩)) 0 = _
    simp only [hIeval]
    exact scalarEval N _
  refine ⟨P, ?_, ?_, ?_⟩
  · intro k
    exact (Finset.le_sup (f := fun k : Fin (n + 2) => F.p k.val) (Finset.mem_univ k)).trans hFw
  · rw [hPnorm]
    have hTbound : T.ssnp ≤ G * ((d : ℝ) * (S : ℝ) * (U / E)) :=
      hTssnp.trans (mul_le_mul hRssnp hIbound (ssnp_nonneg I) hG)
    calc
      F.ssnp ≤ O.ssnp * T.ssnp := hFssnp
      _ ≤ ((S : ℝ) * E) * (G * ((d : ℝ) * (S : ℝ) * (U / E))) :=
        mul_le_mul hObound hTbound (ssnp_nonneg T) (by positivity)
      _ = _ := by
        calc
          _ = (d : ℝ) * (S : ℝ) * (S : ℝ) * ((U / E) * E) * G := by ring
          _ = _ := by rw [div_mul_cancel₀ U hE.ne']
  · intro z hz
    rw [hPS z, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j : Fin S, |w j * N.eval (u z j) - w j * (∏ i, u z j i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin S, E * δ := by
        apply Finset.sum_le_sum
        intro j _
        let y : UnitCube d := fun i => ⟨u z j i, hz j i⟩
        have hj : |N.eval (u z j) - ∏ i, u z j i| ≤ δ := hNapprox y
        rw [← mul_sub, abs_mul]
        exact mul_le_mul (hw j) hj (abs_nonneg _) hE.le
      _ = _ := by simp [mul_assoc]
  /- @proof-region region.target-node.session.f6656fd7b982ba85 end -/

end

end Statlib.Imported
