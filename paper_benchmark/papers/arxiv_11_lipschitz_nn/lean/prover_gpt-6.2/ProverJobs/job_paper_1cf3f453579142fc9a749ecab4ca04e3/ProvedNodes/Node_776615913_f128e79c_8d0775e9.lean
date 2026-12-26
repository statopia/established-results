import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Vocabulary
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem vector_relu_parallel_copies_f128e79c : ∀ (d q L t : ℕ) (ht : 0 < t) (V : VectorReLUNet d q L),
    ∃ U : VectorReLUNet (t * d) (t * q) L,
      (∀ k : Fin (L + 2), U.p k.val = t * V.p k.val) ∧
      U.ssnp ≤ V.ssnp ∧
      ∀ (x : Fin (t * d) → ℝ) (b : Fin t) (a : Fin q),
        U.eval x (finProdFinEquiv (b, a)) =
          V.eval (fun i : Fin d => x (finProdFinEquiv (b, i))) a := by
  /- @proof-region region.target-node.session.be82c4e7a4660527 begin -/
  classical
  intro d q L t ht V
  let E (s : ℕ) : Fin t × Fin s ≃ Fin (t * s) := finProdFinEquiv
  let U : VectorReLUNet (t * d) (t * q) L :=
    { p := fun k => t * V.p k
      inputWidth := congrArg (t * ·) V.inputWidth
      outputWidth := congrArg (t * ·) V.outputWidth
      positiveWidth := fun k => Nat.mul_pos ht (V.positiveWidth k)
      weight := fun k i j =>
        let r := (E (V.p (k.val + 1))).symm i
        let c := (E (V.p k.val)).symm j
        if r.1 = c.1 then V.weight k r.2 c.2 else 0
      bias := fun k i => V.bias k ((E (V.p (k.val + 1))).symm i).2 }
  have hweight (k : Fin (L + 1)) (b c : Fin t)
      (i : Fin (V.p (k.val + 1))) (j : Fin (V.p k.val)) :
      U.weight k (E _ (b, i)) (E _ (c, j)) = if b = c then V.weight k i j else 0 := by
    change (if ((E _).symm (E _ (b, i))).1 = ((E _).symm (E _ (c, j))).1 then
      V.weight k ((E _).symm (E _ (b, i))).2 ((E _).symm (E _ (c, j))).2 else 0) = _
    simp
  have hbias (k : Fin (L + 1)) (b : Fin t) (i : Fin (V.p (k.val + 1))) :
      U.bias k (E _ (b, i)) = V.bias k i := by
    change V.bias k ((E _).symm (E _ (b, i))).2 = _
    simp
  have haff (k : Fin (L + 1)) (z : Fin (U.p k.val) → ℝ) (b : Fin t)
      (i : Fin (V.p (k.val + 1))) :
      U.affine k z (E _ (b, i)) = V.affine k (fun j => z (E _ (b, j))) i := by
    unfold VectorReLUNet.affine
    rw [hbias]
    congr 1
    rw [← (E (V.p k.val)).sum_comp (fun j => U.weight k (E _ (b, i)) j * z j),
      Fintype.sum_prod_type]
    simp only [hweight]
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb
      simp [Ne.symm hcb]
    · simp
  have hcast {s s' : ℕ} (h : s = s') (b : Fin t) (i : Fin s) :
      Fin.cast (congrArg (t * ·) h) (E s (b, i)) = E s' (b, Fin.cast h i) := by
    subst s'
    rfl
  have hhidden (x : Fin (t * d) → ℝ) (b : Fin t) (k : ℕ) (hk : k ≤ L)
      (i : Fin (V.p k)) :
      U.hiddenEval x k hk (E _ (b, i)) =
        V.hiddenEval (fun j => x (E d (b, j))) k hk i := by
    induction k with
    | zero =>
        simp only [VectorReLUNet.hiddenEval]
        exact congrArg x (hcast V.inputWidth b i)
    | succ k ih =>
        simp only [VectorReLUNet.hiddenEval]
        rw [haff]
        congr 2
        funext j
        exact ih (by omega) j
  refine ⟨U, fun _ => rfl, ?_, ?_⟩
  · let cut (k : ℕ) (I : Finset (Fin (U.p k))) (b : Fin t) : Finset (Fin (V.p k)) :=
      Finset.univ.filter (fun i => E _ (b, i) ∈ I)
    have mem_cut (k : ℕ) (I : Finset (Fin (U.p k))) (b : Fin t) (i : Fin (V.p k)) :
        i ∈ cut k I b ↔ E _ (b, i) ∈ I := by
      simp [cut]
    have cut_univ (k : ℕ) (b : Fin t) : cut k Finset.univ b = Finset.univ := by
      ext i
      simp [mem_cut]
    have adm_cut (k : ℕ) (I : Finset (Fin (U.p k))) (b : Fin t)
        (hI : U.admissible k I) : V.admissible k (cut k I b) := by
      cases k with
      | zero =>
          change I = Finset.univ at hI
          subst I
          exact cut_univ 0 b
      | succ k =>
          by_cases hk : k < L
          · simp only [VectorReLUNet.admissible, dif_pos hk] at hI ⊢
            intro i j hi hj hij hop
            let l : Fin (L + 1) := ⟨k, by omega⟩
            apply hI (E _ (b, i)) (E _ (b, j)) ((mem_cut _ _ _ _).mp hi)
              ((mem_cut _ _ _ _).mp hj)
            · intro he
              exact hij (congrArg Prod.snd ((E _).injective he))
            · have hw (a : Fin (V.p k)) : V.weight l i a = -V.weight l j a :=
                congrArg (fun f => f.1 a) hop
              have hb : V.bias l i = -V.bias l j := congrArg Prod.snd hop
              congr 1
              · funext y
                obtain ⟨⟨c, a⟩, rfl⟩ := (E (V.p k)).surjective y
                change U.weight l (E _ (b, i)) (E _ (c, a)) =
                  -U.weight l (E _ (b, j)) (E _ (c, a))
                rw [hweight, hweight]
                by_cases hbc : b = c <;> simp [hbc, hw]
              · change U.bias l (E _ (b, i)) = -U.bias l (E _ (b, j))
                rw [hbias, hbias, hb]
          · simp only [VectorReLUNet.admissible, dif_neg hk] at hI ⊢
            subst I
            exact cut_univ (k + 1) b
    let values {d' q' : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1)) : Set ℝ :=
      {a | ∃ (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))),
        N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧ a = N.submatrixNorm k I J}
    have val_fin {d' q' : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1)) :
        (values N k).Finite := by
      refine (Set.finite_range (fun ij : Finset (Fin (N.p (k.val + 1))) ×
        Finset (Fin (N.p k.val)) => N.submatrixNorm k ij.1 ij.2)).subset ?_
      rintro a ⟨I, J, _, _, rfl⟩
      exact ⟨(I, J), rfl⟩
    have adm_exists {d' q' : ℕ} (N : VectorReLUNet d' q' L) (k : ℕ) :
        ∃ I, N.admissible k I := by
      cases k with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ k =>
          by_cases hk : k < L
          · refine ⟨∅, ?_⟩
            simp [VectorReLUNet.admissible, hk]
          · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hk]⟩
    have val_ne {d' q' : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1)) :
        (values N k).Nonempty := by
      obtain ⟨I, hI⟩ := adm_exists N (k.val + 1)
      obtain ⟨J, hJ⟩ := adm_exists N k.val
      exact ⟨_, I, J, hI, hJ, rfl⟩
    have layer_nonneg {d' q' : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1)) :
        0 ≤ N.layerSSNP k := by
      obtain ⟨a, ha⟩ := val_ne N k
      have hle := le_csSup (val_fin N k).bddAbove ha
      refine le_trans ?_ hle
      obtain ⟨I, J, _, _, rfl⟩ := ha
      unfold VectorReLUNet.submatrixNorm
      split <;> positivity
    unfold VectorReLUNet.ssnp
    apply Finset.prod_le_prod (fun k _ => layer_nonneg U k)
    intro k _
    apply csSup_le (val_ne U k)
    rintro a ⟨I, J, hI, hJ, rfl⟩
    have hM := layer_nonneg V k
    have hblock (b : Fin t) : V.submatrixNorm k (cut (k.val + 1) I b) (cut k.val J b) ≤
        V.layerSSNP k :=
      le_csSup (val_fin V k).bddAbove ⟨_, _, adm_cut _ _ b hI, adm_cut _ _ b hJ, rfl⟩
    let pick (l : ℕ) (K : Finset (Fin (U.p l))) (b : Fin t)
        (i : {i : Fin (V.p l) // i ∈ cut l K b}) : {i : Fin (U.p l) // i ∈ K} :=
      ⟨E _ (b, i.val), (mem_cut _ _ _ _).mp i.property⟩
    let parts (l : ℕ) (K : Finset (Fin (U.p l))) :
        (Σ b : Fin t, {i : Fin (V.p l) // i ∈ cut l K b}) ≃ {i : Fin (U.p l) // i ∈ K} :=
      Equiv.ofBijective (fun p => pick l K p.1 p.2) (by
        constructor
        · rintro ⟨b, i, hi⟩ ⟨c, j, hj⟩ h
          have he : (b, i) = (c, j) := (E (V.p l)).injective (congrArg Subtype.val h)
          have hb := congrArg Prod.fst he
          have hi' := congrArg Prod.snd he
          change b = c at hb
          change i = j at hi'
          subst c
          subst j
          rfl
        · intro i
          obtain ⟨⟨b, j⟩, hj⟩ := (E (V.p l)).surjective i.val
          refine ⟨⟨b, ⟨j, (mem_cut _ _ _ _).mpr (hj ▸ i.property)⟩⟩, Subtype.ext hj⟩)
    have splitSum (l : ℕ) (K : Finset (Fin (U.p l))) (f : {i : Fin (U.p l) // i ∈ K} → ℝ) :
        (∑ i, f i) = ∑ b : Fin t, ∑ i, f (pick l K b i) := by
      rw [← (parts l K).sum_comp f, Fintype.sum_sigma]
      rfl
    by_cases hIJ : I = ∅ ∨ J = ∅
    · simpa only [VectorReLUNet.submatrixNorm, if_pos hIJ] using hM
    rw [VectorReLUNet.submatrixNorm, if_neg hIJ]
    let A := (U.weight k).submatrix
      (fun i : {i : Fin (U.p (k.val + 1)) // i ∈ I} => i.val)
      (fun j : {j : Fin (U.p k.val) // j ∈ J} => j.val)
    let B (b : Fin t) := (V.weight k).submatrix
      (fun i : {i : Fin (V.p (k.val + 1)) // i ∈ cut (k.val + 1) I b} => i.val)
      (fun j : {j : Fin (V.p k.val) // j ∈ cut k.val J b} => j.val)
    change ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ V.layerSSNP k
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro z
    let zb (b : Fin t) := WithLp.toLp 2 (fun j => z.ofLp (pick k.val J b j))
    let y := (Matrix.toEuclideanLin A).toContinuousLinearMap z
    let yb (b : Fin t) := (Matrix.toEuclideanLin (B b)).toContinuousLinearMap (zb b)
    have hcoord (b : Fin t) (i : {i : Fin (V.p (k.val + 1)) // i ∈ cut (k.val + 1) I b}) :
        y.ofLp (pick (k.val + 1) I b i) = (yb b).ofLp i := by
      have hz : WithLp.toLp 2 z.ofLp = z := WithLp.toLp_ofLp 2 z
      have hy : y = WithLp.toLp 2 (A.mulVec z.ofLp) := by
        change Matrix.toEuclideanLin A z = _
        calc
          Matrix.toEuclideanLin A z = Matrix.toEuclideanLin A (WithLp.toLp 2 z.ofLp) :=
            congrArg (Matrix.toEuclideanLin A) hz.symm
          _ = _ := Matrix.toEuclideanLin_apply_piLp_toLp _ _
      have hyb : yb b = WithLp.toLp 2 ((B b).mulVec (fun j => z.ofLp (pick k.val J b j))) :=
        Matrix.toEuclideanLin_apply_piLp_toLp _ _
      rw [hy, hyb, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
      change (∑ j, A (pick (k.val + 1) I b i) j * z.ofLp j) =
        ∑ j, B b i j * z.ofLp (pick k.val J b j)
      rw [splitSum k.val J, Finset.sum_eq_single b]
      · apply Finset.sum_congr rfl
        intro j _
        change U.weight k (E _ (b, i.val)) (E _ (b, j.val)) * _ = V.weight k i.val j.val * _
        rw [hweight, if_pos rfl]
      · intro c _ hc
        apply Finset.sum_eq_zero
        intro j _
        change U.weight k (E _ (b, i.val)) (E _ (c, j.val)) * _ = 0
        rw [hweight, if_neg (Ne.symm hc), zero_mul]
      · simp
    have hlocal (b : Fin t) : ‖yb b‖ ≤ V.layerSSNP k * ‖zb b‖ := by
      by_cases hempty : cut (k.val + 1) I b = ∅ ∨ cut k.val J b = ∅
      · have hyzero : yb b = 0 := by
          have hval (i : {i : Fin (V.p (k.val + 1)) // i ∈ cut (k.val + 1) I b}) :
              (yb b).ofLp i = 0 := by
            rcases hempty with hi | hj
            · exact (Finset.notMem_empty i.val
                ((congrArg (fun K => i.val ∈ K) hi).mp i.property)).elim
            · change ((Matrix.toEuclideanLin (B b))
                (WithLp.toLp 2 (fun j => z.ofLp (pick k.val J b j)))).ofLp i = 0
              rw [Matrix.toEuclideanLin_apply_piLp_toLp, WithLp.ofLp_toLp]
              change (∑ j, B b i j * z.ofLp (pick k.val J b j)) = 0
              apply Finset.sum_eq_zero
              intro j _
              exact (Finset.notMem_empty j.val
                ((congrArg (fun K => j.val ∈ K) hj).mp j.property)).elim
          have he : (yb b).ofLp = (0 : EuclideanSpace ℝ _).ofLp := funext hval
          exact (WithLp.toLp_ofLp 2 (yb b)).symm.trans
            ((congrArg (WithLp.toLp 2) he).trans (WithLp.toLp_ofLp 2 _))
        rw [hyzero, norm_zero]
        exact mul_nonneg hM (norm_nonneg _)
      · have hnorm := hblock b
        rw [VectorReLUNet.submatrixNorm, if_neg hempty] at hnorm
        change ‖(Matrix.toEuclideanLin (B b)).toContinuousLinearMap‖ ≤ V.layerSSNP k at hnorm
        exact (ContinuousLinearMap.le_opNorm _ (zb b)).trans
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    have hzs : ‖z‖ ^ 2 = ∑ b : Fin t, ‖zb b‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      exact splitSum k.val J (fun j => ‖z.ofLp j‖ ^ 2)
    have hys : ‖y‖ ^ 2 = ∑ b : Fin t, ‖yb b‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [splitSum (k.val + 1) I]
      simp only [hcoord]
    change ‖y‖ ≤ V.layerSSNP k * ‖z‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
    calc
      ‖y‖ ^ 2 = ∑ b : Fin t, ‖yb b‖ ^ 2 := hys
      _ ≤ ∑ b : Fin t, (V.layerSSNP k * ‖zb b‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro b _
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mpr (hlocal b)
      _ = (V.layerSSNP k * ‖z‖) ^ 2 := by
        simp only [mul_pow, hzs, Finset.mul_sum]
  · intro x b a
    unfold VectorReLUNet.eval
    have hc : Fin.cast U.outputWidth.symm (E q (b, a)) =
        E (V.p (L + 1)) (b, Fin.cast V.outputWidth.symm a) :=
      hcast V.outputWidth.symm b a
    change U.affine _ _ (Fin.cast U.outputWidth.symm (E q (b, a))) = _
    rw [hc, haff]
    congr 1
    funext j
    exact hhidden x b L le_rfl j
  /- @proof-region region.target-node.session.be82c4e7a4660527 end -/

end Statlib.Imported
