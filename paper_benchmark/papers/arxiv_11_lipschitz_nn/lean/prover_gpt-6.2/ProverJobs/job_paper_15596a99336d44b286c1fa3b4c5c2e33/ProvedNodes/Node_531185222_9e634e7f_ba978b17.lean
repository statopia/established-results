import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base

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
theorem vector_relu_parallel_9e634e7f : ∀ (m L : ℕ) (d e : Fin (m + 1) → ℕ)
    (N : (j : Fin (m + 1)) → VectorReLUNet (d j) (e j) L),
    ∃ P : VectorReLUNet (∑ j, d j) (∑ j, e j) L,
      (∀ (x : Fin (∑ j, d j) → ℝ) (j : Fin (m + 1)) (i : Fin (e j)),
        P.eval x (finSigmaFinEquiv (n := e) ⟨j, i⟩) =
          (N j).eval (fun a : Fin (d j) => x (finSigmaFinEquiv (n := d) ⟨j, a⟩)) i) ∧
      P.width ≤ (∑ j, (N j).width) ∧
      (∀ k : Fin (L + 1), P.layerSSNP k ≤ ⨆ j : Fin (m + 1), (N j).layerSSNP k) := by
  /- @proof-region region.target-node.session.b44a92e536fd2c3f begin -/
  classical
  intro m L d e N
  let p (r : ℕ) := ∑ j, (N j).p r
  let E (r : ℕ) : (Σ j : Fin (m + 1), Fin ((N j).p r)) ≃ Fin (p r) :=
    finSigmaFinEquiv
  have hend (r : ℕ) (a : Fin (m + 1) → ℕ) (h : ∀ j, (N j).p r = a j) :
      ∃ H : p r = ∑ j, a j, ∀ j i,
        Fin.cast H (E r ⟨j, i⟩) = finSigmaFinEquiv (n := a) ⟨j, Fin.cast (h j) i⟩ := by
    refine ⟨Finset.sum_congr rfl (fun j _ => h j), ?_⟩
    intro j i
    apply Fin.ext
    simp only [Fin.val_cast]
    change (finSigmaFinEquiv (n := fun b => (N b).p r) ⟨j, i⟩).val = _
    rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    simp only [Fin.val_cast, h]
  obtain ⟨hd, hdE⟩ := hend 0 d (fun j => (N j).inputWidth)
  obtain ⟨he, heE⟩ := hend (L + 1) e (fun j => (N j).outputWidth)
  let w (k : Fin (L + 1)) (i : Σ j, Fin ((N j).p (k.val + 1)))
      (a : Σ j, Fin ((N j).p k.val)) : ℝ :=
    if h : a.1 = i.1 then (N i.1).weight k i.2 (h ▸ a.2) else 0
  let P : VectorReLUNet (∑ j, d j) (∑ j, e j) L :=
    { p := p
      inputWidth := hd
      outputWidth := he
      positiveWidth := by
        intro r
        have h := (N 0).positiveWidth r
        have hh : (N 0).p r.val ≤ p r.val := by
          apply Finset.single_le_sum (f := fun j => (N j).p r.val)
          · intro j hj
            exact Nat.zero_le _
          · simp
        omega
      weight := fun k i a => w k ((E (k.val + 1)).symm i) ((E k.val).symm a)
      bias := fun k i => let b := (E (k.val + 1)).symm i; (N b.1).bias k b.2 }
  have hw (k : Fin (L + 1)) (j : Fin (m + 1)) (i : Fin ((N j).p (k.val + 1)))
      (a : Fin ((N j).p k.val)) :
      P.weight k (E _ ⟨j, i⟩) (E _ ⟨j, a⟩) = (N j).weight k i a := by
    simp [P, w]
  have hw0 (k : Fin (L + 1)) (j b : Fin (m + 1)) (i : Fin ((N j).p (k.val + 1)))
      (a : Fin ((N b).p k.val)) (h : b ≠ j) :
      P.weight k (E _ ⟨j, i⟩) (E _ ⟨b, a⟩) = 0 := by
    simp [P, w, h]
  have hb (k : Fin (L + 1)) (j : Fin (m + 1)) (i : Fin ((N j).p (k.val + 1))) :
      P.bias k (E _ ⟨j, i⟩) = (N j).bias k i := by
    change (let b := (E (k.val + 1)).symm (E (k.val + 1) ⟨j, i⟩); (N b.1).bias k b.2) = _
    rw [Equiv.symm_apply_apply]
  have ha (k : Fin (L + 1)) (z : Fin (P.p k.val) → ℝ) (j : Fin (m + 1))
      (i : Fin ((N j).p (k.val + 1))) :
      P.affine k z (E _ ⟨j, i⟩) = (N j).affine k (fun a => z (E _ ⟨j, a⟩)) i := by
    unfold VectorReLUNet.affine
    rw [hb, ← (E k.val).sum_comp, Fintype.sum_sigma]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp only [hw]
    · intro b _ h
      simp [hw0, h]
    · simp
  have hwidth : P.width ≤ ∑ j, (N j).width := by
    apply Finset.sup_le
    intro r _
    change (∑ j, (N j).p r.val) ≤ _
    exact Finset.sum_le_sum (fun j _ => Finset.le_sup (f := fun s : Fin (L + 2) => (N j).p s.val) (Finset.mem_univ r))
  refine ⟨P, ?_, hwidth, ?_⟩
  · intro x j i
    let xj (a : Fin (d j)) := x (finSigmaFinEquiv (n := d) ⟨j, a⟩)
    have hh (r : ℕ) (hr : r ≤ L) (a : Fin ((N j).p r)) :
        P.hiddenEval x r hr (E _ ⟨j, a⟩) = (N j).hiddenEval xj r hr a := by
      induction r with
      | zero =>
        change x (Fin.cast hd (E 0 ⟨j, a⟩)) = xj (Fin.cast (N j).inputWidth a)
        rw [hdE]
      | succ r ih =>
        simp only [VectorReLUNet.hiddenEval, ha, ih]
    have hi : Fin.cast P.outputWidth.symm (finSigmaFinEquiv (n := e) ⟨j, i⟩) =
        E (L + 1) ⟨j, Fin.cast (N j).outputWidth.symm i⟩ := by
      have h := heE j (Fin.cast (N j).outputWidth.symm i)
      have h' := congrArg (Fin.cast he.symm) h
      simpa using h'.symm
    change P.eval x _ = (N j).eval xj i
    simp only [VectorReLUNet.eval, hi, ha, hh]
  · intro k
    let pull (r : ℕ) (I : Finset (Fin (p r))) (j : Fin (m + 1)) :
        Finset (Fin ((N j).p r)) := Finset.univ.filter (fun i => E r ⟨j, i⟩ ∈ I)
    have hpull (r : ℕ) (I : Finset (Fin (p r))) (j : Fin (m + 1)) (i : Fin ((N j).p r)) :
        i ∈ pull r I j ↔ E r ⟨j, i⟩ ∈ I := by simp [pull]
    have hadm (r : ℕ) (I : Finset (Fin (p r))) (hI : P.admissible r I)
        (j : Fin (m + 1)) : (N j).admissible r (pull r I j) := by
      have hfull (h : I = Finset.univ) : pull r I j = Finset.univ := by
        ext u
        simp [hpull, h]
      cases r with
      | zero => exact hfull hI
      | succ r =>
        simp only [VectorReLUNet.admissible] at hI ⊢
        by_cases hr : r < L
        · simp only [dif_pos hr] at hI ⊢
          let a : Fin (L + 1) := ⟨r, by omega⟩
          intro u v hu hv huv hopp
          apply hI (E (r + 1) ⟨j, u⟩) (E (r + 1) ⟨j, v⟩)
            ((hpull _ _ _ _).mp hu) ((hpull _ _ _ _).mp hv)
          · intro h
            have h' := (E (r + 1)).injective h
            cases h'
            exact huv rfl
          · change (P.weight a (E _ ⟨j, u⟩), P.bias a (E _ ⟨j, u⟩)) =
                (-P.weight a (E _ ⟨j, v⟩), -P.bias a (E _ ⟨j, v⟩))
            apply Prod.ext
            · funext t
              obtain ⟨⟨b, s⟩, rfl⟩ := (E r).surjective t
              change P.weight a (E (a.val + 1) ⟨j, u⟩) (E a.val ⟨b, s⟩) =
                -P.weight a (E (a.val + 1) ⟨j, v⟩) (E a.val ⟨b, s⟩)
              by_cases h : b = j
              · subst b
                rw [hw, hw]
                exact congrArg (fun y : (Fin ((N j).p r) → ℝ) × ℝ => y.1 s) hopp
              · rw [hw0 a j b u s h, hw0 a j b v s h, neg_zero]
            · simpa only [hb] using congrArg Prod.snd hopp
        · simp only [dif_neg hr] at hI ⊢
          exact hfull hI
    have hex {D F : ℕ} (Q : VectorReLUNet D F L) (r : ℕ) :
        ∃ I, Q.admissible r I := by
      cases r with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ r =>
        by_cases hr : r < L
        · refine ⟨∅, ?_⟩
          simp [VectorReLUNet.admissible, hr]
        · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hr]⟩
    let S {D F : ℕ} (Q : VectorReLUNet D F L) :=
      {a : ℝ | ∃ I J, Q.admissible (k.val + 1) I ∧ Q.admissible k.val J ∧
        a = Q.submatrixNorm k I J}
    have hSne {D F : ℕ} (Q : VectorReLUNet D F L) : (S Q).Nonempty := by
      obtain ⟨I, hI⟩ := hex Q (k.val + 1)
      obtain ⟨J, hJ⟩ := hex Q k.val
      exact ⟨_, I, J, hI, hJ, rfl⟩
    have hSb {D F : ℕ} (Q : VectorReLUNet D F L) : BddAbove (S Q) := by
      apply Set.Finite.bddAbove
      apply (Set.finite_range (fun IJ : Finset (Fin (Q.p (k.val + 1))) ×
          Finset (Fin (Q.p k.val)) => Q.submatrixNorm k IJ.1 IJ.2)).subset
      rintro a ⟨I, J, _, _, rfl⟩
      exact ⟨⟨I, J⟩, rfl⟩
    have hnonneg {D F : ℕ} (Q : VectorReLUNet D F L) (I J) :
        0 ≤ Q.submatrixNorm k I J := by
      unfold VectorReLUNet.submatrixNorm
      split
      · exact le_rfl
      · exact norm_nonneg _
    let M := ⨆ j : Fin (m + 1), (N j).layerSSNP k
    have hM (j : Fin (m + 1)) : (N j).layerSSNP k ≤ M :=
      le_ciSup (Set.finite_range (fun b : Fin (m + 1) => (N b).layerSSNP k)).bddAbove j
    have hM0 : 0 ≤ M := by
      obtain ⟨a, ha⟩ := hSne (N 0)
      have h := le_csSup (hSb (N 0)) ha
      obtain ⟨I, J, _, _, rfl⟩ := ha
      exact (hnonneg _ I J).trans (h.trans (hM 0))
    change sSup (S P) ≤ M
    apply csSup_le (hSne P)
    rintro _ ⟨I, J, hI, hJ, rfl⟩
    have hlocal (j : Fin (m + 1)) :
        (N j).submatrixNorm k (pull (k.val + 1) I j) (pull k.val J j) ≤ M :=
      (le_csSup (hSb (N j)) (show (N j).submatrixNorm k _ _ ∈ S (N j) from
        ⟨_, _, hadm _ _ hI j, hadm _ _ hJ j, rfl⟩)).trans (hM j)
    let C (r : ℕ) (K : Finset (Fin (p r))) (j : Fin (m + 1)) :=
      {u : Fin ((N j).p r) // u ∈ pull r K j}
    let G (r : ℕ) (K : Finset (Fin (p r))) : (Σ j, C r K j) ≃ {u : Fin (p r) // u ∈ K} :=
      Equiv.ofBijective (fun a => ⟨E r ⟨a.1, a.2.val⟩, (hpull r K _ _).mp a.2.property⟩) (by
        constructor
        · rintro ⟨j, ⟨u, hu⟩⟩ ⟨b, ⟨v, hv⟩⟩ h
          have hh : (⟨j, u⟩ : Σ j, Fin ((N j).p r)) = ⟨b, v⟩ :=
            (E r).injective (congrArg Subtype.val h)
          cases hh
          rfl
        · intro u
          obtain ⟨⟨j, a⟩, ha⟩ := (E r).surjective u.val
          refine ⟨⟨j, ⟨a, (hpull r K j a).mpr (ha ▸ u.property)⟩⟩, Subtype.ext ha⟩)
    unfold VectorReLUNet.submatrixNorm
    split
    · exact hM0
    · let A := (P.weight k).submatrix (fun u : {u // u ∈ I} => u.val)
          (fun v : {v // v ∈ J} => v.val)
      let B (j : Fin (m + 1)) := (N j).weight k |>.submatrix
          (fun u : C (k.val + 1) I j => u.val) (fun v : C k.val J j => v.val)
      let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
      let U (j : Fin (m + 1)) := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B j))
      change ‖T‖ ≤ M
      apply T.opNorm_le_bound hM0
      intro z
      let zj (j : Fin (m + 1)) : EuclideanSpace ℝ (C k.val J j) :=
        WithLp.toLp 2 (fun v => z.ofLp (G k.val J ⟨j, v⟩))
      have hblock (j : Fin (m + 1)) (u : C (k.val + 1) I j) :
          (T z).ofLp (G (k.val + 1) I ⟨j, u⟩) = (U j (zj j)).ofLp u := by
        change ((Matrix.toEuclideanLin A) z).ofLp _ =
          ((Matrix.toEuclideanLin (B j)) (zj j)).ofLp u
        rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.ofLp_toEuclideanLin_apply]
        unfold Matrix.mulVec dotProduct
        let f (v : {v // v ∈ J}) := A (G (k.val + 1) I ⟨j, u⟩) v * z.ofLp v
        change (∑ v, f v) = _
        rw [← (G k.val J).sum_comp f, Fintype.sum_sigma (fun v => f (G k.val J v)),
          Finset.sum_eq_single j]
        · apply Finset.sum_congr rfl
          intro v _
          change P.weight k (E (k.val + 1) ⟨j, u.val⟩) (E k.val ⟨j, v.val⟩) * _ =
            (N j).weight k u.val v.val * _
          rw [hw]
        · intro b _ hbne
          apply Finset.sum_eq_zero
          intro v _
          change P.weight k (E (k.val + 1) ⟨j, u.val⟩) (E k.val ⟨b, v.val⟩) * _ = 0
          rw [hw0 k j b u.val v.val hbne, zero_mul]
        · simp
      have hout : ‖T z‖ ^ 2 = ∑ j, ‖U j (zj j)‖ ^ 2 := by
        let f (u : {u // u ∈ I}) := ‖(T z).ofLp u‖ ^ 2
        rw [EuclideanSpace.norm_sq_eq, ← (G (k.val + 1) I).sum_comp f,
          Fintype.sum_sigma (fun u => f (G (k.val + 1) I u))]
        simp only [f, hblock, EuclideanSpace.norm_sq_eq]
      have hin : ‖z‖ ^ 2 = ∑ j, ‖zj j‖ ^ 2 := by
        let f (v : {v // v ∈ J}) := ‖z.ofLp v‖ ^ 2
        rw [EuclideanSpace.norm_sq_eq, ← (G k.val J).sum_comp f,
          Fintype.sum_sigma (fun v => f (G k.val J v))]
        simp only [EuclideanSpace.norm_sq_eq]
        rfl
      have hz (j : Fin (m + 1)) : ‖U j (zj j)‖ ≤ M * ‖zj j‖ := by
        by_cases h : pull (k.val + 1) I j = ∅ ∨ pull k.val J j = ∅
        · have hsq : ‖U j (zj j)‖ ^ 2 = 0 := by
            rw [EuclideanSpace.norm_sq_eq]
            rcases h with h | h
            · apply Finset.sum_eq_zero
              intro u _
              have hh (a : Fin ((N j).p (k.val + 1))) (ha : a ∈ pull (k.val + 1) I j) : False := by
                rw [h] at ha
                exact Finset.notMem_empty _ ha
              exact (hh u.val u.property).elim
            · have hh (a : Fin ((N j).p k.val)) (ha : a ∈ pull k.val J j) : False := by
                rw [h] at ha
                exact Finset.notMem_empty _ ha
              letI : IsEmpty (C k.val J j) := ⟨fun v => hh v.val v.property⟩
              apply Finset.sum_eq_zero
              intro u _
              change ‖((Matrix.toEuclideanLin (B j)) (zj j)).ofLp u‖ ^ 2 = 0
              rw [Matrix.ofLp_toEuclideanLin_apply]
              unfold Matrix.mulVec dotProduct
              rw [Fintype.sum_empty]
              simp
          have hz0 : ‖U j (zj j)‖ ≤ 0 :=
            (sq_le_sq₀ (norm_nonneg _) le_rfl).mp (by simpa using hsq.le)
          exact hz0.trans (mul_nonneg hM0 (norm_nonneg _))
        · have hU : ‖U j‖ ≤ M := by
            have hh := hlocal j
            unfold VectorReLUNet.submatrixNorm at hh
            rw [if_neg h] at hh
            exact hh
          exact ((U j).le_opNorm (zj j)).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))).mp
      calc
        ‖T z‖ ^ 2 = ∑ j, ‖U j (zj j)‖ ^ 2 := hout
        _ ≤ ∑ j, (M ^ 2 * ‖zj j‖ ^ 2) := by
          apply Finset.sum_le_sum
          intro j _
          calc
            ‖U j (zj j)‖ ^ 2 ≤ (M * ‖zj j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hz j) 2
            _ = M ^ 2 * ‖zj j‖ ^ 2 := by ring
        _ = M ^ 2 * ‖z‖ ^ 2 := by rw [← Finset.mul_sum, hin]
        _ = (M * ‖z‖) ^ 2 := by ring
  /- @proof-region region.target-node.session.b44a92e536fd2c3f end -/

end

end Statlib.Imported
