import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base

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
theorem vector_relu_affine_seam_composition_a1e0214c : ∀ (d s q L R : ℕ)
    (A : VectorReLUNet d s L) (B : VectorReLUNet s q R),
    ∃ N : VectorReLUNet d q (L + R),
      N.width ≤ max A.width B.width ∧
      (∀ x : Fin d → ℝ, N.eval x = B.eval (A.eval x)) ∧
      (∀ (k : ℕ) (hk : k < L),
        N.layerSSNP ⟨k, by omega⟩ ≤ A.layerSSNP ⟨k, by omega⟩) ∧
      (N.layerSSNP ⟨L, by omega⟩ ≤
        A.layerSSNP ⟨L, Nat.lt_succ_self L⟩ * B.layerSSNP ⟨0, Nat.zero_lt_succ R⟩) ∧
      (∀ (j : ℕ) (hj : j < R),
        N.layerSSNP ⟨L + j + 1, by omega⟩ ≤ B.layerSSNP ⟨j + 1, by omega⟩) := by
  /- @proof-region region.target-node.session.a6ebf76e05e07c7b begin -/
  intro d s q L R A B
  classical
  let p : ℕ → ℕ := fun k => if k ≤ L then A.p k else B.p (k - L)
  have hA (k : ℕ) (h : k ≤ L) : p k = A.p k := if_pos h
  have hB (j : ℕ) (h : 0 < j) : p (L + j) = B.p j := by
    dsimp [p]
    rw [if_neg (by omega : ¬ L + j ≤ L), Nat.add_sub_cancel_left]
  have hB' (k : ℕ) (h : L < k) : p k = B.p (k - L) := if_neg (by omega)
  let a : Fin (L + 1) := ⟨L, by omega⟩
  let b : Fin (R + 1) := ⟨0, by omega⟩
  let e : Fin (B.p 0) ≃ Fin (A.p (L + 1)) :=
    finCongr (B.inputWidth.trans A.outputWidth.symm)
  let C : Matrix (Fin (B.p 0)) (Fin (A.p L)) ℝ := fun i j => A.weight a (e i) j
  let U := B.weight b
  let c : Fin (B.p 0) → ℝ := fun i => A.bias a (e i)
  let w : (k : Fin (L + R + 1)) → Matrix (Fin (p (k.val + 1))) (Fin (p k.val)) ℝ :=
    fun k i j => if h : k.val < L then
      A.weight ⟨k.val, by omega⟩ (Fin.cast (hA (k.val + 1) (by omega)) i)
        (Fin.cast (hA k.val (by omega)) j)
    else if h' : k.val = L then
      (U * C) (Fin.cast (by rw [h', hB 1 (by omega)]) i)
        (Fin.cast (by rw [h', hA L le_rfl]) j)
    else
      B.weight ⟨k.val - L, by omega⟩
        (Fin.cast ((hB' (k.val + 1) (by omega)).trans
          (congrArg B.p (show k.val + 1 - L = k.val - L + 1 by omega))) i)
        (Fin.cast (hB' k.val (by omega)) j)
  let β : (k : Fin (L + R + 1)) → Fin (p (k.val + 1)) → ℝ :=
    fun k i => if h : k.val < L then
      A.bias ⟨k.val, by omega⟩ (Fin.cast (hA (k.val + 1) (by omega)) i)
    else if h' : k.val = L then
      (U.mulVec c + B.bias b) (Fin.cast (by rw [h', hB 1 (by omega)]) i)
    else
      B.bias ⟨k.val - L, by omega⟩
        (Fin.cast ((hB' (k.val + 1) (by omega)).trans
          (congrArg B.p (show k.val + 1 - L = k.val - L + 1 by omega))) i)
  let N : VectorReLUNet d q (L + R) := {
    p := p
    inputWidth := (hA 0 (Nat.zero_le L)).trans A.inputWidth
    outputWidth := (by simpa only [Nat.add_assoc] using hB (R + 1) (Nat.succ_pos R) :
      p (L + R + 1) = B.p (R + 1)).trans B.outputWidth
    positiveWidth := by
      intro k
      by_cases h : k.val ≤ L
      · rw [hA _ h]
        exact A.positiveWidth ⟨k.val, by omega⟩
      · rw [hB' _ (by omega)]
        exact B.positiveWidth ⟨k.val - L, by omega⟩
    weight := w
    bias := β }
  have hwidth : N.width ≤ max A.width B.width := by
    apply Finset.sup_le
    intro k _
    change p k.val ≤ _
    by_cases h : k.val ≤ L
    · rw [hA _ h]
      exact le_trans (Finset.le_sup (f := fun i : Fin (L + 2) => A.p i.val)
        (Finset.mem_univ (⟨k.val, by omega⟩ : Fin (L + 2)))) (le_max_left _ _)
    · rw [hB' _ (by omega)]
      exact le_trans (Finset.le_sup (f := fun i : Fin (R + 2) => B.p i.val)
        (Finset.mem_univ (⟨k.val - L, by omega⟩ : Fin (R + 2)))) (le_max_right _ _)
  let EA (k : ℕ) (hk : k ≤ L) : Fin (p k) ≃ Fin (A.p k) := finCongr (hA k hk)
  let EB (k : ℕ) (hk : L < k) : Fin (p k) ≃ Fin (B.p (k - L)) := finCongr (hB' k hk)
  let E1 : Fin (p (L + 1)) ≃ Fin (B.p 1) := finCongr (hB 1 (by omega))
  have wA (k : Fin (L + R + 1)) (hk : k.val < L) (i) (j) :
      N.weight k i j = A.weight ⟨k.val, by omega⟩ (EA (k.val + 1) (by omega) i) (EA k.val (by omega) j) := by
    change w k i j = _
    dsimp only [w]
    rw [dif_pos hk]
    rfl
  have bA (k : Fin (L + R + 1)) (hk : k.val < L) (i) :
      N.bias k i = A.bias ⟨k.val, by omega⟩ (EA (k.val + 1) (by omega) i) := by
    change β k i = _
    dsimp only [β]
    rw [dif_pos hk]
    rfl
  have wB (k : Fin (L + R + 1)) (hk : L < k.val) (i) (j) :
      N.weight k i j = B.weight ⟨k.val - L, by omega⟩
        (Fin.cast (congrArg B.p (show k.val + 1 - L = k.val - L + 1 by omega)) (EB _ (by omega) i))
        (EB _ hk j) := by
    change w k i j = _
    dsimp only [w]
    rw [dif_neg (by omega : ¬ k.val < L), dif_neg (by omega : k.val ≠ L)]
    congr 1
  have bB (k : Fin (L + R + 1)) (hk : L < k.val) (i) :
      N.bias k i = B.bias ⟨k.val - L, by omega⟩
        (Fin.cast (congrArg B.p (show k.val + 1 - L = k.val - L + 1 by omega)) (EB _ (by omega) i)) := by
    change β k i = _
    dsimp only [β]
    rw [dif_neg (by omega : ¬ k.val < L), dif_neg (by omega : k.val ≠ L)]
    congr 1
  have wM (i : Fin (p (L+1))) (j : Fin (p L)) :
      N.weight ⟨L, by omega⟩ i j = (U * C) (E1 i) (EA L le_rfl j) := by
    change w ⟨L, by omega⟩ i j = _
    dsimp only [w]
    rw [dif_neg (Nat.lt_irrefl L), dif_pos rfl]
    rfl
  have bM (i : Fin (p (L+1))) :
      N.bias ⟨L, by omega⟩ i = (U.mulVec c + B.bias b) (E1 i) := by
    change β ⟨L, by omega⟩ i = _
    dsimp only [β]
    rw [dif_neg (Nat.lt_irrefl L), dif_pos rfl]
    rfl
  let F (j : ℕ) (hj : 0 < j) : Fin (p (L+j)) ≃ Fin (B.p j) := finCongr (hB j hj)
  let Fs (j : ℕ) : Fin (p (L+j+1)) ≃ Fin (B.p (j+1)) :=
    finCongr ((congrArg p (Nat.add_assoc L j 1)).trans (hB (j+1) (by omega)))
  have bwCast (k l : Fin (R+1)) (h : k.val = l.val) (i j) :
      B.weight k i j = B.weight l (Fin.cast (congrArg (fun t => B.p (t+1)) h) i)
        (Fin.cast (congrArg B.p h) j) := by
    have hh : k = l := Fin.ext h
    subst l
    rfl
  have bbCast (k l : Fin (R+1)) (h : k.val = l.val) (i) :
      B.bias k i = B.bias l (Fin.cast (congrArg (fun t => B.p (t+1)) h) i) := by
    have hh : k = l := Fin.ext h
    subst l
    rfl
  have wS (j : ℕ) (hj : 0 < j) (hr : j ≤ R) (i : Fin (p (L+j+1))) (v : Fin (p (L+j))) :
      N.weight ⟨L+j, by omega⟩ i v = B.weight ⟨j, by omega⟩ (Fs j i) (F j hj v) := by
    rw [wB _ (show L < L+j by omega)]
    rw [bwCast _ (⟨j, by omega⟩ : Fin (R+1)) (show L+j-L = j by omega)]
    congr 1
  have bS (j : ℕ) (hj : 0 < j) (hr : j ≤ R) (i : Fin (p (L+j+1))) :
      N.bias ⟨L+j, by omega⟩ i = B.bias ⟨j, by omega⟩ (Fs j i) := by
    rw [bB _ (show L < L+j by omega)]
    rw [bbCast _ (⟨j, by omega⟩ : Fin (R+1)) (show L+j-L = j by omega)]
    congr 1
  have affTransport {d₁ q₁ H₁ d₂ q₂ H₂ : ℕ}
      (P : VectorReLUNet d₁ q₁ H₁) (Q : VectorReLUNet d₂ q₂ H₂)
      (k : Fin (H₁+1)) (l : Fin (H₂+1))
      (er : Fin (P.p (k.val+1)) ≃ Fin (Q.p (l.val+1)))
      (ec : Fin (P.p k.val) ≃ Fin (Q.p l.val))
      (hw : ∀ i j, P.weight k i j = Q.weight l (er i) (ec j))
      (hb : ∀ i, P.bias k i = Q.bias l (er i))
      (z : Fin (P.p k.val) → ℝ) (y : Fin (Q.p l.val) → ℝ)
      (hz : ∀ j, z j = y (ec j)) (i) : P.affine k z i = Q.affine l y (er i) := by
    unfold VectorReLUNet.affine
    rw [hb]
    congr 1
    exact Fintype.sum_equiv ec _ _ (fun j => by rw [hw, hz])
  have hidA (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ L) (i : Fin (p k)) :
      N.hiddenEval x k (by omega) i = A.hiddenEval x k hk (EA k hk i) := by
    induction k with
    | zero =>
      change x (Fin.cast N.inputWidth i) = x (Fin.cast A.inputWidth (EA 0 hk i))
      congr 1
    | succ k ih =>
      have h := affTransport N A ⟨k, by omega⟩ ⟨k, by omega⟩
        (EA (k+1) hk) (EA k (by omega))
        (wA ⟨k, by omega⟩ (show k < L by omega)) (bA ⟨k, by omega⟩ (show k < L by omega))
        (N.hiddenEval x k (by omega)) (A.hiddenEval x k (by omega))
        (ih (by omega)) i
      change max (N.affine ⟨k, by omega⟩ (N.hiddenEval x k (by omega)) i) 0 =
        max (A.affine ⟨k, by omega⟩ (A.hiddenEval x k (by omega)) (EA (k+1) hk i)) 0
      rw [h]
  have affM (x : Fin d → ℝ) (i : Fin (p (L+1))) :
      N.affine ⟨L, by omega⟩ (N.hiddenEval x L (by omega)) i =
        B.affine b (B.hiddenEval (A.eval x) 0 (by omega)) (E1 i) := by
    let y := A.hiddenEval x L le_rfl
    have ha : B.hiddenEval (A.eval x) 0 (by omega) = C.mulVec y + c := by
      funext t
      change (A.eval x) (Fin.cast B.inputWidth t) = (C.mulVec y + c) t
      unfold VectorReLUNet.eval VectorReLUNet.affine
      have he : Fin.cast A.outputWidth.symm (Fin.cast B.inputWidth t) = e t := by
        apply Fin.ext
        rfl
      rw [he]
      rfl
    rw [ha]
    have hs : (∑ j : Fin (p L), N.weight ⟨L, by omega⟩ i j * N.hiddenEval x L (by omega) j) =
        ((U * C).mulVec y) (E1 i) := by
      exact Fintype.sum_equiv (EA L le_rfl) _ _ (fun j => by rw [wM, hidA])
    show (∑ j, N.weight ⟨L, by omega⟩ i j * N.hiddenEval x L (by omega) j) +
      N.bias ⟨L, by omega⟩ i = (U.mulVec (C.mulVec y + c)) (E1 i) + B.bias b (E1 i)
    rw [hs, bM, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    change _ + ((U.mulVec c) (E1 i) + B.bias b (E1 i)) = _
    exact (add_assoc _ _ _).symm
  have hidB (x : Fin d → ℝ) (j : ℕ) (hj : 0 < j) (hr : j ≤ R) (i : Fin (p (L+j))) :
      N.hiddenEval x (L+j) (by omega) i = B.hiddenEval (A.eval x) j hr (F j hj i) := by
    cases j with
    | zero => omega
    | succ j =>
      induction j with
      | zero =>
        change max (N.affine ⟨L, by omega⟩ (N.hiddenEval x L (by omega)) i) 0 =
          max (B.affine b (B.hiddenEval (A.eval x) 0 (by omega)) (E1 i)) 0
        rw [affM]
      | succ j ih =>
        have h := affTransport N B ⟨L+(j+1), by omega⟩ ⟨j+1, by omega⟩
          (Fs (j+1)) (F (j+1) (by omega)) (wS (j+1) (by omega) (by omega))
          (bS (j+1) (by omega) (by omega)) (N.hiddenEval x (L+(j+1)) (by omega))
          (B.hiddenEval (A.eval x) (j+1) (by omega)) (ih (by omega) (by omega)) i
        change max (N.affine ⟨L+(j+1), by omega⟩ (N.hiddenEval x (L+(j+1)) (by omega)) i) 0 =
          max (B.affine ⟨j+1, by omega⟩ (B.hiddenEval (A.eval x) (j+1) (by omega)) (Fs (j+1) i)) 0
        rw [h]
  have supFacts {d₀ q₀ H : ℕ} (P : VectorReLUNet d₀ q₀ H) (k : Fin (H+1)) :
      (∀ I J, P.admissible (k.val+1) I → P.admissible k.val J → P.submatrixNorm k I J ≤ P.layerSSNP k) ∧
      (∀ z, (∀ I J, P.admissible (k.val+1) I → P.admissible k.val J → P.submatrixNorm k I J ≤ z) →
        P.layerSSNP k ≤ z) ∧ 0 ≤ P.layerSSNP k := by
    let S := {t : ℝ | ∃ I J, P.admissible (k.val+1) I ∧ P.admissible k.val J ∧ t = P.submatrixNorm k I J}
    have hb : BddAbove S := (Set.finite_range (fun ij : Finset (Fin (P.p (k.val+1))) ×
        Finset (Fin (P.p k.val)) => P.submatrixNorm k ij.1 ij.2)).bddAbove.mono (by
      rintro t ⟨I,J,_,_,rfl⟩
      exact ⟨(I,J), rfl⟩)
    have good (j : ℕ) : ∃ I, P.admissible j I := by
      cases j with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ j =>
        by_cases h : j < H
        · refine ⟨∅, ?_⟩
          simp only [VectorReLUNet.admissible, dif_pos h]
          intro i _ hi
          simp at hi
        · refine ⟨Finset.univ, ?_⟩
          simp only [VectorReLUNet.admissible, dif_neg h]
    obtain ⟨I,hI⟩ := good (k.val+1)
    obtain ⟨J,hJ⟩ := good k.val
    have hm : P.submatrixNorm k I J ∈ S := ⟨I,J,hI,hJ,rfl⟩
    change _ ∧ _ ∧ 0 ≤ sSup S
    refine ⟨fun I J hI hJ => le_csSup hb ⟨I,J,hI,hJ,rfl⟩, ?_, ?_⟩
    · intro z hz
      exact csSup_le ⟨_,hm⟩ (by rintro t ⟨I,J,hI,hJ,rfl⟩; exact hz I J hI hJ)
    · apply le_trans _ (le_csSup hb hm)
      unfold VectorReLUNet.submatrixNorm
      split
      · exact le_rfl
      · exact norm_nonneg _
  have mapGood {α γ : Type} (f : α ≃ γ) (I : Finset α) (opp : α → α → Prop)
      (opp' : γ → γ → Prop)
      (h : ∀ i j, i ∈ I → j ∈ I → i ≠ j → ¬ opp i j)
      (ho : ∀ i j, opp' (f i) (f j) → opp i j) :
      ∀ i j, i ∈ I.map f.toEmbedding → j ∈ I.map f.toEmbedding → i ≠ j → ¬ opp' i j := by
    intro i j hi hj hn ho'
    rw [Finset.mem_map_equiv] at hi hj
    apply h (f.symm i) (f.symm j) hi hj (fun h => hn (f.symm.injective h))
    apply ho
    simpa only [Equiv.apply_symm_apply] using ho'
  have admA (k : ℕ) (hk : k ≤ L) (I : Finset (Fin (p k))) (hI : N.admissible k I) :
      A.admissible k (I.map (EA k hk).toEmbedding) := by
    cases k with
    | zero =>
      change I = Finset.univ at hI
      subst I
      exact Finset.map_univ_equiv _
    | succ k =>
      have h : k < L := by omega
      simp only [VectorReLUNet.admissible, dif_pos (show k < L+R by omega)] at hI
      simp only [VectorReLUNet.admissible, dif_pos h]
      apply mapGood _ _ _ _ hI
      intro i j ho
      have hw := congrArg Prod.fst ho
      have hb := congrArg Prod.snd ho
      apply Prod.ext
      · funext v
        have hv := congrFun hw (EA k (by omega) v)
        change A.weight ⟨k, by omega⟩ (EA (k+1) hk i) (EA k (by omega) v) =
          -A.weight ⟨k, by omega⟩ (EA (k+1) hk j) (EA k (by omega) v) at hv
        exact (wA ⟨k, by omega⟩ h i v).trans (hv.trans (congrArg Neg.neg (wA ⟨k, by omega⟩ h j v).symm))
      · exact (bA ⟨k, by omega⟩ h i).trans (hb.trans (congrArg Neg.neg (bA ⟨k, by omega⟩ h j).symm))
  have admM (I : Finset (Fin (p (L+1)))) (hI : N.admissible (L+1) I) :
      B.admissible 1 (I.map E1.toEmbedding) := by
    by_cases hr : 0 < R
    · simp only [VectorReLUNet.admissible, dif_pos (show L < L+R by omega)] at hI
      simp only [VectorReLUNet.admissible, dif_pos hr]
      apply mapGood _ _ _ _ hI
      intro i j ho
      have hw (t : Fin (B.p 0)) : U (E1 i) t = -U (E1 j) t :=
        congrFun (congrArg Prod.fst ho) t
      have hb : B.bias b (E1 i) = -B.bias b (E1 j) := congrArg Prod.snd ho
      apply Prod.ext
      · funext v
        change N.weight ⟨L, by omega⟩ i v = -N.weight ⟨L, by omega⟩ j v
        rw [wM, wM, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun t _ => by rw [hw, neg_mul])
      · change N.bias ⟨L, by omega⟩ i = -N.bias ⟨L, by omega⟩ j
        rw [bM, bM]
        change U.mulVec c (E1 i) + B.bias b (E1 i) = -(U.mulVec c (E1 j) + B.bias b (E1 j))
        rw [hb, neg_add_rev, add_comm]
        congr 1
        change (∑ t, U (E1 i) t * c t) = -(∑ t, U (E1 j) t * c t)
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun t _ => by rw [hw, neg_mul])
    · simp only [VectorReLUNet.admissible, dif_neg (show ¬ L < L+R by omega)] at hI
      simp only [VectorReLUNet.admissible, dif_neg hr]
      rw [hI, Finset.map_univ_equiv]
  have admS (j : ℕ) (hj : 0 < j) (hr : j ≤ R) (I : Finset (Fin (p (L+j+1))))
      (hI : N.admissible (L+j+1) I) : B.admissible (j+1) (I.map (Fs j).toEmbedding) := by
    by_cases h : j < R
    · simp only [VectorReLUNet.admissible, dif_pos (show L+j < L+R by omega)] at hI
      simp only [VectorReLUNet.admissible, dif_pos h]
      apply mapGood _ _ _ _ hI
      intro i t ho
      apply Prod.ext
      · funext v
        change N.weight ⟨L+j, by omega⟩ i v = -N.weight ⟨L+j, by omega⟩ t v
        rw [wS j hj hr, wS j hj hr]
        exact congrFun (congrArg Prod.fst ho) (F j hj v)
      · change N.bias ⟨L+j, by omega⟩ i = -N.bias ⟨L+j, by omega⟩ t
        rw [bS j hj hr, bS j hj hr]
        exact congrArg Prod.snd ho
    · simp only [VectorReLUNet.admissible, dif_neg (show ¬ L+j < L+R by omega)] at hI
      simp only [VectorReLUNet.admissible, dif_neg h]
      rw [hI, Finset.map_univ_equiv]
  have admB (j : ℕ) (hj : 0 < j) (hr : j ≤ R) (I : Finset (Fin (p (L+j))))
      (hI : N.admissible (L+j) I) : B.admissible j (I.map (F j hj).toEmbedding) := by
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero => exact admM I hI
      | succ j => exact admS (j+1) (by omega) (by omega) I hI
  let T {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq γ] (M : Matrix α γ ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  have tApply {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq γ] (M : Matrix α γ ℝ)
      (x : EuclideanSpace ℝ γ) : T M x = WithLp.toLp 2 (M.mulVec x.ofLp) :=
    Matrix.toEuclideanLin_apply M x
  have normTransport {α γ α' γ' : Type} [Fintype α] [Fintype γ]
      [Fintype α'] [Fintype γ'] [DecidableEq γ] [DecidableEq γ']
      (r : α ≃ α') (c₀ : γ ≃ γ') (M : Matrix α γ ℝ) (K : Matrix α' γ' ℝ)
      (h : ∀ i j, M i j = K (r i) (c₀ j)) : ‖T M‖ ≤ ‖T K‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    let y : EuclideanSpace ℝ γ' := WithLp.toLp 2 (fun j => x.ofLp (c₀.symm j))
    have hxy : ‖x‖ = ‖y‖ := by
      simp only [EuclideanSpace.norm_eq, y]
      exact congrArg Real.sqrt (c₀.symm.sum_comp (fun j => ‖x.ofLp j‖ ^ 2)).symm
    have hv (i : α) : (T M x).ofLp i = (T K y).ofLp (r i) := by
      rw [tApply, tApply]
      change (∑ j, M i j * x.ofLp j) = ∑ j, K (r i) j * x.ofLp (c₀.symm j)
      exact Fintype.sum_equiv c₀ _ _ (fun j => by rw [h, Equiv.symm_apply_apply])
    have hnorm : ‖T M x‖ = ‖T K y‖ := by
      simp only [EuclideanSpace.norm_eq, hv]
      exact congrArg Real.sqrt (r.sum_comp (fun i => ‖(T K y).ofLp i‖ ^ 2))
    rw [hnorm, hxy]
    exact ContinuousLinearMap.le_opNorm _ _
  let selEquiv {α γ : Type} (f : α ≃ γ) (I : Finset α) :
      {i // i ∈ I} ≃ {i // i ∈ I.map f.toEmbedding} :=
    Equiv.subtypeEquiv f (fun i => by rw [Finset.mem_map_equiv, Equiv.symm_apply_apply])
  have subTransport {d₁ q₁ H₁ d₂ q₂ H₂ : ℕ}
      (P : VectorReLUNet d₁ q₁ H₁) (Q : VectorReLUNet d₂ q₂ H₂)
      (k : Fin (H₁+1)) (l : Fin (H₂+1))
      (er : Fin (P.p (k.val+1)) ≃ Fin (Q.p (l.val+1)))
      (ec : Fin (P.p k.val) ≃ Fin (Q.p l.val))
      (hw : ∀ i j, P.weight k i j = Q.weight l (er i) (ec j))
      (I : Finset (Fin (P.p (k.val+1)))) (J : Finset (Fin (P.p k.val))) :
      P.submatrixNorm k I J ≤ Q.submatrixNorm l (I.map er.toEmbedding) (J.map ec.toEmbedding) := by
    simp only [VectorReLUNet.submatrixNorm, Finset.map_eq_empty]
    split
    · exact le_rfl
    · exact normTransport (selEquiv er I) (selEquiv ec J) _ _ (fun i j => hw i.val j.val)
  refine ⟨N, hwidth, ?_, ?_, ?_, ?_⟩
  · intro x
    funext i
    by_cases hr : R = 0
    · subst R
      change N.affine ⟨L, by omega⟩ (N.hiddenEval x L (by omega)) (Fin.cast N.outputWidth.symm i) =
        B.affine b (B.hiddenEval (A.eval x) 0 (by omega)) (Fin.cast B.outputWidth.symm i)
      rw [affM]
      congr 1
    · unfold VectorReLUNet.eval
      rw [affTransport N B ⟨L+R, by omega⟩ ⟨R, by omega⟩ (Fs R) (F R (by omega))
        (wS R (by omega) le_rfl) (bS R (by omega) le_rfl) _ _ (hidB x R (by omega) le_rfl)]
      congr 1
  · intro k hk
    let kn : Fin (L+R+1) := ⟨k, by omega⟩
    let ka : Fin (L+1) := ⟨k, by omega⟩
    apply (supFacts N kn).2.1
    intro I J hI hJ
    exact le_trans (subTransport N A kn ka (EA (k+1) (by omega)) (EA k (by omega))
      (wA kn hk) I J) ((supFacts A ka).1 _ _ (admA (k+1) (by omega) I hI) (admA k (by omega) J hJ))
  · let kn : Fin (L+R+1) := ⟨L, by omega⟩
    apply (supFacts N kn).2.1
    intro I J hI hJ
    by_cases hz : I = ∅ ∨ J = ∅
    · rw [VectorReLUNet.submatrixNorm, if_pos hz]
      exact mul_nonneg (supFacts A a).2.2 (supFacts B b).2.2
    have hi : I ≠ ∅ := fun h => hz (Or.inl h)
    have hj : J ≠ ∅ := fun h => hz (Or.inr h)
    let IB := I.map E1.toEmbedding
    let JA := J.map (EA L le_rfl).toEmbedding
    let IA : Finset (Fin (A.p (L+1))) := Finset.univ
    let JB : Finset (Fin (B.p 0)) := Finset.univ
    have hIA : A.admissible (L+1) IA := by
      simp only [VectorReLUNet.admissible, dif_neg (Nat.lt_irrefl L), IA]
    have hJB : B.admissible 0 JB := rfl
    have ha := (supFacts A a).1 IA JA hIA (admA L le_rfl J hJ)
    have hb := (supFacts B b).1 IB JB (admM I hI) hJB
    have hIA' : IA ≠ ∅ := Finset.ne_empty_of_mem (a := ⟨0, A.positiveWidth ⟨L+1, by omega⟩⟩)
      (Finset.mem_univ _)
    have hJB' : JB ≠ ∅ := Finset.ne_empty_of_mem (a := ⟨0, B.positiveWidth ⟨0, by omega⟩⟩)
      (Finset.mem_univ _)
    have hJA' : JA ≠ ∅ := fun h => hj (Finset.map_eq_empty.mp h)
    have hIB' : IB ≠ ∅ := fun h => hi (Finset.map_eq_empty.mp h)
    let X : Matrix {i // i ∈ I} (Fin (B.p 0)) ℝ := fun i t => U (E1 i.val) t
    let Y : Matrix (Fin (B.p 0)) {j // j ∈ J} ℝ := fun t j => C t (EA L le_rfl j.val)
    let Z : Matrix {i // i ∈ I} {j // j ∈ J} ℝ := (N.weight kn).submatrix Subtype.val Subtype.val
    have hZ : Z = X * Y := by
      funext i j
      change N.weight kn i.val j.val = (X * Y) i j
      rw [wM, Matrix.mul_apply, Matrix.mul_apply]
    have hY : ‖T Y‖ ≤ A.layerSSNP a := by
      refine le_trans ?_ ha
      rw [VectorReLUNet.submatrixNorm, if_neg (fun h => h.elim hIA' hJA')]
      let er := e.trans (Equiv.subtypeUnivEquiv (fun i : Fin (A.p (L+1)) => Finset.mem_univ i)).symm
      exact normTransport er (selEquiv (EA L le_rfl) J) Y _ (fun _ _ => rfl)
    have hX : ‖T X‖ ≤ B.layerSSNP b := by
      refine le_trans ?_ hb
      rw [VectorReLUNet.submatrixNorm, if_neg (fun h => h.elim hIB' hJB')]
      let ec := (Equiv.subtypeUnivEquiv (fun i : Fin (B.p 0) => Finset.mem_univ i)).symm
      exact normTransport (selEquiv E1 I) ec X _ (fun _ _ => rfl)
    have hcomp : T (X * Y) = (T X).comp (T Y) := by
      apply ContinuousLinearMap.ext
      intro x
      rw [ContinuousLinearMap.comp_apply, tApply, tApply, tApply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
    rw [VectorReLUNet.submatrixNorm, if_neg hz]
    change ‖T Z‖ ≤ A.layerSSNP a * B.layerSSNP b
    rw [hZ, hcomp, mul_comm (A.layerSSNP a)]
    exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _) (mul_le_mul hX hY (norm_nonneg _) (supFacts B b).2.2)
  · intro j hj
    let kn : Fin (L+R+1) := ⟨L+(j+1), by omega⟩
    let kb : Fin (R+1) := ⟨j+1, by omega⟩
    have hp : 0 < j+1 := by omega
    have hr : j+1 ≤ R := by omega
    change N.layerSSNP kn ≤ B.layerSSNP kb
    apply (supFacts N kn).2.1
    intro I J hI hJ
    exact le_trans (subTransport N B kn kb (Fs (j+1)) (F (j+1) hp)
      (wS (j+1) hp hr) I J) ((supFacts B kb).1 _ _ (admS (j+1) hp hr I hI) (admB (j+1) hp hr J hJ))
  /- @proof-region region.target-node.session.a6ebf76e05e07c7b end -/

end

end Statlib.Imported
