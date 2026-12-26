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
theorem vector_relu_compose_9571f88a : ∀ (d m q n1 n2 : ℕ)
    (N1 : VectorReLUNet d m n1) (N2 : VectorReLUNet m q n2),
    ∃ P : VectorReLUNet d q (n1 + n2),
      P.eval = N2.eval ∘ N1.eval ∧
      P.width ≤ max N1.width N2.width ∧
      P.ssnp ≤ N2.ssnp * N1.ssnp := by
  /- @proof-region region.target-node.session.ac546334a569ad59 begin -/
  intro d m q n1 n2 N1 N2
  let p (k : ℕ) := if k ≤ n1 then N1.p k else N2.p (k - n1)
  have hp1 (k : ℕ) (hk : k ≤ n1) : p k = N1.p k := if_pos hk
  have hp2 (k : ℕ) (hk : n1 < k) : p k = N2.p (k - n1) := if_neg (by omega)
  have hp2' (k : ℕ) (hk : 0 < k) : p (n1 + k) = N2.p k := by
    rw [hp2 _ (by omega), show n1 + k - n1 = k by omega]
  let a : Fin (n1 + 1) := ⟨n1, by omega⟩
  let b : Fin (n2 + 1) := ⟨0, by omega⟩
  let e : Fin (N2.p 0) ≃ Fin (N1.p (n1 + 1)) :=
    finCongr (N2.inputWidth.trans N1.outputWidth.symm)
  let W (i : Fin (N2.p 1)) (j : Fin (N1.p n1)) : ℝ :=
    ∑ t : Fin (N2.p 0), N2.weight b i t * N1.weight a (e t) j
  let B (i : Fin (N2.p 1)) : ℝ :=
    (∑ t : Fin (N2.p 0), N2.weight b i t * N1.bias a (e t)) + N2.bias b i
  have hs (k : ℕ) (h : n1 < k) : k + 1 - n1 = (k - n1) + 1 := by omega
  let w (k : Fin (n1 + n2 + 1)) : Matrix (Fin (p (k.val + 1))) (Fin (p k.val)) ℝ :=
    if h : k.val < n1 then
      fun i j => N1.weight ⟨k.val, by omega⟩ (Fin.cast (hp1 (k.val + 1) (by omega)) i)
        (Fin.cast (hp1 _ (by omega)) j)
    else if h' : k.val = n1 then
      fun i j => W (Fin.cast ((hp2 _ (by omega)).trans (congrArg N2.p (by omega))) i)
        (Fin.cast ((hp1 _ (by omega)).trans (congrArg N1.p h')) j)
    else
      fun i j => N2.weight ⟨k.val - n1, by omega⟩
        (Fin.cast ((hp2 _ (by omega)).trans (congrArg N2.p (hs _ (by omega)))) i)
        (Fin.cast (hp2 _ (by omega)) j)
  let c (k : Fin (n1 + n2 + 1)) : Fin (p (k.val + 1)) → ℝ :=
    if h : k.val < n1 then
      fun i => N1.bias ⟨k.val, by omega⟩ (Fin.cast (hp1 (k.val + 1) (by omega)) i)
    else if h' : k.val = n1 then
      fun i => B (Fin.cast ((hp2 _ (by omega)).trans (congrArg N2.p (by omega))) i)
    else
      fun i => N2.bias ⟨k.val - n1, by omega⟩
        (Fin.cast ((hp2 _ (by omega)).trans (congrArg N2.p (hs _ (by omega)))) i)
  let P : VectorReLUNet d q (n1 + n2) :=
    ⟨p, (hp1 0 (by omega)).trans N1.inputWidth,
      (hp2' (n2+1) (by omega)).trans N2.outputWidth, by
        intro k
        by_cases h : k.val ≤ n1
        · rw [show p k.val = N1.p k.val from hp1 _ h]
          exact N1.positiveWidth ⟨k.val, by omega⟩
        · rw [show p k.val = N2.p (k.val - n1) from hp2 _ (by omega)]
          exact N2.positiveWidth ⟨k.val - n1, by omega⟩, w, c⟩
  have hleft (k : Fin (n1+n2+1)) (hk : k.val < n1) :
      (∀ i j, P.weight k i j = N1.weight ⟨k.val, by omega⟩
        (Fin.cast (hp1 (k.val+1) (by omega)) i) (Fin.cast (hp1 k.val (by omega)) j)) ∧
      (∀ i, P.bias k i = N1.bias ⟨k.val, by omega⟩ (Fin.cast (hp1 (k.val+1) (by omega)) i)) := by
    constructor
    · intro i j
      change w k i j = _
      simp only [w, dif_pos hk]
    · intro i
      change c k i = _
      simp only [c, dif_pos hk]
  let s : Fin (n1+n2+1) := ⟨n1, by omega⟩
  have hsplice :
      (∀ i j, P.weight s i j = W (Fin.cast (hp2' 1 (by omega)) i)
        (Fin.cast (hp1 n1 le_rfl) j)) ∧
      (∀ i, P.bias s i = B (Fin.cast (hp2' 1 (by omega)) i)) := by
    constructor
    · intro i j
      change w s i j = _
      simp only [w, s, Nat.lt_irrefl, dif_neg, dif_pos, not_false_eq_true]
    · intro i
      change c s i = _
      simp only [c, s, Nat.lt_irrefl, dif_neg, dif_pos, not_false_eq_true]
  let r (k : ℕ) (hk : k ≤ n2) : Fin (n1+n2+1) := ⟨n1+k, by omega⟩
  have hright (k : ℕ) (hk : 0 < k) (hl : k ≤ n2) :
      (∀ i j, P.weight (r k hl) i j = N2.weight ⟨k, by omega⟩
        (Fin.cast (show p (n1+k+1) = N2.p (k+1) from
          (congrArg p (Nat.add_assoc n1 k 1)).trans (hp2' (k+1) (by omega))) i)
        (Fin.cast (hp2' k hk) j)) ∧
      (∀ i, P.bias (r k hl) i = N2.bias ⟨k, by omega⟩
        (Fin.cast (show p (n1+k+1) = N2.p (k+1) from
          (congrArg p (Nat.add_assoc n1 k 1)).trans (hp2' (k+1) (by omega))) i)) := by
    have hh : ¬ (r k hl).val < n1 := by change ¬ n1+k < n1; omega
    have hh' : ¬ (r k hl).val = n1 := by change ¬ n1+k = n1; omega
    have he : (r k hl).val - n1 = k := by change n1 + k - n1 = k; omega
    have ht : (r k hl).val - n1 ≤ n2 := by rw [he]; exact hl
    constructor
    · intro i j
      change w (r k hl) i j = _
      simp only [w, dif_neg hh, dif_neg hh']
      let f (t : ℕ) (hr : t ≤ n2) (hi : p (n1+k+1) = N2.p (t+1))
          (hj : p (n1+k) = N2.p t) :=
        N2.weight ⟨t, by omega⟩ (Fin.cast hi i) (Fin.cast hj j)
      change f ((r k hl).val - n1) ht _ _ = f k hl _ _
      congr 1
    · intro i
      change c (r k hl) i = _
      simp only [c, dif_neg hh, dif_neg hh']
      let f (t : ℕ) (hr : t ≤ n2) (hi : p (n1+k+1) = N2.p (t+1)) :=
        N2.bias ⟨t, by omega⟩ (Fin.cast hi i)
      change f ((r k hl).val - n1) ht _ = f k hl _
      congr 1
  have hevalL (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ n1) (i : Fin (P.p k)) :
      P.hiddenEval x k (by omega) i = N1.hiddenEval x k hk (Fin.cast (hp1 k hk) i) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hh := hleft ⟨k, by omega⟩ (show k < n1 by omega)
      simp only [VectorReLUNet.hiddenEval, VectorReLUNet.affine, hh.1, hh.2, ih (by omega)]
      have hh' := Equiv.sum_comp (finCongr (hp1 k (by omega)))
        (fun j => N1.weight ⟨k, by omega⟩ (Fin.cast (hp1 (k+1) hk) i) j *
          N1.hiddenEval x k (by omega) j)
      simp only [finCongr_apply] at hh'
      rw [hh']
  have hevalS (x : Fin d → ℝ) (i : Fin (P.p (n1+1))) :
      P.affine s (P.hiddenEval x n1 (by omega)) i =
        N2.affine b (fun t => N1.eval x (Fin.cast N2.inputWidth t))
          (Fin.cast (hp2' 1 (by omega)) i) := by
    let ii := Fin.cast (hp2' 1 (by omega)) i
    simp only [VectorReLUNet.affine, hsplice.1, hsplice.2, hevalL x n1 le_rfl]
    have hh := Equiv.sum_comp (finCongr (hp1 n1 le_rfl))
      (fun j => W ii j * N1.hiddenEval x n1 le_rfl j)
    simp only [finCongr_apply, ii] at hh
    rw [hh]
    simp only [W, B, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_add,
      VectorReLUNet.eval, VectorReLUNet.affine]
    rw [Finset.sum_comm]
    simp only [mul_assoc, Fin.cast_cast, e, finCongr_apply]
    ring
  have hevalR (x : Fin d → ℝ) (k : ℕ) (hk : 0 < k) (hl : k ≤ n2)
      (i : Fin (P.p (n1+k))) :
      P.hiddenEval x (n1+k) (by omega) i =
        N2.hiddenEval (N1.eval x) k hl (Fin.cast (hp2' k hk) i) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k = 0
      · subst k
        change max (P.affine s (P.hiddenEval x n1 (by omega)) i) 0 = _
        rw [hevalS]
        rfl
      · change max (P.affine (r k (by omega)) (P.hiddenEval x (n1+k) (by omega)) i) 0 = _
        simp only [VectorReLUNet.hiddenEval, VectorReLUNet.affine,
          (hright k (by omega) (by omega)).1, (hright k (by omega) (by omega)).2, ih (by omega) (by omega)]
        have hh := Equiv.sum_comp (finCongr (hp2' k (by omega)))
          (fun j => N2.weight ⟨k, by omega⟩ (Fin.cast (hp2' (k+1) hk) i) j *
            N2.hiddenEval (N1.eval x) k (by omega) j)
        simp only [finCongr_apply] at hh
        rw [hh]
  refine ⟨P, ?_, ?_, ?_⟩
  · funext x i
    by_cases h : n2 = 0
    · subst n2
      exact hevalS x (Fin.cast P.outputWidth.symm i)
    · change P.affine (r n2 le_rfl) (P.hiddenEval x (n1+n2) le_rfl)
          (Fin.cast P.outputWidth.symm i) = N2.eval (N1.eval x) i
      conv_rhs => rw [VectorReLUNet.eval]
      simp only [VectorReLUNet.affine, (hright n2 (by omega) le_rfl).1,
        (hright n2 (by omega) le_rfl).2, hevalR x n2 (by omega) le_rfl]
      let ii := Fin.cast P.outputWidth.symm i
      have hh := Equiv.sum_comp (finCongr (hp2' n2 (by omega)))
        (fun j => N2.weight ⟨n2, by omega⟩ (Fin.cast ((congrArg p (Nat.add_assoc n1 n2 1)).trans
          (hp2' (n2+1) (by omega))) ii) j * N2.hiddenEval (N1.eval x) n2 le_rfl j)
      simp only [finCongr_apply, ii] at hh
      rw [hh]
      rfl
  · unfold VectorReLUNet.width
    apply Finset.sup_le
    intro k _
    change p k.val ≤ max N1.width N2.width
    by_cases h : k.val ≤ n1
    · rw [hp1 _ h]
      exact le_trans (Finset.le_sup (f := fun k : Fin (n1+2) => N1.p k.val)
        (Finset.mem_univ ⟨k.val, by omega⟩)) (le_max_left _ _)
    · rw [hp2 _ (by omega)]
      exact le_trans (Finset.le_sup (f := fun k : Fin (n2+2) => N2.p k.val)
        (Finset.mem_univ ⟨k.val - n1, by omega⟩)) (le_max_right _ _)
  · classical
    let S {D Q L : ℕ} (N : VectorReLUNet D Q L) (k : Fin (L+1)) : Set ℝ :=
      {a | ∃ I J, N.admissible (k.val+1) I ∧ N.admissible k.val J ∧ a = N.submatrixNorm k I J}
    have hbounded {D Q L : ℕ} (N : VectorReLUNet D Q L) (k : Fin (L+1)) : BddAbove (S N k) := by
      apply Set.Finite.bddAbove
      apply Set.Finite.subset (Set.finite_range (fun a :
        Finset (Fin (N.p (k.val+1))) × Finset (Fin (N.p k.val)) => N.submatrixNorm k a.1 a.2))
      rintro _ ⟨I, J, _, _, rfl⟩
      exact ⟨(I,J), rfl⟩
    have hnonempty {D Q L : ℕ} (N : VectorReLUNet D Q L) (k : ℕ) (hk : k ≤ L+1) :
        ∃ I, N.admissible k I := by
      cases k with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ k =>
        by_cases h : k < L
        · let i : Fin (N.p (k+1)) := ⟨0, N.positiveWidth ⟨k+1, by omega⟩⟩
          refine ⟨{i}, ?_⟩
          simp only [VectorReLUNet.admissible, dif_pos h, Finset.mem_singleton]
          rintro _ _ rfl rfl hne
          exact (hne rfl).elim
        · exact ⟨Finset.univ, by simp only [VectorReLUNet.admissible, dif_neg h]⟩
    have hle {D Q L : ℕ} (N : VectorReLUNet D Q L) (k : Fin (L+1)) (I J)
        (hI : N.admissible (k.val+1) I) (hJ : N.admissible k.val J) :
        N.submatrixNorm k I J ≤ N.layerSSNP k :=
      le_csSup (hbounded N k) (show N.submatrixNorm k I J ∈ S N k from ⟨I,J,hI,hJ,rfl⟩)
    have hupper {D Q L : ℕ} (N : VectorReLUNet D Q L) (k : Fin (L+1)) (C : ℝ)
        (h : ∀ I J, N.admissible (k.val+1) I → N.admissible k.val J → N.submatrixNorm k I J ≤ C) :
        N.layerSSNP k ≤ C := by
      obtain ⟨I, hI⟩ := hnonempty N (k.val+1) (by omega)
      obtain ⟨J, hJ⟩ := hnonempty N k.val (by omega)
      change sSup (S N k) ≤ C
      apply csSup_le (show (S N k).Nonempty from ⟨_, I,J,hI,hJ,rfl⟩)
      rintro _ ⟨I', J', hI', hJ', rfl⟩
      exact h I' J' hI' hJ'
    have hpos {D Q L : ℕ} (N : VectorReLUNet D Q L) (k : Fin (L+1)) : 0 ≤ N.layerSSNP k := by
      obtain ⟨I, hI⟩ := hnonempty N (k.val+1) (by omega)
      obtain ⟨J, hJ⟩ := hnonempty N k.val (by omega)
      refine le_trans ?_ (hle N k I J hI hJ)
      unfold VectorReLUNet.submatrixNorm
      split
      · exact le_rfl
      · exact norm_nonneg _
    let mn {A C : Type} [Fintype A] [Fintype C] [DecidableEq C] (M : Matrix A C ℝ) :=
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖
    have hreindex {A C A' C' : Type} [Fintype A] [Fintype C] [Fintype A'] [Fintype C']
        [DecidableEq C] [DecidableEq C'] (ea : A ≃ A') (ec : C ≃ C') (M : Matrix A' C' ℝ) :
        mn (M.submatrix ea ec) ≤ mn M := by
      let u := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ec
      let v := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ea.symm
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      have hv : Matrix.toEuclideanLin (M.submatrix ea ec) x = v (Matrix.toEuclideanLin M (u x)) := by
        apply WithLp.ofLp_injective 2
        rw [Matrix.ofLp_toEuclideanLin_apply, LinearIsometryEquiv.piLpCongrLeft_apply]
        funext i
        have hh := Equiv.sum_comp ec (fun j => M (ea i) j * (u x).ofLp j)
        change (∑ j, M (ea i) (ec j) * x.ofLp j) = ∑ j, M (ea i) j * (u x).ofLp j
        convert hh using 1
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        have hu := congrFun (LinearIsometryEquiv.piLpCongrLeft_apply (𝕜 := ℝ) ec x) (ec j)
        change (u x).ofLp (ec j) = x.ofLp (ec.symm (ec j)) at hu
        simpa using hu.symm
      change ‖Matrix.toEuclideanLin (M.submatrix ea ec) x‖ ≤ _
      rw [hv, v.norm_map, ← u.norm_map x]
      exact (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)).le_opNorm (u x)
    have hmul {A C D : Type} [Fintype A] [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]
        (M : Matrix A C ℝ) (K : Matrix C D ℝ) : mn (M * K) ≤ mn M * mn K := by
      let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
      let R := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin K)
      have hcomp : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (M * K)) = T.comp R := by
        ext x i
        change (Matrix.toEuclideanLin (M * K) x).ofLp i =
          (Matrix.toEuclideanLin M (Matrix.toEuclideanLin K x)).ofLp i
        simp only [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec_mulVec]
      change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (M * K))‖ ≤ ‖T‖ * ‖R‖
      rw [hcomp]
      exact T.opNorm_comp_le R
    have hmem {A C : Type} (f : A ≃ C) (I : Finset A) (i : A) :
        i ∈ I ↔ f i ∈ I.map f.toEmbedding := by
      constructor
      · intro hi
        exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
      · intro hi
        obtain ⟨j, hj, h⟩ := Finset.mem_map.mp hi
        exact f.injective h ▸ hj
    let sel {A C : Type} (f : A ≃ C) (I : Finset A) :=
      Equiv.subtypeEquiv f (hmem f I)
    have hcopy {D Q L D' Q' L' : ℕ} (U : VectorReLUNet D Q L) (V : VectorReLUNet D' Q' L')
        (k : Fin (L+1)) (k' : Fin (L'+1))
        (f : Fin (U.p (k.val+1)) ≃ Fin (V.p (k'.val+1)))
        (g : Fin (U.p k.val) ≃ Fin (V.p k'.val))
        (hw : ∀ i j, U.weight k i j = V.weight k' (f i) (g j))
        (hf : ∀ I, U.admissible (k.val+1) I → V.admissible (k'.val+1) (I.map f.toEmbedding))
        (hg : ∀ J, U.admissible k.val J → V.admissible k'.val (J.map g.toEmbedding)) :
        U.layerSSNP k ≤ V.layerSSNP k' := by
      apply hupper
      intro I J hI hJ
      by_cases h : I = ∅ ∨ J = ∅
      · simpa only [VectorReLUNet.submatrixNorm, if_pos h] using hpos V k'
      · refine le_trans ?_ (hle V k' _ _ (hf I hI) (hg J hJ))
        simp only [VectorReLUNet.submatrixNorm, Finset.map_eq_empty, if_neg h]
        let M := (V.weight k').submatrix
          (fun i : {i // i ∈ I.map f.toEmbedding} => i.val)
          (fun j : {j // j ∈ J.map g.toEmbedding} => j.val)
        have hm : (U.weight k).submatrix (fun i : {i // i ∈ I} => i.val)
            (fun j : {j // j ∈ J} => j.val) = M.submatrix (sel f I) (sel g J) := by
          ext i j
          exact hw i.val j.val
        rw [hm]
        exact hreindex (sel f I) (sel g J) M
    have hopen {D Q L D' Q' L' : ℕ} (U : VectorReLUNet D Q L) (V : VectorReLUNet D' Q' L')
        (k k' : ℕ) (hk : k < L) (hk' : k' < L')
        (f : Fin (U.p (k+1)) ≃ Fin (V.p (k'+1)))
        (hop : ∀ i j : Fin (U.p (k+1)),
          (V.weight ⟨k', by omega⟩ (f i), V.bias ⟨k', by omega⟩ (f i)) =
          (-V.weight ⟨k', by omega⟩ (f j), -V.bias ⟨k', by omega⟩ (f j)) →
          (U.weight ⟨k, by omega⟩ i, U.bias ⟨k, by omega⟩ i) =
          (-U.weight ⟨k, by omega⟩ j, -U.bias ⟨k, by omega⟩ j))
        (I) (hI : U.admissible (k+1) I) :
        V.admissible (k'+1) (I.map f.toEmbedding) := by
      simp only [VectorReLUNet.admissible, dif_pos hk, dif_pos hk'] at hI ⊢
      intro i j hi hj hne h
      obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
      exact hI i' j' hi' hj' (fun he => hne (congrArg f he)) (hop i' j' h)
    have hclose {D Q L D' Q' L' : ℕ} (U : VectorReLUNet D Q L) (V : VectorReLUNet D' Q' L')
        (k k' : ℕ) (hk : ¬ k < L) (hk' : ¬ k' < L')
        (f : Fin (U.p (k+1)) ≃ Fin (V.p (k'+1)))
        (I) (hI : U.admissible (k+1) I) :
        V.admissible (k'+1) (I.map f.toEmbedding) := by
      simp only [VectorReLUNet.admissible, dif_neg hk, dif_neg hk'] at hI ⊢
      rw [hI, Finset.map_univ_equiv]
    have hcopied {D Q L D' Q' L' : ℕ} (U : VectorReLUNet D Q L) (V : VectorReLUNet D' Q' L')
        (k k' : ℕ) (hk : k ≤ L) (hk' : k' ≤ L') (ht : k < L ↔ k' < L')
        (f : Fin (U.p (k+1)) ≃ Fin (V.p (k'+1))) (g : Fin (U.p k) ≃ Fin (V.p k'))
        (hw : ∀ i j, U.weight ⟨k, by omega⟩ i j = V.weight ⟨k', by omega⟩ (f i) (g j))
        (hb : ∀ i, U.bias ⟨k, by omega⟩ i = V.bias ⟨k', by omega⟩ (f i))
        (I) (hI : U.admissible (k+1) I) : V.admissible (k'+1) (I.map f.toEmbedding) := by
      by_cases h : k < L
      · refine hopen U V k k' h (ht.mp h) f ?_ I hI
        intro i j he
        apply Prod.ext
        · funext t
          have he' := congrFun (congrArg Prod.fst he) (g t)
          change U.weight ⟨k, by omega⟩ i t = -U.weight ⟨k, by omega⟩ j t
          rw [hw, hw]
          exact he'
        · change U.bias ⟨k, by omega⟩ i = -U.bias ⟨k, by omega⟩ j
          rw [hb, hb]
          exact congrArg Prod.snd he
      · exact hclose U V k k' h (fun h' => h (ht.mpr h')) f I hI
    let fL (k : ℕ) (hk : k ≤ n1) : Fin (P.p k) ≃ Fin (N1.p k) := finCongr (hp1 k hk)
    let fR (k : ℕ) (hk : 0 < k) : Fin (P.p (n1+k)) ≃ Fin (N2.p k) := finCongr (hp2' k hk)
    have hadL (k : ℕ) (hk : k ≤ n1) (I) (hI : P.admissible k I) :
        N1.admissible k (I.map (fL k hk).toEmbedding) := by
      cases k with
      | zero =>
        change I = Finset.univ at hI
        change I.map (fL 0 hk).toEmbedding = Finset.univ
        rw [hI, Finset.map_univ_equiv]
      | succ k =>
        have h := hleft ⟨k, by omega⟩ (show k < n1 by omega)
        exact hcopied P N1 k k (by omega) (by omega) (by omega) (fL (k+1) hk)
          (fL k (by omega)) h.1 h.2 I hI
    have hadS (I) (hI : P.admissible (n1+1) I) :
        N2.admissible 1 (I.map (fR 1 (by omega)).toEmbedding) := by
      by_cases h : 0 < n2
      · refine hopen P N2 n1 0 (by omega) h (fR 1 (by omega)) ?_ I hI
        intro i j he
        have hw (t : Fin (N2.p 0)) : N2.weight b (fR 1 (by omega) i) t =
            -N2.weight b (fR 1 (by omega) j) t := congrFun (congrArg Prod.fst he) t
        have hb : N2.bias b (fR 1 (by omega) i) = -N2.bias b (fR 1 (by omega) j) := congrArg Prod.snd he
        apply Prod.ext
        · funext t
          change P.weight s i t = -P.weight s j t
          rw [hsplice.1, hsplice.1]
          change W (fR 1 (by omega) i) _ = -W (fR 1 (by omega) j) _
          simp only [W, hw, neg_mul, Finset.sum_neg_distrib]
        · change P.bias s i = -P.bias s j
          rw [hsplice.2, hsplice.2]
          change B (fR 1 (by omega) i) = -B (fR 1 (by omega) j)
          simp only [B, hw, hb, neg_mul, Finset.sum_neg_distrib]
          ring
      · exact hclose P N2 n1 0 (by omega) h (fR 1 (by omega)) I hI
    have hadR (k : ℕ) (hk : 0 < k) (hl : k ≤ n2+1) (I) (hI : P.admissible (n1+k) I) :
        N2.admissible k (I.map (fR k hk).toEmbedding) := by
      cases k with
      | zero => omega
      | succ k =>
        by_cases h : k = 0
        · subst k
          exact hadS I hI
        · have hh := hright k (by omega) (by omega)
          exact hcopied P N2 (n1+k) k (by omega) (by omega) (by omega) (fR (k+1) hk)
            (fR k (by omega)) hh.1 hh.2 I hI
    have hLL (k : Fin n1) : P.layerSSNP (Fin.castAdd (n2+1) k) ≤ N1.layerSSNP k.castSucc := by
      have hk : k.val < n1 := k.isLt
      have hh := hleft (Fin.castAdd (n2+1) k) (show k.val < n1 from hk)
      exact hcopy P N1 _ _ (fL (k.val+1) (by omega)) (fL k.val (by omega)) hh.1
        (hadL (k.val+1) (by omega)) (hadL k.val (by omega))
    have hRR (k : ℕ) (hk : 0 < k) (hl : k ≤ n2) :
        P.layerSSNP (r k hl) ≤ N2.layerSSNP ⟨k, by omega⟩ := by
      exact hcopy P N2 _ _ (fR (k+1) (by omega)) (fR k hk) (hright k hk hl).1
        (hadR (k+1) (by omega) (by omega)) (hadR k hk (by omega))
    have hSS : P.layerSSNP s ≤ N2.layerSSNP b * N1.layerSSNP a := by
      apply hupper
      intro I J hI hJ
      by_cases h : I = ∅ ∨ J = ∅
      · simpa only [VectorReLUNet.submatrixNorm, if_pos h] using
          mul_nonneg (hpos N2 b) (hpos N1 a)
      have hi : I ≠ ∅ := fun he => h (Or.inl he)
      have hj : J ≠ ∅ := fun he => h (Or.inr he)
      let f := fR 1 (by omega)
      let g := fL n1 le_rfl
      let I' := I.map f.toEmbedding
      let J' := J.map g.toEmbedding
      let U : Finset (Fin (N2.p 0)) := Finset.univ
      let V : Finset (Fin (N1.p (n1+1))) := Finset.univ
      have hU : U ≠ ∅ := by
        let t : Fin (N2.p 0) := ⟨0, N2.positiveWidth ⟨0, by omega⟩⟩
        have ht : t ∈ U := Finset.mem_univ t
        intro he
        simpa [he] using ht
      have hV : V ≠ ∅ := by
        let t : Fin (N1.p (n1+1)) := ⟨0, N1.positiveWidth ⟨n1+1, by omega⟩⟩
        have ht : t ∈ V := Finset.mem_univ t
        intro he
        simpa [he] using ht
      let E : {t // t ∈ U} ≃ {t // t ∈ V} := e.subtypeEquiv (by intro t; simp [U,V])
      let F : {t // t ∈ U} ≃ Fin (N2.p 0) :=
        ⟨Subtype.val, fun t => ⟨t, Finset.mem_univ t⟩, fun _ => rfl, fun _ => rfl⟩
      let M := (N2.weight b).submatrix (fun i : {i // i ∈ I'} => i.val)
        (fun t : {t // t ∈ U} => t.val)
      let K := (N1.weight a).submatrix (fun t : {t // t ∈ V} => t.val)
        (fun j : {j // j ∈ J'} => j.val)
      let M' := M.submatrix (sel f I) (Equiv.refl {t // t ∈ U})
      let K' := K.submatrix E (sel g J)
      have hm : (P.weight s).submatrix (fun i : {i // i ∈ I} => i.val)
          (fun j : {j // j ∈ J} => j.val) = M' * K' := by
        ext i j
        rw [Matrix.mul_apply]
        change P.weight s i.val j.val = ∑ t : {t // t ∈ U},
          N2.weight b (f i.val) t.val * N1.weight a (e t.val) (g j.val)
        rw [hsplice.1]
        exact (Equiv.sum_comp F (fun t => N2.weight b (f i.val) t *
          N1.weight a (e t) (g j.val))).symm
      have hm0 : N2.submatrixNorm b I' U = mn M := by
        simp only [VectorReLUNet.submatrixNorm, I', Finset.map_eq_empty, hi, hU, or_self, if_false]
        rfl
      have hk0 : N1.submatrixNorm a V J' = mn K := by
        simp only [VectorReLUNet.submatrixNorm, J', Finset.map_eq_empty, hj, hV, or_self, if_false]
        rfl
      have hm1 : mn M ≤ N2.layerSSNP b := by
        rw [← hm0]
        exact hle N2 b I' U (hadS I hI) rfl
      have hk1 : mn K ≤ N1.layerSSNP a := by
        rw [← hk0]
        exact hle N1 a V J' (by
          simp only [VectorReLUNet.admissible, a, Nat.lt_irrefl, dif_neg, not_false_eq_true]
          rfl) (hadL n1 le_rfl J hJ)
      simp only [VectorReLUNet.submatrixNorm, if_neg h, hm]
      calc
        mn (M' * K') ≤ mn M' * mn K' := hmul M' K'
        _ ≤ N2.layerSSNP b * N1.layerSSNP a :=
          mul_le_mul (le_trans (hreindex _ _ M) hm1) (le_trans (hreindex _ _ K) hk1)
            (norm_nonneg _) (hpos N2 b)
    unfold VectorReLUNet.ssnp
    change (∏ k : Fin (n1 + (n2+1)), P.layerSSNP k) ≤
      (∏ k, N2.layerSSNP k) * ∏ k, N1.layerSSNP k
    rw [Fin.prod_univ_add (a := n1) (b := n2+1) (f := fun k => P.layerSSNP k)]
    simp only [Fin.prod_univ_succ (f := fun i => P.layerSSNP (Fin.natAdd n1 i)),
      Fin.prod_univ_succ (f := N2.layerSSNP), Fin.prod_univ_castSucc (f := N1.layerSSNP)]
    have hpl : (∏ i : Fin n1, P.layerSSNP (Fin.castAdd (n2+1) i)) ≤
        ∏ i : Fin n1, N1.layerSSNP i.castSucc :=
      Finset.prod_le_prod (fun i _ => hpos P _) (fun i _ => hLL i)
    have hpr : (∏ i : Fin n2, P.layerSSNP (Fin.natAdd n1 i.succ)) ≤
        ∏ i : Fin n2, N2.layerSSNP i.succ :=
      Finset.prod_le_prod (fun i _ => hpos P _) (fun i _ =>
        hRR (i.val+1) (by omega) (by have hh := i.isLt; omega))
    change (∏ i : Fin n1, P.layerSSNP (Fin.castAdd (n2+1) i)) *
        (P.layerSSNP s * ∏ i : Fin n2, P.layerSSNP (Fin.natAdd n1 i.succ)) ≤ _
    calc
      _ ≤ (∏ i : Fin n1, N1.layerSSNP i.castSucc) *
          ((N2.layerSSNP b * N1.layerSSNP a) * ∏ i : Fin n2, N2.layerSSNP i.succ) := by
        exact mul_le_mul hpl (mul_le_mul hSS hpr
          (Finset.prod_nonneg (fun i _ => hpos P _))
          (mul_nonneg (hpos N2 b) (hpos N1 a)))
          (mul_nonneg (hpos P s) (Finset.prod_nonneg (fun i _ => hpos P _)))
          (Finset.prod_nonneg (fun i _ => hpos N1 _))
      _ = _ := by
        change (∏ i : Fin n1, N1.layerSSNP i.castSucc) *
          ((N2.layerSSNP b * N1.layerSSNP a) * ∏ i : Fin n2, N2.layerSSNP i.succ) =
          (N2.layerSSNP b * ∏ i : Fin n2, N2.layerSSNP i.succ) *
            ((∏ i : Fin n1, N1.layerSSNP i.castSucc) * N1.layerSSNP a)
        ring
  /- @proof-region region.target-node.session.ac546334a569ad59 end -/

end

end Statlib.Imported
