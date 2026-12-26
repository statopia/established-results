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
theorem vector_relu_parallel_aa7d8e73 : ∀ (m n : ℕ) (hm : 0 < m)
    (d q : Fin m → ℕ) (N : (j : Fin m) → VectorReLUNet (d j) (q j) n),
    let iota (v : Fin m → ℕ) (j : Fin m) (i : Fin (v j)) : Fin (∑ a : Fin m, v a) :=
      finSigmaFinEquiv (n := v) ⟨j, i⟩
    ∃ P : VectorReLUNet (∑ j : Fin m, d j) (∑ j : Fin m, q j) n,
      (∀ (x : Fin (∑ j : Fin m, d j) → ℝ) (j : Fin m) (i : Fin (q j)),
        P.eval x (iota q j i) = (N j).eval (x ∘ iota d j) i) ∧
      P.width ≤ ∑ j : Fin m, (N j).width ∧
      (∀ k : Fin (n + 1),
        P.layerSSNP k ≤ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun j : Fin m => (N j).layerSSNP k)) := by
  /- @proof-region region.target-node.session.0d617348ce6ab092 begin -/
  intro m n hm d q N iota
  classical
  let p := fun k : ℕ => ∑ j : Fin m, (N j).p k
  let e (k : ℕ) : (Σ j : Fin m, Fin ((N j).p k)) ≃ Fin (p k) := finSigmaFinEquiv
  let W (k : Fin (n + 1)) (r : Σ j : Fin m, Fin ((N j).p (k.val + 1)))
      (c : Σ j : Fin m, Fin ((N j).p k.val)) : ℝ :=
    if h : c.1 = r.1 then (N r.1).weight k r.2 (h ▸ c.2) else 0
  have hd : p 0 = ∑ j : Fin m, d j := by simp [p, VectorReLUNet.inputWidth]
  have hq : p (n + 1) = ∑ j : Fin m, q j := by simp [p, VectorReLUNet.outputWidth]
  let P : VectorReLUNet (∑ j : Fin m, d j) (∑ j : Fin m, q j) n :=
    { p := p
      inputWidth := hd
      outputWidth := hq
      positiveWidth := fun k => Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨⟨0, hm⟩, Finset.mem_univ _, (N ⟨0, hm⟩).positiveWidth k⟩
      weight := fun k r c => W k ((e (k.val + 1)).symm r) ((e k.val).symm c)
      bias := fun k r => (N ((e (k.val + 1)).symm r).1).bias k ((e (k.val + 1)).symm r).2 }
  have hweight (k : Fin (n + 1)) (j l : Fin m) (r : Fin ((N j).p (k.val + 1)))
      (c : Fin ((N l).p k.val)) :
      P.weight k (e (k.val + 1) ⟨j, r⟩) (e k.val ⟨l, c⟩) = W k ⟨j, r⟩ ⟨l, c⟩ := by
    change W k ((e (k.val + 1)).symm (e (k.val + 1) ⟨j, r⟩))
      ((e k.val).symm (e k.val ⟨l, c⟩)) = _
    simp
  have hbias (k : Fin (n + 1)) (j : Fin m) (r : Fin ((N j).p (k.val + 1))) :
      P.bias k (e (k.val + 1) ⟨j, r⟩) = (N j).bias k r := by
    change (N ((e (k.val + 1)).symm (e (k.val + 1) ⟨j, r⟩)).1).bias k
      ((e (k.val + 1)).symm (e (k.val + 1) ⟨j, r⟩)).2 = _
    have h : (e (k.val + 1)).symm (e (k.val + 1) ⟨j, r⟩) = ⟨j, r⟩ :=
      (e (k.val + 1)).symm_apply_apply _
    exact congrArg (fun s : Σ l : Fin m, Fin ((N l).p (k.val + 1)) => (N s.1).bias k s.2) h
  have haff (k : Fin (n + 1)) (z : Fin (p k.val) → ℝ) (j : Fin m)
      (r : Fin ((N j).p (k.val + 1))) :
      P.affine k z (e (k.val + 1) ⟨j, r⟩) =
        (N j).affine k (fun c => z (e k.val ⟨j, c⟩)) r := by
    unfold VectorReLUNet.affine
    rw [hbias]
    congr 1
    rw [← (e k.val).sum_comp (fun c => P.weight k (e (k.val + 1) ⟨j, r⟩) c * z c),
      Fintype.sum_sigma]
    rw [Finset.sum_eq_single j]
    · simp [hweight, W]
    · intro l _ hlj
      simp [hweight, W, hlj]
    · simp
  have hend (v w : Fin m → ℕ) (h : ∀ j, v j = w j) (H : (∑ j, v j) = ∑ j, w j)
      (j : Fin m) (i : Fin (v j)) :
      Fin.cast H (iota v j i) = iota w j (Fin.cast (h j) i) := by
    have hw : v = w := funext h
    subst w
    rfl
  have hhidden (x : Fin (∑ j : Fin m, d j) → ℝ) (k : ℕ) (hk : k ≤ n)
      (j : Fin m) (r : Fin ((N j).p k)) :
      P.hiddenEval x k hk (e k ⟨j, r⟩) =
        (N j).hiddenEval (x ∘ iota d j) k hk r := by
    induction k with
    | zero =>
      change x (Fin.cast hd (iota (fun l => (N l).p 0) j r)) =
        x (iota d j (Fin.cast (N j).inputWidth r))
      rw [hend _ _ (fun l => (N l).inputWidth) hd]
    | succ k ih =>
      simp only [VectorReLUNet.hiddenEval, haff]
      congr 2
      funext c
      exact ih (by omega) c
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x j i
    let r := Fin.cast (N j).outputWidth.symm i
    have hr : Fin.cast hq (e (n + 1) ⟨j, r⟩) = iota q j i := by
      change Fin.cast hq (iota (fun l => (N l).p (n + 1)) j r) = _
      rw [hend _ _ (fun l => (N l).outputWidth) hq]
      congr 1
    have hrc : Fin.cast hq.symm (iota q j i) = e (n + 1) ⟨j, r⟩ := by
      rw [← hr]
      rfl
    unfold VectorReLUNet.eval
    change P.affine ⟨n, Nat.lt_succ_self n⟩ _ (Fin.cast hq.symm (iota q j i)) =
      (N j).affine ⟨n, Nat.lt_succ_self n⟩ _ r
    rw [hrc, haff]
    congr 1
    funext c
    exact hhidden x n le_rfl j c
  · unfold VectorReLUNet.width
    apply Finset.sup_le
    intro k _
    change (∑ j : Fin m, (N j).p k.val) ≤ ∑ j : Fin m, (N j).width
    apply Finset.sum_le_sum
    intro j _
    exact Finset.le_sup (f := fun l : Fin (n + 2) => (N j).p l.val) (Finset.mem_univ k)
  · intro k
    let pull (a : ℕ) (I : Finset (Fin (p a))) (j : Fin m) : Finset (Fin ((N j).p a)) :=
      Finset.univ.filter (fun i => e a ⟨j, i⟩ ∈ I)
    have mpull (a : ℕ) (I : Finset (Fin (p a))) (j : Fin m) (i : Fin ((N j).p a)) :
        i ∈ pull a I j ↔ e a ⟨j, i⟩ ∈ I := by simp [pull]
    have fullPull (a : ℕ) (j : Fin m) : pull a Finset.univ j = Finset.univ := by
      ext i
      simp [mpull]
    have admPull (a : ℕ) (I : Finset (Fin (p a))) (hI : P.admissible a I) (j : Fin m) :
        (N j).admissible a (pull a I j) := by
      cases a with
      | zero =>
        change I = Finset.univ at hI
        subst I
        exact fullPull 0 j
      | succ a =>
        simp only [VectorReLUNet.admissible] at hI ⊢
        by_cases ha : a < n
        · simp only [dif_pos ha] at hI ⊢
          intro u v hu hv huv hopp
          let b : Fin (n + 1) := ⟨a, Nat.lt_succ_of_lt ha⟩
          have hne : e (a + 1) ⟨j, u⟩ ≠ e (a + 1) ⟨j, v⟩ := by
            intro he
            have hs := (e (a + 1)).injective he
            exact huv (eq_of_heq (Sigma.mk.inj_iff.mp hs).2)
          apply hI _ _ ((mpull _ _ _ _).mp hu) ((mpull _ _ _ _).mp hv) hne
          have hw : (N j).weight b u = -(N j).weight b v := congrArg Prod.fst hopp
          have hb : (N j).bias b u = -(N j).bias b v := congrArg Prod.snd hopp
          congr 1
          · funext c
            obtain ⟨⟨l, t⟩, rfl⟩ := (e a).surjective c
            change P.weight b (e (a + 1) ⟨j, u⟩) (e a ⟨l, t⟩) =
              -P.weight b (e (a + 1) ⟨j, v⟩) (e a ⟨l, t⟩)
            rw [hweight, hweight]
            by_cases hl : l = j
            · subst l
              simpa [W] using congrFun hw t
            · simp [W, hl]
          · change P.bias b (e (a + 1) ⟨j, u⟩) = -P.bias b (e (a + 1) ⟨j, v⟩)
            rw [hbias b j u, hbias b j v]
            exact hb
        · simp only [dif_neg ha] at hI ⊢
          rw [hI, fullPull]
    have admExists {D Q : ℕ} (A : VectorReLUNet D Q n) (a : ℕ) :
        ∃ I : Finset (Fin (A.p a)), A.admissible a I := by
      cases a with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ a =>
        by_cases ha : a < n
        · exact ⟨∅, by simp [VectorReLUNet.admissible, ha]⟩
        · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, ha]⟩
    have subNonneg {D Q : ℕ} (A : VectorReLUNet D Q n)
        (I : Finset (Fin (A.p (k.val + 1)))) (J : Finset (Fin (A.p k.val))) :
        0 ≤ A.submatrixNorm k I J := by
      unfold VectorReLUNet.submatrixNorm
      split <;> positivity
    have subLe {D Q : ℕ} (A : VectorReLUNet D Q n)
        (I : Finset (Fin (A.p (k.val + 1)))) (J : Finset (Fin (A.p k.val)))
        (hI : A.admissible (k.val + 1) I) (hJ : A.admissible k.val J) :
        A.submatrixNorm k I J ≤ A.layerSSNP k := by
      unfold VectorReLUNet.layerSSNP
      apply le_csSup
      · apply Set.Finite.bddAbove
        refine (Set.finite_range (fun s : Finset (Fin (A.p (k.val + 1))) ×
          Finset (Fin (A.p k.val)) => A.submatrixNorm k s.1 s.2)).subset ?_
        rintro a ⟨S, T, _, _, rfl⟩
        exact ⟨(S, T), rfl⟩
      · exact ⟨I, J, hI, hJ, rfl⟩
    let M := Finset.univ.sup' ⟨(⟨0, hm⟩ : Fin m), Finset.mem_univ _⟩
      (fun j : Fin m => (N j).layerSSNP k)
    have leM (j : Fin m) : (N j).layerSSNP k ≤ M :=
      Finset.le_sup' (fun j : Fin m => (N j).layerSSNP k) (Finset.mem_univ j)
    have Mnonneg : 0 ≤ M := by
      let j : Fin m := ⟨0, hm⟩
      obtain ⟨I, hI⟩ := admExists (N j) (k.val + 1)
      obtain ⟨J, hJ⟩ := admExists (N j) k.val
      exact (subNonneg (N j) I J).trans ((subLe (N j) I J hI hJ).trans (leM j))
    change P.layerSSNP k ≤ M
    unfold VectorReLUNet.layerSSNP
    apply csSup_le
    · obtain ⟨I, hI⟩ := admExists P (k.val + 1)
      obtain ⟨J, hJ⟩ := admExists P k.val
      exact ⟨P.submatrixNorm k I J, I, J, hI, hJ, rfl⟩
    · rintro a ⟨I, J, hI, hJ, rfl⟩
      have blockBound (j : Fin m) :
          (N j).submatrixNorm k (pull (k.val + 1) I j) (pull k.val J j) ≤ M :=
        (subLe (N j) _ _ (admPull _ _ hI j) (admPull _ _ hJ j)).trans (leM j)
      let lift (a : ℕ) (S : Finset (Fin (p a))) (j : Fin m)
          (s : {i // i ∈ pull a S j}) : {i // i ∈ S} :=
        ⟨e a ⟨j, s.val⟩, (mpull a S j s.val).mp s.property⟩
      let E (a : ℕ) (S : Finset (Fin (p a))) :
          (Σ j : Fin m, {i // i ∈ pull a S j}) ≃ {i // i ∈ S} :=
        Equiv.ofBijective (fun s => lift a S s.1 s.2) (by
          constructor
          · rintro ⟨j, u⟩ ⟨l, v⟩ h
            have H : (⟨j, u.val⟩ : Σ b : Fin m, Fin ((N b).p a)) = ⟨l, v.val⟩ :=
              (e a).injective (congrArg Subtype.val h)
            have hj : j = l := congrArg Sigma.fst H
            subst l
            have huv : u = v := Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp H).2)
            subst v
            rfl
          · intro s
            obtain ⟨⟨j, i⟩, hi⟩ := (e a).surjective s.val
            have hmem : i ∈ pull a S j := (mpull a S j i).mpr (hi ▸ s.property)
            exact ⟨⟨j, ⟨i, hmem⟩⟩, Subtype.ext hi⟩)
      let vec (a : ℕ) (S : Finset (Fin (p a)))
          (z : EuclideanSpace ℝ {i // i ∈ S}) (j : Fin m) :
          EuclideanSpace ℝ {i // i ∈ pull a S j} :=
        WithLp.toLp 2 (fun s => z.ofLp (lift a S j s))
      have splitNorm (a : ℕ) (S : Finset (Fin (p a)))
          (z : EuclideanSpace ℝ {i // i ∈ S}) :
          ‖z‖ ^ 2 = ∑ j, ‖vec a S z j‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        rw [← (E a S).sum_comp (fun s => ‖z.ofLp s‖ ^ 2), Fintype.sum_sigma]
        rfl
      unfold VectorReLUNet.submatrixNorm
      split
      · exact Mnonneg
      · let R := {i // i ∈ I}
        let C := {i // i ∈ J}
        let Rj := fun j => {i // i ∈ pull (k.val + 1) I j}
        let Cj := fun j => {i // i ∈ pull k.val J j}
        let T : EuclideanSpace ℝ C →L[ℝ] EuclideanSpace ℝ R :=
          (Matrix.toEuclideanLin ((P.weight k).submatrix Subtype.val Subtype.val)).toContinuousLinearMap
        let Tj (j : Fin m) : EuclideanSpace ℝ (Cj j) →L[ℝ] EuclideanSpace ℝ (Rj j) :=
          (Matrix.toEuclideanLin (((N j).weight k).submatrix Subtype.val Subtype.val)).toContinuousLinearMap
        have Tapply (z : EuclideanSpace ℝ C) (r : R) :
            (T z).ofLp r = ∑ c : C, P.weight k r.val c.val * z.ofLp c := by
          change ((Matrix.toEuclideanLin ((P.weight k).submatrix
            (fun s : R => s.val) (fun t : C => t.val))) z).ofLp r = _
          rw [Matrix.ofLp_toEuclideanLin_apply]
          rfl
        have Tjapply (j : Fin m) (z : EuclideanSpace ℝ (Cj j)) (r : Rj j) :
            (Tj j z).ofLp r = ∑ c : Cj j, (N j).weight k r.val c.val * z.ofLp c := by
          change ((Matrix.toEuclideanLin (((N j).weight k).submatrix
            (fun s : Rj j => s.val) (fun t : Cj j => t.val))) z).ofLp r = _
          rw [Matrix.ofLp_toEuclideanLin_apply]
          rfl
        have blockApply (z : EuclideanSpace ℝ C) (j : Fin m) :
            vec (k.val + 1) I (T z) j = Tj j (vec k.val J z j) := by
          change WithLp.toLp 2 (fun r : Rj j => (T z).ofLp (lift _ I j r)) = _
          have hr (r : Rj j) : (T z).ofLp (lift _ I j r) =
              (Tj j (vec k.val J z j)).ofLp r := by
            rw [Tapply, Tjapply, ← (E k.val J).sum_comp
              (fun c : C => P.weight k (lift (k.val + 1) I j r).val c.val * z.ofLp c),
              Fintype.sum_sigma]
            rw [Finset.sum_eq_single j]
            · apply Finset.sum_congr rfl
              intro c _
              change P.weight k (e (k.val + 1) ⟨j, r.val⟩) (e k.val ⟨j, c.val⟩) *
                z.ofLp (lift k.val J j c) = _
              simp [hweight, W, vec]
            · intro l _ hl
              apply Finset.sum_eq_zero
              intro c _
              change P.weight k (e (k.val + 1) ⟨j, r.val⟩) (e k.val ⟨l, c.val⟩) *
                z.ofLp (lift k.val J l c) = 0
              simp [hweight, W, hl]
            · simp
          rw [show (fun r : Rj j => (T z).ofLp (lift _ I j r)) =
            (Tj j (vec k.val J z j)).ofLp from funext hr]
        have blockVec (j : Fin m) (z : EuclideanSpace ℝ (Cj j)) :
            ‖Tj j z‖ ≤ M * ‖z‖ := by
          by_cases h : pull (k.val + 1) I j = ∅ ∨ pull k.val J j = ∅
          · have hz : ‖Tj j z‖ ^ 2 = 0 := by
              rw [EuclideanSpace.norm_sq_eq]
              apply Finset.sum_eq_zero
              intro r _
              rcases h with hR | hC
              · exact ((Finset.eq_empty_iff_forall_notMem.mp hR) r.val r.property).elim
              · have hr : (Tj j z).ofLp r = 0 := by
                  rw [Tjapply]
                  apply Finset.sum_eq_zero
                  intro c _
                  exact ((Finset.eq_empty_iff_forall_notMem.mp hC) c.val c.property).elim
                simp [hr]
            have hz' : ‖Tj j z‖ = 0 := by nlinarith
            rw [hz']
            exact mul_nonneg Mnonneg (norm_nonneg _)
          · have hb := blockBound j
            unfold VectorReLUNet.submatrixNorm at hb
            rw [if_neg h] at hb
            have hb' : ‖Tj j‖ ≤ M := hb
            exact (ContinuousLinearMap.le_opNorm (Tj j) z).trans
              (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))
        change ‖T‖ ≤ M
        apply ContinuousLinearMap.opNorm_le_bound T Mnonneg
        intro z
        apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg Mnonneg (norm_nonneg _))).mp
        calc
          ‖T z‖ ^ 2 = ∑ j, ‖Tj j (vec k.val J z j)‖ ^ 2 := by
            rw [splitNorm (k.val + 1) I (T z)]
            simp only [blockApply]
          _ ≤ ∑ j, M ^ 2 * ‖vec k.val J z j‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro j _
            rw [← mul_pow]
            exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg Mnonneg (norm_nonneg _))).mpr
              (blockVec j _)
          _ = (M * ‖z‖) ^ 2 := by
            rw [← Finset.mul_sum, ← splitNorm k.val J z, mul_pow]
  /- @proof-region region.target-node.session.0d617348ce6ab092 end -/

end

end Statlib.Imported
