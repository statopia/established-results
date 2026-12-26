import ProverJobs.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Vocabulary
import ProverJobs.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Base
import ProverJobs.job_paper_1c0e161f0d3b4ecb8317fbd973045368.ProvedNodes.Node_2296382988_5b3729fe_907182b1

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.MultivariateReset
open Statlib.Imported.MultivariateReset.ReLUNet
open MultivariateReset

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open MultivariateReset

set_option autoImplicit false in
theorem ssnp_parallel_layer_bounds_0f5994b4 : ∀ (m D : ℕ) (hm : 0 < m) (din dout W : Fin m → ℕ)
    (N : (j : Fin m) → ReLUNet (din j) (dout j) D)
    (hwidth : ∀ j : Fin m, (N j).widthLE (W j)),
    ∃ P : ReLUNet (∑ j, din j) (∑ j, dout j) D,
      P.widthLE (∑ j, W j) ∧
      (∀ xs : (j : Fin m) → Fin (din j) → ℝ,
        P.eval (concatBlocks xs) = concatBlocks (fun j => (N j).eval (xs j))) ∧
      (∀ k : Fin (D + 1),
        P.layerSSNP k ≤ (Finset.univ : Finset (Fin m)).sup'
          ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => (N j).layerSSNP k)) := by
  /- @proof-region region.target-node.session.ef3d84a4f85610a0 begin -/
  classical
  intro m D hm din dout W N hwidth
  let p := fun t : ℕ => ∑ j, (N j).p t
  let E (t : ℕ) : (Σ j : Fin m, Fin ((N j).p t)) ≃ Fin (p t) := finSigmaFinEquiv
  have hp0 : p 0 = ∑ j, din j := by
    exact Finset.sum_congr rfl (fun j _ => (N j).inputWidth)
  have hpD : p (D + 1) = ∑ j, dout j := by
    exact Finset.sum_congr rfl (fun j _ => (N j).outputWidth)
  let w (k : Fin (D + 1)) (a : Σ j : Fin m, Fin ((N j).p (k.val + 1)))
      (b : Σ j : Fin m, Fin ((N j).p k.val)) : ℝ :=
    if h : b.1 = a.1 then (N a.1).weight k a.2 (h ▸ b.2) else 0
  let P : ReLUNet (∑ j, din j) (∑ j, dout j) D :=
    { p := p
      inputWidth := hp0
      outputWidth := hpD
      weight := fun k a b => w k ((E (k.val + 1)).symm a) ((E k.val).symm b)
      bias := fun k a =>
        let b := (E (k.val + 1)).symm a
        (N b.1).bias k b.2 }
  have hWdiag (k : Fin (D + 1)) (j : Fin m) (a : Fin ((N j).p (k.val + 1)))
      (b : Fin ((N j).p k.val)) :
      P.weight k (E (k.val + 1) ⟨j,a⟩) (E k.val ⟨j,b⟩) = (N j).weight k a b := by
    change w k ((E _).symm (E _ ⟨j,a⟩)) ((E _).symm (E _ ⟨j,b⟩)) = _
    simp [w]
  have hWoff (k : Fin (D + 1)) (j l : Fin m) (a : Fin ((N j).p (k.val + 1)))
      (b : Fin ((N l).p k.val)) (h : l ≠ j) :
      P.weight k (E (k.val + 1) ⟨j,a⟩) (E k.val ⟨l,b⟩) = 0 := by
    change w k ((E _).symm (E _ ⟨j,a⟩)) ((E _).symm (E _ ⟨l,b⟩)) = _
    simp [w, h]
  have hB (k : Fin (D + 1)) (j : Fin m) (a : Fin ((N j).p (k.val + 1))) :
      P.bias k (E (k.val + 1) ⟨j,a⟩) = (N j).bias k a := by
    change (let b := (E _).symm (E _ ⟨j,a⟩); (N b.1).bias k b.2) = _
    exact congrArg (fun b : Σ j : Fin m, Fin ((N j).p (k.val+1)) => (N b.1).bias k b.2)
      ((E (k.val+1)).symm_apply_apply ⟨j,a⟩)
  have hAffine (k : Fin (D + 1)) (z : Fin (P.p k.val) → ℝ) (j : Fin m)
      (i : Fin ((N j).p (k.val + 1))) :
      P.affine k z (E (k.val + 1) ⟨j,i⟩) =
        (N j).affine k (fun a => z (E k.val ⟨j,a⟩)) i := by
    unfold ReLUNet.affine
    rw [hB]
    congr 1
    calc
      _ = ∑ b : Σ l : Fin m, Fin ((N l).p k.val),
          P.weight k (E (k.val + 1) ⟨j,i⟩) (E k.val b) * z (E k.val b) :=
        Fintype.sum_equiv (E k.val).symm _ _ (by intro x; simp)
      _ = ∑ l : Fin m, ∑ b : Fin ((N l).p k.val),
          P.weight k (E (k.val + 1) ⟨j,i⟩) (E k.val ⟨l,b⟩) * z (E k.val ⟨l,b⟩) :=
        Fintype.sum_sigma _
      _ = _ := by
        rw [Finset.sum_eq_single j]
        · simp only [hWdiag]
        · intro l _ hlj
          simp [hWoff k j l i _ hlj]
        · simp
  have hCast (n n' : Fin m → ℕ) (h : ∀ j, n j = n' j) (j : Fin m) (a : Fin (n j)) :
      Fin.cast (Finset.sum_congr rfl (fun j _ => h j)) (finSigmaFinEquiv ⟨j,a⟩) =
        finSigmaFinEquiv ⟨j, Fin.cast (h j) a⟩ := by
    have he : n = n' := funext h
    subst n'
    rfl
  have hEval : ∀ xs : (j : Fin m) → Fin (din j) → ℝ,
      P.eval (concatBlocks xs) = concatBlocks (fun j => (N j).eval (xs j)) := by
    intro xs
    have hH (t : ℕ) (ht : t ≤ D) (j : Fin m) (a : Fin ((N j).p t)) :
        P.hiddenEval (concatBlocks xs) t ht (E t ⟨j,a⟩) =
          (N j).hiddenEval (xs j) t ht a := by
      induction t with
      | zero =>
        simp only [ReLUNet.hiddenEval]
        have he : Fin.cast P.inputWidth (E 0 ⟨j,a⟩) =
            finSigmaFinEquiv ⟨j, Fin.cast (N j).inputWidth a⟩ :=
          hCast (fun l => (N l).p 0) din (fun l => (N l).inputWidth) j a
        rw [he]
        exact congrArg (fun b : Σ j : Fin m, Fin (din j) => xs b.1 b.2)
          ((finSigmaFinEquiv (n := din)).symm_apply_apply ⟨j, Fin.cast (N j).inputWidth a⟩)
      | succ t ih =>
        simp only [ReLUNet.hiddenEval]
        rw [hAffine]
        have hz : (fun b => P.hiddenEval (concatBlocks xs) t (by omega) (E t ⟨j,b⟩)) =
            (N j).hiddenEval (xs j) t (by omega) := by
          funext b
          exact ih (by omega) b
        rw [hz]
    funext v
    let b := (finSigmaFinEquiv (n := dout)).symm v
    have hv : v = finSigmaFinEquiv b := (Equiv.apply_symm_apply _ _).symm
    clear_value b
    rw [hv]
    rcases b with ⟨j,b⟩
    let a := Fin.cast (N j).outputWidth.symm b
    have hab : Fin.cast (N j).outputWidth a = b := by
      apply Fin.cast_inj (N j).outputWidth.symm |>.mp
      rfl
    have he : Fin.cast P.outputWidth (E (D+1) ⟨j,a⟩) = finSigmaFinEquiv ⟨j,b⟩ := by
      rw [← hab]
      exact hCast (fun l => (N l).p (D+1)) dout (fun l => (N l).outputWidth) j a
    have he' : Fin.cast P.outputWidth.symm (finSigmaFinEquiv ⟨j,b⟩) = E (D+1) ⟨j,a⟩ := by
      rw [← he]
      rfl
    have hc : concatBlocks (fun l => (N l).eval (xs l)) (finSigmaFinEquiv ⟨j,b⟩) =
        (N j).eval (xs j) b :=
      congrArg (fun c : Σ l : Fin m, Fin (dout l) => (N c.1).eval (xs c.1) c.2)
        ((finSigmaFinEquiv (n := dout)).symm_apply_apply ⟨j,b⟩)
    rw [hc]
    change P.affine ⟨D, Nat.lt_succ_self D⟩ (P.hiddenEval (concatBlocks xs) D le_rfl)
      (Fin.cast P.outputWidth.symm (finSigmaFinEquiv ⟨j,b⟩)) =
        (N j).affine ⟨D, Nat.lt_succ_self D⟩ ((N j).hiddenEval (xs j) D le_rfl) a
    rw [he', hAffine]
    congr 1
    funext c
    exact hH D le_rfl j c
  refine ⟨P, ?_, hEval, ?_⟩
  · intro k
    change (∑ j, (N j).p k.val) ≤ ∑ j, W j
    exact Finset.sum_le_sum (fun j _ => hwidth j k)
  · let R (t : ℕ) (S : Finset (Fin (P.p t))) (j : Fin m) : Finset (Fin ((N j).p t)) :=
      Finset.univ.filter (fun a => E t ⟨j,a⟩ ∈ S)
    have hR (t : ℕ) (S : Finset (Fin (P.p t))) (j : Fin m) (a : Fin ((N j).p t)) :
        a ∈ R t S j ↔ E t ⟨j,a⟩ ∈ S := by simp [R]
    have hAdm (t : ℕ) (S : Finset (Fin (P.p t))) (hS : P.admissible t S) (j : Fin m) :
        (N j).admissible t (R t S j) := by
      cases t with
      | zero =>
        change S = Finset.univ at hS
        subst S
        exact Finset.eq_univ_of_forall (fun a => (hR 0 _ j a).2 (Finset.mem_univ _))
      | succ t =>
        by_cases ht : t < D
        · simp only [ReLUNet.admissible, dif_pos ht] at hS ⊢
          intro a b ha hb hab hopp
          have hne : E (t+1) ⟨j,a⟩ ≠ E (t+1) ⟨j,b⟩ := by
            intro he
            have he' := (E (t+1)).injective he
            cases he'
            exact hab rfl
          apply hS _ _ ((hR _ _ _ _).1 ha) ((hR _ _ _ _).1 hb) hne
          have hbias : (N j).bias ⟨t, by omega⟩ a = -(N j).bias ⟨t, by omega⟩ b :=
            congrArg Prod.snd hopp
          have hweight (c : Fin ((N j).p t)) :
              (N j).weight ⟨t, by omega⟩ a c = -(N j).weight ⟨t, by omega⟩ b c :=
            congrArg (fun f => f c) (congrArg Prod.fst hopp)
          congr 1
          · funext c
            obtain ⟨⟨l,c⟩, rfl⟩ := (E t).surjective c
            by_cases hl : l = j
            · subst l
              change P.weight ⟨t, by omega⟩ (E (t+1) ⟨j,a⟩) (E t ⟨j,c⟩) =
                -P.weight ⟨t, by omega⟩ (E (t+1) ⟨j,b⟩) (E t ⟨j,c⟩)
              rw [hWdiag, hWdiag, hweight]
            · change P.weight ⟨t, by omega⟩ (E (t+1) ⟨j,a⟩) (E t ⟨l,c⟩) =
                -P.weight ⟨t, by omega⟩ (E (t+1) ⟨j,b⟩) (E t ⟨l,c⟩)
              rw [hWoff _ _ _ _ _ hl, hWoff _ _ _ _ _ hl, neg_zero]
          · rw [hB, hB, hbias]
        · simp only [ReLUNet.admissible, dif_neg ht] at hS ⊢
          subst S
          exact Finset.eq_univ_of_forall (fun a => (hR (t+1) _ j a).2 (Finset.mem_univ _))
    let emb (t : ℕ) (S : Finset (Fin (P.p t)))
        (a : Σ j : Fin m, {i : Fin ((N j).p t) // i ∈ R t S j}) :
        {i : Fin (P.p t) // i ∈ S} :=
      ⟨E t ⟨a.1,a.2.val⟩, (hR t S a.1 a.2.val).1 a.2.property⟩
    have hBij (t : ℕ) (S : Finset (Fin (P.p t))) : Function.Bijective (emb t S) := by
      constructor
      · rintro ⟨j,a,ha⟩ ⟨l,b,hb⟩ h
        have e : (⟨j,a⟩ : Σ j : Fin m, Fin ((N j).p t)) = ⟨l,b⟩ :=
          (E t).injective (congrArg Subtype.val h)
        have e₁ := congrArg Sigma.fst e
        change j = l at e₁
        subst l
        cases e
        rfl
      · intro a
        obtain ⟨⟨j,b⟩, hb⟩ := (E t).surjective a.val
        have hmem : b ∈ R t S j := (hR t S j b).2 (hb.symm ▸ a.property)
        exact ⟨⟨j,b,hmem⟩, Subtype.ext hb⟩
    have hSum (t : ℕ) (S : Finset (Fin (P.p t))) (f : {i : Fin (P.p t) // i ∈ S} → ℝ) :
        ∑ a, f a = ∑ j : Fin m, ∑ a : {i : Fin ((N j).p t) // i ∈ R t S j}, f (emb t S ⟨j,a⟩) := by
      calc
        _ = ∑ a, f (emb t S a) := ((Equiv.ofBijective _ (hBij t S)).sum_comp f).symm
        _ = _ := Fintype.sum_sigma _
    let C {a b : ℕ} (Q : ReLUNet a b D) (k : Fin (D+1))
        (I : Finset (Fin (Q.p (k.val+1)))) (J : Finset (Fin (Q.p k.val))) :
        EuclideanSpace ℝ {i // i ∈ J} →L[ℝ] EuclideanSpace ℝ {i // i ∈ I} :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin ((Q.weight k).submatrix
        (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)))
    have hC {a b : ℕ} (Q : ReLUNet a b D) (k : Fin (D+1))
        (I : Finset (Fin (Q.p (k.val+1)))) (J : Finset (Fin (Q.p k.val)))
        (v : EuclideanSpace ℝ {i // i ∈ J}) (i : {i // i ∈ I}) :
        (C Q k I J v).ofLp i = ∑ j : {j // j ∈ J}, Q.weight k i.val j.val * v.ofLp j := by
      change ((Matrix.toEuclideanLin _) v).ofLp i = _
      rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
      rfl
    have hNorm {a b : ℕ} (Q : ReLUNet a b D) (k : Fin (D+1))
        (I : Finset (Fin (Q.p (k.val+1)))) (J : Finset (Fin (Q.p k.val))) :
        Q.submatrixNorm k I J = ‖C Q k I J‖ := by
      unfold ReLUNet.submatrixNorm
      split
      · rename_i h
        symm
        apply le_antisymm _ (norm_nonneg _)
        apply ContinuousLinearMap.opNorm_le_bound _ le_rfl
        intro v
        rw [zero_mul]
        have hzero : C Q k I J v = 0 := by
          apply WithLp.ofLp_injective
          funext i
          rw [hC]
          rcases h with h | h
          · exact False.elim (Finset.notMem_empty i.val (h ▸ i.property))
          · letI : IsEmpty {j // j ∈ J} := ⟨fun j => Finset.notMem_empty j.val (h ▸ j.property)⟩
            rw [Fintype.sum_empty]
            rfl
        rw [hzero, norm_zero]
      · rfl
    intro k
    obtain ⟨I,J,hI,hJ,hP,_⟩ := ssnp_layer_maximum_5b3729fe _ _ _ P k
    rw [hP, hNorm]
    let M := (Finset.univ : Finset (Fin m)).sup'
      ⟨⟨0,hm⟩,Finset.mem_univ _⟩ (fun j => (N j).layerSSNP k)
    have hM (j : Fin m) : (N j).layerSSNP k ≤ M :=
      Finset.le_sup' (fun j => (N j).layerSSNP k) (Finset.mem_univ j)
    have hBlock (j : Fin m) : ‖C (N j) k (R (k.val+1) I j) (R k.val J j)‖ ≤ M := by
      obtain ⟨_,_,_,_,_,hub⟩ := ssnp_layer_maximum_5b3729fe _ _ _ (N j) k
      rw [← hNorm]
      exact (hub _ _ (hAdm _ _ hI j) (hAdm _ _ hJ j)).trans (hM j)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hBlock ⟨0,hm⟩)
    apply ContinuousLinearMap.opNorm_le_bound _ hM0
    intro v
    let vj (j : Fin m) : EuclideanSpace ℝ {i // i ∈ R k.val J j} :=
      WithLp.toLp 2 (fun c => v.ofLp (emb k.val J ⟨j,c⟩))
    have hOut (j : Fin m) (a : {i // i ∈ R (k.val+1) I j}) :
        (C P k I J v).ofLp (emb (k.val+1) I ⟨j,a⟩) =
          (C (N j) k (R (k.val+1) I j) (R k.val J j) (vj j)).ofLp a := by
      rw [hC, hC]
      rw [hSum k.val J]
      let f (l : Fin m) : ℝ := ∑ b : {i // i ∈ R k.val J l},
        P.weight k (E (k.val+1) ⟨j,a.val⟩) (E k.val ⟨l,b.val⟩) *
          v.ofLp (emb k.val J ⟨l,b⟩)
      have hf : (∑ l, f l) = f j := by
        apply Finset.sum_eq_single j
        · intro l _ hl
          apply Finset.sum_eq_zero
          intro b _
          rw [hWoff _ _ _ _ _ hl, zero_mul]
        · simp
      refine hf.trans ?_
      apply Finset.sum_congr rfl
      intro b _
      rw [hWdiag]
    have hVin : ‖v‖ ^ 2 = ∑ j, ‖vj j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hSum k.val J]
      apply Finset.sum_congr rfl
      intro j _
      rw [EuclideanSpace.norm_sq_eq]
    have hVout : ‖C P k I J v‖ ^ 2 =
        ∑ j, ‖C (N j) k (R (k.val+1) I j) (R k.val J j) (vj j)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hSum (k.val+1) I]
      apply Finset.sum_congr rfl
      intro j _
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro a _
      rw [hOut]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))).1
    rw [hVout, mul_pow, hVin, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_pow]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))).2
    exact (ContinuousLinearMap.le_opNorm _ (vj j)).trans
      (mul_le_mul_of_nonneg_right (hBlock j) (norm_nonneg _))
  /- @proof-region region.target-node.session.ef3d84a4f85610a0 end -/

end

end Statlib.Imported
