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
theorem depth_two_endpoint_coordinate_equiv_db5bced0 : ∀ (a s : ℕ)
    (eta : Fin a ≃ Fin s) (P : VectorReLUNet a a 2),
    ∃ F : VectorReLUNet s s 2,
      F.width ≤ P.width ∧
      (∀ k : Fin 3, F.layerSSNP k ≤ P.layerSSNP k) ∧
      (∀ (x : Fin s → ℝ) (i : Fin a),
        F.eval x (eta i) = P.eval (fun j : Fin a => x (eta j)) i) := by
  /- @proof-region region.target-node.session.2f8bf08d85d371ea begin -/
  classical
  intro a s eta P
  have has : a = s := by simpa only [Fintype.card_fin] using Fintype.card_congr eta
  let endpoint {n : ℕ} (hn : n = a) : Fin n ≃ Fin n :=
    (finCongr (hn.trans has)).trans (eta.symm.trans (finCongr hn.symm))
  let θ (k : ℕ) : Fin (P.p k) ≃ Fin (P.p k) :=
    if h : k = 0 then endpoint (h ▸ P.inputWidth)
    else if h : k = 3 then endpoint (h ▸ P.outputWidth)
    else Equiv.refl _
  let F : VectorReLUNet s s 2 :=
    { p := P.p
      inputWidth := P.inputWidth.trans has
      outputWidth := P.outputWidth.trans has
      positiveWidth := P.positiveWidth
      weight := fun k i j => P.weight k (θ (k.val + 1) i) (θ k.val j)
      bias := fun k i => P.bias k (θ (k.val + 1) i) }
  have haff (k : Fin 3) (z : Fin (P.p k.val) → ℝ) (i : Fin (P.p (k.val + 1))) :
      F.affine k (fun j => z (θ k.val j)) i = P.affine k z (θ (k.val + 1) i) := by
    unfold VectorReLUNet.affine
    change (∑ j, P.weight k (θ (k.val + 1) i) (θ k.val j) * z (θ k.val j)) +
      P.bias k (θ (k.val + 1) i) = _
    rw [(θ k.val).sum_comp (fun j => P.weight k (θ (k.val + 1) i) j * z j)]
  refine ⟨F, le_rfl, ?_, ?_⟩
  · have hmem (n : ℕ) (I : Finset (Fin (P.p n))) (i : Fin (P.p n)) :
        θ n i ∈ I.map (θ n).toEmbedding ↔ i ∈ I := by
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    have hadm (n : ℕ) (I : Finset (Fin (P.p n))) (hI : F.admissible n I) :
        P.admissible n (I.map (θ n).toEmbedding) := by
      cases n with
      | zero =>
        change I = Finset.univ at hI
        change I.map (θ 0).toEmbedding = Finset.univ
        rw [hI, Finset.map_univ_equiv]
      | succ n =>
        by_cases hn : n < 2
        · simp only [VectorReLUNet.admissible, dif_pos hn] at hI ⊢
          intro u v hu hv huv hop
          let e := θ (n + 1)
          have hu' : e.symm u ∈ I := Finset.mem_map_equiv.mp hu
          have hv' : e.symm v ∈ I := Finset.mem_map_equiv.mp hv
          have he : e.symm u ≠ e.symm v := fun h => huv (e.symm.injective h)
          apply hI (e.symm u) (e.symm v) hu' hv' he
          let l : Fin 3 := ⟨n, by omega⟩
          have heu : θ (n + 1) (e.symm u) = u := e.apply_symm_apply u
          have hev : θ (n + 1) (e.symm v) = v := e.apply_symm_apply v
          change (fun j => P.weight l (θ (n + 1) (e.symm u)) (θ n j),
              P.bias l (θ (n + 1) (e.symm u))) =
            (fun j => -P.weight l (θ (n + 1) (e.symm v)) (θ n j),
              -P.bias l (θ (n + 1) (e.symm v)))
          rw [heu, hev]
          exact congrArg (fun r : (Fin (P.p n) → ℝ) × ℝ => (fun j => r.1 (θ n j), r.2)) hop
        · simp only [VectorReLUNet.admissible, dif_neg hn] at hI ⊢
          rw [hI, Finset.map_univ_equiv]
    have hnorm (k : Fin 3) (I : Finset (Fin (P.p (k.val + 1)))) (J : Finset (Fin (P.p k.val))) :
        F.submatrixNorm k I J ≤
          P.submatrixNorm k (I.map (θ (k.val + 1)).toEmbedding) (J.map (θ k.val).toEmbedding) := by
      unfold VectorReLUNet.submatrixNorm
      simp only [Finset.map_eq_empty]
      split
      · exact le_rfl
      · let er := (θ (k.val + 1)).subtypeEquiv (fun i => (hmem (k.val + 1) I i).symm)
        let ec := (θ k.val).subtypeEquiv (fun j => (hmem k.val J j).symm)
        let R := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ er
        let C := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ec
        let A := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          ((F.weight k).submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)))
        let B := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          ((P.weight k).submatrix (fun i : {i // i ∈ I.map (θ (k.val + 1)).toEmbedding} => i.val)
            (fun j : {j // j ∈ J.map (θ k.val).toEmbedding} => j.val)))
        change ‖A‖ ≤ ‖B‖
        have hcoord {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
            (z : EuclideanSpace ℝ α) (j : α) :
            ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) z).ofLp (e j) = z.ofLp j := by
          rw [LinearIsometryEquiv.piLpCongrLeft_apply]
          change z.ofLp (e.symm (e j)) = z.ofLp j
          rw [Equiv.symm_apply_apply]
        apply A.opNorm_le_bound (norm_nonneg B)
        intro z
        have hAB : R (A z) = B (C z) := by
          apply WithLp.ofLp_injective 2
          funext u
          obtain ⟨i, rfl⟩ := er.surjective u
          rw [hcoord er (A z) i]
          change ((Matrix.toEuclideanLin _) z).ofLp i =
            ((Matrix.toEuclideanLin _) (C z)).ofLp (er i)
          simp only [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec, dotProduct]
          rw [← ec.sum_comp]
          apply Finset.sum_congr rfl
          intro j _
          rw [hcoord ec z j]
          rfl
        calc
          ‖A z‖ = ‖R (A z)‖ := (R.norm_map _).symm
          _ = ‖B (C z)‖ := congrArg norm hAB
          _ ≤ ‖B‖ * ‖C z‖ := B.le_opNorm _
          _ = ‖B‖ * ‖z‖ := by rw [C.norm_map]
    intro k
    unfold VectorReLUNet.layerSSNP
    have hnon (n : ℕ) : ∃ I, F.admissible n I := by
      cases n with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ n =>
        by_cases hn : n < 2
        · refine ⟨∅, ?_⟩
          simp [VectorReLUNet.admissible, hn]
        · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hn]⟩
    obtain ⟨I₀, hI₀⟩ := hnon (k.val + 1)
    obtain ⟨J₀, hJ₀⟩ := hnon k.val
    refine csSup_le ?_ ?_
    · exact ⟨F.submatrixNorm k I₀ J₀, I₀, J₀, hI₀, hJ₀, rfl⟩
    all_goals skip
    rintro b ⟨I, J, hI, hJ, rfl⟩
    refine (hnorm k I J).trans (le_csSup ?_ ?_)
    · apply Set.Finite.bddAbove
      apply (Set.finite_range (fun t : Finset (Fin (P.p (k.val + 1))) × Finset (Fin (P.p k.val)) =>
        P.submatrixNorm k t.1 t.2)).subset
      rintro b ⟨I', J', _, _, rfl⟩
      exact ⟨(I', J'), rfl⟩
    · exact ⟨_, _, hadm _ I hI, hadm _ J hJ, rfl⟩
  · intro x i
    let y : Fin a → ℝ := fun j => x (eta j)
    have hh (k : ℕ) (hk : k ≤ 2) (j : Fin (P.p k)) :
        F.hiddenEval x k hk j = P.hiddenEval y k hk (θ k j) := by
      induction k with
      | zero =>
        simp [VectorReLUNet.hiddenEval, y, θ, endpoint, F, finCongr_apply, Fin.cast_cast]
      | succ k ih =>
        let l : Fin 3 := ⟨k, by omega⟩
        have hfun : F.hiddenEval x k (by omega) =
            fun u => P.hiddenEval y k (by omega) (θ k u) := funext (ih (by omega))
        change max (F.affine l (F.hiddenEval x k (by omega)) j) 0 =
          max (P.affine l (P.hiddenEval y k (by omega)) (θ (k + 1) j)) 0
        rw [hfun, haff]
    have hout : θ 3 (Fin.cast F.outputWidth.symm (eta i)) = Fin.cast P.outputWidth.symm i := by
      simp [θ, endpoint, F, finCongr_apply, Fin.cast_cast]
    change F.affine (⟨2, by decide⟩ : Fin 3) (F.hiddenEval x 2 le_rfl)
        (Fin.cast F.outputWidth.symm (eta i)) =
      P.affine (⟨2, by decide⟩ : Fin 3) (P.hiddenEval y 2 le_rfl) (Fin.cast P.outputWidth.symm i)
    rw [show F.hiddenEval x 2 le_rfl = fun j => P.hiddenEval y 2 le_rfl (θ 2 j) from
      funext (hh 2 le_rfl), haff, hout]
  /- @proof-region region.target-node.session.2f8bf08d85d371ea end -/

end

end Statlib.Imported
