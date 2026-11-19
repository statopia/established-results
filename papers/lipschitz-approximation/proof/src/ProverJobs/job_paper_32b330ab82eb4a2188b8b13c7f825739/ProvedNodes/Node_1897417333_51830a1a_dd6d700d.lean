import Lean
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Vocabulary
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Base
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.ProvedNodes.Node_3857191264_3a2117c2_8979a228

namespace PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739

open scoped BigOperators
open Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported.Net

open scoped BigOperators
open Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1897417333_51830a1a : ∀ (Theta Theta1 Theta2 : Net)
    (hD : Theta.D = Theta1.D + Theta2.D)
    (hc : Theta1.p (Theta1.D + 1) = Theta2.p 0)
    (hp1 : ∀ k, k ≤ Theta1.D → Theta.p k = Theta1.p k)
    (hp2 : ∀ j, 1 ≤ j → j ≤ Theta2.D + 1 → Theta.p (Theta1.D + j) = Theta2.p j)
    (hW1 : ∀ k, k < Theta1.D →
      ∀ (e1 : Theta.p (k + 1) = Theta1.p (k + 1)) (e2 : Theta.p k = Theta1.p k),
        Theta.W k = (Theta1.W k).submatrix (finCongr e1) (finCongr e2))
    (hb1 : ∀ k, k < Theta1.D →
      ∀ (e : Theta.p (k + 1) = Theta1.p (k + 1)),
        Theta.b k = fun i => Theta1.b k (finCongr e i))
    (hW2 : ∀ (e1 : Theta.p (Theta1.D + 1) = Theta2.p 1)
      (e2 : Theta.p Theta1.D = Theta1.p Theta1.D),
        Theta.W Theta1.D =
          (Theta2.W 0 * (Theta1.W Theta1.D).submatrix (finCongr hc.symm) id).submatrix
            (finCongr e1) (finCongr e2))
    (hb2 : ∀ (e : Theta.p (Theta1.D + 1) = Theta2.p 1),
        Theta.b Theta1.D = fun i =>
          (Theta2.W 0 *ᵥ (fun m => Theta1.b Theta1.D (finCongr hc.symm m)) + Theta2.b 0)
            (finCongr e i))
    (hW3 : ∀ j, 1 ≤ j → j ≤ Theta2.D →
      ∀ (e1 : Theta.p ((Theta1.D + j) + 1) = Theta2.p (j + 1))
        (e2 : Theta.p (Theta1.D + j) = Theta2.p j),
        Theta.W (Theta1.D + j) = (Theta2.W j).submatrix (finCongr e1) (finCongr e2))
    (hb3 : ∀ j, 1 ≤ j → j ≤ Theta2.D →
      ∀ (e : Theta.p ((Theta1.D + j) + 1) = Theta2.p (j + 1)),
        Theta.b (Theta1.D + j) = fun i => Theta2.b j (finCongr e i)),
    ∀ (j : ℕ), 1 ≤ j → j ≤ Theta2.D →
      Statlib.Imported.ssnpFactor Theta (Theta1.D + j) ≤
        Statlib.Imported.ssnpFactor Theta2 j := by
  /- @proof-region region.target-node.session.3c867f25fe6b67b5 begin -/
  intro Theta Theta1 Theta2 hD hc hp1 hp2 hW1 hb1 hW2 hb2 hW3 hb3 j hj1 hj2
  have ecol : Theta.p (Theta1.D + j) = Theta2.p j := hp2 j hj1 (by omega)
  have erow : Theta.p ((Theta1.D + j) + 1) = Theta2.p (j + 1) := by
    have h := hp2 (j + 1) (by omega) (by omega)
    rwa [show Theta1.D + (j + 1) = (Theta1.D + j) + 1 from by omega] at h
  have hneAdm : ∀ k : ℕ, (admFamily Theta k).Nonempty := by
    intro k
    cases k with
    | zero => exact ⟨Finset.univ, by simp [admFamily]⟩
    | succ m =>
      by_cases hm : m = Theta.D
      · exact ⟨Finset.univ, by simp [admFamily, hm]⟩
      · exact ⟨∅, by simp [admFamily, hm, admissible]⟩
  have hne : ({r : ℝ | ∃ I ∈ admFamily Theta ((Theta1.D + j) + 1),
      ∃ J ∈ admFamily Theta (Theta1.D + j),
        r = opNorm (subMat Theta (Theta1.D + j) I J)} : Set ℝ).Nonempty := by
    obtain ⟨I, hI⟩ := hneAdm ((Theta1.D + j) + 1)
    obtain ⟨J, hJ⟩ := hneAdm (Theta1.D + j)
    exact ⟨opNorm (subMat Theta (Theta1.D + j) I J), I, hI, J, hJ, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ I ∈ admFamily Theta2 (j + 1),
      ∃ J ∈ admFamily Theta2 j, r = opNorm (subMat Theta2 j I J)} := by
    have hfin : ({r : ℝ | ∃ I : Finset (Fin (Theta2.p (j + 1))),
        ∃ J : Finset (Fin (Theta2.p j)), r = opNorm (subMat Theta2 j I J)}).Finite := by
      have h := Set.finite_univ.image
        (fun p : Finset (Fin (Theta2.p (j + 1))) × Finset (Fin (Theta2.p j)) =>
          opNorm (subMat Theta2 j p.1 p.2))
      refine h.subset ?_
      rintro r ⟨I, J, rfl⟩
      exact ⟨(I, J), Set.mem_univ _, rfl⟩
    exact (hfin.subset (by
      rintro r ⟨I, hI, J, hJ, rfl⟩
      exact ⟨I, J, rfl⟩)).bddAbove
  have hAdmTrans : ∀ {r n r' n' : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) (b : Fin r → ℝ)
      (W' : Matrix (Fin r') (Fin n') ℝ) (b' : Fin r' → ℝ)
      (e1 : Fin r ≃ Fin r') (e2 : Fin n ≃ Fin n'),
      (∀ i c, W i c = W' (e1 i) (e2 c)) → (∀ i, b i = b' (e1 i)) →
      ∀ I : Finset (Fin r), I ∈ admissible W b →
        I.map e1.toEmbedding ∈ admissible W' b' := by
    intro r n r' n' W b W' b' e1 e2 hW hb I hI
    simp only [admissible, Set.mem_setOf_eq] at hI ⊢
    intro i' hi' j' hj' hij hneg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hi'
    obtain ⟨j0, hj0, rfl⟩ := Finset.mem_map.mp hj'
    have hij' : i ≠ j0 := fun h => hij (by rw [h])
    have h1 : W' (e1 i) = -W' (e1 j0) := congrArg Prod.fst hneg
    have h2 : b' (e1 i) = -b' (e1 j0) := congrArg Prod.snd hneg
    refine hI i hi j0 hj0 hij' ?_
    have hr : W i = -W j0 := by
      funext c
      show W i c = -(W j0 c)
      rw [hW i c, hW j0 c, h1]
      simp
    have hbs : b i = -b j0 := by
      rw [hb i, hb j0, h2]
    exact Prod.ext hr hbs
  have hrow : ∀ I : Finset (Fin (Theta.p ((Theta1.D + j) + 1))),
      I ∈ admFamily Theta ((Theta1.D + j) + 1) →
        I.map (finCongr erow).toEmbedding ∈ admFamily Theta2 (j + 1) := by
    have hWp : ∀ (i : Fin (Theta.p ((Theta1.D + j) + 1)))
        (c : Fin (Theta.p (Theta1.D + j))),
        Theta.W (Theta1.D + j) i c = Theta2.W j (finCongr erow i) (finCongr ecol c) := by
      intro i c
      rw [hW3 j hj1 hj2 erow ecol, Matrix.submatrix_apply]
    have hbp : ∀ i : Fin (Theta.p ((Theta1.D + j) + 1)),
        Theta.b (Theta1.D + j) i = Theta2.b j (finCongr erow i) := by
      intro i
      rw [hb3 j hj1 hj2 erow]
    intro I hI
    simp only [admFamily] at hI ⊢
    by_cases hjD : j = Theta2.D
    · have hkD : Theta1.D + j = Theta.D := by omega
      rw [if_pos hkD] at hI
      rw [if_pos hjD]
      simp only [Set.mem_singleton_iff] at hI ⊢
      rw [hI]
      exact Finset.map_univ_equiv (finCongr erow)
    · have hkD : ¬ (Theta1.D + j = Theta.D) := by
        rintro h
        exact hjD (by omega)
      rw [if_neg hkD] at hI
      rw [if_neg hjD]
      exact hAdmTrans (Theta.W (Theta1.D + j)) (Theta.b (Theta1.D + j))
        (Theta2.W j) (Theta2.b j) (finCongr erow) (finCongr ecol) hWp hbp I hI
  have hcol : ∀ J : Finset (Fin (Theta.p (Theta1.D + j))),
      J ∈ admFamily Theta (Theta1.D + j) →
        J.map (finCongr ecol).toEmbedding ∈ admFamily Theta2 j := by
    have hjcase : j = 1 ∨ 2 ≤ j := by omega
    rcases hjcase with rfl | hj2'
    · intro J hJ
      have hD1lt : ¬ (Theta1.D = Theta.D) := by
        rintro h
        omega
      have hD2pos : ¬ (0 = Theta2.D) := by
        rintro h
        omega
      have e2 : Theta.p Theta1.D = Theta1.p Theta1.D := hp1 Theta1.D le_rfl
      have hJadm : J ∈ admissible (Theta.W Theta1.D) (Theta.b Theta1.D) := by
        have hif : admFamily Theta (Theta1.D + 1) =
            (if Theta1.D = Theta.D then
              ({Finset.univ} : Set (Finset (Fin (Theta.p (Theta1.D + 1)))))
            else admissible (Theta.W Theta1.D) (Theta.b Theta1.D)) := rfl
        have h := hJ
        rw [hif] at h
        rw [if_neg hD1lt] at h
        exact h
      show J.map (finCongr ecol).toEmbedding ∈
        (if 0 = Theta2.D then ({Finset.univ} : Set (Finset (Fin (Theta2.p (0 + 1)))))
          else admissible (Theta2.W 0) (Theta2.b 0))
      rw [if_neg hD2pos]
      simp only [admissible, Set.mem_setOf_eq] at hJadm ⊢
      intro i' hi' j' hj' hij hneg
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hi'
      obtain ⟨j0, hj0, rfl⟩ := Finset.mem_map.mp hj'
      have hij' : i ≠ j0 := fun h => hij (by rw [h])
      have hAne : Theta2.W 0 (finCongr ecol i) = -Theta2.W 0 (finCongr ecol j0) :=
        congrArg Prod.fst hneg
      have hBne : Theta2.b 0 (finCongr ecol i) = -Theta2.b 0 (finCongr ecol j0) :=
        congrArg Prod.snd hneg
      refine hJadm i hi j0 hj0 hij' ?_
      have hpt : ∀ (x : Fin (Theta.p (Theta1.D + 1))) (y : Fin (Theta.p Theta1.D)),
          Theta.W Theta1.D x y =
            (Theta2.W 0 * (Theta1.W Theta1.D).submatrix (finCongr hc.symm) id)
              (finCongr ecol x) (finCongr e2 y) := by
        intro x y
        rw [hW2 ecol e2, Matrix.submatrix_apply]
      have hWrow : Theta.W Theta1.D i = -Theta.W Theta1.D j0 := by
        funext c
        show Theta.W Theta1.D i c = -(Theta.W Theta1.D j0 c)
        rw [hpt i c, hpt j0 c]
        simp only [Matrix.mul_apply]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro m _
        rw [hAne, Pi.neg_apply, neg_mul]
      have hbrow : Theta.b Theta1.D i = -Theta.b Theta1.D j0 := by
        rw [hb2 ecol]
        simp only [Pi.add_apply]
        have hM : (Theta2.W 0 *ᵥ (fun m => Theta1.b Theta1.D (finCongr hc.symm m)))
              (finCongr ecol i) =
            -(Theta2.W 0 *ᵥ (fun m => Theta1.b Theta1.D (finCongr hc.symm m)))
              (finCongr ecol j0) := by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro m _
          rw [hAne, Pi.neg_apply, neg_mul]
        rw [hM, hBne]
        ring
      exact Prod.ext hWrow hbrow
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
      intro J hJ
      have e2m : Theta.p (Theta1.D + (k + 1)) = Theta2.p (k + 1) :=
        hp2 (k + 1) (by omega) (by omega)
      have hkD : ¬ (Theta1.D + (k + 1) = Theta.D) := by
        rintro h
        omega
      have hkD' : ¬ (k + 1 = Theta2.D) := by
        rintro h
        omega
      have hWm : ∀ (i : Fin (Theta.p ((Theta1.D + (k + 1)) + 1)))
          (c : Fin (Theta.p (Theta1.D + (k + 1)))),
          Theta.W (Theta1.D + (k + 1)) i c =
            Theta2.W (k + 1) (finCongr ecol i) (finCongr e2m c) := by
        intro i c
        rw [hW3 (k + 1) (by omega) (by omega) ecol e2m, Matrix.submatrix_apply]
        rfl
      have hbm : ∀ i : Fin (Theta.p ((Theta1.D + (k + 1)) + 1)),
          Theta.b (Theta1.D + (k + 1)) i = Theta2.b (k + 1) (finCongr ecol i) := by
        intro i
        rw [hb3 (k + 1) (by omega) (by omega) ecol]
        rfl
      have hJadm : J ∈ admissible (Theta.W (Theta1.D + (k + 1)))
          (Theta.b (Theta1.D + (k + 1))) := by
        have h := hJ
        simp only [admFamily] at h
        split_ifs at h with hc
        · exact absurd hc hkD
        · exact h
      show J.map (finCongr ecol).toEmbedding ∈
        (if k + 1 = Theta2.D then
          ({Finset.univ} : Set (Finset (Fin (Theta2.p ((k + 1) + 1)))))
        else admissible (Theta2.W (k + 1)) (Theta2.b (k + 1)))
      rw [if_neg hkD']
      exact hAdmTrans (Theta.W (Theta1.D + (k + 1))) (Theta.b (Theta1.D + (k + 1)))
        (Theta2.W (k + 1)) (Theta2.b (k + 1)) (finCongr ecol) (finCongr e2m) hWm hbm J hJadm
  have hnorm : ∀ (I : Finset (Fin (Theta.p ((Theta1.D + j) + 1))))
      (J : Finset (Fin (Theta.p (Theta1.D + j)))),
      opNorm (subMat Theta (Theta1.D + j) I J) =
        opNorm (subMat Theta2 j (I.map (finCongr erow).toEmbedding)
          (J.map (finCongr ecol).toEmbedding)) := by
    intro I J
    have hφ : Function.Bijective (fun x : ↑I =>
        (⟨finCongr erow x.1, Finset.mem_map_of_mem _ x.2⟩ :
          ↑(I.map (finCongr erow).toEmbedding))) := by
      constructor
      · intro x y hxy
        have h' : finCongr erow x.1 = finCongr erow y.1 := congrArg Subtype.val hxy
        exact Subtype.ext ((finCongr erow).injective h')
      · intro y
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have hψ : Function.Bijective (fun y : ↑J =>
        (⟨finCongr ecol y.1, Finset.mem_map_of_mem _ y.2⟩ :
          ↑(J.map (finCongr ecol).toEmbedding))) := by
      constructor
      · intro x y hxy
        have h' : finCongr ecol x.1 = finCongr ecol y.1 := congrArg Subtype.val hxy
        exact Subtype.ext ((finCongr ecol).injective h')
      · intro y
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    let φ : ↑I ≃ ↑(I.map (finCongr erow).toEmbedding) :=
      Equiv.ofBijective (fun x : ↑I =>
        (⟨finCongr erow x.1, Finset.mem_map_of_mem _ x.2⟩ :
          ↑(I.map (finCongr erow).toEmbedding))) hφ
    let ψ : ↑J ≃ ↑(J.map (finCongr ecol).toEmbedding) :=
      Equiv.ofBijective (fun y : ↑J =>
        (⟨finCongr ecol y.1, Finset.mem_map_of_mem _ y.2⟩ :
          ↑(J.map (finCongr ecol).toEmbedding))) hψ
    have hmat : subMat Theta (Theta1.D + j) I J =
        (subMat Theta2 j (I.map (finCongr erow).toEmbedding)
          (J.map (finCongr ecol).toEmbedding)).submatrix
            (fun x => φ x) (fun y => ψ y) := by
      funext x y
      simp only [subMat, Matrix.submatrix_apply]
      rw [hW3 j hj1 hj2 erow ecol]
      rfl
    rw [hmat]
    exact statopia_math_node_3857191264_3a2117c2
      (subMat Theta2 j (I.map (finCongr erow).toEmbedding)
        (J.map (finCongr ecol).toEmbedding)) φ ψ
  refine csSup_le hne ?_
  rintro x ⟨I, hI, J, hJ, rfl⟩
  have hI' := hrow I hI
  have hJ' := hcol J hJ
  rw [hnorm I J]
  exact le_csSup hbdd
    ⟨I.map (finCongr erow).toEmbedding, hI', J.map (finCongr ecol).toEmbedding, hJ', rfl⟩
  /- @proof-region region.target-node.session.3c867f25fe6b67b5 end -/

end Statlib.Imported

