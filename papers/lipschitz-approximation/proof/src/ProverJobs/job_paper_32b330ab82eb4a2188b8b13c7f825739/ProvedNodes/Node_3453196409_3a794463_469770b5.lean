import Lean
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Vocabulary
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Base
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.ProvedNodes.Node_1897417333_51830a1a_dd6d700d
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.ProvedNodes.Node_2934059137_d68116d1_241af228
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
theorem statopia_math_node_3453196409_3a794463 : ∀ (Theta Theta1 Theta2 : Net)
    (hD : Theta.D = Theta1.D + Theta2.D)
    (hc : Theta1.p (Theta1.D + 1) = Theta2.p 0)
    (hp1 : ∀ k, k ≤ Theta1.D → Theta.p k = Theta1.p k)
    (hp2 : ∀ j, 1 ≤ j → j ≤ Theta2.D + 1 → Theta.p (Theta1.D + j) = Theta2.p j)
    (hW1 : ∀ k, k < Theta1.D → ∀ (e1 : Theta.p (k + 1) = Theta1.p (k + 1))
      (e2 : Theta.p k = Theta1.p k),
      Theta.W k = (Theta1.W k).submatrix (finCongr e1) (finCongr e2))
    (hb1 : ∀ k, k < Theta1.D → ∀ (e : Theta.p (k + 1) = Theta1.p (k + 1)),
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
    rho Theta ≤ rho Theta2 * rho Theta1 := by
  /- @proof-region region.target-node.session.53689b2be40319dc begin -/
  intro Theta Theta1 Theta2 hD hc hp1 hp2 hW1 hb1 hW2 hb2 hW3 hb3
  have admFamily_nonempty : ∀ (Θ : Net) (k : ℕ), (admFamily Θ k).Nonempty := by
    intro Θ k
    cases k with
    | zero => exact ⟨Finset.univ, rfl⟩
    | succ m =>
      by_cases h : m = Θ.D
      · refine ⟨Finset.univ, ?_⟩
        simp [admFamily, h]
      · refine ⟨∅, ?_⟩
        simp [admFamily, h, admissible]
  have bddAbove_ssnp : ∀ (Θ : Net) (k : ℕ),
      BddAbove {r : ℝ | ∃ I ∈ admFamily Θ (k + 1), ∃ J ∈ admFamily Θ k,
        r = opNorm (subMat Θ k I J)} := by
    intro Θ k
    set F : Finset (Fin (Θ.p (k + 1))) × Finset (Fin (Θ.p k)) → ℝ :=
      fun p => match p with | ⟨I, J⟩ => opNorm (subMat Θ k I J) with hF
    have hsub : {r : ℝ | ∃ I ∈ admFamily Θ (k + 1), ∃ J ∈ admFamily Θ k,
        r = opNorm (subMat Θ k I J)} ⊆ F '' Set.univ := by
      rintro x ⟨I, hI, J, hJ, rfl⟩
      exact ⟨(I, J), Set.mem_univ _, rfl⟩
    exact ((Set.finite_univ.image F).subset hsub).bddAbove
  have hnonneg : ∀ (Θ : Net) (k : ℕ), 0 ≤ ssnpFactor Θ k := by
    intro Θ k
    have hbdd := bddAbove_ssnp Θ k
    obtain ⟨I, hI⟩ := admFamily_nonempty Θ (k + 1)
    obtain ⟨J, hJ⟩ := admFamily_nonempty Θ k
    have hmem : opNorm (subMat Θ k I J) ∈ {r : ℝ | ∃ I ∈ admFamily Θ (k + 1),
        ∃ J ∈ admFamily Θ k, r = opNorm (subMat Θ k I J)} := ⟨I, hI, J, hJ, rfl⟩
    have h0 : 0 ≤ opNorm (subMat Θ k I J) := by
      have h : opNorm (subMat Θ k I J)
          = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (subMat Θ k I J))‖ := rfl
      rw [h]
      exact norm_nonneg _
    exact le_trans h0 (le_csSup hbdd hmem)
  have mkEquiv : ∀ {α β : Type} (f : α ↪ β) (s : Finset α),
      {e : ↑s ≃ ↑(s.map f) // ∀ x : ↑s, (e x).1 = f x.1} := by
    intro α β f s
    classical
    refine ⟨{ toFun := fun x : ↑s => (⟨f x.1, Finset.mem_map_of_mem f x.2⟩ : ↑(s.map f))
              invFun := fun y : ↑(s.map f) =>
                (⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩ : ↑s)
              left_inv := ?_
              right_inv := ?_ }, ?_⟩
    · intro x
      refine Subtype.ext ?_
      exact f.injective (Finset.mem_map.mp (Finset.mem_map_of_mem f x.2)).choose_spec.2
    · intro y
      refine Subtype.ext ?_
      exact (Finset.mem_map.mp y.2).choose_spec.2
    · intro x
      rfl
  have mkEquiv_apply : ∀ {α β : Type} (f : α ↪ β) (s : Finset α) (x : ↑s),
      ((mkEquiv f s).1 x).1 = f x.1 := by
    intro α β f s x
    exact (mkEquiv f s).2 x
  have transfer : ∀ (r n r' n' : ℕ) (W : Matrix (Fin r) (Fin n) ℝ) (W' : Matrix (Fin r') (Fin n') ℝ)
      (c : Fin r → ℝ) (c' : Fin r' → ℝ) (σ : Fin r ≃ Fin r') (τ : Fin n ≃ Fin n'),
      (∀ (i : Fin r) (y : Fin n), W i y = W' (σ i) (τ y)) →
      (∀ (i : Fin r), c i = c' (σ i)) →
      ∀ s : Finset (Fin r), (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (W i, c i) ≠ -(W j, c j)) →
        ∀ i' ∈ s.map σ.toEmbedding, ∀ j' ∈ s.map σ.toEmbedding, i' ≠ j' →
          (W' i', c' i') ≠ -(W' j', c' j') := by
    intro r n r' n' W W' c c' σ τ hW hc s hs i' hi' j' hj' hij'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hi'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hj'
    intro hcon
    refine hs i hi j hj (fun h => hij' (by rw [h])) ?_
    have hfst : W i = -(W j) := by
      funext y
      show W i y = -(W j y)
      calc W i y = W' (σ i) (τ y) := hW i y
        _ = -(W' (σ j) (τ y)) := by
              have h2 := congrFun (congrArg Prod.fst hcon) (τ y)
              simpa using h2
        _ = -(W j y) := by rw [hW j y]
    have hsnd : c i = -c j := by
      have h2 := congrArg Prod.snd hcon
      rw [hc i, hc j]
      simpa using h2
    exact Prod.ext hfst hsnd
  have juntrans : ∀ (e1 : Theta.p (Theta1.D + 1) = Theta2.p 1)
      (e2 : Theta.p Theta1.D = Theta1.p Theta1.D)
      (I : Finset (Fin (Theta.p (Theta1.D + 1)))),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        (Theta.W Theta1.D i, Theta.b Theta1.D i) ≠
          -(Theta.W Theta1.D j, Theta.b Theta1.D j)) →
      ∀ i' ∈ I.map (finCongr e1).toEmbedding, ∀ j' ∈ I.map (finCongr e1).toEmbedding,
        i' ≠ j' → (Theta2.W 0 i', Theta2.b 0 i') ≠ -(Theta2.W 0 j', Theta2.b 0 j') := by
    intro e1 e2 I hI i' hi' j' hj' hij' hcon
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hi'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hj'
    refine hI i hi j hj (fun h => hij' (by rw [h])) ?_
    have hrow : ∀ k, (Theta2.W 0 * (Theta1.W Theta1.D).submatrix (finCongr hc.symm) id)
        (finCongr e1 i) k
        = -((Theta2.W 0 * (Theta1.W Theta1.D).submatrix (finCongr hc.symm) id)
          (finCongr e1 j) k) := by
      intro k
      have hc1 : ∀ mm, Theta2.W 0 (finCongr e1 i) mm = -(Theta2.W 0 (finCongr e1 j) mm) :=
        fun mm => congrFun (congrArg Prod.fst hcon) mm
      show (∑ mm, Theta2.W 0 (finCongr e1 i) mm
            * (Theta1.W Theta1.D).submatrix (finCongr hc.symm) id mm k)
          = -(∑ mm, Theta2.W 0 (finCongr e1 j) mm
            * (Theta1.W Theta1.D).submatrix (finCongr hc.symm) id mm k)
      calc (∑ mm, Theta2.W 0 (finCongr e1 i) mm
              * (Theta1.W Theta1.D).submatrix (finCongr hc.symm) id mm k)
          = ∑ mm, -(Theta2.W 0 (finCongr e1 j) mm
              * (Theta1.W Theta1.D).submatrix (finCongr hc.symm) id mm k) :=
            Finset.sum_congr rfl (fun mm _ => by rw [hc1 mm]; ring)
        _ = -(∑ mm, Theta2.W 0 (finCongr e1 j) mm
              * (Theta1.W Theta1.D).submatrix (finCongr hc.symm) id mm k) :=
            Finset.sum_neg_distrib (fun mm => Theta2.W 0 (finCongr e1 j) mm
              * (Theta1.W Theta1.D).submatrix (finCongr hc.symm) id mm k)
    have hfst : Theta.W Theta1.D i = -(Theta.W Theta1.D j) := by
      funext y
      have hWpt : ∀ (a : Fin (Theta.p (Theta1.D + 1))) (y' : Fin (Theta.p Theta1.D)),
          Theta.W Theta1.D a y'
            = (Theta2.W 0 * (Theta1.W Theta1.D).submatrix (finCongr hc.symm) id)
              (finCongr e1 a) (finCongr e2 y') := by
        intro a y'
        rw [hW2 e1 e2, Matrix.submatrix_apply]
      show Theta.W Theta1.D i y = -(Theta.W Theta1.D j y)
      rw [hWpt i y, hWpt j y]
      exact hrow (finCongr e2 y)
    have hsnd : Theta.b Theta1.D i = -Theta.b Theta1.D j := by
      have hbpt : ∀ (a : Fin (Theta.p (Theta1.D + 1))),
          Theta.b Theta1.D a = (Theta2.W 0 *ᵥ (fun mm => Theta1.b Theta1.D (finCongr hc.symm mm))
            + Theta2.b 0) (finCongr e1 a) := by
        intro a
        simpa using congrFun (hb2 e1) a
      have hmv : (Theta2.W 0 *ᵥ (fun mm => Theta1.b Theta1.D (finCongr hc.symm mm)))
          (finCongr e1 i)
          = -((Theta2.W 0 *ᵥ (fun mm => Theta1.b Theta1.D (finCongr hc.symm mm)))
            (finCongr e1 j)) := by
        have hc1 : ∀ mm, Theta2.W 0 (finCongr e1 i) mm = -(Theta2.W 0 (finCongr e1 j) mm) :=
          fun mm => congrFun (congrArg Prod.fst hcon) mm
        show (∑ mm, Theta2.W 0 (finCongr e1 i) mm
              * (fun m => Theta1.b Theta1.D (finCongr hc.symm m)) mm)
            = -(∑ mm, Theta2.W 0 (finCongr e1 j) mm
              * (fun m => Theta1.b Theta1.D (finCongr hc.symm m)) mm)
        calc (∑ mm, Theta2.W 0 (finCongr e1 i) mm
                * (fun m => Theta1.b Theta1.D (finCongr hc.symm m)) mm)
            = ∑ mm, -(Theta2.W 0 (finCongr e1 j) mm
                * (fun m => Theta1.b Theta1.D (finCongr hc.symm m)) mm) :=
              Finset.sum_congr rfl (fun mm _ => by rw [hc1 mm]; ring)
          _ = -(∑ mm, Theta2.W 0 (finCongr e1 j) mm
                * (fun m => Theta1.b Theta1.D (finCongr hc.symm m)) mm) :=
              Finset.sum_neg_distrib (fun mm => Theta2.W 0 (finCongr e1 j) mm
                * (fun m => Theta1.b Theta1.D (finCongr hc.symm m)) mm)
      have hb : Theta2.b 0 (finCongr e1 i) = -Theta2.b 0 (finCongr e1 j) :=
        congrArg Prod.snd hcon
      rw [hbpt i, hbpt j]
      show (Theta2.W 0 *ᵥ (fun mm => Theta1.b Theta1.D (finCongr hc.symm mm)))
          (finCongr e1 i) + Theta2.b 0 (finCongr e1 i)
        = -((Theta2.W 0 *ᵥ (fun mm => Theta1.b Theta1.D (finCongr hc.symm mm)))
          (finCongr e1 j) + Theta2.b 0 (finCongr e1 j))
      rw [hmv, hb]
      ring
    exact Prod.ext hfst hsnd
  have hkey1 : ∀ k, k < Theta1.D → ssnpFactor Theta k ≤ ssnpFactor Theta1 k := by
    intro k hk
    have hkD : k ≠ Theta.D := by omega
    have hkD1 : k ≠ Theta1.D := by omega
    have e1 : Theta.p (k + 1) = Theta1.p (k + 1) := hp1 (k + 1) (by omega)
    have e2 : Theta.p k = Theta1.p k := hp1 k (by omega)
    have hWpt : ∀ (i : Fin (Theta.p (k + 1))) (y : Fin (Theta.p k)),
        Theta.W k i y = Theta1.W k (finCongr e1 i) (finCongr e2 y) := by
      intro i y
      rw [hW1 k hk e1 e2, Matrix.submatrix_apply]
    have hbpt : ∀ (i : Fin (Theta.p (k + 1))), Theta.b k i = Theta1.b k (finCongr e1 i) := by
      intro i
      simpa using congrFun (hb1 k hk e1) i
    have hrowadm : admFamily Theta (k + 1) = admissible (Theta.W k) (Theta.b k) := by
      simp only [admFamily, if_neg hkD]
    have hrowadm1 : admFamily Theta1 (k + 1) = admissible (Theta1.W k) (Theta1.b k) := by
      simp only [admFamily, if_neg hkD1]
    have hrowtrans : ∀ I : Finset (Fin (Theta.p (k + 1))), I ∈ admFamily Theta (k + 1) →
        I.map (finCongr e1).toEmbedding ∈ admFamily Theta1 (k + 1) := by
      intro I hI
      rw [hrowadm] at hI
      rw [hrowadm1]
      have hI' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          (Theta.W k i, Theta.b k i) ≠ -(Theta.W k j, Theta.b k j) := by
        simpa only [admissible] using hI
      simpa only [admissible] using
        transfer (Theta.p (k + 1)) (Theta.p k) (Theta1.p (k + 1)) (Theta1.p k)
          (Theta.W k) (Theta1.W k) (Theta.b k) (Theta1.b k) (finCongr e1) (finCongr e2)
          hWpt hbpt I hI'
    have hcoltrans : ∀ J : Finset (Fin (Theta.p k)), J ∈ admFamily Theta k →
        J.map (finCongr e2).toEmbedding ∈ admFamily Theta1 k := by
      cases k with
      | zero =>
        intro J hJ
        have hJ' : J = Finset.univ := by simpa using hJ
        have hmap : J.map (finCongr e2).toEmbedding = Finset.univ := by
          rw [hJ', Finset.map_univ_equiv]
        rw [hmap]
        simp [admFamily]
      | succ m =>
        have hmD : m ≠ Theta.D := by omega
        have hmD1 : m ≠ Theta1.D := by omega
        have e3 : Theta.p m = Theta1.p m := hp1 m (by omega)
        have hWpt' : ∀ (i : Fin (Theta.p (m + 1))) (y : Fin (Theta.p m)),
            Theta.W m i y = Theta1.W m (finCongr e2 i) (finCongr e3 y) := by
          intro i y
          rw [hW1 m (by omega) e2 e3, Matrix.submatrix_apply]
        have hbpt' : ∀ (i : Fin (Theta.p (m + 1))),
            Theta.b m i = Theta1.b m (finCongr e2 i) := by
          intro i
          simpa using congrFun (hb1 m (by omega) e2) i
        have hadmm : admFamily Theta (m + 1) = admissible (Theta.W m) (Theta.b m) := by
          simp only [admFamily, if_neg hmD]
        have hadmm1 : admFamily Theta1 (m + 1) = admissible (Theta1.W m) (Theta1.b m) := by
          simp only [admFamily, if_neg hmD1]
        intro J hJ
        rw [hadmm] at hJ
        rw [hadmm1]
        have hJ' : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
            (Theta.W m i, Theta.b m i) ≠ -(Theta.W m j, Theta.b m j) := by
          simpa only [admissible] using hJ
        simpa only [admissible] using
          transfer (Theta.p (m + 1)) (Theta.p m) (Theta1.p (m + 1)) (Theta1.p m)
            (Theta.W m) (Theta1.W m) (Theta.b m) (Theta1.b m) (finCongr e2) (finCongr e3)
            hWpt' hbpt' J hJ'
    have hnorm : ∀ (I : Finset (Fin (Theta.p (k + 1)))) (J : Finset (Fin (Theta.p k))),
        opNorm (subMat Theta k I J) = opNorm (subMat Theta1 k
          (I.map (finCongr e1).toEmbedding) (J.map (finCongr e2).toEmbedding)) := by
      intro I J
      have hf1 : ∀ i : ↑I, ↑((mkEquiv (finCongr e1).toEmbedding I).1 i) = (finCongr e1) i.1 := by
        intro i
        simpa using mkEquiv_apply (finCongr e1).toEmbedding I i
      have hf2 : ∀ j : ↑J, ↑((mkEquiv (finCongr e2).toEmbedding J).1 j) = (finCongr e2) j.1 := by
        intro j
        simpa using mkEquiv_apply (finCongr e2).toEmbedding J j
      have hsub : subMat Theta k I J = (subMat Theta1 k
          (I.map (finCongr e1).toEmbedding) (J.map (finCongr e2).toEmbedding)).submatrix
          (fun i => (mkEquiv (finCongr e1).toEmbedding I).1 i)
          (fun j => (mkEquiv (finCongr e2).toEmbedding J).1 j) := by
        ext i j
        simp only [subMat, Matrix.submatrix_apply, hWpt i.1 j.1, hf1, hf2]
      rw [hsub, statopia_math_node_3857191264_3a2117c2 (subMat Theta1 k
        (I.map (finCongr e1).toEmbedding) (J.map (finCongr e2).toEmbedding))
        (mkEquiv (finCongr e1).toEmbedding I).1 (mkEquiv (finCongr e2).toEmbedding J).1]
    obtain ⟨I₀, hI₀⟩ := admFamily_nonempty Theta (k + 1)
    obtain ⟨J₀, hJ₀⟩ := admFamily_nonempty Theta k
    refine csSup_le ⟨opNorm (subMat Theta k I₀ J₀), I₀, hI₀, J₀, hJ₀, rfl⟩ ?_
    rintro x ⟨I, hI, J, hJ, rfl⟩
    exact le_csSup (bddAbove_ssnp Theta1 k)
      ⟨I.map (finCongr e1).toEmbedding, hrowtrans I hI,
       J.map (finCongr e2).toEmbedding, hcoltrans J hJ, hnorm I J⟩
  have hkey2 : ∀ j, 1 ≤ j → j ≤ Theta2.D →
      ssnpFactor Theta (Theta1.D + j) ≤ ssnpFactor Theta2 j :=
    statopia_math_node_1897417333_51830a1a Theta Theta1 Theta2 hD hc hp1 hp2 hW1 hb1 hW2 hb2 hW3 hb3
  have hkeyj : ssnpFactor Theta Theta1.D
      ≤ ssnpFactor Theta2 0 * ssnpFactor Theta1 Theta1.D :=
    statopia_math_node_2934059137_d68116d1 Theta Theta1 Theta2 hD hc hp1 hp2 hW1 hb1 hW2 hb2 hW3 hb3
  have hsplit : rho Theta
      = (∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta k) * ssnpFactor Theta Theta1.D
        * (∏ j ∈ Finset.range Theta2.D, ssnpFactor Theta (Theta1.D + (j + 1))) := by
    rw [rho, hD, Nat.add_assoc, Finset.prod_range_add]
    rw [Finset.prod_range_succ']
    simp only [Nat.add_zero]
    ring
  have h1 : rho Theta1
      = (∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta1 k) * ssnpFactor Theta1 Theta1.D := by
    rw [rho, Finset.prod_range_succ]
  have h2 : rho Theta2
      = ssnpFactor Theta2 0 * (∏ k ∈ Finset.range Theta2.D, ssnpFactor Theta2 (k + 1)) := by
    rw [rho, Finset.prod_range_succ']
    ring
  have hprod1 : (∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta k)
      ≤ ∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta1 k :=
    Finset.prod_le_prod (fun k _ => hnonneg Theta k)
      (fun k hk => hkey1 k (Finset.mem_range.mp hk))
  have hprod2 : (∏ j ∈ Finset.range Theta2.D, ssnpFactor Theta (Theta1.D + (j + 1)))
      ≤ ∏ j ∈ Finset.range Theta2.D, ssnpFactor Theta2 (j + 1) :=
    Finset.prod_le_prod (fun j _ => hnonneg Theta (Theta1.D + (j + 1))) (fun j hj => by
      have hj' : j + 1 ≤ Theta2.D := by
        have := Finset.mem_range.mp hj
        omega
      exact hkey2 (j + 1) (by omega) hj')
  rw [hsplit, h1, h2]
  have hA1 : 0 ≤ ∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta1 k :=
    Finset.prod_nonneg (fun k _ => hnonneg Theta1 k)
  have hC1 : 0 ≤ ∏ j ∈ Finset.range Theta2.D, ssnpFactor Theta (Theta1.D + (j + 1)) :=
    Finset.prod_nonneg (fun j _ => hnonneg Theta (Theta1.D + (j + 1)))
  have hmid : (∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta k) * ssnpFactor Theta Theta1.D
      ≤ (∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta1 k)
        * (ssnpFactor Theta2 0 * ssnpFactor Theta1 Theta1.D) := by
    have h1' := mul_le_mul_of_nonneg_right hprod1 (hnonneg Theta Theta1.D)
    have h2' := mul_le_mul_of_nonneg_left hkeyj hA1
    calc (∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta k) * ssnpFactor Theta Theta1.D
        ≤ (∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta1 k) * ssnpFactor Theta Theta1.D := h1'
      _ ≤ (∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta1 k)
            * (ssnpFactor Theta2 0 * ssnpFactor Theta1 Theta1.D) := h2'
  have hstep : (∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta k) * ssnpFactor Theta Theta1.D
      * (∏ j ∈ Finset.range Theta2.D, ssnpFactor Theta (Theta1.D + (j + 1)))
      ≤ (ssnpFactor Theta2 0 * (∏ j ∈ Finset.range Theta2.D, ssnpFactor Theta2 (j + 1)))
        * ((∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta1 k) * ssnpFactor Theta1 Theta1.D) := by
    have hb : 0 ≤ (∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta1 k)
        * (ssnpFactor Theta2 0 * ssnpFactor Theta1 Theta1.D) :=
      mul_nonneg hA1 (mul_nonneg (hnonneg Theta2 0) (hnonneg Theta1 Theta1.D))
    have h1' := mul_le_mul_of_nonneg_right hmid hC1
    have h2' := mul_le_mul_of_nonneg_left hprod2 hb
    calc (∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta k) * ssnpFactor Theta Theta1.D
          * (∏ j ∈ Finset.range Theta2.D, ssnpFactor Theta (Theta1.D + (j + 1)))
        ≤ ((∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta1 k)
            * (ssnpFactor Theta2 0 * ssnpFactor Theta1 Theta1.D))
          * (∏ j ∈ Finset.range Theta2.D, ssnpFactor Theta (Theta1.D + (j + 1))) := h1'
      _ ≤ ((∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta1 k)
            * (ssnpFactor Theta2 0 * ssnpFactor Theta1 Theta1.D))
          * (∏ j ∈ Finset.range Theta2.D, ssnpFactor Theta2 (j + 1)) := h2'
      _ = (ssnpFactor Theta2 0 * (∏ j ∈ Finset.range Theta2.D, ssnpFactor Theta2 (j + 1)))
            * ((∏ k ∈ Finset.range Theta1.D, ssnpFactor Theta1 k) * ssnpFactor Theta1 Theta1.D) := by
          ring
  exact hstep
  /- @proof-region region.target-node.session.53689b2be40319dc end -/

end Statlib.Imported

