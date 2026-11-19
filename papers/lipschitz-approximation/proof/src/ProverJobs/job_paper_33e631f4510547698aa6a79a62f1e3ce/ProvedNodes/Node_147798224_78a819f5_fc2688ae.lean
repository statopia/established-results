import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_1686142488_06135b24_5df2c846
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2107152695_e125b1dd_5d101689
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2165854862_8adcfd19_7ef20f0a
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_97128302_b476d2fe_cb7ece69

namespace PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce



open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNP then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNP))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_147798224_78a819f5 : ∀ (D1 D2 : ℕ) (p1 p2 : ℕ → ℕ)
    (Theta1 : Representation D1 p1) (Theta2 : Representation D2 p2)
    (hcomp : p1 (D1 + 1) = p2 0)
    (p : ℕ → ℕ) (Theta : Representation (D1 + D2) p)
    (hple : ∀ k : ℕ, k ≤ D1 → p k = p1 k)
    (hpgt : ∀ k : ℕ, ¬ k ≤ D1 → p k = p2 (k - D1))
    (hWmid : ∀ (l : Fin (D1 + D2 + 1)) (hl : l.val = D1),
      Theta.W l =
        (((Theta2.W (⟨0, by omega⟩ : Fin (D2 + 1))).submatrix id (Fin.cast hcomp)) *
          (Theta1.W (⟨D1, by omega⟩ : Fin (D1 + 1)))).submatrix
          (Fin.cast (by
            have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
            have h2 : l.val + 1 - D1 = 0 + 1 := by omega
            rw [h1, h2]))
          (Fin.cast (by
            rw [hl]
            exact hple D1 (by omega))))
    (hBmid : ∀ (l : Fin (D1 + D2 + 1)) (hl : l.val = D1),
      Theta.b l = fun i =>
        ((((Theta2.W (⟨0, Nat.succ_pos D2⟩ : Fin (D2 + 1))).submatrix id
              (Fin.cast hcomp)).mulVec
            (Theta1.b (⟨D1, by omega⟩ : Fin (D1 + 1)))) +
          (Theta2.b (⟨0, Nat.succ_pos D2⟩ : Fin (D2 + 1))))
          ((Fin.cast (by
            have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
            have h2 : l.val + 1 - D1 = 0 + 1 := by omega
            rw [h1, h2])) i))
    (hWhigh : ∀ (l : Fin (D1 + D2 + 1)) (hge : ¬ l.val < D1) (hne : ¬ l.val = D1),
      Theta.W l =
        (Theta2.W (⟨l.val - (D1 + 1) + 1, by omega⟩ : Fin (D2 + 1))).submatrix
          (Fin.cast (by
            have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
            have h2 : l.val + 1 - D1 = l.val - (D1 + 1) + 1 + 1 := by omega
            rw [h1, h2]))
          (Fin.cast (by
            have h1 : p l.val = p2 (l.val - D1) := hpgt l.val (by omega)
            have h2 : l.val - D1 = l.val - (D1 + 1) + 1 := by omega
            rw [h1, h2])))
    (hBhigh : ∀ (l : Fin (D1 + D2 + 1)) (hge : ¬ l.val < D1) (hne : ¬ l.val = D1),
      Theta.b l = fun i =>
        Theta2.b (⟨l.val - (D1 + 1) + 1, by omega⟩ : Fin (D2 + 1))
          ((Fin.cast (by
            have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
            have h2 : l.val + 1 - D1 = l.val - (D1 + 1) + 1 + 1 := by omega
            rw [h1, h2])) i)),
    ∀ (k : ℕ) (hk : k < D2) (a : D1 + 1 + k < D1 + D2 + 1) (b : k + 1 < D2 + 1),
      ssnp Theta ⟨D1 + 1 + k, a⟩ ≤ ssnp Theta2 ⟨k + 1, b⟩ := by
  /- @proof-region region.target-node.session.9019341b068bdc63 begin -/
  intro D1 D2 p1 p2 Theta1 Theta2 hcomp p Theta hple hpgt hWmid hBmid hWhigh hBhigh k hk a b
  classical
  obtain ⟨hne1, hbdd1, hnn1, hsup1, hpos1⟩ :=
    statopia_math_node_97128302_b476d2fe (D1 + D2) p Theta
      (⟨D1 + 1 + k, a⟩ : Fin (D1 + D2 + 1))
  have hjlt : D1 + 1 + k - (D1 + 1) + 1 < D2 + 1 := by omega
  obtain ⟨hne2, hbdd2, hnn2, hsup2, hpos2⟩ :=
    statopia_math_node_97128302_b476d2fe D2 p2 Theta2
      (⟨D1 + 1 + k - (D1 + 1) + 1, hjlt⟩ : Fin (D2 + 1))
  let S1 : Set ℝ := {v : ℝ |
    ∃ I ∈ Ifam Theta (⟨D1 + 1 + k, a⟩ : Fin (D1 + D2 + 1)).succ,
      ∃ J ∈ Ifam Theta (⟨D1 + 1 + k, a⟩ : Fin (D1 + D2 + 1)).castSucc,
        v = Statlib.HighDim.MatrixAnalysis.opNorm
          ((Theta.W ⟨D1 + 1 + k, a⟩).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))}
  let S2 : Set ℝ := {v : ℝ |
    ∃ I ∈ Ifam Theta2 (⟨D1 + 1 + k - (D1 + 1) + 1, hjlt⟩ : Fin (D2 + 1)).succ,
      ∃ J ∈ Ifam Theta2 (⟨D1 + 1 + k - (D1 + 1) + 1, hjlt⟩ : Fin (D2 + 1)).castSucc,
        v = Statlib.HighDim.MatrixAnalysis.opNorm
          ((Theta2.W ⟨D1 + 1 + k - (D1 + 1) + 1, hjlt⟩).submatrix
            (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))}
  have mem_Iadmiss : ∀ {r q : ℕ} (W : Matrix (Fin r) (Fin q) ℝ) (b : Fin r → ℝ)
      (I : Finset (Fin r)),
      (I ∈ Iadmiss W b ↔ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (W i, b i) ≠ -(W j, b j)) := by
    intro r q W b I
    simp [Iadmiss]
  have cast_val : ∀ {n m : ℕ} (h : n = m) (x : Fin n), (Fin.cast h x).val = x.val :=
    fun h x => rfl
  have oEinj : ∀ {β : Type} [LinearOrder β] (s : Finset β) (i j : Fin s.card),
      s.orderEmbOfFin rfl i = s.orderEmbOfFin rfl j → i = j := by
    intro β _ s i j hij
    exact Fin.ext ((Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := s) (h := rfl) (h' := rfl)).mp hij)
  have val_dom : ∀ {r c r' c' : ℕ} (A : Matrix (Fin r') (Fin c') ℝ)
      (e : Fin r → Fin r') (f : Fin c → Fin c')
      (I : Finset (Fin r)) (J : Finset (Fin c))
      (I' : Finset (Fin r')) (J' : Finset (Fin c'))
      (he : Function.Injective e) (hf : Function.Injective f)
      (hI : ∀ i : Fin I.card, e ((I.orderEmbOfFin rfl) i) ∈ I')
      (hJ : ∀ j : Fin J.card, f ((J.orderEmbOfFin rfl) j) ∈ J'),
      Statlib.HighDim.MatrixAnalysis.opNorm
          (A.submatrix (e ∘ I.orderEmbOfFin rfl) (f ∘ J.orderEmbOfFin rfl)) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm
          (A.submatrix (I'.orderEmbOfFin rfl) (J'.orderEmbOfFin rfl)) := by
    intro r c r' c' A e f I J I' J' he hf hI hJ
    obtain ⟨-, -, -, hclaused, -, -, -⟩ := statopia_math_node_2107152695_e125b1dd r' c' A
    let σ : Fin I.card → Fin I'.card := fun i =>
      (I'.orderIsoOfFin rfl).symm ⟨e ((I.orderEmbOfFin rfl) i), hI i⟩
    let τ : Fin J.card → Fin J'.card := fun j =>
      (J'.orderIsoOfFin rfl).symm ⟨f ((J.orderEmbOfFin rfl) j), hJ j⟩
    have hσkey : ∀ i : Fin I.card, (I'.orderEmbOfFin rfl) (σ i) = e ((I.orderEmbOfFin rfl) i) := by
      intro i
      have h1 : (I'.orderIsoOfFin rfl) (σ i) = ⟨e ((I.orderEmbOfFin rfl) i), hI i⟩ :=
        OrderIso.apply_symm_apply _ _
      have h2 := congrArg Subtype.val h1
      rw [Finset.coe_orderIsoOfFin_apply] at h2
      simpa using h2
    have hτkey : ∀ j : Fin J.card, (J'.orderEmbOfFin rfl) (τ j) = f ((J.orderEmbOfFin rfl) j) := by
      intro j
      have h1 : (J'.orderIsoOfFin rfl) (τ j) = ⟨f ((J.orderEmbOfFin rfl) j), hJ j⟩ :=
        OrderIso.apply_symm_apply _ _
      have h2 := congrArg Subtype.val h1
      rw [Finset.coe_orderIsoOfFin_apply] at h2
      simpa using h2
    have hσinj : Function.Injective σ := by
      intro i j hij
      have h3 : e ((I.orderEmbOfFin rfl) i) = e ((I.orderEmbOfFin rfl) j) := by
        rw [← hσkey i, ← hσkey j, hij]
      exact oEinj I i j (he h3)
    have hτinj : Function.Injective τ := by
      intro i j hij
      have h3 : f ((J.orderEmbOfFin rfl) i) = f ((J.orderEmbOfFin rfl) j) := by
        rw [← hτkey i, ← hτkey j, hij]
      exact oEinj J i j (hf h3)
    have hstep := hclaused I'.card J'.card I.card J.card
      (A.submatrix (I'.orderEmbOfFin rfl) (J'.orderEmbOfFin rfl)) σ τ hσinj hτinj
    rw [Matrix.submatrix_submatrix] at hstep
    have hmat : A.submatrix (e ∘ I.orderEmbOfFin rfl) (f ∘ J.orderEmbOfFin rfl)
        = A.submatrix ((I'.orderEmbOfFin rfl) ∘ σ) ((J'.orderEmbOfFin rfl) ∘ τ) := by
      ext i j
      simp only [Matrix.submatrix_apply, Function.comp_apply, hσkey, hτkey]
    rw [hmat]
    exact hstep
  have Iadmiss_transfer : ∀ {r r' q q' : ℕ} (W : Matrix (Fin r) (Fin q) ℝ) (b : Fin r → ℝ)
      (W2 : Matrix (Fin r') (Fin q') ℝ) (b2 : Fin r' → ℝ)
      (g : Fin r → Fin r') (e : Fin q → Fin q') (hg : Function.Injective g)
      (hW : ∀ i j, W2 (g i) (e j) = W i j) (hb : ∀ i, b2 (g i) = b i)
      (I : Finset (Fin r)), I ∈ Iadmiss W b → I.image g ∈ Iadmiss W2 b2 := by
    intro r r' q q' W b W2 b2 g e hg hW hb I hI
    rw [mem_Iadmiss] at hI ⊢
    intro u hu v hv huv hcon
    obtain ⟨i, hiI, hgi⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hjI, hgj⟩ := Finset.mem_image.mp hv
    rw [← hgi, ← hgj] at huv hcon
    have hij : i ≠ j := fun h => huv (by rw [h])
    have hW2 : W2 (g i) = -(W2 (g j)) := by
      have := congrArg (fun p : (Fin q' → ℝ) × ℝ => p.1) hcon
      simpa using this
    have hb2 : b2 (g i) = -(b2 (g j)) := by
      have := congrArg (fun p : (Fin q' → ℝ) × ℝ => p.2) hcon
      simpa using this
    have hW1 : W i = -(W j) := by
      funext k
      calc W i k = W2 (g i) (e k) := (hW i k).symm
        _ = (-(W2 (g j))) (e k) := by rw [hW2]
        _ = -(W2 (g j) (e k)) := rfl
        _ = -(W j k) := by rw [hW j k]
    have hb1 : b i = -(b j) := by
      calc b i = b2 (g i) := (hb i).symm
        _ = -(b2 (g j)) := hb2
        _ = -(b j) := by rw [hb j]
    refine hI i hiI j hjI hij ?_
    rw [hW1, hb1]
    rfl
  have W_cast : ∀ {D : ℕ} {q : ℕ → ℕ} (Xi : Representation D q) (n1 n2 : ℕ) (hv : n1 = n2)
      (h1 : n1 < D + 1) (h2 : n2 < D + 1) (i : Fin (q (n1 + 1))) (j : Fin (q n1)),
      Xi.W (⟨n2, h2⟩ : Fin (D + 1)) (Fin.cast (by rw [hv]) i) (Fin.cast (by rw [hv]) j)
        = Xi.W (⟨n1, h1⟩ : Fin (D + 1)) i j := by
    intro D q Xi n1 n2 hv h1 h2 i j
    subst hv
    have e1 : Fin.cast (rfl : q (n1 + 1) = q (n1 + 1)) i = i := Fin.ext (cast_val _ i)
    have e2 : Fin.cast (rfl : q n1 = q n1) j = j := Fin.ext (cast_val _ j)
    rw [e1, e2]
  have b_cast : ∀ {D : ℕ} {q : ℕ → ℕ} (Xi : Representation D q) (n1 n2 : ℕ) (hv : n1 = n2)
      (h1 : n1 < D + 1) (h2 : n2 < D + 1) (i : Fin (q (n1 + 1))),
      Xi.b (⟨n2, h2⟩ : Fin (D + 1)) (Fin.cast (by rw [hv]) i)
        = Xi.b (⟨n1, h1⟩ : Fin (D + 1)) i := by
    intro D q Xi n1 n2 hv h1 h2 i
    subst hv
    have e1 : Fin.cast (rfl : q (n1 + 1) = q (n1 + 1)) i = i := Fin.ext (cast_val _ i)
    rw [e1]
  have hdom : ∀ v ∈ S1, v ≤ sSup S2 := by
    intro v hv
    obtain ⟨I, hI, J, hJ, rfl⟩ := hv
    rcases k with _ | k'
    · have h0 := statopia_math_node_2165854862_8adcfd19 D1 D2 p1 p2 Theta1 Theta2 hcomp p Theta
        hple hpgt hWmid hBmid hWhigh hBhigh hk a b
      have hidx : (⟨D1 + 1 + 0 - (D1 + 1) + 1, hjlt⟩ : Fin (D2 + 1)) = ⟨1, b⟩ :=
        Fin.ext (by show D1 + 1 + 0 - (D1 + 1) + 1 = 1; omega)
      have hright : ssnp Theta2 (⟨1, b⟩ : Fin (D2 + 1)) ≤ sSup S2 := by
        refine le_of_eq ?_
        rw [← hidx, hsup2]
      have hleft : Statlib.HighDim.MatrixAnalysis.opNorm
            ((Theta.W ⟨D1 + 1 + 0, a⟩).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))
          ≤ ssnp Theta (⟨D1 + 1 + 0, a⟩ : Fin (D1 + D2 + 1)) := by
        rw [hsup1]
        exact le_csSup hbdd1 ⟨I, hI, J, hJ, rfl⟩
      exact le_trans hleft (le_trans h0 hright)
    · have hge : ¬ D1 + 1 + (k' + 1) < D1 := by omega
      have hne : ¬ D1 + 1 + (k' + 1) = D1 := by omega
      have hWmain := hWhigh (⟨D1 + 1 + (k' + 1), a⟩ : Fin (D1 + D2 + 1)) hge hne
      have hrow : p (D1 + 1 + (k' + 1) + 1) = p2 (D1 + 1 + (k' + 1) - (D1 + 1) + 1 + 1) := by
        have h1 : p (D1 + 1 + (k' + 1) + 1) = p2 (D1 + 1 + (k' + 1) + 1 - D1) := hpgt _ (by omega)
        have h2 : D1 + 1 + (k' + 1) + 1 - D1 = D1 + 1 + (k' + 1) - (D1 + 1) + 1 + 1 := by omega
        rw [h1, h2]
      have hcol : p (D1 + 1 + (k' + 1)) = p2 (D1 + 1 + (k' + 1) - (D1 + 1) + 1) := by
        have h1 : p (D1 + 1 + (k' + 1)) = p2 (D1 + 1 + (k' + 1) - D1) := hpgt _ (by omega)
        have h2 : D1 + 1 + (k' + 1) - D1 = D1 + 1 + (k' + 1) - (D1 + 1) + 1 := by omega
        rw [h1, h2]
      let grow : Fin (p (D1 + 1 + (k' + 1) + 1)) →
          Fin (p2 (D1 + 1 + (k' + 1) - (D1 + 1) + 1 + 1)) := Fin.cast hrow
      let ecol : Fin (p (D1 + 1 + (k' + 1))) →
          Fin (p2 (D1 + 1 + (k' + 1) - (D1 + 1) + 1)) := Fin.cast hcol
      have hval : Statlib.HighDim.MatrixAnalysis.opNorm
            ((Theta.W ⟨D1 + 1 + (k' + 1), a⟩).submatrix
              (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))
          = Statlib.HighDim.MatrixAnalysis.opNorm
            ((Theta2.W ⟨D1 + 1 + (k' + 1) - (D1 + 1) + 1, hjlt⟩).submatrix
              (grow ∘ I.orderEmbOfFin rfl) (ecol ∘ J.orderEmbOfFin rfl)) := by
        rw [hWmain, Matrix.submatrix_submatrix]
      have hBmain := hBhigh (⟨D1 + 1 + (k' + 1), a⟩ : Fin (D1 + D2 + 1)) hge hne
      have hWentry : ∀ (i : Fin (p (D1 + 1 + (k' + 1) + 1))) (j : Fin (p (D1 + 1 + (k' + 1)))),
          Theta2.W ⟨D1 + 1 + (k' + 1) - (D1 + 1) + 1, hjlt⟩ (grow i) (ecol j)
            = Theta.W ⟨D1 + 1 + (k' + 1), a⟩ i j := by
        intro i j
        simp only [hWmain, Matrix.submatrix_apply, grow, ecol]
      have hBentry : ∀ (i : Fin (p (D1 + 1 + (k' + 1) + 1))),
          Theta2.b ⟨D1 + 1 + (k' + 1) - (D1 + 1) + 1, hjlt⟩ (grow i)
            = Theta.b ⟨D1 + 1 + (k' + 1), a⟩ i := by
        intro i
        simp only [hBmain, grow]
      have hprobe : I ∈ Iadmiss (Theta.W ⟨D1 + 1 + (k' + 1), a⟩) (Theta.b ⟨D1 + 1 + (k' + 1), a⟩) ∨
          I = Finset.univ := by
        have h1 := hI
        simp only [Ifam, IfamAux, Fin.succ, Fin.castSucc] at h1
        split_ifs at h1 with hc
        · exact Or.inr (by simpa using h1)
        · exact Or.inl h1
      have hIwit : ∃ I' : Finset (Fin (p2 (D1 + 1 + (k' + 1) - (D1 + 1) + 1 + 1))),
          I' ∈ Ifam Theta2 (⟨D1 + 1 + (k' + 1) - (D1 + 1) + 1, hjlt⟩ : Fin (D2 + 1)).succ ∧
            (∀ i : Fin I.card, grow ((I.orderEmbOfFin rfl) i) ∈ I') := by
        have h1 := hI
        simp only [Ifam, IfamAux, Fin.succ, Fin.castSucc] at h1
        split_ifs at h1 with hc
        · refine ⟨Finset.univ, ?_, fun i => Finset.mem_univ _⟩
          simp only [Ifam, IfamAux, Fin.succ]
          split_ifs with hc2
          · simp
          · omega
        · have hIi : I ∈ Iadmiss (Theta.W ⟨D1 + 1 + (k' + 1), a⟩)
              (Theta.b ⟨D1 + 1 + (k' + 1), a⟩) := h1
          have htrans := Iadmiss_transfer (Theta.W ⟨D1 + 1 + (k' + 1), a⟩)
            (Theta.b ⟨D1 + 1 + (k' + 1), a⟩)
            (Theta2.W ⟨D1 + 1 + (k' + 1) - (D1 + 1) + 1, hjlt⟩)
            (Theta2.b ⟨D1 + 1 + (k' + 1) - (D1 + 1) + 1, hjlt⟩)
            grow ecol (Fin.cast_injective hrow) hWentry hBentry I hIi
          refine ⟨I.image grow, ?_,
            fun i => Finset.mem_image_of_mem grow (Finset.orderEmbOfFin_mem I rfl i)⟩
          simp only [Ifam, IfamAux, Fin.succ]
          split_ifs with hc2
          · omega
          · exact htrans
      have hge' : ¬ D1 + 1 + k' < D1 := by omega
      have hne' : ¬ D1 + 1 + k' = D1 := by omega
      have hWlow := hWhigh (⟨D1 + 1 + k', by omega⟩ : Fin (D1 + D2 + 1)) hge' hne'
      have hBlow := hBhigh (⟨D1 + 1 + k', by omega⟩ : Fin (D1 + D2 + 1)) hge' hne'
      have hrow' : p (D1 + 1 + k' + 1) = p2 ((D1 + 1 + k') - (D1 + 1) + 1 + 1) := by
        have h1 : p (D1 + 1 + k' + 1) = p2 (D1 + 1 + k' + 1 - D1) := hpgt _ (by omega)
        have h2 : D1 + 1 + k' + 1 - D1 = (D1 + 1 + k') - (D1 + 1) + 1 + 1 := by omega
        rw [h1, h2]
      have hcol' : p (D1 + 1 + k') = p2 ((D1 + 1 + k') - (D1 + 1) + 1) := by
        have h1 : p (D1 + 1 + k') = p2 (D1 + 1 + k' - D1) := hpgt _ (by omega)
        have h2 : D1 + 1 + k' - D1 = (D1 + 1 + k') - (D1 + 1) + 1 := by omega
        rw [h1, h2]
      let grow' : Fin (p ((D1 + 1 + k') + 1)) →
          Fin (p2 ((D1 + 1 + k') - (D1 + 1) + 1 + 1)) := Fin.cast hrow'
      let ecol' : Fin (p (D1 + 1 + k')) →
          Fin (p2 ((D1 + 1 + k') - (D1 + 1) + 1)) := Fin.cast hcol'
      have hWentry' : ∀ (i : Fin (p (D1 + 1 + k' + 1))) (j : Fin (p (D1 + 1 + k'))),
          Theta2.W ⟨(D1 + 1 + k') - (D1 + 1) + 1, by omega⟩ (grow' i) (ecol' j)
            = Theta.W ⟨D1 + 1 + k', by omega⟩ i j := by
        intro i j
        simp only [hWlow, Matrix.submatrix_apply, grow', ecol']
      have hBentry' : ∀ (i : Fin (p (D1 + 1 + k' + 1))),
          Theta2.b ⟨(D1 + 1 + k') - (D1 + 1) + 1, by omega⟩ (grow' i)
            = Theta.b ⟨D1 + 1 + k', by omega⟩ i := by
        intro i
        simp only [hBlow, grow']
      have hJwit : ∃ J' : Finset (Fin (p2 (D1 + 1 + (k' + 1) - (D1 + 1) + 1))),
          J' ∈ Ifam Theta2 (⟨D1 + 1 + (k' + 1) - (D1 + 1) + 1, hjlt⟩ : Fin (D2 + 1)).castSucc ∧
            (∀ j : Fin J.card, ecol ((J.orderEmbOfFin rfl) j) ∈ J') := by
        have hJi : J ∈ Iadmiss (Theta.W ⟨D1 + 1 + k', by omega⟩)
            (Theta.b ⟨D1 + 1 + k', by omega⟩) := by
          have hpos : ¬ (D1 + 1 + k' = D1 + D2) := by omega
          have hfam : Ifam Theta (⟨D1 + 1 + (k' + 1), a⟩ : Fin (D1 + D2 + 1)).castSucc
              = Iadmiss (Theta.W ⟨D1 + 1 + k', by omega⟩)
                  (Theta.b ⟨D1 + 1 + k', by omega⟩) := by
            show IfamAux (D1 + D2) p Theta ((D1 + 1 + k') + 1) (by omega) = _
            simp only [IfamAux]
            exact dif_neg hpos
          rw [hfam] at hJ
          exact hJ
        have hstep1 := Iadmiss_transfer (Theta.W ⟨D1 + 1 + k', by omega⟩)
          (Theta.b ⟨D1 + 1 + k', by omega⟩)
          (Theta2.W ⟨(D1 + 1 + k') - (D1 + 1) + 1, by omega⟩)
          (Theta2.b ⟨(D1 + 1 + k') - (D1 + 1) + 1, by omega⟩)
          grow' ecol' (Fin.cast_injective hrow') hWentry' hBentry' J hJi
        have hv : (D1 + 1 + k') - (D1 + 1) + 1 = D1 + 1 + (k' + 1) - (D1 + 1) := by omega
        have hvc : p2 ((D1 + 1 + k') - (D1 + 1) + 1 + 1)
            = p2 (D1 + 1 + (k' + 1) - (D1 + 1) + 1) := by rw [hv]
        have hve : p2 ((D1 + 1 + k') - (D1 + 1) + 1)
            = p2 (D1 + 1 + (k' + 1) - (D1 + 1)) := by rw [hv]
        have hstep2 := Iadmiss_transfer
          (Theta2.W ⟨(D1 + 1 + k') - (D1 + 1) + 1, by omega⟩)
          (Theta2.b ⟨(D1 + 1 + k') - (D1 + 1) + 1, by omega⟩)
          (Theta2.W ⟨D1 + 1 + (k' + 1) - (D1 + 1), by omega⟩)
          (Theta2.b ⟨D1 + 1 + (k' + 1) - (D1 + 1), by omega⟩)
          (Fin.cast hvc) (Fin.cast hve) (Fin.cast_injective hvc)
          (fun i j => W_cast Theta2 ((D1 + 1 + k') - (D1 + 1) + 1)
            (D1 + 1 + (k' + 1) - (D1 + 1)) hv (by omega) (by omega) i j)
          (fun i => b_cast Theta2 ((D1 + 1 + k') - (D1 + 1) + 1)
            (D1 + 1 + (k' + 1) - (D1 + 1)) hv (by omega) (by omega) i)
          (J.image grow') hstep1
        refine ⟨(J.image grow').image (Fin.cast hvc), ?_, ?_⟩
        · have htest : ¬ ((D1 + 1 + (k' + 1)) - (D1 + 1) = D2) := by omega
          have hfam : Ifam Theta2 (⟨D1 + 1 + (k' + 1) - (D1 + 1) + 1, hjlt⟩ : Fin (D2 + 1)).castSucc
              = Iadmiss (Theta2.W ⟨D1 + 1 + (k' + 1) - (D1 + 1), by omega⟩)
                  (Theta2.b ⟨D1 + 1 + (k' + 1) - (D1 + 1), by omega⟩) := by
            show IfamAux D2 p2 Theta2 (((D1 + 1 + (k' + 1)) - (D1 + 1)) + 1) (by omega) = _
            simp only [IfamAux]
            exact dif_neg htest
          rw [hfam]
          exact hstep2
        · intro j
          have hfun : (Fin.cast hvc) (grow' ((J.orderEmbOfFin rfl) j))
              = ecol ((J.orderEmbOfFin rfl) j) :=
            Fin.ext (by simp only [cast_val, grow', ecol])
          rw [← hfun]
          exact Finset.mem_image_of_mem (Fin.cast hvc)
            (Finset.mem_image_of_mem grow' (Finset.orderEmbOfFin_mem J rfl j))
      obtain ⟨I', hI'mem, hI'range⟩ := hIwit
      obtain ⟨J', hJ'mem, hJ'range⟩ := hJwit
      have hstepv : Statlib.HighDim.MatrixAnalysis.opNorm
            ((Theta.W ⟨D1 + 1 + (k' + 1), a⟩).submatrix
              (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))
          ≤ Statlib.HighDim.MatrixAnalysis.opNorm
            ((Theta2.W ⟨D1 + 1 + (k' + 1) - (D1 + 1) + 1, hjlt⟩).submatrix
              (I'.orderEmbOfFin rfl) (J'.orderEmbOfFin rfl)) := by
        rw [hval]
        exact val_dom (Theta2.W ⟨D1 + 1 + (k' + 1) - (D1 + 1) + 1, hjlt⟩) grow ecol I J I' J'
          (Fin.cast_injective hrow) (Fin.cast_injective hcol) hI'range hJ'range
      exact le_trans hstepv (le_csSup hbdd2 ⟨I', hI'mem, J', hJ'mem, rfl⟩)
  have hbound : ∀ v ∈ S1, v ≤ sSup S2 := hdom
  have hmain : ssnp Theta (⟨D1 + 1 + k, a⟩ : Fin (D1 + D2 + 1)) ≤
      ssnp Theta2 (⟨k + 1, b⟩ : Fin (D2 + 1)) := by
    calc ssnp Theta (⟨D1 + 1 + k, a⟩ : Fin (D1 + D2 + 1)) = sSup S1 := hsup1
      _ ≤ sSup S2 := csSup_le hne1 hbound
      _ = ssnp Theta2 (⟨D1 + 1 + k - (D1 + 1) + 1, by omega⟩ : Fin (D2 + 1)) := hsup2.symm
      _ = ssnp Theta2 (⟨k + 1, b⟩ : Fin (D2 + 1)) := by
          rw [show (⟨D1 + 1 + k - (D1 + 1) + 1, by omega⟩ : Fin (D2 + 1)) = ⟨k + 1, b⟩ from
            Fin.ext (by show D1 + 1 + k - (D1 + 1) + 1 = k + 1; omega)]
  exact hmain
  /- @proof-region region.target-node.session.9019341b068bdc63 end -/

end Statlib.Imported

