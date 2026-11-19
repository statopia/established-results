import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2107152695_e125b1dd_5d101689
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
theorem statopia_math_node_3922942111_e4783a41 : ∀ (D1 D2 : ℕ) (p1 : ℕ → ℕ) (Theta1 : Representation D1 p1)
    (p : ℕ → ℕ) (Theta : Representation (D1 + D2) p)
    (hple : ∀ k : ℕ, k ≤ D1 → p k = p1 k)
    (hWlow : ∀ (l : Fin (D1 + D2 + 1)) (hlow : l.val < D1),
      Theta.W l = (Theta1.W ⟨l.val, by omega⟩).submatrix
        (Fin.cast (hple (l.val + 1) (by omega)))
        (Fin.cast (hple l.val (by omega))))
    (hblow : ∀ (l : Fin (D1 + D2 + 1)) (hlow : l.val < D1),
      Theta.b l = fun i => Theta1.b ⟨l.val, by omega⟩
        (Fin.cast (hple (l.val + 1) (by omega)) i)),
    ∀ (k : ℕ) (hk : k < D1) (a : k < D1 + D2 + 1) (b : k < D1 + 1),
      ssnp Theta ⟨k, a⟩ = ssnp Theta1 ⟨k, b⟩ := by
  /- @proof-region region.target-node.session.ad33c88dd5236e67 begin -/
  intro D1 D2 p1 Theta1 p Theta hple hWlow hblow k hk a b
  have hW : Theta.W ⟨k,a⟩ = (Theta1.W ⟨k,b⟩).submatrix
      (Fin.cast (hple (k+1) (by omega))) (Fin.cast (hple k (by omega))) := by
    rw [hWlow ⟨k,a⟩ hk]
  let eRow : Fin (p1 (k+1)) ↪ Fin (p (k+1)) := (finCongr (hple (k+1) (by omega))).symm.toEmbedding
  let eCol : Fin (p1 k) ↪ Fin (p k) := (finCongr (hple k (by omega))).symm.toEmbedding
  have mem_Iad : ∀ {r q : ℕ} (W : Matrix (Fin r) (Fin q) ℝ) (bb : Fin r → ℝ) (J : Finset (Fin r)),
      J ∈ Iadmiss W bb ↔ ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (W i, bb i) ≠ -(W j, bb j) := by
    intro r q W bb J
    simp only [Iadmiss, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  have Iadmiss_corr : ∀ (m : ℕ) (hm : m < D1) (I : Finset (Fin (p (m+1)))),
      I ∈ Iadmiss (Theta.W ⟨m, by omega⟩) (Theta.b ⟨m, by omega⟩) ↔
      ∃ I1 : Finset (Fin (p1 (m+1))),
        I1 ∈ Iadmiss (Theta1.W ⟨m, by omega⟩) (Theta1.b ⟨m, by omega⟩) ∧
        I = I1.map (finCongr (hple (m+1) (by omega))).symm.toEmbedding := by
    intro m hm I
    simp only [mem_Iad]
    let eE : Fin (p1 (m+1)) ↪ Fin (p (m+1)) := (finCongr (hple (m+1) (by omega))).symm.toEmbedding
    let cE : Fin (p (m+1)) ↪ Fin (p1 (m+1)) :=
      ⟨Fin.cast (hple (m+1) (by omega)), Fin.cast_injective (hple (m+1) (by omega))⟩
    have hWm : Theta.W ⟨m, by omega⟩ = (Theta1.W ⟨m, by omega⟩).submatrix
        (Fin.cast (hple (m+1) (by omega))) (Fin.cast (hple m (by omega))) :=
      hWlow ⟨m, by omega⟩ hm
    have hbm : Theta.b ⟨m, by omega⟩ = fun i => Theta1.b ⟨m, by omega⟩ (Fin.cast (hple (m+1) (by omega)) i) :=
      hblow ⟨m, by omega⟩ hm
    have hec : ∀ y : Fin (p (m+1)), eE (cE y) = y := by
      intro y
      have hx : eE (cE y) = (finCongr (hple (m+1) (by omega))).symm (Fin.cast (hple (m+1) (by omega)) y) := rfl
      rw [hx]
      exact Fin.ext (finCongr_symm_apply_coe (hple (m+1) (by omega)) (Fin.cast (hple (m+1) (by omega)) y))
    have hce : ∀ x : Fin (p1 (m+1)), Fin.cast (hple (m+1) (by omega)) (eE x) = x := by
      intro x
      have hx : eE x = (finCongr (hple (m+1) (by omega))).symm x := rfl
      rw [hx]
      exact Fin.ext (finCongr_symm_apply_coe (hple (m+1) (by omega)) x)
    have cCol_surj : Function.Surjective (Fin.cast (hple m (by omega)) : Fin (p m) → Fin (p1 m)) :=
      fun y => ⟨Fin.cast (hple m (by omega)).symm y, Fin.ext rfl⟩
    have hcomp : ∀ (f g : Fin (p1 m) → ℝ),
        f ∘ (Fin.cast (hple m (by omega))) = g ∘ (Fin.cast (hple m (by omega))) ↔ f = g := by
      intro f g
      constructor
      · intro hh
        funext j
        obtain ⟨i, hi⟩ := cCol_surj j
        have h2 := congrFun hh i
        simp only [Function.comp_apply] at h2
        rwa [hi] at h2
      · intro hh; rw [hh]
    have hrowD : ∀ i : Fin (p (m+1)),
        Theta.W ⟨m, by omega⟩ i = (Theta1.W ⟨m, by omega⟩ (cE i)) ∘ (Fin.cast (hple m (by omega))) := by
      intro i
      funext j
      show Theta.W ⟨m, by omega⟩ i j
        = (Theta1.W ⟨m, by omega⟩ (Fin.cast (hple (m+1) (by omega)) i)) (Fin.cast (hple m (by omega)) j)
      rw [hWm, Matrix.submatrix_apply]
    have hbD : ∀ i : Fin (p (m+1)), Theta.b ⟨m, by omega⟩ i = Theta1.b ⟨m, by omega⟩ (cE i) := by
      intro i
      show Theta.b ⟨m, by omega⟩ i = Theta1.b ⟨m, by omega⟩ (Fin.cast (hple (m+1) (by omega)) i)
      simp only [hbm]
    have hpair : ∀ i j : Fin (p (m+1)),
        ((Theta.W ⟨m, by omega⟩ i, Theta.b ⟨m, by omega⟩ i) = -(Theta.W ⟨m, by omega⟩ j, Theta.b ⟨m, by omega⟩ j))
        ↔ ((Theta1.W ⟨m, by omega⟩ (cE i), Theta1.b ⟨m, by omega⟩ (cE i))
            = -(Theta1.W ⟨m, by omega⟩ (cE j), Theta1.b ⟨m, by omega⟩ (cE j))) := by
      intro i j
      rw [hrowD i, hrowD j, hbD i, hbD j]
      rw [show -((Theta1.W ⟨m, by omega⟩ (cE j)) ∘ Fin.cast (hple m (by omega)), Theta1.b ⟨m, by omega⟩ (cE j))
            = (-((Theta1.W ⟨m, by omega⟩ (cE j)) ∘ Fin.cast (hple m (by omega))), -(Theta1.b ⟨m, by omega⟩ (cE j))) from rfl]
      rw [show -((Theta1.W ⟨m, by omega⟩ (cE j)), Theta1.b ⟨m, by omega⟩ (cE j))
            = (-(Theta1.W ⟨m, by omega⟩ (cE j)), -(Theta1.b ⟨m, by omega⟩ (cE j))) from rfl]
      simp only [Prod.mk.injEq]
      rw [show -((Theta1.W ⟨m, by omega⟩ (cE j)) ∘ Fin.cast (hple m (by omega)))
            = (-(Theta1.W ⟨m, by omega⟩ (cE j))) ∘ Fin.cast (hple m (by omega)) from rfl]
      rw [hcomp]
    have hcc : ∀ J : Finset (Fin (p (m+1))),
        (∀ i ∈ J, ∀ j ∈ J, i ≠ j → (Theta.W ⟨m, by omega⟩ i, Theta.b ⟨m, by omega⟩ i) ≠ -(Theta.W ⟨m, by omega⟩ j, Theta.b ⟨m, by omega⟩ j))
        ↔ (∀ x ∈ J.map cE, ∀ y ∈ J.map cE, x ≠ y → (Theta1.W ⟨m, by omega⟩ x, Theta1.b ⟨m, by omega⟩ x) ≠ -(Theta1.W ⟨m, by omega⟩ y, Theta1.b ⟨m, by omega⟩ y)) := by
      intro J
      simp only [Finset.forall_mem_map]
      constructor
      · intro h x hx y hy hne hxy
        exact h x hx y hy (fun he => hne (by rw [he])) ((hpair x y).mpr hxy)
      · intro h x hx y hy hne hxy
        exact h x hx y hy (fun he => hne (cE.injective he)) ((hpair x y).mp hxy)
    have hmapI : (I.map cE).map eE = I := by
      ext y
      simp only [Finset.mem_map]
      constructor
      · rintro ⟨a, ⟨b, hb, hba⟩, hay⟩
        rw [← hba] at hay
        rw [hec b] at hay
        rwa [hay] at hb
      · intro hy; exact ⟨cE y, ⟨y, hy, rfl⟩, hec y⟩
    have hmapI1 : ∀ I1 : Finset (Fin (p1 (m+1))), (I1.map eE).map cE = I1 := by
      intro I1
      ext y
      simp only [Finset.mem_map]
      constructor
      · rintro ⟨a, ⟨b, hb, hba⟩, hay⟩
        rw [← hba] at hay
        change Fin.cast (hple (m+1) (by omega)) (eE b) = y at hay
        rw [hce b] at hay
        rwa [hay] at hb
      · intro hy; exact ⟨eE y, ⟨y, hy, rfl⟩, hce y⟩
    constructor
    · intro hc
      exact ⟨I.map cE, (hcc I).mp hc, hmapI.symm⟩
    · rintro ⟨I1, hc1, hIeq⟩
      rw [hIeq]
      exact (hcc (I1.map eE)).mpr (by rw [hmapI1 I1]; exact hc1)
  have hsucc : ∀ I : Finset (Fin (p (k+1))), I ∈ Ifam Theta ((⟨k,a⟩ : Fin (D1+D2+1)).succ) ↔
      ∃ I1 ∈ Ifam Theta1 ((⟨k,b⟩ : Fin (D1+1)).succ), I = I1.map eRow := by
    intro I
    have hI : Ifam Theta ((⟨k,a⟩ : Fin (D1+D2+1)).succ)
        = Iadmiss (Theta.W ⟨k, by omega⟩) (Theta.b ⟨k, by omega⟩) := by
      show IfamAux (D1+D2) p Theta (Nat.succ k) (by omega)
        = Iadmiss (Theta.W ⟨k, by omega⟩) (Theta.b ⟨k, by omega⟩)
      simp only [IfamAux]
      rw [dif_neg (by omega)]
    have hI1 : Ifam Theta1 ((⟨k,b⟩ : Fin (D1+1)).succ)
        = Iadmiss (Theta1.W ⟨k, by omega⟩) (Theta1.b ⟨k, by omega⟩) := by
      show IfamAux D1 p1 Theta1 (Nat.succ k) (by omega)
        = Iadmiss (Theta1.W ⟨k, by omega⟩) (Theta1.b ⟨k, by omega⟩)
      simp only [IfamAux]
      rw [dif_neg (by omega)]
    rw [hI, hI1]
    exact Iadmiss_corr k hk I
  have hcast : ∀ J : Finset (Fin (p k)), J ∈ Ifam Theta ((⟨k,a⟩ : Fin (D1+D2+1)).castSucc) ↔
      ∃ J1 ∈ Ifam Theta1 ((⟨k,b⟩ : Fin (D1+1)).castSucc), J = J1.map eCol := by
    intro J
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      have hA : Ifam Theta ((⟨0,a⟩ : Fin (D1+D2+1)).castSucc) = ({Finset.univ} : Finset (Finset (Fin (p 0)))) := by
        show IfamAux (D1+D2) p Theta 0 (by omega) = {Finset.univ}
        simp only [IfamAux]
      have hB : Ifam Theta1 ((⟨0,b⟩ : Fin (D1+1)).castSucc) = ({Finset.univ} : Finset (Finset (Fin (p1 0)))) := by
        show IfamAux D1 p1 Theta1 0 (by omega) = {Finset.univ}
        simp only [IfamAux]
      rw [hA, hB]
      have hu : (Finset.univ : Finset (Fin (p1 0))).map eCol = (Finset.univ : Finset (Fin (p 0))) :=
        Finset.map_univ_equiv (finCongr (hple 0 (by omega))).symm
      simp only [Finset.mem_singleton]
      constructor
      · intro hJ
        exact ⟨Finset.univ, rfl, by rw [hJ, hu]⟩
      · rintro ⟨J1, hJ1, hJ⟩
        rw [hJ1] at hJ
        rw [hJ, hu]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hkpos)
      have hI : Ifam Theta ((⟨m+1,a⟩ : Fin (D1+D2+1)).castSucc)
          = Iadmiss (Theta.W ⟨m, by omega⟩) (Theta.b ⟨m, by omega⟩) := by
        show IfamAux (D1+D2) p Theta (Nat.succ m) (by omega)
          = Iadmiss (Theta.W ⟨m, by omega⟩) (Theta.b ⟨m, by omega⟩)
        simp only [IfamAux]
        rw [dif_neg (by omega)]
      have hI1 : Ifam Theta1 ((⟨m+1,b⟩ : Fin (D1+1)).castSucc)
          = Iadmiss (Theta1.W ⟨m, by omega⟩) (Theta1.b ⟨m, by omega⟩) := by
        show IfamAux D1 p1 Theta1 (Nat.succ m) (by omega)
          = Iadmiss (Theta1.W ⟨m, by omega⟩) (Theta1.b ⟨m, by omega⟩)
        simp only [IfamAux]
        rw [dif_neg (by omega)]
      rw [hI, hI1]
      exact Iadmiss_corr m (by omega) J

  have hopNorm : ∀ (I1 : Finset (Fin (p1 (k+1)))) (J1 : Finset (Fin (p1 k))),
      Statlib.HighDim.MatrixAnalysis.opNorm
          ((Theta.W ⟨k,a⟩).submatrix ((I1.map eRow).orderEmbOfFin rfl) ((J1.map eCol).orderEmbOfFin rfl))
        = Statlib.HighDim.MatrixAnalysis.opNorm
          ((Theta1.W ⟨k,b⟩).submatrix (I1.orderEmbOfFin rfl) (J1.orderEmbOfFin rfl)) := by
    intro I1 J1
    rw [hW, Matrix.submatrix_submatrix]
    have hcR : ∀ x : Fin (p1 (k+1)), Fin.cast (hple (k+1) (by omega)) (eRow x) = x := by
      intro x
      have hx : eRow x = (finCongr (hple (k+1) (by omega))).symm x := rfl
      rw [hx]
      exact Fin.ext (finCongr_symm_apply_coe (hple (k+1) (by omega)) x)
    have hcC : ∀ x : Fin (p1 k), Fin.cast (hple k (by omega)) (eCol x) = x := by
      intro x
      have hx : eCol x = (finCongr (hple k (by omega))).symm x := rfl
      rw [hx]
      exact Fin.ext (finCongr_symm_apply_coe (hple k (by omega)) x)
    have hmemR : ∀ a : Fin ((I1.map eRow).card),
        Fin.cast (hple (k+1) (by omega)) ((I1.map eRow).orderEmbOfFin rfl a) ∈ I1 := by
      intro a
      have h1 := Finset.orderEmbOfFin_mem (I1.map eRow) rfl a
      rw [Finset.mem_map] at h1
      obtain ⟨x, hx, hxe⟩ := h1
      rw [← hxe, hcR]; exact hx
    have hmemC : ∀ a : Fin ((J1.map eCol).card),
        Fin.cast (hple k (by omega)) ((J1.map eCol).orderEmbOfFin rfl a) ∈ J1 := by
      intro a
      have h1 := Finset.orderEmbOfFin_mem (J1.map eCol) rfl a
      rw [Finset.mem_map] at h1
      obtain ⟨x, hx, hxe⟩ := h1
      rw [← hxe, hcC]; exact hx
    have hmemTR : ∀ j : Fin I1.card, eRow (I1.orderEmbOfFin rfl j) ∈ I1.map eRow := by
      intro j; rw [Finset.mem_map']; exact Finset.orderEmbOfFin_mem I1 rfl j
    have hmemTC : ∀ j : Fin J1.card, eCol (J1.orderEmbOfFin rfl j) ∈ J1.map eCol := by
      intro j; rw [Finset.mem_map']; exact Finset.orderEmbOfFin_mem J1 rfl j
    let σI : Fin ((I1.map eRow).card) → Fin I1.card :=
      fun a => (I1.orderIsoOfFin rfl).symm
        ⟨Fin.cast (hple (k+1) (by omega)) ((I1.map eRow).orderEmbOfFin rfl a), hmemR a⟩
    let σJ : Fin ((J1.map eCol).card) → Fin J1.card :=
      fun a => (J1.orderIsoOfFin rfl).symm
        ⟨Fin.cast (hple k (by omega)) ((J1.map eCol).orderEmbOfFin rfl a), hmemC a⟩
    let τI : Fin I1.card → Fin ((I1.map eRow).card) :=
      fun j => ((I1.map eRow).orderIsoOfFin rfl).symm ⟨eRow (I1.orderEmbOfFin rfl j), hmemTR j⟩
    let τJ : Fin J1.card → Fin ((J1.map eCol).card) :=
      fun j => ((J1.map eCol).orderIsoOfFin rfl).symm ⟨eCol (J1.orderEmbOfFin rfl j), hmemTC j⟩
    have hσ : ∀ a, (I1.orderIsoOfFin rfl) (σI a)
        = ⟨Fin.cast (hple (k+1) (by omega)) ((I1.map eRow).orderEmbOfFin rfl a), hmemR a⟩ := by
      intro a
      exact Equiv.apply_symm_apply (I1.orderIsoOfFin rfl).toEquiv
        (⟨Fin.cast (hple (k+1) (by omega)) ((I1.map eRow).orderEmbOfFin rfl a), hmemR a⟩ : ↥I1)
    have hσJ : ∀ a, (J1.orderIsoOfFin rfl) (σJ a)
        = ⟨Fin.cast (hple k (by omega)) ((J1.map eCol).orderEmbOfFin rfl a), hmemC a⟩ := by
      intro a
      exact Equiv.apply_symm_apply (J1.orderIsoOfFin rfl).toEquiv
        (⟨Fin.cast (hple k (by omega)) ((J1.map eCol).orderEmbOfFin rfl a), hmemC a⟩ : ↥J1)
    have hτ : ∀ j, ((I1.map eRow).orderIsoOfFin rfl) (τI j)
        = ⟨eRow (I1.orderEmbOfFin rfl j), hmemTR j⟩ := by
      intro j
      exact Equiv.apply_symm_apply ((I1.map eRow).orderIsoOfFin rfl).toEquiv
        (⟨eRow (I1.orderEmbOfFin rfl j), hmemTR j⟩ : ↥(I1.map eRow))
    have hτJ : ∀ j, ((J1.map eCol).orderIsoOfFin rfl) (τJ j)
        = ⟨eCol (J1.orderEmbOfFin rfl j), hmemTC j⟩ := by
      intro j
      exact Equiv.apply_symm_apply ((J1.map eCol).orderIsoOfFin rfl).toEquiv
        (⟨eCol (J1.orderEmbOfFin rfl j), hmemTC j⟩ : ↥(J1.map eCol))
    have hidI : ∀ a, I1.orderEmbOfFin rfl (σI a)
        = Fin.cast (hple (k+1) (by omega)) ((I1.map eRow).orderEmbOfFin rfl a) := by
      intro a
      have h3 := Finset.coe_orderIsoOfFin_apply I1 rfl (σI a)
      rw [hσ a] at h3
      exact h3.symm
    have hidJ : ∀ a, J1.orderEmbOfFin rfl (σJ a)
        = Fin.cast (hple k (by omega)) ((J1.map eCol).orderEmbOfFin rfl a) := by
      intro a
      have h3 := Finset.coe_orderIsoOfFin_apply J1 rfl (σJ a)
      rw [hσJ a] at h3
      exact h3.symm
    have htidI : ∀ j, (I1.map eRow).orderEmbOfFin rfl (τI j) = eRow (I1.orderEmbOfFin rfl j) := by
      intro j
      have h3 := Finset.coe_orderIsoOfFin_apply (I1.map eRow) rfl (τI j)
      rw [hτ j] at h3
      exact h3.symm
    have htidJ : ∀ j, (J1.map eCol).orderEmbOfFin rfl (τJ j) = eCol (J1.orderEmbOfFin rfl j) := by
      intro j
      have h3 := Finset.coe_orderIsoOfFin_apply (J1.map eCol) rfl (τJ j)
      rw [hτJ j] at h3
      exact h3.symm
    have hinjI : Function.Injective σI := by
      intro a b hab
      have h3 : (⟨Fin.cast (hple (k+1) (by omega)) ((I1.map eRow).orderEmbOfFin rfl a), hmemR a⟩ : ↥I1)
          = ⟨Fin.cast (hple (k+1) (by omega)) ((I1.map eRow).orderEmbOfFin rfl b), hmemR b⟩ := by
        rw [← hσ a, ← hσ b, hab]
      have h4 := congrArg Subtype.val h3
      have h5 : (I1.map eRow).orderEmbOfFin rfl a = (I1.map eRow).orderEmbOfFin rfl b :=
        Fin.ext (by simpa using congrArg Fin.val h4)
      exact ((I1.map eRow).orderEmbOfFin rfl).injective h5
    have hinjJ : Function.Injective σJ := by
      intro a b hab
      have h3 : (⟨Fin.cast (hple k (by omega)) ((J1.map eCol).orderEmbOfFin rfl a), hmemC a⟩ : ↥J1)
          = ⟨Fin.cast (hple k (by omega)) ((J1.map eCol).orderEmbOfFin rfl b), hmemC b⟩ := by
        rw [← hσJ a, ← hσJ b, hab]
      have h4 := congrArg Subtype.val h3
      have h5 : (J1.map eCol).orderEmbOfFin rfl a = (J1.map eCol).orderEmbOfFin rfl b :=
        Fin.ext (by simpa using congrArg Fin.val h4)
      exact ((J1.map eCol).orderEmbOfFin rfl).injective h5
    have hsurjI : Function.Surjective σI := by
      intro b
      refine ⟨τI b, ?_⟩
      have hcast : Fin.cast (hple (k+1) (by omega)) ((I1.map eRow).orderEmbOfFin rfl (τI b))
          = I1.orderEmbOfFin rfl b := by
        rw [htidI b, hcR (I1.orderEmbOfFin rfl b)]
      have h2 : (I1.orderIsoOfFin rfl) (σI (τI b)) = (I1.orderIsoOfFin rfl) b := by
        rw [hσ (τI b)]
        apply Subtype.ext
        simp only [hcast]
        exact (Finset.coe_orderIsoOfFin_apply I1 rfl b).symm
      exact (I1.orderIsoOfFin rfl).injective h2
    have hsurjJ : Function.Surjective σJ := by
      intro b
      refine ⟨τJ b, ?_⟩
      have hcast : Fin.cast (hple k (by omega)) ((J1.map eCol).orderEmbOfFin rfl (τJ b))
          = J1.orderEmbOfFin rfl b := by
        rw [htidJ b, hcC (J1.orderEmbOfFin rfl b)]
      have h2 : (J1.orderIsoOfFin rfl) (σJ (τJ b)) = (J1.orderIsoOfFin rfl) b := by
        rw [hσJ (τJ b)]
        apply Subtype.ext
        simp only [hcast]
        exact (Finset.coe_orderIsoOfFin_apply J1 rfl b).symm
      exact (J1.orderIsoOfFin rfl).injective h2
    have hbI : Function.Bijective σI := ⟨hinjI, hsurjI⟩
    have hbJ : Function.Bijective σJ := ⟨hinjJ, hsurjJ⟩
    have hA : ((Theta1.W ⟨k,b⟩).submatrix (I1.orderEmbOfFin rfl) (J1.orderEmbOfFin rfl)).submatrix σI σJ
        = (Theta1.W ⟨k,b⟩).submatrix
            (Fin.cast (hple (k+1) (by omega)) ∘ (I1.map eRow).orderEmbOfFin rfl)
            (Fin.cast (hple k (by omega)) ∘ (J1.map eCol).orderEmbOfFin rfl) := by
      rw [Matrix.submatrix_submatrix]
      have e1 : (I1.orderEmbOfFin rfl) ∘ σI
          = Fin.cast (hple (k+1) (by omega)) ∘ (I1.map eRow).orderEmbOfFin rfl := by
        funext a; exact hidI a
      have e2 : (J1.orderEmbOfFin rfl) ∘ σJ
          = Fin.cast (hple k (by omega)) ∘ (J1.map eCol).orderEmbOfFin rfl := by
        funext a; exact hidJ a
      rw [e1, e2]
    have hE := (statopia_math_node_2107152695_e125b1dd 0 0 (0 : Matrix (Fin 0) (Fin 0) ℝ)).2.2.2.2.1
      (I1.card) (J1.card) ((I1.map eRow).card) ((J1.map eCol).card)
      ((Theta1.W ⟨k,b⟩).submatrix (I1.orderEmbOfFin rfl) (J1.orderEmbOfFin rfl)) σI σJ hbI hbJ
    rw [hA] at hE
    exact hE
  have hset : ({v : ℝ | ∃ I ∈ Ifam Theta ((⟨k,a⟩ : Fin (D1+D2+1)).succ),
        ∃ J ∈ Ifam Theta ((⟨k,a⟩ : Fin (D1+D2+1)).castSucc),
        v = Statlib.HighDim.MatrixAnalysis.opNorm
              ((Theta.W ⟨k,a⟩).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))} : Set ℝ)
      = {v : ℝ | ∃ I ∈ Ifam Theta1 ((⟨k,b⟩ : Fin (D1+1)).succ),
        ∃ J ∈ Ifam Theta1 ((⟨k,b⟩ : Fin (D1+1)).castSucc),
        v = Statlib.HighDim.MatrixAnalysis.opNorm
              ((Theta1.W ⟨k,b⟩).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))} := by
    ext v
    constructor
    · rintro ⟨I, hI, J, hJ, rfl⟩
      obtain ⟨I1, hI1, hIeq⟩ := (hsucc I).mp hI
      obtain ⟨J1, hJ1, hJeq⟩ := (hcast J).mp hJ
      refine ⟨I1, hI1, J1, hJ1, ?_⟩
      rw [hIeq, hJeq]
      exact hopNorm I1 J1
    · rintro ⟨I1, hI1, J1, hJ1, rfl⟩
      exact ⟨I1.map eRow, (hsucc _).mpr ⟨I1, hI1, rfl⟩,
        J1.map eCol, (hcast _).mpr ⟨J1, hJ1, rfl⟩, (hopNorm I1 J1).symm⟩

  change sSup {v : ℝ | ∃ I ∈ Ifam Theta ((⟨k,a⟩ : Fin (D1+D2+1)).succ),
        ∃ J ∈ Ifam Theta ((⟨k,a⟩ : Fin (D1+D2+1)).castSucc),
        v = Statlib.HighDim.MatrixAnalysis.opNorm
              ((Theta.W ⟨k,a⟩).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))}
      = sSup {v : ℝ | ∃ I ∈ Ifam Theta1 ((⟨k,b⟩ : Fin (D1+1)).succ),
        ∃ J ∈ Ifam Theta1 ((⟨k,b⟩ : Fin (D1+1)).castSucc),
        v = Statlib.HighDim.MatrixAnalysis.opNorm
              ((Theta1.W ⟨k,b⟩).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))}
  rw [hset]

  /- @proof-region region.target-node.session.ad33c88dd5236e67 end -/

end Statlib.Imported

