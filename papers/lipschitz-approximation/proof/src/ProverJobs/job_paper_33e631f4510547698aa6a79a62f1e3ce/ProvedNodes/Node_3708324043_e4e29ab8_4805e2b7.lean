import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_131440711_14e02843_6ac4630f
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
theorem statopia_math_node_3708324043_e4e29ab8 : ∀ (D1 D2 : ℕ) (p1 p2 : ℕ → ℕ)
    (Theta1 : Representation D1 p1) (Theta2 : Representation D2 p2)
    (hcomp : p1 (D1 + 1) = p2 0)
    (p : ℕ → ℕ) (Theta : Representation (D1 + D2) p)
    (hple : ∀ k : ℕ, k ≤ D1 → p k = p1 k)
    (hpgt : ∀ k : ℕ, ¬ k ≤ D1 → p k = p2 (k - D1))
    (hWmid : ∀ (l : Fin (D1 + D2 + 1)) (hl : l.val = D1),
      Theta.W l =
        (((Theta2.W ⟨0, by omega⟩).submatrix id (Fin.cast hcomp)) *
          (Theta1.W ⟨D1, by omega⟩)).submatrix
          (Fin.cast (by
            have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
            have h2 : l.val + 1 - D1 = 0 + 1 := by omega
            rw [h1, h2]))
          (Fin.cast (by
            rw [hl]
            exact hple D1 (by omega))))
    (hBmid : ∀ (l : Fin (D1 + D2 + 1)) (hl : l.val = D1),
      Theta.b l = fun i =>
        ((((Theta2.W (⟨0, Nat.succ_pos D2⟩ : Fin (D2 + 1))).submatrix id (Fin.cast hcomp)).mulVec
            (Theta1.b ⟨D1, by omega⟩)) + (Theta2.b (⟨0, Nat.succ_pos D2⟩ : Fin (D2 + 1))))
          ((Fin.cast (by
            have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
            have h2 : l.val + 1 - D1 = 0 + 1 := by omega
            rw [h1, h2])) i))
    (c : 0 < D2 + 1),
    sSup {v : ℝ | ∃ I : Finset (Fin (p (D1 + 1))),
        I ∈ Ifam Theta (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)).succ ∧
        v = Statlib.HighDim.MatrixAnalysis.opNorm
            (((Theta2.W (⟨0, by omega⟩ : Fin (D2 + 1))).submatrix id (Fin.cast hcomp)).submatrix
              (Fin.cast (by
                have h1 : p (D1 + 1) = p2 (D1 + 1 - D1) := hpgt (D1 + 1) (by omega)
                have h2 : D1 + 1 - D1 = 0 + 1 := by omega
                rw [h1, h2]) ∘ I.orderEmbOfFin rfl) id)}
      ≤ ssnp Theta2 ⟨0, c⟩ := by
  /- @proof-region region.target-node.session.2c70ed0063c3ba5c begin -/
  intro D1 D2 p1 p2 Theta1 Theta2 hcomp p Theta hple hpgt hWmid hBmid c
  obtain ⟨hne2, hbdd2, hnn2, hssnp2, hnn2'⟩ :=
    statopia_math_node_97128302_b476d2fe D2 p2 Theta2 ⟨0, c⟩
  rw [hssnp2]
  apply csSup_le
  · have hfam : Ifam Theta (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)).succ
        = if h : D1 = D1 + D2 then {Finset.univ}
          else Iadmiss (Theta.W ⟨D1, by omega⟩) (Theta.b ⟨D1, by omega⟩) := by
      rfl
    by_cases hD : D1 = D1 + D2
    · refine ⟨_, Finset.univ, ?_, rfl⟩
      rw [hfam, dif_pos hD]
      exact Finset.mem_singleton.mpr rfl
    · refine ⟨_, ∅, ?_, rfl⟩
      rw [hfam, dif_neg hD]
      simp [Iadmiss, Finset.mem_filter]
  · intro b hb
    obtain ⟨I, hI, rfl⟩ := hb
    apply le_csSup hbdd2
    have hcast1p : p (D1 + 1) = p2 1 := by
      have h1 : p (D1 + 1) = p2 (D1 + 1 - D1) := hpgt (D1 + 1) (by omega)
      have h2 : D1 + 1 - D1 = 0 + 1 := by omega
      rw [h1, h2]
    let cast1 : Fin (p (D1 + 1)) → Fin (p2 1) := Fin.cast hcast1p
    have hI'fam : I.image cast1 ∈ Ifam Theta2 (⟨0, c⟩ : Fin (D2 + 1)).succ :=
      statopia_math_node_131440711_14e02843 D1 D2 p1 p2 Theta1 Theta2 hcomp p Theta hple hpgt hWmid hBmid c I hI
    have huniv : Finset.univ ∈ Ifam Theta2 (⟨0, c⟩ : Fin (D2 + 1)).castSucc := by
      rw [show Ifam Theta2 (⟨0, c⟩ : Fin (D2 + 1)).castSucc = {Finset.univ} from rfl]
      exact Finset.mem_singleton_self _
    refine ⟨I.image cast1, hI'fam, Finset.univ, huniv, ?_⟩
    have inj_cast1 : Function.Injective cast1 := Fin.cast_injective hcast1p
    have strictMono_cast1 : StrictMono cast1 := by
      intro a b hab
      exact hab
    have hIcard : (I.image cast1).card = I.card := Finset.card_image_of_injective I inj_cast1
    have huniv0 : (Finset.univ : Finset (Fin (p2 0))).card = p2 0 := by
      rw [Finset.card_univ, Fintype.card_fin]
    have hunivcard : p1 (D1 + 1) = (Finset.univ : Finset (Fin (p2 0))).card := by
      rw [huniv0]; exact hcomp
    let ψ : Fin I.card → Fin (I.image cast1).card := fun x => ⟨x.val, by rw [hIcard]; exact x.isLt⟩
    let φ : Fin (p1 (D1 + 1)) → Fin ((Finset.univ : Finset (Fin (p2 0))).card) :=
      fun y => ⟨y.val, by rw [← hunivcard]; exact y.isLt⟩
    have hbijψ : Function.Bijective ψ := by
      constructor
      · intro a b hab
        exact Fin.ext (by simpa [ψ] using congrArg Fin.val hab)
      · intro b
        refine ⟨⟨b.val, by rw [← hIcard]; exact b.isLt⟩, ?_⟩
        apply Fin.ext
        rfl
    have hbijφ : Function.Bijective φ := by
      constructor
      · intro a b hab
        exact Fin.ext (by simpa [φ] using congrArg Fin.val hab)
      · intro b
        refine ⟨⟨b.val, by rw [hunivcard]; exact b.isLt⟩, ?_⟩
        apply Fin.ext
        rfl
    have hrow : (I.image cast1).orderEmbOfFin rfl ∘ ψ = cast1 ∘ I.orderEmbOfFin rfl := by
      funext x
      simp only [Function.comp_apply]
      have hstep : (I.image cast1).orderEmbOfFin rfl (ψ x) = (I.image cast1).orderEmbOfFin hIcard x := by
        rw [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
      rw [hstep]
      have huniq : (fun z : Fin I.card => cast1 (I.orderEmbOfFin rfl z))
          = ⇑((I.image cast1).orderEmbOfFin hIcard) := by
        apply Finset.orderEmbOfFin_unique
        · intro z
          exact Finset.mem_image_of_mem cast1 (Finset.orderEmbOfFin_mem I rfl z)
        · exact strictMono_cast1.comp (I.orderEmbOfFin rfl).strictMono
      exact (congrFun huniq x).symm
    have hcol : (Finset.univ : Finset (Fin (p2 0))).orderEmbOfFin rfl ∘ φ = Fin.cast hcomp := by
      funext y
      simp only [Function.comp_apply]
      have huniq2 : (Fin.cast huniv0 : Fin ((Finset.univ : Finset (Fin (p2 0))).card) → Fin (p2 0))
          = ⇑((Finset.univ : Finset (Fin (p2 0))).orderEmbOfFin rfl) := by
        apply Finset.orderEmbOfFin_unique
        · intro z
          exact Finset.mem_univ (Fin.cast huniv0 z)
        · intro a b hab
          exact hab
      rw [← huniq2]
      apply Fin.ext
      rfl
    let j0 : Fin (D2 + 1) := ⟨0, by omega⟩
    have hW0 : Theta2.W j0 = Theta2.W (⟨0, c⟩ : Fin (D2 + 1)) := by
      congr 1
    have hLHS :
        ((Theta2.W j0).submatrix id (Fin.cast hcomp)).submatrix
            (cast1 ∘ I.orderEmbOfFin rfl) id
        = ((Theta2.W j0).submatrix
              ((I.image cast1).orderEmbOfFin rfl) (Finset.univ.orderEmbOfFin rfl)).submatrix ψ φ := by
      simp only [Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id]
      rw [hrow, hcol]
    rw [hLHS]
    rw [(statopia_math_node_2107152695_e125b1dd ((I.image cast1).card) ((Finset.univ : Finset (Fin (p2 0))).card) ((Theta2.W j0).submatrix ((I.image cast1).orderEmbOfFin rfl) (Finset.univ.orderEmbOfFin rfl))).2.2.2.2.1 ((I.image cast1).card) ((Finset.univ : Finset (Fin (p2 0))).card) I.card (p1 (D1 + 1)) ((Theta2.W j0).submatrix ((I.image cast1).orderEmbOfFin rfl) (Finset.univ.orderEmbOfFin rfl)) ψ φ hbijψ hbijφ]
    rw [hW0]
    rfl
  /- @proof-region region.target-node.session.2c70ed0063c3ba5c end -/

end Statlib.Imported

