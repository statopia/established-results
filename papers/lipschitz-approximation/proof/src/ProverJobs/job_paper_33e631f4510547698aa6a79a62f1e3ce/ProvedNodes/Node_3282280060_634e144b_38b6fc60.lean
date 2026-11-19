import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2107152695_e125b1dd_5d101689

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
theorem statopia_math_node_3282280060_634e144b : ∀ (D1 D2 : ℕ) (p1 p : ℕ → ℕ)
    (Theta1 : Representation D1 p1) (Theta : Representation (D1 + D2) p)
    (hple : ∀ k : ℕ, k ≤ D1 → p k = p1 k)
    (hWlow : ∀ (l : Fin (D1 + D2 + 1)) (hlow : l.val < D1),
      Theta.W l =
        (Theta1.W ⟨l.val, by omega⟩).submatrix
          (Fin.cast (hple (l.val + 1) (by omega)))
          (Fin.cast (hple l.val (by omega))))
    (hblow : ∀ (l : Fin (D1 + D2 + 1)) (hlow : l.val < D1),
      Theta.b l = fun i =>
        Theta1.b ⟨l.val, by omega⟩ (Fin.cast (hple (l.val + 1) (by omega)) i))
    (J : Finset (Fin (p D1)))
    (hJ : J ∈ Ifam Theta (Fin.castSucc (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)))),
    ∃ (I : Finset (Fin (p1 (D1 + 1)))),
      (I ∈ (Ifam Theta1 (Fin.succ (Fin.last D1)) :
              Finset (Finset (Fin (p1 (D1 + 1)))))) ∧
      ∃ (J' : Finset (Fin (p1 D1))),
        (J' ∈ (Ifam Theta1 (Fin.castSucc (Fin.last D1)) :
                Finset (Finset (Fin (p1 D1))))) ∧
        Statlib.HighDim.MatrixAnalysis.opNorm
            ((Theta1.W (Fin.last D1)).submatrix id
              (Fin.cast (hple D1 le_rfl) ∘ ⇑(J.orderEmbOfFin rfl))) =
          Statlib.HighDim.MatrixAnalysis.opNorm
            ((Theta1.W (Fin.last D1)).submatrix
              (⇑(I.orderEmbOfFin rfl)) (⇑(J'.orderEmbOfFin rfl))) := by
  /- @proof-region region.target-node.session.e7da351a97125f43 begin -/
  intro D1 D2 p1 p Theta1 Theta hple hWlow hblow J hJ
  classical
  set c : Fin (p D1) → Fin (p1 D1) := Fin.cast (hple D1 le_rfl) with hc
  set J' : Finset (Fin (p1 D1)) := J.image c with hJ'def
  set A : Matrix (Fin (p1 (D1 + 1))) (Fin (p1 D1)) ℝ := Theta1.W (Fin.last D1) with hA
  refine ⟨Finset.univ, ?_, J', ?_, ?_⟩
  · simp [Ifam, IfamAux]
  · by_cases hD1 : D1 = 0
    · subst hD1
      have hJuniv : J = Finset.univ := by
        have hmem : J ∈ ({Finset.univ} : Finset (Finset (Fin (p 0)))) := by
          simpa [Ifam, IfamAux] using hJ
        simpa using hmem
      have hJ'conv : J' = Finset.univ := by
        rw [hJ'def, hJuniv]
        exact Finset.image_univ_equiv (finCongr (hple 0 le_rfl))
      rw [hJ'conv]
      simp [Ifam, IfamAux]
    · obtain ⟨m, hm⟩ : ∃ m, D1 = m + 1 := ⟨D1 - 1, by omega⟩
      subst hm
      have hJadm : J ∈ Iadmiss (Theta.W (⟨m, by omega⟩ : Fin (m + 1 + D2 + 1))) (Theta.b ⟨m, by omega⟩) := by
        have hif : J ∈ (if m = m + 1 + D2 then ({Finset.univ} : Finset (Finset (Fin (p (m + 1))))) else Iadmiss (Theta.W (⟨m, by omega⟩ : Fin (m + 1 + D2 + 1))) (Theta.b ⟨m, by omega⟩)) := by
          simpa [Ifam, IfamAux] using hJ
        rw [if_neg (by omega : ¬ (m = m + 1 + D2))] at hif
        exact hif
      have hgoalif : (Ifam Theta1 (Fin.castSucc (Fin.last (m + 1))) : Finset (Finset (Fin (p1 (m + 1))))) =
          (if m = m + 1 then ({Finset.univ} : Finset (Finset (Fin (p1 (m + 1)))))
            else Iadmiss (Theta1.W (⟨m, by omega⟩ : Fin (m + 2))) (Theta1.b (⟨m, by omega⟩ : Fin (m + 2)))) := by
        simp [Ifam, IfamAux]
      rw [hgoalif, if_neg (by omega : ¬ (m = m + 1))]
      have key : ∀ (r q r' q' : ℕ) (W : Matrix (Fin r) (Fin q) ℝ) (b : Fin r → ℝ)
          (W' : Matrix (Fin r') (Fin q') ℝ) (b' : Fin r' → ℝ) (er : Fin r → Fin r') (ec : Fin q → Fin q'),
          W = W'.submatrix er ec → b = (fun i => b' (er i)) →
          ∀ K : Finset (Fin r), K ∈ Iadmiss W b → K.image er ∈ Iadmiss W' b' := by
        intro r q r' q' W b W' b' er ec hWeq hbeq K hK
        rw [Iadmiss, Finset.mem_filter, Finset.mem_powerset] at hK
        obtain ⟨-, hKprop⟩ := hK
        rw [Iadmiss, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun x _ => Finset.mem_univ x, ?_⟩
        intro i' hi' j' hj' hij
        rw [Finset.mem_image] at hi' hj'
        obtain ⟨i, hi, rfl⟩ := hi'
        obtain ⟨j, hj, rfl⟩ := hj'
        intro heq
        apply hKprop i hi j hj (fun h => hij (by rw [h]))
        have hW' : W' (er i) = -(W' (er j)) := by
          have := congrArg Prod.fst heq; simpa using this
        have hb' : b' (er i) = -(b' (er j)) := by
          have := congrArg Prod.snd heq; simpa using this
        apply Prod.ext
        · rw [hWeq]
          funext x
          simp only [Matrix.submatrix_apply, Pi.neg_apply]
          have hx := congrFun hW' (ec x)
          simpa only [Pi.neg_apply] using hx
        · rw [hbeq]
          exact hb'
      have hmain : J.image c ∈ Iadmiss (Theta1.W (⟨m, by omega⟩ : Fin (m + 2))) (Theta1.b (⟨m, by omega⟩ : Fin (m + 2))) :=
        key (p (m + 1)) (p m) (p1 (m + 1)) (p1 m)
          (Theta.W (⟨m, by omega⟩ : Fin (m + 1 + D2 + 1))) (Theta.b (⟨m, by omega⟩ : Fin (m + 1 + D2 + 1)))
          (Theta1.W (⟨m, by omega⟩ : Fin (m + 2))) (Theta1.b (⟨m, by omega⟩ : Fin (m + 2)))
          c (Fin.cast (hple m (by omega)))
          (hWlow (⟨m, by omega⟩ : Fin (m + 1 + D2 + 1)) (by simp))
          (hblow (⟨m, by omega⟩ : Fin (m + 1 + D2 + 1)) (by simp)) J hJadm
      rw [hJ'def]
      exact hmain
  · have hcard : J'.card = J.card := by
      rw [hJ'def, hc]
      exact Finset.card_image_of_injective J (Fin.cast_injective _)
    have hXmem : ∀ x : Fin J.card, (c ∘ ⇑(J.orderEmbOfFin rfl)) x ∈ J' := by
      intro x
      simp only [Function.comp_apply]
      rw [hJ'def]
      exact Finset.mem_image_of_mem c (Finset.orderEmbOfFin_mem J rfl x)
    have hc_mono : StrictMono c := by
      rw [hc]
      intro a b hab
      simpa using hab
    have hXmono : StrictMono (c ∘ ⇑(J.orderEmbOfFin rfl)) :=
      hc_mono.comp (J.orderEmbOfFin rfl).strictMono
    have hXeq : (c ∘ ⇑(J.orderEmbOfFin rfl)) = ⇑(J'.orderEmbOfFin hcard) :=
      Finset.orderEmbOfFin_unique hcard hXmem hXmono
    have hYrel : ∀ i : Fin J.card,
        ⇑(J'.orderEmbOfFin hcard) i = ⇑(J'.orderEmbOfFin rfl) (⇑(finCongr hcard.symm) i) := by
      intro i
      rw [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
      simp only [finCongr_apply_coe]
    have hcomp : (c ∘ ⇑(J.orderEmbOfFin rfl)) = ⇑(J'.orderEmbOfFin rfl) ∘ ⇑(finCongr hcard.symm) := by
      funext i
      rw [hXeq]
      exact hYrel i
    have hφ : Function.Bijective (⇑(finCongr hcard.symm)) := (finCongr hcard.symm).bijective
    have hcol : Statlib.HighDim.MatrixAnalysis.opNorm (A.submatrix id (c ∘ ⇑(J.orderEmbOfFin rfl))) =
        Statlib.HighDim.MatrixAnalysis.opNorm (A.submatrix id (⇑(J'.orderEmbOfFin rfl))) := by
      have he := (statopia_math_node_2107152695_e125b1dd (p1 (D1 + 1)) (p1 D1) A).2.2.2.2.1
        (p1 (D1 + 1)) (J'.card) (p1 (D1 + 1)) (J.card)
        (A.submatrix id (⇑(J'.orderEmbOfFin rfl))) id (⇑(finCongr hcard.symm))
        Function.bijective_id hφ
      rw [Matrix.submatrix_submatrix] at he
      simp only [Function.id_comp] at he
      rw [← hcomp] at he
      exact he
    have hU : Function.Bijective (⇑((Finset.univ : Finset (Fin (p1 (D1 + 1)))).orderEmbOfFin rfl)) := by
      refine ⟨((Finset.univ : Finset (Fin (p1 (D1 + 1)))).orderEmbOfFin rfl).injective, ?_⟩
      intro y
      have hy : y ∈ Set.range (⇑((Finset.univ : Finset (Fin (p1 (D1 + 1)))).orderEmbOfFin rfl)) := by
        rw [Finset.range_orderEmbOfFin]
        simp
      exact hy
    have hrow : Statlib.HighDim.MatrixAnalysis.opNorm (A.submatrix (⇑((Finset.univ : Finset (Fin (p1 (D1 + 1)))).orderEmbOfFin rfl))
          (⇑(J'.orderEmbOfFin rfl))) = Statlib.HighDim.MatrixAnalysis.opNorm (A.submatrix id (⇑(J'.orderEmbOfFin rfl))) := by
      have he := (statopia_math_node_2107152695_e125b1dd (p1 (D1 + 1)) (p1 D1) A).2.2.2.2.1
        (p1 (D1 + 1)) (J'.card) ((Finset.univ : Finset (Fin (p1 (D1 + 1)))).card) (J'.card)
        (A.submatrix id (⇑(J'.orderEmbOfFin rfl)))
        (⇑((Finset.univ : Finset (Fin (p1 (D1 + 1)))).orderEmbOfFin rfl)) id hU Function.bijective_id
      rw [Matrix.submatrix_submatrix] at he
      simp only [Function.id_comp, Function.comp_id] at he
      exact he
    rw [hcol, hrow]
  /- @proof-region region.target-node.session.e7da351a97125f43 end -/

end Statlib.Imported

