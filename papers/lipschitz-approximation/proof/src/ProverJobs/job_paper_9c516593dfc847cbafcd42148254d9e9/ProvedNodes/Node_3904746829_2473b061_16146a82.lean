import Lean
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Vocabulary
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Base
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.ProvedNodes.Node_3343084687_88d4d09f_bb59ebb3

namespace PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3904746829_2473b061 : ∀ (d : ℕ) (u : ℕ) (f : (Fin d → ℝ) → ℝ) (w : Fin d → ℕ) (ell : Fin d)
    (y : Fin d → ℝ) (t : ℝ)
    (hf : ContDiffOn ℝ ((u : ℕ∞) : WithTop ℕ∞) f (unitCube d))
    (hw : (∑ k : Fin d, w k) + 1 ≤ u)
    (hseg : ∀ σ ∈ Set.Icc (min 0 t) (max 0 t),
      y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ) ∈ unitCube d),
    ∀ σ ∈ Set.Icc (min 0 t) (max 0 t),
      HasDerivWithinAt
        (fun τ : ℝ => mixedPartialWithin d w f (y + τ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
        (mixedPartialWithin d (w + Pi.single ell (1 : ℕ)) f
          (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
        (Set.Icc (min 0 t) (max 0 t)) σ := by
  /- @proof-region region.target-node.session.0822274b4b37a843 begin -/
  intro d u f w ell y t hf hw hseg σ hσ
  have hc : HasDerivAt
      (fun τ : ℝ => y + τ • (Pi.single ell (1 : ℝ) : Fin d → ℝ))
      (Pi.single ell (1 : ℝ) : Fin d → ℝ) σ := by
    have h := ((hasDerivAt_id σ).smul_const (Pi.single ell (1 : ℝ) : Fin d → ℝ)).const_add y
    simpa [one_smul] using h
  have hσS : y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ) ∈ unitCube d := hseg σ hσ
  have hlen : (multiIndexList w).length = ∑ i : Fin d, w i := by
    have h1 : (multiIndexList w).length = (List.map (fun k => w k) (List.finRange d)).sum := by
      rw [multiIndexList, List.length_flatMap]
      simp only [List.length_replicate]
    rw [h1, ← List.toFinset_finRange d]
    rw [List.sum_toFinset]
    exact List.nodup_finRange d
  have huniq : UniqueDiffOn ℝ (unitCube d) := by
    have hbox : unitCube d = Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
      ext x
      simp [unitCube, Set.mem_Icc, Set.mem_pi, Pi.le_def]
    rw [hbox]
    exact UniqueDiffOn.univ_pi (fun _ => uniqueDiffOn_Icc zero_lt_one)
  have hD : HasDerivWithinAt
      (fun τ : ℝ =>
        (iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d)
          (y + τ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
          (fun i => (Pi.single ((multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ)))
      ((iteratedFDerivWithin ℝ ((multiIndexList w).length + 1) f (unitCube d)
          (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
        (Fin.cons (Pi.single ell (1 : ℝ) : Fin d → ℝ)
          (fun i => (Pi.single ((multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ))))
      (Set.Icc (min 0 t) (max 0 t)) σ := by
    have hku : (multiIndexList w).length < u := by
      have h := hw
      rw [← hlen] at h
      exact Nat.lt_of_succ_le h
    have hklt : ((multiIndexList w).length : WithTop ℕ∞) < ((u : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast hku
    have hLd : DifferentiableWithinAt ℝ
        (fun x => iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d) x)
        (unitCube d) (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) := by
      refine ContDiffWithinAt.differentiableWithinAt_iteratedFDerivWithin
        (hf.contDiffWithinAt hσS) hklt ?_
      rw [Set.insert_eq_of_mem hσS]
      exact huniq
    have hLf := hLd.hasFDerivWithinAt
    have hcw : HasDerivWithinAt (fun τ : ℝ => y + τ • (Pi.single ell (1 : ℝ) : Fin d → ℝ))
        (Pi.single ell (1 : ℝ) : Fin d → ℝ) (Set.Icc (min 0 t) (max 0 t)) σ :=
      hc.hasDerivWithinAt
    have hmap : Set.MapsTo (fun τ : ℝ => y + τ • (Pi.single ell (1 : ℝ) : Fin d → ℝ))
        (Set.Icc (min 0 t) (max 0 t)) (unitCube d) := fun τ hτ => hseg τ hτ
    have hchain : HasDerivWithinAt
        ((fun x => iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d) x) ∘
          (fun τ : ℝ => y + τ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
        ((fderivWithin ℝ (fun x => iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d) x)
            (unitCube d) (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
          (Pi.single ell (1 : ℝ) : Fin d → ℝ))
        (Set.Icc (min 0 t) (max 0 t)) σ :=
      HasFDerivWithinAt.comp_hasDerivWithinAt σ hLf hcw hmap
    have hev_ex :
        ∃ ev : ContinuousMultilinearMap ℝ (fun _ : Fin (multiIndexList w).length => (Fin d → ℝ)) ℝ →L[ℝ] ℝ,
          ∀ M, ev M = M (fun i => (Pi.single ((multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ)) := by
      refine ⟨?_, ?_⟩
      · exact LinearMap.mkContinuousOfExistsBound
          { toFun := fun M => M (fun i => (Pi.single ((multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ))
            map_add' := fun M N =>
              ContinuousMultilinearMap.add_apply M N (fun i => (Pi.single ((multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ))
            map_smul' := fun c M =>
              ContinuousMultilinearMap.smul_apply M c (fun i => (Pi.single ((multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ)) }
          ⟨∏ i, ‖(fun i => (Pi.single ((multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ)) i‖, fun M => by
            rw [mul_comm]
            exact ContinuousMultilinearMap.le_opNorm M
              (fun i => (Pi.single ((multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ))⟩
      · intro M
        rw [LinearMap.mkContinuousOfExistsBound_apply]
        rfl
    obtain ⟨ev, hev_apply⟩ := hev_ex
    have hfinal : HasDerivWithinAt
        (fun τ : ℝ => ev ((fun x => iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d) x)
          (y + τ • (Pi.single ell (1 : ℝ) : Fin d → ℝ))))
        (ev ((fderivWithin ℝ (fun x => iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d) x)
            (unitCube d) (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
          (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
        (Set.Icc (min 0 t) (max 0 t)) σ :=
      (ContinuousLinearMap.hasFDerivAt ev).comp_hasDerivWithinAt σ hchain
    have hval_eq :
        ev ((fderivWithin ℝ (fun x => iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d) x)
            (unitCube d) (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
          (Pi.single ell (1 : ℝ) : Fin d → ℝ))
        = (iteratedFDerivWithin ℝ ((multiIndexList w).length + 1) f (unitCube d)
            (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
            (Fin.cons (Pi.single ell (1 : ℝ) : Fin d → ℝ)
              (fun i => (Pi.single ((multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ))) := by
      rw [hev_apply]
      have hfuneq := fderivWithin_iteratedFDerivWithin (𝕜 := ℝ) (f := f) (s := unitCube d)
        (n := (multiIndexList w).length)
      have h1 : (fderivWithin ℝ (fun x => iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d) x)
            (unitCube d) (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
          = (continuousMultilinearCurryLeftEquiv ℝ
              (fun _ : Fin ((multiIndexList w).length + 1) => (Fin d → ℝ)) ℝ)
              ((iteratedFDerivWithin ℝ ((multiIndexList w).length + 1) f (unitCube d))
                (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ))) :=
        congrFun hfuneq _
      rw [h1, continuousMultilinearCurryLeftEquiv_apply]
    have hfun2 :
        (fun τ : ℝ => ev ((fun x => iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d) x)
          (y + τ • (Pi.single ell (1 : ℝ) : Fin d → ℝ))))
        = (fun τ : ℝ => (iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d)
            (y + τ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
            (fun i => (Pi.single ((multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ))) := by
      funext τ
      exact hev_apply _
    rw [hfun2, hval_eq] at hfinal
    exact hfinal
  have hDeq :
      (iteratedFDerivWithin ℝ ((multiIndexList w).length + 1) f (unitCube d)
          (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
        (Fin.cons (Pi.single ell (1 : ℝ) : Fin d → ℝ)
          (fun i => (Pi.single ((multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ)))
      = mixedPartialWithin d (w + (Pi.single ell (1 : ℕ) : Fin d → ℕ)) f
          (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) :=
    statopia_math_node_3343084687_88d4d09f d u f w ell
      (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ))
      (hf.contDiffWithinAt hσS) hw hσS
  have hfun_eq :
      (fun τ : ℝ => mixedPartialWithin d w f (y + τ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
      = (fun τ : ℝ =>
          (iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d)
            (y + τ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
            (fun i => (Pi.single ((multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ))) := by
    funext τ
    rfl
  rw [hfun_eq, ← hDeq]
  exact hD
  /- @proof-region region.target-node.session.0822274b4b37a843 end -/

end Statlib.Imported

