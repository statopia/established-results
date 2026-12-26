import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3390535027_2e30a56a_d6c9562d
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3910963633_3f60fa4e_a0e2ce37
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ExternalNodes.Node_4045f6dde9b94a2fa07f

namespace PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7


open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem hermite_weighted_drift_bound_2af6b275 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (η : ℝ) (hη : 0 < η)
    (σ : ℝ) (hσ : 0 < σ)
    (k : ℕ) (c : (Fin d → ℕ) → ℝ) (x : Fin d → ℝ),
      |∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun α : Fin d → ℕ =>
          c α / multiFact α *
            (iteratedFDeriv ℝ (∑ j : Fin d, α j) (fSmooth A p η σ) x)
              (fun r : Fin (∑ j : Fin d, α j) =>
                fun j : Fin d =>
                  if (∑ i : Fin d, if i < j then α i else 0) ≤ (r : ℕ) ∧
                      (r : ℕ) < (∑ i : Fin d, if i ≤ j then α i else 0)
                  then (1 : ℝ) else 0))| ≤
      (1 / 2 : ℝ) *
        Real.sqrt
          (∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun α : Fin d → ℕ =>
            c α ^ 2 / (multiFact α * σ ^ (2 * ∑ j : Fin d, α j)))) := by
  /- @proof-region region.target-node.session.01166d9d95cea411 begin -/
  intro d hd A hA p hp η hη σ hσ k c x
  have hPaper :=
    PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.paper_795f9eff809141f5add1d76d4aafeac7
      d hd A hA p hp η σ hη hσ
  rcases hPaper with ⟨hCont, hDeriv, hBound, hTail⟩
  have hDistTest : ∀ y : Fin d → ℝ,
      distSet p (strictEnlarge A p η) y =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist p
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge A p η) y := by
    intro y
    unfold distSet
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist
    unfold strictEnlarge
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge
    rfl
  have hG : ∀ y : Fin d → ℝ,
      gSmooth A p η y =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG A p η y := by
    intro y
    unfold gSmooth
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG
    rw [hDistTest y]
    by_cases h :
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist p
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge A p η) y = ⊤
    · simp [h]
    · simp only [h, if_false]
      exact max_comm 0 _
  have hSmooth :
      fSmooth A p η σ =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF
          A p η σ := by
    unfold fSmooth
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF
    simp_rw [hG]
  have hStep : ∀ (g : (Fin d → ℝ) → ℝ), ContDiff ℝ ⊤ g →
      ∀ (m : ℕ) (v : Fin d → ℝ) (w : Fin m → Fin d → ℝ),
      iteratedFDeriv ℝ m
          (fun y : Fin d → ℝ => fderiv ℝ g y v) x w =
        iteratedFDeriv ℝ (m + 1) g x (Fin.snoc w v) := by
    intro g hg m v w
    let ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ (E := Fin d → ℝ) ℝ v
    have hev : (fun y : Fin d → ℝ => fderiv ℝ g y v) =
        ⇑ev ∘ (fun y : Fin d → ℝ => fderiv ℝ g y) := by
      rfl
    rw [hev]
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left ev
      (hg.fderiv_right (m := ⊤) (by simp)).contDiffAt (i := m) (by simp)]
    simp only [ev]
    rw [iteratedFDeriv_succ_apply_right]
    simp
  let vecOf : (L : List (Fin d)) → (Fin L.length → Fin d → ℝ) :=
    fun L r => Pi.single (L.get r) (1 : ℝ)
  have hList : ∀ (L : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
      ContDiff ℝ ⊤ g →
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv L g x =
        iteratedFDeriv ℝ L.length g x (vecOf L) := by
    intro L
    induction L with
    | nil =>
        intro g hg
        simp [PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv,
          vecOf]
    | cons j rest ih =>
        intro g hg
        change PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
            rest
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g)
            x =
          iteratedFDeriv ℝ (j :: rest).length g x (vecOf (j :: rest))
        let evj : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ (E := Fin d → ℝ) ℝ (Pi.single j (1 : ℝ))
        have hcoord : ContDiff ℝ ⊤
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g) := by
          unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv
          exact evj.contDiff.comp (hg.fderiv_right (m := ⊤) (by simp))
        rw [ih
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g)
          hcoord]
        change iteratedFDeriv ℝ rest.length
            (fun y : Fin d → ℝ => fderiv ℝ g y (Pi.single j (1 : ℝ))) x
            (vecOf rest) =
          iteratedFDeriv ℝ (rest.length + 1) g x (vecOf (j :: rest))
        rw [hStep g hg rest.length (Pi.single j (1 : ℝ)) (vecOf rest)]
        have hperm := ContDiffAt.iteratedFDeriv_comp_perm (hg.contDiffAt (x := x))
          (vecOf (j :: rest)) (finRotate (rest.length + 1))
        have hrot :
            (vecOf (j :: rest) ∘ ⇑(finRotate (rest.length + 1))) =
              Fin.snoc (vecOf rest) (Pi.single j (1 : ℝ)) := by
          funext r
          refine Fin.lastCases ?_ ?_ r
          · simp [vecOf, finRotate_last, Fin.snoc_last]
          · intro i
            simp [vecOf, finRotate, finAddFlip, Fin.snoc_castSucc, List.get_cons_succ]
        change (iteratedFDeriv ℝ (rest.length + 1) g x)
            (vecOf (j :: rest) ∘ ⇑(finRotate (rest.length + 1))) =
          (iteratedFDeriv ℝ (rest.length + 1) g x) (vecOf (j :: rest)) at hperm
        rw [hrot] at hperm
        exact hperm
  have hLen : ∀ (n : ℕ) (β : Fin n → ℕ),
      (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β).length =
        ∑ j : Fin n, β j := by
    intro n
    induction n with
    | zero =>
        intro β
        simp [PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord]
    | succ n ih =>
        intro β
        simp [PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord,
          List.length_flatMap, List.finRange_succ, Fin.sum_univ_succ, Fin.sum_univ_def,
          Function.comp_def]
  have hGet : ∀ (n : ℕ) (β : Fin n → ℕ) (k : ℕ)
      (hk : k < (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β).length)
      (j : Fin n),
      (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β).get
          ⟨k, hk⟩ = j ↔
        (∑ i : Fin n, if i < j then β i else 0) ≤ k ∧
        k < (∑ i : Fin n, if i ≤ j then β i else 0) := by
    intro n
    induction n with
    | zero =>
        intro β k hk j
        exact Fin.elim0 j
    | succ n ih =>
        intro β k hk j
        let β' : Fin n → ℕ := fun i => β i.succ
        let tail : List (Fin (n + 1)) :=
          List.map Fin.succ
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β')
        have hword :
            PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β =
              List.replicate (β 0) (0 : Fin (n + 1)) ++ tail := by
          simp [PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord,
            List.finRange_succ, tail, β', List.flatMap_map, List.map_flatMap, List.map_replicate,
            Function.comp_def]
        have hkA :
            k < (List.replicate (β 0) (0 : Fin (n + 1)) ++ tail).length := by
          simpa [hword] using hk
        rw [List.get_eq_getElem]
        simp only [hword]
        change (List.replicate (β 0) (0 : Fin (n + 1)) ++ tail)[k] = j ↔
          (∑ i : Fin (n + 1), if i < j then β i else 0) ≤ k ∧
          k < (∑ i : Fin (n + 1), if i ≤ j then β i else 0)
        by_cases hka : k < β 0
        · have hget :
              (List.replicate (β 0) (0 : Fin (n + 1)) ++ tail)[k] = (0 : Fin (n + 1)) := by
            rw [List.getElem_append_left (by simpa using hka)]
            exact List.getElem_replicate (by simpa using hka)
          rw [hget]
          refine Fin.cases ?_ ?_ j
          · simp [Fin.sum_univ_succ, hka]
          · intro j'
            constructor
            · intro heq
              exfalso
              exact Fin.succ_ne_zero j' heq.symm
            · intro hcond
              have h1 := hcond.1
              simp [Fin.sum_univ_succ, β', Fin.succ_lt_succ_iff] at h1
              omega
        · have hka_le : β 0 ≤ k := Nat.le_of_not_gt hka
          have hkTail : k - β 0 < tail.length := by
            have hlenA :
                (List.replicate (β 0) (0 : Fin (n + 1)) ++ tail).length =
                  β 0 + tail.length := by
              simp
            have hlt := hkA
            rw [hlenA] at hlt
            omega
          have hk' : k - β 0 <
              (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β').length := by
            simpa [tail] using hkTail
          have hget :
              (List.replicate (β 0) (0 : Fin (n + 1)) ++ tail)[k] =
                Fin.succ ((PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β').get
                  ⟨k - β 0, hk'⟩) := by
            rw [List.getElem_append_right (as := List.replicate (β 0) (0 : Fin (n + 1)))
              (bs := tail) (by simpa using hka_le)]
            simp only [List.length_replicate]
            change (List.map Fin.succ
              (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β'))[k - β 0] = _
            rw [List.getElem_map]
            rfl
          rw [hget]
          refine Fin.cases ?_ ?_ j
          · simp [Fin.sum_univ_succ, hka_le]
          · intro j'
            rw [Fin.succ_inj]
            rw [ih β' (k - β 0) hk' j']
            simp [Fin.sum_univ_succ, β', Fin.succ_lt_succ_iff, Fin.succ_le_succ_iff]
            constructor
            · rintro ⟨h1, h2⟩
              constructor <;> omega
            · rintro ⟨h1, h2⟩
              constructor <;> omega
  have hCast : ∀ (m n : ℕ) (h : m = n) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ)
      (v : Fin m → Fin d → ℝ),
      iteratedFDeriv ℝ m g y v =
        iteratedFDeriv ℝ n g y (fun r : Fin n => v (Fin.cast h.symm r)) := by
    intro m n h g y v
    subst n
    simp
  have hBridgeTest : ∀ α : Fin d → ℕ,
      iteratedFDeriv ℝ (∑ j : Fin d, α j)
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ) x
          (fun r : Fin (∑ j : Fin d, α j) =>
            fun j : Fin d =>
              if (∑ i : Fin d, if i < j then α i else 0) ≤ (r : ℕ) ∧
                  (r : ℕ) < (∑ i : Fin d, if i ≤ j then α i else 0)
              then (1 : ℝ) else 0) =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv α
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ) x := by
    intro α
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
    rw [hList (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α)
      (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ) hCont]
    rw [hCast
      (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).length
      (∑ j : Fin d, α j) (hLen d α)
      (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ) x
      (vecOf (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α))]
    congr 1
    funext r j
    have hr : r.val <
        (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).length := by
      simpa [hLen d α] using r.isLt
    have hcond := hGet d α r.val hr j
    by_cases h : (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).get
        ⟨r.val, hr⟩ = j
    · have hcond' :
          (∑ i : Fin d, if i < j then α i else 0) ≤ r.val ∧
            r.val < (∑ i : Fin d, if i ≤ j then α i else 0) := hcond.mp h
      simp [vecOf, Pi.single_apply, h, hcond']
      simpa [List.get_eq_getElem] using h.symm
    · have hcond' : ¬ ((∑ i : Fin d, if i < j then α i else 0) ≤ r.val ∧
            r.val < (∑ i : Fin d, if i ≤ j then α i else 0)) := by
        intro hh
        exact h (hcond.mpr hh)
      simp [vecOf, Pi.single_apply, h, hcond']
      intro hj
      exact h (by simpa [List.get_eq_getElem] using hj.symm)
  have hOrder : ∀ α : Fin d → ℕ,
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder α =
        ∑ j : Fin d, α j := by
    intro α
    rfl
  have hHerm : ∀ (α : Fin d → ℕ) (z : Fin d → ℝ),
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiHermite α z =
        ∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j) := by
    intro α z
    rfl
  have hExtFact : ∀ α : Fin d → ℕ,
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact α =
        multiFact α := by
    intro α
    rfl
  have hg_mem : ∀ y : Fin d → ℝ,
      0 ≤ PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG A p η y ∧
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG A p η y ≤ 1 := by
    intro y
    have hb : 0 ≤ gSmooth A p η y ∧ gSmooth A p η y ≤ 1 := by
      unfold gSmooth
      split_ifs with h
      · simp
      · constructor
        · exact le_max_left 0 _
        · refine max_le ?_ ?_
          · norm_num
          · have hnn : 0 ≤ (distSet p (strictEnlarge A p η) y).toReal := ENNReal.toReal_nonneg
            have hdiv : 0 ≤ (distSet p (strictEnlarge A p η) y).toReal / η :=
              div_nonneg hnn (le_of_lt hη)
            linarith
    simpa [hG y] using hb
  have hg_meas :
      Measurable (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG A p η) := by
    have hlp_cont : Continuous (fun y : Fin d → ℝ => lpNorm p y) := by
      unfold lpNorm
      by_cases htop : p = ⊤
      · simp only [htop, if_true]
        have hd0 : 0 < d := by omega
        have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, hd0⟩⟩
        have hEq :
            (fun y : Fin d → ℝ => sSup (Set.range fun j : Fin d => |y j|)) =
              fun y : Fin d → ℝ => Finset.univ.sup' hne (fun j : Fin d => |y j|) := by
          funext y
          apply le_antisymm
          · have hne_range : (Set.range fun j : Fin d => |y j|).Nonempty :=
              ⟨|y ⟨0, hd0⟩|, ⟨⟨0, hd0⟩, rfl⟩⟩
            apply csSup_le hne_range
            rintro _ ⟨j, rfl⟩
            exact Finset.le_sup' (fun j : Fin d => |y j|) (Finset.mem_univ j)
          · have hBdd : BddAbove (Set.range fun j : Fin d => |y j|) := by
              refine ⟨Finset.univ.sup' hne (fun j : Fin d => |y j|), ?_⟩
              rintro _ ⟨j, rfl⟩
              exact Finset.le_sup' (fun j : Fin d => |y j|) (Finset.mem_univ j)
            refine Finset.sup'_le hne (fun j : Fin d => |y j|) (fun j _ => ?_)
            exact le_csSup hBdd ⟨j, rfl⟩
        rw [hEq]
        have hsup := Continuous.finset_sup'
          (f := fun (j : Fin d) (y : Fin d → ℝ) => |y j|) hne
          (fun j _ => continuous_abs.comp (continuous_apply j))
        convert hsup using 1
        funext y
        exact (Finset.sup'_apply hne (fun j : Fin d => fun y : Fin d → ℝ => |y j|) y).symm
      · simp only [htop, if_false]
        have hsumcont :
            Continuous (fun y : Fin d → ℝ => ∑ j : Fin d, |y j| ^ p.toReal) := by
          refine continuous_finset_sum _ ?_
          intro j _
          exact (continuous_abs.comp (continuous_apply j)).rpow_const
            (fun _ => Or.inr ENNReal.toReal_nonneg)
        exact hsumcont.rpow_const
          (fun _ => Or.inr (div_nonneg zero_le_one ENNReal.toReal_nonneg))
    have hdist_meas : ∀ B : Set (Fin d → ℝ),
        Measurable (fun x : Fin d → ℝ =>
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist p B x) := by
      intro B
      apply UpperSemicontinuous.measurable
      rw [upperSemicontinuous_iff_isOpen_preimage]
      intro a
      have hset :
          (fun x : Fin d → ℝ =>
              PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist p B x) ⁻¹'
              Set.Iio a =
            ⋃ y : B,
              (fun x : Fin d → ℝ => ENNReal.ofReal (lpNorm p (x - (y : Fin d → ℝ)))) ⁻¹'
                Set.Iio a := by
        ext x
        constructor
        · intro hx
          simp only [Set.mem_preimage, Set.mem_Iio] at hx ⊢
          unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist at hx
          by_contra hno
          simp only [Set.mem_iUnion] at hno
          have hge : ∀ y : B,
              a ≤ ENNReal.ofReal (lpNorm p (x - (y : Fin d → ℝ))) := by
            intro y
            exact le_of_not_gt (fun hy => hno ⟨y, hy⟩)
          exact (not_lt_of_ge (le_iInf hge)) hx
        · intro hx
          simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Iio] at hx ⊢
          rcases hx with ⟨y, hy⟩
          unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist
          exact lt_of_le_of_lt (iInf_le (fun y : B => ENNReal.ofReal (lpNorm p (x - (y : Fin d → ℝ)))) y) hy
      rw [hset]
      apply isOpen_iUnion
      intro y
      change IsOpen {x : Fin d → ℝ |
        ENNReal.ofReal (lpNorm p (x - (y : Fin d → ℝ))) < a}
      apply isOpen_lt
      · exact ENNReal.continuous_ofReal.comp
          (hlp_cont.comp (continuous_id.sub continuous_const))
      · exact continuous_const
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG
    have hM := hdist_meas
      (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge A p η)
    have hset : MeasurableSet
        {x : Fin d → ℝ |
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist p
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge A p η) x = ⊤} :=
      hM (measurableSet_eq (a := (⊤ : ℝ≥0∞)))
    have htoReal : Measurable (fun x : Fin d → ℝ =>
        (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist p
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge A p η) x).toReal) :=
      ENNReal.measurable_toReal.comp hM
    refine Measurable.ite hset measurable_const ?_
    have hbranch : Measurable (fun x : Fin d → ℝ =>
        1 - (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist p
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge A p η) x).toReal / η) :=
      measurable_const.sub (htoReal.div_const η)
    exact hbranch.max measurable_const
  have hChild :=
    hermite_smoothed_combination_bound_3f60fa4e d hd σ hσ x k c
      (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG A p η)
      hg_meas hg_mem
      (fun α : Fin d → ℕ =>
        iteratedFDeriv ℝ (∑ j : Fin d, α j)
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ) x
          (fun r : Fin (∑ j : Fin d, α j) =>
            fun j : Fin d =>
              if (∑ i : Fin d, if i < j then α i else 0) ≤ (r : ℕ) ∧
                  (r : ℕ) < (∑ i : Fin d, if i ≤ j then α i else 0)
              then (1 : ℝ) else 0))
      (by
        intro α
        dsimp only
        rw [hBridgeTest α, hDeriv α x, hOrder α]
        simp_rw [hHerm α])
  rw [hSmooth]
  exact hChild
  /- @proof-region region.target-node.session.01166d9d95cea411 end -/

end Statlib.Imported

