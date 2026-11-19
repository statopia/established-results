import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1849803667_1f733e00_e5c39ec9
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_1a93333bc93e46888abb

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_360742761_504aff26 : ∀ (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s) (f : (Fin d → ℝ) → ℝ)
    (hf : ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) f (unitCube d) ∧
      (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) ≤ smoothOrder s →
        ∀ x ∈ unitCube d, |mixedPartial d w f x| ≤ 1) ∧
      (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) = smoothOrder s →
        ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, x ≠ y →
          |mixedPartial d w f x - mixedPartial d w f y| ≤
            (1 : ℝ) *
              Real.rpow (euclidNorm (x - y)) (s - (smoothOrder s : ℝ))))
    (A : Finset (Fin d)) (lev : Fin d → ℕ) (hA : A.Nonempty),
    (A.card = 1 → ∀ k : Fin d, k ∈ A → dEnvelope d A lev f ≤ 2 * (hScale (lev k)) ^ 2) ∧
    (2 ≤ A.card → ∀ q : Fin d, q ∈ A →
      dEnvelope d A lev f ≤
        (2 : ℝ) ^ A.card * Real.rpow (hScale (lev q)) (3 / 2 + zetaExp d s) *
          ∏ u ∈ A.erase q, Real.rpow (hScale (lev u)) (1 / 2 + zetaExp d s)) := by
  /- @proof-region region.target-node.session.be77ab0cded97733 begin -/
  intro d hd s hs f hf A lev hA
  let HolderClass :=
    PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.MemHolderWithin

  have hbase : ∀ l : ℕ, (0 : ℝ) ≤ hScale l := by
    intro l
    unfold hScale
    positivity
  have hpos : ∀ l : ℕ, 0 < hScale l := by
    intro l
    unfold hScale
    positivity
  have hmul : ∀ l : ℕ, (2 : ℝ) ^ l * hScale l = 1 := by
    intro l
    unfold hScale
    exact mul_inv_cancel₀ (by positivity)
  have hpow1 : ∀ l : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ l := by
    intro l
    induction l with
    | zero => simp
    | succ k ih => rw [pow_succ]; nlinarith
  have hle1 : ∀ l : ℕ, hScale l ≤ 1 := by
    intro l
    have hp := hpos l
    have hh := hmul l
    have h1 := hpow1 l
    nlinarith
  have haR : ∀ (l a : ℕ), a < 2 ^ l → (a : ℝ) ≤ (2 : ℝ) ^ l - 1 := by
    intro l a ha
    have h1 : a + 1 ≤ 2 ^ l := by omega
    have h2 : ((a + 1 : ℕ) : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((2 ^ l : ℕ) : ℝ) = (2 : ℝ) ^ l := by
      rw [Nat.cast_pow]
      norm_num
    rw [h3] at h2
    push_cast at h2
    linarith

  have hmid : ∀ (l a : ℕ), a < 2 ^ l →
      hScale l / 2 ≤ dyadicMid l a ∧ dyadicMid l a ≤ 1 - hScale l / 2 := by
    intro l a ha
    have hp := hpos l
    have hh := hmul l
    have har := haR l a ha
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := by positivity
    constructor
    · unfold dyadicMid
      nlinarith [mul_nonneg ha0 (le_of_lt hp)]
    · unfold dyadicMid
      nlinarith [mul_le_mul_of_nonneg_right har (le_of_lt hp)]
  have hcard_le : A.card ≤ d := by
    simpa using A.card_le_univ
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs0 : (0 : ℝ) < s := by linarith
  have hfM :
      PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.MemHolderWithin
        d s 1 f := hf
  have homega : ∀ v : Fin 3,
      PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.holderOmega v
        = weightStep v := by
    intro v
    fin_cases v <;>
      simp [PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.holderOmega,
        weightStep] <;>
      norm_num
  have hepsv : ∀ v : Fin 3,
      PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.holderEps v
        = shiftStep v := by
    intro v
    fin_cases v <;>
      simp [PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.holderEps,
        shiftStep] <;>
      norm_num
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hnum : (0 : ℝ) ≤ (s - (d : ℝ) / 2 - 1) / (d : ℝ) :=
    div_nonneg (by linarith) (le_of_lt hdpos)
  have hzeta_nn : 0 ≤ zetaExp d s := by
    unfold zetaExp
    have h : (0 : ℝ) ≤ min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) :=
      le_min (by norm_num) hnum
    nlinarith
  have hzeta_le : zetaExp d s ≤ (1 / 2) * ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) := by
    unfold zetaExp
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  have hzeta_q : zetaExp d s ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_left
      (min_le_left (1 / 2 : ℝ) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    unfold zetaExp
    nlinarith
  have hAn : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  have hA_d : (A.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcard_le
  have hcard_zeta : (A.card : ℝ) * zetaExp d s ≤ (s - (d : ℝ) / 2 - 1) / 2 := by
    have hdm : ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) * (d : ℝ) = s - (d : ℝ) / 2 - 1 :=
      div_mul_cancel₀ _ (ne_of_gt hdpos)
    have h4 : (A.card : ℝ) * ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) ≤ s - (d : ℝ) / 2 - 1 := by
      nlinarith [mul_le_mul_of_nonneg_right hA_d hnum, hdm]
    nlinarith [mul_le_mul_of_nonneg_left hzeta_le hAn, h4]
  have hsum_le : (A.card : ℝ) * (1 / 2 + zetaExp d s) + 1 < s := by
    nlinarith [hcard_zeta, hA_d, hAn]
  have hcard_pos : 0 < A.card := A.card_pos.mpr hA
  have hcard1 : (1 : ℕ) ≤ A.card := hcard_pos
  have hcard1R : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard1
  have hs2 : (2 : ℝ) < s := by linarith
  have hzA : (0 : ℝ) ≤ 1 / 2 + zetaExp d s := by linarith
  have hzB : (0 : ℝ) ≤ 3 / 2 + zetaExp d s := by linarith
  have hzC : 3 / 2 + zetaExp d s ≤ 2 := by linarith
  have hzD : 1 / 2 + zetaExp d s ≤ 2 := by linarith




  have heps : ∀ (eps : (k : Fin d) → Fin 2) (k : Fin d),
      (0 : ℝ) ≤ epsVal eps k ∧ epsVal eps k ≤ 1 := by
    intro eps k
    have hk : ((eps k : ℕ) : ℝ) ≤ 1 := by
      have h : (eps k : ℕ) ≤ 1 := by
        have := (eps k).isLt
        omega
      exact_mod_cast h
    have h0 : (0 : ℝ) ≤ ((eps k : ℕ) : ℝ) := by positivity
    exact ⟨h0, hk⟩
  have hsh1 : ∀ v : Fin 3, (-1 : ℝ) ≤ shiftStep v := by
    intro v
    fin_cases v <;> simp [shiftStep]
  have hsh2 : ∀ v : Fin 3, shiftStep v ≤ 1 := by
    intro v
    fin_cases v <;> simp [shiftStep]
  have hin : ∀ (eps : (k : Fin d) → Fin 2)
      (a : (k : Fin d) → Fin (2 ^ levEff d A lev k)) (ν : (k : Fin d) → Fin 3) (k : Fin d),
      (if k ∈ A then dyadicMid (lev k) ((a k).val) + shiftStep (ν k) * (hScale (lev k) / 2)
        else epsVal eps k) ∈ Set.Icc (0 : ℝ) 1 := by
    intro eps a ν k
    by_cases hk : k ∈ A
    · rw [if_pos hk]
      have hlt : (a k).val < 2 ^ lev k := by
        have h2 : levEff d A lev k = lev k := by simp only [levEff, if_pos hk]
        calc (a k).val < 2 ^ levEff d A lev k := (a k).isLt
          _ = 2 ^ lev k := by rw [h2]

      obtain ⟨hm1, hm2⟩ := hmid (lev k) ((a k).val) hlt
      have hp := hpos (lev k)
      have hnn : (0 : ℝ) ≤ hScale (lev k) / 2 := by linarith
      have h3 : (-1 : ℝ) * (hScale (lev k) / 2) ≤ shiftStep (ν k) * (hScale (lev k) / 2) :=
        mul_le_mul_of_nonneg_right (hsh1 (ν k)) hnn
      have h4 : shiftStep (ν k) * (hScale (lev k) / 2) ≤ 1 * (hScale (lev k) / 2) :=
        mul_le_mul_of_nonneg_right (hsh2 (ν k)) hnn
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [if_neg hk]
      exact heps eps k
  have hcube : ∀ (eps : (k : Fin d) → Fin 2)
      (a : (k : Fin d) → Fin (2 ^ levEff d A lev k)) (ν : (k : Fin d) → Fin 3),
      (fun k : Fin d =>
        if k ∈ A then dyadicMid (lev k) ((a k).val) + shiftStep (ν k) * (hScale (lev k) / 2)
        else epsVal eps k) ∈ unitCube d := by
    intro eps a ν
    refine ⟨fun k => (hin eps a ν k).1, fun k => (hin eps a ν k).2⟩


  let e : {k : Fin d // k ∈ A} ≃ Fin A.card :=
    (Fintype.equivFin {k : Fin d // k ∈ A}).trans (finCongr (Fintype.card_coe A))
  have hop : ∀ (eps : (k : Fin d) → Fin 2) (a : (k : Fin d) → Fin (2 ^ levEff d A lev k)),
      mixedCenterDiff d A lev f (epsVal eps) (fun k => (a k).val) =
        PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.mixedCenteredDiff
          (fun y : Fin A.card → ℝ =>
            f (fun k => if hk : k ∈ A then y (e ⟨k, hk⟩) else epsVal eps k))
          (fun i => hScale (lev (e.symm i)))
          (fun i => dyadicMid (lev (e.symm i)) ((a (e.symm i)).val)) := by
    intro eps a
    let Ext : ((i : Fin A.card) → Fin 3) → ((k : Fin d) → Fin 3) :=
      fun ν' k => if hk : k ∈ A then ν' (e ⟨k, hk⟩) else 0
    let Wf : ((k : Fin d) → Fin 3) → ℝ :=
      fun ν => ∏ k : Fin d, (if k ∈ A then weightStep (ν k) else if ν k = 0 then (1 : ℝ) else 0)
    let Pf : ((k : Fin d) → Fin 3) → Fin d → ℝ :=
      fun ν k =>
        if k ∈ A then
          dyadicMid (lev k) ((a k).val) + shiftStep (ν k) * (hScale (lev k) / 2)
        else epsVal eps k
    let Qf : ((i : Fin A.card) → Fin 3) → Fin d → ℝ :=
      fun ν' k =>
        if hk : k ∈ A then
          dyadicMid (lev k) ((a k).val) + shiftStep (ν' (e ⟨k, hk⟩)) * (hScale (lev k) / 2)
        else epsVal eps k
    have hPf : ∀ ν' : (i : Fin A.card) → Fin 3, Pf (Ext ν') = Qf ν' := by
      intro ν'
      funext k
      by_cases hk : k ∈ A
      · simp only [Pf, Qf, Ext, dif_pos hk, if_pos hk]
      · simp only [Pf, Qf, Ext, dif_neg hk, if_neg hk]
    have hW : ∀ ν' : (i : Fin A.card) → Fin 3,
        Wf (Ext ν') = ∏ i : Fin A.card, weightStep (ν' i) := by
      intro ν'
      have hW0 : Wf (Ext ν') =
          ∏ k : Fin d, (if hk : k ∈ A then weightStep (ν' (e ⟨k, hk⟩)) else 1) := by
        simp only [Wf]
        refine Finset.prod_congr rfl ?_
        intro k _
        by_cases hk : k ∈ A
        · simp only [Ext, dif_pos hk, if_pos hk]
        · simp [Ext, dif_neg hk, if_neg hk]
      have h1 : (∏ k : Fin d, (if hk : k ∈ A then weightStep (ν' (e ⟨k, hk⟩)) else 1))
          = ∏ k ∈ A, (if hk : k ∈ A then weightStep (ν' (e ⟨k, hk⟩)) else 1) :=
        (Finset.prod_subset (Finset.subset_univ A) (by
          intro k _ hk
          exact dif_neg hk)).symm
      have h2 : (∏ k ∈ A, (if hk : k ∈ A then weightStep (ν' (e ⟨k, hk⟩)) else 1))
          = ∏ i : Fin A.card, weightStep (ν' i) := by
        refine Finset.prod_bij (fun (b : Fin d) (hb : b ∈ A) => e ⟨b, hb⟩) ?_ ?_ ?_ ?_
        · intro b hb
          exact Finset.mem_univ _
        · intro b₁ hb₁ b₂ hb₂ h
          have h' : (⟨b₁, hb₁⟩ : {k : Fin d // k ∈ A}) = ⟨b₂, hb₂⟩ := e.injective h
          simpa using congrArg Subtype.val h'
        · intro i _
          exact ⟨↑(e.symm i), (e.symm i).2, by
            show e ⟨↑(e.symm i), (e.symm i).2⟩ = i
            rw [show (⟨↑(e.symm i), (e.symm i).2⟩ : {k : Fin d // k ∈ A}) = e.symm i from
              Subtype.ext rfl, Equiv.apply_symm_apply]⟩
        · intro b hb
          show (if hk : b ∈ A then weightStep (ν' (e ⟨b, hk⟩)) else 1)
            = weightStep (ν' (e ⟨b, hb⟩))
          rw [dif_pos hb]
      rw [hW0, h1, h2]
    let isSup : ((k : Fin d) → Fin 3) → Prop := fun ν => ∀ k, k ∉ A → ν k = 0
    have hL : mixedCenterDiff d A lev f (epsVal eps) (fun k => (a k).val)
        = ∑ ν : (k : Fin d) → Fin 3, Wf ν * f (Pf ν) := rfl
    have hzero : ∀ ν : (k : Fin d) → Fin 3, ¬ isSup ν → Wf ν * f (Pf ν) = 0 := by
      intro ν hν
      have hν' : ∃ k, k ∉ A ∧ ν k ≠ 0 := by
        by_contra h
        exact hν (by
          intro k hk
          by_contra hne
          exact h ⟨k, hk, hne⟩)
      obtain ⟨k, hk, hne⟩ := hν'
      have hz : Wf ν = 0 := by
        simp only [Wf]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by
          show (if k ∈ A then weightStep (ν k) else if ν k = 0 then (1 : ℝ) else 0) = 0
          rw [if_neg hk, if_neg hne])
      rw [hz, zero_mul]
    have hsupp : (∑ ν : (k : Fin d) → Fin 3, Wf ν * f (Pf ν))
        = ∑ ν ∈ Finset.univ.filter (fun ν : (k : Fin d) → Fin 3 => isSup ν),
            Wf ν * f (Pf ν) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset ((k : Fin d) → Fin 3)) (fun ν => isSup ν)
        (fun ν => Wf ν * f (Pf ν))
      have hzero' : (∑ ν ∈ Finset.univ.filter (fun ν : (k : Fin d) → Fin 3 => ¬ isSup ν),
          Wf ν * f (Pf ν)) = 0 := by
        apply Finset.sum_eq_zero
        intro ν hν
        exact hzero ν ((Finset.mem_filter.mp hν).2)
      rw [← hsplit, hzero', add_zero]
    have hR :
        PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.mixedCenteredDiff
          (fun y : Fin A.card → ℝ =>
            f (fun k => if hk : k ∈ A then y (e ⟨k, hk⟩) else epsVal eps k))
          (fun i => hScale (lev (e.symm i)))
          (fun i => dyadicMid (lev (e.symm i)) ((a (e.symm i)).val))
        = ∑ ν' : (i : Fin A.card) → Fin 3,
            (∏ i : Fin A.card, weightStep (ν' i)) * f (Qf ν') := by
      simp only [PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.mixedCenteredDiff]
      refine Finset.sum_congr rfl ?_
      intro ν' _
      have hw :
          PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.holderWprod ν'
            = ∏ i : Fin A.card, weightStep (ν' i) := by
        simp only [PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.holderWprod]
        exact Finset.prod_congr rfl (fun i _ => homega (ν' i))
      have hx :
          f (fun k : Fin d =>
              if hk : k ∈ A then
                (PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.holderXshift
                  (fun i => hScale (lev (e.symm i)))
                  (fun i => dyadicMid (lev (e.symm i)) ((a (e.symm i)).val)) ν') (e ⟨k, hk⟩)
              else epsVal eps k) = f (Qf ν') := by
        congr 1
        funext k
        by_cases hk : k ∈ A
        · have harg : (↑(e.symm (e ⟨k, hk⟩)) : Fin d) = k := by
            rw [Equiv.symm_apply_apply]
          have hL : lev ↑(e.symm (e ⟨k, hk⟩)) = lev k := by rw [harg]
          have hN : (a ↑(e.symm (e ⟨k, hk⟩))).val = (a k).val := by rw [harg]
          have hD : dyadicMid (lev ↑(e.symm (e ⟨k, hk⟩))) ↑(a ↑(e.symm (e ⟨k, hk⟩)))
              = dyadicMid (lev k) ↑(a k) := by rw [hL, hN]
          have hS : hScale (lev ↑(e.symm (e ⟨k, hk⟩))) = hScale (lev k) := by rw [hL]
          simp only [Qf, dif_pos hk,
            PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.holderXshift,
            hepsv (ν' (e ⟨k, hk⟩)), hD, hS]
          ring_nf
        · simp only [Qf, dif_neg hk]

      rw [hw, hx]

    have hE :
        (∑ ν ∈ Finset.univ.filter (fun ν : (k : Fin d) → Fin 3 => isSup ν), Wf ν * f (Pf ν))
          = ∑ ν' : (i : Fin A.card) → Fin 3,
              (∏ i : Fin A.card, weightStep (ν' i)) * f (Qf ν') := by
      let Eeq : ((i : Fin A.card) → Fin 3) ≃ {ν : (k : Fin d) → Fin 3 // isSup ν} :=
        { toFun := fun ν' => ⟨Ext ν', by
            intro k hk
            simp only [Ext, dif_neg hk]⟩
          invFun := fun ν i => ν.1 ↑(e.symm i)
          left_inv := by
            intro ν'
            funext i
            show (if h : ↑(e.symm i) ∈ A then ν' (e ⟨↑(e.symm i), h⟩) else 0) = ν' i
            rw [dif_pos (e.symm i).2]
            rw [show (⟨↑(e.symm i), (e.symm i).2⟩ : {k : Fin d // k ∈ A}) = e.symm i from
              Subtype.ext rfl, Equiv.apply_symm_apply]
          right_inv := by
            intro ν
            refine Subtype.ext ?_
            funext k
            by_cases hk : k ∈ A
            · show (if h : k ∈ A then ν.1 ↑(e.symm (e ⟨k, h⟩)) else 0) = ν.1 k
              rw [dif_pos hk, Equiv.symm_apply_apply]
            · show (if h : k ∈ A then ν.1 ↑(e.symm (e ⟨k, h⟩)) else 0) = ν.1 k
              rw [dif_neg hk]
              exact (ν.2 k hk).symm }
      have hst :
          (∑ ν ∈ Finset.univ.filter (fun ν : (k : Fin d) → Fin 3 => isSup ν), Wf ν * f (Pf ν))
            = ∑ ν : {ν : (k : Fin d) → Fin 3 // isSup ν}, Wf ν.1 * f (Pf ν.1) :=
        Finset.sum_subtype (Finset.univ.filter (fun ν : (k : Fin d) → Fin 3 => isSup ν))
          (fun ν => by simp) (fun ν => Wf ν * f (Pf ν))
      rw [hst]
      symm
      refine Fintype.sum_equiv Eeq
        (fun ν' => (∏ i : Fin A.card, weightStep (ν' i)) * f (Qf ν'))
        (fun ν : {ν : (k : Fin d) → Fin 3 // isSup ν} => Wf ν.1 * f (Pf ν.1)) ?_
      intro ν'
      show (∏ i : Fin A.card, weightStep (ν' i)) * f (Qf ν')
        = Wf (Eeq ν').1 * f (Pf (Eeq ν').1)
      have hE1 : (Eeq ν').1 = Ext ν' := rfl
      rw [hE1, hW ν', hPf ν']
    rw [hL, hsupp, hE, ← hR]






  refine ⟨?_, ?_⟩
  · intro h1 k hk
    have hC : (0 : ℝ) ≤ 2 * (hScale (lev k)) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    refine Real.sSup_le ?_ hC
    rintro r ⟨eps, a, rfl⟩
    let g : (Fin A.card → ℝ) → ℝ :=
      fun y => f (fun k => if hk : k ∈ A then y (e ⟨k, hk⟩) else epsVal eps k)
    let h' : Fin A.card → ℝ := fun i => hScale (lev (e.symm i))
    let x0 : Fin A.card → ℝ := fun i => dyadicMid (lev (e.symm i)) ((a (e.symm i)).val)
    have hheps : ∀ k : Fin d, 0 ≤ epsVal eps k ∧ epsVal eps k ≤ 1 := fun k => heps eps k
    have hg : HolderClass A.card s 1 g :=
      statopia_math_node_1849803667_1f733e00 d s 1 f A (epsVal eps) hheps e hf
    have hgM :
        PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.MemHolderWithin
          A.card s 1 g := hg
    have hh' : ∀ i : Fin A.card, 0 < h' i ∧ h' i ≤ 1 := fun i => ⟨hpos _, hle1 _⟩
    have hx0 : ∀ i : Fin A.card, h' i / 2 ≤ x0 i ∧ x0 i ≤ 1 - h' i / 2 := by
      intro i
      have hmem : (e.symm i).val ∈ A := (e.symm i).2
      have h2 : levEff d A lev (e.symm i).val = lev (e.symm i).val := by
        simp only [levEff, if_pos hmem]
      have hlt : (a (e.symm i)).val < 2 ^ lev (e.symm i).val := by
        calc (a (e.symm i)).val < 2 ^ levEff d A lev (e.symm i).val := (a (e.symm i)).isLt
          _ = 2 ^ lev (e.symm i).val := by rw [h2]
      exact hmid (lev (e.symm i).val) (a (e.symm i)).val hlt
    have hAeq : A = {k} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      have hxk : x = k := (Finset.mem_singleton.mp (hx ▸ hk)).symm
      rw [hx, hxk]
    have hβ : ∀ i : Fin A.card, (0 : ℝ) ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ 2 :=
      fun i => ⟨by norm_num, le_rfl⟩
    have hβs : (∑ i : Fin A.card, (2 : ℝ)) < s := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, h1]
      have hc : ((1 : ℕ) : ℝ) * 2 = 2 := by norm_num
      rw [hc]
      exact hs2
    have hmain :=
      PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.paper_9c516593dfc847cbafcd42148254d9e9
        A.card hcard1 s hs0 1 zero_le_one g hgM h' hh' x0 hx0 (fun _ => (2 : ℝ)) hβ hβs
    have hprod :
        ∏ i : Fin A.card, (h' i) ^ (2 : ℝ) = (hScale (lev k)) ^ (2 : ℝ) := by
      have hconst : ∀ i : Fin A.card, (h' i) ^ (2 : ℝ) = (hScale (lev k)) ^ (2 : ℝ) := by
        intro i
        have hkeq : (e.symm i).val = k := by
          have h2 : (e.symm i).val ∈ ({k} : Finset (Fin d)) := by
            rw [← hAeq]
            exact (e.symm i).2
          exact Finset.mem_singleton.mp h2
        simp only [h']
        rw [hkeq]
      rw [Finset.prod_congr rfl (fun i _ => hconst i), Finset.prod_const]
      simp [h1]
    calc |mixedCenterDiff d A lev f (epsVal eps) (fun k => (a k).val)|
        = |PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.mixedCenteredDiff
            g h' x0| := by rw [hop eps a]
      _ ≤ 2 ^ A.card * 1 * ∏ i : Fin A.card, (h' i) ^ (2 : ℝ) := hmain
      _ = 2 * (hScale (lev k)) ^ 2 := by
        rw [hprod, h1]
        norm_num [Real.rpow_two]


  · intro h2 q hq
    have hp : (0 : ℝ) ≤ ∏ u ∈ A.erase q, Real.rpow (hScale (lev u)) (1 / 2 + zetaExp d s) := by
      apply Finset.prod_nonneg
      intro u hu
      exact Real.rpow_nonneg (hbase (lev u)) _
    have hC : (0 : ℝ) ≤ (2 : ℝ) ^ A.card * Real.rpow (hScale (lev q)) (3 / 2 + zetaExp d s) *
        ∏ u ∈ A.erase q, Real.rpow (hScale (lev u)) (1 / 2 + zetaExp d s) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hbase (lev q)) _)) hp
    refine Real.sSup_le ?_ hC
    rintro r ⟨eps, a, rfl⟩
    let g : (Fin A.card → ℝ) → ℝ :=
      fun y => f (fun k => if hk : k ∈ A then y (e ⟨k, hk⟩) else epsVal eps k)
    let h' : Fin A.card → ℝ := fun i => hScale (lev (e.symm i))
    let x0 : Fin A.card → ℝ := fun i => dyadicMid (lev (e.symm i)) ((a (e.symm i)).val)
    let iq : Fin A.card := e ⟨q, hq⟩
    let β : Fin A.card → ℝ := fun i => (1 / 2 + zetaExp d s) + if i = iq then 1 else 0
    let gg : Fin d → ℝ := fun u => if u = q then 3 / 2 + zetaExp d s else 1 / 2 + zetaExp d s
    have hheps : ∀ k : Fin d, 0 ≤ epsVal eps k ∧ epsVal eps k ≤ 1 := fun k => heps eps k
    have hg : HolderClass A.card s 1 g :=
      statopia_math_node_1849803667_1f733e00 d s 1 f A (epsVal eps) hheps e hf
    have hgM :
        PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.MemHolderWithin
          A.card s 1 g := hg
    have hh' : ∀ i : Fin A.card, 0 < h' i ∧ h' i ≤ 1 := fun i => ⟨hpos _, hle1 _⟩
    have hx0 : ∀ i : Fin A.card, h' i / 2 ≤ x0 i ∧ x0 i ≤ 1 - h' i / 2 := by
      intro i
      have hmem : (e.symm i).val ∈ A := (e.symm i).2
      have h2 : levEff d A lev (e.symm i).val = lev (e.symm i).val := by
        simp only [levEff, if_pos hmem]
      have hlt : (a (e.symm i)).val < 2 ^ lev (e.symm i).val := by
        calc (a (e.symm i)).val < 2 ^ levEff d A lev (e.symm i).val := (a (e.symm i)).isLt
          _ = 2 ^ lev (e.symm i).val := by rw [h2]
      exact hmid (lev (e.symm i).val) (a (e.symm i)).val hlt
    have hExp : ∀ i : Fin A.card, β i = gg ↑(e.symm i) := by
      intro i
      have hsub : (↑(e.symm i) = q) ↔ (i = iq) := by
        constructor
        · intro h
          have h2 : e.symm i = ⟨q, hq⟩ := Subtype.ext h
          calc i = e (e.symm i) := (Equiv.apply_symm_apply e i).symm
            _ = e ⟨q, hq⟩ := by rw [h2]
            _ = iq := rfl
        · intro h
          rw [h]
          show ↑(e.symm (e ⟨q, hq⟩)) = q
          rw [show e.symm (e ⟨q, hq⟩) = ⟨q, hq⟩ from Equiv.symm_apply_apply e ⟨q, hq⟩]
      simp only [β, gg]
      by_cases h : i = iq
      · rw [if_pos h, if_pos (hsub.mpr h)]
        ring
      · rw [if_neg h, if_neg (fun hc => h (hsub.mp hc))]
        ring
    have hβ : ∀ i : Fin A.card, (0 : ℝ) ≤ β i ∧ β i ≤ 2 := by
      intro i
      by_cases hi : i = iq
      · simp only [β, if_pos hi]
        constructor <;> linarith [hzA, hzC]
      · simp only [β, if_neg hi]
        constructor <;> linarith [hzA, hzD]
    have hβs : (∑ i : Fin A.card, β i) < s := by
      have hsplit : (∑ i : Fin A.card, β i)
          = (∑ i : Fin A.card, (1 / 2 + zetaExp d s))
            + ∑ i : Fin A.card, (if i = iq then (1 : ℝ) else 0) := by
        simp only [β]
        rw [Finset.sum_add_distrib]
      have hconst : (∑ i : Fin A.card, (1 / 2 + zetaExp d s))
          = (A.card : ℝ) * (1 / 2 + zetaExp d s) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have hind : (∑ i : Fin A.card, (if i = iq then (1 : ℝ) else 0)) = 1 := by simp
      rw [hsplit, hconst, hind]
      exact hsum_le
    have hmain :=
      PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.paper_9c516593dfc847cbafcd42148254d9e9
        A.card hcard1 s hs0 1 zero_le_one g hgM h' hh' x0 hx0 β hβ hβs
    have hPeq : (∏ i : Fin A.card, (h' i) ^ (β i))
        = ∏ u ∈ A, (hScale (lev u)) ^ (gg u) := by
      refine Finset.prod_bij (fun (i : Fin A.card) (_ : i ∈ Finset.univ) => ↑(e.symm i)) ?_ ?_ ?_ ?_
      · intro i _
        exact (e.symm i).2
      · intro i₁ _ i₂ _ h
        exact e.symm.injective (Subtype.ext h)
      · intro u hu
        exact ⟨e ⟨u, hu⟩, Finset.mem_univ _,
          congrArg Subtype.val (Equiv.symm_apply_apply e ⟨u, hu⟩)⟩
      · intro i _
        show (hScale (lev ↑(e.symm i))) ^ (β i)
          = (hScale (lev ↑(e.symm i))) ^ (gg ↑(e.symm i))
        rw [hExp i]
    have hPull : (∏ u ∈ A, (hScale (lev u)) ^ (gg u))
        = (hScale (lev q)) ^ (3 / 2 + zetaExp d s)
          * ∏ u ∈ A.erase q, (hScale (lev u)) ^ (1 / 2 + zetaExp d s) := by
      conv_lhs => rw [← Finset.insert_erase hq]
      rw [Finset.prod_insert (fun h => (Finset.mem_erase.mp h).1 rfl)]
      congr 1
      · show (hScale (lev q)) ^ (gg q) = (hScale (lev q)) ^ (3 / 2 + zetaExp d s)
        rw [show gg q = 3 / 2 + zetaExp d s from by simp only [gg, if_pos rfl]]
      · refine Finset.prod_congr rfl ?_
        intro u hu
        have hne : u ≠ q := (Finset.mem_erase.mp hu).1
        show (hScale (lev u)) ^ (gg u) = (hScale (lev u)) ^ (1 / 2 + zetaExp d s)
        rw [show gg u = 1 / 2 + zetaExp d s from by simp only [gg, if_neg hne]]
    have hProdId : (∏ i : Fin A.card, (h' i) ^ (β i))
        = (hScale (lev q)) ^ (3 / 2 + zetaExp d s)
          * ∏ u ∈ A.erase q, (hScale (lev u)) ^ (1 / 2 + zetaExp d s) := by
      rw [hPeq, hPull]
    have hpow : ∀ (x y : ℝ), x ^ y = Real.rpow x y := fun x y => rfl
    calc |mixedCenterDiff d A lev f (epsVal eps) (fun k => (a k).val)|
        = |PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.mixedCenteredDiff
            g h' x0| := by rw [hop eps a]
      _ ≤ 2 ^ A.card * 1 * ∏ i : Fin A.card, (h' i) ^ (β i) := hmain
      _ = (2 : ℝ) ^ A.card * Real.rpow (hScale (lev q)) (3 / 2 + zetaExp d s)
            * ∏ u ∈ A.erase q, Real.rpow (hScale (lev u)) (1 / 2 + zetaExp d s) := by
        rw [hProdId]
        simp only [hpow, mul_one] <;> ring




  /- @proof-region region.target-node.session.be77ab0cded97733 end -/

end

end Statlib.Imported

