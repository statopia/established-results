import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_1517503582_c9f86add_0f61a6f2
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2025627779_54d66fcb_7cf62a66
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2195096446_239db68a_9fd21713
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3032003639_d84ac981_252a0dd1

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e




open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_629219306_35d63943 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (h : Fin d → ℝ) (S J : Finset (Fin d)) (hSJ : Disjoint S J)
    (x : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (M : ℝ)
    (hh : ∀ k : Fin d, k ∈ S ∪ J → h k ≠ 0)
    (hSmooth : ContDiffOn ℝ (((2 * S.card : ℕ) : ℕ∞) : WithTop ℕ∞) f (Statlib.Imported.IntermediateMixed.unitCube d))
    (hbox : ∀ (w : Fin d → ℝ),
      (∀ k : Fin d, k ∈ S ∪ J → |w k| ≤ |h k| / 2) →
      (∀ k : Fin d, k ∉ S ∪ J → w k = 0) →
      x + w ∈ Statlib.Imported.IntermediateMixed.unitCube d)
    (hkey : ∀ (y : Fin d → ℝ),
      (∀ k : Fin d, k ∈ S → |y k - x k| ≤ |h k| / 2) →
      (∀ k : Fin d, k ∉ S → y k = x k) →
      |Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList
          (fun z : Fin d → ℝ =>
            Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0) f z) y| ≤ M),
    |Statlib.Imported.IntermediateMixed.iterHolderDelta h S.toList (Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList f) x|
      ≤ (∏ k ∈ S, ((h k) ^ 2 / 8)) * M := by
  /- @proof-region region.target-node.session.cfc9ea66a430eaca begin -/
  intro d hd h S J hSJ x f M hh hSmooth hbox hkey
  have hM0 : 0 ≤ M := by
    have h1 : |Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList
        (fun z : Fin d → ℝ =>
          Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0) f z) x| ≤ M :=
      hkey x (fun k _ => by rw [sub_self, abs_zero]; positivity) (fun k _ => rfl)
    have h2 : (0 : ℝ) ≤ |Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList
        (fun z : Fin d → ℝ =>
          Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0) f z) x| :=
      abs_nonneg _
    linarith
  have hsq : ∀ k : Fin d, |h k| ^ 2 / 8 = (h k) ^ 2 / 8 := by
    intro k
    rw [sq_abs]
  have hcoord : ∀ (z : Fin d → ℝ) (σ : ℝ) (k : Fin d),
      (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k = z k + σ := by
    intro z σ k
    simp
  have hzero : ∀ y : Fin d → ℝ,
      Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun _ : Fin d => (0 : ℕ)) f y = f y := by
    have hnil : Statlib.Imported.IntermediateMixed.multiIndexList (fun _ : Fin d => (0 : ℕ)) = [] := by
      simp only [Statlib.Imported.IntermediateMixed.multiIndexList]
      induction (List.finRange d) with
      | nil => rfl
      | cons a t ih => simp [List.flatMap_cons, ih]
    intro y
    unfold Statlib.Imported.IntermediateMixed.mixedPartialWithin
    rw [hnil]
    simp
  have hflat : ∀ (l : List (Fin d)),
      l.flatMap (fun k => if k ∈ S then ([k, k] : List (Fin d)) else [])
        = (l.filter (fun k => k ∈ S)).flatMap (fun k => [k, k]) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
        by_cases ha : a ∈ S
        · simp [List.flatMap_cons, ha, ih]
        · simp [List.flatMap_cons, ha, ih]
  have hUD : UniqueDiffOn ℝ (Statlib.Imported.IntermediateMixed.unitCube d) := by
    have hp : (Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)) = Statlib.Imported.IntermediateMixed.unitCube d := by
      ext y
      constructor
      · intro hy
        rw [Set.mem_pi] at hy
        simp only [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc]
        exact ⟨fun i => (hy i (Set.mem_univ i)).1, fun i => (hy i (Set.mem_univ i)).2⟩
      · intro hy
        rw [Set.mem_pi]
        simp only [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc] at hy
        exact fun i _ => ⟨hy.1 i, hy.2 i⟩
    rw [← hp]
    exact UniqueDiffOn.pi (fun _ _ => uniqueDiffOn_Icc zero_lt_one)
  have hevCLM : ∀ (U : Fin d → ℝ) (A : (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℝ))
      (m n : WithTop ℕ∞),
      ContDiffOn ℝ n A (Statlib.Imported.IntermediateMixed.unitCube d) → m + 1 ≤ n →
      ContDiffOn ℝ m (fun y => (fderivWithin ℝ A (Statlib.Imported.IntermediateMixed.unitCube d) y) U) (Statlib.Imported.IntermediateMixed.unitCube d) := by
    intro U A m n hA hmn y hy
    have hpair : ContDiffWithinAt ℝ m (fun y' : Fin d → ℝ => (y', U)) (Statlib.Imported.IntermediateMixed.unitCube d) y := by
      fun_prop
    have hmem : (y, U) ∈ Statlib.Imported.IntermediateMixed.unitCube d ×ˢ Set.univ := ⟨hy, Set.mem_univ U⟩
    have hprod : ContDiffWithinAt ℝ m
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
          (fderivWithin ℝ A (Statlib.Imported.IntermediateMixed.unitCube d) p.1) p.2) (Statlib.Imported.IntermediateMixed.unitCube d ×ˢ Set.univ) (y, U) :=
      (contDiffOn_fderivWithin_apply hA hUD hmn).contDiffWithinAt hmem
    refine hprod.comp y hpair ?_
    intro y' hy'
    exact ⟨hy', Set.mem_univ U⟩
  have hclm_eval : ∀ (B : (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℝ))
      (v : Fin d → ℝ) (m : WithTop ℕ∞) (z : Fin d → ℝ) (s : Set (Fin d → ℝ)),
      ContDiffWithinAt ℝ m B s z → ContDiffWithinAt ℝ m (fun y => B y v) s z := by
    intro B v m z s hB
    first
      | exact hB.clm_apply contDiffWithinAt_const
      | fun_prop
  set L : List (Fin d) := (List.finRange d).filter (fun k => k ∈ S) with hL
  have hLnodup : L.Nodup := by
    rw [hL]
    exact (List.nodup_finRange d).filter (fun k : Fin d => k ∈ S)
  have hLtoFinset : L.toFinset = S := by
    rw [hL]
    ext k
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange]
    exact ⟨fun h => by simpa using h.2, fun h => ⟨trivial, by simpa using h⟩⟩
  have nodup_len : ∀ (l : List (Fin d)), l.Nodup → l.length = l.toFinset.card := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
        have hat : a ∉ t := (List.nodup_cons.mp hl).1
        have ht : t.Nodup := (List.nodup_cons.mp hl).2
        rw [List.length_cons, List.toFinset_cons,
          Finset.card_insert_of_notMem (by simpa using hat), ih ht]
  have hLlength : L.length = S.card := by
    rw [nodup_len L hLnodup, hLtoFinset]
  have gain : ∀ (Phi : (Fin d → ℝ) → ℝ) (l : List (Fin d)) (k : Fin d)
      (z : Fin d → ℝ) (C : ℝ),
      ContDiffOn ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) Phi (Statlib.Imported.IntermediateMixed.unitCube d) → l.Nodup → k ∉ l →
      (∀ σ ∈ Set.Ioo (-(|h k| / 2)) (|h k| / 2),
        0 < (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k ∧
        (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k < 1 ∧
        (∀ v : Fin d → ℝ, (∀ j ∈ l, |v j| ≤ |h j| / 2) →
          (∀ j : Fin d, j ∉ l → v j = 0) →
          (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + v ∈ Statlib.Imported.IntermediateMixed.unitCube d)) →
      (∀ σ ∈ Set.Ioo (-(|h k| / 2)) (|h k| / 2),
        |Statlib.Imported.IntermediateMixed.iterHolderDelta h l
          (fun y : Fin d → ℝ =>
            (iteratedFDerivWithin ℝ 2 Phi (Statlib.Imported.IntermediateMixed.unitCube d) y)
              (fun _ : Fin 2 => Pi.single k (1 : ℝ)))
          (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))| ≤ C) →
      ContinuousOn
        (fun σ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
        (Set.Icc (-(|h k| / 2)) (|h k| / 2)) →
      |Statlib.Imported.IntermediateMixed.iterHolderDelta h (k :: l) Phi z| ≤ (|h k| ^ 2 / 8) * C := by
    intro Phi l k z C hPhi hl hk hgood hC hcont
    let P : ℝ → ℝ := fun σ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
    let P' : ℝ → ℝ := fun σ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l
      (fun y : Fin d → ℝ => (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) y) (Pi.single k (1 : ℝ)))
      (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
    let P'' : ℝ → ℝ := fun σ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l
      (fun y : Fin d → ℝ => (iteratedFDerivWithin ℝ 2 Phi (Statlib.Imported.IntermediateMixed.unitCube d) y)
        (fun _ : Fin 2 => Pi.single k (1 : ℝ)))
      (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
    have hSH : ∀ (F : (Fin d → ℝ) → ℝ) (σ D : ℝ),
        HasDerivAt (fun s : ℝ => F (z + (σ + s) • (Pi.single k (1 : ℝ) : Fin d → ℝ))) D 0 →
        HasDerivAt (fun s : ℝ => F (z + s • (Pi.single k (1 : ℝ) : Fin d → ℝ))) D σ := by
      intro F σ D h
      have hg : HasDerivAt (fun u : ℝ => u + (-σ)) (1 + 0) σ :=
        (hasDerivAt_id σ).add (hasDerivAt_const σ (-σ))
      have h' : HasDerivAt
          (fun s : ℝ => F (z + (σ + s) • (Pi.single k (1 : ℝ) : Fin d → ℝ))) D (σ + (-σ)) := by
        simpa using h
      have hcomp := h'.comp σ hg
      have hfun : (fun s : ℝ => F (z + (σ + s) • (Pi.single k (1 : ℝ) : Fin d → ℝ))) ∘
          (fun u : ℝ => u + (-σ))
          = fun s : ℝ => F (z + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)) := by
        funext u
        simp only [Function.comp_apply]
        have hval : σ + (u + (-σ)) = u := by ring
        rw [hval]
      rw [hfun] at hcomp
      convert hcomp using 1
      ring
    have hBS : ∀ (F : (Fin d → ℝ) → ℝ) (σ : ℝ),
        (fun s : ℝ => F ((z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) +
            s • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
          = fun s : ℝ => F (z + (σ + s) • (Pi.single k (1 : ℝ) : Fin d → ℝ)) := by
      intro F σ
      funext s
      rw [add_assoc, ← add_smul]
    have hD1 : ∀ σ ∈ Set.Ioo (-(|h k| / 2)) (|h k| / 2), HasDerivAt P (P' σ) σ := by
      intro σ hσ
      have h6 := statopia_math_node_2025627779_54d66fcb d hd h l k Phi
        (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) hPhi hl hk
        (hgood σ hσ).1 (hgood σ hσ).2.1 (hgood σ hσ).2.2
      rw [hBS (Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi) σ] at h6
      exact hSH (Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi) σ _ h6.1
    have hD2 : ∀ σ ∈ Set.Ioo (-(|h k| / 2)) (|h k| / 2), HasDerivAt P' (P'' σ) σ := by
      intro σ hσ
      have h6 := statopia_math_node_2025627779_54d66fcb d hd h l k Phi
        (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) hPhi hl hk
        (hgood σ hσ).1 (hgood σ hσ).2.1 (hgood σ hσ).2.2
      rw [hBS (Statlib.Imported.IntermediateMixed.iterHolderDelta h l
        (fun y : Fin d → ℝ => (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) y)
          (Pi.single k (1 : ℝ)))) σ] at h6
      exact hSH (Statlib.Imported.IntermediateMixed.iterHolderDelta h l
        (fun y : Fin d → ℝ => (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) y)
          (Pi.single k (1 : ℝ)))) σ _ h6.2
    have ht : (0 : ℝ) ≤ |h k| / 2 := by positivity
    have hB : ∀ σ ∈ Set.Ioo (-(|h k| / 2)) (|h k| / 2), |P'' σ| ≤ C := hC
    have h7 := statopia_math_node_2195096446_239db68a (|h k| / 2) C P P' P'' ht hD1 hD2 hB
      hcont
    have key : P 0 - (1 / 2) * P (-(h k / 2)) - (1 / 2) * P (h k / 2)
        = -((P (|h k| / 2) + P (-(|h k| / 2))) / 2 - P 0) := by
      by_cases hk0 : 0 ≤ h k
      · rw [abs_of_nonneg hk0]
        ring
      · have hneg : h k < 0 := not_le.mp hk0
        have e1 : -(h k / 2) = |h k| / 2 := by rw [abs_of_neg hneg]; ring
        have e2 : h k / 2 = -(|h k| / 2) := by rw [abs_of_neg hneg]; ring
        rw [e1, e2]
        ring
    have hDelta : Statlib.Imported.IntermediateMixed.iterHolderDelta h (k :: l) Phi z
        = P 0 - (1 / 2) * P (-(h k / 2)) - (1 / 2) * P (h k / 2) := by
      have hstep : Statlib.Imported.IntermediateMixed.iterHolderDelta h (k :: l) Phi z
          = (Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi) z
            - (1 / 2) * (Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi)
                (z - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
            - (1 / 2) * (Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi)
                (z + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)) := rfl
      have e0 : P 0 = (Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi) z := by
        show (Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi) (z + (0 : ℝ) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
          = (Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi) z
        rw [zero_smul, add_zero]
      have e1 : P (-(h k / 2))
          = (Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi) (z - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)) := by
        show (Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi) (z + (-(h k / 2)) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
          = (Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi) (z - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
        rw [neg_smul, sub_eq_add_neg]
      have e2 : P (h k / 2)
          = (Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi) (z + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)) := rfl
      rw [hstep, ← e0, ← e1, ← e2]
    rw [hDelta, key, abs_neg]
    calc |(P (|h k| / 2) + P (-(|h k| / 2))) / 2 - P 0|
        ≤ ((|h k| / 2) ^ 2 / 2) * C := h7
      _ = (|h k| ^ 2 / 8) * C := by ring
  have htwo : ∀ (Psi : (Fin d → ℝ) → ℝ) (k : Fin d) (y : Fin d → ℝ), y ∈ Statlib.Imported.IntermediateMixed.unitCube d →
      (iteratedFDerivWithin ℝ 2 Psi (Statlib.Imported.IntermediateMixed.unitCube d) y) (fun _ : Fin 2 => Pi.single k (1 : ℝ))
        = ((fderivWithin ℝ (fderivWithin ℝ Psi (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y)
            (Pi.single k (1 : ℝ))) (Pi.single k (1 : ℝ)) := by
    intro Psi k y hy
    exact iteratedFDerivWithin_two_apply Psi hUD hy (fun _ : Fin 2 => Pi.single k (1 : ℝ))
  have hsmooth_step : ∀ (Psi : (Fin d → ℝ) → ℝ) (k : Fin d) (m : WithTop ℕ∞),
      ContDiffOn ℝ (m + 1 + 1) Psi (Statlib.Imported.IntermediateMixed.unitCube d) →
      ContDiffOn ℝ m
        (fun y => ((fderivWithin ℝ (fderivWithin ℝ Psi (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y)
          (Pi.single k (1 : ℝ))) (Pi.single k (1 : ℝ))) (Statlib.Imported.IntermediateMixed.unitCube d) := by
    intro Psi k m hPsi
    have hA : ContDiffOn ℝ (m + 1) (fderivWithin ℝ Psi (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) :=
      hPsi.fderivWithin hUD (le_refl (m + 1 + 1))
    have hB : ContDiffOn ℝ m
        (fun y => (fderivWithin ℝ (fderivWithin ℝ Psi (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y)
          (Pi.single k (1 : ℝ))) (Statlib.Imported.IntermediateMixed.unitCube d) :=
      hevCLM (Pi.single k (1 : ℝ)) (fderivWithin ℝ Psi (Statlib.Imported.IntermediateMixed.unitCube d)) m (m + 1) hA
        (le_refl (m + 1))
    intro y hy
    exact hclm_eval (fun y' => (fderivWithin ℝ (fderivWithin ℝ Psi (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y')
      (Pi.single k (1 : ℝ))) (Pi.single k (1 : ℝ)) m y (Statlib.Imported.IntermediateMixed.unitCube d)
      (hB.contDiffWithinAt hy)
  have hperm : Statlib.Imported.IntermediateMixed.iterHolderDelta h S.toList = Statlib.Imported.IntermediateMixed.iterHolderDelta h L := by
    have hb := (statopia_math_node_3032003639_d84ac981 d hd h).2.1
    have e2 : Statlib.Imported.IntermediateMixed.iterHolderDelta h L = Statlib.Imported.IntermediateMixed.iterHolderDelta h L.toFinset.toList :=
      funext fun g => funext fun y => hb L g y hLnodup
    rw [e2, hLtoFinset]
  have hLmi : Statlib.Imported.IntermediateMixed.multiIndexList (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0)
      = L.flatMap (fun k => [k, k]) := by
    rw [hL]
    simp only [Statlib.Imported.IntermediateMixed.multiIndexList]
    have h2 : ∀ k : Fin d, List.replicate (if k ∈ S then (2 : ℕ) else 0) k
        = (if k ∈ S then ([k, k] : List (Fin d)) else []) := by
      intro k
      by_cases hk : k ∈ S <;> simp [hk]
    simp only [h2]
    exact hflat (List.finRange d)

  have hCMCL : ∀ (n : ℕ)
      (B : (Fin d → ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => (Fin d → ℝ)) ℝ)
      (a : Fin d → ℝ) (m : Fin n → (Fin d → ℝ)),
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => (Fin d → ℝ)) ℝ).symm B)
        (Fin.cons a m) = B a m := by
    intro n B a m
    first
      | rfl
      | simp

  have hx_mem : x ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
    have h := hbox (0 : Fin d → ℝ)
      (fun k _ => by
        have h0 : (0 : ℝ) ≤ |h k| / 2 := by positivity
        simpa using h0)
      (fun k _ => rfl)
    simpa using h
  have hbox_mem : ∀ (y : Fin d → ℝ),
      (∀ k ∈ S, |y k - x k| ≤ |h k| / 2) → (∀ k ∉ S, y k = x k) →
      y ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
    intro y h1 h2
    have hw1 : ∀ k ∈ S ∪ J, |(y - x) k| ≤ |h k| / 2 := by
      intro k hk
      rw [Pi.sub_apply]
      rcases Finset.mem_union.mp hk with hkS | hkJ
      · exact h1 k hkS
      · have hkS : k ∉ S := fun hh => Finset.disjoint_left.mp hSJ hh hkJ
        rw [h2 k hkS, sub_self, abs_zero]
        positivity
    have hw2 : ∀ k : Fin d, k ∉ S ∪ J → (y - x) k = 0 := by
      intro k hk
      rw [Pi.sub_apply]
      have hkS : k ∉ S := fun hh => hk (Finset.mem_union.mpr (Or.inl hh))
      rw [h2 k hkS, sub_self]
    have h := hbox (y - x) hw1 hw2
    have hy : x + (y - x) = y := by
      rw [add_comm]
      exact sub_add_cancel y x
    simpa [hy] using h
  let E2 : Fin d → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ) :=
    fun k u y =>
      ((fderivWithin ℝ (fderivWithin ℝ u (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y)
        (Pi.single k (1 : ℝ))) (Pi.single k (1 : ℝ))
  let PsiOf : List (Fin d) → ((Fin d → ℝ) → ℝ) := fun l => l.foldr E2 f
  have hPsiStep : ∀ (l : List (Fin d)) (k : Fin d) (y : Fin d → ℝ), y ∈ Statlib.Imported.IntermediateMixed.unitCube d →
      (iteratedFDerivWithin ℝ 2 (PsiOf l) (Statlib.Imported.IntermediateMixed.unitCube d) y)
          (fun _ : Fin 2 => Pi.single k (1 : ℝ)) = PsiOf (k :: l) y := by
    intro l k y hy
    rw [htwo (PsiOf l) k y hy]
    show ((fderivWithin ℝ (fderivWithin ℝ (PsiOf l) (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y)
        (Pi.single k (1 : ℝ))) (Pi.single k (1 : ℝ)) = (E2 k (PsiOf l)) y
    rfl
  have hxk : ∀ k ∈ S, |h k| / 2 ≤ x k ∧ x k ≤ 1 - |h k| / 2 := by
    intro k hk
    have hval : ∀ (c : ℝ) (j : Fin d),
        (c • (Pi.single k (1 : ℝ) : Fin d → ℝ)) j = if j = k then c else 0 := by
      intro c j
      by_cases hjk : j = k
      · subst hjk
        simp
      · simp [hjk]
    have hne : ∀ j : Fin d, j ∉ S ∪ J → j ≠ k :=
      fun j hj hjk => hj (Finset.mem_union.mpr (Or.inl (by rw [hjk]; exact hk)))
    have e1 : x + (|h k| / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ) ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
      refine hbox _ (fun j _ => ?_) (fun j hj => ?_)
      · rw [hval]
        by_cases hjk : j = k
        · rw [hjk, if_pos rfl, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |h k| / 2)]
        · rw [if_neg hjk, abs_zero]
          positivity
      · rw [hval, if_neg (hne j hj)]
    have e2 : x + (-(|h k| / 2)) • (Pi.single k (1 : ℝ) : Fin d → ℝ) ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
      refine hbox _ (fun j _ => ?_) (fun j hj => ?_)
      · rw [hval]
        by_cases hjk : j = k
        · rw [hjk, if_pos rfl, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |h k| / 2)]
        · rw [if_neg hjk, abs_zero]
          positivity
      · rw [hval, if_neg (hne j hj)]
    have c1 : (x + (|h k| / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k = x k + |h k| / 2 := by
      rw [Pi.add_apply, hval, if_pos rfl]
    have c2 : (x + (-(|h k| / 2)) • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k = x k - |h k| / 2 := by
      rw [Pi.add_apply, hval, if_pos rfl]
      ring
    constructor
    · have h0 : (0 : ℝ) ≤ x k - |h k| / 2 := by
        simpa [c2] using e2.1 k
      linarith
    · have h1 : x k + |h k| / 2 ≤ 1 := by
        simpa [c1] using e1.2 k
      linarith
  have hcastadd : ∀ (N : ℕ), (((N + 2 : ℕ) : ℕ∞) : WithTop ℕ∞)
      = (((N : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 + 1 := by
    intro N
    have hnat : N + 2 = N + 1 + 1 := by omega
    rw [hnat]
    push_cast
    try rfl
  have hPsiSm : ∀ (l : List (Fin d)), l.Nodup → (∀ k ∈ l, k ∈ S) →
      ContDiffOn ℝ (((2 * (S.card - l.length) : ℕ) : ℕ∞) : WithTop ℕ∞) (PsiOf l)
        (Statlib.Imported.IntermediateMixed.unitCube d) := by
    intro l
    induction l with
    | nil =>
        intro _ _
        show ContDiffOn ℝ (((2 * (S.card - 0) : ℕ) : ℕ∞) : WithTop ℕ∞) f (Statlib.Imported.IntermediateMixed.unitCube d)
        simpa using hSmooth
    | cons k t ih =>
        intro hnd hsub
        have htnd : t.Nodup := (List.nodup_cons.mp hnd).2
        have htsub : ∀ j ∈ t, j ∈ S := fun j hj => hsub j (List.mem_cons.mpr (Or.inr hj))
        have hsubs : (k :: t).toFinset ⊆ S := by
          intro j hj
          rw [List.mem_toFinset] at hj
          exact hsub j hj
        have hle : (k :: t).length ≤ S.card := by
          rw [nodup_len (k :: t) hnd]
          exact Finset.card_le_card hsubs
        have hdeg : 2 * (S.card - t.length) = 2 * (S.card - (k :: t).length) + 2 := by
          have h1 : (k :: t).length = t.length + 1 := rfl
          rw [h1]
          omega
        have ih' := ih htnd htsub
        rw [hdeg, hcastadd (2 * (S.card - (k :: t).length))] at ih'
        exact hsmooth_step (PsiOf t) k (((2 * (S.card - (k :: t).length) : ℕ) : ℕ∞) : WithTop ℕ∞) ih'
  have hPsiSm2 : ∀ (l : List (Fin d)), l.Nodup → (∀ k ∈ l, k ∈ S) → l.length < S.card →
      ContDiffOn ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) (PsiOf l) (Statlib.Imported.IntermediateMixed.unitCube d) := by
    intro l hnd hsub hlt
    have hlen : l.length ≤ S.card := by
      rw [nodup_len l hnd]
      exact Finset.card_le_card (fun j hj => by
        rw [List.mem_toFinset] at hj
        exact hsub j hj)
    have h2 : 2 ≤ 2 * (S.card - l.length) := by omega
    have hle : (((2 : ℕ) : ℕ∞) : WithTop ℕ∞)
        ≤ (((2 * (S.card - l.length) : ℕ) : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast h2
    exact (hPsiSm l hnd hsub).of_le hle
  have hgood_strict : ∀ (k : Fin d) (y : Fin d → ℝ), k ∈ S → y k = x k →
      ∀ σ ∈ Set.Ioo (-(|h k| / 2)) (|h k| / 2),
        0 < (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k ∧
          (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k < 1 := by
    intro k y hkS hyk σ hσ
    have hb := hxk k hkS
    constructor
    · rw [hcoord y σ k, hyk]
      linarith [hb.1, hσ.1]
    · rw [hcoord y σ k, hyk]
      linarith [hb.2, hσ.2]
  have hgood_stencil : ∀ (l : List (Fin d)) (k : Fin d) (y : Fin d → ℝ),
      k ∈ S → k ∉ l → (∀ j ∈ l, j ∈ S ∪ J) → (∀ j ∈ J, j ∈ l.toFinset) →
      y k = x k →
      (∀ j : Fin d, j ∈ l.toFinset → y j = x j) →
      (∀ j : Fin d, j ∉ S → y j = x j) →
      (∀ j ∈ S, j ∉ l.toFinset → |y j - x j| ≤ |h j| / 2) →
      ∀ σ ∈ Set.Icc (-(|h k| / 2)) (|h k| / 2), ∀ v : Fin d → ℝ,
        (∀ j ∈ l, |v j| ≤ |h j| / 2) → (∀ j : Fin d, j ∉ l → v j = 0) →
        (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + v ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
    intro l k y hkS hkl hlsub hJl hyk hyl hy0 hyP σ hσ v hv hv0
    have hsub' : ∀ j ∈ l.toFinset, j ∈ S ∪ J := fun j hj => hlsub j (List.mem_toFinset.mp hj)
    have hsingle : ∀ j : Fin d,
        (σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) j = if j = k then σ else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        simp
      · simp [hjk]
    have hcoord2 : ∀ j : Fin d,
        (((y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + v) - x) j
          = y j + (if j = k then σ else 0) + v j - x j := by
      intro j
      rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply, hsingle j]
    have hw1 : ∀ j ∈ S ∪ J,
        |(((y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + v) - x) j| ≤ |h j| / 2 := by
      intro j hj
      rw [hcoord2 j]
      by_cases hjk : j = k
      · rw [hjk]
        have hvk : v k = 0 := hv0 k hkl
        rw [if_pos rfl, hyk, hvk]
        have hz : x k + σ + 0 - x k = σ := by ring
        rw [hz]
        exact abs_le.mpr ⟨hσ.1, hσ.2⟩
      · rw [if_neg hjk]
        by_cases hjl : j ∈ l.toFinset
        · have hvj : |v j| ≤ |h j| / 2 := hv j (List.mem_toFinset.mp hjl)
          have hyj : y j = x j := hyl j hjl
          have hz : y j + 0 + v j - x j = v j := by rw [hyj]; ring
          rw [hz]
          exact hvj
        · have hvl : v j = 0 := hv0 j (fun hh => hjl (List.mem_toFinset.mpr hh))
          have hjS : j ∈ S := by
            rcases Finset.mem_union.mp hj with hS | hJ
            · exact hS
            · exact absurd (hJl j hJ) hjl
          have hyj : |y j - x j| ≤ |h j| / 2 := hyP j hjS hjl
          have hz : y j + 0 + 0 - x j = y j - x j := by ring
          rw [hvl, hz]
          exact hyj
    have hw2 : ∀ j : Fin d,
        j ∉ S ∪ J → (((y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + v) - x) j = 0 := by
      intro j hj
      rw [hcoord2 j]
      have hjk : j ≠ k := fun h => hj (Finset.mem_union.mpr (Or.inl (by rw [h]; exact hkS)))
      have hjS : j ∉ S := fun h => hj (Finset.mem_union.mpr (Or.inl h))
      have hjl : j ∉ l.toFinset := fun h => hj (hsub' j h)
      have hvl : v j = 0 := hv0 j (fun hh => hjl (List.mem_toFinset.mpr hh))
      rw [if_neg hjk, hy0 j hjS, hvl]
      ring
    have hw := hbox (((y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + v) - x) hw1 hw2
    have hyw : x + (((y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + v) - x)
        = (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + v := by
      rw [add_comm]
      exact sub_add_cancel _ x
    simpa [hyw] using hw
  have hcont_delta : ∀ (l : List (Fin d)) (Phi : (Fin d → ℝ) → ℝ) (k : Fin d) (t : ℝ)
      (z : Fin d → ℝ),
      l.Nodup → ContinuousOn Phi (Statlib.Imported.IntermediateMixed.unitCube d) →
      (∀ σ ∈ Set.Icc (-t) t, ∀ v : Fin d → ℝ,
        (∀ j ∈ l, |v j| ≤ |h j| / 2) → (∀ j : Fin d, j ∉ l → v j = 0) →
        z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) + v ∈ Statlib.Imported.IntermediateMixed.unitCube d) →
      ContinuousOn
        (fun σ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
        (Set.Icc (-t) t) := by
    intro l
    induction l with
    | nil =>
        intro Phi k t z _ hPhi hst
        have hline : Continuous fun σ : ℝ => z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
          fun_prop
        refine hPhi.comp hline.continuousOn ?_
        intro σ hσ
        simpa using hst σ hσ (0 : Fin d → ℝ) (fun j hj => by simp at hj) (fun j _ => rfl)
    | cons j l' ih =>
        intro Phi k t z hnd hPhi hst
        have hjn : j ∉ l' := (List.nodup_cons.mp hnd).1
        have hln : l'.Nodup := (List.nodup_cons.mp hnd).2
        have hst' : ∀ σ ∈ Set.Icc (-t) t, ∀ v : Fin d → ℝ,
            (∀ i ∈ l', |v i| ≤ |h i| / 2) → (∀ i : Fin d, i ∉ l' → v i = 0) →
            z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) + v ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
          intro σ hσ v hv hv0
          refine hst σ hσ v ?_ ?_
          · intro i hi
            rcases List.mem_cons.mp hi with h | hi
            · rw [h]
              by_cases hil : j ∈ l'
              · exact hv j hil
              · rw [hv0 j hil, abs_zero]
                positivity
            · exact hv i hi
          · intro i hi
            exact hv0 i (fun hh => hi (List.mem_cons.mpr (Or.inr hh)))
        have hneg : ∀ (v : Fin d → ℝ) (i : Fin d),
            (v - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) i
              = if i = j then v i - h j / 2 else v i := by
          intro v i
          by_cases hij : i = j
          · rw [hij]
            simp
          · simp [hij]
        have hpos : ∀ (v : Fin d → ℝ) (i : Fin d),
            (v + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) i
              = if i = j then v i + h j / 2 else v i := by
          intro v i
          by_cases hij : i = j
          · rw [hij]
            simp
          · simp [hij]
        have hc1 : ContinuousOn
            (fun σ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l' Phi
              ((z - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) +
                σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
            (Set.Icc (-t) t) := by
          refine ih Phi k t (z - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) hln hPhi ?_
          intro σ hσ v hv hv0
          have e : (z - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) +
                σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) + v
              = z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) +
                (v - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) := by
            abel
          rw [e]
          refine hst σ hσ (v - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) ?_ ?_
          · intro i hi
            rcases List.mem_cons.mp hi with hij | hi
            · rw [hij, hneg v j, if_pos rfl, hv0 j hjn]
              have h2 : |-(h j / 2)| = |h j| / 2 := by
                rw [abs_neg, abs_div]
                norm_num
              rw [zero_sub, h2]
            · have hij : i ≠ j := fun hh => (by rw [hh] at hi; exact hjn hi)
              rw [hneg v i, if_neg hij]
              exact hv i hi
          · intro i hi
            have hij : i ≠ j := fun hh => hi (List.mem_cons.mpr (Or.inl hh))
            rw [hneg v i, if_neg hij]
            exact hv0 i (fun hh => hi (List.mem_cons.mpr (Or.inr hh)))
        have hc2 : ContinuousOn
            (fun σ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l' Phi
              ((z + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) +
                σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
            (Set.Icc (-t) t) := by
          refine ih Phi k t (z + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) hln hPhi ?_
          intro σ hσ v hv hv0
          have e : (z + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) +
                σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) + v
              = z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) +
                (v + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) := by
            abel
          rw [e]
          refine hst σ hσ (v + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) ?_ ?_
          · intro i hi
            rcases List.mem_cons.mp hi with hij | hi
            · rw [hij, hpos v j, if_pos rfl, hv0 j hjn]
              have h2 : |h j / 2| = |h j| / 2 := by
                rw [abs_div]
                norm_num
              rw [zero_add, h2]
            · have hij : i ≠ j := fun hh => (by rw [hh] at hi; exact hjn hi)
              rw [hpos v i, if_neg hij]
              exact hv i hi
          · intro i hi
            have hij : i ≠ j := fun hh => hi (List.mem_cons.mpr (Or.inl hh))
            rw [hpos v i, if_neg hij]
            exact hv0 i (fun hh => hi (List.mem_cons.mpr (Or.inr hh)))
        have h1 : ContinuousOn
            (fun σ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l' Phi (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
            (Set.Icc (-t) t) := ih Phi k t z hln hPhi hst'
        have hfun : (fun σ : ℝ =>
              Statlib.Imported.IntermediateMixed.iterHolderDelta h (j :: l') Phi (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
            = fun σ : ℝ =>
              Statlib.Imported.IntermediateMixed.iterHolderDelta h l' Phi (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
              - (1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l' Phi
                  ((z - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) +
                    σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
              - (1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l' Phi
                  ((z + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) +
                    σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) := by
          funext σ
          simp only [Statlib.Imported.IntermediateMixed.iterHolderDelta, List.foldr_cons, Statlib.Imported.IntermediateMixed.holderDelta]
          have e1 : (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) -
                (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)
              = (z - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) +
                σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by abel
          have e2 : (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) +
                (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)
              = (z + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) +
                σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by abel
          rw [e1, e2]
        rw [hfun]
        have hA : ContinuousOn
            (fun σ : ℝ => (1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l' Phi
              ((z - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) +
                σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
            (Set.Icc (-t) t) :=
          continuous_const.continuousOn.mul hc1
        have hB : ContinuousOn
            (fun σ : ℝ => (1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l' Phi
              ((z + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) +
                σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
            (Set.Icc (-t) t) :=
          continuous_const.continuousOn.mul hc2
        exact (h1.sub hA).sub hB
  have hcomm : ∀ (j k : Fin d) (g : (Fin d → ℝ) → ℝ),
      Statlib.Imported.IntermediateMixed.holderDelta h j (Statlib.Imported.IntermediateMixed.holderDelta h k g) = Statlib.Imported.IntermediateMixed.holderDelta h k (Statlib.Imported.IntermediateMixed.holderDelta h j g) := by
    intro j k g
    first
      | exact (statopia_math_node_3032003639_d84ac981 d hd h).2.2.2.2.2.2.2.1 j k g
      | exact (statopia_math_node_3032003639_d84ac981 d hd h).2.2.2.2.2.2.2.2.1 j k g
  have hswap : ∀ (l : List (Fin d)) (a : Fin d) (g : (Fin d → ℝ) → ℝ),
      Statlib.Imported.IntermediateMixed.iterHolderDelta h (l ++ [a]) g = Statlib.Imported.IntermediateMixed.iterHolderDelta h (a :: l) g := by
    intro l
    induction l with
    | nil =>
        intro a g
        rfl
    | cons b t ih =>
        intro a g
        rw [List.cons_append]
        show Statlib.Imported.IntermediateMixed.holderDelta h b (Statlib.Imported.IntermediateMixed.iterHolderDelta h (t ++ [a]) g)
          = Statlib.Imported.IntermediateMixed.holderDelta h a (Statlib.Imported.IntermediateMixed.holderDelta h b (Statlib.Imported.IntermediateMixed.iterHolderDelta h t g))
        rw [ih a g]
        exact hcomm b a (Statlib.Imported.IntermediateMixed.iterHolderDelta h t g)
  have hrev : ∀ (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
      Statlib.Imported.IntermediateMixed.iterHolderDelta h l.reverse g = Statlib.Imported.IntermediateMixed.iterHolderDelta h l g := by
    intro l
    induction l with
    | nil => intro g; rfl
    | cons a t ih =>
        intro g
        rw [List.reverse_cons]
        have hs : Statlib.Imported.IntermediateMixed.iterHolderDelta h (t.reverse ++ [a]) g = Statlib.Imported.IntermediateMixed.iterHolderDelta h (a :: t.reverse) g :=
          hswap t.reverse a g
        rw [hs]
        show Statlib.Imported.IntermediateMixed.holderDelta h a (Statlib.Imported.IntermediateMixed.iterHolderDelta h t.reverse g) = Statlib.Imported.IntermediateMixed.holderDelta h a (Statlib.Imported.IntermediateMixed.iterHolderDelta h t g)
        rw [ih g]
  have hiter_app : ∀ (l₁ l₂ : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
      Statlib.Imported.IntermediateMixed.iterHolderDelta h (l₁ ++ l₂) g = Statlib.Imported.IntermediateMixed.iterHolderDelta h l₁ (Statlib.Imported.IntermediateMixed.iterHolderDelta h l₂ g) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ g; rfl
    | cons a t ih => intro l₂ g; exact congrArg (Statlib.Imported.IntermediateMixed.holderDelta h a) (ih l₂ g)
  set Jl : List (Fin d) := (List.finRange d).filter (fun k => k ∈ J) with hJl
  have hJlnodup : Jl.Nodup := by
    rw [hJl]
    exact (List.nodup_finRange d).filter (fun k : Fin d => k ∈ J)
  have hJltoFinset : Jl.toFinset = J := by
    rw [hJl]
    ext k
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange]
    exact ⟨fun h => by simpa using h.2, fun h => ⟨trivial, by simpa using h⟩⟩
  have hJsub : ∀ k ∈ Jl, k ∈ J := by
    intro k hk
    rw [← hJltoFinset]
    exact List.mem_toFinset.mpr hk
  have hLsub : ∀ k ∈ L, k ∈ S := by
    intro k hk
    rw [← hLtoFinset]
    exact List.mem_toFinset.mpr hk
  have hJperm : Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList = Statlib.Imported.IntermediateMixed.iterHolderDelta h Jl := by
    have hb := (statopia_math_node_3032003639_d84ac981 d hd h).2.1
    have e2 : Statlib.Imported.IntermediateMixed.iterHolderDelta h Jl = Statlib.Imported.IntermediateMixed.iterHolderDelta h Jl.toFinset.toList :=
      funext fun g => funext fun y => hb Jl g y hJlnodup
    rw [e2, hJltoFinset]
  have hstencil_congr : ∀ (l : List (Fin d)), l.Nodup → ∀ (z : Fin d → ℝ),
      (∀ v : Fin d → ℝ, (∀ j ∈ l, |v j| ≤ |h j| / 2) → (∀ j : Fin d, j ∉ l → v j = 0) →
        z + v ∈ Statlib.Imported.IntermediateMixed.unitCube d) →
      ∀ (u v : (Fin d → ℝ) → ℝ),
      (∀ w : Fin d → ℝ, (∀ j ∈ l, |w j| ≤ |h j| / 2) → (∀ j : Fin d, j ∉ l → w j = 0) →
        u (z + w) = v (z + w)) →
      Statlib.Imported.IntermediateMixed.iterHolderDelta h l u z = Statlib.Imported.IntermediateMixed.iterHolderDelta h l v z := by
    intro l
    induction l with
    | nil =>
        intro _ z _ u v huv
        have h1 := huv (0 : Fin d → ℝ) (fun j hj => by simp at hj) (fun j _ => rfl)
        simpa using h1
    | cons a l' ih =>
        intro hnd z hst u v huv
        have han : a ∉ l' := (List.nodup_cons.mp hnd).1
        have hl'n : l'.Nodup := (List.nodup_cons.mp hnd).2
        have htrans : ∀ (c : ℝ), |c| ≤ |h a| / 2 →
            (∀ v' : Fin d → ℝ, (∀ j ∈ l', |v' j| ≤ |h j| / 2) →
              (∀ j : Fin d, j ∉ l' → v' j = 0) →
              (z + c • (Pi.single a (1 : ℝ) : Fin d → ℝ)) + v' ∈ Statlib.Imported.IntermediateMixed.unitCube d) ∧
            (∀ v' : Fin d → ℝ, (∀ j ∈ l', |v' j| ≤ |h j| / 2) →
              (∀ j : Fin d, j ∉ l' → v' j = 0) →
              u ((z + c • (Pi.single a (1 : ℝ) : Fin d → ℝ)) + v')
                = v ((z + c • (Pi.single a (1 : ℝ) : Fin d → ℝ)) + v')) := by
          intro c hc
          have hw1 : ∀ (v' : Fin d → ℝ), (∀ j ∈ l', |v' j| ≤ |h j| / 2) →
              (∀ j : Fin d, j ∉ l' → v' j = 0) →
              ∀ j ∈ a :: l',
                |((c • (Pi.single a (1 : ℝ) : Fin d → ℝ)) + v') j| ≤ |h j| / 2 := by
            intro v' hv' hv0' j hj
            rcases List.mem_cons.mp hj with hja | hj
            · rw [hja]
              have e : ((c • (Pi.single a (1 : ℝ) : Fin d → ℝ)) + v') a = c + v' a := by simp
              rw [e, hv0' a han, add_zero]
              exact hc
            · have hja : j ≠ a := fun h => by rw [h] at hj; exact han hj
              have e : ((c • (Pi.single a (1 : ℝ) : Fin d → ℝ)) + v') j = v' j := by
                simp [hja]
              rw [e]
              exact hv' j hj
          have hw2 : ∀ (v' : Fin d → ℝ), (∀ j : Fin d, j ∉ l' → v' j = 0) →
              ∀ j : Fin d,
                j ∉ a :: l' → ((c • (Pi.single a (1 : ℝ) : Fin d → ℝ)) + v') j = 0 := by
            intro v' hv0' j hj
            have hja : j ≠ a := fun h => hj (by rw [h]; exact List.mem_cons.mpr (Or.inl rfl))
            have hjl : j ∉ l' := fun h => hj (List.mem_cons.mpr (Or.inr h))
            have e : ((c • (Pi.single a (1 : ℝ) : Fin d → ℝ)) + v') j = v' j := by
              simp [hja]
            rw [e, hv0' j hjl]
          have hz : ∀ v' : Fin d → ℝ,
              z + ((c • (Pi.single a (1 : ℝ) : Fin d → ℝ)) + v')
                = (z + c • (Pi.single a (1 : ℝ) : Fin d → ℝ)) + v' := fun v' => by abel
          exact ⟨fun v' hv' hv0' => by
                  rw [← hz v']
                  exact hst _ (hw1 v' hv' hv0') (hw2 v' hv0'),
                fun v' hv' hv0' => by
                  rw [← hz v']
                  exact huv _ (hw1 v' hv' hv0') (hw2 v' hv0')⟩
        have hc0 : |(0 : ℝ)| ≤ |h a| / 2 := by
          rw [abs_zero]
          positivity
        have hcm : |(-(h a / 2) : ℝ)| ≤ |h a| / 2 := by
          rw [abs_neg, abs_div]
          norm_num
        have hcp : |(h a / 2 : ℝ)| ≤ |h a| / 2 := by
          rw [abs_div]
          norm_num
        have h0 : Statlib.Imported.IntermediateMixed.iterHolderDelta h l' u z = Statlib.Imported.IntermediateMixed.iterHolderDelta h l' v z := by
          have hzz : z + (0 : ℝ) • (Pi.single a (1 : ℝ) : Fin d → ℝ) = z := by
            rw [zero_smul, add_zero]
          rw [← hzz]
          exact ih hl'n (z + (0 : ℝ) • (Pi.single a (1 : ℝ) : Fin d → ℝ))
            (htrans 0 hc0).1 u v (htrans 0 hc0).2
        have hm := ih hl'n (z + (-(h a / 2)) • (Pi.single a (1 : ℝ) : Fin d → ℝ))
          (htrans (-(h a / 2)) hcm).1 u v (htrans (-(h a / 2)) hcm).2
        have hp := ih hl'n (z + (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))
          (htrans (h a / 2) hcp).1 u v (htrans (h a / 2) hcp).2
        have e1 : z + (-(h a / 2)) • (Pi.single a (1 : ℝ) : Fin d → ℝ)
            = z - (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ) := by
          rw [neg_smul, sub_eq_add_neg]
        have hdu : Statlib.Imported.IntermediateMixed.iterHolderDelta h (a :: l') u z
            = Statlib.Imported.IntermediateMixed.iterHolderDelta h l' u z
              - (1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l' u
                  (z - (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))
              - (1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l' u
                  (z + (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) := rfl
        have hdv : Statlib.Imported.IntermediateMixed.iterHolderDelta h (a :: l') v z
            = Statlib.Imported.IntermediateMixed.iterHolderDelta h l' v z
              - (1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l' v
                  (z - (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))
              - (1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l' v
                  (z + (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) := rfl
        rw [hdu, hdv, h0, ← e1, hm, hp]
  have hTowerNil : ∀ y ∈ Statlib.Imported.IntermediateMixed.unitCube d, PsiOf ([] : List (Fin d)) y =
      (iteratedFDerivWithin ℝ (([] : List (Fin d)).flatMap (fun k => [k, k])).length f
          (Statlib.Imported.IntermediateMixed.unitCube d) y)
        (fun i => Pi.single ((([] : List (Fin d)).flatMap (fun k => [k, k])).get i) (1 : ℝ)) := by
    intro y _
    have h := iteratedFDerivWithin_zero_apply (𝕜 := ℝ) (f := f) (s := Statlib.Imported.IntermediateMixed.unitCube d) (x := y)
      (fun i => Pi.single ((([] : List (Fin d)).flatMap (fun k => [k, k])).get i) (1 : ℝ))
    exact h.symm
  have hRightPeel : ∀ (n : ℕ) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ), y ∈ Statlib.Imported.IntermediateMixed.unitCube d →
      ∀ (m : Fin ((n + 1) + 1) → (Fin d → ℝ)),
      (iteratedFDerivWithin ℝ ((n + 1) + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) y) m
        = ((iteratedFDerivWithin ℝ n
              (fun y' : Fin d → ℝ =>
                fderivWithin ℝ
                  (fun y'' : Fin d → ℝ => fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d) y'')
                  (Statlib.Imported.IntermediateMixed.unitCube d) y')
              (Statlib.Imported.IntermediateMixed.unitCube d) y) (Fin.init (Fin.init m)) ((Fin.init m) (Fin.last n)))
            (m (Fin.last (n + 1))) := by
    intro n g y hy m
    rw [iteratedFDerivWithin_succ_apply_right hUD hy]
    rw [iteratedFDerivWithin_succ_apply_right hUD hy]
  have hPsiOne : ∀ (k : Fin d) (y : Fin d → ℝ), y ∈ Statlib.Imported.IntermediateMixed.unitCube d →
      PsiOf (k :: ([] : List (Fin d))) y
        = (iteratedFDerivWithin ℝ 2 f (Statlib.Imported.IntermediateMixed.unitCube d) y) (fun _ : Fin 2 => Pi.single k (1 : ℝ)) := by
    intro k y hy
    exact (hPsiStep [] k y hy).symm
  have hEvalCMM : ∀ (n i N : ℕ) (V : Fin n → (Fin d → ℝ)) (y : Fin d → ℝ),
      (↑i : WithTop ℕ∞) ≤ ((N : ℕ∞) : WithTop ℕ∞) →
      ContDiffOn ℝ (((N : ℕ) : ℕ∞) : WithTop ℕ∞)
        (iteratedFDerivWithin ℝ n f (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) →
      y ∈ Statlib.Imported.IntermediateMixed.unitCube d →
      (iteratedFDerivWithin ℝ i
          (fun y' : Fin d → ℝ => (iteratedFDerivWithin ℝ n f (Statlib.Imported.IntermediateMixed.unitCube d) y') V)
          (Statlib.Imported.IntermediateMixed.unitCube d) y)
        = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => (Fin d → ℝ)) ℝ V).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ i
              (iteratedFDerivWithin ℝ n f (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y) := by
    intro n i N V y hi hCD hy
    exact ContinuousLinearMap.iteratedFDerivWithin_comp_left
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => (Fin d → ℝ)) ℝ V)
      (hCD.contDiffWithinAt hy) hUD hy hi
  have hGetCons0 : ∀ (a : Fin d) (t : List (Fin d)),
      (a :: t).get (0 : Fin (List.length t + 1)) = a := by
    intro a t
    first | rfl | simp
  have hGetConsS : ∀ (a : Fin d) (t : List (Fin d)) (i : Fin (List.length t)),
      (a :: t).get i.succ = t.get i := by
    intro a t i
    first | rfl | simp
  have hTupFun : ∀ (D : List (Fin d)) (k : Fin d),
      (fun i : Fin (List.length D + 1 + 1) =>
          (Pi.single ((k :: k :: D).get i) (1 : ℝ) : Fin d → ℝ))
        = Fin.cons (Pi.single k (1 : ℝ))
            (Fin.cons (Pi.single k (1 : ℝ))
              (fun i : Fin (List.length D) =>
                (Pi.single (D.get i) (1 : ℝ) : Fin d → ℝ))) := by
    intro D k
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hGetCons0]
      simp
    · rw [hGetConsS]
      refine Fin.cases ?_ (fun m => ?_) j
      · rw [hGetCons0]
        simp
      · rw [hGetConsS]
        simp
  have hIFDsm : ∀ (n : ℕ), 2 + n ≤ 2 * S.card →
      ContDiffOn ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (iteratedFDerivWithin ℝ n f (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) := by
    intro n hn y hy
    have h1 : ContDiffWithinAt ℝ (((2 * S.card : ℕ) : ℕ∞) : WithTop ℕ∞) f (Statlib.Imported.IntermediateMixed.unitCube d) y :=
      hSmooth.contDiffWithinAt hy
    have hcast : (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) + (↑n : WithTop ℕ∞)
        = (((2 + n : ℕ) : ℕ∞) : WithTop ℕ∞) := by
      push_cast
      try rfl
    have hle : (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) + (↑n : WithTop ℕ∞)
        ≤ (((2 * S.card : ℕ) : ℕ∞) : WithTop ℕ∞) := by
      rw [hcast]
      exact_mod_cast hn
    exact ContDiffWithinAt.iteratedFDerivWithin_right h1 hUD hle hy
  have hchainGen : ∀ {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (L : Y →L[ℝ] Z) (A : X → Y) (s : Set X) (y : X),
      UniqueDiffOn ℝ s → y ∈ s → DifferentiableWithinAt ℝ A s y →
      fderivWithin ℝ (fun y' => L (A y')) s y = L.comp (fderivWithin ℝ A s y) := by
    intro X Y Z _ _ _ _ _ _ L A s y hu hy hA
    obtain ⟨A', hA'⟩ := hA
    have hAeq : fderivWithin ℝ A s y = A' := hA'.fderivWithin (hu.uniqueDiffWithinAt hy)
    have hL : HasFDerivAt (⇑L) L (A y) := ContinuousLinearMap.hasFDerivAt L
    have hc : HasFDerivWithinAt (fun y' => L (A y')) (L.comp A') s y :=
      HasFDerivAt.comp_hasFDerivWithinAt y hL hA'
    rw [hAeq]
    exact hc.fderivWithin (hu.uniqueDiffWithinAt hy)
  have hflatLen : ∀ (l : List (Fin d)), (l.flatMap (fun k => [k, k])).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, ih]
        simp only [List.length_cons, List.length_nil]
        ring
  have hCMCL2 : ∀ (n : ℕ)
      (M : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => (Fin d → ℝ)) ℝ)
      (a : Fin d → ℝ) (m : Fin n → (Fin d → ℝ)),
      (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => (Fin d → ℝ)) ℝ) M) a) m
        = M (Fin.cons a m) := by
    intro n M a m
    first
      | rfl
      | exact ContinuousMultilinearMap.curryLeft_apply M a m
      | simp
  have hEvalStep : ∀ (m : ℕ) (y : Fin d → ℝ), y ∈ Statlib.Imported.IntermediateMixed.unitCube d → 2 + (m + 1) ≤ 2 * S.card →
      ∀ (a : Fin d → ℝ) (V : Fin m → (Fin d → ℝ)),
      fderivWithin ℝ
          (fun z : Fin d → ℝ =>
            (iteratedFDerivWithin ℝ (m + 1) f (Statlib.Imported.IntermediateMixed.unitCube d) z) (Fin.cons a V))
          (Statlib.Imported.IntermediateMixed.unitCube d) y a
        = (iteratedFDerivWithin ℝ (m + 2) f (Statlib.Imported.IntermediateMixed.unitCube d) y) (Fin.cons a (Fin.cons a V)) := by
    intro m y hy hm a V
    have hUd : UniqueDiffOn ℝ (insert y (Statlib.Imported.IntermediateMixed.unitCube d)) := by
      rw [Set.insert_eq_of_mem hy]
      exact hUD
    have hlt : (↑(m + 1) : WithTop ℕ∞) < (((2 * S.card : ℕ) : ℕ∞) : WithTop ℕ∞) := by
      have h1 : m + 1 < 2 * S.card := by omega
      exact_mod_cast h1
    have hI : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ (m + 1) f (Statlib.Imported.IntermediateMixed.unitCube d))
        (Statlib.Imported.IntermediateMixed.unitCube d) y :=
      ContDiffWithinAt.differentiableWithinAt_iteratedFDerivWithin
        (hSmooth.contDiffWithinAt hy) hlt hUd
    have hc := hchainGen
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => (Fin d → ℝ)) ℝ (Fin.cons a V))
      (iteratedFDerivWithin ℝ (m + 1) f (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y hUD hy hI
    have hc' : fderivWithin ℝ
          (fun z : Fin d → ℝ => (iteratedFDerivWithin ℝ (m + 1) f (Statlib.Imported.IntermediateMixed.unitCube d) z) (Fin.cons a V))
          (Statlib.Imported.IntermediateMixed.unitCube d) y
        = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => (Fin d → ℝ)) ℝ
            (Fin.cons a V)).comp
          (fderivWithin ℝ (iteratedFDerivWithin ℝ (m + 1) f (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y) := by
      first
        | exact hc
        | simpa using hc
    rw [hc', ContinuousLinearMap.comp_apply, iteratedFDerivWithin_succ_apply_left]
    first
      | rfl
      | simp
  have hE2IFD : ∀ (n : ℕ) (g : (Fin d → ℝ) → ℝ) (k : Fin d) (y : Fin d → ℝ)
      (r : Fin n → (Fin d → ℝ)),
      ContDiffOn ℝ ((((n : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) →
      y ∈ Statlib.Imported.IntermediateMixed.unitCube d →
      (iteratedFDerivWithin ℝ n (E2 k g) (Statlib.Imported.IntermediateMixed.unitCube d) y) r
        = (((iteratedFDerivWithin ℝ n
              (fun y' : Fin d → ℝ =>
                fderivWithin ℝ (fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y')
              (Statlib.Imported.IntermediateMixed.unitCube d) y) r) (Pi.single k (1 : ℝ))) (Pi.single k (1 : ℝ)) := by
    intro n g k y r hg hy
    have hD2 : ContDiffOn ℝ (((n : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun y' : Fin d → ℝ =>
          fderivWithin ℝ (fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y') (Statlib.Imported.IntermediateMixed.unitCube d) := by
      have h1 : ContDiffOn ℝ ((((n : ℕ) : ℕ∞) : WithTop ℕ∞) + 1)
          (fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) :=
        hg.fderivWithin hUD (le_refl ((((n : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 + 1))
      exact h1.fderivWithin hUD (le_refl ((((n : ℕ) : ℕ∞) : WithTop ℕ∞) + 1))
    have hD2e : ContDiffOn ℝ (((n : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun y' : Fin d → ℝ =>
          (fderivWithin ℝ (fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y')
            (Pi.single k (1 : ℝ))) (Statlib.Imported.IntermediateMixed.unitCube d) := by
      intro y' hy'
      first
        | exact (hD2 y' hy').clm_apply contDiffWithinAt_const
        | fun_prop
    have h1 := iteratedFDerivWithin_clm_apply_const_apply (𝕜 := ℝ) hUD
      (c := fun y' : Fin d → ℝ =>
        fderivWithin ℝ (fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y') hD2
      (le_refl (((n : ℕ) : ℕ∞) : WithTop ℕ∞)) hy
      (u := Pi.single k (1 : ℝ)) (m := r)
    have h2 := iteratedFDerivWithin_clm_apply_const_apply (𝕜 := ℝ) hUD
      (c := fun y' : Fin d → ℝ =>
        (fderivWithin ℝ (fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y')
          (Pi.single k (1 : ℝ))) hD2e
      (le_refl (((n : ℕ) : ℕ∞) : WithTop ℕ∞)) hy
      (u := Pi.single k (1 : ℝ)) (m := r)
    rw [← h1, ← h2]

  have hPeelSnoc : ∀ (n : ℕ) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ), y ∈ Statlib.Imported.IntermediateMixed.unitCube d →
      ∀ (p : Fin n → (Fin d → ℝ)) (u v : Fin d → ℝ),
      (iteratedFDerivWithin ℝ (n + 1 + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) y)
          (Fin.snoc (Fin.snoc p u) v)
        = (((iteratedFDerivWithin ℝ n
              (fun y' : Fin d → ℝ =>
                fderivWithin ℝ (fun y'' : Fin d → ℝ => fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d) y'')
                  (Statlib.Imported.IntermediateMixed.unitCube d) y') (Statlib.Imported.IntermediateMixed.unitCube d) y) p) u) v := by
    intro n g y hy p u v
    have h := hRightPeel n g y hy (Fin.snoc (Fin.snoc p u) v)
    rw [h]
    first
      | simp
      | rfl
      | (rw [Fin.init_snoc, Fin.snoc_last]; simp)
  have hE2Sm : ∀ (n : ℕ) (g : (Fin d → ℝ) → ℝ) (k : Fin d),
      ContDiffOn ℝ ((((n : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) →
      ContDiffOn ℝ (((n : ℕ) : ℕ∞) : WithTop ℕ∞) (E2 k g) (Statlib.Imported.IntermediateMixed.unitCube d) := by
    intro n g k hg y hy
    have hD2 : ContDiffWithinAt ℝ (((n : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun y' : Fin d → ℝ =>
          fderivWithin ℝ (fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y') (Statlib.Imported.IntermediateMixed.unitCube d) y := by
      have h1 : ContDiffOn ℝ ((((n : ℕ) : ℕ∞) : WithTop ℕ∞) + 1)
          (fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) :=
        hg.fderivWithin hUD (le_refl ((((n : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 + 1))
      exact (h1.fderivWithin hUD (le_refl ((((n : ℕ) : ℕ∞) : WithTop ℕ∞) + 1))).contDiffWithinAt hy
    have hA : ContDiffWithinAt ℝ (((n : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun y' : Fin d → ℝ =>
          (fderivWithin ℝ (fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y')
            (Pi.single k (1 : ℝ))) (Statlib.Imported.IntermediateMixed.unitCube d) y := by
      first
        | exact hD2.clm_apply contDiffWithinAt_const
        | fun_prop
    have hB : ContDiffWithinAt ℝ (((n : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun y' : Fin d → ℝ =>
          ((fderivWithin ℝ (fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) y')
            (Pi.single k (1 : ℝ))) (Pi.single k (1 : ℝ))) (Statlib.Imported.IntermediateMixed.unitCube d) y := by
      first
        | exact hA.clm_apply contDiffWithinAt_const
        | fun_prop
    first
      | exact hB
      | simpa only [E2] using hB
  have hfoldApp : ∀ (l : List (Fin d)) (k : Fin d) (g : (Fin d → ℝ) → ℝ),
      (l ++ [k]).foldr E2 g = l.foldr E2 (E2 k g) := by
    intro l
    induction l with
    | nil =>
        intro k g
        first
          | rfl
          | simp
    | cons a t ih =>
        intro k g
        rw [List.cons_append]
        simp only [List.foldr_cons]
        rw [ih k g]
  have hflatApp : ∀ (l : List (Fin d)) (k : Fin d),
      (l ++ [k]).flatMap (fun k => [k, k]) = l.flatMap (fun k => [k, k]) ++ [k, k] := by
    intro l
    induction l with
    | nil =>
        intro k
        first
          | rfl
          | simp
    | cons a t ih =>
        intro k
        rw [List.cons_append]
        simp only [List.flatMap_cons]
        first
          | (rw [ih k, ← List.append_assoc])
          | (rw [ih k]; simp only [List.append_assoc]; try rfl)

  have hlenApp : ∀ (l : List (Fin d)) (k : Fin d),
      ((l ++ [k]).flatMap (fun k => [k, k])).length
        = (l.flatMap (fun k => [k, k])).length + 1 + 1 := by
    intro l k
    rw [hflatApp, List.length_append]
    first
      | simp
      | (simp only [List.length_cons, List.length_nil]; omega)

  have hmixedEq : ∀ y ∈ Statlib.Imported.IntermediateMixed.unitCube d,
      Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0) f y
        = (iteratedFDerivWithin ℝ (L.flatMap (fun k => [k, k])).length f (Statlib.Imported.IntermediateMixed.unitCube d) y)
            (fun i => Pi.single ((L.flatMap (fun k => [k, k])).get i) (1 : ℝ)) := by
    intro y _
    unfold Statlib.Imported.IntermediateMixed.mixedPartialWithin
    rw [hLmi]
  have hArity : ∀ (φ : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) (m m' : ℕ) (hm : m = m')
      (u : Fin m → (Fin d → ℝ)),
      (iteratedFDerivWithin ℝ m φ (Statlib.Imported.IntermediateMixed.unitCube d) y) u
        = (iteratedFDerivWithin ℝ m' φ (Statlib.Imported.IntermediateMixed.unitCube d) y) (fun i => u (Fin.cast hm.symm i)) := by
    intro φ y m m' hm u
    cases hm
    first
      | rfl
      | simp
  have hSnocPeel : ∀ (k : Fin d) (n : ℕ) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      y ∈ Statlib.Imported.IntermediateMixed.unitCube d →
      ContDiffOn ℝ ((((n : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) →
      ∀ (r : Fin n → (Fin d → ℝ)),
      (iteratedFDerivWithin ℝ n (E2 k g) (Statlib.Imported.IntermediateMixed.unitCube d) y) r
        = (iteratedFDerivWithin ℝ (n + 1 + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) y)
            (Fin.snoc (Fin.snoc r (Pi.single k (1 : ℝ))) (Pi.single k (1 : ℝ))) := by
    intro k n g y hy hg r
    rw [hE2IFD n g k y r hg hy]
    first
      | exact (hPeelSnoc n g y hy r (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ))).symm
      | simpa using (hPeelSnoc n g y hy r (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ))).symm
  have hSnocConst : ∀ (n : ℕ) (x : Fin d → ℝ),
      (Fin.snoc (fun _ : Fin n => x) x : Fin (n + 1) → (Fin d → ℝ)) = fun _ => x := by
    intro n x
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
  have hSnocCons : ∀ (n : ℕ) (a' : Fin d → ℝ) (q : Fin n → (Fin d → ℝ)) (b : Fin d → ℝ),
      (Fin.snoc (Fin.cons a' q) b : Fin (n + 1 + 1) → (Fin d → ℝ))
        = Fin.cons a' (Fin.snoc q b) := by
    intro n a' q b
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      rw [show (Fin.last (n + 1) : Fin (n + 1 + 1)) = (Fin.last n).succ from Fin.ext rfl]
      rw [Fin.cons_succ, Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      refine Fin.cases ?_ (fun j' => ?_) j
      · rw [show ((0 : Fin (n + 1)).castSucc : Fin (n + 1 + 1)) = 0 from Fin.ext rfl]
        rw [Fin.cons_zero, Fin.cons_zero]
      · rw [show ((j'.succ).castSucc : Fin (n + 1 + 1)) = (j'.castSucc).succ from Fin.ext rfl]
        rw [Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]
  have hSnocCons2 : ∀ (n : ℕ) (a' b' c : Fin d → ℝ) (q : Fin n → (Fin d → ℝ)),
      (Fin.snoc (Fin.snoc (Fin.cons a' (Fin.cons b' q)) c) c
        : Fin (n + 1 + 1 + 1 + 1) → (Fin d → ℝ))
        = Fin.cons a' (Fin.cons b' (Fin.snoc (Fin.snoc q c) c)) := by
    intro n a' b' c q
    rw [hSnocCons (n + 1) a' (Fin.cons b' q) c]
    rw [hSnocCons n b' q c]
    rw [hSnocCons (n + 1 + 1) a' (Fin.cons b' (Fin.snoc q c)) c]
    rw [hSnocCons (n + 1) b' (Fin.snoc q c) c]
  have hCompCons2 : ∀ (n m : ℕ) (h : m = n) (hh : m + 1 + 1 = n + 1 + 1)
      (a' b' : Fin d → ℝ) (q : Fin n → (Fin d → ℝ)),
      ((Fin.cons a' (Fin.cons b' q) : Fin (n + 1 + 1) → (Fin d → ℝ)) ∘ Fin.cast hh)
        = Fin.cons a' (Fin.cons b' (q ∘ Fin.cast h)) := by
    intro n m h hh a' b' q
    funext i
    refine Fin.cases ?_ (fun i₁ => ?_) i
    · rw [Function.comp_apply]
      rw [show Fin.cast hh (0 : Fin (m + 1 + 1)) = (0 : Fin (n + 1 + 1)) from Fin.ext rfl]
      rw [Fin.cons_zero, Fin.cons_zero]
    · refine Fin.cases ?_ (fun i₂ => ?_) i₁
      · rw [Function.comp_apply]
        rw [show Fin.cast hh ((0 : Fin (m + 1)).succ : Fin (m + 1 + 1))
          = ((0 : Fin (n + 1)).succ : Fin (n + 1 + 1)) from Fin.ext rfl]
        rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_zero, Fin.cons_zero]
      · rw [Function.comp_apply]
        rw [show Fin.cast hh ((i₂.succ).succ : Fin (m + 1 + 1))
          = ((Fin.cast h i₂).succ).succ from Fin.ext rfl]
        rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Function.comp_apply]
  have hTFun : ∀ (l : List (Fin d)) (k : Fin d)
      (P : Fin ((l.flatMap (fun k => [k, k])).length) → (Fin d → ℝ)),
      P = (fun j => (Pi.single ((l.flatMap (fun k => [k, k])).get j) (1 : ℝ) : Fin d → ℝ)) →
      ((Fin.snoc (Fin.snoc P (Pi.single k (1 : ℝ) : Fin d → ℝ))
          (Pi.single k (1 : ℝ) : Fin d → ℝ)
          : Fin ((l.flatMap (fun k => [k, k])).length + 1 + 1) → (Fin d → ℝ)))
        = (fun i => (Pi.single (((l ++ [k]).flatMap (fun k => [k, k])).get
            (Fin.cast (hlenApp l k).symm i)) (1 : ℝ) : Fin d → ℝ)) := by
    intro l
    induction l with
    | nil =>
        intro k P hP
        have hP0 : P = (fun _ : Fin 0 => (Pi.single k (1 : ℝ) : Fin d → ℝ)) := by
          rw [hP]
          funext j
          exact absurd j.isLt (Nat.not_lt_zero j.val)
        rw [hP0]
        rw [Fin.snoc_zero (fun _ : Fin 0 => (Pi.single k (1 : ℝ) : Fin d → ℝ))
          (Pi.single k (1 : ℝ))]
        rw [hSnocConst 1 (Pi.single k (1 : ℝ) : Fin d → ℝ)]
        funext i
        have hgi : ((([] : List (Fin d)) ++ [k]).flatMap (fun k => [k, k])).get
            (Fin.cast (hlenApp [] k).symm i) = k := by
          refine Fin.cases ?_ (fun i₁ => ?_) i
          · rfl
          · refine Fin.cases ?_ (fun i₂ => ?_) i₁
            · rfl
            · exact absurd i₂.isLt (Nat.not_lt_zero _)
        rw [hgi]
    | cons a t ih =>
        intro k P hP
        have hP2 : P = (fun j : Fin (List.length (t.flatMap (fun k => [k, k])) + 1 + 1) =>
            (Pi.single ((a :: a :: List.flatMap (fun k => [k, k]) t).get j) (1 : ℝ) : Fin d → ℝ)) := hP
        rw [hP2, hTupFun (t.flatMap (fun k => [k, k])) a]
        rw [hSnocCons2 (List.length (t.flatMap (fun k => [k, k]))) (Pi.single a (1 : ℝ))
          (Pi.single a (1 : ℝ)) (Pi.single k (1 : ℝ))
          (fun j => (Pi.single ((t.flatMap (fun k => [k, k])).get j) (1 : ℝ) : Fin d → ℝ))]
        rw [ih k (fun j => (Pi.single ((t.flatMap (fun k => [k, k])).get j) (1 : ℝ) : Fin d → ℝ))
          rfl]
        have hR : (fun i : Fin (((a :: t).flatMap (fun k => [k, k])).length + 1 + 1) =>
              (Pi.single ((((a :: t) ++ [k]).flatMap (fun k => [k, k])).get
                (Fin.cast (hlenApp (a :: t) k).symm i)) (1 : ℝ) : Fin d → ℝ))
            = Fin.cons (Pi.single a (1 : ℝ)) (Fin.cons (Pi.single a (1 : ℝ))
                (fun i : Fin ((t.flatMap (fun k => [k, k])).length + 1 + 1) =>
                  (Pi.single (((t ++ [k]).flatMap (fun k => [k, k])).get
                    (Fin.cast (hlenApp t k).symm i)) (1 : ℝ) : Fin d → ℝ))) := by
          have h1 : (fun i : Fin (((a :: t).flatMap (fun k => [k, k])).length + 1 + 1) =>
                (Pi.single ((((a :: t) ++ [k]).flatMap (fun k => [k, k])).get
                  (Fin.cast (hlenApp (a :: t) k).symm i)) (1 : ℝ) : Fin d → ℝ))
              = ((fun j : Fin (List.length (((t ++ [k]).flatMap (fun k => [k, k]))) + 1 + 1) =>
                  (Pi.single ((a :: a :: ((t ++ [k]).flatMap (fun k => [k, k]))).get j)
                    (1 : ℝ) : Fin d → ℝ))
                  ∘ Fin.cast (hlenApp (a :: t) k).symm) := rfl
          rw [h1, hTupFun (((t ++ [k]).flatMap (fun k => [k, k]))) a]
          rw [hCompCons2 (List.length (((t ++ [k]).flatMap (fun k => [k, k]))))
            (List.length (((a :: t).flatMap (fun k => [k, k]))))
            (hlenApp t k).symm (hlenApp (a :: t) k).symm (Pi.single a (1 : ℝ)) (Pi.single a (1 : ℝ))
            (fun j => (Pi.single (((t ++ [k]).flatMap (fun k => [k, k])).get j) (1 : ℝ)
              : Fin d → ℝ))]
          rfl
        rw [hR]
  have hTupleSnoc : ∀ (l : List (Fin d)) (k : Fin d)
      (P : Fin ((l.flatMap (fun k => [k, k])).length) → (Fin d → ℝ)),
      P = (fun j => (Pi.single ((l.flatMap (fun k => [k, k])).get j) (1 : ℝ) : Fin d → ℝ)) →
      ∀ (i : Fin ((l.flatMap (fun k => [k, k])).length + 1 + 1)),
      ((Fin.snoc (Fin.snoc P (Pi.single k (1 : ℝ) : Fin d → ℝ))
          (Pi.single k (1 : ℝ) : Fin d → ℝ)
          : Fin ((l.flatMap (fun k => [k, k])).length + 1 + 1) → (Fin d → ℝ))) i
        = (Pi.single (((l ++ [k]).flatMap (fun k => [k, k])).get
            (Fin.cast (hlenApp l k).symm i)) (1 : ℝ) : Fin d → ℝ) := by
    intro l k P hP i
    rw [hTFun l k P hP]
  have hTowerGen : ∀ (r : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
      ContDiffOn ℝ (((((r.reverse.flatMap (fun k => [k, k])).length : ℕ) : ℕ∞) : WithTop ℕ∞)) g
        (Statlib.Imported.IntermediateMixed.unitCube d) →
      ∀ y ∈ Statlib.Imported.IntermediateMixed.unitCube d,
      (r.reverse.foldr E2 g) y
        = (iteratedFDerivWithin ℝ ((r.reverse.flatMap (fun k => [k, k])).length) g
            (Statlib.Imported.IntermediateMixed.unitCube d) y)
          (fun i => (Pi.single ((r.reverse.flatMap (fun k => [k, k])).get i) (1 : ℝ) : Fin d → ℝ)) := by
    intro r
    induction r with
    | nil =>
        intro g _ y _
        have h := iteratedFDerivWithin_zero_apply (𝕜 := ℝ) (f := g) (s := Statlib.Imported.IntermediateMixed.unitCube d) (x := y)
          (fun i => (Pi.single (((([] : List (Fin d)).flatMap (fun k => [k, k])).get i))
            (1 : ℝ) : Fin d → ℝ))
        exact h.symm
    | cons a r' ih =>
        intro g hg y hy
        rw [List.reverse_cons]
        rw [hfoldApp r'.reverse a g]
        have hlen := hlenApp r'.reverse a
        have hNcast : ((((r'.reverse.flatMap (fun k => [k, k])).length + 1 + 1 : ℕ) : ℕ∞)
            : WithTop ℕ∞)
            = ((((r'.reverse.flatMap (fun k => [k, k])).length : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 + 1 := by
          push_cast
          try rfl
        have hg' : ContDiffOn ℝ
            (((((r'.reverse.flatMap (fun k => [k, k])).length : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 + 1)
            g (Statlib.Imported.IntermediateMixed.unitCube d) := by
          rw [List.reverse_cons] at hg
          rw [← hNcast, ← hlen]
          exact hg
        have hE2sm : ContDiffOn ℝ
            ((((r'.reverse.flatMap (fun k => [k, k])).length : ℕ) : ℕ∞) : WithTop ℕ∞)
            (E2 a g) (Statlib.Imported.IntermediateMixed.unitCube d) :=
          hE2Sm ((r'.reverse.flatMap (fun k => [k, k])).length) g a hg'
        rw [ih (E2 a g) hE2sm y hy]
        rw [hSnocPeel a ((r'.reverse.flatMap (fun k => [k, k])).length) g y hy hg'
          (fun j => (Pi.single ((r'.reverse.flatMap (fun k => [k, k])).get j) (1 : ℝ)
            : Fin d → ℝ))]
        rw [hArity g y ((r'.reverse ++ [a]).flatMap (fun k => [k, k])).length
          ((r'.reverse.flatMap (fun k => [k, k])).length + 1 + 1) hlen
          (fun i => (Pi.single (((r'.reverse ++ [a]).flatMap (fun k => [k, k])).get i)
            (1 : ℝ) : Fin d → ℝ))]
        congr 1
        funext i
        exact hTupleSnoc r'.reverse a
          (fun j => (Pi.single ((r'.reverse.flatMap (fun k => [k, k])).get j) (1 : ℝ) : Fin d → ℝ))
          rfl i
  have hTowerT : ∀ y ∈ Statlib.Imported.IntermediateMixed.unitCube d, PsiOf L y =
      (iteratedFDerivWithin ℝ (L.flatMap (fun k => [k, k])).length f (Statlib.Imported.IntermediateMixed.unitCube d) y)
        (fun i => Pi.single ((L.flatMap (fun k => [k, k])).get i) (1 : ℝ)) := by
    intro y hy
    have hsm : ContDiffOn ℝ
        (((((L.reverse).reverse.flatMap (fun k => [k, k])).length : ℕ) : ℕ∞) : WithTop ℕ∞) f
        (Statlib.Imported.IntermediateMixed.unitCube d) := by
      have h : ((L.reverse).reverse.flatMap (fun k => [k, k])).length = 2 * S.card := by
        rw [List.reverse_reverse, hflatLen, hLlength]
      rw [h]
      exact hSmooth
    have h := hTowerGen L.reverse f hsm y hy
    rw [show (L.reverse).reverse = L from List.reverse_reverse L] at h
    exact h
  have hTower : ∀ y ∈ Statlib.Imported.IntermediateMixed.unitCube d, PsiOf L y =
      Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0) f y := by
    intro y hy
    rw [hmixedEq y hy]
    exact hTowerT y hy
  have hkeyPsi : ∀ y ∈ Statlib.Imported.IntermediateMixed.unitCube d,
      (∀ k ∈ S, |y k - x k| ≤ |h k| / 2) → (∀ k ∉ S, y k = x k) →
      |Statlib.Imported.IntermediateMixed.iterHolderDelta h Jl (PsiOf L) y| ≤ M := by
    intro y hy hb1 hb3
    have hcube : ∀ w : Fin d → ℝ, (∀ j ∈ Jl, |w j| ≤ |h j| / 2) →
        (∀ j : Fin d, j ∉ Jl → w j = 0) → y + w ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
      intro w hw hw0
      have hw1 : ∀ k ∈ S ∪ J, |((y - x) + w) k| ≤ |h k| / 2 := by
        intro k hk
        rw [Pi.add_apply, Pi.sub_apply]
        rcases Finset.mem_union.mp hk with hkS | hkJ
        · have hkn : k ∉ Jl := fun h => Finset.disjoint_left.mp hSJ hkS (hJsub k h)
          rw [hw0 k hkn, add_zero]
          exact hb1 k hkS
        · have hkNotS : k ∉ S := fun h => Finset.disjoint_left.mp hSJ h hkJ
          have hx : y k = x k := hb3 k hkNotS
          have hkn : k ∈ Jl := by
            have h5 : k ∈ Jl.toFinset := by rw [hJltoFinset]; exact hkJ
            exact List.mem_toFinset.mp h5
          rw [hx, sub_self, zero_add]
          exact hw k hkn
      have hw2 : ∀ k : Fin d, k ∉ S ∪ J → ((y - x) + w) k = 0 := by
        intro k hk
        have hkNotS : k ∉ S := fun h => hk (Finset.mem_union.mpr (Or.inl h))
        have hkNotJ : k ∉ J := fun h => hk (Finset.mem_union.mpr (Or.inr h))
        have hkn : k ∉ Jl := fun h => hkNotJ (hJsub k h)
        rw [Pi.add_apply, Pi.sub_apply, hb3 k hkNotS, sub_self, zero_add, hw0 k hkn]
      have hbox' := hbox ((y - x) + w) hw1 hw2
      have e : x + ((y - x) + w) = y + w := by abel
      rwa [e] at hbox'
    have hcongr : Statlib.Imported.IntermediateMixed.iterHolderDelta h Jl (PsiOf L) y
        = Statlib.Imported.IntermediateMixed.iterHolderDelta h Jl
            (fun z : Fin d → ℝ =>
              Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0) f z) y :=
      hstencil_congr Jl hJlnodup y hcube (PsiOf L)
        (fun z : Fin d → ℝ =>
          Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0) f z)
        (fun w hw hw0 => by
          have hcw := hcube w hw hw0
          show PsiOf L (y + w)
            = Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0) f (y + w)
          rw [hTower _ hcw])
    rw [hcongr, ← hJperm]
    exact hkey y hb1 hb3
  have happ_nd : ∀ (l₁ l₂ : List (Fin d)), l₁.Nodup → l₂.Nodup →
      (∀ j ∈ l₁, j ∉ l₂) → (l₁ ++ l₂).Nodup := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ _ h2 _
        simpa using h2
    | cons a t ih =>
        intro l₂ h1 h2 hd
        have hat : a ∉ t := (List.nodup_cons.mp h1).1
        have ht : t.Nodup := (List.nodup_cons.mp h1).2
        rw [List.cons_append]
        refine List.nodup_cons.mpr
          ⟨?_, ih l₂ ht h2 (fun j hj => hd j (List.mem_cons.mpr (Or.inr hj)))⟩
        intro hmem
        rcases List.mem_append.mp hmem with h3 | h3
        · exact hat h3
        · exact hd a (List.mem_cons.mpr (Or.inl rfl)) h3
  have hnodup_rev : ∀ (l : List (Fin d)), l.Nodup → l.reverse.Nodup := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
        intro hnd
        have hat : a ∉ t := (List.nodup_cons.mp hnd).1
        have ht : t.Nodup := (List.nodup_cons.mp hnd).2
        rw [List.reverse_cons]
        refine happ_nd t.reverse [a] (ih ht) (by simp) ?_
        intro j hj hjm
        exact hat (List.mem_reverse.mp ((List.mem_singleton.mp hjm) ▸ hj))
  have hmain : ∀ (rest : List (Fin d)), (∀ (pre : List (Fin d)), L.reverse = pre ++ rest →
      pre.Nodup → (∀ j ∈ pre, j ∈ S) → rest.Nodup → (∀ j ∈ rest, j ∈ S) →
      (∀ j ∈ rest, j ∉ pre) →
      ∀ y ∈ Statlib.Imported.IntermediateMixed.unitCube d,
      (∀ j ∈ S, j ∉ rest.toFinset → |y j - x j| ≤ |h j| / 2) →
      (∀ j ∈ rest.toFinset, y j = x j) →
      (∀ j ∉ S, y j = x j) →
      |Statlib.Imported.IntermediateMixed.iterHolderDelta h (rest ++ Jl) (PsiOf pre.reverse) y|
        ≤ (∏ j ∈ rest.toFinset, |h j| ^ 2 / 8) * M) := by
    intro rest
    induction rest with
    | nil =>
        intro pre hsplit hprend hpresub _ _ _ y hy hb1 hb2 hb3
        have hprerev : pre.reverse = L := by
          have hpre : pre = L.reverse := by rw [hsplit]; simp
          rw [hpre, List.reverse_reverse]
        rw [hprerev]
        have hprod0 : (∏ j ∈ ([] : List (Fin d)).toFinset, |h j| ^ 2 / 8) = 1 := by simp
        rw [hprod0, one_mul]
        exact hkeyPsi y hy (fun j hj => hb1 j hj (by simp)) hb3
    | cons k rest' ih =>
        intro pre hsplit hprend hpresub hrestnd hrestsub hdisj y hy hb1 hb2 hb3
        have hkS : k ∈ S := hrestsub k (List.mem_cons.mpr (Or.inl rfl))
        have hknp : k ∉ pre := hdisj k (List.mem_cons.mpr (Or.inl rfl))
        have hknr : k ∉ rest' := (List.nodup_cons.mp hrestnd).1
        have hrest'nd : rest'.Nodup := (List.nodup_cons.mp hrestnd).2
        have hrest'sub : ∀ j ∈ rest', j ∈ S :=
          fun j hj => hrestsub j (List.mem_cons.mpr (Or.inr hj))
        have hyk : y k = x k :=
          hb2 k (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl rfl)))
        have hpre'e : L.reverse = (pre ++ [k]) ++ rest' := by
          rw [hsplit, List.append_assoc, List.singleton_append]
        have hpre'nd : (pre ++ [k]).Nodup :=
          happ_nd pre [k] hprend (by simp)
            (fun j hj hjm => hknp ((List.mem_singleton.mp hjm) ▸ hj))
        have hpre'sub : ∀ j ∈ pre ++ [k], j ∈ S := by
          intro j hj
          rcases List.mem_append.mp hj with h4 | h4
          · exact hpresub j h4
          · rw [List.mem_singleton.mp h4]; exact hkS
        have hpre'disj : ∀ j ∈ rest', j ∉ pre ++ [k] := by
          intro j hj hmem
          have hjk : j ≠ k := fun h => hknr (h ▸ hj)
          rcases List.mem_append.mp hmem with h4 | h4
          · exact hdisj j (List.mem_cons.mpr (Or.inr hj)) h4
          · exact hjk (List.mem_singleton.mp h4)
        have hlt : pre.reverse.length < S.card := by
          rw [List.length_reverse]
          have hlen : pre.length + (k :: rest').length = S.card := by
            have h1 : pre.length + (k :: rest').length = L.reverse.length := by
              rw [← List.length_append, ← hsplit]
            rw [h1, List.length_reverse, hLlength]
          have h2 : (k :: rest').length = rest'.length + 1 := rfl
          omega
        have hPhi : ContDiffOn ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) (PsiOf pre.reverse)
            (Statlib.Imported.IntermediateMixed.unitCube d) :=
          hPsiSm2 pre.reverse (hnodup_rev pre hprend)
            (fun j hj => hpresub j (List.mem_reverse.mp hj)) hlt
        have hSU : ∀ j ∈ rest' ++ Jl, j ∈ S ∪ J := by
          intro j hj
          rcases List.mem_append.mp hj with h4 | h4
          · exact Finset.mem_union.mpr (Or.inl (hrest'sub j h4))
          · exact Finset.mem_union.mpr (Or.inr (hJsub j h4))
        have hJlmem : ∀ j ∈ J, j ∈ (rest' ++ Jl).toFinset := by
          intro j hj
          have h4 : j ∈ Jl := by
            have h5 : j ∈ Jl.toFinset := by rw [hJltoFinset]; exact hj
            exact List.mem_toFinset.mp h5
          exact List.mem_toFinset.mpr (List.mem_append.mpr (Or.inr h4))
        have hyl : ∀ j : Fin d, j ∈ (rest' ++ Jl).toFinset → y j = x j := by
          intro j hj
          rcases List.mem_append.mp (List.mem_toFinset.mp hj) with h4 | h4
          · exact hb2 j (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inr h4)))
          · have h5 : j ∈ J := by rw [← hJltoFinset]; exact List.mem_toFinset.mpr h4
            exact hb3 j (fun h6 => Finset.disjoint_left.mp hSJ h6 h5)
        have hP : ∀ j ∈ S, j ∉ (rest' ++ Jl).toFinset → |y j - x j| ≤ |h j| / 2 := by
          intro j hjS hjnot
          by_cases hjk : j = k
          · rw [hjk, hyk, sub_self, abs_zero]
            positivity
          · refine hb1 j hjS ?_
            intro h4
            rw [List.toFinset_cons] at h4
            rcases Finset.mem_insert.mp h4 with h5 | h5
            · exact hjk h5
            · exact hjnot (List.mem_toFinset.mpr (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp h5))))
        have hk : k ∉ rest' ++ Jl := by
          intro hmem
          rcases List.mem_append.mp hmem with h4 | h4
          · exact hknr h4
          · exact Finset.disjoint_left.mp hSJ hkS (hJsub k h4)
        have hst : ∀ σ ∈ Set.Icc (-(|h k| / 2)) (|h k| / 2), ∀ v : Fin d → ℝ,
            (∀ j ∈ rest' ++ Jl, |v j| ≤ |h j| / 2) →
            (∀ j : Fin d, j ∉ rest' ++ Jl → v j = 0) →
            (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + v ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
          intro σ hσ v hv hv0
          exact hgood_stencil (rest' ++ Jl) k y hkS hk hSU hJlmem hyk hyl hb3 hP σ hσ v hv hv0
        have hl : (rest' ++ Jl).Nodup :=
          happ_nd rest' Jl hrest'nd hJlnodup
            (fun j hj hjm => Finset.disjoint_left.mp hSJ (hrest'sub j hj) (hJsub j hjm))
        have hgood : ∀ σ ∈ Set.Ioo (-(|h k| / 2)) (|h k| / 2),
            0 < (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k ∧
            (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k < 1 ∧
            (∀ v : Fin d → ℝ, (∀ j ∈ rest' ++ Jl, |v j| ≤ |h j| / 2) →
              (∀ j : Fin d, j ∉ rest' ++ Jl → v j = 0) →
              (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + v ∈ Statlib.Imported.IntermediateMixed.unitCube d) := by
          intro σ hσ
          have hs := hgood_strict k y hkS hyk σ hσ
          exact ⟨hs.1, hs.2, fun v hv hv0 => hst σ ⟨le_of_lt hσ.1, le_of_lt hσ.2⟩ v hv hv0⟩
        have hsingle : ∀ (c : ℝ) (j : Fin d),
            (c • (Pi.single k (1 : ℝ) : Fin d → ℝ)) j = if j = k then c else 0 := by
          intro c j
          by_cases hjk : j = k
          · rw [hjk, if_pos rfl]
            simp
          · rw [if_neg hjk]
            simp [hjk]
        have hC : ∀ σ ∈ Set.Ioo (-(|h k| / 2)) (|h k| / 2),
            |Statlib.Imported.IntermediateMixed.iterHolderDelta h (rest' ++ Jl)
              (fun y' : Fin d → ℝ => (iteratedFDerivWithin ℝ 2 (PsiOf pre.reverse) (Statlib.Imported.IntermediateMixed.unitCube d) y')
                (fun _ : Fin 2 => Pi.single k (1 : ℝ)))
              (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))|
              ≤ (∏ j ∈ rest'.toFinset, |h j| ^ 2 / 8) * M := by
          intro σ hσ
          have hb1' : ∀ j ∈ S, j ∉ rest'.toFinset →
              |(y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) j - x j| ≤ |h j| / 2 := by
            intro j hjS hjnot
            by_cases hjk : j = k
            · rw [hjk, hcoord y σ k, hyk, add_sub_cancel_left]
              exact abs_le.mpr ⟨le_of_lt hσ.1, le_of_lt hσ.2⟩
            · have hjnot' : j ∉ (k :: rest').toFinset := by
                intro h4
                rw [List.toFinset_cons] at h4
                rcases Finset.mem_insert.mp h4 with h5 | h5
                · exact hjk h5
                · exact hjnot h5
              rw [Pi.add_apply, hsingle σ j, if_neg hjk, add_zero]
              exact hb1 j hjS hjnot'
          have hb2' : ∀ j ∈ rest'.toFinset,
              (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) j = x j := by
            intro j hj
            have hjnr : j ∈ rest' := List.mem_toFinset.mp hj
            have hjk : j ≠ k := fun h => hknr (h ▸ hjnr)
            rw [Pi.add_apply, hsingle σ j, if_neg hjk, add_zero]
            exact hb2 j (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inr hjnr)))
          have hb3' : ∀ j : Fin d, j ∉ S →
              (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) j = x j := by
            intro j hj
            have hjk : j ≠ k := fun h => hj (h ▸ hkS)
            rw [Pi.add_apply, hsingle σ j, if_neg hjk, add_zero]
            exact hb3 j hj
          have hz1 : y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
            have h0 := hst σ ⟨le_of_lt hσ.1, le_of_lt hσ.2⟩ 0
              (fun j _ => by
                have hpos : (0 : ℝ) ≤ |h j| / 2 := by positivity
                simpa using hpos)
              (fun j _ => rfl)
            simpa using h0
          have hpt : ∀ w : Fin d → ℝ, (∀ j ∈ rest' ++ Jl, |w j| ≤ |h j| / 2) →
              (∀ j : Fin d, j ∉ rest' ++ Jl → w j = 0) →
              (iteratedFDerivWithin ℝ 2 (PsiOf pre.reverse) (Statlib.Imported.IntermediateMixed.unitCube d)
                  ((y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + w))
                (fun _ : Fin 2 => Pi.single k (1 : ℝ))
              = (PsiOf ((pre ++ [k]).reverse)) ((y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + w) := by
            intro w hw hw0
            have hzc : (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + w ∈ Statlib.Imported.IntermediateMixed.unitCube d :=
              hst σ ⟨le_of_lt hσ.1, le_of_lt hσ.2⟩ w hw hw0
            have hr : (pre ++ [k]).reverse = k :: pre.reverse := by
              rw [List.reverse_append]
              rfl
            rw [hPsiStep pre.reverse k _ hzc, hr]
          have hsc := hstencil_congr (rest' ++ Jl) hl
            (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
            (fun v hv hv0 => hst σ ⟨le_of_lt hσ.1, le_of_lt hσ.2⟩ v hv hv0)
            (fun y' : Fin d → ℝ => (iteratedFDerivWithin ℝ 2 (PsiOf pre.reverse) (Statlib.Imported.IntermediateMixed.unitCube d) y')
              (fun _ : Fin 2 => Pi.single k (1 : ℝ)))
            (PsiOf ((pre ++ [k]).reverse)) hpt
          rw [hsc]
          exact ih (pre ++ [k]) hpre'e hpre'nd hpre'sub hrest'nd hrest'sub hpre'disj
            (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) hz1 hb1' hb2' hb3'
        have hPhiC : ContinuousOn (PsiOf pre.reverse) (Statlib.Imported.IntermediateMixed.unitCube d) := by
          first
            | exact hPhi.continuousOn
            | exact hPhi.continuousOn (by norm_num)
        have hcont : ContinuousOn
            (fun σ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h (rest' ++ Jl) (PsiOf pre.reverse)
              (y + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
            (Set.Icc (-(|h k| / 2)) (|h k| / 2)) :=
          hcont_delta (rest' ++ Jl) (PsiOf pre.reverse) k (|h k| / 2) y hl hPhiC hst
        have hgain := gain (PsiOf pre.reverse) (rest' ++ Jl) k y
          ((∏ j ∈ rest'.toFinset, |h j| ^ 2 / 8) * M) hPhi hl hk hgood hC hcont
        have hprod : (|h k| ^ 2 / 8) * ((∏ j ∈ rest'.toFinset, |h j| ^ 2 / 8) * M)
            = (∏ j ∈ (k :: rest').toFinset, |h j| ^ 2 / 8) * M := by
          rw [List.toFinset_cons, Finset.prod_insert (by simpa using hknr)]
          ring
        rw [← hprod]
        exact hgain
  have hfin : |Statlib.Imported.IntermediateMixed.iterHolderDelta h (L.reverse ++ Jl) (PsiOf ([] : List (Fin d)).reverse) x|
      ≤ (∏ j ∈ (L.reverse).toFinset, |h j| ^ 2 / 8) * M :=
    hmain L.reverse [] (by simp) (by simp) (by intro j hj; simp at hj)
      (hnodup_rev L hLnodup) (fun j hj => hLsub j (List.mem_reverse.mp hj))
      (fun j _ hmem => by simp at hmem) x hx_mem
      (fun j _ _ => by rw [sub_self, abs_zero]; positivity)
      (fun j _ => rfl) (fun j _ => rfl)
  have e1 : Statlib.Imported.IntermediateMixed.iterHolderDelta h S.toList (Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList f)
      = Statlib.Imported.IntermediateMixed.iterHolderDelta h L (Statlib.Imported.IntermediateMixed.iterHolderDelta h Jl f) := by rw [hperm, hJperm]
  have e2 : Statlib.Imported.IntermediateMixed.iterHolderDelta h L (Statlib.Imported.IntermediateMixed.iterHolderDelta h Jl f)
      = Statlib.Imported.IntermediateMixed.iterHolderDelta h (L.reverse ++ Jl) f := by
    rw [hiter_app]
    exact (hrev L (Statlib.Imported.IntermediateMixed.iterHolderDelta h Jl f)).symm
  have e3 : (∏ k ∈ S, (h k) ^ 2 / 8) = (∏ j ∈ (L.reverse).toFinset, |h j| ^ 2 / 8) := by
    rw [List.toFinset_reverse, hLtoFinset]
    exact Finset.prod_congr rfl (fun k _ => (hsq k).symm)
  have hfin2 : |Statlib.Imported.IntermediateMixed.iterHolderDelta h (L.reverse ++ Jl) f x|
      ≤ (∏ j ∈ (L.reverse).toFinset, |h j| ^ 2 / 8) * M := by
    have h := hfin
    rwa [show (PsiOf ([] : List (Fin d)).reverse) = f from rfl] at h
  rw [e1, e2, e3]
  exact hfin2
  /- @proof-region region.target-node.session.cfc9ea66a430eaca end -/

end Statlib.Imported
end

