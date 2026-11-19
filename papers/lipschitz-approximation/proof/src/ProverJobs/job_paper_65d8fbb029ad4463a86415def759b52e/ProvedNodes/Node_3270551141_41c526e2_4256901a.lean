import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3141509997_088e460d_91657f44

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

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
theorem statopia_math_node_3270551141_41c526e2 : ∀ (d : ℕ) (sigma : Equiv.Perm (Fin d))
    (s C : ℝ) (f : (Fin d → ℝ) → ℝ) (hf : f ∈ HolderClass d s C)
    (gamma : Fin d → ℕ) (hgamma : midxNorm gamma ≤ Nat.ceil s - 1)
    (z : Fin d → ℝ) (hz : z ∈ unitCube d),
    partialDeriv (fun y : Fin d → ℝ => f (fun i => y (sigma i))) gamma z =
      partialDeriv f (fun i => gamma (sigma i)) (fun i => z (sigma i)) := by
  /- @proof-region region.target-node.session.5543e322f5b12b8b begin -/
  rintro d sigma s C f hf gamma hgamma z hz
  have iter_append : ∀ (l₁ l₂ : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
      iterDirDeriv (l₁ ++ l₂) g = iterDirDeriv l₂ (iterDirDeriv l₁ g) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ g
      rfl
    | cons a l ih =>
      intro l₂ g
      exact ih l₂ (dirDeriv a g)
  have iter_congr : ∀ (L : List (Fin d)) (g h : (Fin d → ℝ) → ℝ),
      (∀ x ∈ unitCube d, g x = h x) → ∀ (w : Fin d → ℝ), w ∈ unitCube d →
      iterDirDeriv L g w = iterDirDeriv L h w := by
    intro L
    induction L with
    | nil =>
      intro g h hgh w hw
      exact hgh w hw
    | cons a l ih =>
      intro g h hgh w hw
      refine ih (dirDeriv a g) (dirDeriv a h) ?_ w hw
      intro x hx
      have h1 : fderivWithin ℝ g (unitCube d) x = fderivWithin ℝ h (unitCube d) x :=
        fderivWithin_congr' (s := unitCube d) (fun y hy => hgh y hy) hx
      simp only [dirDeriv, h1]
  have ofFn_sum_eq : ∀ (n : ℕ) (g : Fin n → ℕ), (List.ofFn g).sum = ∑ i, g i := by
    intro n
    induction n with
    | zero =>
      intro g
      simp
    | succ m ih =>
      intro g
      rw [List.ofFn_succ', Fin.sum_univ_castSucc]
      simp [ih]
  have flatMap_count : ∀ (l : List (Fin d)) (c : Fin d → ℕ) (j : Fin d),
      (l.flatMap (fun i => List.replicate (c i) i)).count j
        = (l.map (fun i => if i = j then c i else 0)).sum := by
    intro l
    induction l with
    | nil =>
      intro c j
      simp
    | cons a t ih =>
      intro c j
      simp [ih, List.count_replicate]
  have sum_ite_single : ∀ (c : Fin d → ℕ) (j : Fin d),
      (∑ i : Fin d, (if i = j then c i else 0)) = c j := by
    intro c j
    first
      | rw [Finset.sum_ite_eq']
        simp
      | rw [Finset.sum_ite_eq]
        simp
      | simp [Finset.sum_ite_eq']
  have count_midxDirs : ∀ (w : Fin d → ℕ) (j : Fin d), (midxDirs w).count j = w j := by
    intro w j
    rw [midxDirs, flatMap_count, List.map_ofFn, ofFn_sum_eq d]
    simpa using sum_ite_single w j
  have len_midxDirs : ∀ (w : Fin d → ℕ), (midxDirs w).length = midxNorm w := by
    intro w
    simp only [midxDirs, midxNorm]
    rw [← ofFn_sum_eq d (fun j : Fin d => w j)]
    simp
    first
      | rfl
      | simp [Function.comp_apply, Function.comp_def]
  let A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (sigma i))
  have A_apply : ∀ (y : Fin d → ℝ) (i : Fin d), A y i = y (sigma i) := by
    intro y i
    simp [A]
  have A_dirVec : ∀ j : Fin d, A (dirVec j) = dirVec (sigma.symm j) := by
    intro j
    funext i
    by_cases h : i = sigma.symm j
    · have h2 : sigma i = j := by rw [h, Equiv.apply_symm_apply]
      simp [A, dirVec, h]
    · have h2 : sigma i ≠ j := fun hc => h (by rw [← Equiv.symm_apply_apply sigma i, hc])
      simp [A, dirVec, h, h2]
  have cube_iff : ∀ x : Fin d → ℝ, x ∈ unitCube d ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
    intro x
    simp only [unitCube, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have A_mem : ∀ x ∈ unitCube d, A x ∈ unitCube d := by
    intro x hx
    have hx' := (cube_iff x).1 hx
    exact (cube_iff (A x)).2 (fun i => by rw [A_apply x i]; exact hx' (sigma i))
  let A' : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (sigma.symm i))
  have A'_apply : ∀ (x : Fin d → ℝ) (i : Fin d), A' x i = x (sigma.symm i) := by
    intro x i
    simp [A']
  have A'_A : ∀ x : Fin d → ℝ, A' (A x) = x := by
    intro x
    funext i
    rw [A'_apply, A_apply, Equiv.apply_symm_apply]
  have A'_mem : ∀ x ∈ unitCube d, A' x ∈ unitCube d := by
    intro x hx
    have hx' := (cube_iff x).1 hx
    exact (cube_iff (A' x)).2 (fun i => by rw [A'_apply x i]; exact hx' (sigma.symm i))
  have A_funext : ∀ y : Fin d → ℝ, A y = fun i => y (sigma i) :=
    fun y => funext (A_apply y)
  have symm_eq_iff : ∀ (a j : Fin d), sigma.symm a = j ↔ a = sigma j := by
    intro a j
    constructor
    · intro h
      have h' := congrArg sigma h
      simpa using h'
    · intro h
      rw [h]
      exact Equiv.symm_apply_apply sigma j
  have count_map_symm : ∀ (L : List (Fin d)) (j : Fin d),
      (L.map sigma.symm).count j = L.count (sigma j) := by
    intro L
    induction L with
    | nil =>
      intro j
      rfl
    | cons a l ih =>
      intro j
      rw [List.map_cons]
      have hiff := symm_eq_iff a j
      by_cases h : a = sigma j
      · have h2 : sigma.symm a = j := hiff.2 h
        simp [ih, h, h2]
      · have h2 : sigma.symm a ≠ j := fun hc => h (hiff.1 hc)
        simp [ih, h, h2]
  have A_A' : ∀ x : Fin d → ℝ, A (A' x) = x := by
    intro x
    funext i
    rw [A_apply, A'_apply, Equiv.symm_apply_apply]
  have huniq_cube : ∀ x ∈ unitCube d, UniqueDiffWithinAt ℝ (unitCube d) x := by
    have hpi : unitCube d = Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
      ext y
      rw [cube_iff y]
      simp
      exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
    have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t := by
      intro t ht
      refine uniqueDiffWithinAt_convex (convex_Icc (0 : ℝ) 1) ?_ (subset_closure ht)
      first
        | exact ⟨1 / 2, by rw [interior_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
        | exact ⟨1 / 2, mem_interior.2 ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo, ⟨by norm_num, by norm_num⟩,
            Set.Ioo_subset_Icc_self⟩⟩
        | exact ⟨1 / 2, by simp [interior_Icc]⟩
    intro x hx
    rw [hpi]
    exact UniqueDiffWithinAt.univ_pi (fun i => h1 (x i) ((cube_iff x).1 hx i))
  have hderiv_comp : ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ), y ∈ unitCube d →
      fderivWithin ℝ (fun y => g (A y)) (unitCube d) y
        = (fderivWithin ℝ g (unitCube d) (A y)).comp A := by
    intro g y hy
    by_cases hd : DifferentiableWithinAt ℝ g (unitCube d) (A y)
    · have hmaps : Set.MapsTo A (unitCube d) (unitCube d) := fun x hx => A_mem x hx
      have hAd : HasFDerivWithinAt A A (unitCube d) y := by
        first
          | exact (ContinuousLinearMap.hasFDerivAt A).hasFDerivWithinAt
          | exact ContinuousLinearMap.hasFDerivWithinAt A
          | exact (ContinuousLinearMap.hasFDerivAt A).hasFDerivWithinAt
      have hfd : HasFDerivWithinAt g (fderivWithin ℝ g (unitCube d) (A y))
          (unitCube d) (A y) := hd.hasFDerivWithinAt
      have hcomp : HasFDerivWithinAt (fun y => g (A y))
          ((fderivWithin ℝ g (unitCube d) (A y)).comp A) (unitCube d) y :=
        HasFDerivWithinAt.comp y hfd hAd hmaps
      have hdiff2 : DifferentiableWithinAt ℝ (fun y => g (A y)) (unitCube d) y :=
        hcomp.differentiableWithinAt
      exact (huniq_cube y hy).eq hdiff2.hasFDerivWithinAt hcomp
    · have hnot : ¬ DifferentiableWithinAt ℝ (fun y => g (A y)) (unitCube d) y := by
        intro hd2
        apply hd
        have hmaps : Set.MapsTo A' (unitCube d) (unitCube d) := fun x hx => A'_mem x hx
        have hA'd : HasFDerivWithinAt A' A' (unitCube d) (A y) :=
          (ContinuousLinearMap.hasFDerivAt A').hasFDerivWithinAt
        have hd2' : HasFDerivWithinAt (fun y => g (A y))
            (fderivWithin ℝ (fun y => g (A y)) (unitCube d) (A' (A y)))
            (unitCube d) (A' (A y)) := by
          rw [A'_A]
          exact hd2.hasFDerivWithinAt
        have hc := HasFDerivWithinAt.comp (x := A y) hd2' hA'd hmaps
        have heq : (fun y => g (A y)) ∘ A' = g := by
          funext z
          simp only [Function.comp_apply, A_A']
        rw [heq] at hc
        exact hc.differentiableWithinAt
      rw [fderivWithin_zero_of_not_differentiableWithinAt hnot,
        fderivWithin_zero_of_not_differentiableWithinAt hd]
      simp
  have step_perm : ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ), y ∈ unitCube d → ∀ j : Fin d,
      dirDeriv j (fun y => g (A y)) y = dirDeriv (sigma.symm j) g (A y) := by
    intro g y hy j
    simp only [dirDeriv]
    rw [hderiv_comp g y hy]
    simp only [ContinuousLinearMap.comp_apply]
    rw [A_dirVec]
  have iter_perm : ∀ (L : List (Fin d)) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      y ∈ unitCube d →
      iterDirDeriv L (fun y => g (A y)) y = iterDirDeriv (L.map sigma.symm) g (A y) := by
    intro L
    induction L with
    | nil =>
      intro g y hy
      rfl
    | cons a l ih =>
      intro g y hy
      have h1 := iter_congr l (dirDeriv a (fun y => g (A y)))
        (fun y => dirDeriv (sigma.symm a) g (A y))
        (fun x hx => step_perm g x hx a) y hy
      exact h1.trans (ih (dirDeriv (sigma.symm a) g) y hy)
  have clairaut_cube : ∀ (G : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ), y ∈ unitCube d →
      (∀ x ∈ interior (unitCube d), HasFDerivAt G (fderivWithin ℝ G (unitCube d) x) x) →
      DifferentiableWithinAt ℝ (fun x => fderivWithin ℝ G (unitCube d) x) (unitCube d) y →
      (∀ j : Fin d, DifferentiableWithinAt ℝ (dirDeriv j G) (unitCube d) y) →
      ∀ j k : Fin d, dirDeriv k (dirDeriv j G) y = dirDeriv j (dirDeriv k G) y := by
    intro G y hy hG hF hjall j k
    have hsym : ∀ v w : Fin d → ℝ,
        (((fderivWithin ℝ (fun x => fderivWithin ℝ G (unitCube d) x) (unitCube d) y) v) w)
          = (((fderivWithin ℝ (fun x => fderivWithin ℝ G (unitCube d) x) (unitCube d) y) w) v) := by
      intro v w
      refine Convex.second_derivative_within_at_symmetric (s := unitCube d)
        (convex_Icc 0 1) ?_ hG hy ?_ v w
      · have hball : Metric.ball (fun _ : Fin d => (1 : ℝ) / 2) (1 / 2) ⊆ unitCube d := by
          intro x hx
          rw [Metric.mem_ball, dist_eq_norm] at hx
          refine (cube_iff x).2 (fun i => ?_)
          have h2 : |x i - 1 / 2| ≤ ‖x - fun _ : Fin d => (1 : ℝ) / 2‖ := by
            simpa using norm_le_pi_norm (x - fun _ : Fin d => (1 : ℝ) / 2) i
          have h4 : |x i - 1 / 2| < 1 / 2 := lt_of_le_of_lt h2 hx
          exact ⟨by linarith [(abs_lt.1 h4).1], by linarith [(abs_lt.1 h4).2]⟩
        exact ⟨fun _ => (1 : ℝ) / 2,
          interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))⟩
      · exact hF.hasFDerivWithinAt.mono interior_subset
    have hexp : ∀ (i : Fin d) (w : Fin d → ℝ),
        fderivWithin ℝ (dirDeriv i G) (unitCube d) y w
          = (((fderivWithin ℝ (fun x => fderivWithin ℝ G (unitCube d) x)
                (unitCube d) y) w) (dirVec i)) := by
      intro i w
      have hdj : DifferentiableWithinAt ℝ (dirDeriv i G) (unitCube d) y := hjall i
      have hEv : HasFDerivWithinAt (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (dirVec i))
          (ContinuousLinearMap.apply ℝ ℝ (dirVec i)) Set.univ
          (fderivWithin ℝ G (unitCube d) y) :=
        (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.apply ℝ ℝ (dirVec i))).hasFDerivWithinAt
      have hcomp := HasFDerivWithinAt.comp y hEv hF.hasFDerivWithinAt (fun x _ => trivial)
      have hEq : fderivWithin ℝ (dirDeriv i G) (unitCube d) y
          = (ContinuousLinearMap.apply ℝ ℝ (dirVec i)).comp
              (fderivWithin ℝ (fun x => fderivWithin ℝ G (unitCube d) x) (unitCube d) y) :=
        (huniq_cube y hy).eq hdj.hasFDerivWithinAt hcomp
      rw [hEq]
      first
        | rfl
        | simp only [ContinuousLinearMap.comp_apply]
        | simp
    simp only [dirDeriv]
    rw [hexp j (dirVec k), hexp k (dirVec j), hsym (dirVec j) (dirVec k)]
  have clairaut_general : ∀ (G : (Fin d → ℝ) → ℝ) (j k : Fin d) (y : Fin d → ℝ),
      y ∈ unitCube d →
      (∀ x ∈ unitCube d, DifferentiableWithinAt ℝ G (unitCube d) x) →
      (∀ x ∈ unitCube d, DifferentiableWithinAt ℝ (dirDeriv j G) (unitCube d) x) →
      (∀ x ∈ unitCube d, DifferentiableWithinAt ℝ (dirDeriv k G) (unitCube d) x) →
      dirDeriv k (dirDeriv j G) y = dirDeriv j (dirDeriv k G) y := by
    intro G j k y hy hG hj hk
    exact statopia_math_node_3141509997_088e460d d G j k y hy hG hj hk
  have swap_at : ∀ (P : List (Fin d)) (j k : Fin d) (R : List (Fin d)) (y : Fin d → ℝ),
      y ∈ unitCube d →
      (∀ x ∈ unitCube d, DifferentiableWithinAt ℝ (iterDirDeriv P f) (unitCube d) x) →
      (∀ x ∈ unitCube d, DifferentiableWithinAt ℝ (dirDeriv j (iterDirDeriv P f)) (unitCube d) x) →
      (∀ x ∈ unitCube d, DifferentiableWithinAt ℝ (dirDeriv k (iterDirDeriv P f)) (unitCube d) x) →
      iterDirDeriv (P ++ j :: k :: R) f y = iterDirDeriv (P ++ k :: j :: R) f y := by
    intro P j k R y hy hG hj hk
    have hcongr : ∀ x ∈ unitCube d,
        dirDeriv k (dirDeriv j (iterDirDeriv P f)) x
          = dirDeriv j (dirDeriv k (iterDirDeriv P f)) x :=
      fun x hx => clairaut_general (iterDirDeriv P f) j k x hx hG hj hk
    have h1 := iter_congr R (dirDeriv k (dirDeriv j (iterDirDeriv P f)))
      (dirDeriv j (dirDeriv k (iterDirDeriv P f))) hcongr y hy
    simpa only [iter_append] using h1
  have length_eq_sum_count : ∀ (L : List (Fin d)), L.length = ∑ j, L.count j := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      have h1 : ∀ j : Fin d, (a :: t).count j = t.count j + if j = a then 1 else 0 := by
        intro j
        by_cases h : j = a
        · subst h
          simp
        · simp [h, Ne.symm h]
      calc (a :: t).length = t.length + 1 := rfl
        _ = (∑ j : Fin d, t.count j) + 1 := by rw [ih]
        _ = (∑ j : Fin d, t.count j) + (∑ j : Fin d, (if j = a then 1 else 0)) := by
              rw [sum_ite_single (fun _ : Fin d => 1) a]
        _ = ∑ j : Fin d, (t.count j + (if j = a then 1 else 0)) := by
              rw [Finset.sum_add_distrib]
        _ = ∑ j : Fin d, (a :: t).count j :=
              Finset.sum_congr rfl (fun j _ => (h1 j).symm)
  have count_pos_mem : ∀ (L : List (Fin d)) (j : Fin d), 0 < L.count j → j ∈ L := by
    intro L
    induction L with
    | nil =>
      intro j h
      simp at h
    | cons a t ih =>
      intro j h
      by_cases hja : j = a
      · subst hja
        simp
      · have h3 : (a :: t).count j = t.count j + (if j = a then 1 else 0) := by
          simp [hja, Ne.symm hja]
        rw [h3] at h
        have h2 : 0 < t.count j := by simpa [hja] using h
        exact List.mem_cons_of_mem a (ih j h2)
  have mem_append_split : ∀ (L : List (Fin d)) (j : Fin d), j ∈ L →
      ∃ P Q : List (Fin d), L = P ++ j :: Q := by
    intro L
    induction L with
    | nil =>
      intro j h
      simp at h
    | cons a t ih =>
      intro j h
      by_cases hja : j = a
      · subst hja
        exact ⟨[], t, rfl⟩
      · have h2 : j ∈ t := by
          simp only [List.mem_cons] at h
          exact h.resolve_left hja
        obtain ⟨P, Q, hPQ⟩ := ih j h2
        exact ⟨a :: P, Q, by rw [hPQ, List.cons_append]⟩
  have counts_nil : ∀ (M M' : List (Fin d)), (∀ j : Fin d, M.count j = M'.count j) →
      M = [] → M' = [] := by
    intro M M' hc hM
    subst hM
    have h0 : M'.length = 0 := by
      rw [length_eq_sum_count M']
      have hz : ∀ j : Fin d, M'.count j = 0 := by
        intro j
        rw [← hc j]
        simp
      simp [hz]
    match M' with
    | [] => rfl
    | b :: s => exact absurd h0 (by simp)
  have count_cons' : ∀ (a : Fin d) (t : List (Fin d)) (j : Fin d),
      (a :: t).count j = t.count j + (if a = j then 1 else 0) := by
    intro a t j
    by_cases h : a = j
    · subst h
      simp
    · simp [h]
  have move_front : ∀ (A P : List (Fin d)) (a : Fin d) (Q : List (Fin d)) (y : Fin d → ℝ),
      y ∈ unitCube d →
      (∀ (L : List (Fin d)), L.length ≤ (A ++ P).length → ∀ x ∈ unitCube d,
          DifferentiableWithinAt ℝ (iterDirDeriv L f) (unitCube d) x) →
      iterDirDeriv (A ++ P ++ a :: Q) f y = iterDirDeriv (A ++ a :: (P ++ Q)) f y := by
    intro A P a Q y hy hO
    have aux : ∀ (Pr : List (Fin d)) (a : Fin d) (Q : List (Fin d)) (y : Fin d → ℝ),
        y ∈ unitCube d → (A ++ Pr.reverse).length ≤ (A ++ P).length →
        iterDirDeriv (A ++ Pr.reverse ++ a :: Q) f y
          = iterDirDeriv (A ++ a :: (Pr.reverse ++ Q)) f y := by
      intro Pr
      induction Pr with
      | nil =>
        intro a Q y hy hb
        simp
      | cons p Pr ih =>
        intro a Q y hy hb
        have hlen1 : (A ++ Pr.reverse ++ [p]).length ≤ (A ++ P).length := by
          have h1 : A ++ Pr.reverse ++ [p] = A ++ (p :: Pr).reverse := by
            rw [List.reverse_cons, List.append_assoc]
          rw [h1]
          exact hb
        have hsame : (A ++ Pr.reverse ++ [a]).length = (A ++ Pr.reverse ++ [p]).length := by
          simp
        have hlen2 : (A ++ Pr.reverse ++ [a]).length ≤ (A ++ P).length := by
          rw [hsame]
          exact hlen1
        have hbPr : (A ++ Pr.reverse).length ≤ (A ++ P).length := by
          have e1 : (A ++ Pr.reverse).length = A.length + Pr.length := by simp
          have e3 : (A ++ (p :: Pr).reverse).length = A.length + Pr.length + 1 := by
            rw [List.reverse_cons]
            simp
            omega
          have e4 : (A ++ P).length = A.length + P.length := by simp
          omega
        have hLp : dirDeriv p (iterDirDeriv (A ++ Pr.reverse) f)
            = iterDirDeriv (A ++ Pr.reverse ++ [p]) f :=
          (iter_append (A ++ Pr.reverse) [p] f).symm
        have hLa : dirDeriv a (iterDirDeriv (A ++ Pr.reverse) f)
            = iterDirDeriv (A ++ Pr.reverse ++ [a]) f :=
          (iter_append (A ++ Pr.reverse) [a] f).symm
        have hdj : ∀ x ∈ unitCube d,
            DifferentiableWithinAt ℝ (dirDeriv p (iterDirDeriv (A ++ Pr.reverse) f))
              (unitCube d) x := by
          intro x hx
          rw [hLp]
          exact hO (A ++ Pr.reverse ++ [p]) hlen1 x hx
        have hdk : ∀ x ∈ unitCube d,
            DifferentiableWithinAt ℝ (dirDeriv a (iterDirDeriv (A ++ Pr.reverse) f))
              (unitCube d) x := by
          intro x hx
          rw [hLa]
          exact hO (A ++ Pr.reverse ++ [a]) hlen2 x hx
        have hsw := swap_at (A ++ Pr.reverse) p a Q y hy (hO (A ++ Pr.reverse) hbPr) hdj hdk
        have hih := ih a (p :: Q) y hy hbPr
        have hgoal1 : A ++ (p :: Pr).reverse ++ a :: Q = A ++ Pr.reverse ++ p :: a :: Q := by
          simp [List.reverse_cons]
        have hgoal2 : A ++ a :: ((p :: Pr).reverse ++ Q) = A ++ a :: (Pr.reverse ++ p :: Q) := by
          simp [List.reverse_cons]
        rw [hgoal1, hgoal2]
        exact hsw.trans hih
    have hbb : (A ++ P.reverse.reverse).length ≤ (A ++ P).length := by
      rw [List.reverse_reverse]
    have h := aux P.reverse a Q y hy hbb
    rwa [List.reverse_reverse] at h
  have main : ∀ (T : ℕ), T ≤ Nat.ceil s - 1 →
      ((∀ (A M M' : List (Fin d)), (∀ j : Fin d, M.count j = M'.count j) →
          (A ++ M).length ≤ T →
          ∀ y ∈ unitCube d, iterDirDeriv (A ++ M) f y = iterDirDeriv (A ++ M') f y)
        ∧ (∀ (L : List (Fin d)), L.length + 1 ≤ T →
          ∀ y ∈ unitCube d, DifferentiableWithinAt ℝ (iterDirDeriv L f) (unitCube d) y)) := by
    intro T
    induction T with
    | zero =>
      intro hT
      constructor
      · intro A M M' hcount hlen y hy
        have hM : M = [] := by
          match M with
          | [] => rfl
          | a :: t => exact absurd hlen (by simp)
        subst hM
        have hM' : M' = [] := counts_nil [] M' hcount rfl
        subst hM'
        rfl
      · intro L hlen y hy
        exact absurd hlen (by simp)
    | succ T ih =>
      intro hT
      obtain ⟨hA, hC⟩ := ih (by omega)
      have hC' : ∀ (L : List (Fin d)), L.length + 1 ≤ T + 1 →
          ∀ y ∈ unitCube d, DifferentiableWithinAt ℝ (iterDirDeriv L f) (unitCube d) y := by
        intro L hlen y hy
        have hlenT : L.length ≤ T := by omega
        have hEqOn : Set.EqOn (iterDirDeriv L f)
            (iterDirDeriv (midxDirs (fun j : Fin d => L.count j)) f) (unitCube d) := by
          intro x hx
          simpa using hA [] L (midxDirs (fun j : Fin d => L.count j))
            (fun j => (count_midxDirs (fun j : Fin d => L.count j) j).symm)
            (by simpa using hlenT) x hx
        have hnm : midxNorm (fun j : Fin d => L.count j) + 2 ≤ Nat.ceil s := by
          have h1 : midxNorm (fun j : Fin d => L.count j) = L.length := by
            simp only [midxNorm]
            rw [← length_eq_sum_count L]
          omega
        have hcan : DifferentiableOn ℝ
            (iterDirDeriv (midxDirs (fun j : Fin d => L.count j)) f) (unitCube d) :=
          hf.1 (fun j : Fin d => L.count j) hnm
        exact (hcan.congr hEqOn) y hy
      refine ⟨?_, hC'⟩
      have key : ∀ (n : ℕ) (A M M' : List (Fin d)), (∀ j : Fin d, M.count j = M'.count j) →
          M.length ≤ n → (A ++ M).length ≤ T + 1 →
          ∀ y ∈ unitCube d, iterDirDeriv (A ++ M) f y = iterDirDeriv (A ++ M') f y := by
        intro n
        induction n with
        | zero =>
          intro A M M' hcount hlen hb y hy
          have hM : M = [] := by
            match M with
            | [] => rfl
            | a :: t => exact absurd hlen (by simp)
          subst hM
          have hM' : M' = [] := counts_nil [] M' hcount rfl
          subst hM'
          rfl
        | succ n ih2 =>
          intro A M M' hcount hlen hb y hy
          cases M with
          | nil =>
            have hM' : M' = [] := counts_nil [] M' hcount rfl
            subst hM'
            rfl
          | cons a t =>
            have hpos : 0 < M'.count a := by
              rw [(hcount a).symm]
              simp
            have hmem : a ∈ M' := count_pos_mem M' a hpos
            obtain ⟨P, Q, hPQ⟩ := mem_append_split M' a hmem
            have hlen_eq : M'.length = t.length + 1 := by
              have hS : ∑ j : Fin d, List.count j M' = ∑ j : Fin d, List.count j (a :: t) :=
                Finset.sum_congr rfl (fun j _ => (hcount j).symm)
              have h2 : ∑ j : Fin d, List.count j (a :: t) = t.length + 1 := by
                rw [← length_eq_sum_count (a :: t)]
                simp
              rw [length_eq_sum_count M', hS, h2]
            have hPbound : (A ++ P).length + 1 ≤ T + 1 := by
              have h1 : M'.length = P.length + 1 + Q.length := by
                rw [hPQ]
                simp
                omega
              have h2 : (A ++ P).length = A.length + P.length := by simp
              have h3 : (A ++ a :: t).length = A.length + (t.length + 1) := by simp
              omega
            have hmv : iterDirDeriv (A ++ (P ++ a :: Q)) f y
                = iterDirDeriv (A ++ (a :: (P ++ Q))) f y := by
              have h := move_front A P a Q y hy
                (fun L hL x hx => hC' L (by omega) x hx)
              simpa [List.append_assoc] using h
            have hcount' : ∀ j : Fin d, t.count j = (P ++ Q).count j := by
              intro j
              have hmain := hcount j
              rw [hPQ] at hmain
              rw [count_cons', List.count_append, count_cons'] at hmain
              rw [← Nat.add_assoc] at hmain
              have h3 := Nat.add_right_cancel hmain
              rw [List.count_append]
              exact h3
            have hlen' : t.length ≤ n := by
              have h4 : (a :: t).length = t.length + 1 := rfl
              omega
            have hb' : ((A ++ [a]) ++ t).length ≤ T + 1 := by
              have h1 : ((A ++ [a]) ++ t).length = (A ++ a :: t).length := by simp
              rw [h1]
              exact hb
            have hIH := ih2 (A ++ [a]) t (P ++ Q) hcount' hlen' hb' y hy
            rw [hPQ, hmv]
            simpa [List.append_assoc] using hIH
      intro A M M' hcount hb y hy
      exact key M.length A M M' hcount (le_refl M.length) hb y hy
  have order_indep : ∀ (L L' : List (Fin d)), (∀ j, L.count j = L'.count j) →
      L.length ≤ Nat.ceil s - 1 →
      ∀ y ∈ unitCube d, iterDirDeriv L f y = iterDirDeriv L' f y := by
    intro L L' hcount hlen y hy
    have h := (main (Nat.ceil s - 1) (le_refl _)).1 [] L L' hcount
      (by simpa using hlen) y hy
    simpa using h
  have hmain : iterDirDeriv (midxDirs gamma) (fun y => f (A y)) z
      = iterDirDeriv (midxDirs (fun i => gamma (sigma i))) f (A z) := by
    rw [iter_perm (midxDirs gamma) f z hz]
    refine order_indep ((midxDirs gamma).map sigma.symm)
      (midxDirs (fun i => gamma (sigma i))) ?_ ?_ (A z) (A_mem z hz)
    · intro j
      simp only [count_map_symm, count_midxDirs]
    · rw [List.length_map, len_midxDirs]
      exact hgamma
  simpa only [A_funext, partialDeriv] using hmain
  /- @proof-region region.target-node.session.5543e322f5b12b8b end -/

end Statlib.Imported
end

