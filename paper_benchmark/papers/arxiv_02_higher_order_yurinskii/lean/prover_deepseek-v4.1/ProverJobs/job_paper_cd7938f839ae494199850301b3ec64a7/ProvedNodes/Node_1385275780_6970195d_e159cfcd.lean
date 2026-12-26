import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_1075428173_a6f7e454_b9b250e0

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
theorem phi_derivatives_and_bounds_from_smooth_f_6970195d : ∀ (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f)
    (hbound : ∀ N : ℕ, ∃ M : ℝ, ∀ (x : Fin d → ℝ) (u : Fin N → Fin d),
      |(iteratedFDeriv ℝ N f x)
        (fun k : Fin N => fun j : Fin d => if j = u k then (1 : ℝ) else 0)| ≤ M)
    (ell : ℕ) (delta : (Fin d → ℕ) → ℝ),
    let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun α x =>
      (multiFact α / (Nat.factorial (∑ j : Fin d, α j) : ℝ)) *
        (∑ u : Fin (∑ j : Fin d, α j) → Fin d,
          if (∀ j : Fin d,
                (Finset.univ.filter
                  (fun k : Fin (∑ j : Fin d, α j) => u k = j)).card = α j)
          then (iteratedFDeriv ℝ (∑ j : Fin d, α j) f x)
            (fun k : Fin (∑ j : Fin d, α j) =>
              fun j : Fin d => if j = u k then (1 : ℝ) else 0)
          else 0)
    let phi : (Fin d → ℝ) → ℝ := fun x =>
      multiSum ell (fun α => (delta α / multiFact α) * D α x)
    ContDiff ℝ ⊤ phi ∧
    (∀ m : ℕ, ∃ B : ℝ, ∀ (x : Fin d → ℝ) (t : Fin m → Fin d),
      |(iteratedFDeriv ℝ m phi x)
        (fun k : Fin m => fun j : Fin d =>
          if j = t k then (1 : ℝ) else 0)| ≤ B) ∧
    (∀ (m : ℕ) (x : Fin d → ℝ) (t : Fin m → Fin d),
      (iteratedFDeriv ℝ m phi x)
        (fun k : Fin m => fun j : Fin d =>
          if j = t k then (1 : ℝ) else 0)
      = multiSum ell (fun α =>
          (delta α / multiFact α) *
            D (fun j : Fin d =>
              α j + (Finset.univ.filter (fun k : Fin m => t k = j)).card) x)) := by
  /- @proof-region region.target-node.session.bd899b78732a8129 begin -/
  intro d f hf hbound ell delta
  let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun α x =>
    (multiFact α / (Nat.factorial (∑ j : Fin d, α j) : ℝ)) *
      (∑ u : Fin (∑ j : Fin d, α j) → Fin d,
        if (∀ j : Fin d,
              (Finset.univ.filter
                (fun k : Fin (∑ j : Fin d, α j) => u k = j)).card = α j)
        then (iteratedFDeriv ℝ (∑ j : Fin d, α j) f x)
          (fun k : Fin (∑ j : Fin d, α j) =>
            fun j : Fin d => if j = u k then (1 : ℝ) else 0)
        else 0)
  let phi : (Fin d → ℝ) → ℝ := fun x =>
    multiSum ell (fun α => (delta α / multiFact α) * D α x)
  change ContDiff ℝ ⊤ phi ∧
    (∀ m : ℕ, ∃ B : ℝ, ∀ (x : Fin d → ℝ) (t : Fin m → Fin d),
      |(iteratedFDeriv ℝ m phi x)
        (fun k : Fin m => fun j : Fin d =>
          if j = t k then (1 : ℝ) else 0)| ≤ B) ∧
    (∀ (m : ℕ) (x : Fin d → ℝ) (t : Fin m → Fin d),
      (iteratedFDeriv ℝ m phi x)
        (fun k : Fin m => fun j : Fin d =>
          if j = t k then (1 : ℝ) else 0)
      = multiSum ell (fun α =>
          (delta α / multiFact α) *
            D (fun j : Fin d =>
              α j + (Finset.univ.filter (fun k : Fin m => t k = j)).card) x))
  have hExists : ∀ α : Fin d → ℕ, ∃ u : Fin (∑ j : Fin d, α j) → Fin d,
      ∀ j : Fin d,
        (Finset.univ.filter
          (fun k : Fin (∑ j : Fin d, α j) => u k = j)).card = α j := by
    intro α
    classical
    let e := finSigmaFinEquiv (n := α)
    let u : Fin (∑ j : Fin d, α j) → Fin d := fun k => (e.symm k).1
    refine ⟨u, ?_⟩
    intro j
    have hbij : (Finset.univ : Finset (Fin (α j))).card =
        (Finset.univ.filter (fun k : Fin (∑ i, α i) => (e.symm k).1 = j)).card := by
      refine Finset.card_bij
        (s := (Finset.univ : Finset (Fin (α j))))
        (t := Finset.univ.filter (fun k : Fin (∑ i, α i) => (e.symm k).1 = j))
        (fun r _ => e ⟨j, r⟩) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp
      · intro r₁ _ r₂ _ h
        have h' := e.injective h
        cases h'
        rfl
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        cases hk
        refine ⟨(e.symm k).2, Finset.mem_univ _, ?_⟩
        simpa using e.apply_symm_apply k
    simpa [u] using hbij.symm
  have hFiberSum : ∀ (m : ℕ) (t : Fin m → Fin d),
      (∑ j : Fin d,
        (Finset.univ.filter (fun k : Fin m => t k = j)).card) = m := by
    intro m t
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin d)))
      (f := t)
      (by intro a ha; simp)
    simpa using h.symm
  have hD_eval : ∀ (α : Fin d → ℕ) (N : ℕ), N = ∑ j : Fin d, α j →
      ∀ (u : Fin N → Fin d),
        (∀ j : Fin d,
          (Finset.univ.filter (fun k : Fin N => u k = j)).card = α j) →
        ∀ x : Fin d → ℝ,
          D α x = (iteratedFDeriv ℝ N f x)
            (fun k : Fin N => fun j : Fin d =>
              if j = u k then (1 : ℝ) else 0) := by
    intro α N hN u hu x
    subst N
    have hdep := normalized_coordinate_iterated_deriv_eq_a6f7e454
      d f hf α (∑ j : Fin d, α j) rfl x u hu
    simpa [D] using hdep
  have hEvalCLM : ∀ (n : ℕ) (w : Fin n → (Fin d → ℝ)),
      ∃ L : ContinuousMultilinearMap ℝ (fun _ : Fin n => (Fin d → ℝ)) ℝ →L[ℝ] ℝ,
        ∀ g : ContinuousMultilinearMap ℝ (fun _ : Fin n => (Fin d → ℝ)) ℝ,
          L g = g w := by
    intro n
    induction n with
    | zero =>
        intro w
        refine ⟨(continuousMultilinearCurryFin0 ℝ (Fin d → ℝ) ℝ).toContinuousLinearEquiv.toContinuousLinearMap, ?_⟩
        intro g
        change (continuousMultilinearCurryFin0 ℝ (Fin d → ℝ) ℝ) g = g w
        rw [continuousMultilinearCurryFin0_apply]
        congr 1
        funext i
        exact Fin.elim0 i
    | succ n ih =>
        intro w
        obtain ⟨Lrest, hLrest⟩ := ih (Fin.tail w)
        let curryL : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => (Fin d → ℝ)) ℝ →L[ℝ]
            ((Fin d → ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => (Fin d → ℝ)) ℝ) :=
          (continuousMultilinearCurryLeftEquiv ℝ
            (fun _ : Fin (n + 1) => (Fin d → ℝ)) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
        let evalFirst : ((Fin d → ℝ) →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin n => (Fin d → ℝ)) ℝ) →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin n => (Fin d → ℝ)) ℝ :=
          (ContinuousLinearMap.apply ℝ
            (ContinuousMultilinearMap ℝ (fun _ : Fin n => (Fin d → ℝ)) ℝ)) (w 0)
        let L := Lrest.comp (evalFirst.comp curryL)
        refine ⟨L, ?_⟩
        intro g
        simp only [L, ContinuousLinearMap.comp_apply]
        simp only [evalFirst, ContinuousLinearMap.apply_apply]
        rw [hLrest]
        change (((continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (n + 1) => (Fin d → ℝ)) ℝ) g) (w 0)) (Fin.tail w) = g w
        rw [continuousMultilinearCurryLeftEquiv_apply]
        have hcons : Fin.cons (w 0) (Fin.tail w) = w := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            rfl
        rw [hcons]
  have hIterSmooth : ∀ n : ℕ, ContDiff ℝ ⊤ (iteratedFDeriv ℝ n f) := by
    intro n
    simpa using (hf.iteratedFDeriv_right (m := ⊤) (i := n) (by simp))
  have hEvalSmooth : ∀ (n : ℕ) (w : Fin n → (Fin d → ℝ)),
      ContDiff ℝ ⊤ (fun x => (iteratedFDeriv ℝ n f x) w) := by
    intro n w
    obtain ⟨L, hL⟩ := hEvalCLM n w
    have hfun : (fun x => (iteratedFDeriv ℝ n f x) w) =
        L ∘ (fun x => iteratedFDeriv ℝ n f x) := by
      funext x
      simp [hL]
    rw [hfun]
    exact (ContinuousLinearMap.contDiff L).comp (hIterSmooth n)
  have hFderivEval : ∀ (m : ℕ) (u : Fin m → (Fin d → ℝ)) (x v : Fin d → ℝ)
      (h : (Fin d → ℝ) → ℝ),
      DifferentiableAt ℝ (iteratedFDeriv ℝ m h) x →
      fderiv ℝ (fun y => (iteratedFDeriv ℝ m h y) u) x v
        = (fderiv ℝ (iteratedFDeriv ℝ m h) x v) u := by
    intro m u x v h hh
    obtain ⟨L, hL⟩ := hEvalCLM m u
    have hfun : (fun y => (iteratedFDeriv ℝ m h y) u) =
        L ∘ (iteratedFDeriv ℝ m h) := by
      funext y
      exact (hL _).symm
    rw [hfun, fderiv_comp x L.differentiableAt hh]
    rw [(ContinuousLinearMap.hasFDerivAt L).fderiv]
    exact hL _
  have hEvalDerivF : ∀ (n : ℕ) (w : Fin n → (Fin d → ℝ))
      (x v : Fin d → ℝ),
      fderiv ℝ (fun y => (iteratedFDeriv ℝ n f y) w) x v
        = (iteratedFDeriv ℝ (n + 1) f x) (Fin.cons v w) := by
    intro n w x v
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x := by
      exact ((hIterSmooth n).differentiable (by simp)) x
    rw [hFderivEval n w x v f hdiff]
    rw [fderiv_iteratedFDeriv]
    simp [continuousMultilinearCurryLeftEquiv_apply]
  let consAppend : (X : Type) → (n m : ℕ) → (Fin m → X) → (Fin n → X) → Fin (n + m) → X :=
    fun X n m =>
      Nat.rec
        (motive := fun m => (Fin m → X) → (Fin n → X) → Fin (n + m) → X)
        (fun _ w => w)
        (fun m ih a w => Fin.cons (a 0) (ih (Fin.tail a) w))
        m
  let vecCoord : (k : ℕ) → (Fin k → Fin d) → Fin k → (Fin d → ℝ) :=
    fun _ u k j => if j = u k then (1 : ℝ) else 0
  have hEvalIter : ∀ (m n : ℕ) (w : Fin n → (Fin d → ℝ))
      (x : Fin d → ℝ) (t : Fin m → Fin d),
      (iteratedFDeriv ℝ m
        (fun y => (iteratedFDeriv ℝ n f y) w) x)
        (vecCoord m t)
      = (iteratedFDeriv ℝ (n + m) f x)
        (consAppend (Fin d → ℝ) n m (vecCoord m t) w) := by
    intro m
    induction m with
    | zero =>
        intro n w x t
        simp [vecCoord, consAppend, iteratedFDeriv_zero_apply]
    | succ m ih =>
        intro n w x t
        let g : (Fin d → ℝ) → ℝ := fun y => (iteratedFDeriv ℝ n f y) w
        let v0 : Fin d → ℝ := fun j => if j = t 0 then (1 : ℝ) else 0
        have hsucc := iteratedFDeriv_succ_apply_left
          (𝕜 := ℝ) (f := g) (x := x) (n := m) (vecCoord (m + 1) t)
        rw [hsucc]
        have hv0 : vecCoord (m + 1) t 0 = v0 := rfl
        have htail : Fin.tail (vecCoord (m + 1) t) = vecCoord m (Fin.tail t) := by
          funext k j
          rfl
        rw [hv0, htail]
        have hgSmooth : ContDiff ℝ ⊤ g := hEvalSmooth n w
        have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) x := by
          have hm : ContDiff ℝ ⊤ (iteratedFDeriv ℝ m g) := by
            simpa using (hgSmooth.iteratedFDeriv_right (m := ⊤) (i := m) (by simp))
          exact (hm.differentiable (by simp)) x
        rw [← hFderivEval m (vecCoord m (Fin.tail t)) x v0 g hdiff]
        have hfun : (fun y => (iteratedFDeriv ℝ m g y) (vecCoord m (Fin.tail t))) =
            (fun y => (iteratedFDeriv ℝ (n + m) f y)
              (consAppend (Fin d → ℝ) n m (vecCoord m (Fin.tail t)) w)) := by
          funext y
          exact ih n w y (Fin.tail t)
        rw [hfun]
        rw [hEvalDerivF (n + m)
          (consAppend (Fin d → ℝ) n m (vecCoord m (Fin.tail t)) w) x v0]
        change (iteratedFDeriv ℝ ((n + m) + 1) f x)
            (Fin.cons v0 (consAppend (Fin d → ℝ) n m (vecCoord m (Fin.tail t)) w))
          = (iteratedFDeriv ℝ (n + (m + 1)) f x)
            (consAppend (Fin d → ℝ) n (m + 1) (vecCoord (m + 1) t) w)
        dsimp only [consAppend]
        rw [hv0, htail]
        rfl
  have hD_smooth : ∀ α : Fin d → ℕ, ContDiff ℝ ⊤ (fun x => D α x) := by
    intro α
    obtain ⟨u, hu⟩ := hExists α
    have hfun : (fun x => D α x) =
        fun x => (iteratedFDeriv ℝ (∑ j : Fin d, α j) f x)
          (vecCoord (∑ j : Fin d, α j) u) := by
      funext x
      exact hD_eval α (∑ j : Fin d, α j) rfl u hu x
    rw [hfun]
    exact hEvalSmooth _ _
  have hConsAppendCoord : ∀ (n m : ℕ) (u : Fin n → Fin d) (t : Fin m → Fin d),
      consAppend (Fin d → ℝ) n m (vecCoord m t) (vecCoord n u)
        = vecCoord (n + m) (consAppend (Fin d) n m t u) := by
    intro n m
    induction m with
    | zero =>
        intro u t
        simp [consAppend, vecCoord]
    | succ m ih =>
        intro u t
        have htail : Fin.tail (vecCoord (m + 1) t) = vecCoord m (Fin.tail t) := by
          funext k j
          rfl
        funext k j
        refine Fin.cases ?_ ?_ k
        · simp [consAppend, vecCoord]
        · intro k'
          dsimp only [consAppend, vecCoord]
          rw [htail]
          exact congrFun (congrFun (ih u (Fin.tail t)) k') j
  have hCountCons : ∀ {r : ℕ} (a : Fin d) (v : Fin r → Fin d) (j : Fin d),
      (Finset.univ.filter
        (fun k : Fin (r + 1) =>
          Fin.cons (α := fun _ : Fin (r + 1) => Fin d) a v k = j)).card
      = (if a = j then (1 : ℕ) else 0) +
        (Finset.univ.filter (fun k : Fin r => v k = j)).card := by
    intro r a v j
    calc
      (Finset.univ.filter
        (fun k : Fin (r + 1) =>
          Fin.cons (α := fun _ : Fin (r + 1) => Fin d) a v k = j)).card
        = ∑ k : Fin (r + 1),
            if Fin.cons (α := fun _ : Fin (r + 1) => Fin d) a v k = j
            then (1 : ℕ) else 0 := by
          rw [Finset.card_filter]
      _ = (if a = j then (1 : ℕ) else 0) +
            ∑ k : Fin r, if v k = j then (1 : ℕ) else 0 := by
          rw [Fin.sum_univ_succ]
          simp
      _ = (if a = j then (1 : ℕ) else 0) +
            (Finset.univ.filter (fun k : Fin r => v k = j)).card := by
          congr 1
          rw [Finset.card_filter]
  have hCountAppend : ∀ (n m : ℕ) (u : Fin n → Fin d) (t : Fin m → Fin d)
      (j : Fin d),
      (Finset.univ.filter (fun k : Fin (n + m) =>
        consAppend (Fin d) n m t u k = j)).card
      = (Finset.univ.filter (fun k : Fin m => t k = j)).card +
        (Finset.univ.filter (fun k : Fin n => u k = j)).card := by
    intro n m
    induction m with
    | zero =>
        intro u t j
        simp [consAppend]
    | succ m ih =>
        intro u t j
        change (Finset.univ.filter (fun k : Fin (n + m + 1) =>
          Fin.cons (α := fun _ : Fin (n + m + 1) => Fin d)
            (t 0) (consAppend (Fin d) n m (Fin.tail t) u) k = j)).card
          = (Finset.univ.filter (fun k : Fin (m + 1) => t k = j)).card +
            (Finset.univ.filter (fun k : Fin n => u k = j)).card
        rw [hCountCons (t 0) (consAppend (Fin d) n m (Fin.tail t) u) j]
        rw [ih u (Fin.tail t) j]
        have htcons : Fin.cons (α := fun _ : Fin (m + 1) => Fin d)
            (t 0) (Fin.tail t) = t := by
          funext k
          refine Fin.cases ?_ ?_ k
          · simp
          · intro k'
            rfl
        have hprefix : (Finset.univ.filter
            (fun k : Fin (m + 1) => t k = j)).card
            = (if t 0 = j then (1 : ℕ) else 0) +
              (Finset.univ.filter (fun k : Fin m => Fin.tail t k = j)).card := by
          rw [← htcons]
          exact hCountCons (t 0) (Fin.tail t) j
        rw [hprefix]
        omega
  have hD_deriv : ∀ (α : Fin d → ℕ) (m : ℕ) (x : Fin d → ℝ)
      (t : Fin m → Fin d),
      (iteratedFDeriv ℝ m (fun y => D α y) x) (vecCoord m t)
        = D (fun j : Fin d =>
            α j + (Finset.univ.filter (fun k : Fin m => t k = j)).card) x := by
    intro α m x t
    obtain ⟨u, hu⟩ := hExists α
    let n := ∑ j : Fin d, α j
    let β : Fin d → ℕ := fun j =>
      α j + (Finset.univ.filter (fun k : Fin m => t k = j)).card
    have hfun : (fun y => D α y) =
        fun y => (iteratedFDeriv ℝ n f y) (vecCoord n u) := by
      funext y
      exact hD_eval α n rfl u hu y
    rw [hfun, hEvalIter m n (vecCoord n u) x t]
    rw [hConsAppendCoord n m u t]
    have hu' : ∀ j : Fin d,
        (Finset.univ.filter (fun k : Fin (n + m) =>
          consAppend (Fin d) n m t u k = j)).card = β j := by
      intro j
      rw [hCountAppend n m u t j, hu j]
      dsimp [β]
      omega
    have hsumβ : (∑ j : Fin d, β j) = n + m := by
      dsimp [β, n]
      rw [Finset.sum_add_distrib, hFiberSum m t]
    exact (hD_eval β (n + m) hsumβ.symm
      (consAppend (Fin d) n m t u) hu' x).symm
  have hD_bound : ∀ (β : Fin d → ℕ) (x : Fin d → ℝ),
      |D β x| ≤ Classical.choose (hbound (∑ j : Fin d, β j)) := by
    intro β x
    obtain ⟨u, hu⟩ := hExists β
    have heq := hD_eval β (∑ j : Fin d, β j) rfl u hu x
    have hM := Classical.choose_spec (hbound (∑ j : Fin d, β j))
    rw [heq]
    exact hM x u
  let G : (Fin d → Fin (ell + 1)) → (Fin d → ℝ) → ℝ := fun p x =>
    if (∑ j : Fin d, (p j : ℕ)) = ell then
      (delta (fun j : Fin d => (p j : ℕ)) /
          multiFact (fun j : Fin d => (p j : ℕ))) *
        D (fun j : Fin d => (p j : ℕ)) x
    else 0
  have hphi_sum : phi = fun x =>
      ∑ p : Fin d → Fin (ell + 1), G p x := by
    funext x
    simp [phi, multiSum, G]
  have hG_smooth : ∀ p : Fin d → Fin (ell + 1), ContDiff ℝ ⊤ (G p) := by
    intro p
    by_cases hp : (∑ j : Fin d, (p j : ℕ)) = ell
    · have hc : ContDiff ℝ ⊤ (fun _ : Fin d → ℝ =>
          delta (fun j : Fin d => (p j : ℕ)) /
            multiFact (fun j : Fin d => (p j : ℕ))) := contDiff_const
      have hcomp := hc.smul (hD_smooth (fun j : Fin d => (p j : ℕ)))
      simpa [G, hp] using hcomp
    · simp [G, hp, contDiff_const]
  have hA : ContDiff ℝ ⊤ phi := by
    rw [hphi_sum]
    exact ContDiff.sum (s := Finset.univ) (f := G)
      (fun p hp => hG_smooth p)
  have hC : ∀ (m : ℕ) (x : Fin d → ℝ) (t : Fin m → Fin d),
      (iteratedFDeriv ℝ m phi x) (vecCoord m t)
        = multiSum ell (fun α =>
            (delta α / multiFact α) *
              D (fun j : Fin d =>
                α j + (Finset.univ.filter (fun k : Fin m => t k = j)).card) x) := by
    intro m x t
    have hG_le : ∀ p : Fin d → Fin (ell + 1),
        ContDiff ℝ (m : WithTop ℕ∞) (G p) := by
      intro p
      exact (hG_smooth p).of_le (by simp)
    have hiter := iteratedFDeriv_sum (𝕜 := ℝ) (f := G)
      (u := Finset.univ) (i := m) (fun p hp => hG_le p)
    calc
      (iteratedFDeriv ℝ m phi x) (vecCoord m t)
        = (iteratedFDeriv ℝ m
            (fun y => ∑ p : Fin d → Fin (ell + 1), G p y) x)
              (vecCoord m t) := by rw [hphi_sum]
      _ = ((∑ p : Fin d → Fin (ell + 1),
              iteratedFDeriv ℝ m (G p)) x) (vecCoord m t) := by rw [hiter]
      _ = ∑ p : Fin d → Fin (ell + 1),
            (iteratedFDeriv ℝ m (G p) x) (vecCoord m t) := by
          simp
      _ = ∑ p : Fin d → Fin (ell + 1),
            if (∑ j : Fin d, (p j : ℕ)) = ell then
              (delta (fun j : Fin d => (p j : ℕ)) /
                multiFact (fun j : Fin d => (p j : ℕ))) *
                D (fun j : Fin d =>
                  (p j : ℕ) + (Finset.univ.filter
                    (fun k : Fin m => t k = j)).card) x
            else 0 := by
          apply Finset.sum_congr rfl
          intro p hp
          by_cases hpc : (∑ j : Fin d, (p j : ℕ)) = ell
          · have hGp : G p =
                (delta (fun j : Fin d => (p j : ℕ)) /
                  multiFact (fun j : Fin d => (p j : ℕ))) •
                  (fun y => D (fun j : Fin d => (p j : ℕ)) y) := by
              funext y
              simp [G, hpc]
            have hdc : ContDiffAt ℝ (m : WithTop ℕ∞)
                (fun y => D (fun j : Fin d => (p j : ℕ)) y) x :=
              ((hD_smooth (fun j : Fin d => (p j : ℕ))).of_le
                (by simp)).contDiffAt
            rw [hGp, iteratedFDeriv_const_smul_apply
              (f := fun y => D (fun j : Fin d => (p j : ℕ)) y)
              (a := delta (fun j : Fin d => (p j : ℕ)) /
                multiFact (fun j : Fin d => (p j : ℕ)))
              (i := m) hdc]
            simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul]
            rw [hD_deriv (fun j : Fin d => (p j : ℕ)) m x t]
            simp [hpc]
          · simp [G, hpc]
      _ = multiSum ell (fun α =>
            (delta α / multiFact α) *
              D (fun j : Fin d =>
                α j + (Finset.univ.filter (fun k : Fin m => t k = j)).card) x) := by
          simp [multiSum]
  have hB : ∀ m : ℕ, ∃ B : ℝ, ∀ (x : Fin d → ℝ) (t : Fin m → Fin d),
      |(iteratedFDeriv ℝ m phi x)
        (fun k : Fin m => fun j : Fin d =>
          if j = t k then (1 : ℝ) else 0)| ≤ B := by
    intro m
    let M := Classical.choose (hbound (ell + m))
    let B := ∑ p : Fin d → Fin (ell + 1),
      |delta (fun j : Fin d => (p j : ℕ)) /
        multiFact (fun j : Fin d => (p j : ℕ))| * |M|
    refine ⟨B, ?_⟩
    intro x t
    change |(iteratedFDeriv ℝ m phi x) (vecCoord m t)| ≤ B
    rw [hC m x t]
    dsimp only [multiSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp only [B]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hpc : (∑ j : Fin d, (p j : ℕ)) = ell
    · simp only [hpc, if_true, abs_mul]
      let β : Fin d → ℕ := fun j =>
        (p j : ℕ) + (Finset.univ.filter (fun k : Fin m => t k = j)).card
      have hsumβ : (∑ j : Fin d, β j) = ell + m := by
        dsimp [β]
        rw [Finset.sum_add_distrib, hpc, hFiberSum m t]
      have hle : |D β x| ≤ |M| := by
        have hb := hD_bound β x
        rw [hsumβ] at hb
        exact hb.trans (le_abs_self M)
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    · simp only [hpc, if_false, abs_zero]
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  exact ⟨hA, hB, hC⟩
  /- @proof-region region.target-node.session.bd899b78732a8129 end -/

end Statlib.Imported

