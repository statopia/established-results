import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3138491109_14fe860b_1993811b
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3492650358_b320265b_493f8381
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3946976038_aa810a9a_ca935641
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_4289189564_3f2cadb3_144f156f
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_429810012_44aecf69_fa52b895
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
theorem fixed_offdiag_ell_term_bound_f3b02d7c : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (X Y : Fin n → Ω → Fin d → ℝ)
    (hX : ∀ i : Fin n, Measurable (X i))
    (hY : ∀ i : Fin n, Measurable (Y i))
    (hind : iIndepFun (fun (s : Fin n) (ω : Ω) => (X s ω, Y s ω)) μ)
    (π : Fin n → Fin n → Ω → Equiv.Perm (Fin n))
    (hπ_meas : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n)),
      MeasurableSet {ω : Ω | π r i ω = τ})
    (hπ_law : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n)),
      μ {ω : Ω | π r i ω = τ} =
        if τ r = i then (1 : ℝ≥0∞) / (Nat.factorial (n - 1) : ℝ≥0∞) else 0)
    (hπ_indep : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n))
      (B : Set (Fin n → (Fin d → ℝ) × (Fin d → ℝ))),
      MeasurableSet B →
        μ ({ω : Ω | π r i ω = τ} ∩
            {ω : Ω | (fun s : Fin n => (X s ω, Y s ω)) ∈ B}) =
          μ {ω : Ω | π r i ω = τ} *
            μ {ω : Ω | (fun s : Fin n => (X s ω, Y s ω)) ∈ B})
    (k : ℕ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hMom : ∀ i : Fin n, Integrable (fun ω : Ω =>
      lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
        lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)) μ)
    (m : ℕ) (hm : m ≤ k)
    (hmatch : ∀ α : Fin d → ℕ, 1 ≤ (∑ j : Fin d, α j) → (∑ j : Fin d, α j) ≤ m →
      (∃ c : ℝ, ∀ i : Fin n, (∫ ω, multiMono α (X i ω) ∂μ) = c) ∧
      (∃ c : ℝ, ∀ i : Fin n, (∫ ω, multiMono α (Y i ω) ∂μ) = c))
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (t : ℕ) (ht : t ≤ m)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (η : ℝ) (hη : 0 < η) (σ : ℝ) (hσ : 0 < σ)
    (i j r : Fin n) (hij : i ≠ j)
    (ℓ : ℕ) (hℓm : m < ℓ) (hℓk : ℓ ≤ k),
    let W : Fin n → Ω → Fin d → ℝ := fun q ω =>
      ∑ s : Fin n,
        if s < r then X (π r q ω s) ω
        else if r < s then Y (π r q ω s) ω
        else 0;
    let U : Ω → Fin d → ℝ := fun ω =>
      if ((π r i ω).symm j) < r then X i ω else Y i ω;
    let V : Ω → Fin d → ℝ := fun ω =>
      if ((π r i ω).symm j) < r then X j ω else Y j ω;
    let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun α x =>
      (multiFact α / (Nat.factorial (∑ j : Fin d, α j) : ℝ)) *
        ∑ u : Fin (∑ j : Fin d, α j) → Fin d,
          if (∀ j : Fin d,
              (Finset.univ.filter
                (fun k : Fin (∑ j : Fin d, α j) => u k = j)).card = α j)
          then (iteratedFDeriv ℝ (∑ j : Fin d, α j) (fSmooth A p η σ) x)
            (fun k : Fin (∑ j : Fin d, α j) =>
              (Pi.single (u k) (1 : ℝ) : Fin d → ℝ))
          else 0;
    (∫ ω : Ω,
      multiSum ℓ (fun α : Fin d → ℕ =>
        (deltaI X Y μ α i / multiFact α) *
          (D α (W i ω) - D α (W j ω))) ∂μ)
      ≤
    ((2 / σ) ^ (ℓ + t) / (η ^ γ * Real.sqrt (Nat.factorial t : ℝ))) *
      Real.sqrt (multiSum ℓ (fun α : Fin d → ℕ =>
        (deltaI X Y μ α i) ^ 2 / multiFact α)) *
      (∫ ω : Ω,
        (lpNorm 2 (V ω) ^ t * lpNorm p (V ω) ^ γ +
          lpNorm 2 (U ω) ^ t * lpNorm p (U ω) ^ γ) ∂μ) := by
  /- @proof-region region.target-node.session.7b58e9e6227e7ea7 begin -/
  intro Ω _ μ _ n d hn hd X Y hX hY hind π hπ_meas hπ_law hπ_indep
    k γ hγ0 hγ1 hMom m hm hmatch p hp t ht A hA η hη σ hσ i j r hij ℓ hℓm hℓk
  let W : Fin n → Ω → Fin d → ℝ := fun q ω =>
    ∑ s : Fin n,
      if s < r then X (π r q ω s) ω
      else if r < s then Y (π r q ω s) ω
      else 0
  let U : Ω → Fin d → ℝ := fun ω =>
    if ((π r i ω).symm j) < r then X i ω else Y i ω
  let V : Ω → Fin d → ℝ := fun ω =>
    if ((π r i ω).symm j) < r then X j ω else Y j ω
  let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun α x =>
    (multiFact α / (Nat.factorial (∑ j : Fin d, α j) : ℝ)) *
      ∑ u : Fin (∑ j : Fin d, α j) → Fin d,
        if (∀ j : Fin d,
            (Finset.univ.filter
              (fun k : Fin (∑ j : Fin d, α j) => u k = j)).card = α j)
        then (iteratedFDeriv ℝ (∑ j : Fin d, α j) (fSmooth A p η σ) x)
          (fun k : Fin (∑ j : Fin d, α j) =>
            (Pi.single (u k) (1 : ℝ) : Fin d → ℝ))
        else 0
  change (∫ ω : Ω,
      multiSum ℓ (fun α : Fin d → ℕ =>
        (deltaI X Y μ α i / multiFact α) *
          (D α (W i ω) - D α (W j ω))) ∂μ)
      ≤
    ((2 / σ) ^ (ℓ + t) / (η ^ γ * Real.sqrt (Nat.factorial t : ℝ))) *
      Real.sqrt (multiSum ℓ (fun α : Fin d → ℕ =>
        (deltaI X Y μ α i) ^ 2 / multiFact α)) *
      (∫ ω : Ω,
        (lpNorm 2 (V ω) ^ t * lpNorm p (V ω) ^ γ +
          lpNorm 2 (U ω) ^ t * lpNorm p (U ω) ^ γ) ∂μ)
  have h_eq :
      fSmooth A p η σ =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF
          A p η σ := by
    unfold fSmooth
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF
      gSmooth
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG
      distSet
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist
      strictEnlarge
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge
    simp only [max_comm]
    rfl
  have hπ_unif : ∀ (r' i' : Fin n) (τ : Equiv.Perm (Fin n)),
      μ {ω : Ω | π r' i' ω = τ} =
        if τ r' = i' then ((Nat.factorial (n - 1) : ℝ≥0∞))⁻¹ else 0 := by
    intro r' i' τ
    rw [hπ_law r' i' τ]
    split_ifs <;> simp [one_div]
  have hsmooth_pkg :=
    PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.paper_795f9eff809141f5add1d76d4aafeac7
      d hd A hA p hp η σ hη hσ
  have hf_cont : ContDiff ℝ ⊤ (fSmooth A p η σ) := by
    rw [h_eq]
    exact hsmooth_pkg.1
  have hiter_eval_fderiv :
      ∀ (m : ℕ) (f : (Fin d → ℝ) → ℝ), ContDiff ℝ ⊤ f →
        ∀ (x : Fin d → ℝ) (v : Fin m → (Fin d → ℝ)) (w : Fin d → ℝ),
          (iteratedFDeriv ℝ (m + 1) f x) (Fin.cons w v) =
            fderiv ℝ (fun y : Fin d → ℝ => (iteratedFDeriv ℝ m f y) v) x w := by
    intro m f hf x v w
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin m => (Fin d → ℝ)) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => (Fin d → ℝ)) ℝ v
    have hf_iter : ContDiff ℝ ⊤ (iteratedFDeriv ℝ m f) := by
      exact hf.iteratedFDeriv_right (m := ⊤) (i := m) (by simp)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) x :=
      hf_iter.contDiffAt.differentiableAt (by simp)
    have hcomp :=
      (ContinuousLinearMap.hasFDerivAt ev).comp x hdiff.hasFDerivAt
    have hfd : fderiv ℝ (fun y : Fin d → ℝ => (iteratedFDeriv ℝ m f y) v) x =
        ev.comp (fderiv ℝ (iteratedFDeriv ℝ m f) x) := hcomp.fderiv
    rw [hfd, iteratedFDeriv_succ_apply_left]
    simp [ev]
  have hIC_append : ∀ (L M : List (Fin d)) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
          (L ++ M) f x =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
          M
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
            L f) x := by
    intro L
    induction L with
    | nil =>
        intro M f x
        change
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
            M f x =
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
            M f x
        rfl
    | cons a L ih =>
        intro M f x
        dsimp only [List.cons_append]
        change
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
            (L ++ M)
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv
              a f) x =
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
            M
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
              L
              (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv
                a f)) x
        exact ih M
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv
            a f) x
  have hiter_ofFn :
      ∀ (m : ℕ) (u : Fin m → Fin d) (f : (Fin d → ℝ) → ℝ), ContDiff ℝ ⊤ f →
        ∀ x : Fin d → ℝ,
          (iteratedFDeriv ℝ m f x)
            (fun k : Fin m => (Pi.single (u k) (1 : ℝ) : Fin d → ℝ)) =
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
            (List.ofFn u).reverse f x := by
    intro m
    induction m with
    | zero =>
        intro u f hf x
        change (iteratedFDeriv ℝ 0 f x)
            (fun k : Fin 0 => (Pi.single (u k) (1 : ℝ) : Fin d → ℝ)) = f x
        exact iteratedFDeriv_zero_apply _
    | succ m ih =>
        intro u f hf x
        let u0 : Fin d := u 0
        let ut : Fin m → Fin d := fun k => u k.succ
        let v : Fin m → (Fin d → ℝ) := fun k => Pi.single (ut k) (1 : ℝ)
        let w : Fin d → ℝ := Pi.single u0 (1 : ℝ)
        have hcons : (fun k : Fin (m + 1) =>
            (Pi.single (u k) (1 : ℝ) : Fin d → ℝ)) = Fin.cons w v := by
          funext k
          refine Fin.cases ?_ ?_ k
          · simp [w, u0]
          · intro j
            simp [v, ut]
        rw [hcons, hiter_eval_fderiv m f hf x v w]
        have hfun : (fun y : Fin d → ℝ => (iteratedFDeriv ℝ m f y) v) =
            PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
              (List.ofFn ut).reverse f := by
          funext y
          exact ih ut f hf y
        rw [hfun]
        have hlist : (List.ofFn u).reverse = (List.ofFn ut).reverse ++ [u 0] := by
          rw [List.ofFn_succ]
          simp [ut]
        rw [hlist, hIC_append]
        rfl
  have hcard_eq_count : ∀ (m : ℕ) (u : Fin m → Fin d) (j0 : Fin d),
      (Finset.univ.filter (fun k : Fin m => u k = j0)).card =
        List.count j0 (List.ofFn u) := by
    intro m
    induction m with
    | zero =>
        intro u j0
        simp
    | succ m ih =>
        intro u j0
        rw [Finset.card_filter, Fin.sum_univ_succ]
        rw [List.ofFn_succ]
        rw [List.count_cons]
        have hrewrite : (∑ k : Fin m, if u k.succ = j0 then 1 else 0) =
            List.count j0 (List.ofFn (fun k : Fin m => u k.succ)) := by
          rw [← Finset.card_filter]
          exact ih (fun k : Fin m => u k.succ) j0
        rw [hrewrite]
        simp [List.count_cons, beq_iff_eq]
        omega
  have hmw_count : ∀ (α : Fin d → ℕ) (j0 : Fin d),
      List.count j0
        (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α) =
        α j0 := by
    intro α j0
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord
    rw [List.count_flatMap]
    rw [← Fin.sum_univ_def]
    simp [List.count_replicate, beq_iff_eq]
  have hmw_length : ∀ (α : Fin d → ℕ),
      (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).length =
        ∑ j : Fin d, α j := by
    intro α
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord
    simp only [List.length_flatMap, List.length_replicate]
    rw [← Fin.sum_univ_def]
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hπ_map_meas : ∀ (q : Fin n), Measurable (π r q) := by
    intro q S hS
    have hset : (π r q) ⁻¹' S =
        ⋃ τ : Equiv.Perm (Fin n), ⋃ (_ : τ ∈ S), {ω : Ω | π r q ω = τ} := by
      ext ω
      simp
    rw [hset]
    exact MeasurableSet.iUnion fun τ => MeasurableSet.iUnion fun _ => hπ_meas r q τ
  have hperm_val_meas : ∀ (q : Fin n) (s : Fin n),
      Measurable (fun ω : Ω => (π r q ω) s) := by
    intro q s
    exact (show Measurable (fun τ : Equiv.Perm (Fin n) => τ s) from fun _ _ => trivial).comp
      (hπ_map_meas q)
  have hinv_val_meas : Measurable (fun ω : Ω => ((π r i ω).symm) j) :=
    (show Measurable (fun τ : Equiv.Perm (Fin n) => (τ.symm) j) from fun _ _ => trivial).comp
      (hπ_map_meas i)
  have hcond_meas : MeasurableSet {ω : Ω | ((π r i ω).symm) j < r} := by
    exact hinv_val_meas (show MeasurableSet {s : Fin n | s < r} from trivial)
  have hU_meas : Measurable U := by
    exact Measurable.ite hcond_meas (hX i) (hY i)
  have hV_meas : Measurable V := by
    exact Measurable.ite hcond_meas (hX j) (hY j)
  have hπX_meas : ∀ (q s : Fin n), Measurable (fun ω : Ω => X (π r q ω s) ω) := by
    intro q s
    have hsum : (fun ω : Ω => X (π r q ω s) ω) =
        fun ω : Ω => ∑ t : Fin n,
          if π r q ω s = t then X t ω else 0 := by
      funext ω
      rw [Finset.sum_eq_single (π r q ω s)]
      · simp
      · intro t _ hne
        simp [Ne.symm hne]
      · simp
    rw [hsum]
    refine Finset.measurable_sum (s := Finset.univ) ?_
    intro t _
    exact Measurable.ite
      ((hperm_val_meas q s) (show MeasurableSet {u : Fin n | u = t} from trivial))
      (hX t) measurable_const
  have hπY_meas : ∀ (q s : Fin n), Measurable (fun ω : Ω => Y (π r q ω s) ω) := by
    intro q s
    have hsum : (fun ω : Ω => Y (π r q ω s) ω) =
        fun ω : Ω => ∑ t : Fin n,
          if π r q ω s = t then Y t ω else 0 := by
      funext ω
      rw [Finset.sum_eq_single (π r q ω s)]
      · simp
      · intro t _ hne
        simp [Ne.symm hne]
      · simp
    rw [hsum]
    refine Finset.measurable_sum (s := Finset.univ) ?_
    intro t _
    exact Measurable.ite
      ((hperm_val_meas q s) (show MeasurableSet {u : Fin n | u = t} from trivial))
      (hY t) measurable_const
  have hW_meas : ∀ q : Fin n, Measurable (W q) := by
    intro q
    change Measurable (fun ω : Ω => ∑ s : Fin n,
      if s < r then X (π r q ω s) ω
      else if r < s then Y (π r q ω s) ω
      else (0 : Fin d → ℝ))
    refine Finset.measurable_sum (s := Finset.univ) ?_
    intro s _
    by_cases hs : s < r
    · simp only [if_pos hs]
      exact hπX_meas q s
    · by_cases hr : r < s
      · simp only [if_neg hs, if_pos hr]
        exact hπY_meas q s
      · simp only [if_neg hs, if_neg hr]
        exact measurable_const
  have hMultiFact_eq : ∀ (α : Fin d → ℕ),
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact α =
        multiFact α := by
    intro α
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact
      multiFact
    rfl
  have hMultiOrder_eq : ∀ (α : Fin d → ℕ),
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder α =
        ∑ j : Fin d, α j := by
    intro α
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder
    rfl
  let Z0 : Ω → Fin d → ℝ := fun _ => 0
  have hZ0_meas : Measurable Z0 := measurable_const
  have htaylor_aux :=
    taylor_decomposition_multiindex_d_44aecf69 μ d hd A hA p hp η σ hη hσ
      Z0 Z0 Z0 hZ0_meas hZ0_meas hZ0_meas 0 0
      (by intro h; omega) (by intro h; omega) (fun _ => (0 : ℝ))
  have hD_rep : ∀ (α : Fin d → ℕ) (x : Fin d → ℝ)
      (u : Fin (∑ j : Fin d, α j) → Fin d),
      (∀ j : Fin d,
        (Finset.univ.filter
          (fun k : Fin (∑ j : Fin d, α j) => u k = j)).card = α j) →
      D α x =
        (iteratedFDeriv ℝ (∑ j : Fin d, α j) (fSmooth A p η σ) x)
          (fun k : Fin (∑ j : Fin d, α j) => Pi.single (u k) (1 : ℝ)) :=
    htaylor_aux.1
  have hD_bound : ∀ (α : Fin d → ℕ) (x : Fin d → ℝ),
      |D α x| ≤ (1 / σ ^ (∑ j : Fin d, α j)) * Real.sqrt (multiFact α) := by
    intro α x
    let mα : ℕ := ∑ j : Fin d, α j
    let L0 : List (Fin d) :=
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α
    let Lrev : List (Fin d) := L0.reverse
    have hLrev_len : Lrev.length = mα := by
      simp [Lrev, L0, mα, List.length_reverse, hmw_length]
    let u : Fin mα → Fin d := fun k =>
      Lrev.get ⟨k.1, by rw [hLrev_len]; exact k.2⟩
    have hofn : List.ofFn u = Lrev := by
      apply List.ext_getElem
      · simpa using hLrev_len.symm
      · intro i h1 h2
        simp [List.get_ofFn, u]
    have hu_counts : ∀ j0 : Fin d,
        (Finset.univ.filter (fun k : Fin mα => u k = j0)).card = α j0 := by
      intro j0
      rw [hcard_eq_count]
      rw [hofn]
      rw [show Lrev = L0.reverse from rfl]
      rw [List.count_reverse]
      simpa [L0] using hmw_count α j0
    have hD_apply : D α x =
        (iteratedFDeriv ℝ mα (fSmooth A p η σ) x)
          (fun k : Fin mα => Pi.single (u k) (1 : ℝ)) :=
      hD_rep α x u (by simpa [mα] using hu_counts)
    have hiter := hiter_ofFn mα u (fSmooth A p η σ) hf_cont x
    have hD_eq : D α x =
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
          α
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF
            A p η σ) x := by
      rw [hD_apply, hiter, hofn]
      rw [show Lrev.reverse = L0 by simp [Lrev]]
      rw [h_eq]
      unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
      rfl
    calc
      |D α x| =
          |PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
            α
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF
              A p η σ) x| := by rw [hD_eq]
      _ ≤
          (σ ^ PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder α)⁻¹ *
            Real.sqrt
              (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact α) :=
            hsmooth_pkg.2.2.1 α x
      _ = (1 / σ ^ (∑ j : Fin d, α j)) * Real.sqrt (multiFact α) := by
            rw [hMultiOrder_eq, hMultiFact_eq]
            simp [one_div]
  have hD_meas : ∀ (α : Fin d → ℕ), Measurable (D α) := by
    intro α
    let mα : ℕ := ∑ j : Fin d, α j
    have hf_iter : ContDiff ℝ ⊤ (iteratedFDeriv ℝ mα (fSmooth A p η σ)) := by
      exact hf_cont.iteratedFDeriv_right (m := ⊤) (i := mα) (by simp)
    have hterm_cont : ∀ u : Fin mα → Fin d,
        Continuous (fun x : Fin d → ℝ =>
          (iteratedFDeriv ℝ mα (fSmooth A p η σ) x)
            (fun k : Fin mα => (Pi.single (u k) (1 : ℝ) : Fin d → ℝ))) := by
      intro u
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin mα => (Fin d → ℝ)) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin mα => (Fin d → ℝ)) ℝ
          (fun k : Fin mα => (Pi.single (u k) (1 : ℝ) : Fin d → ℝ))
      exact ev.continuous.comp hf_iter.continuous
    change Measurable (fun x : Fin d → ℝ =>
      (multiFact α / (Nat.factorial mα : ℝ)) *
        ∑ u : Fin mα → Fin d,
          if (∀ j : Fin d,
              (Finset.univ.filter
                (fun k : Fin mα => u k = j)).card = α j)
          then (iteratedFDeriv ℝ mα (fSmooth A p η σ) x)
            (fun k : Fin mα => (Pi.single (u k) (1 : ℝ) : Fin d → ℝ))
          else 0)
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum (s := Finset.univ) ?_
    intro u _
    by_cases hu : (∀ j : Fin d,
        (Finset.univ.filter (fun k : Fin mα => u k = j)).card = α j)
    · simp only [if_pos hu]
      exact (hterm_cont u).measurable
    · simp only [if_neg hu]
      exact measurable_const
  let Z : Ω → Fin d → ℝ := fun ω => W i ω - V ω
  have hZ_meas : Measurable Z := (hW_meas i).sub hV_meas
  let Wswap : Ω → Fin d → ℝ := fun ω =>
    ∑ s : Fin n,
      if s < r then X (Equiv.swap i j (π r i ω s)) ω
      else if r < s then Y (Equiv.swap i j (π r i ω s)) ω
      else 0
  have hπ_fix_ae : ∀ᵐ ω ∂μ, (π r i ω) r = i := by
    rw [MeasureTheory.ae_iff]
    have hset : {ω : Ω | ¬ (π r i ω) r = i} =
        ⋃ τ : Equiv.Perm (Fin n),
          {ω : Ω | π r i ω = τ ∧ τ r ≠ i} := by
      ext ω
      simp
    rw [hset, MeasureTheory.measure_iUnion_null_iff]
    intro τ
    by_cases hτ : τ r = i
    · have hempty : {ω : Ω | π r i ω = τ ∧ τ r ≠ i} = ∅ := by
        ext ω
        simp [hτ]
      rw [hempty]
      simp
    · refine MeasureTheory.measure_mono_null
        (t := {ω : Ω | π r i ω = τ}) ?_ ?_
      · intro ω hω
        exact hω.1
      · rw [hπ_law r i τ]
        simp [hτ]
  have hWswap_eq_ae : ∀ᵐ ω ∂μ, Wswap ω = Z ω + U ω := by
    filter_upwards [hπ_fix_ae] with ω hfix
    let πo : Equiv.Perm (Fin n) := π r i ω
    let tpos : Fin n := πo.symm j
    have hπ_t : πo tpos = j := by
      simp [tpos, πo]
    have ht_ne_r : tpos ≠ r := by
      intro h
      have : πo r = j := by simpa [h] using hπ_t
      exact hij (hfix.symm.trans this)
    have hsum_diff : Wswap ω - W i ω = U ω - V ω := by
      dsimp only [Wswap, W]
      rw [← Finset.sum_sub_distrib]
      let term : Fin n → (Fin d → ℝ) := fun s =>
        (if s < r then X (Equiv.swap i j (π r i ω s)) ω
          else if r < s then Y (Equiv.swap i j (π r i ω s)) ω else 0) -
        (if s < r then X (π r i ω s) ω
          else if r < s then Y (π r i ω s) ω else 0)
      change ∑ s : Fin n, term s = U ω - V ω
      have hsingle : (∑ s : Fin n, term s) = term tpos := by
        refine Finset.sum_eq_single tpos ?_ ?_
        · intro s _ hst
          dsimp only [term]
          by_cases hsr : s = r
          · subst s
            simp
          · have hπ_ne_i : πo s ≠ i := by
              intro h
              apply hsr
              apply πo.injective
              calc
                πo s = i := h
                _ = πo r := hfix.symm
            have hπ_ne_j : πo s ≠ j := by
              intro h
              apply hst
              apply πo.injective
              calc
                πo s = j := h
                _ = πo tpos := hπ_t.symm
            have hswap : Equiv.swap i j (π r i ω s) = π r i ω s := by
              change Equiv.swap i j (πo s) = πo s
              exact Equiv.swap_apply_of_ne_of_ne hπ_ne_i hπ_ne_j
            rw [hswap]
            simp
        · intro ht
          exact absurd (Finset.mem_univ tpos) ht
      rw [hsingle]
      dsimp only [term, U, V]
      by_cases htr : tpos < r
      · have hcond : ((π r i ω).symm j) < r := by simpa [πo, tpos] using htr
        have hπt : π r i ω tpos = j := by simpa [πo] using hπ_t
        have hswap : Equiv.swap i j (π r i ω tpos) = i := by
          simpa [hπt] using Equiv.swap_apply_right i j
        simp [htr, hcond, hπt, hswap]
      · have hrt : r < tpos := lt_of_le_of_ne (le_of_not_gt htr) (Ne.symm ht_ne_r)
        have hcond : ¬ (((π r i ω).symm j) < r) := by simpa [πo, tpos] using htr
        have hπt : π r i ω tpos = j := by simpa [πo] using hπ_t
        have hswap : Equiv.swap i j (π r i ω tpos) = i := by
          simpa [hπt] using Equiv.swap_apply_right i j
        simp [htr, hrt, hcond, hπt, hswap]
    dsimp only [Z]
    calc
      Wswap ω = W i ω + (Wswap ω - W i ω) := by abel
      _ = W i ω + (U ω - V ω) := by rw [hsum_diff]
      _ = W i ω - V ω + U ω := by abel
  have hD_comp_int : ∀ (α : Fin d → ℕ) (Yf : Ω → Fin d → ℝ),
      Measurable Yf → Integrable (fun ω : Ω => D α (Yf ω)) μ := by
    intro α Yf hYf
    let C : ℝ := (σ ^ (∑ j : Fin d, α j))⁻¹ * Real.sqrt (multiFact α)
    refine MeasureTheory.Integrable.of_bound ?_ C ?_
    · exact ((hD_meas α).comp hYf).aestronglyMeasurable
    · filter_upwards with ω
      simpa [Real.norm_eq_abs] using hD_bound α (Yf ω)
  have htrans : ∀ (α : Fin d → ℕ),
      (∫ ω : Ω, D α (W j ω) ∂μ) =
        ∫ ω : Ω, D α ((Z + U) ω) ∂μ := by
    intro α
    have hF_bdd : ∃ C : ℝ, ∀ x : Fin d → ℝ, |D α x| ≤ C :=
      ⟨(1 / σ ^ (∑ j : Fin d, α j)) * Real.sqrt (multiFact α), hD_bound α⟩
    calc
      (∫ ω : Ω, D α (W j ω) ∂μ)
          = ∫ ω : Ω, D α (Wswap ω) ∂μ :=
            transposition_excluded_vector_integral_b320265b μ n d hn hd
              X Y hX hY π hπ_meas hπ_unif hπ_indep r i j
              (D α) (hD_meas α) hF_bdd
      _ = ∫ ω : Ω, D α ((Z + U) ω) ∂μ := by
            apply integral_congr_ae
            filter_upwards [hWswap_eq_ae] with ω h
            rw [h]
            simp only [Pi.add_apply]
  have hZV_Wi : ∀ (α : Fin d → ℕ),
      (∫ ω : Ω, D α (W i ω) ∂μ) =
        ∫ ω : Ω, D α ((Z + V) ω) ∂μ := by
    intro α
    apply integral_congr_ae
    filter_upwards with ω
    have hz : (Z + V) ω = W i ω := by
      dsimp only [Z]
      simp only [Pi.add_apply, Pi.sub_apply]
      abel
    rw [hz]
  let δ : (Fin d → ℕ) → ℝ := fun α => deltaI X Y μ α i
  have hint_rewrite :
      (∫ ω : Ω,
        multiSum ℓ (fun α : Fin d → ℕ =>
          (δ α / multiFact α) *
            (D α (W i ω) - D α (W j ω))) ∂μ) =
      ∫ ω : Ω,
        multiSum ℓ (fun α : Fin d → ℕ =>
          (δ α / multiFact α) *
            (D α ((Z + V) ω) - D α ((Z + U) ω))) ∂μ := by
    let T1 : (Fin d → Fin (ℓ + 1)) → Ω → ℝ := fun β ω =>
      if (∑ j : Fin d, (β j : ℕ)) = ℓ then
        (δ (fun j : Fin d => (β j : ℕ)) /
            multiFact (fun j : Fin d => (β j : ℕ))) *
          (D (fun j : Fin d => (β j : ℕ)) (W i ω) -
            D (fun j : Fin d => (β j : ℕ)) (W j ω))
      else 0
    let T2 : (Fin d → Fin (ℓ + 1)) → Ω → ℝ := fun β ω =>
      if (∑ j : Fin d, (β j : ℕ)) = ℓ then
        (δ (fun j : Fin d => (β j : ℕ)) /
            multiFact (fun j : Fin d => (β j : ℕ))) *
          (D (fun j : Fin d => (β j : ℕ)) ((Z + V) ω) -
            D (fun j : Fin d => (β j : ℕ)) ((Z + U) ω))
      else 0
    have hT1_int : ∀ β : Fin d → Fin (ℓ + 1), Integrable (T1 β) μ := by
      intro β
      dsimp only [T1]
      by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = ℓ
      · simp only [if_pos hβ]
        let αβ : Fin d → ℕ := fun j => (β j : ℕ)
        have hi := hD_comp_int αβ (W i) (hW_meas i)
        have hj := hD_comp_int αβ (W j) (hW_meas j)
        exact (hi.sub hj).const_mul _
      · simp only [if_neg hβ]
        exact MeasureTheory.integrable_zero Ω ℝ μ
    have hT2_int : ∀ β : Fin d → Fin (ℓ + 1), Integrable (T2 β) μ := by
      intro β
      dsimp only [T2]
      by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = ℓ
      · simp only [if_pos hβ]
        let αβ : Fin d → ℕ := fun j => (β j : ℕ)
        have hzv := hD_comp_int αβ (Z + V) (hZ_meas.add hV_meas)
        have hzu := hD_comp_int αβ (Z + U) (hZ_meas.add hU_meas)
        exact (hzv.sub hzu).const_mul _
      · simp only [if_neg hβ]
        exact MeasureTheory.integrable_zero Ω ℝ μ
    have hterm_eq : ∀ β : Fin d → Fin (ℓ + 1),
        (∫ ω : Ω, T1 β ω ∂μ) = ∫ ω : Ω, T2 β ω ∂μ := by
      intro β
      dsimp only [T1, T2]
      by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = ℓ
      · simp only [if_pos hβ]
        let αβ : Fin d → ℕ := fun j => (β j : ℕ)
        have hi := hD_comp_int αβ (W i) (hW_meas i)
        have hj := hD_comp_int αβ (W j) (hW_meas j)
        have hzv := hD_comp_int αβ (Z + V) (hZ_meas.add hV_meas)
        have hzu := hD_comp_int αβ (Z + U) (hZ_meas.add hU_meas)
        rw [integral_const_mul, integral_const_mul, integral_sub hi hj]
        change (δ αβ / multiFact αβ) *
            ((∫ ω : Ω, D αβ (W i ω) ∂μ) -
              (∫ ω : Ω, D αβ (W j ω) ∂μ)) =
          (δ αβ / multiFact αβ) *
            ∫ ω : Ω,
              (D αβ ((Z + V) ω) - D αβ ((Z + U) ω)) ∂μ
        rw [integral_sub hzv hzu, hZV_Wi αβ, htrans αβ]
      · simp only [if_neg hβ]
    change (∫ ω : Ω, ∑ β : Fin d → Fin (ℓ + 1), T1 β ω ∂μ) =
      ∫ ω : Ω, ∑ β : Fin d → Fin (ℓ + 1), T2 β ω ∂μ
    calc
      (∫ ω : Ω, ∑ β : Fin d → Fin (ℓ + 1), T1 β ω ∂μ)
          = ∑ β : Fin d → Fin (ℓ + 1), ∫ ω : Ω, T1 β ω ∂μ := by
            rw [MeasureTheory.integral_finset_sum]
            intro β _
            exact hT1_int β
      _ = ∑ β : Fin d → Fin (ℓ + 1), ∫ ω : Ω, T2 β ω ∂μ := by
            refine Finset.sum_congr rfl ?_
            intro β _
            exact hterm_eq β
      _ = (∫ ω : Ω, ∑ β : Fin d → Fin (ℓ + 1), T2 β ω ∂μ) := by
            symm
            rw [MeasureTheory.integral_finset_sum]
            intro β _
            exact hT2_int β
  have hlpNorm2_eq : ∀ x : Fin d → ℝ,
      lpNorm 2 x = Real.sqrt (∑ j : Fin d, x j ^ 2) := by
    intro x
    simp [lpNorm, Real.sqrt_eq_rpow, Real.rpow_two, sq_abs]
  have hlpNorm2_cont : Continuous (fun x : Fin d → ℝ => lpNorm 2 x) := by
    simp_rw [hlpNorm2_eq]
    fun_prop
  have hcoord_le_lpNorm2 : ∀ (x : Fin d → ℝ) (j : Fin d),
      |x j| ≤ lpNorm 2 x := by
    intro x j
    rw [hlpNorm2_eq]
    have hsq : |x j| ^ (2 : ℕ) ≤ ∑ k : Fin d, x k ^ 2 := by
      simpa [sq_abs] using
        (Finset.single_le_sum
          (f := fun k : Fin d => x k ^ 2)
          (fun k _ => sq_nonneg (x k))
          (Finset.mem_univ j))
    calc
      |x j| = Real.sqrt (|x j| ^ (2 : ℕ)) := by
        simpa using (Real.sqrt_sq_eq_abs (x := |x j|)).symm
      _ ≤ Real.sqrt (∑ k : Fin d, x k ^ 2) := Real.sqrt_le_sqrt hsq
  have hlpNorm2_nonneg : ∀ x : Fin d → ℝ, 0 ≤ lpNorm 2 x := by
    intro x
    rw [hlpNorm2_eq]
    exact Real.sqrt_nonneg _
  have hpow_le_one_add : ∀ (a : ℕ), a ≤ k → ∀ u : ℝ, 0 ≤ u →
      u ^ a ≤ 1 + u ^ ((k : ℝ) + γ) := by
    intro a ha u hu
    by_cases hu1 : u ≤ 1
    · have h1 : u ^ a ≤ 1 := pow_le_one₀ hu hu1
      have h2 : 0 ≤ u ^ ((k : ℝ) + γ) := Real.rpow_nonneg hu _
      linarith
    · have h1 : 1 ≤ u := le_of_not_ge hu1
      have hale : (a : ℝ) ≤ (k : ℝ) + γ := by
        have hak : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast ha
        linarith [hγ0]
      have hr : u ^ (a : ℝ) ≤ u ^ ((k : ℝ) + γ) :=
        Real.rpow_le_rpow_of_exponent_le h1 hale
      have hua : u ^ a = u ^ (a : ℝ) := (Real.rpow_natCast u a).symm
      have h2 : 0 ≤ u ^ ((k : ℝ) + γ) := Real.rpow_nonneg hu _
      rw [hua]
      linarith
  have hX_pow_int : ∀ (s : Fin n) (a : ℕ), a ≤ k →
      Integrable (fun ω : Ω => lpNorm 2 (X s ω) ^ a) μ := by
    intro s a ha
    have hf_meas : AEStronglyMeasurable (fun ω : Ω => lpNorm 2 (X s ω) ^ a) μ :=
      (Measurable.pow (hlpNorm2_cont.measurable.comp (hX s)) measurable_const).aestronglyMeasurable
    have hg_int : Integrable (fun ω : Ω =>
        1 + (lpNorm 2 (X s ω) ^ ((k : ℝ) + γ) +
          lpNorm 2 (Y s ω) ^ ((k : ℝ) + γ))) μ :=
      (integrable_const (1 : ℝ)).add (hMom s)
    refine Integrable.mono' hg_int hf_meas ?_
    filter_upwards with ω
    have huX : 0 ≤ lpNorm 2 (X s ω) := hlpNorm2_nonneg _
    have huY : 0 ≤ lpNorm 2 (Y s ω) := hlpNorm2_nonneg _
    have hpowX : lpNorm 2 (X s ω) ^ a ≤
        1 + lpNorm 2 (X s ω) ^ ((k : ℝ) + γ) :=
      hpow_le_one_add a ha _ huX
    have hnonnegY : 0 ≤ lpNorm 2 (Y s ω) ^ ((k : ℝ) + γ) :=
      Real.rpow_nonneg huY _
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg huX a)]
    linarith
  have hY_pow_int : ∀ (s : Fin n) (a : ℕ), a ≤ k →
      Integrable (fun ω : Ω => lpNorm 2 (Y s ω) ^ a) μ := by
    intro s a ha
    have hf_meas : AEStronglyMeasurable (fun ω : Ω => lpNorm 2 (Y s ω) ^ a) μ :=
      (Measurable.pow (hlpNorm2_cont.measurable.comp (hY s)) measurable_const).aestronglyMeasurable
    have hg_int : Integrable (fun ω : Ω =>
        1 + (lpNorm 2 (X s ω) ^ ((k : ℝ) + γ) +
          lpNorm 2 (Y s ω) ^ ((k : ℝ) + γ))) μ :=
      (integrable_const (1 : ℝ)).add (hMom s)
    refine Integrable.mono' hg_int hf_meas ?_
    filter_upwards with ω
    have huY : 0 ≤ lpNorm 2 (Y s ω) := hlpNorm2_nonneg _
    have huX : 0 ≤ lpNorm 2 (X s ω) := hlpNorm2_nonneg _
    have hpowY : lpNorm 2 (Y s ω) ^ a ≤
        1 + lpNorm 2 (Y s ω) ^ ((k : ℝ) + γ) :=
      hpow_le_one_add a ha _ huY
    have hnonnegX : 0 ≤ lpNorm 2 (X s ω) ^ ((k : ℝ) + γ) :=
      Real.rpow_nonneg huX _
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg huY a)]
    linarith
  have hU_pow_int : Integrable (fun ω : Ω => lpNorm 2 (U ω) ^ t) μ := by
    have hf_meas : AEStronglyMeasurable (fun ω : Ω => lpNorm 2 (U ω) ^ t) μ :=
      (Measurable.pow (hlpNorm2_cont.measurable.comp hU_meas) measurable_const).aestronglyMeasurable
    have hg_int : Integrable (fun ω : Ω =>
        lpNorm 2 (X i ω) ^ t + lpNorm 2 (Y i ω) ^ t) μ :=
      (hX_pow_int i t (le_trans ht hm)).add (hY_pow_int i t (le_trans ht hm))
    refine Integrable.mono' hg_int hf_meas ?_
    filter_upwards with ω
    have hXi : 0 ≤ lpNorm 2 (X i ω) ^ t := pow_nonneg (hlpNorm2_nonneg _) t
    have hYi : 0 ≤ lpNorm 2 (Y i ω) ^ t := pow_nonneg (hlpNorm2_nonneg _) t
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hlpNorm2_nonneg _) t)]
    dsimp only [U]
    split_ifs
    · linarith
    · linarith
  have hV_pow_int : Integrable (fun ω : Ω => lpNorm 2 (V ω) ^ t) μ := by
    have hf_meas : AEStronglyMeasurable (fun ω : Ω => lpNorm 2 (V ω) ^ t) μ :=
      (Measurable.pow (hlpNorm2_cont.measurable.comp hV_meas) measurable_const).aestronglyMeasurable
    have hg_int : Integrable (fun ω : Ω =>
        lpNorm 2 (X j ω) ^ t + lpNorm 2 (Y j ω) ^ t) μ :=
      (hX_pow_int j t (le_trans ht hm)).add (hY_pow_int j t (le_trans ht hm))
    refine Integrable.mono' hg_int hf_meas ?_
    filter_upwards with ω
    have hXj : 0 ≤ lpNorm 2 (X j ω) ^ t := pow_nonneg (hlpNorm2_nonneg _) t
    have hYj : 0 ≤ lpNorm 2 (Y j ω) ^ t := pow_nonneg (hlpNorm2_nonneg _) t
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hlpNorm2_nonneg _) t)]
    dsimp only [V]
    split_ifs
    · linarith
    · linarith
  have htaylor :=
    taylor_decomposition_multiindex_d_44aecf69 μ d hd A hA p hp η σ hη hσ
      Z U V hZ_meas hU_meas hV_meas ℓ t
      (by intro _; exact hV_pow_int)
      (by intro _; exact hU_pow_int)
      δ
  rcases htaylor.2 with ⟨ΘV, ΘU, hΘV_meas, hΘU_meas, hΘ_prop⟩
  let Ft : Ω → ℝ := fun ω =>
    ∑ k ∈ Finset.Icc 1 t,
      multiSum k (fun ν : Fin d → ℕ =>
        multiSum ℓ (fun α : Fin d → ℕ =>
          (δ α / (multiFact α * multiFact ν)) *
            D (fun j : Fin d => α j + ν j) (Z ω) *
            (multiMono ν (V ω) - multiMono ν (U ω))))
  let QV : Ω → ℝ := fun ω =>
    multiSum t (fun ν : Fin d → ℕ =>
      multiSum ℓ (fun α : Fin d → ℕ =>
        (δ α / multiFact α) *
          (multiMono ν (V ω) / multiFact ν) *
          (D (fun j : Fin d => α j + ν j) (Z ω + ΘV ω • V ω) -
            D (fun j : Fin d => α j + ν j) (Z ω))))
  let QU : Ω → ℝ := fun ω =>
    multiSum t (fun ν : Fin d → ℕ =>
      multiSum ℓ (fun α : Fin d → ℕ =>
        (δ α / multiFact α) *
          (multiMono ν (U ω) / multiFact ν) *
          (D (fun j : Fin d => α j + ν j) (Z ω + ΘU ω • U ω) -
            D (fun j : Fin d => α j + ν j) (Z ω))))
  have hdecomp_ae : ∀ᵐ ω ∂μ,
      multiSum ℓ (fun α : Fin d → ℕ =>
        (δ α / multiFact α) *
          (D α ((Z + V) ω) - D α ((Z + U) ω))) =
        Ft ω + QV ω - QU ω := by
    filter_upwards [hΘ_prop] with ω hω
    rcases hω with ⟨hV0, hV1, hU0, hU1, heq, ht0⟩
    simpa [Ft, QV, QU, Pi.add_apply] using heq
  have hmono_abs_le : ∀ (ν : Fin d → ℕ) (x : Fin d → ℝ),
      |multiMono ν x| ≤ lpNorm 2 x ^ (∑ j : Fin d, ν j) := by
    intro ν x
    dsimp only [multiMono]
    rw [Finset.abs_prod]
    have h1 : (∏ j : Fin d, |x j ^ ν j|) = ∏ j : Fin d, |x j| ^ ν j := by
      refine Finset.prod_congr rfl ?_
      intro j _
      rw [abs_pow]
    rw [h1]
    calc
      (∏ j : Fin d, |x j| ^ ν j)
          ≤ ∏ j : Fin d, (lpNorm 2 x) ^ ν j := by
            refine Finset.prod_le_prod ?_ ?_
            · intro j _
              exact pow_nonneg (abs_nonneg _) _
            · intro j _
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_le_lpNorm2 x j) _
      _ = (lpNorm 2 x) ^ (∑ j : Fin d, ν j) := by
            rw [Finset.prod_pow_eq_pow_sum]
  have hMono_int : ∀ (ν : Fin d → ℕ) (s : Fin n),
      (∑ j : Fin d, ν j) ≤ k →
      Integrable (fun ω : Ω => multiMono ν (X s ω)) μ ∧
        Integrable (fun ω : Ω => multiMono ν (Y s ω)) μ := by
    intro ν s hν
    constructor
    · have hmeas_fun : Measurable (fun ω : Ω =>
          ∏ j : Fin d, (X s ω j) ^ ν j) := by
        refine Finset.measurable_prod (s := Finset.univ) ?_
        intro j _
        exact Measurable.pow ((measurable_pi_apply j).comp (hX s)) measurable_const
      have hmeas : AEStronglyMeasurable (fun ω : Ω => multiMono ν (X s ω)) μ := by
        simpa [multiMono] using hmeas_fun.aestronglyMeasurable
      have hg := hX_pow_int s (∑ j : Fin d, ν j) hν
      refine Integrable.mono' hg hmeas ?_
      filter_upwards with ω
      simpa [Real.norm_eq_abs] using hmono_abs_le ν (X s ω)
    · have hmeas_fun : Measurable (fun ω : Ω =>
          ∏ j : Fin d, (Y s ω j) ^ ν j) := by
        refine Finset.measurable_prod (s := Finset.univ) ?_
        intro j _
        exact Measurable.pow ((measurable_pi_apply j).comp (hY s)) measurable_const
      have hmeas : AEStronglyMeasurable (fun ω : Ω => multiMono ν (Y s ω)) μ := by
        simpa [multiMono] using hmeas_fun.aestronglyMeasurable
      have hg := hY_pow_int s (∑ j : Fin d, ν j) hν
      refine Integrable.mono' hg hmeas ?_
      filter_upwards with ω
      simpa [Real.norm_eq_abs] using hmono_abs_le ν (Y s ω)
  have hInt : ∀ (ν : Fin d → ℕ) (s : Fin n),
      (∑ j : Fin d, ν j) ≤ m →
      Integrable (fun ω : Ω => multiMono ν (X s ω)) μ ∧
        Integrable (fun ω : Ω => multiMono ν (Y s ω)) μ := by
    intro ν s hν
    exact hMono_int ν s (le_trans hν hm)
  have hU_pow_any : ∀ (a : ℕ), a ≤ k →
      Integrable (fun ω : Ω => lpNorm 2 (U ω) ^ a) μ := by
    intro a ha
    have hf_meas : AEStronglyMeasurable (fun ω : Ω => lpNorm 2 (U ω) ^ a) μ :=
      (Measurable.pow (hlpNorm2_cont.measurable.comp hU_meas) measurable_const).aestronglyMeasurable
    have hg_int : Integrable (fun ω : Ω =>
        lpNorm 2 (X i ω) ^ a + lpNorm 2 (Y i ω) ^ a) μ :=
      (hX_pow_int i a ha).add (hY_pow_int i a ha)
    refine Integrable.mono' hg_int hf_meas ?_
    filter_upwards with ω
    have hXi : 0 ≤ lpNorm 2 (X i ω) ^ a := pow_nonneg (hlpNorm2_nonneg _) a
    have hYi : 0 ≤ lpNorm 2 (Y i ω) ^ a := pow_nonneg (hlpNorm2_nonneg _) a
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hlpNorm2_nonneg _) a)]
    dsimp only [U]
    split_ifs
    · linarith
    · linarith
  have hV_pow_any : ∀ (a : ℕ), a ≤ k →
      Integrable (fun ω : Ω => lpNorm 2 (V ω) ^ a) μ := by
    intro a ha
    have hf_meas : AEStronglyMeasurable (fun ω : Ω => lpNorm 2 (V ω) ^ a) μ :=
      (Measurable.pow (hlpNorm2_cont.measurable.comp hV_meas) measurable_const).aestronglyMeasurable
    have hg_int : Integrable (fun ω : Ω =>
        lpNorm 2 (X j ω) ^ a + lpNorm 2 (Y j ω) ^ a) μ :=
      (hX_pow_int j a ha).add (hY_pow_int j a ha)
    refine Integrable.mono' hg_int hf_meas ?_
    filter_upwards with ω
    have hXj : 0 ≤ lpNorm 2 (X j ω) ^ a := pow_nonneg (hlpNorm2_nonneg _) a
    have hYj : 0 ≤ lpNorm 2 (Y j ω) ^ a := pow_nonneg (hlpNorm2_nonneg _) a
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hlpNorm2_nonneg _) a)]
    dsimp only [V]
    split_ifs
    · linarith
    · linarith
  have hMono_selected_int : ∀ (ν : Fin d → ℕ),
      (∑ j : Fin d, ν j) ≤ k →
      Integrable (fun ω : Ω => multiMono ν (V ω)) μ ∧
        Integrable (fun ω : Ω => multiMono ν (U ω)) μ := by
    intro ν hν
    constructor
    · have hmeas_fun : Measurable (fun ω : Ω =>
          ∏ j : Fin d, (V ω j) ^ ν j) := by
        refine Finset.measurable_prod (s := Finset.univ) ?_
        intro j _
        exact Measurable.pow ((measurable_pi_apply j).comp hV_meas) measurable_const
      have hmeas : AEStronglyMeasurable (fun ω : Ω => multiMono ν (V ω)) μ := by
        simpa [multiMono] using hmeas_fun.aestronglyMeasurable
      have hg := hV_pow_any (∑ j : Fin d, ν j) hν
      refine Integrable.mono' hg hmeas ?_
      filter_upwards with ω
      simpa [Real.norm_eq_abs] using hmono_abs_le ν (V ω)
    · have hmeas_fun : Measurable (fun ω : Ω =>
          ∏ j : Fin d, (U ω j) ^ ν j) := by
        refine Finset.measurable_prod (s := Finset.univ) ?_
        intro j _
        exact Measurable.pow ((measurable_pi_apply j).comp hU_meas) measurable_const
      have hmeas : AEStronglyMeasurable (fun ω : Ω => multiMono ν (U ω)) μ := by
        simpa [multiMono] using hmeas_fun.aestronglyMeasurable
      have hg := hU_pow_any (∑ j : Fin d, ν j) hν
      refine Integrable.mono' hg hmeas ?_
      filter_upwards with ω
      simpa [Real.norm_eq_abs] using hmono_abs_le ν (U ω)
  have hZ_formula : ∀ ω : Ω,
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), X (π r i ω s) ω) +
        (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), Y (π r i ω s) ω) -
        (if ((π r i ω).symm) j < r then X j ω else Y j ω) = Z ω := by
    intro ω
    dsimp only [Z, W, V]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    have hsum : (∑ s : Fin n,
        ((if s < r then X (π r i ω s) ω else 0) +
          (if r < s then Y (π r i ω s) ω else 0))) =
        ∑ s : Fin n,
          (if s < r then X (π r i ω s) ω
            else if r < s then Y (π r i ω s) ω else 0) := by
      refine Finset.sum_congr rfl ?_
      intro s _
      by_cases hs : s < r
      · have hnot : ¬ r < s := not_lt_of_gt hs
        simp [hs, hnot]
      · by_cases hr : r < s
        · simp [hs, hr]
        · simp [hs, hr]
    rw [hsum]
  let G : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun ν x =>
    multiSum ℓ (fun α : Fin d → ℕ =>
      (δ α / (multiFact α * multiFact ν)) *
        D (fun j : Fin d => α j + ν j) x)
  have hG_meas : ∀ ν : Fin d → ℕ, Measurable (G ν) := by
    intro ν
    dsimp only [G, multiSum]
    refine Finset.measurable_sum (s := Finset.univ) ?_
    intro β _
    by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = ℓ
    · simp only [if_pos hβ]
      exact measurable_const.mul
        (hD_meas (fun j : Fin d => (β j : ℕ) + ν j))
    · simp only [if_neg hβ]
      exact measurable_const
  have hG_bdd : ∀ ν : Fin d → ℕ,
      ∃ C : ℝ, ∀ x : Fin d → ℝ, |G ν x| ≤ C := by
    intro ν
    let bound : (Fin d → Fin (ℓ + 1)) → ℝ := fun β =>
      |δ (fun j : Fin d => (β j : ℕ)) /
          (multiFact (fun j : Fin d => (β j : ℕ)) * multiFact ν)| *
        ((1 / σ ^ (∑ j : Fin d, ((β j : ℕ) + ν j))) *
          Real.sqrt (multiFact (fun j : Fin d => (β j : ℕ) + ν j)))
    refine ⟨∑ β : Fin d → Fin (ℓ + 1), bound β, ?_⟩
    intro x
    dsimp only [G, multiSum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum ?_
    intro β _
    dsimp only [bound]
    by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = ℓ
    · simp only [if_pos hβ]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (hD_bound (fun j : Fin d => (β j : ℕ) + ν j) x) (abs_nonneg _)
    · simp only [if_neg hβ, abs_zero]
      positivity
  have hMono_comp_meas : ∀ (ν : Fin d → ℕ) (Yf : Ω → Fin d → ℝ),
      Measurable Yf → Measurable (fun ω : Ω => multiMono ν (Yf ω)) := by
    intro ν Yf hYf
    have hprod : Measurable (fun ω : Ω =>
        ∏ j : Fin d, (Yf ω j) ^ ν j) := by
      refine Finset.measurable_prod (s := Finset.univ) ?_
      intro j _
      exact Measurable.pow ((measurable_pi_apply j).comp hYf) measurable_const
    simpa [multiMono] using hprod
  have hBlockInt : ∀ (ν : Fin d → ℕ), (∑ j : Fin d, ν j) ≤ k →
      Integrable (fun ω : Ω => G ν (Z ω) *
        (multiMono ν (V ω) - multiMono ν (U ω))) μ := by
    intro ν hν
    obtain ⟨C, hC⟩ := hG_bdd ν
    let C' : ℝ := max C 0
    have hC'0 : 0 ≤ C' := le_max_right _ _
    have hC' : ∀ x : Fin d → ℝ, |G ν x| ≤ C' :=
      fun x => le_trans (hC x) (le_max_left _ _)
    have hmeas : AEStronglyMeasurable (fun ω : Ω => G ν (Z ω) *
        (multiMono ν (V ω) - multiMono ν (U ω))) μ :=
      ((hG_meas ν).comp hZ_meas).mul
        ((hMono_comp_meas ν V hV_meas).sub (hMono_comp_meas ν U hU_meas)) |>.aestronglyMeasurable
    let r := ∑ j : Fin d, ν j
    have hg_int : Integrable (fun ω : Ω =>
        C' * (lpNorm 2 (V ω) ^ r + lpNorm 2 (U ω) ^ r)) μ :=
      ((hV_pow_any r hν).add (hU_pow_any r hν)).const_mul C'
    refine Integrable.mono' hg_int hmeas ?_
    filter_upwards with ω
    have hVle := hmono_abs_le ν (V ω)
    have hUle := hmono_abs_le ν (U ω)
    have hdiff_le : |multiMono ν (V ω) - multiMono ν (U ω)| ≤
        |multiMono ν (V ω)| + |multiMono ν (U ω)| := abs_sub _ _
    calc
      ‖G ν (Z ω) * (multiMono ν (V ω) - multiMono ν (U ω))‖
          = |G ν (Z ω)| * |multiMono ν (V ω) - multiMono ν (U ω)| := by
            rw [Real.norm_eq_abs, abs_mul]
      _ ≤ C' * |multiMono ν (V ω) - multiMono ν (U ω)| :=
            mul_le_mul_of_nonneg_right (hC' _) (abs_nonneg _)
      _ ≤ C' * (|multiMono ν (V ω)| + |multiMono ν (U ω)|) :=
            mul_le_mul_of_nonneg_left hdiff_le hC'0
      _ ≤ C' * (lpNorm 2 (V ω) ^ r + lpNorm 2 (U ω) ^ r) :=
            mul_le_mul_of_nonneg_left (add_le_add hVle hUle) hC'0
  have hmultiSum_mul : ∀ (ell : ℕ) (f : (Fin d → ℕ) → ℝ) (x : ℝ),
      multiSum ell (fun α : Fin d → ℕ => f α * x) = multiSum ell f * x := by
    intro ell f x
    dsimp only [multiSum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro β _
    split_ifs <;> simp
  have hInner_eq : ∀ (ν : Fin d → ℕ) (ω : Ω),
      multiSum ℓ (fun α : Fin d → ℕ =>
        (δ α / (multiFact α * multiFact ν)) *
          D (fun j : Fin d => α j + ν j) (Z ω) *
          (multiMono ν (V ω) - multiMono ν (U ω))) =
      G ν (Z ω) * (multiMono ν (V ω) - multiMono ν (U ω)) := by
    intro ν ω
    have h := hmultiSum_mul ℓ
      (fun α : Fin d → ℕ =>
        (δ α / (multiFact α * multiFact ν)) *
          D (fun j : Fin d => α j + ν j) (Z ω))
      (multiMono ν (V ω) - multiMono ν (U ω))
    simpa [G] using h
  have hft_block : ∀ (ν : Fin d → ℕ), 1 ≤ (∑ j : Fin d, ν j) →
      (∑ j : Fin d, ν j) ≤ t →
      (∫ ω : Ω, G ν (Z ω) *
        (multiMono ν (V ω) - multiMono ν (U ω)) ∂μ) = 0 := by
    intro ν hν1 hνt
    have hres :=
      finite_taylor_block_mean_zero_3f2cadb3 μ n d hn hd X Y hX hY hind
        π hπ_meas hπ_unif hπ_indep m hInt hmatch ν hν1 (le_trans hνt ht)
        r i j (G ν) (hG_meas ν) (hG_bdd ν)
    have hfun : (fun ω : Ω => G ν (Z ω) *
        (multiMono ν (V ω) - multiMono ν (U ω))) =
        (fun ω : Ω =>
          G ν
            ((∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), X (π r i ω s) ω) +
              (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), Y (π r i ω s) ω) -
              (if ((π r i ω).symm) j < r then X j ω else Y j ω)) *
            (multiMono ν (if ((π r i ω).symm) j < r then X j ω else Y j ω) -
              multiMono ν (if ((π r i ω).symm) j < r then X i ω else Y i ω))) := by
      funext ω
      dsimp only [U, V]
      rw [← hZ_formula ω]
    rw [hfun]
    exact hres
  have hFt_zero : (∫ ω : Ω, Ft ω ∂μ) = 0 := by
    dsimp only [Ft]
    have hterm_int : ∀ (k' : ℕ), 1 ≤ k' → k' ≤ t →
        Integrable (fun ω : Ω =>
          multiSum k' (fun ν : Fin d → ℕ =>
            multiSum ℓ (fun α : Fin d → ℕ =>
              (δ α / (multiFact α * multiFact ν)) *
                D (fun j : Fin d => α j + ν j) (Z ω) *
                (multiMono ν (V ω) - multiMono ν (U ω))))) μ := by
      intro k' hk1 hkt
      change Integrable (fun ω : Ω =>
        ∑ β : Fin d → Fin (k' + 1),
          if (∑ j : Fin d, (β j : ℕ)) = k' then
            multiSum ℓ (fun α : Fin d → ℕ =>
              (δ α / (multiFact α * multiFact (fun j : Fin d => (β j : ℕ)))) *
                D (fun j : Fin d => α j + (β j : ℕ)) (Z ω) *
                (multiMono (fun j : Fin d => (β j : ℕ)) (V ω) -
                  multiMono (fun j : Fin d => (β j : ℕ)) (U ω)))
          else 0) μ
      refine MeasureTheory.integrable_finset_sum (s := Finset.univ) ?_
      intro β _
      by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = k'
      · simp only [if_pos hβ]
        let ν : Fin d → ℕ := fun j => (β j : ℕ)
        have hνk : (∑ j : Fin d, ν j) = k' := by simpa [ν] using hβ
        have hνle : (∑ j : Fin d, ν j) ≤ k := by
          rw [hνk]
          exact le_trans hkt (le_trans ht hm)
        have hBI := hBlockInt ν hνle
        have hfun : (fun ω : Ω =>
            multiSum ℓ (fun α : Fin d → ℕ =>
              (δ α / (multiFact α * multiFact ν)) *
                D (fun j : Fin d => α j + ν j) (Z ω) *
                (multiMono ν (V ω) - multiMono ν (U ω)))) =
            fun ω : Ω => G ν (Z ω) *
              (multiMono ν (V ω) - multiMono ν (U ω)) := by
          funext ω
          exact hInner_eq ν ω
        rw [hfun]
        exact hBI
      · simp only [if_neg hβ]
        exact MeasureTheory.integrable_zero Ω ℝ μ
    have hterm_zero : ∀ (k' : ℕ), 1 ≤ k' → k' ≤ t →
        (∫ ω : Ω,
          multiSum k' (fun ν : Fin d → ℕ =>
            multiSum ℓ (fun α : Fin d → ℕ =>
              (δ α / (multiFact α * multiFact ν)) *
                D (fun j : Fin d => α j + ν j) (Z ω) *
                (multiMono ν (V ω) - multiMono ν (U ω)))) ∂μ) = 0 := by
      intro k' hk1 hkt
      change (∫ ω : Ω,
        ∑ β : Fin d → Fin (k' + 1),
          if (∑ j : Fin d, (β j : ℕ)) = k' then
            multiSum ℓ (fun α : Fin d → ℕ =>
              (δ α / (multiFact α * multiFact (fun j : Fin d => (β j : ℕ)))) *
                D (fun j : Fin d => α j + (β j : ℕ)) (Z ω) *
                (multiMono (fun j : Fin d => (β j : ℕ)) (V ω) -
                  multiMono (fun j : Fin d => (β j : ℕ)) (U ω)))
          else 0 ∂μ) = 0
      rw [MeasureTheory.integral_finset_sum]
      · refine Finset.sum_eq_zero ?_
        intro β _
        by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = k'
        · simp only [if_pos hβ]
          let ν : Fin d → ℕ := fun j => (β j : ℕ)
          have hνk : (∑ j : Fin d, ν j) = k' := by simpa [ν] using hβ
          have hfun : (fun ω : Ω =>
              multiSum ℓ (fun α : Fin d → ℕ =>
                (δ α / (multiFact α * multiFact ν)) *
                  D (fun j : Fin d => α j + ν j) (Z ω) *
                  (multiMono ν (V ω) - multiMono ν (U ω)))) =
              fun ω : Ω => G ν (Z ω) *
                (multiMono ν (V ω) - multiMono ν (U ω)) := by
            funext ω
            exact hInner_eq ν ω
          rw [hfun]
          exact hft_block ν (by rw [hνk]; exact hk1) (by rw [hνk]; exact hkt)
        · simp only [if_neg hβ]
          simp
      · intro β _
        by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = k'
        · simp only [if_pos hβ]
          let ν : Fin d → ℕ := fun j => (β j : ℕ)
          have hνk : (∑ j : Fin d, ν j) = k' := by simpa [ν] using hβ
          have hνle : (∑ j : Fin d, ν j) ≤ k := by
            rw [hνk]
            exact le_trans hkt (le_trans ht hm)
          have hBI := hBlockInt ν hνle
          have hfun : (fun ω : Ω =>
              multiSum ℓ (fun α : Fin d → ℕ =>
                (δ α / (multiFact α * multiFact ν)) *
                  D (fun j : Fin d => α j + ν j) (Z ω) *
                  (multiMono ν (V ω) - multiMono ν (U ω)))) =
              fun ω : Ω => G ν (Z ω) *
                (multiMono ν (V ω) - multiMono ν (U ω)) := by
            funext ω
            exact hInner_eq ν ω
          rw [hfun]
          exact hBI
        · simp only [if_neg hβ]
          exact MeasureTheory.integrable_zero Ω ℝ μ
    calc
      (∫ ω : Ω, ∑ k' ∈ Finset.Icc 1 t,
          multiSum k' (fun ν : Fin d → ℕ =>
            multiSum ℓ (fun α : Fin d → ℕ =>
              (δ α / (multiFact α * multiFact ν)) *
                D (fun j : Fin d => α j + ν j) (Z ω) *
                (multiMono ν (V ω) - multiMono ν (U ω)))) ∂μ)
          = ∑ k' ∈ Finset.Icc 1 t,
              (∫ ω : Ω, multiSum k' (fun ν : Fin d → ℕ =>
                multiSum ℓ (fun α : Fin d → ℕ =>
                  (δ α / (multiFact α * multiFact ν)) *
                    D (fun j : Fin d => α j + ν j) (Z ω) *
                    (multiMono ν (V ω) - multiMono ν (U ω)))) ∂μ) := by
            rw [MeasureTheory.integral_finset_sum]
            intro k' hk'
            exact hterm_int k' (Finset.mem_Icc.mp hk').1 (Finset.mem_Icc.mp hk').2
      _ = 0 := by
            refine Finset.sum_eq_zero ?_
            intro k' hk'
            exact hterm_zero k' (Finset.mem_Icc.mp hk').1 (Finset.mem_Icc.mp hk').2
  have havg :=
    averaged_selected_beta_moments_14fe860b μ n d hn hd X Y hX hY π
      hπ_meas hπ_law hπ_indep k γ hγ0 hMom p hp
  have hsel := havg.1 t (le_trans ht hm) i j r
  have hU_weight_int : Integrable (fun ω : Ω =>
      lpNorm 2 (U ω) ^ t * lpNorm p (U ω) ^ γ) μ := hsel.2.2.1
  have hV_weight_int : Integrable (fun ω : Ω =>
      lpNorm 2 (V ω) ^ t * lpNorm p (V ω) ^ γ) μ := hsel.2.2.2
  have hZUθ_meas : Measurable (fun ω : Ω => Z ω + ΘU ω • U ω) :=
    hZ_meas.add (hΘU_meas.smul hU_meas)
  have hZVθ_meas : Measurable (fun ω : Ω => Z ω + ΘV ω • V ω) :=
    hZ_meas.add (hΘV_meas.smul hV_meas)
  have hQV_meas : Measurable QV := by
    dsimp only [QV, multiSum]
    refine Finset.measurable_sum (s := Finset.univ) ?_
    intro γ _
    by_cases hγ : (∑ j : Fin d, (γ j : ℕ)) = t
    · simp only [if_pos hγ]
      refine Finset.measurable_sum (s := Finset.univ) ?_
      intro β _
      by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = ℓ
      · simp only [if_pos hβ]
        exact (measurable_const.mul
          ((hMono_comp_meas (fun j : Fin d => (γ j : ℕ)) V hV_meas).div_const _)).mul
          (((hD_meas (fun j : Fin d => (β j : ℕ) + (γ j : ℕ))).comp hZVθ_meas).sub
            ((hD_meas (fun j : Fin d => (β j : ℕ) + (γ j : ℕ))).comp hZ_meas))
      · simp only [if_neg hβ]
        exact measurable_const
    · simp only [if_neg hγ]
      exact measurable_const
  have hQU_meas : Measurable QU := by
    dsimp only [QU, multiSum]
    refine Finset.measurable_sum (s := Finset.univ) ?_
    intro γ _
    by_cases hγ : (∑ j : Fin d, (γ j : ℕ)) = t
    · simp only [if_pos hγ]
      refine Finset.measurable_sum (s := Finset.univ) ?_
      intro β _
      by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = ℓ
      · simp only [if_pos hβ]
        exact (measurable_const.mul
          ((hMono_comp_meas (fun j : Fin d => (γ j : ℕ)) U hU_meas).div_const _)).mul
          (((hD_meas (fun j : Fin d => (β j : ℕ) + (γ j : ℕ))).comp hZUθ_meas).sub
            ((hD_meas (fun j : Fin d => (β j : ℕ) + (γ j : ℕ))).comp hZ_meas))
      · simp only [if_neg hβ]
        exact measurable_const
    · simp only [if_neg hγ]
      exact measurable_const
  have hlp_smul_le : ∀ (c : ℝ) (x : Fin d → ℝ), 0 ≤ c → c ≤ 1 →
      lpNorm p (c • x) ≤ lpNorm p x := by
    intro c x hc0 hc1
    by_cases hpT : p = ⊤
    · simp only [lpNorm, hpT, if_true]
      have hbdd : BddAbove (Set.range fun j : Fin d => |x j|) := by
        let j0 : Fin d := ⟨0, by omega⟩
        obtain ⟨jmax, _, hjmax⟩ :=
          Finset.exists_max_image Finset.univ (fun j : Fin d => |x j|)
            ⟨j0, Finset.mem_univ j0⟩
        refine ⟨|x jmax|, ?_⟩
        rintro y ⟨j, rfl⟩
        exact hjmax j (Finset.mem_univ j)
      have hne : (Set.range fun j : Fin d => |(c • x) j|).Nonempty := by
        let j0 : Fin d := ⟨0, by omega⟩
        exact ⟨|(c • x) j0|, ⟨j0, rfl⟩⟩
      refine csSup_le hne ?_
      rintro y ⟨j, rfl⟩
      refine le_trans ?_ (le_csSup hbdd ⟨j, rfl⟩)
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc0]
      exact mul_le_of_le_one_left (abs_nonneg _) hc1
    · have hpne0 : p ≠ 0 := by
        intro h0
        subst p
        simp at hp
      have hpos : 0 < p.toReal := ENNReal.toReal_pos hpne0 hpT
      rw [lpNorm, if_neg hpT, lpNorm, if_neg hpT]
      refine Real.rpow_le_rpow (Finset.sum_nonneg ?_) ?_ (by positivity)
      · intro j _
        exact Real.rpow_nonneg (abs_nonneg _) _
      · refine Finset.sum_le_sum ?_
        intro j _
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc0]
        calc
          (c * |x j|) ^ p.toReal = c ^ p.toReal * |x j| ^ p.toReal :=
            Real.mul_rpow hc0 (abs_nonneg _)
          _ ≤ 1 * |x j| ^ p.toReal :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_one hc0 hc1 hpos.le)
              (Real.rpow_nonneg (abs_nonneg _) _)
          _ = |x j| ^ p.toReal := one_mul _
  let Sroot : ℝ := Real.sqrt (multiSum ℓ (fun α : Fin d → ℕ =>
    (δ α) ^ 2 / multiFact α))
  let Kconst : ℝ := (2 / σ) ^ (ℓ + t) /
    (η ^ γ * Real.sqrt (Nat.factorial t : ℝ))
  let Dq : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun θ y =>
    (multiFact θ / (Nat.factorial (ℓ + t) : ℝ)) *
      ∑ w : Fin (ℓ + t) → Fin d,
        if (∀ j : Fin d,
            (Finset.univ.filter
              (fun k : Fin (ℓ + t) => w k = j)).card = θ j)
        then (iteratedFDeriv ℝ (ℓ + t) (fSmooth A p η σ) y)
          (fun k : Fin (ℓ + t) => (Pi.single (w k) (1 : ℝ) : Fin d → ℝ))
        else 0
  have hDq_sum : ∀ (C : (Fin d → ℕ) → ℝ) (y z : Fin d → ℝ),
      multiSum (ℓ + t) (fun θ : Fin d → ℕ =>
        C θ * (D θ y - D θ z)) =
      multiSum (ℓ + t) (fun θ : Fin d → ℕ =>
        C θ * (Dq θ y - Dq θ z)) := by
    intro C y z
    dsimp only [multiSum]
    refine Finset.sum_congr rfl ?_
    intro γ _
    by_cases hγ : (∑ j : Fin d, (γ j : ℕ)) = ℓ + t
    · rw [if_pos hγ, if_pos hγ]
      congr 1
      congr 1
      · dsimp only [D, Dq]
        rw [hγ]
      · dsimp only [D, Dq]
        rw [hγ]
    · rw [if_neg hγ, if_neg hγ]
  have hconv : ∀ (w : Fin d → ℝ) (Th : ℝ) (x : Fin d → ℝ),
      multiSum t (fun ν : Fin d → ℕ =>
        multiSum ℓ (fun α : Fin d → ℕ =>
          (δ α / multiFact α) *
            (multiMono ν w / multiFact ν) *
            (D (fun j : Fin d => α j + ν j) (x + Th • w) -
              D (fun j : Fin d => α j + ν j) x))) =
      multiSum (ℓ + t) (fun θ : Fin d → ℕ =>
        (∑ α : Fin d → Fin (ℓ + 1), ∑ ν : Fin d → Fin (t + 1),
          if (∑ j : Fin d, (α j : ℕ)) = ℓ ∧
              (∑ j : Fin d, (ν j : ℕ)) = t ∧
              (∀ j : Fin d, (α j : ℕ) + (ν j : ℕ) = θ j) then
            δ (fun j : Fin d => (α j : ℕ)) *
                multiMono (fun j : Fin d => (ν j : ℕ)) w /
              (multiFact (fun j : Fin d => (α j : ℕ)) *
                multiFact (fun j : Fin d => (ν j : ℕ)))
          else 0) *
        (D θ (x + Th • w) - D θ x)) := by
    intro w Th x
    let prTy := (Fin d → Fin (t + 1)) × (Fin d → Fin (ℓ + 1))
    let coeff : prTy → ℝ := fun pr =>
      δ (fun j : Fin d => (pr.2 j : ℕ)) *
          multiMono (fun j : Fin d => (pr.1 j : ℕ)) w /
        (multiFact (fun j : Fin d => (pr.2 j : ℕ)) *
          multiFact (fun j : Fin d => (pr.1 j : ℕ)))
    let Dlt : (Fin d → ℕ) → ℝ := fun θ =>
      D θ (x + Th • w) - D θ x
    let pairSum : ℝ := ∑ pr : prTy,
      if (∑ j : Fin d, (pr.1 j : ℕ)) = t ∧
          (∑ j : Fin d, (pr.2 j : ℕ)) = ℓ then
        coeff pr *
          Dlt (fun j : Fin d => (pr.2 j : ℕ) + (pr.1 j : ℕ))
      else 0
    have hL : multiSum t (fun ν : Fin d → ℕ =>
        multiSum ℓ (fun α : Fin d → ℕ =>
          (δ α / multiFact α) *
            (multiMono ν w / multiFact ν) *
            (D (fun j : Fin d => α j + ν j) (x + Th • w) -
              D (fun j : Fin d => α j + ν j) x))) = pairSum := by
      dsimp only [multiSum, pairSum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro ν _
      by_cases hν : (∑ j : Fin d, (ν j : ℕ)) = t
      · rw [if_pos hν]
        refine Finset.sum_congr rfl ?_
        intro α _
        by_cases hα : (∑ j : Fin d, (α j : ℕ)) = ℓ
        · rw [if_pos hα, if_pos ⟨hν, hα⟩]
          dsimp only [coeff, Dlt]
          have hfacα : multiFact (fun j : Fin d => (α j : ℕ)) ≠ 0 := by
            unfold multiFact
            positivity
          have hfacν : multiFact (fun j : Fin d => (ν j : ℕ)) ≠ 0 := by
            unfold multiFact
            positivity
          field_simp [hfacα, hfacν]
        · rw [if_neg hα, if_neg (fun h => hα h.2)]
      · rw [if_neg hν]
        symm
        refine Finset.sum_eq_zero ?_
        intro α _
        exact if_neg (fun h => hν h.1)
    have hR : multiSum (ℓ + t) (fun θ : Fin d → ℕ =>
        (∑ α : Fin d → Fin (ℓ + 1), ∑ ν : Fin d → Fin (t + 1),
          if (∑ j : Fin d, (α j : ℕ)) = ℓ ∧
              (∑ j : Fin d, (ν j : ℕ)) = t ∧
              (∀ j : Fin d, (α j : ℕ) + (ν j : ℕ) = θ j) then
            δ (fun j : Fin d => (α j : ℕ)) *
                multiMono (fun j : Fin d => (ν j : ℕ)) w /
              (multiFact (fun j : Fin d => (α j : ℕ)) *
                multiFact (fun j : Fin d => (ν j : ℕ)))
          else 0) *
        (D θ (x + Th • w) - D θ x)) = pairSum := by
      dsimp only [multiSum]
      have hswap0 :
          (∑ θ : Fin d → Fin (ℓ + t + 1),
            if (∑ j : Fin d, (θ j : ℕ)) = ℓ + t then
              (∑ α : Fin d → Fin (ℓ + 1), ∑ ν : Fin d → Fin (t + 1),
                if (∑ j : Fin d, (α j : ℕ)) = ℓ ∧
                    (∑ j : Fin d, (ν j : ℕ)) = t ∧
                    (∀ j : Fin d, (α j : ℕ) + (ν j : ℕ) = θ j) then
                  δ (fun j : Fin d => (α j : ℕ)) *
                      multiMono (fun j : Fin d => (ν j : ℕ)) w /
                    (multiFact (fun j : Fin d => (α j : ℕ)) *
                      multiFact (fun j : Fin d => (ν j : ℕ)))
                else 0) * (D (fun j : Fin d => (θ j : ℕ)) (x + Th • w) - D (fun j : Fin d => (θ j : ℕ)) x)
            else 0) =
          (∑ θ : Fin d → Fin (ℓ + t + 1),
            if (∑ j : Fin d, (θ j : ℕ)) = ℓ + t then
              (∑ pr : prTy,
                if (∑ j : Fin d, (pr.1 j : ℕ)) = t ∧
                    (∑ j : Fin d, (pr.2 j : ℕ)) = ℓ ∧
                    (∀ j : Fin d,
                      (pr.2 j : ℕ) + (pr.1 j : ℕ) = (θ j : ℕ)) then
                  coeff pr
                else 0) * (D (fun j : Fin d => (θ j : ℕ)) (x + Th • w) - D (fun j : Fin d => (θ j : ℕ)) x)
            else 0) := by
        refine Finset.sum_congr rfl ?_
        intro θ _
        by_cases hθ : (∑ j : Fin d, (θ j : ℕ)) = ℓ + t
        · rw [if_pos hθ, if_pos hθ]
          congr 1
          rw [Finset.sum_comm]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl ?_
          intro ν _
          refine Finset.sum_congr rfl ?_
          intro α _
          by_cases hcon : (∑ j : Fin d, (α j : ℕ)) = ℓ ∧
              (∑ j : Fin d, (ν j : ℕ)) = t ∧
              (∀ j : Fin d, (α j : ℕ) + (ν j : ℕ) = θ j)
          · rw [if_pos hcon, if_pos ⟨hcon.2.1, hcon.1, hcon.2.2⟩]
          · have hcon' : ¬ ((∑ j : Fin d, (ν j : ℕ)) = t ∧
                (∑ j : Fin d, (α j : ℕ)) = ℓ ∧
                (∀ j : Fin d, (α j : ℕ) + (ν j : ℕ) = θ j)) :=
              fun hh => hcon ⟨hh.2.1, hh.1, hh.2.2⟩
            rw [if_neg hcon, if_neg hcon']
        · rw [if_neg hθ, if_neg hθ]
      rw [hswap0]
      have hmerge :
          (∑ θ : Fin d → Fin (ℓ + t + 1),
            if (∑ j : Fin d, (θ j : ℕ)) = ℓ + t then
              (∑ pr : prTy,
                if (∑ j : Fin d, (pr.1 j : ℕ)) = t ∧
                    (∑ j : Fin d, (pr.2 j : ℕ)) = ℓ ∧
                    (∀ j : Fin d,
                      (pr.2 j : ℕ) + (pr.1 j : ℕ) = (θ j : ℕ)) then
                  coeff pr
                else 0) * (D (fun j : Fin d => (θ j : ℕ)) (x + Th • w) - D (fun j : Fin d => (θ j : ℕ)) x)
            else 0) =
          ∑ θ : Fin d → Fin (ℓ + t + 1),
            ∑ pr : prTy,
              if (∑ j : Fin d, (θ j : ℕ)) = ℓ + t ∧
                  (∑ j : Fin d, (pr.1 j : ℕ)) = t ∧
                  (∑ j : Fin d, (pr.2 j : ℕ)) = ℓ ∧
                  (∀ j : Fin d,
                    (pr.2 j : ℕ) + (pr.1 j : ℕ) = (θ j : ℕ)) then
                coeff pr * (D (fun j : Fin d => (θ j : ℕ)) (x + Th • w) - D (fun j : Fin d => (θ j : ℕ)) x)
              else 0 := by
        refine Finset.sum_congr rfl ?_
        intro θ _
        by_cases hθ : (∑ j : Fin d, (θ j : ℕ)) = ℓ + t
        · rw [if_pos hθ, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro pr _
          by_cases hp : (∑ j : Fin d, (pr.1 j : ℕ)) = t ∧
              (∑ j : Fin d, (pr.2 j : ℕ)) = ℓ ∧
              (∀ j : Fin d,
                (pr.2 j : ℕ) + (pr.1 j : ℕ) = (θ j : ℕ))
          · rw [if_pos hp, if_pos ⟨hθ, hp⟩]
          · have hnot : ¬ ((∑ j : Fin d, (θ j : ℕ)) = ℓ + t ∧
                (∑ j : Fin d, (pr.1 j : ℕ)) = t ∧
                (∑ j : Fin d, (pr.2 j : ℕ)) = ℓ ∧
                (∀ j : Fin d, (pr.2 j : ℕ) + (pr.1 j : ℕ) = (θ j : ℕ))) :=
              fun hcomb => hp hcomb.2
            rw [if_neg hp, if_neg hnot]
            simp
        · simp [hθ]
      rw [hmerge]
      have hswap :
          (∑ θ : Fin d → Fin (ℓ + t + 1),
            ∑ pr : prTy,
              if (∑ j : Fin d, (θ j : ℕ)) = ℓ + t ∧
                  (∑ j : Fin d, (pr.1 j : ℕ)) = t ∧
                  (∑ j : Fin d, (pr.2 j : ℕ)) = ℓ ∧
                  (∀ j : Fin d,
                    (pr.2 j : ℕ) + (pr.1 j : ℕ) = (θ j : ℕ)) then
                coeff pr * (D (fun j : Fin d => (θ j : ℕ)) (x + Th • w) - D (fun j : Fin d => (θ j : ℕ)) x)
              else 0) =
          ∑ pr : prTy,
            ∑ θ : Fin d → Fin (ℓ + t + 1),
              if (∑ j : Fin d, (θ j : ℕ)) = ℓ + t ∧
                  (∑ j : Fin d, (pr.1 j : ℕ)) = t ∧
                  (∑ j : Fin d, (pr.2 j : ℕ)) = ℓ ∧
                  (∀ j : Fin d,
                    (pr.2 j : ℕ) + (pr.1 j : ℕ) = (θ j : ℕ)) then
                coeff pr * (D (fun j : Fin d => (θ j : ℕ)) (x + Th • w) - D (fun j : Fin d => (θ j : ℕ)) x)
              else 0 := by
        rw [Finset.sum_comm]
      rw [hswap]
      dsimp only [pairSum]
      refine Finset.sum_congr rfl ?_
      intro pr _
      by_cases hgood : (∑ j : Fin d, (pr.1 j : ℕ)) = t ∧
          (∑ j : Fin d, (pr.2 j : ℕ)) = ℓ
      · rw [if_pos hgood]
        rcases hgood with ⟨hνsum, hαsum⟩
        let θ0 : Fin d → Fin (ℓ + t + 1) := fun j =>
          ⟨(pr.2 j : ℕ) + (pr.1 j : ℕ), by
            have h1 : (pr.1 j : ℕ) < t + 1 := (pr.1 j).2
            have h2 : (pr.2 j : ℕ) < ℓ + 1 := (pr.2 j).2
            omega⟩
        have hθ0sum : (∑ j : Fin d, (θ0 j : ℕ)) = ℓ + t := by
          dsimp only [θ0]
          rw [Finset.sum_add_distrib, hαsum, hνsum]
        rw [Finset.sum_eq_single θ0]
        · have hpred : (∑ j : Fin d, (θ0 j : ℕ)) = ℓ + t ∧
              (∑ j : Fin d, (pr.1 j : ℕ)) = t ∧
              (∑ j : Fin d, (pr.2 j : ℕ)) = ℓ ∧
              ∀ j : Fin d,
                (pr.2 j : ℕ) + (pr.1 j : ℕ) = (θ0 j : ℕ) :=
            ⟨hθ0sum, hνsum, hαsum, fun j => rfl⟩
          rw [if_pos hpred]
        · intro θ _ hne
          have hnot : ¬ ((∑ j : Fin d, (θ j : ℕ)) = ℓ + t ∧
              (∑ j : Fin d, (pr.1 j : ℕ)) = t ∧
              (∑ j : Fin d, (pr.2 j : ℕ)) = ℓ ∧
              (∀ j : Fin d, (pr.2 j : ℕ) + (pr.1 j : ℕ) = (θ j : ℕ))) := by
            intro hp
            apply hne
            funext j
            apply Fin.ext
            exact (hp.2.2.2 j).symm
          rw [if_neg hnot]
        · intro hnot
          exact absurd (Finset.mem_univ θ0) hnot
      · rw [if_neg hgood]
        refine Finset.sum_eq_zero ?_
        intro θ _
        have hnot : ¬ ((∑ j : Fin d, (θ j : ℕ)) = ℓ + t ∧
            (∑ j : Fin d, (pr.1 j : ℕ)) = t ∧
            (∑ j : Fin d, (pr.2 j : ℕ)) = ℓ ∧
            (∀ j : Fin d, (pr.2 j : ℕ) + (pr.1 j : ℕ) = (θ j : ℕ))) :=
          fun hp => hgood ⟨hp.2.1, hp.2.2.1⟩
        rw [if_neg hnot]
    exact hL.trans hR.symm
  have hQV_bound : ∀ᵐ ω ∂μ,
      |QV ω| ≤ Kconst * Sroot * (lpNorm 2 (V ω) ^ t * lpNorm p (V ω) ^ γ) := by
    filter_upwards [hΘ_prop] with ω hω
    rcases hω with ⟨hV0, hV1, _, _, _, _⟩
    have hnorm := hlp_smul_le (ΘV ω) (V ω) hV0 hV1
    have hthm := homogeneous_taylor_coefficient_bound_aa810a9a d hd A hA p hp η σ γ
      hη hσ hγ0 hγ1 ℓ t (Z ω) (ΘV ω • V ω) (V ω) hnorm δ
    have hQVeq : QV ω = multiSum (ℓ + t) (fun θ : Fin d → ℕ =>
        (∑ α : Fin d → Fin (ℓ + 1), ∑ ν : Fin d → Fin (t + 1),
          if (∑ j : Fin d, (α j : ℕ)) = ℓ ∧
              (∑ j : Fin d, (ν j : ℕ)) = t ∧
              (∀ j : Fin d, (α j : ℕ) + (ν j : ℕ) = θ j) then
            δ (fun j : Fin d => (α j : ℕ)) *
                multiMono (fun j : Fin d => (ν j : ℕ)) (V ω) /
              (multiFact (fun j : Fin d => (α j : ℕ)) *
                multiFact (fun j : Fin d => (ν j : ℕ)))
          else 0) *
        (D θ (Z ω + ΘV ω • V ω) - D θ (Z ω))) := by
      exact hconv (V ω) (ΘV ω) (Z ω)
    rw [hQVeq]
    rw [hDq_sum]
    have hRhs : ((2 / σ) ^ (ℓ + t) *
          (lpNorm 2 (V ω) ^ t * lpNorm p (V ω) ^ γ) /
          (Real.sqrt (Nat.factorial t : ℝ) * η ^ γ)) *
          Real.sqrt (multiSum ℓ (fun α : Fin d → ℕ =>
            (δ α) ^ 2 / multiFact α)) =
        Kconst * Sroot *
          (lpNorm 2 (V ω) ^ t * lpNorm p (V ω) ^ γ) := by
      dsimp only [Kconst, Sroot]
      ring
    simpa [hRhs, Dq] using hthm
  have hQU_bound : ∀ᵐ ω ∂μ,
      |QU ω| ≤ Kconst * Sroot * (lpNorm 2 (U ω) ^ t * lpNorm p (U ω) ^ γ) := by
    filter_upwards [hΘ_prop] with ω hω
    rcases hω with ⟨_, _, hU0, hU1, _, _⟩
    have hnorm := hlp_smul_le (ΘU ω) (U ω) hU0 hU1
    have hthm := homogeneous_taylor_coefficient_bound_aa810a9a d hd A hA p hp η σ γ
      hη hσ hγ0 hγ1 ℓ t (Z ω) (ΘU ω • U ω) (U ω) hnorm δ
    have hQUeq : QU ω = multiSum (ℓ + t) (fun θ : Fin d → ℕ =>
        (∑ α : Fin d → Fin (ℓ + 1), ∑ ν : Fin d → Fin (t + 1),
          if (∑ j : Fin d, (α j : ℕ)) = ℓ ∧
              (∑ j : Fin d, (ν j : ℕ)) = t ∧
              (∀ j : Fin d, (α j : ℕ) + (ν j : ℕ) = θ j) then
            δ (fun j : Fin d => (α j : ℕ)) *
                multiMono (fun j : Fin d => (ν j : ℕ)) (U ω) /
              (multiFact (fun j : Fin d => (α j : ℕ)) *
                multiFact (fun j : Fin d => (ν j : ℕ)))
          else 0) *
        (D θ (Z ω + ΘU ω • U ω) - D θ (Z ω))) := by
      exact hconv (U ω) (ΘU ω) (Z ω)
    rw [hQUeq]
    rw [hDq_sum]
    have hRhs : ((2 / σ) ^ (ℓ + t) *
          (lpNorm 2 (U ω) ^ t * lpNorm p (U ω) ^ γ) /
          (Real.sqrt (Nat.factorial t : ℝ) * η ^ γ)) *
          Real.sqrt (multiSum ℓ (fun α : Fin d → ℕ =>
            (δ α) ^ 2 / multiFact α)) =
        Kconst * Sroot *
          (lpNorm 2 (U ω) ^ t * lpNorm p (U ω) ^ γ) := by
      dsimp only [Kconst, Sroot]
      ring
    simpa [hRhs, Dq] using hthm
  have hQV_int : Integrable QV μ := by
    refine Integrable.mono' (hV_weight_int.const_mul (Kconst * Sroot))
      hQV_meas.aestronglyMeasurable ?_
    filter_upwards [hQV_bound] with ω hω
    simpa [Real.norm_eq_abs] using hω
  have hQU_int : Integrable QU μ := by
    refine Integrable.mono' (hU_weight_int.const_mul (Kconst * Sroot))
      hQU_meas.aestronglyMeasurable ?_
    filter_upwards [hQU_bound] with ω hω
    simpa [Real.norm_eq_abs] using hω
  let L2 : Ω → ℝ := fun ω =>
    multiSum ℓ (fun α : Fin d → ℕ =>
      (δ α / multiFact α) *
        (D α ((Z + V) ω) - D α ((Z + U) ω)))
  have hL2_meas : AEStronglyMeasurable L2 μ := by
    dsimp only [L2, multiSum]
    have hsum_meas : Measurable (fun ω : Ω =>
        ∑ β : Fin d → Fin (ℓ + 1),
          if (∑ j : Fin d, (β j : ℕ)) = ℓ then
            (δ (fun j : Fin d => (β j : ℕ)) /
                multiFact (fun j : Fin d => (β j : ℕ))) *
              (D (fun j : Fin d => (β j : ℕ)) ((Z + V) ω) -
                D (fun j : Fin d => (β j : ℕ)) ((Z + U) ω))
          else 0) := by
      refine Finset.measurable_sum (s := Finset.univ) ?_
      intro β _
      by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = ℓ
      · simp only [if_pos hβ]
        exact measurable_const.mul
          (((hD_meas (fun j : Fin d => (β j : ℕ))).comp (hZ_meas.add hV_meas)).sub
            ((hD_meas (fun j : Fin d => (β j : ℕ))).comp (hZ_meas.add hU_meas)))
      · simp only [if_neg hβ]
        exact measurable_const
    exact hsum_meas.aestronglyMeasurable
  have hL2_int : Integrable L2 μ := by
    let CL : ℝ := ∑ β : Fin d → Fin (ℓ + 1),
      |δ (fun j : Fin d => (β j : ℕ)) /
          multiFact (fun j : Fin d => (β j : ℕ))| *
        (((1 / σ ^ (∑ j : Fin d, (β j : ℕ))) *
            Real.sqrt (multiFact (fun j : Fin d => (β j : ℕ)))) +
          ((1 / σ ^ (∑ j : Fin d, (β j : ℕ))) *
            Real.sqrt (multiFact (fun j : Fin d => (β j : ℕ)))))
    have hCL0 : 0 ≤ CL := by
      dsimp only [CL]
      positivity
    refine MeasureTheory.Integrable.of_bound hL2_meas CL ?_
    filter_upwards with ω
    dsimp only [L2, multiSum]
    rw [Real.norm_eq_abs]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [show CL = ∑ β : Fin d → Fin (ℓ + 1),
      |δ (fun j : Fin d => (β j : ℕ)) /
          multiFact (fun j : Fin d => (β j : ℕ))| *
        (((1 / σ ^ (∑ j : Fin d, (β j : ℕ))) *
            Real.sqrt (multiFact (fun j : Fin d => (β j : ℕ)))) +
          ((1 / σ ^ (∑ j : Fin d, (β j : ℕ))) *
            Real.sqrt (multiFact (fun j : Fin d => (β j : ℕ))))) from rfl]
    refine Finset.sum_le_sum ?_
    intro β _
    by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = ℓ
    · simp only [if_pos hβ, abs_mul]
      let αβ : Fin d → ℕ := fun j => (β j : ℕ)
      have hdiff : |D αβ ((Z + V) ω) - D αβ ((Z + U) ω)| ≤
          |D αβ ((Z + V) ω)| + |D αβ ((Z + U) ω)| := abs_sub _ _
      have h1 := hD_bound αβ ((Z + V) ω)
      have h2 := hD_bound αβ ((Z + U) ω)
      exact le_trans (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (abs_nonneg _))
    · simp only [if_neg hβ, abs_zero]
      positivity
  have hFt_int : Integrable Ft μ := by
    have hFeq : Ft =ᵐ[μ] fun ω => L2 ω - QV ω + QU ω := by
      filter_upwards [hdecomp_ae] with ω hω
      linarith
    exact ((hL2_int.sub hQV_int).add hQU_int).congr hFeq.symm
  have hAbsV_int : Integrable (fun ω : Ω => |QV ω|) μ := hQV_int.abs
  have hAbsU_int : Integrable (fun ω : Ω => |QU ω|) μ := hQU_int.abs
  have hweights_int : Integrable (fun ω : Ω =>
      lpNorm 2 (V ω) ^ t * lpNorm p (V ω) ^ γ +
        lpNorm 2 (U ω) ^ t * lpNorm p (U ω) ^ γ) μ :=
    hV_weight_int.add hU_weight_int
  have hmain :
      (∫ ω : Ω, L2 ω ∂μ) ≤
        Kconst * Sroot * (∫ ω : Ω,
          (lpNorm 2 (V ω) ^ t * lpNorm p (V ω) ^ γ +
            lpNorm 2 (U ω) ^ t * lpNorm p (U ω) ^ γ) ∂μ) := by
    have hEq1 : (∫ ω : Ω, L2 ω ∂μ) =
        ∫ ω : Ω, (Ft ω + QV ω - QU ω) ∂μ :=
      integral_congr_ae hdecomp_ae
    have hEq2 : (∫ ω : Ω, (Ft ω + QV ω - QU ω) ∂μ) =
        (∫ ω : Ω, QV ω ∂μ) - ∫ ω : Ω, QU ω ∂μ := by
      rw [MeasureTheory.integral_sub (f := fun ω : Ω => Ft ω + QV ω) (g := QU)
          (hFt_int.add hQV_int) hQU_int,
        MeasureTheory.integral_add (f := Ft) (g := QV) hFt_int hQV_int,
        hFt_zero]
      ring
    have hAbsSum_int : Integrable (fun ω : Ω => |QV ω| + |QU ω|) μ :=
      hAbsV_int.add hAbsU_int
    have hStep : (∫ ω : Ω, QV ω ∂μ) - ∫ ω : Ω, QU ω ∂μ ≤
        ∫ ω : Ω, (|QV ω| + |QU ω|) ∂μ := by
      have h1 : (∫ ω : Ω, QV ω ∂μ) ≤ ∫ ω : Ω, |QV ω| ∂μ := by
        refine MeasureTheory.integral_mono hQV_int hAbsV_int ?_
        intro ω
        exact le_abs_self _
      have h2 : (∫ ω : Ω, -QU ω ∂μ) ≤ ∫ ω : Ω, |QU ω| ∂μ := by
        refine MeasureTheory.integral_mono hQU_int.neg hAbsU_int ?_
        intro ω
        exact neg_le_abs _
      rw [MeasureTheory.integral_neg] at h2
      rw [MeasureTheory.integral_add hAbsV_int hAbsU_int]
      linarith
    have hBoundInt : (∫ ω : Ω, (|QV ω| + |QU ω|) ∂μ) ≤
        ∫ ω : Ω, Kconst * Sroot *
          (lpNorm 2 (V ω) ^ t * lpNorm p (V ω) ^ γ +
            lpNorm 2 (U ω) ^ t * lpNorm p (U ω) ^ γ) ∂μ := by
      refine MeasureTheory.integral_mono_ae hAbsSum_int ?_ ?_
      · exact (hweights_int.const_mul (Kconst * Sroot))
      · filter_upwards [hQV_bound, hQU_bound] with ω hV hU
        calc
          |QV ω| + |QU ω| ≤
              Kconst * Sroot * (lpNorm 2 (V ω) ^ t * lpNorm p (V ω) ^ γ) +
                Kconst * Sroot * (lpNorm 2 (U ω) ^ t * lpNorm p (U ω) ^ γ) :=
              add_le_add hV hU
          _ = Kconst * Sroot *
              (lpNorm 2 (V ω) ^ t * lpNorm p (V ω) ^ γ +
                lpNorm 2 (U ω) ^ t * lpNorm p (U ω) ^ γ) := by ring
    have hFac : (∫ ω : Ω, Kconst * Sroot *
          (lpNorm 2 (V ω) ^ t * lpNorm p (V ω) ^ γ +
            lpNorm 2 (U ω) ^ t * lpNorm p (U ω) ^ γ) ∂μ) =
        Kconst * Sroot * (∫ ω : Ω,
          (lpNorm 2 (V ω) ^ t * lpNorm p (V ω) ^ γ +
            lpNorm 2 (U ω) ^ t * lpNorm p (U ω) ^ γ) ∂μ) :=
      MeasureTheory.integral_const_mul _ _
    rw [hEq1, hEq2]
    exact le_trans hStep (le_trans hBoundInt (le_of_eq hFac))
  have hdelta_eq : δ = fun α => deltaI X Y μ α i := rfl
  have hRw : (∫ ω : Ω,
      multiSum ℓ (fun α : Fin d → ℕ =>
        (deltaI X Y μ α i / multiFact α) *
          (D α (W i ω) - D α (W j ω))) ∂μ) =
      ∫ ω : Ω, L2 ω ∂μ := by
    rw [hint_rewrite]
  rw [hRw]
  simpa [Kconst, Sroot, δ] using hmain
  /- @proof-region region.target-node.session.7b58e9e6227e7ea7 end -/

end Statlib.Imported

