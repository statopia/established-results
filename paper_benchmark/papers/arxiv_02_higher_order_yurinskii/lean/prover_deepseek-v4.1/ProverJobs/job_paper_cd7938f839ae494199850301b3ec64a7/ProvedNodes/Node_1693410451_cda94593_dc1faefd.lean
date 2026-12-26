import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base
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
theorem multi_partial_deriv_eq_weighted_iterated_fderiv_cda94593 : ∀ (d : ℕ) (hd : 1 ≤ d) (q : ℕ) (θ : Fin d → ℕ)
    (htheta : (∑ j : Fin d, θ j) = q)
    (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f)
    (x : Fin d → ℝ),
    PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
        θ f x =
      (Statlib.Imported.multiFact θ / (Nat.factorial q : ℝ)) *
        ∑ v : Fin q → Fin d,
          (if ∀ j : Fin d,
              (Finset.univ.filter (fun k : Fin q => v k = j)).card = θ j then
            (iteratedFDeriv ℝ q f x)
              (fun k : Fin q =>
                (Pi.single (v k) (1 : ℝ) : Fin d → ℝ))
          else 0) := by
  /- @proof-region region.target-node.session.c3329bca35c1d092 begin -/
  intro d hd q θ htheta f hf x
  have h_iter : ∀ (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
      ContDiff ℝ ⊤ g →
      ∀ (y : Fin d → ℝ),
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
            l g y =
          (iteratedFDeriv ℝ l.length g y)
            (fun k : Fin l.length =>
              (Pi.single (l.get (Fin.rev k)) (1 : ℝ) : Fin d → ℝ)) := by
    intro l
    induction l with
    | nil =>
        intro g hg y
        simp [PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv,
          iteratedFDeriv_zero_apply]
    | cons j rest ih =>
        intro g hg y
        have hg_deriv : ContDiff ℝ ⊤ (fderiv ℝ g) := by
          simpa using hg.fderiv_right (m := ⊤) (by simp)
        have hg_coord : ContDiff ℝ ⊤
            (fun z => (fderiv ℝ g z) (Pi.single j (1 : ℝ))) := by
          exact hg_deriv.clm_apply contDiff_const
        change PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
            rest (fun z => (fderiv ℝ g z) (Pi.single j (1 : ℝ))) y =
          (iteratedFDeriv ℝ (rest.length + 1) g y)
            (fun k : Fin (rest.length + 1) =>
              (Pi.single ((j :: rest).get (Fin.rev k)) (1 : ℝ) : Fin d → ℝ))
        rw [ih (fun z => (fderiv ℝ g z) (Pi.single j (1 : ℝ))) hg_coord y]
        let w : Fin (rest.length + 1) → (Fin d → ℝ) :=
          fun k => Pi.single ((j :: rest).get (Fin.rev k)) (1 : ℝ)
        change (iteratedFDeriv ℝ rest.length
            (fun z => (fderiv ℝ g z) (Pi.single j (1 : ℝ))) y)
              (fun k : Fin rest.length =>
                (Pi.single (rest.get (Fin.rev k)) (1 : ℝ) : Fin d → ℝ)) =
            (iteratedFDeriv ℝ (rest.length + 1) g y) w
        rw [iteratedFDeriv_succ_apply_right (f := g) (x := y) (n := rest.length) w]
        have hinit : Fin.init w = fun k : Fin rest.length =>
            (Pi.single (rest.get (Fin.rev k)) (1 : ℝ) : Fin d → ℝ) := by
          funext k
          have hk := k.isLt
          have hidx : rest.length - k.val =
              (rest.length - (k.val + 1)) + 1 := by omega
          simp [w, Fin.init, Fin.rev, hidx]
        have hlast : w (Fin.last rest.length) =
            (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
          simp [w, Fin.rev]
        rw [hinit, hlast]
        let ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply (𝕜 := ℝ) (E := Fin d → ℝ) (Fₗ := ℝ)
            (Pi.single j (1 : ℝ))
        have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_left
          (𝕜 := ℝ) (x := y) (n := ⊤)
          (f := fun z => fderiv ℝ g z) ev hg_deriv.contDiffAt
          (i := rest.length) le_top
        change (iteratedFDeriv ℝ rest.length
            (ev ∘ (fun z => fderiv ℝ g z)) y)
              (fun k : Fin rest.length =>
                (Pi.single (rest.get (Fin.rev k)) (1 : ℝ) : Fin d → ℝ)) =
            (iteratedFDeriv ℝ rest.length
              (fun z => fderiv ℝ g z) y
              (fun k : Fin rest.length =>
                (Pi.single (rest.get (Fin.rev k)) (1 : ℝ) : Fin d → ℝ)))
              (Pi.single j (1 : ℝ))
        rw [hcomp]
        rfl
  have list_sum_finRange : ∀ (n : ℕ) (g : Fin n → ℕ),
      (List.map g (List.finRange n)).sum = ∑ i, g i := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        intro g
        rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
        congr 1
        simpa [List.map_map, Function.comp_def] using ih (fun i : Fin n => g i.succ)
  have hword_len :
      (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord θ).length = q := by
    rw [← htheta]
    simp [PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord,
      list_sum_finRange]
  let w0 : Fin q → Fin d := fun k =>
    (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord θ).get
      (Fin.rev (Fin.cast hword_len.symm k))
  have hcanon :
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
          θ f x =
        (iteratedFDeriv ℝ q f x)
          (fun k : Fin q =>
            (Pi.single (w0 k) (1 : ℝ) : Fin d → ℝ)) := by
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
    rw [h_iter (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord θ)
      f hf x]
    have hcast : ∀ {n m : ℕ} (h : n = m)
        (v : Fin n → (Fin d → ℝ)),
        iteratedFDeriv ℝ n f x v =
          iteratedFDeriv ℝ m f x (fun k : Fin m => v (Fin.cast h.symm k)) := by
      intro n m h v
      cases h
      rfl
    simpa [w0] using
      (hcast hword_len
        (fun k : Fin
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord θ).length =>
          (Pi.single
            ((PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord θ).get
              (Fin.rev k)) (1 : ℝ) : Fin d → ℝ)))
  have list_pos_count : ∀ (l : List (Fin d)) (j : Fin d),
      (Finset.univ.filter (fun i : Fin l.length => l.get i = j)).card =
        List.count j l := by
    intro l
    induction l with
    | nil =>
        intro j
        simp
    | cons a t ih =>
        intro j
        rw [Finset.card_filter]
        change (∑ i : Fin (t.length + 1),
          if (a :: t).get i = j then (1 : ℕ) else 0) = List.count j (a :: t)
        rw [Fin.sum_univ_succ]
        have hget0 : (a :: t).get ⟨0, by simp⟩ = a := rfl
        have hgetsucc : ∀ i : Fin t.length, (a :: t).get i.succ = t.get i := fun _ => rfl
        simp only [hget0, hgetsucc]
        rw [← Finset.card_filter, ih j]
        rw [List.count_cons]
        simp [beq_iff_eq, Nat.add_comm]
  have hcount_word : ∀ j : Fin d,
      List.count j (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord θ) = θ j := by
    intro j
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord
    rw [List.count_flatMap]
    have hmap :
        (List.map ((List.count j) ∘
          (fun i : Fin d => List.replicate (θ i) i)) (List.finRange d)).sum =
          ∑ i : Fin d, (if (i == j) = true then θ i else 0) := by
      rw [list_sum_finRange]
      apply Finset.sum_congr rfl
      intro i _
      simp [List.count_replicate]
    rw [hmap]
    simp [beq_iff_eq]
  have hcount_w0 : ∀ j : Fin d,
      (Finset.univ.filter (fun k : Fin q => w0 k = j)).card = θ j := by
    intro j
    have hcard :
        (Finset.univ.filter (fun k : Fin q => w0 k = j)).card =
          (Finset.univ.filter (fun i : Fin
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord θ).length =>
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord θ).get i = j)).card := by
      refine Finset.card_bij'
        (fun k _ => Fin.rev (Fin.cast hword_len.symm k))
        (fun i _ => Fin.cast hword_len (Fin.rev i)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨Finset.mem_univ _, by simpa [w0] using hk.2⟩
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        have hval :
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord θ).length -
              ((PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord θ).length -
                (i.val + 1) + 1) = i.val := by
          have := i.isLt
          omega
        exact ⟨Finset.mem_univ _, by simpa [w0, hval] using hi.2⟩
      · intro k _
        simp
      · intro i _
        simp
    rw [hcard, list_pos_count, hcount_word j]
  have perm_of_fiber_eq : ∀ (u v : Fin q → Fin d),
      (∀ j : Fin d,
        (Finset.univ.filter (fun k : Fin q => u k = j)).card =
        (Finset.univ.filter (fun k : Fin q => v k = j)).card) →
      ∃ σ : Equiv.Perm (Fin q), ∀ k : Fin q, v (σ k) = u k := by
    intro u v huv
    classical
    let e (j : Fin d) : {k : Fin q // u k = j} ≃ {k : Fin q // v k = j} :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        simpa using huv j)
    let eSigma : (Σ j : Fin d, {k : Fin q // u k = j}) ≃
        (Σ j : Fin d, {k : Fin q // v k = j}) :=
      Equiv.sigmaCongrRight e
    let σ : Equiv.Perm (Fin q) :=
      (Equiv.sigmaFiberEquiv u).symm.trans (eSigma.trans (Equiv.sigmaFiberEquiv v))
    refine ⟨σ, ?_⟩
    intro k
    simpa [σ, eSigma, e] using
      (e (u k) ⟨k, rfl⟩).property
  have hterm_const : ∀ (v : Fin q → Fin d),
      (∀ j : Fin d,
        (Finset.univ.filter (fun k : Fin q => v k = j)).card = θ j) →
      (iteratedFDeriv ℝ q f x)
          (fun k : Fin q => (Pi.single (v k) (1 : ℝ) : Fin d → ℝ)) =
        (iteratedFDeriv ℝ q f x)
          (fun k : Fin q => (Pi.single (w0 k) (1 : ℝ) : Fin d → ℝ)) := by
    intro v hv
    have hcards : ∀ j : Fin d,
        (Finset.univ.filter (fun k : Fin q => w0 k = j)).card =
        (Finset.univ.filter (fun k : Fin q => v k = j)).card := by
      intro j
      exact (hcount_w0 j).trans (hv j).symm
    obtain ⟨σ, hσ⟩ := perm_of_fiber_eq w0 v hcards
    have hsym := ContDiffAt.iteratedFDeriv_comp_perm
      (𝕜 := ℝ) (f := f) (x := x) hf.contDiffAt
      (fun k : Fin q => (Pi.single (v k) (1 : ℝ) : Fin d → ℝ)) σ
    have hvec : (fun k : Fin q =>
          (Pi.single (v k) (1 : ℝ) : Fin d → ℝ)) ∘ σ =
        (fun k : Fin q => (Pi.single (w0 k) (1 : ℝ) : Fin d → ℝ)) := by
      funext k
      simp [Function.comp_def, hσ k]
    simpa [hvec] using hsym.symm
  have card_fiber_snoc : ∀ (n : ℕ) (u : Fin n → Fin d) (x j : Fin d),
      (Finset.univ.filter
        (fun k : Fin (n + 1) =>
          (Fin.snoc (α := fun _ : Fin (n + 1) => Fin d) u x) k = j)).card =
        (Finset.univ.filter (fun k : Fin n => u k = j)).card +
          (if x = j then 1 else 0) := by
    intro n u x j
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  have remove_last_card : ∀ (n : ℕ) (θ : Fin d → ℕ) (j : Fin d),
      0 < θ j →
      ((Finset.univ.filter (fun v : Fin (n + 1) → Fin d =>
          ∀ i : Fin d,
            (Finset.univ.filter (fun k : Fin (n + 1) => v k = i)).card = θ i)).filter
        (fun v => v (Fin.last n) = j)).card =
      (Finset.univ.filter (fun u : Fin n → Fin d =>
          ∀ i : Fin d,
            (Finset.univ.filter (fun k : Fin n => u k = i)).card =
              (if i = j then θ i - 1 else θ i))).card := by
    intro n θ j hj
    refine Finset.card_bij'
      (fun v _ => Fin.init v)
      (fun u _ => Fin.snoc (α := fun _ : Fin (n + 1) => Fin d) u j) ?_ ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨hvS, hlast⟩ := hv
      rw [Finset.mem_filter] at hvS
      obtain ⟨_, hcounts⟩ := hvS
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro i
      have hcnt := card_fiber_snoc n (Fin.init v) (v (Fin.last n)) i
      have hrepr : Fin.snoc (α := fun _ : Fin (n + 1) => Fin d)
          (Fin.init v) (v (Fin.last n)) = v := Fin.snoc_init_self v
      rw [hrepr] at hcnt
      have hvi : (Finset.univ.filter (fun k : Fin (n + 1) => v k = i)).card = θ i := hcounts i
      rw [hvi] at hcnt
      by_cases hij : i = j
      · subst hij
        simp only [hlast, if_true, hj] at hcnt ⊢
        omega
      · have hne : v (Fin.last n) ≠ i := by
          intro h
          exact hij (h.symm.trans hlast)
        simp only [hne, hij, if_false, add_zero] at hcnt ⊢
        exact hcnt.symm
    · intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨_, hcounts⟩ := hu
      rw [Finset.mem_filter]
      constructor
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro i
        have hcnt := card_fiber_snoc n u j i
        have hui : (Finset.univ.filter (fun k : Fin n => u k = i)).card =
            (if i = j then θ i - 1 else θ i) := hcounts i
        rw [hui] at hcnt
        by_cases hij : i = j
        · subst hij
          simp only [if_true, hj] at hcnt ⊢
          omega
        · have hne : j ≠ i := fun h => hij h.symm
          simp only [hij, hne, if_false] at hcnt ⊢
          exact hcnt
      · simp [Fin.snoc_last]
    · intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨_, hlast⟩ := hv
      calc
        Fin.snoc (α := fun _ : Fin (n + 1) => Fin d) (Fin.init v) j =
            Fin.snoc (α := fun _ : Fin (n + 1) => Fin d) (Fin.init v)
              (v (Fin.last n)) := by rw [hlast]
        _ = v := Fin.snoc_init_self v
    · intro u _
      exact Fin.init_snoc (α := fun _ : Fin (n + 1) => Fin d) j u
  have sum_dec : ∀ (θ : Fin d → ℕ) (j : Fin d), 0 < θ j →
      (∑ i : Fin d, (if i = j then θ i - 1 else θ i)) =
        (∑ i : Fin d, θ i) - 1 := by
    intro θ j hj
    rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ j)]
    have hrest :
        (∑ x ∈ Finset.univ \ {j}, (if x = j then θ x - 1 else θ x)) =
          ∑ x ∈ Finset.univ \ {j}, θ x := by
      apply Finset.sum_congr rfl
      intro x hx
      simp at hx
      simp [hx]
    have hjterm : (if j = j then θ j - 1 else θ j) = θ j - 1 := by simp
    rw [hjterm, hrest]
    have hsum := Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ j) θ
    omega
  have prod_dec : ∀ (θ : Fin d → ℕ) (j : Fin d), 0 < θ j →
      (∏ i : Fin d, Nat.factorial (θ i)) =
        θ j * (∏ i : Fin d,
          Nat.factorial (if i = j then θ i - 1 else θ i)) := by
    intro θ j hj
    rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ j)
      (fun i => Nat.factorial (θ i))]
    have hrest :
        (∏ x ∈ Finset.univ \ {j}, Nat.factorial (θ x)) =
          ∏ x ∈ Finset.univ \ {j},
            Nat.factorial (if x = j then θ x - 1 else θ x) := by
      apply Finset.prod_congr rfl
      intro x hx
      simp at hx
      simp [hx]
    rw [hrest]
    rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ j)
      (fun i => Nat.factorial (if i = j then θ i - 1 else θ i))]
    have htj : Nat.factorial (θ j) = θ j * Nat.factorial (θ j - 1) := by
      have h := Nat.factorial_succ (θ j - 1)
      have hθ : θ j - 1 + 1 = θ j := by omega
      rwa [hθ] at h
    have hjterm : (if j = j then θ j - 1 else θ j) = θ j - 1 := by simp
    rw [hjterm, htj]
    ring
  have fiber_count_mul : ∀ (n : ℕ) (θ : Fin d → ℕ),
      (∑ j : Fin d, θ j) = n →
      (Finset.univ.filter (fun v : Fin n → Fin d =>
        ∀ j : Fin d,
          (Finset.univ.filter (fun k : Fin n => v k = j)).card = θ j)).card *
        (∏ j : Fin d, Nat.factorial (θ j)) = Nat.factorial n := by
    intro n
    induction n with
    | zero =>
        intro θ hsum
        have hzero : ∀ j : Fin d, θ j = 0 := by
          intro j
          have hle : θ j ≤ ∑ i : Fin d, θ i :=
            Finset.single_le_sum (fun i _ => Nat.zero_le (θ i)) (Finset.mem_univ j)
          omega
        simp [hzero]
    | succ n ih =>
        intro θ hsum
        let S : Finset (Fin (n + 1) → Fin d) :=
          Finset.univ.filter (fun v =>
            ∀ j : Fin d,
              (Finset.univ.filter (fun k : Fin (n + 1) => v k = j)).card = θ j)
        have hsplit : S.card = ∑ j : Fin d,
            (S.filter (fun v : Fin (n + 1) → Fin d =>
              v (Fin.last n) = j)).card := by
          have h := Finset.card_eq_sum_card_fiberwise
            (s := S) (t := Finset.univ)
            (f := fun v : Fin (n + 1) → Fin d => v (Fin.last n))
            (by intro v _; simp)
          simpa using h
        have hterm : ∀ j : Fin d,
            (S.filter (fun v : Fin (n + 1) → Fin d =>
              v (Fin.last n) = j)).card =
              if 0 < θ j then
                (Finset.univ.filter (fun u : Fin n → Fin d =>
                  ∀ i : Fin d,
                    (Finset.univ.filter (fun k : Fin n => u k = i)).card =
                      (if i = j then θ i - 1 else θ i))).card
              else 0 := by
          intro j
          by_cases hj : 0 < θ j
          · rw [if_pos hj]
            simpa [S] using remove_last_card n θ j hj
          · rw [if_neg hj]
            have hθj : θ j = 0 := by omega
            have hcard0 :
                (S.filter (fun v : Fin (n + 1) → Fin d =>
                  v (Fin.last n) = j)).card = 0 := by
              by_contra hne
              have hpos0 : 0 <
                  (S.filter (fun v : Fin (n + 1) → Fin d =>
                    v (Fin.last n) = j)).card := Nat.pos_of_ne_zero hne
              obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos0
              rw [Finset.mem_filter] at hv
              obtain ⟨hvS, hlast⟩ := hv
              rw [Finset.mem_filter] at hvS
              have hcardj := hvS.2 j
              rw [hθj] at hcardj
              have hmem : Fin.last n ∈
                  Finset.univ.filter (fun k : Fin (n + 1) => v k = j) := by
                simp [hlast]
              have hpos : 0 <
                  (Finset.univ.filter (fun k : Fin (n + 1) => v k = j)).card :=
                Finset.card_pos.mpr ⟨Fin.last n, hmem⟩
              omega
            rw [hcard0]
        have hsum_decomp : S.card = ∑ j : Fin d,
            if 0 < θ j then
              (Finset.univ.filter (fun u : Fin n → Fin d =>
                ∀ i : Fin d,
                  (Finset.univ.filter (fun k : Fin n => u k = i)).card =
                    (if i = j then θ i - 1 else θ i))).card
            else 0 := by
          rw [hsplit]
          apply Finset.sum_congr rfl
          intro j _
          exact hterm j
        rw [hsum_decomp, Finset.sum_mul]
        have hstep_terms :
            (∑ j : Fin d,
              (if 0 < θ j then
                (Finset.univ.filter (fun u : Fin n → Fin d =>
                  ∀ i : Fin d,
                    (Finset.univ.filter (fun k : Fin n => u k = i)).card =
                      (if i = j then θ i - 1 else θ i))).card
              else 0) * (∏ i : Fin d, Nat.factorial (θ i))) =
            ∑ j : Fin d, Nat.factorial n * θ j := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : 0 < θ j
          · rw [if_pos hj]
            let decj : Fin d → ℕ := fun i => if i = j then θ i - 1 else θ i
            have hsum_decj : (∑ i : Fin d, decj i) = n := by
              have h := sum_dec θ j hj
              dsimp only [decj]
              omega
            have hIH := ih decj hsum_decj
            have hP := prod_dec θ j hj
            calc
              (Finset.univ.filter (fun u : Fin n → Fin d =>
                  ∀ i : Fin d,
                    (Finset.univ.filter (fun k : Fin n => u k = i)).card =
                      (if i = j then θ i - 1 else θ i))).card *
                  (∏ i : Fin d, Nat.factorial (θ i)) =
                (Finset.univ.filter (fun u : Fin n → Fin d =>
                  ∀ i : Fin d,
                    (Finset.univ.filter (fun k : Fin n => u k = i)).card =
                      (if i = j then θ i - 1 else θ i))).card *
                  (θ j * (∏ i : Fin d,
                    Nat.factorial (if i = j then θ i - 1 else θ i))) := by
                    rw [hP]
              _ = ((Finset.univ.filter (fun u : Fin n → Fin d =>
                  ∀ i : Fin d,
                    (Finset.univ.filter (fun k : Fin n => u k = i)).card =
                      (if i = j then θ i - 1 else θ i))).card *
                  (∏ i : Fin d,
                    Nat.factorial (if i = j then θ i - 1 else θ i))) * θ j := by
                    ring
              _ = Nat.factorial n * θ j := by
                    rw [show
                      (Finset.univ.filter (fun u : Fin n → Fin d =>
                        ∀ i : Fin d,
                          (Finset.univ.filter (fun k : Fin n => u k = i)).card =
                            (if i = j then θ i - 1 else θ i))).card *
                        (∏ i : Fin d,
                          Nat.factorial (if i = j then θ i - 1 else θ i)) =
                          Nat.factorial n from hIH]
          · rw [if_neg hj]
            have hθj : θ j = 0 := by omega
            simp [hθj]
        rw [hstep_terms, ← Finset.mul_sum, hsum, Nat.factorial_succ, Nat.mul_comm]
  let N : ℕ := (Finset.univ.filter (fun v : Fin q → Fin d =>
    ∀ j : Fin d,
      (Finset.univ.filter (fun k : Fin q => v k = j)).card = θ j)).card
  let Dw0 : ℝ := (iteratedFDeriv ℝ q f x)
    (fun k : Fin q => (Pi.single (w0 k) (1 : ℝ) : Fin d → ℝ))
  have hNmul : N * (∏ j : Fin d, Nat.factorial (θ j)) = Nat.factorial q := by
    dsimp [N]
    exact fiber_count_mul q θ htheta
  have hsum_eval :
      (∑ v : Fin q → Fin d,
        if ∀ j : Fin d,
            (Finset.univ.filter (fun k : Fin q => v k = j)).card = θ j then
          (iteratedFDeriv ℝ q f x)
            (fun k : Fin q => (Pi.single (v k) (1 : ℝ) : Fin d → ℝ))
        else 0) = (N : ℝ) * Dw0 := by
    calc
      (∑ v : Fin q → Fin d,
        if ∀ j : Fin d,
            (Finset.univ.filter (fun k : Fin q => v k = j)).card = θ j then
          (iteratedFDeriv ℝ q f x)
            (fun k : Fin q => (Pi.single (v k) (1 : ℝ) : Fin d → ℝ))
        else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin q → Fin d =>
            ∀ j : Fin d,
              (Finset.univ.filter (fun k : Fin q => v k = j)).card = θ j),
            (iteratedFDeriv ℝ q f x)
              (fun k : Fin q => (Pi.single (v k) (1 : ℝ) : Fin d → ℝ)) := by
            rw [← Finset.sum_filter]
      _ = ∑ _v ∈ Finset.univ.filter (fun v : Fin q → Fin d =>
            ∀ j : Fin d,
              (Finset.univ.filter (fun k : Fin q => v k = j)).card = θ j),
            Dw0 := by
            apply Finset.sum_congr rfl
            intro v hv
            exact hterm_const v (Finset.mem_filter.mp hv).2
      _ = (N : ℝ) * Dw0 := by
            dsimp [N]
            rw [Finset.sum_const]
            simp [nsmul_eq_mul]
  let P : ℕ := ∏ j : Fin d, Nat.factorial (θ j)
  have hPcast : multiFact θ = (P : ℝ) := by
    dsimp [P]
    simp [multiFact]
  have hNcast : (N : ℝ) * (P : ℝ) = (Nat.factorial q : ℝ) := by
    exact_mod_cast hNmul
  have hq_ne : (Nat.factorial q : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero q
  have hcoeff :
      (multiFact θ / (Nat.factorial q : ℝ)) * (N : ℝ) = 1 := by
    rw [hPcast]
    field_simp [hq_ne]
    rw [mul_comm]
    exact hNcast
  rw [hcanon]
  change Dw0 = (multiFact θ / (Nat.factorial q : ℝ)) *
    (∑ v : Fin q → Fin d,
      if ∀ j : Fin d,
          (Finset.univ.filter (fun k : Fin q => v k = j)).card = θ j then
        (iteratedFDeriv ℝ q f x)
          (fun k : Fin q => (Pi.single (v k) (1 : ℝ) : Fin d → ℝ))
      else 0)
  rw [hsum_eval, ← mul_assoc, hcoeff, one_mul]
  /- @proof-region region.target-node.session.c3329bca35c1d092 end -/

end Statlib.Imported

