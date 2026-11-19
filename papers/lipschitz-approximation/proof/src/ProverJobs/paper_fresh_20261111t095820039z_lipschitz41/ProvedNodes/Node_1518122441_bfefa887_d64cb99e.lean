import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1518122441_bfefa887 : ∀ (d : ℕ) (u : ℕ)
    (g : (Fin d → ℝ) → ℝ)
    (hg : ContDiffOn ℝ ((u : ℕ∞) : WithTop ℕ∞) g (LNN.cube d))
    (l1 l2 : List (Fin d)) (hperm : l1.Perm l2) (hlen : l1.length ≤ u)
    (x : Fin d → ℝ) (hx : x ∈ LNN.cube d),
    List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) g l1 x =
      List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) g l2 x := by
  /- @proof-region region.target-node.session.066363cb91070927 begin -/
  intro d u g hg l1 l2 hperm hlen x hx
  classical
  have hcastle : ∀ k m : ℕ, k ≤ m → (((k : ℕ∞) : WithTop ℕ∞)) ≤ (((m : ℕ∞) : WithTop ℕ∞)) := by
    intro k m h
    exact WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr h)
  have hO : ∀ v : ℕ, 1 ≤ v → (((v : ℕ∞) : WithTop ℕ∞)) = (((v - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 := by
    intro v hv
    obtain ⟨j, rfl⟩ : ∃ j, v = j + 1 := ⟨v - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    push_cast
    rfl
  have hconvS : Convex ℝ (LNN.cube d) := by
    rw [LNN.cube]
    exact convex_pi (fun i _ => convex_Icc (0 : ℝ) 1)
  have hint : interior (LNN.cube d) = Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) 1) := by
    rw [LNN.cube, interior_pi_set (I := Set.univ) Set.finite_univ]
    simp [interior_Icc]
  have hne : (interior (LNN.cube d)).Nonempty := by
    refine ⟨fun _ => (1 / 2 : ℝ), ?_⟩
    rw [hint, Set.mem_pi]
    intro i _
    exact ⟨by norm_num, by norm_num⟩
  have huniq : UniqueDiffOn ℝ (LNN.cube d) := uniqueDiffOn_convex hconvS hne
  have hcl : IsClosed (LNN.cube d) := by
    have h : IsCompact (LNN.cube d) := isCompact_univ_pi (fun _ => isCompact_Icc)
    exact h.isClosed
  have hclose : ∀ y ∈ LNN.cube d, y ∈ closure (interior (LNN.cube d)) := by
    have heq : closure (interior (LNN.cube d)) = LNN.cube d := by
      rw [hconvS.closure_interior_eq_closure_of_nonempty_interior hne, hcl.closure_eq]
    intro y hy
    rw [heq]
    exact hy
  have hcongr : ∀ (l : List (Fin d)) (h1 h2 : (Fin d → ℝ) → ℝ),
      (∀ y ∈ LNN.cube d, h1 y = h2 y) → ∀ y ∈ LNN.cube d,
      List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) h1 l y =
        List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) h2 l y := by
    intro l
    induction l with
    | nil => intro h1 h2 heq y hy; exact heq y hy
    | cons i l ih =>
      intro h1 h2 heq y hy
      refine ih (LNN.partialWithin i (LNN.cube d) h1) (LNN.partialWithin i (LNN.cube d) h2) ?_ y hy
      intro z hz
      have hfe : fderivWithin ℝ h1 (LNN.cube d) z = fderivWithin ℝ h2 (LNN.cube d) z :=
        Filter.EventuallyEq.fderivWithin_eq_of_mem
          (Set.EqOn.eventuallyEq_of_mem (f := h1) (g := h2) (fun w hw => heq w hw) self_mem_nhdsWithin) hz
      simp only [LNN.partialWithin]
      rw [hfe]
  have hbridge : ∀ (hh : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) (y : Fin d → ℝ),
      DifferentiableWithinAt ℝ (fderivWithin ℝ hh (LNN.cube d)) (LNN.cube d) y →
      UniqueDiffWithinAt ℝ (LNN.cube d) y →
      ∀ w : Fin d → ℝ,
        fderivWithin ℝ (fun z => fderivWithin ℝ hh (LNN.cube d) z v) (LNN.cube d) y w =
          ((fderivWithin ℝ (fderivWithin ℝ hh (LNN.cube d)) (LNN.cube d) y) w) v := by
    intro hh v y hd hu w
    have hc : DifferentiableWithinAt ℝ (fun _ : Fin d → ℝ => v) (LNN.cube d) y :=
      differentiableWithinAt_const v
    have h := fderivWithin_clm_apply (𝕜 := ℝ) (c := fun z => fderivWithin ℝ hh (LNN.cube d) z)
      (u := fun _ : Fin d → ℝ => v) (s := LNN.cube d) (x := y) (hxs := hu) (hc := hd) (hu := hc)
    have h0 : fderivWithin ℝ (fun _ : Fin d → ℝ => v) (LNN.cube d) y = 0 := by
      rw [(hasFDerivWithinAt_const v y (LNN.cube d)).fderivWithin hu]
    simp only [] at h ⊢
    rw [h, h0]
    simp
  have hsymm : ∀ (hh : (Fin d → ℝ) → ℝ) (m : ℕ) (y : Fin d → ℝ),
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) hh (LNN.cube d) → 2 ≤ m → y ∈ LNN.cube d →
      ∀ (a b : Fin d),
        ((fderivWithin ℝ (fderivWithin ℝ hh (LNN.cube d)) (LNN.cube d) y) (LNN.stdBasis a)) (LNN.stdBasis b) =
        ((fderivWithin ℝ (fderivWithin ℝ hh (LNN.cube d)) (LNN.cube d) y) (LNN.stdBasis b)) (LNN.stdBasis a) := by
    intro hh m y hm hm2 hy a b
    have hms : minSmoothness ℝ (2 : WithTop ℕ∞) ≤ ((m : ℕ∞) : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact hcastle 2 m hm2
    have hsym := ContDiffWithinAt.isSymmSndFDerivWithinAt (𝕜 := ℝ) (f := hh) (s := LNN.cube d)
      (x := y) (n := ((m : ℕ∞) : WithTop ℕ∞)) (hm.contDiffWithinAt hy) hms huniq (hclose y hy) hy
    exact hsym.eq (LNN.stdBasis a) (LNN.stdBasis b)
  have hstep2 : ∀ m : ℕ, 2 ≤ m → (((1 : ℕ∞) : WithTop ℕ∞)) + 1 ≤ ((m : ℕ∞) : WithTop ℕ∞) := by
    intro m hm
    calc (((1 : ℕ∞) : WithTop ℕ∞)) + 1 = ((2 : ℕ∞) : WithTop ℕ∞) := by norm_num
      _ ≤ ((m : ℕ∞) : WithTop ℕ∞) := hcastle 2 m hm
  have hclairaut : ∀ (a b : Fin d) (hh : (Fin d → ℝ) → ℝ) (m : ℕ),
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) hh (LNN.cube d) → 2 ≤ m →
      ∀ y ∈ LNN.cube d,
      LNN.partialWithin a (LNN.cube d) (LNN.partialWithin b (LNN.cube d) hh) y =
        LNN.partialWithin b (LNN.cube d) (LNN.partialWithin a (LNN.cube d) hh) y := by
    intro a b hh m hm hm2 y hy
    have hfd : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞) (fderivWithin ℝ hh (LNN.cube d)) (LNN.cube d) :=
      hm.fderivWithin huniq (hstep2 m hm2)
    have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ hh (LNN.cube d)) (LNN.cube d) y :=
      hfd.differentiableOn (by norm_num) y hy
    have hu : UniqueDiffWithinAt ℝ (LNN.cube d) y := huniq y hy
    simp only [LNN.partialWithin]
    exact (hbridge hh (LNN.stdBasis b) y hd hu (LNN.stdBasis a)).trans
      ((hsymm hh m y hm hm2 hy a b).trans (hbridge hh (LNN.stdBasis a) y hd hu (LNN.stdBasis b)).symm)
  have hsmooth : ∀ (a : Fin d) (v : ℕ) (hh : (Fin d → ℝ) → ℝ),
      1 ≤ v → ContDiffOn ℝ ((v : ℕ∞) : WithTop ℕ∞) hh (LNN.cube d) →
      ContDiffOn ℝ (((v - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (LNN.partialWithin a (LNN.cube d) hh) (LNN.cube d) := by
    intro a v hh h1v hv
    have hle : (((v - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((v : ℕ∞) : WithTop ℕ∞) := by
      rw [hO v h1v]
    have hfd : ContDiffOn ℝ (((v - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fderivWithin ℝ hh (LNN.cube d)) (LNN.cube d) :=
      hv.fderivWithin huniq hle
    have h2 := hfd.clm_apply (contDiffOn_const (c := LNN.stdBasis a) (s := LNN.cube d))
    simpa only [LNN.partialWithin] using h2
  have key : ∀ (m1 m2 : List (Fin d)), m1.Perm m2 → ∀ (v : ℕ) (hh : (Fin d → ℝ) → ℝ),
      ContDiffOn ℝ ((v : ℕ∞) : WithTop ℕ∞) hh (LNN.cube d) → m1.length ≤ v →
      ∀ y ∈ LNN.cube d,
      List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) hh m1 y =
        List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) hh m2 y := by
    intro m1 m2 hp
    induction hp with
    | nil => intro v hh hv hlen y hy; rfl
    | cons a hp ih =>
      intro v hh hv hlen y hy
      have hfacts : ∀ (t : List (Fin d)), (a :: t).length ≤ v → 1 ≤ v ∧ t.length ≤ v - 1 := by
        intro t ht
        simp only [List.length_cons] at ht
        omega
      obtain ⟨h1v, hlt⟩ := hfacts _ hlen
      exact ih (v - 1) (LNN.partialWithin a (LNN.cube d) hh) (hsmooth a v hh h1v hv) hlt y hy
    | swap a b l =>
      intro v hh hv hlen y hy
      have hv2 : 2 ≤ v := by
        have h2 : (a :: b :: l).length ≤ v := hlen
        simp only [List.length_cons] at h2
        omega
      have hpt : ∀ z ∈ LNN.cube d,
          LNN.partialWithin b (LNN.cube d) (LNN.partialWithin a (LNN.cube d) hh) z =
          LNN.partialWithin a (LNN.cube d) (LNN.partialWithin b (LNN.cube d) hh) z :=
        fun z hz => hclairaut b a hh v hv hv2 z hz
      have hmc := hcongr l (LNN.partialWithin b (LNN.cube d) (LNN.partialWithin a (LNN.cube d) hh))
        (LNN.partialWithin a (LNN.cube d) (LNN.partialWithin b (LNN.cube d) hh)) hpt y hy
      first
        | simpa only [List.foldl_cons] using hmc
        | simpa only [List.foldl_cons] using hmc.symm
    | trans hp1 hp2 ih1 ih2 =>
      intro v hh hv hlen y hy
      have hlen2 : ∀ (p q : List (Fin d)), p.Perm q → p.length ≤ v → q.length ≤ v := by
        intro p q hpq hpv
        rw [List.Perm.length_eq hpq] at hpv
        exact hpv
      have h12 := hlen2 _ _ hp1 hlen
      exact (ih1 v hh hv hlen y hy).trans (ih2 v hh hv h12 y hy)
  exact key l1 l2 hperm u g hg hlen x hx
  /- @proof-region region.target-node.session.066363cb91070927 end -/

end Statlib.Imported

