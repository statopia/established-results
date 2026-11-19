import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_1c32c16b8c6f451dadb7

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
open PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1471522386_b0c03490 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s) (B : ℝ) (hB : 0 < B) (f : (Fin d → ℝ) → ℝ)
    (hf : LNN.holderClass d s B f),
    PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.HolderClass
      d s 1 (fun x => f x / B) := by
  /- @proof-region region.target-node.session.d288174efbcea13e begin -/
  intro d hd s hs B hB f hf
  have hcube : unitCube d = LNN.cube d := by
    ext x
    simp [unitCube, LNN.cube, Set.mem_Icc, Set.mem_pi, Pi.le_def]
  have hstd : ∀ k : Fin d, dirVec k = LNN.stdBasis k := by
    intro k
    funext i
    rfl
  have hdir : ∀ (j : Fin d) (u : (Fin d → ℝ) → ℝ),
      dirDeriv j u = LNN.partialWithin j (LNN.cube d) u := by
    intro j u
    funext x
    simp only [dirDeriv, LNN.partialWithin, hcube, hstd]
  have hit : ∀ (l : List (Fin d)) (u : (Fin d → ℝ) → ℝ),
      iterDirDeriv l u = l.foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) u := by
    intro l
    induction l with
    | nil => intro u; rfl
    | cons j l ih =>
        intro u
        simp only [iterDirDeriv, ih, hdir, List.foldl_cons]
  have hconv : Convex ℝ (LNN.cube d) := by
    rw [LNN.cube]
    exact convex_pi (fun _ _ => convex_Icc (0 : ℝ) 1)
  have hne : (interior (LNN.cube d)).Nonempty := by
    refine ⟨fun _ => (1 / 2 : ℝ), ?_⟩
    rw [LNN.cube, interior_pi_set Set.finite_univ, Set.mem_pi]
    intro i _
    rw [interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  have huniq : UniqueDiffOn ℝ (LNN.cube d) :=
    uniqueDiffOn_convex_of_isRCLikeNormedField hconv hne
  have hstep : ∀ (n : WithTop ℕ∞) (u : (Fin d → ℝ) → ℝ) (j : Fin d),
      ContDiffOn ℝ (n + 1) u (LNN.cube d) →
      ContDiffOn ℝ n (fun y => LNN.partialWithin j (LNN.cube d) u y) (LNN.cube d) := by
    intro n u j hu
    have hc : ContDiffOn ℝ n (fderivWithin ℝ u (LNN.cube d)) (LNN.cube d) :=
      hu.fderivWithin huniq le_rfl
    have hcomp := hc.continuousLinearMap_comp
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun A => A (LNN.stdBasis j)
           map_add' := fun A B => rfl
           map_smul' := fun c A => rfl } : ((Fin d → ℝ) →L[ℝ] ℝ) →ₗ[ℝ] ℝ))
    simpa only [LinearMap.coe_toContinuousLinearMap', Function.comp, LNN.partialWithin] using hcomp
  have hcong : ∀ (l : List (Fin d)) {v₁ v₂ : (Fin d → ℝ) → ℝ},
      Set.EqOn v₁ v₂ (LNN.cube d) →
      Set.EqOn (l.foldl (fun w j => LNN.partialWithin j (LNN.cube d) w) v₁)
        (l.foldl (fun w j => LNN.partialWithin j (LNN.cube d) w) v₂) (LNN.cube d) := by
    intro l
    induction l with
    | nil => intro v₁ v₂ h; exact h
    | cons j l ih =>
        intro v₁ v₂ h
        apply ih
        intro x hx
        simp only [LNN.partialWithin]
        exact congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (LNN.stdBasis j))
          ((h.eventuallyEq_of_mem self_mem_nhdsWithin).fderivWithin_eq_of_mem hx)
  have hschwarz : ∀ (a b : Fin d) (u : (Fin d → ℝ) → ℝ),
      ContDiffOn ℝ (2 : WithTop ℕ∞) u (LNN.cube d) →
      Set.EqOn (LNN.partialWithin a (LNN.cube d) (LNN.partialWithin b (LNN.cube d) u))
        (LNN.partialWithin b (LNN.cube d) (LNN.partialWithin a (LNN.cube d) u))
        (LNN.cube d) := by
    intro a b u hu2 x hx
    have hclos : LNN.cube d ⊆ closure (interior (LNN.cube d)) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
      exact subset_closure
    have huniq_at : UniqueDiffWithinAt ℝ (LNN.cube d) x := huniq.uniqueDiffWithinAt hx
    have hcd : ContDiffOn ℝ (1 : WithTop ℕ∞) (fderivWithin ℝ u (LNN.cube d)) (LNN.cube d) :=
      hu2.fderivWithin huniq (by norm_num)
    obtain ⟨-, f', -, hf'⟩ :=
      (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (𝕜 := ℝ) (s := LNN.cube d)
        (f := fderivWithin ℝ u (LNN.cube d)) (n := (0 : WithTop ℕ∞)) huniq).mp (by simpa using hcd)
    have hAdiff : DifferentiableWithinAt ℝ (fderivWithin ℝ u (LNN.cube d)) (LNN.cube d) x :=
      (hf' x hx).differentiableWithinAt
    have hzb : fderivWithin ℝ (fun _ : Fin d → ℝ => (LNN.stdBasis b : Fin d → ℝ))
        (LNN.cube d) x = 0 :=
      (hasFDerivWithinAt_const (LNN.stdBasis b) x (LNN.cube d)).fderivWithin huniq_at
    have hza : fderivWithin ℝ (fun _ : Fin d → ℝ => (LNN.stdBasis a : Fin d → ℝ))
        (LNN.cube d) x = 0 :=
      (hasFDerivWithinAt_const (LNN.stdBasis a) x (LNN.cube d)).fderivWithin huniq_at
    have hudb : DifferentiableWithinAt ℝ (fun _ : Fin d → ℝ => (LNN.stdBasis b : Fin d → ℝ))
        (LNN.cube d) x :=
      (hasFDerivWithinAt_const (LNN.stdBasis b) x (LNN.cube d)).differentiableWithinAt
    have huda : DifferentiableWithinAt ℝ (fun _ : Fin d → ℝ => (LNN.stdBasis a : Fin d → ℝ))
        (LNN.cube d) x :=
      (hasFDerivWithinAt_const (LNN.stdBasis a) x (LNN.cube d)).differentiableWithinAt
    have h1 := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (LNN.stdBasis a))
      (fderivWithin_clm_apply (𝕜 := ℝ) (s := LNN.cube d) (x := x)
        (c := fun y => fderivWithin ℝ u (LNN.cube d) y) (u := fun _ => LNN.stdBasis b)
        huniq_at hAdiff hudb)
    simp only [hzb, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.zero_apply, zero_add] at h1
    have h2 := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (LNN.stdBasis b))
      (fderivWithin_clm_apply (𝕜 := ℝ) (s := LNN.cube d) (x := x)
        (c := fun y => fderivWithin ℝ u (LNN.cube d) y) (u := fun _ => LNN.stdBasis a)
        huniq_at hAdiff huda)
    simp only [hza, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.zero_apply, zero_add] at h2
    have hS : IsSymmSndFDerivWithinAt ℝ u (LNN.cube d) x :=
      (hu2 x hx).isSymmSndFDerivWithinAt
        (by simp [minSmoothness_of_isRCLikeNormedField]) huniq (hclos hx) hx
    have hgoal :
        (fderivWithin ℝ (fun y => (fderivWithin ℝ u (LNN.cube d) y) (LNN.stdBasis b))
            (LNN.cube d) x) (LNN.stdBasis a) =
          (fderivWithin ℝ (fun y => (fderivWithin ℝ u (LNN.cube d) y) (LNN.stdBasis a))
            (LNN.cube d) x) (LNN.stdBasis b) := by
      rw [h1, h2]
      exact hS.eq (LNN.stdBasis a) (LNN.stdBasis b)
    exact hgoal
  have hle1 : ∀ x : WithTop ℕ∞, x ≤ x + 1 := by
    intro x
    simpa using add_le_add_left (show (0 : WithTop ℕ∞) ≤ 1 from zero_le_one) x
  have hge : ∀ (l : List (Fin d)) (n : WithTop ℕ∞), n ≤ l.foldr (fun _ m => m + 1) n := by
    intro l
    induction l with
    | nil => intro n; exact le_rfl
    | cons a l ih => intro n; exact le_trans (ih n) (hle1 _)
  have h2le : ∀ x : WithTop ℕ∞, (2 : WithTop ℕ∞) ≤ x + 1 + 1 := by
    intro x
    have h1 : (1 : WithTop ℕ∞) ≤ x + 1 := by
      simpa using add_le_add_right (zero_le x) 1
    calc (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
      _ ≤ (x + 1) + 1 := add_le_add h1 le_rfl
  have hN : ∀ (l : List (Fin d)) (u : (Fin d → ℝ) → ℝ) (a : Fin d),
      ContDiffOn ℝ (l.foldr (fun _ m => m + 1) 0 + 1) u (LNN.cube d) →
      Set.EqOn (l.foldl (fun v j => LNN.partialWithin j (LNN.cube d) v)
          (LNN.partialWithin a (LNN.cube d) u))
        (LNN.partialWithin a (LNN.cube d)
          (l.foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) u)) (LNN.cube d) := by
    intro l
    induction l with
    | nil => intro u a _; intro y _; rfl
    | cons b m ih =>
        intro u a h
        have h2 : ContDiffOn ℝ (2 : WithTop ℕ∞) u (LNN.cube d) :=
          ContDiffOn.of_le h (h2le (m.foldr (fun _ m => m + 1) 0))
        have hswap : Set.EqOn
            (LNN.partialWithin b (LNN.cube d) (LNN.partialWithin a (LNN.cube d) u))
            (LNN.partialWithin a (LNN.cube d) (LNN.partialWithin b (LNN.cube d) u))
            (LNN.cube d) := (hschwarz a b u h2).symm
        have hc := hcong m hswap
        have hrec : Set.EqOn
            (m.foldl (fun v j => LNN.partialWithin j (LNN.cube d) v)
              (LNN.partialWithin a (LNN.cube d) (LNN.partialWithin b (LNN.cube d) u)))
            (LNN.partialWithin a (LNN.cube d)
              (m.foldl (fun v j => LNN.partialWithin j (LNN.cube d) v)
                (LNN.partialWithin b (LNN.cube d) u))) (LNN.cube d) :=
          ih (LNN.partialWithin b (LNN.cube d) u) a
            (hstep (m.foldr (fun _ m => m + 1) 0 + 1) u b h)
        exact Set.EqOn.trans hc hrec
  have hfoldadd : ∀ (l : List (Fin d)) (n : WithTop ℕ∞),
      l.foldr (fun _ m => m + 1) (n + 1) = l.foldr (fun _ m => m + 1) n + 1 := by
    intro l
    induction l with
    | nil => intro n; rfl
    | cons a l ih => intro n; simp only [List.foldr_cons]; rw [ih]
  have hFr : ∀ (l : List (Fin d)) (u : (Fin d → ℝ) → ℝ),
      l.foldr (fun j v => LNN.partialWithin j (LNN.cube d) v) u
        = l.reverse.foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) u := by
    intro l
    induction l with
    | nil => intro u; rfl
    | cons a l ih =>
        intro u
        rw [List.foldr_cons, ih u, List.reverse_cons, List.foldl_append]
        rfl
  have hrev : ∀ (l : List (Fin d)) (u : (Fin d → ℝ) → ℝ),
      ContDiffOn ℝ (l.foldr (fun _ m => m + 1) 0) u (LNN.cube d) →
      Set.EqOn (l.foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) u)
        (l.reverse.foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) u) (LNN.cube d) := by
    intro l
    induction l with
    | nil => intro u _; intro y _; rfl

    | cons a l ih =>
        intro u h
        rw [List.reverse_cons, List.foldl_append]
        refine Set.EqOn.trans (hN l u a h) ?_
        exact (hcong [a] (ih u (ContDiffOn.of_le h (hle1 _))).symm).symm
  have hlf : ∀ (l : List (Fin d)) (u : (Fin d → ℝ) → ℝ),
      ContDiffOn ℝ (l.foldr (fun _ m => m + 1) 0) u (LNN.cube d) →
      Set.EqOn (l.foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) u)
        (l.foldr (fun j v => LNN.partialWithin j (LNN.cube d) v) u) (LNN.cube d) := by
    intro l u h
    simpa only [hFr l u] using hrev l u h
  have hsmul : ∀ (c : ℝ) (v : (Fin d → ℝ) → ℝ) (j : Fin d),
      Set.EqOn (LNN.partialWithin j (LNN.cube d) (c • v))
        (fun y => c * LNN.partialWithin j (LNN.cube d) v y) (LNN.cube d) := by
    intro c v j x hx
    have hpt : (fun y : Fin d → ℝ => c * v y) = c • v := rfl
    simp only [LNN.partialWithin, hpt]
    rw [fderivWithin_const_smul_of_field c (huniq.uniqueDiffWithinAt hx)]
    rfl
  have hscale : ∀ (l : List (Fin d)) (c : ℝ) (v : (Fin d → ℝ) → ℝ),
      Set.EqOn (l.foldl (fun w j => LNN.partialWithin j (LNN.cube d) w) (fun y => c * v y))
        (fun y => c * l.foldl (fun w j => LNN.partialWithin j (LNN.cube d) w) v y)
        (LNN.cube d) := by
    intro l
    induction l with
    | nil => intro c v x hx; rfl
    | cons j l ih =>
        intro c v
        have hfun : (fun y : Fin d → ℝ => c * v y) = c • v := rfl
        rw [hfun]
        exact Set.EqOn.trans (hcong l (hsmul c v j))
          (ih c (LNN.partialWithin j (LNN.cube d) v))
  have hrep : ∀ (m : ℕ) (k : Fin d) (h : (Fin d → ℝ) → ℝ),
      (List.replicate m k).foldr (fun j v => LNN.partialWithin j (LNN.cube d) v) h
        = (LNN.partialWithin k (LNN.cube d))^[m] h := by
    intro m
    induction m with
    | zero => intro k h; rfl
    | succ m ih =>
        intro k h
        rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']

  have hblock : ∀ (l : List (Fin d)) (w : Fin d → ℕ) (g : (Fin d → ℝ) → ℝ),
      (l.flatMap (fun k => List.replicate (w k) k)).foldr
          (fun j v => LNN.partialWithin j (LNN.cube d) v) g
        = l.foldr (fun k h => (LNN.partialWithin k (LNN.cube d))^[w k] h) g := by
    intro l
    induction l with
    | nil => intro w g; rfl
    | cons a l ih =>
        intro w g
        simp only [List.flatMap_cons, List.foldr_append, List.foldr_cons, hrep, ih]
  have hfoldlen : ∀ (l : List (Fin d)),
      l.foldr (fun _ m => m + 1) (0 : WithTop ℕ∞) = ((l.length : ℕ∞) : WithTop ℕ∞) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
        rw [List.foldr_cons, ih, List.length_cons]
        push_cast <;> rfl
  have hlen : ∀ (w : Fin d → ℕ), (midxDirs w).length = midxNorm w := by
    intro w
    simp [midxDirs, midxNorm, List.sum_ofFn]

  have hsmooth : ∀ (l : List (Fin d)) (u : (Fin d → ℝ) → ℝ) (n : WithTop ℕ∞),
      ContDiffOn ℝ (l.foldr (fun _ m => m + 1) n) u (LNN.cube d) →
      ContDiffOn ℝ n (l.foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) u)
        (LNN.cube d) := by
    intro l
    induction l with
    | nil => intro u n h; exact h
    | cons a l ih =>
        intro u n h
        have h' : ContDiffOn ℝ (l.foldr (fun _ m => m + 1) n + 1) u (LNN.cube d) := by
          simpa only [List.foldr_cons, hfoldadd] using h
        exact ih (LNN.partialWithin a (LNN.cube d) u) n
          (hstep (l.foldr (fun _ m => m + 1) n) u a h')
  have hfin : (List.ofFn (fun j : Fin d => j)) = List.finRange d := by
    first
      | rfl
      | simp [List.ofFn]
      | simp [List.ofFn, List.finRange]
      | simp [List.finRange]

  have hroot : ∀ (w : Fin d → ℕ) (g : (Fin d → ℝ) → ℝ),
      LNN.multiDeriv w (LNN.cube d) g
        = (midxDirs w).foldr (fun j v => LNN.partialWithin j (LNN.cube d) v) g := by
    intro w g
    show (List.finRange d).foldr (fun k h => (LNN.partialWithin k (LNN.cube d))^[w k] h) g
      = ((List.ofFn (fun j : Fin d => j)).flatMap (fun j => List.replicate (w j) j)).foldr
          (fun j v => LNN.partialWithin j (LNN.cube d) v) g
    rw [← hfin]
    exact (hblock _ w g).symm
  have hbridge : ∀ (w : Fin d → ℕ), midxNorm w ≤ Nat.ceil s - 1 →
      Set.EqOn (partialDeriv (fun x => f x / B) w)
        (fun x => LNN.multiDeriv w (LNN.cube d) f x / B) (LNN.cube d) := by
    intro w hw x hx
    have hsm : ContDiffOn ℝ ((midxDirs w).foldr (fun _ m => m + 1) 0) f (LNN.cube d) := by
      refine ContDiffOn.of_le hf.1 ?_
      rw [hfoldlen, hlen w]
      exact_mod_cast hw
    have hfun : (fun y : Fin d → ℝ => f y / B) = fun y => B⁻¹ * f y := by
      funext y
      rw [div_eq_inv_mul]
    calc iterDirDeriv (midxDirs w) (fun y => f y / B) x
        = (midxDirs w).foldl (fun v j => LNN.partialWithin j (LNN.cube d) v)
            (fun y => B⁻¹ * f y) x := by rw [hit, hfun]
      _ = B⁻¹ * (midxDirs w).foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) f x := by
            simpa using hscale (midxDirs w) B⁻¹ f hx
      _ = B⁻¹ * ((midxDirs w).foldr (fun j v => LNN.partialWithin j (LNN.cube d) v) f x) := by
            rw [hlf (midxDirs w) f hsm hx]
      _ = LNN.multiDeriv w (LNN.cube d) f x / B := by
            rw [hroot w f, div_eq_inv_mul]
  have hdivB : (fun y : Fin d → ℝ => f y / B) = fun y => B⁻¹ * f y := by
    funext y
    rw [div_eq_inv_mul]
  have hdiffEq : ∀ {g h : (Fin d → ℝ) → ℝ}, Set.EqOn g h (LNN.cube d) →
      DifferentiableOn ℝ g (LNN.cube d) → DifferentiableOn ℝ h (LNN.cube d) := by
    intro g h heqh hd x hx
    exact ((heqh.eventuallyEq_of_mem self_mem_nhdsWithin).differentiableWithinAt_iff
      (heqh (x := x) hx)).mp (hd x hx)
  have hcl1 : ∀ (w : Fin d → ℕ), midxNorm w + 2 ≤ Nat.ceil s →
      DifferentiableOn ℝ (partialDeriv (fun x => f x / B) w) (unitCube d) := by
    intro w hw
    have hle : (midxDirs w).foldr (fun _ m => m + 1) (1 : WithTop ℕ∞) ≤
        ((Nat.ceil s - 1 : ℕ) : ℕ∞) := by
      have h0 : (midxDirs w).foldr (fun _ m => m + 1) (1 : WithTop ℕ∞)
          = (midxDirs w).foldr (fun _ m => m + 1) (0 : WithTop ℕ∞) + 1 := by
        simpa using hfoldadd (midxDirs w) 0
      rw [h0, hfoldlen, hlen w]
      have hnat : midxNorm w + 1 ≤ Nat.ceil s - 1 := by omega
      exact_mod_cast hnat
    have hsmF : ContDiffOn ℝ (1 : WithTop ℕ∞)
        ((midxDirs w).foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) f)
        (LNN.cube d) :=
      hsmooth (midxDirs w) f 1 (ContDiffOn.of_le hf.1 hle)
    have hdF : DifferentiableOn ℝ
        ((midxDirs w).foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) f)
        (LNN.cube d) := by
      obtain ⟨-, f', -, hf'⟩ :=
        (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (𝕜 := ℝ) (s := LNN.cube d)
          (f := (midxDirs w).foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) f)
          (n := (0 : WithTop ℕ∞)) huniq).mp (by simpa using hsmF)
      exact fun y hy => (hf' y hy).differentiableWithinAt
    have hdsc : DifferentiableOn ℝ
        (fun y => B⁻¹ * (midxDirs w).foldl (fun v j => LNN.partialWithin j (LNN.cube d) v)
          f y) (LNN.cube d) := by
      intro y hy
      have h := ((hdF y hy).hasFDerivWithinAt).const_smul (B⁻¹)
      simpa only [Pi.smul_apply, smul_eq_mul] using h.differentiableWithinAt
    have hdT : DifferentiableOn ℝ
        ((midxDirs w).foldl (fun v j => LNN.partialWithin j (LNN.cube d) v)
          (fun y => B⁻¹ * f y)) (LNN.cube d) :=
      hdiffEq (hscale (midxDirs w) B⁻¹ f).symm hdsc
    have hpd : partialDeriv (fun x => f x / B) w
        = (midxDirs w).foldl (fun v j => LNN.partialWithin j (LNN.cube d) v)
            (fun y => B⁻¹ * f y) := by
      show iterDirDeriv (midxDirs w) (fun x => f x / B) = _
      rw [hit, hdivB]
    rw [hcube, hpd]
    exact hdT
  have hcl2 : ∀ (w : Fin d → ℕ), midxNorm w ≤ Nat.ceil s - 1 →
      ∀ x ∈ unitCube d, |partialDeriv (fun x => f x / B) w x| ≤ 1 := by
    intro w hw x hx
    have hxc : x ∈ LNN.cube d := by rw [← hcube]; exact hx
    have hle : (midxDirs w).foldr (fun _ m => m + 1) (0 : WithTop ℕ∞) ≤
        ((Nat.ceil s - 1 : ℕ) : ℕ∞) := by
      rw [hfoldlen, hlen w]
      exact_mod_cast hw
    have hsmF : ContDiffOn ℝ 0
        ((midxDirs w).foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) f)
        (LNN.cube d) :=
      hsmooth (midxDirs w) f 0 (ContDiffOn.of_le hf.1 hle)
    have hcontF : ContinuousOn
        (fun y => |(midxDirs w).foldl (fun v j => LNN.partialWithin j (LNN.cube d) v)
          f y|) (LNN.cube d) :=
      hsmF.continuousOn.abs
    have hcomp : IsCompact (LNN.cube d) := by
      rw [LNN.cube]
      exact isCompact_univ_pi (fun _ => isCompact_Icc)
    have hbddF : BddAbove ((fun y =>
        |(midxDirs w).foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) f y|) ''
        (LNN.cube d)) :=
      hcomp.bddAbove_image hcontF
    have heqM : Set.EqOn
        ((midxDirs w).foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) f)
        (LNN.multiDeriv w (LNN.cube d) f) (LNN.cube d) := by
      intro z hz
      have h1 : (midxDirs w).foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) f z
          = (midxDirs w).foldr (fun j v => LNN.partialWithin j (LNN.cube d) v) f z :=
        hlf (midxDirs w) f (ContDiffOn.of_le hf.1 hle) (x := z) hz
      have h2 : (midxDirs w).foldr (fun j v => LNN.partialWithin j (LNN.cube d) v) f
          = LNN.multiDeriv w (LNN.cube d) f := (hroot w f).symm
      rw [h1, congrFun h2 z]
    obtain ⟨b, hb⟩ := hbddF
    have hbdd : BddAbove
        ((fun y => |LNN.multiDeriv w (LNN.cube d) f y|) '' (LNN.cube d)) := by
      refine ⟨b, ?_⟩
      rintro y ⟨z, hz, rfl⟩
      have hz' : |LNN.multiDeriv w (LNN.cube d) f z| =
          |(midxDirs w).foldl (fun v j => LNN.partialWithin j (LNN.cube d) v) f z| := by
        rw [heqM (x := z) hz]
      show |LNN.multiDeriv w (LNN.cube d) f z| ≤ b
      rw [hz']
      exact hb ⟨z, hz, rfl⟩
    have hne : ((fun y => |LNN.multiDeriv w (LNN.cube d) f y|) '' (LNN.cube d)).Nonempty :=
      ⟨_, x, hxc, rfl⟩
    have hpt : |LNN.multiDeriv w (LNN.cube d) f x| ≤ B :=
      le_trans ((Real.isLUB_sSup hne hbdd).1 ⟨x, hxc, rfl⟩) (hf.2.1 w hw)
    have hbr : partialDeriv (fun y => f y / B) w x = LNN.multiDeriv w (LNN.cube d) f x / B :=
      hbridge w hw (x := x) hxc
    rw [hbr]
    calc |LNN.multiDeriv w (LNN.cube d) f x / B|
        = |LNN.multiDeriv w (LNN.cube d) f x| / B := by rw [abs_div, abs_of_pos hB]
      _ ≤ B / B := by gcongr
      _ = 1 := div_self (ne_of_gt hB)
  have hcl3 : ∀ (w : Fin d → ℕ), midxNorm w = Nat.ceil s - 1 →
      ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, x ≠ y →
      |partialDeriv (fun x => f x / B) w x - partialDeriv (fun x => f x / B) w y|
        / (l2norm (x - y)) ^ (s - ((Nat.ceil s : ℝ) - 1)) ≤ 1 := by
    intro w hw x hx y hy hxy
    have hxc : x ∈ LNN.cube d := by rw [← hcube]; exact hx
    have hyc : y ∈ LNN.cube d := by rw [← hcube]; exact hy
    have hwle : midxNorm w ≤ Nat.ceil s - 1 := le_of_eq hw
    have hroot3 := hf.2.2 w hw x hxc y hyc hxy
    have hE : s - ((Nat.ceil s : ℝ) - 1) = s - ((Nat.ceil s - 1 : ℕ) : ℝ) := by
      have hc : 1 ≤ Nat.ceil s := by
        have h3 : (1 : ℝ) < s := by
          have h4 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        have h2 : (1 : ℝ) ≤ (Nat.ceil s : ℝ) := le_of_lt (lt_of_lt_of_le h3 (Nat.le_ceil s))
        exact_mod_cast h2
      simp only [Nat.cast_sub hc, Nat.cast_one]
    have hl2 : l2norm (x - y) = LNN.euclidNorm (x - y) := rfl
    rw [hbridge w hwle (x := x) hxc, hbridge w hwle (x := y) hyc, hE, hl2, ← sub_div,
      abs_div, abs_of_pos hB]
    have hm : (0 : ℝ) ≤ (LNN.euclidNorm (x - y)) ^ (s - ((Nat.ceil s - 1 : ℕ) : ℝ)) :=
      Real.rpow_nonneg (show (0 : ℝ) ≤ LNN.euclidNorm (x - y) from Real.sqrt_nonneg _) _
    rcases eq_or_lt_of_le hm with h0 | hpos
    · rw [← h0]
      simp
    · have hden : (0 : ℝ) < B * (LNN.euclidNorm (x - y)) ^
          (s - ((Nat.ceil s - 1 : ℕ) : ℝ)) := mul_pos hB hpos
      rw [div_div]
      have h1 : |LNN.multiDeriv w (LNN.cube d) f x - LNN.multiDeriv w (LNN.cube d) f y| /
          (B * (LNN.euclidNorm (x - y)) ^ (s - ((Nat.ceil s - 1 : ℕ) : ℝ)))
          ≤ (B * (LNN.euclidNorm (x - y)) ^ (s - ((Nat.ceil s - 1 : ℕ) : ℝ))) /
            (B * (LNN.euclidNorm (x - y)) ^ (s - ((Nat.ceil s - 1 : ℕ) : ℝ))) := by
        gcongr
      rwa [div_self (ne_of_gt hden)] at h1
  refine ⟨hcl1, hcl2, hcl3⟩





  /- @proof-region region.target-node.session.d288174efbcea13e end -/

end Statlib.Imported

