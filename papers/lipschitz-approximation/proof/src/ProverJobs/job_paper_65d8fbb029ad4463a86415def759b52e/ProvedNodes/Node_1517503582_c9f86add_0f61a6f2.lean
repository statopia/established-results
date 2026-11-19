import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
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
theorem statopia_math_node_1517503582_c9f86add : ∀ (d : ℕ) (hd : 1 ≤ d) (g : (Fin d → ℝ) → ℝ) (m1 m2 : Fin d → ℕ)
    (ell kcoord : Fin d) (c : Fin d → ℝ) (h : Fin d → ℝ),
    
    (∀ x : Fin d → ℝ,
      ContDiffAt ℝ (((((∑ i : Fin d, m1 i) + (∑ i : Fin d, m2 i) : ℕ) : ℕ∞) : WithTop ℕ∞)) g x →
      Statlib.Imported.IntermediateMixed.mixedPartial g (m1 + m2) x = Statlib.Imported.IntermediateMixed.mixedPartial (Statlib.Imported.IntermediateMixed.mixedPartial g m1) m2 x) ∧
    
    (∀ (N : ℕ) (x : Fin d → ℝ),
      (∑ i : Fin d, m1 i) + 1 ≤ N →
      ContDiffAt ℝ (((N : ℕ) : ℕ∞) : WithTop ℕ∞) g x →
      Statlib.Imported.IntermediateMixed.partialDeriv (Statlib.Imported.IntermediateMixed.mixedPartial g m1) ell x
        = Statlib.Imported.IntermediateMixed.mixedPartial g (m1 + Pi.single ell (1 : ℕ)) x) ∧
    
    (∀ x : Fin d → ℝ,
      ContDiffAt ℝ (((((∑ i : Fin d, m1 i) : ℕ) : ℕ∞) : WithTop ℕ∞)) g (x + c) →
      Statlib.Imported.IntermediateMixed.mixedPartial (fun z : Fin d → ℝ => g (z + c)) m1 x = Statlib.Imported.IntermediateMixed.mixedPartial g m1 (x + c)) ∧
    
    (∀ (a b : ℝ) (u v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      ContDiffAt ℝ (((((∑ i : Fin d, m1 i) : ℕ) : ℕ∞) : WithTop ℕ∞)) u x →
      ContDiffAt ℝ (((((∑ i : Fin d, m1 i) : ℕ) : ℕ∞) : WithTop ℕ∞)) v x →
      Statlib.Imported.IntermediateMixed.mixedPartial (fun z : Fin d → ℝ => a * u z + b * v z) m1 x
        = a * Statlib.Imported.IntermediateMixed.mixedPartial u m1 x + b * Statlib.Imported.IntermediateMixed.mixedPartial v m1 x) ∧
    
    
    (∀ x : Fin d → ℝ,
      ContDiffAt ℝ (((((∑ i : Fin d, m1 i) : ℕ) : ℕ∞) : WithTop ℕ∞)) g x →
      ContDiffAt ℝ (((((∑ i : Fin d, m1 i) : ℕ) : ℕ∞) : WithTop ℕ∞)) g
        (x - (h kcoord / 2) • (Pi.single kcoord (1 : ℝ) : Fin d → ℝ)) →
      ContDiffAt ℝ (((((∑ i : Fin d, m1 i) : ℕ) : ℕ∞) : WithTop ℕ∞)) g
        (x + (h kcoord / 2) • (Pi.single kcoord (1 : ℝ) : Fin d → ℝ)) →
      Statlib.Imported.IntermediateMixed.mixedPartial (fun z : Fin d → ℝ => Statlib.Imported.IntermediateMixed.holderDelta h kcoord g z) m1 x
        = Statlib.Imported.IntermediateMixed.holderDelta h kcoord (Statlib.Imported.IntermediateMixed.mixedPartial g m1) x) ∧
    
    (∀ y : Fin d → ℝ,
      ContDiffAt ℝ (((((∑ i : Fin d, m1 i) + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)) g y →
      HasDerivAt
        (fun sigma : ℝ => Statlib.Imported.IntermediateMixed.mixedPartial g m1 (y + sigma • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
        (Statlib.Imported.IntermediateMixed.mixedPartial g (m1 + Pi.single ell (1 : ℕ)) y) 0) ∧
    
    (∀ (y : Fin d → ℝ) (sigma0 : ℝ),
      ContDiffAt ℝ (((((∑ i : Fin d, m1 i) + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)) g
        (y + sigma0 • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) →
      HasDerivAt
        (fun sigma : ℝ => Statlib.Imported.IntermediateMixed.mixedPartial g m1 (y + sigma • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
        (Statlib.Imported.IntermediateMixed.mixedPartial g (m1 + Pi.single ell (1 : ℕ))
          (y + sigma0 • (Pi.single ell (1 : ℝ) : Fin d → ℝ))) sigma0) ∧
    
    
    (∀ (s B : ℝ) (f : (Fin d → ℝ) → ℝ), Statlib.Imported.IntermediateMixed.MemHolderWithin d s B f →
      ∀ (w1 w2 : Fin d → ℕ) (x : Fin d → ℝ),
        x ∈ Statlib.Imported.IntermediateMixed.unitCube d →
        (∑ i : Fin d, w1 i) + (∑ i : Fin d, w2 i) ≤ Statlib.Imported.IntermediateMixed.smoothOrder s →
        ContDiffAt ℝ (((((∑ i : Fin d, w1 i) + (∑ i : Fin d, w2 i) : ℕ) : ℕ∞) : WithTop ℕ∞)) f x →
        Statlib.Imported.IntermediateMixed.mixedPartial f (w1 + w2) x = Statlib.Imported.IntermediateMixed.mixedPartial (Statlib.Imported.IntermediateMixed.mixedPartial f w1) w2 x) ∧
    
    (∀ (s B : ℝ) (f : (Fin d → ℝ) → ℝ), Statlib.Imported.IntermediateMixed.MemHolderWithin d s B f →
      ∀ (w1 : Fin d → ℕ) (x : Fin d → ℝ),
        x ∈ Statlib.Imported.IntermediateMixed.unitCube d →
        (∑ i : Fin d, w1 i) ≤ Statlib.Imported.IntermediateMixed.smoothOrder s →
        ContDiffAt ℝ (((((∑ i : Fin d, w1 i) : ℕ) : ℕ∞) : WithTop ℕ∞)) f (x + c) →
        Statlib.Imported.IntermediateMixed.mixedPartial (fun z : Fin d → ℝ => f (z + c)) w1 x = Statlib.Imported.IntermediateMixed.mixedPartial f w1 (x + c)) ∧
    
    (∀ (s B : ℝ) (f : (Fin d → ℝ) → ℝ), Statlib.Imported.IntermediateMixed.MemHolderWithin d s B f →
      ∀ (a b : ℝ) (v : (Fin d → ℝ) → ℝ) (w1 : Fin d → ℕ) (x : Fin d → ℝ),
        x ∈ Statlib.Imported.IntermediateMixed.unitCube d →
        (∑ i : Fin d, w1 i) ≤ Statlib.Imported.IntermediateMixed.smoothOrder s →
        ContDiffAt ℝ (((((∑ i : Fin d, w1 i) : ℕ) : ℕ∞) : WithTop ℕ∞)) f x →
        ContDiffAt ℝ (((((∑ i : Fin d, w1 i) : ℕ) : ℕ∞) : WithTop ℕ∞)) v x →
        Statlib.Imported.IntermediateMixed.mixedPartial (fun z : Fin d → ℝ => a * f z + b * v z) w1 x
          = a * Statlib.Imported.IntermediateMixed.mixedPartial f w1 x + b * Statlib.Imported.IntermediateMixed.mixedPartial v w1 x) ∧
    
    (∀ (s B : ℝ) (f : (Fin d → ℝ) → ℝ), Statlib.Imported.IntermediateMixed.MemHolderWithin d s B f →
      ∀ (w1 : Fin d → ℕ) (x : Fin d → ℝ),
        x ∈ Statlib.Imported.IntermediateMixed.unitCube d →
        (∑ i : Fin d, w1 i) ≤ Statlib.Imported.IntermediateMixed.smoothOrder s →
        ContDiffAt ℝ (((((∑ i : Fin d, w1 i) : ℕ) : ℕ∞) : WithTop ℕ∞)) f x →
        ContDiffAt ℝ (((((∑ i : Fin d, w1 i) : ℕ) : ℕ∞) : WithTop ℕ∞)) f
          (x - (h kcoord / 2) • (Pi.single kcoord (1 : ℝ) : Fin d → ℝ)) →
        ContDiffAt ℝ (((((∑ i : Fin d, w1 i) : ℕ) : ℕ∞) : WithTop ℕ∞)) f
          (x + (h kcoord / 2) • (Pi.single kcoord (1 : ℝ) : Fin d → ℝ)) →
        Statlib.Imported.IntermediateMixed.mixedPartial (fun z : Fin d → ℝ => Statlib.Imported.IntermediateMixed.holderDelta h kcoord f z) w1 x
          = Statlib.Imported.IntermediateMixed.holderDelta h kcoord (Statlib.Imported.IntermediateMixed.mixedPartial f w1) x) ∧
    
    (∀ (s B : ℝ) (f : (Fin d → ℝ) → ℝ), Statlib.Imported.IntermediateMixed.MemHolderWithin d s B f →
      ∀ (w1 : Fin d → ℕ) (y : Fin d → ℝ),
        y ∈ Statlib.Imported.IntermediateMixed.unitCube d →
        (∑ i : Fin d, w1 i) + 1 ≤ Statlib.Imported.IntermediateMixed.smoothOrder s →
        ContDiffAt ℝ (((((∑ i : Fin d, w1 i) + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)) f y →
        HasDerivAt
          (fun sigma : ℝ => Statlib.Imported.IntermediateMixed.mixedPartial f w1 (y + sigma • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
          (Statlib.Imported.IntermediateMixed.mixedPartial f (w1 + Pi.single ell (1 : ℕ)) y) 0) := by
  /- @proof-region region.target-node.session.362750e0f9d93690 begin -/
  intro d hd h
  let iterPartial : ((Fin d → ℝ) → ℝ) → List (Fin d) → (Fin d → ℝ) → ℝ :=
    fun F l => l.foldr (fun j u => Statlib.Imported.IntermediateMixed.partialDeriv u j) F
  have htrans : ∀ (l : List (Fin d)) (G : (Fin d → ℝ) → ℝ) (c x : Fin d → ℝ),
      iterPartial (fun z => G (z + c)) l x = iterPartial G l (x + c) := by
    intro l
    induction l with
    | nil =>
      intro G c x
      rfl
    | cons k l ih =>
      intro G c x
      have hfun : iterPartial (fun z => G (z + c)) l = fun z => iterPartial G l (z + c) :=
        funext fun z => ih G c z
      show fderiv ℝ (iterPartial (fun z => G (z + c)) l) x (Pi.single k 1)
          = fderiv ℝ (iterPartial G l) (x + c) (Pi.single k 1)
      rw [hfun, fderiv_comp_add_right (𝕜 := ℝ) (f := iterPartial G l) (x := x) c]
  have hcs : ∀ j : ℕ, (((j : ℕ) : WithTop ℕ∞)) + 1 = (((j + 1 : ℕ) : WithTop ℕ∞)) := by
    intro j
    rw [Nat.cast_succ]
  have hev : ∀ (L : (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℝ)) (v x u : Fin d → ℝ),
      DifferentiableAt ℝ L x →
      fderiv ℝ (fun y => L y v) x u = (fderiv ℝ L x u) v := by
    intro L v x u hL
    set ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun K => K v
          map_add' := by intro a b; simp
          map_smul' := by intro c a; simp }
        ‖v‖ (fun K => by simpa [mul_comm] using K.le_opNorm v) with hevdef
    have hcomp : HasFDerivAt (ev ∘ L) (ev.comp (fderiv ℝ L x)) x :=
      (ContinuousLinearMap.hasFDerivAt ev).comp x hL.hasFDerivAt
    have hff : fderiv ℝ (ev ∘ L) x = ev.comp (fderiv ℝ L x) := hcomp.fderiv
    have hfun : (fun y => L y v) = ev ∘ L := rfl
    rw [hfun, hff]
    rfl
  have hcmp : ∀ (l : List (Fin d)) (F : (Fin d → ℝ) → ℝ) (u : Set (Fin d → ℝ)),
      IsOpen u → ∀ x ∈ u,
        (l.foldr (fun k G => fun y => fderivWithin ℝ G u y (Pi.single k 1)) F) x
          = iterPartial F l x := by
    intro l
    induction l with
    | nil =>
      intro F u hu x hx
      rfl
    | cons k l ih =>
      intro F u hu x hx
      show fderivWithin ℝ
          (l.foldr (fun k G => fun y => fderivWithin ℝ G u y (Pi.single k 1)) F) u x
          (Pi.single k 1) = fderiv ℝ (iterPartial F l) x (Pi.single k 1)
      rw [fderivWithin_of_mem_nhds (hu.mem_nhds hx)]
      have heq : Filter.EventuallyEq (nhds x)
          (l.foldr (fun k G => fun y => fderivWithin ℝ G u y (Pi.single k 1)) F)
          (iterPartial F l) :=
        Filter.eventually_of_mem (hu.mem_nhds hx) (fun y hy => ih F u hu y hy)
      rw [heq.fderiv_eq]
  have hopen : ∀ (n : ℕ) (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) F x →
      ∃ u : Set (Fin d → ℝ), IsOpen u ∧ x ∈ u ∧ ContDiffOn ℝ ((n : ℕ) : WithTop ℕ∞) F u := by
    intro n F x hF
    have hne : (((n : ℕ) : WithTop ℕ∞)) ≠ (((⊤ : ℕ∞)) : WithTop ℕ∞) := by simp
    obtain ⟨v, hv, hFv⟩ :=
      (contDiffWithinAt_iff_contDiffOn_nhds (s := Set.univ)
        (n := ((n : ℕ) : WithTop ℕ∞)) hne).mp hF
    have hv' : v ∈ nhds x := by simpa using hv
    obtain ⟨u, hu_sub, hu_open, hu_mem⟩ := mem_nhds_iff.mp hv'
    exact ⟨u, hu_open, hu_mem, hFv.mono hu_sub⟩
  have hiter : ∀ (l : List (Fin d)) (j : ℕ) (G : (Fin d → ℝ) → ℝ) (u : Set (Fin d → ℝ)),
      IsOpen u → ContDiffOn ℝ (((l.length + j : ℕ)) : WithTop ℕ∞) G u →
      ContDiffOn ℝ (((j : ℕ)) : WithTop ℕ∞)
        (l.foldr (fun k G => fun y => fderivWithin ℝ G u y (Pi.single k 1)) G) u := by
    intro l
    induction l with
    | nil =>
      intro j G u hu h
      simpa using h
    | cons k l ih =>
      intro j G u hu h
      simp only [List.length_cons] at h
      rw [show l.length + 1 + j = l.length + (j + 1) from by omega] at h
      have ih2 := ih (j + 1) G u hu h
      have hle : (((j : ℕ)) : WithTop ℕ∞) + 1 ≤ (((j + 1 : ℕ)) : WithTop ℕ∞) := by
        rw [hcs j]
      have hder : ContDiffOn ℝ (((j : ℕ)) : WithTop ℕ∞)
          (fderivWithin ℝ
            (l.foldr (fun k G => fun y => fderivWithin ℝ G u y (Pi.single k 1)) G) u) u :=
        ContDiffOn.fderivWithin ih2 hu.uniqueDiffOn hle
      refine fun x hx => ?_
      have hx1 : ContDiffAt ℝ (((j : ℕ)) : WithTop ℕ∞)
          (fderivWithin ℝ
            (l.foldr (fun k G => fun y => fderivWithin ℝ G u y (Pi.single k 1)) G) u) x :=
        hder.contDiffAt (hu.mem_nhds hx)
      have hx2 : ContDiffAt ℝ (((j : ℕ)) : WithTop ℕ∞)
          (fun _ : Fin d → ℝ => (Pi.single k (1 : ℝ) : Fin d → ℝ)) x := contDiffAt_const
      exact (ContDiffAt.clm_apply hx1 hx2).contDiffWithinAt
  have hmlen : ∀ (m : Fin d → ℕ), (Statlib.Imported.IntermediateMixed.multiIndexList m).length = ∑ k, m k := by
    have hsum : ∀ (l : List (Fin d)) (f : Fin d → ℕ), l.Nodup →
        (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
      intro l
      induction l with
      | nil =>
        intro f _
        simp
      | cons a l ih =>
        intro f hnd
        obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (by simpa using ha), ih f hl]
    intro m
    simp only [Statlib.Imported.IntermediateMixed.multiIndexList, List.length_flatMap, List.length_replicate]
    rw [hsum (List.finRange d) m (List.nodup_finRange d), List.toFinset_finRange]
  have hadd : ∀ a b : ℕ,
      (((a : ℕ)) : WithTop ℕ∞) + (((b : ℕ)) : WithTop ℕ∞)
        = (((a + b : ℕ)) : WithTop ℕ∞) := by
    intro a b
    rw [Nat.cast_add]
  have hsumcast : ∀ (m : Fin d → ℕ),
      (((∑ k, m k : ℕ)) : WithTop ℕ∞) = ∑ k, ((m k : ℕ) : WithTop ℕ∞) := by
    intro m
    have key : ∀ (s : Finset (Fin d)),
        (((∑ k ∈ s, m k : ℕ)) : WithTop ℕ∞) = ∑ k ∈ s, ((m k : ℕ) : WithTop ℕ∞) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]
    simpa using key Finset.univ

  have happ : ∀ (F : (Fin d → ℝ) → ℝ) (l₁ l₂ : List (Fin d)),
      iterPartial F (l₁ ++ l₂) = iterPartial (iterPartial F l₂) l₁ := by
    intro F l₁
    induction l₁ with
    | nil =>
      intro l₂
      rfl
    | cons k l₁ ih =>
      intro l₂
      show Statlib.Imported.IntermediateMixed.partialDeriv (iterPartial F (l₁ ++ l₂)) k
          = Statlib.Imported.IntermediateMixed.partialDeriv (iterPartial (iterPartial F l₂) l₁) k
      rw [ih l₂]
  have hswap : ∀ (H : (Fin d → ℝ) → ℝ) (a b : Fin d) (u : Set (Fin d → ℝ)),
      IsOpen u → ContDiffOn ℝ (((2 : ℕ)) : WithTop ℕ∞) H u → ∀ x ∈ u,
      fderivWithin ℝ (fun y => fderivWithin ℝ H u y (Pi.single b 1)) u x (Pi.single a 1)
        = fderivWithin ℝ (fun y => fderivWithin ℝ H u y (Pi.single a 1)) u x
            (Pi.single b 1) := by
    intro H a b u hu hH x hx
    have hB1 : ContDiffOn ℝ (((1 : ℕ)) : WithTop ℕ∞)
        (fun y => fderivWithin ℝ H u y) u := by
      have h2 : (((1 : ℕ)) : WithTop ℕ∞) + 1 ≤ (((2 : ℕ)) : WithTop ℕ∞) := by
        rw [hcs 1]
      exact ContDiffOn.fderivWithin hH hu.uniqueDiffOn h2
    have hB : DifferentiableAt ℝ (fun y => fderivWithin ℝ H u y) x :=
      (hB1.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
    have hH2 : ∀ᶠ y in nhds x, HasFDerivAt H (fderivWithin ℝ H u y) y := by
      refine Filter.eventually_of_mem (hu.mem_nhds hx) ?_
      intro y hy
      have hd : DifferentiableAt ℝ H y :=
        (hH.contDiffAt (hu.mem_nhds hy)).differentiableAt (by simp)
      have hfy := hd.hasFDerivAt
      rwa [← fderivWithin_of_mem_nhds (hu.mem_nhds hy)] at hfy
    have hsymm : ∀ (v w : Fin d → ℝ),
        ((fderiv ℝ (fun y => fderivWithin ℝ H u y) x) v) w
          = ((fderiv ℝ (fun y => fderivWithin ℝ H u y) x) w) v :=
      second_derivative_symmetric_of_eventually hH2 hB.hasFDerivAt
    rw [fderivWithin_of_mem_nhds (hu.mem_nhds hx),
      fderivWithin_of_mem_nhds (hu.mem_nhds hx)]
    rw [hev (fun y => fderivWithin ℝ H u y) (Pi.single b 1) x (Pi.single a 1) hB,
      hev (fun y => fderivWithin ℝ H u y) (Pi.single a 1) x (Pi.single b 1) hB]
    exact hsymm _ _
  have hcle : ∀ a b : ℕ, a ≤ b →
      (((a : ℕ)) : WithTop ℕ∞) ≤ (((b : ℕ)) : WithTop ℕ∞) := by
    intro a b hab
    exact Nat.cast_le.mpr hab
  have hpermW : ∀ (l₁ l₂ : List (Fin d)), l₁.Perm l₂ →
      ∀ (N : ℕ) (G : (Fin d → ℝ) → ℝ) (u : Set (Fin d → ℝ)), IsOpen u →
      ContDiffOn ℝ (((N : ℕ)) : WithTop ℕ∞) G u → l₁.length ≤ N → ∀ x ∈ u,
      (l₁.foldr (fun k G y => fderivWithin ℝ G u y (Pi.single k 1)) G) x
        = (l₂.foldr (fun k G y => fderivWithin ℝ G u y (Pi.single k 1)) G) x := by
    intro l₁ l₂ hp
    induction hp with
    | nil =>
      intro N G u hu h hle x hx
      rfl
    | cons a hp ih =>
      rename_i l1' l2'
      intro N G u hu h hle x hx
      have heq : Filter.EventuallyEq (nhdsWithin x u)
          (List.foldr (fun k G y => fderivWithin ℝ G u y (Pi.single k 1)) G l1')
          (List.foldr (fun k G y => fderivWithin ℝ G u y (Pi.single k 1)) G l2') :=
        Filter.Eventually.filter_mono inf_le_left
          (Filter.eventually_of_mem (hu.mem_nhds hx)
            (fun y hy =>
              ih N G u hu h (by simp only [List.length_cons] at hle; omega) y hy))
      show fderivWithin ℝ
            (List.foldr (fun k G y => fderivWithin ℝ G u y (Pi.single k 1)) G l1') u x
            (Pi.single a 1)
          = fderivWithin ℝ
            (List.foldr (fun k G y => fderivWithin ℝ G u y (Pi.single k 1)) G l2') u x
            (Pi.single a 1)
      rw [heq.fderivWithin_eq
        (ih N G u hu h (by simp only [List.length_cons] at hle; omega) x hx)]
    | swap a b l =>
      intro N G u hu h hle x hx
      have h2 : ContDiffOn ℝ (((2 : ℕ)) : WithTop ℕ∞)
          (l.foldr (fun k G y => fderivWithin ℝ G u y (Pi.single k 1)) G) u :=
        hiter l 2 G u hu
          (ContDiffOn.of_le h
            (hcle _ _ (by simp only [List.length_cons] at hle; omega)))
      exact (hswap _ a b u hu h2 x hx).symm
    | trans p1 p2 ih1 ih2 =>
      intro N G u hu h hle x hx
      have hle2 := hle
      rw [p1.length_eq] at hle2
      exact (ih1 N G u hu h hle x hx).trans (ih2 N G u hu h hle2 x hx)
  have hmove : ∀ (X Y Z : List (Fin d)),
      List.Perm (X ++ (Y ++ Z)) (Y ++ (X ++ Z)) := by
    intro X Y Z
    have h1 : X ++ (Y ++ Z) = (X ++ Y) ++ Z := (List.append_assoc X Y Z).symm
    have h2 : Y ++ (X ++ Z) = (Y ++ X) ++ Z := (List.append_assoc Y X Z).symm
    rw [h1, h2]
    exact List.Perm.append List.perm_append_comm (List.Perm.refl Z)
  have hflat : ∀ (s : List (Fin d)) (A B : Fin d → List (Fin d)),
      List.Perm (s.flatMap (fun k => A k ++ B k)) (s.flatMap A ++ s.flatMap B) := by
    intro s
    induction s with
    | nil =>
      intro A B
      exact List.Perm.refl _
    | cons a s ih =>
      intro A B
      simp only [List.flatMap_cons]
      refine (List.Perm.append (List.Perm.refl (A a ++ B a)) (ih A B)).trans ?_
      rw [List.append_assoc (A a) (B a) (s.flatMap A ++ s.flatMap B),
        List.append_assoc (A a) (s.flatMap A) (B a ++ s.flatMap B)]
      exact List.Perm.append (List.Perm.refl (A a))
        (hmove (B a) (s.flatMap A) (s.flatMap B))
  have hpermM : ∀ (m m' : Fin d → ℕ),
      List.Perm (Statlib.Imported.IntermediateMixed.multiIndexList (m + m')) (Statlib.Imported.IntermediateMixed.multiIndexList m' ++ Statlib.Imported.IntermediateMixed.multiIndexList m) := by
    intro m m'
    have h1 : Statlib.Imported.IntermediateMixed.multiIndexList (m + m')
        = (List.finRange d).flatMap
            (fun k => List.replicate (m k) k ++ List.replicate (m' k) k) := by
      simp only [Statlib.Imported.IntermediateMixed.multiIndexList, Pi.add_apply, List.replicate_add]
    rw [h1]
    exact (hflat (List.finRange d) (fun k => List.replicate (m k) k)
      (fun k => List.replicate (m' k) k)).trans (List.perm_append_comm)
  have hOrder : ∀ (m m' : Fin d → ℕ) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      ContDiffAt ℝ ((∑ k : Fin d, m k) + (∑ k : Fin d, m' k)) g x →
      Statlib.Imported.IntermediateMixed.mixedPartial g (m + m') x = Statlib.Imported.IntermediateMixed.mixedPartial (Statlib.Imported.IntermediateMixed.mixedPartial g m) m' x := by
    intro m m' g x hg
    have hsum : (∑ k : Fin d, (m + m') k) = (∑ k, m k) + (∑ k, m' k) := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
    have hg' : ContDiffAt ℝ ((((∑ k, m k) + (∑ k, m' k) : ℕ)) : WithTop ℕ∞) g x := by
      rw [← hadd]
      exact hg
    obtain ⟨u, hu_open, hu_mem, hu⟩ := hopen _ g x hg'
    have hL : Statlib.Imported.IntermediateMixed.mixedPartial g (m + m') x
        = (List.foldr (fun k G y => fderivWithin ℝ G u y (Pi.single k 1)) g
            (Statlib.Imported.IntermediateMixed.multiIndexList (m + m'))) x :=
      (hcmp (Statlib.Imported.IntermediateMixed.multiIndexList (m + m')) g u hu_open x hu_mem).symm
    have hR1 : Statlib.Imported.IntermediateMixed.mixedPartial (Statlib.Imported.IntermediateMixed.mixedPartial g m) m' x
        = iterPartial (iterPartial g (Statlib.Imported.IntermediateMixed.multiIndexList m)) (Statlib.Imported.IntermediateMixed.multiIndexList m') x := rfl
    have hR2 : iterPartial (iterPartial g (Statlib.Imported.IntermediateMixed.multiIndexList m)) (Statlib.Imported.IntermediateMixed.multiIndexList m') x
        = iterPartial g (Statlib.Imported.IntermediateMixed.multiIndexList m' ++ Statlib.Imported.IntermediateMixed.multiIndexList m) x :=
      congrFun (happ g (Statlib.Imported.IntermediateMixed.multiIndexList m') (Statlib.Imported.IntermediateMixed.multiIndexList m)).symm x
    have hR3 : iterPartial g (Statlib.Imported.IntermediateMixed.multiIndexList m' ++ Statlib.Imported.IntermediateMixed.multiIndexList m) x
        = (List.foldr (fun k G y => fderivWithin ℝ G u y (Pi.single k 1)) g
            (Statlib.Imported.IntermediateMixed.multiIndexList m' ++ Statlib.Imported.IntermediateMixed.multiIndexList m)) x :=
      (hcmp (Statlib.Imported.IntermediateMixed.multiIndexList m' ++ Statlib.Imported.IntermediateMixed.multiIndexList m) g u hu_open x hu_mem).symm
    have hR4 : (List.foldr (fun k G y => fderivWithin ℝ G u y (Pi.single k 1)) g
            (Statlib.Imported.IntermediateMixed.multiIndexList m' ++ Statlib.Imported.IntermediateMixed.multiIndexList m)) x
        = (List.foldr (fun k G y => fderivWithin ℝ G u y (Pi.single k 1)) g
            (Statlib.Imported.IntermediateMixed.multiIndexList (m + m'))) x :=
      (hpermW (Statlib.Imported.IntermediateMixed.multiIndexList (m + m')) (Statlib.Imported.IntermediateMixed.multiIndexList m' ++ Statlib.Imported.IntermediateMixed.multiIndexList m)
        (hpermM m m') ((∑ k, m k) + (∑ k, m' k)) g u hu_open hu
        (by rw [hmlen, hsum]) x hu_mem).symm
    rw [hL, hR1, hR2, hR3, hR4]
  have hlinMP : ∀ (m : Fin d → ℕ) (a b : ℝ) (u v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      ContDiffAt ℝ ((((∑ k, m k : ℕ))) : WithTop ℕ∞) u x →
      ContDiffAt ℝ ((((∑ k, m k : ℕ))) : WithTop ℕ∞) v x →
      Statlib.Imported.IntermediateMixed.mixedPartial (fun z => a * u z + b * v z) m x
        = a * Statlib.Imported.IntermediateMixed.mixedPartial u m x + b * Statlib.Imported.IntermediateMixed.mixedPartial v m x := by
    intro m a b u v x hu hv
    obtain ⟨u₁, hu₁o, hu₁m, hu₁⟩ := hopen (∑ k, m k) u x hu
    obtain ⟨u₂, hu₂o, hu₂m, hu₂⟩ := hopen (∑ k, m k) v x hv
    let W : Set (Fin d → ℝ) := u₁ ∩ u₂
    have hWo : IsOpen W := hu₁o.inter hu₂o
    have hxm : x ∈ W := ⟨hu₁m, hu₂m⟩
    have huW : ContDiffOn ℝ ((((∑ k, m k : ℕ))) : WithTop ℕ∞) u W :=
      hu₁.mono Set.inter_subset_left
    have hvW : ContDiffOn ℝ ((((∑ k, m k : ℕ))) : WithTop ℕ∞) v W :=
      hu₂.mono Set.inter_subset_right
    have hlin : ∀ (l : List (Fin d)) (j : ℕ) (A B : (Fin d → ℝ) → ℝ),
        ContDiffOn ℝ (((l.length + j : ℕ)) : WithTop ℕ∞) A W →
        ContDiffOn ℝ (((l.length + j : ℕ)) : WithTop ℕ∞) B W →
        ∀ y ∈ W,
          (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1))
              (fun z => a * A z + b * B z)) y
            = a * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) y
              + b * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) y := by
      intro l
      induction l with
      | nil =>
        intro j A B hA hB y hy
        rfl
      | cons k l ih =>
        intro j A B hA hB y hy
        simp only [List.length_cons] at hA hB
        rw [show l.length + 1 + j = l.length + (j + 1) from by omega] at hA hB
        show fderivWithin ℝ
            (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1))
              (fun z => a * A z + b * B z)) W y (Pi.single k 1)
          = a * (fderivWithin ℝ
              (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) W y
                (Pi.single k 1))
            + b * (fderivWithin ℝ
              (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) W y
                (Pi.single k 1))
        have heq : Filter.EventuallyEq (nhdsWithin y W)
            (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1))
              (fun z => a * A z + b * B z))
            (fun z => a * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) z
              + b * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) z) :=
          Filter.Eventually.filter_mono inf_le_left
            (Filter.eventually_of_mem (hWo.mem_nhds hy)
              (fun z hz => ih (j + 1) A B hA hB z hz))
        rw [heq.fderivWithin_eq (ih (j + 1) A B hA hB y hy)]
        have hP : DifferentiableWithinAt ℝ
            (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) W y :=
          (hiter l (j + 1) A W hWo hA).differentiableOn (by simp) y hy
        have hQ : DifferentiableWithinAt ℝ
            (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) W y :=
          (hiter l (j + 1) B W hWo hB).differentiableOn (by simp) y hy
        have hd1 : DifferentiableWithinAt ℝ
            (fun z =>
              a * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) z) W y := by
          obtain ⟨P', hP'⟩ := hP
          exact ⟨a • P', hP'.const_smul a⟩
        have hd2 : DifferentiableWithinAt ℝ
            (fun z =>
              b * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) z) W y := by
          obtain ⟨Q', hQ'⟩ := hQ
          exact ⟨b • Q', hQ'.const_smul b⟩
        have hUd : UniqueDiffWithinAt ℝ W y := hWo.uniqueDiffWithinAt hy
        have hsum : fderivWithin ℝ
            (fun z => a * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) z
              + b * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) z) W y
            = fderivWithin ℝ
                (fun z =>
                  a * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) z) W y
              + fderivWithin ℝ
                (fun z =>
                  b * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) z) W y :=
          fderivWithin_fun_add hUd hd1 hd2
        have hsm1 : fderivWithin ℝ
            (fun z =>
              a * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) z) W y
            = a • fderivWithin ℝ
                (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) W y :=
          fderivWithin_fun_const_smul hUd hP a
        have hsm2 : fderivWithin ℝ
            (fun z =>
              b * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) z) W y
            = b • fderivWithin ℝ
                (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) W y :=
          fderivWithin_fun_const_smul hUd hQ b
        rw [hsum, hsm1, hsm2]
        simp
    have hlen0 : (Statlib.Imported.IntermediateMixed.multiIndexList m).length + 0 = ∑ k, m k := by
      rw [hmlen]
      omega
    have hA' : ContDiffOn ℝ ((((Statlib.Imported.IntermediateMixed.multiIndexList m).length + 0 : ℕ)) : WithTop ℕ∞) u W := by
      rw [hlen0]
      exact huW
    have hB' : ContDiffOn ℝ ((((Statlib.Imported.IntermediateMixed.multiIndexList m).length + 0 : ℕ)) : WithTop ℕ∞) v W := by
      rw [hlen0]
      exact hvW
    have hmain := hlin (Statlib.Imported.IntermediateMixed.multiIndexList m) 0 u v hA' hB' x hxm
    have h1 := hcmp (Statlib.Imported.IntermediateMixed.multiIndexList m) (fun z => a * u z + b * v z) W hWo x hxm
    have h2 := hcmp (Statlib.Imported.IntermediateMixed.multiIndexList m) u W hWo x hxm
    have h3 := hcmp (Statlib.Imported.IntermediateMixed.multiIndexList m) v W hWo x hxm
    show iterPartial (fun z => a * u z + b * v z) (Statlib.Imported.IntermediateMixed.multiIndexList m) x
        = a * iterPartial u (Statlib.Imported.IntermediateMixed.multiIndexList m) x + b * iterPartial v (Statlib.Imported.IntermediateMixed.multiIndexList m) x
    rw [← h1, ← h2, ← h3]
    exact hmain
  have hTower : ∀ (m : Fin d → ℕ) (l : Fin d) (N : ℕ) (G : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      (∑ k, m k) + 1 ≤ N → ContDiffAt ℝ ((N : ℕ) : WithTop ℕ∞) G x →
      Statlib.Imported.IntermediateMixed.partialDeriv (Statlib.Imported.IntermediateMixed.mixedPartial G m) l x = Statlib.Imported.IntermediateMixed.mixedPartial G (m + Pi.single l (1 : ℕ)) x := by
    intro m l N G x hN hg
    have hsum1 : (∑ k : Fin d, (Pi.single l (1 : ℕ) : Fin d → ℕ) k) = 1 := by
      simp
    have hunit : Statlib.Imported.IntermediateMixed.multiIndexList (Pi.single l (1 : ℕ) : Fin d → ℕ) = [l] := by
      have key : ∀ (s : List (Fin d)), s.Nodup → l ∈ s →
          s.flatMap (fun k => List.replicate ((Pi.single l (1 : ℕ) : Fin d → ℕ) k) k) = [l] := by
        intro s
        induction s with
        | nil =>
          intro _ hmem
          simp at hmem
        | cons a s ih =>
          intro hnd hmem
          obtain ⟨ha, hs⟩ := List.nodup_cons.mp hnd
          rw [List.flatMap_cons]
          rcases List.mem_cons.mp hmem with hla | hls
          · rw [hla]
            have hzero : s.flatMap
                (fun k => List.replicate ((Pi.single a (1 : ℕ) : Fin d → ℕ) k) k) = [] := by
              rw [List.flatMap_eq_nil_iff]
              intro k hk
              have hne : k ≠ a := fun h => ha (h ▸ hk)
              simp [Pi.single_eq_of_ne hne]
            rw [hzero, List.append_nil]
            simp
          · have hne : a ≠ l := fun h => ha (h ▸ hls)
            have hzero : List.replicate ((Pi.single l (1 : ℕ) : Fin d → ℕ) a) a = [] := by
              simp [Pi.single_eq_of_ne hne]
            rw [hzero, List.nil_append]
            exact ih hs hls
      exact key (List.finRange d) (List.nodup_finRange d) (List.mem_finRange l)
    obtain ⟨u, hu_open, hu_mem, hu⟩ := hopen N G x hg
    have hle : (((∑ k, m k) + 1 : ℕ) : WithTop ℕ∞) ≤ (((N : ℕ)) : WithTop ℕ∞) := hcle _ _ hN
    have hg1 : ContDiffAt ℝ ((((∑ k, m k) + 1 : ℕ)) : WithTop ℕ∞) G x :=
      (ContDiffOn.of_le hu hle).contDiffAt (hu_open.mem_nhds hu_mem)
    have hidx : ((∑ k : Fin d, m k) + (∑ k : Fin d, (Pi.single l (1 : ℕ) : Fin d → ℕ) k))
        = (((∑ k, m k) + 1 : ℕ) : WithTop ℕ∞) := by
      rw [← hadd, hsum1]
    have hg2 : ContDiffAt ℝ
        ((∑ k : Fin d, m k) + (∑ k : Fin d, (Pi.single l (1 : ℕ) : Fin d → ℕ) k)) G x := by
      rw [hidx]
      exact hg1
    rw [hOrder m (Pi.single l (1 : ℕ)) G x hg2]
    have hstep : Statlib.Imported.IntermediateMixed.mixedPartial (Statlib.Imported.IntermediateMixed.mixedPartial G m) (Pi.single l (1 : ℕ)) x
        = Statlib.Imported.IntermediateMixed.partialDeriv (Statlib.Imported.IntermediateMixed.mixedPartial G m) l x := by
      show (Statlib.Imported.IntermediateMixed.multiIndexList (Pi.single l (1 : ℕ) : Fin d → ℕ)).foldr
          (fun j u => Statlib.Imported.IntermediateMixed.partialDeriv u j) (Statlib.Imported.IntermediateMixed.mixedPartial G m) x
        = Statlib.Imported.IntermediateMixed.partialDeriv (Statlib.Imported.IntermediateMixed.mixedPartial G m) l x
      rw [hunit]
      rfl
    exact hstep.symm
  intro m1 m2 ell kcoord c hmesh
  have hlineDeriv : ∀ (m : Fin d → ℕ) (G : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) (sigma0 : ℝ),
      ContDiffAt ℝ ((((∑ k, m k) + 1 : ℕ)) : WithTop ℕ∞) G
        (y + sigma0 • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) →
      HasDerivAt (fun σ : ℝ => Statlib.Imported.IntermediateMixed.mixedPartial G m (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
        (Statlib.Imported.IntermediateMixed.mixedPartial G (m + Pi.single ell (1 : ℕ))
          (y + sigma0 • (Pi.single ell (1 : ℝ) : Fin d → ℝ))) sigma0 := by
    intro m G y sigma0 hg
    obtain ⟨u, hu_open, hu_mem, hu⟩ :=
      hopen ((∑ k, m k) + 1) G (y + sigma0 • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) hg
    have hC : ContDiffOn ℝ ((((Statlib.Imported.IntermediateMixed.multiIndexList m).length + 1 : ℕ)) : WithTop ℕ∞) G u := by
      rw [hmlen]
      exact hu
    have hF : ContDiffOn ℝ (((1 : ℕ)) : WithTop ℕ∞)
        ((Statlib.Imported.IntermediateMixed.multiIndexList m).foldr (fun k G y => fderivWithin ℝ G u y (Pi.single k 1)) G) u :=
      hiter (Statlib.Imported.IntermediateMixed.multiIndexList m) 1 G u hu_open hC
    have hdiffFold : DifferentiableAt ℝ
        ((Statlib.Imported.IntermediateMixed.multiIndexList m).foldr (fun k G y => fderivWithin ℝ G u y (Pi.single k 1)) G)
        (y + sigma0 • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) :=
      (hF.contDiffAt (hu_open.mem_nhds hu_mem)).differentiableAt (by simp)
    have heq : Filter.EventuallyEq (nhds (y + sigma0 • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
        ((Statlib.Imported.IntermediateMixed.multiIndexList m).foldr (fun k G y => fderivWithin ℝ G u y (Pi.single k 1)) G)
        (Statlib.Imported.IntermediateMixed.mixedPartial G m) :=
      Filter.eventually_of_mem (hu_open.mem_nhds hu_mem)
        (fun z hz => hcmp (Statlib.Imported.IntermediateMixed.multiIndexList m) G u hu_open z hz)
    have hdiff : DifferentiableAt ℝ (Statlib.Imported.IntermediateMixed.mixedPartial G m)
        (y + sigma0 • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) :=
      (Filter.EventuallyEq.differentiableAt_iff heq).mp hdiffFold
    have hline0 : HasDerivAt (fun σ : ℝ => σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ))
        (Pi.single ell (1 : ℝ) : Fin d → ℝ) sigma0 := by
      simpa using (hasDerivAt_id sigma0).smul_const (Pi.single ell (1 : ℝ) : Fin d → ℝ)
    have hline : HasDerivAt (fun σ : ℝ => y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ))
        (Pi.single ell (1 : ℝ) : Fin d → ℝ) sigma0 :=
      (hasDerivAt_const_add_iff
        (f := fun σ : ℝ => σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) y).mpr hline0
    have hchain : HasDerivAt
        (fun σ : ℝ => Statlib.Imported.IntermediateMixed.mixedPartial G m (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
        (Statlib.Imported.IntermediateMixed.partialDeriv (Statlib.Imported.IntermediateMixed.mixedPartial G m) ell
          (y + sigma0 • (Pi.single ell (1 : ℝ) : Fin d → ℝ))) sigma0 :=
      hdiff.hasFDerivAt.comp_hasDerivAt sigma0 hline
    have htower := hTower m ell ((∑ k, m k) + 1) G
      (y + sigma0 • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) (le_refl _) hg
    rw [htower] at hchain
    exact hchain
  have hshiftAt : ∀ (n : ℕ) (F : (Fin d → ℝ) → ℝ) (v y : Fin d → ℝ),
      ContDiffAt ℝ (((n : ℕ)) : WithTop ℕ∞) F (y + v) →
      ContDiffAt ℝ (((n : ℕ)) : WithTop ℕ∞) (fun z => F (z + v)) y := by
    intro n F v y hF
    have hcont : ContDiff ℝ (((n : ℕ)) : WithTop ℕ∞) (fun z : Fin d → ℝ => z + v) := by
      simpa using (contDiff_id.add contDiff_const)
    exact ContDiffAt.comp_contDiffWithinAt y hF (hcont.contDiffAt (x := y)).contDiffWithinAt
  have hDelta : ∀ (m : Fin d → ℕ) (G : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      ContDiffAt ℝ ((((∑ k, m k : ℕ))) : WithTop ℕ∞) G x →
      ContDiffAt ℝ ((((∑ k, m k : ℕ))) : WithTop ℕ∞) G
        (x - (hmesh kcoord / 2) • (Pi.single kcoord (1 : ℝ) : Fin d → ℝ)) →
      ContDiffAt ℝ ((((∑ k, m k : ℕ))) : WithTop ℕ∞) G
        (x + (hmesh kcoord / 2) • (Pi.single kcoord (1 : ℝ) : Fin d → ℝ)) →
      Statlib.Imported.IntermediateMixed.mixedPartial (fun z => Statlib.Imported.IntermediateMixed.holderDelta hmesh kcoord G z) m x
        = Statlib.Imported.IntermediateMixed.holderDelta hmesh kcoord (Statlib.Imported.IntermediateMixed.mixedPartial G m) x := by
    intro m G x h1 h2 h3
    set A : Fin d → ℝ := (hmesh kcoord / 2) • (Pi.single kcoord (1 : ℝ) : Fin d → ℝ) with hAdef
    have hGm : ContDiffAt ℝ ((((∑ k, m k : ℕ))) : WithTop ℕ∞) (fun z => G (z + (-A))) x := by
      refine hshiftAt (∑ k, m k) G (-A) x ?_
      simpa only [sub_eq_add_neg] using h2
    have hGp : ContDiffAt ℝ ((((∑ k, m k : ℕ))) : WithTop ℕ∞) (fun z => G (z + A)) x :=
      hshiftAt (∑ k, m k) G A x h3
    have hS : ContDiffAt ℝ ((((∑ k, m k : ℕ))) : WithTop ℕ∞)
        (fun z => G (z + (-A)) + G (z + A)) x :=
      hGm.add hGp
    have step1 := hlinMP m 1 (-(1 / 2)) G (fun z => G (z + (-A)) + G (z + A)) x h1 hS
    have stepS := hlinMP m 1 1 (fun w => G (w + (-A))) (fun w => G (w + A)) x hGm hGp
    have ht1 : Statlib.Imported.IntermediateMixed.mixedPartial (fun w => G (w + (-A))) m x = Statlib.Imported.IntermediateMixed.mixedPartial G m (x + (-A)) :=
      htrans (Statlib.Imported.IntermediateMixed.multiIndexList m) G (-A) x
    have ht2 : Statlib.Imported.IntermediateMixed.mixedPartial (fun w => G (w + A)) m x = Statlib.Imported.IntermediateMixed.mixedPartial G m (x + A) :=
      htrans (Statlib.Imported.IntermediateMixed.multiIndexList m) G A x
    have hSfun : (fun w : Fin d → ℝ => G (w + (-A)) + G (w + A))
        = fun z => 1 * G (z + (-A)) + 1 * G (z + A) := by
      funext z
      simp
    have hfun : (fun z : Fin d → ℝ => Statlib.Imported.IntermediateMixed.holderDelta hmesh kcoord G z)
        = fun z => 1 * G z + (-(1 / 2)) * ((fun w => G (w + (-A)) + G (w + A)) z) := by
      funext z
      simp only [Statlib.Imported.IntermediateMixed.holderDelta]
      rw [← hAdef]
      simp only [sub_eq_add_neg]
      ring
    rw [hfun, step1, hSfun, stepS, ht1, ht2]
    simp only [Statlib.Imported.IntermediateMixed.holderDelta, one_mul]
    rw [← hAdef]
    simp only [sub_eq_add_neg]
    ring

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hg
    have hg'' : ContDiffAt ℝ ((∑ k : Fin d, m1 k) + (∑ k : Fin d, m2 k)) h x := by
      rw [hadd]
      exact hg
    exact hOrder m1 m2 h x hg''
  · intro N x hN hg
    have hsum1 : (∑ k : Fin d, (Pi.single ell (1 : ℕ) : Fin d → ℕ) k) = 1 := by
      simp
    have hunit : Statlib.Imported.IntermediateMixed.multiIndexList (Pi.single ell (1 : ℕ) : Fin d → ℕ) = [ell] := by
      have key : ∀ (s : List (Fin d)), s.Nodup → ell ∈ s →
          s.flatMap (fun k => List.replicate ((Pi.single ell (1 : ℕ) : Fin d → ℕ) k) k)
            = [ell] := by
        intro s
        induction s with
        | nil =>
          intro _ hmem
          simp at hmem
        | cons a s ih =>
          intro hnd hmem
          obtain ⟨ha, hs⟩ := List.nodup_cons.mp hnd
          rw [List.flatMap_cons]
          rcases List.mem_cons.mp hmem with hla | hls
          · rw [hla]
            have hzero : s.flatMap
                (fun k => List.replicate ((Pi.single a (1 : ℕ) : Fin d → ℕ) k) k) = [] := by
              rw [List.flatMap_eq_nil_iff]
              intro k hk
              have hne : k ≠ a := fun h => ha (h ▸ hk)
              simp [Pi.single_eq_of_ne hne]
            rw [hzero, List.append_nil]
            simp
          · have hne : a ≠ ell := fun h => ha (h ▸ hls)
            have hzero : List.replicate ((Pi.single ell (1 : ℕ) : Fin d → ℕ) a) a = [] := by
              simp [Pi.single_eq_of_ne hne]
            rw [hzero, List.nil_append]
            exact ih hs hls
      exact key (List.finRange d) (List.nodup_finRange d) (List.mem_finRange ell)
    obtain ⟨u, hu_open, hu_mem, hu⟩ := hopen N h x hg
    have hle : (((∑ k, m1 k) + 1 : ℕ) : WithTop ℕ∞) ≤ (((N : ℕ)) : WithTop ℕ∞) :=
      hcle _ _ hN
    have hg1 : ContDiffAt ℝ ((((∑ k, m1 k) + 1 : ℕ)) : WithTop ℕ∞) h x :=
      (ContDiffOn.of_le hu hle).contDiffAt (hu_open.mem_nhds hu_mem)
    have hidx : ((∑ k : Fin d, m1 k) + (∑ k : Fin d, (Pi.single ell (1 : ℕ) : Fin d → ℕ) k))
        = (((∑ k, m1 k) + 1 : ℕ) : WithTop ℕ∞) := by
      rw [← hadd, hsum1]
    have hg2 : ContDiffAt ℝ
        ((∑ k : Fin d, m1 k) + (∑ k : Fin d, (Pi.single ell (1 : ℕ) : Fin d → ℕ) k)) h x := by
      rw [hidx]
      exact hg1
    rw [hOrder m1 (Pi.single ell (1 : ℕ)) h x hg2]
    have hstep : Statlib.Imported.IntermediateMixed.mixedPartial (Statlib.Imported.IntermediateMixed.mixedPartial h m1) (Pi.single ell (1 : ℕ)) x
        = Statlib.Imported.IntermediateMixed.partialDeriv (Statlib.Imported.IntermediateMixed.mixedPartial h m1) ell x := by
      show (Statlib.Imported.IntermediateMixed.multiIndexList (Pi.single ell (1 : ℕ) : Fin d → ℕ)).foldr
          (fun j u => Statlib.Imported.IntermediateMixed.partialDeriv u j) (Statlib.Imported.IntermediateMixed.mixedPartial h m1) x
        = Statlib.Imported.IntermediateMixed.partialDeriv (Statlib.Imported.IntermediateMixed.mixedPartial h m1) ell x
      rw [hunit]
      rfl
    exact hstep.symm
  · intro x hg
    exact htrans (Statlib.Imported.IntermediateMixed.multiIndexList m1) h c x
  · intro a b u v x hu hv
    let m : Fin d → ℕ := m1
    obtain ⟨u₁, hu₁o, hu₁m, hu₁⟩ := hopen (∑ k, m k) u x hu
    obtain ⟨u₂, hu₂o, hu₂m, hu₂⟩ := hopen (∑ k, m k) v x hv
    let W : Set (Fin d → ℝ) := u₁ ∩ u₂
    have hWo : IsOpen W := hu₁o.inter hu₂o
    have hxm : x ∈ W := ⟨hu₁m, hu₂m⟩
    have huW : ContDiffOn ℝ ((((∑ k, m k : ℕ))) : WithTop ℕ∞) u W :=
      hu₁.mono Set.inter_subset_left
    have hvW : ContDiffOn ℝ ((((∑ k, m k : ℕ))) : WithTop ℕ∞) v W :=
      hu₂.mono Set.inter_subset_right
    have hlin : ∀ (l : List (Fin d)) (j : ℕ) (A B : (Fin d → ℝ) → ℝ),
        ContDiffOn ℝ (((l.length + j : ℕ)) : WithTop ℕ∞) A W →
        ContDiffOn ℝ (((l.length + j : ℕ)) : WithTop ℕ∞) B W →
        ∀ y ∈ W,
          (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1))
              (fun z => a * A z + b * B z)) y
            = a * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) y
              + b * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) y := by
      intro l
      induction l with
      | nil =>
        intro j A B hA hB y hy
        rfl
      | cons k l ih =>
        intro j A B hA hB y hy
        simp only [List.length_cons] at hA hB
        rw [show l.length + 1 + j = l.length + (j + 1) from by omega] at hA hB
        show fderivWithin ℝ
            (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1))
              (fun z => a * A z + b * B z)) W y (Pi.single k 1)
          = a * (fderivWithin ℝ
              (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) W y
                (Pi.single k 1))
            + b * (fderivWithin ℝ
              (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) W y
                (Pi.single k 1))
        have heq : Filter.EventuallyEq (nhdsWithin y W)
            (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1))
              (fun z => a * A z + b * B z))
            (fun z => a * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) z
              + b * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) z) :=
          Filter.Eventually.filter_mono inf_le_left
            (Filter.eventually_of_mem (hWo.mem_nhds hy)
              (fun z hz => ih (j + 1) A B hA hB z hz))
        rw [heq.fderivWithin_eq (ih (j + 1) A B hA hB y hy)]
        have hP : DifferentiableWithinAt ℝ
            (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) W y :=
          (hiter l (j + 1) A W hWo hA).differentiableOn (by simp) y hy
        have hQ : DifferentiableWithinAt ℝ
            (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) W y :=
          (hiter l (j + 1) B W hWo hB).differentiableOn (by simp) y hy
        have hd1 : DifferentiableWithinAt ℝ
            (fun z =>
              a * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) z) W y := by
          obtain ⟨P', hP'⟩ := hP
          exact ⟨a • P', hP'.const_smul a⟩
        have hd2 : DifferentiableWithinAt ℝ
            (fun z =>
              b * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) z) W y := by
          obtain ⟨Q', hQ'⟩ := hQ
          exact ⟨b • Q', hQ'.const_smul b⟩
        have hUd : UniqueDiffWithinAt ℝ W y := hWo.uniqueDiffWithinAt hy
        have hsum : fderivWithin ℝ
            (fun z => a * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) z
              + b * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) z) W y
            = fderivWithin ℝ
                (fun z =>
                  a * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) z) W y
              + fderivWithin ℝ
                (fun z =>
                  b * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) z) W y :=
          fderivWithin_fun_add hUd hd1 hd2
        have hsm1 : fderivWithin ℝ
            (fun z =>
              a * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) z) W y
            = a • fderivWithin ℝ
                (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) A) W y :=
          fderivWithin_fun_const_smul hUd hP a
        have hsm2 : fderivWithin ℝ
            (fun z =>
              b * (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) z) W y
            = b • fderivWithin ℝ
                (l.foldr (fun k G y => fderivWithin ℝ G W y (Pi.single k 1)) B) W y :=
          fderivWithin_fun_const_smul hUd hQ b
        rw [hsum, hsm1, hsm2]
        simp
    have hlen0 : (Statlib.Imported.IntermediateMixed.multiIndexList m).length + 0 = ∑ k, m k := by
      rw [hmlen]
      omega
    have hA' : ContDiffOn ℝ ((((Statlib.Imported.IntermediateMixed.multiIndexList m).length + 0 : ℕ)) : WithTop ℕ∞) u W := by
      rw [hlen0]
      exact huW
    have hB' : ContDiffOn ℝ ((((Statlib.Imported.IntermediateMixed.multiIndexList m).length + 0 : ℕ)) : WithTop ℕ∞) v W := by
      rw [hlen0]
      exact hvW
    have hmain := hlin (Statlib.Imported.IntermediateMixed.multiIndexList m) 0 u v hA' hB' x hxm
    have h1 := hcmp (Statlib.Imported.IntermediateMixed.multiIndexList m) (fun z => a * u z + b * v z) W hWo x hxm
    have h2 := hcmp (Statlib.Imported.IntermediateMixed.multiIndexList m) u W hWo x hxm
    have h3 := hcmp (Statlib.Imported.IntermediateMixed.multiIndexList m) v W hWo x hxm
    show iterPartial (fun z => a * u z + b * v z) (Statlib.Imported.IntermediateMixed.multiIndexList m) x
        = a * iterPartial u (Statlib.Imported.IntermediateMixed.multiIndexList m) x + b * iterPartial v (Statlib.Imported.IntermediateMixed.multiIndexList m) x
    rw [← h1, ← h2, ← h3]
    exact hmain
  · intro x h1 h2 h3; exact hDelta m1 h x h1 h2 h3
  · intro y hg
    have hz : (y + (0 : ℝ) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) = y := by simp
    have hd := hlineDeriv m1 h y 0 (by simpa using hg)
    rw [hz] at hd
    exact hd
  · intro y sigma0 hg
    exact hlineDeriv m1 h y sigma0 hg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s B f _ w1 w2 x _ _ hc
    have hc' : ContDiffAt ℝ ((∑ k : Fin d, w1 k) + (∑ k : Fin d, w2 k)) f x := by
      rw [hadd]
      exact hc
    exact hOrder w1 w2 f x hc'
  · intro s B f _ w1 x _ _ hc
    exact htrans (Statlib.Imported.IntermediateMixed.multiIndexList w1) f c x
  · intro s B f _ a b v w1 x _ _ hf hv
    exact hlinMP w1 a b f v x hf hv
  · intro s B f _ w1 x _ _ h1 h2 h3; exact hDelta w1 f x h1 h2 h3
  · intro s B f _ w1 y _ _ hg
    have hz : (y + (0 : ℝ) • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) = y := by simp
    have hd := hlineDeriv w1 f y 0 (by simpa using hg)
    rw [hz] at hd
    exact hd
  /- @proof-region region.target-node.session.362750e0f9d93690 end -/

end Statlib.Imported
end

