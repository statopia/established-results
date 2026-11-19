import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2887188810_8cbfe4d6_83861003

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
theorem statopia_math_node_2863516241_0e441de0 : ∀ (d : ℕ) (u : ℕ) (f : (Fin d → ℝ) → ℝ) (w : Fin d → ℕ) (ell : Fin d)
    (z : Fin d → ℝ)
    (hf : ContDiffWithinAt ℝ ((u : ℕ∞) : WithTop ℕ∞) f (Statlib.Imported.IntermediateMixed.unitCube d) z)
    (hw : (∑ k : Fin d, w k) + 1 ≤ u)
    (hz : z ∈ Statlib.Imported.IntermediateMixed.unitCube d),
    (iteratedFDerivWithin ℝ ((Statlib.Imported.IntermediateMixed.multiIndexList w).length + 1) f (Statlib.Imported.IntermediateMixed.unitCube d) z)
        (Fin.cons (Pi.single ell (1 : ℝ) : Fin d → ℝ)
          (fun i => (Pi.single ((Statlib.Imported.IntermediateMixed.multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ)))
      = Statlib.Imported.IntermediateMixed.mixedPartialWithin d (w + Pi.single ell (1 : ℕ)) f z := by
  /- @proof-region region.target-node.session.1bf5e2af0df11837 begin -/
  intro d u f w ell z hf hw hz
  have hIoo_open : IsOpen (Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) 1)) :=
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hIoo_sub : Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) 1) ⊆ Statlib.Imported.IntermediateMixed.unitCube d := by
    intro x hx
    rw [Set.mem_pi] at hx
    simp only [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    exact ⟨fun i => le_of_lt (hx i (Set.mem_univ i)).1,
      fun i => le_of_lt (hx i (Set.mem_univ i)).2⟩
  have hInt : Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) 1) ⊆ interior (Statlib.Imported.IntermediateMixed.unitCube d) :=
    interior_maximal hIoo_sub hIoo_open
  have hclos : Statlib.Imported.IntermediateMixed.unitCube d ⊆ closure (interior (Statlib.Imported.IntermediateMixed.unitCube d)) := by
    intro x hx
    have hxI : ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 := hx
      simp only [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply] at h1
      intro i
      exact ⟨h1.1 i, h1.2 i⟩
    refine closure_mono hInt ?_
    have hmem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨le_refl 0, zero_le_one⟩
    have himg : x ∈ (fun t : ℝ => (1 - t) • x + t • (fun _ : Fin d => (1 / 2 : ℝ)))
        '' closure (Set.Ioo (0 : ℝ) 1) := by
      refine ⟨0, hmem, ?_⟩
      simp
    have hcont : Continuous (fun t : ℝ => (1 - t) • x + t • (fun _ : Fin d => (1 / 2 : ℝ))) := by
      continuity
    have hstep : (fun t : ℝ => (1 - t) • x + t • (fun _ : Fin d => (1 / 2 : ℝ)))
        '' closure (Set.Ioo (0 : ℝ) 1) ⊆
          closure ((fun t : ℝ => (1 - t) • x + t • (fun _ : Fin d => (1 / 2 : ℝ)))
            '' Set.Ioo (0 : ℝ) 1) :=
      image_closure_subset_closure_image hcont
    have hsub : (fun t : ℝ => (1 - t) • x + t • (fun _ : Fin d => (1 / 2 : ℝ)))
        '' Set.Ioo (0 : ℝ) 1 ⊆ Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) 1) := by
      rintro _ ⟨t, ht, rfl⟩
      rw [Set.mem_pi]
      intro i _
      have hi := hxI i
      rw [Set.mem_Ioo] at ht ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor
      · nlinarith [ht.1, ht.2, hi.1, hi.2]
      · nlinarith [ht.1, ht.2, hi.1, hi.2]
    exact closure_mono hsub (hstep himg)
  have hpi : Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1) = Statlib.Imported.IntermediateMixed.unitCube d := by
    ext x
    constructor
    · intro hx
      rw [Set.mem_pi] at hx
      simp only [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
      exact ⟨fun i => (hx i (Set.mem_univ i)).1, fun i => (hx i (Set.mem_univ i)).2⟩
    · intro hx
      rw [Set.mem_pi]
      intro i _
      simp only [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply] at hx
      exact ⟨hx.1 i, hx.2 i⟩
  have hUD : UniqueDiffOn ℝ (Statlib.Imported.IntermediateMixed.unitCube d) := by
    rw [← hpi]
    exact UniqueDiffOn.univ_pi (fun _ => uniqueDiffOn_Icc zero_lt_one)
  have fmCongr : ∀ (l : List (Fin d)) (F G : Fin d → List (Fin d)),
      (∀ k ∈ l, F k = G k) → l.flatMap F = l.flatMap G := by
    intro l
    induction l with
    | nil => intro F G h; rfl
    | cons x t ih =>
      intro F G h
      have h1 : F x = G x := h x (by simp)
      have h2 : ∀ k ∈ t, F k = G k := fun k hk => h k (by simp [hk])
      show F x ++ t.flatMap F = G x ++ t.flatMap G
      rw [h1, ih F G h2]
  have appL : ∀ (X p q : List (Fin d)), List.Perm p q →
      List.Perm (X ++ p) (X ++ q) := by
    intro X
    induction X with
    | nil => intro p q h; exact h
    | cons x t ih => intro p q h; exact List.Perm.cons x (ih p q h)
  have insF : ∀ (X : List (Fin d)) (a : Fin d) (Y : List (Fin d)),
      List.Perm (X ++ (a :: Y)) (a :: (X ++ Y)) := by
    intro X
    induction X with
    | nil => intro a Y; exact List.Perm.refl _
    | cons x t ih =>
      intro a Y
      exact List.Perm.trans (List.Perm.cons x (ih a Y)) (List.Perm.swap a x (t ++ Y))
  have mainPerm : ∀ (l : List (Fin d)) (f : Fin d → ℕ) (a : Fin d), l.Nodup → a ∈ l →
      List.Perm (l.flatMap (fun k => List.replicate (Function.update f a (f a + 1) k) k))
        (a :: l.flatMap (fun k => List.replicate (f k) k)) := by
    intro l
    induction l with
    | nil => intro f a hnd hmem; exact absurd hmem (by simp)
    | cons b t ih =>
      intro f a hnd hmem
      have hbt : b ∉ t := (List.nodup_cons.mp hnd).1
      have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
      have hmem' : a = b ∨ a ∈ t := by simpa using hmem
      by_cases hba : b = a
      · subst hba
        have htl : t.flatMap (fun k => List.replicate (Function.update f b (f b + 1) k) k)
            = t.flatMap (fun k => List.replicate (f k) k) := by
          refine fmCongr t _ _ ?_
          intro k hk
          rw [Function.update_apply]
          have hkb : k ≠ b := fun h => hbt (h ▸ hk)
          simp [hkb]
        have hrep : List.replicate (Function.update f b (f b + 1) b) b
            = b :: List.replicate (f b) b := by
          rw [Function.update_apply, if_pos rfl]
          exact List.replicate_succ
        show List.Perm (List.replicate (Function.update f b (f b + 1) b) b
            ++ t.flatMap (fun k => List.replicate (Function.update f b (f b + 1) k) k))
          (b :: (List.replicate (f b) b ++ t.flatMap (fun k => List.replicate (f k) k)))
        rw [htl, hrep]
        exact List.Perm.refl _
      · have hbne : b ≠ a := hba
        have hblock : List.replicate (Function.update f a (f a + 1) b) b
            = List.replicate (f b) b := by
          rw [Function.update_apply]
          simp [hbne]
        have hamem : a ∈ t := by
          rcases hmem' with h | h
          · exact absurd h.symm hba
          · exact h
        show List.Perm (List.replicate (Function.update f a (f a + 1) b) b
            ++ t.flatMap (fun k => List.replicate (Function.update f a (f a + 1) k) k))
          (a :: (List.replicate (f b) b ++ t.flatMap (fun k => List.replicate (f k) k)))
        rw [hblock]
        exact List.Perm.trans (appL _ _ _ (ih f a hnd' hamem)) (insF _ a _)
  have hfuneq : (w + Pi.single ell (1 : ℕ) : Fin d → ℕ) = Function.update w ell (w ell + 1) := by
    ext k
    rw [Function.update_apply]
    by_cases hk : k = ell
    · subst hk
      simp [Pi.single]
    · simp [Pi.single, hk]
  have hperm : List.Perm (ell :: Statlib.Imported.IntermediateMixed.multiIndexList w)
      (Statlib.Imported.IntermediateMixed.multiIndexList (w + Pi.single ell (1 : ℕ))) := by
    have hblocks : (List.finRange d).flatMap
          (fun k => List.replicate (((w + Pi.single ell (1 : ℕ) : Fin d → ℕ)) k) k)
        = (List.finRange d).flatMap
          (fun k => List.replicate (Function.update w ell (w ell + 1) k) k) := by
      refine fmCongr _ _ _ ?_
      intro k _
      rw [hfuneq]
    have hnd : (List.finRange d).Nodup := List.nodup_finRange d
    have hmem : ell ∈ List.finRange d := List.mem_finRange ell
    simp only [Statlib.Imported.IntermediateMixed.multiIndexList]
    rw [hblocks]
    exact (mainPerm (List.finRange d) w ell hnd hmem).symm
  have hlen : (Statlib.Imported.IntermediateMixed.multiIndexList (w + Pi.single ell (1 : ℕ))).length
      = (Statlib.Imported.IntermediateMixed.multiIndexList w).length + 1 := by
    simpa using hperm.length_eq.symm
  have key : ∀ (N : ℕ) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      ContDiffWithinAt ℝ ((N : ℕ∞) : WithTop ℕ∞) g (Statlib.Imported.IntermediateMixed.unitCube d) x → x ∈ Statlib.Imported.IntermediateMixed.unitCube d →
      ∀ (a b : Fin N → Fin d), List.Perm (List.ofFn a) (List.ofFn b) →
        (iteratedFDerivWithin ℝ N g (Statlib.Imported.IntermediateMixed.unitCube d) x)
            (fun i => (Pi.single (a i) (1 : ℝ) : Fin d → ℝ))
          = (iteratedFDerivWithin ℝ N g (Statlib.Imported.IntermediateMixed.unitCube d) x)
              (fun i => (Pi.single (b i) (1 : ℝ) : Fin d → ℝ)) := by
    intro N g x hg hx a b hab
    exact statopia_math_node_2887188810_8cbfe4d6 d N g x hg hx a b hab
  have hmain : (iteratedFDerivWithin ℝ ((Statlib.Imported.IntermediateMixed.multiIndexList w).length + 1) f (Statlib.Imported.IntermediateMixed.unitCube d) z)
      (Fin.cons (Pi.single ell (1 : ℝ) : Fin d → ℝ)
        (fun i => (Pi.single ((Statlib.Imported.IntermediateMixed.multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ)))
      = (iteratedFDerivWithin ℝ ((Statlib.Imported.IntermediateMixed.multiIndexList (w + Pi.single ell (1 : ℕ))).length)
          f (Statlib.Imported.IntermediateMixed.unitCube d) z)
        (fun i => (Pi.single ((Statlib.Imported.IntermediateMixed.multiIndexList (w + Pi.single ell (1 : ℕ))).get i) (1 : ℝ)
          : Fin d → ℝ)) := by
    have hlenRep : ∀ (n : ℕ) (a : Fin d), (List.replicate n a).length = n := by
      intro n
      induction n with
      | zero => intro a; rfl
      | succ n ih =>
        intro a
        rw [List.replicate_succ]
        simp [ih]
    have hlenApp : ∀ (p q : List (Fin d)), (p ++ q).length = p.length + q.length := by
      intro p
      induction p with
      | nil => intro q; simp
      | cons x t ih =>
        intro q
        show (t ++ q).length + 1 = (t.length + 1) + q.length
        rw [ih]
        omega
    have hsumMap : ∀ (l : List (Fin d)),
        (l.flatMap (fun k => List.replicate (w k) k)).length = (l.map w).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons x t ih =>
        show (List.replicate (w x) x ++ t.flatMap (fun k => List.replicate (w k) k)).length
            = (w x :: t.map w).sum
        rw [hlenApp, hlenRep, ih]
        simp
    have hsumFin : ((List.finRange d).map w).sum = ∑ i : Fin d, w i := by
      rw [← List.ofFn_eq_map]
      exact List.sum_ofFn
    have hk : (Statlib.Imported.IntermediateMixed.multiIndexList w).length + 1 ≤ u := by
      have h1 : (Statlib.Imported.IntermediateMixed.multiIndexList w).length = ∑ i : Fin d, w i := by
        simp only [Statlib.Imported.IntermediateMixed.multiIndexList]
        rw [hsumMap, hsumFin]
      omega
    have horder : ((↑((Statlib.Imported.IntermediateMixed.multiIndexList w).length + 1) : ℕ∞) : WithTop ℕ∞)
        ≤ ((↑u : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast hk
    have hfs : ContDiffWithinAt ℝ ((↑((Statlib.Imported.IntermediateMixed.multiIndexList w).length + 1) : ℕ∞) : WithTop ℕ∞)
        f (Statlib.Imported.IntermediateMixed.unitCube d) z := hf.of_le horder
    have hL1 : Fin.cons (Pi.single ell (1 : ℝ) : Fin d → ℝ)
        (fun i => (Pi.single ((Statlib.Imported.IntermediateMixed.multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ))
        = fun i : Fin ((Statlib.Imported.IntermediateMixed.multiIndexList w).length + 1) =>
            (Pi.single ((ell :: Statlib.Imported.IntermediateMixed.multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ) := by
      funext i
      refine Fin.cases ?_ ?_ i <;> simp
    have hofnGet : ∀ (l : List (Fin d)), List.ofFn (fun i : Fin l.length => l.get i) = l := by
      intro l
      exact List.ofFn_getElem l
    set l2 := Statlib.Imported.IntermediateMixed.multiIndexList (w + Pi.single ell (1 : ℕ)) with hl2
    have ofFnGetCast : ∀ (N : ℕ) (l : List (Fin d)) (h : N = l.length),
        List.ofFn (fun i : Fin N => l.get (Fin.cast h i)) = l := by
      intro N l h
      cases h
      exact hofnGet l
    have Dcast : ∀ (n m : ℕ) (h : m = n) (t : Fin n → (Fin d → ℝ)),
        (iteratedFDerivWithin ℝ n f (Statlib.Imported.IntermediateMixed.unitCube d) z) t
        = (iteratedFDerivWithin ℝ m f (Statlib.Imported.IntermediateMixed.unitCube d) z)
            (fun i : Fin m => t (Fin.cast h i)) := by
      intro n m h
      cases h
      intro t
      rfl
    have hpermPrem : List.Perm
        (List.ofFn (fun i : Fin l2.length => (ell :: Statlib.Imported.IntermediateMixed.multiIndexList w).get (Fin.cast hlen i)))
        (List.ofFn (fun i : Fin l2.length => l2.get i)) := by
      rw [ofFnGetCast _ _ hlen, hofnGet]
      exact hperm
    have hLe : l2.length ≤ (Statlib.Imported.IntermediateMixed.multiIndexList w).length + 1 := by omega
    have horderL : ((↑(l2.length) : ℕ∞) : WithTop ℕ∞)
        ≤ ((↑((Statlib.Imported.IntermediateMixed.multiIndexList w).length + 1) : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast hLe
    have hfsL : ContDiffWithinAt ℝ ((↑(l2.length) : ℕ∞) : WithTop ℕ∞)
        f (Statlib.Imported.IntermediateMixed.unitCube d) z := hfs.of_le horderL
    have hkey := key l2.length f z hfsL hz
      (fun i : Fin l2.length => (ell :: Statlib.Imported.IntermediateMixed.multiIndexList w).get (Fin.cast hlen i))
      (fun i : Fin l2.length => l2.get i)
      hpermPrem
    have hstep2 := Dcast ((Statlib.Imported.IntermediateMixed.multiIndexList w).length + 1) l2.length hlen
      (fun i : Fin ((Statlib.Imported.IntermediateMixed.multiIndexList w).length + 1) =>
        (Pi.single ((ell :: Statlib.Imported.IntermediateMixed.multiIndexList w).get i) (1 : ℝ) : Fin d → ℝ))
    rw [hL1]
    exact hstep2.trans hkey
  simpa only [Statlib.Imported.IntermediateMixed.mixedPartialWithin] using hmain
  /- @proof-region region.target-node.session.1bf5e2af0df11837 end -/

end Statlib.Imported
end

