import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3555711080_661cf6d6_02e10a4f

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
theorem statopia_math_node_2887188810_8cbfe4d6 : ∀ (d N : ℕ) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hf : ContDiffWithinAt ℝ ((N : ℕ∞) : WithTop ℕ∞) g (Statlib.Imported.IntermediateMixed.unitCube d) x)
    (hx : x ∈ Statlib.Imported.IntermediateMixed.unitCube d)
    (a b : Fin N → Fin d)
    (hperm : List.Perm (List.ofFn a) (List.ofFn b)),
    (iteratedFDerivWithin ℝ N g (Statlib.Imported.IntermediateMixed.unitCube d) x)
        (fun i => (Pi.single (a i) (1 : ℝ) : Fin d → ℝ))
      = (iteratedFDerivWithin ℝ N g (Statlib.Imported.IntermediateMixed.unitCube d) x)
          (fun i => (Pi.single (b i) (1 : ℝ) : Fin d → ℝ)) := by
  /- @proof-region region.target-node.session.860cca4ef999c871 begin -/
  intro d N g x hf hx a b hperm
  have hcube : Statlib.Imported.IntermediateMixed.unitCube d = Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
    ext y
    simp [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc, Pi.le_def]
  have hUD : UniqueDiffOn ℝ (Statlib.Imported.IntermediateMixed.unitCube d) := by
    rw [hcube]
    exact UniqueDiffOn.univ_pi (fun _ => uniqueDiffOn_Icc zero_lt_one)
  have hbox_open : IsOpen (Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) 1)) :=
    isOpen_set_pi Set.finite_univ (fun i _ => isOpen_Ioo)
  have hbox_sub : Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) 1) ⊆ Statlib.Imported.IntermediateMixed.unitCube d := by
    intro y hy
    rw [hcube]
    exact fun i _ => ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2.le⟩
  have hbox_int :
      Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) 1) ⊆ interior (Statlib.Imported.IntermediateMixed.unitCube d) :=
    hbox_open.subset_interior_iff.mpr hbox_sub
  have hclos : ∀ y : Fin d → ℝ, y ∈ Statlib.Imported.IntermediateMixed.unitCube d → y ∈ closure (interior (Statlib.Imported.IntermediateMixed.unitCube d)) := by
    intro y hy
    have hyI : ∀ i : Fin d, y i ∈ Set.Icc (0 : ℝ) 1 := by
      have hy' := hy
      rw [hcube] at hy'
      exact fun i => hy' i (Set.mem_univ i)
    have hcont : Continuous (fun t : ℝ => (1 - t) • y + t • (fun _ : Fin d => (1 / 2 : ℝ))) := by
      continuity
    have himg : (fun t : ℝ => (1 - t) • y + t • (fun _ : Fin d => (1 / 2 : ℝ))) ''
        (Set.Ioo (0 : ℝ) 1) ⊆ interior (Statlib.Imported.IntermediateMixed.unitCube d) := by
      rintro _ ⟨t, ht, rfl⟩
      apply hbox_int
      intro i _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor
      · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) (hyI i).1,
          mul_pos ht.1 (show (0 : ℝ) < 1 / 2 by norm_num)]
      · nlinarith [mul_le_mul_of_nonneg_left (hyI i).2 (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]),
          ht.1]
    have hmem : (fun t : ℝ => (1 - t) • y + t • (fun _ : Fin d => (1 / 2 : ℝ))) 0 ∈
        closure (interior (Statlib.Imported.IntermediateMixed.unitCube d)) := by
      apply subset_trans (image_closure_subset_closure_image hcont) (closure_mono himg)
      refine Set.mem_image_of_mem _ ?_
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨le_refl (0 : ℝ), zero_le_one⟩
    simpa using hmem
  have hxint : x ∈ closure (interior (Statlib.Imported.IntermediateMixed.unitCube d)) := hclos x hx
  have hsymm : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (Θ : (Fin d → ℝ) → F),
      ContDiffWithinAt ℝ ((2 : ℕ∞) : WithTop ℕ∞) Θ (Statlib.Imported.IntermediateMixed.unitCube d) x →
        IsSymmSndFDerivWithinAt ℝ Θ (Statlib.Imported.IntermediateMixed.unitCube d) x := by
    intro F _ _ Θ hΘ
    exact ContDiffWithinAt.isSymmSndFDerivWithinAt hΘ (by simp) hUD hxint hx

  have main : ∀ (N : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (g : (Fin d → ℝ) → F) (x : Fin d → ℝ) (K : ℕ), N ≤ K →
      ContDiffWithinAt ℝ ((K : ℕ∞) : WithTop ℕ∞) g (Statlib.Imported.IntermediateMixed.unitCube d) x → x ∈ Statlib.Imported.IntermediateMixed.unitCube d →
      ∀ (a b : Fin N → Fin d),
        (List.ofFn a).Perm (List.ofFn b) →
        (iteratedFDerivWithin ℝ N g (Statlib.Imported.IntermediateMixed.unitCube d) x)
            (fun i => (Pi.single (a i) (1 : ℝ) : Fin d → ℝ))
          = (iteratedFDerivWithin ℝ N g (Statlib.Imported.IntermediateMixed.unitCube d) x)
              (fun i => (Pi.single (b i) (1 : ℝ) : Fin d → ℝ)) := by
    intro N
    induction N with
    | zero =>
        intro F _ _ g x K _ _ _ a b _
        have h : (fun i : Fin 0 => (Pi.single (a i) (1 : ℝ) : Fin d → ℝ))
            = fun i => (Pi.single (b i) (1 : ℝ) : Fin d → ℝ) := by
          funext i
          exact i.elim0
        rw [h]
    | succ N ih =>
        intro F _ _ g x K hNK hf hx a b hperm
        have hK' : N ≤ K := by omega
        have hnear : ∀ᶠ y in nhdsWithin x (Statlib.Imported.IntermediateMixed.unitCube d),
            ContDiffWithinAt ℝ ((K : ℕ∞) : WithTop ℕ∞) g (Statlib.Imported.IntermediateMixed.unitCube d) y := by
          obtain ⟨u, huopen, hxu, hucont⟩ :=
            ContDiffWithinAt.contDiffOn' (𝕜 := ℝ) (s := Statlib.Imported.IntermediateMixed.unitCube d) (f := g) (x := x)
              (m := ((K : ℕ∞) : WithTop ℕ∞)) (n := ((K : ℕ∞) : WithTop ℕ∞))
              le_rfl (by intro hh; simp at hh) hf
          rw [Set.insert_eq_of_mem hx] at hucont
          have hmem : Statlib.Imported.IntermediateMixed.unitCube d ∩ u ∈ nhdsWithin x (Statlib.Imported.IntermediateMixed.unitCube d) :=
            Filter.inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds (huopen.mem_nhds hxu))
          filter_upwards [hmem] with y hy
          exact (hucont.contDiffWithinAt hy).mono_of_mem_nhdsWithin
            (Filter.inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds (huopen.mem_nhds hy.2)))
        have h2 : ∀ᶠ y in nhdsWithin x (Statlib.Imported.IntermediateMixed.unitCube d),
            ∀ (w₁ w₂ : Fin N → Fin d), (List.ofFn w₁).Perm (List.ofFn w₂) →
              (iteratedFDerivWithin ℝ N g (Statlib.Imported.IntermediateMixed.unitCube d) y)
                  (fun i => (Pi.single (w₁ i) (1 : ℝ) : Fin d → ℝ))
                = (iteratedFDerivWithin ℝ N g (Statlib.Imported.IntermediateMixed.unitCube d) y)
                    (fun i => (Pi.single (w₂ i) (1 : ℝ) : Fin d → ℝ)) := by
          filter_upwards [hnear, self_mem_nhdsWithin] with y hyC hyS
          exact ih F g y K hK' hyC hyS
        have h3 : DifferentiableWithinAt ℝ
            (iteratedFDerivWithin ℝ N g (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) x :=
          ContDiffWithinAt.differentiableWithinAt_iteratedFDerivWithin
            (s := Statlib.Imported.IntermediateMixed.unitCube d) (f := g) (m := N) (n := ((K : ℕ∞) : WithTop ℕ∞)) hf
            (by exact_mod_cast (by omega : N < K))
            (by rw [Set.insert_eq_of_mem hx]; exact hUD)
        have hconv : ∀ (u : Fin d → ℝ) (w : Fin N → (Fin d → ℝ)),
            (iteratedFDerivWithin ℝ (N + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) x) (Fin.cons u w)
              = (fderivWithin ℝ (iteratedFDerivWithin ℝ N g (Statlib.Imported.IntermediateMixed.unitCube d))
                    (Statlib.Imported.IntermediateMixed.unitCube d) x u) w := by
          intro u w
          rw [fderivWithin_iteratedFDerivWithin]
          exact (continuousMultilinearCurryLeftEquiv_apply
            (iteratedFDerivWithin ℝ (N + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) x) u w).symm
        have hcons : ∀ (c : Fin d) (w₁ w₂ : Fin N → Fin d),
            (List.ofFn w₁).Perm (List.ofFn w₂) →
            (iteratedFDerivWithin ℝ (N + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) x)
                (Fin.cons (Pi.single c (1 : ℝ))
                  (fun i => (Pi.single (w₁ i) (1 : ℝ) : Fin d → ℝ)))
              = (iteratedFDerivWithin ℝ (N + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) x)
                  (Fin.cons (Pi.single c (1 : ℝ))
                    (fun i => (Pi.single (w₂ i) (1 : ℝ) : Fin d → ℝ))) := by
          intro c w₁ w₂ hw
          rw [hconv, hconv]
          exact statopia_math_node_3555711080_661cf6d6 d N F g x hx h2 h3
            (Pi.single c (1 : ℝ)) w₁ w₂ hw
        have hhN : ContDiffWithinAt ℝ ((N : ℕ∞) : WithTop ℕ∞)
            (fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) x :=
          ContDiffWithinAt.fderivWithin_right hf hUD (by exact_mod_cast hNK) hx
        have hinitvec : ∀ {n : ℕ} (u : Fin (n + 1) → Fin d),
            Fin.init (fun i => (Pi.single (u i) (1 : ℝ) : Fin d → ℝ))
              = fun i => (Pi.single ((Fin.init u) i) (1 : ℝ) : Fin d → ℝ) := by
          intro n u
          rfl
        have hfixlast : ∀ (u₁ u₂ : Fin (N + 1) → Fin d),
            (List.ofFn (Fin.init u₁)).Perm (List.ofFn (Fin.init u₂)) →
            u₁ (Fin.last N) = u₂ (Fin.last N) →
            (iteratedFDerivWithin ℝ (N + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) x)
                (fun i => (Pi.single (u₁ i) (1 : ℝ) : Fin d → ℝ))
              = (iteratedFDerivWithin ℝ (N + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) x)
                  (fun i => (Pi.single (u₂ i) (1 : ℝ) : Fin d → ℝ)) := by
          intro u₁ u₂ hp hl
          rw [iteratedFDerivWithin_succ_apply_right hUD hx,
            iteratedFDerivWithin_succ_apply_right hUD hx]
          rw [hinitvec, hinitvec]
          rw [hl]
          congr 1
          exact ih ((Fin d → ℝ) →L[ℝ] F) (fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d)) x N le_rfl hhN hx
            (Fin.init u₁) (Fin.init u₂) hp

        have hofFnCons : ∀ {n : ℕ} (c : Fin d) (w : Fin n → Fin d),
            List.ofFn (Fin.cons c w) = c :: List.ofFn w := by
          intro n c w
          simp [List.ofFn_eq_map]
        have hofFnTail : ∀ {n : ℕ} (u : Fin (n + 1) → Fin d),
            List.ofFn u = u 0 :: List.ofFn (Fin.tail u) := by
          intro n u
          exact (congrArg List.ofFn (Fin.cons_self_tail u).symm).trans
            (hofFnCons (u 0) (Fin.tail u))


        have htailvec : ∀ {n : ℕ} (u : Fin (n + 1) → Fin d),
            Fin.tail (fun i => (Pi.single (u i) (1 : ℝ) : Fin d → ℝ))
              = fun i => (Pi.single ((Fin.tail u) i) (1 : ℝ) : Fin d → ℝ) := by
          intro n u
          rfl
        have hstep : ∀ (c : Fin d) (u₁ u₂ : Fin (N + 1) → Fin d), u₁ 0 = c → u₂ 0 = c →
            (List.ofFn (Fin.tail u₁)).Perm (List.ofFn (Fin.tail u₂)) →
            (iteratedFDerivWithin ℝ (N + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) x)
                (fun i => (Pi.single (u₁ i) (1 : ℝ) : Fin d → ℝ))
              = (iteratedFDerivWithin ℝ (N + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) x)
                  (fun i => (Pi.single (u₂ i) (1 : ℝ) : Fin d → ℝ)) := by
          intro c u₁ u₂ hc1 hc2 hw
          have hv1 : (fun i => (Pi.single (u₁ i) (1 : ℝ) : Fin d → ℝ))
              = Fin.cons (Pi.single c (1 : ℝ))
                  (fun i => (Pi.single ((Fin.tail u₁) i) (1 : ℝ) : Fin d → ℝ)) := by
            have h := (Fin.cons_self_tail
              (fun i => (Pi.single (u₁ i) (1 : ℝ) : Fin d → ℝ))).symm
            rw [htailvec] at h
            rw [hc1] at h
            exact h
          have hv2 : (fun i => (Pi.single (u₂ i) (1 : ℝ) : Fin d → ℝ))
              = Fin.cons (Pi.single c (1 : ℝ))
                  (fun i => (Pi.single ((Fin.tail u₂) i) (1 : ℝ) : Fin d → ℝ)) := by
            have h := (Fin.cons_self_tail
              (fun i => (Pi.single (u₂ i) (1 : ℝ) : Fin d → ℝ))).symm
            rw [htailvec] at h
            rw [hc2] at h
            exact h
          rw [hv1, hv2]
          exact hcons c (Fin.tail u₁) (Fin.tail u₂) hw
        have herase : ∀ (x : Fin d) (A : List (Fin d)), (x :: A).erase x = A := by
          intro x A
          simp [List.erase]
        have hcancel : ∀ (x : Fin d) (A B : List (Fin d)),
            (x :: A).Perm (x :: B) → A.Perm B := by
          intro x A B h
          have h1 : ((x :: A).erase x).Perm ((x :: B).erase x) := h.erase x
          rwa [herase, herase] at h1
        have hinitTake : ∀ (u : Fin (N + 1) → Fin d),
            List.ofFn (Fin.init u) = List.take N (List.ofFn u) := by
          intro u
          have h := Fin.ofFn_take_eq_take_ofFn (Nat.le_succ N) u
          rwa [show Fin.take N (Nat.le_succ N) u = Fin.init u from rfl] at h

        have key2 : ∀ (c : Fin d) (u₁ u₂ : Fin (N + 1) → Fin d), u₁ 0 = c → u₂ 0 = c →
            (List.ofFn u₁).Perm (List.ofFn u₂) →
            (iteratedFDerivWithin ℝ (N + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) x)
                (fun i => (Pi.single (u₁ i) (1 : ℝ) : Fin d → ℝ))
              = (iteratedFDerivWithin ℝ (N + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) x)
                  (fun i => (Pi.single (u₂ i) (1 : ℝ) : Fin d → ℝ)) := by
          intro c u₁ u₂ hc1 hc2 hfull
          rw [hofFnTail u₁, hofFnTail u₂] at hfull
          rw [hc1, hc2] at hfull
          exact hstep c u₁ u₂ hc1 hc2 (hcancel c _ _ hfull)
        have hgen : ∀ (l₁ l₂ : List (Fin d)), l₁.Perm l₂ →
            ∀ (u₁ u₂ : Fin (N + 1) → Fin d), List.ofFn u₁ = l₁ → List.ofFn u₂ = l₂ →
              (iteratedFDerivWithin ℝ (N + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) x)
                  (fun i => (Pi.single (u₁ i) (1 : ℝ) : Fin d → ℝ))
                = (iteratedFDerivWithin ℝ (N + 1) g (Statlib.Imported.IntermediateMixed.unitCube d) x)
                    (fun i => (Pi.single (u₂ i) (1 : ℝ) : Fin d → ℝ)) := by
          intro l₁ l₂ hp
          induction hp with
          | nil =>
              intro u₁ u₂ e₁ e₂
              rw [hofFnTail u₁] at e₁
              exact absurd e₁ (by simp)
          | cons x h ih =>
              intro u₁ u₂ e₁ e₂
              have hc1 : u₁ 0 = x := by
                rw [hofFnTail u₁] at e₁
                exact ((List.cons.injEq (u₁ 0) (List.ofFn (Fin.tail u₁)) x _).mp e₁).1
              have hc2 : u₂ 0 = x := by
                rw [hofFnTail u₂] at e₂
                exact ((List.cons.injEq (u₂ 0) (List.ofFn (Fin.tail u₂)) x _).mp e₂).1
              exact key2 x u₁ u₂ hc1 hc2 (by rw [e₁, e₂]; exact List.Perm.cons x h)
          | swap xw yv l =>
              intro u₁ u₂ e₁ e₂
              cases l with
              | nil =>
                  have h1 : (List.ofFn u₁).length = N + 1 := by
                    rw [List.ofFn_eq_map]
                    simp
                  rw [e₁] at h1
                  simp at h1
                  have hK2 : (2 : ℕ) ≤ K := by omega
                  have hN1 : N = 1 := by omega
                  subst hN1
                  have hs : IsSymmSndFDerivWithinAt ℝ g (Statlib.Imported.IntermediateMixed.unitCube d) x := by
                    refine ContDiffWithinAt.isSymmSndFDerivWithinAt hf ?_ hUD (hclos x hx) hx
                    exact (show minSmoothness ℝ 2 ≤ ((2 : ℕ∞) : WithTop ℕ∞) from by simp).trans
                      (by exact_mod_cast hK2)
                  have hy1 : u₁ 0 = yv := by
                    rw [hofFnTail u₁] at e₁
                    exact ((List.cons.injEq (u₁ 0) (List.ofFn (Fin.tail u₁)) yv (xw :: [])).mp e₁).1
                  have hx1 : u₁ 1 = xw := by
                    rw [hofFnTail u₁] at e₁
                    have h2' := ((List.cons.injEq (u₁ 0) (List.ofFn (Fin.tail u₁))
                      yv (xw :: [])).mp e₁).2
                    rw [hofFnTail (Fin.tail u₁)] at h2'
                    exact ((List.cons.injEq ((Fin.tail u₁) 0)
                      (List.ofFn (Fin.tail (Fin.tail u₁))) xw []).mp h2').1
                  have hy2 : u₂ 0 = xw := by
                    rw [hofFnTail u₂] at e₂
                    exact ((List.cons.injEq (u₂ 0) (List.ofFn (Fin.tail u₂)) xw (yv :: [])).mp e₂).1
                  have hx2 : u₂ 1 = yv := by
                    rw [hofFnTail u₂] at e₂
                    have h2' := ((List.cons.injEq (u₂ 0) (List.ofFn (Fin.tail u₂))
                      xw (yv :: [])).mp e₂).2
                    rw [hofFnTail (Fin.tail u₂)] at h2'
                    exact ((List.cons.injEq ((Fin.tail u₂) 0)
                      (List.ofFn (Fin.tail (Fin.tail u₂))) yv []).mp h2').1
                  have hv1 : (fun i : Fin 2 => (Pi.single (u₁ i) (1 : ℝ) : Fin d → ℝ))
                      = ![Pi.single yv 1, Pi.single xw 1] := by
                    funext i
                    fin_cases i
                    · simp [hy1]
                    · simp [hx1]
                  have hv2 : (fun i : Fin 2 => (Pi.single (u₂ i) (1 : ℝ) : Fin d → ℝ))
                      = ![Pi.single xw 1, Pi.single yv 1] := by
                    funext i
                    fin_cases i
                    · simp [hy2]
                    · simp [hx2]
                  show (iteratedFDerivWithin ℝ 2 g (Statlib.Imported.IntermediateMixed.unitCube d) x)
                      (fun i : Fin 2 => (Pi.single (u₁ i) (1 : ℝ) : Fin d → ℝ))
                    = (iteratedFDerivWithin ℝ 2 g (Statlib.Imported.IntermediateMixed.unitCube d) x)
                      (fun i : Fin 2 => (Pi.single (u₂ i) (1 : ℝ) : Fin d → ℝ))
                  rw [hv1, hv2]
                  exact IsSymmSndFDerivWithinAt.iteratedFDerivWithin_cons (hf := hs) hUD hx
              | cons z l' =>
                  have hN : N = l'.length + 2 := by
                    have h1 : (List.ofFn u₁).length = N + 1 := by
                      rw [List.ofFn_eq_map]
                      simp
                    rw [e₁] at h1
                    simp at h1
                    omega
                  have htk : ∀ (k : ℕ) (a b : Fin d) (A : List (Fin d)),
                      List.take (k + 2) (a :: b :: A) = a :: b :: List.take k A := by
                    intro k a b A
                    rfl
                  refine hfixlast u₁ u₂ ?_ ?_
                  · rw [hinitTake u₁, hinitTake u₂, e₁, e₂, hN, htk, htk]
                    exact List.Perm.swap xw yv _
                  · have hofFn0 : ∀ (v : Fin 0 → Fin d), List.ofFn v = [] := by
                      intro v
                      have h := Fin.ofFn_take_eq_take_ofFn (n := 0) (m := 0) (le_refl 0) v
                      have htv : Fin.take 0 (le_refl 0) v = v := by
                        funext i
                        exact i.elim0
                      rw [htv] at h
                      simpa using h
                    have hsnocGen : ∀ (n : ℕ) (u : Fin (n + 1) → Fin d),
                        List.ofFn u = List.ofFn (Fin.init u) ++ [u (Fin.last n)] := by
                      intro n
                      induction n with
                      | zero =>
                          intro u
                          rw [hofFnTail u, hofFn0 (Fin.init u), hofFn0 (Fin.tail u)]
                          simp
                      | succ n ih =>
                          intro u
                          rw [hofFnTail u, hofFnTail (Fin.init u)]
                          rw [show (Fin.init u) 0 = u 0 from rfl]
                          rw [show Fin.tail (Fin.init u) = Fin.init (Fin.tail u) from
                            funext fun i => rfl]
                          rw [show u (Fin.last (n + 1)) = (Fin.tail u) (Fin.last n) from rfl]
                          rw [List.cons_append, ← ih (Fin.tail u)]
                    have hpref : (List.ofFn (Fin.init u₁)).Perm (List.ofFn (Fin.init u₂)) := by
                      rw [hinitTake u₁, hinitTake u₂, e₁, e₂, hN, htk, htk]
                      exact List.Perm.swap xw yv _
                    have hs1 : (yv :: xw :: z :: l' : List (Fin d))
                        = List.ofFn (Fin.init u₁) ++ [u₁ (Fin.last N)] := by
                      rw [← e₁]
                      exact hsnocGen N u₁
                    have hs2 : (xw :: yv :: z :: l' : List (Fin d))
                        = List.ofFn (Fin.init u₂) ++ [u₂ (Fin.last N)] := by
                      rw [← e₂]
                      exact hsnocGen N u₂
                    have htot : ((yv :: xw :: z :: l' : List (Fin d)) : Multiset (Fin d))
                        = ((xw :: yv :: z :: l' : List (Fin d)) : Multiset (Fin d)) :=
                      Multiset.coe_eq_coe.mpr (List.Perm.swap xw yv (z :: l'))
                    rw [hs1, hs2] at htot
                    have hP : ((List.ofFn (Fin.init u₁) : List (Fin d)) : Multiset (Fin d))
                        = ((List.ofFn (Fin.init u₂) : List (Fin d)) : Multiset (Fin d)) :=
                      Multiset.coe_eq_coe.mpr hpref
                    have hpair : ((List.ofFn (Fin.init u₁) : List (Fin d)) : Multiset (Fin d))
                          + (↑[u₁ (Fin.last N)] : Multiset (Fin d))
                        = ((List.ofFn (Fin.init u₂) : List (Fin d)) : Multiset (Fin d))
                          + (↑[u₂ (Fin.last N)] : Multiset (Fin d)) := htot
                    rw [hP] at hpair
                    have hsingle : (↑[u₁ (Fin.last N)] : Multiset (Fin d))
                        = (↑[u₂ (Fin.last N)] : Multiset (Fin d)) := add_left_cancel hpair
                    have hmem : u₁ (Fin.last N) ∈ (↑[u₁ (Fin.last N)] : Multiset (Fin d)) := by
                      simp
                    rw [hsingle] at hmem
                    simpa using hmem
          | trans h₁ h₂ ih₁ ih₂ =>
              rename_i L1 L2 L3
              intro u₁ u₂ e₁ e₂
              have hplen : ∀ {A B : List (Fin d)}, A.Perm B → A.length = B.length := by
                intro A B hAB
                induction hAB with
                | nil => rfl
                | cons x _ ih => simp [ih]
                | swap x y l => rfl
                | trans _ _ ih1 ih2 => exact ih1.trans ih2
              have htakeSelf : ∀ (n : ℕ) (l : List (Fin d)), l.length ≤ n → List.take n l = l := by
                intro n
                induction n with
                | zero =>
                    intro l hl
                    cases l with
                    | nil => rfl
                    | cons a t => exact absurd hl (by simp)
                | succ n ih =>
                    intro l hl
                    cases l with
                    | nil => rfl
                    | cons a t =>
                        show a :: List.take n t = a :: t
                        rw [ih t (by simp at hl; omega)]
              have hlen1 : L1.length = N + 1 := by
                rw [← e₁, List.ofFn_eq_map]
                simp
              have hlen : L2.length = N + 1 := (hplen h₁).symm.trans hlen1
              have hmid : List.ofFn (Fin.take (N + 1) (by omega : N + 1 ≤ L2.length) L2.get) = L2 := by
                rw [Fin.ofFn_take_get]
                exact htakeSelf (N + 1) L2 (by omega)
              exact (ih₁ u₁ _ e₁ hmid).trans (ih₂ _ u₂ hmid e₂)
        exact hgen (List.ofFn a) (List.ofFn b) hperm a b rfl rfl






  exact main N ℝ g x N le_rfl hf hx a b hperm
  /- @proof-region region.target-node.session.860cca4ef999c871 end -/

end Statlib.Imported
end

