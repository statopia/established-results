import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2557444984_43260fdf : ∀ (d : ℕ) (k : ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hf : ContDiffOn ℝ ((k : ℕ∞) : WithTop ℕ∞) f (unitCube d))
    (hx : x ∈ unitCube d)
    (l1 : Fin k → Fin d) (l2 : Fin k → Fin d)
    (hperm : (List.ofFn l1).Perm (List.ofFn l2)),
    (iteratedFDerivWithin ℝ k f (unitCube d) x)
        (fun i : Fin k => (Pi.single (l1 i) (1 : ℝ) : Fin d → ℝ)) =
      (iteratedFDerivWithin ℝ k f (unitCube d) x)
        (fun i : Fin k => (Pi.single (l2 i) (1 : ℝ) : Fin d → ℝ)) := by
  /- @proof-region region.target-node.session.688b9bb72ef00aab begin -/
  intro d k f x hf hx l1 l2 hperm
  have hU : UniqueDiffOn ℝ (unitCube d) := by
    have hcube : unitCube d = Set.univ.pi (fun _ : Fin d => Set.Icc (0:ℝ) 1) := by
      ext y
      simp [unitCube, Set.mem_Icc, Set.mem_pi, Pi.le_def]
    rw [hcube]
    exact UniqueDiffOn.univ_pi (fun _ => uniqueDiffOn_Icc_zero_one)
  have evalId : ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (g : (Fin d → ℝ) → F) (y : Fin d → ℝ),
      ContDiffWithinAt ℝ (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) g (unitCube d) y → y ∈ unitCube d →
      ∀ (c : Fin d → ℝ) (w : Fin n → (Fin d → ℝ)),
        (fderivWithin ℝ (fun z => iteratedFDerivWithin ℝ n g (unitCube d) z) (unitCube d) y c) w =
          fderivWithin ℝ (fun z => (iteratedFDerivWithin ℝ n g (unitCube d) z) w) (unitCube d) y c := by
    intro n F hF1 hF2 g y hg hy c w
    have hins : UniqueDiffOn ℝ (insert y (unitCube d)) := by
      rw [Set.insert_eq_of_mem hy]
      exact hU
    have hlt : ((n : ℕ∞) : WithTop ℕ∞) < (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
      first
        | simpa using (Nat.lt_succ_self n)
        | exact WithTop.coe_lt_coe.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n))
        | exact Nat.cast_lt.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n))
        | exact_mod_cast Nat.lt_succ_self n
    have hdiff : DifferentiableWithinAt ℝ
        (iteratedFDerivWithin ℝ n g (unitCube d)) (unitCube d) y :=
      ContDiffWithinAt.differentiableWithinAt_iteratedFDerivWithin hg hlt hins
    have hderiv : HasFDerivWithinAt (iteratedFDerivWithin ℝ n g (unitCube d))
        (fderivWithin ℝ (iteratedFDerivWithin ℝ n g (unitCube d)) (unitCube d) y) (unitCube d) y :=
      hdiff.hasFDerivWithinAt
    have hev : HasFDerivWithinAt
        (⇑(ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => (Fin d → ℝ)) F w))
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => (Fin d → ℝ)) F w) Set.univ
        ((iteratedFDerivWithin ℝ n g (unitCube d)) y) :=
      ContinuousLinearMap.hasFDerivWithinAt _
    have hcomp : HasFDerivWithinAt (fun z => (iteratedFDerivWithin ℝ n g (unitCube d) z) w)
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => (Fin d → ℝ)) F w).comp
          (fderivWithin ℝ (iteratedFDerivWithin ℝ n g (unitCube d)) (unitCube d) y)) (unitCube d) y :=
      HasFDerivWithinAt.comp y hev hderiv (fun _ _ => Set.mem_univ _)
    rw [hcomp.fderivWithin (hU.uniqueDiffWithinAt hy)]
    rfl
  have one_eq : ∀ (Ψ : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ), z ∈ unitCube d → ∀ (b : Fin d → ℝ),
      (iteratedFDerivWithin ℝ 1 Ψ (unitCube d) z) ![b] =
        (fderivWithin ℝ Ψ (unitCube d) z) b := by
    intro Ψ z hz b
    rw [iteratedFDerivWithin_succ_apply_right hU hz]
    simp
  have hcl : ∀ y : Fin d → ℝ, y ∈ unitCube d → y ∈ closure (interior (unitCube d)) := by
    intro y hy
    have hyI : ∀ i : Fin d, y i ∈ Set.Icc (0:ℝ) 1 := by
      intro i
      have h := hy
      simp only [unitCube, Set.mem_Icc, Pi.le_def] at h
      exact ⟨h.1 i, h.2 i⟩
    have hopen : IsOpen (Set.univ.pi (fun _ : Fin d => Set.Ioo (0:ℝ) 1)) :=
      isOpen_set_pi Set.finite_univ (fun i _ => isOpen_Ioo)
    have hsub : Set.univ.pi (fun _ : Fin d => Set.Ioo (0:ℝ) 1) ⊆ interior (unitCube d) := by
      refine interior_maximal ?_ hopen
      intro z hz
      simp only [Set.mem_pi, Set.mem_univ, forall_const] at hz
      simp only [unitCube, Set.mem_Icc, Pi.le_def]
      exact ⟨fun i => le_of_lt (hz i).1, fun i => le_of_lt (hz i).2⟩
    set c : Fin d → ℝ := fun _ => (1/2 : ℝ) with hc
    have hmem : ∀ n : ℕ, y + (1/((n:ℝ)+1)) • (c - y) ∈ interior (unitCube d) := by
      intro n
      apply hsub
      simp only [Set.mem_pi, Set.mem_univ, forall_const, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, hc, smul_eq_mul]
      intro i
      have hyi := hyI i
      have ht0 : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      have ht1 : 1/((n:ℝ)+1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        push_cast
        linarith
      constructor
      · nlinarith [hyi.1, hyi.2, ht0, ht1]
      · nlinarith [hyi.1, hyi.2, ht0, ht1]
    refine mem_closure_iff_seq_limit.mpr ⟨fun n => y + (1/((n:ℝ)+1)) • (c - y), hmem, ?_⟩
    have h0 : Filter.Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) Filter.atTop (nhds (0:ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcont : Filter.Tendsto (fun t : ℝ => y + t • (c - y)) (nhds (0:ℝ)) (nhds y) := by
      have hcont' : Continuous fun t : ℝ => y + t • (c - y) := by continuity
      simpa using hcont'.tendsto 0
    simpa using hcont.comp h0
  have hswap : ∀ (k : ℕ) (w : Fin k → (Fin d → ℝ)) (a b y : Fin d → ℝ),
      ContDiffOn ℝ (((k + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) f (unitCube d) → y ∈ unitCube d →
      (iteratedFDerivWithin ℝ (k+2) f (unitCube d) y) (Fin.cons a (Fin.cons b w)) =
        (iteratedFDerivWithin ℝ (k+2) f (unitCube d) y) (Fin.cons b (Fin.cons a w)) := by
    intro k w a b y hfN hy
    set Φ : (Fin d → ℝ) → ℝ := fun z => (iteratedFDerivWithin ℝ k f (unitCube d) z) w with hΦ
    have hcoefOn : ContDiffOn ℝ (((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) f (unitCube d) := by
      refine hfN.of_le ?_
      first
        | exact_mod_cast (show k + 1 ≤ k + 2 by omega)
        | simpa using (Nat.le_succ (k+1) : k + 1 ≤ k + 2)
    have hcoef : ∀ z ∈ unitCube d, ContDiffWithinAt ℝ (((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) f (unitCube d) z :=
      fun z hz => hcoefOn.contDiffWithinAt hz
    have hbase : ContDiffWithinAt ℝ (((k + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) f (unitCube d) y :=
      hfN.contDiffWithinAt hy
    have h2k : ContDiffWithinAt ℝ 2 (iteratedFDerivWithin ℝ k f (unitCube d)) (unitCube d) y :=
      ContDiffWithinAt.iteratedFDerivWithin_right hbase hU
        (by rw [show k + 2 = 2 + k from by omega]; push_cast;
            first | exact le_refl _ | exact le_of_eq (add_comm _ _)) hy
    have hΦc : ContDiffWithinAt ℝ 2 Φ (unitCube d) y := by
      have hev : ContDiff ℝ 2 (⇑(ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => (Fin d → ℝ)) ℝ w)) :=
        ContinuousLinearMap.contDiff _
      have hcomp := ContDiffWithinAt.comp y
        (g := ⇑(ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => (Fin d → ℝ)) ℝ w))
        (f := iteratedFDerivWithin ℝ k f (unitCube d)) (t := Set.univ)
        hev.contDiffWithinAt h2k (fun _ _ => Set.mem_univ _)
      simpa [Φ, Function.comp] using hcomp
    have hS : IsSymmSndFDerivWithinAt ℝ Φ (unitCube d) y :=
      ContDiffWithinAt.isSymmSndFDerivWithinAt hΦc
        (by first | norm_num [minSmoothness] | simp [minSmoothness] | decide) hU (hcl y hy) hy
    have h2 : ∀ z ∈ unitCube d, (iteratedFDerivWithin ℝ (k+1) f (unitCube d) z) (Fin.cons b w) =
        fderivWithin ℝ Φ (unitCube d) z b := by
      intro z hz
      rw [iteratedFDerivWithin_succ_apply_left]
      simp only [Fin.cons_zero, Fin.tail_cons]
      rw [evalId k ℝ f z (hcoef z hz) hz b w]
    have h3 : fderivWithin ℝ (fun z => (iteratedFDerivWithin ℝ (k+1) f (unitCube d) z) (Fin.cons b w))
          (unitCube d) y =
        fderivWithin ℝ (fun z => fderivWithin ℝ Φ (unitCube d) z b) (unitCube d) y :=
      fderivWithin_congr h2 (h2 y hy)
    have hL : (iteratedFDerivWithin ℝ (k+2) f (unitCube d) y) (Fin.cons a (Fin.cons b w)) =
        fderivWithin ℝ (fun z => fderivWithin ℝ Φ (unitCube d) z b) (unitCube d) y a := by
      rw [iteratedFDerivWithin_succ_apply_left]
      simp only [Fin.cons_zero, Fin.tail_cons]
      rw [evalId (k+1) ℝ f y hbase hy a (Fin.cons b w), h3]
    have h2' : ∀ z ∈ unitCube d, (iteratedFDerivWithin ℝ (k+1) f (unitCube d) z) (Fin.cons a w) =
        fderivWithin ℝ Φ (unitCube d) z a := by
      intro z hz
      rw [iteratedFDerivWithin_succ_apply_left]
      simp only [Fin.cons_zero, Fin.tail_cons]
      rw [evalId k ℝ f z (hcoef z hz) hz a w]
    have hR : (iteratedFDerivWithin ℝ (k+2) f (unitCube d) y) (Fin.cons b (Fin.cons a w)) =
        fderivWithin ℝ (fun z => fderivWithin ℝ Φ (unitCube d) z a) (unitCube d) y b := by
      rw [iteratedFDerivWithin_succ_apply_left]
      simp only [Fin.cons_zero, Fin.tail_cons]
      rw [evalId (k+1) ℝ f y hbase hy b (Fin.cons a w)]
      rw [fderivWithin_congr h2' (h2' y hy)]
    have hsym := IsSymmSndFDerivWithinAt.iteratedFDerivWithin_cons (hf := hS) (v := a) (w := b) hU hy
    have hΦa : (iteratedFDerivWithin ℝ 2 Φ (unitCube d) y) ![a,b] =
        fderivWithin ℝ (fun z => fderivWithin ℝ Φ (unitCube d) z b) (unitCube d) y a := by
      rw [iteratedFDerivWithin_succ_apply_left]
      simp only [Matrix.cons_val_zero]
      rw [show ((fderivWithin ℝ (iteratedFDerivWithin ℝ 1 Φ (unitCube d)) (unitCube d) y) a) (Fin.tail ![a,b])
          = fderivWithin ℝ (fun z => (iteratedFDerivWithin ℝ 1 Φ (unitCube d) z) (Fin.tail ![a,b]))
              (unitCube d) y a
          from evalId 1 ℝ Φ y (by simpa using hΦc) hy a (Fin.tail ![a,b])]
      rw [fderivWithin_congr (f₁ := fun z => (iteratedFDerivWithin ℝ 1 Φ (unitCube d) z) (Fin.tail ![a,b]))
        (f := fun z => (fderivWithin ℝ Φ (unitCube d) z) b)
        (fun z hz => one_eq Φ z hz b) (one_eq Φ y hy b)]
    have hΦb : (iteratedFDerivWithin ℝ 2 Φ (unitCube d) y) ![b,a] =
        fderivWithin ℝ (fun z => fderivWithin ℝ Φ (unitCube d) z a) (unitCube d) y b := by
      rw [iteratedFDerivWithin_succ_apply_left]
      simp only [Matrix.cons_val_zero]
      rw [show ((fderivWithin ℝ (iteratedFDerivWithin ℝ 1 Φ (unitCube d)) (unitCube d) y) b) (Fin.tail ![b,a])
          = fderivWithin ℝ (fun z => (iteratedFDerivWithin ℝ 1 Φ (unitCube d) z) (Fin.tail ![b,a]))
              (unitCube d) y b
          from evalId 1 ℝ Φ y (by simpa using hΦc) hy b (Fin.tail ![b,a])]
      rw [fderivWithin_congr (f₁ := fun z => (iteratedFDerivWithin ℝ 1 Φ (unitCube d) z) (Fin.tail ![b,a]))
        (f := fun z => (fderivWithin ℝ Φ (unitCube d) z) a)
        (fun z hz => one_eq Φ z hz a) (one_eq Φ y hy a)]
    rw [hL, hR]
    exact hΦa.symm.trans (hsym.trans hΦb)
  have keyK : ∀ (L1 L2 : List (Fin d)), L1.Perm L2 → ∀ (k : ℕ) (h1 : L1.length = k) (h2 : L2.length = k)
      (y : Fin d → ℝ), y ∈ unitCube d →
      ContDiffOn ℝ ((k : ℕ∞) : WithTop ℕ∞) f (unitCube d) →
      (iteratedFDerivWithin ℝ k f (unitCube d) y)
          (fun i : Fin k => (Pi.single (L1.get ⟨i.1, by rw [h1]; exact i.2⟩) (1 : ℝ) : Fin d → ℝ)) =
        (iteratedFDerivWithin ℝ k f (unitCube d) y)
          (fun i : Fin k => (Pi.single (L2.get ⟨i.1, by rw [h2]; exact i.2⟩) (1 : ℝ) : Fin d → ℝ)) := by
    have hmono : ∀ (a b : ℕ), a ≤ b → ContDiffOn ℝ (((b : ℕ) : ℕ∞) : WithTop ℕ∞) f (unitCube d) →
        ContDiffOn ℝ (((a : ℕ) : ℕ∞) : WithTop ℕ∞) f (unitCube d) := by
      intro a b hab h
      exact h.of_le (by exact_mod_cast hab)
    have hcons_step : ∀ (n : ℕ) (W1 W2 : Fin n → (Fin d → ℝ)) (y : Fin d → ℝ), y ∈ unitCube d →
        (∀ z ∈ unitCube d, (iteratedFDerivWithin ℝ n f (unitCube d) z) W1 =
          (iteratedFDerivWithin ℝ n f (unitCube d) z) W2) →
        ContDiffWithinAt ℝ (((n+1 : ℕ) : ℕ∞) : WithTop ℕ∞) f (unitCube d) y →
        ∀ (c : Fin d → ℝ),
          (iteratedFDerivWithin ℝ (n+1) f (unitCube d) y) (Fin.cons c W1) =
            (iteratedFDerivWithin ℝ (n+1) f (unitCube d) y) (Fin.cons c W2) := by
      intro n W1 W2 y hy hpt hc c
      rw [iteratedFDerivWithin_succ_apply_left, iteratedFDerivWithin_succ_apply_left]
      simp only [Fin.cons_zero, Fin.tail_cons]
      rw [evalId n ℝ f y hc hy c W1, evalId n ℝ f y hc hy c W2]
      rw [fderivWithin_congr (f₁ := fun z => (iteratedFDerivWithin ℝ n f (unitCube d) z) W1)
        (f := fun z => (iteratedFDerivWithin ℝ n f (unitCube d) z) W2) hpt (hpt y hy)]
    have tup_cons : ∀ (n : ℕ) (a : Fin d) (l : List (Fin d)) (h : (a :: l).length = n + 1)
        (hl : l.length = n),
        (fun i : Fin (n+1) =>
            (Pi.single ((a :: l).get ⟨i.1, by rw [h]; exact i.2⟩) (1:ℝ) : Fin d → ℝ)) =
          Fin.cons (Pi.single a (1:ℝ))
            (fun j : Fin n => (Pi.single (l.get ⟨j.1, by rw [hl]; exact j.2⟩) (1:ℝ) : Fin d → ℝ)) := by
      intro n a l h hl
      rw [← Fin.cons_self_tail (fun i : Fin (n+1) =>
        (Pi.single ((a :: l).get ⟨i.1, by rw [h]; exact i.2⟩) (1:ℝ) : Fin d → ℝ))]
      congr 1
      all_goals simp
    have tup_swap : ∀ (n : ℕ) (a b : Fin d) (l : List (Fin d)) (h : (a :: b :: l).length = n + 2)
        (hl : l.length = n),
        (fun i : Fin (n+2) =>
            (Pi.single ((a :: b :: l).get ⟨i.1, by rw [h]; exact i.2⟩) (1:ℝ) : Fin d → ℝ)) =
          Fin.cons (Pi.single a (1:ℝ)) (Fin.cons (Pi.single b (1:ℝ))
            (fun j : Fin n => (Pi.single (l.get ⟨j.1, by rw [hl]; exact j.2⟩) (1:ℝ) : Fin d → ℝ))) := by
      intro n a b l h hl
      have h2 : (b :: l).length = n + 1 := by
        rw [show (b :: l).length = l.length + 1 from rfl, hl]
      have e1 := tup_cons (n+1) a (b :: l) h h2
      have e2 := tup_cons n b l h2 hl
      refine e1.trans ?_
      rw [e2]
    intro L1 L2 hperm
    induction hperm with
    | nil =>
      intro k h1 h2 y hy hf
      have hk : k = 0 := by simpa using h1.symm
      subst hk
      congr 1
    | cons a h ih =>
      rename_i l1 l2
      intro k h1 h2 y hy hf
      have hk : k = l1.length + 1 := h1.symm
      subst hk
      have h2' : l2.length = l1.length := by
        have hc : l2.length + 1 = l1.length + 1 := h2
        omega
      have hpt : ∀ z ∈ unitCube d, (iteratedFDerivWithin ℝ l1.length f (unitCube d) z)
            (fun j : Fin l1.length => (Pi.single (l1.get ⟨j.1, j.2⟩) (1:ℝ) : Fin d → ℝ)) =
          (iteratedFDerivWithin ℝ l1.length f (unitCube d) z)
            (fun j : Fin l1.length =>
              (Pi.single (l2.get ⟨j.1, by rw [h2']; exact j.2⟩) (1:ℝ) : Fin d → ℝ)) :=
        fun z hz => ih l1.length rfl h2' z hz (hmono l1.length (l1.length+1) (by omega) hf)
      have hstep := hcons_step l1.length
        (fun j : Fin l1.length => (Pi.single (l1.get ⟨j.1, j.2⟩) (1:ℝ) : Fin d → ℝ))
        (fun j : Fin l1.length =>
          (Pi.single (l2.get ⟨j.1, by rw [h2']; exact j.2⟩) (1:ℝ) : Fin d → ℝ))
        y hy hpt (hf.contDiffWithinAt hy) (Pi.single a (1:ℝ))
      exact (congrArg (fun W => (iteratedFDerivWithin ℝ (l1.length+1) f (unitCube d) y) W)
          (tup_cons l1.length a l1 h1 rfl)).trans
        (hstep.trans (congrArg (fun W => (iteratedFDerivWithin ℝ (l1.length+1) f (unitCube d) y) W)
          (tup_cons l1.length a l2 h2 h2')).symm)
    | swap a b l =>
      intro k h1 h2 y hy hf
      have hk : k = l.length + 2 := h1.symm
      subst hk
      exact (congrArg (fun W => (iteratedFDerivWithin ℝ (l.length+2) f (unitCube d) y) W)
          (tup_swap l.length b a l h1 rfl)).trans
        ((hswap l.length
          (fun j : Fin l.length => (Pi.single (l.get ⟨j.1, j.2⟩) (1:ℝ) : Fin d → ℝ))
          (Pi.single b (1:ℝ)) (Pi.single a (1:ℝ)) y hf hy).trans
          (congrArg (fun W => (iteratedFDerivWithin ℝ (l.length+2) f (unitCube d) y) W)
            (tup_swap l.length a b l h2 rfl)).symm)
    | trans hA hB ihA ihB =>
      rename_i Lmid Lright
      intro k h1 h2 y hy hf
      have hlen : Lmid.length = k := hA.length_eq.symm.trans h1
      exact (ihA k h1 hlen y hy hf).trans (ihB k hlen h2 y hy hf)
  have hb1 : (fun i : Fin k => (Pi.single (l1 i) (1:ℝ) : Fin d → ℝ)) =
      (fun i : Fin k =>
        (Pi.single ((List.ofFn l1).get ⟨i.1, by rw [List.length_ofFn]; exact i.2⟩) (1:ℝ) : Fin d → ℝ)) := by
    funext i
    congr 1
    rw [List.get_ofFn]
    congr 1
  have hb2 : (fun i : Fin k => (Pi.single (l2 i) (1:ℝ) : Fin d → ℝ)) =
      (fun i : Fin k =>
        (Pi.single ((List.ofFn l2).get ⟨i.1, by rw [List.length_ofFn]; exact i.2⟩) (1:ℝ) : Fin d → ℝ)) := by
    funext i
    congr 1
    rw [List.get_ofFn]
    congr 1
  rw [hb1, hb2]
  exact keyK (List.ofFn l1) (List.ofFn l2) hperm k List.length_ofFn List.length_ofFn x hx hf
  /- @proof-region region.target-node.session.688b9bb72ef00aab end -/

end

end Statlib.Imported

