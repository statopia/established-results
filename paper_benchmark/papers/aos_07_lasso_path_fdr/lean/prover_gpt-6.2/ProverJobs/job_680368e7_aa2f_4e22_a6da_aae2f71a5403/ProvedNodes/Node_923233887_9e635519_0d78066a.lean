import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem gaussian_matrix_ae_eval_mv_polynomial_ne_zero_9e635519 : ∀ (n p : ℕ) (hn : 0 < n) (f : LassoDesign n p → ℝ)
    (hf : Measurable f)
    (hAffine : ∀ (X : LassoDesign n p) (i : Fin n) (j : Fin p) (t : ℝ),
      f (Function.update X i (Function.update (X i) j t)) =
        (1 - t) * f (Function.update X i (Function.update (X i) j 0)) +
          t * f (Function.update X i (Function.update (X i) j 1)))
    (hNonzero : ∃ X₀ : LassoDesign n p, f X₀ ≠ 0),
    let μ : Measure (LassoDesign n p) :=
      Measure.pi (fun _ : Fin n =>
        Measure.pi (fun _ : Fin p => gaussianReal 0 ((n : ℝ≥0)⁻¹)))
    ∀ᵐ X ∂μ, f X ≠ 0 := by
  /- @proof-region region.target-node.session.73392f3a5a73af8e begin -/
  intro n p hn f hf hAffine hNonzero
  let ν : Measure ℝ := gaussianReal 0 ((n : ℝ≥0)⁻¹)
  change ∀ᵐ X ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin p => ν)), f X ≠ 0
  haveI : NoAtoms ν := by
    dsimp [ν]
    apply noAtoms_gaussianReal
    positivity
  let cons {A : Type} {k : ℕ} (a : A) (y : Fin k → A) : Fin (k + 1) → A :=
    @Fin.cons k (fun _ => A) a y
  have hcons_equiv (A : Type) [MeasurableSpace A] (k : ℕ) (z : A × (Fin k → A)) :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => A) 0).symm z =
        cons z.1 z.2 := by
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
    rfl
  have hcons_meas (A : Type) [MeasurableSpace A] (k : ℕ) :
      Measurable (fun z : A × (Fin k → A) => cons z.1 z.2) := by
    convert (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => A) 0).symm.measurable using 1
    funext z
    exact (hcons_equiv A k z).symm
  have hsplit (A : Type) [MeasurableSpace A] (ρ : Measure A) [IsProbabilityMeasure ρ]
      (k : ℕ) (g : (Fin (k + 1) → A) → ℝ) (hg : Measurable g)
      (h : ∀ᵐ y ∂Measure.pi (fun _ : Fin k => ρ), ∀ᵐ a ∂ρ, g (cons a y) ≠ 0) :
      ∀ᵐ x ∂Measure.pi (fun _ : Fin (k + 1) => ρ), g x ≠ 0 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => A) 0
    have hpres : MeasurePreserving e (Measure.pi (fun _ : Fin (k + 1) => ρ))
        (ρ.prod (Measure.pi (fun _ : Fin k => ρ))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ρ) 0
    have hm : MeasurableSet {z : A × (Fin k → A) | g (cons z.1 z.2) ≠ 0} :=
      ((measurableSet_singleton (0 : ℝ)).preimage (hg.comp (hcons_meas A k))).compl
    have hp : ∀ᵐ z ∂ρ.prod (Measure.pi (fun _ : Fin k => ρ)), g (cons z.1 z.2) ≠ 0 :=
      (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 h)
    have hpull : ∀ᵐ x ∂Measure.pi (fun _ : Fin (k + 1) => ρ),
        g (cons (e x).1 (e x).2) ≠ 0 := by
      exact hpres.quasiMeasurePreserving.ae hp
    filter_upwards [hpull] with x hx
    rw [← hcons_equiv A k (e x)] at hx
    change g (e.symm (e x)) ≠ 0 at hx
    simpa only [e.symm_apply_apply] using hx
  have hcons_repr (A : Type) (k : ℕ) (x : Fin (k + 1) → A) :
      cons (x 0) (fun i : Fin k => x i.succ) = x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [cons, Fin.cons_zero]
    · simp [cons, Fin.cons_succ]
  have hcons_update (A : Type) {k : ℕ} (a : A) (y : Fin k → A) (i : Fin k) (b : A) :
      cons a (Function.update y i b) = Function.update (cons a y) i.succ b := by
    funext l
    refine Fin.cases ?_ (fun j => ?_) l
    · simp [cons, Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero i).symm]
    · by_cases h : j = i
      · subst j
        simp [cons, Fin.cons_succ]
      · simp [cons, Fin.cons_succ, Function.update_of_ne h,
          Function.update_of_ne (show j.succ ≠ i.succ from fun he => h (Fin.succ_inj.mp he))]
  have hcons_head (A : Type) {k : ℕ} (a b : A) (y : Fin k → A) :
      cons b y = Function.update (cons a y) 0 b := by
    funext l
    refine Fin.cases ?_ (fun j => ?_) l
    · simp [cons, Fin.cons_zero]
    · simp [cons, Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero _)]
  have hsection_meas (A : Type) [MeasurableSpace A] (k : ℕ) (a : A) :
      Measurable (fun y : Fin k → A => cons a y) :=
    (hcons_meas A k).comp (measurable_const.prodMk measurable_id)
  have hline (u v : ℝ) (h : u ≠ 0 ∨ v ≠ 0) :
      ∀ᵐ t ∂ν, (1 - t) * u + t * v ≠ 0 := by
    by_cases huv : v = u
    · have hu : u ≠ 0 := by simpa only [huv, or_self] using h
      apply Filter.Eventually.of_forall
      intro t
      rw [huv, show (1 - t) * u + t * u = u by ring]
      exact hu
    · have hd : v - u ≠ 0 := sub_ne_zero.mpr huv
      filter_upwards [ν.ae_ne (-u / (v - u))] with t ht
      intro hzero
      apply ht
      apply (eq_div_iff hd).2
      calc
        t * (v - u) = ((1 - t) * u + t * v) - u := by ring
        _ = -u := by rw [hzero, zero_sub]
  let Aff (k : ℕ) (g : (Fin k → ℝ) → ℝ) : Prop :=
    ∀ (x : Fin k → ℝ) (j : Fin k) (t : ℝ),
      g (Function.update x j t) =
        (1 - t) * g (Function.update x j 0) + t * g (Function.update x j 1)
  have hrow : ∀ (k : ℕ) (g : (Fin k → ℝ) → ℝ), Measurable g → Aff k g →
      (∃ x, g x ≠ 0) → ∀ᵐ x ∂Measure.pi (fun _ : Fin k => ν), g x ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro g _ _ ⟨x₀, hx₀⟩
      exact Filter.Eventually.of_forall (fun x => (Subsingleton.elim x₀ x) ▸ hx₀)
    | succ k ih =>
      intro g hg ha ⟨x₀, hx₀⟩
      have hend (a : ℝ) : Aff k (fun y => g (cons a y)) := by
        intro y j t
        simpa only [← hcons_update] using ha (cons a y) j.succ t
      have hform (y : Fin k → ℝ) (t : ℝ) :
          g (cons t y) = (1 - t) * g (cons 0 y) + t * g (cons 1 y) := by
        simpa only [← hcons_head] using ha (cons (0 : ℝ) y) 0 t
      let y₀ : Fin k → ℝ := fun j => x₀ j.succ
      have htest : g (cons (0 : ℝ) y₀) ≠ 0 ∨ g (cons (1 : ℝ) y₀) ≠ 0 := by
        by_contra! hz
        have hh := hform y₀ (x₀ 0)
        rw [hz.1, hz.2, mul_zero, mul_zero, add_zero] at hh
        exact hx₀ ((congrArg g (hcons_repr ℝ k x₀)).symm.trans hh)
      have hnz : ∀ᵐ y ∂Measure.pi (fun _ : Fin k => ν),
          g (cons (0 : ℝ) y) ≠ 0 ∨ g (cons (1 : ℝ) y) ≠ 0 := by
        rcases htest with h0 | h1
        · exact (ih _ (hg.comp (hsection_meas ℝ k 0)) (hend 0) ⟨y₀, h0⟩).mono
            (fun _ hy => Or.inl hy)
        · exact (ih _ (hg.comp (hsection_meas ℝ k 1)) (hend 1) ⟨y₀, h1⟩).mono
            (fun _ hy => Or.inr hy)
      apply hsplit ℝ ν k g hg
      filter_upwards [hnz] with y hy
      filter_upwards [hline _ _ hy] with t ht
      rwa [hform]
  let AffMat (k : ℕ) (g : LassoDesign k p → ℝ) : Prop :=
    ∀ (x : LassoDesign k p) (i : Fin k) (j : Fin p) (t : ℝ),
      g (Function.update x i (Function.update (x i) j t)) =
        (1 - t) * g (Function.update x i (Function.update (x i) j 0)) +
          t * g (Function.update x i (Function.update (x i) j 1))
  let ρ : Measure (Fin p → ℝ) := Measure.pi (fun _ : Fin p => ν)
  have hmat : ∀ (k : ℕ) (g : LassoDesign k p → ℝ), Measurable g → AffMat k g →
      (∃ x, g x ≠ 0) → ∀ᵐ x ∂Measure.pi (fun _ : Fin k => ρ), g x ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro g _ _ ⟨x₀, hx₀⟩
      exact Filter.Eventually.of_forall (fun x => (Subsingleton.elim x₀ x) ▸ hx₀)
    | succ k ih =>
      intro g hg ha ⟨x₀, hx₀⟩
      let a₀ := x₀ 0
      let y₀ := fun i : Fin k => x₀ i.succ
      have htail : AffMat k (fun y => g (cons a₀ y)) := by
        intro y i j t
        simpa only [← hcons_update, cons, Fin.cons_succ] using ha (cons a₀ y) i.succ j t
      have htest : g (cons a₀ y₀) ≠ 0 := (congrArg g (hcons_repr _ k x₀)).symm ▸ hx₀
      have hnz : ∀ᵐ y ∂Measure.pi (fun _ : Fin k => ρ), g (cons a₀ y) ≠ 0 :=
        ih _ (hg.comp (hsection_meas (Fin p → ℝ) k a₀)) htail ⟨y₀, htest⟩
      apply hsplit (Fin p → ℝ) ρ k g hg
      filter_upwards [hnz] with y hy
      apply hrow p (fun a => g (cons a y)) _ _ ⟨a₀, hy⟩
      · exact hg.comp ((hcons_meas (Fin p → ℝ) k).comp (measurable_id.prodMk measurable_const))
      · intro a j t
        simpa only [← hcons_head, cons, Fin.cons_zero] using ha (cons a y) 0 j t
  exact hmat n f hf hAffine hNonzero
  /- @proof-region region.target-node.session.73392f3a5a73af8e end -/

end

end Statlib.Imported

