import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base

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
theorem normalized_coordinate_iterated_deriv_eq_a6f7e454 : ∀ (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ ⊤ f)
    (α : Fin d → ℕ) (m : ℕ) (hm : m = ∑ j : Fin d, α j)
    (x : Fin d → ℝ)
    (u : Fin m → Fin d)
    (hu : ∀ j : Fin d,
      (Finset.univ.filter (fun k : Fin m => u k = j)).card = α j),
    (multiFact α / (Nat.factorial m : ℝ)) *
      (∑ v : Fin m → Fin d,
        if (∀ j : Fin d,
              (Finset.univ.filter (fun k : Fin m => v k = j)).card = α j)
        then (iteratedFDeriv ℝ m f x)
          (fun k : Fin m => fun j : Fin d => if j = v k then (1 : ℝ) else 0)
        else 0)
      = (iteratedFDeriv ℝ m f x)
          (fun k : Fin m => fun j : Fin d => if j = u k then (1 : ℝ) else 0) := by
  /- @proof-region region.target-node.session.e80fc8a57b32aaff begin -/
  intro d f hf α m hm x u hu
  classical
  let D : (Fin m → Fin d) → ℝ := fun v =>
    (iteratedFDeriv ℝ m f x)
      (fun k : Fin m => fun j : Fin d => if j = v k then (1 : ℝ) else 0)
  let S : Finset (Fin m → Fin d) :=
    Finset.univ.filter (fun v : Fin m → Fin d =>
      ∀ j : Fin d, (Finset.univ.filter (fun k : Fin m => v k = j)).card = α j)
  have hsum_indicator :
      (∑ v : Fin m → Fin d,
        if (∀ j : Fin d,
              (Finset.univ.filter (fun k : Fin m => v k = j)).card = α j)
        then D v else 0) = ∑ v ∈ S, D v := by
    simpa [S] using
      (Finset.sum_filter (s := (Finset.univ : Finset (Fin m → Fin d)))
        (p := fun v : Fin m → Fin d => ∀ j : Fin d,
          (Finset.univ.filter (fun k : Fin m => v k = j)).card = α j) D).symm
  have huS : u ∈ S := by
    simp [S, hu]
  have hperm : ∀ v : Fin m → Fin d,
      (∀ j : Fin d,
        (Finset.univ.filter (fun k : Fin m => v k = j)).card = α j) →
      ∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, v k = u (σ k) := by
    intro v hv
    let e : ∀ j : Fin d, {k : Fin m // v k = j} ≃ {k : Fin m // u k = j} := by
      intro j
      apply Fintype.equivOfCardEq
      have hvj : Fintype.card {k : Fin m // v k = j} = α j := by
        simpa [Fintype.card_subtype] using hv j
      have huj : Fintype.card {k : Fin m // u k = j} = α j := by
        simpa [Fintype.card_subtype] using hu j
      rw [hvj, huj]
    let σ0 : (Σ j : Fin d, {k : Fin m // v k = j}) ≃
        (Σ j : Fin d, {k : Fin m // u k = j}) :=
      Equiv.sigmaCongrRight e
    let σ : Equiv.Perm (Fin m) :=
      (Equiv.sigmaFiberEquiv v).symm.trans (σ0.trans (Equiv.sigmaFiberEquiv u))
    refine ⟨σ, ?_⟩
    intro k
    simp [σ, σ0, Equiv.sigmaCongrRight, Equiv.sigmaFiberEquiv]
    exact (e (v k) ⟨k, rfl⟩).property.symm
  have hconst : ∀ v ∈ S, D v = D u := by
    intro v hv
    have hv' : ∀ j : Fin d,
        (Finset.univ.filter (fun k : Fin m => v k = j)).card = α j := by
      simpa [S] using hv
    obtain ⟨σ, hσ⟩ := hperm v hv'
    have hsymm := (hf.contDiffAt (x := x)).iteratedFDeriv_comp_perm
      (n := m)
      (v := fun k : Fin m => fun j : Fin d => if j = u k then (1 : ℝ) else 0)
      σ
    have hargs : D v =
        (iteratedFDeriv ℝ m f x)
          ((fun k : Fin m => fun j : Fin d => if j = u k then (1 : ℝ) else 0) ∘ σ) := by
      simp only [D]
      congr 1
      funext k j
      rw [hσ k]
      rfl
    rw [hargs, hsymm]
  have hsum :
      (∑ v : Fin m → Fin d,
        if (∀ j : Fin d,
              (Finset.univ.filter (fun k : Fin m => v k = j)).card = α j)
        then D v else 0) = (S.card : ℝ) * D u := by
    rw [hsum_indicator]
    calc
      ∑ v ∈ S, D v = ∑ v ∈ S, D u := Finset.sum_congr rfl hconst
      _ = (S.card : ℝ) * D u := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcount : (S.card : ℝ) * multiFact α = (Nat.factorial m : ℝ) := by
    have hnat : S.card * (∏ j : Fin d, (α j).factorial) = Nat.factorial m := by
      let V : Type := {v : Fin m → Fin d // ∀ j : Fin d,
        (Finset.univ.filter (fun k : Fin m => v k = j)).card = α j}
      have hVcard : Fintype.card V = S.card := by
        simpa [V, S, Fintype.card_subtype]
      let f : Equiv.Perm (Fin m) → V := fun σ =>
        ⟨fun k => u (σ k), by
          intro j
          have hcard :
              (Finset.univ.filter (fun k : Fin m => u (σ k) = j)).card =
                (Finset.univ.filter (fun k : Fin m => u k = j)).card := by
            refine Finset.card_bij (fun k _ => σ k) ?_ ?_ ?_
            · intro k hk
              simpa using hk
            · intro k₁ _ k₂ _ h
              exact σ.injective h
            · intro l hl
              refine ⟨σ.symm l, ?_, ?_⟩
              · simpa using hl
              · simp
          rw [hcard, hu j]⟩
      have hfiber : ∀ v : V,
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => f σ = v)).card =
            ∏ j : Fin d, (α j).factorial := by
        intro v
        let w : Fin m → Fin d := v.1
        let A : Fin d → Type := fun j => {k : Fin m // w k = j}
        let B : Fin d → Type := fun j => {k : Fin m // u k = j}
        have hA : ∀ j : Fin d, Fintype.card (A j) = α j := by
          intro j
          simpa [A, w, Fintype.card_subtype] using v.2 j
        have hB : ∀ j : Fin d, Fintype.card (B j) = α j := by
          intro j
          simpa [B, Fintype.card_subtype] using hu j
        let toFam :
            {σ : Equiv.Perm (Fin m) // f σ = v} →
              ((j : Fin d) → A j ≃ B j) := by
          intro σ
          let hcomp : u ∘ ⇑σ.1 = w := congrArg Subtype.val σ.2
          intro j
          refine
            { toFun := fun x => ⟨σ.1 x.1, ?_⟩
              invFun := fun y => ⟨σ.1.symm y.1, ?_⟩
              left_inv := ?_
              right_inv := ?_ }
          · have hk := congrFun hcomp x.1
            exact hk.trans x.2
          · have hk := congrFun hcomp (σ.1.symm y.1)
            simp only [Function.comp_apply, Equiv.apply_symm_apply] at hk
            exact hk.symm.trans y.2
          · intro x
            apply Subtype.ext
            simp
          · intro y
            apply Subtype.ext
            simp
        let fromFam :
            ((j : Fin d) → A j ≃ B j) →
              {σ : Equiv.Perm (Fin m) // f σ = v} := by
          intro E
          let σ0 : (Σ j : Fin d, A j) ≃ (Σ j : Fin d, B j) := Equiv.sigmaCongrRight E
          let σ : Equiv.Perm (Fin m) :=
            (Equiv.sigmaFiberEquiv w).symm.trans (σ0.trans (Equiv.sigmaFiberEquiv u))
          refine ⟨σ, ?_⟩
          apply Subtype.ext
          funext k
          simp [σ, σ0, Equiv.sigmaCongrRight, Equiv.sigmaFiberEquiv]
          exact (E (w k) ⟨k, rfl⟩).property
        have left_inv :
            ∀ σ : {σ : Equiv.Perm (Fin m) // f σ = v}, fromFam (toFam σ) = σ := by
          intro σ
          apply Subtype.ext
          apply Equiv.ext
          intro k
          simp [fromFam, toFam, Equiv.sigmaCongrRight, Equiv.sigmaFiberEquiv]
        have right_inv :
            ∀ E : ((j : Fin d) → A j ≃ B j), toFam (fromFam E) = E := by
          intro E
          funext j
          apply Equiv.ext
          intro x
          rcases x with ⟨k, hk⟩
          subst j
          apply Subtype.ext
          simp [fromFam, toFam, Equiv.sigmaCongrRight, Equiv.sigmaFiberEquiv]
        let eσ :
            {σ : Equiv.Perm (Fin m) // f σ = v} ≃
              ((j : Fin d) → A j ≃ B j) :=
          { toFun := toFam, invFun := fromFam, left_inv := left_inv, right_inv := right_inv }
        have hfilter :
            (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => f σ = v)).card =
              Fintype.card {σ : Equiv.Perm (Fin m) // f σ = v} := by
          rw [Fintype.card_subtype]
        rw [hfilter, Fintype.card_congr eσ, Fintype.card_pi]
        apply Finset.prod_congr rfl
        intro j _
        have hcardAB : Fintype.card (A j) = Fintype.card (B j) := by
          rw [hA j, hB j]
        let e0 : A j ≃ B j := Fintype.equivOfCardEq hcardAB
        rw [Fintype.card_equiv e0, hA j]
      have hdouble :
          Fintype.card (Equiv.Perm (Fin m)) =
            ∑ v : V, (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => f σ = v)).card := by
        simpa using
          (Finset.card_eq_sum_card_fiberwise (f := f)
            (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
            (t := (Finset.univ : Finset V)) (by intro σ _; simp))
      rw [Finset.sum_congr rfl (fun v _ => hfiber v)] at hdouble
      simp [Fintype.card_perm] at hdouble
      rw [hdouble, hVcard]
    have hreal :
        ((S.card * (∏ j : Fin d, (α j).factorial) : ℕ) : ℝ) = (Nat.factorial m : ℝ) := by
      exact_mod_cast hnat
    simpa [multiFact, Nat.cast_prod] using hreal
  have hmulti_pos : (0 : ℝ) < multiFact α := by
    rw [multiFact]
    exact Finset.prod_pos (fun j _ => by positivity)
  have hmfac_ne : (Nat.factorial m : ℝ) ≠ 0 := by
    positivity
  have hratio : (multiFact α / (Nat.factorial m : ℝ)) * (S.card : ℝ) = 1 := by
    have hmul : multiFact α * (S.card : ℝ) = (Nat.factorial m : ℝ) := by
      rw [mul_comm]
      exact hcount
    calc
      (multiFact α / (Nat.factorial m : ℝ)) * (S.card : ℝ)
          = (multiFact α * (S.card : ℝ)) / (Nat.factorial m : ℝ) := by
            ring
      _ = 1 := by rw [hmul, div_self hmfac_ne]
  rw [hsum]
  calc
    (multiFact α / (Nat.factorial m : ℝ)) * ((S.card : ℝ) * D u)
        = ((multiFact α / (Nat.factorial m : ℝ)) * (S.card : ℝ)) * D u := by
          ring
    _ = D u := by rw [hratio, one_mul]
  /- @proof-region region.target-node.session.e80fc8a57b32aaff end -/

end Statlib.Imported

