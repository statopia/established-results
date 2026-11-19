import Lean
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Vocabulary
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Base
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.ProvedNodes.Node_2093646569_237dc4f7_626d4a26

namespace PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df
open scoped BigOperators
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported.FNN

open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2378498889_d18e0506 : ∀ (d : ℕ) (hd : 2 ≤ d) (alpha beta : Fin (d - 1) → ℝ)
    (hab : ∀ k, alpha k < beta k) (B : ℝ) (hB : 0 ≤ B)
    (hRstar : 0 < Rstar d B alpha beta),
    let ent : ℕ → ℕ → ℝ :=
      fun i j =>
        (if i = 0 then (if j = 0 then (1 : ℝ) else 0)
         else if i = 1 then
           (∑ k : Fin (d - 1),
             (if j = d + (k : ℕ) then Rk d B alpha beta k / Rstar d B alpha beta else 0))
         else (if j = 1 + (i - 2) then (1 : ℝ) else 0))
    let pf : ℕ → ℕ := fun n => if n = 0 then 2 * d - 1 else d + 1
    let A_R : Matrix (Fin (d + 1)) (Fin (2 * d - 1)) ℝ := fun i j => ent i.1 j.1
    let N_A : FNN 0 := FNN.mk pf (fun _ i j => ent i.1 j.1) (fun _ _ => 0)
    ((∀ i i' : Fin (d + 1),
        (∑ j : Fin (2 * d - 1), A_R i j * A_R i' j) = if i = i' then (1 : ℝ) else 0) ∧
      A_R * A_R.transpose = 1 ∧
      spectralNorm A_R = 1 ∧
      N_A.p 0 = 2 * d - 1 ∧
      N_A.p 1 = d + 1 ∧
      N_A.width ≤ max (2 * d - 1) (d + 1) ∧
      N_A.rho ≤ 1 ∧
      N_A.Realizes (2 * d - 1) (d + 1) (fun x => A_R.mulVec x) ∧
      (∀ (H : ℝ) (z w : Fin (d - 1) → ℝ) (v : Fin (2 * d - 1) → ℝ),
        v ⟨0, by omega⟩ = H →
        (∀ k : Fin (d - 1), v ⟨1 + (k : ℕ), by omega⟩ = z k) →
        (∀ k : Fin (d - 1), v ⟨d + (k : ℕ), by omega⟩ = w k) →
        (A_R.mulVec v) ⟨0, by omega⟩ = H ∧
        (A_R.mulVec v) ⟨1, by omega⟩
            = ∑ k : Fin (d - 1), (Rk d B alpha beta k / Rstar d B alpha beta) * w k ∧
        (∀ k : Fin (d - 1), (A_R.mulVec v) ⟨2 + (k : ℕ), by omega⟩ = z k)) ∧
      (∀ (H : ℝ) (z w : Fin (d - 1) → ℝ) (v : Fin (2 * d - 1) → ℝ),
        (∀ k : Fin (d - 1), w k = Rstar d B alpha beta * relu (beta k - z k)) →
        v ⟨0, by omega⟩ = H →
        (∀ k : Fin (d - 1), v ⟨1 + (k : ℕ), by omega⟩ = z k) →
        (∀ k : Fin (d - 1), v ⟨d + (k : ℕ), by omega⟩ = w k) →
        (A_R.mulVec v) ⟨1, by omega⟩
            = ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))) := by
  /- @proof-region region.target-node.session.d066eb8456594cc0 begin -/
  intro d hd alpha beta hab B hB hRstar
  let ent : ℕ → ℕ → ℝ := fun i j =>
    (if i = 0 then (if j = 0 then (1 : ℝ) else 0)
     else if i = 1 then
       (∑ k : Fin (d - 1), (if j = d + (k : ℕ) then Rk d B alpha beta k / Rstar d B alpha beta else 0))
     else (if j = 1 + (i - 2) then (1 : ℝ) else 0))
  let pf : ℕ → ℕ := fun n => if n = 0 then 2 * d - 1 else d + 1
  let A_R : Matrix (Fin (d + 1)) (Fin (2 * d - 1)) ℝ := fun i j => ent i.1 j.1
  let N_A : FNN 0 := FNN.mk pf (fun _ i j => ent i.1 j.1) (fun _ _ => 0)
  have hmain :
      (∀ i i' : Fin (d + 1), (∑ j : Fin (2 * d - 1), A_R i j * A_R i' j) = if i = i' then (1 : ℝ) else 0) ∧
      A_R * A_R.transpose = 1 ∧
      spectralNorm A_R = 1 ∧
      N_A.p 0 = 2 * d - 1 ∧
      N_A.p 1 = d + 1 ∧
      N_A.width ≤ max (2 * d - 1) (d + 1) ∧
      N_A.rho ≤ 1 ∧
      N_A.Realizes (2 * d - 1) (d + 1) (fun x => A_R.mulVec x) ∧
      (∀ (H : ℝ) (z w : Fin (d - 1) → ℝ) (v : Fin (2 * d - 1) → ℝ),
        v ⟨0, by omega⟩ = H →
        (∀ k : Fin (d - 1), v ⟨1 + (k : ℕ), by omega⟩ = z k) →
        (∀ k : Fin (d - 1), v ⟨d + (k : ℕ), by omega⟩ = w k) →
        (A_R.mulVec v) ⟨0, by omega⟩ = H ∧
        (A_R.mulVec v) ⟨1, by omega⟩
            = ∑ k : Fin (d - 1), (Rk d B alpha beta k / Rstar d B alpha beta) * w k ∧
        (∀ k : Fin (d - 1), (A_R.mulVec v) ⟨2 + (k : ℕ), by omega⟩ = z k)) ∧
      (∀ (H : ℝ) (z w : Fin (d - 1) → ℝ) (v : Fin (2 * d - 1) → ℝ),
        (∀ k : Fin (d - 1), w k = Rstar d B alpha beta * relu (beta k - z k)) →
        v ⟨0, by omega⟩ = H →
        (∀ k : Fin (d - 1), v ⟨1 + (k : ℕ), by omega⟩ = z k) →
        (∀ k : Fin (d - 1), v ⟨d + (k : ℕ), by omega⟩ = w k) →
        (A_R.mulVec v) ⟨1, by omega⟩
            = ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) := by
    obtain ⟨horth0, htrans0, hspec0⟩ :=
      statopia_math_node_2093646569_237dc4f7 d hd alpha beta hab B hB hRstar
    have horth : ∀ i i' : Fin (d + 1),
        (∑ j : Fin (2 * d - 1), A_R i j * A_R i' j) = if i = i' then (1 : ℝ) else 0 := horth0
    have htrans : A_R * A_R.transpose = 1 := htrans0
    have hspec : spectralNorm A_R = 1 := hspec0
    have hp0 : N_A.p 0 = 2 * d - 1 := by
      show (if (0 : ℕ) = 0 then 2 * d - 1 else d + 1) = 2 * d - 1
      simp
    have hp1 : N_A.p 1 = d + 1 := by
      show (if (1 : ℕ) = 0 then 2 * d - 1 else d + 1) = d + 1
      simp
    have hwidth : N_A.width ≤ max (2 * d - 1) (d + 1) := by
      show (Finset.range 2).sup N_A.p ≤ max (2 * d - 1) (d + 1)
      apply Finset.sup_le
      intro b hb
      simp only [Finset.mem_range] at hb
      show (if b = 0 then 2 * d - 1 else d + 1) ≤ max (2 * d - 1) (d + 1)
      by_cases hb0 : b = 0
      · simp [hb0, le_max_left]
      · have hb1 : b = 1 := by omega
        simp [hb0, hb1, le_max_right]
    have hrho : N_A.rho ≤ 1 := by
      have hprod : N_A.rho = N_A.splitFactor (⟨0, by omega⟩ : Fin (0 + 1)) := by
        show (∏ k : Fin (0 + 1), N_A.splitFactor k) = N_A.splitFactor ⟨0, by omega⟩
        exact Fintype.prod_eq_single (⟨0, by omega⟩ : Fin (0 + 1))
          (fun x hx => absurd (Fin.ext (by omega)) hx)
      rw [hprod]
      refine Real.sSup_le ?_ (by norm_num)
      rintro y ⟨I, hI, J, hJ, rfl⟩
      have hI' : I = Finset.univ := by
        have h2 : I ∈ ({Finset.univ} : Finset (Finset (Fin (N_A.p (0 + 1))))) := hI
        simpa using h2
      have hJ' : J = Finset.univ := by
        have h2 : J ∈ ({Finset.univ} : Finset (Finset (Fin (N_A.p 0)))) := hJ
        simpa using h2
      rw [hI', hJ']
      show subOpNorm A_R Finset.univ Finset.univ ≤ 1
      have hmv : subOpNorm A_R Finset.univ Finset.univ
          = spectralNorm (A_R.submatrix
              (fun i : ↥(Finset.univ : Finset (Fin (d + 1))) => (i : Fin (d + 1)))
              (fun j : ↥(Finset.univ : Finset (Fin (2 * d - 1))) => (j : Fin (2 * d - 1)))) := by
        simp only [subOpNorm]
        exact if_pos ⟨⟨⟨0, by omega⟩, Finset.mem_univ _⟩, ⟨⟨0, by omega⟩, Finset.mem_univ _⟩⟩
      rw [hmv]
      let B : Matrix ↥(Finset.univ : Finset (Fin (d + 1)))
          ↥(Finset.univ : Finset (Fin (2 * d - 1))) ℝ :=
        A_R.submatrix (fun i => (i : Fin (d + 1))) (fun j => (j : Fin (2 * d - 1)))
      show spectralNorm B ≤ 1
      have hconj : A_R.conjTranspose = A_R.transpose := by
        ext i j
        simp
      have hprod : A_R * A_R.conjTranspose = 1 := by
        rw [hconj]
        exact htrans
      have hBB : B * B.conjTranspose = 1 := by
        have hinj : Function.Injective
            (fun i : ↥(Finset.univ : Finset (Fin (d + 1))) => (i : Fin (d + 1))) :=
          fun a b hab => Subtype.ext hab
        let e_g : ↥(Finset.univ : Finset (Fin (2 * d - 1))) ≃ Fin (2 * d - 1) :=
          { toFun := fun j => (j : Fin (2 * d - 1))
            invFun := fun j => ⟨j, Finset.mem_univ j⟩
            left_inv := fun j => Subtype.ext rfl
            right_inv := fun j => rfl }
        have h1 := Matrix.submatrix_mul_equiv A_R A_R.conjTranspose
          (fun i : ↥(Finset.univ : Finset (Fin (d + 1))) => (i : Fin (d + 1))) e_g
          (fun i : ↥(Finset.univ : Finset (Fin (d + 1))) => (i : Fin (d + 1)))
        rw [hprod, Matrix.submatrix_one _ hinj] at h1
        exact h1
      have hAle : ∀ x : EuclideanSpace ℝ (Fin (2 * d - 1)),
          ‖(Matrix.toEuclideanLin A_R) x‖ ≤ 1 * ‖x‖ := by
        intro x
        have h1 := ContinuousLinearMap.le_opNorm
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A_R)) x
        have h2 : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A_R) :
            EuclideanSpace ℝ (Fin (2 * d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
          hspec
        rw [h2] at h1
        exact h1
      have hS : spectralNorm B ≤ 1 := by
        show ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B) :
            EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin (2 * d - 1))) →L[ℝ]
              EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin (d + 1))))‖ ≤ 1
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
        intro y
        have hcomp : ∀ {n : ℕ} (u : Fin n → ℝ),
            ‖WithLp.toLp 2 (u ∘ (fun i : ↥(Finset.univ : Finset (Fin n)) => (i : Fin n)))‖
              = ‖WithLp.toLp 2 u‖ := by
          intro n u
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          simp only [WithLp.ofLp_toLp]
          congr 1
          rw [Finset.univ_eq_attach (Finset.univ : Finset (Fin n))]
          exact Finset.sum_attach (Finset.univ : Finset (Fin n)) (fun i => ‖u i‖ ^ 2)
        let eg : ↥(Finset.univ : Finset (Fin (2 * d - 1))) ≃ Fin (2 * d - 1) :=
          { toFun := fun j => (j : Fin (2 * d - 1))
            invFun := fun j => ⟨j, Finset.mem_univ j⟩
            left_inv := fun j => Subtype.ext rfl
            right_inv := fun j => rfl }
        show ‖(Matrix.toEuclideanLin B) y‖ ≤ 1 * ‖y‖
        rw [Matrix.toEuclideanLin_apply]
        have hy : ‖y‖ = ‖WithLp.toLp 2 y.ofLp‖ := by simp only [WithLp.toLp_ofLp]
        rw [hy]
        have hmv : B.mulVec y.ofLp
            = A_R.mulVec (y.ofLp ∘ ⇑eg.symm)
              ∘ (fun i : ↥(Finset.univ : Finset (Fin (d + 1))) => (i : Fin (d + 1))) :=
          Matrix.submatrix_mulVec_equiv A_R y.ofLp
            (fun i : ↥(Finset.univ : Finset (Fin (d + 1))) => (i : Fin (d + 1))) eg
        rw [hmv]
        calc ‖WithLp.toLp 2 ((A_R.mulVec (y.ofLp ∘ ⇑eg.symm))
              ∘ (fun i : ↥(Finset.univ : Finset (Fin (d + 1))) => (i : Fin (d + 1))))‖
            = ‖WithLp.toLp 2 (A_R.mulVec (y.ofLp ∘ ⇑eg.symm))‖ :=
              hcomp (A_R.mulVec (y.ofLp ∘ ⇑eg.symm))
          _ = ‖(Matrix.toEuclideanLin A_R) (WithLp.toLp 2 (y.ofLp ∘ ⇑eg.symm))‖ :=
              congrArg (fun z => ‖z‖)
                (Matrix.toEuclideanLin_apply_piLp_toLp A_R (y.ofLp ∘ ⇑eg.symm)).symm
          _ ≤ 1 * ‖WithLp.toLp 2 (y.ofLp ∘ ⇑eg.symm)‖ := hAle _
          _ = 1 * ‖WithLp.toLp 2 y.ofLp‖ := by
              have hw : (y.ofLp ∘ ⇑eg.symm) ∘
                  (fun i : ↥(Finset.univ : Finset (Fin (2 * d - 1))) =>
                    (i : Fin (2 * d - 1))) = y.ofLp := by
                funext j
                have h1 : (⇑eg.symm (↑j : Fin (2 * d - 1))) = j := by
                  have h2 : (⇑eg j) = (↑j : Fin (2 * d - 1)) := rfl
                  rw [← h2]
                  exact eg.symm_apply_apply j
                simp only [Function.comp_apply, h1]
              simp only [← hcomp (u := y.ofLp ∘ ⇑eg.symm), hw]
      exact hS
    have hreal : N_A.Realizes (2 * d - 1) (d + 1) (fun x => A_R.mulVec x) := by
      refine ⟨hp0, hp1, ?_⟩
      intro x
      show A_R.mulVec x = fun i => A_R.mulVec x i + 0
      funext i
      simp
    have hrow : ∀ (i : Fin (d + 1)) (j : Fin (2 * d - 1)),
        A_R i j =
          (if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
           else if (i : ℕ) = 1 then
             (∑ k : Fin (d - 1),
               (if (j : ℕ) = d + (k : ℕ) then Rk d B alpha beta k / Rstar d B alpha beta else 0))
           else (if (j : ℕ) = 1 + ((i : ℕ) - 2) then (1 : ℝ) else 0)) := fun i j => rfl
    have hsingle : ∀ (n : ℕ) (a : Fin n) (x : ℝ) (f : Fin n → ℝ),
        (∑ j : Fin n, (if j = a then x else 0) * f j) = x * f a := by
      intro n a x f
      have key := Finset.sum_eq_single (s := Finset.univ)
        (f := fun j : Fin n => (if j = a then x else 0) * f j) a
        (fun b _ hb => by
          show (if b = a then x else 0) * f b = 0
          rw [if_neg hb]
          simp)
        (fun h => absurd (Finset.mem_univ a) h)
      simpa using key
    have hread : (∀ (H : ℝ) (z w : Fin (d - 1) → ℝ) (v : Fin (2 * d - 1) → ℝ),
        v ⟨0, by omega⟩ = H →
        (∀ k : Fin (d - 1), v ⟨1 + (k : ℕ), by omega⟩ = z k) →
        (∀ k : Fin (d - 1), v ⟨d + (k : ℕ), by omega⟩ = w k) →
        (A_R.mulVec v) ⟨0, by omega⟩ = H ∧
        (A_R.mulVec v) ⟨1, by omega⟩
            = ∑ k : Fin (d - 1), (Rk d B alpha beta k / Rstar d B alpha beta) * w k ∧
        (∀ k : Fin (d - 1), (A_R.mulVec v) ⟨2 + (k : ℕ), by omega⟩ = z k)) := by
      intro H z w v hv0 hv1 hvd
      refine ⟨?_, ?_, ?_⟩
      · show (∑ j : Fin (2 * d - 1), A_R ⟨0, by omega⟩ j * v j) = H
        have hr : ∀ j : Fin (2 * d - 1),
            A_R ⟨0, by omega⟩ j
              = (if j = (⟨0, by omega⟩ : Fin (2 * d - 1)) then (1 : ℝ) else 0) := by
          intro j
          rw [hrow]
          simp only [Fin.ext_iff, if_pos trivial]
        simp only [hr]
        rw [hsingle (2 * d - 1) (⟨0, by omega⟩ : Fin (2 * d - 1)) 1 v]
        rw [one_mul]
        exact hv0
      · show (∑ j : Fin (2 * d - 1), A_R ⟨1, by omega⟩ j * v j)
            = ∑ k : Fin (d - 1), (Rk d B alpha beta k / Rstar d B alpha beta) * w k
        have hr : ∀ j : Fin (2 * d - 1),
            A_R ⟨1, by omega⟩ j = (∑ k : Fin (d - 1),
              (if j = (⟨d + (k : ℕ), by omega⟩ : Fin (2 * d - 1))
                then Rk d B alpha beta k / Rstar d B alpha beta else 0)) := by
          intro j
          rw [hrow]
          simp only [Fin.ext_iff, if_neg (show ¬ ((1 : ℕ) = 0) by decide), if_pos trivial]
        simp only [hr, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [hsingle (2 * d - 1) (⟨d + (k : ℕ), by omega⟩ : Fin (2 * d - 1))
          (Rk d B alpha beta k / Rstar d B alpha beta) v]
        exact congrArg (fun t => (Rk d B alpha beta k / Rstar d B alpha beta) * t) (hvd k)
      · intro k
        show (∑ j : Fin (2 * d - 1), A_R ⟨2 + (k : ℕ), by omega⟩ j * v j) = z k
        have hk0 : 2 + (k : ℕ) ≠ 0 := by omega
        have hk1 : 2 + (k : ℕ) ≠ 1 := by omega
        have hsub : 2 + (k : ℕ) - 2 = (k : ℕ) := by omega
        have hr : ∀ j : Fin (2 * d - 1),
            A_R ⟨2 + (k : ℕ), by omega⟩ j
              = (if j = (⟨1 + (k : ℕ), by omega⟩ : Fin (2 * d - 1)) then (1 : ℝ) else 0) := by
          intro j
          rw [hrow]
          simp only [Fin.ext_iff, if_neg hk0, if_neg hk1, hsub]
        simp only [hr]
        rw [hsingle (2 * d - 1) (⟨1 + (k : ℕ), by omega⟩ : Fin (2 * d - 1)) 1 v]
        rw [one_mul]
        exact hv1 k
    have hhinge : (∀ (H : ℝ) (z w : Fin (d - 1) → ℝ) (v : Fin (2 * d - 1) → ℝ),
        (∀ k : Fin (d - 1), w k = Rstar d B alpha beta * relu (beta k - z k)) →
        v ⟨0, by omega⟩ = H →
        (∀ k : Fin (d - 1), v ⟨1 + (k : ℕ), by omega⟩ = z k) →
        (∀ k : Fin (d - 1), v ⟨d + (k : ℕ), by omega⟩ = w k) →
        (A_R.mulVec v) ⟨1, by omega⟩
            = ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) := by
      intro H z w v hw hv0 hv1 hvd
      have hb : Rstar d B alpha beta ≠ 0 := ne_of_gt hRstar
      have h1 := (hread H z w v hv0 hv1 hvd).2.1
      rw [h1]
      apply Finset.sum_congr rfl
      intro k _
      rw [hw k]
      field_simp
    exact ⟨horth, htrans, hspec, hp0, hp1, hwidth, hrho, hreal, hread, hhinge⟩
  exact hmain
  /- @proof-region region.target-node.session.d066eb8456594cc0 end -/

end

end Statlib.Imported

