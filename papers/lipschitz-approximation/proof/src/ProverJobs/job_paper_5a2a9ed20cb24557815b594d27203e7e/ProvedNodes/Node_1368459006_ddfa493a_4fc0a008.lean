import Lean
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Vocabulary
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Base
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_1563605686_b5b13347_6486a319
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_2261038086_945f5876_2f8feade
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_3286645980_340ffb03_2dc85d94
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_3436995442_703fef74_d416e31d
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_454990305_1f8b8431_d8a06197

namespace PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN

noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_1368459006_ddfa493a : ∀ (D : ℕ) (hD : 1 ≤ D),
    ∃ Θ : FNN,
      Θ.H = D ∧
      Θ.p 0 = 1 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ D → Θ.p i = 3) ∧
      Θ.p (D + 1) = 1 ∧
      (∀ ℓ : ℕ, D + 1 ≤ ℓ → Θ.p ℓ = 1) ∧
      (∀ (i : Fin (Θ.p 1)) (j : Fin (Θ.p 0)),
        Θ.W 0 i j =
          (if (i : ℕ) = 0 then (1 : ℝ) else if (i : ℕ) = 1 then (-1 : ℝ) else 1)) ∧
      (∀ (i : Fin (Θ.p 1)),
        Θ.b 0 i =
          (if (i : ℕ) = 0 then (-1 / 2 : ℝ) else if (i : ℕ) = 1 then (1 / 2 : ℝ) else 0)) ∧
      (∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ D - 1 →
        ∀ (i : Fin (Θ.p (ℓ + 1))) (j : Fin (Θ.p ℓ)),
        Θ.W ℓ i j =
          (if (i : ℕ) = 0 then
            (if (j : ℕ) = 0 then (-1 : ℝ) else if (j : ℕ) = 1 then (-1 : ℝ) else 0)
          else if (i : ℕ) = 1 then
            (if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) = 1 then (1 : ℝ) else 0)
          else
            (if (j : ℕ) = 0 then (2 : ℝ) ^ (-(ℓ : ℤ))
             else if (j : ℕ) = 1 then (2 : ℝ) ^ (-(ℓ : ℤ)) else 1))) ∧
      (∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ D - 1 → ∀ (i : Fin (Θ.p (ℓ + 1))),
        Θ.b ℓ i =
          (if (i : ℕ) = 0 then (2 : ℝ) ^ (-(ℓ : ℤ)) / 2
           else if (i : ℕ) = 1 then -((2 : ℝ) ^ (-(ℓ : ℤ)) / 2)
           else -((2 : ℝ) ^ (-(ℓ : ℤ))) ^ 2)) ∧
      (∀ (i : Fin (Θ.p (D + 1))) (j : Fin (Θ.p D)),
        Θ.W D i j =
          (if (j : ℕ) = 0 then (2 : ℝ) ^ (-(D : ℤ))
           else if (j : ℕ) = 1 then (2 : ℝ) ^ (-(D : ℤ)) else 1)) ∧
      (∀ (i : Fin (Θ.p (D + 1))), Θ.b D i = -((2 : ℝ) ^ (-(D : ℤ))) ^ 2) ∧
      (∀ ℓ : ℕ, ℓ ≤ D + 1 → Θ.p ℓ ≤ 3) ∧
      ssnpNorm Θ 0 = Real.sqrt 2 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ D - 1 →
        ssnpNorm Θ i =
          (Real.sqrt (4 + ((2 : ℝ) ^ (-(i : ℤ))) ^ 2) + (2 : ℝ) ^ (-(i : ℤ))) / 2) ∧
      ssnpNorm Θ D = Real.sqrt (1 + ((2 : ℝ) ^ (-(D : ℤ))) ^ 2) ∧
      ssnpNorm Θ D = Real.sqrt (1 + (2 : ℝ) ^ (-(2 * D : ℤ))) := by
  /- @proof-region region.target-node.session.6bf1f06950f92095 begin -/
  intro D hD
  obtain ⟨Θ, hH, hp0, hpi, hpD1, hpℓ, hW0, hb0, hWℓ, hbℓ, hWD, hbD, hp3, _,
    hN0, hNi, hND⟩ := statopia_math_node_454990305_1f8b8431 D hD
  have sum_single : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : α → ℝ) (a : α),
      (∀ y : α, y = a) → ∑ y, f y = f a := by
    intro α _ _ f a ha
    have hun : (Finset.univ : Finset α) = {a} := by
      ext y
      exact ⟨fun _ => by simpa using ha y, fun _ => Finset.mem_univ y⟩
    rw [hun, Finset.sum_singleton]
  have sum_pair : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : α → ℝ) (a b : α), a ≠ b →
      (∀ y : α, y = a ∨ y = b) → ∑ y, f y = f a + f b := by
    intro α _ _ f a b hne hcov
    have hun : (Finset.univ : Finset α) = {a, b} := by
      ext y
      exact ⟨fun _ => by simpa [Finset.mem_insert, Finset.mem_singleton] using hcov y,
        fun _ => Finset.mem_univ y⟩
    rw [hun]
    rw [show ({a, b} : Finset α) = insert a {b} from rfl, Finset.sum_insert (by simp [hne]),
      Finset.sum_singleton]
  have norm_sq_single : ∀ {α : Type} [Fintype α] [DecidableEq α]
      (x : EuclideanSpace ℝ α) (a : α), (∀ y : α, y = a) →
      ‖x‖ ^ 2 = (x.ofLp a) ^ 2 := by
    intro α _ _ x a ha
    rw [EuclideanSpace.norm_sq_eq]
    rw [show ∑ i, ‖x.ofLp i‖ ^ 2 = ∑ i, (x.ofLp i) ^ 2 from
      Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs])]
    exact sum_single (α := α) (fun i => (x.ofLp i) ^ 2) a ha
  have norm_sq_pair : ∀ {α : Type} [Fintype α] [DecidableEq α]
      (x : EuclideanSpace ℝ α) (a b : α), a ≠ b →
      (∀ y : α, y = a ∨ y = b) → ‖x‖ ^ 2 = (x.ofLp a) ^ 2 + (x.ofLp b) ^ 2 := by
    intro α _ _ x a b hne hcov
    rw [EuclideanSpace.norm_sq_eq]
    rw [show ∑ i, ‖x.ofLp i‖ ^ 2 = ∑ i, (x.ofLp i) ^ 2 from
      Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs])]
    exact sum_pair (α := α) (fun i => (x.ofLp i) ^ 2) a b hne hcov
  have mulVec_apply : ∀ {α β : Type} [Fintype β] (A : Matrix α β ℝ) (v : β → ℝ) (i : α),
      A.mulVec v i = ∑ j, A i j * v j := by
    intro α β _ A v i
    first | rfl | simp [Matrix.mulVec]
  have hOut : ssnpNorm Θ D = Real.sqrt (1 + ((2 : ℝ) ^ (-(D : ℤ))) ^ 2) := by
    rw [hND]
    exact statopia_math_node_1563605686_b5b13347 (Θ.p (D + 1)) (Θ.p D) hpD1
      (hpi D hD le_rfl) ((2 : ℝ) ^ (-(D : ℤ))) (zpow_pos (by norm_num) (-(D : ℤ)))
      (Θ.W D) (fun r c => hWD r c)
  refine ⟨Θ, hH, hp0, hpi, hpD1, hpℓ, hW0, hb0, hWℓ, hbℓ, hWD, hbD, hp3, ?_, ?_, ?_, ?_⟩
  · rw [hN0]
    have hp1 : Θ.p 1 = 3 := hpi 1 le_rfl hD
    have h0 : 0 < Θ.p 1 := by rw [hp1]; norm_num
    have h1 : 1 < Θ.p 1 := by rw [hp1]; norm_num
    have h2 : 2 < Θ.p 1 := by rw [hp1]; norm_num
    have hp0pos : 0 < Θ.p 0 := by rw [hp0]; norm_num
    let u : ↥(Finset.univ : Finset (Fin (Θ.p 0))) := ⟨⟨0, hp0pos⟩, Finset.mem_univ _⟩
    have hcovc : ∀ y : ↥(Finset.univ : Finset (Fin (Θ.p 0))), y = u := by
      intro y
      refine Subtype.ext (Fin.ext ?_)
      have hy : (y.1 : ℕ) < Θ.p 0 := y.1.isLt
      have hu0 : (u.1 : ℕ) = 0 := rfl
      omega
    set_option maxHeartbeats 1000000 in
    have colnorm2 : ∀ {r c : Type} [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c]
        (A : Matrix r c ℝ) (u : c), (∀ y : c, y = u) →
        (r0 r1 : r) → r0 ≠ r1 → (∀ y : r, y = r0 ∨ y = r1) →
        (A r0 u = 1 ∨ A r0 u = -1) → (A r1 u = 1 ∨ A r1 u = -1) →
        opNorm A = Real.sqrt 2 := by
      intro r c _ _ _ _ A u hu r0 r1 hne hcov e0 e1
      have hinner : ∀ (x : EuclideanSpace ℝ c) (i : r), A.mulVec x.ofLp i = A i u * x.ofLp u := by
        intro x i
        rw [mulVec_apply]
        exact sum_single (α := c) (fun j => A i j * x.ofLp j) u hu
      have hAx : ∀ x : EuclideanSpace ℝ c,
          ‖(Matrix.toEuclideanLin A) x‖ ^ 2 = 2 * (x.ofLp u) ^ 2 := by
        intro x
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Matrix.ofLp_toEuclideanLin_apply]
        rw [show ∑ i : r, ‖A.mulVec x.ofLp i‖ ^ 2 = ∑ i : r, ‖A i u * x.ofLp u‖ ^ 2 from
          Finset.sum_congr rfl (fun i _ => by rw [hinner x i])]
        rw [show ∑ i : r, ‖A i u * x.ofLp u‖ ^ 2 =
            (∑ i : r, (A i u) ^ 2) * (x.ofLp u) ^ 2 from by
          rw [show ∑ i : r, ‖A i u * x.ofLp u‖ ^ 2 =
              ∑ i : r, (A i u) ^ 2 * (x.ofLp u) ^ 2 from
            Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs, mul_pow])]
          rw [← Finset.sum_mul]]
        rw [show ∑ i : r, (A i u) ^ 2 = 2 from by
          rw [sum_pair (α := r) (fun i => (A i u) ^ 2) r0 r1 hne hcov]
          rcases e0 with h | h <;> rcases e1 with h' | h' <;> rw [h, h'] <;> norm_num]
      have hsq2 : ∀ x : EuclideanSpace ℝ c, ‖x‖ = 1 →
          ‖(Matrix.toEuclideanLin A) x‖ ^ 2 = 2 := by
        intro x hx
        have hx2 : (x.ofLp u) ^ 2 = 1 := by
          have h := norm_sq_single x u hu
          rw [hx] at h
          norm_num at h
          exact h.symm
        rw [hAx x, hx2]
        ring
      have hnorm : ∀ x : EuclideanSpace ℝ c, ‖x‖ = 1 →
          ‖(Matrix.toEuclideanLin A) x‖ = Real.sqrt 2 := by
        intro x hx
        have hnn : 0 ≤ ‖(Matrix.toEuclideanLin A) x‖ := norm_nonneg _
        rw [← Real.sqrt_sq hnn, hsq2 x hx]
      have hle : ∀ x : EuclideanSpace ℝ c, ‖x‖ = 1 →
          ‖(Matrix.toEuclideanLin A) x‖ ≤ Real.sqrt 2 :=
        fun x hx => le_of_eq (hnorm x hx)
      have hbd : BddAbove {k : ℝ | ∃ x : EuclideanSpace ℝ c, ‖x‖ = 1 ∧
          k = ‖(Matrix.toEuclideanLin A) x‖} :=
        ⟨Real.sqrt 2, by rintro k ⟨x, hx, rfl⟩; exact hle x hx⟩
      have hunit : ‖WithLp.toLp 2 (fun _ : c => (1 : ℝ))‖ = 1 := by
        have hx2 : (WithLp.toLp 2 (fun _ : c => (1 : ℝ))).ofLp u ^ 2 = 1 := by
          rw [WithLp.ofLp_toLp]
          norm_num
        have h1 : ‖WithLp.toLp 2 (fun _ : c => (1 : ℝ))‖ ^ 2 = 1 := by
          rw [norm_sq_single (α := c) (WithLp.toLp 2 (fun _ : c => (1 : ℝ))) u hu, hx2]
        have hnn1 : 0 ≤ ‖WithLp.toLp 2 (fun _ : c => (1 : ℝ))‖ := norm_nonneg _
        rw [← Real.sqrt_sq hnn1, h1, Real.sqrt_one]
      have hmem : Real.sqrt 2 ∈ {k : ℝ | ∃ x : EuclideanSpace ℝ c, ‖x‖ = 1 ∧
          k = ‖(Matrix.toEuclideanLin A) x‖} :=
        ⟨WithLp.toLp 2 (fun _ : c => (1 : ℝ)), hunit, (hnorm _ hunit).symm⟩
      unfold opNorm
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨Real.sqrt 2, hmem⟩ ?_
        rintro k ⟨x, hx, rfl⟩
        exact hle x hx
      · exact le_csSup hbd hmem
    have hr0 : (⟨0, h0⟩ : Fin (Θ.p 1)) ∈
        Finset.univ.filter (fun k : Fin (Θ.p 1) => (k : ℕ) = 0 ∨ (k : ℕ) = 2) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl rfl⟩
    have hr2 : (⟨2, h2⟩ : Fin (Θ.p 1)) ∈
        Finset.univ.filter (fun k : Fin (Θ.p 1) => (k : ℕ) = 0 ∨ (k : ℕ) = 2) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inr rfl⟩
    have hs1 : (⟨1, h1⟩ : Fin (Θ.p 1)) ∈
        Finset.univ.filter (fun k : Fin (Θ.p 1) => (k : ℕ) = 1 ∨ (k : ℕ) = 2) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl rfl⟩
    have hs2 : (⟨2, h2⟩ : Fin (Θ.p 1)) ∈
        Finset.univ.filter (fun k : Fin (Θ.p 1) => (k : ℕ) = 1 ∨ (k : ℕ) = 2) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inr rfl⟩
    have hA0 : opNorm (subMat (Θ.W 0)
        (Finset.univ.filter (fun k : Fin (Θ.p 1) => (k : ℕ) = 0 ∨ (k : ℕ) = 2))
        Finset.univ) = Real.sqrt 2 := by
      refine colnorm2 (subMat (Θ.W 0)
        (Finset.univ.filter (fun k : Fin (Θ.p 1) => (k : ℕ) = 0 ∨ (k : ℕ) = 2))
        Finset.univ) u hcovc ⟨⟨0, h0⟩, hr0⟩ ⟨⟨2, h2⟩, hr2⟩ ?_ ?_ ?_ ?_
      · intro hh
        exact absurd (congrArg (fun t : ↥(Finset.univ.filter
          (fun k : Fin (Θ.p 1) => (k : ℕ) = 0 ∨ (k : ℕ) = 2)) =>
          ((t.1 : Fin (Θ.p 1)) : ℕ)) hh) (by norm_num)
      · intro y
        have hy := y.2
        rw [Finset.mem_filter] at hy
        rcases hy.2 with hc | hc
        · left
          exact Subtype.ext (Fin.ext hc)
        · right
          exact Subtype.ext (Fin.ext hc)
      · show Θ.W 0 (⟨0, h0⟩ : Fin (Θ.p 1)) u.1 = 1 ∨ Θ.W 0 (⟨0, h0⟩ : Fin (Θ.p 1)) u.1 = -1
        rw [hW0]
        simp
      · show Θ.W 0 (⟨2, h2⟩ : Fin (Θ.p 1)) u.1 = 1 ∨ Θ.W 0 (⟨2, h2⟩ : Fin (Θ.p 1)) u.1 = -1
        rw [hW0]
        simp
    have hA1 : opNorm (subMat (Θ.W 0)
        (Finset.univ.filter (fun k : Fin (Θ.p 1) => (k : ℕ) = 1 ∨ (k : ℕ) = 2))
        Finset.univ) = Real.sqrt 2 := by
      refine colnorm2 (subMat (Θ.W 0)
        (Finset.univ.filter (fun k : Fin (Θ.p 1) => (k : ℕ) = 1 ∨ (k : ℕ) = 2))
        Finset.univ) u hcovc ⟨⟨1, h1⟩, hs1⟩ ⟨⟨2, h2⟩, hs2⟩ ?_ ?_ ?_ ?_
      · intro hh
        exact absurd (congrArg (fun t : ↥(Finset.univ.filter
          (fun k : Fin (Θ.p 1) => (k : ℕ) = 1 ∨ (k : ℕ) = 2)) =>
          ((t.1 : Fin (Θ.p 1)) : ℕ)) hh) (by norm_num)
      · intro y
        have hy := y.2
        rw [Finset.mem_filter] at hy
        rcases hy.2 with hc | hc
        · left
          exact Subtype.ext (Fin.ext hc)
        · right
          exact Subtype.ext (Fin.ext hc)
      · show Θ.W 0 (⟨1, h1⟩ : Fin (Θ.p 1)) u.1 = 1 ∨ Θ.W 0 (⟨1, h1⟩ : Fin (Θ.p 1)) u.1 = -1
        rw [hW0]
        simp
      · show Θ.W 0 (⟨2, h2⟩ : Fin (Θ.p 1)) u.1 = 1 ∨ Θ.W 0 (⟨2, h2⟩ : Fin (Θ.p 1)) u.1 = -1
        rw [hW0]
        simp
    rw [hA0, hA1, max_self]
  · intro i hi hiD
    have h1i : 1 ≤ i + 1 := by omega
    have hDi : i + 1 ≤ D := by omega
    rw [hNi i hi hiD]
    exact statopia_math_node_3286645980_340ffb03 (Θ.p (i + 1)) (Θ.p i)
      (hpi (i + 1) h1i hDi) (hpi i hi (by omega))
      ((2 : ℝ) ^ (-(i : ℤ))) (zpow_pos (by norm_num) (-(i : ℤ)))
      (Θ.W i) (fun r c => hWℓ i hi hiD r c)
  · exact hOut
  · rw [hOut]
    have h2 : ((2 : ℝ) ^ (-(D : ℤ))) ^ 2 = (2 : ℝ) ^ (-(2 * D : ℤ)) := by
      rw [pow_two, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show -(D : ℤ) + -(D : ℤ) = -(2 * D : ℤ) from by ring]
    rw [h2]
  /- @proof-region region.target-node.session.6bf1f06950f92095 end -/

end Statlib.Imported
end

