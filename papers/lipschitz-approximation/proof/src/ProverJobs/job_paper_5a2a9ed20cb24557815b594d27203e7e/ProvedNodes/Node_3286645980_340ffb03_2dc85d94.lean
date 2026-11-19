import Lean
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Vocabulary
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Base
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_2261038086_945f5876_2f8feade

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
theorem statopia_math_node_3286645980_340ffb03 : ∀ (n m : ℕ) (hn : n = 3) (hm : m = 3) (a : ℝ) (ha : 0 < a)
    (W : Matrix (Fin n) (Fin m) ℝ)
    (hW : ∀ (r : Fin n) (c : Fin m), W r c =
      (if (r : ℕ) = 0 then
        (if (c : ℕ) = 0 then (-1 : ℝ) else if (c : ℕ) = 1 then (-1 : ℝ) else 0)
       else if (r : ℕ) = 1 then
        (if (c : ℕ) = 0 then (1 : ℝ) else if (c : ℕ) = 1 then (1 : ℝ) else 0)
       else
        (if (c : ℕ) = 0 then a else if (c : ℕ) = 1 then a else 1))),
    max (max (opNorm (subMat W (Finset.univ.filter (fun k : Fin n => (k : ℕ) = 0 ∨ (k : ℕ) = 2)) (Finset.univ.filter (fun k : Fin m => (k : ℕ) = 0 ∨ (k : ℕ) = 2))))
             (opNorm (subMat W (Finset.univ.filter (fun k : Fin n => (k : ℕ) = 0 ∨ (k : ℕ) = 2)) (Finset.univ.filter (fun k : Fin m => (k : ℕ) = 1 ∨ (k : ℕ) = 2)))))
        (max (opNorm (subMat W (Finset.univ.filter (fun k : Fin n => (k : ℕ) = 1 ∨ (k : ℕ) = 2)) (Finset.univ.filter (fun k : Fin m => (k : ℕ) = 0 ∨ (k : ℕ) = 2))))
             (opNorm (subMat W (Finset.univ.filter (fun k : Fin n => (k : ℕ) = 1 ∨ (k : ℕ) = 2)) (Finset.univ.filter (fun k : Fin m => (k : ℕ) = 1 ∨ (k : ℕ) = 2)))))
      = (Real.sqrt (4 + a ^ 2) + a) / 2 := by
  /- @proof-region region.target-node.session.baac3a25344b487e begin -/
  intro n m hn hm a ha W hW
  subst hn
  subst hm
  set cf : ℝ := (Real.sqrt (4 + a ^ 2) + a) / 2 with hcfdef
  have hcf_pos : 0 < cf := by
    rw [hcfdef]
    have h1 : 0 ≤ Real.sqrt (4 + a ^ 2) := Real.sqrt_nonneg _
    linarith
  have hcf_rel : cf ^ 2 - a * cf = 1 := by
    rw [hcfdef]
    have hsq : (Real.sqrt (4 + a ^ 2)) ^ 2 = 4 + a ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [hsq]
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (A : Matrix ι κ ℝ) (r0 r1 : ι) (c0 c1 : κ) (t : ℝ),
      (∀ r, r = r0 ∨ r = r1) → (∀ c, c = c0 ∨ c = c1) → r0 ≠ r1 → c0 ≠ c1 →
      A r0 c0 = t → A r0 c1 = 0 → A r1 c0 = a → A r1 c1 = 1 →
      t ^ 2 = 1 → opNorm A = cf := by
    intro ι κ _ _ _ _ A r0 r1 c0 c1 t hr hc hrne hcne h00 h01 h10 h11 ht
    have hsumκ : ∀ f : κ → ℝ, ∑ i, f i = f c0 + f c1 := by
      intro f
      have huniv : (Finset.univ : Finset κ) = insert c0 {c1} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun _ => hc x, fun _ => trivial⟩
      rw [huniv, Finset.sum_insert (by simp [hcne]), Finset.sum_singleton]
    have hsumι : ∀ f : ι → ℝ, ∑ i, f i = f r0 + f r1 := by
      intro f
      have huniv : (Finset.univ : Finset ι) = insert r0 {r1} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun _ => hr x, fun _ => trivial⟩
      rw [huniv, Finset.sum_insert (by simp [hrne]), Finset.sum_singleton]
    have hx2 : ∀ x : EuclideanSpace ℝ κ, ‖x‖ ^ 2 = (x.ofLp c0) ^ 2 + (x.ofLp c1) ^ 2 := by
      intro x
      rw [EuclideanSpace.norm_sq_eq, hsumκ (fun i => ‖x.ofLp i‖ ^ 2)]
      simp [Real.norm_eq_abs, sq_abs]
    have hAx2 : ∀ x : EuclideanSpace ℝ κ,
        ‖(Matrix.toEuclideanLin A) x‖ ^ 2
          = (x.ofLp c0) ^ 2 + (a * x.ofLp c0 + x.ofLp c1) ^ 2 := by
      intro x
      rw [EuclideanSpace.norm_sq_eq, hsumι (fun i => ‖((Matrix.toEuclideanLin A) x).ofLp i‖ ^ 2)]
      have hrow : ∀ i : ι, ((Matrix.toEuclideanLin A) x).ofLp i = ∑ j, A i j * x.ofLp j := by
        intro i
        rfl
      simp only [hrow]
      rw [hsumκ (fun j => A r0 j * x.ofLp j), hsumκ (fun j => A r1 j * x.ofLp j)]
      rw [h00, h01, h10, h11]
      simp only [zero_mul, add_zero, one_mul, Real.norm_eq_abs, sq_abs]
      nlinarith [ht]
    have hB : cf ^ 2 - 1 = a * cf := by linarith [hcf_rel]
    have hBpos : 0 < cf ^ 2 - 1 := by rw [hB]; exact mul_pos ha hcf_pos
    have hA1B : (cf ^ 2 - 1 - a ^ 2) * (cf ^ 2 - 1) = a ^ 2 := by nlinarith [hcf_rel, hB]
    have hquad : ∀ u w : ℝ, u ^ 2 + (a * u + w) ^ 2 ≤ cf ^ 2 * (u ^ 2 + w ^ 2) := by
      intro u w
      have hkey : (cf ^ 2 - 1) * ((cf ^ 2 - 1 - a ^ 2) * u ^ 2 - 2 * a * u * w + (cf ^ 2 - 1) * w ^ 2)
          = (a * u - (cf ^ 2 - 1) * w) ^ 2 := by nlinarith [hA1B]
      have hnn : 0 ≤ (cf ^ 2 - 1 - a ^ 2) * u ^ 2 - 2 * a * u * w + (cf ^ 2 - 1) * w ^ 2 := by
        have h1 : 0 ≤ (cf ^ 2 - 1) * ((cf ^ 2 - 1 - a ^ 2) * u ^ 2 - 2 * a * u * w + (cf ^ 2 - 1) * w ^ 2) := by
          rw [hkey]; exact sq_nonneg _
        exact (mul_nonneg_iff_of_pos_left hBpos).mp h1
      nlinarith [hnn]
    have hpoint : ∀ x : EuclideanSpace ℝ κ, ‖(Matrix.toEuclideanLin A) x‖ ≤ cf * ‖x‖ := by
      intro x
      have h1 : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 ≤ (cf * ‖x‖) ^ 2 := by
        rw [hAx2 x, mul_pow, hx2 x]
        exact hquad (x.ofLp c0) (x.ofLp c1)
      have h2 : 0 ≤ cf * ‖x‖ := mul_nonneg hcf_pos.le (norm_nonneg _)
      have h3 := abs_le_of_sq_le_sq h1 h2
      rwa [abs_of_nonneg (norm_nonneg _)] at h3
    set S : Set ℝ := {c : ℝ | ∃ x : EuclideanSpace ℝ κ, ‖x‖ = 1 ∧ c = ‖(Matrix.toEuclideanLin A) x‖} with hSdef
    have hop : opNorm A = sSup S := rfl
    have hbound : ∀ b ∈ S, b ≤ cf := by
      intro b hb
      rw [hSdef] at hb
      rcases hb with ⟨y, hy1, hc⟩
      rw [hc]
      simpa [hy1] using hpoint y
    have hupper : opNorm A ≤ cf := by
      rw [hop]
      exact Real.sSup_le hbound hcf_pos.le
    have hmem : cf ∈ S := by
      rw [hSdef]
      set f : κ → ℝ := (fun i => if i = c0 then cf ^ 2 - 1 else a) with hfdef
      have hfc0 : f c0 = cf ^ 2 - 1 := by simp [hfdef]
      have hfc1 : f c1 = a := by simp [hfdef, Ne.symm hcne]
      set xs : EuclideanSpace ℝ κ := WithLp.toLp 2 f with hxsdef
      have hxs : xs.ofLp = f := by rw [hxsdef]
      have hxs0 : xs.ofLp c0 = cf ^ 2 - 1 := by rw [hxs]; exact hfc0
      have hxs1 : xs.ofLp c1 = a := by rw [hxs]; exact hfc1
      have hxsn : ‖xs‖ ^ 2 = (cf ^ 2 - 1) ^ 2 + a ^ 2 := by rw [hx2 xs, hxs0, hxs1]
      have hAxs : ‖(Matrix.toEuclideanLin A) xs‖ ^ 2 = (cf ^ 2 - 1) ^ 2 + (a * (cf ^ 2 - 1) + a) ^ 2 := by
        rw [hAx2 xs, hxs0, hxs1]
      have hnormeq : ‖(Matrix.toEuclideanLin A) xs‖ ^ 2 = cf ^ 2 * ‖xs‖ ^ 2 := by
        rw [hAxs, hxsn]
        have h1 : a * (cf ^ 2 - 1) + a = a * cf ^ 2 := by nlinarith [hB]
        rw [h1, hB]
        ring
      have hxsnorm_ne : ‖xs‖ ≠ 0 := by
        intro h0
        have h2 : ‖xs‖ ^ 2 = 0 := by rw [h0]; ring
        rw [hxsn] at h2
        nlinarith [sq_nonneg (cf ^ 2 - 1), pow_pos ha 2]
      have hxsnorm_pos : 0 < ‖xs‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxsnorm_ne)
      have hAxsnorm : ‖(Matrix.toEuclideanLin A) xs‖ = cf * ‖xs‖ := by
        have hsq : ‖(Matrix.toEuclideanLin A) xs‖ ^ 2 = (cf * ‖xs‖) ^ 2 := by rw [hnormeq]; ring
        have hb : 0 ≤ cf * ‖xs‖ := mul_nonneg hcf_pos.le (norm_nonneg _)
        refine le_antisymm ?_ ?_
        · have hl := abs_le_of_sq_le_sq hsq.le hb
          rwa [abs_of_nonneg (norm_nonneg _)] at hl
        · have hsq' : (cf * ‖xs‖) ^ 2 ≤ ‖(Matrix.toEuclideanLin A) xs‖ ^ 2 := le_of_eq hsq.symm
          have hl := abs_le_of_sq_le_sq hsq' (norm_nonneg _)
          rwa [abs_of_nonneg hb] at hl
      have hinv : ‖(‖xs‖)⁻¹‖ = (‖xs‖)⁻¹ := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxsnorm_pos)]
      refine ⟨(‖xs‖)⁻¹ • xs, ?_, ?_⟩
      · rw [norm_smul, hinv]
        exact inv_mul_cancel₀ (ne_of_gt hxsnorm_pos)
      · rw [map_smul, norm_smul, hinv, hAxsnorm]
        field_simp
    have hbdd : BddAbove S := ⟨cf, hbound⟩
    have hlower : cf ≤ opNorm A := by
      rw [hop]
      exact le_csSup hbdd hmem
    exact le_antisymm hupper hlower
  set I0 : Finset (Fin 3) := Finset.univ.filter (fun k : Fin 3 => (k : ℕ) = 0 ∨ (k : ℕ) = 2) with hI0
  set I1 : Finset (Fin 3) := Finset.univ.filter (fun k : Fin 3 => (k : ℕ) = 1 ∨ (k : ℕ) = 2) with hI1
  have h0I0 : (0 : Fin 3) ∈ I0 := by rw [hI0]; simp
  have h2I0 : (2 : Fin 3) ∈ I0 := by rw [hI0]; simp
  have h1I1 : (1 : Fin 3) ∈ I1 := by rw [hI1]; simp
  have h2I1 : (2 : Fin 3) ∈ I1 := by rw [hI1]; simp
  have cov0 : ∀ x : ↥I0, x = (⟨(0 : Fin 3), h0I0⟩ : ↥I0) ∨ x = (⟨(2 : Fin 3), h2I0⟩ : ↥I0) := by
    intro x
    have hxmem : ((x : Fin 3) : ℕ) = 0 ∨ ((x : Fin 3) : ℕ) = 2 := by
      have hmem : (x : Fin 3) ∈ Finset.univ.filter (fun k : Fin 3 => (k : ℕ) = 0 ∨ (k : ℕ) = 2) :=
        Eq.mp (congrArg (fun s : Finset (Fin 3) => (x : Fin 3) ∈ s) hI0) x.2
      exact (Finset.mem_filter.mp hmem).2
    rcases hxmem with h | h
    · left; exact Subtype.ext (Fin.ext (by simpa using h))
    · right; exact Subtype.ext (Fin.ext (by simpa using h))
  have cov1 : ∀ x : ↥I1, x = (⟨(1 : Fin 3), h1I1⟩ : ↥I1) ∨ x = (⟨(2 : Fin 3), h2I1⟩ : ↥I1) := by
    intro x
    have hxmem : ((x : Fin 3) : ℕ) = 1 ∨ ((x : Fin 3) : ℕ) = 2 := by
      have hmem : (x : Fin 3) ∈ Finset.univ.filter (fun k : Fin 3 => (k : ℕ) = 1 ∨ (k : ℕ) = 2) :=
        Eq.mp (congrArg (fun s : Finset (Fin 3) => (x : Fin 3) ∈ s) hI1) x.2
      exact (Finset.mem_filter.mp hmem).2
    rcases hxmem with h | h
    · left; exact Subtype.ext (Fin.ext (by simpa using h))
    · right; exact Subtype.ext (Fin.ext (by simpa using h))
  have ne0 : (⟨(0 : Fin 3), h0I0⟩ : ↥I0) ≠ (⟨(2 : Fin 3), h2I0⟩ : ↥I0) := by
    intro h
    have h' : (0 : ℕ) = 2 := by simpa using congrArg (fun x : ↥I0 => ((x : Fin 3) : ℕ)) h
    exact absurd h' (by norm_num)
  have ne1 : (⟨(1 : Fin 3), h1I1⟩ : ↥I1) ≠ (⟨(2 : Fin 3), h2I1⟩ : ↥I1) := by
    intro h
    have h' : (1 : ℕ) = 2 := by simpa using congrArg (fun x : ↥I1 => ((x : Fin 3) : ℕ)) h
    exact absurd h' (by norm_num)
  have e1 : opNorm (subMat W I0 I0) = cf := by
    refine key (subMat W I0 I0) (⟨(0 : Fin 3), h0I0⟩ : ↥I0) (⟨(2 : Fin 3), h2I0⟩ : ↥I0)
      (⟨(0 : Fin 3), h0I0⟩ : ↥I0) (⟨(2 : Fin 3), h2I0⟩ : ↥I0) (-1) cov0 cov0 ne0 ne0 ?_ ?_ ?_ ?_ ?_
    · simp [subMat, hW]
    · simp [subMat, hW]
    · simp [subMat, hW]
    · simp [subMat, hW]
    · norm_num
  have e2 : opNorm (subMat W I0 I1) = cf := by
    refine key (subMat W I0 I1) (⟨(0 : Fin 3), h0I0⟩ : ↥I0) (⟨(2 : Fin 3), h2I0⟩ : ↥I0)
      (⟨(1 : Fin 3), h1I1⟩ : ↥I1) (⟨(2 : Fin 3), h2I1⟩ : ↥I1) (-1) cov0 cov1 ne0 ne1 ?_ ?_ ?_ ?_ ?_
    · simp [subMat, hW]
    · simp [subMat, hW]
    · simp [subMat, hW]
    · simp [subMat, hW]
    · norm_num
  have e3 : opNorm (subMat W I1 I0) = cf := by
    refine key (subMat W I1 I0) (⟨(1 : Fin 3), h1I1⟩ : ↥I1) (⟨(2 : Fin 3), h2I1⟩ : ↥I1)
      (⟨(0 : Fin 3), h0I0⟩ : ↥I0) (⟨(2 : Fin 3), h2I0⟩ : ↥I0) 1 cov1 cov0 ne1 ne0 ?_ ?_ ?_ ?_ ?_
    · simp [subMat, hW]
    · simp [subMat, hW]
    · simp [subMat, hW]
    · simp [subMat, hW]
    · norm_num
  have e4 : opNorm (subMat W I1 I1) = cf := by
    refine key (subMat W I1 I1) (⟨(1 : Fin 3), h1I1⟩ : ↥I1) (⟨(2 : Fin 3), h2I1⟩ : ↥I1)
      (⟨(1 : Fin 3), h1I1⟩ : ↥I1) (⟨(2 : Fin 3), h2I1⟩ : ↥I1) 1 cov1 cov1 ne1 ne1 ?_ ?_ ?_ ?_ ?_
    · simp [subMat, hW]
    · simp [subMat, hW]
    · simp [subMat, hW]
    · simp [subMat, hW]
    · norm_num
  rw [e1, e2, e3, e4, hcfdef]
  simp
  /- @proof-region region.target-node.session.baac3a25344b487e end -/

end Statlib.Imported
end

