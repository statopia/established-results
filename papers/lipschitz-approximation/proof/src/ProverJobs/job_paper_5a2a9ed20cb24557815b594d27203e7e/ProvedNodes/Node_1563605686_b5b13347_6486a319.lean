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
theorem statopia_math_node_1563605686_b5b13347 : ∀ (n m : ℕ) (hn : n = 1) (hm : m = 3) (a : ℝ) (ha : 0 < a)
    (W : Matrix (Fin n) (Fin m) ℝ)
    (hW : ∀ (r : Fin n) (c : Fin m),
      W r c = (if (c : ℕ) = 0 then a else if (c : ℕ) = 1 then a else 1)),
    max (opNorm (subMat W (Finset.univ.filter (fun k : Fin n => (k : ℕ) = 0))
        (Finset.univ.filter (fun k : Fin m => (k : ℕ) = 0 ∨ (k : ℕ) = 2))))
      (opNorm (subMat W (Finset.univ.filter (fun k : Fin n => (k : ℕ) = 0))
        (Finset.univ.filter (fun k : Fin m => (k : ℕ) = 1 ∨ (k : ℕ) = 2))))
      = Real.sqrt (1 + a ^ 2) := by
  /- @proof-region region.target-node.session.32d7687f812e87dd begin -/
  intro n m hn hm a ha W hW
  subst n
  subst m
  have key : ∀ {r c : Type} [Fintype r] [Fintype c] [DecidableEq c]
      (A : Matrix r c ℝ) (i₀ : r) (w : c → ℝ),
      (∀ i, i = i₀) → (∀ i j, A i j = w j) →
      ∀ (s0 s1 : c), s0 ≠ s1 → (∀ j, j = s0 ∨ j = s1) →
      w s0 = a → w s1 = 1 → opNorm A = Real.sqrt (1 + a ^ 2) := by
    intro r c _ _ _ A i₀ w hrow hA s0 s1 hne hcover h0 h1
    have hrowsum : ∀ f : r → ℝ, (∑ i, f i) = f i₀ := by
      intro f
      have huniv : ({i₀} : Finset r) = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro x
        rw [hrow x]
        exact Finset.mem_singleton_self i₀
      rw [← huniv, Finset.sum_singleton]
    have hcolsum : ∀ f : c → ℝ, (∑ j, f j) = f s0 + f s1 := by
      intro f
      have huniv : (insert s0 ({s1} : Finset c)) = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro x
        rcases hcover x with h | h
        · rw [h]
          exact Finset.mem_insert_self s0 {s1}
        · rw [h]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s1)
      rw [← huniv, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    have hdot : ∀ (v : c → ℝ) (i : r), (A.mulVec v) i = a * v s0 + 1 * v s1 := by
      intro v i
      have hstep : (A.mulVec v) i = ∑ j, w j * v j := by
        have hunf : (A.mulVec v) i = ∑ j, A i j * v j := by
          simp only [Matrix.mulVec]
          rfl
        rw [hunf]
        exact Finset.sum_congr rfl (fun j _ => by rw [hA i j])
      rw [hstep, hcolsum (fun j => w j * v j), h0, h1]
    have hnormA : ∀ x : EuclideanSpace ℝ c,
        ‖(Matrix.toEuclideanLin A) x‖ ^ 2 = (a * x.ofLp s0 + 1 * x.ofLp s1) ^ 2 := by
      intro x
      have hpt : ∀ i : r,
          ((Matrix.toEuclideanLin A) x).ofLp i = a * x.ofLp s0 + 1 * x.ofLp s1 := by
        intro i
        rw [Matrix.ofLp_toEuclideanLin_apply]
        exact hdot x.ofLp i
      calc ‖(Matrix.toEuclideanLin A) x‖ ^ 2
          = ∑ i, ‖((Matrix.toEuclideanLin A) x).ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
        _ = ∑ i, (a * x.ofLp s0 + 1 * x.ofLp s1) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hpt i, Real.norm_eq_abs, sq_abs]
        _ = (a * x.ofLp s0 + 1 * x.ofLp s1) ^ 2 := hrowsum _
    have hnormx : ∀ x : EuclideanSpace ℝ c, ‖x‖ ^ 2 = x.ofLp s0 ^ 2 + x.ofLp s1 ^ 2 := by
      intro x
      calc ‖x‖ ^ 2 = ∑ i, ‖x.ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq x
        _ = ∑ i, x.ofLp i ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Real.norm_eq_abs, sq_abs]
        _ = x.ofLp s0 ^ 2 + x.ofLp s1 ^ 2 := hcolsum _
    have hub : ∀ x : EuclideanSpace ℝ c, ‖x‖ = 1 →
        ‖(Matrix.toEuclideanLin A) x‖ ≤ Real.sqrt (1 + a ^ 2) := by
      intro x hx
      have hxsq : x.ofLp s0 ^ 2 + x.ofLp s1 ^ 2 = 1 := by
        rw [← hnormx x, hx]
        norm_num
      have hcs : (a * x.ofLp s0 + 1 * x.ofLp s1) ^ 2 ≤ 1 + a ^ 2 := by
        nlinarith [sq_nonneg (x.ofLp s0 - a * x.ofLp s1)]
      have hmain : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 ≤ (Real.sqrt (1 + a ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), hnormA x]
        exact hcs
      have habs : |‖(Matrix.toEuclideanLin A) x‖| ≤ Real.sqrt (1 + a ^ 2) :=
        abs_le_of_sq_le_sq hmain (Real.sqrt_nonneg _)
      rwa [abs_of_nonneg (norm_nonneg _)] at habs
    have hbdd : BddAbove {y : ℝ | ∃ x : EuclideanSpace ℝ c, ‖x‖ = 1 ∧
        y = ‖(Matrix.toEuclideanLin A) x‖} := by
      refine ⟨Real.sqrt (1 + a ^ 2), ?_⟩
      rintro y ⟨x, hx, rfl⟩
      exact hub x hx
    let r0 : ℝ := Real.sqrt (1 + a ^ 2)
    have hr0sq : r0 ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
    have hr0ne : r0 ≠ 0 := by
      intro hz
      rw [hz] at hr0sq
      nlinarith [sq_nonneg a]
    let xstar : c → ℝ := fun j => r0⁻¹ * (if j = s0 then a else if j = s1 then 1 else 0)
    have hxs0 : xstar s0 = r0⁻¹ * a := by simp [xstar]
    have hxs1 : xstar s1 = r0⁻¹ * 1 := by simp [xstar, Ne.symm hne]
    have hof : ∀ i, (WithLp.toLp 2 xstar : EuclideanSpace ℝ c).ofLp i = xstar i :=
      fun i => by rw [WithLp.ofLp_toLp]
    have haux : a * (r0⁻¹ * a) + 1 * (r0⁻¹ * 1) = r0 := by
      rw [show a * (r0⁻¹ * a) + 1 * (r0⁻¹ * 1) = r0⁻¹ * (1 + a ^ 2) by ring]
      rw [← hr0sq, pow_two, ← mul_assoc, inv_mul_cancel₀ hr0ne, one_mul]
    have hstar2 : ‖(WithLp.toLp 2 xstar : EuclideanSpace ℝ c)‖ ^ 2 = 1 := by
      rw [hnormx]
      rw [hof s0, hof s1, hxs0, hxs1]
      rw [show (r0⁻¹ * a) ^ 2 + (r0⁻¹ * 1) ^ 2 = (r0⁻¹) ^ 2 * (1 + a ^ 2) by ring]
      rw [← hr0sq, ← mul_pow, inv_mul_cancel₀ hr0ne, one_pow]
    have hstar_norm : ‖(WithLp.toLp 2 xstar : EuclideanSpace ℝ c)‖ = 1 := by
      have h3 : ‖(WithLp.toLp 2 xstar : EuclideanSpace ℝ c)‖
          = Real.sqrt (‖(WithLp.toLp 2 xstar : EuclideanSpace ℝ c)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      rw [hstar2] at h3
      simpa using h3
    have himg2 : ‖(Matrix.toEuclideanLin A) (WithLp.toLp 2 xstar)‖ ^ 2 = r0 ^ 2 := by
      rw [hnormA]
      rw [hof s0, hof s1, hxs0, hxs1, haux]
    have hstar_img : ‖(Matrix.toEuclideanLin A) (WithLp.toLp 2 xstar)‖ = r0 := by
      have h3 : ‖(Matrix.toEuclideanLin A) (WithLp.toLp 2 xstar)‖
          = Real.sqrt (‖(Matrix.toEuclideanLin A) (WithLp.toLp 2 xstar)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      rw [himg2, hr0sq] at h3
      exact h3
    have hlow : Real.sqrt (1 + a ^ 2) ≤
        sSup {y : ℝ | ∃ x : EuclideanSpace ℝ c, ‖x‖ = 1 ∧ y = ‖(Matrix.toEuclideanLin A) x‖} :=
      le_csSup hbdd ⟨WithLp.toLp 2 xstar, hstar_norm, hstar_img.symm⟩
    have hup : sSup {y : ℝ | ∃ x : EuclideanSpace ℝ c, ‖x‖ = 1 ∧
        y = ‖(Matrix.toEuclideanLin A) x‖} ≤ Real.sqrt (1 + a ^ 2) := by
      refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
      rintro y ⟨x, hx, rfl⟩
      exact hub x hx
    show sSup {y : ℝ | ∃ x : EuclideanSpace ℝ c, ‖x‖ = 1 ∧ y = ‖(Matrix.toEuclideanLin A) x‖}
      = Real.sqrt (1 + a ^ 2)
    exact le_antisymm hup hlow
  have h1 : opNorm (subMat W (Finset.univ.filter (fun k : Fin 1 => (k : ℕ) = 0))
      (Finset.univ.filter (fun k : Fin 3 => (k : ℕ) = 0 ∨ (k : ℕ) = 2)))
      = Real.sqrt (1 + a ^ 2) := by
    let I : Finset (Fin 1) := Finset.univ.filter (fun k : Fin 1 => (k : ℕ) = 0)
    let J1 : Finset (Fin 3) := Finset.univ.filter (fun k : Fin 3 => (k : ℕ) = 0 ∨ (k : ℕ) = 2)
    let i₀ : ↥I := ⟨⟨0, by omega⟩, by simp [I]⟩
    let s0 : ↥J1 := ⟨⟨0, by omega⟩, by simp [J1]⟩
    let s1 : ↥J1 := ⟨⟨2, by omega⟩, by simp [J1]⟩
    have hrowI : ∀ i : ↥I, i = i₀ := by
      intro i
      apply Subtype.ext
      apply Fin.ext
      have hi : ((i.1 : Fin 1) : ℕ) < 1 := i.1.isLt
      have hz : ((i₀.1 : Fin 1) : ℕ) = 0 := by simp [i₀]
      omega
    have hne1 : s0 ≠ s1 := fun h =>
      absurd (congrArg (fun x : ↥J1 => ((x : Fin 3) : ℕ)) h) (by simp [s0, s1])
    have hcov1 : ∀ j : ↥J1, j = s0 ∨ j = s1 := by
      intro j
      have hj : ((j.1 : Fin 3) : ℕ) = 0 ∨ ((j.1 : Fin 3) : ℕ) = 2 := (Finset.mem_filter.mp j.2).2
      rcases hj with h | h
      · left
        apply Subtype.ext
        apply Fin.ext
        show ((j.1 : Fin 3) : ℕ) = 0
        exact h
      · right
        apply Subtype.ext
        apply Fin.ext
        show ((j.1 : Fin 3) : ℕ) = 2
        exact h
    exact key (subMat W I J1) i₀
      (fun j : ↥J1 => if ((j : Fin 3) : ℕ) = 0 then a else if ((j : Fin 3) : ℕ) = 1 then a else 1)
      hrowI (fun i j => hW i.1 j.1) s0 s1 hne1 hcov1 (by simp [s0]) (by simp [s1])
  have h2 : opNorm (subMat W (Finset.univ.filter (fun k : Fin 1 => (k : ℕ) = 0))
      (Finset.univ.filter (fun k : Fin 3 => (k : ℕ) = 1 ∨ (k : ℕ) = 2)))
      = Real.sqrt (1 + a ^ 2) := by
    let I : Finset (Fin 1) := Finset.univ.filter (fun k : Fin 1 => (k : ℕ) = 0)
    let J2 : Finset (Fin 3) := Finset.univ.filter (fun k : Fin 3 => (k : ℕ) = 1 ∨ (k : ℕ) = 2)
    let i₀ : ↥I := ⟨⟨0, by omega⟩, by simp [I]⟩
    let s0 : ↥J2 := ⟨⟨1, by omega⟩, by simp [J2]⟩
    let s1 : ↥J2 := ⟨⟨2, by omega⟩, by simp [J2]⟩
    have hrowI : ∀ i : ↥I, i = i₀ := by
      intro i
      apply Subtype.ext
      apply Fin.ext
      have hi : ((i.1 : Fin 1) : ℕ) < 1 := i.1.isLt
      have hz : ((i₀.1 : Fin 1) : ℕ) = 0 := by simp [i₀]
      omega
    have hne1 : s0 ≠ s1 := fun h =>
      absurd (congrArg (fun x : ↥J2 => ((x : Fin 3) : ℕ)) h) (by simp [s0, s1])
    have hcov1 : ∀ j : ↥J2, j = s0 ∨ j = s1 := by
      intro j
      have hj : ((j.1 : Fin 3) : ℕ) = 1 ∨ ((j.1 : Fin 3) : ℕ) = 2 := (Finset.mem_filter.mp j.2).2
      rcases hj with h | h
      · left
        apply Subtype.ext
        apply Fin.ext
        show ((j.1 : Fin 3) : ℕ) = 1
        exact h
      · right
        apply Subtype.ext
        apply Fin.ext
        show ((j.1 : Fin 3) : ℕ) = 2
        exact h
    exact key (subMat W I J2) i₀
      (fun j : ↥J2 => if ((j : Fin 3) : ℕ) = 0 then a else if ((j : Fin 3) : ℕ) = 1 then a else 1)
      hrowI (fun i j => hW i.1 j.1) s0 s1 hne1 hcov1 (by simp [s0]) (by simp [s1])
  rw [h1, h2, max_self]
  /- @proof-region region.target-node.session.32d7687f812e87dd end -/

end Statlib.Imported
end

