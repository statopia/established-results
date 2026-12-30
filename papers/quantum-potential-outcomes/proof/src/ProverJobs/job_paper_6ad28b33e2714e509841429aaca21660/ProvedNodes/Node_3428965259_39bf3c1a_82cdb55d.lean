import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base

namespace PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CLTTrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CLTTrial))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem complete_randomization_inclusion_weights_39bf3c1a : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    (arms : Finset (S × R)) (n : ℕ) (hnTwo : 2 ≤ n)
    (m : CLTArm arms → ℕ)
    (hmPos : ∀ g : CLTArm arms, 0 < m g)
    (hmSum : (∑ g : CLTArm arms, m g) = n)
    (p : (Fin n → CLTArm arms) → ℝ)
    (hpSum : (∑ a : Fin n → CLTArm arms, p a) = 1)
    (hpUniform :
      let valid : (Fin n → CLTArm arms) → Prop :=
        fun b => ∀ g : CLTArm arms, (CLTTrial.assigned b g).card = m g
      ∀ a : Fin n → CLTArm arms,
        p a = if valid a then ((Finset.univ.filter valid).card : ℝ)⁻¹ else 0),
    (∀ (i : Fin n) (g : CLTArm arms),
      (∑ a : Fin n → CLTArm arms, (if a i = g then (1 : ℝ) else 0) * p a) =
        (m g : ℝ) / (n : ℝ)) ∧
    (∀ (i j : Fin n), i ≠ j → ∀ g h : CLTArm arms,
      (∑ a : Fin n → CLTArm arms,
        (if a i = g ∧ a j = h then (1 : ℝ) else 0) * p a) =
        (m g : ℝ) * ((m h : ℝ) - (if g = h then (1 : ℝ) else 0)) /
          ((n : ℝ) * ((n : ℝ) - 1))) := by
  /- @proof-region region.target-node.session.41676f52f8855f0c begin -/
  intro S R _ _ arms n hnTwo m hmPos hmSum p hpSum hpUniform
  classical
  let G := CLTArm arms
  let A := Fin n → G
  let V : A → Prop := fun a => ∀ g : G, (CLTTrial.assigned a g).card = m g
  dsimp only at hpUniform
  have hpZero (a : A) (ha : ¬ V a) : p a = 0 := by
    rw [hpUniform a, if_neg ha]
  have hcard (σ : Equiv.Perm (Fin n)) (a : A) (g : G) :
      (CLTTrial.assigned (fun i => a (σ i)) g).card = (CLTTrial.assigned a g).card := by
    have hmap : (CLTTrial.assigned (fun i => a (σ i)) g).map σ.toEmbedding =
        CLTTrial.assigned a g := by
      ext k
      rw [Finset.mem_map]
      simp only [CLTTrial.assigned, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hk
        exact ⟨σ.symm k, by simpa only [Equiv.apply_symm_apply] using hk,
          σ.apply_symm_apply k⟩
    rw [← hmap, Finset.card_map]
  have hpPerm (σ : Equiv.Perm (Fin n)) (a : A) : p (fun i => a (σ i)) = p a := by
    have hv : V (fun i => a (σ i)) ↔ V a := by
      change (∀ g : G, (CLTTrial.assigned (fun i => a (σ i)) g).card = m g) ↔
        (∀ g : G, (CLTTrial.assigned a g).card = m g)
      simp only [hcard]
    by_cases ha : V a
    · rw [hpUniform (fun i => a (σ i)), hpUniform a, if_pos (hv.mpr ha), if_pos ha]
    · rw [hpZero _ (fun h => ha (hv.mp h)), hpZero a ha]
  have hreindex (σ : Equiv.Perm (Fin n)) (f : A → ℝ) :
      (∑ a : A, f (fun i => a (σ i)) * p a) = ∑ a : A, f a * p a := by
    let e : A ≃ A :=
      { toFun := fun a i => a (σ i)
        invFun := fun a i => a (σ.symm i)
        left_inv := by intro a; funext i; simp [Equiv.apply_symm_apply]
        right_inv := by intro a; funext i; simp [Equiv.symm_apply_apply] }
    calc
      _ = ∑ a : A, (fun b : A => f b * p b) (e a) := by
        apply Finset.sum_congr rfl
        intro a _
        exact congrArg (fun t => f (fun i => a (σ i)) * t) (hpPerm σ a).symm
      _ = _ := e.sum_comp (fun b : A => f b * p b)
  let u (i : Fin n) (g : G) : ℝ := ∑ a : A, (if a i = g then (1 : ℝ) else 0) * p a
  let v (i j : Fin n) (g h : G) : ℝ :=
    ∑ a : A, (if a i = g ∧ a j = h then (1 : ℝ) else 0) * p a
  have huPerm (σ : Equiv.Perm (Fin n)) (i : Fin n) (g : G) : u (σ i) g = u i g :=
    hreindex σ (fun a => if a i = g then 1 else 0)
  have hvPerm (σ : Equiv.Perm (Fin n)) (i j : Fin n) (g h : G) :
      v (σ i) (σ j) g h = v i j g h :=
    hreindex σ (fun a => if a i = g ∧ a j = h then 1 else 0)
  have huConst (i j : Fin n) (g : G) : u j g = u i g := by
    simpa only [Equiv.swap_apply_left] using huPerm (Equiv.swap i j) i g
  have hvConst (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (g h : G) :
      v i k g h = v i j g h := by
    simpa only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij hik] using
      hvPerm (Equiv.swap j k) i j g h
  have hcount (a : A) (g : G) :
      (∑ i : Fin n, if a i = g then (1 : ℝ) else 0) = (CLTTrial.assigned a g).card := by
    rw [Finset.sum_ite]
    simp [CLTTrial.assigned, Finset.sum_const, nsmul_eq_mul]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnTwo
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn10 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hu (i : Fin n) (g : G) : u i g = (m g : ℝ) / n := by
    have ht : (∑ j : Fin n, u j g) = (m g : ℝ) := by
      unfold u
      rw [Finset.sum_comm]
      calc
        _ = ∑ a : A, (m g : ℝ) * p a := by
          apply Finset.sum_congr rfl
          intro a _
          rw [← Finset.sum_mul, hcount]
          by_cases ha : V a
          · rw [ha g]
          · rw [hpZero a ha, mul_zero, mul_zero]
        _ = _ := by rw [← Finset.mul_sum, hpSum, mul_one]
    have hc : (∑ j : Fin n, u j g) = (n : ℝ) * u i g := by
      calc
        _ = ∑ _j : Fin n, u i g := Finset.sum_congr rfl (fun j _ => huConst i j g)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    rw [hc] at ht
    apply (eq_div_iff hn0).2
    linarith
  refine ⟨hu, ?_⟩
  intro i j hij g h
  change v i j g h = _
  have hprod (a : A) (k : Fin n) :
      (if a i = g ∧ a k = h then (1 : ℝ) else 0) =
        (if a k = h then (1 : ℝ) else 0) * (if a i = g then (1 : ℝ) else 0) := by
    by_cases hg : a i = g <;> by_cases hh : a k = h <;> simp [hg, hh]
  have hrow : (∑ k : Fin n, v i k g h) = (m h : ℝ) * u i g := by
    unfold v u
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [hprod, mul_assoc, ← Finset.sum_mul, hcount]
    by_cases ha : V a
    · rw [ha h]
    · simp [hpZero a ha]
  let d : ℝ := if g = h then 1 else 0
  have hdiag : v i i g h = d * u i g := by
    unfold v u
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hgh : g = h
    · subst h
      simp [d]
    · by_cases hag : a i = g
      · have hah : a i ≠ h := fun e => hgh (hag.symm.trans e)
        simp [d, hgh, hah]
      · simp [d, hgh, hag]
  have hoff : (∑ k : Fin n, ((v i k g h) - (if k = i then v i k g h else 0))) =
      ((n : ℝ) - 1) * v i j g h := by
    calc
      _ = ∑ k : Fin n, (v i j g h - (if k = i then v i j g h else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = i
        · simp [hk]
        · simp only [if_neg hk, hvConst i j k hij (Ne.symm hk) g h]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ i),
          Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        ring
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ i), hrow, hdiag,
    hu i g] at hoff
  change v i j g h = (m g : ℝ) * ((m h : ℝ) - d) / ((n : ℝ) * ((n : ℝ) - 1))
  apply (eq_div_iff (mul_ne_zero hn0 hn10)).2
  field_simp [hn0] at hoff
  linarith only [hoff]
  /- @proof-region region.target-node.session.41676f52f8855f0c end -/

end

end Statlib.Imported

