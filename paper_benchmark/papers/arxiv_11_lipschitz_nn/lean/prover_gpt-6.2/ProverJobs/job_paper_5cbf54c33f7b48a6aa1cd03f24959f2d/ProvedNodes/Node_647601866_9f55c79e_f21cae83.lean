import ProverJobs.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.Vocabulary
import ProverJobs.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem balanced_tree_cube_error_9f55c79e : ∀ (f : ℝ → ℝ → ℝ) (delta : ℝ) (hdelta : 0 ≤ delta)
    (hrange : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      f u v ∈ Set.Icc (0 : ℝ) 1)
    (happrox : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      |f u v - u * v| ≤ delta)
    (haxes : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → f 0 u = 0 ∧ f u 0 = 0),
    let stage : (n : ℕ) → (Fin (2 * n) → ℝ) → Fin n → ℝ := fun n x j =>
      f (x ⟨2 * j.val, by have hj := j.isLt; omega⟩)
        (x ⟨2 * j.val + 1, by have hj := j.isLt; omega⟩)
    let tree : (t : ℕ) → (Fin (2 ^ t) → ℝ) → ℝ :=
      Nat.rec (motive := fun r => (Fin (2 ^ r) → ℝ) → ℝ)
        (fun x => x 0)
        (fun r prev x => prev (stage (2 ^ r) (fun j =>
          x (Fin.cast (show 2 * 2 ^ r = 2 ^ (r + 1) by rw [pow_succ, Nat.mul_comm]) j))))
    ∀ (t : ℕ) (a : UnitCube (2 ^ t)),
      let x : Fin (2 ^ t) → ℝ := fun j => (a j : ℝ)
      let p : ℝ := ∏ j : Fin (2 ^ t), x j
      |tree t x - p| ≤ delta * ((2 : ℝ) ^ t - 1) ∧
        tree t x ∈ Set.Icc (0 : ℝ) 1 ∧ (p = 0 → tree t x = 0) := by
  /- @proof-region region.target-node.session.adcdbb7afbbe1206 begin -/
  intro f delta hdelta hrange happrox haxes stage tree t
  classical
  have hprod : ∀ (n : ℕ) (u v : Fin n → ℝ),
      (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) →
      (∀ j, v j ∈ Set.Icc (0 : ℝ) 1) →
      (∀ j, |u j - v j| ≤ delta) →
      |(∏ j, u j) - (∏ j, v j)| ≤ delta * (n : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro u v _ _ _
      simp [Fin.prod_univ_zero]
    | succ n ih =>
      intro u v hu hv huv
      let U : ℝ := ∏ j : Fin n, u j.succ
      let V : ℝ := ∏ j : Fin n, v j.succ
      have hV0 : 0 ≤ V := Finset.prod_nonneg (fun j _ => (hv j.succ).1)
      have hV1 : V ≤ 1 :=
        Finset.prod_le_one (fun j _ => (hv j.succ).1) (fun j _ => (hv j.succ).2)
      have hUV : |U - V| ≤ delta * (n : ℝ) :=
        ih (fun j => u j.succ) (fun j => v j.succ)
          (fun j => hu j.succ) (fun j => hv j.succ) (fun j => huv j.succ)
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      change |u 0 * U - v 0 * V| ≤ delta * (↑(n + 1) : ℝ)
      calc
        |u 0 * U - v 0 * V| = |u 0 * (U - V) + (u 0 - v 0) * V| := by
          congr 1
          ring
        _ ≤ |u 0 * (U - V)| + |(u 0 - v 0) * V| := abs_add_le _ _
        _ ≤ |U - V| + |u 0 - v 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hu 0).1, abs_of_nonneg hV0]
          apply add_le_add
          · simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (hu 0).2 (abs_nonneg (U - V))
          · simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hV1 (abs_nonneg (u 0 - v 0))
        _ ≤ delta * (n : ℝ) + delta := add_le_add hUV (huv 0)
        _ = delta * (↑(n + 1) : ℝ) := by
          push_cast
          ring
  let l (n : ℕ) (j : Fin n) : Fin (2 * n) := ⟨2 * j.val, by have := j.isLt; omega⟩
  let r (n : ℕ) (j : Fin n) : Fin (2 * n) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
  have hgroup (n : ℕ) (x : Fin (2 * n) → ℝ) :
      (∏ j : Fin n, x (l n j) * x (r n j)) = ∏ i, x i := by
    let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
    calc
      (∏ j : Fin n, x (l n j) * x (r n j)) = ∏ p : Fin n × Fin 2, x (e p) := by
        rw [Fintype.prod_prod_type]
        apply Finset.prod_congr rfl
        intro j _
        rw [Fin.prod_univ_two]
        have h0 : e (j, 0) = l n j := by
          apply Fin.ext
          dsimp [e, finProdFinEquiv, finCongr, l]
          omega
        have h1 : e (j, 1) = r n j := by
          apply Fin.ext
          dsimp [e, finProdFinEquiv, finCongr, r]
          omega
        rw [h0, h1]
      _ = ∏ i, x i := Fintype.prod_equiv e _ _ (fun _ => rfl)
  induction t with
  | zero =>
    intro a
    change |(a 0 : ℝ) - (∏ j : Fin 1, (a j : ℝ))| ≤ delta * ((2 : ℝ) ^ 0 - 1) ∧
      (a 0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ ((∏ j : Fin 1, (a j : ℝ)) = 0 → (a 0 : ℝ) = 0)
    rw [Fin.prod_univ_one]
    exact ⟨by simp, (a 0).property, id⟩
  | succ t ih =>
    intro a
    let n : ℕ := 2 ^ t
    let e : Fin (2 * n) ≃ Fin (2 ^ (t + 1)) :=
      finCongr (show 2 * 2 ^ t = 2 ^ (t + 1) by rw [pow_succ, Nat.mul_comm])
    let x : Fin (2 * n) → ℝ := fun i => (a (e i) : ℝ)
    let y : Fin n → ℝ := stage n x
    let z : Fin n → ℝ := fun j => x (l n j) * x (r n j)
    have hx (i : Fin (2 * n)) : x i ∈ Set.Icc (0 : ℝ) 1 := (a (e i)).property
    have hy (j : Fin n) : y j ∈ Set.Icc (0 : ℝ) 1 :=
      hrange _ _ (hx (l n j)) (hx (r n j))
    have hz (j : Fin n) : z j ∈ Set.Icc (0 : ℝ) 1 := by
      have hl := hx (l n j)
      have hr := hx (r n j)
      change 0 ≤ x (l n j) * x (r n j) ∧ x (l n j) * x (r n j) ≤ 1
      exact ⟨mul_nonneg hl.1 hr.1, by nlinarith [hl.1, hl.2, hr.1, hr.2]⟩
    have hyz (j : Fin n) : |y j - z j| ≤ delta :=
      happrox _ _ (hx (l n j)) (hx (r n j))
    have hp : (∏ j, z j) = ∏ i : Fin (2 ^ (t + 1)), (a i : ℝ) :=
      (hgroup n x).trans (Fintype.prod_equiv e _ _ (fun _ => rfl))
    let b : UnitCube n := fun j => ⟨y j, hy j⟩
    have hrec : |tree t y - (∏ j, y j)| ≤ delta * ((2 : ℝ) ^ t - 1) ∧
        tree t y ∈ Set.Icc (0 : ℝ) 1 ∧ ((∏ j, y j) = 0 → tree t y = 0) := ih b
    change |tree t y - (∏ i : Fin (2 ^ (t + 1)), (a i : ℝ))| ≤
        delta * ((2 : ℝ) ^ (t + 1) - 1) ∧
      tree t y ∈ Set.Icc (0 : ℝ) 1 ∧
        ((∏ i : Fin (2 ^ (t + 1)), (a i : ℝ)) = 0 → tree t y = 0)
    rw [← hp]
    refine ⟨?_, hrec.2.1, ?_⟩
    · calc
        |tree t y - (∏ j, z j)| ≤ |tree t y - (∏ j, y j)| + |(∏ j, y j) - (∏ j, z j)| :=
          abs_sub_le _ _ _
        _ ≤ delta * ((2 : ℝ) ^ t - 1) + delta * (n : ℝ) :=
          add_le_add hrec.1 (hprod n y z hy hz hyz)
        _ = delta * ((2 : ℝ) ^ (t + 1) - 1) := by
          have hn : (n : ℝ) = (2 : ℝ) ^ t := by
            dsimp [n]
            push_cast
            rfl
          rw [hn, pow_succ]
          ring
    · intro hzero
      apply hrec.2.2
      obtain ⟨j, hj, hjz⟩ := Finset.prod_eq_zero_iff.mp hzero
      apply Finset.prod_eq_zero hj
      change x (l n j) * x (r n j) = 0 at hjz
      change f (x (l n j)) (x (r n j)) = 0
      rcases mul_eq_zero.mp hjz with h | h
      · rw [h]
        exact (haxes _ (hx (r n j))).1
      · rw [h]
        exact (haxes _ (hx (l n j))).2
  /- @proof-region region.target-node.session.adcdbb7afbbe1206 end -/

end Statlib.Imported
