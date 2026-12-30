import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base

namespace PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41
open Efficiency41

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41

set_option autoImplicit false in
theorem quadratic_loss_measurable_clipping_4288332a : ∀ {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (c : Vec m) (rho : ℝ) (hrho : 0 ≤ rho),
    let q : Vec m → ℝ := fun v =>
      ∑ i : Fin m, v i * (∑ j : Fin m, W i j * v j)
    ∃ T : Vec m → Vec m, Measurable T ∧
      ∀ t : Vec m, q (t - c) ≤ rho ^ 2 → ∀ z : Vec m,
        Efficiency41.loss W (T z) t ≤ Efficiency41.loss W z t ∧
          Efficiency41.loss W (T z) t ≤ ENNReal.ofReal (4 * rho ^ 2) := by
  /- @proof-region region.target-node.session.a3f24c15fef0788a begin -/
  classical
  intro m W hW c rho hrho q
  let b : Vec m → Vec m → ℝ := fun u v =>
    ∑ i : Fin m, u i * (∑ j : Fin m, W i j * v j)
  have hq : ∀ u, q u = b u u := fun _ => rfl
  have hn : ∀ u, 0 ≤ q u := by
    intro u
    have H := hW.posSemidef.dotProduct_mulVec_nonneg (fun i => u i)
    simpa [q, Matrix.mulVec, dotProduct, TrivialStar.star_trivial] using H
  have hsym : ∀ u v, b u v = b v u := by
    intro u v
    have hw (i j : Fin m) : W i j = W j i := by
      simpa only [TrivialStar.star_trivial] using (hW.posSemidef.isHermitian.apply j i)
    simp only [b, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hw j i]
    ring
  have hsub : ∀ u v w, b (u - v) w = b u w - b v w := by
    intro u v w
    simp only [b, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hsmul : ∀ (k : ℝ) u v, b (k • u) v = k * b u v := by
    intro k u v
    simp only [b, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hquad (k : ℝ) (u : Vec m) : q (k • u) = k ^ 2 * q u := by
    rw [hq, hsmul, hsym u (k • u), hsmul, hq]
    ring
  have hexpand (u v : Vec m) : q (u - v) = q u + q v - 2 * b u v := by
    rw [hq, hsub, hsym u (u - v), hsym v (u - v), hsub, hsub, hsym v u, hq, hq]
    ring
  have habs (u v : Vec m) : |b u v| ≤ Real.sqrt (q u) * Real.sqrt (q v) := by
    by_cases hv : v = 0
    · subst v
      have hb : b u 0 = 0 := by simp [b, PiLp.zero_apply]
      rw [hb, abs_zero]
      positivity
    · have hp : 0 < q v := by
        have hv' : (fun i => v i) ≠ (0 : Fin m → ℝ) := by
          intro H
          apply hv
          apply PiLp.ext
          intro i
          simpa only [PiLp.zero_apply] using congrFun H i
        have H := hW.dotProduct_mulVec_pos hv'
        simpa [q, Matrix.mulVec, dotProduct, TrivialStar.star_trivial] using H
      let k : ℝ := b u v / q v
      have hk : k * q v = b u v := by
        dsimp [k]
        field_simp
      have h : 0 ≤ q u + k ^ 2 * q v - 2 * (k * b u v) := by
        have H := hn (u - k • v)
        rw [hexpand, hquad, hsym u (k • v), hsmul, hsym v u] at H
        exact H
      have hh := mul_nonneg h hp.le
      have hcalc : (q u + k ^ 2 * q v - 2 * (k * b u v)) * q v =
          q u * q v - b u v ^ 2 := by
        calc
          _ = q u * q v + (k * q v) ^ 2 - 2 * ((k * q v) * b u v) := by ring
          _ = _ := by rw [hk]; ring
      rw [hcalc] at hh
      have hs : b u v ^ 2 ≤ (Real.sqrt (q u) * Real.sqrt (q v)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hn u), Real.sq_sqrt (hn v)]
        linarith
      have hpos : 0 ≤ Real.sqrt (q u) * Real.sqrt (q v) := by positivity
      have H := sq_le_sq.mp hs
      rwa [abs_of_nonneg hpos] at H
  have hcont : Continuous q := by
    have hcoord (i : Fin m) : Continuous (fun v : Vec m => v i) :=
      PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i
    have hsum (f : Fin m → Vec m → ℝ) (hf : ∀ i, Continuous (f i))
        (s : Finset (Fin m)) : Continuous (fun v : Vec m => ∑ i ∈ s, f i v) := by
      induction s using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : Vec m => (0 : ℝ)))
      | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih
    exact hsum _ (fun i => (hcoord i).mul (hsum _ (fun j => continuous_const.mul (hcoord j)) _)) _
  let a : Vec m → ℝ := fun z => Real.sqrt (q (z - c))
  let T : Vec m → Vec m := fun z => if a z ≤ rho then z else c + (rho / a z) • (z - c)
  have ha : Measurable a :=
    (Real.continuous_sqrt.comp (hcont.comp (continuous_id.sub continuous_const))).measurable
  have hT : Measurable T := by
    exact Measurable.ite (measurableSet_le ha measurable_const) measurable_id
      (measurable_const.add ((measurable_const.div ha).smul (measurable_id.sub measurable_const)))
  have hrad (v : Vec m) (hv : q v ≤ rho ^ 2) : Real.sqrt (q v) ≤ rho := by
    simpa only [Real.sqrt_sq hrho] using Real.sqrt_le_sqrt hv
  have hball (z : Vec m) : q (T z - c) ≤ rho ^ 2 := by
    have hs : (a z) ^ 2 = q (z - c) := Real.sq_sqrt (hn _)
    by_cases hz : a z ≤ rho
    · change q ((if a z ≤ rho then z else c + (rho / a z) • (z - c)) - c) ≤ rho ^ 2
      rw [if_pos hz, ← hs]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) hrho).2 hz
    · have hpos : 0 < a z := lt_of_le_of_lt hrho (lt_of_not_ge hz)
      have he : T z - c = (rho / a z) • (z - c) := by
        simp only [T, if_neg hz]
        abel
      rw [he, hquad, ← hs]
      have hh : (rho / a z) * a z = rho := by field_simp
      rw [← mul_pow, hh]
  refine ⟨T, hT, ?_⟩
  intro t ht z
  have hl (v : Vec m) : Efficiency41.loss W v t = ENNReal.ofReal (q (v - t)) := by
    rfl
  rw [hl, hl]
  have hdiff (v : Vec m) : v - t = (v - c) - (t - c) := by abel
  constructor
  · apply ENNReal.ofReal_le_ofReal
    by_cases hz : a z ≤ rho
    · simp only [T, if_pos hz]
      exact le_rfl
    · let x : Vec m := z - c
      let y : Vec m := t - c
      let k : ℝ := rho / a z
      have hpos : 0 < a z := lt_of_le_of_lt hrho (lt_of_not_ge hz)
      have hs : (a z) ^ 2 = q x := Real.sq_sqrt (hn _)
      have hk : k ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using (lt_of_not_ge hz).le)
      have hkq : k * q x = a z * rho := by
        rw [← hs]
        dsimp only [k]
        field_simp
        <;> ring
      have hb : b x y ≤ k * q x := calc
        b x y ≤ |b x y| := le_abs_self _
        _ ≤ Real.sqrt (q x) * Real.sqrt (q y) := habs x y
        _ ≤ a z * rho := mul_le_mul_of_nonneg_left (hrad y ht) hpos.le
        _ = k * q x := hkq.symm
      have he : T z - c = k • x := by
        simp only [T, if_neg hz, k, x]
        abel
      rw [hdiff (T z), hdiff z, he]
      change q (k • x - y) ≤ q (x - y)
      rw [hexpand (k • x) y, hexpand x y, hquad, hsmul]
      have hgap : 0 ≤ (1 - k) * ((1 - k) * q x + 2 * (k * q x - b x y)) :=
        mul_nonneg (sub_nonneg.mpr hk) (add_nonneg (mul_nonneg (sub_nonneg.mpr hk) (hn x))
          (mul_nonneg (by norm_num) (sub_nonneg.mpr hb)))
      nlinarith only [hgap]
  · apply ENNReal.ofReal_le_ofReal
    rw [hdiff, hexpand]
    have hprod : Real.sqrt (q (T z - c)) * Real.sqrt (q (t - c)) ≤ rho * rho :=
      mul_le_mul (hrad _ (hball z)) (hrad _ ht) (Real.sqrt_nonneg _) hrho
    have hb := habs (T z - c) (t - c)
    have hb' := neg_abs_le (b (T z - c) (t - c))
    nlinarith only [hball z, ht, hprod, hb, hb']
  /- @proof-region region.target-node.session.a3f24c15fef0788a end -/

end Statlib.Imported

