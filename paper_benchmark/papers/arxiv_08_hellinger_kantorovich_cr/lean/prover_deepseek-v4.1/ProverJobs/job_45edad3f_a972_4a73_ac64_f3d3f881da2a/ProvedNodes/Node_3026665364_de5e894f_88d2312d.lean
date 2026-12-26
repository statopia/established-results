import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1909985305_fb1634e0_17234d67
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_896862454_e06cbc7a_a13a0feb

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem bernstein_derivative_error_estimate_de5e894f : ∀ (d m : ℕ) (hd : 1 ≤ d) (hm : 2 ≤ m)
    (g : DataSpace d → ℝ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (H : ℝ) (hH : 0 ≤ H)
    (hsecond : ∀ x : DataSpace d,
      (∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1) →
      ∀ c b : Fin d,
        |pderiv (fun y => pderiv g y c) x b| ≤ H)
    (a : Fin d) (t : DataSpace d)
    (ht : ∀ i : Fin d, 0 ≤ t i ∧ t i ≤ 1),
    let beta : ℕ → ℕ → ℝ → ℝ :=
      fun r j u => if j ≤ r then (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) else 0
    let D : ℝ := (m : ℝ) * ∑ r : Fin d → Fin (m + 1),
      if (r a).val < m then
        (g (fun i => ((r i).val : ℝ) / (m : ℝ) +
            (if i = a then (1 : ℝ) / (m : ℝ) else 0)) -
         g (fun i => ((r i).val : ℝ) / (m : ℝ))) *
        beta (m - 1) (r a).val (t a) *
        ∏ i : Fin d, if i = a then (1 : ℝ) else beta m (r i).val (t i)
      else 0
    |D - pderiv g t a| ≤ H / (m : ℝ) + H * (d : ℝ) / Real.sqrt (m : ℝ) := by
  /- @proof-region region.target-node.session.af09f85e782cc6eb begin -/
  intro d m hd hm g hg H hH hsecond a t ht
  dsimp only
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (show 0 < m by omega)
  let beta : ℕ → ℕ → ℝ → ℝ :=
    fun r j u => if j ≤ r then (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) else 0
  let w : (Fin d → Fin (m + 1)) → ℝ := fun r =>
    if (r a).val < m then
      beta (m - 1) (r a).val (t a) *
        ∏ i ∈ Finset.univ.erase a, beta m (r i).val (t i)
    else 0
  have hber := bernstein_weighted_coordinate_deviation_e06cbc7a d m hd hm a t ht
  dsimp only at hber
  rcases hber with ⟨hw_nonneg_raw, hw_sum_raw, hw_coord_raw⟩
  have hw_nonneg : ∀ r : Fin d → Fin (m + 1), 0 ≤ w r := by
    intro r
    simpa only [w, beta] using hw_nonneg_raw r
  have hw_sum : (∑ r : Fin d → Fin (m + 1), w r) = 1 := by
    simpa only [w, beta] using hw_sum_raw
  have hw_coord : ∀ i : Fin d,
      (∑ r : Fin d → Fin (m + 1),
        w r * |((r i).val : ℝ) / (m : ℝ) - t i|) ≤ 1 / Real.sqrt (m : ℝ) := by
    intro i
    simpa only [w, beta] using hw_coord_raw i
  have hsecond' : ∀ z : DataSpace d,
      (∀ i : Fin d, z i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ i j : Fin d,
        |pderiv (fun y : DataSpace d => pderiv g y j) z i| ≤ H := by
    intro z hz i j
    exact hsecond z (fun k => ⟨(hz k).1, (hz k).2⟩) j i
  have ht' : ∀ i : Fin d, t i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i => ⟨(ht i).1, (ht i).2⟩
  have hpt : ∀ (r : Fin d → Fin (m + 1)), (r a).val < m →
      |(m : ℝ) *
          (g (fun i => ((r i).val : ℝ) / (m : ℝ) +
              (if i = a then (1 : ℝ) / (m : ℝ) else 0)) -
           g (fun i => ((r i).val : ℝ) / (m : ℝ))) -
        pderiv g t a| ≤
      H / (m : ℝ) + H * ∑ i : Fin d, |((r i).val : ℝ) / (m : ℝ) - t i| := by
    intro r hra
    have hrm : ∀ i : Fin d, (r i).val ≤ m := by
      intro i
      have := (r i).isLt
      omega
    have happ := grid_pointwise_finite_difference_derivative_fb1634e0
      d m hd hm g hg H hH hsecond' a t ht' (fun i => (r i).val) hrm hra
    dsimp only at happ
    have hx :
        (fun i : Fin d => ((r i).val : ℝ) / (m : ℝ)) +
            (1 / (m : ℝ)) • (Pi.single a (1 : ℝ) : DataSpace d) =
          (fun i : Fin d => ((r i).val : ℝ) / (m : ℝ) +
            (if i = a then (1 : ℝ) / (m : ℝ) else 0)) := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
    rw [hx] at happ
    simpa only [div_eq_mul_inv] using happ
  let F : (Fin d → Fin (m + 1)) → ℝ := fun r =>
    (m : ℝ) *
        (g (fun i => ((r i).val : ℝ) / (m : ℝ) +
            (if i = a then (1 : ℝ) / (m : ℝ) else 0)) -
         g (fun i => ((r i).val : ℝ) / (m : ℝ))) -
      pderiv g t a
  have hF_bound : ∀ r : Fin d → Fin (m + 1), (r a).val < m →
      |F r| ≤ H / (m : ℝ) +
        H * ∑ i : Fin d, |((r i).val : ℝ) / (m : ℝ) - t i| := by
    intro r hra
    exact hpt r hra
  have hprod : ∀ r : Fin d → Fin (m + 1),
      (∏ i : Fin d, if i = a then (1 : ℝ) else beta m (r i).val (t i)) =
        ∏ i ∈ Finset.univ.erase a, beta m (r i).val (t i) := by
    intro r
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin d => if i = a then (1 : ℝ) else beta m (r i).val (t i))
      (Finset.mem_univ a)]
    simp only [if_true, one_mul]
    apply Finset.prod_congr rfl
    intro x hx
    have hxne : x ≠ a := (Finset.mem_erase.mp hx).1
    simp only [hxne, if_false]
  have hD_error :
      ((m : ℝ) * ∑ r : Fin d → Fin (m + 1),
        if (r a).val < m then
          (g (fun i => ((r i).val : ℝ) / (m : ℝ) +
              (if i = a then (1 : ℝ) / (m : ℝ) else 0)) -
           g (fun i => ((r i).val : ℝ) / (m : ℝ))) *
          beta (m - 1) (r a).val (t a) *
          ∏ i : Fin d, if i = a then (1 : ℝ) else beta m (r i).val (t i)
        else 0) - pderiv g t a =
        ∑ r : Fin d → Fin (m + 1), w r * F r := by
    have h1 :
        ((m : ℝ) * ∑ r : Fin d → Fin (m + 1),
          if (r a).val < m then
            (g (fun i => ((r i).val : ℝ) / (m : ℝ) +
                (if i = a then (1 : ℝ) / (m : ℝ) else 0)) -
             g (fun i => ((r i).val : ℝ) / (m : ℝ))) *
            beta (m - 1) (r a).val (t a) *
            ∏ i : Fin d, if i = a then (1 : ℝ) else beta m (r i).val (t i)
          else 0) =
          ∑ r : Fin d → Fin (m + 1),
            w r * ((m : ℝ) *
              (g (fun i => ((r i).val : ℝ) / (m : ℝ) +
                  (if i = a then (1 : ℝ) / (m : ℝ) else 0)) -
               g (fun i => ((r i).val : ℝ) / (m : ℝ)))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hc : (r a).val < m
      · simp only [hc, if_true]
        rw [hprod r]
        simp only [w, hc, if_true]
        ring
      · simp [w, hc]
    have hp : pderiv g t a =
        ∑ r : Fin d → Fin (m + 1), w r * pderiv g t a := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    rw [h1, hp, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    simp only [F]
    ring
  have hterm_le : ∀ r ∈ (Finset.univ : Finset (Fin d → Fin (m + 1))),
      |w r * F r| ≤
        w r * (H / (m : ℝ) +
          H * ∑ i : Fin d, |((r i).val : ℝ) / (m : ℝ) - t i|) := by
    intro r _
    by_cases hc : (r a).val < m
    · rw [abs_mul, abs_of_nonneg (hw_nonneg r)]
      exact mul_le_mul_of_nonneg_left (hF_bound r hc) (hw_nonneg r)
    · have hw0 : w r = 0 := by simp [w, hc]
      simp [hw0]
  have hsplit :
      (∑ r : Fin d → Fin (m + 1),
        w r * (H / (m : ℝ) +
          H * ∑ i : Fin d, |((r i).val : ℝ) / (m : ℝ) - t i|)) =
      (H / (m : ℝ)) * (∑ r : Fin d → Fin (m + 1), w r) +
        H * (∑ r : Fin d → Fin (m + 1),
          w r * ∑ i : Fin d, |((r i).val : ℝ) / (m : ℝ) - t i|) := by
    calc
      (∑ r : Fin d → Fin (m + 1),
        w r * (H / (m : ℝ) +
          H * ∑ i : Fin d, |((r i).val : ℝ) / (m : ℝ) - t i|)) =
          ∑ r : Fin d → Fin (m + 1),
            ((H / (m : ℝ)) * w r +
              H * (w r * ∑ i : Fin d, |((r i).val : ℝ) / (m : ℝ) - t i|)) := by
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = (∑ r : Fin d → Fin (m + 1), (H / (m : ℝ)) * w r) +
            ∑ r : Fin d → Fin (m + 1),
              H * (w r * ∑ i : Fin d, |((r i).val : ℝ) / (m : ℝ) - t i|) :=
        Finset.sum_add_distrib
      _ = (H / (m : ℝ)) * (∑ r : Fin d → Fin (m + 1), w r) +
            H * (∑ r : Fin d → Fin (m + 1),
              w r * ∑ i : Fin d, |((r i).val : ℝ) / (m : ℝ) - t i|) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hswap :
      (∑ r : Fin d → Fin (m + 1),
        w r * ∑ i : Fin d, |((r i).val : ℝ) / (m : ℝ) - t i|) =
      ∑ i : Fin d, ∑ r : Fin d → Fin (m + 1),
        w r * |((r i).val : ℝ) / (m : ℝ) - t i| := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hcoord_sum :
      (∑ i : Fin d, ∑ r : Fin d → Fin (m + 1),
        w r * |((r i).val : ℝ) / (m : ℝ) - t i|) ≤
      (d : ℝ) * (1 / Real.sqrt (m : ℝ)) := by
    calc
      (∑ i : Fin d, ∑ r : Fin d → Fin (m + 1),
        w r * |((r i).val : ℝ) / (m : ℝ) - t i|) ≤
          ∑ _i : Fin d, 1 / Real.sqrt (m : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact hw_coord i
      _ = (d : ℝ) * (1 / Real.sqrt (m : ℝ)) := by
        simp [Finset.sum_const]
  rw [hD_error]
  calc
    |∑ r : Fin d → Fin (m + 1), w r * F r| ≤
        ∑ r : Fin d → Fin (m + 1), |w r * F r| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin d → Fin (m + 1),
        w r * (H / (m : ℝ) +
          H * ∑ i : Fin d, |((r i).val : ℝ) / (m : ℝ) - t i|) :=
      Finset.sum_le_sum hterm_le
    _ = (H / (m : ℝ)) * (∑ r : Fin d → Fin (m + 1), w r) +
        H * (∑ r : Fin d → Fin (m + 1),
          w r * ∑ i : Fin d, |((r i).val : ℝ) / (m : ℝ) - t i|) := hsplit
    _ = H / (m : ℝ) +
        H * (∑ i : Fin d, ∑ r : Fin d → Fin (m + 1),
          w r * |((r i).val : ℝ) / (m : ℝ) - t i|) := by
      rw [hw_sum, hswap]
      ring
    _ ≤ H / (m : ℝ) + H * ((d : ℝ) * (1 / Real.sqrt (m : ℝ))) := by
      exact add_le_add (le_refl (H / (m : ℝ)))
        (mul_le_mul_of_nonneg_left hcoord_sum hH)
    _ = H / (m : ℝ) + H * (d : ℝ) / Real.sqrt (m : ℝ) := by ring
  /- @proof-region region.target-node.session.af09f85e782cc6eb end -/

end Statlib.Imported

