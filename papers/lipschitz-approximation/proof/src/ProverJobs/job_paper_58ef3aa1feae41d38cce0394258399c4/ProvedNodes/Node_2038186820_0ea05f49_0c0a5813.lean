import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3177955072_dae58be7_b84405d4

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2038186820_0ea05f49 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f)
    (v : Fin d → ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_le_one : p ≤ 1)
    (hvlt : (∑ j : Fin d, v j) < holderOrder s)
    (k : Fin d) (u : ℝ) (hu : |u| ≤ 1)
    (z z' : Fin d → ℝ) (hz : z ∈ unitCube d) (hz' : z' ∈ unitCube d)
    (hzz' : z' = (fun j : Fin d => if j = k then z j + u else z j)),
    |partialDeriv v f z' - partialDeriv v f z| ≤ |u| ^ p := by
  /- @proof-region region.target-node.session.09672faadc9f4e3a begin -/
  intro d hd s hs f hf v p hp_pos hp_le_one hvlt k u hu z z' hz hz' hzz'
  set e : Fin d → ℕ := fun j => if k = j then 1 else 0 with he
  have hord : (∑ j : Fin d, v j) + 1 ≤ holderOrder s := Nat.succ_le_of_lt hvlt
  have hsum_le : (∑ j : Fin d, (v + e) j) ≤ holderOrder s := by
    have h1 : (∑ j : Fin d, (v + e) j) = (∑ j : Fin d, v j) + 1 := by
      have hsplit : (∑ j : Fin d, (v + e) j) = (∑ j : Fin d, v j) + ∑ j : Fin d, e j := by
        simp only [Pi.add_apply, Finset.sum_add_distrib]
      have he1 : (∑ j : Fin d, e j) = 1 := by
        simp [he]
      rw [hsplit, he1]
    rw [h1]
    exact hord
  have hderiv_bound : ∀ x ∈ unitCube d, |coordDerivWithin k (partialDeriv v f) x| ≤ 1 := by
    intro x hx
    have hcomm : coordDerivWithin k (partialDeriv v f) x = partialDeriv (v + e) f x := by
      have hve : (v + fun j : Fin d => if j = k then (1 : ℕ) else 0) = v + e := by
        funext j
        have hej : e j = if j = k then (1 : ℕ) else 0 := by
          rw [he]
          show (if k = j then (1 : ℕ) else 0) = if j = k then (1 : ℕ) else 0
          by_cases h : j = k
          · subst h
            simp
          · have h' : k ≠ j := fun hk => h hk.symm
            rw [if_neg h', if_neg h]
        simp only [Pi.add_apply, hej]
      have hbase : coordDerivWithin k (partialDeriv v f) x
          = partialDeriv (v + fun j : Fin d => if j = k then (1 : ℕ) else 0) f x :=
        statopia_math_node_3177955072_dae58be7 d (holderOrder s) f v hf.1 hvlt k x hx
      rw [hbase, hve]
    have hsup := hf.2.1 (v + e) hsum_le
    have hle : ENNReal.ofReal |partialDeriv (v + e) f x| ≤ 1 := by
      refine le_trans ?_ hsup
      exact le_iSup (fun y : ↥(unitCube d) => ENNReal.ofReal |partialDeriv (v + e) f y|) ⟨x, hx⟩
    rw [hcomm]
    exact (ENNReal.ofReal_le_one).1 hle
  have hstep : |partialDeriv v f z' - partialDeriv v f z| ≤ |u| := by
    have hMapsTo : Set.MapsTo (fun t : ℝ => z + t • (z' - z)) (Set.Icc (0 : ℝ) 1) (unitCube d) := by
      intro t ht
      show z + t • (z' - z) ∈ unitCube d
      simp only [unitCube, Set.mem_setOf_eq]
      intro j
      have hzj : z j ∈ Set.Icc (0 : ℝ) 1 := hz j
      have hzj' : z' j ∈ Set.Icc (0 : ℝ) 1 := hz' j
      have hz'j : z' j = if j = k then z j + u else z j := by simp only [hzz']
      have hdiff : (z' - z) j = if j = k then u else 0 := by
        rw [Pi.sub_apply, hz'j]
        by_cases hjk : j = k
        · simp only [hjk, if_true]
          ring
        · simp only [hjk, if_false]
          ring
      have hcoord : (z + t • (z' - z)) j = z j + t * (if j = k then u else 0) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdiff]
      rw [hcoord]
      by_cases hjk : j = k
      · have hz'eq : z' j = z j + u := by simpa [hjk] using hz'j
        rw [if_pos hjk]
        constructor <;> nlinarith [hzj.1, hzj.2, hzj'.1, hzj'.2, ht.1, ht.2, hz'eq]
      · rw [if_neg hjk, mul_zero, add_zero]
        exact hzj
    have hline : ∀ s : ℝ,
        HasDerivWithinAt (fun t : ℝ => z + t • (z' - z)) (z' - z) (Set.Icc (0 : ℝ) 1) s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => z + t • (z' - z)) ((1 : ℝ) • (z' - z)) s :=
        ((hasDerivAt_id s).smul_const (z' - z)).const_add z
      simpa using h1.hasDerivWithinAt
    have hval : ∀ s : ℝ,
        fderivWithin ℝ (partialDeriv v f) (unitCube d) (z + s • (z' - z)) (z' - z)
          = u * coordDerivWithin k (partialDeriv v f) (z + s • (z' - z)) := by
      intro s
      have hz'z : z' - z = u • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
        funext j
        have hz'j : z' j = if j = k then z j + u else z j := by simp only [hzz']
        by_cases hjk : j = k
        · subst hjk
          rw [Pi.sub_apply, hz'j, if_pos rfl, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          ring
        · rw [Pi.sub_apply, hz'j, if_neg hjk, Pi.smul_apply, Pi.single_eq_of_ne hjk, smul_eq_mul,
              mul_zero]
          ring
      rw [hz'z, ContinuousLinearMap.map_smul, smul_eq_mul]
      rfl
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => partialDeriv v f (z + t • (z' - z)))
      (f' := fun t : ℝ => u * coordDerivWithin k (partialDeriv v f) (z + t • (z' - z)))
      (s := Set.Icc (0 : ℝ) 1) (x := (0 : ℝ)) (y := (1 : ℝ)) (C := |u|)
      (by
        intro t ht
        show HasDerivWithinAt (fun s : ℝ => partialDeriv v f (z + s • (z' - z)))
          (u * coordDerivWithin k (partialDeriv v f) (z + t • (z' - z))) (Set.Icc (0 : ℝ) 1) t
        have hgz : HasFDerivWithinAt (partialDeriv v f)
            (fderivWithin ℝ (partialDeriv v f) (unitCube d) (z + t • (z' - z)))
            (unitCube d) (z + t • (z' - z)) :=
          ((hf.1 v hvlt) (z + t • (z' - z)) (hMapsTo ht)).hasFDerivWithinAt
        have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt t hgz (hline t) hMapsTo
        rw [← hval t]
        exact hcomp)
      (by
        intro t ht
        have hb := hderiv_bound (z + t • (z' - z)) (hMapsTo ht)
        rw [Real.norm_eq_abs, abs_mul]
        calc |u| * |coordDerivWithin k (partialDeriv v f) (z + t • (z' - z))| ≤ |u| * 1 :=
              mul_le_mul_of_nonneg_left hb (abs_nonneg u)
          _ = |u| := by rw [mul_one])
      (convex_Icc (0 : ℝ) 1)
      (Set.mem_Icc.mpr ⟨le_refl (0 : ℝ), zero_le_one⟩)
      (Set.mem_Icc.mpr ⟨zero_le_one, le_refl (1 : ℝ)⟩)
    have hone : z + (1 : ℝ) • (z' - z) = z' := by
      rw [one_smul]
      abel
    have hzero : z + (0 : ℝ) • (z' - z) = z := by
      rw [zero_smul, add_zero]
    have hmvt' : ‖partialDeriv v f (z + (1 : ℝ) • (z' - z)) -
        partialDeriv v f (z + (0 : ℝ) • (z' - z))‖ ≤ |u| * ‖(1 : ℝ) - 0‖ := hmvt
    rw [hone, hzero] at hmvt'
    have hnorm : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
    rw [hnorm, mul_one] at hmvt'
    simpa using hmvt'
  have hpow : |u| ≤ |u| ^ p := by
    rcases eq_or_lt_of_le (abs_nonneg u) with h0 | hpos
    · rw [← h0, Real.zero_rpow hp_pos.ne']
    · have h := Real.rpow_le_rpow_of_exponent_ge hpos hu hp_le_one
      rwa [Real.rpow_one] at h
  exact le_trans hstep hpow
  /- @proof-region region.target-node.session.09672faadc9f4e3a end -/

end
end Statlib.Imported

