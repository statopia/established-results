import Lean
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.Vocabulary
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.Base
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.ProvedNodes.Node_1236660412_5015f780_07497a46

namespace PaperProofTasks.job_paper_1f269690e11e4a14bac65dd77123e07b
open scoped BigOperators
open Classical Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_1f269690e11e4a14bac65dd77123e07b.Statlib.Imported

open scoped BigOperators
open Classical Finset
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1964443313_c92ee21b : ∀ (p q : ℕ) (W : Matrix (Fin p) (Fin q) ℝ) (J : Finset (Fin q)) (c : ℝ)
    (hc_nonneg : 0 ≤ c) (hc_sq : 2 * c * c ≤ 1)
    (o : Fin p) (S : Finset (Fin q)) (hS_sub : S ⊆ J) (hS_card : S.card ≤ 2)
    (a : Fin q → ℝ) (ha_bound : ∀ j ∈ S, |a j| ≤ c)
    (oj : Fin q → Fin p)
    (hoj_ne : ∀ j ∈ J \ S, oj j ≠ o)
    (hoj_inj : ∀ j1 ∈ J \ S, ∀ j2 ∈ J \ S, oj j1 = oj j2 → j1 = j2)
    (hcolS : ∀ j ∈ S, W o j = a j ∧ ∀ i : Fin p, i ≠ o → W i j = 0)
    (hcolJ : ∀ j ∈ J \ S, W (oj j) j = 1 ∧ ∀ i : Fin p, i ≠ oj j → W i j = 0),
    (∀ y : EuclideanSpace ℝ {j // j ∈ J},
        ‖(LinearMap.toContinuousLinearMap (subMat W Finset.univ J).toEuclideanLin) y‖ ≤ ‖y‖) ∧
      ‖LinearMap.toContinuousLinearMap (subMat W Finset.univ J).toEuclideanLin‖ ≤ 1 ∧
      subOpNorm W Finset.univ J ≤ 1 := by
  /- @proof-region region.target-node.session.81e920111da1fc25 begin -/
  intro p q W J c hc_nonneg hc_sq o S hS_sub hS_card a ha_bound oj hoj_ne hoj_inj hcolS hcolJ
  have hle : ∀ y : EuclideanSpace ℝ {j // j ∈ J},
      ‖(LinearMap.toContinuousLinearMap (subMat W Finset.univ J).toEuclideanLin) y‖ ≤ ‖y‖ := by
    intro y
    have hkey :
        ‖(LinearMap.toContinuousLinearMap (subMat W Finset.univ J).toEuclideanLin) y‖ ^ 2
          = (∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ S then a (j : Fin q) * y.ofLp j else 0)) ^ 2
            + ∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ J \ S then (y.ofLp j) ^ 2 else 0) :=
        statopia_math_node_1236660412_5015f780 p q W J o S hS_sub a oj hoj_ne hoj_inj hcolS hcolJ y
    have hbound :
        (∑ j : {j // j ∈ J},
            (if (j : Fin q) ∈ S then a (j : Fin q) * y.ofLp j else 0)) ^ 2
          ≤ ∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ S then (y.ofLp j) ^ 2 else 0) := by
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {j // j ∈ J})
        (fun j => if (j : Fin q) ∈ S then a (j : Fin q) else 0)
        (fun j => if (j : Fin q) ∈ S then y.ofLp j else 0)
      have hfg : (∑ j : {j // j ∈ J},
            ((if (j : Fin q) ∈ S then a (j : Fin q) else 0) *
             (if (j : Fin q) ∈ S then y.ofLp j else 0)))
          = ∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ S then a (j : Fin q) * y.ofLp j else 0) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        by_cases hP : (j : Fin q) ∈ S <;> simp [hP]
      have hff : (∑ j : {j // j ∈ J},
            ((if (j : Fin q) ∈ S then a (j : Fin q) else 0) ^ 2))
          = ∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ S then (a (j : Fin q)) ^ 2 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        by_cases hP : (j : Fin q) ∈ S <;> simp [hP]
      have hgg : (∑ j : {j // j ∈ J},
            ((if (j : Fin q) ∈ S then y.ofLp j else 0) ^ 2))
          = ∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ S then (y.ofLp j) ^ 2 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        by_cases hP : (j : Fin q) ∈ S <;> simp [hP]
      rw [hfg, hff, hgg] at hCS
      have hcard : (∑ j : {j // j ∈ J},
            (if (j : Fin q) ∈ S then (a (j : Fin q)) ^ 2 else 0)) ≤ 1 := by
        have h1 : (∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ S then (a (j : Fin q)) ^ 2 else 0))
            ≤ ∑ j : {j // j ∈ J}, (if (j : Fin q) ∈ S then c ^ 2 else 0) := by
          gcongr with j
          by_cases hP : (j : Fin q) ∈ S
          · simp only [if_pos hP]
            have habs := abs_le.mp (ha_bound (j : Fin q) hP)
            nlinarith [habs.1, habs.2, hc_nonneg]
          · simp [hP]
        have h2 : (∑ j : {j // j ∈ J}, (if (j : Fin q) ∈ S then c ^ 2 else 0))
            = c ^ 2 * (∑ j : {j // j ∈ J}, (if (j : Fin q) ∈ S then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j _
          by_cases hP : (j : Fin q) ∈ S <;> simp [hP]
        have h3 : (∑ j : {j // j ∈ J}, (if (j : Fin q) ∈ S then (1 : ℝ) else 0))
            = ((Finset.univ.filter (fun j : {j // j ∈ J} => (j : Fin q) ∈ S)).card : ℝ) := by
          rw [Finset.sum_boole]
        have hcardle :
            ((Finset.univ.filter (fun j : {j // j ∈ J} => (j : Fin q) ∈ S)).card : ℝ) ≤ 2 := by
          have he :
              (Finset.univ.filter (fun j : {j // j ∈ J} => (j : Fin q) ∈ S)).image Subtype.val
                = S := by
            refine Finset.ext ?_
            intro x
            constructor
            · intro hx
              obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
              rw [← hjx]
              exact (Finset.mem_filter.mp hj).2
            · intro hx
              exact Finset.mem_image.mpr
                ⟨⟨x, hS_sub hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
          have hc :
              (Finset.univ.filter (fun j : {j // j ∈ J} => (j : Fin q) ∈ S)).card = S.card := by
            have hci := Finset.card_image_of_injective
              (Finset.univ.filter (fun j : {j // j ∈ J} => (j : Fin q) ∈ S))
              (fun a b h => Subtype.ext h)
            rw [he] at hci
            exact hci.symm
          rw [hc]
          exact_mod_cast hS_card
        have hupper : (∑ j : {j // j ∈ J}, (if (j : Fin q) ∈ S then c ^ 2 else 0)) ≤ 1 := by
          rw [h2, h3]
          have hstep :
              c ^ 2 * ((Finset.univ.filter (fun j : {j // j ∈ J} => (j : Fin q) ∈ S)).card : ℝ)
                ≤ c ^ 2 * 2 := mul_le_mul_of_nonneg_left hcardle (sq_nonneg c)
          nlinarith [hstep, hc_sq]
        linarith [h1, hupper]
      have hY : 0 ≤ ∑ j : {j // j ∈ J}, (if (j : Fin q) ∈ S then (y.ofLp j) ^ 2 else 0) := by
        positivity
      have hXY := mul_le_mul_of_nonneg_right hcard hY
      linarith [hCS, hXY]
    have hsplit :
        (∑ j : {j // j ∈ J}, (if (j : Fin q) ∈ S then (y.ofLp j) ^ 2 else 0))
          + ∑ j : {j // j ∈ J}, (if (j : Fin q) ∈ J \ S then (y.ofLp j) ^ 2 else 0)
          = ∑ j : {j // j ∈ J}, (y.ofLp j) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases h1 : (j : Fin q) ∈ S
      · rw [if_pos h1, if_neg (by simp [Finset.mem_sdiff, h1]), add_zero]
      · rw [if_neg h1, if_pos (Finset.mem_sdiff.mpr ⟨j.2, h1⟩), zero_add]
    have hy : ‖y‖ ^ 2 = ∑ j : {j // j ∈ J}, (y.ofLp j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Real.norm_eq_abs, sq_abs]
    have hsq :
        ‖(LinearMap.toContinuousLinearMap (subMat W Finset.univ J).toEuclideanLin) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [hy, hkey]
      calc (∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ S then a (j : Fin q) * y.ofLp j else 0)) ^ 2
            + ∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ J \ S then (y.ofLp j) ^ 2 else 0)
          ≤ (∑ j : {j // j ∈ J}, (if (j : Fin q) ∈ S then (y.ofLp j) ^ 2 else 0))
            + ∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ J \ S then (y.ofLp j) ^ 2 else 0) := by
              linarith [hbound]
        _ = ∑ j : {j // j ∈ J}, (y.ofLp j) ^ 2 := hsplit
    have h1 : ‖(LinearMap.toContinuousLinearMap (subMat W Finset.univ J).toEuclideanLin) y‖
        = Real.sqrt (‖(LinearMap.toContinuousLinearMap (subMat W Finset.univ J).toEuclideanLin) y‖ ^ 2) := by
      rw [Real.sqrt_sq (norm_nonneg _)]
    have h2 : ‖y‖ = Real.sqrt (‖y‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg _)]
    rw [h1, h2]
    exact Real.sqrt_le_sqrt hsq
  have hTnorm : ‖(LinearMap.toContinuousLinearMap (subMat W Finset.univ J).toEuclideanLin)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro y
    simpa using hle y
  refine ⟨hle, hTnorm, ?_⟩
  unfold subOpNorm
  refine NNReal.coe_le_coe.mpr ?_
  simpa using hTnorm
  /- @proof-region region.target-node.session.81e920111da1fc25 end -/

end Statlib.Imported

