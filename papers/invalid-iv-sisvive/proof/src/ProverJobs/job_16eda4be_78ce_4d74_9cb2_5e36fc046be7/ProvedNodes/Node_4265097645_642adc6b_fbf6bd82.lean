import Lean
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Vocabulary
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Base
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.ProvedNodes.Node_1675110150_78327e92_9e4b67f9

namespace PaperProofTasks.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

set_option autoImplicit false in
theorem sparse_projected_error_transfer_642adc6b : ∀ (n L s : ℕ) (hsPos : 1 ≤ s) (hsLe : s ≤ L)
    (B : Matrix (Fin n) (Fin L) ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hUpper : ∀ x : Fin L → ℝ, (sisVIVESupport x).card ≤ 2 * s →
      sisVIVESqNorm (B.mulVec x) ≤ b * sisVIVESqNorm x)
    (u v : Fin L → ℝ)
    (hDisjoint : Disjoint (sisVIVESupport u) (sisVIVESupport v))
    (huSparse : (sisVIVESupport u).card ≤ s)
    (hvInf : (s : ℝ) * ‖v‖ ≤ sisVIVEL1 u)
    (hvOne : sisVIVEL1 v ≤ 2 * sisVIVEL1 u),
    sisVIVEL2 (B.mulVec (u + v)) ≤ Real.sqrt (5 * b) * sisVIVEL2 u := by
  /- @proof-region region.target-node.session.0e07fe77a7a874eb begin -/
  classical
  intro n L s hsPos hsLe B b hb hUpper u v hDisjoint huSparse hvInf hvOne
  have hs : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hL : 0 < L := by omega
  obtain ⟨N, w, a, _, hw, hwSum, hv, ha⟩ :=
    statopia_math_node_1675110150_78327e92 L s hL hsPos hsLe v
  have hmem {x : Fin L → ℝ} {j : Fin L} :
      j ∈ sisVIVESupport x ↔ x j ≠ 0 := by
    simp [sisVIVESupport]
  have huOne : 0 ≤ sisVIVEL1 u := by
    unfold sisVIVEL1
    exact Finset.sum_nonneg fun j _ => abs_nonneg (u j)
  have hCS : sisVIVEL1 u ^ 2 ≤ (s : ℝ) * sisVIVESqNorm u := by
    have hs1 : (∑ j ∈ sisVIVESupport u, |u j|) = sisVIVEL1 u := by
      unfold sisVIVEL1
      apply Fintype.sum_subset
      intro j hj
      apply hmem.mpr
      intro hz
      simp [hz] at hj
    have hs2 : (∑ j ∈ sisVIVESupport u, (u j) ^ 2) = sisVIVESqNorm u := by
      unfold sisVIVESqNorm
      apply Fintype.sum_subset
      intro j hj
      apply hmem.mpr
      intro hz
      simp [hz] at hj
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (sisVIVESupport u)
      (fun _ => (1 : ℝ)) (fun j => |u j|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      sq_abs, hs1, hs2] at hc
    have hsCast : ((sisVIVESupport u).card : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast huSparse
    exact hc.trans (mul_le_mul_of_nonneg_right hsCast (by
      unfold sisVIVESqNorm
      exact Finset.sum_nonneg fun j _ => sq_nonneg (u j)))
  have hAtom (i : Fin N) :
      sisVIVEL2 (B.mulVec (u + a i)) ≤ Real.sqrt (5 * b) * sisVIVEL2 u := by
    obtain ⟨haCard, haSub, haOne, haInf⟩ := ha i
    have hcoord (j : Fin L) : |a i j| ≤ 2 * sisVIVEL1 u / (s : ℝ) := by
      have hj : |a i j| ≤ ‖a i‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (a i) j
      apply hj.trans (haInf.trans (max_le _ _))
      · apply (le_div_iff₀ hs).2
        calc
          ‖v‖ * (s : ℝ) = (s : ℝ) * ‖v‖ := mul_comm _ _
          _ ≤ sisVIVEL1 u := hvInf
          _ ≤ 2 * sisVIVEL1 u := by linarith
      · exact div_le_div_of_nonneg_right hvOne hs.le
    have hTail : sisVIVESqNorm (a i) ≤ 4 * sisVIVESqNorm u := by
      calc
        sisVIVESqNorm (a i) ≤ ∑ j : Fin L, (2 * sisVIVEL1 u / (s : ℝ)) * |a i j| := by
          unfold sisVIVESqNorm
          apply Finset.sum_le_sum
          intro j _
          rw [← sq_abs, pow_two]
          exact mul_le_mul_of_nonneg_right (hcoord j) (abs_nonneg _)
        _ = (2 * sisVIVEL1 u / (s : ℝ)) * sisVIVEL1 (a i) := by
          exact (Finset.mul_sum Finset.univ (fun j => |a i j|) _).symm
        _ ≤ (2 * sisVIVEL1 u / (s : ℝ)) * (2 * sisVIVEL1 u) := by
          rw [haOne]
          exact mul_le_mul_of_nonneg_left hvOne (div_nonneg (by positivity) hs.le)
        _ ≤ 4 * sisVIVESqNorm u := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hs]
          linarith only [hCS, show (2 * sisVIVEL1 u) * (2 * sisVIVEL1 u) =
            4 * sisVIVEL1 u ^ 2 by ring, show 4 * sisVIVESqNorm u * (s : ℝ) =
            4 * ((s : ℝ) * sisVIVESqNorm u) by ring]
    have hCard : (sisVIVESupport (u + a i)).card ≤ 2 * s := by
      have hSub : sisVIVESupport (u + a i) ⊆ sisVIVESupport u ∪ sisVIVESupport (a i) := by
        intro j hj
        by_contra h
        have hnotU : j ∉ sisVIVESupport u := fun h' => h (Finset.mem_union.mpr (Or.inl h'))
        have hnotA : j ∉ sisVIVESupport (a i) := fun h' => h (Finset.mem_union.mpr (Or.inr h'))
        have hzU : u j = 0 := by simpa [hmem] using hnotU
        have hzA : a i j = 0 := by simpa [hmem] using hnotA
        exact hmem.mp hj (by change u j + a i j = 0; simp [hzU, hzA])
      calc
        _ ≤ (sisVIVESupport u ∪ sisVIVESupport (a i)).card := Finset.card_le_card hSub
        _ ≤ (sisVIVESupport u).card + (sisVIVESupport (a i)).card := Finset.card_union_le _ _
        _ ≤ 2 * s := by omega
    have hAdd : sisVIVESqNorm (u + a i) = sisVIVESqNorm u + sisVIVESqNorm (a i) := by
      unfold sisVIVESqNorm
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change (u j + a i j) ^ 2 = (u j) ^ 2 + (a i j) ^ 2
      by_cases hz : u j = 0
      · simp [hz]
      · have hn : j ∉ sisVIVESupport (a i) :=
          fun hj => Finset.disjoint_left.mp hDisjoint (hmem.mpr hz) (haSub hj)
        have hzA : a i j = 0 := by simpa [hmem] using hn
        simp [hzA]
    have hSq : sisVIVESqNorm (B.mulVec (u + a i)) ≤ (5 * b) * sisVIVESqNorm u := by
      calc
        _ ≤ b * sisVIVESqNorm (u + a i) := hUpper _ hCard
        _ ≤ b * (5 * sisVIVESqNorm u) := by
          apply mul_le_mul_of_nonneg_left _ hb
          rw [hAdd]
          linarith only [hTail]
        _ = (5 * b) * sisVIVESqNorm u := by ring
    unfold sisVIVEL2
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 5 * b)]
    exact Real.sqrt_le_sqrt hSq
  let E := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hE (x : Fin n → ℝ) : ‖E x‖ = sisVIVEL2 x := by
    change ‖(E x : EuclideanSpace ℝ (Fin n))‖ = sisVIVEL2 x
    rw [EuclideanSpace.norm_eq]
    unfold sisVIVEL2 sisVIVESqNorm
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change ‖x j‖ ^ 2 = (x j) ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  have hCombo : u + v = ∑ i : Fin N, w i • (u + a i) := by
    calc
      u + v = (∑ i : Fin N, w i • u) + ∑ i : Fin N, w i • a i := by
        rw [← Finset.sum_smul, hwSum, one_smul, ← hv]
      _ = _ := by simp only [smul_add, Finset.sum_add_distrib]
  let T := E.toLinearMap.comp B.mulVecLin
  have hT (x : Fin L → ℝ) : ‖T x‖ = sisVIVEL2 (B.mulVec x) := hE (B.mulVec x)
  calc
    sisVIVEL2 (B.mulVec (u + v)) = ‖T (u + v)‖ := (hT _).symm
    _ = ‖∑ i : Fin N, w i • T (u + a i)‖ := by
      rw [hCombo, map_sum]
      simp only [LinearMap.map_smul]
    _ ≤ ∑ i : Fin N, ‖w i • T (u + a i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, w i * (Real.sqrt (5 * b) * sisVIVEL2 u) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i), hT]
      exact mul_le_mul_of_nonneg_left (hAtom i) (hw i)
    _ = Real.sqrt (5 * b) * sisVIVEL2 u := by
      rw [← Finset.sum_mul, hwSum, one_mul]
  /- @proof-region region.target-node.session.0e07fe77a7a874eb end -/

end Statlib.Imported

