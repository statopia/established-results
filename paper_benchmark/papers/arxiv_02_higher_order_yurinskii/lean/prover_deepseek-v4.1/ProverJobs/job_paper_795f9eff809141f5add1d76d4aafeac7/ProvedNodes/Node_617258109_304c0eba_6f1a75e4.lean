import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base

namespace PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

set_option autoImplicit false in
theorem lp_norm_properties_304c0eba : ∀ (d : ℕ) (hd : 1 ≤ d) (p : ℝ≥0∞) (hp : 1 ≤ p),
    (∀ x : Fin d → ℝ, 0 ≤ lpNorm p x ∧ (lpNorm p x = 0 ↔ x = 0)) ∧
    (∀ (t : ℝ) (x : Fin d → ℝ), 0 ≤ t → lpNorm p (t • x) = t * lpNorm p x) ∧
    (∀ x : Fin d → ℝ, lpNorm p (-x) = lpNorm p x) ∧
    (∀ x y : Fin d → ℝ, lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y) ∧
    Continuous (fun x : Fin d → ℝ => lpNorm p x) ∧
    Measurable (fun x : Fin d → ℝ => lpNorm p x) := by
  /- @proof-region region.target-node.session.ff3d57432a94672f begin -/
  intro d hd p hp
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  by_cases hp_top : p = ⊤
  · subst p
    let M : (Fin d → ℝ) → ℝ := fun x =>
      Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty)
        (fun j => |x j|)
    have hM : ∀ x : Fin d → ℝ, lpNorm ⊤ x = M x := by
      intro x
      dsimp only [M]
      simp only [lpNorm]
      apply le_antisymm
      · apply csSup_le
        · exact ⟨_, Set.mem_range_self (⟨0, hd⟩ : Fin d)⟩
        · rintro a ⟨j, rfl⟩
          exact Finset.le_sup' (fun k : Fin d => |x k|) (Finset.mem_univ j)
      · apply Finset.sup'_le
        · intro j _
          apply le_csSup
          · exact Set.Finite.bddAbove (Set.finite_range (fun k : Fin d => |x k|))
          · exact Set.mem_range_self j
    have hcontM : Continuous M := by
      dsimp only [M]
      convert Continuous.finset_sup'
        (s := Finset.univ)
        (f := fun j : Fin d => fun x : Fin d → ℝ => |x j|)
        Finset.univ_nonempty (fun j _ => (continuous_apply j).abs) using 1
      ext x
      rw [Finset.sup'_apply]
    have hcont : Continuous (fun x : Fin d → ℝ => lpNorm ⊤ x) := by
      convert hcontM using 1
      ext x
      exact hM x
    refine ⟨?_, ?_, ?_, ?_, hcont, hcont.measurable⟩
    · intro x
      rw [hM x]
      constructor
      · dsimp only [M]
        exact le_trans (abs_nonneg x ⟨0, hd⟩)
          (Finset.le_sup' (fun k : Fin d => |x k|) (Finset.mem_univ (⟨0, hd⟩ : Fin d)))
      · constructor
        · intro hzero
          funext j
          have hle := Finset.le_sup' (fun k : Fin d => |x k|) (Finset.mem_univ j)
          have habs : |x j| = 0 :=
            le_antisymm (by simpa [M, hzero] using hle) (abs_nonneg (x j))
          exact abs_eq_zero.mp habs
        · intro hx
          rw [hx]
          dsimp only [M]
          apply le_antisymm
          · apply Finset.sup'_le
            intro j _
            simp
          · exact le_trans (abs_nonneg ((0 : Fin d → ℝ) ⟨0, hd⟩))
              (Finset.le_sup' (fun k : Fin d => |(0 : Fin d → ℝ) k|)
                (Finset.mem_univ (⟨0, hd⟩ : Fin d)))
    · intro t x ht
      rw [hM (t • x), hM x]
      apply le_antisymm
      · dsimp only [M]
        apply Finset.sup'_le
        intro j _
        calc
          |(t • x) j| = t * |x j| := by
            rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht]
          _ ≤ t * Finset.univ.sup'
                (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty)
                (fun k => |x k|) := by
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun k : Fin d => |x k|) (Finset.mem_univ j)) ht
      · obtain ⟨j, _, hxj⟩ :=
          Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty)
            (fun k : Fin d => |x k|)
        have hMx : M x = |x j| := hxj
        calc
          t * M x = t * |x j| := by rw [hMx]
          _ = |(t • x) j| := by
            rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht]
          _ ≤ M (t • x) :=
            Finset.le_sup' (fun k : Fin d => |(t • x) k|) (Finset.mem_univ j)
    · intro x
      rw [hM (-x), hM x]
      dsimp only [M]
      simp [Pi.neg_apply]
    · intro x y
      rw [hM (x + y), hM x, hM y]
      dsimp only [M]
      apply Finset.sup'_le
      intro j _
      have hx := Finset.le_sup' (fun k : Fin d => |x k|) (Finset.mem_univ j)
      have hy := Finset.le_sup' (fun k : Fin d => |y k|) (Finset.mem_univ j)
      calc
        |(x + y) j| = |x j + y j| := by rw [Pi.add_apply]
        _ ≤ |x j| + |y j| := abs_add_le (x j) (y j)
        _ ≤ _ := add_le_add hx hy
  · let r := p.toReal
    have hr1 : 1 ≤ r := by
      have h := ENNReal.toReal_mono hp_top hp
      simpa [r] using h
    have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hdivpos : 0 < 1 / r := one_div_pos.mpr hrpos
    let S : (Fin d → ℝ) → ℝ := fun x => ∑ j : Fin d, |x j| ^ r
    have hnorm : ∀ x : Fin d → ℝ, lpNorm p x = (S x) ^ (1 / r) := by
      intro x
      simp only [lpNorm, if_neg hp_top, S, r]
    have hS_nonneg : ∀ x : Fin d → ℝ, 0 ≤ S x := by
      intro x
      dsimp only [S]
      exact Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg (x j)) r)
    have hcont : Continuous (fun x : Fin d → ℝ => lpNorm p x) := by
      have hsum : Continuous (fun x : Fin d → ℝ => S x) := by
        dsimp only [S]
        exact continuous_finset_sum Finset.univ (fun j _ =>
          (Real.continuous_rpow_const hrpos.le).comp (continuous_apply j).abs)
      have hroot : Continuous (fun y : ℝ => y ^ (1 / r)) :=
        Real.continuous_rpow_const (one_div_nonneg.mpr hrpos.le)
      have hcomp : Continuous (fun x : Fin d → ℝ => (S x) ^ (1 / r)) := hroot.comp hsum
      convert hcomp using 1
      ext x
      exact hnorm x
    refine ⟨?_, ?_, ?_, ?_, hcont, hcont.measurable⟩
    · intro x
      rw [hnorm x]
      constructor
      · exact Real.rpow_nonneg (hS_nonneg x) (1 / r)
      · rw [Real.rpow_eq_zero_iff_of_nonneg (hS_nonneg x)]
        constructor
        · rintro ⟨hS0, _⟩
          funext j
          have hterms : ∀ k ∈ (Finset.univ : Finset (Fin d)), |x k| ^ r = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg
              (s := Finset.univ) (f := fun k : Fin d => |x k| ^ r)
              (fun k _ => Real.rpow_nonneg (abs_nonneg (x k)) r)).mp hS0
          have hpow := hterms j (Finset.mem_univ j)
          have hbase : |x j| = 0 :=
            ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg (x j))).mp hpow).1
          exact abs_eq_zero.mp hbase
        · intro hx
          constructor
          · rw [hx]
            dsimp only [S]
            simp [Real.zero_rpow hrpos.ne']
          · exact hdivpos.ne'
    · intro t x ht
      rw [hnorm (t • x), hnorm x]
      have hS_sc : S (t • x) = t ^ r * S x := by
        dsimp only [S]
        have hterm : ∀ j : Fin d, |(t • x) j| ^ r = t ^ r * |x j| ^ r := by
          intro j
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht]
          exact Real.mul_rpow ht (abs_nonneg (x j))
        simp_rw [hterm]
        rw [Finset.mul_sum]
      rw [hS_sc]
      rw [Real.mul_rpow (Real.rpow_nonneg ht r) (hS_nonneg x)]
      have htroot : (t ^ r) ^ (1 / r) = t := by
        rw [← Real.rpow_mul ht r (1 / r)]
        have hmul : r * (1 / r) = 1 := by
          field_simp [hrpos.ne']
        rw [hmul, Real.rpow_one]
      rw [htroot]
    · intro x
      rw [hnorm (-x), hnorm x]
      have hS_neg : S (-x) = S x := by
        dsimp only [S]
        apply Finset.sum_congr rfl
        intro j _
        simp [Pi.neg_apply]
      rw [hS_neg]
    · intro x y
      rw [hnorm (x + y), hnorm x, hnorm y]
      let f : Fin d → NNReal := fun j => (|x j|).toNNReal
      let g : Fin d → NNReal := fun j => (|y j|).toNNReal
      have hf_apply : ∀ j : Fin d, (f j : ℝ) = |x j| := by
        intro j
        dsimp only [f]
        exact Real.coe_toNNReal (|x j|) (abs_nonneg (x j))
      have hg_apply : ∀ j : Fin d, (g j : ℝ) = |y j| := by
        intro j
        dsimp only [g]
        exact Real.coe_toNNReal (|y j|) (abs_nonneg (y j))
      have hSf : S x = ((∑ j : Fin d, f j ^ r : NNReal) : ℝ) := by
        dsimp only [S]
        rw [NNReal.coe_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [NNReal.coe_rpow, hf_apply j]
      have hSg : S y = ((∑ j : Fin d, g j ^ r : NNReal) : ℝ) := by
        dsimp only [S]
        rw [NNReal.coe_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [NNReal.coe_rpow, hg_apply j]
      have htri_nn := NNReal.Lp_add_le Finset.univ f g hr1
      have htri_real :
          (((∑ j : Fin d, (f j + g j) ^ r) : NNReal) : ℝ) ^ (1 / r) ≤
            (((∑ j : Fin d, f j ^ r) : NNReal) : ℝ) ^ (1 / r) +
              (((∑ j : Fin d, g j ^ r) : NNReal) : ℝ) ^ (1 / r) := by
        have hreal := NNReal.coe_le_coe.mpr htri_nn
        simpa only [NNReal.coe_rpow, NNReal.coe_add] using hreal
      have hS_le :
          S (x + y) ≤ (((∑ j : Fin d, (f j + g j) ^ r) : NNReal) : ℝ) := by
        dsimp only [S]
        rw [NNReal.coe_sum]
        apply Finset.sum_le_sum
        intro j _
        rw [NNReal.coe_rpow]
        have hcoord : |(x + y) j| ≤ ((f j + g j : NNReal) : ℝ) := by
          rw [NNReal.coe_add, hf_apply j, hg_apply j]
          simpa only [Pi.add_apply] using abs_add_le (x j) (y j)
        exact Real.rpow_le_rpow (abs_nonneg _) hcoord hrpos.le
      have hsum_nonneg : 0 ≤ (((∑ j : Fin d, (f j + g j) ^ r) : NNReal) : ℝ) :=
        NNReal.coe_nonneg _
      have hroot_le :
          (S (x + y)) ^ (1 / r) ≤
            (((∑ j : Fin d, (f j + g j) ^ r) : NNReal) : ℝ) ^ (1 / r) :=
        Real.rpow_le_rpow (hS_nonneg (x + y)) hS_le hdivpos.le
      calc
        (S (x + y)) ^ (1 / r)
            ≤ (((∑ j : Fin d, (f j + g j) ^ r) : NNReal) : ℝ) ^ (1 / r) := hroot_le
        _ ≤ (((∑ j : Fin d, f j ^ r) : NNReal) : ℝ) ^ (1 / r) +
              (((∑ j : Fin d, g j ^ r) : NNReal) : ℝ) ^ (1 / r) := htri_real
        _ = (S x) ^ (1 / r) + (S y) ^ (1 / r) := by
          rw [← hSf, ← hSg]
  /- @proof-region region.target-node.session.ff3d57432a94672f end -/

end Statlib.Imported

