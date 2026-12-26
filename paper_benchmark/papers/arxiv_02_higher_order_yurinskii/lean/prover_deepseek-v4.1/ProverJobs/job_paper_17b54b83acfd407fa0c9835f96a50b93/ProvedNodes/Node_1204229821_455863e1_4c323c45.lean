import Lean
import ProverJobs.job_paper_17b54b83acfd407fa0c9835f96a50b93.Vocabulary
import ProverJobs.job_paper_17b54b83acfd407fa0c9835f96a50b93.Base

namespace PaperProofTasks.job_paper_17b54b83acfd407fa0c9835f96a50b93

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_17b54b83acfd407fa0c9835f96a50b93.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter Topology ENNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter Topology ENNReal

set_option autoImplicit false in
theorem lp_norm_euclidean_lipschitz_bound_455863e1 : ∀ (d : ℕ) (hd : 1 ≤ d) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (u v : Fin d → ℝ),
    |lpNorm p u - lpNorm p v| ≤
      (if p = ⊤ ∨ (2 : ℝ≥0∞) ≤ p then (1 : ℝ)
       else (d : ℝ) ^ ((1 : ℝ) / p.toReal - (1 : ℝ) / 2)) *
        Real.sqrt (∑ j : Fin d, (u j - v j) ^ (2 : ℕ)) := by
  /- @proof-region region.target-node.session.fc96f55f983acfde begin -/
  intro d hd p hp u v
  haveI : Fact (1 ≤ p) := ⟨hp⟩
  have hcompose : ∀ x : Fin d → ℝ, lpNorm p x = ‖WithLp.toLp p x‖ := by
    intro x
    by_cases hp_top : p = ⊤
    · simp only [lpNorm, hp_top, if_true]
      rw [hp_top, PiLp.norm_toLp, Pi.norm_def]
      let j0 : Fin d := ⟨0, hd⟩
      obtain ⟨k, hk, hmax⟩ :=
        Finset.exists_max_image Finset.univ (fun j : Fin d => |x j|)
          ⟨j0, Finset.mem_univ _⟩
      have hsup : sSup (Set.range fun j : Fin d => |x j|) = |x k| := by
        apply le_antisymm
        · exact csSup_le ⟨|x k|, ⟨k, rfl⟩⟩
            (by rintro y ⟨j, rfl⟩; exact hmax j (Finset.mem_univ j))
        · exact le_csSup ⟨|x k|, by
              rintro y ⟨j, rfl⟩
              exact hmax j (Finset.mem_univ j)⟩ ⟨k, rfl⟩
      have hnn : Finset.univ.sup (fun j : Fin d => ‖x j‖₊) = ‖x k‖₊ := by
        apply le_antisymm
        · apply Finset.sup_le
          intro j hj
          have hreal : (‖x j‖₊ : ℝ) ≤ (‖x k‖₊ : ℝ) := by
            simpa [Real.norm_eq_abs] using hmax j hj
          exact NNReal.coe_le_coe.mp hreal
        · exact Finset.le_sup (f := fun j : Fin d => ‖x j‖₊) (Finset.mem_univ k)
      rw [hsup, hnn]
      simp
    · have hp0 : p ≠ 0 := by
        intro h
        rw [h] at hp
        simp at hp
      have hrpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      simp only [lpNorm, hp_top, if_false]
      rw [PiLp.norm_eq_sum hrpos]
      congr 1
  have hrev : |lpNorm p u - lpNorm p v| ≤ lpNorm p (fun j : Fin d => u j - v j) := by
    have h1 := abs_norm_sub_norm_le (WithLp.toLp p u) (WithLp.toLp p v)
    rw [← hcompose u, ← hcompose v] at h1
    rw [← WithLp.toLp_sub p u v, ← hcompose (u - v)] at h1
    exact h1
  let w : Fin d → ℝ := fun j : Fin d => u j - v j
  let S : ℝ := ∑ j : Fin d, (w j) ^ (2 : ℕ)
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg (fun j hj => sq_nonneg (w j))
  have hcomp :
      lpNorm p w ≤
        (if p = ⊤ ∨ (2 : ℝ≥0∞) ≤ p then (1 : ℝ)
         else (d : ℝ) ^ ((1 : ℝ) / p.toReal - (1 : ℝ) / 2)) *
          Real.sqrt S := by
    by_cases hp_top : p = ⊤
    · rw [hp_top]
      simp only [true_or, if_true, one_mul]
      simp only [lpNorm, if_true]
      let j0 : Fin d := ⟨0, hd⟩
      apply csSup_le
      · exact (show (Set.range fun j : Fin d => |w j|).Nonempty from
          ⟨|w j0|, ⟨j0, rfl⟩⟩)
      · rintro y ⟨j, rfl⟩
        change |w j| ≤ Real.sqrt S
        rw [← Real.sqrt_sq_eq_abs (w j)]
        apply Real.sqrt_le_sqrt
        dsimp [S]
        exact Finset.single_le_sum (f := fun k : Fin d => (w k) ^ (2 : ℕ))
          (by intro k hk; exact sq_nonneg (w k)) (Finset.mem_univ j)
    · by_cases hp2 : (2 : ℝ≥0∞) ≤ p
      · simp only [hp_top, false_or, hp2, if_true, one_mul]
        have hp0 : p ≠ 0 := by
          intro h
          rw [h] at hp
          simp at hp
        have hrpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
        have hr2 : (2 : ℝ) ≤ p.toReal := by
          have h := ENNReal.toReal_mono hp_top hp2
          simpa using h
        have hterm_le : ∀ j : Fin d, |w j| ≤ S ^ (1 / 2 : ℝ) := by
          intro j
          have hsq : (w j) ^ (2 : ℕ) ≤ S := by
            dsimp [S]
            exact Finset.single_le_sum (f := fun k : Fin d => (w k) ^ (2 : ℕ))
              (by intro k hk; exact sq_nonneg (w k)) (Finset.mem_univ j)
          calc
            |w j| = Real.sqrt ((w j) ^ (2 : ℕ)) := (Real.sqrt_sq_eq_abs (w j)).symm
            _ ≤ Real.sqrt S := Real.sqrt_le_sqrt hsq
            _ = S ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow S
        have hterm_pow : ∀ j : Fin d,
            |w j| ^ p.toReal ≤ |w j| ^ (2 : ℝ) * S ^ ((p.toReal - 2) / 2) := by
          intro j
          have hbase : 0 ≤ |w j| := abs_nonneg _
          have he : 0 ≤ p.toReal - 2 := by linarith
          have hpow_sub : |w j| ^ (p.toReal - 2) ≤ S ^ ((p.toReal - 2) / 2) := by
            have h1 : |w j| ^ (p.toReal - 2) ≤
                (S ^ (1 / 2 : ℝ)) ^ (p.toReal - 2) := by
              exact Real.rpow_le_rpow hbase (hterm_le j) he
            rw [← Real.rpow_mul hS_nonneg (1 / 2 : ℝ) (p.toReal - 2)] at h1
            convert h1 using 2
            ring
          have hsum_ne : (p.toReal - 2) + 2 ≠ 0 := by linarith
          calc
            |w j| ^ p.toReal = |w j| ^ ((p.toReal - 2) + 2) := by
              congr 1
              ring
            _ = |w j| ^ (p.toReal - 2) * |w j| ^ (2 : ℝ) := by
              rw [Real.rpow_add' hbase hsum_ne]
            _ = |w j| ^ (2 : ℝ) * |w j| ^ (p.toReal - 2) := by ring
            _ ≤ |w j| ^ (2 : ℝ) * S ^ ((p.toReal - 2) / 2) :=
              mul_le_mul_of_nonneg_left hpow_sub (Real.rpow_nonneg hbase _)
        have hS_abs : (∑ j : Fin d, |w j| ^ (2 : ℝ)) = S := by
          dsimp [S]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Real.rpow_two, sq_abs]
        have hsum_le : (∑ j : Fin d, |w j| ^ p.toReal) ≤
            S * S ^ ((p.toReal - 2) / 2) := by
          calc
            (∑ j : Fin d, |w j| ^ p.toReal) ≤
                ∑ j : Fin d, |w j| ^ (2 : ℝ) * S ^ ((p.toReal - 2) / 2) :=
              Finset.sum_le_sum (by intro j hj; exact hterm_pow j)
            _ = (∑ j : Fin d, |w j| ^ (2 : ℝ)) * S ^ ((p.toReal - 2) / 2) := by
              rw [Finset.sum_mul]
            _ = S * S ^ ((p.toReal - 2) / 2) := by rw [hS_abs]
        have hS_mul : S * S ^ ((p.toReal - 2) / 2) = S ^ (p.toReal / 2) := by
          calc
            S * S ^ ((p.toReal - 2) / 2) =
                S ^ (1 : ℝ) * S ^ ((p.toReal - 2) / 2) := by
              rw [Real.rpow_one]
            _ = S ^ (1 + (p.toReal - 2) / 2) := by
              rw [Real.rpow_add' hS_nonneg]
              linarith
            _ = S ^ (p.toReal / 2) := by
              congr 1
              ring
        have hA_le : (∑ j : Fin d, |w j| ^ p.toReal) ≤ S ^ (p.toReal / 2) := by
          rw [← hS_mul]
          exact hsum_le
        have hA_nonneg : 0 ≤ ∑ j : Fin d, |w j| ^ p.toReal :=
          Finset.sum_nonneg (fun j hj => Real.rpow_nonneg (abs_nonneg (w j)) _)
        have hraise : (∑ j : Fin d, |w j| ^ p.toReal) ^ (1 / p.toReal) ≤
            (S ^ (p.toReal / 2)) ^ (1 / p.toReal) := by
          exact Real.rpow_le_rpow hA_nonneg hA_le (by positivity)
        have hsimp_pow : (S ^ (p.toReal / 2)) ^ (1 / p.toReal) = S ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hS_nonneg]
          congr 1
          field_simp [ne_of_gt hrpos]
        simp only [lpNorm, hp_top, if_false]
        calc
          (∑ j : Fin d, |w j| ^ p.toReal) ^ (1 / p.toReal)
              ≤ (S ^ (p.toReal / 2)) ^ (1 / p.toReal) := hraise
          _ = S ^ (1 / 2 : ℝ) := hsimp_pow
          _ = Real.sqrt S := (Real.sqrt_eq_rpow S).symm
      · simp only [hp_top, false_or, hp2, if_false]
        have hp0 : p ≠ 0 := by
          intro h
          rw [h] at hp
          simp at hp
        have hrpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
        have hr1 : (1 : ℝ) ≤ p.toReal := by
          have h := ENNReal.toReal_mono hp_top hp
          simpa using h
        have hp_lt2 : p < (2 : ℝ≥0∞) := not_le.mp hp2
        have hrlt2 : p.toReal < (2 : ℝ) := by
          have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
          have h := (ENNReal.toReal_lt_toReal hp_top h2top).mpr hp_lt2
          simpa using h
        have hconj : Real.HolderConjugate (2 / p.toReal) (2 / (2 - p.toReal)) := by
          rw [Real.holderConjugate_iff]
          constructor
          · rw [lt_div_iff₀ hrpos]
            linarith
          · have h2r : (2 - p.toReal) ≠ 0 := by linarith
            field_simp [ne_of_gt hrpos, h2r]
            ring
        have hholder0 := Real.inner_le_Lp_mul_Lq (s := Finset.univ)
          (f := fun j : Fin d => |w j| ^ p.toReal)
          (g := fun _ : Fin d => (1 : ℝ)) hconj
        have hR1 :
            (∑ j : Fin d, |(|w j| ^ p.toReal)| ^ (2 / p.toReal)) = S := by
          dsimp [S]
          apply Finset.sum_congr rfl
          intro j hj
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (w j)) p.toReal)]
          rw [← Real.rpow_mul (abs_nonneg (w j)) p.toReal (2 / p.toReal)]
          have hmul : p.toReal * (2 / p.toReal) = 2 := by
            field_simp [ne_of_gt hrpos]
          rw [hmul, Real.rpow_two, sq_abs]
        have hR2 :
            (∑ j : Fin d, |(1 : ℝ)| ^ (2 / (2 - p.toReal))) = (d : ℝ) := by
          simp [Real.one_rpow]
        have hPinv : (1 : ℝ) / (2 / p.toReal) = p.toReal / 2 := by
          field_simp [ne_of_gt hrpos]
        have hQinv : (1 : ℝ) / (2 / (2 - p.toReal)) = (2 - p.toReal) / 2 := by
          have h2r : (2 - p.toReal) ≠ 0 := by linarith
          field_simp [h2r]
        have hholder :
            (∑ j : Fin d, |w j| ^ p.toReal) ≤
              S ^ (p.toReal / 2) * (d : ℝ) ^ ((2 - p.toReal) / 2) := by
          have h := hholder0
          rw [hR1, hR2, hPinv, hQinv] at h
          simpa using h
        have hA_nonneg : 0 ≤ ∑ j : Fin d, |w j| ^ p.toReal :=
          Finset.sum_nonneg (fun j hj => Real.rpow_nonneg (abs_nonneg (w j)) _)
        have hholder_raised :
            (∑ j : Fin d, |w j| ^ p.toReal) ^ (1 / p.toReal) ≤
              (S ^ (p.toReal / 2) * (d : ℝ) ^ ((2 - p.toReal) / 2)) ^
                (1 / p.toReal) := by
          exact Real.rpow_le_rpow hA_nonneg hholder (by positivity)
        have hpowS : (S ^ (p.toReal / 2)) ^ (1 / p.toReal) = S ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hS_nonneg]
          congr 1
          field_simp [ne_of_gt hrpos]
        have hpowd :
            ((d : ℝ) ^ ((2 - p.toReal) / 2)) ^ (1 / p.toReal) =
              (d : ℝ) ^ (1 / p.toReal - (1 / 2 : ℝ)) := by
          have hd_nonneg : 0 ≤ (d : ℝ) := by positivity
          rw [← Real.rpow_mul hd_nonneg]
          congr 1
          field_simp [ne_of_gt hrpos]
        have hmulpow :
            (S ^ (p.toReal / 2) * (d : ℝ) ^ ((2 - p.toReal) / 2)) ^
                (1 / p.toReal) =
              (S ^ (p.toReal / 2)) ^ (1 / p.toReal) *
                ((d : ℝ) ^ ((2 - p.toReal) / 2)) ^ (1 / p.toReal) := by
          apply Real.mul_rpow
          · exact Real.rpow_nonneg hS_nonneg _
          · exact Real.rpow_nonneg (by positivity) _
        simp only [lpNorm, hp_top, if_false]
        calc
          (∑ j : Fin d, |w j| ^ p.toReal) ^ (1 / p.toReal)
              ≤ (S ^ (p.toReal / 2) * (d : ℝ) ^ ((2 - p.toReal) / 2)) ^
                  (1 / p.toReal) := hholder_raised
          _ = (S ^ (p.toReal / 2)) ^ (1 / p.toReal) *
                ((d : ℝ) ^ ((2 - p.toReal) / 2)) ^ (1 / p.toReal) := hmulpow
          _ = S ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / p.toReal - (1 / 2 : ℝ)) := by
            rw [hpowS, hpowd]
          _ = (d : ℝ) ^ (1 / p.toReal - (1 / 2 : ℝ)) * Real.sqrt S := by
            rw [Real.sqrt_eq_rpow, mul_comm]
  exact hrev.trans hcomp
  /- @proof-region region.target-node.session.fc96f55f983acfde end -/

end Statlib.Imported

