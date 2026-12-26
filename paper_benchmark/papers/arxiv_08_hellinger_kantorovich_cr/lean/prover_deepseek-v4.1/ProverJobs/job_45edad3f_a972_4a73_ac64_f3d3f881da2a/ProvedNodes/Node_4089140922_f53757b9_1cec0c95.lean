import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_232545157_bc18f179_555e7c62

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
theorem ac_const_of_ae_has_deriv_at_zero_f53757b9 : ∀ (H : ℝ → ℝ)
    (hAC : ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
      ∀ (n : ℕ) (a b : Fin n → ℝ),
        (∀ i : Fin n, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) →
        (∀ i j : Fin n, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
        (∑ i : Fin n, (b i - a i) < delta) →
        (∑ i : Fin n, |H (b i) - H (a i)| < eps))
    (hderiv : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasDerivAt H 0 x),
    ∀ t ∈ Set.Icc (0 : ℝ) 1, H t = H 0 := by
  /- @proof-region region.target-node.session.78eb2c5ae480b222 begin -/
  intro H hAC hderiv t ht
  have hACint : AbsolutelyContinuousOnInterval H 0 1 := by
    classical
    rw [absolutelyContinuousOnInterval_iff]
    intro eps heps
    rcases hAC eps heps with ⟨delta, hdelta, hsum⟩
    refine ⟨delta, hdelta, ?_⟩
    intro E hE hlen
    dsimp only [AbsolutelyContinuousOnInterval.disjWithin] at hE
    let a : Fin E.1 → ℝ := fun i =>
      if (E.2 i).1 = (E.2 i).2 then 0 else min (E.2 i).1 (E.2 i).2
    let b : Fin E.1 → ℝ := fun i =>
      if (E.2 i).1 = (E.2 i).2 then 0 else max (E.2 i).1 (E.2 i).2
    have hbounds : ∀ i : Fin E.1, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1 := by
      intro i
      have hi := Finset.mem_range.mpr i.2
      have hxi := (hE.1 i.1 hi).1
      have hyi := (hE.1 i.1 hi).2
      simp only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1), Set.mem_Icc] at hxi hyi
      by_cases hxy : (E.2 i).1 = (E.2 i).2
      · simp [a, b, hxy]
      · simp only [a, b, hxy, if_false]
        refine ⟨le_min hxi.1 hyi.1, ?_, max_le hxi.2 hyi.2⟩
        exact le_trans (min_le_left _ _) (le_max_left _ _)
    have hstrict : ∀ i : Fin E.1, (E.2 i).1 ≠ (E.2 i).2 → a i < b i := by
      intro i hi
      simp only [a, b, hi, if_false]
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hlt
      · simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hgt
    have hpair : ∀ i j : Fin E.1, i ≠ j → b i ≤ a j ∨ b j ≤ a i := by
      intro i j hij
      have hmem_i := Finset.mem_range.mpr i.2
      have hmem_j := Finset.mem_range.mpr j.2
      have hdisj : Disjoint (Set.uIoc (E.2 i).1 (E.2 i).2)
                            (Set.uIoc (E.2 j).1 (E.2 j).2) := by
        refine hE.2 hmem_i hmem_j ?_
        intro h
        exact hij (Fin.ext h)
      by_cases hi : (E.2 i).1 = (E.2 i).2
      · left
        have hbj : 0 ≤ a j := (hbounds j).1
        simpa [a, b, hi] using hbj
      · by_cases hj : (E.2 j).1 = (E.2 j).2
        · right
          have hai : 0 ≤ a i := (hbounds i).1
          simpa [a, b, hj] using hai
        · by_contra hnone
          rw [not_or] at hnone
          have hji : a j < b i := lt_of_not_ge hnone.1
          have hij' : a i < b j := lt_of_not_ge hnone.2
          let z : ℝ := min (b i) (b j)
          have hz_i : a i < z := lt_min (hstrict i hi) hij'
          have hz_j : a j < z := lt_min hji (hstrict j hj)
          have hz_le_i : z ≤ b i := min_le_left _ _
          have hz_le_j : z ≤ b j := min_le_right _ _
          have hzi : z ∈ Set.uIoc (E.2 i).1 (E.2 i).2 := by
            rw [Set.uIoc, Set.mem_Ioc]
            have hai' : min (E.2 i).1 (E.2 i).2 < z := by simpa [a, hi] using hz_i
            have hbi' : z ≤ max (E.2 i).1 (E.2 i).2 := by simpa [b, hi] using hz_le_i
            exact ⟨hai', hbi'⟩
          have hzj : z ∈ Set.uIoc (E.2 j).1 (E.2 j).2 := by
            rw [Set.uIoc, Set.mem_Ioc]
            have haj' : min (E.2 j).1 (E.2 j).2 < z := by simpa [a, hj] using hz_j
            have hbj' : z ≤ max (E.2 j).1 (E.2 j).2 := by simpa [b, hj] using hz_le_j
            exact ⟨haj', hbj'⟩
          exact (Set.disjoint_left.mp hdisj) hzi hzj
    have hlen' : ∑ i : Fin E.1, (b i - a i) < delta := by
      rw [← Fin.sum_univ_eq_sum_range] at hlen
      refine lt_of_eq_of_lt ?_ hlen
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hxy : (E.2 i).1 = (E.2 i).2 ∨ (E.2 i).1 < (E.2 i).2 ∨ (E.2 i).2 < (E.2 i).1 := by
        rcases lt_trichotomy (E.2 i).1 (E.2 i).2 with hlt | heq | hgt
        · exact Or.inr (Or.inl hlt)
        · exact Or.inl heq
        · exact Or.inr (Or.inr hgt)
      rcases hxy with heq | hlt | hgt
      · simp [a, b, heq, Real.dist_eq]
      · simp [a, b, ne_of_lt hlt, hlt.le, Real.dist_eq,
          min_eq_left hlt.le, max_eq_right hlt.le, abs_of_nonpos (sub_nonpos.mpr hlt.le)]
      · simp [a, b, ne_of_gt hgt, hgt.le, Real.dist_eq,
          min_eq_right hgt.le, max_eq_left hgt.le, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
    have hv := hsum E.1 a b hbounds hpair hlen'
    rw [← Fin.sum_univ_eq_sum_range]
    refine lt_of_eq_of_lt ?_ hv
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases heq : (E.2 i).1 = (E.2 i).2
    · simp [a, b, heq, Real.dist_eq]
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · simp [a, b, heq, hlt.le, Real.dist_eq, min_eq_left hlt.le, max_eq_right hlt.le,
          abs_sub_comm]
      · simp [a, b, heq, hgt.le, Real.dist_eq, min_eq_right hgt.le, max_eq_left hgt.le,
          abs_sub_comm]

  have hconst : H t = H 0 := by
    by_cases ht0 : t = 0
    · simp [ht0]
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have htle : t ≤ 1 := ht.2
      have hbound : ∀ η : ℝ, 0 < η → |H t - H 0| < 2 * η := by
        intro η hη
        rcases hAC η hη with ⟨δ, hδ, hACδ⟩
        have hderiv_sub : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) t)), HasDerivAt H 0 x := by
          refine ae_mono ?_ hderiv
          exact Measure.restrict_mono (Set.Icc_subset_Icc le_rfl htle) (le_refl volume)
        rcases finite_variation_cover_of_ae_deriv_zero_bc18f179 0 t H η δ
            (le_refl 0) htpos htle hη hδ hderiv_sub with
          ⟨n, u, v, huv, hord, hcomp, hvar, hvar2⟩
        cases n with
        | zero =>
          have hcomp0 : t < δ := by simpa using hcomp
          let a0 : Fin 1 → ℝ := fun _ => 0
          let b0 : Fin 1 → ℝ := fun _ => t
          have hlen0 : ∑ i : Fin 1, (b0 i - a0 i) < δ := by simp [a0, b0, hcomp0]
          have hbounds0 : ∀ i : Fin 1, 0 ≤ a0 i ∧ a0 i ≤ b0 i ∧ b0 i ≤ 1 := by
            intro i
            fin_cases i
            simp [a0, b0, htpos.le, htle]
          have hpair0 : ∀ i j : Fin 1, i ≠ j → b0 i ≤ a0 j ∨ b0 j ≤ a0 i := by
            intro i j hij
            fin_cases i
            fin_cases j
            simp at hij
          have hvar0 := hACδ 1 a0 b0 hbounds0 hpair0 hlen0
          have hvar0' : |H t - H 0| < η := by simpa [a0, b0] using hvar0
          linarith
        | succ m =>
          let ga : Fin (m + 1 + 1) → ℝ := fun k =>
            if k.1 = 0 then 0 else v ⟨k.1 - 1, by have := k.2; omega⟩
          let gb : Fin (m + 1 + 1) → ℝ := fun k =>
            if h : k.1 = m + 1 then t else u ⟨k.1, by have := k.2; have := h; omega⟩
          have hga_zero : ga 0 = 0 := by simp [ga]
          have hga_pos : ∀ (j : Fin (m + 1 + 1)) (hj : 0 < j.1),
              ga j = v ⟨j.1 - 1, by omega⟩ := by
            intro j hj
            have hjne : j.1 ≠ 0 := Nat.ne_of_gt hj
            dsimp [ga]
            rw [if_neg hjne]
          have hgb_nonlast : ∀ (i : Fin (m + 1 + 1)) (hi : i.1 < m + 1),
              gb i = u ⟨i.1, hi⟩ := by
            intro i hi
            have hine : i.1 ≠ m + 1 := Nat.ne_of_lt hi
            dsimp [gb]
            rw [dif_neg hine]
          have hgb_last : gb (Fin.last (m + 1)) = t := by
            dsimp [gb]
            rw [dif_pos (by simp [Fin.last])]
          have hgap_bounds : ∀ k : Fin (m + 1 + 1),
              0 ≤ ga k ∧ ga k ≤ gb k ∧ gb k ≤ 1 := by
            intro k
            by_cases h0 : k.1 = 0
            · have hk0 : k = 0 := by
                apply Fin.ext
                simpa using h0
              have hi0 : 0 < m + 1 := Nat.succ_pos m
              have hga0 : ga k = 0 := by rw [hk0, hga_zero]
              have hgb0 : gb k = u ⟨0, hi0⟩ := by rw [hk0]; exact hgb_nonlast 0 hi0
              have hb := huv ⟨0, hi0⟩
              rw [hga0, hgb0]
              exact ⟨le_rfl, hb.1, le_trans (le_trans hb.2.1 hb.2.2) htle⟩
            · by_cases hlast : k.1 = m + 1
              · have hklast : k = Fin.last (m + 1) := by
                  apply Fin.ext
                  simpa [Fin.last] using hlast
                have hkpos : 0 < k.1 := Nat.pos_of_ne_zero h0
                have hgaK : ga k = v ⟨m, by omega⟩ := by
                  have := hga_pos k hkpos
                  simpa [hlast] using this
                have hgbK : gb k = t := by rw [hklast, hgb_last]
                have hb := huv ⟨m, by omega⟩
                rw [hgaK, hgbK]
                exact ⟨le_trans hb.1 hb.2.1, hb.2.2, htle⟩
              · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero h0
                have hkltN : k.1 < m + 1 := by omega
                have hgaK : ga k = v ⟨k.1 - 1, by omega⟩ := hga_pos k hkpos
                have hgbK : gb k = u ⟨k.1, hkltN⟩ := hgb_nonlast k hkltN
                have hle := hord ⟨k.1 - 1, by omega⟩ ⟨k.1, hkltN⟩ (by
                  apply Fin.mk_lt_mk.mpr
                  omega)
                have hb1 := huv ⟨k.1 - 1, by omega⟩
                have hb2 := huv ⟨k.1, hkltN⟩
                rw [hgaK, hgbK]
                exact ⟨le_trans hb1.1 hb1.2.1, hle,
                  le_trans (le_trans hb2.2.1 hb2.2.2) htle⟩
          have hgap_ordered : ∀ i j : Fin (m + 1 + 1), i < j → gb i ≤ ga j := by
            intro i j hij
            have hi_ltN : i.1 < m + 1 := by
              have := hij
              simp only [Fin.lt_def] at this
              omega
            have hj_pos : 0 < j.1 := by
              have := hij
              simp only [Fin.lt_def] at this
              omega
            have hi_eq : gb i = u ⟨i.1, hi_ltN⟩ := hgb_nonlast i hi_ltN
            have hj_eq : ga j = v ⟨j.1 - 1, by omega⟩ := hga_pos j hj_pos
            rw [hi_eq, hj_eq]
            let i' : Fin (m + 1) := ⟨i.1, hi_ltN⟩
            let j' : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
            change u i' ≤ v j'
            by_cases heq : i.1 = j.1 - 1
            · have hij' : i' = j' := by
                apply Fin.ext
                simp [i', j', heq]
              rw [hij']
              exact (huv j').2.1
            · have hilt : i' < j' := by
                change i.1 < j.1 - 1
                have := hij
                simp only [Fin.lt_def] at this
                omega
              have hle := hord i' j' hilt
              exact le_trans (huv i').2.1 (le_trans hle (huv j').2.1)
          have hgap_pair : ∀ i j : Fin (m + 1 + 1), i ≠ j →
              gb i ≤ ga j ∨ gb j ≤ ga i := by
            intro i j hij
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact Or.inl (hgap_ordered i j hlt)
            · exact Or.inr (hgap_ordered j i hgt)
          have hga_succ : ∀ i : Fin (m + 1), ga (Fin.succ i) = v i := by
            intro i
            have := hga_pos (Fin.succ i) (by simp)
            simpa using this
          have hgb_cast : ∀ i : Fin (m + 1), gb (Fin.castSucc i) = u i := by
            intro i
            exact hgb_nonlast (Fin.castSucc i) i.2
          have hsum_ga : ∑ k : Fin (m + 1 + 1), ga k = ∑ i : Fin (m + 1), v i := by
            rw [Fin.sum_univ_succ, hga_zero]
            simp only [hga_succ, zero_add]
          have hsum_gb : ∑ k : Fin (m + 1 + 1), gb k =
              (∑ i : Fin (m + 1), u i) + t := by
            rw [Fin.sum_univ_castSucc, hgb_last]
            simp only [hgb_cast]
          have hgap_len : ∑ k : Fin (m + 1 + 1), (gb k - ga k) =
              t - ∑ i : Fin (m + 1), (v i - u i) := by
            rw [Finset.sum_sub_distrib, hsum_gb, hsum_ga, Finset.sum_sub_distrib]
            ring
          have hgap_len_lt : ∑ k : Fin (m + 1 + 1), (gb k - ga k) < δ := by
            rw [hgap_len]
            simpa using hcomp
          have hgap_var : ∑ k : Fin (m + 1 + 1), |H (gb k) - H (ga k)| < η :=
            hACδ (m + 1 + 1) ga gb hgap_bounds hgap_pair hgap_len_lt
          have hsum_ga_H : ∑ k : Fin (m + 1 + 1), H (ga k) =
              H 0 + ∑ i : Fin (m + 1), H (v i) := by
            rw [Fin.sum_univ_succ, hga_zero]
            simp only [hga_succ, zero_add]
          have hsum_gb_H : ∑ k : Fin (m + 1 + 1), H (gb k) =
              (∑ i : Fin (m + 1), H (u i)) + H t := by
            rw [Fin.sum_univ_castSucc, hgb_last]
            simp only [hgb_cast]
          have htelescope :
              (∑ i : Fin (m + 1), (H (v i) - H (u i))) +
                (∑ k : Fin (m + 1 + 1), (H (gb k) - H (ga k))) = H t - H 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_gb_H, hsum_ga_H]
            ring
          have hselected_le_eta : ∑ i : Fin (m + 1), |H (v i) - H (u i)| ≤ η := by
            calc
              ∑ i : Fin (m + 1), |H (v i) - H (u i)|
                  ≤ η * ∑ i : Fin (m + 1), (v i - u i) := hvar
              _ ≤ η * (t - 0) := hvar2
              _ = η * t := by ring
              _ ≤ η * 1 := mul_le_mul_of_nonneg_left htle hη.le
              _ = η := by ring
          calc
            |H t - H 0| =
                |(∑ i : Fin (m + 1), (H (v i) - H (u i))) +
                  (∑ k : Fin (m + 1 + 1), (H (gb k) - H (ga k)))| := by
                    rw [← htelescope]
            _ ≤ |∑ i : Fin (m + 1), (H (v i) - H (u i))| +
                |∑ k : Fin (m + 1 + 1), (H (gb k) - H (ga k))| := abs_add_le _ _
            _ ≤ (∑ i : Fin (m + 1), |H (v i) - H (u i)|) +
                (∑ k : Fin (m + 1 + 1), |H (gb k) - H (ga k)|) :=
                  add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
            _ < η + η := add_lt_add_of_le_of_lt hselected_le_eta hgap_var
            _ = 2 * η := by ring
      have habs_zero : |H t - H 0| = 0 := by
        by_contra hne
        have hpos : 0 < |H t - H 0| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        have hη : 0 < |H t - H 0| / 4 := by positivity
        have hlt := hbound (|H t - H 0| / 4) hη
        linarith
      exact sub_eq_zero.mp (abs_eq_zero.mp habs_zero)
  exact hconst
  /- @proof-region region.target-node.session.78eb2c5ae480b222 end -/

end Statlib.Imported

