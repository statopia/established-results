import ProverJobs.job_paper_ed50745a2f304546bb7f678c2f40461a.Vocabulary
import ProverJobs.job_paper_ed50745a2f304546bb7f678c2f40461a.ProvedNodes
import ProverJobs.job_paper_ed50745a2f304546bb7f678c2f40461a.Base

open scoped BigOperators
open MeasureTheory
noncomputable section
namespace Statlib.Imported
open MaskedTent

theorem paper_ed50745a2f304546bb7f678c2f40461a
    (d : ℕ) (hd : 2 ≤ d) (c t h : ℝ) (hc : 0 ≤ c) (hh : 0 < h)
    (M alpha beta : Fin (d - 1) → ℝ)
    (hM : ∀ k : Fin (d - 1), 0 ≤ M k)
    (hab : ∀ k : Fin (d - 1), alpha k < beta k)
    (hmask : ∀ k : Fin (d - 1),
      positiveTentLInf c t h ≤ ENNReal.ofReal (M k * (beta k - alpha k))) :
    let Mstar : ℝ := Real.sqrt (c ^ 2 + ∑ k : Fin (d - 1), M k ^ 2)
    ∃ Phi : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ),
      Phi ∈ SSNN (d + 1) (d + 1) 2 (2 * d + 2) (Real.sqrt (1 + Mstar ^ 2)) ∧
      ∀ (H : ℝ) (u : Fin d → ℝ), 0 ≤ H →
        (∀ i : Fin d, u i ∈ Set.Icc (0 : ℝ) 1) →
        let x : ℝ := u ⟨0, by omega⟩
        let z : Fin (d - 1) → ℝ := fun k => u ⟨k.val + 1, by have hk := k.isLt; omega⟩
        let qx : ℝ := tentProfile c t h x
        let input : Fin (d + 1) → ℝ := Fin.cons H u
        Phi input = Fin.cons
          (H + relu (qx - (∑ k : Fin (d - 1), M k * relu (beta k - z k)) - H)) u ∧
        ((∃ k : Fin (d - 1), z k ≤ alpha k) → Phi input 0 = H) ∧
        ((∀ k : Fin (d - 1), beta k ≤ z k) → Phi input 0 = max H qx)
:= by
  /- @proof-region region.root.70d7a0d8ab8b begin -/
  let S : ℝ := Real.sqrt (c ^ 2 + ∑ k, M k ^ 2)
  let K : ℝ := Real.sqrt (1 + S ^ 2)
  have hsum : 0 ≤ ∑ k, M k ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg (M k))
  have hSsq : S ^ 2 = c ^ 2 + ∑ k, M k ^ 2 := Real.sq_sqrt (by positivity)
  have hKsq : K ^ 2 = 1 + S ^ 2 := Real.sq_sqrt (by positivity)
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  let val (u : Fin d → ℝ) : ℝ :=
    tentProfile c t h (u ⟨0, by omega⟩) -
      ∑ k : Fin (d - 1), M k * relu (beta k - u ⟨k.val + 1, by have hk := k.isLt; omega⟩)
  have hwidth (N : ReLUNet (d + 1) (d + 1) 2)
      (h0 : N.p 0 = d + 1) (h1 : N.p 1 ≤ 2 * d + 2)
      (h2 : N.p 2 ≤ 2 * d + 2) (h3 : N.p 3 = d + 1) :
      ∀ k : Fin 4, N.p k.val ≤ 2 * d + 2 := by
    intro k
    have hk := k.isLt
    have hv : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
    rcases hv with hv | hv | hv | hv <;> rw [hv] <;> omega
  have hnet : ∃ Phi ∈ SSNN (d + 1) (d + 1) 2 (2 * d + 2) K,
      ∀ (H : ℝ) (u : Fin d → ℝ), 0 ≤ H → (∀ i, 0 ≤ u i) →
        Phi (Fin.cons H u) = Fin.cons (max H (val u)) u := by
    by_cases hzero : S = 0
    · have hc0 : c = 0 := by
        have he : c ^ 2 + ∑ k, M k ^ 2 = 0 := by simpa [hzero] using hSsq.symm
        nlinarith [sq_nonneg c]
      have hM0 (k : Fin (d - 1)) : M k = 0 := by
        have hk : M k ^ 2 ≤ ∑ j, M j ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (M j)) (Finset.mem_univ k)
        have he : (∑ j, M j ^ 2) = 0 := by simpa [hzero, hc0] using hSsq.symm
        nlinarith [sq_nonneg (M k)]
      have hK1 : K = 1 := by simp [K, hzero, Real.sqrt_one]
      have hId (I : Finset (Fin (d + 1))) (x : Fin (d + 1) → ℝ) :
          (∑ i ∈ I, ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).mulVec x i) ^ 2) ≤
            ∑ j, (x j) ^ 2 := by
        simpa only [Matrix.one_mulVec] using
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
            (fun i _ _ => sq_nonneg (x i)))
      obtain ⟨N, h0, h1, h2, h3, hN, heval⟩ :=
        merge_split_affine_c273b1d5 (d + 1) (d + 1) (d + 1) (d + 1) (d + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) 1 (by norm_num)
          1 0 1 0 1 0 1 0
          (by
            intro J _
            constructor
            · intro x
              simpa using hId J x
            · intro x _
              simp only [Matrix.one_mulVec, le_refl])
          (by
            intro I _
            constructor
            · exact hId I
            · intro x _
              simp only [Matrix.one_mulVec, le_refl])
      refine ⟨N.eval, ⟨by decide, hK, N, hwidth N h0 (by omega) (by omega) h3,
        by rwa [hK1], rfl⟩, ?_⟩
      intro H u hH hu
      have hi (i : Fin (d + 1)) : (0 : ℝ) ≤ (Fin.cons H u : Fin (d + 1) → ℝ) i := by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using hH
        · simpa only [Fin.cons_succ] using hu j
      have hv : val u = 0 := by simp [val, tentProfile, hc0, hM0]
      have hs : (fun i => relu ((Fin.cons H u : Fin (d + 1) → ℝ) i)) = Fin.cons H u := by
        funext i
        exact max_eq_left (hi i)
      rw [hv, max_eq_left hH]
      simpa only [Matrix.one_mulVec, add_zero, Pi.zero_apply, hs] using heval (Fin.cons H u)
    · have hS : 0 < S := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
      obtain ⟨U, a, A, b, hfront, hUA⟩ := scaled_tent_front_cd3eb0b0 d hd c t h M beta hS
      obtain ⟨V, R, hmax, hVR⟩ := signed_max_block_8188482a d hd
      obtain ⟨N, h0, h1, h2, h3, hN, heval⟩ :=
        merge_split_affine_c273b1d5 (d + 1) (2 * d + 2) (d + 2) (d + 4) (d + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) K hK.le
          U a A b V 0 R 0
          (by rw [hKsq]; exact hUA)
          (by
            intro I hI
            apply hVR I
            intro i j hi hj hij he
            apply hI i j hi hj hij
            simp [he])
      refine ⟨N.eval, ⟨by decide, hK, N, hwidth N h0 h1.le (by omega) h3, hN, rfl⟩, ?_⟩
      intro H u hH hu
      have hf : A.mulVec (fun i => relu (U.mulVec (Fin.cons H u) i + a i)) + b =
          Fin.cons H (Fin.cons (val u) u) := hfront H u hH hu
      rw [heval, hf]
      simpa only [Pi.zero_apply, add_zero] using hmax H (val u) u hu
  obtain ⟨Phi, hPhi, hEval⟩ := hnet
  refine ⟨Phi, hPhi, ?_⟩
  intro H u hH hu
  dsimp only
  have he := hEval H u hH (fun i => (hu i).1)
  have hrelu : max H (val u) = H + relu (val u - H) := by
    unfold relu
    by_cases hv : val u ≤ H
    · rw [max_eq_left hv, max_eq_right (by linarith : val u - H ≤ 0), add_zero]
    · rw [max_eq_right (by linarith : H ≤ val u), max_eq_left (by linarith : 0 ≤ val u - H)]
      ring
  refine ⟨by rw [he, hrelu], ?_, ?_⟩
  · rintro ⟨k, hk⟩
    let z : Fin (d - 1) → ℝ := fun j => u ⟨j.val + 1, by have hj := j.isLt; omega⟩
    let B := M k * (beta k - alpha k)
    have hB : 0 ≤ B := mul_nonneg (hM k) (by linarith [hab k])
    have hq : tentProfile c t h (u ⟨0, by omega⟩) ≤ B :=
      le_trans (le_max_left _ _) (tent_linf_pointwise_c8009976 c t h B hB (hmask k) _ (hu _))
    have hz : z k ≤ alpha k := hk
    have hm : B ≤ M k * relu (beta k - z k) :=
      mul_le_mul_of_nonneg_left (le_trans (by linarith) (le_max_left _ _)) (hM k)
    have hmaskSum : B ≤ ∑ j, M j * relu (beta j - z j) :=
      le_trans hm (Finset.single_le_sum (f := fun j => M j * relu (beta j - z j))
        (fun j _ => mul_nonneg (hM j) (le_max_right _ _)) (Finset.mem_univ k))
    have hv : val u ≤ H := by
      change tentProfile c t h (u ⟨0, by omega⟩) - (∑ j, M j * relu (beta j - z j)) ≤ H
      linarith
    rw [he, Fin.cons_zero, max_eq_left hv]
  · intro hz
    have hv : val u = tentProfile c t h (u ⟨0, by omega⟩) := by
      have hhg (j : Fin (d - 1)) : relu (beta j - u ⟨j.val + 1, by have hj := j.isLt; omega⟩) = 0 :=
        max_eq_right (sub_nonpos.mpr (hz j))
      simp [val, hhg]
    rw [he, Fin.cons_zero, hv]
  /- @proof-region region.root.70d7a0d8ab8b end -/

end Statlib.Imported

end
