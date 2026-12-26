import ProverJobs.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Vocabulary
import ProverJobs.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Base
import ProverJobs.job_paper_1c0e161f0d3b4ecb8317fbd973045368.ProvedNodes.Node_2296382988_5b3729fe_907182b1

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.MultivariateReset
open Statlib.Imported.MultivariateReset.ReLUNet
open MultivariateReset

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open MultivariateReset

set_option autoImplicit false in
theorem ssnp_positive_rescaling_8aa9100c : ∀ (din dout D : ℕ) (N : ReLUNet din dout D) (hD : 1 ≤ D)
    (hssnp : 0 < N.ssnp) (c : ℝ) (hc : 0 < c),
    ∃ N' : ReLUNet din dout D,
      (∀ k : Fin (D + 2), N'.p k.val = N.p k.val) ∧
      N'.eval = N.eval ∧
      (∀ k : Fin (D + 1),
        N'.layerSSNP k = (if k.val = 0 then c else if k.val = D then N.ssnp / c else 1)) := by
  /- @proof-region region.target-node.session.10c327d9178d5b9d begin -/
  classical
  intro din dout D N hD hssnp c hc
  have ha : ∀ k, 0 < N.layerSSNP k := by
    intro k
    obtain ⟨I, J, _, _, hmax, _⟩ := ssnp_layer_maximum_5b3729fe din dout D N k
    have hnonneg : 0 ≤ N.layerSSNP k := by
      rw [hmax, ReLUNet.submatrixNorm]
      split <;> positivity
    by_contra hn
    have hz : N.layerSSNP k = 0 := by linarith
    have hp : N.ssnp = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hz
    linarith
  let a (k : ℕ) : ℝ := if hk : k < D + 1 then N.layerSSNP ⟨k, hk⟩ else 1
  have haidx (k : Fin (D + 1)) : a k.val = N.layerSSNP k := by
    simp only [a, dif_pos k.isLt]
  have hap (k : ℕ) : 0 < a k := by
    by_cases hk : k < D + 1
    · simpa only [a, dif_pos hk] using ha ⟨k, hk⟩
    · simp only [a, dif_neg hk]
      norm_num
  let P (m : ℕ) : ℝ := ∏ j ∈ Finset.range m, a j
  have hP (m : ℕ) : 0 < P m := Finset.prod_pos fun j _ => hap j
  have hstep (m : ℕ) : P (m + 1) = P m * a m := Finset.prod_range_succ a m
  have hprod : N.ssnp = P (D + 1) := by
    change (∏ k : Fin (D + 1), N.layerSSNP k) = ∏ j ∈ Finset.range (D + 1), a j
    rw [← Fin.prod_univ_eq_prod_range a]
    simp only [haidx]
  let s (m : ℕ) : ℝ := if m = 0 ∨ m = D + 1 then 1 else c / P m
  have hs (m : ℕ) : 0 < s m := by
    dsimp [s]
    split
    · norm_num
    · exact div_pos hc (hP m)
  have hs0 : s 0 = 1 := by simp [s]
  have hsout : s (D + 1) = 1 := by simp [s]
  let r (k : Fin (D + 1)) : ℝ := s (k.val + 1) / s k.val
  have hr (k : Fin (D + 1)) : 0 < r k := div_pos (hs _) (hs _)
  have hcancel (k : Fin (D + 1)) : r k * s k.val = s (k.val + 1) := by
    dsimp [r]
    field_simp [(hs k.val).ne']
  let N' : ReLUNet din dout D :=
    { p := N.p
      inputWidth := N.inputWidth
      outputWidth := N.outputWidth
      weight := fun k => r k • N.weight k
      bias := fun k i => s (k.val + 1) * N.bias k i }
  have haff (k : Fin (D + 1)) (z : Fin (N.p k.val) → ℝ)
      (i : Fin (N.p (k.val + 1))) :
      N'.affine k (fun j => s k.val * z j) i = s (k.val + 1) * N.affine k z i := by
    change (∑ j, (r k * N.weight k i j) * (s k.val * z j)) +
        s (k.val + 1) * N.bias k i =
      s (k.val + 1) * ((∑ j, N.weight k i j * z j) + N.bias k i)
    rw [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← hcancel k]
    ring
  have hhidden (x : Fin din → ℝ) (m : ℕ) (hm : m ≤ D) :
      N'.hiddenEval x m hm = fun i => s m * N.hiddenEval x m hm i := by
    induction m with
    | zero =>
      funext i
      simp [ReLUNet.hiddenEval, hs0, N']
    | succ m ih =>
      funext i
      simp only [ReLUNet.hiddenEval]
      rw [ih (by omega), haff]
      unfold relu
      rw [mul_max_of_nonneg _ _ (hs (m + 1)).le, mul_zero]
  have heval : N'.eval = N.eval := by
    funext x i
    unfold ReLUNet.eval
    rw [hhidden, haff, hsout, one_mul]
  have hadm (m : ℕ) (I : Finset (Fin (N.p m))) : N'.admissible m I ↔ N.admissible m I := by
    cases m with
    | zero => rfl
    | succ m =>
      by_cases hm : m < D
      · simp only [ReLUNet.admissible, hm, dif_pos]
        let k : Fin (D + 1) := ⟨m, by omega⟩
        have hrow (i j : Fin (N.p (m + 1))) :
            (N'.weight k i, N'.bias k i) = (-N'.weight k j, -N'.bias k j) ↔
            (N.weight k i, N.bias k i) = (-N.weight k j, -N.bias k j) := by
          constructor
          · intro h
            have hw := congrArg Prod.fst h
            have hb := congrArg Prod.snd h
            apply Prod.ext
            · funext l
              have hl := congrFun hw l
              change r k * N.weight k i l = -(r k * N.weight k j l) at hl
              change N.weight k i l = -N.weight k j l
              exact mul_left_cancel₀ (hr k).ne' (by simpa only [mul_neg] using hl)
            · change s (m + 1) * N.bias k i = -(s (m + 1) * N.bias k j) at hb
              change N.bias k i = -N.bias k j
              exact mul_left_cancel₀ (hs (m + 1)).ne' (by simpa only [mul_neg] using hb)
          · intro h
            have hw := congrArg Prod.fst h
            have hb := congrArg Prod.snd h
            apply Prod.ext
            · funext l
              have hl : N.weight k i l = -N.weight k j l := congrFun hw l
              change r k * N.weight k i l = -(r k * N.weight k j l)
              rw [hl, mul_neg]
            · change N.bias k i = -N.bias k j at hb
              change s (m + 1) * N.bias k i = -(s (m + 1) * N.bias k j)
              rw [hb, mul_neg]
        exact ⟨fun h i j hi hj hij hEq => h i j hi hj hij ((hrow i j).mpr hEq),
          fun h i j hi hj hij hEq => h i j hi hj hij ((hrow i j).mp hEq)⟩
      · simp [ReLUNet.admissible, hm]
  have hnorm (k : Fin (D + 1)) (I : Finset (Fin (N.p (k.val + 1))))
      (J : Finset (Fin (N.p k.val))) :
      N'.submatrixNorm k I J = r k * N.submatrixNorm k I J := by
    by_cases h : I = ∅ ∨ J = ∅
    · simp only [ReLUNet.submatrixNorm, if_pos h, mul_zero]
    · simp only [ReLUNet.submatrixNorm, if_neg h]
      let f := fun i : {i : Fin (N.p (k.val + 1)) // i ∈ I} => i.val
      let g := fun j : {j : Fin (N.p k.val) // j ∈ J} => j.val
      let M := (N.weight k).submatrix f g
      change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        ((r k • N.weight k).submatrix f g))‖ =
        r k * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖
      rw [Matrix.submatrix_smul]
      change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (r k • M))‖ =
        r k * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖
      rw [map_smul Matrix.toEuclideanLin (r k) M]
      have hlin : LinearMap.toContinuousLinearMap (r k • Matrix.toEuclideanLin M) =
          r k • LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) := by
        apply ContinuousLinearMap.ext
        intro x
        rfl
      rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_pos (hr k)]
  have hlayer (k : Fin (D + 1)) : N'.layerSSNP k = r k * N.layerSSNP k := by
    obtain ⟨I, J, hI, hJ, hmax, hbound⟩ := ssnp_layer_maximum_5b3729fe din dout D N k
    obtain ⟨I', J', hI', hJ', hmax', hbound'⟩ := ssnp_layer_maximum_5b3729fe din dout D N' k
    apply le_antisymm
    · rw [hmax', hnorm]
      exact mul_le_mul_of_nonneg_left (hbound I' J' ((hadm _ I').mp hI')
        ((hadm _ J').mp hJ')) (hr k).le
    · rw [hmax, ← hnorm]
      exact hbound' I J ((hadm _ I).mpr hI) ((hadm _ J).mpr hJ)
  refine ⟨N', fun _ => rfl, heval, fun k => ?_⟩
  rw [hlayer, ← haidx]
  have hsint (m : ℕ) (hm : m ≠ 0) (hm' : m ≠ D + 1) : s m = c / P m := by
    simp [s, hm, hm']
  have hklt := k.isLt
  change s (k.val + 1) / s k.val * a k.val = _
  by_cases hk0 : k.val = 0
  · rw [if_pos hk0, hsint _ (by omega) (by omega)]
    have hp1 : P (k.val + 1) = a k.val := by
      rw [hstep, hk0]
      simp [P]
    rw [hp1, show s k.val = 1 by rw [hk0, hs0], div_one]
    field_simp [(hap k.val).ne']
  · rw [if_neg hk0, hsint _ hk0 (by omega)]
    by_cases hkD : k.val = D
    · rw [if_pos hkD, show s (k.val + 1) = 1 by rw [hkD, hsout], hprod]
      rw [hkD, hstep]
      field_simp [hc.ne', (hP D).ne']
      <;> ring
    · rw [if_neg hkD, hsint _ (by omega) (by omega), hstep]
      field_simp [hc.ne', (hP k.val).ne', (hap k.val).ne']
      <;> ring
  /- @proof-region region.target-node.session.10c327d9178d5b9d end -/

end

end Statlib.Imported
