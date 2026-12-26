import Statlib.HighDim.Vocabulary.Norms
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base

open Filter MeasureTheory Topology
open scoped BigOperators
open Statlib.Imported
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

open Filter MeasureTheory Topology
open scoped BigOperators
namespace Statlib.Imported
open LocalGaussianRegret

set_option autoImplicit false in
theorem posterior_quadratic_projection_70def463 : ∀ (d : ℕ) (nu : Measure (Vec d × Vec d)) [IsProbabilityMeasure nu]
    (hT : MemLp (fun q : Vec d × Vec d => q.1) 2 nu),
    let T : Vec d × Vec d → Vec d := fun q => q.1
    let Y : Vec d × Vec d → Vec d := fun q => q.1 + q.2
    let m : Vec d × Vec d → Vec d :=
      MeasureTheory.condExp
        (MeasurableSpace.comap Y (inferInstance : MeasurableSpace (Vec d))) nu T
    MemLp m 2 nu ∧
    (∫ q, m q ∂nu) = (∫ q, T q ∂nu) ∧
    (∃ a : Vec d → Vec d, Measurable a ∧ (m =ᵐ[nu] (fun q => a (Y q)))) ∧
    (∀ M : ℝ, 0 ≤ M → (∀ᵐ q ∂nu, ‖T q‖ ≤ M) →
      ∃ a : Vec d → Vec d, Measurable a ∧ (m =ᵐ[nu] (fun q => a (Y q))) ∧
        (∀ y : Vec d, ‖a y‖ ≤ M)) ∧
    (∀ v : Vec d → Vec d, Measurable v → MemLp (fun q => v (Y q)) 2 nu →
      (∫ q, inner ℝ (T q - m q) (v (Y q)) ∂nu) = 0) ∧
    (∀ (H : Mat d) (g : Vec d → Vec d), H.transpose = H → Measurable g →
      MemLp (fun q => g (Y q)) 2 nu →
      (∫ q, quadratic H (T q - g (Y q)) ∂nu) =
        (∫ q, quadratic H (T q - m q) ∂nu) +
        (∫ q, quadratic H (m q - g (Y q)) ∂nu)) := by
  /- @proof-region region.target-node.session.2583371281a9e27e begin -/
  intro d nu hnu hT T Y m
  let S : MeasurableSpace (Vec d × Vec d) := MeasurableSpace.comap Y (inferInstance : MeasurableSpace (Vec d))
  letI : MeasurableSpace (Vec d × Vec d) := Prod.instMeasurableSpace
  have hY : @Measurable (Vec d × Vec d) (Vec d) Prod.instMeasurableSpace _ Y :=
    measurable_fst.add measurable_snd
  have hS : S ≤ (Prod.instMeasurableSpace : MeasurableSpace (Vec d × Vec d)) := hY.comap_le
  have hm : MemLp m 2 nu := hT.condExp
  have hmS : @StronglyMeasurable (Vec d × Vec d) (Vec d) _ S m :=
    stronglyMeasurable_condExp
  obtain ⟨a, ha, hma⟩ := Measurable.exists_eq_measurable_comp (f := Y) hmS.measurable
  have hInnerInt (f g : Vec d × Vec d → Vec d) (hf : MemLp f 2 nu) (hg : MemLp g 2 nu) :
      Integrable (fun q => inner ℝ (f q) (g q)) nu := by
    apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with q hq hq'
    simp only [hq, hq']
  have hOrth (V : Vec d × Vec d → Vec d)
      (hV : @Measurable (Vec d × Vec d) (Vec d) S _ V) (hV2 : MemLp V 2 nu) :
      (∫ q, inner ℝ (T q - m q) (V q) ∂nu) = 0 := by
    let F := hT.toLp T
    let G := hV2.toLp V
    have hGa : @AEStronglyMeasurable (Vec d × Vec d) (Vec d) _ S _ G nu :=
      hV.stronglyMeasurable.aestronglyMeasurable.congr hV2.coeFn_toLp.symm
    have hL := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hS F G hGa
    have hmae : (fun q => ((condExpL2 (Vec d) ℝ hS F : lpMeas (Vec d) ℝ S 2 nu) : Lp (Vec d) 2 nu) q) =ᵐ[nu] m :=
      hT.condExpL2_ae_eq_condExp (𝕜 := ℝ) hS
    have hleft : inner ℝ (↑(condExpL2 (Vec d) ℝ hS F) : Lp (Vec d) 2 nu) G =
        ∫ q, inner ℝ (m q) (V q) ∂nu := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hmae, hV2.coeFn_toLp] with q hq hq'
      change inner ℝ (((condExpL2 (Vec d) ℝ hS F : lpMeas (Vec d) ℝ S 2 nu) : Lp (Vec d) 2 nu) q) ((hV2.toLp V) q) = _
      rw [hq, hq']
    have hright : inner ℝ F G = ∫ q, inner ℝ (T q) (V q) ∂nu := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hT.coeFn_toLp, hV2.coeFn_toLp] with q hq hq'
      change inner ℝ ((hT.toLp T) q) ((hV2.toLp V) q) = _
      rw [hq, hq']
    rw [hleft, hright] at hL
    simp only [inner_sub_left]
    rw [integral_sub (hInnerInt T V hT hV2) (hInnerInt m V hm hV2), hL, sub_self]
  refine ⟨hm, integral_condExp hS, ⟨a, ha, Filter.Eventually.of_forall (congrFun hma)⟩, ?_, ?_, ?_⟩
  · intro M hM hTM
    classical
    have hb : ∀ᵐ q ∂nu, ‖m q‖ ≤ M := by
      let B : Set (Vec d × Vec d) := {q | M < ‖m q‖}
      let V := B.indicator m
      have hBS : @MeasurableSet (Vec d × Vec d) S B := by
        letI : MeasurableSpace (Vec d × Vec d) := S
        exact measurableSet_lt measurable_const hmS.measurable.norm
      have hVS : @Measurable (Vec d × Vec d) (Vec d) S _ V :=
        hmS.measurable.indicator hBS
      have hVB (q : Vec d × Vec d) (hq : M < ‖m q‖) : V q = m q :=
        Set.indicator_of_mem (show q ∈ B from hq) _
      have hVN (q : Vec d × Vec d) (hq : ‖m q‖ ≤ M) : V q = 0 :=
        Set.indicator_of_notMem (show q ∉ B from not_lt_of_ge hq) _
      let f : Vec d × Vec d → ℝ := fun q => -inner ℝ (T q - m q) (V q)
      have hpos (q : Vec d × Vec d) (ht : ‖T q‖ ≤ M) (hq : M < ‖m q‖) : 0 < f q := by
        have hc : inner ℝ (T q) (m q) ≤ ‖T q‖ * ‖m q‖ :=
          le_trans (le_abs_self _) (norm_inner_le_norm (𝕜 := ℝ) (T q) (m q))
        have hp := mul_lt_mul_of_pos_right (ht.trans_lt hq) (hM.trans_lt hq)
        dsimp only [f]
        rw [hVB q hq, inner_sub_left, real_inner_self_eq_norm_sq]
        nlinarith only [hc, hp]
      have hnon : 0 ≤ᶠ[ae nu] f := by
        filter_upwards [hTM] with q ht
        change 0 ≤ f q
        by_cases hq : M < ‖m q‖
        · exact (hpos q ht hq).le
        · dsimp only [f]
          rw [hVN q (le_of_not_gt hq)]
          simp
      have hV2 : MemLp V 2 nu := MemLp.indicator (hS B hBS) hm
      have hf : Integrable f nu := (hInnerInt (fun q => T q - m q) V (hT.sub hm) hV2).neg
      have hf0 : (∫ q, f q ∂nu) = 0 := by
        dsimp only [f]
        rw [integral_neg, hOrth V hVS hV2, neg_zero]
      have hzero := (integral_eq_zero_iff_of_nonneg_ae hnon hf).mp hf0
      filter_upwards [hTM, hzero] with q ht hz
      exact le_of_not_gt (fun hq => (ne_of_gt (hpos q ht hq)) hz)
    let s : Set (Vec d) := {y | ‖a y‖ ≤ M}
    have hs : MeasurableSet s := measurableSet_le ha.norm measurable_const
    refine ⟨s.indicator a, ha.indicator hs, ?_, ?_⟩
    · filter_upwards [hb] with q hq
      have he : m q = a (Y q) := congrFun hma q
      have hqs : Y q ∈ s := by simpa only [s, Set.mem_setOf_eq, ← he] using hq
      rw [Set.indicator_of_mem hqs, he]
    · intro y
      by_cases hy : y ∈ s
      · rw [Set.indicator_of_mem hy]
        exact hy
      · rw [Set.indicator_of_notMem hy, norm_zero]
        exact hM
  · intro v hv hv2
    exact hOrth (fun q => v (Y q)) (hv.comp (comap_measurable Y)) hv2
  · intro H g hH hg hg2
    let L : Vec d →L[ℝ] Vec d := (Matrix.toEuclideanLin H).toContinuousLinearMap
    have hL (x y : Vec d) : inner ℝ x (L y) =
        ∑ i : Fin d, ∑ j : Fin d, x.ofLp i * H i j * y.ofLp j := by
      rw [Statlib.HighDim.Vocabulary.inner_eq_sum]
      change ∑ i : Fin d, x.ofLp i * ((Matrix.toEuclideanLin H) y).ofLp i = _
      rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
      apply Finset.sum_congr rfl
      intro i hi
      change x.ofLp i * (∑ j : Fin d, H i j * y.ofLp j) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hsym (x y : Vec d) : inner ℝ y (L x) = inner ℝ x (L y) := by
      rw [hL, hL, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hji : H j i = H i j := by
        rw [← Matrix.transpose_apply H i j, hH]
      rw [hji]
      ring
    have hquad (x : Vec d) : quadratic H x = inner ℝ x (L x) := (hL x x).symm
    let R : Vec d × Vec d → Vec d := fun q => T q - m q
    let W : Vec d × Vec d → Vec d := fun q => m q - g (Y q)
    have hR : MemLp R 2 nu := hT.sub hm
    have hW : MemLp W 2 nu := hm.sub hg2
    have hWS : @Measurable (Vec d × Vec d) (Vec d) S _ W :=
      hmS.measurable.sub (hg.comp (comap_measurable Y))
    have hLW : MemLp (fun q => L (W q)) 2 nu := hW.continuousLinearMap_comp L
    have hcross : (∫ q, inner ℝ (R q) (L (W q)) ∂nu) = 0 :=
      hOrth (fun q => L (W q)) (L.continuous.measurable.comp hWS) hLW
    have hri := hInnerInt R (fun q => L (R q)) hR (hR.continuousLinearMap_comp L)
    have hwi := hInnerInt W (fun q => L (W q)) hW hLW
    have hci := hInnerInt R (fun q => L (W q)) hR hLW
    simp only [hquad]
    change (∫ q, inner ℝ (T q - g (Y q)) (L (T q - g (Y q))) ∂nu) =
      (∫ q, inner ℝ (R q) (L (R q)) ∂nu) + (∫ q, inner ℝ (W q) (L (W q)) ∂nu)
    have hexp (q : Vec d × Vec d) :
        inner ℝ (T q - g (Y q)) (L (T q - g (Y q))) =
          (inner ℝ (R q) (L (R q)) + inner ℝ (W q) (L (W q))) +
            2 * inner ℝ (R q) (L (W q)) := by
      have he : T q - g (Y q) = R q + W q := by dsimp [R, W]; abel
      rw [he, map_add, inner_add_left, inner_add_right, inner_add_right, hsym (R q) (W q)]
      ring
    simp only [hexp]
    have hsum : Integrable (fun q => inner ℝ (R q) (L (R q)) + inner ℝ (W q) (L (W q))) nu :=
      hri.add hwi
    rw [integral_add hsum (hci.const_mul 2), integral_add hri hwi,
      integral_const_mul, hcross, mul_zero, add_zero]
  /- @proof-region region.target-node.session.2583371281a9e27e end -/

end Statlib.Imported
