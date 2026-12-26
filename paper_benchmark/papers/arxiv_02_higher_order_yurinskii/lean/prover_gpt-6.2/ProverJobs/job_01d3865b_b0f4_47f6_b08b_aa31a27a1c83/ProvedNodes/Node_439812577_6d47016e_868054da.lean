import Lean
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Vocabulary
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Base
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.ProvedNodes.Node_252045245_1532614a_3cef9f50
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.ProvedNodes.Node_773232376_e46b03aa_8616fa6c

namespace PaperProofTasks.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem gaussian_lp_tail_6d47016e : ∀ (d : ℕ) (hd : 0 < d)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (t : ℝ) (ht : 0 ≤ t),
    let gauss : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
    gauss.real {z : Fin d → ℝ | yurinskiiPhi p d t < yurinskiiNormP p z} ≤
      Real.exp (-(t ^ (2 : ℕ)) / 2) := by
  /- @proof-region region.target-node.session.bfffe8b1d2fb88ed begin -/
  intro d hd p hp t ht gauss
  let Lr : ℝ := if p < 2 then Real.rpow (d : ℝ) (1 / p.toReal - 1 / 2) else 1
  have hLr : 0 < Lr := by
    dsimp [Lr]
    split_ifs <;> positivity
  let L : NNReal := ⟨Lr, hLr.le⟩
  have hL : 0 < L := hLr
  have hPhi : yurinskiiPhi p d t = yurinskiiPsi p d + (L : ℝ) * t := by
    by_cases hpTop : p = ⊤
    · subst p
      simp [yurinskiiPhi, yurinskiiPsi, L, Lr]
    · by_cases hpTwo : p < 2 <;> simp [yurinskiiPhi, yurinskiiPsi, hpTop, L, Lr, hpTwo]
  have hmean : (∫ z, yurinskiiNormP p z ∂gauss) ≤ yurinskiiPsi p d := by
    have hm := statopia_math_node_252045245_1532614a d hd
    by_cases hpTop : p = ⊤
    · subst p
      exact hm.2
    · exact hm.1 p hp (lt_top_iff_ne_top.mpr hpTop)
  let Z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x => yurinskiiNormP p x.ofLp
  have hmZ : Measurable Z := (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  have hZ : IdentDistrib Z (fun x : EuclideanSpace ℝ (Fin d) => x) gauss
      (Measure.map (⇑(PiLp.uniformEquiv 2 (fun _ : Fin d => ℝ)).symm)
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) := by
    refine ⟨hmZ.aemeasurable, measurable_id.aemeasurable, ?_⟩
    change Measure.map Z gauss = Measure.map id (Measure.map Z gauss)
    rw [Measure.map_id]
  letI : Fact (1 ≤ p) := ⟨hp⟩
  let T : EuclideanSpace ℝ (Fin d) → PiLp p (fun _ : Fin d => ℝ) :=
    fun x => WithLp.toLp p x.ofLp
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hp0 (hpTop : p ≠ ⊤) : 0 < p.toReal := ENNReal.toReal_pos (by
    intro e
    rw [e] at hp
    norm_num at hp) hpTop
  have hrepr (x : EuclideanSpace ℝ (Fin d)) : h x = ‖T x‖ := by
    by_cases hpTop : p = ⊤
    · subst p
      change ‖x.ofLp‖ = ‖WithLp.toLp ⊤ x.ofLp‖
      apply le_antisymm
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
          (fun i => PiLp.norm_apply_le (WithLp.toLp ⊤ x.ofLp) i)
      · rw [PiLp.norm_eq_ciSup]
        exact ciSup_le fun i => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).1 le_rfl i
    · simp only [h, yurinskiiNormP, if_neg hpTop, T, PiLp.norm_eq_sum (hp0 hpTop),
        Real.norm_eq_abs]
      rfl
  have hbound (x : EuclideanSpace ℝ (Fin d)) : ‖T x‖ ≤ (L : ℝ) * ‖x‖ := by
    by_cases hpTop : p = ⊤
    · subst p
      change ‖WithLp.toLp ⊤ x.ofLp‖ ≤ Lr * ‖x‖
      simp only [Lr, not_top_lt, if_false, one_mul, PiLp.norm_eq_ciSup]
      exact ciSup_le fun i => PiLp.norm_apply_le x i
    · have hpr := hp0 hpTop
      let a : Fin d → ℝ := fun i => ‖x.ofLp i‖
      have ha (i : Fin d) : 0 ≤ a i := norm_nonneg _
      have ha_le (i : Fin d) : a i ≤ ‖x‖ := PiLp.norm_apply_le x i
      have hx : ‖x‖ = (∑ i, a i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        simpa only [Nat.cast_ofNat] using (Real.rpow_natCast (a i) 2).symm
      have hsum : 0 ≤ ∑ i, a i ^ (2 : ℝ) := by positivity
      have hsq : ∑ i, a i ^ (2 : ℝ) = ‖x‖ ^ (2 : ℝ) := by
        rw [hx, ← Real.rpow_mul hsum]
        norm_num
      have htwoTop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
      have hTwoIff : p.toReal < 2 ↔ p < 2 := by
        simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_lt_toReal hpTop htwoTop
      change ‖WithLp.toLp p x.ofLp‖ ≤ Lr * ‖x‖
      rw [PiLp.norm_eq_sum hpr]
      change (∑ i, a i ^ p.toReal) ^ (1 / p.toReal) ≤ Lr * ‖x‖
      by_cases hpTwo : p < 2
      · have hlt := hTwoIff.mpr hpTwo
        have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
        let u := 2 / p.toReal
        let v := Real.conjExponent u
        have hu : 1 < u := by
          dsimp [u]
          rw [lt_div_iff₀ hpr, one_mul]
          exact hlt
        have huv : u.HolderConjugate v := Real.HolderConjugate.conjExponent hu
        have hinvu : 1 / u = p.toReal / 2 := by
          dsimp [u]
          field_simp
        have hv : (1 / v) * (1 / p.toReal) = 1 / p.toReal - 1 / 2 := by
          have he := Real.HolderConjugate.inv_add_inv_eq_one huv
          rw [← one_div, ← one_div, hinvu] at he
          have he' : 1 / v = 1 - p.toReal / 2 := by linarith only [he]
          rw [he']
          field_simp
        have ha_u (i : Fin d) : (a i ^ p.toReal) ^ u = a i ^ (2 : ℝ) := by
          rw [← Real.rpow_mul (ha i)]
          congr 1
          dsimp [u]
          field_simp
        have hHolder : ∑ i, a i ^ p.toReal ≤
            (∑ i, a i ^ (2 : ℝ)) ^ (1 / u) * (d : ℝ) ^ (1 / v) := by
          have hh := Real.inner_le_Lp_mul_Lq Finset.univ
            (fun i : Fin d => a i ^ p.toReal) (fun _ => (1 : ℝ)) huv
          simpa only [mul_one, abs_one, Real.one_rpow, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_of_nonneg (Real.rpow_nonneg (ha _) _),
            ha_u] using hh
        have hprod := Real.rpow_le_rpow (by positivity : 0 ≤ ∑ i, a i ^ p.toReal)
          hHolder (by positivity : 0 ≤ 1 / p.toReal)
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hsum,
          ← Real.rpow_mul hdR.le, hv] at hprod
        have hu' : (1 / u) * (1 / p.toReal) = 1 / 2 := by
          rw [hinvu]
          field_simp
        rw [hu', ← hx, mul_comm] at hprod
        simpa only [Lr, if_pos hpTwo] using hprod
      · have hge : 2 ≤ p.toReal := le_of_not_gt (fun h' => hpTwo (hTwoIff.mp h'))
        have hh (i : Fin d) : a i ^ p.toReal ≤ a i ^ (2 : ℝ) * ‖x‖ ^ (p.toReal - 2) := by
          have he : p.toReal = 2 + (p.toReal - 2) := by ring
          conv_lhs => rw [he]
          rw [Real.rpow_add_of_nonneg (ha i) (by norm_num) (sub_nonneg.mpr hge)]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (ha i) (ha_le i) (sub_nonneg.mpr hge)) (by positivity)
        have hsum_le : ∑ i, a i ^ p.toReal ≤ ‖x‖ ^ p.toReal := calc
          _ ≤ ∑ i, (a i ^ (2 : ℝ) * ‖x‖ ^ (p.toReal - 2)) :=
            Finset.sum_le_sum fun i _ => hh i
          _ = ‖x‖ ^ p.toReal := by
            rw [← Finset.sum_mul, hsq, ← Real.rpow_add_of_nonneg (norm_nonneg x)
              (by norm_num) (sub_nonneg.mpr hge)]
            congr 1
            ring
        have hm := Real.rpow_le_rpow (by positivity : 0 ≤ ∑ i, a i ^ p.toReal)
          hsum_le (by positivity : 0 ≤ 1 / p.toReal)
        have he : p.toReal * (1 / p.toReal) = 1 := by field_simp
        rw [← Real.rpow_mul (norm_nonneg x), he, Real.rpow_one] at hm
        simpa only [Lr, if_neg hpTwo, one_mul] using hm
  have hLip : LipschitzWith L h := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    calc
      ‖h x - h y‖ = |‖T x‖ - ‖T y‖| := by rw [Real.norm_eq_abs, hrepr, hrepr]
      _ ≤ ‖T x - T y‖ := abs_norm_sub_norm_le _ _
      _ = ‖T (x - y)‖ := by simp only [T, WithLp.ofLp_sub, WithLp.toLp_sub]
      _ ≤ (L : ℝ) * ‖x - y‖ := hbound _
  have hc := statopia_math_node_773232376_e46b03aa gauss d hd Z hZ h L hL hLip t ht
  have hsub : {z : Fin d → ℝ | yurinskiiPhi p d t < yurinskiiNormP p z} ⊆
      {z : Fin d → ℝ | (∫ x, h (Z x) ∂gauss) + (L : ℝ) * t < h (Z z)} := by
    intro z hz
    change yurinskiiPhi p d t < yurinskiiNormP p z at hz
    change (∫ x, yurinskiiNormP p x ∂gauss) + (L : ℝ) * t < yurinskiiNormP p z
    rw [hPhi] at hz
    linarith only [hmean, hz]
  exact (measureReal_mono hsub).trans hc
  /- @proof-region region.target-node.session.bfffe8b1d2fb88ed end -/

end Statlib.Imported

