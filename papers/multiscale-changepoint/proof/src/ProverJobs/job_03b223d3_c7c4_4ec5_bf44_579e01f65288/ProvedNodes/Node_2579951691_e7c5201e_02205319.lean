import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem brownian_scan_ereal_nonneg_e7c5201e : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (Q : ProbabilityMeasure Omega) (B : ℝ≥0 → Omega → ℝ)
    (hB : T21StandardBrownian (Q : Measure Omega) B)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1),
    ∀ᵐ (w : Omega) ∂(Q : Measure Omega),
      (0 : EReal) ≤ sSup {z : EReal | ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧
        z = ((|B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) -
          Real.sqrt (2 * Real.log (Real.exp 1 / (t - s)))) : ℝ)} := by
  /- @proof-region region.target-node.session.3a661fbc7df8d9c0 begin -/
  intro Omega _ Q B hB a b ha hab hb
  let S : Omega → EReal := fun w => sSup {z : EReal | ∃ s t : ℝ,
    a ≤ s ∧ s < t ∧ t ≤ b ∧ z = ((|B t.toNNReal w - B s.toNNReal w| /
      Real.sqrt (t - s) - Real.sqrt (2 * Real.log (Real.exp 1 / (t - s)))) : ℝ)}
  change ∀ᵐ w ∂(Q : Measure Omega), (0 : EReal) ≤ S w
  have hscore (w : Omega) (s t : ℝ) (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) :
      ((|B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) -
        Real.sqrt (2 * Real.log (Real.exp 1 / (t - s))) : ℝ) : EReal) ≤ S w := by
    apply le_sSup
    exact ⟨s, t, hs, hst, ht, rfl⟩
  let L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let d (m : ℕ) : ℝ := L / (m + 1 : ℕ)
  have hd (m : ℕ) : 0 < d m := by
    dsimp [d]
    positivity
  let T (m : ℕ) (i : Fin (m + 1 + 1)) : ℝ := a + (i.val : ℝ) * d m
  have hTa (m : ℕ) (i : Fin (m + 1 + 1)) : a ≤ T m i := by
    dsimp [T]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hd m).le)
  have hTb (m : ℕ) (i : Fin (m + 1 + 1)) : T m i ≤ b := by
    have hi : (i.val : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show i.val ≤ m + 1 by omega)
    have he : ((m + 1 : ℕ) : ℝ) * d m = L := by
      dsimp [d]
      have hn : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hh := mul_le_mul_of_nonneg_right hi (hd m).le
    rw [he] at hh
    dsimp [T]
    dsimp [L] at hh
    linarith
  have hT (m : ℕ) : StrictMono (T m) := by
    intro i j hij
    have hh : (i.val : ℝ) < j.val := by exact_mod_cast hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right hh (hd m)) a
  have hstep (m : ℕ) (i : Fin (m + 1)) :
      T m i.succ - T m i.castSucc = d m := by
    simp [T]
    ring
  let time (m : ℕ) (i : Fin (m + 1 + 1)) : ℝ≥0 := (T m i).toNNReal
  have htime (m : ℕ) (i : Fin (m + 1 + 1)) : (time m i : ℝ) = T m i := by
    exact Real.coe_toNNReal _ (ha.trans (hTa m i))
  have hmono (m : ℕ) : StrictMono (time m) := by
    intro i j hij
    change (time m i : ℝ) < (time m j : ℝ)
    rw [htime, htime]
    exact hT m hij
  let X (m : ℕ) (i : Fin (m + 1)) (w : Omega) : ℝ :=
    B (time m i.succ) w - B (time m i.castSucc) w
  have hXm (m : ℕ) (i : Fin (m + 1)) : Measurable (X m i) :=
    (hB.measurable_eval _).sub (hB.measurable_eval _)
  have hXi (m : ℕ) : iIndepFun (X m) (Q : Measure Omega) :=
    hB.independent_increments _ _ (hmono m)
  have hXlaw (m : ℕ) (i : Fin (m + 1)) :
      Measure.map (X m i) (Q : Measure Omega) = gaussianReal 0 (d m).toNNReal := by
    have hlt : i.castSucc < i.succ := by change i.val < i.val + 1; omega
    have he : time m i.succ - time m i.castSucc = (d m).toNNReal := by
      apply Subtype.ext
      change ((time m i.succ - time m i.castSucc : ℝ≥0) : ℝ) = ((d m).toNNReal : ℝ)
      rw [NNReal.coe_sub (hmono m hlt).le, htime, htime, Real.coe_toNNReal _ (hd m).le]
      exact hstep m i
    rw [← he]
    exact hB.increment_law _ _ (hmono m hlt)
  let Z (m : ℕ) (i : Fin (m + 1)) (w : Omega) := X m i w * (Real.sqrt (d m))⁻¹
  have hZm (m : ℕ) (i : Fin (m + 1)) : Measurable (Z m i) :=
    (hXm m i).mul measurable_const
  have hZi (m : ℕ) : iIndepFun (Z m) (Q : Measure Omega) :=
    (hXi m).comp (fun _ (x : ℝ) => x * (Real.sqrt (d m))⁻¹)
      (fun _ => measurable_id.mul measurable_const)
  have hZlaw (m : ℕ) (i : Fin (m + 1)) :
      Measure.map (Z m i) (Q : Measure Omega) = gaussianReal 0 1 := by
    let c := (Real.sqrt (d m))⁻¹
    change Measure.map ((fun x : ℝ => x * c) ∘ X m i) (Q : Measure Omega) = _
    have hc : Measurable (fun x : ℝ => x * c) := measurable_id.mul measurable_const
    rw [← Measure.map_map hc (hXm m i), hXlaw, gaussianReal_map_mul_const, mul_zero]
    congr 1
    apply Subtype.ext
    change c ^ 2 * ((d m).toNNReal : ℝ) = 1
    rw [Real.coe_toNNReal _ (hd m).le]
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (hd m).le]
    field_simp [(hd m).ne']
  let v (m : ℕ) := Real.sqrt (2 * Real.log (Real.exp 1 / d m))
  have hgrid (m : ℕ) (i : Fin (m + 1)) (w : Omega) :
      ((Z m i w - v m : ℝ) : EReal) ≤ S w := by
    have hlt : i.castSucc < i.succ := by change i.val < i.val + 1; omega
    have hh := hscore w _ _ (hTa m i.castSucc) (hT m hlt) (hTb m i.succ)
    rw [hstep] at hh
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hh
    change Z m i w - v m ≤ |X m i w| / Real.sqrt (d m) - v m
    apply sub_le_sub_right
    rw [show Z m i w = X m i w / Real.sqrt (d m) by simp [Z, div_eq_mul_inv]]
    exact div_le_div_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
  let G := gaussianReal 0 1
  let q (u : ℝ) := G.real (Set.Ioi u)
  have hprob (eps : ℝ) (m : ℕ) :
      (Q : Measure Omega).real {w | ∀ i, Z m i w ≤ v m - eps} ≤
        Real.exp (-(((m + 1 : ℕ) : ℝ) * q (v m - eps))) := by
    let u := v m - eps
    have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hZi m))
      Finset.univ (sets := fun _ => Set.Iic u) (fun _ _ => measurableSet_Iic)
    have hm (i : Fin (m + 1)) :
        (Q : Measure Omega) (Z m i ⁻¹' Set.Iic u) = G (Set.Iic u) := by
      rw [← Measure.map_apply (hZm m i) measurableSet_Iic, hZlaw]
    simp only [hm, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    have he : (⋂ i ∈ (Finset.univ : Finset (Fin (m + 1))), Z m i ⁻¹' Set.Iic u) =
        {w | ∀ i, Z m i w ≤ u} := by ext w; simp [Set.mem_Iic]
    rw [he] at h
    have hcomp := measureReal_add_measureReal_compl (μ := G)
      (measurableSet_Iic (a := u))
    rw [Set.compl_Iic, probReal_univ] at hcomp
    have hc : G.real (Set.Iic u) ≤ Real.exp (-q u) := by
      have hh := Real.add_one_le_exp (-q u)
      change G.real (Set.Iic u) + q u = 1 at hcomp
      linarith
    change ((Q : Measure Omega) {w | ∀ i, Z m i w ≤ u}).toReal ≤ _
    rw [h, ENNReal.toReal_pow, ← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hc _
  have hlimit (eps : ℝ) (heps : 0 < eps) :
      Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * q (v m - eps)) atTop atTop := by
    let c := (Real.sqrt (2 * Real.pi))⁻¹
    have hc : 0 < c := by dsimp [c]; positivity
    have hpdf (x : ℝ) : gaussianPDFReal 0 1 x = c * Real.exp (-(x ^ 2) / 2) := by
      norm_num [gaussianPDFReal_def, c]
    have htail (u : ℝ) (hu : 0 ≤ u) :
        eps / 2 * (c * Real.exp (-((u + eps / 2) ^ 2) / 2)) ≤ q u := by
      let I := Set.Ioc u (u + eps / 2)
      let k := c * Real.exp (-((u + eps / 2) ^ 2) / 2)
      have hlen : u + eps / 2 - u = eps / 2 := by ring
      have hvol : volume I = ENNReal.ofReal (eps / 2) := by
        change volume (Set.Ioc _ _) = _
        rw [Real.volume_Ioc, hlen]
      have hint : (∫ x in I, k) ≤ ∫ x in I, gaussianPDFReal 0 1 x := by
        refine setIntegral_mono_on (integrableOn_const (hvol ▸ ENNReal.ofReal_ne_top))
          (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc ?_
        intro x hx
        have hux : u < x := hx.1
        have hxr : x ≤ u + eps / 2 := hx.2
        have hx0 : 0 ≤ x := hu.trans hux.le
        have hsq := pow_le_pow_left₀ hx0 hxr 2
        rw [hpdf]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc.le
      have hint' : eps / 2 * k ≤ G.real I := by
        change eps / 2 * k ≤ (gaussianReal 0 1 I).toReal
        rw [gaussianReal_apply_eq_integral 0 one_ne_zero I,
          ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))]
        rw [setIntegral_const, Measure.real_def, hvol,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ eps / 2)] at hint
        exact hint
      exact hint'.trans (measureReal_mono (show I ⊆ Set.Ioi u from fun _ hx => hx.1)
        (measure_ne_top _ _))
    let A (m : ℕ) := Real.exp 1 / d m
    have hA (m : ℕ) : A m = (Real.exp 1 / L) * ((m + 1 : ℕ) : ℝ) := by
      dsimp [A, d]
      rw [div_div_eq_mul_div, div_mul_eq_mul_div]
    have hAn : Tendsto A atTop atTop := by
      have hn : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      rw [show A = (fun m : ℕ => (Real.exp 1 / L) * ((m + 1 : ℕ) : ℝ)) from funext hA]
      exact hn.const_mul_atTop (div_pos (Real.exp_pos 1) hL)
    have hv : Tendsto v atTop atTop :=
      Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp hAn).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2))
    let K := eps / 2 * c * (L / Real.exp 1) * Real.exp (-(eps ^ 2) / 8)
    have hK : 0 < K := by dsimp [K]; positivity
    have hKlim : Tendsto (fun m : ℕ => K * Real.exp (eps / 2 * v m)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (hv.const_mul_atTop (by positivity : 0 < eps / 2))).const_mul_atTop hK
    refine tendsto_atTop_mono' atTop ?_ hKlim
    filter_upwards [tendsto_atTop.mp hAn 1, tendsto_atTop.mp hv eps] with m hmA hmv
    have hs : v m ^ 2 = 2 * Real.log (A m) :=
      Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg hmA))
    have hcancel : ((m + 1 : ℕ) : ℝ) * Real.exp (-Real.log (A m)) = L / Real.exp 1 := by
      rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le zero_lt_one hmA), hA]
      have hn : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hL.ne', (Real.exp_pos 1).ne', hn]
    have hsplit : -(((v m - eps) + eps / 2) ^ 2) / 2 =
        -Real.log (A m) + (-(eps ^ 2) / 8 + eps / 2 * v m) := by
      nlinarith only [hs]
    have hbound := mul_le_mul_of_nonneg_left (htail (v m - eps) (sub_nonneg.mpr hmv))
      (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ))
    refine le_trans (le_of_eq ?_) hbound
    rw [hsplit, Real.exp_add, Real.exp_add]
    dsimp [K]
    rw [← hcancel]
    ring
  have hae (n : ℕ) : ∀ᵐ w ∂(Q : Measure Omega),
      (((-(1 / ((n + 1 : ℕ) : ℝ))) : ℝ) : EReal) < S w := by
    let eps : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
    have hp : 0 < eps := by dsimp [eps]; positivity
    let F : Set Omega := {w | ¬ ((-eps : ℝ) : EReal) < S w}
    have hsub (m : ℕ) : F ⊆ {w | ∀ i, Z m i w ≤ v m - eps} := by
      intro w hw i
      have hh : S w ≤ ((-eps : ℝ) : EReal) := le_of_not_gt hw
      have he := EReal.coe_le_coe_iff.mp ((hgrid m i w).trans hh)
      linarith
    have ht : Tendsto (fun m : ℕ => Real.exp (-(((m + 1 : ℕ) : ℝ) * q (v m - eps))))
        atTop (nhds 0) := by
      apply Real.tendsto_exp_atBot.comp
      apply tendsto_atBot.mpr
      intro r
      filter_upwards [tendsto_atTop.mp (hlimit eps hp) (-r)] with m hm
      exact neg_le.mp hm
    have hle : (Q : Measure Omega).real F ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun m =>
        (measureReal_mono (hsub m) (measure_ne_top _ _)).trans (hprob eps m))
    apply MeasureTheory.ae_iff.mpr
    have hz : ((Q : Measure Omega) F).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
  filter_upwards [ae_all_iff.mpr hae] with w hw
  by_contra hn
  obtain ⟨y, hy, hy0⟩ := EReal.exists_between_coe_real (lt_of_not_ge hn)
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hy0
  have hypos : 0 < -y := neg_pos.mpr hy0
  obtain ⟨n, hn'⟩ := exists_nat_gt (1 / -y)
  have hnp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hh : 1 / ((n + 1 : ℕ) : ℝ) < -y := by
    apply (one_div_lt hnp hypos).mpr
    exact hn'.trans (by exact_mod_cast Nat.lt_succ_self n)
  have hc : (y : EReal) < (((-(1 / ((n + 1 : ℕ) : ℝ))) : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by linarith)
  exact (hy.trans (hc.trans (hw n))).false
  /- @proof-region region.target-node.session.3a661fbc7df8d9c0 end -/

end Statlib.Imported

