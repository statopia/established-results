import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_2070298603_29fabf4c_35e1fdbe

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
theorem brownian_unit_scores_bdd_above_1e105f96 : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (Q : ProbabilityMeasure Omega) (B : ℝ≥0 → Omega → ℝ)
    (hB : T21StandardBrownian (Q : Measure Omega) B),
    ∀ᵐ w : Omega ∂(Q : Measure Omega),
      ∃ C : ℝ, ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
        |B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) -
          Real.sqrt (2 * Real.log (Real.exp 1 / (t - s))) ≤ C := by
  /- @proof-region region.target-node.session.ac4431c2e71523e3 begin -/
  intro Omega _ Q B hB
  let P : Measure Omega := Q
  let time (n : ℕ) (i : ℕ) : ℝ≥0 := (i : ℝ≥0) / (n : ℝ≥0)
  let D (n : ℕ) (i : Fin n) (w : Omega) := B (time n (i.val + 1)) w - B (time n i.val) w
  let X (n : ℕ) (i : Fin n) (w : Omega) := Real.sqrt (n : ℝ) * D n i w
  have hnpos (n : ℕ) (i : Fin n) : 0 < n := Nat.zero_lt_of_lt i.isLt
  have htmono (n : ℕ) (hn : 0 < n) : StrictMono (fun i : Fin (n + 1) => time n i.val) := by
    intro i j hij
    change (i.val : ℝ≥0) / (n : ℝ≥0) < (j.val : ℝ≥0) / (n : ℝ≥0)
    exact (div_lt_div_iff_of_pos_right (by exact_mod_cast hn)).2 (by exact_mod_cast hij)
  have hDm (n : ℕ) (i : Fin n) : Measurable (D n i) :=
    (hB.measurable_eval _).sub (hB.measurable_eval _)
  have hXm (n : ℕ) (i : Fin n) : Measurable (X n i) := measurable_const.mul (hDm n i)
  have hscale (n : ℕ) : Measurable (fun x : ℝ => Real.sqrt (n : ℝ) * x) :=
    measurable_const.mul measurable_id
  have hXi (n : ℕ) (hn : 0 < n) : iIndepFun (X n) P := by
    exact (hB.independent_increments n (fun i : Fin (n + 1) => time n i.val) (htmono n hn)).comp
      (γ := fun _ => ℝ) (fun _ => fun x : ℝ => Real.sqrt (n : ℝ) * x) (fun _ => hscale n)
  have hLaw (n : ℕ) (i : Fin n) : Measure.map (X n i) P = gaussianReal 0 1 := by
    have hn := hnpos n i
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
    have hlt : time n i.val < time n (i.val + 1) := by
      exact htmono n hn (show i.castSucc < i.succ from Nat.lt_succ_self i.val)
    change Measure.map ((fun x : ℝ => Real.sqrt (n : ℝ) * x) ∘ D n i) P = _
    rw [← Measure.map_map (hscale n) (hDm n i)]
    rw [show Measure.map (D n i) P = gaussianReal 0 (time n (i.val + 1) - time n i.val) from
      hB.increment_law _ _ hlt, gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply Subtype.ext
    change (Real.sqrt (n : ℝ)) ^ 2 * ↑(time n (i.val + 1) - time n i.val) = (1 : ℝ)
    rw [Real.sq_sqrt hnr.le, NNReal.coe_sub hlt.le]
    change (n : ℝ) * (((i.val + 1 : ℕ) : ℝ) / (n : ℝ) - (i.val : ℝ) / (n : ℝ)) = 1
    push_cast
    field_simp
    <;> ring
  let r (n : ℕ) := Real.sqrt (n : ℝ)
  have hr (n : ℕ) (hn : 0 < n) : 0 < r n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hrate : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (3 : ℕ) / r n) atTop (𝓝 0) := by
    simpa only [r, Real.sqrt_eq_rpow, ← Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : 0 < (1 / 2 : ℝ))).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hMom (n : ℕ) (i : Fin n) : (∫ w, X n i w ∂P) = 0 ∧ variance (X n i) P = 1 := by
    have hm := (hXm n i).aemeasurable (μ := P)
    have hi := integral_map (f := fun x : ℝ => x) hm measurable_id.aestronglyMeasurable
    have hv := variance_map (X := id) measurable_id.aemeasurable hm
    rw [hLaw n i] at hi hv
    constructor
    · rw [← hi, integral_id_gaussianReal]
    · change variance (id ∘ X n i) P = 1
      rw [← hv, variance_id_gaussianReal]
      norm_num
  have hExp (n : ℕ) (i : Fin n) (t : ℝ) (_ : |t| ≤ 1) :
      Integrable (fun w => Real.exp (t * X n i w)) P ∧
        |cgf (X n i) P t - t ^ (2 : ℕ) / 2| ≤ 1 * |t| ^ (3 : ℕ) := by
    constructor
    · have hm : Measurable (fun x : ℝ => Real.exp (t * x)) := by fun_prop
      apply (integrable_map_measure hm.aestronglyMeasurable (hXm n i).aemeasurable).1
      rw [hLaw n i]
      exact integrable_exp_mul_gaussianReal t
    · rw [cgf_gaussianReal (hLaw n i)]
      simp
  let block (n : ℕ) (_ : Fin n) : Fin 1 := 0
  let E (n : ℕ) (δ : ℝ) : Set Omega :=
    {w | ∃ i k : Fin n, i ≤ k ∧ block n i = block n k ∧
      let len : ℝ := ((k.val - i.val + 1 : ℕ) : ℝ)
      r n ≤ len ∧ len ≤ δ * (n : ℝ) ∧
        1 < |(Finset.Icc i k).sum (fun l : Fin n => X n l w)| / Real.sqrt len -
          Real.sqrt (2 * Real.log (Real.exp 1 / (len / (n : ℝ))))}
  have htail : Tendsto (fun δ : ℝ => limsup (fun n : ℕ => P.real (E n δ)) atTop)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
    obtain ⟨J, q, -, h⟩ := short_scale_band_bound_29fabf4c 1 (by decide) 1 1
      (by norm_num) (by norm_num) 1 (by norm_num)
    obtain ⟨N, -, hN⟩ := h r hr hrate
    exact (hN Q X block (fun _ _ _ _ => le_rfl) hXm hXi
      (fun n i k _ => (hLaw n i).trans (hLaw n k).symm) hMom hExp).2
  let H (w : Omega) (s t : ℝ) :=
    |B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) -
      Real.sqrt (2 * Real.log (Real.exp 1 / (t - s)))
  have hEm (n : ℕ) (δ : ℝ) : MeasurableSet (E n δ) := by
    classical
    let A (i k : Fin n) : Set Omega :=
      {w | i ≤ k ∧ block n i = block n k ∧
        let len : ℝ := ((k.val - i.val + 1 : ℕ) : ℝ)
        r n ≤ len ∧ len ≤ δ * (n : ℝ) ∧
          1 < |(Finset.Icc i k).sum (fun l : Fin n => X n l w)| / Real.sqrt len -
            Real.sqrt (2 * Real.log (Real.exp 1 / (len / (n : ℝ))))}
    have heq : E n δ = ⋃ i, ⋃ k, A i k := by
      ext w
      simp only [Set.mem_iUnion]
      rfl
    rw [heq]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k => ?_
    let len : ℝ := ((k.val - i.val + 1 : ℕ) : ℝ)
    have hm : Measurable (fun w => (Finset.Icc i k).sum (fun l : Fin n => X n l w)) :=
      Finset.measurable_fun_sum _ (fun l _ => hXm n l)
    by_cases hc : i ≤ k ∧ block n i = block n k ∧ r n ≤ len ∧ len ≤ δ * (n : ℝ)
    · have he : A i k = {w | 1 < |(Finset.Icc i k).sum (fun l : Fin n => X n l w)| /
          Real.sqrt len - Real.sqrt (2 * Real.log (Real.exp 1 / (len / (n : ℝ))))} := by
        ext w
        change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
        exact ⟨fun h => h.2.2.2.2, fun h => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h⟩⟩
      rw [he]
      exact measurableSet_lt measurable_const ((hm.abs.div_const _).sub_const _)
    · have he : A i k = ∅ := by
        ext w
        change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ False
        exact ⟨fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, False.elim⟩
      rw [he]
      exact MeasurableSet.empty
  have hsum (n : ℕ) (i k : Fin n) (hik : i ≤ k) (w : Omega) :
      (Finset.Icc i k).sum (fun l : Fin n => X n l w) =
        Real.sqrt (n : ℝ) * (B (time n (k.val + 1)) w - B (time n i.val) w) := by
    classical
    simp only [X, D, ← Finset.mul_sum]
    congr 1
    have h := Finset.sum_image (f := fun l : ℕ => B (time n (l + 1)) w - B (time n l) w)
      (s := Finset.Icc i k) (g := Fin.val) (fun _ _ _ _ h => Fin.ext h)
    rw [Fin.finsetImage_val_Icc] at h
    rw [← h, ← Finset.Ico_succ_right_eq_Icc i.val k.val]
    exact Finset.sum_Ico_sub (fun l : ℕ => B (time n l) w)
      (m := i.val) (n := k.val + 1) (Nat.le_trans hik (Nat.le_succ _))
  let grid (n i : ℕ) : ℝ := (time n i : ℝ)
  have hgrid (n : ℕ) (i k : Fin n) (hik : i ≤ k) (w : Omega) :
      let len : ℝ := ((k.val - i.val + 1 : ℕ) : ℝ)
      grid n (k.val + 1) - grid n i.val = len / (n : ℝ) ∧
        H w (grid n i.val) (grid n (k.val + 1)) =
          |(Finset.Icc i k).sum (fun l : Fin n => X n l w)| / Real.sqrt len -
            Real.sqrt (2 * Real.log (Real.exp 1 / (len / (n : ℝ)))) := by
    let len : ℝ := ((k.val - i.val + 1 : ℕ) : ℝ)
    change grid n (k.val + 1) - grid n i.val = len / (n : ℝ) ∧ _
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hnpos n i
    have hl : 0 < len := by dsimp [len]; positivity
    have hgap : grid n (k.val + 1) - grid n i.val = len / (n : ℝ) := by
      change ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) - (i.val : ℝ) / (n : ℝ) = len / (n : ℝ)
      dsimp [len]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (show i.val ≤ k.val from hik), ← sub_div]
      congr 1
      ring
    refine ⟨hgap, ?_⟩
    unfold H
    rw [hgap, hsum n i k hik, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div hl.le]
    simp only [grid, Real.toNNReal_coe]
    have hnz : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hnr).ne'
    have hlz : Real.sqrt len ≠ 0 := (Real.sqrt_pos.2 hl).ne'
    change |B (time n (k.val + 1)) w - B (time n i.val) w| / (Real.sqrt len / Real.sqrt (n : ℝ)) - _ =
      Real.sqrt (n : ℝ) * |B (time n (k.val + 1)) w - B (time n i.val) w| / Real.sqrt len - _
    congr 1
    field_simp
    <;> ring
  let f (u : ℝ) (n : ℕ) : ℕ := ⌊u * (n : ℝ)⌋₊
  have hf (u : ℝ) (hu : 0 ≤ u) : Tendsto (fun n : ℕ => grid n (f u n)) atTop (𝓝 u) := by
    exact (tendsto_nat_floor_mul_div_atTop hu).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hf_le (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (n : ℕ) : f u n ≤ n := by
    have hh := Nat.floor_le (show 0 ≤ u * (n : ℝ) by positivity)
    have hmul : u * (n : ℝ) ≤ (n : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    simpa only [f, Nat.cast_le] using hh.trans hmul
  have hcut : Tendsto (fun n : ℕ => r n / (n : ℝ)) atTop (𝓝 0) := by
    have hv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hv
    rw [Real.sqrt_zero] at hs
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    change Real.sqrt ((n : ℝ)⁻¹) = Real.sqrt (n : ℝ) / (n : ℝ)
    rw [← one_div, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    field_simp [hn'.ne', (Real.sqrt_pos.2 hn').ne']
    nlinarith [Real.sq_sqrt hn'.le]
  let F (δ : ℝ) : Set Omega := {w | ∀ᶠ n in atTop, w ∈ E n δ}
  have hshort (w : Omega) (hw : Continuous (fun t : ℝ≥0 => B t w))
      (δ s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (hd : t - s < δ)
      (hscore : 1 < H w s t) : w ∈ F δ := by
    let gs (n : ℕ) := grid n (f s n)
    let gt (n : ℕ) := grid n (f t n)
    have hgs : Tendsto gs atTop (𝓝 s) := hf s hs
    have hgt : Tendsto gt atTop (𝓝 t) := hf t (hs.trans hst.le)
    have hgap : Tendsto (fun n => gt n - gs n) atTop (𝓝 (t - s)) := hgt.sub hgs
    have hgpos : 0 < t - s := sub_pos.mpr hst
    have hBC : Continuous (fun u : ℝ => B u.toNNReal w) := hw.comp continuous_real_toNNReal
    have hnum : Tendsto (fun n => |B (gt n).toNNReal w - B (gs n).toNNReal w|) atTop
        (𝓝 |B t.toNNReal w - B s.toNNReal w|) :=
      ((hBC.continuousAt.tendsto.comp hgt).sub (hBC.continuousAt.tendsto.comp hgs)).abs
    have hden : Tendsto (fun n => Real.sqrt (gt n - gs n)) atTop (𝓝 (Real.sqrt (t - s))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hgap
    have harg : Tendsto (fun n => Real.exp 1 / (gt n - gs n)) atTop
        (𝓝 (Real.exp 1 / (t - s))) := tendsto_const_nhds.div hgap hgpos.ne'
    have hlog := (Real.continuousAt_log (div_pos (Real.exp_pos 1) hgpos).ne').tendsto.comp harg
    have hpen : Tendsto (fun n => Real.sqrt (2 * Real.log (Real.exp 1 / (gt n - gs n)))) atTop
        (𝓝 (Real.sqrt (2 * Real.log (Real.exp 1 / (t - s))))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.mul hlog)
    have hlim : Tendsto (fun n => H w (gs n) (gt n)) atTop (𝓝 (H w s t)) :=
      (hnum.div hden (Real.sqrt_pos.2 hgpos).ne').sub hpen
    change ∀ᶠ n in atTop, w ∈ E n δ
    filter_upwards [eventually_gt_atTop (0 : ℕ), hgs.eventually_lt hgt hst,
      hcut.eventually_lt hgap hgpos, hgap.eventually_lt tendsto_const_nhds hd,
      tendsto_const_nhds.eventually_lt hlim hscore] with n hn hlt hlow hhigh hsc
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
    have hft := hf_le t (hs.trans hst.le) ht n
    have hfij : f s n < f t n := by
      change (f s n : ℝ) / (n : ℝ) < (f t n : ℝ) / (n : ℝ) at hlt
      exact_mod_cast (div_lt_div_iff_of_pos_right hnr).mp hlt
    let i : Fin n := ⟨f s n, hfij.trans_le hft⟩
    let k : Fin n := ⟨f t n - 1, by omega⟩
    have hik : i ≤ k := by change f s n ≤ f t n - 1; omega
    have hk : k.val + 1 = f t n := by change f t n - 1 + 1 = f t n; omega
    obtain ⟨heq, hH⟩ := hgrid n i k hik w
    change grid n (k.val + 1) - grid n i.val = _ at heq
    change H w (grid n i.val) (grid n (k.val + 1)) = _ at hH
    rw [hk] at heq hH
    change gt n - gs n = _ at heq
    change H w (gs n) (gt n) = _ at hH
    rw [heq] at hlow hhigh
    rw [hH] at hsc
    exact ⟨i, k, hik, rfl, (div_lt_div_iff_of_pos_right hnr).mp hlow |>.le,
      (div_lt_iff₀ hnr).mp hhigh |>.le, hsc⟩
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ P (F δ) ≤ ENNReal.ofReal ε := by
    haveI : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hev := htail.eventually_lt tendsto_const_nhds hε
    obtain ⟨δ, hδ, hlim⟩ := (eventually_mem_nhdsWithin.and hev).exists
    have hb : IsBoundedUnder (· ≤ ·) atTop (fun n => P.real (E n δ)) :=
      isBoundedUnder_of ⟨1, fun _ => measureReal_le_one⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlim hb)
    let A (m : ℕ) : Set Omega := ⋂ n ≥ m, E n δ
    have hA : Monotone A := by
      intro m k hmk w hw
      simp only [A, Set.mem_iInter] at hw ⊢
      intro n hn
      exact hw n (hmk.trans hn)
    have heq : F δ = ⋃ m, A m := by
      ext w
      simp only [F, A, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, eventually_atTop]
    have hdir : DirectedOn (fun m k => A m ⊆ A k) Set.univ := by
      intro m _ k _
      exact ⟨max m k, Set.mem_univ _, hA (le_max_left _ _), hA (le_max_right _ _)⟩
    refine ⟨δ, hδ, ?_⟩
    have hu := measure_biUnion_eq_iSup (μ := P) Set.countable_univ hdir
    rw [Set.biUnion_univ] at hu
    rw [heq, hu]
    refine iSup_le fun m => iSup_le fun _ => ?_
    have hsub : A m ⊆ E (max m N) δ := by
      intro w hw
      simp only [A, Set.mem_iInter] at hw
      exact hw _ (le_max_left _ _)
    exact (measure_mono hsub).trans
      (Statlib.StatFoundation.BasicAnalysis.measure_le_ofReal_of_measureReal_le P _
        (hN _ (le_max_right _ _)).le)
  let Bad : Set Omega := {w | ∀ δ : ℝ, 0 < δ → w ∈ F δ}
  have hBad : P Bad = 0 := by
    apply (measureReal_eq_zero_iff (μ := P)).1
    apply le_antisymm _ measureReal_nonneg
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨δ, hδ, hμ⟩ := hsmall ε hε
    have hsub : Bad ⊆ F δ := fun _ hw => hw δ hδ
    have hle := (measure_mono hsub).trans hμ
    have hreal := (ENNReal.toReal_le_toReal (measure_lt_top P Bad).ne (by simp)).2 hle
    simpa [Measure.real, hε.le] using hreal
  have hgood : ∀ᵐ w ∂P, w ∉ Bad := by
    apply ae_iff.mpr
    simpa only [not_not, Set.setOf_mem_eq] using hBad
  filter_upwards [hB.continuous_ae, hgood] with w hw hgoodw
  have hex : ∃ δ : ℝ, 0 < δ ∧ w ∉ F δ := by
    by_contra h
    apply hgoodw
    intro δ hδ
    by_contra hwδ
    exact h ⟨δ, hδ, hwδ⟩
  obtain ⟨δ, hδ, hwδ⟩ := hex
  have hBC : Continuous (fun u : ℝ => B u.toNNReal w) := hw.comp continuous_real_toNNReal
  have hcpt : IsCompact (Set.Icc (0 : ℝ) 1) := CompactIccSpace.isCompact_Icc
  obtain ⟨M, hM⟩ := (hcpt.image hBC.abs).bddAbove
  have hBbd (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : |B u.toNNReal w| ≤ M :=
    hM ⟨u, ⟨hu, hu'⟩, rfl⟩
  refine ⟨max 1 ((2 * M) / Real.sqrt δ), ?_⟩
  intro s t hs hst ht
  change H w s t ≤ _
  by_cases hd : t - s < δ
  · exact (le_of_not_gt (fun h => hwδ (hshort w hw δ s t hs hst ht hd h))).trans
      (le_max_left _ _)
  · have hden := Real.sqrt_le_sqrt (le_of_not_gt hd)
    have hδp := Real.sqrt_pos.2 hδ
    have hnum : |B t.toNNReal w - B s.toNNReal w| ≤ 2 * M := by
      calc
        _ ≤ |B t.toNNReal w| + |B s.toNNReal w| := abs_sub _ _
        _ ≤ 2 * M := by linarith [hBbd t (hs.trans hst.le) ht, hBbd s hs (hst.le.trans ht)]
    calc
      H w s t ≤ |B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) :=
        sub_le_self _ (Real.sqrt_nonneg _)
      _ ≤ |B t.toNNReal w - B s.toNNReal w| / Real.sqrt δ :=
        div_le_div_of_nonneg_left (abs_nonneg _) hδp hden
      _ ≤ 2 * M / Real.sqrt δ := div_le_div_of_nonneg_right hnum hδp.le
      _ ≤ _ := le_max_right _ _
  /- @proof-region region.target-node.session.ac4431c2e71523e3 end -/

end Statlib.Imported

