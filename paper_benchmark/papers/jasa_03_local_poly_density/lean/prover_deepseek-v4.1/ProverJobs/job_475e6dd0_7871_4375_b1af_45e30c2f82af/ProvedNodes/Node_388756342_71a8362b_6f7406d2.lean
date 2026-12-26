import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_535114332_80d07bbc_e877d31b

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem weighted_measure_eq_restrict_of_interval_ftc_71a8362b : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x : ℝ) (hx : x ∈ MeasureTheory.Measure.support ν)
    (δ : ℝ) (hδ : 0 < δ)
    (G : ℝ → ℝ)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hxC : x ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ))
    (h_ord : Set.OrdConnected
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (h_atomless : ∀ z : ℝ, ν ({z} : Set ℝ) = 0)
    (hG_cont : ContinuousOn G
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (hG_nonneg : ∀ y,
      y ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ) → 0 ≤ G y)
    (h_interval : ∀ a b : ℝ,
      a ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ) →
      b ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ) →
      a < b →
      Statlib.StatFoundation.Convergence.populationCDF ν b -
          Statlib.StatFoundation.Convergence.populationCDF ν a =
        ∫ t in a..b, G t),
    MeasureTheory.Measure.restrict ν
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) =
      MeasureTheory.Measure.restrict
        (MeasureTheory.Measure.withDensity volume (fun t : ℝ => ENNReal.ofReal (G t)))
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) := by
  /- @proof-region region.target-node.session.2b8b91b1b61dc05f begin -/
  intro ν _ x hx δ hδ G hF_cont hxC h_ord h_atomless hG_cont hG_nonneg h_interval
  set C : Set ℝ := MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)
  have hlocal : ∀ a b : ℝ, a ∈ C → b ∈ C → a < b →
      MeasureTheory.Measure.restrict ν (Set.Ioc a b) =
        MeasureTheory.Measure.restrict
          (MeasureTheory.Measure.withDensity volume (fun t : ℝ => ENNReal.ofReal (G t)))
          (Set.Ioc a b) := by
    intro a b ha hb hab
    let μG : Measure ℝ :=
      MeasureTheory.Measure.withDensity volume (fun t : ℝ => ENNReal.ofReal (G t))
    let μ1 : Measure ℝ := MeasureTheory.Measure.restrict ν (Set.Ioc a b)
    let μ2 : Measure ℝ := MeasureTheory.Measure.restrict μG (Set.Ioc a b)
    have hcdf : ∀ t : ℝ,
        ν (Set.Iic t) =
          ENNReal.ofReal (Statlib.StatFoundation.Convergence.populationCDF ν t) := by
      intro t
      rw [Statlib.StatFoundation.Convergence.populationCDF]
      simp [ENNReal.ofReal_toReal]
    have hIntervalMass : ∀ u v : ℝ, u ∈ C → v ∈ C → u < v →
        ν (Set.Ioc u v) = μG (Set.Ioc u v) := by
      intro u v hu hv huv
      have hsub : Set.Icc u v ⊆ C :=
        (Set.ordConnected_iff.mp h_ord) u hu v hv (le_of_lt huv)
      have hintIcc : IntegrableOn G (Set.Icc u v) volume :=
        (hG_cont.mono hsub).integrableOn_Icc
      have hintIoc : IntegrableOn G (Set.Ioc u v) volume :=
        hintIcc.mono_set Set.Ioc_subset_Icc_self
      have hnonneg_ae :
          0 ≤ᶠ[MeasureTheory.ae (volume.restrict (Set.Ioc u v))] G := by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy
        exact hG_nonneg y (hsub (Set.Ioc_subset_Icc_self hy))
      have hlin :
          ENNReal.ofReal (∫ y : ℝ in Set.Ioc u v, G y) =
            ∫⁻ y : ℝ in Set.Ioc u v, ENNReal.ofReal (G y) := by
        exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintIoc hnonneg_ae
      have hμG : μG (Set.Ioc u v) =
          ENNReal.ofReal (∫ y : ℝ in Set.Ioc u v, G y) := by
        dsimp only [μG]
        rw [MeasureTheory.withDensity_apply _ measurableSet_Ioc]
        exact hlin.symm
      have hIntEq : (∫ y : ℝ in u..v, G y) =
          ∫ y : ℝ in Set.Ioc u v, G y := by
        rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
        rw [Set.uIoc_of_le (le_of_lt huv)]
        simp [le_of_lt huv]
      have hdisj : Disjoint (Set.Iic u) (Set.Ioc u v) := by
        rw [Set.disjoint_left]
        intro y hy1 hy2
        exact (not_lt_of_ge hy1) hy2.1
      have hadd : ν (Set.Iic u ∪ Set.Ioc u v) =
          ν (Set.Iic u) + ν (Set.Ioc u v) :=
        measure_union hdisj measurableSet_Ioc
      have hunion : Set.Iic u ∪ Set.Ioc u v = Set.Iic v :=
        Set.Iic_union_Ioc_eq_Iic (le_of_lt huv)
      rw [hunion] at hadd
      have hF_nonneg : ∀ t : ℝ,
          0 ≤ Statlib.StatFoundation.Convergence.populationCDF ν t := by
        intro t
        rw [Statlib.StatFoundation.Convergence.populationCDF]
        exact ENNReal.toReal_nonneg
      have htoCDF : ∀ t : ℝ,
          (ν (Set.Iic t)).toReal =
            Statlib.StatFoundation.Convergence.populationCDF ν t := by
        intro t
        rw [hcdf t]
        exact ENNReal.toReal_ofReal (hF_nonneg t)
      have hbase := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
        htoCDF v, htoCDF u] at hbase
      have htoMass : (ν (Set.Ioc u v)).toReal =
          Statlib.StatFoundation.Convergence.populationCDF ν v -
            Statlib.StatFoundation.Convergence.populationCDF ν u := by
        linarith
      calc
        ν (Set.Ioc u v) = ENNReal.ofReal ((ν (Set.Ioc u v)).toReal) :=
          (ENNReal.ofReal_toReal (measure_ne_top ν (Set.Ioc u v))).symm
        _ = ENNReal.ofReal
              (Statlib.StatFoundation.Convergence.populationCDF ν v -
                Statlib.StatFoundation.Convergence.populationCDF ν u) := by
            rw [htoMass]
        _ = ENNReal.ofReal (∫ y : ℝ in u..v, G y) := by
            rw [h_interval u v hu hv huv]
        _ = ENNReal.ofReal (∫ y : ℝ in Set.Ioc u v, G y) := by
            rw [hIntEq]
        _ = μG (Set.Ioc u v) := hμG.symm
    have hIic : ∀ t : ℝ, μ1 (Set.Iic t) = μ2 (Set.Iic t) := by
      intro t
      dsimp only [μ1, μ2]
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Iic,
        MeasureTheory.Measure.restrict_apply measurableSet_Iic]
      by_cases hta : t ≤ a
      · have hempty : Set.Iic t ∩ Set.Ioc a b = ∅ := by
          ext y
          constructor
          · intro hy
            exact False.elim ((not_lt_of_ge (le_trans hy.1 hta)) hy.2.1)
          · intro hy
            exact False.elim hy
        rw [hempty]
        simp
      · have hat : a < t := lt_of_not_ge hta
        by_cases htb : t < b
        · have ht : t ∈ C :=
            ((Set.ordConnected_iff.mp h_ord) a ha b hb (le_of_lt hab))
              ⟨le_of_lt hat, le_of_lt htb⟩
          have hset : Set.Iic t ∩ Set.Ioc a b = Set.Ioc a t := by
            ext y
            constructor
            · rintro ⟨hyt, hay, _⟩
              exact ⟨hay, hyt⟩
            · rintro ⟨hay, hyt⟩
              exact ⟨hyt, hay, le_trans hyt (le_of_lt htb)⟩
          rw [hset]
          exact hIntervalMass a t ha ht hat
        · have hbt : b ≤ t := le_of_not_gt htb
          have hset : Set.Iic t ∩ Set.Ioc a b = Set.Ioc a b := by
            ext y
            constructor
            · intro hy
              exact hy.2
            · intro hy
              exact ⟨le_trans hy.2 hbt, hy⟩
          rw [hset]
          exact hIntervalMass a b ha hb hab
    have htot : μ1 Set.univ = μ2 Set.univ := by
      have h := hIic b
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Iic,
        MeasureTheory.Measure.restrict_apply measurableSet_Iic] at h
      have hInter : Set.Iic b ∩ Set.Ioc a b = Set.Ioc a b := by
        ext y
        simp [Set.Ioc, Set.Iic]
      simpa [μ1, μ2, hInter] using h
    have hfin1_univ : μ1 Set.univ ≠ ⊤ := by
      have hle : ν (Set.Ioc a b) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
      have hne : ν (Set.Ioc a b) ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
      simpa [μ1, MeasureTheory.Measure.restrict_apply] using hne
    have hfin2_univ : μ2 Set.univ ≠ ⊤ := by
      rw [← htot]
      exact hfin1_univ
    have hmeas : ∀ s : Set ℝ, MeasurableSet s → μ1 s = μ2 s := by
      refine MeasurableSpace.induction_on_inter
        (m := borel ℝ) (C := fun s _ => μ1 s = μ2 s)
        (s := Set.range (Set.Iic : ℝ → Set ℝ)) ?_ ?_ ?_ ?_ ?_ ?_
      · exact borel_eq_generateFrom_Iic ℝ
      · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _
        refine ⟨min u v, ?_⟩
        ext y
        simp [Set.Iic, le_min_iff]
      · simp
      · rintro _ ⟨u, rfl⟩
        exact hIic u
      · intro s hs hEq
        have hfin1 : μ1 s ≠ ⊤ := ne_top_of_le_ne_top hfin1_univ (measure_mono (Set.subset_univ s))
        have hfin2 : μ2 s ≠ ⊤ := ne_top_of_le_ne_top hfin2_univ (measure_mono (Set.subset_univ s))
        rw [measure_compl hs hfin1, measure_compl hs hfin2, hEq, htot]
      · intro f hdisj hfm hC
        rw [measure_iUnion hdisj hfm, measure_iUnion hdisj hfm]
        simp_rw [hC]
    ext s hs
    exact hmeas s hs
  let μG : Measure ℝ :=
    MeasureTheory.Measure.withDensity volume (fun t : ℝ => ENNReal.ofReal (G t))
  have hxCmem : x ∈ C := by
    simpa [C] using hxC
  have hC_meas : MeasurableSet C := by
    refine MeasurableSet.inter ?_ measurableSet_Ioo
    exact (MeasureTheory.Measure.isClosed_support (μ := ν)).measurableSet
  have hμG_point : ∀ z : ℝ, μG {z} = 0 := by
    intro z
    dsimp only [μG]
    rw [MeasureTheory.withDensity_apply _ (measurableSet_singleton z)]
    simp [Real.volume_singleton]
  have hBddBelow : BddBelow C :=
    ⟨x - δ, fun y hy => le_of_lt hy.2.1⟩
  have hBddAbove : BddAbove C :=
    ⟨x + δ, fun y hy => le_of_lt hy.2.2⟩
  let L : ℝ := sInf C
  let R : ℝ := sSup C
  have hL_le_x : L ≤ x := csInf_le hBddBelow hxCmem
  have hx_le_R : x ≤ R := le_csSup hBddAbove hxCmem
  have hL_le_R : L ≤ R := le_trans hL_le_x hx_le_R
  by_cases hLR : L = R
  · have hC_sub : C ⊆ {L} := by
      intro y hy
      have hLy : L ≤ y := csInf_le hBddBelow hy
      have hyR : y ≤ R := le_csSup hBddAbove hy
      simp only [Set.mem_singleton_iff]
      linarith
    ext s hs
    rw [MeasureTheory.Measure.restrict_apply hs, MeasureTheory.Measure.restrict_apply hs]
    have hν0 : ν (s ∩ C) = 0 :=
      measure_mono_null (Set.inter_subset_right.trans hC_sub) (h_atomless L)
    have hμ0 : μG (s ∩ C) = 0 :=
      measure_mono_null (Set.inter_subset_right.trans hC_sub) (hμG_point L)
    rw [hν0, hμ0]
  · have hL_lt_R : L < R := lt_of_le_of_ne hL_le_R hLR
    let a : ℕ → ℝ := fun n => L + (x - L) / ((n : ℝ) + 2)
    let b : ℕ → ℝ := fun n => R - (R - x) / ((n : ℝ) + 2)
    have hxL_nonneg : 0 ≤ x - L := by linarith
    have hRx_nonneg : 0 ≤ R - x := by linarith
    have exists_div_lt : ∀ (A B : ℝ), 0 ≤ A → 0 < B →
        ∃ n : ℕ, A / ((n : ℝ) + 2) < B := by
      intro A B hA hB
      obtain ⟨n, hn⟩ := exists_nat_gt (A / B)
      refine ⟨n, ?_⟩
      have hden : 0 < (n : ℝ) + 2 := by positivity
      rw [div_lt_iff₀ hden]
      have hAB : A < (n : ℝ) * B := (div_lt_iff₀ hB).mp hn
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have ha_le_x : ∀ n : ℕ, a n ≤ x := by
      intro n
      dsimp [a]
      have hden : 0 < (n : ℝ) + 2 := by positivity
      have hden1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hdiv_le : (x - L) / ((n : ℝ) + 2) ≤ x - L := by
        rw [div_le_iff₀ hden]
        nlinarith [hxL_nonneg, hden1]
      linarith
    have hx_le_b : ∀ n : ℕ, x ≤ b n := by
      intro n
      dsimp [b]
      have hden : 0 < (n : ℝ) + 2 := by positivity
      have hden1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hdiv_le : (R - x) / ((n : ℝ) + 2) ≤ R - x := by
        rw [div_le_iff₀ hden]
        nlinarith [hRx_nonneg, hden1]
      linarith
    have hL_lt_a_of : L < x → ∀ n : ℕ, L < a n := by
      intro hLx n
      dsimp [a]
      have hpos : 0 < (x - L) / ((n : ℝ) + 2) :=
        div_pos (by linarith) (by positivity)
      linarith
    have ha_lt_x_of : L < x → ∀ n : ℕ, a n < x := by
      intro hLx n
      dsimp [a]
      have hden : 0 < (n : ℝ) + 2 := by positivity
      have hden1 : (1 : ℝ) < (n : ℝ) + 2 := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hpos : 0 < x - L := by linarith
      have hdiv_lt : (x - L) / ((n : ℝ) + 2) < x - L := by
        rw [div_lt_iff₀ hden]
        nlinarith
      linarith
    have hb_gt_x_of : x < R → ∀ n : ℕ, x < b n := by
      intro hxR n
      dsimp [b]
      have hden : 0 < (n : ℝ) + 2 := by positivity
      have hden1 : (1 : ℝ) < (n : ℝ) + 2 := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hpos : 0 < R - x := by linarith
      have hdiv_lt : (R - x) / ((n : ℝ) + 2) < R - x := by
        rw [div_lt_iff₀ hden]
        nlinarith
      linarith
    have hb_lt_R_of : x < R → ∀ n : ℕ, b n < R := by
      intro hxR n
      dsimp [b]
      have hpos : 0 < (R - x) / ((n : ℝ) + 2) :=
        div_pos (by linarith) (by positivity)
      linarith
    have ha_anti : Antitone a := by
      intro n m hnm
      dsimp [a]
      have hden_pos : 0 < (n : ℝ) + 2 := by positivity
      have hden_le : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by
        have hnmR : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
        linarith
      have hdiv : (x - L) / ((m : ℝ) + 2) ≤
          (x - L) / ((n : ℝ) + 2) :=
        div_le_div_of_nonneg_left hxL_nonneg hden_pos hden_le
      linarith
    have hb_mono : Monotone b := by
      intro n m hnm
      dsimp [b]
      have hden_pos : 0 < (n : ℝ) + 2 := by positivity
      have hden_le : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by
        have hnmR : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
        linarith
      have hdiv : (R - x) / ((m : ℝ) + 2) ≤
          (R - x) / ((n : ℝ) + 2) :=
        div_le_div_of_nonneg_left hRx_nonneg hden_pos hden_le
      linarith
    have ha_lt_b : ∀ n : ℕ, a n < b n := by
      intro n
      rcases lt_or_eq_of_le hL_le_x with hLx | hLx
      · exact lt_of_lt_of_le (ha_lt_x_of hLx n) (hx_le_b n)
      · have hxR : x < R := by linarith
        exact lt_of_le_of_lt (ha_le_x n) (hb_gt_x_of hxR n)
    have hleft_mem : ∀ q : ℝ, L < q → q < x → q ∈ C := by
      intro q hLq hqx
      by_contra hqC
      have hlb : ∀ y ∈ C, q ≤ y := by
        intro y hy
        by_contra hqy
        have hyq : y < q := lt_of_not_ge hqy
        have hmem := (Set.ordConnected_iff.mp h_ord) y hy x hxCmem
          (le_of_lt (lt_trans hyq hqx))
        exact hqC (hmem ⟨le_of_lt hyq, le_of_lt hqx⟩)
      have hq_le_L : q ≤ L := le_csInf ⟨x, hxCmem⟩ hlb
      linarith
    have hright_mem : ∀ q : ℝ, x < q → q < R → q ∈ C := by
      intro q hxq hqR
      by_contra hqC
      have hub : ∀ y ∈ C, y ≤ q := by
        intro y hy
        by_contra hyq
        have hqy : q < y := lt_of_not_ge hyq
        have hmem := (Set.ordConnected_iff.mp h_ord) x hxCmem y hy
          (le_of_lt (lt_trans hxq hqy))
        exact hqC (hmem ⟨le_of_lt hxq, le_of_lt hqy⟩)
      have hR_le_q : R ≤ q := csSup_le ⟨x, hxCmem⟩ hub
      linarith
    have ha_mem : ∀ n : ℕ, a n ∈ C := by
      intro n
      by_cases hLx : L < x
      · exact hleft_mem (a n) (hL_lt_a_of hLx n) (ha_lt_x_of hLx n)
      · have hLxEq : L = x := le_antisymm hL_le_x (le_of_not_gt hLx)
        have han : a n = x := by
          dsimp [a]
          rw [hLxEq]
          ring
        simpa [han] using hxCmem
    have hb_mem : ∀ n : ℕ, b n ∈ C := by
      intro n
      by_cases hxR : x < R
      · exact hright_mem (b n) (hb_gt_x_of hxR n) (hb_lt_R_of hxR n)
      · have hxREq : R = x := le_antisymm (le_of_not_gt hxR) hx_le_R
        have hbn : b n = x := by
          dsimp [b]
          rw [hxREq]
          ring
        simpa [hbn] using hxCmem
    have happrox_left : ∀ y : ℝ, L < y → ∃ n : ℕ, a n < y := by
      intro y hLy
      by_cases hLx : L < x
      · obtain ⟨n, hn⟩ :=
          exists_div_lt (x - L) (y - L) hxL_nonneg (by linarith)
        refine ⟨n, ?_⟩
        dsimp [a]
        linarith
      · have hLxEq : L = x := le_antisymm hL_le_x (le_of_not_gt hLx)
        refine ⟨0, ?_⟩
        dsimp [a]
        rw [hLxEq]
        norm_num
        simpa [hLxEq] using hLy
    have happrox_right : ∀ y : ℝ, y < R → ∃ n : ℕ, y < b n := by
      intro y hyR
      by_cases hxR : x < R
      · obtain ⟨n, hn⟩ :=
          exists_div_lt (R - x) (R - y) hRx_nonneg (by linarith)
        refine ⟨n, ?_⟩
        dsimp [b]
        linarith
      · have hxREq : R = x := le_antisymm (le_of_not_gt hxR) hx_le_R
        refine ⟨0, ?_⟩
        dsimp [b]
        rw [hxREq]
        norm_num
        simpa [hxREq] using hyR
    have hcover_interior : ∀ y : ℝ, y ∈ C → L < y → y < R →
        ∃ n : ℕ, y ∈ Set.Ioc (a n) (b n) := by
      intro y _ hLy hyR
      obtain ⟨n1, hn1⟩ := happrox_left y hLy
      obtain ⟨n2, hn2⟩ := happrox_right y hyR
      refine ⟨max n1 n2, ?_⟩
      have h1 : n1 ≤ max n1 n2 := le_max_left _ _
      have h2 : n2 ≤ max n1 n2 := le_max_right _ _
      have ha_le : a (max n1 n2) ≤ a n1 := ha_anti h1
      have hb_le : b n2 ≤ b (max n1 n2) := hb_mono h2
      exact ⟨lt_of_le_of_lt ha_le hn1, le_of_lt (lt_of_lt_of_le hn2 hb_le)⟩
    let J : ℕ → Set ℝ := fun n => Set.Ioc (a n) (b n)
    let U : Set ℝ := ⋃ n : ℕ, J n
    have hJ_sub : ∀ n : ℕ, J n ⊆ C := by
      intro n y hy
      have hIcc : Set.Icc (a n) (b n) ⊆ C :=
        (Set.ordConnected_iff.mp h_ord) (a n) (ha_mem n) (b n) (hb_mem n)
          (le_of_lt (ha_lt_b n))
      exact hIcc ⟨le_of_lt hy.1, hy.2⟩
    have hJ_mono : Monotone J := by
      intro n m hnm y hy
      have ha_le : a m ≤ a n := ha_anti hnm
      have hb_le : b n ≤ b m := hb_mono hnm
      exact ⟨lt_of_le_of_lt ha_le hy.1, le_trans hy.2 hb_le⟩
    have hU_sub : U ⊆ C := by
      intro y hy
      rcases Set.mem_iUnion.mp hy with ⟨n, hn⟩
      exact hJ_sub n hn
    have hCminus_sub : C \ U ⊆ ({L, R} : Set ℝ) := by
      intro y hy
      have hyC : y ∈ C := hy.1
      have hyNotU : y ∉ U := hy.2
      have hLy : L ≤ y := csInf_le hBddBelow hyC
      have hyR : y ≤ R := le_csSup hBddAbove hyC
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
      push_neg at hnot
      have hL_lt_y : L < y := lt_of_le_of_ne hLy (Ne.symm hnot.1)
      have hy_lt_R : y < R := lt_of_le_of_ne hyR hnot.2
      obtain ⟨n, hn⟩ := hcover_interior y hyC hL_lt_y hy_lt_R
      exact hyNotU (Set.mem_iUnion.mpr ⟨n, hn⟩)
    have hν_pair : ν ({L, R} : Set ℝ) = 0 := by
      have hsub : ({L, R} : Set ℝ) ⊆ ({L} : Set ℝ) ∪ ({R} : Set ℝ) := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at hz ⊢
        exact hz
      exact measure_mono_null hsub (measure_union_null (h_atomless L) (h_atomless R))
    have hμG_pair : μG ({L, R} : Set ℝ) = 0 := by
      have hsub : ({L, R} : Set ℝ) ⊆ ({L} : Set ℝ) ∪ ({R} : Set ℝ) := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at hz ⊢
        exact hz
      exact measure_mono_null hsub (measure_union_null (hμG_point L) (hμG_point R))
    have hOnJ : ∀ (n : ℕ) (s : Set ℝ), MeasurableSet s →
        ν (s ∩ J n) = μG (s ∩ J n) := by
      intro n s hs
      have h := congrArg (fun μ : Measure ℝ => μ s)
        (hlocal (a n) (b n) (ha_mem n) (hb_mem n) (ha_lt_b n))
      dsimp only at h
      rw [MeasureTheory.Measure.restrict_apply hs,
        MeasureTheory.Measure.restrict_apply hs] at h
      exact h
    have hU_meas : MeasurableSet U :=
      MeasurableSet.iUnion (fun n : ℕ => measurableSet_Ioc)
    have hUnion_eq : ∀ s : Set ℝ, MeasurableSet s → ν (s ∩ U) = μG (s ∩ U) := by
      intro s hs
      have hUi : s ∩ U = ⋃ n : ℕ, (s ∩ J n) := by
        dsimp only [U]
        rw [Set.inter_iUnion]
      rw [hUi]
      have hmonoA : Monotone (fun n : ℕ => s ∩ J n) := by
        intro n m hnm
        exact Set.inter_subset_inter_right s (hJ_mono hnm)
      rw [hmonoA.measure_iUnion (μ := ν), hmonoA.measure_iUnion (μ := μG)]
      exact iSup_congr (fun n => hOnJ n s hs)
    ext s hs
    rw [MeasureTheory.Measure.restrict_apply hs,
      MeasureTheory.Measure.restrict_apply hs]
    let E : Set ℝ := C \ U
    have hE_sub : E ⊆ ({L, R} : Set ℝ) := hCminus_sub
    have hE_meas : MeasurableSet E := hC_meas.diff hU_meas
    have hdisj : Disjoint (s ∩ U) (s ∩ E) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      exact hy2.2.2 hy1.2
    have hsplit : s ∩ C = (s ∩ U) ∪ (s ∩ E) := by
      ext y
      constructor
      · rintro ⟨hsy, hyC⟩
        by_cases hyU : y ∈ U
        · exact Or.inl ⟨hsy, hyU⟩
        · exact Or.inr ⟨hsy, hyC, hyU⟩
      · rintro (⟨hsy, hyU⟩ | ⟨hsy, hyC, _⟩)
        · exact ⟨hsy, hU_sub hyU⟩
        · exact ⟨hsy, hyC⟩
    have hνE : ν (s ∩ E) = 0 :=
      measure_mono_null (Set.inter_subset_right.trans hE_sub) hν_pair
    have hμGE : μG (s ∩ E) = 0 :=
      measure_mono_null (Set.inter_subset_right.trans hE_sub) hμG_pair
    have hUnionEq : ν (s ∩ U) = μG (s ∩ U) := hUnion_eq s hs
    have hsE_meas : MeasurableSet (s ∩ E) := hs.inter hE_meas
    calc
      ν (s ∩ C) = ν ((s ∩ U) ∪ (s ∩ E)) := by rw [hsplit]
      _ = ν (s ∩ U) + ν (s ∩ E) :=
        measure_union hdisj hsE_meas
      _ = ν (s ∩ U) + 0 := by rw [hνE]
      _ = μG (s ∩ U) + 0 := by rw [hUnionEq]
      _ = μG (s ∩ U) + μG (s ∩ E) := by rw [hμGE]
      _ = μG ((s ∩ U) ∪ (s ∩ E)) :=
        (measure_union hdisj hsE_meas).symm
      _ = μG (s ∩ C) := by rw [hsplit]
  /- @proof-region region.target-node.session.2b8b91b1b61dc05f end -/

end Statlib.Imported

