import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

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
theorem cdf_increment_support_volume_bound_61e121a2 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x z M : ℝ) (hxz : x ≤ z) (hM : 0 ≤ M)
    (hInc : ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ z →
      Statlib.StatFoundation.Convergence.populationCDF ν b -
        Statlib.StatFoundation.Convergence.populationCDF ν a ≤ M * (b - a)),
    Statlib.StatFoundation.Convergence.populationCDF ν z -
      Statlib.StatFoundation.Convergence.populationCDF ν x ≤
    M * MeasureTheory.Measure.real (volume : Measure ℝ)
      (MeasureTheory.Measure.support ν ∩ Set.Icc x z) := by
  /- @proof-region region.target-node.session.3a47018560abfc2b begin -/
  intro ν _ x z M hxz hM hInc
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  have hmono : Monotone F :=
    Statlib.StatFoundation.Convergence.populationCDF_mono ν
  have habs : ∀ a b : ℝ, a ∈ Set.Icc x z → b ∈ Set.Icc x z →
      |F b - F a| ≤ M * |b - a| := by
    intro a b ha hb
    rcases le_total a b with hab | hba
    · have h0 : 0 ≤ F b - F a := sub_nonneg.mpr (hmono hab)
      have h1 : F b - F a ≤ M * (b - a) := hInc a b ha.1 hab hb.2
      rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact h1
    · have h0 : 0 ≤ F a - F b := sub_nonneg.mpr (hmono hba)
      have h1 : F a - F b ≤ M * (a - b) := hInc b a hb.1 hba ha.2
      rw [abs_sub_comm (F b) (F a), abs_of_nonneg h0, abs_sub_comm b a,
        abs_of_nonneg (sub_nonneg.mpr hba)]
      exact h1
  let K : NNReal := ⟨M, hM⟩
  have hLipIcc : LipschitzOnWith K F (Set.Icc x z) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (F a) (F b), abs_sub_comm a b]
    simpa [K] using habs a b ha hb
  have hLip : LipschitzOnWith K F (Set.uIcc x z) := by
    simpa [Set.uIcc_of_le hxz] using hLipIcc
  have hAC : AbsolutelyContinuousOnInterval F x z :=
    hLip.absolutelyContinuousOnInterval
  have hFapply : ∀ t : ℝ, F t = (ν (Set.Iic t)).toReal := by
    intro t
    rfl
  have hSclosed : IsClosed (MeasureTheory.Measure.support ν) :=
    MeasureTheory.Measure.isClosed_support
  have hScompl0 : ν (MeasureTheory.Measure.support ν)ᶜ = 0 :=
    MeasureTheory.Measure.measure_compl_support
  have hEcompact : IsCompact (MeasureTheory.Measure.support ν ∩ Set.Icc x z) := by
    have hIccCompact : IsCompact (Set.Icc x z) := CompactIccSpace.isCompact_Icc
    simpa [Set.inter_comm] using hIccCompact.inter_right hSclosed
  have hIoc_eq : ∀ a b : ℝ, a ≤ b →
      (ν (Set.Ioc a b)).toReal = F b - F a := by
    intro a b hab
    have hsub : Set.Iic a ⊆ Set.Iic b := Set.Iic_subset_Iic.mpr hab
    have hν : ν (Set.Ioc a b) = ν (Set.Iic b) - ν (Set.Iic a) := by
      have hdiff := MeasureTheory.measure_diff (μ := ν) (s₁ := Set.Iic b) (s₂ := Set.Iic a)
        hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top ν (Set.Iic a))
      have hset : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
        ext t
        simp [Set.Ioc, not_le]
      simpa [hset] using hdiff
    have hle : ν (Set.Iic a) ≤ ν (Set.Iic b) := measure_mono hsub
    rw [hν, ENNReal.toReal_sub_of_le hle (measure_ne_top ν (Set.Iic b)), hFapply b,
      hFapply a]
  by_cases hzx : z = x
  · subst z
    rw [sub_self]
    exact mul_nonneg hM measureReal_nonneg
  by_cases hM0 : M = 0
  · simpa [hM0] using hInc x z le_rfl hxz le_rfl
  have hxzlt : x < z := lt_of_le_of_ne hxz (Ne.symm hzx)
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have hηpos : 0 < ε / M := div_pos hε hMpos
  let E : Set ℝ := MeasureTheory.Measure.support ν ∩ Set.Icc x z
  have hEcompact' : IsCompact E := hEcompact
  have hEmeas : MeasurableSet E := hEcompact'.isClosed.measurableSet
  have hEvol_top : (volume : Measure ℝ) E ≠ ⊤ :=
    hEcompact'.measure_lt_top.ne
  let r : ENNReal := (volume : Measure ℝ) E + ENNReal.ofReal (ε / M)
  have hr : (volume : Measure ℝ) E < r := by
    dsimp [r]
    exact ENNReal.lt_add_right hEvol_top (ne_of_gt (ENNReal.ofReal_pos.mpr hηpos))
  obtain ⟨U, hEU, hUopen, hUvol_lt_r⟩ :=
    MeasureTheory.Measure.OuterRegular.outerRegular hEmeas r hr
  obtain ⟨δ, hδpos, hthick⟩ :=
    hEcompact'.exists_thickening_subset_open hUopen hEU
  obtain ⟨N, hNgt⟩ := exists_nat_gt ((z - x) / δ)
  have hratio_pos : 0 < (z - x) / δ := div_pos (sub_pos.mpr hxzlt) hδpos
  have hNrealpos : (0 : ℝ) < N := lt_trans hratio_pos hNgt
  have hNrealne : (N : ℝ) ≠ 0 := ne_of_gt hNrealpos
  have hNpos : 0 < N := by exact_mod_cast hNrealpos
  let hstep : ℝ := (z - x) / N
  have hhpos : 0 < hstep := div_pos (sub_pos.mpr hxzlt) hNrealpos
  have hhlt : hstep < δ := by
    dsimp [hstep]
    rw [div_lt_iff₀ hNrealpos]
    have hprod : z - x < (N : ℝ) * δ := (div_lt_iff₀ hδpos).mp hNgt
    nlinarith
  let t : ℕ → ℝ := fun i => x + (i : ℝ) * hstep
  have ht0 : t 0 = x := by simp [t]
  have htN : t N = z := by
    dsimp [t, hstep]
    field_simp [hNrealne]
    ring
  have ht_mono : Monotone t := by
    intro i j hij
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hmul : (i : ℝ) * hstep ≤ (j : ℝ) * hstep :=
      mul_le_mul_of_nonneg_right hcast (le_of_lt hhpos)
    dsimp [t]
    linarith
  have hdiff : ∀ i : ℕ, t (i + 1) - t i = hstep := by
    intro i
    dsimp [t]
    push_cast
    ring
  classical
  let C : ℕ → Set ℝ := fun i => Set.Ioc (t i) (t (i + 1))
  let Sel : Finset ℕ :=
    (Finset.range N).filter
      (fun i => ∃ y : ℝ, y ∈ C i ∧ y ∈ MeasureTheory.Measure.support ν)
  let V : Set ℝ := ⋃ i ∈ Sel, C i
  have hC_disj : (Sel : Set ℕ).PairwiseDisjoint C := by
    intro i hi j hj hij
    change Disjoint (C i) (C j)
    rw [Set.disjoint_left]
    intro y hyi hyj
    dsimp [C] at hyi hyj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : t (i + 1) ≤ t j := ht_mono (Nat.succ_le_of_lt hlt)
      linarith [hyi.2, hyj.1]
    · have hle : t (j + 1) ≤ t i := ht_mono (Nat.succ_le_of_lt hgt)
      linarith [hyj.2, hyi.1]
  have hC_meas : ∀ i ∈ Sel, MeasurableSet (C i) := by
    intro i hi
    simpa [C] using measurableSet_Ioc
  have hSel_sub : ∀ i ∈ Sel, C i ⊆ U := by
    intro i hi y hy
    rcases (Finset.mem_filter.mp hi).2 with ⟨e, heC, heS⟩
    have hiN : i < N := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hx_ti : x ≤ t i := by
      calc x = t 0 := ht0.symm
        _ ≤ t i := ht_mono (Nat.zero_le i)
    have ht_end : t (i + 1) ≤ z := by
      calc t (i + 1) ≤ t N := ht_mono (Nat.succ_le_of_lt hiN)
        _ = z := htN
    have heIcc : e ∈ Set.Icc x z := by
      refine ⟨le_trans hx_ti (le_of_lt heC.1), le_trans heC.2 ht_end⟩
    have heE : e ∈ E := ⟨heS, heIcc⟩
    have hdist : dist y e < δ := by
      rw [Real.dist_eq]
      have hy : t i < y ∧ y ≤ t (i + 1) := hy
      have h1 : y - e ≤ t (i + 1) - t i := by linarith [hy.2, heC.1]
      have habs : |y - e| ≤ t (i + 1) - t i := by
        rw [abs_le]
        constructor
        · linarith [hy.1, heC.2]
        · exact h1
      calc
        |y - e| ≤ t (i + 1) - t i := habs
        _ = hstep := hdiff i
        _ < δ := hhlt
    have hmem : y ∈ Metric.thickening δ E :=
      Metric.mem_thickening_iff.mpr ⟨e, heE, hdist⟩
    exact hthick hmem
  have hcoverA : Set.Ioc x z ∩ MeasureTheory.Measure.support ν ⊆ V := by
    intro y hy
    rcases hy with ⟨hyIoc, hyS⟩
    let p : ℕ → Prop := fun i => y ≤ t (i + 1)
    have hNm1 : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.succ_le_of_lt hNpos)
    have hpN : p (N - 1) := by
      dsimp [p]
      rw [hNm1, htN]
      exact hyIoc.2
    have hex : ∃ i, p i := ⟨N - 1, hpN⟩
    let i := Nat.find hex
    have hi_prop : p i := Nat.find_spec hex
    have hi_le : i ≤ N - 1 := Nat.find_min' hex hpN
    have hiN : i < N := by omega
    have hi_gt : t i < y := by
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · rw [hi0]
        simpa [t] using hyIoc.1
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hipos)
        have hki : k < i := by
          rw [hk]
          exact Nat.lt_succ_self k
        have hnot : ¬ p k := Nat.find_min hex hki
        rw [hk]
        dsimp [p] at hnot
        exact lt_of_not_ge hnot
    have hyC : y ∈ C i := by
      dsimp [C]
      exact ⟨hi_gt, hi_prop⟩
    have hiSel : i ∈ Sel := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr hiN, ?_⟩
      exact ⟨y, hyC, hyS⟩
    dsimp [V]
    exact Set.mem_iUnion₂.mpr ⟨i, hiSel, hyC⟩
  have hcoverU : Set.Ioc x z ⊆ V ∪ (MeasureTheory.Measure.support ν)ᶜ := by
    intro y hy
    by_cases hyS : y ∈ MeasureTheory.Measure.support ν
    · left
      exact hcoverA ⟨hy, hyS⟩
    · right
      exact hyS
  have hScompl_real0 : ν.real (MeasureTheory.Measure.support ν)ᶜ = 0 := by
    rw [MeasureTheory.Measure.real_def, hScompl0, ENNReal.toReal_zero]
  have hIoc_le_V : ν.real (Set.Ioc x z) ≤ ν.real V := by
    calc
      ν.real (Set.Ioc x z) ≤ ν.real (V ∪ (MeasureTheory.Measure.support ν)ᶜ) :=
        measureReal_mono hcoverU (measure_ne_top ν _)
      _ ≤ ν.real V + ν.real (MeasureTheory.Measure.support ν)ᶜ :=
        measureReal_union_le V _
      _ = ν.real V := by rw [hScompl_real0, add_zero]
  have hVν : ν.real V = ∑ i ∈ Sel, ν.real (C i) := by
    dsimp [V]
    exact measureReal_biUnion_finset hC_disj hC_meas
      (fun b hb => measure_ne_top ν (C b))
  have hCi_bound : ∀ i ∈ Sel, ν.real (C i) ≤ M * hstep := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hle : t i ≤ t (i + 1) := ht_mono (Nat.le_succ i)
    have hx_ti : x ≤ t i := by
      calc x = t 0 := ht0.symm
        _ ≤ t i := ht_mono (Nat.zero_le i)
    have ht_end : t (i + 1) ≤ z := by
      calc t (i + 1) ≤ t N := ht_mono (Nat.succ_le_of_lt hiN)
        _ = z := htN
    have hEq_i : ν.real (C i) = F (t (i + 1)) - F (t i) := by
      rw [MeasureTheory.Measure.real_def]
      change (ν (Set.Ioc (t i) (t (i + 1)))).toReal =
        F (t (i + 1)) - F (t i)
      exact hIoc_eq (t i) (t (i + 1)) hle
    rw [hEq_i]
    have hb := hInc (t i) (t (i + 1)) hx_ti hle ht_end
    simpa [hdiff i] using hb
  have hV_bound : ν.real V ≤ M * ((Sel.card : ℝ) * hstep) := by
    rw [hVν]
    calc
      (∑ i ∈ Sel, ν.real (C i)) ≤ ∑ i ∈ Sel, (M * hstep) :=
        Finset.sum_le_sum hCi_bound
      _ = (Sel.card : ℝ) * (M * hstep) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = M * ((Sel.card : ℝ) * hstep) := by ring
  have hvolumeC : ∀ i ∈ Sel, (volume : Measure ℝ).real (C i) = hstep := by
    intro i hi
    have hvol : (volume : Measure ℝ).real (C i) = max (t (i + 1) - t i) 0 := by
      dsimp [C]
      exact Real.volume_real_Ioc
    rw [hvol, hdiff i, max_eq_left (le_of_lt hhpos)]
  have hVvol_eq : (volume : Measure ℝ).real V = (Sel.card : ℝ) * hstep := by
    dsimp [V]
    calc
      (volume : Measure ℝ).real (⋃ i ∈ Sel, C i) =
          ∑ i ∈ Sel, (volume : Measure ℝ).real (C i) := by
        exact measureReal_biUnion_finset hC_disj hC_meas
          (fun b hb => (measure_Ioc_lt_top (a := t b) (b := t (b + 1))).ne)
      _ = ∑ i ∈ Sel, hstep := by
        exact Finset.sum_congr rfl (fun i hi => hvolumeC i hi)
      _ = (Sel.card : ℝ) * hstep := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hVsubU : V ⊆ U := by
    intro y hy
    dsimp [V] at hy
    rcases Set.mem_iUnion₂.mp hy with ⟨i, hiSel, hyC⟩
    exact hSel_sub i hiSel hyC
  have hr_lt_top : r < ⊤ := by
    dsimp [r]
    exact ENNReal.add_lt_top.mpr ⟨hEcompact'.measure_lt_top, ENNReal.ofReal_lt_top⟩
  have hUvol_top : (volume : Measure ℝ) U ≠ ⊤ :=
    ne_of_lt (lt_trans hUvol_lt_r hr_lt_top)
  have hcard_le_volU : (Sel.card : ℝ) * hstep ≤ (volume : Measure ℝ).real U := by
    have hle := measureReal_mono hVsubU hUvol_top
    rw [hVvol_eq] at hle
    exact hle
  have hr_real : r.toReal = (volume : Measure ℝ).real E + ε / M := by
    dsimp [r]
    rw [ENNReal.toReal_add hEvol_top (ne_of_lt ENNReal.ofReal_lt_top),
      MeasureTheory.Measure.real_def, ENNReal.toReal_ofReal (le_of_lt hηpos)]
  have hUreal_lt : (volume : Measure ℝ).real U <
      (volume : Measure ℝ).real E + ε / M := by
    have hlt := (ENNReal.toReal_lt_toReal hUvol_top (ne_of_lt hr_lt_top)).mpr hUvol_lt_r
    rw [MeasureTheory.Measure.real_def]
    calc
      ((volume : Measure ℝ) U).toReal < r.toReal := hlt
      _ = (volume : Measure ℝ).real E + ε / M := hr_real
  calc
    F z - F x = ν.real (Set.Ioc x z) := by
      rw [MeasureTheory.Measure.real_def]
      exact (hIoc_eq x z hxz).symm
    _ ≤ ν.real V := hIoc_le_V
    _ ≤ M * ((Sel.card : ℝ) * hstep) := hV_bound
    _ ≤ M * (volume : Measure ℝ).real U :=
      mul_le_mul_of_nonneg_left hcard_le_volU hM
    _ ≤ M * ((volume : Measure ℝ).real E + ε / M) :=
      mul_le_mul_of_nonneg_left (le_of_lt hUreal_lt) hM
    _ = M * (volume : Measure ℝ).real E + ε := by
      field_simp [ne_of_gt hMpos]
  /- @proof-region region.target-node.session.3a47018560abfc2b end -/

end Statlib.Imported

