import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3924597607_d30cdd8c_37121c3d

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
theorem exists_support_point_near_window_left_7152d3d2 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x f : ℝ)
    (hx : x ∈ MeasureTheory.Measure.support ν)
    (hf : 0 < f)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (h_left_acc : ∀ ε : ℝ, 0 < ε →
      ∃ y : ℝ, y ∈ MeasureTheory.Measure.support ν ∧ x - ε < y ∧ y < x)
    (h_peano : ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ y : ℝ, y ∈ MeasureTheory.Measure.support ν → |y - x| < δ →
          |Statlib.StatFoundation.Convergence.populationCDF ν y -
              Statlib.StatFoundation.Convergence.populationCDF ν x - f * (y - x)| ≤
            ε * |y - x|),
    ∀ e : ℝ, 0 < e →
      ∃ R : ℝ, 0 < R ∧
        ∀ r : ℝ, 0 < r → r < R →
          ∃ z : ℝ, z ∈ MeasureTheory.Measure.support ν ∧ z < x ∧
            0 ≤ x - r - z ∧ x - r - z ≤ e * r := by
  /- @proof-region region.target-node.session.2a655cb1773d0ea3 begin -/
  intro ν inst x f hx hf hF_cont h_left_acc h_peano e he
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let q : ℝ := min (f / 2) (e * f / 4)
  have hq_pos : 0 < q := by
    dsimp [q]
    exact lt_min (half_pos hf) (div_pos (mul_pos he hf) (by norm_num))
  have hq_lt_f : q < f := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hf)
  have hq_le_fhalf : q ≤ f / 2 := min_le_left _ _
  have hq_le_ef : q ≤ e * f / 4 := min_le_right _ _
  have hcoef : 2 * q / (f - q) ≤ e := by
    rw [div_le_iff₀ (sub_pos.mpr hq_lt_f)]
    have hfsub : f / 2 ≤ f - q := by linarith
    have hemul : e * (f / 2) ≤ e * (f - q) :=
      mul_le_mul_of_nonneg_left hfsub (le_of_lt he)
    linarith [hemul, hq_le_ef]
  obtain ⟨δ, hδ_pos, h_peano_q⟩ := h_peano q hq_pos
  obtain ⟨y0, hy0S, _hy0_lt, hy0_lt_x⟩ := h_left_acc 1 (by norm_num)
  have hxy0_pos : 0 < x - y0 := sub_pos.mpr hy0_lt_x
  let c : ℝ := δ / 2
  have hc_pos : 0 < c := half_pos hδ_pos
  let leftEnd : ℝ → ℝ := fun t => sSup (S ∩ Set.Iic t)
  let rightEnd : ℝ → ℝ := fun t => sInf (S ∩ Set.Ici t)
  have hSclosed : IsClosed S := MeasureTheory.Measure.isClosed_support
  have hleft_nonempty : ∀ t, y0 < t → (S ∩ Set.Iic t).Nonempty := by
    intro t ht
    exact ⟨y0, hy0S, le_of_lt ht⟩
  have hleft_bdd : ∀ t, BddAbove (S ∩ Set.Iic t) := by
    intro t
    exact ⟨t, fun y hy => hy.2⟩
  have hright_nonempty : ∀ t, t < x → (S ∩ Set.Ici t).Nonempty := by
    intro t ht
    exact ⟨x, hx, le_of_lt ht⟩
  have hright_bdd : ∀ t, BddBelow (S ∩ Set.Ici t) := by
    intro t
    exact ⟨t, fun y hy => hy.2⟩
  have hleft_mem : ∀ t, y0 < t → t < x → leftEnd t ∈ S := by
    intro t ht _
    exact closure_minimal Set.inter_subset_left hSclosed
      (csSup_mem_closure (hleft_nonempty t ht) (hleft_bdd t))
  have hright_mem : ∀ t, y0 < t → t < x → rightEnd t ∈ S := by
    intro t _ ht
    exact closure_minimal Set.inter_subset_left hSclosed
      (csInf_mem_closure (hright_nonempty t ht) (hright_bdd t))
  have hleft_le : ∀ t, y0 < t → leftEnd t ≤ t := by
    intro t ht
    exact csSup_le (hleft_nonempty t ht) (fun y hy => hy.2)
  have hright_ge : ∀ t, t < x → t ≤ rightEnd t := by
    intro t ht
    exact le_csInf (hright_nonempty t ht) (fun y hy => hy.2)
  have hleft_lt : ∀ t, y0 < t → t < x → t ∉ S → leftEnd t < t := by
    intro t ht htx htS
    refine lt_of_le_of_ne (hleft_le t ht) ?_
    intro hEq
    exact htS (hEq ▸ hleft_mem t ht htx)
  have hright_gt : ∀ t, y0 < t → t < x → t ∉ S → t < rightEnd t := by
    intro t ht htx htS
    refine lt_of_le_of_ne (hright_ge t htx) ?_
    intro hEq
    apply htS
    rw [hEq]
    exact hright_mem t ht htx
  have hright_le_x : ∀ t, t < x → rightEnd t ≤ x := by
    intro t ht
    exact csInf_le (hright_bdd t) ⟨hx, le_of_lt ht⟩
  have hnoS_between : ∀ t, y0 < t → t < x → t ∉ S →
      ∀ s ∈ S, ¬ (leftEnd t < s ∧ s < rightEnd t) := by
    intro t ht htx htS s hs hbetween
    rcases hbetween with ⟨hs_left, hs_right⟩
    by_cases hle : s ≤ t
    · have hs_le_left : s ≤ leftEnd t :=
        le_csSup (hleft_bdd t) ⟨hs, hle⟩
      linarith
    · have ht_lt_s : t < s := lt_of_not_ge hle
      have hright_le_s : rightEnd t ≤ s :=
        csInf_le (hright_bdd t) ⟨hs, le_of_lt ht_lt_s⟩
      linarith
  have hright_lt_x : ∀ t, y0 < t → t < x → t ∉ S → rightEnd t < x := by
    intro t ht htx htS
    refine lt_of_le_of_ne (hright_le_x t htx) ?_
    intro hEq
    have hleft_x_pos : 0 < x - leftEnd t := by
      linarith [hleft_lt t ht htx htS]
    obtain ⟨y, hyS, hy_gt, hy_lt⟩ := h_left_acc (x - leftEnd t) hleft_x_pos
    have hleft_lt_y : leftEnd t < y := by linarith
    have hy_lt_right : y < rightEnd t := by linarith
    exact (hnoS_between t ht htx htS y hyS) ⟨hleft_lt_y, hy_lt_right⟩
  have hgap_exists : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ t : ℝ, y0 < t → t < x → x - ρ < t → t ∉ S →
        rightEnd t - leftEnd t < c := by
    by_contra hneg
    push_neg at hneg
    let ρ1 : ℝ := min (c / 8) ((x - y0) / 2)
    have hρ1_pos : 0 < ρ1 := by
      dsimp [ρ1]
      exact lt_min (by positivity) (half_pos hxy0_pos)
    have hρ1_le : ρ1 ≤ c / 8 := min_le_left _ _
    obtain ⟨t1, hy0_t1, ht1_x, hxρ1_t1, ht1_notS, hgap1⟩ := hneg ρ1 hρ1_pos
    have hgap1_ge : c ≤ rightEnd t1 - leftEnd t1 := hgap1
    have hright1_lt_x : rightEnd t1 < x := hright_lt_x t1 hy0_t1 ht1_x ht1_notS
    let ρ2 : ℝ := min (x - rightEnd t1) (c / 16)
    have hρ2_pos : 0 < ρ2 := by
      dsimp [ρ2]
      exact lt_min (sub_pos.mpr hright1_lt_x) (by positivity)
    have hρ2_le_x : ρ2 ≤ x - rightEnd t1 := min_le_left _ _
    have hρ2_le_c : ρ2 ≤ c / 16 := min_le_right _ _
    obtain ⟨t2, hy0_t2, ht2_x, hxρ2_t2, ht2_notS, hgap2⟩ := hneg ρ2 hρ2_pos
    have hgap2_ge : c ≤ rightEnd t2 - leftEnd t2 := hgap2
    have hright1_lt_t2 : rightEnd t1 < t2 := by linarith
    have hright1_lt_right2 : rightEnd t1 < rightEnd t2 := by
      linarith [hright_gt t2 hy0_t2 ht2_x ht2_notS]
    have hright1_gt : x - c / 8 < rightEnd t1 := by
      linarith [hright_gt t1 hy0_t1 ht1_x ht1_notS]
    have hright2_lt_x : rightEnd t2 < x := hright_lt_x t2 hy0_t2 ht2_x ht2_notS
    have hright2_sub_right1_lt_c : rightEnd t2 - rightEnd t1 < c := by
      linarith
    have hleft2_lt_right1 : leftEnd t2 < rightEnd t1 := by
      linarith
    exact (hnoS_between t2 hy0_t2 ht2_x ht2_notS (rightEnd t1)
      (hright_mem t1 hy0_t1 ht1_x)) ⟨hleft2_lt_right1, hright1_lt_right2⟩
  obtain ⟨ρ, hρ_pos, hgap_rho⟩ := hgap_exists
  have hcdf_apply : ∀ t : ℝ,
      Statlib.StatFoundation.Convergence.populationCDF ν t = (ν (Set.Iic t)).toReal := by
    intro t
    rfl
  have h_singleton_null : ∀ b : ℝ, ν {b} = 0 := by
    intro b
    have hbound : ∀ ε : ℝ, 0 < ε → ν.real {b} ≤ ε := by
      intro ε hε
      have hcontb : ContinuousAt
          (fun t : ℝ => Statlib.StatFoundation.Convergence.populationCDF ν t) b :=
        hF_cont.continuousAt
      rw [Metric.continuousAt_iff] at hcontb
      obtain ⟨δ, hδ_pos, hδ_close⟩ := hcontb ε hε
      let y : ℝ := b - δ / 2
      have hy_lt_b : y < b := by
        dsimp [y]
        linarith
      have hdist : dist y b < δ := by
        rw [Real.dist_eq]
        have habs : |y - b| = δ / 2 := by
          dsimp [y]
          have : b - δ / 2 - b = -(δ / 2) := by ring
          rw [this, abs_neg, abs_of_pos (half_pos hδ_pos)]
        rw [habs]
        linarith
      have hF_close : |Statlib.StatFoundation.Convergence.populationCDF ν y -
          Statlib.StatFoundation.Convergence.populationCDF ν b| < ε := by
        have := hδ_close hdist
        simpa [Real.dist_eq] using this
      have hF_mono : Statlib.StatFoundation.Convergence.populationCDF ν y ≤
          Statlib.StatFoundation.Convergence.populationCDF ν b :=
        Statlib.StatFoundation.Convergence.populationCDF_mono ν (le_of_lt hy_lt_b)
      have hF_diff : Statlib.StatFoundation.Convergence.populationCDF ν b -
          Statlib.StatFoundation.Convergence.populationCDF ν y < ε := by
        linarith [abs_lt.mp hF_close]
      have hsubset : ({b} : Set ℝ) ⊆ Set.Ioc y b := by
        intro s hs
        rw [Set.mem_singleton_iff] at hs
        subst s
        exact ⟨hy_lt_b, le_rfl⟩
      have hmono_real : ν.real {b} ≤ ν.real (Set.Ioc y b) :=
        MeasureTheory.measureReal_mono hsubset
      have hIoc_eq : Set.Ioc y b = Set.Iic b \ Set.Iic y := by
        ext s
        constructor
        · intro hs
          exact ⟨hs.2, not_le.mpr hs.1⟩
        · intro hs
          exact ⟨not_le.mp hs.2, hs.1⟩
      have hreal_Ioc : ν.real (Set.Ioc y b) =
          Statlib.StatFoundation.Convergence.populationCDF ν b -
            Statlib.StatFoundation.Convergence.populationCDF ν y := by
        calc
          ν.real (Set.Ioc y b) = ν.real (Set.Iic b \ Set.Iic y) := by rw [hIoc_eq]
          _ = ν.real (Set.Iic b) - ν.real (Set.Iic y) := by
            rw [MeasureTheory.measureReal_diff (Set.Iic_subset_Iic.mpr (le_of_lt hy_lt_b))
              measurableSet_Iic]
          _ = Statlib.StatFoundation.Convergence.populationCDF ν b -
                Statlib.StatFoundation.Convergence.populationCDF ν y := by
            simp [MeasureTheory.measureReal_def, hcdf_apply]
      linarith
    have hreal_zero : ν.real {b} = 0 := by
      by_contra hne
      have hpos : 0 < ν.real {b} :=
        lt_of_le_of_ne MeasureTheory.measureReal_nonneg (Ne.symm hne)
      have hle_half : ν.real {b} ≤ ν.real {b} / 2 := hbound _ (half_pos hpos)
      linarith
    have hto : (ν {b}).toReal = 0 := by
      simpa [MeasureTheory.measureReal_def] using hreal_zero
    exact ((ENNReal.toReal_eq_zero_iff (ν {b})).mp hto).resolve_right
      (MeasureTheory.measure_ne_top ν {b})
  let R : ℝ := min (x - y0) (min c ρ)
  have hR_pos : 0 < R := lt_min hxy0_pos (lt_min hc_pos hρ_pos)
  refine ⟨R, hR_pos, ?_⟩
  intro r hr hrR
  have hr_lt_xy0 : r < x - y0 := lt_of_lt_of_le hrR (min_le_left _ _)
  have hr_lt_mincρ : r < min c ρ := lt_of_lt_of_le hrR (min_le_right _ _)
  have hr_lt_c : r < c := lt_of_lt_of_le hr_lt_mincρ (min_le_left _ _)
  have hr_lt_ρ : r < ρ := lt_of_lt_of_le hr_lt_mincρ (min_le_right _ _)
  let t : ℝ := x - r
  have hy0_lt_t : y0 < t := by
    dsimp [t]
    linarith
  have ht_lt_x : t < x := by
    dsimp [t]
    linarith
  by_cases htS : t ∈ S
  · have hzero : x - r - t = 0 := by
      dsimp [t]
      ring
    refine ⟨t, htS, ht_lt_x, ?_, ?_⟩
    · rw [hzero]
    · rw [hzero]
      exact mul_nonneg (le_of_lt he) (le_of_lt hr)
  · have hleft_mem_t : leftEnd t ∈ S := hleft_mem t hy0_lt_t ht_lt_x
    have hright_mem_t : rightEnd t ∈ S := hright_mem t hy0_lt_t ht_lt_x
    have hleft_lt_t : leftEnd t < t := hleft_lt t hy0_lt_t ht_lt_x htS
    have ht_lt_right : t < rightEnd t := hright_gt t hy0_lt_t ht_lt_x htS
    have hright_lt_x_t : rightEnd t < x := hright_lt_x t hy0_lt_t ht_lt_x htS
    have hgap_lt_c : rightEnd t - leftEnd t < c := by
      apply hgap_rho t hy0_lt_t ht_lt_x
      · dsimp [t]
        linarith
      · exact htS
    have htwo_c : c + c = δ := by
      dsimp [c]
      ring
    have hdist_a : |leftEnd t - x| < δ := by
      have hxa : x - leftEnd t < δ := by
        have hxa_eq : x - leftEnd t = r + (t - leftEnd t) := by
          dsimp [t]
          ring
        have ht_left_lt_gap : t - leftEnd t < rightEnd t - leftEnd t := by
          linarith
        rw [hxa_eq]
        linarith [hr_lt_c, ht_left_lt_gap, hgap_lt_c, htwo_c]
      rw [abs_of_neg (by linarith)]
      linarith
    have hdist_b : |rightEnd t - x| < δ := by
      have hxb : x - rightEnd t < δ := by
        linarith [hr_lt_c, htwo_c, ht_lt_right]
      rw [abs_of_neg (by linarith)]
      linarith
    have hpen_a := h_peano_q (leftEnd t) hleft_mem_t hdist_a
    have hpen_b := h_peano_q (rightEnd t) hright_mem_t hdist_b
    have hIoo_sub_compl : Set.Ioo (leftEnd t) (rightEnd t) ⊆ Sᶜ := by
      intro y hy
      rw [Set.mem_compl_iff]
      intro hyS
      exact (hnoS_between t hy0_lt_t ht_lt_x htS y hyS) hy
    have hIoo_null : ν (Set.Ioo (leftEnd t) (rightEnd t)) = 0 :=
      MeasureTheory.measure_mono_null hIoo_sub_compl
        MeasureTheory.Measure.measure_compl_support
    have hIoc_eq : Set.Ioc (leftEnd t) (rightEnd t) =
        Set.Ioo (leftEnd t) (rightEnd t) ∪ {rightEnd t} := by
      ext y
      constructor
      · intro hy
        by_cases hy_eq : y = rightEnd t
        · exact Or.inr hy_eq
        · exact Or.inl ⟨hy.1, lt_of_le_of_ne hy.2 hy_eq⟩
      · intro hy
        rcases hy with hy | hy
        · exact ⟨hy.1, le_of_lt hy.2⟩
        · rw [Set.mem_singleton_iff] at hy
          subst y
          exact ⟨by linarith, le_rfl⟩
    have hIoc_null : ν (Set.Ioc (leftEnd t) (rightEnd t)) = 0 := by
      rw [hIoc_eq]
      exact MeasureTheory.measure_union_null hIoo_null
        (h_singleton_null (rightEnd t))
    have hIoc_eq_diff : Set.Ioc (leftEnd t) (rightEnd t) =
        Set.Iic (rightEnd t) \ Set.Iic (leftEnd t) := by
      ext y
      constructor
      · intro hy
        exact ⟨hy.2, not_le.mpr hy.1⟩
      · intro hy
        exact ⟨not_le.mp hy.2, hy.1⟩
    have hreal_Ioc_null : ν.real (Set.Ioc (leftEnd t) (rightEnd t)) = 0 := by
      simp [MeasureTheory.measureReal_def, hIoc_null]
    have hab_le : leftEnd t ≤ rightEnd t := by linarith
    have hreal_F_eq : ν.real (Set.Iic (rightEnd t)) =
        ν.real (Set.Iic (leftEnd t)) := by
      have hdiff := MeasureTheory.measureReal_diff (μ := ν)
        (s₁ := Set.Iic (rightEnd t)) (s₂ := Set.Iic (leftEnd t))
        (Set.Iic_subset_Iic.mpr hab_le) measurableSet_Iic
      rw [← hIoc_eq_diff, hreal_Ioc_null] at hdiff
      linarith
    have hreal_F_eq' : (ν (Set.Iic (rightEnd t))).toReal =
        (ν (Set.Iic (leftEnd t))).toReal := by
      simpa [MeasureTheory.measureReal_def] using hreal_F_eq
    have hF_eq : Statlib.StatFoundation.Convergence.populationCDF ν (leftEnd t) =
        Statlib.StatFoundation.Convergence.populationCDF ν (rightEnd t) := by
      rw [hcdf_apply (leftEnd t), hcdf_apply (rightEnd t)]
      exact hreal_F_eq'.symm
    let A : ℝ := x - leftEnd t
    let B : ℝ := x - rightEnd t
    have hA_pos : 0 < A := by
      dsimp [A]
      linarith
    have hB_pos : 0 < B := by
      dsimp [B]
      linarith
    have hpen_a' : |Statlib.StatFoundation.Convergence.populationCDF ν (leftEnd t) -
        Statlib.StatFoundation.Convergence.populationCDF ν x + f * A| ≤ q * A := by
      have htmp := hpen_a
      have habs : |leftEnd t - x| = x - leftEnd t := by
        rw [abs_of_neg (by linarith)]
        ring
      have hinside : Statlib.StatFoundation.Convergence.populationCDF ν (leftEnd t) -
          Statlib.StatFoundation.Convergence.populationCDF ν x - f * (leftEnd t - x) =
          Statlib.StatFoundation.Convergence.populationCDF ν (leftEnd t) -
            Statlib.StatFoundation.Convergence.populationCDF ν x + f * (x - leftEnd t) := by
        ring
      rw [habs, hinside] at htmp
      dsimp [A]
      exact htmp
    have hpen_b' : |Statlib.StatFoundation.Convergence.populationCDF ν (rightEnd t) -
        Statlib.StatFoundation.Convergence.populationCDF ν x + f * B| ≤ q * B := by
      have htmp := hpen_b
      have habs : |rightEnd t - x| = x - rightEnd t := by
        rw [abs_of_neg (by linarith)]
        ring
      have hinside : Statlib.StatFoundation.Convergence.populationCDF ν (rightEnd t) -
          Statlib.StatFoundation.Convergence.populationCDF ν x - f * (rightEnd t - x) =
          Statlib.StatFoundation.Convergence.populationCDF ν (rightEnd t) -
            Statlib.StatFoundation.Convergence.populationCDF ν x + f * (x - rightEnd t) := by
        ring
      rw [habs, hinside] at htmp
      dsimp [B]
      exact htmp
    have hFa_upper :
        Statlib.StatFoundation.Convergence.populationCDF ν (leftEnd t) -
            Statlib.StatFoundation.Convergence.populationCDF ν x + f * A ≤ q * A :=
      (abs_le.mp hpen_a').2
    have hFb_lower :
        -(q * B) ≤ Statlib.StatFoundation.Convergence.populationCDF ν (rightEnd t) -
            Statlib.StatFoundation.Convergence.populationCDF ν x + f * B :=
      (abs_le.mp hpen_b').1
    have hineq0 : f * A - f * B ≤ q * A + q * B := by
      linarith [hFa_upper, hFb_lower, hF_eq]
    have hineq1 : (f - q) * (A - B) ≤ 2 * q * B := by
      nlinarith [hineq0]
    have hAB_eq : A - B = rightEnd t - leftEnd t := by
      dsimp [A, B]
      ring
    have hineq1' : (f - q) * (rightEnd t - leftEnd t) ≤ 2 * q * B := by
      rwa [hAB_eq] at hineq1
    have hB_lt_r : B < r := by
      dsimp [B]
      linarith [ht_lt_right]
    have h2q_nonneg : 0 ≤ 2 * q := by positivity
    have h2qB_le : 2 * q * B ≤ 2 * q * r :=
      mul_le_mul_of_nonneg_left (le_of_lt hB_lt_r) h2q_nonneg
    have hineq2 : (f - q) * (rightEnd t - leftEnd t) ≤ 2 * q * r :=
      le_trans hineq1' h2qB_le
    have hfq_pos : 0 < f - q := sub_pos.mpr hq_lt_f
    have hgap_div : rightEnd t - leftEnd t ≤ (2 * q / (f - q)) * r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hfq_pos]
      simpa [mul_comm] using hineq2
    have hgap_le : rightEnd t - leftEnd t ≤ e * r :=
      le_trans hgap_div (mul_le_mul_of_nonneg_right hcoef (le_of_lt hr))
    refine ⟨leftEnd t, hleft_mem_t, by linarith, ?_, ?_⟩
    · have hz_eq : x - r - leftEnd t = t - leftEnd t := by
        dsimp [t]
      rw [hz_eq]
      linarith
    · have hz_eq : x - r - leftEnd t = t - leftEnd t := by
        dsimp [t]
      rw [hz_eq]
      linarith
  /- @proof-region region.target-node.session.2a655cb1773d0ea3 end -/

end Statlib.Imported

