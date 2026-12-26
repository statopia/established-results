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
theorem cdf_local_mass_linear_bound_d27d8261 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν)),
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ A₀ : ℝ, 0 ≤ A₀ ∧
      ∀ r : ℝ, 0 < r → r < r₀ →
        (ν (Set.Icc (x - r) (x + r))).toReal ≤ A₀ * r := by
  /- @proof-region region.target-node.session.49e2cfd27bc90784 begin -/
  intro ν inst p hp x hx_support h_support_smooth hF_cont
  rcases h_support_smooth with ⟨δ, hδ_pos, hS_ord, hF_smooth⟩
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let S : Set ℝ := MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)
  have hF_diff : DifferentiableOn ℝ F S :=
    hF_smooth.differentiableOn (by simp)
  have hF_apply : ∀ t : ℝ, F t = ν.real (Set.Iic t) := by
    intro t
    rfl
  have hF_mono : Monotone F :=
    Statlib.StatFoundation.Convergence.populationCDF_mono ν
  have hxS : x ∈ S := ⟨hx_support, ⟨by linarith, by linarith⟩⟩
  have hS_convex : Convex ℝ S := hS_ord.convex
  have h_noAtoms : NoAtoms ν := by
    refine ⟨?_⟩
    intro t
    have hreal_zero : ν.real ({t} : Set ℝ) = 0 := by
      have hnonneg : 0 ≤ ν.real ({t} : Set ℝ) := by
        change 0 ≤ (ν ({t} : Set ℝ)).toReal
        exact ENNReal.toReal_nonneg
      apply le_antisymm _ hnonneg
      apply le_of_forall_pos_le_add
      intro ε hε
      rcases (Metric.continuousAt_iff.mp hF_cont.continuousAt) ε hε with ⟨η, hηpos, hη⟩
      let u : ℝ := t - η / 2
      have hu_lt : u < t := by
        dsimp [u]
        linarith
      have hhalfpos : 0 < η / 2 := by linarith
      have hudist : dist u t < η := by
        rw [Real.dist_eq]
        change |t - η / 2 - t| < η
        rw [show t - η / 2 - t = -(η / 2) by ring, abs_neg, abs_of_pos hhalfpos]
        linarith
      have hclose : dist (F u) (F t) < ε := hη hudist
      have hsingle_subset : ({t} : Set ℝ) ⊆ Set.Ioc u t := by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst y
        exact ⟨hu_lt, le_rfl⟩
      have hmono_single : ν.real ({t} : Set ℝ) ≤ ν.real (Set.Ioc u t) :=
        MeasureTheory.measureReal_mono hsingle_subset
      have hIoc_eq : Set.Ioc u t = Set.Iic t \ Set.Iic u := by
        ext y
        simp only [Set.mem_Ioc, Set.mem_diff, Set.mem_Iic]
        constructor
        · rintro ⟨huy, hyt⟩
          exact ⟨hyt, not_le_of_gt huy⟩
        · rintro ⟨hyt, hnyu⟩
          exact ⟨lt_of_not_ge hnyu, hyt⟩
      have hdiff : ν.real (Set.Ioc u t) = F t - F u := by
        rw [hF_apply t, hF_apply u, hIoc_eq]
        rw [MeasureTheory.measureReal_diff (Set.Iic_subset_Iic.mpr hu_lt.le) measurableSet_Iic]
      have hFu_le_Ft : F u ≤ F t := hF_mono hu_lt.le
      have hle_dist : F t - F u ≤ dist (F u) (F t) := by
        calc
          F t - F u ≤ |F t - F u| := le_abs_self _
          _ = |F u - F t| := abs_sub_comm _ _
          _ = dist (F u) (F t) := by rw [Real.dist_eq]
      have hlt : ν.real ({t} : Set ℝ) < ε := by
        calc
          ν.real ({t} : Set ℝ) ≤ ν.real (Set.Ioc u t) := hmono_single
          _ = F t - F u := hdiff
          _ ≤ dist (F u) (F t) := hle_dist
          _ < ε := hclose
      simpa using hlt.le
    have hreal_toReal : (ν ({t} : Set ℝ)).toReal = 0 := by
      simpa [MeasureTheory.Measure.real] using hreal_zero
    have hne_top : ν ({t} : Set ℝ) ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    by_contra hzero
    have hrealpos : 0 < (ν ({t} : Set ℝ)).toReal :=
      ENNReal.toReal_pos hzero hne_top
    exact (ne_of_gt hrealpos) hreal_toReal
  by_cases hInt : (interior S).Nonempty
  · have h_unique : UniqueDiffOn ℝ S := uniqueDiffOn_convex hS_convex hInt
    have h_deriv_cont : ContinuousOn (derivWithin F S) S :=
      hF_smooth.continuousOn_derivWithin h_unique (by simp)
    have hderivx : ContinuousWithinAt (derivWithin F S) S x := h_deriv_cont x hxS
    rcases Metric.continuousWithinAt_iff.mp hderivx 1 zero_lt_one with ⟨ε, hεpos, hε⟩
    let L : ℝ := |derivWithin F S x| + 1
    have hL_nonneg : 0 ≤ L := by dsimp [L]; positivity
    have hbound : ∀ t ∈ S, |t - x| < ε → |derivWithin F S t| ≤ L := by
      intro t htS hdistx
      have hdx : dist t x < ε := by simpa [Real.dist_eq] using hdistx
      have hdt := hε htS hdx
      have hdt' : |derivWithin F S t - derivWithin F S x| < 1 := by
        simpa [Real.dist_eq] using hdt
      have habs := abs_sub_abs_le_abs_sub (derivWithin F S t) (derivWithin F S x)
      have : |derivWithin F S t| < |derivWithin F S x| + 1 := by linarith
      exact le_of_lt this
    refine ⟨min ε δ, lt_min hεpos hδ_pos, 2 * L, by linarith, ?_⟩
    intro r hrpos hrlt
    have hrε : r < ε := lt_of_lt_of_le hrlt (min_le_left _ _)
    have hrδ : r < δ := lt_of_lt_of_le hrlt (min_le_right _ _)
    let A : Set ℝ := Set.Icc (x - r) (x + r)
    let M : Set ℝ := A ∩ MeasureTheory.Measure.support ν
    have hcomp_null : ν (MeasureTheory.Measure.support ν)ᶜ = 0 :=
      MeasureTheory.Measure.measure_compl_support
    have hcomp_real_zero : ν.real (MeasureTheory.Measure.support ν)ᶜ = 0 := by
      simpa [MeasureTheory.Measure.real] using hcomp_null
    have hMA_diff_subset : A \ M ⊆ (MeasureTheory.Measure.support ν)ᶜ := by
      intro y hy
      exact fun hys => hy.2 ⟨hy.1, hys⟩
    have hMA_diff_zero : ν.real (A \ M) = 0 :=
      MeasureTheory.measureReal_mono_null hMA_diff_subset hcomp_real_zero
    have hrealM_eq_A : ν.real M = ν.real A :=
      MeasureTheory.measureReal_eq_measureReal_of_null_diff Set.inter_subset_left hMA_diff_zero
    have hA_compact : IsCompact A := CompactIccSpace.isCompact_Icc
    have hM_compact : IsCompact M :=
      hA_compact.inter_right MeasureTheory.Measure.isClosed_support
    have hM_nonempty : M.Nonempty := by
      refine ⟨x, ?_⟩
      exact ⟨⟨by linarith, by linarith⟩, hx_support⟩
    obtain ⟨a, haM, ha_min⟩ := hM_compact.exists_isMinOn hM_nonempty continuousOn_id
    obtain ⟨b, hbM, hb_max⟩ := hM_compact.exists_isMaxOn hM_nonempty continuousOn_id
    have haS : a ∈ S := by
      refine ⟨haM.2, ?_⟩
      constructor <;> linarith [haM.1.1, haM.1.2, hrδ]
    have hbS : b ∈ S := by
      refine ⟨hbM.2, ?_⟩
      constructor <;> linarith [hbM.1.1, hbM.1.2, hrδ]
    have hab_le : a ≤ b := ha_min hbM
    have hIcc_subset_S : Set.Icc a b ⊆ S := hS_ord.out haS hbS
    have hM_eq_Icc : M = Set.Icc a b := by
      apply Set.Subset.antisymm
      · intro y hy
        exact ⟨ha_min hy, hb_max hy⟩
      · intro y hy
        have hyS : y ∈ S := hIcc_subset_S hy
        have hyA : y ∈ A := ⟨by linarith [haM.1.1, hy.1], by linarith [hbM.1.2, hy.2]⟩
        exact ⟨hyA, hyS.1⟩
    have hsingle_real_zero : ν.real ({a} : Set ℝ) = 0 := by
      have hsingle := NoAtoms.measure_singleton (μ := ν) a
      simpa [MeasureTheory.Measure.real] using hsingle
    have hIcc_bound : ν.real (Set.Icc a b) ≤ L * (b - a) := by
      rcases lt_or_eq_of_le hab_le with hab | hab_eq
      · have hderiv_on : ∀ t ∈ Set.Ioo a b, HasDerivAt F (derivWithin F S t) t := by
          intro t ht
          have hIoo_subset : Set.Ioo a b ⊆ S := by
            intro y hy
            exact hIcc_subset_S ⟨hy.1.le, hy.2.le⟩
          have htS : t ∈ S := hIoo_subset ht
          have hS_nhds : S ∈ nhds t :=
            Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) hIoo_subset
          exact (hF_diff t htS).hasDerivWithinAt.hasDerivAt hS_nhds
        obtain ⟨c, hc_ab, hc_eq⟩ :=
          exists_hasDerivAt_eq_slope F (fun t => derivWithin F S t) hab
            hF_cont.continuousOn hderiv_on
        have hcS : c ∈ S := hIcc_subset_S ⟨hc_ab.1.le, hc_ab.2.le⟩
        have hc_abs : |c - x| < ε := by
          apply abs_lt.mpr
          constructor
          · linarith [haM.1.1, hc_ab.1, hrε]
          · linarith [hbM.1.2, hc_ab.2, hrε]
        have hc_bound : |derivWithin F S c| ≤ L := hbound c hcS hc_abs
        have hslope_abs : |(F b - F a) / (b - a)| ≤ L := by
          rw [← hc_eq]
          exact hc_bound
        have hbapos : 0 < b - a := sub_pos.mpr hab
        have hdiff_bound : F b - F a ≤ L * (b - a) := by
          have hmul := mul_le_mul_of_nonneg_right hslope_abs hbapos.le
          have hcancel : |(F b - F a) / (b - a)| * (b - a) = |F b - F a| := by
            rw [abs_div, abs_of_pos hbapos, div_mul_cancel₀ _ hbapos.ne']
          have hle_abs : F b - F a ≤ |F b - F a| := le_abs_self _
          linarith
        have hIoc_eq : Set.Ioc a b = Set.Iic b \ Set.Iic a := by
          ext y
          simp only [Set.mem_Ioc, Set.mem_diff, Set.mem_Iic]
          constructor
          · rintro ⟨hay, hyb⟩
            exact ⟨hyb, not_le_of_gt hay⟩
          · rintro ⟨hyb, hnya⟩
            exact ⟨lt_of_not_ge hnya, hyb⟩
        have hIoc_real : ν.real (Set.Ioc a b) = F b - F a := by
          rw [hF_apply b, hF_apply a, hIoc_eq]
          rw [MeasureTheory.measureReal_diff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic]
        have hIoc_subset_Icc : Set.Ioc a b ⊆ Set.Icc a b := by
          intro y hy
          exact ⟨hy.1.le, hy.2⟩
        have hdiff_single : Set.Icc a b \ Set.Ioc a b = ({a} : Set ℝ) := by
          ext y
          constructor
          · rintro ⟨⟨hay, hyb⟩, hnot⟩
            have hna : ¬ a < y := fun hlt => hnot ⟨hlt, hyb⟩
            exact le_antisymm (le_of_not_gt hna) hay
          · intro hy
            rw [Set.mem_singleton_iff] at hy
            subst y
            refine ⟨⟨le_rfl, hab.le⟩, ?_⟩
            simp
        have hIcc_Ioc : ν.real (Set.Icc a b) = ν.real (Set.Ioc a b) := by
          apply (MeasureTheory.measureReal_eq_measureReal_of_null_diff hIoc_subset_Icc ?_).symm
          rw [hdiff_single]
          exact hsingle_real_zero
        calc
          ν.real (Set.Icc a b) = ν.real (Set.Ioc a b) := hIcc_Ioc
          _ = F b - F a := hIoc_real
          _ ≤ L * (b - a) := hdiff_bound
      · subst b
        have hIcc_diag : Set.Icc a a = ({a} : Set ℝ) := by
          ext y
          simp
        rw [hIcc_diag]
        simpa using hsingle_real_zero.le
    have hM_real_bound : ν.real M ≤ (2 * L) * r := by
      rw [hM_eq_Icc]
      calc
        ν.real (Set.Icc a b) ≤ L * (b - a) := hIcc_bound
        _ ≤ L * (2 * r) := by
          apply mul_le_mul_of_nonneg_left _ hL_nonneg
          linarith [haM.1.1, hbM.1.2]
        _ = (2 * L) * r := by ring
    have hreal_bound : ν.real A ≤ (2 * L) * r := by
      rw [← hrealM_eq_A]
      exact hM_real_bound
    simpa [MeasureTheory.Measure.real] using hreal_bound
  · have hInt_of_lt : ∀ {a b : ℝ}, a ∈ S → b ∈ S → a < b → (interior S).Nonempty := by
      intro a b haS hbS hab
      let m : ℝ := (a + b) / 2
      have hm_ab : a < m ∧ m < b := by
        dsimp [m]
        constructor <;> linarith
      have hIoo_subset_S : Set.Ioo a b ⊆ S := by
        intro y hy
        exact hS_ord.out haS hbS ⟨hy.1.le, hy.2.le⟩
      have hmem : S ∈ nhds m :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hm_ab) hIoo_subset_S
      exact ⟨m, mem_interior_iff_mem_nhds.mpr hmem⟩
    have hS_subset_singleton : S ⊆ ({x} : Set ℝ) := by
      intro y hy
      rw [Set.mem_singleton_iff]
      by_contra hyx
      rcases lt_or_gt_of_ne hyx with hy_lt_x | hx_lt_y
      · exact hInt (hInt_of_lt hy hxS hy_lt_x)
      · exact hInt (hInt_of_lt hxS hy hx_lt_y)
    refine ⟨δ, hδ_pos, 0, le_rfl, ?_⟩
    intro r hrpos hrlt
    let A : Set ℝ := Set.Icc (x - r) (x + r)
    have hsingle_null : ν ({x} : Set ℝ) = 0 :=
      NoAtoms.measure_singleton (μ := ν) x
    have hcomp_null : ν (MeasureTheory.Measure.support ν)ᶜ = 0 :=
      MeasureTheory.Measure.measure_compl_support
    have hunion_null : ν ((MeasureTheory.Measure.support ν)ᶜ ∪ ({x} : Set ℝ)) = 0 := by
      apply le_antisymm _ (zero_le _)
      calc
        ν ((MeasureTheory.Measure.support ν)ᶜ ∪ ({x} : Set ℝ))
            ≤ ν (MeasureTheory.Measure.support ν)ᶜ + ν ({x} : Set ℝ) :=
              MeasureTheory.measure_union_le _ _
        _ = 0 := by simp [hcomp_null, hsingle_null]
    have hA_subset : A ⊆ (MeasureTheory.Measure.support ν)ᶜ ∪ ({x} : Set ℝ) := by
      intro y hy
      by_cases hys : y ∈ MeasureTheory.Measure.support ν
      · have hyIoo : y ∈ Set.Ioo (x - δ) (x + δ) := by
          constructor <;> linarith [hy.1, hy.2, hrlt]
        have hyS : y ∈ S := ⟨hys, hyIoo⟩
        have hyx : y ∈ ({x} : Set ℝ) := by
          simpa using hS_subset_singleton hyS
        exact Or.inr hyx
      · exact Or.inl hys
    have hA_null : ν A = 0 := MeasureTheory.measure_mono_null hA_subset hunion_null
    simpa [A, hA_null]
  /- @proof-region region.target-node.session.49e2cfd27bc90784 end -/

end Statlib.Imported

