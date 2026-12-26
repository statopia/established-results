import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3420828146_2cdef432_4927278c
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_4063993149_ebeedf19_e05dc5c3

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
theorem local_interval_mass_all_support_positions_0d94180f : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (δ₀ : ℝ) (hδ₀_pos : 0 < δ₀)
    (h_support_ord : Set.OrdConnected
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)))
    (h_support_smooth : ContDiffOn ℝ (p + 1)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀))),
    ∃ ε : ℝ, 0 < ε ∧
      (∀ y : ℝ, ν ({y} : Set ℝ) = 0) ∧
      (∀ a b : ℝ, x - ε ≤ a → a < b → b ≤ x + ε →
        (ν (Set.Ioc a b)).toReal =
          ∫ y in a..b,
            Set.indicator (MeasureTheory.Measure.support ν) (densityAt ν) y) := by
  /- @proof-region region.target-node.session.3e7f34cd97bc96c5 begin -/
  intro ν hprob p hp x hx_support hF_cont δ₀ hδ₀_pos h_support_ord h_support_smooth
  obtain ⟨δ, hδ_pos, hδ_le, hderiv, hcont, hint⟩ :=
    local_cdf_derivative_interval_mass_2cdef432 ν p hp x hx_support hF_cont δ₀ hδ₀_pos h_support_ord h_support_smooth
  have hpcdf : ∀ z : ℝ,
      Statlib.StatFoundation.Convergence.populationCDF ν z =
        (ν (Set.Iic z)).toReal := by
    intro z
    rfl
  let F := Statlib.StatFoundation.Convergence.populationCDF ν
  have h_atom_all : ∀ y : ℝ, ν ({y} : Set ℝ) = 0 := by
    intro y
    have hreal_bound : ∀ ε : ℝ, 0 < ε → (ν ({y} : Set ℝ)).toReal < ε := by
      intro ε hε
      have hnear : {z : ℝ | |F z - F y| < ε} ∈ nhds y := by
        have hval : Set.Ioo (F y - ε) (F y + ε) ∈ nhds (F y) :=
          Ioo_mem_nhds (by linarith) (by linarith)
        have hpre := hF_cont.continuousAt hval
        filter_upwards [hpre] with z hz
        exact abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      obtain ⟨η, hη_pos, hball⟩ := Metric.mem_nhds_iff.mp hnear
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hη_pos
      let d : ℝ := 1 / ((n : ℝ) + 1)
      have hd_pos : 0 < d := by positivity
      have hd_lt : d < η := hn
      have hmem_ball : y - d ∈ Metric.ball y η := by
        simp [Metric.mem_ball, abs_of_pos hd_pos, hd_lt]
      have hclose : |F (y - d) - F y| < ε := hball hmem_ball
      have hsub_meas : (ν ({y} : Set ℝ)) ≤ ν (Set.Ioc (y - d) y) :=
        MeasureTheory.measure_mono (by
          intro z hz
          rw [Set.mem_singleton_iff] at hz
          subst z
          exact ⟨by linarith, le_rfl⟩)
      have htoReal_le : (ν ({y} : Set ℝ)).toReal ≤
          (ν (Set.Ioc (y - d) y)).toReal :=
        ENNReal.toReal_mono (measure_ne_top ν (Set.Ioc (y - d) y)) hsub_meas
      have hset_eq : Set.Ioc (y - d) y = Set.Iic y \ Set.Iic (y - d) := by
        ext z
        simp only [Set.mem_Ioc, Set.mem_diff, Set.mem_Iic]
        constructor
        · rintro ⟨hz1, hz2⟩
          exact ⟨hz2, not_le.mpr hz1⟩
        · rintro ⟨hz1, hz2⟩
          exact ⟨lt_of_not_ge hz2, hz1⟩
      have hdiff_eq : (ν (Set.Ioc (y - d) y)).toReal = F y - F (y - d) := by
        rw [hset_eq]
        have hsub_iic : Set.Iic (y - d) ⊆ Set.Iic y := by
          intro z hz
          exact le_trans (Set.mem_Iic.mp hz) (by linarith)
        have hmd := MeasureTheory.measureReal_diff
          (μ := ν) hsub_iic measurableSet_Iic (measure_ne_top ν (Set.Iic y))
        simpa [F, hpcdf, MeasureTheory.measureReal_def] using hmd
      have hdiff_lt : F y - F (y - d) < ε := by
        have h1 := (abs_lt.mp hclose).1
        linarith
      exact lt_of_le_of_lt htoReal_le (by rw [hdiff_eq]; exact hdiff_lt)
    have hzero_real : (ν ({y} : Set ℝ)).toReal = 0 := by
      by_contra hne
      have hpos : 0 < (ν ({y} : Set ℝ)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      exact (lt_irrefl _) (hreal_bound _ hpos)
    rcases (ENNReal.toReal_eq_zero_iff (ν ({y} : Set ℝ))).mp hzero_real with h0 | htop
    · exact h0
    · exact absurd htop (measure_ne_top ν ({y} : Set ℝ))
  refine ⟨δ / 2, half_pos hδ_pos, h_atom_all, ?_⟩
  intro a b ha hab hb
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let T0 : Set ℝ := S ∩ Set.Ioo (x - δ₀) (x + δ₀)
  let V : Set ℝ := interior T0 ∩ Set.Ioo (x - δ) (x + δ)
  have hT0_nonempty : T0.Nonempty := by
    refine ⟨x, ?_, ?_⟩
    · exact hx_support
    · exact ⟨by linarith, by linarith⟩
  have hT0_bddBelow : BddBelow T0 := by
    refine ⟨x - δ₀, ?_⟩
    intro y hy
    exact le_of_lt hy.2.1
  have hT0_bddAbove : BddAbove T0 := by
    refine ⟨x + δ₀, ?_⟩
    intro y hy
    exact le_of_lt hy.2.2
  let l : ℝ := sInf T0
  let r : ℝ := sSup T0
  have hT0_ord : T0.OrdConnected := h_support_ord
  have h_boundary : ∀ y ∈ T0, y ∉ interior T0 → y = l ∨ y = r := by
    intro y hyT hyInt
    by_contra h
    push_neg at h
    have hly_le : l ≤ y := csInf_le hT0_bddBelow hyT
    have hyr_le : y ≤ r := le_csSup hT0_bddAbove hyT
    have hly : l < y := lt_of_le_of_ne hly_le (Ne.symm h.1)
    have hyr : y < r := lt_of_le_of_ne hyr_le h.2
    obtain ⟨a', ha'T, ha'y⟩ := exists_lt_of_csInf_lt hT0_nonempty hly
    obtain ⟨b', hb'T, hyb'⟩ := exists_lt_of_lt_csSup hT0_nonempty hyr
    have hIcc_sub : Set.Icc a' b' ⊆ T0 :=
      (Set.ordConnected_iff.mp hT0_ord) a' ha'T b' hb'T (by linarith)
    have hIoo_sub : Set.Ioo a' b' ⊆ T0 :=
      fun z hz => hIcc_sub (Set.Ioo_subset_Icc_self hz)
    have hIoo_sub_int : Set.Ioo a' b' ⊆ interior T0 := by
      have hmono := interior_mono hIoo_sub
      rwa [interior_Ioo] at hmono
    exact hyInt (hIoo_sub_int ⟨ha'y, hyb'⟩)
  have hV_open : IsOpen V := by
    exact isOpen_interior.inter isOpen_Ioo
  have hV_ord : V.OrdConnected := by
    have hIoo_ord : (Set.Ioo (x - δ) (x + δ)).OrdConnected := by
      rw [Set.ordConnected_iff]
      intro u hu v hv huv z hz
      exact ⟨lt_of_lt_of_le hu.1 hz.1, lt_of_le_of_lt hz.2 hv.2⟩
    exact (hT0_ord.interior).inter hIoo_ord
  have hV_sub_U : V ⊆ interior S ∩ Set.Ioo (x - δ) (x + δ) := by
    intro y hy
    refine ⟨?_, hy.2⟩
    exact interior_mono (s := T0) (t := S) (fun z hz => hz.1) hy.1
  have hcontV : ContinuousOn (densityAt ν) V := hcont.mono hV_sub_U
  have hnonnegV : ∀ y : ℝ, y ∈ V → 0 ≤ densityAt ν y := by
    intro y hy
    exact (hderiv y (hV_sub_U hy)).2.2
  have h_interval : ∀ c d : ℝ, c < d → Set.Icc c d ⊆ V →
      ν.real (Set.Ioc c d) = ∫ y in Set.Ioc c d, densityAt ν y := by
    intro c d hcd hsub
    have hsubU : Set.Icc c d ⊆ interior S ∩ Set.Ioo (x - δ) (x + δ) :=
      fun z hz => hV_sub_U (hsub hz)
    have hc : x - δ < c := (hsubU (by simp [hcd.le])).2.1
    have hd : d < x + δ := (hsubU (by simp [hcd.le])).2.2
    have hsubS : Set.Icc c d ⊆ interior S := fun z hz => (hsubU hz).1
    have hprev := hint c d hcd hc hd hsubS
    rw [intervalIntegral.integral_of_le hcd.le] at hprev
    simpa [MeasureTheory.measureReal_def] using hprev
  have h_outside : ν ((Set.Ioc a b) \ V) = 0 := by
    have hsub : (Set.Ioc a b) \ V ⊆ Sᶜ ∪ ({l} ∪ {r}) := by
      intro y hy
      by_cases hyS : y ∈ S
      · have hyIoc : y ∈ Set.Ioc a b := hy.1
        have hyIooδ : y ∈ Set.Ioo (x - δ) (x + δ) := by
          refine ⟨?_, ?_⟩ <;> linarith [hyIoc.1, hyIoc.2, hδ_pos]
        have hyIooδ₀ : y ∈ Set.Ioo (x - δ₀) (x + δ₀) := by
          refine ⟨?_, ?_⟩ <;> linarith [hyIoc.1, hyIoc.2, hδ_le, hδ_pos]
        have hyT0 : y ∈ T0 := ⟨hyS, hyIooδ₀⟩
        have hynotInt : y ∉ interior T0 := by
          intro hInt
          exact hy.2 ⟨hInt, hyIooδ⟩
        rcases h_boundary y hyT0 hynotInt with hyl | hyr
        · exact Or.inr (Or.inl hyl)
        · exact Or.inr (Or.inr hyr)
      · exact Or.inl hyS
    have hScompl : ν (Sᶜ) = 0 := MeasureTheory.Measure.measure_compl_support
    have hpts : ν ({l} ∪ {r}) = 0 :=
      MeasureTheory.measure_union_null (h_atom_all l) (h_atom_all r)
    have hunion : ν (Sᶜ ∪ ({l} ∪ {r})) = 0 :=
      MeasureTheory.measure_union_null hScompl hpts
    exact MeasureTheory.measure_mono_null hsub hunion
  have hchild := interval_mass_extension_open_convex_ebeedf19
    ν (densityAt ν) V a b hab hV_open hV_ord hcontV hnonnegV h_atom_all h_interval h_outside
  obtain ⟨hchild_int, _⟩ := hchild
  have hdiff_vol : volume ((S \ V) ∩ Set.Ioc a b) = 0 := by
    have hsub : (S \ V) ∩ Set.Ioc a b ⊆ ({l} ∪ {r} : Set ℝ) := by
      intro y hy
      have hyS : y ∈ S := hy.1.1
      have hynotV : y ∉ V := hy.1.2
      have hyIoc : y ∈ Set.Ioc a b := hy.2
      have hyIooδ : y ∈ Set.Ioo (x - δ) (x + δ) := by
        refine ⟨?_, ?_⟩ <;> linarith [hyIoc.1, hyIoc.2, hδ_pos]
      have hyIooδ₀ : y ∈ Set.Ioo (x - δ₀) (x + δ₀) := by
        refine ⟨?_, ?_⟩ <;> linarith [hyIoc.1, hyIoc.2, hδ_le, hδ_pos]
      have hyT0 : y ∈ T0 := ⟨hyS, hyIooδ₀⟩
      have hynotInt : y ∉ interior T0 := by
        intro hInt
        exact hynotV ⟨hInt, hyIooδ⟩
      rcases h_boundary y hyT0 hynotInt with hyl | hyr
      · exact Or.inl hyl
      · exact Or.inr hyr
    have hpts : volume (({l} ∪ {r}) : Set ℝ) = 0 :=
      MeasureTheory.measure_union_null Real.volume_singleton Real.volume_singleton
    exact MeasureTheory.measure_mono_null hsub hpts
  have hbad_vol : volume {y : ℝ | y ∈ Set.Ioc a b ∧
      Set.indicator S (densityAt ν) y ≠ Set.indicator V (densityAt ν) y} = 0 := by
    have hsub : {y : ℝ | y ∈ Set.Ioc a b ∧
        Set.indicator S (densityAt ν) y ≠ Set.indicator V (densityAt ν) y} ⊆
        (S \ V) ∩ Set.Ioc a b := by
      intro y hy
      rcases hy with ⟨hyIoc, hneq⟩
      have hyS : y ∈ S := by
        by_contra hyS
        have hyV : y ∉ V := by
          intro hyV
          exact hyS (interior_subset (hV_sub_U hyV).1)
        exact hneq (by simp [Set.indicator_of_notMem hyS,
          Set.indicator_of_notMem hyV])
      have hyV : y ∉ V := by
        intro hyV
        have hyS' : y ∈ S := interior_subset (hV_sub_U hyV).1
        exact hneq (by simp [Set.indicator_of_mem hyS',
          Set.indicator_of_mem hyV])
      exact ⟨⟨hyS, hyV⟩, hyIoc⟩
    exact MeasureTheory.measure_mono_null hsub hdiff_vol
  have hae_vol : ∀ᵐ y : ℝ ∂volume,
      y ∈ Set.Ioc a b → Set.indicator S (densityAt ν) y =
        Set.indicator V (densityAt ν) y := by
    rw [MeasureTheory.ae_iff]
    have hseteq : {y : ℝ | ¬(y ∈ Set.Ioc a b →
        Set.indicator S (densityAt ν) y = Set.indicator V (densityAt ν) y)} =
        {y : ℝ | y ∈ Set.Ioc a b ∧
          Set.indicator S (densityAt ν) y ≠ Set.indicator V (densityAt ν) y} := by
      ext y
      simp only [Set.mem_setOf_eq, _root_.not_imp, ne_eq]
    rw [hseteq]
    exact hbad_vol
  have hae_restrict :
      (fun y => Set.indicator S (densityAt ν) y) =ᵐ[volume.restrict (Set.Ioc a b)]
        (fun y => Set.indicator V (densityAt ν) y) := by
    change ∀ᵐ y ∂(volume.restrict (Set.Ioc a b)),
      Set.indicator S (densityAt ν) y = Set.indicator V (densityAt ν) y
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    exact hae_vol
  have hint_eq : (∫ y in Set.Ioc a b, Set.indicator S (densityAt ν) y) =
      ∫ y in Set.Ioc a b, Set.indicator V (densityAt ν) y :=
    MeasureTheory.integral_congr_ae hae_restrict
  calc
    (ν (Set.Ioc a b)).toReal = ν.real (Set.Ioc a b) := by
      rw [MeasureTheory.measureReal_def]
    _ = ∫ y in Set.Ioc a b, Set.indicator V (densityAt ν) y := hchild_int
    _ = ∫ y in Set.Ioc a b, Set.indicator S (densityAt ν) y := hint_eq.symm
    _ = ∫ y in a..b, Set.indicator S (densityAt ν) y := by
      rw [intervalIntegral.integral_of_le hab.le]

  /- @proof-region region.target-node.session.3e7f34cd97bc96c5 end -/

end Statlib.Imported

