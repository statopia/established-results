import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_388756342_71a8362b_6f7406d2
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
theorem local_support_density_representation_e21047d6 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (h_support_smooth : ∃ δ₀ : ℝ, 0 < δ₀ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)) ∧
      ContDiffOn ℝ (p + 1) (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)))
    (hf_pos : 0 < densityAt ν x),
    ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℝ → ℝ,
      let C := MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)
      x ∈ C ∧
      Set.OrdConnected C ∧
      ContinuousOn G C ∧
      (∀ y ∈ C, 0 ≤ G y) ∧
      G x = densityAt ν x ∧
      ν.restrict C =
        (((volume : Measure ℝ).withDensity
          (fun y : ℝ => ENNReal.ofReal (G y))).restrict C) ∧
      (∀ y ∈ C, G y =
        iteratedDerivWithin 1 (Statlib.StatFoundation.Convergence.populationCDF ν) C y) ∧
      (∀ y ∈ C, ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ p + 1 →
        iteratedDerivWithin ℓ (Statlib.StatFoundation.Convergence.populationCDF ν) C y =
        iteratedDerivWithin ℓ (Statlib.StatFoundation.Convergence.populationCDF ν)
          (MeasureTheory.Measure.support ν) y) ∧
      G x = iteratedDerivWithin 1 (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν) x := by
  /- @proof-region region.target-node.session.6abf799fe500b7a3 begin -/
  classical
  intro ν hν p hp x hx_support hF_cont h_support_smooth hf_pos
  rcases h_support_smooth with ⟨δ₀, hδ₀, hOrd₀, hSmooth₀⟩
  set S : Set ℝ := MeasureTheory.Measure.support ν
  set F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  set δ : ℝ := δ₀ / 2 with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    positivity
  have hδlt : δ < δ₀ := by
    rw [hδdef]
    linarith
  set C : Set ℝ := S ∩ Set.Ioo (x - δ) (x + δ)
  set G : ℝ → ℝ := fun y => iteratedDerivWithin 1 F C y
  have hCsubA : C ⊆ S ∩ Set.Ioo (x - δ₀) (x + δ₀) := by
    intro y hy
    rcases hy with ⟨hyS, hyI⟩
    refine ⟨hyS, ?_⟩
    rcases hyI with ⟨hyl, hyr⟩
    constructor <;> linarith
  have hxC : x ∈ C := by
    rw [show x ∈ C ↔ x ∈ S ∧ x ∈ Set.Ioo (x - δ) (x + δ) from Iff.rfl]
    exact ⟨hx_support, by constructor <;> linarith⟩
  have hC_ord : C.OrdConnected := by
    constructor
    intro a ha b hb t ht
    have haA := hCsubA ha
    have hbA := hCsubA hb
    have htA := hOrd₀.out' haA hbA ht
    rcases ha with ⟨_, haI⟩
    rcases hb with ⟨_, hbI⟩
    have hat : a ≤ t := ht.1
    have hbt : t ≤ b := ht.2
    refine ⟨htA.1, ?_⟩
    constructor <;> linarith [haI.1, haI.2, hbI.1, hbI.2, hat, hbt]
  have hν_all : ∀ z : ℝ, ν {z} = 0 := by
    intro z
    let seq : ℕ → ℝ := fun n => z - (1 : ℝ) / (n + 1 : ℝ)
    have hseq_lt : ∀ n : ℕ, seq n < z := by
      intro n
      have hpos : (0 : ℝ) < (1 : ℝ) / (n + 1 : ℝ) := by positivity
      dsimp [seq]
      linarith
    have hrec : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds z) := by
      dsimp [seq]
      simpa using hrec.const_sub z
    have hFseq : Filter.Tendsto (fun n => F (seq n)) Filter.atTop (nhds (F z)) :=
      (hF_cont.tendsto z).comp hseq_tendsto
    have hdiff : Filter.Tendsto (fun n => F z - F (seq n)) Filter.atTop (nhds 0) := by
      simpa using hFseq.const_sub (F z)
    have hbound : ∀ n : ℕ, (ν {z}).toReal ≤ F z - F (seq n) := by
      intro n
      have hlt := hseq_lt n
      have hle : seq n ≤ z := le_of_lt hlt
      have hunion : Set.Iic z = Set.Iic (seq n) ∪ Set.Ioc (seq n) z := by
        ext y
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hy
          by_cases hys : y ≤ seq n
          · exact Or.inl hys
          · exact Or.inr ⟨lt_of_not_ge hys, hy⟩
        · rintro (hy | ⟨hy1, hy2⟩)
          · exact le_trans hy hle
          · exact hy2
      have hdisj : Disjoint (Set.Iic (seq n)) (Set.Ioc (seq n) z) := by
        rw [Set.disjoint_left]
        intro y hy1 hy2
        exact not_lt_of_ge hy1 hy2.1
      have hadd : ν (Set.Iic z) = ν (Set.Iic (seq n)) + ν (Set.Ioc (seq n) z) := by
        rw [hunion]
        exact measure_union hdisj measurableSet_Ioc
      have htoReal_add : (ν (Set.Iic z)).toReal =
          (ν (Set.Iic (seq n))).toReal + (ν (Set.Ioc (seq n) z)).toReal := by
        rw [hadd, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
      have hsingle_subset : ({z} : Set ℝ) ⊆ Set.Ioc (seq n) z := by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst y
        exact ⟨hlt, le_rfl⟩
      have hmeasure_le : ν {z} ≤ ν (Set.Ioc (seq n) z) :=
        measure_mono hsingle_subset
      have htoReal_le : (ν {z}).toReal ≤ (ν (Set.Ioc (seq n) z)).toReal :=
        ENNReal.toReal_mono (measure_ne_top ν _) hmeasure_le
      have hFz : F z = (ν (Set.Iic z)).toReal := rfl
      have hFs : F (seq n) = (ν (Set.Iic (seq n))).toReal := rfl
      rw [hFz, hFs, htoReal_add]
      linarith
    have hconst_le : (ν {z}).toReal ≤ 0 := by
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hdiff (Filter.Eventually.of_forall hbound)
    have hnonneg : 0 ≤ (ν {z}).toReal := ENNReal.toReal_nonneg
    have htoReal_zero : (ν {z}).toReal = 0 := le_antisymm hconst_le hnonneg
    rcases (ENNReal.toReal_eq_zero_iff (ν {z})).mp htoReal_zero with h | h
    · exact h
    · exact (measure_ne_top ν {z} h).elim
  have hC_unique : UniqueDiffOn ℝ C := by
    have hν_singleton : ν {x} = 0 := hν_all x
    have hopen_pos : ∀ {U : Set ℝ}, IsOpen U → x ∈ U → ν U ≠ 0 := by
      intro U hUopen hxU hzero
      have hcomp_ae : Uᶜ ∈ MeasureTheory.ae ν := by
        rw [MeasureTheory.mem_ae_iff]
        simpa using hzero
      have hsub : ν.support ⊆ Uᶜ :=
        MeasureTheory.Measure.support_subset_of_isClosed (μ := ν) (t := Uᶜ)
          (isClosed_compl_iff.mpr hUopen) hcomp_ae
      exact (hsub hx_support) hxU
    have hexists_ne : ∃ y ∈ C, y ≠ x := by
      by_contra hnone
      push_neg at hnone
      let U : Set ℝ := Set.Ioo (x - δ) (x + δ)
      have hxU : x ∈ U := ⟨by linarith, by linarith⟩
      have hUsub : U ⊆ ({x} : Set ℝ) ∪ Sᶜ := by
        intro yy hyU
        by_cases hyS : yy ∈ S
        · left
          exact hnone yy ⟨hyS, hyU⟩
        · right
          exact hyS
      have hnull_union : ν (({x} : Set ℝ) ∪ Sᶜ) = 0 := by
        apply le_antisymm ?_ (zero_le _)
        calc
          ν (({x} : Set ℝ) ∪ Sᶜ) ≤ ν {x} + ν Sᶜ := measure_union_le ({x} : Set ℝ) Sᶜ
          _ = 0 := by
            rw [hν_singleton, MeasureTheory.Measure.measure_compl_support, add_zero]
      have hUzero : ν U = 0 := measure_mono_null hUsub hnull_union
      exact hopen_pos isOpen_Ioo hxU hUzero
    rcases hexists_ne with ⟨y₀, hy₀C, hy₀ne⟩
    intro z hz
    have hz_neighbor : ∃ w ∈ C, w ≠ z := by
      by_cases hzx : z = x
      · subst z
        exact ⟨y₀, hy₀C, hy₀ne⟩
      · exact ⟨x, hxC, Ne.symm hzx⟩
    rcases hz_neighbor with ⟨w, hwC, hwne⟩
    rcases lt_or_gt_of_ne hwne with hwlt | hzlt
    · by_cases hright : ∃ v, v ∈ C ∧ z < v
      · rcases hright with ⟨v, hvC, hzv⟩
        have hIoo_nhd : Set.Ioo w v ∈ nhds z :=
          isOpen_Ioo.mem_nhds ⟨by linarith, hzv⟩
        have hIoo_sub : Set.Ioo w v ⊆ C := by
          intro t ht
          exact hC_ord.out' hwC hvC ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        exact uniqueDiffWithinAt_of_mem_nhds (Filter.mem_of_superset hIoo_nhd hIoo_sub)
      · push_neg at hright
        have hle : ∀ v ∈ C, v ≤ z := hright
        let m : ℝ := (w + z) / 2
        have hwm : w < m := by dsimp [m]; linarith
        have hmz : m < z := by dsimp [m]; linarith
        have hev : C =ᶠ[nhds z] Set.Iic z := by
          apply Filter.mem_of_superset
            (isOpen_Ioo.mem_nhds (show z ∈ Set.Ioo m (z + 1) by constructor <;> linarith))
          intro t ht
          apply propext
          constructor
          · intro htC
            exact hle t htC
          · intro htz
            exact hC_ord.out' hwC hz ⟨le_of_lt (by linarith [ht.1]), htz⟩
        have heq : nhdsWithin z C = nhdsWithin z (Set.Iic z) :=
          nhdsWithin_eq_iff_eventuallyEq.mpr hev
        exact (uniqueDiffWithinAt_congr heq).mpr (uniqueDiffWithinAt_Iic z)
    · by_cases hleft : ∃ v, v ∈ C ∧ v < z
      · rcases hleft with ⟨v, hvC, hvz⟩
        have hIoo_nhd : Set.Ioo v w ∈ nhds z :=
          isOpen_Ioo.mem_nhds ⟨hvz, by linarith⟩
        have hIoo_sub : Set.Ioo v w ⊆ C := by
          intro t ht
          exact hC_ord.out' hvC hwC ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        exact uniqueDiffWithinAt_of_mem_nhds (Filter.mem_of_superset hIoo_nhd hIoo_sub)
      · push_neg at hleft
        have hge : ∀ v ∈ C, z ≤ v := hleft
        let m : ℝ := (z + w) / 2
        have hzm : z < m := by dsimp [m]; linarith
        have hmw : m < w := by dsimp [m]; linarith
        have hev : C =ᶠ[nhds z] Set.Ici z := by
          apply Filter.mem_of_superset
            (isOpen_Ioo.mem_nhds (show z ∈ Set.Ioo (z - 1) m by constructor <;> linarith))
          intro t ht
          apply propext
          constructor
          · intro htC
            exact hge t htC
          · intro hzt
            exact hC_ord.out' hz hwC ⟨hzt, le_of_lt (by linarith [ht.2])⟩
        have heq : nhdsWithin z C = nhdsWithin z (Set.Ici z) :=
          nhdsWithin_eq_iff_eventuallyEq.mpr hev
        exact (uniqueDiffWithinAt_congr heq).mpr (uniqueDiffWithinAt_Ici z)
  have hCsmooth : ContDiffOn ℝ (p + 1) F C := hSmooth₀.mono hCsubA
  have hderiv_eq : ∀ y ∈ C, ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ p + 1 →
      iteratedDerivWithin ℓ F C y = iteratedDerivWithin ℓ F S y := by
    intro y hy ℓ hℓ hℓp
    rcases hy with ⟨hyS, hyI⟩
    have hu : Set.Ioo (x - δ) (x + δ) ∈ nhds y := isOpen_Ioo.mem_nhds hyI
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedDerivWithin_eq_iteratedFDerivWithin]
    exact congrArg (fun φ => φ (fun _ : Fin ℓ => (1 : ℝ)))
      (iteratedFDerivWithin_inter (𝕜 := ℝ) (f := F) (n := ℓ) hu)
  have hG_cont : ContinuousOn G C := by
    change ContinuousOn (iteratedDerivWithin 1 F C) C
    exact hCsmooth.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.le_add_left 1 p) hC_unique
  have hG_nonneg : ∀ y ∈ C, 0 ≤ G y := by
    intro y hy
    change 0 ≤ iteratedDerivWithin 1 F C y
    rw [iteratedDerivWithin_one]
    have hFmono : Monotone F := Statlib.StatFoundation.Convergence.populationCDF_mono ν
    exact MonotoneOn.derivWithin_nonneg (hFmono.monotoneOn C)
  have h_interval : ∀ a b : ℝ, a ∈ C → b ∈ C → a < b →
      F b - F a = ∫ t in a..b, G t := by
    intro a b haC hbC hab
    have haI : a ∈ Set.Ioo (x - δ) (x + δ) := haC.2
    have hbI : b ∈ Set.Ioo (x - δ) (x + δ) := hbC.2
    have hftc : F b - F a =
        ∫ t in a..b,
          (@ite ℝ (t ∈ MeasureTheory.Measure.support ν)
            (Classical.propDecidable _)
            (derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
              (MeasureTheory.Measure.support ν) t) (0 : ℝ)) :=
      interval_cdf_integral_deriv_within_support_80d07bbc ν hF_cont x hx_support δ hδpos
        (p + 1) (by omega) hC_ord hCsmooth a b haI hbI hab
    calc
      F b - F a = ∫ t in a..b,
          (@ite ℝ (t ∈ MeasureTheory.Measure.support ν)
            (Classical.propDecidable _)
            (derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
              (MeasureTheory.Measure.support ν) t) (0 : ℝ)) := hftc
      _ = ∫ t in a..b, G t := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htIcc : t ∈ Set.Icc a b := by
          rw [Set.uIcc_of_le hab.le] at ht
          exact ht
        have htC : t ∈ C := hC_ord.out' haC hbC htIcc
        have htS : t ∈ MeasureTheory.Measure.support ν := htC.1
        dsimp only
        rw [if_pos htS]
        change derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) t =
          iteratedDerivWithin 1 F C t
        rw [← iteratedDerivWithin_one]
        simpa using (hderiv_eq t htC 1 le_rfl (by omega)).symm
  refine ⟨δ, hδpos, G, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hxC
  · exact hC_ord
  · exact hG_cont
  · exact hG_nonneg
  · calc
      G x = iteratedDerivWithin 1 F C x := rfl
      _ = iteratedDerivWithin 1 F S x := hderiv_eq x hxC 1 (le_refl 1) (by omega)
      _ = densityAt ν x := rfl
  · exact weighted_measure_eq_restrict_of_interval_ftc_71a8362b ν x hx_support δ hδpos G
      hF_cont hxC hC_ord hν_all hG_cont hG_nonneg h_interval
  · intro y hy
    rfl
  · exact hderiv_eq
  · calc
      G x = iteratedDerivWithin 1 F C x := rfl
      _ = iteratedDerivWithin 1 F S x := hderiv_eq x hxC 1 (le_refl 1) (by omega)
      _ = iteratedDerivWithin 1 (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) x := rfl
  /- @proof-region region.target-node.session.6abf799fe500b7a3 end -/

end Statlib.Imported

