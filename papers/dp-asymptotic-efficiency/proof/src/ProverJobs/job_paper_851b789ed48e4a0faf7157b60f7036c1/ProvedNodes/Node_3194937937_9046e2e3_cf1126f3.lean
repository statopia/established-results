import Lean
import ProverJobs.job_paper_851b789ed48e4a0faf7157b60f7036c1.Vocabulary
import ProverJobs.job_paper_851b789ed48e4a0faf7157b60f7036c1.Base

namespace PaperProofTasks.job_paper_851b789ed48e4a0faf7157b60f7036c1

open MeasureTheory ProbabilityTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_851b789ed48e4a0faf7157b60f7036c1.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem unit_laplace_product_moments_9046e2e3 : ∀ (m : ℕ),
    let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.exp (-|t|)
    let G : (Fin m → ℝ) → ℝ := fun u => Finset.univ.prod (fun j : Fin m => g (u j))
    let lambdaP : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
    let mu : Measure (Fin m → ℝ) := lambdaP.withDensity (fun u => ENNReal.ofReal (G u))
    mu Set.univ = 1 ∧
      ∀ j : Fin m, MemLp (fun u : Fin m → ℝ => u j) 2 mu ∧
        (∫ u : Fin m → ℝ, u j ∂mu) = 0 := by
  /- @proof-region region.target-node.session.b572044852df75c4 begin -/
  classical
  intro m g G lambdaP mu
  let ν : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (g t))
  have hg_nonneg (t : ℝ) : 0 ≤ g t := by
    dsimp [g]
    positivity
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  have hg_even (t : ℝ) : g (-t) = g t := by simp [g]
  have hg_pos (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
      g t = (1 / 2 : ℝ) * Real.exp (-t) := by
    rw [show g t = (1 / 2 : ℝ) * Real.exp (-|t|) from rfl, abs_of_pos ht]
  have hg_Ioi : IntegrableOn g (Set.Ioi 0) volume := by
    exact ((integrableOn_exp_neg_Ioi 0).const_mul (1 / 2 : ℝ)).congr
      (Filter.EventuallyEq.symm ((ae_restrict_iff' measurableSet_Ioi).2
        (Filter.Eventually.of_forall hg_pos)))
  have hg_Ici : IntegrableOn g (Set.Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr hg_Ioi
  have hg_Iic : IntegrableOn g (Set.Iic 0) volume := by
    have h : IntegrableOn g (Set.Ici (-(0 : ℝ))) volume := by simpa using hg_Ici
    simpa only [hg_even] using h.comp_neg_Iic
  have hg_integrable : Integrable g volume := by
    apply integrableOn_univ.mp
    rw [← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact integrableOn_union.mpr ⟨hg_Iic, hg_Ioi⟩
  have hν_apply (s : Set ℝ) (hs : MeasurableSet s) :
      ν s = ENNReal.ofReal (∫ t in s, g t ∂volume) := by
    change (volume.withDensity (fun t => ENNReal.ofReal (g t))) s = _
    rw [withDensity_apply _ hs,
      ofReal_integral_eq_lintegral_ofReal hg_integrable.integrableOn
        (Filter.Eventually.of_forall hg_nonneg)]
  have hν_mass : ν Set.univ = 1 := by
    rw [hν_apply _ MeasurableSet.univ]
    have hpos : (∫ t in Set.Ioi (0 : ℝ), g t ∂volume) = 1 / 2 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => hg_pos t ht),
        integral_const_mul, integral_exp_neg_Ioi]
      simp
    have hneg : (∫ t in Set.Iic (0 : ℝ), g t ∂volume) = 1 / 2 := by
      simpa only [hg_even, neg_zero, hpos] using integral_comp_neg_Iic 0 g
    have hd : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi 0) := by
      refine Set.disjoint_left.mpr ?_
      intro t ht ht'
      exact (not_lt_of_ge (show t ≤ (0 : ℝ) from ht)) (show (0 : ℝ) < t from ht')
    rw [← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union hd measurableSet_Ioi hg_Iic hg_Ioi, hneg, hpos]
    norm_num
  letI : IsProbabilityMeasure ν := ⟨hν_mass⟩
  have hdensity : Measurable (fun t => ENNReal.ofReal (g t)) :=
    hg_cont.measurable.ennreal_ofReal
  have hdensity_lt : ∀ᵐ t ∂(volume : Measure ℝ), ENNReal.ofReal (g t) < ⊤ := by
    exact Filter.Eventually.of_forall (fun t => by simp)
  have hν_mem : MemLp (fun t : ℝ => t) 2 ν := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    change Integrable (fun t : ℝ => t ^ 2)
      (volume.withDensity (fun t => ENNReal.ofReal (g t)))
    rw [integrable_withDensity_iff hdensity hdensity_lt]
    simp only [ENNReal.toReal_ofReal (hg_nonneg _)]
    let f : ℝ → ℝ := fun t => t ^ 2 * g t
    change Integrable f volume
    have hbase : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) (Set.Ioi 0) volume := by
      simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.rpow_one, neg_one_mul] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (b := 1)
          (by norm_num) (by norm_num) (by norm_num))
    have hf_Ioi : IntegrableOn f (Set.Ioi 0) volume := by
      refine (hbase.const_mul (1 / 2 : ℝ)).congr ((ae_restrict_iff' measurableSet_Ioi).2 ?_)
      exact Filter.Eventually.of_forall (fun t ht => by dsimp [f]; rw [hg_pos t ht]; ring)
    have hf_Ici : IntegrableOn f (Set.Ici 0) volume :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr hf_Ioi
    have hf_Iic : IntegrableOn f (Set.Iic 0) volume := by
      have h : IntegrableOn f (Set.Ici (-(0 : ℝ))) volume := by simpa using hf_Ici
      have hf_even (t : ℝ) : f (-t) = f t := by simp [f, hg_even, neg_sq]
      simpa only [hf_even] using h.comp_neg_Iic
    apply integrableOn_univ.mp
    rw [← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact integrableOn_union.mpr ⟨hf_Iic, hf_Ioi⟩
  have hν_mean : (∫ t : ℝ, t ∂ν) = 0 := by
    change (∫ t : ℝ, t ∂volume.withDensity (fun t => ENNReal.ofReal (g t))) = 0
    rw [integral_withDensity_eq_integral_toReal_smul hdensity hdensity_lt]
    simp only [ENNReal.toReal_ofReal (hg_nonneg _), smul_eq_mul]
    have h := integral_neg_eq_self (fun t : ℝ => g t * t) (volume : Measure ℝ)
    simp only [hg_even, mul_neg, integral_neg] at h
    linarith
  have hpi : Measure.pi (fun _ : Fin m => ν) = mu := by
    apply Measure.pi_eq
    intro s hs
    change (lambdaP.withDensity (fun u => ENNReal.ofReal (G u))) (Set.univ.pi s) =
      Finset.univ.prod (fun i => ν (s i))
    have hrestrict : lambdaP.restrict (Set.univ.pi s) =
        Measure.pi (fun i : Fin m => (volume : Measure ℝ).restrict (s i)) :=
      Measure.restrict_pi_pi _ _
    have hG_int : Integrable G (lambdaP.restrict (Set.univ.pi s)) := by
      rw [hrestrict]
      exact Integrable.fintype_prod (fun i => hg_integrable.integrableOn (s := s i))
    have hG_nonneg (u : Fin m → ℝ) : 0 ≤ G u := by
      exact Finset.prod_nonneg (fun i _ => hg_nonneg (u i))
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← ofReal_integral_eq_lintegral_ofReal hG_int (Filter.Eventually.of_forall hG_nonneg),
      hrestrict]
    change ENNReal.ofReal (∫ u, Finset.univ.prod (fun i : Fin m => g (u i))
      ∂Measure.pi (fun i : Fin m => (volume : Measure ℝ).restrict (s i))) = _
    rw [integral_fintype_prod_eq_prod (fun _ : Fin m => g),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg hg_nonneg)]
    exact Finset.prod_congr rfl (fun i _ => (hν_apply (s i) (hs i)).symm)
  rw [← hpi]
  refine ⟨?_, ?_⟩
  · rw [Measure.pi_univ]
    simp [hν_mass]
  · intro j
    have hm : Measurable (fun u : Fin m → ℝ => u j) := by fun_prop
    have hid : Continuous (fun t : ℝ => t) := by fun_prop
    have hmap : Measure.map (fun u : Fin m → ℝ => u j)
        (Measure.pi (fun _ : Fin m => ν)) = ν := by
      change Measure.map (Function.eval j) (Measure.pi (fun _ : Fin m => ν)) = ν
      rw [Measure.pi_map_eval]
      simp [hν_mass]
    constructor
    · apply (memLp_map_measure_iff hid.aestronglyMeasurable hm.aemeasurable).mp
      rwa [hmap]
    · rw [← integral_map hm.aemeasurable hid.aestronglyMeasurable, hmap]
      exact hν_mean
  /- @proof-region region.target-node.session.b572044852df75c4 end -/

end Statlib.Imported

