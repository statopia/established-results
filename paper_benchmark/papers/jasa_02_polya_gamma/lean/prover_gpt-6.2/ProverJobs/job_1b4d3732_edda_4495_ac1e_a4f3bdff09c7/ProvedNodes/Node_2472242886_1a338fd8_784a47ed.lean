import ProverJobs.job_1b4d3732_edda_4495_ac1e_a4f3bdff09c7.Vocabulary
import ProverJobs.job_1b4d3732_edda_4495_ac1e_a4f3bdff09c7.Base

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported

set_option autoImplicit false in
theorem nonnegative_laplace_determines_measure_1a338fd8 : ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Set.Iio (0 : ℝ)) = 0)
    (hν : ν (Set.Iio (0 : ℝ)) = 0)
    (h_laplace : ∀ n : ℕ,
      (∫ x : ℝ, Real.exp (-(n : ℝ) * x) ∂μ) =
        (∫ x : ℝ, Real.exp (-(n : ℝ) * x) ∂ν)),
    μ = ν := by
  /- @proof-region region.target-node.session.4f49f5d908c0ea55 begin -/
  classical
  intro μ ν _ _ hμ hν h_laplace
  let K := Set.Icc (0 : ℝ) 1
  let F : ℝ → K := fun x => ⟨Real.exp (-max x 0), by
    constructor
    · positivity
    · rw [← Real.exp_zero]
      gcongr
      have hx : (0 : ℝ) ≤ max x 0 := le_max_right x 0
      linarith⟩
  have hFc : Continuous F := by
    apply Continuous.subtype_mk
    fun_prop
  have hF : Measurable F := hFc.measurable
  let G : K → ℝ := fun u => -Real.log u.1
  have hG : Measurable G := by fun_prop
  have hs (ρ : Measure ℝ) (hρ : ρ (Set.Iio 0) = 0) :
      ∀ᵐ x ∂ρ, 0 ≤ x := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_le] using hρ
  have hback (ρ : Measure ℝ) (hρ : ρ (Set.Iio 0) = 0) :
      Measure.map G (Measure.map F ρ) = ρ := by
    rw [Measure.map_map hG hF]
    have he : G ∘ F =ᶠ[ae ρ] id := by
      filter_upwards [hs ρ hρ] with x hx
      change -Real.log (Real.exp (-max x 0)) = x
      rw [Real.log_exp, max_eq_left hx, neg_neg]
    rw [Measure.map_congr he]
    simp
  have hmom (n : ℕ) :
      (∫ u : K, (u.1 : ℝ) ^ n ∂(Measure.map F μ)) =
      (∫ u : K, (u.1 : ℝ) ^ n ∂(Measure.map F ν)) := by
    have hc : Continuous (fun u : K => (u.1 : ℝ) ^ n) := by fun_prop
    have hl (ρ : Measure ℝ) (hρ : ρ (Set.Iio 0) = 0) :
        (∫ u : K, (u.1 : ℝ) ^ n ∂(Measure.map F ρ)) =
        (∫ x : ℝ, Real.exp (-(n : ℝ) * x) ∂ρ) := by
      rw [integral_map hF.aemeasurable hc.measurable.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [hs ρ hρ] with x hx
      change Real.exp (-max x 0) ^ n = Real.exp (-(n : ℝ) * x)
      rw [max_eq_left hx, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [hl μ hμ, hl ν hν, h_laplace n]
  have hp : Measure.map F μ = Measure.map F ν := by
    let coord : ContinuousMap K ℝ := ⟨fun u => u.1, by fun_prop⟩
    let A : Subalgebra ℝ (ContinuousMap K ℝ) := Algebra.adjoin ℝ {coord}
    have hsep : A.SeparatesPoints := by
      intro x y hxy
      refine ⟨coord, ?_, ?_⟩
      · exact ⟨coord, Algebra.subset_adjoin (by simp), rfl⟩
      · intro he
        exact hxy (Subtype.ext he)
    have htop : A.topologicalClosure = ⊤ :=
      ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have hc (g : ContinuousMap K ℝ) :
        g ∈ closure (A : Set (ContinuousMap K ℝ)) := by
      change g ∈ A.topologicalClosure
      simp [htop]
    let I (ρ : Measure K) [IsFiniteMeasure ρ] : ContinuousMap K ℝ →L[ℝ] ℝ := by
      have hi (g : ContinuousMap K ℝ) : Integrable (fun x => g x) ρ := by
        apply g.continuous.integrable_of_hasCompactSupport
        exact HasCompactSupport.of_compactSpace ⇑g
      let L : ContinuousMap K ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun g => ∫ x : K, g x ∂ρ
          map_add' := fun g h => integral_add (hi g) (hi h)
          map_smul' := fun c g => integral_smul c (fun x => g x) }
      refine L.mkContinuous (ρ.real Set.univ) (fun g => ?_)
      change ‖∫ x : K, g x ∂ρ‖ ≤ ρ.real Set.univ * ‖g‖
      rw [mul_comm]
      apply norm_integral_le_of_norm_le_const
      exact Filter.Eventually.of_forall (ContinuousMap.norm_coe_le_norm g)
    change I (Measure.map F μ) f.toContinuousMap = I (Measure.map F ν) f.toContinuousMap
    have hclosed : IsClosed {g | I (Measure.map F μ) g = I (Measure.map F ν) g} :=
      isClosed_eq (I (Measure.map F μ)).continuous (I (Measure.map F ν)).continuous
    refine hclosed.closure_subset (show f.toContinuousMap ∈ closure
      {g | I (Measure.map F μ) g = I (Measure.map F ν) g} from ?_)
    refine closure_mono ?_ (hc f.toContinuousMap)
    intro g hg
    change g ∈ Algebra.adjoin ℝ {coord} at hg
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨p, hpg⟩ := (AlgHom.mem_range (Polynomial.aeval coord)).mp hg
    clear hg
    subst g
    change I (Measure.map F μ) (Polynomial.aeval coord p) =
      I (Measure.map F ν) (Polynomial.aeval coord p)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      rw [Polynomial.aeval_monomial]
      have he : (algebraMap ℝ (ContinuousMap K ℝ)) c * coord ^ n = c • coord ^ n := by
        ext x
        rfl
      have hn : I (Measure.map F μ) (coord ^ n) = I (Measure.map F ν) (coord ^ n) := by
        change (∫ x : K, (coord ^ n) x ∂(Measure.map F μ)) =
          (∫ x : K, (coord ^ n) x ∂(Measure.map F ν))
        simpa only [ContinuousMap.pow_apply] using hmom n
      simp only [he, map_smul, hn]
  rw [← hback μ hμ, hp, hback ν hν]
  /- @proof-region region.target-node.session.4f49f5d908c0ea55 end -/

end Statlib.Imported
