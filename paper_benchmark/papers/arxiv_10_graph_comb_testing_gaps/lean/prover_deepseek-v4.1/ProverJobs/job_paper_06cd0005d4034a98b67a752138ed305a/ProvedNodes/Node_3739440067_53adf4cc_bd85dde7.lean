import Lean
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Vocabulary
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Base
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ProvedNodes.Node_2642630932_577cec7c_3f1be470
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ProvedNodes.Node_3257398059_36050ee5_3d505aa5

namespace PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem projection_existence_53adf4cc : ∀ (m k D : ℕ) (μ : ℝ) (hm : 2 ≤ m),
    ∃ g : (Edge m → ℝ) → ℝ, IsOrthogonalPolynomialProjection m k μ D g := by
  /- @proof-region region.target-node.session.764745a69ee5f322 begin -/
  intro m k D μ hm
  classical
  let Q : Measure (Edge m → ℝ) := nullMeasure m
  let f : (Edge m → ℝ) → ℝ := likelihoodRatio m k μ
  have hf : MemLp f (2 : ENNReal) Q := by
    simpa [f, Q] using likelihood_ratio_mem_lp_two_36050ee5 m k μ
  have hpoly_int : ∀ h : (Edge m → ℝ) → ℝ,
      IsPolynomialDegreeLE m D h → MemLp h (2 : ENNReal) Q := by
    intro h hh
    simpa [Q] using polynomial_mem_lp_two_gaussian_product_577cec7c m D h hh
  have hproj : ∃ g : (Edge m → ℝ) → ℝ,
      IsPolynomialDegreeLE m D g ∧
        MemLp g (2 : ENNReal) Q ∧
        MemLp (fun y => f y - g y) (2 : ENNReal) Q ∧
        ∀ h : (Edge m → ℝ) → ℝ,
          IsPolynomialDegreeLE m D h → MemLp h (2 : ENNReal) Q →
            ∫ y, (f y - g y) * h y ∂Q = 0 := by
    let P := MvPolynomial.restrictTotalDegree (Edge m) ℝ D
    haveI : FiniteDimensional ℝ P := by
      infer_instance
    have eval_mem : ∀ (p : MvPolynomial (Edge m) ℝ), p.totalDegree ≤ D →
        MemLp (fun y => MvPolynomial.eval y p) (2 : ENNReal) Q := by
      intro p hp
      exact hpoly_int _ ⟨p, hp, rfl⟩
    let φ : P →ₗ[ℝ] Lp ℝ (2 : ENNReal) Q :=
      { toFun := fun p =>
          MemLp.toLp (fun y => MvPolynomial.eval y (p : MvPolynomial (Edge m) ℝ))
            (eval_mem _ ((MvPolynomial.mem_restrictTotalDegree (Edge m) D _).mp p.2))
        map_add' := by
          intro p q
          have hfun : (fun y => MvPolynomial.eval y
              ((p + q : P) : MvPolynomial (Edge m) ℝ)) =
              (fun y => MvPolynomial.eval y (p : MvPolynomial (Edge m) ℝ)) +
                (fun y => MvPolynomial.eval y (q : MvPolynomial (Edge m) ℝ)) := by
            funext y
            simp [MvPolynomial.eval_add]
          have hp := eval_mem (p : MvPolynomial (Edge m) ℝ)
            ((MvPolynomial.mem_restrictTotalDegree (Edge m) D _).mp p.2)
          have hq := eval_mem (q : MvPolynomial (Edge m) ℝ)
            ((MvPolynomial.mem_restrictTotalDegree (Edge m) D _).mp q.2)
          simpa [hfun] using MemLp.toLp_add hp hq
        map_smul' := by
          intro c p
          have hfun : (fun y => MvPolynomial.eval y
              ((c • p : P) : MvPolynomial (Edge m) ℝ)) =
              c • (fun y => MvPolynomial.eval y (p : MvPolynomial (Edge m) ℝ)) := by
            funext y
            simp
          have hp := eval_mem (p : MvPolynomial (Edge m) ℝ)
            ((MvPolynomial.mem_restrictTotalDegree (Edge m) D _).mp p.2)
          simpa [hfun] using MemLp.toLp_const_smul c hp }
    let x : Lp ℝ (2 : ENNReal) Q := MemLp.toLp f hf
    let V : Submodule ℝ (Lp ℝ (2 : ENNReal) Q) := LinearMap.range φ
    haveI : FiniteDimensional ℝ V := by
      infer_instance
    haveI : V.HasOrthogonalProjection := inferInstance
    let proj : Lp ℝ (2 : ENNReal) Q := V.orthogonalProjectionFn x
    have hproj_mem : proj ∈ V := Submodule.orthogonalProjectionFn_mem x
    rcases (LinearMap.mem_range.mp hproj_mem) with ⟨p, hp⟩
    let g : (Edge m → ℝ) → ℝ := fun y =>
      MvPolynomial.eval y (p : MvPolynomial (Edge m) ℝ)
    have hpdeg : (p : MvPolynomial (Edge m) ℝ).totalDegree ≤ D :=
      (MvPolynomial.mem_restrictTotalDegree (Edge m) D _).mp p.2
    have hgdeg : IsPolynomialDegreeLE m D g :=
      ⟨(p : MvPolynomial (Edge m) ℝ), hpdeg, rfl⟩
    have hgL2 : MemLp g (2 : ENNReal) Q := eval_mem _ hpdeg
    have hφp : MemLp.toLp g hgL2 = proj := by
      simpa [φ, g] using hp
    have hdiffL2 : MemLp (fun y => f y - g y) (2 : ENNReal) Q := hf.sub hgL2
    refine ⟨g, hgdeg, hgL2, hdiffL2, ?_⟩
    intro h hhdeg hhL2
    rcases hhdeg with ⟨ph, hphdeg, rfl⟩
    let phP : P :=
      ⟨ph, (MvPolynomial.mem_restrictTotalDegree (Edge m) D ph).mpr hphdeg⟩
    let z : Lp ℝ (2 : ENNReal) Q :=
      MemLp.toLp (fun y => MvPolynomial.eval y ph) hhL2
    have hφph : φ phP = z := by
      simp [φ, phP, z]
    have hzV : z ∈ V := by
      rw [← hφph]
      exact LinearMap.mem_range_self φ phP
    have hinner0 : inner ℝ (x - proj) z = 0 :=
      Submodule.orthogonalProjectionFn_inner_eq_zero x z hzV
    have hx : (fun y => x y) =ᶠ[ae Q] f := by
      simpa [x] using MemLp.coeFn_toLp hf
    have hproj_g : (fun y => proj y) =ᶠ[ae Q] g := by
      rw [← hφp]
      exact MemLp.coeFn_toLp hgL2
    have hxsub : (fun y => (x - proj) y) =ᶠ[ae Q]
        (fun y => f y - g y) := by
      filter_upwards [Lp.coeFn_sub x proj, hx, hproj_g] with y hsub hy hpg
      rw [hsub, Pi.sub_apply, hy, hpg]
    have hz : (fun y => z y) =ᶠ[ae Q]
        (fun y => MvPolynomial.eval y ph) := by
      simpa [z] using MemLp.coeFn_toLp hhL2
    have h0' : (∫ y, inner ℝ ((x - proj) y) (z y) ∂Q) = 0 := by
      simpa [MeasureTheory.L2.inner_def] using hinner0
    have hieq : (fun y => inner ℝ ((x - proj) y) (z y)) =ᶠ[ae Q]
        (fun y => (f y - g y) * MvPolynomial.eval y ph) := by
      filter_upwards [hxsub, hz] with y hy hz'
      rw [hy, hz', RCLike.inner_apply]
      change (MvPolynomial.eval y ph) * (f y - g y) =
        (f y - g y) * MvPolynomial.eval y ph
      exact mul_comm _ _
    rw [integral_congr_ae hieq] at h0'
    exact h0'
  rcases hproj with ⟨g, hgdeg, hgL2, hdiffL2, horth⟩
  refine ⟨g, hgdeg, hgL2, ?_, ?_, ?_⟩
  · simpa [f] using hf
  · simpa [f] using hdiffL2
  · intro h hhdeg hhL2
    simpa [f] using horth h hhdeg hhL2
  /- @proof-region region.target-node.session.764745a69ee5f322 end -/

end Statlib.Imported

