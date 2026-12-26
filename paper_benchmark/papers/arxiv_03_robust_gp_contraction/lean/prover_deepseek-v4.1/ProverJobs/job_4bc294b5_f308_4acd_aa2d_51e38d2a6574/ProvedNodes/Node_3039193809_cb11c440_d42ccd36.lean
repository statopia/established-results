import Lean
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Vocabulary
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Base
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.ProvedNodes.Node_1062460658_6c89441a_b3af42f1

namespace PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem renyi_divergence_measurable_cb11c440 : ∀ (d : ℕ) (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set ((Fin d → ℝ) → ℝ))
    (hF : ∀ f ∈ F, Continuous f ∧ MemLp f 2 P_X)
    (f0 : ↥F)
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1),
    (∀ f : ↥F,
        observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma ≪
          observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) ∧
      Measurable (fun f : ↥F =>
        renyiDivergence lam
          (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
          (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)) := by
  /- @proof-region region.target-node.session.d69ba0501a6e678d begin -/
  intro d P_X _ sigma hsigma F hF f0 lam hlam_pos hlam_lt
  constructor
  · intro f
    obtain ⟨_, hfac, _⟩ :=
      observation_law_eq_with_density_gaussian_ratio_6c89441a d P_X sigma hsigma
        (f : (Fin d → ℝ) → ℝ) (f0 : (Fin d → ℝ) → ℝ)
        (hF (f : (Fin d → ℝ) → ℝ) f.property).1
        (hF (f0 : (Fin d → ℝ) → ℝ) f0.property).1
    exact hfac
  · classical
    obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq (Fin d → ℝ)
    have hex : ∀ (k : ℕ) (x : Fin d → ℝ),
        ∃ m : ℕ, dist (s m) x < (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k x
      have hpos : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      rcases Metric.mem_closure_iff.mp (hs x) _ hpos with ⟨y, hy, hxy⟩
      rcases hy with ⟨m, rfl⟩
      exact ⟨m, by simpa [dist_comm] using hxy⟩
    let nidx : ℕ → (Fin d → ℝ) → ℕ := fun k x => Nat.find (hex k x)
    have hnidx : ∀ k : ℕ, Measurable (nidx k) := by
      intro k
      apply measurable_find (hex k)
      intro m
      have hcont : Continuous fun x : Fin d → ℝ => dist (s m) x :=
        (continuous_const : Continuous fun _ : Fin d → ℝ => s m).dist continuous_id
      exact (isOpen_lt hcont (continuous_const : Continuous fun _ : Fin d → ℝ =>
        (1 : ℝ) / ((k : ℝ) + 1))).measurableSet
    have heval_fixed : ∀ z : Fin d → ℝ, Measurable fun f : ↥F =>
        (f : (Fin d → ℝ) → ℝ) z := by
      intro z
      exact (measurable_pi_apply z).comp measurable_subtype_coe
    have heval_seq : Measurable fun f : ↥F =>
        (fun m : ℕ => (f : (Fin d → ℝ) → ℝ) (s m)) := by
      rw [measurable_pi_iff]
      intro m
      exact heval_fixed (s m)
    have heval_nat : Measurable fun q : (ℕ → ℝ) × ℕ => q.1 q.2 := by
      intro U hU
      have hset : (fun q : (ℕ → ℝ) × ℕ => q.1 q.2) ⁻¹' U =
          ⋃ n : ℕ, {q : (ℕ → ℝ) × ℕ | q.2 = n ∧ q.1 n ∈ U} := by
        ext q
        simp
      rw [hset]
      refine MeasurableSet.iUnion (fun n => ?_)
      have h1 : MeasurableSet {q : (ℕ → ℝ) × ℕ | q.2 = n} :=
        measurable_snd (measurableSet_singleton n)
      have h2 : MeasurableSet {q : (ℕ → ℝ) × ℕ | q.1 n ∈ U} :=
        ((measurable_pi_apply n).comp measurable_fst) hU
      exact h1.inter h2
    have hgk : ∀ k : ℕ, Measurable fun p : ↥F × (Fin d → ℝ) =>
        (p.1 : (Fin d → ℝ) → ℝ) (s (nidx k p.2)) := by
      intro k
      have hpair : Measurable fun p : ↥F × (Fin d → ℝ) =>
          ((fun m : ℕ => (p.1 : (Fin d → ℝ) → ℝ) (s m)), nidx k p.2) :=
        Measurable.prodMk (heval_seq.comp measurable_fst)
          ((hnidx k).comp measurable_snd)
      simpa using heval_nat.comp hpair
    have hpoint : ∀ x : Fin d → ℝ,
        Tendsto (fun k : ℕ => s (nidx k x)) atTop (𝓝 x) := by
      intro x
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hzero : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Metric.tendsto_nhds] at hzero
      filter_upwards [hzero ε hε] with k hk
      have hk' : dist (s (nidx k x)) x < (1 : ℝ) / ((k : ℝ) + 1) := Nat.find_spec (hex k x)
      have hk'' : (1 : ℝ) / ((k : ℝ) + 1) < ε := by
        have h := hk
        rw [Real.dist_eq] at h
        rw [sub_zero, abs_of_pos (by positivity :
          0 < (1 : ℝ) / ((k : ℝ) + 1))] at h
        exact h
      exact lt_trans hk' hk''
    have hconv_eval : ∀ p : ↥F × (Fin d → ℝ),
        Tendsto (fun k : ℕ => (p.1 : (Fin d → ℝ) → ℝ) (s (nidx k p.2)))
          atTop (𝓝 ((p.1 : (Fin d → ℝ) → ℝ) p.2)) := by
      intro p
      exact (((hF (p.1 : (Fin d → ℝ) → ℝ) p.1.property).1).tendsto p.2).comp (hpoint p.2)
    let gk : ℕ → ↥F × (Fin d → ℝ) → ℝ := fun k p =>
      (p.1 : (Fin d → ℝ) → ℝ) (s (nidx k p.2))
    let g : ↥F × (Fin d → ℝ) → ℝ := fun p => (p.1 : (Fin d → ℝ) → ℝ) p.2
    let Fseq : ℕ → ↥F × (Fin d → ℝ) → ENNReal := fun k p =>
      ENNReal.ofReal (Real.exp (gk k p))
    have hFseq_meas : ∀ k : ℕ, Measurable (Fseq k) := fun k =>
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (hgk k))
    have hFseq_tendsto : Tendsto Fseq atTop
        (𝓝 fun p : ↥F × (Fin d → ℝ) => ENNReal.ofReal (Real.exp (g p))) := by
      rw [tendsto_pi_nhds]
      intro p
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp (hconv_eval p))
    have hG_meas : Measurable fun p : ↥F × (Fin d → ℝ) =>
        ENNReal.ofReal (Real.exp (g p)) :=
      ENNReal.measurable_of_tendsto hFseq_meas hFseq_tendsto
    have hg_meas : Measurable g := by
      have hcomp : Measurable fun p : ↥F × (Fin d → ℝ) =>
          Real.log ((ENNReal.ofReal (Real.exp (g p))).toReal) :=
        Real.measurable_log.comp (ENNReal.measurable_toReal.comp hG_meas)
      convert hcomp using 1
      ext p
      simp [ENNReal.toReal_ofReal (Real.exp_pos (g p)).le, Real.log_exp]
    have hDelta_meas : Measurable fun p : ↥F × ((Fin d → ℝ) × ℝ) =>
        ((p.1 : (Fin d → ℝ) → ℝ) p.2.1 -
          (f0 : (Fin d → ℝ) → ℝ) p.2.1) := by
      have hfg : Measurable fun p : ↥F × ((Fin d → ℝ) × ℝ) =>
          ((p.1 : (Fin d → ℝ) → ℝ) p.2.1) := by
        have hpair : Measurable fun p : ↥F × ((Fin d → ℝ) × ℝ) =>
            (p.1, p.2.1) :=
          Measurable.prodMk measurable_fst (measurable_fst.comp measurable_snd)
        exact hg_meas.comp hpair
      have hf0 : Measurable fun p : ↥F × ((Fin d → ℝ) × ℝ) =>
          (f0 : (Fin d → ℝ) → ℝ) p.2.1 :=
        ((hF (f0 : (Fin d → ℝ) → ℝ) f0.property).1.measurable).comp
          (measurable_fst.comp measurable_snd)
      exact hfg.sub hf0
    let integrand : ↥F → (Fin d → ℝ) × ℝ → ℝ := fun f z =>
      let Δ := (f : (Fin d → ℝ) → ℝ) z.1 - (f0 : (Fin d → ℝ) → ℝ) z.1
      Real.exp (lam * z.2 * Δ / sigma - lam * Δ ^ 2 / (2 * sigma ^ 2))
    have hintegrand_meas : Measurable (Function.uncurry integrand) := by
      have hΔ := hDelta_meas
      have hξ : Measurable fun p : ↥F × ((Fin d → ℝ) × ℝ) => p.2.2 :=
        measurable_snd.comp measurable_snd
      let Δf : ↥F × ((Fin d → ℝ) × ℝ) → ℝ := fun p =>
        (p.1 : (Fin d → ℝ) → ℝ) p.2.1 - (f0 : (Fin d → ℝ) → ℝ) p.2.1
      have hΔf : Measurable Δf := hDelta_meas
      have hlam_meas : Measurable fun _ : ↥F × ((Fin d → ℝ) × ℝ) => lam := measurable_const
      have hξ_lam : Measurable fun p : ↥F × ((Fin d → ℝ) × ℝ) => lam * p.2.2 :=
        hlam_meas.mul hξ
      have hnum : Measurable fun p : ↥F × ((Fin d → ℝ) × ℝ) => lam * p.2.2 * Δf p :=
        hξ_lam.mul hΔf
      have hnum' : Measurable fun p : ↥F × ((Fin d → ℝ) × ℝ) =>
          lam * p.2.2 * Δf p / sigma :=
        hnum.div_const sigma
      have hΔ2 : Measurable fun p : ↥F × ((Fin d → ℝ) × ℝ) => Δf p ^ 2 := by
        simpa [pow_two] using hΔf.mul hΔf
      have hdennum : Measurable fun p : ↥F × ((Fin d → ℝ) × ℝ) =>
          lam * Δf p ^ 2 :=
        hlam_meas.mul hΔ2
      have hden : Measurable fun p : ↥F × ((Fin d → ℝ) × ℝ) =>
          lam * Δf p ^ 2 / (2 * sigma ^ 2) :=
        hdennum.div_const (2 * sigma ^ 2)
      exact Real.continuous_exp.measurable.comp (hnum'.sub hden)
    have hI_meas : Measurable fun f : ↥F =>
        ∫ z : (Fin d → ℝ) × ℝ, integrand f z ∂
          (P_X.prod (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0))) := by
      have hsm : StronglyMeasurable (Function.uncurry integrand) :=
        hintegrand_meas.stronglyMeasurable
      exact (hsm.integral_prod_right).measurable
    have hrenyi_eq : (fun f : ↥F =>
        renyiDivergence lam
          (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
          (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma))
        = fun f : ↥F => (lam - 1)⁻¹ * Real.log
          (∫ z : (Fin d → ℝ) × ℝ, integrand f z ∂
            (P_X.prod (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)))) := by
      funext f
      have hsigma_ne : sigma ≠ 0 := ne_of_gt hsigma
      obtain ⟨_, _, hrn⟩ :=
        observation_law_eq_with_density_gaussian_ratio_6c89441a d P_X sigma hsigma
          (f : (Fin d → ℝ) → ℝ) (f0 : (Fin d → ℝ) → ℝ)
          (hF (f : (Fin d → ℝ) → ℝ) f.property).1
          (hF (f0 : (Fin d → ℝ) → ℝ) f0.property).1
      let rf : ((Fin d → ℝ) × ℝ) → ENNReal := fun p =>
        ENNReal.ofReal
          (Real.exp (((p.2 - (f0 : (Fin d → ℝ) → ℝ) p.1) ^ 2 -
            (p.2 - (f : (Fin d → ℝ) → ℝ) p.1) ^ 2) / (2 * sigma ^ 2)))
      let Gorig : ((Fin d → ℝ) × ℝ) → ℝ := fun p =>
        Real.exp (lam * (((p.2 - (f0 : (Fin d → ℝ) → ℝ) p.1) ^ 2 -
          (p.2 - (f : (Fin d → ℝ) → ℝ) p.1) ^ 2) / (2 * sigma ^ 2)))
      have hQint :
          (∫ p, ((Measure.rnDeriv
              (observationLaw P_X (f : (Fin d → ℝ) → ℝ) sigma)
              (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) p).toReal) ^ lam ∂
            observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)
          = ∫ p, Gorig p ∂ observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma := by
        apply integral_congr_ae
        filter_upwards [hrn] with p hp
        rw [hp]
        dsimp [rf, Gorig]
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
          Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        ring
      have hf_meas : Measurable (f : (Fin d → ℝ) → ℝ) :=
        (hF (f : (Fin d → ℝ) → ℝ) f.property).1.measurable
      have hf0_meas : Measurable (f0 : (Fin d → ℝ) → ℝ) :=
        (hF (f0 : (Fin d → ℝ) → ℝ) f0.property).1.measurable
      have hGorig_meas : Measurable Gorig := by
        have hx : Measurable fun p : (Fin d → ℝ) × ℝ => p.1 := measurable_fst
        have hξ : Measurable fun p : (Fin d → ℝ) × ℝ => p.2 := measurable_snd
        have hf' : Measurable fun p : (Fin d → ℝ) × ℝ =>
            (f : (Fin d → ℝ) → ℝ) p.1 := hf_meas.comp hx
        have hf0' : Measurable fun p : (Fin d → ℝ) × ℝ =>
            (f0 : (Fin d → ℝ) → ℝ) p.1 := hf0_meas.comp hx
        have hA : Measurable fun p : (Fin d → ℝ) × ℝ =>
            p.2 - (f0 : (Fin d → ℝ) → ℝ) p.1 := hξ.sub hf0'
        have hB : Measurable fun p : (Fin d → ℝ) × ℝ =>
            p.2 - (f : (Fin d → ℝ) → ℝ) p.1 := hξ.sub hf'
        have hA2 : Measurable fun p : (Fin d → ℝ) × ℝ =>
            (p.2 - (f0 : (Fin d → ℝ) → ℝ) p.1) ^ 2 := by
          simpa [pow_two] using hA.mul hA
        have hB2 : Measurable fun p : (Fin d → ℝ) × ℝ =>
            (p.2 - (f : (Fin d → ℝ) → ℝ) p.1) ^ 2 := by
          simpa [pow_two] using hB.mul hB
        have hnum : Measurable fun p : (Fin d → ℝ) × ℝ =>
            (p.2 - (f0 : (Fin d → ℝ) → ℝ) p.1) ^ 2 -
              (p.2 - (f : (Fin d → ℝ) → ℝ) p.1) ^ 2 := hA2.sub hB2
        have hratio : Measurable fun p : (Fin d → ℝ) × ℝ =>
            ((p.2 - (f0 : (Fin d → ℝ) → ℝ) p.1) ^ 2 -
              (p.2 - (f : (Fin d → ℝ) → ℝ) p.1) ^ 2) / (2 * sigma ^ 2) :=
          hnum.div_const (2 * sigma ^ 2)
        have hlam : Measurable fun _ : (Fin d → ℝ) × ℝ => lam := measurable_const
        exact Real.continuous_exp.measurable.comp (hlam.mul hratio)
      have hT0_meas : Measurable fun z : (Fin d → ℝ) × ℝ =>
          (z.1, (f0 : (Fin d → ℝ) → ℝ) z.1 + sigma * z.2) := by
        have hf0' : Measurable fun z : (Fin d → ℝ) × ℝ =>
            (f0 : (Fin d → ℝ) → ℝ) z.1 := hf0_meas.comp measurable_fst
        have hsig : Measurable fun _ : (Fin d → ℝ) × ℝ => sigma := measurable_const
        exact Measurable.prodMk measurable_fst (hf0'.add (hsig.mul measurable_snd))
      have hmap :
          (∫ p, Gorig p ∂ observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)
          = ∫ z : (Fin d → ℝ) × ℝ,
              Gorig (z.1, (f0 : (Fin d → ℝ) → ℝ) z.1 + sigma * z.2) ∂
                (P_X.prod (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0))) :=
        integral_map hT0_meas.aemeasurable hGorig_meas.aestronglyMeasurable
      have hcomp : (fun z : (Fin d → ℝ) × ℝ =>
          Gorig (z.1, (f0 : (Fin d → ℝ) → ℝ) z.1 + sigma * z.2)) =
          fun z => integrand f z := by
        funext z
        dsimp [Gorig, integrand]
        congr 1
        field_simp [hsigma_ne]
        ring
      dsimp [renyiDivergence]
      rw [hQint, hmap, hcomp]
    have hfinal_meas : Measurable fun f : ↥F =>
        (lam - 1)⁻¹ * Real.log
          (∫ z : (Fin d → ℝ) × ℝ, integrand f z ∂
            (P_X.prod (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)))) := by
      have hconst : Measurable fun _ : ↥F => (lam - 1)⁻¹ := measurable_const
      exact hconst.mul (Real.measurable_log.comp hI_meas)
    rw [hrenyi_eq]
    exact hfinal_meas
  /- @proof-region region.target-node.session.d69ba0501a6e678d end -/

end

end Statlib.Imported

