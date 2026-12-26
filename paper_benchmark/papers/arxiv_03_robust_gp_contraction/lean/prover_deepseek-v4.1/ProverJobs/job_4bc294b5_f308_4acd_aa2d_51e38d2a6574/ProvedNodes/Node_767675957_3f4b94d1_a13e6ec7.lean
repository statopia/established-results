import Lean
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Vocabulary
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Base
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.ExternalNodes.Node_44507bba082747f693f1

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
theorem posterior_minimum_measurable_3f4b94d1 : ∀ (d n : ℕ) (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set ((Fin d → ℝ) → ℝ)) (hF : ∀ f ∈ F, Continuous f)
    (f0 : ↥F)
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (prior : Measure ↥F) [IsProbabilityMeasure prior]
    (m : ℕ) (eps : ℝ)
    (hS : MeasurableSet
      (PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.supCloseSet
        F f0 eps)),
    Measurable (fun D : SampleSpace d n =>
      PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.posteriorMinimum
        F prior f0 sigma lam D m
        (PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.supCloseSet
          F f0 eps)) := by
  /- @proof-region region.target-node.session.6b70b03d0742e80c begin -/
  intro d n P_X _ sigma hsigma F hF f0 lam hlam_pos hlam_lt prior _ m eps hS
  classical
  let S : Set ↥F :=
    PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.supCloseSet
      F f0 eps
  have hEval : Measurable
      (fun p : (Fin d → ℝ) × ↥F =>
        (p.2 : (Fin d → ℝ) → ℝ) p.1) := by
    let floorVec : ℕ → (Fin d → ℝ) → (Fin d → ℕ) :=
      fun k x i => Nat.floor (((k : ℝ) + 1) * (x i + ((k : ℝ) + 1)))
    let grid : ℕ → (Fin d → ℝ) → (Fin d → ℝ) :=
      fun k x i =>
        (floorVec k x i : ℝ) / ((k : ℝ) + 1) - ((k : ℝ) + 1)
    have hfloorVec_meas : ∀ k : ℕ, Measurable (floorVec k) := by
      intro k
      rw [measurable_pi_iff]
      intro i
      have hxi : Measurable (fun x : Fin d → ℝ => x i) := measurable_pi_apply i
      have hconst : Measurable (fun _x : Fin d → ℝ => (k : ℝ) + 1) := measurable_const
      have hlin : Measurable (fun x : Fin d → ℝ =>
          ((k : ℝ) + 1) * (x i + ((k : ℝ) + 1))) :=
        hconst.mul (hxi.add hconst)
      exact Nat.measurable_floor.comp hlin
    have hgrid_meas : ∀ k : ℕ, Measurable (grid k) := by
      intro k
      rw [measurable_pi_iff]
      intro i
      have hfi : Measurable (fun x : Fin d → ℝ => (floorVec k x i : ℝ)) := by
        have hfloor := Nat.measurable_floor.comp
          (have hxi : Measurable (fun x : Fin d → ℝ => x i) := measurable_pi_apply i
           have hconst : Measurable (fun _x : Fin d → ℝ => (k : ℝ) + 1) := measurable_const
           hconst.mul (hxi.add hconst))
        have hcast : Measurable (fun n : ℕ => (n : ℝ)) :=
          (continuous_of_discreteTopology : Continuous (fun n : ℕ => (n : ℝ))).measurable
        exact hcast.comp hfloor
      exact (hfi.div measurable_const).sub measurable_const
    let encode : ℕ → (Fin d → ℕ) → (Fin d → ℝ) :=
      fun k a i => (a i : ℝ) / ((k : ℝ) + 1) - ((k : ℝ) + 1)
    have hcountable_eval : ∀ k : ℕ, Measurable
        (fun p : (Fin d → ℕ) × ↥F =>
          (p.2 : (Fin d → ℝ) → ℝ) (encode k p.1)) := by
      intro k
      intro s hs
      have hset :
          (fun p : (Fin d → ℕ) × ↥F =>
            (p.2 : (Fin d → ℝ) → ℝ) (encode k p.1)) ⁻¹' s =
          ⋃ a : Fin d → ℕ, ({a} : Set (Fin d → ℕ)) ×ˢ
            {f : ↥F | ((f : (Fin d → ℝ) → ℝ) (encode k a)) ∈ s} := by
        ext p
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_setOf_eq]
        constructor
        · intro hp
          exact ⟨p.1, rfl, hp⟩
        · rintro ⟨a, rfl, hp⟩
          exact hp
      rw [hset]
      refine MeasurableSet.iUnion (fun a => ?_)
      have heval_a : Measurable
          (fun f : ↥F => (f : (Fin d → ℝ) → ℝ) (encode k a)) :=
        (measurable_pi_apply (encode k a)).comp measurable_subtype_coe
      exact MeasurableSet.prod (measurableSet_singleton a) (heval_a hs)
    have hgrid_comp_meas : ∀ k : ℕ, Measurable
        (fun p : (Fin d → ℝ) × ↥F =>
          (p.2 : (Fin d → ℝ) → ℝ) (grid k p.1)) := by
      intro k
      have hfactor : Measurable
          (fun p : (Fin d → ℝ) × ↥F => (floorVec k p.1, p.2)) :=
        (hfloorVec_meas k).comp measurable_fst |>.prodMk measurable_snd
      have hcomp := (hcountable_eval k).comp hfactor
      simpa only [grid, floorVec, encode] using hcomp
    have hlim : Tendsto
        (fun k : ℕ => fun p : (Fin d → ℝ) × ↥F =>
          (p.2 : (Fin d → ℝ) → ℝ) (grid k p.1))
        atTop
        (nhds (fun p : (Fin d → ℝ) × ↥F =>
          (p.2 : (Fin d → ℝ) → ℝ) p.1)) := by
      rw [tendsto_pi_nhds]
      intro p
      have hgrid_limit :
          Tendsto (fun k : ℕ => grid k p.1) atTop (nhds p.1) := by
        rw [tendsto_pi_nhds]
        intro i
        let a : ℝ := p.1 i
        have hzero : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
            atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hlower_tendsto : Tendsto
            (fun k : ℕ => a - 1 / ((k : ℝ) + 1)) atTop (nhds a) := by
          simpa using (tendsto_const_nhds.sub hzero)
        have hupper_tendsto : Tendsto (fun _k : ℕ => a) atTop (nhds a) :=
          tendsto_const_nhds
        obtain ⟨N, hN⟩ := exists_nat_gt |a|
        have hev : ∀ᶠ k : ℕ in atTop, |a| < (k : ℝ) + 1 := by
          refine Filter.eventually_atTop.mpr ⟨N, ?_⟩
          intro k hk
          have hkR : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hbound : ∀ k : ℕ, |a| < (k : ℝ) + 1 →
            a - 1 / ((k : ℝ) + 1) ≤
                (Nat.floor (((k : ℝ) + 1) * (a + ((k : ℝ) + 1))) : ℝ) /
                  ((k : ℝ) + 1) - ((k : ℝ) + 1) ∧
              (Nat.floor (((k : ℝ) + 1) * (a + ((k : ℝ) + 1))) : ℝ) /
                  ((k : ℝ) + 1) - ((k : ℝ) + 1) ≤ a := by
          intro k hk
          have hmpos : 0 < (k : ℝ) + 1 := by positivity
          have hmne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hmpos
          have hsum_nonneg : 0 ≤ a + ((k : ℝ) + 1) := by
            have hneg : -|a| ≤ a := neg_abs_le a
            linarith
          have ht_nonneg : 0 ≤ ((k : ℝ) + 1) * (a + ((k : ℝ) + 1)) := by
            positivity
          have hfloor_le := Nat.floor_le ht_nonneg
          have hfloor_lt := Nat.lt_floor_add_one
            (((k : ℝ) + 1) * (a + ((k : ℝ) + 1)))
          constructor
          · have hq_gt : a - 1 / ((k : ℝ) + 1) <
                (Nat.floor (((k : ℝ) + 1) * (a + ((k : ℝ) + 1))) : ℝ) /
                  ((k : ℝ) + 1) - ((k : ℝ) + 1) := by
              field_simp [hmne]
              nlinarith [hfloor_lt]
            exact le_of_lt hq_gt
          · have hq_le :
                (Nat.floor (((k : ℝ) + 1) * (a + ((k : ℝ) + 1))) : ℝ) /
                  ((k : ℝ) + 1) - ((k : ℝ) + 1) ≤ a := by
              field_simp [hmne]
              nlinarith [hfloor_le]
            exact hq_le
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          hlower_tendsto hupper_tendsto ?_ ?_
        · filter_upwards [hev] with k hk
          simpa only [grid, floorVec, a] using (hbound k hk).1
        · filter_upwards [hev] with k hk
          simpa only [grid, floorVec, a] using (hbound k hk).2
      exact ((hF p.2 p.2.2).tendsto p.1).comp hgrid_limit
    exact measurable_of_tendsto_metrizable hgrid_comp_meas hlim
  have hIntMeas : ∀ J : Finset (Fin n), Measurable
      (fun D : SampleSpace d n =>
        PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.posteriorIntegral
          F prior f0 sigma lam D J S) := by
    intro J
    have hCleanJoint : Measurable
        (fun p : SampleSpace d n × ↥F =>
          PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.cleanLoss
            sigma lam p.1 J (p.2 : (Fin d → ℝ) → ℝ)) := by
      simp only [PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.cleanLoss]
      refine measurable_const.mul ?_
      refine Finset.measurable_sum J (fun i _ => ?_)
      have hxi : Measurable
          (fun p : SampleSpace d n × ↥F => (p.1 i).1) :=
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
      have hyi : Measurable
          (fun p : SampleSpace d n × ↥F => (p.1 i).2) :=
        measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
      have hfi : Measurable
          (fun p : SampleSpace d n × ↥F =>
            (p.2 : (Fin d → ℝ) → ℝ) (p.1 i).1) :=
        hEval.comp (hxi.prodMk measurable_snd)
      simpa only [pow_two] using (hfi.sub hyi).mul (hfi.sub hyi)
    have hClean0Joint : Measurable
        (fun p : SampleSpace d n × ↥F =>
          PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.cleanLoss
            sigma lam p.1 J (f0 : (Fin d → ℝ) → ℝ)) :=
      hCleanJoint.comp (measurable_fst.prodMk measurable_const)
    have hExpMeas : Measurable
        (fun p : SampleSpace d n × ↥F =>
          ENNReal.ofReal
            (Real.exp
              (PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.cleanLoss
                  sigma lam p.1 J (f0 : (Fin d → ℝ) → ℝ) -
                PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.cleanLoss
                  sigma lam p.1 J (p.2 : (Fin d → ℝ) → ℝ)))) :=
      (Real.continuous_exp.measurable.comp (hClean0Joint.sub hCleanJoint)).ennreal_ofReal
    have hSetProd : MeasurableSet
        {p : SampleSpace d n × ↥F | p.2 ∈ S} :=
      measurable_snd hS
    have hIndicatorMeas : Measurable
        (fun p : SampleSpace d n × ↥F =>
          if p.2 ∈ S then
            ENNReal.ofReal
              (Real.exp
                (PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.cleanLoss
                    sigma lam p.1 J (f0 : (Fin d → ℝ) → ℝ) -
                  PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.cleanLoss
                    sigma lam p.1 J (p.2 : (Fin d → ℝ) → ℝ)))
          else 0) :=
      Measurable.ite hSetProd hExpMeas measurable_const
    have hCurry : Measurable
        (Function.uncurry
          (fun (D : SampleSpace d n) (f : ↥F) =>
            S.indicator
              (fun f : ↥F =>
                ENNReal.ofReal
                  (Real.exp
                    (PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.cleanLoss
                        sigma lam D J (f0 : (Fin d → ℝ) → ℝ) -
                      PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.cleanLoss
                        sigma lam D J (f : (Fin d → ℝ) → ℝ)))) f)) :=
      by
        simpa only [Function.uncurry, Set.indicator] using hIndicatorMeas
    have hInt := Measurable.lintegral_prod_right (ν := prior)
      (f := fun (D : SampleSpace d n) (f : ↥F) =>
        S.indicator
          (fun f : ↥F =>
            ENNReal.ofReal
              (Real.exp
                (PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.cleanLoss
                    sigma lam D J (f0 : (Fin d → ℝ) → ℝ) -
                  PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.cleanLoss
                    sigma lam D J (f : (Fin d → ℝ) → ℝ)))) f) hCurry
    simpa only [PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.posteriorIntegral]
      using hInt
  have hMinMeas : Measurable
      (fun D : SampleSpace d n =>
        PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.posteriorMinimum
          F prior f0 sigma lam D m S) := by
    have hInf := Measurable.iInf
      (f := fun J : {J : Finset (Fin n) // J.card ≤ m} =>
        fun D : SampleSpace d n =>
          PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.posteriorIntegral
            F prior f0 sigma lam D (Finset.univ \ J.1) S)
      (fun J => hIntMeas (Finset.univ \ J.1))
    simpa only [PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported.posteriorMinimum]
      using hInf
  simpa [S] using hMinMeas
  /- @proof-region region.target-node.session.6b70b03d0742e80c end -/

end

end Statlib.Imported

