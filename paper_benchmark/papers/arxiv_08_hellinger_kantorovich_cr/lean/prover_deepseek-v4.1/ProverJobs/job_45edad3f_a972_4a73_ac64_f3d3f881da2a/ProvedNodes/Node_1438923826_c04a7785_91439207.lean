import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1523841036_23633774_8c22c233
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3558336608_6140c396_bf824caa

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem weak_solution_hk_energy_ae_strongly_measurable_c04a7785 : ∀ {d p : ℕ} (hp : 0 < p)
    (Θ : Set (ParamSpace p))
    (P : ParamSpace p → Measure (DataSpace d))
    (hP : ∀ ϑ ∈ Θ, InP2ac (P ϑ))
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (θ : ParamSpace p) (hθ : θ ∈ Θ)
    (h : ParamSpace p)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ + t • h ∈ Θ)
    (ψ : ℝ → DataSpace d → ℝ)
    (hψ : IsWeakSolution lam P θ h ψ),
    AEStronglyMeasurable (fun t : ℝ => hkNormSq lam (P (θ + t • h)) (ψ t))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  /- @proof-region region.target-node.session.f07502139528e098 begin -/
  intro d p hp Θ P hP lam hlam0 hlam1 θ hθ h hseg ψ hψ
  have hmem : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      MemHK1 lam (P (θ + t • h)) (ψ t) := hψ.1
  obtain ⟨F, hFsmooth, hFvar⟩ :=
    countable_weighted_hk_variational_23633774 d lam hlam0 hlam1
  let μ : ℝ → Measure (DataSpace d) := fun t => P (θ + t • h)
  let Φ : ℕ → ℝ → ℝ := fun m t => ∫ x, F m x ∂(μ t)
  let D : ℕ → ℝ → ℝ := fun m t => deriv (Φ m) t
  let H : ℕ → ℝ → ℝ := fun m t =>
    lam * (∫ x, (F m x) ^ 2 ∂(μ t)) +
      (1 - lam) * (∫ x, gradSq (F m) x ∂(μ t))
  let R : ℕ → ℝ → ENNReal := fun m t =>
    ENNReal.ofReal ((D m t) ^ 2 / H m t)
  have hPhi_ac : ∀ m : ℕ, AbsolutelyContinuousOnInterval (Φ m) 0 1 := by
    intro m
    exact (hψ.2 (F m) (hFsmooth m)).1
  have hD_meas : ∀ m : ℕ, AEStronglyMeasurable (D m)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro m
    have hIntInt : IntervalIntegrable (deriv (Φ m)) volume (0 : ℝ) 1 :=
      AbsolutelyContinuousOnInterval.intervalIntegrable_deriv (hPhi_ac m)
    have hInt : IntegrableOn (deriv (Φ m)) (Set.Icc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le
        (f := deriv (Φ m)) (a := (0 : ℝ)) (b := 1) (μ := volume) (by norm_num)).mp hIntInt
    exact hInt.aestronglyMeasurable
  have hSqSmooth : ∀ m : ℕ, SmoothCompactSupport (fun x : DataSpace d => (F m x) ^ 2) := by
    intro m
    refine ⟨((hFsmooth m).1).pow 2, ?_⟩
    have hsupp : HasCompactSupport ((F m) * (F m)) :=
      (hFsmooth m).2.mul_left (f := F m)
    simpa [Pi.mul_apply, sq] using hsupp
  have hpderivSmooth : ∀ (m : ℕ) (a : Fin d),
      ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (fun x : DataSpace d => pderiv (F m) x a) := by
    intro m a
    have hfd : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (fderiv ℝ (F m)) := by
      refine ContDiff.fderiv_right (hFsmooth m).1 ?_
      simp
    have hconst : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞))
        (fun _ : DataSpace d => (Pi.single a (1 : ℝ) : DataSpace d)) := contDiff_const
    simpa [pderiv] using hfd.clm_apply hconst
  have hpderivSupp : ∀ (m : ℕ) (a : Fin d),
      HasCompactSupport (fun x : DataSpace d => pderiv (F m) x a) := by
    intro m a
    simpa [pderiv] using (hFsmooth m).2.fderiv_apply ℝ
      (Pi.single a (1 : ℝ) : DataSpace d)
  have hTermSupp : ∀ (m : ℕ) (a : Fin d),
      HasCompactSupport (fun x : DataSpace d => (pderiv (F m) x a) ^ 2) := by
    intro m a
    have hsupp : HasCompactSupport
        ((fun x : DataSpace d => pderiv (F m) x a) *
          (fun x : DataSpace d => pderiv (F m) x a)) :=
      (hpderivSupp m a).mul_left (f := fun x : DataSpace d => pderiv (F m) x a)
    simpa [Pi.mul_apply, sq] using hsupp
  have hGradSqSmooth : ∀ m : ℕ, SmoothCompactSupport (gradSq (F m)) := by
    intro m
    refine ⟨?_, ?_⟩
    · unfold gradSq
      exact ContDiff.sum (s := Finset.univ)
        (f := fun (a : Fin d) (x : DataSpace d) => (pderiv (F m) x a) ^ 2)
        (fun a _ => (hpderivSmooth m a).pow 2)
    · unfold gradSq
      change HasCompactSupport
        (fun x : DataSpace d => ∑ a : Fin d, (pderiv (F m) x a) ^ 2)
      classical
      let K : Finset (Fin d) → Set (DataSpace d) := fun s =>
        ⋃ a ∈ s, tsupport (fun x : DataSpace d => (pderiv (F m) x a) ^ 2)
      have hKcompact : IsCompact (K Finset.univ) := by
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty =>
            simp [K]
        | insert a s ha ih =>
            have hterm : IsCompact
                (tsupport (fun x : DataSpace d => (pderiv (F m) x a) ^ 2)) :=
              hTermSupp m a
            have hunion : K (insert a s) =
                tsupport (fun x : DataSpace d => (pderiv (F m) x a) ^ 2) ∪ K s := by
              simp [K]
            rw [hunion]
            exact hterm.union ih
      change IsCompact (tsupport
        (fun x : DataSpace d => ∑ a : Fin d, (pderiv (F m) x a) ^ 2))
      refine hKcompact.of_isClosed_subset isClosed_closure ?_
      apply closure_minimal
      · intro x hx
        simp only [Function.mem_support] at hx
        by_contra hxK
        apply hx
        refine Finset.sum_eq_zero ?_
        intro a ha
        by_contra hne
        have hxa : x ∈ tsupport (fun x : DataSpace d => (pderiv (F m) x a) ^ 2) :=
          subset_tsupport _ (by simpa [Function.mem_support] using hne)
        exact hxK (Set.mem_iUnion₂.mpr ⟨a, ha, hxa⟩)
      · exact hKcompact.isClosed
  have hH_cont : ∀ m : ℕ, ContinuousOn (H m) (Set.Icc (0 : ℝ) 1) := by
    intro m
    have h1 : ContinuousOn (fun t : ℝ => ∫ x, (F m x) ^ 2 ∂(μ t))
        (Set.Icc (0 : ℝ) 1) := by
      have h := ((hψ.2 (fun x : DataSpace d => (F m x) ^ 2) (hSqSmooth m)).1).continuousOn
      simpa [μ, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h
    have h2 : ContinuousOn (fun t : ℝ => ∫ x, gradSq (F m) x ∂(μ t))
        (Set.Icc (0 : ℝ) 1) := by
      have h := ((hψ.2 (gradSq (F m)) (hGradSqSmooth m)).1).continuousOn
      simpa [μ, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h
    simpa [H] using (continuousOn_const.mul h1).add (continuousOn_const.mul h2)
  have hH_meas : ∀ m : ℕ, AEStronglyMeasurable (H m)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro m
    exact (hH_cont m).aestronglyMeasurable isClosed_Icc.measurableSet
  have hR_aem : ∀ m : ℕ, AEMeasurable (R m)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro m
    have hDm : AEMeasurable (D m) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      (hD_meas m).aemeasurable
    have hHm : AEMeasurable (H m) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      (hH_meas m).aemeasurable
    have hD2 : AEMeasurable (fun t : ℝ => (D m t) ^ 2)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      simpa [sq] using AEMeasurable.mul hDm hDm
    have hratio : AEMeasurable (fun t : ℝ => (D m t) ^ 2 / H m t)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      AEMeasurable.div hD2 hHm
    exact ENNReal.measurable_ofReal.comp_aemeasurable hratio
  have hG_aem : AEMeasurable (fun t : ℝ => ⨆ m : ℕ, R m t)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    AEMeasurable.iSup hR_aem
  have hG_real_aem : AEMeasurable
      (fun t : ℝ => ((⨆ m : ℕ, R m t).toReal))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ENNReal.measurable_toReal.comp_aemeasurable hG_aem
  have hG_real_ae : AEStronglyMeasurable
      (fun t : ℝ => ((⨆ m : ℕ, R m t).toReal))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hG_real_aem.aestronglyMeasurable
  have hderiv_all : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ m : ℕ, HasDerivAt (fun s : ℝ => ∫ x, F m x ∂(P (θ + s • h)))
        ((1 - lam) * (∫ x, gradInner (F m) (hkRep (μ t) (ψ t)) x ∂(μ t)) +
          lam * (∫ x, F m x * ψ t x ∂(μ t))) t := by
    rw [MeasureTheory.ae_all_iff]
    intro m
    simpa [μ] using (hψ.2 (F m) (hFsmooth m)).2
  have htI : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      t ∈ Set.Icc (0 : ℝ) 1 :=
    MeasureTheory.ae_restrict_mem isClosed_Icc.measurableSet
  have hEq : (fun t : ℝ => hkNormSq lam (P (θ + t • h)) (ψ t)) =ᵐ[
        volume.restrict (Set.Icc (0 : ℝ) 1)]
      (fun t : ℝ => ((⨆ m : ℕ, R m t).toReal)) := by
    filter_upwards [hmem, hderiv_all, htI] with t hmem_t hderiv_t ht
    have hprobac : InP2ac (μ t) := hP (θ + t • h) (hseg t ht)
    have hprob : IsProbabilityMeasure (μ t) := hprobac.1
    have hac : μ t ≪ (volume : Measure (DataSpace d)) := hprobac.2.1
    obtain ⟨g, hg_ll, hg_ae, hg_int⟩ := hmem_t
    have hex0 : ∃ g : DataSpace d → ℝ, LocallyLipschitz g ∧ ψ t =ᵐ[μ t] g :=
      ⟨g, hg_ll, hg_ae⟩
    have hrep_ll : LocallyLipschitz (hkRep (μ t) (ψ t)) := by
      have h := (Classical.choose_spec hex0).1
      simpa [hkRep, dif_pos hex0] using h
    have hrep_ae : ψ t =ᵐ[μ t] hkRep (μ t) (ψ t) := by
      have h := (Classical.choose_spec hex0).2
      simpa [hkRep, dif_pos hex0] using h
    have hgk_ae : g =ᵐ[μ t] hkRep (μ t) (ψ t) :=
      hg_ae.symm.trans hrep_ae
    have hgrad_eq := locally_lipschitz_fderiv_ae_eq_of_ae_eq_6140c396
      d (μ t) g (hkRep (μ t) (ψ t)) hg_ll hrep_ll hac hgk_ae
    have hweighted_ae :
        (fun x => lam * (g x) ^ 2 + (1 - lam) * gradSq g x) =ᵐ[μ t]
          (fun x => lam * (hkRep (μ t) (ψ t) x) ^ 2 +
            (1 - lam) * gradSq (hkRep (μ t) (ψ t)) x) := by
      filter_upwards [hgk_ae, hgrad_eq] with x hxg hxgrad
      rw [hxg, hxgrad.2.2.2.2.2]
    have hrep_int : Integrable
        (fun x => lam * (hkRep (μ t) (ψ t) x) ^ 2 +
          (1 - lam) * gradSq (hkRep (μ t) (ψ t)) x) (μ t) :=
      hg_int.congr hweighted_ae
    have hvar := hFvar (μ t) hprob hac (hkRep (μ t) (ψ t)) hrep_ll hrep_int
    have hmass : ∀ m : ℕ,
        (∫ x, F m x * ψ t x ∂(μ t)) =
          (∫ x, F m x * hkRep (μ t) (ψ t) x ∂(μ t)) := by
      intro m
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hrep_ae] with x hx
      rw [hx]
    have hDchild : ∀ m : ℕ,
        D m t =
          (1 - lam) * (∫ x, gradInner (F m) (hkRep (μ t) (ψ t)) x ∂(μ t)) +
            lam * (∫ x, F m x * hkRep (μ t) (ψ t) x ∂(μ t)) := by
      intro m
      have hd := (hderiv_t m).deriv
      simpa [D, Φ, μ, hmass m] using hd
    have hR_t : (fun m : ℕ => R m t) =
        fun m : ℕ =>
          if lam * (∫ x, (F m x) ^ 2 ∂(μ t)) +
              (1 - lam) * (∫ x, gradSq (F m) x ∂(μ t)) = 0 then 0
          else ENNReal.ofReal
            (((1 - lam) * (∫ x, gradInner (F m) (hkRep (μ t) (ψ t)) x ∂(μ t)) +
                lam * (∫ x, F m x * hkRep (μ t) (ψ t) x ∂(μ t))) ^ 2 /
              (lam * (∫ x, (F m x) ^ 2 ∂(μ t)) +
                (1 - lam) * (∫ x, gradSq (F m) x ∂(μ t)))) := by
      funext m
      simp only [R]
      rw [hDchild m]
      by_cases hzero : lam * (∫ x, (F m x) ^ 2 ∂(μ t)) +
          (1 - lam) * (∫ x, gradSq (F m) x ∂(μ t)) = 0
      · simp [H, hzero]
      · simp [H, hzero]
    have hvar' : ENNReal.ofReal (hkNormSq lam (μ t) (ψ t)) =
        ⨆ m : ℕ, R m t := by
      have hvarR : ENNReal.ofReal (hkNormSq lam (μ t) (ψ t)) =
          ⨆ m : ℕ,
            (if lam * (∫ x, (F m x) ^ 2 ∂(μ t)) +
                (1 - lam) * (∫ x, gradSq (F m) x ∂(μ t)) = 0 then 0
             else ENNReal.ofReal
              (((1 - lam) * (∫ x, gradInner (F m) (hkRep (μ t) (ψ t)) x ∂(μ t)) +
                  lam * (∫ x, F m x * hkRep (μ t) (ψ t) x ∂(μ t))) ^ 2 /
                (lam * (∫ x, (F m x) ^ 2 ∂(μ t)) +
                  (1 - lam) * (∫ x, gradSq (F m) x ∂(μ t))))) := by
        simpa [hkNormSq, μ] using hvar
      calc
        ENNReal.ofReal (hkNormSq lam (μ t) (ψ t)) =
            ⨆ m : ℕ,
              (if lam * (∫ x, (F m x) ^ 2 ∂(μ t)) +
                  (1 - lam) * (∫ x, gradSq (F m) x ∂(μ t)) = 0 then 0
               else ENNReal.ofReal
                (((1 - lam) * (∫ x, gradInner (F m) (hkRep (μ t) (ψ t)) x ∂(μ t)) +
                    lam * (∫ x, F m x * hkRep (μ t) (ψ t) x ∂(μ t))) ^ 2 /
                  (lam * (∫ x, (F m x) ^ 2 ∂(μ t)) +
                    (1 - lam) * (∫ x, gradSq (F m) x ∂(μ t))))) := hvarR
        _ = ⨆ m : ℕ, R m t := by rw [← hR_t]
    have hEnergy_nonneg : 0 ≤ hkNormSq lam (μ t) (ψ t) := by
      dsimp [hkNormSq]
      apply MeasureTheory.integral_nonneg
      intro x
      have hsq : 0 ≤ (hkRep (μ t) (ψ t) x) ^ 2 := sq_nonneg _
      have hgrad : 0 ≤ gradSq (hkRep (μ t) (ψ t)) x := by
        unfold gradSq
        exact Finset.sum_nonneg (fun a _ => sq_nonneg _)
      have hcoef : 0 ≤ 1 - lam := by linarith
      exact add_nonneg (mul_nonneg (le_of_lt hlam0) hsq)
        (mul_nonneg hcoef hgrad)
    calc
      hkNormSq lam (P (θ + t • h)) (ψ t) =
          hkNormSq lam (μ t) (ψ t) := rfl
      _ = (⨆ m : ℕ, R m t).toReal := by
        rw [← hvar']
        exact (ENNReal.toReal_ofReal hEnergy_nonneg).symm
  exact hG_real_ae.congr hEq.symm
  /- @proof-region region.target-node.session.f07502139528e098 end -/

end Statlib.Imported

