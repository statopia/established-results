import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3111676471_9dcc3478_d7984585

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter Topology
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
theorem pointwise_tendsto_transport_source_de14ebf4 : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : Measure (DataSpace d)) (hmu : InP2ac mu)
    (psi psiTilde : DataSpace d → ℝ)
    (hpsi_lip : LocallyLipschitz psiTilde)
    (hpsi_eq : psi =ᵐ[mu] psiTilde)
    (F : (Fin n → DataSpace d) → ℝ)
    (hF_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hF_compact : HasCompactSupport F)
    (G : ℕ → (Fin n → DataSpace d) → ℝ)
    (eps : ℕ → ℝ)
    (heps_pos : ∀ k : ℕ, 0 < eps k)
    (heps_tendsto : Tendsto eps atTop (𝓝 0))
    (hval : ∀ (k : ℕ) (z : Fin n → DataSpace d), |G k z - F z| ≤ eps k)
    (hderiv_diff : ∀ (k : ℕ) (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      DifferentiableAt ℝ
        (fun s : ℝ =>
          G k (Function.update z i (Function.update (z i) a (z i a + s)))) 0 ∧
      DifferentiableAt ℝ
        (fun s : ℝ =>
          F (Function.update z i (Function.update (z i) a (z i a + s)))) 0 ∧
      |deriv (fun s : ℝ =>
          G k (Function.update z i (Function.update (z i) a (z i a + s)))) 0 -
       deriv (fun s : ℝ =>
          F (Function.update z i (Function.update (z i) a (z i a + s)))) 0|
        ≤ eps k)
    (K : Set (Fin n → DataSpace d)) (hK_compact : IsCompact K)
    (hFK : Function.support F ⊆ K)
    (hGK : ∀ k : ℕ, Function.support (G k) ⊆ K)
    (hG_meas : ∀ k : ℕ, Measurable (G k))
    (hDG_meas : ∀ (k : ℕ) (i : Fin n) (a : Fin d),
      Measurable (fun z : Fin n → DataSpace d =>
        deriv (fun s : ℝ =>
          G k (Function.update z i (Function.update (z i) a (z i a + s)))) 0)), (∀ k : ℕ, Integrable
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n, ∑ a : Fin d,
              deriv (fun s : ℝ =>
                G k (Function.update z i (Function.update (z i) a (z i a + s)))) 0 *
              pderiv psiTilde (z i) a)
          (Measure.pi (fun _ : Fin n => mu))) ∧
      (∀ k : ℕ, Integrable
          (fun z : Fin n → DataSpace d =>
            G k z * ∑ i : Fin n, psi (z i))
          (Measure.pi (fun _ : Fin n => mu))) ∧
      Integrable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n, ∑ a : Fin d,
            deriv (fun s : ℝ =>
              F (Function.update z i (Function.update (z i) a (z i a + s)))) 0 *
            pderiv psiTilde (z i) a)
        (Measure.pi (fun _ : Fin n => mu)) ∧
      Integrable
        (fun z : Fin n → DataSpace d =>
          F z * ∑ i : Fin n, psi (z i))
        (Measure.pi (fun _ : Fin n => mu)) ∧
      Tendsto
        (fun k : ℕ =>
          (1 - lam) *
              (∫ z : Fin n → DataSpace d,
                (∑ i : Fin n, ∑ a : Fin d,
                  deriv (fun s : ℝ =>
                    G k (Function.update z i
                      (Function.update (z i) a (z i a + s)))) 0 *
                  pderiv psiTilde (z i) a)
                ∂(Measure.pi (fun _ : Fin n => mu))) +
            lam *
              (∫ z : Fin n → DataSpace d,
                G k z * (∑ i : Fin n, psi (z i))
                ∂(Measure.pi (fun _ : Fin n => mu))))
        atTop
        (𝓝 ((1 - lam) *
              (∫ z : Fin n → DataSpace d,
                (∑ i : Fin n, ∑ a : Fin d,
                  deriv (fun s : ℝ =>
                    F (Function.update z i
                      (Function.update (z i) a (z i a + s)))) 0 *
                  pderiv psiTilde (z i) a)
                ∂(Measure.pi (fun _ : Fin n => mu))) +
            lam *
              (∫ z : Fin n → DataSpace d,
                F z * (∑ i : Fin n, psi (z i))
                ∂(Measure.pi (fun _ : Fin n => mu))))) := by
  /- @proof-region region.target-node.session.806f19ab9ea76201 begin -/
  intro d n hn lam hlam0 hlam1 mu hmu psi psiTilde hpsi_lip hpsi_eq F hF_smooth hF_compact
    G eps heps_pos heps_tendsto hval hderiv_diff K hK_compact hFK hGK hG_meas hDG_meas
  haveI hmu_prob : IsProbabilityMeasure mu := hmu.1
  haveI hmu_fin : IsFiniteMeasure mu := inferInstance
  set ν : Measure (Fin n → DataSpace d) := Measure.pi (fun _ : Fin n => mu) with hν_def
  haveI hν_prob : IsProbabilityMeasure ν := by
    rw [hν_def]
    infer_instance
  let C : Fin n → Set (DataSpace d) :=
    fun i => (fun z : Fin n → DataSpace d => z i) '' K
  have hC_compact : ∀ i : Fin n, IsCompact (C i) :=
    fun i => hK_compact.image (continuous_apply i)
  have hlip_int : ∀ (i : Fin n) (a : Fin d),
      Integrable psiTilde (mu.restrict (C i)) ∧
        Integrable (fun x : DataSpace d => pderiv psiTilde x a) (mu.restrict (C i)) :=
    fun i a =>
      locally_lipschitz_pderiv_integrable_on_compact_9dcc3478 d a mu hmu psiTilde hpsi_lip
        (C i) (hC_compact i)
  set DF : (Fin n → DataSpace d) → Fin n → Fin d → ℝ := fun z i a =>
    deriv (fun s : ℝ =>
      F (Function.update z i (Function.update (z i) a (z i a + s)))) 0 with hDF_def
  set DG : ℕ → (Fin n → DataSpace d) → Fin n → Fin d → ℝ := fun k z i a =>
    deriv (fun s : ℝ =>
      G k (Function.update z i (Function.update (z i) a (z i a + s)))) 0 with hDG_def
  have h_upd_eq : ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d) (s : ℝ),
      Function.update z i (Function.update (z i) a (z i a + s)) =
        z + s • (Pi.single i (Pi.single a (1 : ℝ)) : Fin n → DataSpace d) := by
    intro z i a s
    funext j b
    by_cases hj : j = i
    · subst hj
      by_cases hb : b = a
      · subst hb
        simp [Pi.single, Function.update]
      · simp [Pi.single, Function.update, hb]
    · simp [Pi.single, Function.update, hj]
  have hF_zero_out : ∀ z : Fin n → DataSpace d, z ∉ K → F z = 0 := by
    intro z hz
    by_contra h
    exact hz (hFK (show z ∈ Function.support F from h))
  have hG_zero_out : ∀ (k : ℕ) (z : Fin n → DataSpace d), z ∉ K → G k z = 0 := by
    intro k z hz
    by_contra h
    exact hz (hGK k (show z ∈ Function.support (G k) from h))
  have hDF_zero_out : ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      z ∉ K → DF z i a = 0 := by
    intro z i a hz
    let v : Fin n → DataSpace d := Pi.single i (Pi.single a (1 : ℝ))
    have hcont : Continuous (fun s : ℝ => z + s • v) := by continuity
    have hpre : (fun s : ℝ => z + s • v) ⁻¹' Kᶜ ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds
        ((hK_compact.isClosed.isOpen_compl).mem_nhds (by simpa [v] using hz))
    have hfun : (fun s : ℝ =>
          F (Function.update z i (Function.update (z i) a (z i a + s)))) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ : ℝ => 0) := by
      filter_upwards [hpre] with s hs
      have hnot : Function.update z i (Function.update (z i) a (z i a + s)) ∉ K := by
        rw [h_upd_eq z i a s]
        simpa [v] using hs
      rw [hF_zero_out _ hnot]
    rw [hDF_def]
    dsimp only
    rw [hfun.deriv_eq]
    simp
  have hDG_zero_out : ∀ (k : ℕ) (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      z ∉ K → DG k z i a = 0 := by
    intro k z i a hz
    let v : Fin n → DataSpace d := Pi.single i (Pi.single a (1 : ℝ))
    have hcont : Continuous (fun s : ℝ => z + s • v) := by continuity
    have hpre : (fun s : ℝ => z + s • v) ⁻¹' Kᶜ ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds
        ((hK_compact.isClosed.isOpen_compl).mem_nhds (by simpa [v] using hz))
    have hfun : (fun s : ℝ =>
          G k (Function.update z i (Function.update (z i) a (z i a + s)))) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ : ℝ => 0) := by
      filter_upwards [hpre] with s hs
      have hnot : Function.update z i (Function.update (z i) a (z i a + s)) ∉ K := by
        rw [h_upd_eq z i a s]
        simpa [v] using hs
      rw [hG_zero_out k _ hnot]
    rw [hDG_def]
    dsimp only
    rw [hfun.deriv_eq]
    simp
  have hF_diff : ∀ z : Fin n → DataSpace d, DifferentiableAt ℝ F z := by
    intro z
    exact (hF_smooth.differentiable (by simp)).differentiableAt
  have hDF_eq_fderiv : ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      DF z i a =
        fderiv ℝ F z (Pi.single i (Pi.single a (1 : ℝ)) : Fin n → DataSpace d) := by
    intro z i a
    let v : Fin n → DataSpace d := Pi.single i (Pi.single a (1 : ℝ))
    have hAff : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add z
    have hF_hat : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • v) := by
      simpa using (hF_diff z).hasFDerivAt
    have hComp : HasDerivAt (fun s : ℝ => F (z + s • v)) (fderiv ℝ F z v) 0 :=
      hF_hat.comp_hasDerivAt 0 hAff
    have hfun : (fun s : ℝ =>
          F (Function.update z i (Function.update (z i) a (z i a + s)))) =
        (fun s : ℝ => F (z + s • v)) := by
      funext s
      rw [h_upd_eq z i a s]
    rw [hDF_def]
    dsimp only
    rw [hfun, hComp.deriv]
  have hDF_continuous : ∀ (i : Fin n) (a : Fin d),
      Continuous (fun z : Fin n → DataSpace d => DF z i a) := by
    intro i a
    let v : Fin n → DataSpace d := Pi.single i (Pi.single a (1 : ℝ))
    have hcont : Continuous (fun z : Fin n → DataSpace d => fderiv ℝ F z v) :=
      (hF_smooth.continuous_fderiv_apply (by simp)).comp
        (Continuous.prodMk continuous_id continuous_const)
    have hfun : (fun z : Fin n → DataSpace d => fderiv ℝ F z v) =
        (fun z : Fin n → DataSpace d => DF z i a) := by
      funext z
      exact (hDF_eq_fderiv z i a).symm
    rwa [hfun] at hcont
  have hDF_measurable : ∀ (i : Fin n) (a : Fin d),
      Measurable (fun z : Fin n → DataSpace d => DF z i a) :=
    fun i a => (hDF_continuous i a).measurable
  have hDG_measurable : ∀ (k : ℕ) (i : Fin n) (a : Fin d),
      Measurable (fun z : Fin n → DataSpace d => DG k z i a) := by
    intro k i a
    simpa [DG] using hDG_meas k i a
  have hF_measurable : Measurable F := hF_smooth.continuous.measurable
  obtain ⟨CF, hCF⟩ := hK_compact.exists_bound_of_continuousOn
    hF_smooth.continuous.continuousOn
  have hF_bound : ∀ z : Fin n → DataSpace d, |F z| ≤ max CF 0 := by
    intro z
    by_cases hz : z ∈ K
    · have hz' : |F z| ≤ CF := by simpa [Real.norm_eq_abs] using hCF z hz
      exact le_trans hz' (le_max_left _ _)
    · rw [hF_zero_out z hz, abs_zero]
      exact le_max_right _ _
  have hDF_bound : ∀ (i : Fin n) (a : Fin d),
      ∃ M : ℝ, ∀ z : Fin n → DataSpace d, |DF z i a| ≤ M := by
    intro i a
    obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn
      (hDF_continuous i a).continuousOn
    refine ⟨max M 0, ?_⟩
    intro z
    by_cases hz : z ∈ K
    · have hz' : |DF z i a| ≤ M := by simpa [Real.norm_eq_abs] using hM z hz
      exact le_trans hz' (le_max_left _ _)
    · rw [hDF_zero_out z i a hz, abs_zero]
      exact le_max_right _ _
  have hDG_bound : ∀ (k : ℕ) (i : Fin n) (a : Fin d),
      ∃ M : ℝ, ∀ z : Fin n → DataSpace d, |DG k z i a| ≤ M := by
    intro k i a
    obtain ⟨M, hM⟩ := hDF_bound i a
    refine ⟨M + eps k, ?_⟩
    intro z
    have hd : |DG k z i a - DF z i a| ≤ eps k := by
      simpa [DG, DF] using (hderiv_diff k z i a).2.2
    calc
      |DG k z i a| = |(DG k z i a - DF z i a) + DF z i a| := by ring_nf
      _ ≤ |DG k z i a - DF z i a| + |DF z i a| := abs_add_le _ _
      _ ≤ eps k + M := add_le_add hd (hM z)
      _ = M + eps k := by ring
  have hG_bound : ∀ (k : ℕ),
      ∃ M : ℝ, ∀ z : Fin n → DataSpace d, |G k z| ≤ M := by
    intro k
    refine ⟨eps k + max CF 0, ?_⟩
    intro z
    have hd : |G k z - F z| ≤ eps k := hval k z
    calc
      |G k z| = |(G k z - F z) + F z| := by ring_nf
      _ ≤ |G k z - F z| + |F z| := abs_add_le _ _
      _ ≤ eps k + max CF 0 := add_le_add hd (hF_bound z)
  have heval_mp : ∀ i : Fin n,
      MeasurePreserving (fun z : Fin n → DataSpace d => z i) ν mu := by
    intro i
    rw [hν_def]
    exact measurePreserving_eval (fun _ : Fin n => mu) i
  have hpsi_int_C : ∀ i : Fin n, Integrable psiTilde (mu.restrict (C i)) := by
    intro i
    obtain ⟨M, hM⟩ := (hC_compact i).exists_bound_of_continuousOn
      hpsi_lip.continuous.continuousOn
    refine Integrable.of_bound hpsi_lip.continuous.aestronglyMeasurable (max M 0) ?_
    filter_upwards [ae_restrict_mem (hC_compact i).measurableSet] with x hx
    exact le_trans (hM x hx) (le_max_left _ _)
  have hind_psi : ∀ i : Fin n,
      Integrable (fun z : Fin n → DataSpace d => (C i).indicator psiTilde (z i)) ν := by
    intro i
    have hμ : Integrable ((C i).indicator psiTilde) mu :=
      MeasureTheory.IntegrableOn.integrable_indicator (hpsi_int_C i)
        (hC_compact i).measurableSet
    exact (heval_mp i).integrable_comp hμ.aestronglyMeasurable |>.2 hμ
  have hind_pderiv : ∀ (i : Fin n) (a : Fin d),
      Integrable
        (fun z : Fin n → DataSpace d =>
          (C i).indicator (fun x : DataSpace d => pderiv psiTilde x a) (z i)) ν := by
    intro i a
    have hμ : Integrable
        ((C i).indicator (fun x : DataSpace d => pderiv psiTilde x a)) mu :=
      MeasureTheory.IntegrableOn.integrable_indicator (hlip_int i a).2
        (hC_compact i).measurableSet
    exact (heval_mp i).integrable_comp hμ.aestronglyMeasurable |>.2 hμ
  have hpsi_ae_coord : ∀ i : Fin n,
      (fun z : Fin n → DataSpace d => psi (z i)) =ᵐ[ν]
        (fun z : Fin n → DataSpace d => psiTilde (z i)) := by
    have hvec : (fun z : Fin n → DataSpace d => fun i : Fin n => psi (z i)) =ᵐ[ν]
        (fun z : Fin n → DataSpace d => fun i : Fin n => psiTilde (z i)) := by
      rw [hν_def]
      exact Measure.ae_eq_pi (fun _ : Fin n => hpsi_eq)
    intro i
    filter_upwards [hvec] with z hz
    exact congrFun hz i
  have hDG_term_int : ∀ (k : ℕ) (i : Fin n) (a : Fin d),
      Integrable
        (fun z : Fin n → DataSpace d => DG k z i a * pderiv psiTilde (z i) a) ν := by
    intro k i a
    obtain ⟨M, hM⟩ := hDG_bound k i a
    have hprod : Integrable
        (fun z : Fin n → DataSpace d =>
          DG k z i a *
            (C i).indicator (fun x : DataSpace d => pderiv psiTilde x a) (z i)) ν :=
      (hind_pderiv i a).bdd_mul (hDG_measurable k i a).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          simpa [Real.norm_eq_abs] using hM z)
    refine hprod.congr (Filter.Eventually.of_forall ?_)
    intro z
    dsimp only
    by_cases hz : z ∈ K
    · have hmem : z i ∈ C i := ⟨z, hz, rfl⟩
      simp [hmem]
    · rw [hDG_zero_out k z i a hz]
      simp
  have hDF_term_int : ∀ (i : Fin n) (a : Fin d),
      Integrable
        (fun z : Fin n → DataSpace d => DF z i a * pderiv psiTilde (z i) a) ν := by
    intro i a
    obtain ⟨M, hM⟩ := hDF_bound i a
    have hprod : Integrable
        (fun z : Fin n → DataSpace d =>
          DF z i a *
            (C i).indicator (fun x : DataSpace d => pderiv psiTilde x a) (z i)) ν :=
      (hind_pderiv i a).bdd_mul (hDF_measurable i a).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          simpa [Real.norm_eq_abs] using hM z)
    refine hprod.congr (Filter.Eventually.of_forall ?_)
    intro z
    dsimp only
    by_cases hz : z ∈ K
    · have hmem : z i ∈ C i := ⟨z, hz, rfl⟩
      simp [hmem]
    · rw [hDF_zero_out z i a hz]
      simp
  have hG_term_int : ∀ (k : ℕ) (i : Fin n),
      Integrable
        (fun z : Fin n → DataSpace d => G k z * psiTilde (z i)) ν := by
    intro k i
    obtain ⟨M, hM⟩ := hG_bound k
    have hprod : Integrable
        (fun z : Fin n → DataSpace d => G k z * (C i).indicator psiTilde (z i)) ν :=
      (hind_psi i).bdd_mul (hG_meas k).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          simpa [Real.norm_eq_abs] using hM z)
    refine hprod.congr (Filter.Eventually.of_forall ?_)
    intro z
    dsimp only
    by_cases hz : z ∈ K
    · have hmem : z i ∈ C i := ⟨z, hz, rfl⟩
      simp [hmem]
    · rw [hG_zero_out k z hz]
      simp
  have hF_term_int : ∀ i : Fin n,
      Integrable
        (fun z : Fin n → DataSpace d => F z * psiTilde (z i)) ν := by
    intro i
    have hprod : Integrable
        (fun z : Fin n → DataSpace d => F z * (C i).indicator psiTilde (z i)) ν :=
      (hind_psi i).bdd_mul hF_measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          simpa only [Real.norm_eq_abs] using hF_bound z)
    refine hprod.congr (Filter.Eventually.of_forall ?_)
    intro z
    dsimp only
    by_cases hz : z ∈ K
    · have hmem : z i ∈ C i := ⟨z, hz, rfl⟩
      simp [hmem]
    · rw [hF_zero_out z hz]
      simp
  have hDG_sum_int : ∀ k : ℕ,
      Integrable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n, ∑ a : Fin d,
            DG k z i a * pderiv psiTilde (z i) a) ν := by
    intro k
    have hinner : ∀ i : Fin n,
        Integrable
          (fun z : Fin n → DataSpace d =>
            ∑ a : Fin d, DG k z i a * pderiv psiTilde (z i) a) ν := by
      intro i
      simpa using (integrable_finset_sum Finset.univ
        (fun a (_ : a ∈ Finset.univ) => hDG_term_int k i a))
    simpa using (integrable_finset_sum Finset.univ
      (fun i (_ : i ∈ Finset.univ) => hinner i))
  have hDF_sum_int :
      Integrable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n, ∑ a : Fin d,
            DF z i a * pderiv psiTilde (z i) a) ν := by
    have hinner : ∀ i : Fin n,
        Integrable
          (fun z : Fin n → DataSpace d =>
            ∑ a : Fin d, DF z i a * pderiv psiTilde (z i) a) ν := by
      intro i
      simpa using (integrable_finset_sum Finset.univ
        (fun a (_ : a ∈ Finset.univ) => hDF_term_int i a))
    simpa using (integrable_finset_sum Finset.univ
      (fun i (_ : i ∈ Finset.univ) => hinner i))
  have hG_sum_tilde_int : ∀ k : ℕ,
      Integrable
        (fun z : Fin n → DataSpace d => G k z * ∑ i : Fin n, psiTilde (z i)) ν := by
    intro k
    have hsum : Integrable
        (fun z : Fin n → DataSpace d => ∑ i : Fin n, G k z * psiTilde (z i)) ν := by
      simpa using (integrable_finset_sum Finset.univ
        (fun i (_ : i ∈ Finset.univ) => hG_term_int k i))
    refine hsum.congr (Filter.Eventually.of_forall ?_)
    intro z
    dsimp only
    rw [Finset.mul_sum]
  have hG_sum_int : ∀ k : ℕ,
      Integrable
        (fun z : Fin n → DataSpace d => G k z * ∑ i : Fin n, psi (z i)) ν := by
    intro k
    have hterm : ∀ i : Fin n,
        Integrable (fun z : Fin n → DataSpace d => G k z * psi (z i)) ν := by
      intro i
      have heq : (fun z : Fin n → DataSpace d => G k z * psi (z i)) =ᵐ[ν]
          (fun z : Fin n → DataSpace d => G k z * psiTilde (z i)) := by
        filter_upwards [hpsi_ae_coord i] with z hz
        rw [hz]
      exact (hG_term_int k i).congr heq.symm
    have hsum : Integrable
        (fun z : Fin n → DataSpace d => ∑ i : Fin n, G k z * psi (z i)) ν := by
      simpa using (integrable_finset_sum Finset.univ
        (fun i (_ : i ∈ Finset.univ) => hterm i))
    refine hsum.congr (Filter.Eventually.of_forall ?_)
    intro z
    dsimp only
    rw [Finset.mul_sum]
  have hF_sum_tilde_int :
      Integrable
        (fun z : Fin n → DataSpace d => F z * ∑ i : Fin n, psiTilde (z i)) ν := by
    have hsum : Integrable
        (fun z : Fin n → DataSpace d => ∑ i : Fin n, F z * psiTilde (z i)) ν := by
      simpa using (integrable_finset_sum Finset.univ
        (fun i (_ : i ∈ Finset.univ) => hF_term_int i))
    refine hsum.congr (Filter.Eventually.of_forall ?_)
    intro z
    dsimp only
    rw [Finset.mul_sum]
  have hF_sum_int :
      Integrable
        (fun z : Fin n → DataSpace d => F z * ∑ i : Fin n, psi (z i)) ν := by
    have hterm : ∀ i : Fin n,
        Integrable (fun z : Fin n → DataSpace d => F z * psi (z i)) ν := by
      intro i
      have heq : (fun z : Fin n → DataSpace d => F z * psi (z i)) =ᵐ[ν]
          (fun z : Fin n → DataSpace d => F z * psiTilde (z i)) := by
        filter_upwards [hpsi_ae_coord i] with z hz
        rw [hz]
      exact (hF_term_int i).congr heq.symm
    have hsum : Integrable
        (fun z : Fin n → DataSpace d => ∑ i : Fin n, F z * psi (z i)) ν := by
      simpa using (integrable_finset_sum Finset.univ
        (fun i (_ : i ∈ Finset.univ) => hterm i))
    refine hsum.congr (Filter.Eventually.of_forall ?_)
    intro z
    dsimp only
    rw [Finset.mul_sum]
  let TP : Fin n → Fin d → (Fin n → DataSpace d) → ℝ := fun i a z =>
    |(C i).indicator (fun x : DataSpace d => pderiv psiTilde x a) (z i)|
  have hTP_int : ∀ (i : Fin n) (a : Fin d), Integrable (TP i a) ν :=
    fun i a => (hind_pderiv i a).abs
  have hTP_sum_int : Integrable
      (fun z : Fin n → DataSpace d => ∑ i : Fin n, ∑ a : Fin d, TP i a z) ν := by
    have hinner : ∀ i : Fin n,
        Integrable (fun z : Fin n → DataSpace d => ∑ a : Fin d, TP i a z) ν := by
      intro i
      simpa using (integrable_finset_sum Finset.univ
        (fun a (_ : a ∈ Finset.univ) => hTP_int i a))
    simpa using (integrable_finset_sum Finset.univ
      (fun i (_ : i ∈ Finset.univ) => hinner i))
  let CP : ℝ := ∫ z : Fin n → DataSpace d, (∑ i : Fin n, ∑ a : Fin d, TP i a z) ∂ν
  let AG : ℕ → ℝ := fun k =>
    ∫ z : Fin n → DataSpace d,
      (∑ i : Fin n, ∑ a : Fin d, DG k z i a * pderiv psiTilde (z i) a) ∂ν
  let AF : ℝ :=
    ∫ z : Fin n → DataSpace d,
      (∑ i : Fin n, ∑ a : Fin d, DF z i a * pderiv psiTilde (z i) a) ∂ν
  have hAG_sub_bound : ∀ k : ℕ, ‖AG k - AF‖ ≤ eps k * CP := by
    intro k
    have hsub_fun : (fun z : Fin n → DataSpace d =>
          (∑ i : Fin n, ∑ a : Fin d, DG k z i a * pderiv psiTilde (z i) a) -
          (∑ i : Fin n, ∑ a : Fin d, DF z i a * pderiv psiTilde (z i) a)) =
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n, ∑ a : Fin d,
            (DG k z i a - DF z i a) * pderiv psiTilde (z i) a) := by
      funext z
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    have hdiff_int : Integrable
        (fun z : Fin n → DataSpace d =>
          (∑ i : Fin n, ∑ a : Fin d, DG k z i a * pderiv psiTilde (z i) a) -
          (∑ i : Fin n, ∑ a : Fin d, DF z i a * pderiv psiTilde (z i) a)) ν :=
      (hDG_sum_int k).sub hDF_sum_int
    have hpoint : ∀ z : Fin n → DataSpace d,
        ‖(∑ i : Fin n, ∑ a : Fin d, DG k z i a * pderiv psiTilde (z i) a) -
            (∑ i : Fin n, ∑ a : Fin d, DF z i a * pderiv psiTilde (z i) a)‖ ≤
          eps k * (∑ i : Fin n, ∑ a : Fin d, TP i a z) := by
      intro z
      rw [Real.norm_eq_abs]
      have hsum_sub : (∑ i : Fin n, ∑ a : Fin d, DG k z i a * pderiv psiTilde (z i) a) -
            (∑ i : Fin n, ∑ a : Fin d, DF z i a * pderiv psiTilde (z i) a) =
          ∑ i : Fin n, ∑ a : Fin d,
            (DG k z i a - DF z i a) * pderiv psiTilde (z i) a := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        ring
      rw [hsum_sub]
      have hterm : ∀ (i : Fin n) (a : Fin d),
          |(DG k z i a - DF z i a) * pderiv psiTilde (z i) a| ≤
            eps k * TP i a z := by
        intro i a
        rw [abs_mul]
        have hd : |DG k z i a - DF z i a| ≤ eps k := by
          simpa [DG, DF] using (hderiv_diff k z i a).2.2
        by_cases hz : z ∈ K
        · have hmem : z i ∈ C i := ⟨z, hz, rfl⟩
          have hTPeq : TP i a z = |pderiv psiTilde (z i) a| := by
            simp [TP, hmem]
          rw [hTPeq]
          exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
        · have hzero : DG k z i a - DF z i a = 0 := by
            rw [hDG_zero_out k z i a hz, hDF_zero_out z i a hz]
            ring
          rw [hzero, abs_zero, zero_mul]
          exact mul_nonneg (le_of_lt (heps_pos k)) (abs_nonneg _)
      calc
        |∑ i : Fin n, ∑ a : Fin d,
            (DG k z i a - DF z i a) * pderiv psiTilde (z i) a|
            ≤ ∑ i : Fin n,
                |∑ a : Fin d,
                  (DG k z i a - DF z i a) * pderiv psiTilde (z i) a| :=
              Finset.abs_sum_le_sum_abs _ Finset.univ
        _ ≤ ∑ i : Fin n, ∑ a : Fin d,
              |(DG k z i a - DF z i a) * pderiv psiTilde (z i) a| := by
              refine Finset.sum_le_sum ?_
              intro i _
              exact Finset.abs_sum_le_sum_abs _ Finset.univ
        _ ≤ ∑ i : Fin n, ∑ a : Fin d, eps k * TP i a z := by
              refine Finset.sum_le_sum ?_
              intro i _
              refine Finset.sum_le_sum ?_
              intro a _
              exact hterm i a
        _ = eps k * (∑ i : Fin n, ∑ a : Fin d, TP i a z) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
    have hrhs_int : Integrable
        (fun z : Fin n → DataSpace d =>
          eps k * (∑ i : Fin n, ∑ a : Fin d, TP i a z)) ν := by
      simpa [mul_comm] using hTP_sum_int.mul_const (eps k)
    have hint_le :
        ∫ z : Fin n → DataSpace d,
            ‖(∑ i : Fin n, ∑ a : Fin d, DG k z i a * pderiv psiTilde (z i) a) -
              (∑ i : Fin n, ∑ a : Fin d, DF z i a * pderiv psiTilde (z i) a)‖ ∂ν ≤
          ∫ z : Fin n → DataSpace d,
            eps k * (∑ i : Fin n, ∑ a : Fin d, TP i a z) ∂ν :=
      integral_mono hdiff_int.norm hrhs_int hpoint
    have hint_rhs :
        ∫ z : Fin n → DataSpace d,
            eps k * (∑ i : Fin n, ∑ a : Fin d, TP i a z) ∂ν = eps k * CP := by
      rw [integral_const_mul]
    have hint_diff :
        AG k - AF = ∫ z : Fin n → DataSpace d,
          ((∑ i : Fin n, ∑ a : Fin d, DG k z i a * pderiv psiTilde (z i) a) -
            (∑ i : Fin n, ∑ a : Fin d, DF z i a * pderiv psiTilde (z i) a)) ∂ν := by
      dsimp [AG, AF]
      rw [integral_sub (hDG_sum_int k) hDF_sum_int]
    rw [hint_diff]
    calc
      ‖∫ z : Fin n → DataSpace d,
          ((∑ i : Fin n, ∑ a : Fin d, DG k z i a * pderiv psiTilde (z i) a) -
            (∑ i : Fin n, ∑ a : Fin d, DF z i a * pderiv psiTilde (z i) a)) ∂ν‖
          ≤ ∫ z : Fin n → DataSpace d,
              ‖(∑ i : Fin n, ∑ a : Fin d, DG k z i a * pderiv psiTilde (z i) a) -
                (∑ i : Fin n, ∑ a : Fin d, DF z i a * pderiv psiTilde (z i) a)‖ ∂ν :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ z : Fin n → DataSpace d,
            eps k * (∑ i : Fin n, ∑ a : Fin d, TP i a z) ∂ν := hint_le
      _ = eps k * CP := hint_rhs
  have hpsi_ae_all : ∀ᵐ z ∂ν, ∀ i : Fin n, psi (z i) = psiTilde (z i) := by
    have hvec : (fun z : Fin n → DataSpace d => fun i : Fin n => psi (z i)) =ᵐ[ν]
        (fun z : Fin n → DataSpace d => fun i : Fin n => psiTilde (z i)) := by
      rw [hν_def]
      exact Measure.ae_eq_pi (fun _ : Fin n => hpsi_eq)
    filter_upwards [hvec] with z hz i
    exact congrFun hz i
  let TPsi : Fin n → (Fin n → DataSpace d) → ℝ := fun i z =>
    |(C i).indicator psiTilde (z i)|
  have hTPsi_int : ∀ i : Fin n, Integrable (TPsi i) ν :=
    fun i => (hind_psi i).abs
  have hTPsi_sum_int : Integrable
      (fun z : Fin n → DataSpace d => ∑ i : Fin n, TPsi i z) ν := by
    simpa using (integrable_finset_sum Finset.univ
      (fun i (_ : i ∈ Finset.univ) => hTPsi_int i))
  let CS : ℝ := ∫ z : Fin n → DataSpace d, (∑ i : Fin n, TPsi i z) ∂ν
  let SGt : ℕ → ℝ := fun k =>
    ∫ z : Fin n → DataSpace d, G k z * (∑ i : Fin n, psiTilde (z i)) ∂ν
  let SFt : ℝ :=
    ∫ z : Fin n → DataSpace d, F z * (∑ i : Fin n, psiTilde (z i)) ∂ν
  have hSGt_sub_bound : ∀ k : ℕ, ‖SGt k - SFt‖ ≤ eps k * CS := by
    intro k
    have hdiff_int : Integrable
        (fun z : Fin n → DataSpace d =>
          G k z * (∑ i : Fin n, psiTilde (z i)) -
            F z * (∑ i : Fin n, psiTilde (z i))) ν :=
      (hG_sum_tilde_int k).sub hF_sum_tilde_int
    have hpoint : ∀ z : Fin n → DataSpace d,
        ‖G k z * (∑ i : Fin n, psiTilde (z i)) -
            F z * (∑ i : Fin n, psiTilde (z i))‖ ≤
          eps k * (∑ i : Fin n, TPsi i z) := by
      intro z
      rw [Real.norm_eq_abs]
      have hfun : G k z * (∑ i : Fin n, psiTilde (z i)) -
            F z * (∑ i : Fin n, psiTilde (z i)) =
          (G k z - F z) * (∑ i : Fin n, psiTilde (z i)) := by ring
      rw [hfun, abs_mul]
      by_cases hz : z ∈ K
      · have hsum_abs : |∑ i : Fin n, psiTilde (z i)| ≤
            ∑ i : Fin n, |psiTilde (z i)| :=
          Finset.abs_sum_le_sum_abs _ Finset.univ
        have hgd : |G k z - F z| ≤ eps k := hval k z
        calc
          |G k z - F z| * |∑ i : Fin n, psiTilde (z i)|
              ≤ |G k z - F z| * (∑ i : Fin n, |psiTilde (z i)|) :=
                mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg _)
          _ ≤ eps k * (∑ i : Fin n, |psiTilde (z i)|) :=
                mul_le_mul_of_nonneg_right hgd
                  (Finset.sum_nonneg fun i _ => abs_nonneg _)
          _ = ∑ i : Fin n, eps k * |psiTilde (z i)| := by
                rw [Finset.mul_sum]
          _ = ∑ i : Fin n, eps k * TPsi i z := by
                refine Finset.sum_congr rfl ?_
                intro i _
                have hmem : z i ∈ C i := ⟨z, hz, rfl⟩
                have hTPeq : TPsi i z = |psiTilde (z i)| := by
                  simp [TPsi, hmem]
                rw [hTPeq]
          _ = eps k * (∑ i : Fin n, TPsi i z) := by
                rw [Finset.mul_sum]
      · have hg0 : G k z = 0 := hG_zero_out k z hz
        have hf0 : F z = 0 := hF_zero_out z hz
        have hgd0 : |G k z - F z| = 0 := by
          rw [hg0, hf0]
          simp
        rw [hgd0, zero_mul]
        exact mul_nonneg (le_of_lt (heps_pos k))
          (Finset.sum_nonneg fun i _ => abs_nonneg _)
    have hrhs_int : Integrable
        (fun z : Fin n → DataSpace d => eps k * (∑ i : Fin n, TPsi i z)) ν := by
      simpa [mul_comm] using hTPsi_sum_int.mul_const (eps k)
    have hint_le :
        ∫ z : Fin n → DataSpace d,
            ‖G k z * (∑ i : Fin n, psiTilde (z i)) -
              F z * (∑ i : Fin n, psiTilde (z i))‖ ∂ν ≤
          ∫ z : Fin n → DataSpace d,
            eps k * (∑ i : Fin n, TPsi i z) ∂ν :=
      integral_mono hdiff_int.norm hrhs_int hpoint
    have hint_rhs :
        ∫ z : Fin n → DataSpace d,
            eps k * (∑ i : Fin n, TPsi i z) ∂ν = eps k * CS := by
      rw [integral_const_mul]
    have hint_diff :
        SGt k - SFt = ∫ z : Fin n → DataSpace d,
          (G k z * (∑ i : Fin n, psiTilde (z i)) -
            F z * (∑ i : Fin n, psiTilde (z i))) ∂ν := by
      dsimp [SGt, SFt]
      rw [integral_sub (hG_sum_tilde_int k) hF_sum_tilde_int]
    rw [hint_diff]
    calc
      ‖∫ z : Fin n → DataSpace d,
          (G k z * (∑ i : Fin n, psiTilde (z i)) -
            F z * (∑ i : Fin n, psiTilde (z i))) ∂ν‖
          ≤ ∫ z : Fin n → DataSpace d,
              ‖G k z * (∑ i : Fin n, psiTilde (z i)) -
                F z * (∑ i : Fin n, psiTilde (z i))‖ ∂ν :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ z : Fin n → DataSpace d,
            eps k * (∑ i : Fin n, TPsi i z) ∂ν := hint_le
      _ = eps k * CS := hint_rhs
  let SG : ℕ → ℝ := fun k =>
    ∫ z : Fin n → DataSpace d, G k z * (∑ i : Fin n, psi (z i)) ∂ν
  let SF : ℝ :=
    ∫ z : Fin n → DataSpace d, F z * (∑ i : Fin n, psi (z i)) ∂ν
  have hSG_eq_tilde : ∀ k : ℕ, SG k = SGt k := by
    intro k
    dsimp [SG, SGt]
    refine integral_congr_ae ?_
    filter_upwards [hpsi_ae_all] with z hz
    rw [show (∑ i : Fin n, psi (z i)) = ∑ i : Fin n, psiTilde (z i) from
      Finset.sum_congr rfl fun i _ => hz i]
  have hSF_eq_tilde : SF = SFt := by
    dsimp [SF, SFt]
    refine integral_congr_ae ?_
    filter_upwards [hpsi_ae_all] with z hz
    rw [show (∑ i : Fin n, psi (z i)) = ∑ i : Fin n, psiTilde (z i) from
      Finset.sum_congr rfl fun i _ => hz i]
  have hSG_sub_bound : ∀ k : ℕ, ‖SG k - SF‖ ≤ eps k * CS := by
    intro k
    rw [hSG_eq_tilde k, hSF_eq_tilde]
    exact hSGt_sub_bound k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact hDG_sum_int k
  · intro k
    exact hG_sum_int k
  · exact hDF_sum_int
  · exact hF_sum_int
  · change Tendsto (fun k : ℕ => (1 - lam) * AG k + lam * SG k) atTop
      (𝓝 ((1 - lam) * AF + lam * SF))
    let CT : ℝ := ‖(1 - lam : ℝ)‖ * CP + ‖(lam : ℝ)‖ * CS
    have hR_bound : ∀ k : ℕ,
        ‖((1 - lam) * AG k + lam * SG k) - ((1 - lam) * AF + lam * SF)‖ ≤
          eps k * CT := by
      intro k
      have hlin : ((1 - lam) * AG k + lam * SG k) - ((1 - lam) * AF + lam * SF) =
          (1 - lam) * (AG k - AF) + lam * (SG k - SF) := by ring
      rw [hlin]
      calc
        ‖(1 - lam) * (AG k - AF) + lam * (SG k - SF)‖
            ≤ ‖(1 - lam) * (AG k - AF)‖ + ‖lam * (SG k - SF)‖ := norm_add_le _ _
        _ = ‖(1 - lam : ℝ)‖ * ‖AG k - AF‖ + ‖(lam : ℝ)‖ * ‖SG k - SF‖ := by
              rw [norm_mul, norm_mul]
        _ ≤ ‖(1 - lam : ℝ)‖ * (eps k * CP) + ‖(lam : ℝ)‖ * (eps k * CS) := by
              exact add_le_add
                (mul_le_mul_of_nonneg_left (hAG_sub_bound k) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (hSG_sub_bound k) (norm_nonneg _))
        _ = eps k * CT := by
              dsimp [CT]
              ring
    have hzero : Tendsto
        (fun k : ℕ => ((1 - lam) * AG k + lam * SG k) - ((1 - lam) * AF + lam * SF))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm hR_bound ?_
      simpa using heps_tendsto.mul_const CT
    exact tendsto_sub_nhds_zero_iff.mp hzero
  /- @proof-region region.target-node.session.806f19ab9ea76201 end -/

end Statlib.Imported

