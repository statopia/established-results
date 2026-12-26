import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ExternalNodes.Node_4045f6dde9b94a2fa07f
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base

namespace PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_cd7938f839ae494199850301b3ec64a7 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (X Y : Fin n → Ω → Fin d → ℝ) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X μ) (hindY : iIndepFun Y μ)
    (k : ℕ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hMom : ∀ i : Fin n, Integrable (fun ω => lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
      lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)) μ)
    (m : ℕ) (hm : m ≤ k)
    (hmatch : ∀ α : Fin d → ℕ, 1 ≤ (∑ j : Fin d, α j) → (∑ j : Fin d, α j) ≤ m →
      (∃ c : ℝ, ∀ i : Fin n, (∫ ω, multiMono α (X i ω) ∂μ) = c) ∧
      (∃ c : ℝ, ∀ i : Fin n, (∫ ω, multiMono α (Y i ω) ∂μ) = c))
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (kell : ℕ → ℕ) (hkell : ∀ ell, m < ell → ell ≤ k → kell ell ≤ m)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (η : ℝ) (hη : 0 < η) (σ : ℝ) (hσ : 0 < σ) :
    (∫ ω, (fSmooth A p η σ (sumVec X ω) - fSmooth A p η σ (sumVec Y ω)) ∂μ) ≤
      (n : ℝ) * betaBar X Y μ p k γ / (σ ^ k * η ^ γ)
        + Delta X Y μ k (1 / σ)
        + Gamma X Y μ m k γ kell p η (1 / σ)
:= by
  /- @proof-region region.root.5470c0e09604 begin -/
  let μ₂ : Measure (Ω × Ω) := μ.prod μ
  let X₂ : Fin n → Ω × Ω → Fin d → ℝ := fun i p => X i p.1
  let Y₂ : Fin n → Ω × Ω → Fin d → ℝ := fun i p => Y i p.2
  have hprod := product_coupling_independent_pairs_00b2659f μ n d hn hd X Y hX hY hindX hindY
  have hfun : ∀ x : Fin d → ℝ,
      fSmooth A p η σ x =
        _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ x := by
    intro x
    simp only [fSmooth,
      _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun z => by
      simp only [gSmooth,
        _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG,
        distSet,
        _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist,
        strictEnlarge,
        _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge,
        lpNorm,
        _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.lpNorm,
        max_comm])
  have hfun_eq : fSmooth A p η σ =
      _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ :=
    funext hfun
  have hPaper := _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.paper_795f9eff809141f5add1d76d4aafeac7 d hd A hA p hp η σ hη hσ
  have hf_meas : Measurable (fSmooth A p η σ) := by
    rw [hfun_eq]
    exact hPaper.1.continuous.measurable
  have hf_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, |fSmooth A p η σ x| ≤ C := by
    refine ⟨1, zero_le_one, fun x => ?_⟩
    rw [hfun x]
    simpa [
      _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv,
      _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder,
      _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact,
      _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv,
      _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord,
      List.flatMap] using hPaper.2.2.1 0 x
  have hf_bdd_no : ∃ C : ℝ, ∀ x : Fin d → ℝ, |fSmooth A p η σ x| ≤ C := by
    rcases hf_bdd with ⟨C, _, hC⟩
    exact ⟨C, hC⟩
  have hprod_eq := hprod.2 (fSmooth A p η σ) hf_meas hf_bdd_no
  let pD : ℝ≥0∞ := p
  obtain ⟨Ω', m', μ', hprob', p, hp_meas, hp_map, π, hπ_meas', hπ_fix, hπ_unif', hπ_indep_p⟩ :=
    uniform_conditioned_permutations_space_e4b1e863 μ₂ n hn
  letI : MeasurableSpace Ω' := m'
  haveI : IsProbabilityMeasure μ' := hprob'
  let X₃ : Fin n → Ω' → Fin d → ℝ := fun i ω => X i (p ω).1
  let Y₃ : Fin n → Ω' → Fin d → ℝ := fun i ω => Y i (p ω).2
  have hX₃ : ∀ i, Measurable (X₃ i) := fun i => (hX i).comp (measurable_fst.comp hp_meas)
  have hY₃ : ∀ i, Measurable (Y₃ i) := fun i => (hY i).comp (measurable_snd.comp hp_meas)
  let g₂ : Fin n → Ω × Ω → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun i z => (X i z.1, Y i z.2)
  have hg₂ : ∀ i, Measurable (g₂ i) := fun i =>
    ((hX i).comp measurable_fst).prodMk ((hY i).comp measurable_snd)
  have hp_pre : ∀ B : Set (Ω × Ω), MeasurableSet B → μ' (p ⁻¹' B) = μ₂ B := by
    intro B hB
    rw [← Measure.map_apply hp_meas hB, hp_map]
  have hpair₃ : iIndepFun (fun i ω => (X₃ i ω, Y₃ i ω)) μ' := by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s t ht
    have hmeasInter : MeasurableSet (⋂ i ∈ s, g₂ i ⁻¹' t i) := by
      exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun hi => (hg₂ i) (ht i hi)))
    calc
      μ' (⋂ i ∈ s, (g₂ i ∘ p) ⁻¹' t i)
          = μ' (p ⁻¹' (⋂ i ∈ s, g₂ i ⁻¹' t i)) := by
            congr 1
            ext ω
            simp
      _ = μ₂ (⋂ i ∈ s, g₂ i ⁻¹' t i) := hp_pre _ hmeasInter
      _ = ∏ i ∈ s, μ₂ (g₂ i ⁻¹' t i) := by
            exact (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul).mp hprod.1 s ht
      _ = ∏ i ∈ s, μ' ((g₂ i ∘ p) ⁻¹' t i) := by
            refine Finset.prod_congr rfl ?_
            intro i hi
            rw [← hp_pre _ ((hg₂ i) (ht i hi))]
            rfl
  have hlpNorm2_meas : Measurable (fun x : Fin d → ℝ => lpNorm 2 x) := by
    have hEq : (fun x : Fin d → ℝ => lpNorm 2 x) =
        fun x => (∑ j : Fin d, |x j| ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) := by
      funext x
      simp [lpNorm]
    rw [hEq]
    measurability
  have hlpNorm2_nonneg : ∀ x : Fin d → ℝ, 0 ≤ lpNorm 2 x := by
    intro x
    simp only [lpNorm, if_neg (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    positivity
  have hfx_meas : ∀ i, Measurable (fun ω => lpNorm 2 (X i ω) ^ ((k : ℝ) + γ)) := by
    intro i
    have h1 : Measurable (fun ω => lpNorm 2 (X i ω)) := hlpNorm2_meas.comp (hX i)
    measurability
  have hfy_meas : ∀ i, Measurable (fun ω => lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)) := by
    intro i
    have h1 : Measurable (fun ω => lpNorm 2 (Y i ω)) := hlpNorm2_meas.comp (hY i)
    measurability
  have hfx_int : ∀ i, Integrable (fun ω => lpNorm 2 (X i ω) ^ ((k : ℝ) + γ)) μ := by
    intro i
    refine (hMom i).mono' (hfx_meas i).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro ω
    have hx0 : 0 ≤ lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) :=
      Real.rpow_nonneg (hlpNorm2_nonneg (X i ω)) _
    have hy0 : 0 ≤ lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ) :=
      Real.rpow_nonneg (hlpNorm2_nonneg (Y i ω)) _
    have hs0 : 0 ≤ lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
        lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ) := add_nonneg hx0 hy0
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact le_add_of_nonneg_right hy0
  have hfy_int : ∀ i, Integrable (fun ω => lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)) μ := by
    intro i
    refine (hMom i).mono' (hfy_meas i).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro ω
    have hx0 : 0 ≤ lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) :=
      Real.rpow_nonneg (hlpNorm2_nonneg (X i ω)) _
    have hy0 : 0 ≤ lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ) :=
      Real.rpow_nonneg (hlpNorm2_nonneg (Y i ω)) _
    have hs0 : 0 ≤ lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
        lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ) := add_nonneg hx0 hy0
    rw [Real.norm_eq_abs, abs_of_nonneg hy0]
    exact le_add_of_nonneg_left hx0
  have integrable_comp_p : ∀ {g : Ω × Ω → ℝ}, Integrable g μ₂ →
      Integrable (fun ω => g (p ω)) μ' := by
    intro g hg
    have hg' : Integrable g (Measure.map p μ') := by
      simpa [hp_map] using hg
    exact (MeasureTheory.integrable_map_measure hg'.aestronglyMeasurable hp_meas.aemeasurable).mp hg'
  have integral_comp_p : ∀ {g : Ω × Ω → ℝ}, AEStronglyMeasurable g μ₂ →
      (∫ ω, g (p ω) ∂μ') = ∫ z, g z ∂μ₂ := by
    intro g hg
    have hg' : AEStronglyMeasurable g (Measure.map p μ') := by
      simpa [hp_map] using hg
    simpa [hp_map] using (MeasureTheory.integral_map hp_meas.aemeasurable hg').symm
  have hIdx3_int : ∀ i : Fin n,
      Integrable (fun ω => lpNorm 2 (X₃ i ω) ^ ((k : ℝ) + γ)) μ' := by
    intro i
    have h2 : Integrable (fun z : Ω × Ω => lpNorm 2 (X i z.1) ^ ((k : ℝ) + γ)) μ₂ :=
      (hfx_int i).comp_fst μ
    simpa [X₃] using integrable_comp_p h2
  have hIdy3_int : ∀ i : Fin n,
      Integrable (fun ω => lpNorm 2 (Y₃ i ω) ^ ((k : ℝ) + γ)) μ' := by
    intro i
    have h2 : Integrable (fun z : Ω × Ω => lpNorm 2 (Y i z.2) ^ ((k : ℝ) + γ)) μ₂ :=
      (hfy_int i).comp_snd μ
    simpa [Y₃] using integrable_comp_p h2
  have hMom₃ : ∀ i : Fin n,
      Integrable (fun ω => lpNorm 2 (X₃ i ω) ^ ((k : ℝ) + γ) +
        lpNorm 2 (Y₃ i ω) ^ ((k : ℝ) + γ)) μ' :=
    fun i => (hIdx3_int i).add (hIdy3_int i)
  have hmono_meas_X : ∀ (α : Fin d → ℕ) (i : Fin n),
      Measurable (fun ω : Ω => multiMono α (X i ω)) := by
    intro α i
    have hfun : Measurable (fun x : Fin d → ℝ => multiMono α x) := by
      simp only [multiMono]
      measurability
    exact hfun.comp (hX i)
  have hmono_meas_Y : ∀ (α : Fin d → ℕ) (i : Fin n),
      Measurable (fun ω : Ω => multiMono α (Y i ω)) := by
    intro α i
    have hfun : Measurable (fun x : Fin d → ℝ => multiMono α x) := by
      simp only [multiMono]
      measurability
    exact hfun.comp (hY i)
  have hmap_fst : Measure.map Prod.fst μ₂ = μ := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs]
    have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Ω) := by
      ext z
      simp
    rw [hpre]
    simpa [μ₂] using Measure.prod_prod s (Set.univ : Set Ω)
  have hmap_snd : Measure.map Prod.snd μ₂ = μ := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs]
    have hpre : Prod.snd ⁻¹' s = (Set.univ : Set Ω) ×ˢ s := by
      ext z
      simp
    rw [hpre]
    simpa [μ₂] using Measure.prod_prod (Set.univ : Set Ω) s
  have hprod_fst_integral : ∀ {h : Ω → ℝ}, AEStronglyMeasurable h μ →
      (∫ z : Ω × Ω, h z.1 ∂μ₂) = ∫ ω, h ω ∂μ := by
    intro h hh
    have hh' : AEStronglyMeasurable h (Measure.map Prod.fst μ₂) := by
      simpa [hmap_fst] using hh
    rw [← hmap_fst]
    exact (MeasureTheory.integral_map measurable_fst.aemeasurable hh').symm
  have hprod_snd_integral : ∀ {h : Ω → ℝ}, AEStronglyMeasurable h μ →
      (∫ z : Ω × Ω, h z.2 ∂μ₂) = ∫ ω, h ω ∂μ := by
    intro h hh
    have hh' : AEStronglyMeasurable h (Measure.map Prod.snd μ₂) := by
      simpa [hmap_snd] using hh
    rw [← hmap_snd]
    exact (MeasureTheory.integral_map measurable_snd.aemeasurable hh').symm
  have hmatch₃ : ∀ α : Fin d → ℕ, 1 ≤ (∑ j : Fin d, α j) → (∑ j : Fin d, α j) ≤ m →
      (∃ c : ℝ, ∀ i : Fin n, (∫ ω, multiMono α (X₃ i ω) ∂μ') = c) ∧
      (∃ c : ℝ, ∀ i : Fin n, (∫ ω, multiMono α (Y₃ i ω) ∂μ') = c) := by
    intro α h1 h2
    rcases hmatch α h1 h2 with ⟨⟨cX, hcX⟩, ⟨cY, hcY⟩⟩
    refine ⟨⟨cX, fun i => ?_⟩, ⟨cY, fun i => ?_⟩⟩
    · have hm : Measurable (fun z : Ω × Ω => multiMono α (X i z.1)) :=
        (hmono_meas_X α i).comp measurable_fst
      calc
        ∫ ω, multiMono α (X₃ i ω) ∂μ'
            = ∫ ω, (fun z : Ω × Ω => multiMono α (X i z.1)) (p ω) ∂μ' := by
              rfl
        _ = ∫ z : Ω × Ω, multiMono α (X i z.1) ∂μ₂ :=
              integral_comp_p hm.aestronglyMeasurable
        _ = ∫ ω, multiMono α (X i ω) ∂μ :=
              hprod_fst_integral (hmono_meas_X α i).aestronglyMeasurable
        _ = cX := hcX i
    · have hm : Measurable (fun z : Ω × Ω => multiMono α (Y i z.2)) :=
        (hmono_meas_Y α i).comp measurable_snd
      calc
        ∫ ω, multiMono α (Y₃ i ω) ∂μ'
            = ∫ ω, (fun z : Ω × Ω => multiMono α (Y i z.2)) (p ω) ∂μ' := by
              rfl
        _ = ∫ z : Ω × Ω, multiMono α (Y i z.2) ∂μ₂ :=
              integral_comp_p hm.aestronglyMeasurable
        _ = ∫ ω, multiMono α (Y i ω) ∂μ :=
              hprod_snd_integral (hmono_meas_Y α i).aestronglyMeasurable
        _ = cY := hcY i
  let W : Fin n → Fin n → Ω' → Fin d → ℝ := fun r i ω =>
    ∑ s : Fin n,
      if s < r then X₃ (π r i ω s) ω
      else if r < s then Y₃ (π r i ω s) ω else 0
  have hπ_coord : ∀ r i s, Measurable (fun ω => (π r i ω) s) := by
    intro r i s B hB
    exact hπ_meas' r i {τ : Equiv.Perm (Fin n) | τ s ∈ B}
  have hEvalIndexX : ∀ (k : Ω' → Fin n), Measurable k →
      Measurable (fun ω => X₃ (k ω) ω) := by
    intro k hk
    classical
    have hEq : (fun ω => X₃ (k ω) ω) =
        fun ω => ∑ j : Fin n, if j = k ω then X₃ j ω else 0 := by
      funext ω
      rw [Finset.sum_eq_single (k ω)]
      · simp
      · intro j hj hkj
        simp [hkj]
      · intro h
        exact absurd (Finset.mem_univ (k ω)) h
    rw [hEq]
    refine Finset.measurable_sum Finset.univ (fun j _ => ?_)
    have hs : MeasurableSet {ω | j = k ω} := hk (measurableSet_singleton j)
    exact Measurable.ite hs (hX₃ j) measurable_const
  have hEvalIndexY : ∀ (k : Ω' → Fin n), Measurable k →
      Measurable (fun ω => Y₃ (k ω) ω) := by
    intro k hk
    classical
    have hEq : (fun ω => Y₃ (k ω) ω) =
        fun ω => ∑ j : Fin n, if j = k ω then Y₃ j ω else 0 := by
      funext ω
      rw [Finset.sum_eq_single (k ω)]
      · simp
      · intro j hj hkj
        simp [hkj]
      · intro h
        exact absurd (Finset.mem_univ (k ω)) h
    rw [hEq]
    refine Finset.measurable_sum Finset.univ (fun j _ => ?_)
    have hs : MeasurableSet {ω | j = k ω} := hk (measurableSet_singleton j)
    exact Measurable.ite hs (hY₃ j) measurable_const
  have hW_meas : ∀ r i, Measurable (W r i) := by
    intro r i
    simp only [W]
    refine Finset.measurable_sum Finset.univ (fun s _ => ?_)
    have hXp : Measurable (fun ω => X₃ ((fun ω => (π r i ω) s) ω) ω) :=
      hEvalIndexX (fun ω => (π r i ω) s) (hπ_coord r i s)
    have hYp : Measurable (fun ω => Y₃ ((fun ω => (π r i ω) s) ω) ω) :=
      hEvalIndexY (fun ω => (π r i ω) s) (hπ_coord r i s)
    by_cases h1 : s < r
    · simp [h1, hXp]
    · by_cases h2 : r < s
      · simp [h1, h2, hYp]
      · simp [h1, h2]
  let πfun : Fin n → Fin n → Ω' → Fin n → Fin n :=
    fun r i ω s => (π r i ω) s
  have hπfun_meas : ∀ r i, Measurable (πfun r i) := by
    intro r i
    rw [measurable_pi_iff]
    intro s
    exact hπ_coord r i s
  have hπ_bij : ∀ r i ω, Function.Bijective (πfun r i ω) := by
    intro r i ω
    exact (π r i ω).bijective
  have hπ_fix_fun : ∀ r i ω, πfun r i ω r = i := by
    intro r i ω
    exact hπ_fix r i ω
  have hπ_unif_fun : ∀ r i (σ : Fin n → Fin n), Function.Bijective σ → σ r = i →
      μ'.real {ω | πfun r i ω = σ} = 1 / (Nat.factorial (n - 1) : ℝ) := by
    intro r i σ hbij hfix
    let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective σ hbij
    have hset : {ω | πfun r i ω = σ} = {ω | π r i ω = ρ} := by
      ext ω
      change ((π r i ω : Fin n → Fin n) = σ) ↔ (π r i ω = ρ)
      constructor
      · intro h
        apply Equiv.ext
        intro s
        exact congrFun h s
      · intro h
        have h' := congrArg (fun e : Equiv.Perm (Fin n) => (e : Fin n → Fin n)) h
        exact h'.trans (by rfl : (ρ : Fin n → Fin n) = σ)
    rw [hset]
    have hρr : ρ r = i := hfix
    simp [Measure.real, hπ_unif' r i ρ, hρr]
  have hperm_set_measure : ∀ (r i : Fin n) (s : Set (Fin n → Fin n)) (B : Set (Ω × Ω)),
      MeasurableSet B →
      μ' {ω | (π r i ω : Fin n → Fin n) ∈ s ∧ p ω ∈ B} =
        μ' {ω | (π r i ω : Fin n → Fin n) ∈ s} * μ₂ B := by
    intro r i s B hB
    classical
    let Fs : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter (fun ρ => (ρ : Fin n → Fin n) ∈ s)
    have hunionB : {ω | (π r i ω : Fin n → Fin n) ∈ s ∧ p ω ∈ B} =
        ⋃ ρ ∈ Fs, {ω | π r i ω = ρ ∧ p ω ∈ B} := by
      ext ω
      simp [Fs]
    have hunion : {ω | (π r i ω : Fin n → Fin n) ∈ s} =
        ⋃ ρ ∈ Fs, {ω | π r i ω = ρ} := by
      ext ω
      simp [Fs]
    have hdisjB : (↑Fs : Set (Equiv.Perm (Fin n))).PairwiseDisjoint
        (fun ρ => {ω | π r i ω = ρ ∧ p ω ∈ B}) := by
      intro ρ hρ ρ' hρ' hne
      refine Set.disjoint_left.mpr ?_
      intro ω h1 h2
      exact hne (h1.1.symm.trans h2.1)
    have hdisj : (↑Fs : Set (Equiv.Perm (Fin n))).PairwiseDisjoint
        (fun ρ => {ω | π r i ω = ρ}) := by
      intro ρ hρ ρ' hρ' hne
      refine Set.disjoint_left.mpr ?_
      intro ω h1 h2
      exact hne (h1.symm.trans h2)
    have hmeasB : ∀ ρ ∈ Fs, MeasurableSet {ω | π r i ω = ρ ∧ p ω ∈ B} := by
      intro ρ hρ
      exact (hπ_meas' r i {ρ}).inter (hp_meas hB)
    have hmeas : ∀ ρ ∈ Fs, MeasurableSet {ω | π r i ω = ρ} := by
      intro ρ hρ
      exact hπ_meas' r i {ρ}
    calc
      μ' {ω | (π r i ω : Fin n → Fin n) ∈ s ∧ p ω ∈ B}
          = μ' (⋃ ρ ∈ Fs, {ω | π r i ω = ρ ∧ p ω ∈ B}) := by rw [hunionB]
      _ = ∑ ρ ∈ Fs, μ' {ω | π r i ω = ρ ∧ p ω ∈ B} :=
            MeasureTheory.measure_biUnion_finset hdisjB hmeasB
      _ = ∑ ρ ∈ Fs, μ' {ω | π r i ω = ρ} * μ₂ B := by
            refine Finset.sum_congr rfl ?_
            intro ρ hρ
            exact hπ_indep_p r i ρ B hB
      _ = (∑ ρ ∈ Fs, μ' {ω | π r i ω = ρ}) * μ₂ B := by rw [Finset.sum_mul]
      _ = μ' {ω | (π r i ω : Fin n → Fin n) ∈ s} * μ₂ B := by
            rw [hunion, MeasureTheory.measure_biUnion_finset hdisj hmeas]
  let tuple₂ : Ω × Ω → Fin n → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun z s => (X s z.1, Y s z.2)
  have htuple₂_meas : Measurable tuple₂ := by
    rw [measurable_pi_iff]
    intro s
    exact hg₂ s
  let tuple₃ : Ω' → Fin n → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun ω s => (X₃ s ω, Y₃ s ω)
  have hπ_indep_fun : ∀ r i, IndepFun (πfun r i) tuple₃ μ' := by
    intro r i
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    let B : Set (Ω × Ω) := tuple₂ ⁻¹' t
    have hB : MeasurableSet B := htuple₂_meas ht
    have htuplepre : tuple₃ ⁻¹' t = p ⁻¹' B := by
      ext ω
      rfl
    calc
      μ' ((πfun r i) ⁻¹' s ∩ tuple₃ ⁻¹' t)
          = μ' {ω | (π r i ω : Fin n → Fin n) ∈ s ∧ p ω ∈ B} := by
            rw [htuplepre]
            congr 1
      _ = μ' {ω | (π r i ω : Fin n → Fin n) ∈ s} * μ₂ B :=
            hperm_set_measure r i s B hB
      _ = μ' ((πfun r i) ⁻¹' s) * μ' (tuple₃ ⁻¹' t) := by
            rw [htuplepre, hp_pre B hB]
            rfl
  have hperm := permutation_averaging_identity_96d3465f μ' n d hn hd X₃ Y₃ hX₃ hY₃
    hpair₃ (fSmooth A pD η σ) hf_meas hf_bdd πfun hπfun_meas hπ_bij hπ_fix_fun hπ_unif_fun hπ_indep_fun
  have hWeq : ∀ r i ω, W r i ω =
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), X₃ (πfun r i ω s) ω) +
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), Y₃ (πfun r i ω s) ω) := by
    intro r i ω
    have hpoint : ∀ s : Fin n,
        (if s < r then X₃ (π r i ω s) ω else if r < s then Y₃ (π r i ω s) ω else 0) =
          (if s < r then X₃ (π r i ω s) ω else 0) +
          (if r < s then Y₃ (π r i ω s) ω else 0) := by
      intro s
      by_cases h1 : s < r
      · have h2 : ¬ r < s := not_lt.mpr (le_of_lt h1)
        simp [h1, h2]
      · by_cases h2 : r < s
        · simp [h1, h2]
        · simp [h1, h2]
    simp only [W]
    calc
      ∑ s : Fin n, (if s < r then X₃ (π r i ω s) ω
          else if r < s then Y₃ (π r i ω s) ω else 0)
          = ∑ s : Fin n, ((if s < r then X₃ (π r i ω s) ω else 0) +
              (if r < s then Y₃ (π r i ω s) ω else 0)) :=
            Finset.sum_congr rfl (fun s _ => hpoint s)
      _ = (∑ s : Fin n, if s < r then X₃ (π r i ω s) ω else 0) +
            (∑ s : Fin n, if r < s then Y₃ (π r i ω s) ω else 0) :=
            Finset.sum_add_distrib
      _ = (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), X₃ (πfun r i ω s) ω) +
            (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), Y₃ (πfun r i ω s) ω) := by
            rw [Finset.sum_filter, Finset.sum_filter]
  have hperm_eq_W : (∫ ω, (fSmooth A pD η σ (sumVec X₃ ω) -
        fSmooth A pD η σ (sumVec Y₃ ω)) ∂μ') =
      (1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n,
        ∫ ω, (fSmooth A pD η σ (W r i ω + X₃ i ω) -
          fSmooth A pD η σ (W r i ω + Y₃ i ω)) ∂μ' := by
    simpa [hWeq] using hperm.1
  have hW_indep : ∀ r i, IndepFun (W r i) (fun ω => (X₃ i ω, Y₃ i ω)) μ' := by
    intro r i
    have hWf : W r i = (fun ω =>
        (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), X₃ (πfun r i ω s) ω) +
        (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), Y₃ (πfun r i ω s) ω)) :=
      funext (hWeq r i)
    rw [hWf]
    exact hperm.2 r i
  have hsumX₂_meas : Measurable (fun z : Ω × Ω =>
      sumVec (fun i (z : Ω × Ω) => X i z.1) z) := by
    simp only [sumVec]
    refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
    exact (hX i).comp measurable_fst
  have hsumY₂_meas : Measurable (fun z : Ω × Ω =>
      sumVec (fun i (z : Ω × Ω) => Y i z.2) z) := by
    simp only [sumVec]
    refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
    exact (hY i).comp measurable_snd
  have hInt_comp : (∫ ω, (fSmooth A pD η σ (sumVec X₃ ω) -
        fSmooth A pD η σ (sumVec Y₃ ω)) ∂μ') =
      ∫ z : Ω × Ω, (fSmooth A pD η σ (sumVec (fun i (z : Ω × Ω) => X i z.1) z) -
        fSmooth A pD η σ (sumVec (fun i (z : Ω × Ω) => Y i z.2) z)) ∂μ₂ := by
    change (∫ ω, (fun z : Ω × Ω =>
      (fSmooth A pD η σ (sumVec (fun i (z : Ω × Ω) => X i z.1) z) -
        fSmooth A pD η σ (sumVec (fun i (z : Ω × Ω) => Y i z.2) z))) (p ω) ∂μ') = _
    exact integral_comp_p (((hf_meas.comp hsumX₂_meas).sub (hf_meas.comp hsumY₂_meas)).aestronglyMeasurable)
  have hIntRoot : (∫ ω, (fSmooth A pD η σ (sumVec X ω) -
        fSmooth A pD η σ (sumVec Y ω)) ∂μ) =
      ∫ ω, (fSmooth A pD η σ (sumVec X₃ ω) -
        fSmooth A pD η σ (sumVec Y₃ ω)) ∂μ' := by
    rw [← hprod_eq]
    exact hInt_comp.symm
  let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun α x =>
    (multiFact α / (Nat.factorial (∑ u : Fin d, α u) : ℝ)) *
      ∑ v : Fin (∑ u : Fin d, α u) → Fin d,
        if (∀ u : Fin d,
            (Finset.univ.filter (fun s : Fin (∑ i : Fin d, α i) => v s = u)).card = α u)
        then iteratedFDeriv ℝ (∑ u : Fin d, α u) (fSmooth A pD η σ) x
          (fun s => (Pi.single (v s) (1 : ℝ) : Fin d → ℝ))
        else 0
  classical
  choose ΘX ΘY hΘ using fun r i =>
    multiindex_taylor_remainder_bound_82e2e33f μ' d hd A hA pD hp η σ hη hσ k γ hγ0 hγ1
      (W r i) (X₃ i) (Y₃ i) (hW_meas r i) (hX₃ i) (hY₃ i) (hIdx3_int i) (hIdy3_int i)
  let RX : Fin n → Fin n → Ω' → ℝ := fun r i ω =>
    multiSum k (fun α =>
      multiMono α (X₃ i ω) / multiFact α *
        (D α (W r i ω + ΘX r i ω • X₃ i ω) - D α (W r i ω)))
  let RY : Fin n → Fin n → Ω' → ℝ := fun r i ω =>
    multiSum k (fun α =>
      multiMono α (Y₃ i ω) / multiFact α *
        (D α (W r i ω + ΘY r i ω • Y₃ i ω) - D α (W r i ω)))
  have hTX_ae : ∀ r i : Fin n, ∀ᵐ ω ∂μ',
      fSmooth A pD η σ (W r i ω + X₃ i ω) - fSmooth A pD η σ (W r i ω) =
        (∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun α =>
          multiMono α (X₃ i ω) / multiFact α * D α (W r i ω))) + RX r i ω := by
    intro r i
    have h := hΘ r i
    dsimp only [RX, RY] at h
    rcases h with ⟨_, _, _, _, _, hTX, hTY, _, _, _, _, _, _⟩
    exact hTX
  have hTY_ae : ∀ r i : Fin n, ∀ᵐ ω ∂μ',
      fSmooth A pD η σ (W r i ω + Y₃ i ω) - fSmooth A pD η σ (W r i ω) =
        (∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun α =>
          multiMono α (Y₃ i ω) / multiFact α * D α (W r i ω))) + RY r i ω := by
    intro r i
    have h := hΘ r i
    dsimp only [RX, RY] at h
    rcases h with ⟨_, _, _, _, _, _, hTY, _, _, _, _, _, _⟩
    exact hTY
  have hRX_int : ∀ r i : Fin n, Integrable (RX r i) μ' := by
    intro r i
    have h := hΘ r i
    dsimp only [RX, RY] at h
    rcases h with ⟨_, _, _, _, _, _, _, _, _, hRXint, _, _, _⟩
    exact hRXint
  have hRY_int : ∀ r i : Fin n, Integrable (RY r i) μ' := by
    intro r i
    have h := hΘ r i
    dsimp only [RX, RY] at h
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hRYint, _, _⟩
    exact hRYint
  have hRX_bound : ∀ r i : Fin n,
      |∫ ω, RX r i ω ∂μ'| ≤
        (1 / (Real.sqrt (Nat.factorial k : ℝ) * σ ^ k * η ^ γ)) *
          (∫ ω, lpNorm 2 (X₃ i ω) ^ k * lpNorm pD (X₃ i ω) ^ γ ∂μ') := by
    intro r i
    have h := hΘ r i
    dsimp only [RX, RY] at h
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hRXb, _⟩
    exact hRXb
  have hRY_bound : ∀ r i : Fin n,
      |∫ ω, RY r i ω ∂μ'| ≤
        (1 / (Real.sqrt (Nat.factorial k : ℝ) * σ ^ k * η ^ γ)) *
          (∫ ω, lpNorm 2 (Y₃ i ω) ^ k * lpNorm pD (Y₃ i ω) ^ γ ∂μ') := by
    intro r i
    have h := hΘ r i
    dsimp only [RX, RY] at h
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hRYb⟩
    exact hRYb
  have hC : ContDiff ℝ ⊤ (fSmooth A pD η σ) := by
    rw [hfun_eq]
    exact hPaper.1
  have hiter_meas : ∀ (m : ℕ) (v : Fin m → Fin d → ℝ),
      Measurable (fun x : Fin d → ℝ =>
        (iteratedFDeriv ℝ m (fSmooth A pD η σ) x) v) := by
    intro m v
    have hcontbase :
        Continuous (fun x : Fin d → ℝ =>
          iteratedFDeriv ℝ m (fSmooth A pD η σ) x) :=
      ContDiff.continuous_iteratedFDeriv (n := ⊤) (m := m) (by simp) hC
    have hcont_eval :
        Continuous (fun L : ContinuousMultilinearMap ℝ
            (fun _ : Fin m => Fin d → ℝ) ℝ => L v) :=
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (𝕜 := ℝ) (E := fun _ : Fin m => Fin d → ℝ) (F := ℝ) v).continuous
    exact (hcont_eval.comp hcontbase).measurable
  have hD_meas : ∀ α : Fin d → ℕ, Measurable (D α) := by
    intro α
    dsimp only [D]
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum Finset.univ ?_
    intro v hv
    by_cases hcond : (∀ u : Fin d,
        (Finset.univ.filter (fun s : Fin (∑ i : Fin d, α i) => v s = u)).card = α u)
    · have hfun : (fun x : Fin d → ℝ =>
          if (∀ u : Fin d,
            (Finset.univ.filter (fun s : Fin (∑ i : Fin d, α i) => v s = u)).card = α u)
          then (iteratedFDeriv ℝ (∑ u : Fin d, α u) (fSmooth A pD η σ) x)
            (fun s => Pi.single (v s) (1 : ℝ))
          else 0) =
          (fun x : Fin d → ℝ =>
            (iteratedFDeriv ℝ (∑ u : Fin d, α u) (fSmooth A pD η σ) x)
              (fun s => Pi.single (v s) (1 : ℝ))) := by
        funext x
        exact if_pos hcond
      rw [hfun]
      exact hiter_meas _ _
    · have hfun : (fun x : Fin d → ℝ =>
          if (∀ u : Fin d,
            (Finset.univ.filter (fun s : Fin (∑ i : Fin d, α i) => v s = u)).card = α u)
          then (iteratedFDeriv ℝ (∑ u : Fin d, α u) (fSmooth A pD η σ) x)
            (fun s => Pi.single (v s) (1 : ℝ))
          else 0) = (fun _ : Fin d → ℝ => (0 : ℝ)) := by
        funext x
        exact if_neg hcond
      rw [hfun]
      exact measurable_const
  have hIC_cons : ∀ (j : Fin d) (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
      _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv (j :: l) g =
        _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv l
          (fun x : Fin d → ℝ => fderiv ℝ g x (Pi.single j (1 : ℝ))) := by
    intro j l g
    rfl
  have hIC_nil : ∀ (g : (Fin d → ℝ) → ℝ),
      _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv [] g = g := by
    intro g
    rfl
  have exists_perm_of_fiber_eq : ∀ {m : ℕ} (v w : Fin m → Fin d),
      (∀ u : Fin d,
        (Finset.univ.filter (fun s : Fin m => v s = u)).card =
        (Finset.univ.filter (fun s : Fin m => w s = u)).card) →
      ∃ e : Equiv.Perm (Fin m), ∀ s : Fin m, w (e s) = v s := by
    intro m v w hfib
    let e_fib : ∀ u : Fin d, {s : Fin m // w s = u} ≃ {s : Fin m // v s = u} :=
      fun u => Fintype.equivOfCardEq (by
        have hu := hfib u
        simpa [Fintype.card_subtype] using hu.symm)
    let toSigW : Fin m ≃ Σ u : Fin d, {s : Fin m // w s = u} :=
      { toFun := fun s => ⟨w s, ⟨s, rfl⟩⟩
        invFun := fun z => z.2.1
        left_inv := fun s => rfl
        right_inv := by
          rintro ⟨u, ⟨s, hs⟩⟩
          subst hs
          rfl }
    let toSigV : Fin m ≃ Σ u : Fin d, {s : Fin m // v s = u} :=
      { toFun := fun s => ⟨v s, ⟨s, rfl⟩⟩
        invFun := fun z => z.2.1
        left_inv := fun s => rfl
        right_inv := by
          rintro ⟨u, ⟨s, hs⟩⟩
          subst hs
          rfl }
    let eSigma : (Σ u : Fin d, {s : Fin m // w s = u}) ≃
        (Σ u : Fin d, {s : Fin m // v s = u}) :=
      Equiv.sigmaCongrRight e_fib
    let eFin : Fin m ≃ Fin m := toSigV.trans (eSigma.symm.trans toSigW.symm)
    refine ⟨eFin, ?_⟩
    intro s
    have hprop : w (eFin s) = (toSigW (eFin s)).1 := (toSigW (eFin s)).2.2
    have hidx : (toSigW (eFin s)).1 = v s := by
      have h1 : toSigW (eFin s) = eSigma.symm (toSigV s) := by
        dsimp only [eFin]
        exact toSigW.apply_symm_apply _
      calc
        (toSigW (eFin s)).1 = (eSigma.symm (toSigV s)).1 := by
          exact congrArg (fun z => z.1) h1
        _ = (toSigV s).1 := rfl
        _ = v s := rfl
    exact hprop.trans hidx
  have hStep : ∀ (g : (Fin d → ℝ) → ℝ), ContDiff ℝ ⊤ g →
      ∀ (x : Fin d → ℝ) (m : ℕ) (v : Fin d → ℝ) (w : Fin m → Fin d → ℝ),
      iteratedFDeriv ℝ m
          (fun y : Fin d → ℝ => fderiv ℝ g y v) x w =
        iteratedFDeriv ℝ (m + 1) g x (Fin.snoc w v) := by
    intro g hg x m v w
    let ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ (E := Fin d → ℝ) ℝ v
    have hev : (fun y : Fin d → ℝ => fderiv ℝ g y v) =
        ⇑ev ∘ (fun y : Fin d → ℝ => fderiv ℝ g y) := by
      rfl
    rw [hev]
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left ev
      (hg.fderiv_right (m := ⊤) (by simp)).contDiffAt (i := m) (by simp)]
    simp only [ev]
    rw [iteratedFDeriv_succ_apply_right]
    simp
  let vecOf : (L : List (Fin d)) → (Fin L.length → Fin d → ℝ) :=
    fun L r => Pi.single (L.get r) (1 : ℝ)
  have hList : ∀ (L : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
      ContDiff ℝ ⊤ g → ∀ (x : Fin d → ℝ),
      _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv L g x =
        iteratedFDeriv ℝ L.length g x (vecOf L) := by
    intro L
    induction L with
    | nil =>
        intro g hg x
        simp [_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv,
          vecOf]
    | cons j rest ih =>
        intro g hg x
        change _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.iterCoordDeriv
            rest
            (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g)
            x =
          iteratedFDeriv ℝ (j :: rest).length g x (vecOf (j :: rest))
        let evj : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ (E := Fin d → ℝ) ℝ (Pi.single j (1 : ℝ))
        have hcoord : ContDiff ℝ ⊤
            (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g) := by
          unfold _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv
          exact evj.contDiff.comp (hg.fderiv_right (m := ⊤) (by simp))
        rw [ih
          (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.coordDeriv j g)
          hcoord x]
        change iteratedFDeriv ℝ rest.length
            (fun y : Fin d → ℝ => fderiv ℝ g y (Pi.single j (1 : ℝ))) x
            (vecOf rest) =
          iteratedFDeriv ℝ (rest.length + 1) g x (vecOf (j :: rest))
        rw [hStep g hg x rest.length (Pi.single j (1 : ℝ)) (vecOf rest)]
        have hperm := ContDiffAt.iteratedFDeriv_comp_perm (hg.contDiffAt (x := x))
          (vecOf (j :: rest)) (finRotate (rest.length + 1))
        have hrot :
            (vecOf (j :: rest) ∘ ⇑(finRotate (rest.length + 1))) =
              Fin.snoc (vecOf rest) (Pi.single j (1 : ℝ)) := by
          funext r
          refine Fin.lastCases ?_ ?_ r
          · simp [vecOf, finRotate_last, Fin.snoc_last]
          · intro i
            simp [vecOf, finRotate, finAddFlip, Fin.snoc_castSucc, List.get_cons_succ]
        change (iteratedFDeriv ℝ (rest.length + 1) g x)
            (vecOf (j :: rest) ∘ ⇑(finRotate (rest.length + 1))) =
          (iteratedFDeriv ℝ (rest.length + 1) g x) (vecOf (j :: rest)) at hperm
        rw [hrot] at hperm
        exact hperm
  have hLen : ∀ (n : ℕ) (β : Fin n → ℕ),
      (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β).length =
        ∑ j : Fin n, β j := by
    intro n
    induction n with
    | zero =>
        intro β
        simp [_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord]
    | succ n ih =>
        intro β
        simp [_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord,
          List.length_flatMap, List.finRange_succ, Fin.sum_univ_succ, Fin.sum_univ_def,
          Function.comp_def]
  have hCast : ∀ (m n : ℕ) (h : m = n) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
      (v : Fin m → Fin d → ℝ),
      iteratedFDeriv ℝ m g x v =
        iteratedFDeriv ℝ n g x (fun r : Fin n => v (Fin.cast h.symm r)) := by
    intro m n h g x v
    subst n
    simp
  have hBridge : ∀ (α : Fin d → ℕ) (x : Fin d → ℝ),
      (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv α
        (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A pD η σ) x) =
        iteratedFDeriv ℝ (∑ j : Fin d, α j)
          (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A pD η σ) x
          (fun r : Fin (∑ j : Fin d, α j) =>
            vecOf (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α)
              (Fin.cast (hLen d α).symm r)) := by
    intro α x
    unfold _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
    rw [hList (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α)
      (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A pD η σ)
      hPaper.1 x]
    exact hCast (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).length
      (∑ j : Fin d, α j) (hLen d α)
      (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A pD η σ) x
      (vecOf (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α))
  have hGet : ∀ (n : ℕ) (β : Fin n → ℕ) (k : ℕ)
      (hk : k < (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β).length)
      (j : Fin n),
      (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β).get
          ⟨k, hk⟩ = j ↔
        (∑ i : Fin n, if i < j then β i else 0) ≤ k ∧
        k < (∑ i : Fin n, if i ≤ j then β i else 0) := by
    intro n
    induction n with
    | zero =>
        intro β k hk j
        exact Fin.elim0 j
    | succ n ih =>
        intro β k hk j
        let β' : Fin n → ℕ := fun i => β i.succ
        let tail : List (Fin (n + 1)) :=
          List.map Fin.succ
            (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β')
        have hword :
            _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β =
              List.replicate (β 0) (0 : Fin (n + 1)) ++ tail := by
          simp [_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord,
            List.finRange_succ, tail, β', List.flatMap_map, List.map_flatMap, List.map_replicate,
            Function.comp_def]
        have hkA :
            k < (List.replicate (β 0) (0 : Fin (n + 1)) ++ tail).length := by
          simpa [hword] using hk
        rw [List.get_eq_getElem]
        simp only [hword]
        change (List.replicate (β 0) (0 : Fin (n + 1)) ++ tail)[k] = j ↔
          (∑ i : Fin (n + 1), if i < j then β i else 0) ≤ k ∧
          k < (∑ i : Fin (n + 1), if i ≤ j then β i else 0)
        by_cases hka : k < β 0
        · have hget :
              (List.replicate (β 0) (0 : Fin (n + 1)) ++ tail)[k] = (0 : Fin (n + 1)) := by
            rw [List.getElem_append_left (by simpa using hka)]
            exact List.getElem_replicate (by simpa using hka)
          rw [hget]
          refine Fin.cases ?_ ?_ j
          · simp [Fin.sum_univ_succ, hka]
          · intro j'
            constructor
            · intro heq
              exfalso
              exact Fin.succ_ne_zero j' heq.symm
            · intro hcond
              have h1 := hcond.1
              simp [Fin.sum_univ_succ, β', Fin.succ_lt_succ_iff] at h1
              omega
        · have hka_le : β 0 ≤ k := Nat.le_of_not_gt hka
          have hkTail : k - β 0 < tail.length := by
            have hlenA :
                (List.replicate (β 0) (0 : Fin (n + 1)) ++ tail).length =
                  β 0 + tail.length := by
              simp
            have hlt := hkA
            rw [hlenA] at hlt
            omega
          have hk' : k - β 0 <
              (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β').length := by
            simpa [tail] using hkTail
          have hget :
              (List.replicate (β 0) (0 : Fin (n + 1)) ++ tail)[k] =
                Fin.succ ((_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β').get
                  ⟨k - β 0, hk'⟩) := by
            rw [List.getElem_append_right (as := List.replicate (β 0) (0 : Fin (n + 1)))
              (bs := tail) (by simpa using hka_le)]
            simp only [List.length_replicate]
            change (List.map Fin.succ
              (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord β'))[k - β 0] = _
            rw [List.getElem_map]
            rfl
          rw [hget]
          refine Fin.cases ?_ ?_ j
          · simp [Fin.sum_univ_succ, hka_le]
          · intro j'
            rw [Fin.succ_inj]
            rw [ih β' (k - β 0) hk' j']
            simp [Fin.sum_univ_succ, β', Fin.succ_lt_succ_iff, Fin.succ_le_succ_iff]
            constructor
            · rintro ⟨h1, h2⟩
              constructor <;> omega
            · rintro ⟨h1, h2⟩
              constructor <;> omega
  have hD_bound : ∀ α : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, |D α x| ≤ C := by
    intro α
    let m := ∑ j : Fin d, α j
    let w : Fin m → Fin d := fun r =>
      (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).get
        ⟨r.val, by simpa [m, hLen d α] using r.isLt⟩
    have hwFib : ∀ j : Fin d,
        (Finset.univ.filter (fun r : Fin m => w r = j)).card = α j := by
      intro j
      let A := ∑ i : Fin d, if i < j then α i else 0
      let B := ∑ i : Fin d, if i ≤ j then α i else 0
      have hBle : B ≤ m := by
        dsimp [B, m]
        apply Finset.sum_le_sum
        intro i hi
        by_cases hij : i ≤ j <;> simp [hij]
      have hEq : (Finset.univ.filter (fun r : Fin m => w r = j)) =
          Finset.univ.filter (fun r : Fin m => A ≤ r.val ∧ r.val < B) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hrlen : r.val < (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).length := by
          simpa [m, hLen d α] using r.isLt
        have := hGet d α r.val hrlen j
        have hwget : w r = (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).get ⟨r.val, hrlen⟩ := rfl
        rw [hwget, this]
      rw [hEq]
      have hAB : A ≤ B := by
        dsimp [A, B]
        apply Finset.sum_le_sum
        intro i hi
        by_cases hij : i < j
        · have hle : i ≤ j := le_of_lt hij
          simp [hij, hle]
        · by_cases hle : i ≤ j <;> simp [hij, hle]
      have hcard : (Finset.univ.filter (fun r : Fin m => A ≤ r.val ∧ r.val < B)).card = B - A := by
        have hsub : Finset.range A ⊆ Finset.range B := Finset.range_subset_range.mpr hAB
        have hset : (Finset.range B \ Finset.range A).card = B - A := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
            Finset.card_range, Finset.card_range]
        rw [← hset]
        refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hr.2,
            fun hIn => (not_lt_of_ge hr.1) (Finset.mem_range.mp hIn)⟩
        · intro r₁ _ r₂ _ h
          exact Fin.ext h
        · intro k hk
          have hk' := Finset.mem_sdiff.mp hk
          have hkB := Finset.mem_range.mp hk'.1
          have hkA : A ≤ k := by
            by_contra hnot
            exact hk'.2 (Finset.mem_range.mpr (by omega))
          have hkm : k < m := lt_of_lt_of_le hkB hBle
          refine ⟨⟨k, hkm⟩, ?_, rfl⟩
          simp [hkA, hkB]
      have hBA : B - A = α j := by
        have hadd : B = A + α j := by
          have hsingle : α j = ∑ i : Fin d, if i = j then α i else 0 := by simp
          rw [hsingle]
          dsimp [A, B]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro i hi
          by_cases hij : i = j
          · subst hij; simp
          · by_cases hlt : i < j
            · have hle : i ≤ j := le_of_lt hlt
              simp [hij, hlt, hle]
            · have hnotle : ¬ i ≤ j := by
                intro hle; exact hij (le_antisymm hle (le_of_not_gt hlt))
              simp [hij, hlt, hnotle]
        omega
      rw [hcard, hBA]
    let wvec : Fin m → Fin d → ℝ := fun r => Pi.single (w r) (1 : ℝ)
    have hterm_bound : ∀ x : Fin d → ℝ, ∀ v : Fin m → Fin d,
        (∀ u : Fin d, (Finset.univ.filter (fun s : Fin m => v s = u)).card = α u) →
        |(iteratedFDeriv ℝ m (fSmooth A pD η σ) x)
          (fun s => Pi.single (v s) (1 : ℝ))| ≤
          σ ^ (-(m : ℝ)) * Real.sqrt (multiFact α) := by
      intro x v hv
      have hfib : ∀ u : Fin d,
          (Finset.univ.filter (fun s : Fin m => w s = u)).card =
          (Finset.univ.filter (fun s : Fin m => v s = u)).card := by
        intro u; rw [hwFib u, hv u]
      have hfib' : ∀ u : Fin d,
          (Finset.univ.filter (fun s : Fin m => v s = u)).card =
          (Finset.univ.filter (fun s : Fin m => w s = u)).card := by
        intro u; rw [hv u, hwFib u]
      rcases exists_perm_of_fiber_eq v w hfib' with ⟨e, he⟩
      have hperm := ContDiffAt.iteratedFDeriv_comp_perm
        (hC.contDiffAt (x := x))
        (fun s : Fin m => Pi.single (w s) (1 : ℝ)) e
      have hcomp : (fun s : Fin m => (Pi.single (w s) (1 : ℝ) : Fin d → ℝ)) ∘ e =
          fun s : Fin m => (Pi.single (v s) (1 : ℝ) : Fin d → ℝ) := by
        funext s
        rw [Function.comp_apply, ← he s]
      rw [hcomp] at hperm
      have hiterEq : (iteratedFDeriv ℝ m (fSmooth A pD η σ) x)
            (fun s => Pi.single (w s) (1 : ℝ)) =
          _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv α
            (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A pD η σ) x := by
        have hvec :
            (fun s : Fin m => (Pi.single (w s) (1 : ℝ) : Fin d → ℝ)) =
              (fun r : Fin (∑ j : Fin d, α j) =>
                vecOf (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α)
                  (Fin.cast (hLen d α).symm r)) := by
          funext s
          rfl
        rw [hvec]
        rw [hfun_eq]
        exact (hBridge α x).symm
      rw [hperm, hiterEq]
      have hb := hPaper.2.2.1 α x
      have hmord : _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder α = m := rfl
      have hmf : _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiFact α = multiFact α := rfl
      rw [hmord, hmf] at hb
      simpa [Real.rpow_neg (le_of_lt hσ), Real.rpow_natCast] using hb
    let C := (multiFact α / (Nat.factorial m : ℝ)) *
      ((Fintype.card (Fin m → Fin d) : ℝ) * (σ ^ (-(m : ℝ)) * Real.sqrt (multiFact α)))
    refine ⟨C, ?_, ?_⟩
    · dsimp [C]
      have hmfpos : 0 < multiFact α := by
        simp only [multiFact]
        exact_mod_cast (Finset.prod_pos (fun j hj => Nat.factorial_pos (α j)))
      have hfacnon : 0 ≤ (Nat.factorial m : ℝ) := Nat.cast_nonneg _
      have hpref : 0 ≤ multiFact α / (Nat.factorial m : ℝ) :=
        div_nonneg (le_of_lt hmfpos) hfacnon
      have hsnon : 0 ≤ σ ^ (-(m : ℝ)) := Real.rpow_nonneg (le_of_lt hσ) _
      have hroot : 0 ≤ Real.sqrt (multiFact α) := Real.sqrt_nonneg _
      exact mul_nonneg hpref (mul_nonneg (by positivity) (mul_nonneg hsnon hroot))
    · intro x
      dsimp [D]
      have hsum : |∑ v : Fin m → Fin d,
          if (∀ u : Fin d,
            (Finset.univ.filter (fun s : Fin m => v s = u)).card = α u)
          then (iteratedFDeriv ℝ m (fSmooth A pD η σ) x)
            (fun s => Pi.single (v s) (1 : ℝ))
          else 0| ≤
          (Fintype.card (Fin m → Fin d) : ℝ) *
            (σ ^ (-(m : ℝ)) * Real.sqrt (multiFact α)) := by
        have hsum' : |∑ v : Fin m → Fin d,
            if (∀ u : Fin d,
              (Finset.univ.filter (fun s : Fin m => v s = u)).card = α u)
            then (iteratedFDeriv ℝ m (fSmooth A pD η σ) x)
              (fun s => Pi.single (v s) (1 : ℝ))
            else 0| ≤
            (Fintype.card (Fin m → Fin d) : ℝ) *
              (σ ^ (-(m : ℝ)) * Real.sqrt (multiFact α)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc
            (∑ v : Fin m → Fin d,
                |if (∀ u : Fin d,
                  (Finset.univ.filter (fun s : Fin m => v s = u)).card = α u)
                then (iteratedFDeriv ℝ m (fSmooth A pD η σ) x)
                  (fun s => Pi.single (v s) (1 : ℝ))
                else 0|)
                ≤ ∑ _v : Fin m → Fin d,
                  (σ ^ (-(m : ℝ)) * Real.sqrt (multiFact α)) := by
                refine Finset.sum_le_sum ?_
                intro v hvmem
                by_cases hcond : (∀ u : Fin d,
                  (Finset.univ.filter (fun s : Fin m => v s = u)).card = α u)
                · rw [if_pos hcond]
                  exact hterm_bound x v hcond
                · rw [if_neg hcond, abs_zero]
                  exact mul_nonneg (Real.rpow_nonneg (le_of_lt hσ) _) (Real.sqrt_nonneg _)
            _ = (Fintype.card (Fin m → Fin d) : ℝ) *
                  (σ ^ (-(m : ℝ)) * Real.sqrt (multiFact α)) := by
                simp
        exact hsum'
      have hpref : 0 ≤ multiFact α / (Nat.factorial m : ℝ) := by
        have hmfpos : 0 < multiFact α := by
          simp only [multiFact]
          exact_mod_cast (Finset.prod_pos (fun j hj => Nat.factorial_pos (α j)))
        exact div_nonneg (le_of_lt hmfpos) (Nat.cast_nonneg _)
      calc
        |multiFact α / (Nat.factorial m : ℝ) *
            ∑ v : Fin m → Fin d,
              if (∀ u : Fin d,
                (Finset.univ.filter (fun s : Fin m => v s = u)).card = α u)
              then (iteratedFDeriv ℝ m (fSmooth A pD η σ) x)
                (fun s => Pi.single (v s) (1 : ℝ))
              else 0|
            = |multiFact α / (Nat.factorial m : ℝ)| *
                |∑ v : Fin m → Fin d,
                  if (∀ u : Fin d,
                    (Finset.univ.filter (fun s : Fin m => v s = u)).card = α u)
                  then (iteratedFDeriv ℝ m (fSmooth A pD η σ) x)
                    (fun s => Pi.single (v s) (1 : ℝ))
                  else 0| := abs_mul _ _
        _ ≤ (multiFact α / (Nat.factorial m : ℝ)) *
              ((Fintype.card (Fin m → Fin d) : ℝ) *
                (σ ^ (-(m : ℝ)) * Real.sqrt (multiFact α))) := by
              rw [abs_of_nonneg hpref]
              exact mul_le_mul_of_nonneg_left hsum hpref
  
  have hlp2_eq : ∀ x : Fin d → ℝ,
      lpNorm 2 x = Real.sqrt (∑ j : Fin d, |x j| ^ 2) := by
    intro x
    unfold lpNorm
    simp [Real.sqrt_eq_rpow]
  have hcoord_le : ∀ (x : Fin d → ℝ) (j : Fin d), |x j| ≤ lpNorm 2 x := by
    intro x j
    rw [hlp2_eq]
    have hsingle : |x j| ^ 2 ≤ ∑ k : Fin d, |x k| ^ 2 :=
      Finset.single_le_sum (fun k hk => sq_nonneg (|x k|)) (Finset.mem_univ j)
    calc
      |x j| = Real.sqrt (|x j| ^ 2) :=
        (Real.sqrt_sq (abs_nonneg (x j))).symm
      _ ≤ Real.sqrt (∑ k : Fin d, |x k| ^ 2) := Real.sqrt_le_sqrt hsingle
  have hmono_le : ∀ (α : Fin d → ℕ) (x : Fin d → ℝ),
      |multiMono α x| ≤ lpNorm 2 x ^ (∑ j : Fin d, α j) := by
    intro α x
    calc
      |multiMono α x| = ∏ j : Fin d, |x j| ^ (α j) := by
        unfold multiMono
        rw [Finset.abs_prod]
        refine Finset.prod_congr rfl ?_
        intro j hj
        exact abs_pow (x j) (α j)
      _ ≤ ∏ j : Fin d, (lpNorm 2 x) ^ (α j) := by
        apply Finset.prod_le_prod
        · intro j hj
          exact pow_nonneg (abs_nonneg (x j)) _
        · intro j hj
          exact pow_le_pow_left₀ (abs_nonneg (x j)) (hcoord_le x j) (α j)
      _ = lpNorm 2 x ^ (∑ j : Fin d, α j) := by
        rw [Finset.prod_pow_eq_pow_sum]
  have hpower_le : ∀ (m : ℕ) (y : ℝ), 0 ≤ y → m ≤ k →
      y ^ m ≤ 1 + y ^ ((k : ℝ) + γ) := by
    intro m y hy hm
    by_cases hy1 : y ≤ 1
    · have h1 : y ^ m ≤ 1 := pow_le_one₀ hy hy1
      have hr : 0 ≤ y ^ ((k : ℝ) + γ) := Real.rpow_nonneg hy _
      linarith
    · have hy1' : 1 ≤ y := le_of_lt (lt_of_not_ge hy1)
      have hmle : (m : ℝ) ≤ (k : ℝ) + γ := by
        have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
        linarith
      calc
        y ^ m = y ^ (m : ℝ) := (Real.rpow_natCast y m).symm
        _ ≤ y ^ ((k : ℝ) + γ) :=
            Real.rpow_le_rpow_of_exponent_le hy1' hmle
        _ ≤ 1 + y ^ ((k : ℝ) + γ) := by
            have hr : 0 ≤ y ^ ((k : ℝ) + γ) := Real.rpow_nonneg hy _
            linarith
  have hmultiX_int : ∀ (α : Fin d → ℕ), (∑ j : Fin d, α j) ≤ k → ∀ i : Fin n,
      Integrable (fun ω => multiMono α (X₃ i ω)) μ' := by
    intro α hα i
    have hmeas : Measurable (fun ω : Ω' => multiMono α (X₃ i ω)) :=
      (hmono_meas_X α i).comp (measurable_fst.comp hp_meas)
    have hdom : Integrable (fun ω : Ω' =>
        1 + lpNorm 2 (X₃ i ω) ^ ((k : ℝ) + γ)) μ' :=
      (integrable_const (1 : ℝ)).add (hIdx3_int i)
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact le_trans (hmono_le α (X₃ i ω))
      (hpower_le (∑ j : Fin d, α j) (lpNorm 2 (X₃ i ω))
        (hlpNorm2_nonneg _) hα)
  have hmultiY_int : ∀ (α : Fin d → ℕ), (∑ j : Fin d, α j) ≤ k → ∀ i : Fin n,
      Integrable (fun ω => multiMono α (Y₃ i ω)) μ' := by
    intro α hα i
    have hmeas : Measurable (fun ω : Ω' => multiMono α (Y₃ i ω)) :=
      (hmono_meas_Y α i).comp (measurable_snd.comp hp_meas)
    have hdom : Integrable (fun ω : Ω' =>
        1 + lpNorm 2 (Y₃ i ω) ^ ((k : ℝ) + γ)) μ' :=
      (integrable_const (1 : ℝ)).add (hIdy3_int i)
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact le_trans (hmono_le α (Y₃ i ω))
      (hpower_le (∑ j : Fin d, α j) (lpNorm 2 (Y₃ i ω))
        (hlpNorm2_nonneg _) hα)
  let PX : Fin n → Fin n → Ω' → ℝ := fun r i ω =>
    ∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun α =>
      multiMono α (X₃ i ω) / multiFact α * D α (W r i ω))
  let PY : Fin n → Fin n → Ω' → ℝ := fun r i ω =>
    ∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun α =>
      multiMono α (Y₃ i ω) / multiFact α * D α (W r i ω))
  have hmul_bdd : ∀ {f g : Ω' → ℝ}, Integrable f μ' → AEStronglyMeasurable g μ' →
      ∀ {C : ℝ}, 0 ≤ C → (∀ ω, |g ω| ≤ C) →
      Integrable (fun ω => f ω * g ω) μ' := by
    intro f g hf hg C hC0 hgC
    refine (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hg) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    have hfω : 0 ≤ |f ω| := abs_nonneg _
    calc
      |f ω| * |g ω| ≤ |f ω| * C := mul_le_mul_of_nonneg_left (hgC ω) hfω
      _ = C * |f ω| := mul_comm _ _
  have hTermX_int : ∀ (r i : Fin n) (β : Fin d → ℕ), (∑ j : Fin d, β j) ≤ k →
      Integrable (fun ω => multiMono β (X₃ i ω) / multiFact β * D β (W r i ω)) μ' := by
    intro r i β hβ
    rcases hD_bound β with ⟨C, hC0, hC⟩
    have hmfpos : 0 < multiFact β := by
      simp only [multiFact]
      refine Finset.prod_pos ?_
      intro j hj
      exact_mod_cast Nat.factorial_pos (β j)
    have hC'0 : 0 ≤ C / multiFact β := div_nonneg hC0 (le_of_lt hmfpos)
    have hg_meas : AEStronglyMeasurable (fun ω => D β (W r i ω) / multiFact β) μ' :=
      (((hD_meas β).comp (hW_meas r i)).div_const _).aestronglyMeasurable
    have hg_bound : ∀ ω, |D β (W r i ω) / multiFact β| ≤ C / multiFact β := by
      intro ω
      rw [abs_div, abs_of_pos hmfpos]
      exact div_le_div_of_nonneg_right (hC (W r i ω)) (le_of_lt hmfpos)
    have hprod := hmul_bdd (hmultiX_int β hβ i) hg_meas hC'0 hg_bound
    convert hprod using 1
    ext ω
    ring
  have hTermY_int : ∀ (r i : Fin n) (β : Fin d → ℕ), (∑ j : Fin d, β j) ≤ k →
      Integrable (fun ω => multiMono β (Y₃ i ω) / multiFact β * D β (W r i ω)) μ' := by
    intro r i β hβ
    rcases hD_bound β with ⟨C, hC0, hC⟩
    have hmfpos : 0 < multiFact β := by
      simp only [multiFact]
      refine Finset.prod_pos ?_
      intro j hj
      exact_mod_cast Nat.factorial_pos (β j)
    have hC'0 : 0 ≤ C / multiFact β := div_nonneg hC0 (le_of_lt hmfpos)
    have hg_meas : AEStronglyMeasurable (fun ω => D β (W r i ω) / multiFact β) μ' :=
      (((hD_meas β).comp (hW_meas r i)).div_const _).aestronglyMeasurable
    have hg_bound : ∀ ω, |D β (W r i ω) / multiFact β| ≤ C / multiFact β := by
      intro ω
      rw [abs_div, abs_of_pos hmfpos]
      exact div_le_div_of_nonneg_right (hC (W r i ω)) (le_of_lt hmfpos)
    have hprod := hmul_bdd (hmultiY_int β hβ i) hg_meas hC'0 hg_bound
    convert hprod using 1
    ext ω
    ring
  have hPX_int : ∀ r i : Fin n, Integrable (PX r i) μ' := by
    intro r i
    simp only [PX]
    refine MeasureTheory.integrable_finset_sum (Finset.Icc 1 k) ?_
    intro ell hell
    simp only [multiSum]
    refine MeasureTheory.integrable_finset_sum Finset.univ ?_
    intro α hαmem
    by_cases hα : (∑ j : Fin d, (α j : ℕ)) = ell
    · simp only [hα, if_true]
      have hellk : ell ≤ k := (Finset.mem_Icc.mp hell).2
      have hβ : (∑ j : Fin d, ((α j : ℕ) : ℕ)) ≤ k := by
        simpa [hα] using hellk
      simpa using hTermX_int r i (fun j => (α j : ℕ)) hβ
    · simp [hα]
  have hPY_int : ∀ r i : Fin n, Integrable (PY r i) μ' := by
    intro r i
    simp only [PY]
    refine MeasureTheory.integrable_finset_sum (Finset.Icc 1 k) ?_
    intro ell hell
    simp only [multiSum]
    refine MeasureTheory.integrable_finset_sum Finset.univ ?_
    intro α hαmem
    by_cases hα : (∑ j : Fin d, (α j : ℕ)) = ell
    · simp only [hα, if_true]
      have hellk : ell ≤ k := (Finset.mem_Icc.mp hell).2
      have hβ : (∑ j : Fin d, ((α j : ℕ) : ℕ)) ≤ k := by
        simpa [hα] using hellk
      simpa using hTermY_int r i (fun j => (α j : ℕ)) hβ
    · simp [hα]
  have hIntMultiX₃ : ∀ (β : Fin d → ℕ) (i : Fin n),
      (∫ ω, multiMono β (X₃ i ω) ∂μ') = ∫ ω, multiMono β (X i ω) ∂μ := by
    intro β i
    have hm : Measurable (fun z : Ω × Ω => multiMono β (X i z.1)) :=
      (hmono_meas_X β i).comp measurable_fst
    calc
      ∫ ω, multiMono β (X₃ i ω) ∂μ'
          = ∫ ω, (fun z : Ω × Ω => multiMono β (X i z.1)) (p ω) ∂μ' := by
            rfl
      _ = ∫ z : Ω × Ω, multiMono β (X i z.1) ∂μ₂ :=
            integral_comp_p hm.aestronglyMeasurable
      _ = ∫ ω, multiMono β (X i ω) ∂μ :=
            hprod_fst_integral (hmono_meas_X β i).aestronglyMeasurable
  have hIntMultiY₃ : ∀ (β : Fin d → ℕ) (i : Fin n),
      (∫ ω, multiMono β (Y₃ i ω) ∂μ') = ∫ ω, multiMono β (Y i ω) ∂μ := by
    intro β i
    have hm : Measurable (fun z : Ω × Ω => multiMono β (Y i z.2)) :=
      (hmono_meas_Y β i).comp measurable_snd
    calc
      ∫ ω, multiMono β (Y₃ i ω) ∂μ'
          = ∫ ω, (fun z : Ω × Ω => multiMono β (Y i z.2)) (p ω) ∂μ' := by
            rfl
      _ = ∫ z : Ω × Ω, multiMono β (Y i z.2) ∂μ₂ :=
            integral_comp_p hm.aestronglyMeasurable
      _ = ∫ ω, multiMono β (Y i ω) ∂μ :=
            hprod_snd_integral (hmono_meas_Y β i).aestronglyMeasurable
  have hW_indep_X : ∀ r i, IndepFun (W r i) (X₃ i) μ' := by
    intro r i
    have hc := (hW_indep r i).comp measurable_id measurable_fst
    simpa [Function.comp] using hc
  have hW_indep_Y : ∀ r i, IndepFun (W r i) (Y₃ i) μ' := by
    intro r i
    have hc := (hW_indep r i).comp measurable_id measurable_snd
    simpa [Function.comp] using hc
  have hmono_fun_meas : ∀ β : Fin d → ℕ,
      Measurable (fun x : Fin d → ℝ => multiMono β x) := by
    intro β
    unfold multiMono
    refine Finset.measurable_prod Finset.univ (fun j _ => ?_)
    exact (measurable_pi_apply j).pow_const (β j)
  have hTermFactorX : ∀ (r i : Fin n) (β : Fin d → ℕ),
      (∫ ω, multiMono β (X₃ i ω) / multiFact β * D β (W r i ω) ∂μ') =
        ((∫ ω, multiMono β (X₃ i ω) ∂μ') / multiFact β) *
          (∫ ω, D β (W r i ω) ∂μ') := by
    intro r i β
    let f : (Fin d → ℝ) → ℝ := fun x => D β x
    let g : (Fin d → ℝ) → ℝ := fun x => multiMono β x / multiFact β
    have hf_ae : AEStronglyMeasurable f (Measure.map (W r i) μ') :=
      (hD_meas β).aestronglyMeasurable
    have hg_ae : AEStronglyMeasurable g (Measure.map (X₃ i) μ') :=
      ((hmono_fun_meas β).div_const _).aestronglyMeasurable
    have hind := (hW_indep_X r i).integral_fun_comp_mul_comp
      (hW_meas r i).aemeasurable (hX₃ i).aemeasurable hf_ae hg_ae
    calc
      ∫ ω, multiMono β (X₃ i ω) / multiFact β * D β (W r i ω) ∂μ'
          = ∫ ω, D β (W r i ω) * (multiMono β (X₃ i ω) / multiFact β) ∂μ' := by
            apply integral_congr_ae
            filter_upwards with ω
            ring
      _ = (∫ ω, D β (W r i ω) ∂μ') *
            (∫ ω, multiMono β (X₃ i ω) / multiFact β ∂μ') := hind
      _ = (∫ ω, D β (W r i ω) ∂μ') *
            ((1 / multiFact β) * ∫ ω, multiMono β (X₃ i ω) ∂μ') := by
            congr 1
            have hfun : (fun ω => multiMono β (X₃ i ω) / multiFact β) =
                fun ω => (1 / multiFact β) * multiMono β (X₃ i ω) := by
              ext ω
              ring
            rw [hfun, MeasureTheory.integral_const_mul]
      _ = ((∫ ω, multiMono β (X₃ i ω) ∂μ') / multiFact β) *
            (∫ ω, D β (W r i ω) ∂μ') := by
            ring
  have hTermFactorY : ∀ (r i : Fin n) (β : Fin d → ℕ),
      (∫ ω, multiMono β (Y₃ i ω) / multiFact β * D β (W r i ω) ∂μ') =
        ((∫ ω, multiMono β (Y₃ i ω) ∂μ') / multiFact β) *
          (∫ ω, D β (W r i ω) ∂μ') := by
    intro r i β
    let f : (Fin d → ℝ) → ℝ := fun x => D β x
    let g : (Fin d → ℝ) → ℝ := fun x => multiMono β x / multiFact β
    have hf_ae : AEStronglyMeasurable f (Measure.map (W r i) μ') :=
      (hD_meas β).aestronglyMeasurable
    have hg_ae : AEStronglyMeasurable g (Measure.map (Y₃ i) μ') :=
      ((hmono_fun_meas β).div_const _).aestronglyMeasurable
    have hind := (hW_indep_Y r i).integral_fun_comp_mul_comp
      (hW_meas r i).aemeasurable (hY₃ i).aemeasurable hf_ae hg_ae
    calc
      ∫ ω, multiMono β (Y₃ i ω) / multiFact β * D β (W r i ω) ∂μ'
          = ∫ ω, D β (W r i ω) * (multiMono β (Y₃ i ω) / multiFact β) ∂μ' := by
            apply integral_congr_ae
            filter_upwards with ω
            ring
      _ = (∫ ω, D β (W r i ω) ∂μ') *
            (∫ ω, multiMono β (Y₃ i ω) / multiFact β ∂μ') := hind
      _ = (∫ ω, D β (W r i ω) ∂μ') *
            ((1 / multiFact β) * ∫ ω, multiMono β (Y₃ i ω) ∂μ') := by
            congr 1
            have hfun : (fun ω => multiMono β (Y₃ i ω) / multiFact β) =
                fun ω => (1 / multiFact β) * multiMono β (Y₃ i ω) := by
              ext ω
              ring
            rw [hfun, MeasureTheory.integral_const_mul]
      _ = ((∫ ω, multiMono β (Y₃ i ω) ∂μ') / multiFact β) *
            (∫ ω, D β (W r i ω) ∂μ') := by
            ring
  have hmSumIntX : ∀ (ell : ℕ), ell ≤ k → ∀ (r i : Fin n),
      Integrable (fun ω => multiSum ell (fun α =>
        multiMono α (X₃ i ω) / multiFact α * D α (W r i ω))) μ' := by
    intro ell hell r i
    simp only [multiSum]
    refine MeasureTheory.integrable_finset_sum Finset.univ ?_
    intro α hαmem
    by_cases hα : (∑ j : Fin d, (α j : ℕ)) = ell
    · simp only [hα, if_true]
      have hβ : (∑ j : Fin d, ((α j : ℕ) : ℕ)) ≤ k := by
        simpa [hα] using hell
      simpa using hTermX_int r i (fun j => (α j : ℕ)) hβ
    · simp [hα]
  have hmSumIntY : ∀ (ell : ℕ), ell ≤ k → ∀ (r i : Fin n),
      Integrable (fun ω => multiSum ell (fun α =>
        multiMono α (Y₃ i ω) / multiFact α * D α (W r i ω))) μ' := by
    intro ell hell r i
    simp only [multiSum]
    refine MeasureTheory.integrable_finset_sum Finset.univ ?_
    intro α hαmem
    by_cases hα : (∑ j : Fin d, (α j : ℕ)) = ell
    · simp only [hα, if_true]
      have hβ : (∑ j : Fin d, ((α j : ℕ) : ℕ)) ≤ k := by
        simpa [hα] using hell
      simpa using hTermY_int r i (fun j => (α j : ℕ)) hβ
    · simp [hα]
  have hIntPX : ∀ r i : Fin n,
      (∫ ω, PX r i ω ∂μ') =
        ∑ ell ∈ Finset.Icc 1 k,
          ∑ α : Fin d → Fin (ell + 1),
            if (∑ j : Fin d, (α j : ℕ)) = ell then
              ((∫ ω, multiMono (fun j => (α j : ℕ)) (X₃ i ω) ∂μ') /
                  multiFact (fun j => (α j : ℕ))) *
                (∫ ω, D (fun j => (α j : ℕ)) (W r i ω) ∂μ')
            else 0 := by
    intro r i
    simp only [PX]
    rw [MeasureTheory.integral_finset_sum]
    · refine Finset.sum_congr rfl ?_
      intro ell hell
      have hellk : ell ≤ k := (Finset.mem_Icc.mp hell).2
      simp only [multiSum]
      rw [MeasureTheory.integral_finset_sum]
      · refine Finset.sum_congr rfl ?_
        intro α hαmem
        by_cases hα : (∑ j : Fin d, (α j : ℕ)) = ell
        · simp only [hα, if_true]
          exact hTermFactorX r i (fun j => (α j : ℕ))
        · simp [hα]
      · intro α hαmem
        by_cases hα : (∑ j : Fin d, (α j : ℕ)) = ell
        · simp only [hα, if_true]
          have hβ : (∑ j : Fin d, ((α j : ℕ) : ℕ)) ≤ k := by
            simpa [hα] using hellk
          simpa using hTermX_int r i (fun j => (α j : ℕ)) hβ
        · simp [hα]
    · intro ell hell
      exact hmSumIntX ell (Finset.mem_Icc.mp hell).2 r i
  have hIntPY : ∀ r i : Fin n,
      (∫ ω, PY r i ω ∂μ') =
        ∑ ell ∈ Finset.Icc 1 k,
          ∑ α : Fin d → Fin (ell + 1),
            if (∑ j : Fin d, (α j : ℕ)) = ell then
              ((∫ ω, multiMono (fun j => (α j : ℕ)) (Y₃ i ω) ∂μ') /
                  multiFact (fun j => (α j : ℕ))) *
                (∫ ω, D (fun j => (α j : ℕ)) (W r i ω) ∂μ')
            else 0 := by
    intro r i
    simp only [PY]
    rw [MeasureTheory.integral_finset_sum]
    · refine Finset.sum_congr rfl ?_
      intro ell hell
      have hellk : ell ≤ k := (Finset.mem_Icc.mp hell).2
      simp only [multiSum]
      rw [MeasureTheory.integral_finset_sum]
      · refine Finset.sum_congr rfl ?_
        intro α hαmem
        by_cases hα : (∑ j : Fin d, (α j : ℕ)) = ell
        · simp only [hα, if_true]
          exact hTermFactorY r i (fun j => (α j : ℕ))
        · simp [hα]
      · intro α hαmem
        by_cases hα : (∑ j : Fin d, (α j : ℕ)) = ell
        · simp only [hα, if_true]
          have hβ : (∑ j : Fin d, ((α j : ℕ) : ℕ)) ≤ k := by
            simpa [hα] using hellk
          simpa using hTermY_int r i (fun j => (α j : ℕ)) hβ
        · simp [hα]
    · intro ell hell
      exact hmSumIntY ell (Finset.mem_Icc.mp hell).2 r i
  have hIntPXminusPY : ∀ r i : Fin n,
      (∫ ω, PX r i ω ∂μ') - (∫ ω, PY r i ω ∂μ') =
        ∑ ell ∈ Finset.Icc 1 k,
          ∑ α : Fin d → Fin (ell + 1),
            if (∑ j : Fin d, (α j : ℕ)) = ell then
              (deltaI X Y μ (fun j => (α j : ℕ)) i /
                  multiFact (fun j => (α j : ℕ))) *
                (∫ ω, D (fun j => (α j : ℕ)) (W r i ω) ∂μ')
            else 0 := by
    intro r i
    rw [hIntPX r i, hIntPY r i, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro ell hell
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro α hαmem
    by_cases hα : (∑ j : Fin d, (α j : ℕ)) = ell
    · simp only [hα, if_true]
      rw [hIntMultiX₃, hIntMultiY₃]
      simp only [deltaI]
      ring
    · simp [hα]
  let Aset : Set (Fin d → ℝ) := A
  let G : Fin n → Fin n → (Fin d → ℕ) → ℝ := fun r i β =>
    ∫ ω, D β (W r i ω) ∂μ'
  let A : ℝ := (1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n,
    ∑ ell ∈ Finset.Icc 1 k,
      multiSum ell (fun α =>
        deltaBar X Y μ α / multiFact α * G r i α)
  let B : ℝ := (1 / (n : ℝ) ^ 2) *
    ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      ∑ ell ∈ Finset.Icc 1 k,
        multiSum ell (fun α =>
          deltaI X Y μ α i / multiFact α * (G r i α - G r j α))
  have hsum_split : ∀ (r : Fin n) (β : Fin d → ℕ),
      (∑ i : Fin n, deltaI X Y μ β i * G r i β) =
        (∑ i : Fin n, deltaBar X Y μ β * G r i β) +
          (1 / (n : ℝ)) *
            (∑ i : Fin n, ∑ j : Fin n,
              deltaI X Y μ β i * (G r i β - G r j β)) := by
    intro r β
    let δ : Fin n → ℝ := fun i => deltaI X Y μ β i
    let g : Fin n → ℝ := fun i => G r i β
    have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have h1 : (∑ i : Fin n, ∑ j : Fin n, δ i * g i) =
        (n : ℝ) * (∑ i : Fin n, δ i * g i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_const, nsmul_eq_mul]
      simp [Finset.card_univ]
    have h2 : (∑ i : Fin n, ∑ j : Fin n, δ i * g j) =
        (∑ i : Fin n, δ i) * (∑ j : Fin n, g j) := by
      rw [Finset.sum_mul_sum]
    have hT : (∑ i : Fin n, ∑ j : Fin n, δ i * (g i - g j)) =
        (n : ℝ) * (∑ i : Fin n, δ i * g i) -
          (∑ i : Fin n, δ i) * (∑ j : Fin n, g j) := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, δ i * (g i - g j))
            = ∑ i : Fin n, ∑ j : Fin n, (δ i * g i - δ i * g j) := by
                apply Finset.sum_congr rfl
                intro i hi
                apply Finset.sum_congr rfl
                intro j hj
                ring
        _ = (∑ i : Fin n, ∑ j : Fin n, δ i * g i) -
              (∑ i : Fin n, ∑ j : Fin n, δ i * g j) := by
                simp only [Finset.sum_sub_distrib]
        _ = (n : ℝ) * (∑ i : Fin n, δ i * g i) -
              (∑ i : Fin n, δ i) * (∑ j : Fin n, g j) := by
                rw [h1, h2]
    calc
      ∑ i : Fin n, deltaI X Y μ β i * G r i β
          = ∑ i : Fin n, δ i * g i := rfl
      _ = ((∑ i : Fin n, δ i) / (n : ℝ)) * (∑ i : Fin n, g i) +
            (1 / (n : ℝ)) *
              ((n : ℝ) * (∑ i : Fin n, δ i * g i) -
                (∑ i : Fin n, δ i) * (∑ j : Fin n, g j)) := by
            field_simp [hnne]
            ring
      _ = (∑ i : Fin n, (∑ i : Fin n, δ i) / (n : ℝ) * g i) +
            (1 / (n : ℝ)) *
              (∑ i : Fin n, ∑ j : Fin n, δ i * (g i - g j)) := by
            rw [hT]
            simp only [Finset.mul_sum]
      _ = (∑ i : Fin n, deltaBar X Y μ β * G r i β) +
            (1 / (n : ℝ)) *
              (∑ i : Fin n, ∑ j : Fin n,
                deltaI X Y μ β i * (G r i β - G r j β)) := by
            simp only [deltaBar, δ, g]
  have hInnerRewrite : ∀ r i : Fin n,
      (∫ ω, PX r i ω ∂μ') - (∫ ω, PY r i ω ∂μ') =
        ∑ ell ∈ Finset.Icc 1 k,
          multiSum ell (fun β =>
            deltaI X Y μ β i / multiFact β * G r i β) := by
    intro r i
    rw [hIntPXminusPY r i]
    refine Finset.sum_congr rfl ?_
    intro ell hell
    unfold multiSum
    refine Finset.sum_congr rfl ?_
    intro α hαmem
    by_cases hα : (∑ j : Fin d, (α j : ℕ)) = ell <;> simp [hα, G]
  let M : ℝ := (1 / (n : ℝ)) *
    ∑ r : Fin n, ∑ i : Fin n,
      ((∫ ω, PX r i ω ∂μ') - (∫ ω, PY r i ω ∂μ'))
  have hSwap1 :
      (∑ r : Fin n, ∑ i : Fin n,
        ∑ ell ∈ Finset.Icc 1 k,
          multiSum ell (fun β =>
            deltaI X Y μ β i / multiFact β * G r i β)) =
      (∑ r : Fin n, ∑ ell ∈ Finset.Icc 1 k, ∑ i : Fin n,
          multiSum ell (fun β =>
            deltaI X Y μ β i / multiFact β * G r i β)) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact Finset.sum_comm
  have hSwap2 : ∀ (r : Fin n) (ell : ℕ),
      (∑ i : Fin n,
        multiSum ell (fun β =>
          deltaI X Y μ β i / multiFact β * G r i β)) =
      (∑ α : Fin d → Fin (ell + 1),
        if (∑ j : Fin d, (α j : ℕ)) = ell then
          (1 / multiFact (fun j => (α j : ℕ))) *
            (∑ i : Fin n,
              deltaI X Y μ (fun j => (α j : ℕ)) i *
                G r i (fun j => (α j : ℕ)))
        else 0) := by
    intro r ell
    unfold multiSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro α hαmem
    by_cases hα : (∑ j : Fin d, (α j : ℕ)) = ell
    · simp only [hα, if_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      ring
    · simp [hα]
  have hEq4 : ∀ (r : Fin n) (ell : ℕ),
      (∑ α : Fin d → Fin (ell + 1),
        if (∑ j : Fin d, (α j : ℕ)) = ell then
          (1 / multiFact (fun j => (α j : ℕ))) *
            (∑ i : Fin n,
              deltaI X Y μ (fun j => (α j : ℕ)) i *
                G r i (fun j => (α j : ℕ)))
        else 0) =
      (∑ α : Fin d → Fin (ell + 1),
        if (∑ j : Fin d, (α j : ℕ)) = ell then
          (∑ i : Fin n,
            deltaBar X Y μ (fun j => (α j : ℕ)) /
                multiFact (fun j => (α j : ℕ)) *
              G r i (fun j => (α j : ℕ)))
        else 0) +
      (1 / (n : ℝ)) *
      (∑ α : Fin d → Fin (ell + 1),
        if (∑ j : Fin d, (α j : ℕ)) = ell then
          (1 / multiFact (fun j => (α j : ℕ))) *
            (∑ i : Fin n, ∑ j : Fin n,
              deltaI X Y μ (fun k => (α k : ℕ)) i *
                (G r i (fun k => (α k : ℕ)) -
                  G r j (fun k => (α k : ℕ))))
        else 0) := by
    intro r ell
    let βof : (Fin d → Fin (ell + 1)) → (Fin d → ℕ) :=
      fun α j => (α j : ℕ)
    let cond : (Fin d → Fin (ell + 1)) → Prop :=
      fun α => (∑ j : Fin d, (α j : ℕ)) = ell
    have hterm : ∀ α : Fin d → Fin (ell + 1),
        (if cond α then
          (1 / multiFact (βof α)) *
            (∑ i : Fin n, deltaI X Y μ (βof α) i * G r i (βof α))
        else 0) =
        (if cond α then
          (∑ i : Fin n,
            deltaBar X Y μ (βof α) / multiFact (βof α) * G r i (βof α))
        else 0) +
        (1 / (n : ℝ)) *
        (if cond α then
          (1 / multiFact (βof α)) *
            (∑ i : Fin n, ∑ j : Fin n,
              deltaI X Y μ (βof α) i *
                (G r i (βof α) - G r j (βof α)))
        else 0) := by
      intro α
      by_cases hc : cond α
      · simp only [hc, if_true]
        have hcol : (1 / multiFact (βof α)) *
              (∑ i : Fin n,
                deltaBar X Y μ (βof α) * G r i (βof α)) =
            ∑ i : Fin n,
              deltaBar X Y μ (βof α) / multiFact (βof α) *
                G r i (βof α) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i hi
          ring
        rw [hsum_split r (βof α), mul_add, hcol]
        ring_nf
      · simp [hc]
    calc
      (∑ α : Fin d → Fin (ell + 1),
        if cond α then
          (1 / multiFact (βof α)) *
            (∑ i : Fin n, deltaI X Y μ (βof α) i * G r i (βof α))
        else 0)
          = ∑ α : Fin d → Fin (ell + 1),
              ((if cond α then
                (∑ i : Fin n,
                  deltaBar X Y μ (βof α) / multiFact (βof α) *
                    G r i (βof α))
              else 0) +
              (1 / (n : ℝ)) *
              (if cond α then
                (1 / multiFact (βof α)) *
                  (∑ i : Fin n, ∑ j : Fin n,
                    deltaI X Y μ (βof α) i *
                      (G r i (βof α) - G r j (βof α)))
              else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro α hαmem
            exact hterm α
      _ = (∑ α : Fin d → Fin (ell + 1),
            if cond α then
              (∑ i : Fin n,
                deltaBar X Y μ (βof α) / multiFact (βof α) *
                  G r i (βof α))
            else 0) +
          (1 / (n : ℝ)) *
          (∑ α : Fin d → Fin (ell + 1),
            if cond α then
              (1 / multiFact (βof α)) *
                (∑ i : Fin n, ∑ j : Fin n,
                  deltaI X Y μ (βof α) i *
                    (G r i (βof α) - G r j (βof α)))
            else 0) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hM_A_B : M = A + B := by
    dsimp [M]
    simp_rw [hInnerRewrite]
    rw [hSwap1]
    have hmap : (∑ r : Fin n, ∑ ell ∈ Finset.Icc 1 k, ∑ i : Fin n,
          multiSum ell (fun β =>
            deltaI X Y μ β i / multiFact β * G r i β)) =
        (∑ r : Fin n, ∑ ell ∈ Finset.Icc 1 k,
          ∑ α : Fin d → Fin (ell + 1),
            if (∑ j : Fin d, (α j : ℕ)) = ell then
              (1 / multiFact (fun j => (α j : ℕ))) *
                (∑ i : Fin n,
                  deltaI X Y μ (fun j => (α j : ℕ)) i *
                    G r i (fun j => (α j : ℕ)))
            else 0) := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro ell hell
      exact hSwap2 r ell
    rw [hmap]
    have hmap2 : (∑ r : Fin n, ∑ ell ∈ Finset.Icc 1 k,
          ∑ α : Fin d → Fin (ell + 1),
            if (∑ j : Fin d, (α j : ℕ)) = ell then
              (1 / multiFact (fun j => (α j : ℕ))) *
                (∑ i : Fin n,
                  deltaI X Y μ (fun j => (α j : ℕ)) i *
                    G r i (fun j => (α j : ℕ)))
            else 0) =
        (∑ r : Fin n, ∑ ell ∈ Finset.Icc 1 k,
          ((∑ α : Fin d → Fin (ell + 1),
              if (∑ j : Fin d, (α j : ℕ)) = ell then
                (∑ i : Fin n,
                  deltaBar X Y μ (fun j => (α j : ℕ)) /
                      multiFact (fun j => (α j : ℕ)) *
                    G r i (fun j => (α j : ℕ)))
              else 0) +
            (1 / (n : ℝ)) *
            (∑ α : Fin d → Fin (ell + 1),
              if (∑ j : Fin d, (α j : ℕ)) = ell then
                (1 / multiFact (fun j => (α j : ℕ))) *
                  (∑ i : Fin n, ∑ j : Fin n,
                    deltaI X Y μ (fun k => (α k : ℕ)) i *
                      (G r i (fun k => (α k : ℕ)) -
                        G r j (fun k => (α k : ℕ))))
              else 0))) := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro ell hell
      exact hEq4 r ell
    rw [hmap2]
    have hU : ∀ (r : Fin n) (ell : ℕ),
        (∑ α : Fin d → Fin (ell + 1),
          if (∑ j : Fin d, (α j : ℕ)) = ell then
            (∑ i : Fin n,
              deltaBar X Y μ (fun j => (α j : ℕ)) /
                  multiFact (fun j => (α j : ℕ)) *
                G r i (fun j => (α j : ℕ)))
          else 0) =
        (∑ i : Fin n, multiSum ell (fun β =>
          deltaBar X Y μ β / multiFact β * G r i β)) := by
      intro r ell
      have hstep :
          (∑ α : Fin d → Fin (ell + 1),
            if (∑ j : Fin d, (α j : ℕ)) = ell then
              (∑ i : Fin n,
                deltaBar X Y μ (fun j => (α j : ℕ)) /
                    multiFact (fun j => (α j : ℕ)) *
                  G r i (fun j => (α j : ℕ)))
            else 0) =
          (∑ α : Fin d → Fin (ell + 1), ∑ i : Fin n,
            if (∑ j : Fin d, (α j : ℕ)) = ell then
              deltaBar X Y μ (fun j => (α j : ℕ)) /
                  multiFact (fun j => (α j : ℕ)) *
                G r i (fun j => (α j : ℕ))
            else 0) := by
        refine Finset.sum_congr rfl ?_
        intro α hαmem
        by_cases hc : (∑ j : Fin d, (α j : ℕ)) = ell <;> simp [hc]
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro i hi
      unfold multiSum
      refine Finset.sum_congr rfl ?_
      intro α hαmem
      by_cases hc : (∑ j : Fin d, (α j : ℕ)) = ell <;> simp [hc]
    have hV : ∀ (r : Fin n) (ell : ℕ),
        (∑ α : Fin d → Fin (ell + 1),
          if (∑ j : Fin d, (α j : ℕ)) = ell then
            (1 / multiFact (fun j => (α j : ℕ))) *
              (∑ i : Fin n, ∑ j : Fin n,
                deltaI X Y μ (fun k => (α k : ℕ)) i *
                  (G r i (fun k => (α k : ℕ)) -
                    G r j (fun k => (α k : ℕ))))
          else 0) =
        (∑ i : Fin n, ∑ j : Fin n, multiSum ell (fun β =>
          deltaI X Y μ β i / multiFact β *
            (G r i β - G r j β))) := by
      intro r ell
      have hstep1 :
          (∑ α : Fin d → Fin (ell + 1),
            if (∑ j : Fin d, (α j : ℕ)) = ell then
              (1 / multiFact (fun j => (α j : ℕ))) *
                (∑ i : Fin n, ∑ j : Fin n,
                  deltaI X Y μ (fun k => (α k : ℕ)) i *
                    (G r i (fun k => (α k : ℕ)) -
                      G r j (fun k => (α k : ℕ))))
            else 0) =
          (∑ α : Fin d → Fin (ell + 1), ∑ i : Fin n, ∑ j : Fin n,
            if (∑ k : Fin d, (α k : ℕ)) = ell then
              (1 / multiFact (fun k => (α k : ℕ))) *
                (deltaI X Y μ (fun k => (α k : ℕ)) i *
                  (G r i (fun k => (α k : ℕ)) -
                    G r j (fun k => (α k : ℕ))))
            else 0) := by
        refine Finset.sum_congr rfl ?_
        intro α hαmem
        by_cases hc : (∑ j : Fin d, (α j : ℕ)) = ell
        · simp only [hc, if_true]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
        · simp [hc]
      rw [hstep1, Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j hj
      unfold multiSum
      refine Finset.sum_congr rfl ?_
      intro α hαmem
      by_cases hc : (∑ k : Fin d, (α k : ℕ)) = ell
      · simp only [hc, if_true]
        ring
      · simp [hc]
    simp_rw [hU, hV]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hReorderD :
        (∑ r : Fin n, ∑ ell ∈ Finset.Icc 1 k, ∑ i : Fin n,
          multiSum ell (fun β =>
            deltaBar X Y μ β / multiFact β * G r i β)) =
        (∑ r : Fin n, ∑ i : Fin n, ∑ ell ∈ Finset.Icc 1 k,
          multiSum ell (fun β =>
            deltaBar X Y μ β / multiFact β * G r i β)) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact Finset.sum_comm
    have hReorderB :
        (∑ r : Fin n, ∑ ell ∈ Finset.Icc 1 k, ∑ i : Fin n, ∑ j : Fin n,
          multiSum ell (fun β =>
            deltaI X Y μ β i / multiFact β *
              (G r i β - G r j β))) =
        (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun β =>
            deltaI X Y μ β i / multiFact β *
              (G r i β - G r j β))) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    rw [hReorderD, hReorderB]
    dsimp [A, B]
    ring
  have hD_eq : ∀ (α : Fin d → ℕ) (x : Fin d → ℝ),
      D α x =
        (iteratedFDeriv ℝ (∑ j : Fin d, α j) (fSmooth Aset pD η σ) x)
          (fun r : Fin (∑ j : Fin d, α j) =>
            fun j : Fin d =>
              if (∑ i : Fin d, if i < j then α i else 0) ≤ (r : ℕ) ∧
                  (r : ℕ) < (∑ i : Fin d, if i ≤ j then α i else 0)
              then (1 : ℝ) else 0) := by
    intro α x
    let m := ∑ j : Fin d, α j
    let w : Fin m → Fin d := fun r =>
      (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).get
        ⟨r.val, by simpa [m, hLen d α] using r.isLt⟩
    have hwFib : ∀ j : Fin d,
        (Finset.univ.filter (fun r : Fin m => w r = j)).card = α j := by
      intro j
      let A := ∑ i : Fin d, if i < j then α i else 0
      let B := ∑ i : Fin d, if i ≤ j then α i else 0
      have hBle : B ≤ m := by
        dsimp [B, m]
        apply Finset.sum_le_sum
        intro i hi
        by_cases hij : i ≤ j <;> simp [hij]
      have hEq : (Finset.univ.filter (fun r : Fin m => w r = j)) =
          Finset.univ.filter (fun r : Fin m => A ≤ r.val ∧ r.val < B) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hrlen : r.val < (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).length := by
          simpa [m, hLen d α] using r.isLt
        have := hGet d α r.val hrlen j
        have hwget : w r = (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).get ⟨r.val, hrlen⟩ := rfl
        rw [hwget, this]
      rw [hEq]
      have hAB : A ≤ B := by
        dsimp [A, B]
        apply Finset.sum_le_sum
        intro i hi
        by_cases hij : i < j
        · have hle : i ≤ j := le_of_lt hij
          simp [hij, hle]
        · by_cases hle : i ≤ j <;> simp [hij, hle]
      have hcard : (Finset.univ.filter (fun r : Fin m => A ≤ r.val ∧ r.val < B)).card = B - A := by
        have hsub : Finset.range A ⊆ Finset.range B := Finset.range_subset_range.mpr hAB
        have hset : (Finset.range B \ Finset.range A).card = B - A := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
            Finset.card_range, Finset.card_range]
        rw [← hset]
        refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hr.2,
            fun hIn => (not_lt_of_ge hr.1) (Finset.mem_range.mp hIn)⟩
        · intro r₁ _ r₂ _ h
          exact Fin.ext h
        · intro k hk
          have hk' := Finset.mem_sdiff.mp hk
          have hkB := Finset.mem_range.mp hk'.1
          have hkA : A ≤ k := by
            by_contra hnot
            exact hk'.2 (Finset.mem_range.mpr (by omega))
          have hkm : k < m := lt_of_lt_of_le hkB hBle
          refine ⟨⟨k, hkm⟩, ?_, rfl⟩
          simp [hkA, hkB]
      have hBA : B - A = α j := by
        have hadd : B = A + α j := by
          have hsingle : α j = ∑ i : Fin d, if i = j then α i else 0 := by simp
          rw [hsingle]
          dsimp [A, B]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro i hi
          by_cases hij : i = j
          · subst hij; simp
          · by_cases hlt : i < j
            · have hle : i ≤ j := le_of_lt hlt
              simp [hij, hlt, hle]
            · have hnotle : ¬ i ≤ j := by
                intro hle; exact hij (le_antisymm hle (le_of_not_gt hlt))
              simp [hij, hlt, hnotle]
        omega
      rw [hcard, hBA]
    have hcard_nat : (Finset.univ.filter (fun v : Fin m → Fin d =>
        ∀ u : Fin d, (Finset.univ.filter (fun s : Fin m => v s = u)).card = α u)).card
        = Nat.multinomial Finset.univ α := by
      have hcard_general : ∀ (m₀ : ℕ) (d' : ℕ) (β : Fin d' → ℕ),
          (∑ j : Fin d', β j) = m₀ →
          (Finset.univ.filter (fun v : Fin m₀ → Fin d' =>
            ∀ u : Fin d', (Finset.univ.filter (fun s : Fin m₀ => v s = u)).card = β u)).card =
          Nat.multinomial Finset.univ β := by
        intro m₀
        induction m₀ using Nat.strong_induction_on with
        | h m₀ ih =>
          intro d' β hm
          cases m₀ with
          | zero =>
            have hβzero : ∀ u : Fin d', β u = 0 := by
              intro u
              have hle := Finset.single_le_sum
                (f := β) (fun j _ => Nat.zero_le (β j)) (Finset.mem_univ u)
              omega
            have hfilter : (Finset.univ.filter (fun v : Fin 0 → Fin d' =>
                ∀ u : Fin d', (Finset.univ.filter (fun s : Fin 0 => v s = u)).card = β u))
                = Finset.univ := by
              ext v
              simp [hβzero]
            have hprod : (∏ j : Fin d', (β j).factorial) = 1 := by
              simp [hβzero]
            have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin d')) β
            rw [hm, hprod] at hspec
            simp at hspec
            rw [hfilter, Finset.card_univ, hspec]
            simp
          | succ r =>
            by_cases hdzero : d' = 0
            · subst d'
              simp at hm
            · let S : Finset (Fin (r + 1) → Fin d') :=
                Finset.univ.filter (fun v : Fin (r + 1) → Fin d' =>
                  ∀ u : Fin d',
                    (Finset.univ.filter (fun s : Fin (r + 1) => v s = u)).card = β u)
              change S.card = Nat.multinomial Finset.univ β
              have hdec : S.card = ∑ u : Fin d',
                  ({v ∈ S | v (Fin.last r) = u} : Finset _).card := by
                exact Finset.card_eq_sum_card_fiberwise
                  (f := fun v : Fin (r + 1) → Fin d' => v (Fin.last r))
                  (s := S) (t := Finset.univ)
                  (fun v hv => by simp)
              rw [hdec]
              have hterm : ∀ u : Fin d',
                  ({v ∈ S | v (Fin.last r) = u} : Finset _).card =
                    if 0 < β u then
                      Nat.multinomial Finset.univ (Function.update β u (β u - 1))
                    else 0 := by
                intro u
                let Fu : Finset (Fin (r + 1) → Fin d') :=
                  S.filter (fun v => v (Fin.last r) = u)
                change Fu.card =
                  if 0 < β u then
                    Nat.multinomial Finset.univ (Function.update β u (β u - 1))
                  else 0
                by_cases hu : 0 < β u
                · rw [if_pos hu]
                  let β' : Fin d' → ℕ := Function.update β u (β u - 1)
                  have hβ'sum : (∑ j : Fin d', β' j) = r := by
                    dsimp [β']
                    rw [Finset.sum_update_of_mem (Finset.mem_univ u)]
                    have hset : (Finset.univ \ {u} : Finset (Fin d')) = Finset.univ.erase u := by
                      ext j; simp
                    rw [hset]
                    have herase := Finset.add_sum_erase
                      (Finset.univ : Finset (Fin d')) β (Finset.mem_univ u)
                    rw [hm] at herase
                    omega
                  let T : Finset (Fin r → Fin d') :=
                    Finset.univ.filter (fun v' : Fin r → Fin d' =>
                      ∀ w : Fin d',
                        (Finset.univ.filter (fun s : Fin r => v' s = w)).card = β' w)
                  have hbij : Fu.card = T.card := by
                    refine Finset.card_bij
                      (fun v (_ : v ∈ Fu) => (fun s : Fin r => v s.castSucc)) ?_ ?_ ?_
                    · intro v hv
                      apply Finset.mem_filter.mpr
                      refine ⟨Finset.mem_univ _, ?_⟩
                      intro w
                      have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
                      have hvlast : v (Fin.last r) = u := (Finset.mem_filter.mp hv).2
                      have hfib : ∀ w : Fin d',
                          (Finset.univ.filter (fun s : Fin (r + 1) => v s = w)).card = β w :=
                        (Finset.mem_filter.mp hvS).2
                      have hsplit :
                          (Finset.univ.filter (fun s : Fin (r + 1) => v s = w)).card =
                            (Finset.univ.filter (fun s : Fin r => v s.castSucc = w)).card +
                              (if u = w then 1 else 0) := by
                        simp only [Finset.card_filter]
                        rw [Fin.sum_univ_castSucc]
                        simp [hvlast]
                      have hfull := hfib w
                      rw [hsplit] at hfull
                      by_cases huw : u = w
                      · rw [if_pos huw] at hfull
                        subst huw
                        dsimp [β']
                        rw [Function.update_apply]
                        simp
                        omega
                      · rw [if_neg huw] at hfull
                        dsimp [β']
                        rw [Function.update_of_ne (by intro h; exact huw h.symm)]
                        omega
                    · intro v₁ hv₁ v₂ hv₂ heq
                      apply funext
                      intro s
                      have hlast1 : v₁ (Fin.last r) = u := (Finset.mem_filter.mp hv₁).2
                      have hlast2 : v₂ (Fin.last r) = u := (Finset.mem_filter.mp hv₂).2
                      refine Fin.lastCases ?_ ?_ s
                      · rw [hlast1, hlast2]
                      · intro i
                        exact congrFun heq i
                    · intro v' hv'
                      have hv'T : ∀ w : Fin d',
                          (Finset.univ.filter (fun s : Fin r => v' s = w)).card = β' w :=
                        (Finset.mem_filter.mp hv').2
                      let v : Fin (r + 1) → Fin d' := Fin.lastCases u v'
                      refine ⟨v, ?_, ?_⟩
                      · apply Finset.mem_filter.mpr
                        refine ⟨?_, ?_⟩
                        · apply Finset.mem_filter.mpr
                          refine ⟨Finset.mem_univ _, ?_⟩
                          intro w
                          have hsplit :
                              (Finset.univ.filter (fun s : Fin (r + 1) => v s = w)).card =
                                (Finset.univ.filter (fun s : Fin r => v s.castSucc = w)).card +
                                  (if u = w then 1 else 0) := by
                            simp only [Finset.card_filter]
                            rw [Fin.sum_univ_castSucc]
                            simp [v]
                          have hrestr :
                              (Finset.univ.filter (fun s : Fin r => v s.castSucc = w)).card =
                                (Finset.univ.filter (fun s : Fin r => v' s = w)).card := by
                            have hset :
                                (Finset.univ.filter (fun s : Fin r => v s.castSucc = w)) =
                                  (Finset.univ.filter (fun s : Fin r => v' s = w)) := by
                              ext s
                              simp [v, Fin.lastCases_castSucc]
                            rw [hset]
                          rw [hsplit, hrestr, hv'T w]
                          by_cases huw : u = w
                          · rw [if_pos huw]
                            subst huw
                            dsimp [β']
                            rw [Function.update_apply]
                            simp
                            omega
                          · rw [if_neg huw]
                            dsimp [β']
                            rw [Function.update_of_ne (by intro h; exact huw h.symm)]
                        · simp [v]
                      · funext s
                        simp [v]
                  have hTcard : T.card = Nat.multinomial Finset.univ β' :=
                    ih r (by omega) d' β' hβ'sum
                  exact hbij.trans hTcard
                · rw [if_neg hu]
                  have hempty : Fu = ∅ := by
                    ext v
                    simp
                    intro hv
                    have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
                    have hvlast : v (Fin.last r) = u := (Finset.mem_filter.mp hv).2
                    have hfib :
                        (Finset.univ.filter (fun s : Fin (r + 1) => v s = u)).card = β u :=
                      (Finset.mem_filter.mp hvS).2 u
                    have hmem : Fin.last r ∈
                        Finset.univ.filter (fun s : Fin (r + 1) => v s = u) := by
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvlast⟩
                    have hpos := Finset.card_pos.mpr ⟨Fin.last r, hmem⟩
                    omega
                  rw [hempty, Finset.card_empty]
              simp_rw [hterm]
              let M : Fin d' → ℕ := fun u =>
                Nat.multinomial Finset.univ (Function.update β u (β u - 1))
              change (∑ u : Fin d', if 0 < β u then M u else 0) =
                Nat.multinomial Finset.univ β
              rw [← Finset.sum_filter]
              let P : ℕ := ∏ j : Fin d', (β j).factorial
              have hsumpos :
                  (∑ u ∈ Finset.univ.filter (fun u : Fin d' => 0 < β u), β u) = r + 1 := by
                rw [Finset.sum_filter]
                calc
                  (∑ u : Fin d', if 0 < β u then β u else 0) =
                      ∑ u : Fin d', β u := by
                    apply Finset.sum_congr rfl
                    intro u hu
                    by_cases hpos : 0 < β u
                    · simp [hpos]
                    · have hzero : β u = 0 := by omega
                      simp [hpos, hzero]
                  _ = r + 1 := hm
              have hPpos : 0 < P := by
                dsimp [P]
                exact Finset.prod_pos (fun i hi => Nat.factorial_pos _)
              have hrel : ∀ u : Fin d', 0 < β u →
                  P * M u = β u * Nat.factorial r := by
                intro u hu
                let β' : Fin d' → ℕ := Function.update β u (β u - 1)
                have hβ'sum : (∑ j : Fin d', β' j) = r := by
                  dsimp [β']
                  rw [Finset.sum_update_of_mem (Finset.mem_univ u)]
                  have hset : (Finset.univ \ {u} : Finset (Fin d')) = Finset.univ.erase u := by
                    ext j; simp
                  rw [hset]
                  have herase := Finset.add_sum_erase
                    (Finset.univ : Finset (Fin d')) β (Finset.mem_univ u)
                  rw [hm] at herase
                  omega
                have hspec' := Nat.multinomial_spec (Finset.univ : Finset (Fin d')) β'
                rw [hβ'sum] at hspec'
                have hprodβ : (β u).factorial *
                    (∏ j ∈ Finset.univ.erase u, (β j).factorial) = P := by
                  dsimp [P]
                  exact Finset.mul_prod_erase (s := Finset.univ)
                    (f := fun j : Fin d' => (β j).factorial) (Finset.mem_univ u)
                have hprodβ' :
                    (∏ j : Fin d', (β' j).factorial) =
                      (β u - 1).factorial *
                        (∏ j ∈ Finset.univ.erase u, (β j).factorial) := by
                  have h := Finset.mul_prod_erase (s := Finset.univ)
                    (f := fun j : Fin d' => (β' j).factorial) (Finset.mem_univ u)
                  rw [← h]
                  dsimp only
                  have hu' : (β' u).factorial = (β u - 1).factorial := by simp [β']
                  rw [hu']
                  congr 1
                  apply Finset.prod_congr rfl
                  intro j hj
                  have hne : j ≠ u := (Finset.mem_erase.mp hj).1
                  dsimp [β']
                  rw [Function.update_of_ne hne]
                have hfactu : (β u).factorial = β u * (β u - 1).factorial := by
                  have h := Nat.factorial_succ (β u - 1)
                  have hsucc : β u - 1 + 1 = β u := by omega
                  rw [hsucc] at h
                  exact h
                have hP_eq : P = β u * (∏ j : Fin d', (β' j).factorial) := by
                  calc
                    P = (β u).factorial *
                        (∏ j ∈ Finset.univ.erase u, (β j).factorial) := hprodβ.symm
                    _ = (β u * (β u - 1).factorial) *
                        (∏ j ∈ Finset.univ.erase u, (β j).factorial) := by rw [hfactu]
                    _ = β u * ((β u - 1).factorial *
                        (∏ j ∈ Finset.univ.erase u, (β j).factorial)) := by rw [Nat.mul_assoc]
                    _ = β u * (∏ j : Fin d', (β' j).factorial) := by rw [← hprodβ']
                calc
                  P * M u = (β u * (∏ j : Fin d', (β' j).factorial)) * M u := by
                    rw [hP_eq]
                  _ = β u * ((∏ j : Fin d', (β' j).factorial) * M u) := by
                    rw [Nat.mul_assoc]
                  _ = β u * Nat.factorial r := by rw [hspec']
              have hsumeq :
                  (∑ u ∈ Finset.univ.filter (fun u : Fin d' => 0 < β u), M u) =
                    Nat.multinomial Finset.univ β := by
                have hmul :
                    P * (∑ u ∈ Finset.univ.filter (fun u : Fin d' => 0 < β u), M u) =
                      P * Nat.multinomial Finset.univ β := by
                  rw [Finset.mul_sum]
                  calc
                    (∑ u ∈ Finset.univ.filter (fun u : Fin d' => 0 < β u), P * M u) =
                        ∑ u ∈ Finset.univ.filter (fun u : Fin d' => 0 < β u),
                          β u * Nat.factorial r := by
                      apply Finset.sum_congr rfl
                      intro u hu
                      exact hrel u (Finset.mem_filter.mp hu).2
                    _ = (∑ u ∈ Finset.univ.filter (fun u : Fin d' => 0 < β u), β u) *
                        Nat.factorial r := by rw [Finset.sum_mul]
                    _ = (r + 1) * Nat.factorial r := by rw [hsumpos]
                    _ = Nat.factorial (r + 1) := (Nat.factorial_succ r).symm
                    _ = P * Nat.multinomial Finset.univ β := by
                      have hspecα := Nat.multinomial_spec
                        (Finset.univ : Finset (Fin d')) β
                      rw [hm] at hspecα
                      exact hspecα.symm
                exact Nat.mul_left_cancel hPpos hmul
              exact hsumeq
      exact hcard_general m d α rfl
    let wvec : Fin m → Fin d → ℝ := fun r => Pi.single (w r) (1 : ℝ)
    have hval : (iteratedFDeriv ℝ m (fSmooth Aset pD η σ) x) wvec =
        _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv α
          (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF Aset pD η σ) x := by
      have hvec : wvec =
          (fun r : Fin (∑ j : Fin d, α j) =>
            vecOf (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α)
              (Fin.cast (hLen d α).symm r)) := by
        funext s; rfl
      rw [hvec]
      rw [hfun_eq]
      exact (hBridge α x).symm
    have hconst : ∀ v : Fin m → Fin d,
        (∀ u : Fin d, (Finset.univ.filter (fun s : Fin m => v s = u)).card = α u) →
        (iteratedFDeriv ℝ m (fSmooth Aset pD η σ) x)
          (fun s => Pi.single (v s) (1 : ℝ)) =
        (iteratedFDeriv ℝ m (fSmooth Aset pD η σ) x) wvec := by
      intro v hv
      have hfib : ∀ u : Fin d,
          (Finset.univ.filter (fun s : Fin m => w s = u)).card =
          (Finset.univ.filter (fun s : Fin m => v s = u)).card := by
        intro u; rw [hwFib u, hv u]
      have hfib' : ∀ u : Fin d,
          (Finset.univ.filter (fun s : Fin m => v s = u)).card =
          (Finset.univ.filter (fun s : Fin m => w s = u)).card := by
        intro u; rw [hv u, hwFib u]
      rcases exists_perm_of_fiber_eq v w hfib' with ⟨e, he⟩
      have hperm := ContDiffAt.iteratedFDeriv_comp_perm
        (hC.contDiffAt (x := x))
        (fun s : Fin m => Pi.single (w s) (1 : ℝ)) e
      have hcomp : (fun s : Fin m => (Pi.single (w s) (1 : ℝ) : Fin d → ℝ)) ∘ e =
          fun s : Fin m => (Pi.single (v s) (1 : ℝ) : Fin d → ℝ) := by
        funext s
        rw [Function.comp_apply, ← he s]
      rw [hcomp] at hperm
      exact hperm
    have hsum : (∑ v : Fin m → Fin d,
        if (∀ u : Fin d, (Finset.univ.filter (fun s : Fin m => v s = u)).card = α u)
        then (iteratedFDeriv ℝ m (fSmooth Aset pD η σ) x)
          (fun s => Pi.single (v s) (1 : ℝ))
        else 0) =
        (Finset.univ.filter (fun v : Fin m → Fin d =>
          ∀ u : Fin d, (Finset.univ.filter (fun s : Fin m => v s = u)).card = α u)).card •
          ((iteratedFDeriv ℝ m (fSmooth Aset pD η σ) x) wvec) := by
      rw [← Finset.sum_filter]
      calc
        (∑ v ∈ Finset.univ.filter (fun v : Fin m → Fin d =>
            ∀ u : Fin d, (Finset.univ.filter (fun s : Fin m => v s = u)).card = α u),
            (iteratedFDeriv ℝ m (fSmooth Aset pD η σ) x)
              (fun s => Pi.single (v s) (1 : ℝ)))
            = ∑ _v ∈ Finset.univ.filter (fun v : Fin m → Fin d =>
                ∀ u : Fin d, (Finset.univ.filter (fun s : Fin m => v s = u)).card = α u),
                ((iteratedFDeriv ℝ m (fSmooth Aset pD η σ) x) wvec) := by
              refine Finset.sum_congr rfl ?_
              intro v hv
              exact hconst v (Finset.mem_filter.mp hv).2
        _ = _ := Finset.sum_const _
    have hcanon :
        (fun r : Fin (∑ j : Fin d, α j) =>
          fun j : Fin d =>
            if (∑ i : Fin d, if i < j then α i else 0) ≤ (r : ℕ) ∧
                (r : ℕ) < (∑ i : Fin d, if i ≤ j then α i else 0)
            then (1 : ℝ) else 0) = wvec := by
      funext r j
      have hrlen : r.val < (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).length := by
        simpa [m, hLen d α] using r.isLt
      have hg := hGet d α r.val hrlen j
      have hwget : w r = (_root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiWord α).get ⟨r.val, hrlen⟩ := rfl
      dsimp only [wvec]
      rw [hwget, Pi.single_apply]
      by_cases h : ((∑ i : Fin d, if i < j then α i else 0) ≤ (r : ℕ) ∧
          (r : ℕ) < (∑ i : Fin d, if i ≤ j then α i else 0))
      · have hw : w r = j := hg.mpr (by simpa using h)
        have hjw : j = w r := hw.symm
        rw [if_pos h, if_pos hjw]
      · have hjw : ¬ j = w r := by
          intro h'
          exact h (by simpa using hg.mp h'.symm)
        rw [if_neg h, if_neg hjw]
    dsimp [D]
    change (multiFact α / (Nat.factorial m : ℝ)) * _ = _
    rw [hsum, hcard_nat, hcanon, hval]
    have hmf_eq : multiFact α = ((∏ j : Fin d, (α j).factorial : ℕ) : ℝ) := by
      simp [multiFact]
    have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin d)) α
    have hspecR : multiFact α * (Nat.multinomial Finset.univ α : ℝ) =
        (Nat.factorial m : ℝ) := by
      have hsp := congrArg (fun z : ℕ => (z : ℝ)) hspec
      have hsumα : ∑ i ∈ Finset.univ, α i = m := rfl
      simpa [hmf_eq, hsumα, Nat.cast_mul] using hsp
    have hfacRpos : (Nat.factorial m : ℝ) ≠ 0 := by positivity
    rw [nsmul_eq_mul]
    rw [← mul_assoc, div_mul_eq_mul_div, hspecR, div_self hfacRpos, one_mul]
  have hintD : ∀ (r i : Fin n) (β : Fin d → ℕ),
      Integrable (fun ω : Ω' => D β (W r i ω)) μ' := by
    intro r i β
    rcases hD_bound β with ⟨C, hC0, hC⟩
    have hm : Measurable (fun ω : Ω' => D β (W r i ω)) :=
      (hD_meas β).comp (hW_meas r i)
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    exact Filter.Eventually.of_forall (fun ω => by
      simpa [Real.norm_eq_abs] using hC (W r i ω))
  let In : Fin n → Fin n → Ω' → ℝ := fun r i ω =>
    ∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun β =>
      deltaBar X Y μ β / multiFact β * D β (W r i ω))
  have hint_ms : ∀ (r i : Fin n) (ell : ℕ),
      Integrable (fun ω : Ω' => multiSum ell (fun β =>
        deltaBar X Y μ β / multiFact β * D β (W r i ω))) μ' := by
    intro r i ell
    unfold multiSum
    refine MeasureTheory.integrable_finset_sum Finset.univ ?_
    intro ν hν
    by_cases hc : (∑ j : Fin d, (ν j : ℕ)) = ell
    · simp only [hc, if_true]
      exact (hintD r i (fun j : Fin d => (ν j : ℕ))).const_mul _
    · simp [hc]
  have hintIn : ∀ r i : Fin n, Integrable (In r i) μ' := by
    intro r i
    dsimp [In]
    exact MeasureTheory.integrable_finset_sum (Finset.Icc 1 k)
      (fun ell _ => hint_ms r i ell)
  have hIntMS : ∀ (r i : Fin n) (ell : ℕ),
      (∫ ω, multiSum ell (fun β =>
        deltaBar X Y μ β / multiFact β * D β (W r i ω)) ∂μ') =
      multiSum ell (fun β =>
        deltaBar X Y μ β / multiFact β * G r i β) := by
    intro r i ell
    unfold multiSum
    rw [MeasureTheory.integral_finset_sum Finset.univ]
    · refine Finset.sum_congr rfl ?_
      intro ν hν
      by_cases hc : (∑ j : Fin d, (ν j : ℕ)) = ell
      · simp only [hc, if_true]
        rw [MeasureTheory.integral_const_mul]
      · simp [hc]
    · intro ν hν
      by_cases hc : (∑ j : Fin d, (ν j : ℕ)) = ell
      · simp only [hc, if_true]
        exact (hintD r i (fun j : Fin d => (ν j : ℕ))).const_mul _
      · simp [hc]
  have hA_as_int : A = (1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n,
      ∫ ω, In r i ω ∂μ' := by
    dsimp [A, In]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro i hi
    symm
    calc
      (∫ ω, ∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun β =>
        deltaBar X Y μ β / multiFact β * D β (W r i ω)) ∂μ')
          = ∑ ell ∈ Finset.Icc 1 k, ∫ ω, multiSum ell (fun β =>
              deltaBar X Y μ β / multiFact β * D β (W r i ω)) ∂μ' := by
            exact MeasureTheory.integral_finset_sum (Finset.Icc 1 k)
              (fun ell _ => hint_ms r i ell)
      _ = ∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun β =>
            deltaBar X Y μ β / multiFact β * G r i β) := by
            refine Finset.sum_congr rfl ?_
            intro ell hell
            exact hIntMS r i ell
  have hInRew : ∀ (r i : Fin n) (ω : Ω'),
      In r i ω =
        ∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun β =>
          deltaBar X Y μ β / multiFact β *
            (iteratedFDeriv ℝ (∑ j : Fin d, β j) (fSmooth Aset pD η σ) (W r i ω))
              (fun q : Fin (∑ j : Fin d, β j) =>
                fun j : Fin d =>
                  if (∑ u : Fin d, if u < j then β u else 0) ≤ (q : ℕ) ∧
                      (q : ℕ) < (∑ u : Fin d, if u ≤ j then β u else 0)
                  then (1 : ℝ) else 0)) := by
    intro r i ω
    dsimp [In]
    refine Finset.sum_congr rfl ?_
    intro ell hell
    unfold multiSum
    refine Finset.sum_congr rfl ?_
    intro ν hν
    by_cases hc : (∑ j : Fin d, (ν j : ℕ)) = ell
    · simp only [hc, if_true]
      rw [hD_eq (fun j : Fin d => (ν j : ℕ)) (W r i ω)]
    · simp [hc]
  let SH : ℝ := ∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun β =>
    (deltaBar X Y μ β) ^ 2 / (multiFact β * σ ^ (2 * ∑ j : Fin d, β j)))
  have hPoint : ∀ (r i : Fin n) (ω : Ω'), |In r i ω| ≤ (1 / 2 : ℝ) * Real.sqrt SH := by
    intro r i ω
    rw [hInRew r i ω]
    have hh := hermite_weighted_drift_bound_2af6b275 d hd Aset hA pD hp η hη σ hσ
      k (fun β => deltaBar X Y μ β) (W r i ω)
    simpa [SH] using hh
  have hIntBound : ∀ r i : Fin n,
      |∫ ω, In r i ω ∂μ'| ≤ (1 / 2 : ℝ) * Real.sqrt SH := by
    intro r i
    have h1 : |∫ ω, In r i ω ∂μ'| ≤ ∫ ω, |In r i ω| ∂μ' :=
      MeasureTheory.abs_integral_le_integral_abs
    have h2 : (∫ ω, |In r i ω| ∂μ') ≤
        ∫ _ω : Ω', ((1 / 2 : ℝ) * Real.sqrt SH) ∂μ' := by
      refine MeasureTheory.integral_mono_ae (hintIn r i).abs (integrable_const _) ?_
      exact Filter.Eventually.of_forall (fun ω => hPoint r i ω)
    have h3 : (∫ _ω : Ω', ((1 / 2 : ℝ) * Real.sqrt SH) ∂μ') =
        (1 / 2 : ℝ) * Real.sqrt SH := by simp
    exact h1.trans (h2.trans_eq h3)
  have hSD : SH = ∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun β =>
      (deltaBar X Y μ β) ^ 2 * (1 / σ) ^ (2 * ell) / multiFact β) := by
    dsimp [SH]
    refine Finset.sum_congr rfl ?_
    intro ell hell
    unfold multiSum
    refine Finset.sum_congr rfl ?_
    intro ν hν
    by_cases hc : (∑ j : Fin d, (ν j : ℕ)) = ell
    · simp only [hc, if_true]
      rw [one_div_pow]
      field_simp [hσ.ne']
    · simp [hc]
  have hDeltaEq : Delta X Y μ k (1 / σ) =
      (n : ℝ) * ((1 / 2 : ℝ) * Real.sqrt SH) := by
    dsimp [Delta]
    rw [hSD]
    field_simp
  have hA_abs : |A| ≤ Delta X Y μ k (1 / σ) := by
    rw [hA_as_int]
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    calc
      |(1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n, ∫ ω, In r i ω ∂μ'|
          = (1 / (n : ℝ)) * |∑ r : Fin n, ∑ i : Fin n, ∫ ω, In r i ω ∂μ'| := by
              rw [abs_mul, abs_of_pos (one_div_pos.mpr hnpos)]
      _ ≤ (1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n,
            |∫ ω, In r i ω ∂μ'| := by
            gcongr
            calc
              |∑ r : Fin n, ∑ i : Fin n, ∫ ω, In r i ω ∂μ'|
                  ≤ ∑ r : Fin n, |∑ i : Fin n, ∫ ω, In r i ω ∂μ'| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ r : Fin n, ∑ i : Fin n, |∫ ω, In r i ω ∂μ'| := by
                    refine Finset.sum_le_sum ?_
                    intro r hr
                    exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n,
            ((1 / 2 : ℝ) * Real.sqrt SH) := by
            apply mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun i _ => hIntBound r i))
      _ = (n : ℝ) * ((1 / 2 : ℝ) * Real.sqrt SH) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hnpos]
      _ = Delta X Y μ k (1 / σ) := hDeltaEq.symm
  have hA_le : A ≤ Delta X Y μ k (1 / σ) := (le_abs_self A).trans hA_abs
  have hπ_real : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n)),
      μ'.real {ω | π r i ω = τ} =
        if τ r = i then (Nat.factorial (n - 1) : ℝ)⁻¹ else 0 := by
    intro r i τ
    by_cases hτ : τ r = i <;> simp [Measure.real, hπ_unif' r i τ, hτ]
  have hπ_indep_perm : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n))
      (B : Set (Fin n → (Fin d → ℝ) × (Fin d → ℝ))), MeasurableSet B →
      μ'.real ({ω | π r i ω = τ} ∩
          {ω | (fun s : Fin n => (X₃ s ω, Y₃ s ω)) ∈ B}) =
        μ'.real {ω | π r i ω = τ} *
          μ'.real {ω | (fun s : Fin n => (X₃ s ω, Y₃ s ω)) ∈ B} := by
    intro r i τ B hB
    let g : Ω × Ω → Fin n → (Fin d → ℝ) × (Fin d → ℝ) :=
      fun z s => (X s z.1, Y s z.2)
    have hg : Measurable g := by
      refine measurable_pi_lambda _ (fun s => ?_)
      exact ((hX s).comp measurable_fst).prodMk ((hY s).comp measurable_snd)
    let B' : Set (Ω × Ω) := g ⁻¹' B
    have hB' : MeasurableSet B' := hg hB
    let sτ : Set (Fin n → Fin n) := {(τ : Fin n → Fin n)}
    have h := hperm_set_measure r i sτ B' hB'
    have hset : {ω | π r i ω = τ ∧ (fun s : Fin n => (X₃ s ω, Y₃ s ω)) ∈ B} =
        {ω | (π r i ω : Fin n → Fin n) ∈ sτ ∧ p ω ∈ B'} := by
      ext ω; simp [sτ, g, B', X₃, Y₃]
    have hprev : {ω | (π r i ω : Fin n → Fin n) ∈ sτ} =
        {ω | π r i ω = τ} := by ext ω; simp [sτ]
    have htuplepre : {ω | (fun s : Fin n => (X₃ s ω, Y₃ s ω)) ∈ B} =
        p ⁻¹' B' := rfl
    change (μ' ({ω | π r i ω = τ} ∩
      {ω | (fun s : Fin n => (X₃ s ω, Y₃ s ω)) ∈ B})).toReal = _
    change (μ' ({ω | π r i ω = τ ∧
      (fun s : Fin n => (X₃ s ω, Y₃ s ω)) ∈ B})).toReal = _
    rw [hset, h, hprev, htuplepre]
    change (μ' {ω | π r i ω = τ} * μ₂ B').toReal =
      (μ' {ω | π r i ω = τ}).toReal * (μ' (p ⁻¹' B')).toReal
    rw [hp_pre B' hB']
    exact ENNReal.toReal_mul
  have hmatch3 : ∀ α : Fin d → ℕ, 1 ≤ (∑ j : Fin d, α j) →
      (∑ j : Fin d, α j) ≤ m →
      (∃ c : ℝ, ∀ i : Fin n, (∫ ω, multiMono α (X₃ i ω) ∂μ') = c) ∧
      (∃ c : ℝ, ∀ i : Fin n, (∫ ω, multiMono α (Y₃ i ω) ∂μ') = c) := by
    intro α h1 h2
    rcases hmatch α h1 h2 with ⟨⟨cX, hcX⟩, ⟨cY, hcY⟩⟩
    constructor
    · refine ⟨cX, fun i => ?_⟩; rw [hIntMultiX₃ α i, hcX i]
    · refine ⟨cY, fun i => ?_⟩; rw [hIntMultiY₃ α i, hcY i]
  have hHD := high_degree_transposition_gamma_bound_6c5b82d3 μ' n d hn hd X₃ Y₃
    hX₃ hY₃ hpair₃ π (fun r i τ => hπ_meas' r i {τ}) hπ_real hπ_indep_perm
    k γ hγ0 hγ1 hMom₃ m hm hmatch3 pD hp kell hkell Aset hA η hη σ hσ
  have hlpNormp_meas : Measurable (fun x : Fin d → ℝ => lpNorm pD x) := by
    by_cases hpTop : pD = ⊤
    · simp only [lpNorm, if_pos hpTop]
      simpa [Set.image_univ] using
        (Measurable.sSup (s := (Set.univ : Set (Fin d)))
          (f := fun (j : Fin d) (x : Fin d → ℝ) => |x j|)
          Set.countable_univ
          (fun j _ => continuous_abs.measurable.comp (measurable_pi_apply j)))
    · simp only [lpNorm, if_neg hpTop]
      have hq0 : 0 ≤ pD.toReal := ENNReal.toReal_nonneg
      have hcont1 : Continuous (fun y : ℝ => y ^ pD.toReal) :=
        Real.continuous_rpow_const hq0
      have hcont_sum : Continuous (fun x : Fin d → ℝ =>
          ∑ j : Fin d, |x j| ^ pD.toReal) := by
        refine continuous_finset_sum Finset.univ ?_
        intro j hj
        exact hcont1.comp (continuous_abs.comp (continuous_apply j))
      have hcont2 : Continuous (fun y : ℝ => y ^ (1 / pD.toReal)) :=
        Real.continuous_rpow_const (div_nonneg zero_le_one hq0)
      exact (hcont2.comp hcont_sum).measurable
  have hMixedX : ∀ (i : Fin n) (a : ℕ),
      (∫ ω : Ω', lpNorm 2 (X₃ i ω) ^ a * lpNorm pD (X₃ i ω) ^ γ ∂μ') =
        ∫ ω : Ω, lpNorm 2 (X i ω) ^ a * lpNorm pD (X i ω) ^ γ ∂μ := by
    intro i a
    let h : (Fin d → ℝ) → ℝ := fun x => lpNorm 2 x ^ a * lpNorm pD x ^ γ
    have hh : Measurable h := by
      dsimp [h]
      have hγpow : Measurable (fun x : Fin d → ℝ => lpNorm pD x ^ γ) :=
        (Real.continuous_rpow_const (le_of_lt hγ0)).measurable.comp hlpNormp_meas
      exact (hlpNorm2_meas.pow_const a).mul hγpow
    have h2 : AEStronglyMeasurable (fun z : Ω × Ω => h (X i z.1)) μ₂ :=
      (hh.comp (hX i)).comp measurable_fst |>.aestronglyMeasurable
    calc
      (∫ ω : Ω', lpNorm 2 (X₃ i ω) ^ a * lpNorm pD (X₃ i ω) ^ γ ∂μ')
          = ∫ ω : Ω', h (X i (p ω).1) ∂μ' := rfl
      _ = ∫ z : Ω × Ω, h (X i z.1) ∂μ₂ := integral_comp_p h2
      _ = ∫ ω : Ω, h (X i ω) ∂μ := hprod_fst_integral (hh.comp (hX i)).aestronglyMeasurable
      _ = ∫ ω : Ω, lpNorm 2 (X i ω) ^ a * lpNorm pD (X i ω) ^ γ ∂μ := rfl
  have hMixedY : ∀ (i : Fin n) (a : ℕ),
      (∫ ω : Ω', lpNorm 2 (Y₃ i ω) ^ a * lpNorm pD (Y₃ i ω) ^ γ ∂μ') =
        ∫ ω : Ω, lpNorm 2 (Y i ω) ^ a * lpNorm pD (Y i ω) ^ γ ∂μ := by
    intro i a
    let h : (Fin d → ℝ) → ℝ := fun x => lpNorm 2 x ^ a * lpNorm pD x ^ γ
    have hh : Measurable h := by
      dsimp [h]
      have hγpow : Measurable (fun x : Fin d → ℝ => lpNorm pD x ^ γ) :=
        (Real.continuous_rpow_const (le_of_lt hγ0)).measurable.comp hlpNormp_meas
      exact (hlpNorm2_meas.pow_const a).mul hγpow
    have h2 : AEStronglyMeasurable (fun z : Ω × Ω => h (Y i z.2)) μ₂ :=
      (hh.comp (hY i)).comp measurable_snd |>.aestronglyMeasurable
    calc
      (∫ ω : Ω', lpNorm 2 (Y₃ i ω) ^ a * lpNorm pD (Y₃ i ω) ^ γ ∂μ')
          = ∫ ω : Ω', h (Y i (p ω).2) ∂μ' := rfl
      _ = ∫ z : Ω × Ω, h (Y i z.2) ∂μ₂ := integral_comp_p h2
      _ = ∫ ω : Ω, h (Y i ω) ∂μ := hprod_snd_integral (hh.comp (hY i)).aestronglyMeasurable
      _ = ∫ ω : Ω, lpNorm 2 (Y i ω) ^ a * lpNorm pD (Y i ω) ^ γ ∂μ := rfl
  have hLpLe : ∃ C : ℝ, 0 < C ∧ ∀ x : Fin d → ℝ,
      lpNorm pD x ≤ C * lpNorm 2 x := by
    by_cases hpTop : pD = ⊤
    · refine ⟨1, by norm_num, ?_⟩
      intro x
      simp only [lpNorm, if_pos hpTop, one_mul]
      have hne : (Set.range fun j : Fin d => |x j|).Nonempty := by
        refine ⟨|x ⟨0, lt_of_lt_of_le Nat.zero_lt_one hd⟩|, ?_⟩
        exact ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hd⟩, rfl⟩
      refine csSup_le hne ?_
      rintro y ⟨j, rfl⟩
      exact hcoord_le x j
    · let q : ℝ := pD.toReal
      have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
      have hq1 : 1 ≤ q := by
        dsimp [q]
        have h := ENNReal.toReal_mono (by simp [hpTop] : pD ≠ ⊤) hp
        simpa using h
      have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
      let C : ℝ := max 1 ((d : ℝ) ^ (1 / q))
      have hC1 : 1 ≤ C := le_max_left _ _
      have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
      refine ⟨C, hCpos, ?_⟩
      intro x
      have hS0 : 0 ≤ lpNorm 2 x := hlpNorm2_nonneg x
      rw [lpNorm, if_neg hpTop]
      have hqpow : ∀ j : Fin d, |x j| ^ q ≤ (lpNorm 2 x) ^ q := by
        intro j
        exact Real.rpow_le_rpow (abs_nonneg _) (hcoord_le x j) hq0
      have hsumle : (∑ j : Fin d, |x j| ^ q) ≤
          (d : ℝ) * (lpNorm 2 x) ^ q := by
        calc
          (∑ j : Fin d, |x j| ^ q) ≤ ∑ _j : Fin d, (lpNorm 2 x) ^ q := by
            refine Finset.sum_le_sum ?_
            intro j hj
            exact hqpow j
          _ = (d : ℝ) * (lpNorm 2 x) ^ q := by
            simp [Finset.sum_const, nsmul_eq_mul]
      have hsum0 : 0 ≤ ∑ j : Fin d, |x j| ^ q := by
        refine Finset.sum_nonneg ?_
        intro j hj
        exact Real.rpow_nonneg (abs_nonneg _) _
      have hrootnonneg : 0 ≤ 1 / q := div_nonneg zero_le_one hq0
      have hstep1 : (∑ j : Fin d, |x j| ^ q) ^ (1 / q) ≤
          ((d : ℝ) * (lpNorm 2 x) ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow hsum0 hsumle hrootnonneg
      have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
      have hstep2 : ((d : ℝ) * (lpNorm 2 x) ^ q) ^ (1 / q) =
          (d : ℝ) ^ (1 / q) * ((lpNorm 2 x) ^ q) ^ (1 / q) :=
        Real.mul_rpow hd0 (Real.rpow_nonneg hS0 q)
      have hstep3 : ((lpNorm 2 x) ^ q) ^ (1 / q) = lpNorm 2 x := by
        rw [← Real.rpow_mul hS0 q (1 / q)]
        have hmul : q * (1 / q) = 1 := by field_simp [ne_of_gt hqpos]
        rw [hmul, Real.rpow_one]
      have hstep4 : (d : ℝ) ^ (1 / q) ≤ C := le_max_right _ _
      have hstep5 : (d : ℝ) ^ (1 / q) * lpNorm 2 x ≤ C * lpNorm 2 x :=
        mul_le_mul_of_nonneg_right hstep4 hS0
      calc
        (∑ j : Fin d, |x j| ^ q) ^ (1 / q)
            ≤ ((d : ℝ) * (lpNorm 2 x) ^ q) ^ (1 / q) := hstep1
        _ = (d : ℝ) ^ (1 / q) * lpNorm 2 x := by rw [hstep2, hstep3]
        _ ≤ C * lpNorm 2 x := hstep5
  let Cnorm := Classical.choose hLpLe
  have hCnorm_pos : 0 < Cnorm := (Classical.choose_spec hLpLe).1
  have hCnorm_le : ∀ x : Fin d → ℝ, lpNorm pD x ≤ Cnorm * lpNorm 2 x :=
    (Classical.choose_spec hLpLe).2
  have hMixedInt : ∀ (i : Fin n) (a : ℕ), a ≤ k →
      Integrable (fun ω : Ω =>
        lpNorm 2 (X i ω) ^ a * lpNorm pD (X i ω) ^ γ) μ ∧
      Integrable (fun ω : Ω =>
        lpNorm 2 (Y i ω) ^ a * lpNorm pD (Y i ω) ^ γ) μ := by
    intro i a ha
    have hpowbound : ∀ y : ℝ, 0 ≤ y →
        y ^ a * (Cnorm * y) ^ γ ≤ Cnorm ^ γ * (1 + y ^ ((k : ℝ) + γ)) := by
      intro y hy
      have hCy0 : 0 ≤ Cnorm * y := mul_nonneg (le_of_lt hCnorm_pos) hy
      have hmulr : (Cnorm * y) ^ γ = Cnorm ^ γ * y ^ γ :=
        Real.mul_rpow (le_of_lt hCnorm_pos) hy
      have hbase : y ^ a * y ^ γ = y ^ ((a : ℝ) + γ) := by
        by_cases hy0 : y = 0
        · subst y
          have hexp0 : (a : ℝ) + γ ≠ 0 := by positivity
          simp [Real.zero_rpow (ne_of_gt hγ0), Real.zero_rpow hexp0]
        · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
          rw [← Real.rpow_natCast y a, ← Real.rpow_add hypos]
      have hexp_le : (a : ℝ) + γ ≤ (k : ℝ) + γ := by
        have : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast ha
        linarith
      have hyk : y ^ ((a : ℝ) + γ) ≤ 1 + y ^ ((k : ℝ) + γ) := by
        by_cases hy1 : y ≤ 1
        · have hle1 : y ^ ((a : ℝ) + γ) ≤ 1 := by
            have hnonneg : 0 ≤ (a : ℝ) + γ := add_nonneg (Nat.cast_nonneg a) (le_of_lt hγ0)
            calc y ^ ((a : ℝ) + γ) ≤ 1 ^ ((a : ℝ) + γ) :=
                  Real.rpow_le_rpow hy hy1 hnonneg
              _ = 1 := Real.one_rpow _
          have hk0 : 0 ≤ y ^ ((k : ℝ) + γ) := Real.rpow_nonneg hy _
          linarith
        · have h1y : 1 ≤ y := le_of_not_ge hy1
          have hk_nonneg : 0 ≤ y ^ ((k : ℝ) + γ) := Real.rpow_nonneg hy _
          have hmono : y ^ ((a : ℝ) + γ) ≤ y ^ ((k : ℝ) + γ) :=
            Real.rpow_le_rpow_of_exponent_le h1y hexp_le
          linarith
      calc
        y ^ a * (Cnorm * y) ^ γ
            = Cnorm ^ γ * (y ^ a * y ^ γ) := by rw [hmulr]; ring
        _ = Cnorm ^ γ * y ^ ((a : ℝ) + γ) := by rw [hbase]
        _ ≤ Cnorm ^ γ * (1 + y ^ ((k : ℝ) + γ)) :=
            mul_le_mul_of_nonneg_left hyk (Real.rpow_nonneg (le_of_lt hCnorm_pos) _)
    have hmeasX : Measurable (fun ω : Ω =>
        lpNorm 2 (X i ω) ^ a * lpNorm pD (X i ω) ^ γ) := by
      have hγpow : Measurable (fun x : Fin d → ℝ => lpNorm pD x ^ γ) :=
        (Real.continuous_rpow_const (le_of_lt hγ0)).measurable.comp hlpNormp_meas
      exact ((hlpNorm2_meas.pow_const a).comp (hX i)).mul (hγpow.comp (hX i))
    have hmeasY : Measurable (fun ω : Ω =>
        lpNorm 2 (Y i ω) ^ a * lpNorm pD (Y i ω) ^ γ) := by
      have hγpow : Measurable (fun x : Fin d → ℝ => lpNorm pD x ^ γ) :=
        (Real.continuous_rpow_const (le_of_lt hγ0)).measurable.comp hlpNormp_meas
      exact ((hlpNorm2_meas.pow_const a).comp (hY i)).mul (hγpow.comp (hY i))
    constructor
    · have hdom : Integrable (fun ω : Ω =>
          Cnorm ^ γ * (1 + lpNorm 2 (X i ω) ^ ((k : ℝ) + γ))) μ := by
        have h1 : Integrable (fun ω : Ω => (1 : ℝ) + lpNorm 2 (X i ω) ^ ((k : ℝ) + γ)) μ :=
          (integrable_const (1 : ℝ)).add (hfx_int i)
        exact h1.const_mul _
      refine hdom.mono' hmeasX.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall (fun ω => by
        have hX0 : 0 ≤ lpNorm 2 (X i ω) := hlpNorm2_nonneg _
        have hp0 : 0 ≤ lpNorm pD (X i ω) := by
          by_cases htop : pD = ⊤
          · simp only [lpNorm, if_pos htop]
            let rng := Set.range fun j : Fin d => |X i ω j|
            have hfin : rng.Finite := Set.finite_range _
            let j0 : Fin d := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hd⟩
            have hmem : |X i ω j0| ∈ rng := ⟨j0, rfl⟩
            exact le_trans (abs_nonneg _) (le_csSup hfin.bddAbove hmem)
          · simp only [lpNorm, if_neg htop]
            exact Real.rpow_nonneg (Finset.sum_nonneg (fun j _ =>
              Real.rpow_nonneg (abs_nonneg _) _)) _
        have hprod0 : 0 ≤ lpNorm 2 (X i ω) ^ a * lpNorm pD (X i ω) ^ γ :=
          mul_nonneg (pow_nonneg hX0 a) (Real.rpow_nonneg hp0 γ)
        rw [Real.norm_eq_abs, abs_of_nonneg hprod0]
        exact (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hp0 (hCnorm_le (X i ω)) (le_of_lt hγ0))
          (pow_nonneg hX0 a)).trans
          (hpowbound (lpNorm 2 (X i ω)) hX0))
    · have hdom : Integrable (fun ω : Ω =>
          Cnorm ^ γ * (1 + lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ))) μ := by
        have h1 : Integrable (fun ω : Ω => (1 : ℝ) + lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)) μ :=
          (integrable_const (1 : ℝ)).add (hfy_int i)
        exact h1.const_mul _
      refine hdom.mono' hmeasY.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall (fun ω => by
        have hY0 : 0 ≤ lpNorm 2 (Y i ω) := hlpNorm2_nonneg _
        have hp0 : 0 ≤ lpNorm pD (Y i ω) := by
          by_cases htop : pD = ⊤
          · simp only [lpNorm, if_pos htop]
            let rng := Set.range fun j : Fin d => |Y i ω j|
            have hfin : rng.Finite := Set.finite_range _
            let j0 : Fin d := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hd⟩
            have hmem : |Y i ω j0| ∈ rng := ⟨j0, rfl⟩
            exact le_trans (abs_nonneg _) (le_csSup hfin.bddAbove hmem)
          · simp only [lpNorm, if_neg htop]
            exact Real.rpow_nonneg (Finset.sum_nonneg (fun j _ =>
              Real.rpow_nonneg (abs_nonneg _) _)) _
        have hprod0 : 0 ≤ lpNorm 2 (Y i ω) ^ a * lpNorm pD (Y i ω) ^ γ :=
          mul_nonneg (pow_nonneg hY0 a) (Real.rpow_nonneg hp0 γ)
        rw [Real.norm_eq_abs, abs_of_nonneg hprod0]
        exact (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hp0 (hCnorm_le (Y i ω)) (le_of_lt hγ0))
          (pow_nonneg hY0 a)).trans
          (hpowbound (lpNorm 2 (Y i ω)) hY0))
  have hMixedIntX3 : ∀ (i : Fin n) (a : ℕ), a ≤ k →
      Integrable (fun ω : Ω' => lpNorm 2 (X₃ i ω) ^ a * lpNorm pD (X₃ i ω) ^ γ) μ' := by
    intro i a ha
    let h : (Fin d → ℝ) → ℝ := fun x => lpNorm 2 x ^ a * lpNorm pD x ^ γ
    have hm : Measurable h := by
      dsimp [h]
      have hγpow : Measurable (fun x : Fin d → ℝ => lpNorm pD x ^ γ) :=
        (Real.continuous_rpow_const (le_of_lt hγ0)).measurable.comp hlpNormp_meas
      exact (hlpNorm2_meas.pow_const a).mul hγpow
    have h2 : Integrable (fun z : Ω × Ω => h (X i z.1)) μ₂ :=
      (hMixedInt i a ha).1.comp_fst μ
    have := integrable_comp_p h2
    simpa [h, X₃] using this
  have hMixedIntY3 : ∀ (i : Fin n) (a : ℕ), a ≤ k →
      Integrable (fun ω : Ω' => lpNorm 2 (Y₃ i ω) ^ a * lpNorm pD (Y₃ i ω) ^ γ) μ' := by
    intro i a ha
    let h : (Fin d → ℝ) → ℝ := fun x => lpNorm 2 x ^ a * lpNorm pD x ^ γ
    have hm : Measurable h := by
      dsimp [h]
      have hγpow : Measurable (fun x : Fin d → ℝ => lpNorm pD x ^ γ) :=
        (Real.continuous_rpow_const (le_of_lt hγ0)).measurable.comp hlpNormp_meas
      exact (hlpNorm2_meas.pow_const a).mul hγpow
    have h2 : Integrable (fun z : Ω × Ω => h (Y i z.2)) μ₂ :=
      (hMixedInt i a ha).2.comp_snd μ
    have := integrable_comp_p h2
    simpa [h, Y₃] using this
  have hDelta3 : ∀ (β : Fin d → ℕ) (i : Fin n),
      deltaI X₃ Y₃ μ' β i = deltaI X Y μ β i := by
    intro β i
    simp only [deltaI, hIntMultiX₃ β i, hIntMultiY₃ β i]
  have hBeta3 : ∀ (a : ℕ) (i : Fin n), a ≤ k →
      betaI X₃ Y₃ μ' pD a γ i = betaI X Y μ pD a γ i := by
    intro a i ha
    have hix3 := hMixedIntX3 i a ha
    have hiy3 := hMixedIntY3 i a ha
    have hix := (hMixedInt i a ha).1
    have hiy := (hMixedInt i a ha).2
    simp only [betaI]
    rw [MeasureTheory.integral_add hix3 hiy3, MeasureTheory.integral_add hix hiy,
      hMixedX i a, hMixedY i a]
  have hBetaBar3 : ∀ (a : ℕ), a ≤ k →
      betaBar X₃ Y₃ μ' pD a γ = betaBar X Y μ pD a γ := by
    intro a ha
    simp only [betaBar]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact hBeta3 a i ha
  have hGamma_eq :
      Gamma X₃ Y₃ μ' m k γ kell pD η (1 / σ) =
        Gamma X Y μ m k γ kell pD η (1 / σ) := by
    simp only [Gamma]
    refine Finset.sum_congr rfl ?_
    intro i hi
    refine Finset.sum_congr rfl ?_
    intro ell hell
    have hell' := Finset.mem_Icc.mp hell
    have hmell : m < ell := by omega
    have hleell : ell ≤ k := hell'.2
    have hk_le : kell ell ≤ k := le_trans (hkell ell hmell hleell) hm
    rw [hBetaBar3 (kell ell) hk_le, hBeta3 (kell ell) i hk_le]
    congr 2
    unfold multiSum
    refine Finset.sum_congr rfl ?_
    intro β hβmem
    by_cases hc : (∑ j : Fin d, (β j : ℕ)) = ell
    · simp only [hc, if_true]
      rw [hDelta3 (fun j : Fin d => (β j : ℕ)) i]
    · simp [hc]
  have hB_swap :
      B = (1 / (n : ℝ) ^ 2) * ∑ r : Fin n,
        ∑ ell ∈ Finset.Icc 1 k,
          ∑ i : Fin n, ∑ j : Fin n, multiSum ell (fun β =>
            deltaI X Y μ β i / multiFact β * (G r i β - G r j β)) := by
    dsimp [B]
    congr 1
    apply Finset.sum_congr rfl; intro r hr
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun β =>
        deltaI X Y μ β i / multiFact β * (G r i β - G r j β)))
          = ∑ i : Fin n, ∑ ell ∈ Finset.Icc 1 k, ∑ j : Fin n, multiSum ell (fun β =>
              deltaI X Y μ β i / multiFact β * (G r i β - G r j β)) := by
            apply Finset.sum_congr rfl; intro i hi
            exact Finset.sum_comm
      _ = ∑ ell ∈ Finset.Icc 1 k, ∑ i : Fin n, ∑ j : Fin n, multiSum ell (fun β =>
            deltaI X Y μ β i / multiFact β * (G r i β - G r j β)) := Finset.sum_comm
  have hlow : ∀ r : Fin n, ∀ ell ∈ Finset.Icc 1 m,
      (∑ i : Fin n, ∑ j : Fin n, multiSum ell (fun β =>
        deltaI X Y μ β i / multiFact β * (G r i β - G r j β))) = 0 := by
    intro r ell hell
    haveI : Nonempty (Fin n) :=
      ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hn⟩⟩
    unfold multiSum
    have hcomm : (∑ i : Fin n, ∑ j : Fin n, ∑ ν : Fin d → Fin (ell + 1),
        if (∑ u : Fin d, (ν u : ℕ)) = ell then
          deltaI X Y μ (fun u : Fin d => (ν u : ℕ)) i /
              multiFact (fun u : Fin d => (ν u : ℕ)) *
            (G r i (fun u : Fin d => (ν u : ℕ)) -
              G r j (fun u : Fin d => (ν u : ℕ)))
        else 0) =
        ∑ ν : Fin d → Fin (ell + 1), ∑ i : Fin n, ∑ j : Fin n,
          if (∑ u : Fin d, (ν u : ℕ)) = ell then
            deltaI X Y μ (fun u : Fin d => (ν u : ℕ)) i /
                multiFact (fun u : Fin d => (ν u : ℕ)) *
              (G r i (fun u : Fin d => (ν u : ℕ)) -
                G r j (fun u : Fin d => (ν u : ℕ)))
          else 0 := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ ν : Fin d → Fin (ell + 1), _)
            = ∑ i : Fin n, ∑ ν : Fin d → Fin (ell + 1), ∑ j : Fin n, _ := by
              apply Finset.sum_congr rfl; intro i hi
              exact Finset.sum_comm
        _ = ∑ ν : Fin d → Fin (ell + 1), ∑ i : Fin n, ∑ j : Fin n, _ := Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_eq_zero ?_
    intro ν hν
    by_cases hc : (∑ u : Fin d, (ν u : ℕ)) = ell
    · simp only [hc, if_true]
      let β : Fin d → ℕ := fun u => (ν u : ℕ)
      have h1 : 1 ≤ ∑ u : Fin d, β u := by
        dsimp [β]; have hmem := Finset.mem_Icc.mp hell; omega
      have h2 : ∑ u : Fin d, β u ≤ m := by
        dsimp [β]; have hmem := Finset.mem_Icc.mp hell; omega
      rcases hmatch β h1 h2 with ⟨⟨cX, hcX⟩, ⟨cY, hcY⟩⟩
      have hδ : ∀ i j : Fin n, deltaI X Y μ β i = deltaI X Y μ β j := by
        intro i j; simp only [deltaI, hcX i, hcX j, hcY i, hcY j]
      let δ0 := deltaI X Y μ β (Classical.arbitrary (Fin n))
      have hsum : (∑ i : Fin n, ∑ j : Fin n, (G r i β - G r j β)) = 0 := by
        have hsub : (∑ i : Fin n, ∑ j : Fin n, (G r i β - G r j β)) =
            (∑ i : Fin n, ∑ j : Fin n, G r i β) -
              (∑ i : Fin n, ∑ j : Fin n, G r j β) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro a ha
          rw [← Finset.sum_sub_distrib]
        rw [hsub]
        have heq : (∑ i : Fin n, ∑ j : Fin n, G r i β) =
            (∑ i : Fin n, ∑ j : Fin n, G r j β) := by rw [Finset.sum_comm]
        rw [heq, sub_self]
      have hrepl : (∑ i : Fin n, ∑ j : Fin n,
          deltaI X Y μ β i / multiFact β * (G r i β - G r j β)) =
          (δ0 / multiFact β) * (∑ i : Fin n, ∑ j : Fin n, (G r i β - G r j β)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j hj
        rw [show deltaI X Y μ β i = δ0 from hδ i (Classical.arbitrary (Fin n))]
      rw [hrepl, hsum, mul_zero]
    · simp [hc]
  have hB_high :
      B = (1 / (n : ℝ) ^ 2) * ∑ r : Fin n,
        ∑ ell ∈ Finset.Icc (m + 1) k,
          ∑ i : Fin n, ∑ j : Fin n, multiSum ell (fun β =>
            deltaI X Y μ β i / multiFact β * (G r i β - G r j β)) := by
    rw [hB_swap]
    congr 1
    apply Finset.sum_congr rfl; intro r hr
    symm
    refine Finset.sum_subset ?_ ?_
    · intro ell hell
      simp only [Finset.mem_Icc] at hell ⊢; omega
    · intro ell hellt hnot
      simp only [Finset.mem_Icc] at hellt hnot
      have hellm : ell ≤ m := by omega
      have hell1 : ell ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hellt.1, hellm⟩
      exact hlow r ell hell1
  have hBHD :
      B = (1 / (n : ℝ) ^ 2) *
        (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ∑ ell ∈ Finset.Icc (m + 1) k,
            multiSum ell (fun β =>
              deltaI X₃ Y₃ μ' β i / multiFact β *
                (∫ ω, (D β (W r i ω) - D β (W r j ω)) ∂μ'))) := by
    rw [hB_high]
    congr 1
    apply Finset.sum_congr rfl; intro r hr
    calc
      (∑ ell ∈ Finset.Icc (m + 1) k, ∑ i : Fin n, ∑ j : Fin n,
          multiSum ell (fun β => deltaI X Y μ β i / multiFact β * (G r i β - G r j β)))
          = ∑ i : Fin n, ∑ ell ∈ Finset.Icc (m + 1) k, ∑ j : Fin n,
              multiSum ell (fun β => deltaI X Y μ β i / multiFact β * (G r i β - G r j β)) :=
            Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ ell ∈ Finset.Icc (m + 1) k,
              multiSum ell (fun β => deltaI X Y μ β i / multiFact β * (G r i β - G r j β)) := by
            apply Finset.sum_congr rfl; intro i hi
            exact Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ ell ∈ Finset.Icc (m + 1) k,
            multiSum ell (fun β => deltaI X₃ Y₃ μ' β i / multiFact β *
              (∫ ω, (D β (W r i ω) - D β (W r j ω)) ∂μ')) := by
            apply Finset.sum_congr rfl; intro i hi
            apply Finset.sum_congr rfl; intro j hj
            apply Finset.sum_congr rfl; intro ell hell
            unfold multiSum
            apply Finset.sum_congr rfl; intro ν hν
            by_cases hc : (∑ u : Fin d, (ν u : ℕ)) = ell
            · simp only [hc, if_true]
              have hsubint : G r i (fun u : Fin d => (ν u : ℕ)) -
                  G r j (fun u : Fin d => (ν u : ℕ)) =
                  ∫ ω, (D (fun u : Fin d => (ν u : ℕ)) (W r i ω) -
                    D (fun u : Fin d => (ν u : ℕ)) (W r j ω)) ∂μ' := by
                dsimp [G]
                rw [MeasureTheory.integral_sub (hintD r i _) (hintD r j _)]
              rw [show deltaI X Y μ (fun u : Fin d => (ν u : ℕ)) i =
                deltaI X₃ Y₃ μ' (fun u : Fin d => (ν u : ℕ)) i from (hDelta3 _ i).symm]
              rw [hsubint]
            · simp [hc]
  have hB_le_Gamma3 : B ≤ Gamma X₃ Y₃ μ' m k γ kell pD η (1 / σ) := by
    rw [hBHD]
    exact hHD
  have hB_le : B ≤ Gamma X Y μ m k γ kell pD η (1 / σ) := by
    rw [← hGamma_eq]
    exact hB_le_Gamma3
  let Rem : ℝ := (1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n,
    ((∫ ω, RX r i ω ∂μ') - (∫ ω, RY r i ω ∂μ'))
  have hPXminus : ∀ r i : Fin n,
      (∫ ω, PX r i ω ∂μ') - (∫ ω, PY r i ω ∂μ') =
        ∑ ell ∈ Finset.Icc 1 k, multiSum ell (fun β =>
          deltaI X Y μ β i / multiFact β * G r i β) := hInnerRewrite
  have hIntStep : ∀ r i : Fin n,
      (∫ ω, (fSmooth Aset pD η σ (W r i ω + X₃ i ω) -
          fSmooth Aset pD η σ (W r i ω + Y₃ i ω)) ∂μ') =
        ((∫ ω, PX r i ω ∂μ') - (∫ ω, PY r i ω ∂μ')) +
          ((∫ ω, RX r i ω ∂μ') - (∫ ω, RY r i ω ∂μ')) := by
    intro r i
    have hae : (fun ω : Ω' => fSmooth Aset pD η σ (W r i ω + X₃ i ω) -
        fSmooth Aset pD η σ (W r i ω + Y₃ i ω)) =ᵐ[μ']
        fun ω => (PX r i ω - PY r i ω) + (RX r i ω - RY r i ω) := by
      filter_upwards [hTX_ae r i, hTY_ae r i] with ω hx hy
      dsimp [Aset]
      have hx' : fSmooth Aset pD η σ (W r i ω + X₃ i ω) =
          fSmooth Aset pD η σ (W r i ω) + PX r i ω + RX r i ω := by linarith
      have hy' : fSmooth Aset pD η σ (W r i ω + Y₃ i ω) =
          fSmooth Aset pD η σ (W r i ω) + PY r i ω + RY r i ω := by linarith
      rw [hx', hy']
      ring
    rw [MeasureTheory.integral_congr_ae hae]
    change (∫ ω : Ω', ((fun a : Ω' => PX r i a - PY r i a) ω +
      (fun a : Ω' => RX r i a - RY r i a) ω) ∂μ') = _
    have hadd := MeasureTheory.integral_add
      (f := fun a : Ω' => PX r i a - PY r i a)
      (g := fun a : Ω' => RX r i a - RY r i a)
      ((hPX_int r i).sub (hPY_int r i)) ((hRX_int r i).sub (hRY_int r i))
    refine hadd.trans ?_
    rw [MeasureTheory.integral_sub (hPX_int r i) (hPY_int r i)]
    rw [MeasureTheory.integral_sub (hRX_int r i) (hRY_int r i)]
  have hOriginal_eq : (∫ ω, (fSmooth Aset pD η σ (sumVec X ω) -
      fSmooth Aset pD η σ (sumVec Y ω)) ∂μ) = A + B + Rem := by
    rw [hIntRoot]
    calc
      (∫ ω, (fSmooth Aset pD η σ (sumVec X₃ ω) -
          fSmooth Aset pD η σ (sumVec Y₃ ω)) ∂μ')
          = (1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n,
              ∫ ω, (fSmooth Aset pD η σ (W r i ω + X₃ i ω) -
                fSmooth Aset pD η σ (W r i ω + Y₃ i ω)) ∂μ' := hperm_eq_W
      _ = (1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n,
            (((∫ ω, PX r i ω ∂μ') - (∫ ω, PY r i ω ∂μ')) +
              ((∫ ω, RX r i ω ∂μ') - (∫ ω, RY r i ω ∂μ'))) := by
            congr 1
            apply Finset.sum_congr rfl; intro r hr
            apply Finset.sum_congr rfl; intro i hi
            exact hIntStep r i
      _ = M + Rem := by
            dsimp [M, Rem]
            have hsumsplit :
                (∑ r : Fin n, ∑ i : Fin n,
                  (((∫ ω, PX r i ω ∂μ') - (∫ ω, PY r i ω ∂μ')) +
                    ((∫ ω, RX r i ω ∂μ') - (∫ ω, RY r i ω ∂μ')))) =
                (∑ r : Fin n, ∑ i : Fin n,
                  ((∫ ω, PX r i ω ∂μ') - (∫ ω, PY r i ω ∂μ'))) +
                (∑ r : Fin n, ∑ i : Fin n,
                  ((∫ ω, RX r i ω ∂μ') - (∫ ω, RY r i ω ∂μ'))) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro r hr
              rw [← Finset.sum_add_distrib]
            rw [hsumsplit]
            ring
      _ = A + B + Rem := by rw [hM_A_B]
  have hRem_abs : |Rem| ≤ (n : ℝ) * betaBar X Y μ pD k γ /
      (σ ^ k * η ^ γ) := by
    let coef : ℝ := 1 / (Real.sqrt (Nat.factorial k : ℝ) * σ ^ k * η ^ γ)
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hstep : |Rem| ≤ (1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n,
        (coef * ((∫ ω, lpNorm 2 (X i ω) ^ k * lpNorm pD (X i ω) ^ γ ∂μ) +
          (∫ ω, lpNorm 2 (Y i ω) ^ k * lpNorm pD (Y i ω) ^ γ ∂μ))) := by
      dsimp [Rem]
      calc
        |(1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n,
            ((∫ ω, RX r i ω ∂μ') - (∫ ω, RY r i ω ∂μ'))|
            = (1 / (n : ℝ)) * |∑ r : Fin n, ∑ i : Fin n,
                ((∫ ω, RX r i ω ∂μ') - (∫ ω, RY r i ω ∂μ'))| := by
              rw [abs_mul, abs_of_pos (one_div_pos.mpr hnpos)]
        _ ≤ (1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n,
              |(∫ ω, RX r i ω ∂μ') - (∫ ω, RY r i ω ∂μ')| := by
              apply mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum (fun r _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ (1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n,
              (coef * ((∫ ω, lpNorm 2 (X i ω) ^ k * lpNorm pD (X i ω) ^ γ ∂μ) +
                (∫ ω, lpNorm 2 (Y i ω) ^ k * lpNorm pD (Y i ω) ^ γ ∂μ))) := by
              apply mul_le_mul_of_nonneg_left ?_ (by positivity)
              apply Finset.sum_le_sum; intro r hr
              apply Finset.sum_le_sum; intro i hi
              have hx := hRX_bound r i
              have hy := hRY_bound r i
              have hx' : |∫ ω, RX r i ω ∂μ'| ≤
                  coef * ∫ ω, lpNorm 2 (X₃ i ω) ^ k * lpNorm pD (X₃ i ω) ^ γ ∂μ' := by
                simpa [coef] using hx
              have hy' : |∫ ω, RY r i ω ∂μ'| ≤
                  coef * ∫ ω, lpNorm 2 (Y₃ i ω) ^ k * lpNorm pD (Y₃ i ω) ^ γ ∂μ' := by
                simpa [coef] using hy
              have hx'' : coef * ∫ ω, lpNorm 2 (X₃ i ω) ^ k * lpNorm pD (X₃ i ω) ^ γ ∂μ' =
                  coef * ∫ ω, lpNorm 2 (X i ω) ^ k * lpNorm pD (X i ω) ^ γ ∂μ := by
                rw [hMixedX i k]
              have hy'' : coef * ∫ ω, lpNorm 2 (Y₃ i ω) ^ k * lpNorm pD (Y₃ i ω) ^ γ ∂μ' =
                  coef * ∫ ω, lpNorm 2 (Y i ω) ^ k * lpNorm pD (Y i ω) ^ γ ∂μ := by
                rw [hMixedY i k]
              calc
                |(∫ ω, RX r i ω ∂μ') - (∫ ω, RY r i ω ∂μ')|
                    ≤ |∫ ω, RX r i ω ∂μ'| + |∫ ω, RY r i ω ∂μ'| := abs_sub _ _
                _ ≤ coef * ∫ ω, lpNorm 2 (X₃ i ω) ^ k * lpNorm pD (X₃ i ω) ^ γ ∂μ' +
                      coef * ∫ ω, lpNorm 2 (Y₃ i ω) ^ k * lpNorm pD (Y₃ i ω) ^ γ ∂μ' :=
                      add_le_add hx' hy'
                _ = coef * (∫ ω, lpNorm 2 (X i ω) ^ k * lpNorm pD (X i ω) ^ γ ∂μ +
                      ∫ ω, lpNorm 2 (Y i ω) ^ k * lpNorm pD (Y i ω) ^ γ ∂μ) := by
                      rw [hx'', hy'']; ring
    have hOuter : (∑ r : Fin n, ∑ i : Fin n,
        (coef * ((∫ ω, lpNorm 2 (X i ω) ^ k * lpNorm pD (X i ω) ^ γ ∂μ) +
          (∫ ω, lpNorm 2 (Y i ω) ^ k * lpNorm pD (Y i ω) ^ γ ∂μ)))) =
        (n : ℝ) * ∑ i : Fin n,
          (coef * ((∫ ω, lpNorm 2 (X i ω) ^ k * lpNorm pD (X i ω) ^ γ ∂μ) +
            (∫ ω, lpNorm 2 (Y i ω) ^ k * lpNorm pD (Y i ω) ^ γ ∂μ))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hCancel : (1 / (n : ℝ)) * (∑ r : Fin n, ∑ i : Fin n,
        (coef * ((∫ ω, lpNorm 2 (X i ω) ^ k * lpNorm pD (X i ω) ^ γ ∂μ) +
          (∫ ω, lpNorm 2 (Y i ω) ^ k * lpNorm pD (Y i ω) ^ γ ∂μ)))) =
        ∑ i : Fin n,
          (coef * ((∫ ω, lpNorm 2 (X i ω) ^ k * lpNorm pD (X i ω) ^ γ ∂μ) +
            (∫ ω, lpNorm 2 (Y i ω) ^ k * lpNorm pD (Y i ω) ^ γ ∂μ))) := by
      rw [hOuter]
      field_simp [ne_of_gt hnpos]
    have hFinal : (∑ i : Fin n,
          (coef * ((∫ ω, lpNorm 2 (X i ω) ^ k * lpNorm pD (X i ω) ^ γ ∂μ) +
            (∫ ω, lpNorm 2 (Y i ω) ^ k * lpNorm pD (Y i ω) ^ γ ∂μ)))) =
        (n : ℝ) * betaBar X Y μ pD k γ / (σ ^ k * η ^ γ) := by
      let s : ℝ := Real.sqrt (Nat.factorial k : ℝ)
      let D : ℝ := σ ^ k * η ^ γ
      let J : Fin n → ℝ := fun i =>
        (∫ ω, lpNorm 2 (X i ω) ^ k * lpNorm pD (X i ω) ^ γ ∂μ) +
          (∫ ω, lpNorm 2 (Y i ω) ^ k * lpNorm pD (Y i ω) ^ γ ∂μ)
      let S : ℝ := ∑ i : Fin n, J i
      have hs : s ≠ 0 := by
        dsimp [s]
        exact ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
      have hD : D ≠ 0 := by
        dsimp [D]
        apply ne_of_gt
        exact mul_pos (pow_pos hσ k) (Real.rpow_pos_of_pos hη γ)
      have hbar : betaBar X Y μ pD k γ =
          (1 / (n : ℝ)) * ∑ i : Fin n, betaI X Y μ pD k γ i := by
        rw [betaBar, one_div_mul_eq_div]
      rw [hbar]
      dsimp only [betaI]
      have hIntSplit : ∀ i : Fin n,
          (∫ ω : Ω, (lpNorm 2 (X i ω) ^ k * lpNorm pD (X i ω) ^ γ +
              lpNorm 2 (Y i ω) ^ k * lpNorm pD (Y i ω) ^ γ) ∂μ) =
            (∫ ω, lpNorm 2 (X i ω) ^ k * lpNorm pD (X i ω) ^ γ ∂μ) +
              (∫ ω, lpNorm 2 (Y i ω) ^ k * lpNorm pD (Y i ω) ^ γ ∂μ) := by
        intro i
        exact MeasureTheory.integral_add
          (hMixedInt i k (le_refl k)).1 (hMixedInt i k (le_refl k)).2
      simp_rw [hIntSplit]
      change (∑ i : Fin n, coef * J i) =
        (n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, (1 / s) * J i) / D
      have hcoef : coef = 1 / (s * D) := by
        dsimp [coef, s, D]
        field_simp
      have hL : (∑ i : Fin n, coef * J i) = (1 / (s * D)) * S := by
        rw [hcoef]
        dsimp [S]
        rw [Finset.mul_sum]
      have hR : (∑ i : Fin n, (1 / s) * J i) = (1 / s) * S := by
        dsimp [S]
        rw [Finset.mul_sum]
      rw [hL, hR]
      field_simp [ne_of_gt hnpos, hs, hD]
    rw [hCancel, hFinal] at hstep
    exact hstep
  have hRem_le : Rem ≤ (n : ℝ) * betaBar X Y μ pD k γ / (σ ^ k * η ^ γ) :=
    (le_abs_self Rem).trans hRem_abs
  rw [hOriginal_eq]
  linarith [hA_le, hB_le, hRem_le]
  /- @proof-region region.root.5470c0e09604 end -/

end Statlib.Imported

