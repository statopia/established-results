import Lean
import ProverJobs.job_8847e5f9_1714_4686_8dc1_5c31bcfe0efe.ExternalNodes.Node_483e5f8098364f839b6d
import ProverJobs.job_8847e5f9_1714_4686_8dc1_5c31bcfe0efe.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_8847e5f9_1714_4686_8dc1_5c31bcfe0efe.Vocabulary
import ProverJobs.job_8847e5f9_1714_4686_8dc1_5c31bcfe0efe.ProvedNodes
import ProverJobs.job_8847e5f9_1714_4686_8dc1_5c31bcfe0efe.Base

namespace PaperProofTasks.job_8847e5f9_1714_4686_8dc1_5c31bcfe0efe

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_2_2.{u} {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (X Y : Fin n → Ω → Fin d → ℝ)
    (hXmeas : ∀ i : Fin n, Measurable (X i))
    (hYmeas : ∀ i : Fin n, Measurable (Y i))
    (hXindep : iIndepFun X μ) (hYindep : iIndepFun Y μ)
    (k : ℕ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hmom : ∀ i : Fin n,
      Integrable
        (fun ω : Ω =>
          lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) + lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)) μ)
    (m : ℕ) (hm : m ≤ k)
    (hmatch : ∀ α : Fin d → ℕ,
      1 ≤ (∑ j : Fin d, α j) →
      (∑ j : Fin d, α j) ≤ m →
        (∃ c : ℝ, ∀ i : Fin n, (∫ ω, multiMono α (X i ω) ∂μ) = c) ∧
        (∃ c : ℝ, ∀ i : Fin n, (∫ ω, multiMono α (Y i ω) ∂μ) = c))
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (kell : ℕ → ℕ)
    (hkell : ∀ ell : ℕ, m < ell → ell ≤ k → kell ell ≤ m)
    (t η : ℝ) (ht : 0 < t) (hη : 0 < η) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (μ' : @Measure Ω' m'),
      letI : MeasurableSpace Ω' := m'
      IsProbabilityMeasure μ' ∧
      ∃ (S' T' : Ω' → Fin d → ℝ),
        Measurable S' ∧ Measurable T' ∧
        IdentDistrib S' (sumVec X) μ' μ ∧
        IdentDistrib T' (sumVec Y) μ' μ ∧
        μ'.real {ω : Ω' | 3 * η < lpNorm p (S' ω - T' ω)} ≤
          2 * Real.exp (-(t ^ 2) / 2)
            + (n : ℝ) * betaBar X Y μ p k γ * (phi d p t) ^ k
                / η ^ ((k : ℝ) + γ)
            + Delta X Y μ k (phi d p t / η)
            + Gamma X Y μ m k γ kell p η (phi d p t / η)
:= by
  /- @proof-region region.root.c120183cf964 begin -/
  classical
  let E := Fin d → ℝ
  have hsumX_meas : Measurable (sumVec X) := by
    rw [measurable_pi_iff]
    intro j
    simp only [sumVec]
    measurability
  have hsumY_meas : Measurable (sumVec Y) := by
    rw [measurable_pi_iff]
    intro j
    simp only [sumVec]
    measurability
  haveI : Fact (1 ≤ p) := ⟨hp⟩
  let L := PiLp p (fun _ : Fin d => ℝ)
  let e : E ≃ᵐ L := MeasurableEquiv.toLp p E
  let fX : Ω → L := fun ω => e (sumVec X ω)
  let fY : Ω → L := fun ω => e (sumVec Y ω)
  have hfX_meas : Measurable fX := e.measurable.comp hsumX_meas
  have hfY_meas : Measurable fY := e.measurable.comp hsumY_meas
  let P : Measure L := Measure.map fX μ
  let Q : Measure L := Measure.map fY μ
  have hnorm_e : ∀ x : E, ‖e x‖ = lpNorm p x := by
    intro x
    by_cases hpTop : p = ⊤
    · subst p
      change ‖WithLp.toLp ⊤ x‖ = lpNorm ⊤ x
      rw [lpNorm, if_pos rfl, PiLp.norm_eq_ciSup]
      simp only [Real.norm_eq_abs]
      rw [sSup_range]
    · have hp0 : 0 < p.toReal := by
        exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (zero_lt_one : (0 : ℝ≥0∞) < 1) hp)) hpTop
      change ‖WithLp.toLp p x‖ = lpNorm p x
      rw [lpNorm, if_neg hpTop, PiLp.norm_eq_sum hp0]
      congr 1
  have hdist_e : ∀ x y : E, dist (e x) (e y) = lpNorm p (x - y) := by
    intro x y
    rw [dist_eq_norm]
    have hsub : e x - e y = e (x - y) := by
      change WithLp.toLp p x - WithLp.toLp p y = WithLp.toLp p (x - y)
      rfl
    rw [hsub, hnorm_e]
  have hnormL : ∀ u v : L, lpNorm p (u.ofLp - v.ofLp) = dist u v := by
    intro u v
    rw [← hdist_e u.ofLp v.ofLp]
    congr 1
  have hlpNorm_nonneg : ∀ (q : ℝ≥0∞) (x : E), 0 ≤ lpNorm q x := by
    intro q x
    unfold lpNorm
    split_ifs with hq
    · exact Real.sSup_nonneg (by
        intro y hy
        rcases hy with ⟨j, rfl⟩
        exact abs_nonneg _)
    · apply Real.rpow_nonneg
      apply Finset.sum_nonneg
      intro j _
      exact Real.rpow_nonneg (abs_nonneg _) _
  have hbetaI_nonneg : ∀ (a : ℕ) (b : ℝ) (i : Fin n),
      0 ≤ betaI X Y μ p a b i := by
    intro a b i
    unfold betaI
    apply mul_nonneg
    · exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
    · apply MeasureTheory.integral_nonneg
      intro ω
      apply add_nonneg
      · exact mul_nonneg (pow_nonneg (hlpNorm_nonneg 2 (X i ω)) a)
          (Real.rpow_nonneg (hlpNorm_nonneg p (X i ω)) b)
      · exact mul_nonneg (pow_nonneg (hlpNorm_nonneg 2 (Y i ω)) a)
          (Real.rpow_nonneg (hlpNorm_nonneg p (Y i ω)) b)
  have hbetaBar_nonneg : ∀ (a : ℕ) (b : ℝ),
      0 ≤ betaBar X Y μ p a b := by
    intro a b
    unfold betaBar
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro i _
      exact hbetaI_nonneg a b i
    · positivity
  have hDelta_nonneg : ∀ s : ℝ, 0 ≤ Delta X Y μ k s := by
    intro s
    unfold Delta
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hphi_pos : 0 < phi d p t := by
    unfold phi
    split_ifs with htop hlt
    · have hs : 0 ≤ Real.sqrt (2 * Real.log (2 * (d : ℝ))) := Real.sqrt_nonneg _
      linarith
    · have h1 : 0 ≤ Real.sqrt p.toReal * (d : ℝ) ^ (1 / p.toReal) :=
        mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hdpos _))
      have h2 : 0 < (d : ℝ) ^ (1 / p.toReal - 1 / 2) * t :=
        mul_pos (Real.rpow_pos_of_pos hdpos _) ht
      linarith
    · have h1 : 0 ≤ Real.sqrt p.toReal * (d : ℝ) ^ (1 / p.toReal) :=
        mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hdpos _))
      linarith
  have hGamma_nonneg : ∀ s : ℝ, 0 ≤ s →
      0 ≤ Gamma X Y μ m k γ kell p η s := by
    intro s hs
    unfold Gamma
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro ell hell
    apply mul_nonneg
    · apply mul_nonneg
      · apply div_nonneg
        · exact pow_nonneg (mul_nonneg (by norm_num) hs) _
        · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hη) γ)
      · exact add_nonneg (hbetaBar_nonneg _ _) (hbetaI_nonneg _ _ i)
    · exact Real.sqrt_nonneg _
  let R : ℝ :=
    2 * Real.exp (-(t ^ 2) / 2)
      + (n : ℝ) * betaBar X Y μ p k γ * (phi d p t) ^ k
          / η ^ ((k : ℝ) + γ)
      + Delta X Y μ k (phi d p t / η)
      + Gamma X Y μ m k γ kell p η (phi d p t / η)
  have hF :=
    PaperProofTasks.job_paper_ea6a1692b4c842a79ae9ac972b70baf2.Statlib.Imported.paper_ea6a1692b4c842a79ae9ac972b70baf2
      μ n d hn hd X Y hXmeas hYmeas hXindep hYindep k γ hγ0 hγ1 hmom m hm hmatch
      p hp kell hkell
  have hAbound : ∀ A : Set E, MeasurableSet A →
      μ.real {ω | sumVec X ω ∈ A} -
        μ.real {ω | sumVec Y ω ∈
          PaperProofTasks.job_paper_ea6a1692b4c842a79ae9ac972b70baf2.Statlib.Imported.enlarge
            A p (3 * η)} ≤ R := by
    intro A hA
    exact hF.1 t η ht hη A hA
  have hfirst_pos : 0 < 2 * Real.exp (-(t ^ 2) / 2) :=
    mul_pos (by norm_num) (Real.exp_pos _)
  have hterm2_nonneg :
      0 ≤ (n : ℝ) * betaBar X Y μ p k γ * (phi d p t) ^ k
          / η ^ ((k : ℝ) + γ) := by
    apply div_nonneg
    · apply mul_nonneg
      · apply mul_nonneg
        · positivity
        · exact hbetaBar_nonneg k γ
      · exact pow_nonneg (le_of_lt hphi_pos) k
    · exact Real.rpow_nonneg (le_of_lt hη) _
  have hRpos : 0 < R := by
    have hD0 : 0 ≤ Delta X Y μ k (phi d p t / η) := hDelta_nonneg _
    have hG0 : 0 ≤ Gamma X Y μ m k γ kell p η (phi d p t / η) :=
      hGamma_nonneg _ (div_nonneg (le_of_lt hphi_pos) (le_of_lt hη))
    dsimp [R]
    linarith
  haveI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map hfX_meas.aemeasurable
  haveI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hfY_meas.aemeasurable
  have htightP : ∀ δ : ℝ, 0 < δ →
      ∃ K : Set L, IsCompact K ∧ (1 : ℝ≥0∞) - ENNReal.ofReal δ ≤ P K := by
    intro δ hδ
    have htight : MeasureTheory.IsTightMeasureSet ({P} : Set (Measure L)) :=
      MeasureTheory.isTightMeasureSet_singleton (μ := P)
    rcases (MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight)
        (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ) with ⟨K, hKcomp, hKle⟩
    refine ⟨K, hKcomp, ?_⟩
    have hKc : P Kᶜ ≤ ENNReal.ofReal δ := hKle P (by simp)
    have hKmeas : MeasurableSet K := hKcomp.measurableSet
    have hsum : P K + P Kᶜ = 1 := by
      rw [MeasureTheory.measure_add_measure_compl hKmeas]
      simp
    rw [tsub_le_iff_right]
    calc
      (1 : ℝ≥0∞) = P K + P Kᶜ := hsum.symm
      _ ≤ P K + ENNReal.ofReal δ := add_le_add_right hKc (P K)
  have htightQ : ∀ δ : ℝ, 0 < δ →
      ∃ K : Set L, IsCompact K ∧ (1 : ℝ≥0∞) - ENNReal.ofReal δ ≤ Q K := by
    intro δ hδ
    have htight : MeasureTheory.IsTightMeasureSet ({Q} : Set (Measure L)) :=
      MeasureTheory.isTightMeasureSet_singleton (μ := Q)
    rcases (MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight)
        (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ) with ⟨K, hKcomp, hKle⟩
    refine ⟨K, hKcomp, ?_⟩
    have hKc : Q Kᶜ ≤ ENNReal.ofReal δ := hKle Q (by simp)
    have hKmeas : MeasurableSet K := hKcomp.measurableSet
    have hsum : Q K + Q Kᶜ = 1 := by
      rw [MeasureTheory.measure_add_measure_compl hKmeas]
      simp
    rw [tsub_le_iff_right]
    calc
      (1 : ℝ≥0∞) = Q K + Q Kᶜ := hsum.symm
      _ ≤ Q K + ENNReal.ofReal δ := add_le_add_right hKc (Q K)
  have hcond : ∀ B : Set L, MeasurableSet B →
      P B ≤ Q {y : L | Metric.infDist y B ≤ 3 * η} + ENNReal.ofReal R := by
    intro B hB
    let A : Set E := e ⁻¹' B
    let C : Set L := {y : L | Metric.infDist y B ≤ 3 * η}
    let Xset : Set Ω := {ω | sumVec X ω ∈ A}
    let U : Set Ω :=
      {ω | sumVec Y ω ∈
        PaperProofTasks.job_paper_ea6a1692b4c842a79ae9ac972b70baf2.Statlib.Imported.enlarge
          A p (3 * η)}
    let V : Set Ω := {ω | fY ω ∈ C}
    have hA : MeasurableSet A := hB.preimage e.measurable
    have hCmeas : MeasurableSet C := by
      dsimp [C]
      exact measurableSet_le (Metric.continuous_infDist_pt B).measurable measurable_const
    have hsubset : U ⊆ V := by
      intro ω hω
      dsimp [U, V] at hω ⊢
      unfold PaperProofTasks.job_paper_ea6a1692b4c842a79ae9ac972b70baf2.Statlib.Imported.enlarge at hω
      rcases hω with ⟨a, haA, hdist_lt⟩
      have hmemB : e a ∈ B := haA
      have hdist := Metric.infDist_le_dist_of_mem
        (x := e (sumVec Y ω)) (y := e a) hmemB
      have hdeq : dist (e (sumVec Y ω)) (e a) = lpNorm p (sumVec Y ω - a) :=
        hdist_e _ _
      rw [hdeq] at hdist
      dsimp [C, fY]
      exact le_of_lt (lt_of_le_of_lt hdist hdist_lt)
    have hUmono : μ U ≤ μ V := measure_mono hsubset
    have hrealU : μ.real U ≤ μ.real V := by
      change (μ U).toReal ≤ (μ V).toReal
      exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ V) hUmono
    have hreal_le : μ.real Xset ≤ μ.real V + R := by
      have h1 : μ.real {ω | sumVec X ω ∈ A} - μ.real U ≤ R := hAbound A hA
      have h2 : μ.real Xset - μ.real U ≤ R := by simpa [Xset] using h1
      have h3 : μ.real Xset ≤ R + μ.real U := sub_le_iff_le_add.mp h2
      linarith
    have hPB : P B = μ Xset := by
      dsimp [P]
      rw [Measure.map_apply hfX_meas hB]
      rfl
    have hQC : Q C = μ V := by
      dsimp [Q, V]
      rw [Measure.map_apply hfY_meas hCmeas]
      rfl
    have hofX : ENNReal.ofReal (μ.real Xset) = μ Xset := by
      change ENNReal.ofReal (μ Xset).toReal = μ Xset
      exact ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ Xset)
    have hofV : ENNReal.ofReal (μ.real V) = μ V := by
      change ENNReal.ofReal (μ V).toReal = μ V
      exact ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ V)
    calc
      P B = μ Xset := hPB
      _ = ENNReal.ofReal (μ.real Xset) := hofX.symm
      _ ≤ ENNReal.ofReal (μ.real V + R) := ENNReal.ofReal_le_ofReal hreal_le
      _ = ENNReal.ofReal (μ.real V) + ENNReal.ofReal R := by
          have hnonV : 0 ≤ μ.real V := by
            change 0 ≤ (μ V).toReal
            exact ENNReal.toReal_nonneg
          rw [ENNReal.ofReal_add hnonV (le_of_lt hRpos)]
      _ = μ V + ENNReal.ofReal R := by rw [hofV]
      _ = Q C + ENNReal.ofReal R := by rw [hQC]
      _ = Q {y : L | Metric.infDist y B ≤ 3 * η} + ENNReal.ofReal R := rfl
  have hεpos : 0 < 3 * η := by linarith
  have hStr :
      ∃ (Ω0 : Type u) (m0 : MeasurableSpace Ω0) (μ0 : @Measure Ω0 m0),
        letI : MeasurableSpace Ω0 := m0
        IsProbabilityMeasure μ0 ∧
        ∃ (U V : Ω0 → L),
          Measurable U ∧ Measurable V ∧
          Measure.map U μ0 = P ∧ Measure.map V μ0 = Q ∧
          μ0 {ω : Ω0 | 3 * η < dist (U ω) (V ω)} ≤ ENNReal.ofReal R := by
    exact
      (ext_section_10_3_theorem_8_strassen_s_theorem_4e38c0b2
        P Q htightP htightQ (3 * η) R hεpos hRpos).2 hcond
  rcases hStr with
    ⟨Ω0, m0, μ0, hμ0, U, V, hUmeas, hVmeas, hUmap, hVmap, htail⟩
  letI : MeasurableSpace Ω0 := m0
  haveI : IsProbabilityMeasure μ0 := hμ0
  let S' : Ω0 → Fin d → ℝ := fun ω => e.symm (U ω)
  let T' : Ω0 → Fin d → ℝ := fun ω => e.symm (V ω)
  have hSmeas : Measurable S' := e.symm.measurable.comp hUmeas
  have hTmeas : Measurable T' := e.symm.measurable.comp hVmeas
  have hP_eq : P = Measure.map e (Measure.map (sumVec X) μ) := by
    dsimp [P, fX]
    simpa only [Function.comp_def] using
      (Measure.map_map e.measurable hsumX_meas).symm
  have hQ_eq : Q = Measure.map e (Measure.map (sumVec Y) μ) := by
    dsimp [Q, fY]
    simpa only [Function.comp_def] using
      (Measure.map_map e.measurable hsumY_meas).symm
  have hmapS : Measure.map S' μ0 = Measure.map (sumVec X) μ := by
    change Measure.map (e.symm ∘ U) μ0 = Measure.map (sumVec X) μ
    rw [← Measure.map_map e.symm.measurable hUmeas]
    rw [hUmap, hP_eq, Measure.map_map e.symm.measurable e.measurable]
    have hcomp : e.symm ∘ e = id := by
      funext x
      exact e.symm_apply_apply x
    rw [hcomp]
    simp
  have hmapT : Measure.map T' μ0 = Measure.map (sumVec Y) μ := by
    change Measure.map (e.symm ∘ V) μ0 = Measure.map (sumVec Y) μ
    rw [← Measure.map_map e.symm.measurable hVmeas]
    rw [hVmap, hQ_eq, Measure.map_map e.symm.measurable e.measurable]
    have hcomp : e.symm ∘ e = id := by
      funext y
      exact e.symm_apply_apply y
    rw [hcomp]
    simp
  have hIdS : IdentDistrib S' (sumVec X) μ0 μ :=
    { aemeasurable_fst := hSmeas.aemeasurable
      aemeasurable_snd := hsumX_meas.aemeasurable
      map_eq := hmapS }
  have hIdT : IdentDistrib T' (sumVec Y) μ0 μ :=
    { aemeasurable_fst := hTmeas.aemeasurable
      aemeasurable_snd := hsumY_meas.aemeasurable
      map_eq := hmapT }
  have htail_real :
      μ0.real {ω : Ω0 | 3 * η < lpNorm p (S' ω - T' ω)} ≤ R := by
    have hset :
        {ω : Ω0 | 3 * η < lpNorm p (S' ω - T' ω)} =
          {ω : Ω0 | 3 * η < dist (U ω) (V ω)} := by
      ext ω
      change 3 * η < lpNorm p ((U ω).ofLp - (V ω).ofLp) ↔
        3 * η < dist (U ω) (V ω)
      rw [hnormL (U ω) (V ω)]
    rw [hset]
    change (μ0 {ω : Ω0 | 3 * η < dist (U ω) (V ω)}).toReal ≤ R
    calc
      (μ0 {ω : Ω0 | 3 * η < dist (U ω) (V ω)}).toReal
          ≤ (ENNReal.ofReal R).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
      _ = R := ENNReal.toReal_ofReal (le_of_lt hRpos)
  refine ⟨Ω0, m0, μ0, ?_⟩
  refine ⟨hμ0, S', T', hSmeas, hTmeas, hIdS, hIdT, ?_⟩
  exact htail_real
  /- @proof-region region.root.c120183cf964 end -/

end Statlib.Imported

