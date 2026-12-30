import Lean
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.Vocabulary
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.Base
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.ProvedNodes.Node_1652564063_1ed9d8d5_295a7f6f
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.ProvedNodes.Node_3981937927_62706ae4_da82aa64
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.ExternalNodes.Node_c4bffab613f5b3f074dc

namespace PaperProofTasks.job_82f50b39_f552_4c55_9de4_7a37fb704426



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_82f50b39_f552_4c55_9de4_7a37fb704426.Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem uniform_quantile_bound_fdc6280a : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (h_atomless : ∀ s : Set Ω, MeasurableSet s → 0 < ν s →
      ∃ t : Set Ω, MeasurableSet t ∧ t ⊆ s ∧ 0 < ν t ∧ ν t < ν s)
    (K : ℕ) (hK : 2 ≤ K)
    (g : unitInterval → EReal) (hg_cont : Continuous g) (hg_mono : StrictMono g)
    (hg_int : IntegrableOn (averagingGeneratorReal g) unitInterval volume)
    (U : Fin K → Ω → unitInterval)
    (hU : ∀ i : Fin K, Measurable (U i) ∧
      Measure.map (fun ω : Ω => (U i ω : ℝ)) ν =
        (ENNReal.ofReal (1 : ℝ))⁻¹ • ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))),
    ∀ a : ℝ, 0 < a → a < 1 →
      (averagingCriticalValue g a : ℝ) ≤
        sSup {t : ℝ | ν.real {ω : Ω |
          (quasiArithmeticPMean g (fun i : Fin K => U i ω) : ℝ) ≤ t} < a} := by
  /- @proof-region region.target-node.session.d249fcb7694476e3 begin -/
  classical
  intro Ω _ ν _ hAtomless K hK g hg_cont hg_mono hg_int U hU a ha ha1
  have hKpos : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  let C := averagingCriticalValue g a
  let f := averagingGeneratorReal g
  let A : ℝ := (∫ u in (0 : ℝ)..a, f u) / a
  obtain ⟨hC0, hCa, hgC, _⟩ := (increasing_calibration_62706ae4 g hg_cont hg_mono hg_int).2 a ha ha1
  change 0 < (C : ℝ) at hC0
  change (C : ℝ) < a at hCa
  change g C = (A : EReal) at hgC
  let q := fun (α : ℝ) (Y : Ω → ℝ) => sSup {t : ℝ | ν.real {ω | Y ω ≤ t} < α}
  have hqset : ∀ (α : ℝ) (Y : Ω → ℝ), 0 < α → α ≤ 1 →
      (∀ ω, 0 ≤ Y ω) → (∀ ω, Y ω ≤ 1) →
      {t : ℝ | ν.real {ω | Y ω ≤ t} < α}.Nonempty ∧
      BddAbove {t : ℝ | ν.real {ω | Y ω ≤ t} < α} := by
    intro α Y hα hα1 hY0 hY1
    constructor
    · refine ⟨-1, ?_⟩
      change ν.real {ω | Y ω ≤ -1} < α
      have he : {ω | Y ω ≤ -1} = ∅ := by
        ext ω
        simpa using (show ¬ Y ω ≤ -1 by linarith [hY0 ω])
      rwa [he, measureReal_empty]
    · refine ⟨1, ?_⟩
      intro t ht
      change ν.real {ω | Y ω ≤ t} < α at ht
      change t ≤ 1
      by_contra! hn
      have he : {ω | Y ω ≤ t} = Set.univ := by
        ext ω
        simp [le_trans (hY1 ω) hn.le]
      rw [he, probReal_univ] at ht
      exact (not_lt_of_ge hα1) ht
  have hq0 : ∀ (α : ℝ) (Y : Ω → ℝ), 0 < α → α ≤ 1 →
      (∀ ω, 0 ≤ Y ω) → (∀ ω, Y ω ≤ 1) → 0 ≤ q α Y := by
    intro α Y hα hα1 hY0 hY1
    change 0 ≤ sSup {t : ℝ | ν.real {ω | Y ω ≤ t} < α}
    by_contra! hn
    obtain ⟨t, hqt, ht0⟩ := exists_between hn
    have he : {ω | Y ω ≤ t} = ∅ := by
      ext ω
      simpa using (show ¬ Y ω ≤ t by linarith [hY0 ω])
    have ht : t ∈ {t : ℝ | ν.real {ω | Y ω ≤ t} < α} := by
      change ν.real {ω | Y ω ≤ t} < α
      rwa [he, measureReal_empty]
    exact (not_lt_of_ge (le_csSup (hqset α Y hα hα1 hY0 hY1).2 ht)) hqt
  let D := fun b : ℝ => {V : Fin K → Ω → unitInterval | ∀ i : Fin K,
    Measurable (V i) ∧ Measure.map (fun ω => (V i ω : ℝ)) ν =
      (ENNReal.ofReal b)⁻¹ • ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) b))}
  have hDu : U ∈ D 1 := hU
  have hIntTr : Integrable f ((ENNReal.ofReal a)⁻¹ • ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) a))) := by
    have hrs : Set.Icc (0 : ℝ) a ⊆ unitInterval := fun x hx => ⟨hx.1, hx.2.trans ha1.le⟩
    have hh : Integrable f ((volume : Measure ℝ).restrict unitInterval) := hg_int
    apply Integrable.smul_measure (hh.mono_measure (Measure.restrict_mono hrs le_rfl))
    apply ENNReal.inv_ne_top.mpr
    simpa using ha
  have hExp : ∀ V ∈ D a, ∀ i : Fin K,
      Integrable (fun ω => f (V i ω : ℝ)) ν ∧ (∫ ω, f (V i ω : ℝ) ∂ν) = A := by
    intro V hV i
    have hi := hV i
    have hm := hi.1.subtype_coe.aemeasurable (μ := ν)
    have hfin : Integrable f (Measure.map (fun ω => (V i ω : ℝ)) ν) := by
      rwa [hi.2]
    refine ⟨(integrable_map_measure hfin.aestronglyMeasurable hm).mp hfin, ?_⟩
    rw [← integral_map hm hfin.aestronglyMeasurable, hi.2, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le]
    unfold A
    rw [intervalIntegral.integral_of_le ha.le, ← integral_Icc_eq_integral_Ioc]
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  let w : Fin K → ℝ := fun _ => (K : ℝ)⁻¹
  have hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    exact ⟨by positivity, by simpa [w, one_div] using (show 1 / (K : ℝ) ≤ 1 by
      exact (div_le_iff₀ hKr).2 (by simpa using hk1))⟩
  have hws : ∑ i, w i = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, ne_of_gt hKr]
  let S := fun (V : Fin K → Ω → unitInterval) ω => ∑ i, w i * f (V i ω : ℝ)
  let T := fun (V : Fin K → Ω → unitInterval) ω =>
    (Function.invFun g ((∑ i, w i * (g (V i ω)).toReal : ℝ) : EReal) : unitInterval)
  let M := fun (V : Fin K → Ω → unitInterval) ω => quasiArithmeticPMean g (fun i => V i ω)
  have hSInt : ∀ V ∈ D a, Integrable (S V) ν := by
    intro V hV
    exact integrable_finset_sum _ (fun i _ => (hExp V hV i).1.const_mul (w i))
  have hSExp : ∀ V ∈ D a, (∫ ω, S V ω ∂ν) = A := by
    intro V hV
    unfold S
    rw [integral_finset_sum _ (fun i _ => (hExp V hV i).1.const_mul (w i))]
    simp_rw [integral_const_mul, (hExp V hV _).2]
    rw [← Finset.sum_mul, hws, one_mul]
  have hEq := ExternalRevision_127e04825133495da6295b0634f09e428fa3bf07e31062902147f5869c941875.citation
    ν hAtomless K hK w hw hws g hg_cont hg_mono hg_int a ha ha1
  change sInf ((fun V => q a (fun ω => (T V ω : ℝ))) '' D 1) =
    sInf ((fun V => q 1 (fun ω => (T V ω : ℝ))) '' D a) at hEq
  have hInside : ∀ b, ∀ V ∈ D b, ∀ᵐ ω ∂ν, ∀ i,
      0 < (V i ω : ℝ) ∧ (V i ω : ℝ) < 1 := by
    intro b V hV
    apply ae_all_iff.mpr
    intro i
    have hs : ∀ r : ℝ, ν ((fun ω => (V i ω : ℝ)) ⁻¹' {r}) = 0 := by
      intro r
      rw [← Measure.map_apply (hV i).1.subtype_coe (measurableSet_singleton r),
        (hV i).2, Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton r)]
      have hz : (volume : Measure ℝ) ({r} ∩ Set.Icc 0 b) = 0 :=
        measure_mono_null (fun _ hx => hx.1) (by simp)
      simp [hz]
    have hn : ∀ r : ℝ, ∀ᵐ ω ∂ν, (V i ω : ℝ) ≠ r := by
      intro r
      rw [ae_iff]
      simpa using hs r
    filter_upwards [hn 0, hn 1] with ω h0 h1
    exact ⟨lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm h0),
      lt_of_le_of_ne (unitInterval.le_one _) h1⟩
  have hFinite : ∀ x : unitInterval, 0 < (x : ℝ) → (x : ℝ) < 1 →
      g x ≠ ⊤ ∧ g x ≠ ⊥ := by
    intro x hx0 hx1
    have hb := hg_mono (show (⟨0, by simp [unitInterval]⟩ : unitInterval) < x from hx0)
    have ht := hg_mono (show x < (⟨1, by simp [unitInterval]⟩ : unitInterval) from hx1)
    exact ⟨fun he => by simp [he] at ht, fun he => by simp [he] at hb⟩
  have hGen := (canonical_mean_order_1ed9d8d5 K hKpos g hg_cont (Or.inl hg_mono)).2.2
  have hIdentity : ∀ b, ∀ V ∈ D b, ∀ᵐ ω ∂ν,
      g (M V ω) = (S V ω : EReal) ∧ T V ω = M V ω := by
    intro b V hV
    filter_upwards [hInside b V hV] with ω hω
    have hnTop : ¬ ∃ i : Fin K, g (V i ω) = ⊤ := by
      rintro ⟨i, hi⟩
      exact (hFinite _ (hω i).1 (hω i).2).1 hi
    have hnBot : ¬ ∃ i : Fin K, g (V i ω) = ⊥ := by
      rintro ⟨i, hi⟩
      exact (hFinite _ (hω i).1 (hω i).2).2 hi
    have hS : S V ω = (∑ i, (g (V i ω)).toReal) / (K : ℝ) := by
      simp only [S, w, f, averagingGeneratorReal, dif_pos (V _ _).property]
      rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
    have hi : g (M V ω) = (S V ω : EReal) := by
      change g (quasiArithmeticPMean g (fun i => V i ω)) = _
      rw [hGen, hS]
      simp [averagingERealMean, hnTop, hnBot]
    refine ⟨hi, ?_⟩
    change Function.invFun g ((∑ i, w i * (g (V i ω)).toReal : ℝ) : EReal) = _
    have hs : (∑ i, w i * (g (V i ω)).toReal : ℝ) = S V ω := by
      simp only [S, f, averagingGeneratorReal, dif_pos (V _ _).property]
    rw [hs, ← hi]
    exact Function.leftInverse_invFun hg_mono.injective _
  have hQuant : ∀ b, ∀ V ∈ D b, ∀ α : ℝ,
      q α (fun ω => (T V ω : ℝ)) = q α (fun ω => (M V ω : ℝ)) := by
    intro b V hV α
    unfold q
    congr 1
    ext t
    have hset : {ω | (T V ω : ℝ) ≤ t} =ᶠ[ae ν] {ω | (M V ω : ℝ) ≤ t} := by
      filter_upwards [hIdentity b V hV] with ω hω
      change ((T V ω : ℝ) ≤ t) = ((M V ω : ℝ) ≤ t)
      rw [hω.2]
    change (ν.real {ω | (T V ω : ℝ) ≤ t} < α) ↔ (ν.real {ω | (M V ω : ℝ) ≤ t} < α)
    rw [measureReal_congr hset]
  have hTrunc : ∀ V ∈ D a, (C : ℝ) ≤ q 1 (fun ω => (T V ω : ℝ)) := by
    intro V hV
    let Y := fun ω => (M V ω : ℝ)
    rw [hQuant a V hV 1]
    by_contra! hlt
    obtain ⟨t, hqt, htC⟩ := exists_between hlt
    have ht0 : 0 < t := (hq0 1 Y zero_lt_one le_rfl
      (fun ω => unitInterval.nonneg _) (fun ω => unitInterval.le_one _)).trans_lt hqt
    have ht1 : t < 1 := htC.trans (hCa.trans ha1)
    let x : unitInterval := ⟨t, ht0.le, ht1.le⟩
    have hnot : ¬ ν.real {ω | Y ω ≤ t} < 1 := by
      intro hmem
      have hle : t ≤ q 1 Y := le_csSup (hqset 1 Y zero_lt_one le_rfl
          (fun ω => unitInterval.nonneg _) (fun ω => unitInterval.le_one _)).2 hmem
      exact (not_lt_of_ge hle) hqt
    have hY : Measurable Y := by
      have hm := (canonical_mean_order_1ed9d8d5 K hKpos g hg_cont (Or.inl hg_mono)).1
      exact (hm.comp (measurable_pi_lambda _ (fun i => (hV i).1))).subtype_coe
    have hE : MeasurableSet {ω | Y ω ≤ t} := measurableSet_le hY measurable_const
    have hleAE : ∀ᵐ ω ∂ν, Y ω ≤ t := by
      rw [ae_iff]
      have hz : ν.real ({ω | Y ω ≤ t}ᶜ) = 0 := by
        rw [measureReal_compl hE, probReal_univ]
        have hμ : ν.real {ω | Y ω ≤ t} ≤ 1 := by
          rw [← probReal_univ (μ := ν)]
          exact measureReal_mono (Set.subset_univ _)
        linarith
      exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
    have hfinite := hFinite x ht0 ht1
    have hcoe := EReal.coe_toReal hfinite.1 hfinite.2
    have hstrict : (g x).toReal < A := by
      apply EReal.coe_lt_coe_iff.mp
      rw [hcoe, ← hgC]
      exact hg_mono (show x < C from htC)
    have hbound : S V ≤ᶠ[ae ν] fun _ => (g x).toReal := by
      filter_upwards [hleAE, hIdentity a V hV] with ω hω hid
      apply EReal.coe_le_coe_iff.mp
      rw [← hid.1, hcoe]
      exact hg_mono.monotone (show M V ω ≤ x from hω)
    have hle := integral_mono_ae (hSInt V hV) (integrable_const ((g x).toReal)) hbound
    rw [hSExp V hV, integral_const, probReal_univ, one_smul] at hle
    exact (not_lt_of_ge hle) hstrict
  let V : Fin K → Ω → unitInterval := fun i ω => ⟨a * (U i ω : ℝ),
    mul_nonneg ha.le (unitInterval.nonneg _),
    (mul_le_of_le_one_right ha.le (unitInterval.le_one _)).trans ha1.le⟩
  have hmul : Measurable (fun x : ℝ => a * x) := measurable_const.mul measurable_id
  have hme : MeasurableEmbedding (fun x : ℝ => a * x) := by
    rw [← Homeomorph.coe_mulLeft₀ a (ne_of_gt ha)]
    exact (Homeomorph.mulLeft₀ a (ne_of_gt ha)).measurableEmbedding
  have hpre : (fun x : ℝ => a * x) ⁻¹' Set.Icc 0 a = Set.Icc 0 1 := by
    ext x
    change (0 ≤ a * x ∧ a * x ≤ a) ↔ (0 ≤ x ∧ x ≤ 1)
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · by_contra! hn
        exact (not_lt_of_ge hx.1) (mul_neg_of_pos_of_neg ha hn)
      · by_contra! hn
        have hh : a * 1 < a * x := mul_lt_mul_of_pos_left hn ha
        linarith [hx.2]
    · exact fun hx => ⟨mul_nonneg ha.le hx.1, mul_le_of_le_one_right ha.le hx.2⟩
  have hV : V ∈ D a := by
    intro i
    refine ⟨(hmul.comp (hU i).1.subtype_coe).subtype_mk, ?_⟩
    change Measure.map ((fun x : ℝ => a * x) ∘ (fun ω => (U i ω : ℝ))) ν = _
    rw [← Measure.map_map hmul (hU i).1.subtype_coe, (hU i).2]
    simp only [ENNReal.ofReal_one, inv_one, one_smul]
    rw [← hpre, ← hme.restrict_map, Real.map_volume_mul_left (ne_of_gt ha),
      Measure.restrict_smul, abs_of_pos (inv_pos.mpr ha), ENNReal.ofReal_inv_of_pos ha]
  have hbdd : BddBelow ((fun V => q a (fun ω => (T V ω : ℝ))) '' D 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨W, _, rfl⟩
    exact hq0 a _ ha ha1.le (fun ω => unitInterval.nonneg _) (fun ω => unitInterval.le_one _)
  have hlo : (C : ℝ) ≤ sInf ((fun V => q 1 (fun ω => (T V ω : ℝ))) '' D a) := by
    refine le_csInf ?_ ?_
    · exact ⟨q 1 (fun ω => (T V ω : ℝ)), Set.mem_image_of_mem _ hV⟩
    · rintro _ ⟨W, hW, rfl⟩
      exact hTrunc W hW
  change (C : ℝ) ≤ q a (fun ω => (M U ω : ℝ))
  rw [← hQuant 1 U hDu a]
  exact hlo.trans (hEq ▸ csInf_le hbdd ⟨U, hDu, rfl⟩)
  /- @proof-region region.target-node.session.d249fcb7694476e3 end -/

end Statlib.Imported

