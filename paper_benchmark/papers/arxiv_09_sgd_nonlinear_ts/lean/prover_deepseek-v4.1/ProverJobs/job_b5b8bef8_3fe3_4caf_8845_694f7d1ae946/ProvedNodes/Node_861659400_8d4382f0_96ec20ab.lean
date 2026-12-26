import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_1038306715_17a6a92c_21ac6f4c
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_3141777471_926af468_c0b1e94b
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_3591603567_9c40bb66_7ef14534
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_3970382865_2dfa5d84_52674bff
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ExternalNodes.Node_6731a8a286bacdd6fa65

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946





open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem stationary_bias_8d4382f0 : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (H : Vec d → 𝒳 → Vec d)
    (hH_meas : Measurable (fun q : Vec d × 𝒳 => H q.1 q.2))
    (θs : Vec d)
    (hH_int : ∀ θ : Vec d, Integrable (fun x : 𝒳 => H θ x) ν)
    (μ : ℝ) (hμ_pos : 0 < μ)
    (hμ_conv : ∀ θ θ' : Vec d,
      μ * ‖θ - θ'‖ ^ (2 : ℕ) ≤
        inner ℝ (meanGrad ν H θ - meanGrad ν H θ') (θ - θ'))
    (p : ℝ) (hp : 2 ≤ p)
    (hp_moment : eLpNorm (fun x : 𝒳 => H θs x) (ENNReal.ofReal p) ν < ⊤)
    (L : ℝ) (hL_pos : 0 < L)
    (hL_lip : ∀ θ θ' : Vec d,
      eLpNorm (fun x : 𝒳 => H θ x - H θ' x) (ENNReal.ofReal p) ν
        ≤ ENNReal.ofReal (L * ‖θ - θ'‖))
    (hm_zero : meanGrad ν H θs = 0),
    ∃ C γ0 : ℝ, 0 < C ∧ 0 < γ0 ∧
      ∀ γ : ℝ, 0 < γ → γ < γ0 → γ < gammaBound p μ L →
        ∀ π : Measure (Vec d), IsStationary ν H γ π →
          eLpNorm (fun y : Vec d => y - θs) (ENNReal.ofReal p) π
            ≤ ENNReal.ofReal (Real.sqrt (C * γ)) := by
  /- @proof-region region.target-node.session.498c4b59bb870e85 begin -/
  intro d hd 𝒳 _ ν _ H hH_meas θs hH_int μ hμ_pos hμ_conv p hp hp_moment L hL_pos hL_lip hm_zero
  have hμ : 0 < μ := hμ_pos
  have hμ_mono := hμ_conv
  have hσ := hp_moment
  have hL : 0 < L := hL_pos
  have hmean_zero : meanGrad ν H θs = 0 := hm_zero
  let σs : ℝ := (eLpNorm (fun x : 𝒳 => H θs x) (ENNReal.ofReal p) ν).toReal
  let C : ℝ := max 1 (3 * (p - 1) * σs ^ 2 / μ)
  let γ0 : ℝ := μ / ((6 * p - 5) * L ^ 2)
  have h6 : 0 < 6 * p - 5 := by linarith
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hγ0 : 0 < γ0 := div_pos hμ (mul_pos h6 hL2)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  refine ⟨C, γ0, hC, hγ0, ?_⟩
  intro γ hγ hγγ0 hγbound π hπ
  have hm_lip : ∀ θ θ' : Vec d,
      ‖meanGrad ν H θ - meanGrad ν H θ'‖ ≤ L * ‖θ - θ'‖ := by
    intro θ θ'
    let f : 𝒳 → Vec d := fun x => H θ x - H θ' x
    have hf_int : Integrable f ν := (hH_int θ).sub (hH_int θ')
    have hf_ae : AEStronglyMeasurable f ν := hf_int.aestronglyMeasurable
    have h1p : (1 : ENNReal) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h_e := eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := f) h1p hf_ae
    have h_le : eLpNorm f 1 ν ≤ ENNReal.ofReal (L * ‖θ - θ'‖) :=
      le_trans h_e (hL_lip θ θ')
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm hf_int] at h_le
    have hLnn : 0 ≤ L * ‖θ - θ'‖ := mul_nonneg hL.le (norm_nonneg _)
    have h_int_le : ∫ x, ‖f x‖ ∂ν ≤ L * ‖θ - θ'‖ :=
      (ENNReal.ofReal_le_ofReal_iff hLnn).mp h_le
    have h_int_sub : (∫ x, f x ∂ν) = meanGrad ν H θ - meanGrad ν H θ' := by
      simp [f, meanGrad, integral_sub (hH_int θ) (hH_int θ')]
    calc
      ‖meanGrad ν H θ - meanGrad ν H θ'‖ = ‖∫ x, f x ∂ν‖ := by rw [h_int_sub]
      _ ≤ ∫ x, ‖f x‖ ∂ν := norm_integral_le_integral_norm f
      _ ≤ L * ‖θ - θ'‖ := h_int_le
  have hμL : μ ≤ L := by
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨v, hv⟩ : ∃ v : Vec d, v ≠ 0 := exists_ne (0 : Vec d)
    have h1 : μ * ‖v‖ ^ (2 : ℕ) ≤
        ‖meanGrad ν H v - meanGrad ν H 0‖ * ‖v‖ := by
      calc
        μ * ‖v‖ ^ (2 : ℕ) ≤
            inner ℝ (meanGrad ν H v - meanGrad ν H 0) (v - 0) := by
          simpa using hμ_mono v 0
        _ ≤ |inner ℝ (meanGrad ν H v - meanGrad ν H 0) (v - 0)| :=
          le_abs_self _
        _ ≤ ‖meanGrad ν H v - meanGrad ν H 0‖ * ‖v - 0‖ :=
          abs_real_inner_le_norm _ _
        _ = ‖meanGrad ν H v - meanGrad ν H 0‖ * ‖v‖ := by simp
    have h2 : ‖meanGrad ν H v - meanGrad ν H 0‖ ≤ L * ‖v‖ := by
      simpa using hm_lip v 0
    have h3 : μ * ‖v‖ ^ (2 : ℕ) ≤ L * ‖v‖ ^ (2 : ℕ) := by
      calc
        μ * ‖v‖ ^ (2 : ℕ)
            ≤ ‖meanGrad ν H v - meanGrad ν H 0‖ * ‖v‖ := h1
        _ ≤ (L * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
        _ = L * ‖v‖ ^ (2 : ℕ) := by ring
    have hv2pos : 0 < ‖v‖ ^ (2 : ℕ) :=
      sq_pos_of_pos (norm_pos_iff.mpr hv)
    nlinarith [h3, hv2pos]
  have hstep := step_size_range_926af468 p μ L (by linarith) hμ hL hμL
  have hstat_unique : ∃ π0 : Measure (Vec d),
      IsProbabilityMeasure π0 ∧ pushForwardStep ν H γ π0 = π0 ∧
      (∀ π' : Measure (Vec d), IsStationary ν H γ π' → π' = π0) ∧
      pMoment π0 p < ⊤ := by
    let Ω := ℕ → 𝒳
    let μΩ : Measure Ω := Measure.infinitePi (fun _ : ℕ => ν)
    haveI : IsProbabilityMeasure μΩ := by
      dsimp [μΩ]
      infer_instance
    let Y : ℕ → Ω → 𝒳 := fun k ω => ω k
    have hY_indep : iIndepFun Y μΩ := by
      have h := iIndepFun_infinitePi (P := fun _ : ℕ => ν)
        (X := fun _ : ℕ => (id : 𝒳 → 𝒳)) (fun _ => measurable_id)
      simpa [Y, μΩ] using h
    have hY_meas : ∀ k, AEMeasurable (Y k) μΩ := by
      intro k
      exact (measurable_pi_apply k).aemeasurable
    have hY_law : ∀ k, Measure.map (Y k) μΩ = ν := by
      intro k
      simpa [Y, μΩ] using Measure.infinitePi_map_eval (fun _ : ℕ => ν) k
    have hp_pos : 0 < p := by linarith
    have hp1 : 1 < p := by linarith
    have hrho := hstep.2.1 γ hγ hγbound
    let ρ : ℝ := rhoVal p μ L γ
    have hρ0 : 0 ≤ ρ := by
      dsimp [ρ, rhoVal]
      exact Real.rpow_nonneg hrho.1 _
    have hρ1 : ρ < 1 := by
      dsimp [ρ, rhoVal]
      calc
        (rhoPow p μ L γ) ^ (1 / p) < (1 : ℝ) ^ (1 / p) :=
          Real.rpow_lt_rpow hrho.1 hrho.2 (one_div_pos.mpr hp_pos)
        _ = 1 := Real.one_rpow _
    let T : 𝒳 → Vec d → Vec d := fun x θ => sgdUpdate H γ x θ
    have hH_slice_meas : ∀ θ : Vec d, Measurable (fun x : 𝒳 => H θ x) := by
      intro θ
      exact hH_meas.comp (measurable_const.prodMk measurable_id)
    have h_contract : ∀ θ θ' : Vec d,
        eLpNorm (fun x : 𝒳 => T x θ - T x θ') (ENNReal.ofReal p) ν
          ≤ ENNReal.ofReal (ρ * ‖θ - θ'‖) := by
      intro θ θ'
      have hHdiff_meas : Measurable (fun x : 𝒳 => H θ x - H θ' x) :=
        (hH_slice_meas θ).sub (hH_slice_meas θ')
      have hHdiff_mem : MemLp (fun x : 𝒳 => H θ x - H θ' x) (ENNReal.ofReal p) ν := by
        refine ⟨hHdiff_meas.aestronglyMeasurable, ?_⟩
        exact lt_of_le_of_lt (hL_lip θ θ') ENNReal.ofReal_lt_top
      have hsum_mem := (memLp_const (μ := ν) (p := ENNReal.ofReal p) (θ - θ')).add
        (hHdiff_mem.const_smul (-γ))
      have hupd_mem : MemLp (fun x : 𝒳 => T x θ - T x θ') (ENNReal.ofReal p) ν := by
        convert hsum_mem using 1
        ext x
        simp [T, sgdUpdate, sub_eq_add_neg]
        ring
      have hpof_ne_zero : ENNReal.ofReal p ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr hp_pos)
      have hpof_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
      have hint := one_step_contraction_9c40bb66 hd ν H hH_meas p hp1 hH_int μ hμ
        hμ_mono L hL hL_lip γ hγ θ θ'
      have hint' : ∫ x : 𝒳, ‖T x θ - T x θ'‖ ^ p ∂ν
          ≤ rhoPow p μ L γ * ‖θ - θ'‖ ^ p := by
        simpa [T] using hint
      have hI_nonneg : 0 ≤ ∫ x : 𝒳, ‖T x θ - T x θ'‖ ^ p ∂ν :=
        integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)
      have hnormpow : (‖θ - θ'‖ ^ p) ^ (1 / p) = ‖θ - θ'‖ := by
        have h1 : (‖θ - θ'‖ ^ p) ^ p⁻¹ = ‖θ - θ'‖ := by
          rw [← Real.rpow_mul (norm_nonneg _)]
          rw [mul_inv_cancel₀ (ne_of_gt hp_pos), Real.rpow_one]
        simpa [one_div] using h1
      have hIroot : (∫ x : 𝒳, ‖T x θ - T x θ'‖ ^ p ∂ν) ^ (1 / p)
          ≤ ρ * ‖θ - θ'‖ := by
        calc
          (∫ x : 𝒳, ‖T x θ - T x θ'‖ ^ p ∂ν) ^ (1 / p)
              ≤ (rhoPow p μ L γ * ‖θ - θ'‖ ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow hI_nonneg hint' (one_div_pos.mpr hp_pos).le
          _ = (rhoPow p μ L γ) ^ (1 / p) * (‖θ - θ'‖ ^ p) ^ (1 / p) := by
            rw [Real.mul_rpow hrho.1 (Real.rpow_nonneg (norm_nonneg _) _)]
          _ = ρ * ‖θ - θ'‖ := by
            rw [hnormpow]
            rfl
      have hreal : (∫ x : 𝒳, ‖T x θ - T x θ'‖ ^ p ∂ν) ^ p⁻¹ ≤ ρ * ‖θ - θ'‖ := by
        simpa [one_div] using hIroot
      rw [MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm hpof_ne_zero hpof_ne_top hupd_mem]
      simp only [ENNReal.toReal_ofReal hp_pos.le]
      exact ENNReal.ofReal_le_ofReal hreal
    have hT_meas : Measurable (fun q : 𝒳 × Vec d => T q.1 q.2) := by
      have hHswap : Measurable (fun q : 𝒳 × Vec d => H q.2 q.1) :=
        hH_meas.comp measurable_swap
      exact measurable_snd.sub (hHswap.const_smul γ)
    have h_anchor : ∃ barθ : Vec d,
        eLpNorm (fun ω : Ω => T (Y 0 ω) barθ - barθ) (ENNReal.ofReal p) μΩ < ⊤ := by
      refine ⟨θs, ?_⟩
      let g : 𝒳 → Vec d := fun x => T x θs - θs
      have hg_meas : Measurable g := by
        dsimp [g, T, sgdUpdate]
        exact (measurable_const.sub ((hH_slice_meas θs).const_smul γ)).sub measurable_const
      have hg_ae : AEStronglyMeasurable g ν := hg_meas.aestronglyMeasurable
      have hg_eq_smul : g = (-γ) • (fun x : 𝒳 => H θs x) := by
        ext x
        simp [g, T, sgdUpdate]
      have hg_fin : eLpNorm g (ENNReal.ofReal p) ν < ⊤ := by
        rw [hg_eq_smul, eLpNorm_const_smul]
        refine ENNReal.mul_lt_top ?_ hσ
        simp
      have heq : eLpNorm (fun ω : Ω => T (Y 0 ω) θs - θs) (ENNReal.ofReal p) μΩ
          = eLpNorm g (ENNReal.ofReal p) ν := by
        have hg_ae_map : AEStronglyMeasurable g (Measure.map (Y 0) μΩ) := by
          rwa [hY_law 0]
        have hmap := eLpNorm_map_measure (μ := μΩ) (f := Y 0) (g := g)
          (p := ENNReal.ofReal p) hg_ae_map (hY_meas 0)
        rw [hY_law 0] at hmap
        simpa [g, Function.comp] using hmap.symm
      rwa [heq]
    have h_uniq := unique_stationary_law_2dfa5d84 hd ν μΩ T hT_meas Y hY_indep hY_meas
      hY_law p hp1 ρ hρ0 hρ1 h_contract h_anchor
    obtain ⟨π0, hπ0prob, hπ0stat, hπ0uniq, hπ0mom, _⟩ := h_uniq
    refine ⟨π0, hπ0prob, ?_, ?_, hπ0mom⟩
    · simpa [pushForwardStep, T] using hπ0stat
    · intro π' hπ'
      apply hπ0uniq π' hπ'.1
      simpa [pushForwardStep, T] using hπ'.2
  obtain ⟨π0, hπ0prob, hπ0push, hπ0uniq, hπ0mom⟩ := hstat_unique
  have hπ_eq : π = π0 := hπ0uniq π hπ
  have hπmom : pMoment π p < ⊤ := by simpa [hπ_eq] using hπ0mom
  haveI : IsProbabilityMeasure π := hπ.1
  let q : ENNReal := ENNReal.ofReal p
  have hp_pos : 0 < p := by linarith
  have hq_ne0 : q ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hp_pos)
  have hq_ne_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have h_id_eLpNorm : eLpNorm (fun y : Vec d => y) q π < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm hq_ne0 hq_ne_top]
    have hint_eq : (∫⁻ y : Vec d, ‖y‖ₑ ^ q.toReal ∂π) = pMoment π p := by
      rw [show q.toReal = p by simp [q, ENNReal.toReal_ofReal hp_pos.le]]
      rw [pMoment]
      apply lintegral_congr
      intro y
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg y) hp_pos.le
    rw [hint_eq]
    rw [show q.toReal = p by simp [q, ENNReal.toReal_ofReal hp_pos.le]]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp_pos.le) hπmom.ne
  have h_id_mem : MemLp (fun y : Vec d => y) q π :=
    ⟨measurable_id.aestronglyMeasurable, h_id_eLpNorm⟩
  have hg_mem : MemLp (fun y : Vec d => y - θs) q π := by
    simpa using h_id_mem.sub (memLp_const (μ := π) (p := q) θs)
  have hg_fin : eLpNorm (fun y : Vec d => y - θs) q π < ⊤ := hg_mem.eLpNorm_lt_top
  have hm_bound : ∀ y : Vec d, ‖meanGrad ν H y‖ ≤ L * ‖y - θs‖ := by
    intro y
    simpa [hmean_zero] using hm_lip y θs
  have hm_cont : Continuous (meanGrad ν H) := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), ?_⟩
    intro y' hy'
    rw [dist_eq_norm] at hy' ⊢
    calc
      ‖meanGrad ν H y' - meanGrad ν H y‖ ≤ L * ‖y' - y‖ := hm_lip y' y
      _ ≤ (L + 1) * ‖y' - y‖ := by nlinarith [norm_nonneg (y' - y)]
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy' (by linarith)
      _ = ε := by
        field_simp [ne_of_gt (by linarith : 0 < L + 1)]
  have hm_meas : Measurable (meanGrad ν H) := hm_cont.measurable
  have hH_slice_meas : ∀ θ : Vec d, Measurable (fun x : 𝒳 => H θ x) := by
    intro θ
    exact hH_meas.comp (measurable_const.prodMk measurable_id)
  let μP : Measure (Vec d × 𝒳) := π.prod ν
  haveI : IsProbabilityMeasure μP := by
    dsimp [μP]
    infer_instance
  have hmap_fst : Measure.map Prod.fst μP = π := by
    dsimp [μP]
    simpa using (Measure.map_fst_prod (μ := π) (ν := ν))
  have hmap_snd : Measure.map Prod.snd μP = ν := by
    dsimp [μP]
    simpa using (Measure.map_snd_prod (μ := π) (ν := ν))
  let G : Vec d × 𝒳 → Vec d := fun z => z.1 - θs
  have hG_ae : AEStronglyMeasurable G μP :=
    (measurable_fst.sub measurable_const).aestronglyMeasurable
  have hG_fin : eLpNorm G q μP < ⊤ := by
    have hg_ae_map : AEStronglyMeasurable (fun y : Vec d => y - θs)
        (Measure.map Prod.fst μP) := by
      rw [hmap_fst]
      exact hg_mem.aestronglyMeasurable
    have hmap := eLpNorm_map_measure (μ := μP) (f := Prod.fst)
      (g := fun y : Vec d => y - θs) (p := q) hg_ae_map measurable_fst.aemeasurable
    have hG_eq : G = (fun y : Vec d => y - θs) ∘ Prod.fst := rfl
    rw [hG_eq, ← hmap, hmap_fst]
    exact hg_fin
  have hG_mem : MemLp G q μP := ⟨hG_ae, hG_fin⟩
  let V : Vec d × 𝒳 → Vec d := fun z => meanGrad ν H z.1
  have hV_meas : Measurable V := hm_meas.comp measurable_fst
  have hV_eLpNorm_le : eLpNorm V q μP ≤
      ENNReal.ofReal L * eLpNorm G q μP := by
    calc
      eLpNorm V q μP ≤ eLpNorm (fun z : Vec d × 𝒳 => L • G z) q μP := by
        apply eLpNorm_mono
        intro z
        have hb := hm_bound z.1
        simpa [V, G, norm_smul, abs_of_pos hL] using hb
      _ = ‖(L : ℝ)‖ₑ * eLpNorm G q μP :=
        eLpNorm_const_smul L G q μP
      _ = ENNReal.ofReal L * eLpNorm G q μP := by
        rw [Real.enorm_eq_ofReal hL.le]
  have hV_fin : eLpNorm V q μP < ⊤ :=
    lt_of_le_of_lt hV_eLpNorm_le
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_fin)
  have hV_mem : MemLp V q μP := ⟨hV_meas.aestronglyMeasurable, hV_fin⟩
  let W : Vec d × 𝒳 → Vec d := fun z => H θs z.2
  have hW_meas : Measurable W := (hH_slice_meas θs).comp measurable_snd
  have hW_fin : eLpNorm W q μP < ⊤ := by
    have hWν_mem : MemLp (fun x : 𝒳 => H θs x) q ν :=
      ⟨(hH_slice_meas θs).aestronglyMeasurable, hσ⟩
    have hW_ae_map : AEStronglyMeasurable (fun x : 𝒳 => H θs x)
        (Measure.map Prod.snd μP) := by
      rw [hmap_snd]
      exact hWν_mem.aestronglyMeasurable
    have hmap := eLpNorm_map_measure (μ := μP) (f := Prod.snd)
      (g := fun x : 𝒳 => H θs x) (p := q) hW_ae_map measurable_snd.aemeasurable
    have hW_eq : W = (fun x : 𝒳 => H θs x) ∘ Prod.snd := rfl
    rw [hW_eq, ← hmap, hmap_snd]
    exact hWν_mem.eLpNorm_lt_top
  have hW_mem : MemLp W q μP := ⟨hW_meas.aestronglyMeasurable, hW_fin⟩
  let A : Vec d × 𝒳 → Vec d := fun z => z.1 - θs - γ • meanGrad ν H z.1
  have hA_meas : Measurable A := by
    dsimp [A]
    exact (measurable_fst.sub measurable_const).sub (measurable_const.smul (hm_meas.comp measurable_fst))
  have hA_mem : MemLp A q μP := by
    have h := hG_mem.sub (hV_mem.const_smul γ)
    simpa [A, G, V] using h
  have hmG : MeasurableSpace.comap (Prod.fst : Vec d × 𝒳 → Vec d) inferInstance ≤
      (inferInstance : MeasurableSpace (Vec d × 𝒳)) := by
    have hfst : Measurable (Prod.fst : Vec d × 𝒳 → Vec d) := measurable_fst
    exact (measurable_iff_comap_le
      (m₁ := (inferInstance : MeasurableSpace (Vec d × 𝒳)))
      (m₂ := (inferInstance : MeasurableSpace (Vec d)))
      (f := (Prod.fst : Vec d × 𝒳 → Vec d))).mp hfst
  have hA_meas_mG : @Measurable (Vec d × 𝒳) (Vec d)
      (MeasurableSpace.comap (Prod.fst : Vec d × 𝒳 → Vec d) inferInstance)
      (inferInstance : MeasurableSpace (Vec d)) A := by
    have hFA_meas : Measurable (fun y : Vec d => y - θs - γ • meanGrad ν H y) := by
      exact (measurable_id.sub measurable_const).sub
        (measurable_const.smul hm_meas)
    have hfst_mG : @Measurable (Vec d × 𝒳) (Vec d)
        (MeasurableSpace.comap (Prod.fst : Vec d × 𝒳 → Vec d) inferInstance)
        (inferInstance : MeasurableSpace (Vec d)) (fun z : Vec d × 𝒳 => z.1) := by
      exact (measurable_iff_comap_le
        (m₁ := MeasurableSpace.comap (Prod.fst : Vec d × 𝒳 → Vec d) inferInstance)
        (m₂ := (inferInstance : MeasurableSpace (Vec d)))
        (f := (Prod.fst : Vec d × 𝒳 → Vec d))).mpr le_rfl
    exact hFA_meas.comp hfst_mG
  let U : Vec d × 𝒳 → Vec d := fun z => H z.1 z.2 - H θs z.2
  have hU_meas : Measurable U := by
    exact hH_meas.sub ((hH_slice_meas θs).comp measurable_snd)
  have hg_lint_lt : (∫⁻ y : Vec d, ENNReal.ofReal (‖y - θs‖ ^ p) ∂π) < ⊤ := by
    have hg_int_eq : (∫⁻ y : Vec d, ENNReal.ofReal (‖y - θs‖ ^ p) ∂π)
        = ∫⁻ y : Vec d, ‖y - θs‖ₑ ^ p ∂π := by
      apply lintegral_congr
      intro y
      rw [← ofReal_norm_eq_enorm]
      exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (y - θs)) hp_pos.le).symm
    rw [hg_int_eq]
    have h := hg_fin
    rw [eLpNorm_eq_lintegral_rpow_enorm hq_ne0 hq_ne_top] at h
    rw [show q.toReal = p by simp [q, ENNReal.toReal_ofReal hp_pos.le]] at h
    refine lt_top_iff_ne_top.mpr ?_
    intro htop
    have hpow_top : (∫⁻ y : Vec d, ‖y - θs‖ₑ ^ p ∂π) ^ (1 / p) = ⊤ :=
      (ENNReal.rpow_eq_top_iff_of_pos (one_div_pos.mpr hp_pos)).mpr htop
    rw [hpow_top] at h
    exact (lt_irrefl (⊤ : ENNReal)) h
  have hU_mem : MemLp U q μP := by
    refine ⟨hU_meas.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm hq_ne0 hq_ne_top]
    rw [show q.toReal = p by simp [q, ENNReal.toReal_ofReal hp_pos.le]]
    apply ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp_pos.le)
    have hU_lint_eq : (∫⁻ z : Vec d × 𝒳, ‖U z‖ₑ ^ p ∂μP)
        = ∫⁻ y : Vec d, ∫⁻ x : 𝒳, ‖H y x - H θs x‖ₑ ^ p ∂ν ∂π := by
      dsimp [μP, U]
      apply lintegral_prod
      exact (hU_meas.enorm.pow_const p).aemeasurable
    have hinner_le : ∀ y : Vec d,
        (∫⁻ x : 𝒳, ‖H y x - H θs x‖ₑ ^ p ∂ν)
          ≤ ENNReal.ofReal ((L * ‖y - θs‖) ^ p) := by
      intro y
      have h_e := hL_lip y θs
      rw [eLpNorm_eq_lintegral_rpow_enorm hq_ne0 hq_ne_top] at h_e
      rw [show q.toReal = p by simp [q, ENNReal.toReal_ofReal hp_pos.le]] at h_e
      have h_pow := ENNReal.rpow_le_rpow h_e hp_pos.le
      have hleft : ((∫⁻ x : 𝒳, ‖H y x - H θs x‖ₑ ^ p ∂ν) ^ (1 / p)) ^ p
          = ∫⁻ x : 𝒳, ‖H y x - H θs x‖ₑ ^ p ∂ν := by
        rw [← ENNReal.rpow_mul]
        have hmul : (1 / p) * p = 1 := by
          field_simp [ne_of_gt hp_pos]
        rw [hmul, ENNReal.rpow_one]
      have hright : (ENNReal.ofReal (L * ‖y - θs‖)) ^ p
          = ENNReal.ofReal ((L * ‖y - θs‖) ^ p) :=
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hL.le (norm_nonneg _)) hp_pos.le
      rw [hleft, hright] at h_pow
      exact h_pow
    have houter_le : (∫⁻ y : Vec d,
          ∫⁻ x : 𝒳, ‖H y x - H θs x‖ₑ ^ p ∂ν ∂π)
        ≤ ∫⁻ y : Vec d, ENNReal.ofReal ((L * ‖y - θs‖) ^ p) ∂π :=
      lintegral_mono hinner_le
    have houter_eq : (∫⁻ y : Vec d,
          ENNReal.ofReal ((L * ‖y - θs‖) ^ p) ∂π)
        = ENNReal.ofReal (L ^ p) *
            ∫⁻ y : Vec d, ENNReal.ofReal (‖y - θs‖ ^ p) ∂π := by
      have hpoint : ∀ y : Vec d,
          ENNReal.ofReal ((L * ‖y - θs‖) ^ p)
            = ENNReal.ofReal (L ^ p) * ENNReal.ofReal (‖y - θs‖ ^ p) := by
        intro y
        rw [Real.mul_rpow hL.le (norm_nonneg _)]
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hL.le p)]
      simp_rw [hpoint]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have houter_lt : (∫⁻ y : Vec d,
          ENNReal.ofReal ((L * ‖y - θs‖) ^ p) ∂π) < ⊤ := by
      rw [houter_eq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_lint_lt
    rw [hU_lint_eq]
    exact ne_of_lt (lt_of_le_of_lt houter_le houter_lt)
  let B : Vec d × 𝒳 → Vec d := fun z => (-γ) • (H z.1 z.2 - meanGrad ν H z.1)
  have hB_meas : Measurable B := by
    dsimp [B]
    have hVm : Measurable (fun z : Vec d × 𝒳 => meanGrad ν H z.1) :=
      hm_meas.comp measurable_fst
    exact (hH_meas.sub hVm).const_smul (-γ)
  have hB_mem : MemLp B q μP := by
    have huwv : MemLp (U + W - V) q μP := (hU_mem.add hW_mem).sub hV_mem
    have h := huwv.const_smul (-γ)
    convert h using 1
    ext z
    simp [B, U, W, V, sub_eq_add_neg, smul_add, smul_neg, neg_smul]
  have h1q : (1 : ENNReal) ≤ q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hB_int : Integrable B μP := hB_mem.integrable h1q
  have hB_slice_int : ∀ y : Vec d, ∫ x : 𝒳, B (y, x) ∂ν = 0 := by
    intro y
    dsimp [B]
    rw [integral_smul]
    have hsub : ∫ x : 𝒳, (H y x - meanGrad ν H y) ∂ν = 0 := by
      rw [integral_sub (hH_int y) (integrable_const _)]
      simp [meanGrad]
    rw [hsub, smul_zero]
  have hsetint_zero : ∀ s : Set (Vec d × 𝒳),
      MeasurableSet[MeasurableSpace.comap (Prod.fst : Vec d × 𝒳 → Vec d) inferInstance] s →
      μP s < ⊤ → ∫ z in s, B z ∂μP = 0 := by
    intro s hs _
    obtain ⟨t, ht, hpre⟩ :=
      (MeasurableSpace.measurableSet_comap
        (f := (Prod.fst : Vec d × 𝒳 → Vec d))
        (m := (inferInstance : MeasurableSpace (Vec d)))).mp hs
    rw [← hpre]
    have hpre_meas : MeasurableSet ((Prod.fst : Vec d × 𝒳 → Vec d) ⁻¹' t) :=
      measurable_fst ht
    rw [← MeasureTheory.integral_indicator hpre_meas]
    let F : Vec d × 𝒳 → Vec d := ((Prod.fst : Vec d × 𝒳 → Vec d) ⁻¹' t).indicator B
    have hF_int : Integrable F μP := hB_int.indicator hpre_meas
    change ∫ z, F z ∂μP = 0
    rw [MeasureTheory.integral_prod F hF_int]
    have hinner : ∀ y : Vec d,
        ∫ x : 𝒳, F (y, x) ∂ν = 0 := by
      intro y
      by_cases hy : y ∈ t
      · have hF_eq : (fun x : 𝒳 => F (y, x)) = fun x => B (y, x) := by
          ext x
          simp [F, Set.indicator, hy]
        rw [hF_eq]
        exact hB_slice_int y
      · have hF_eq : (fun x : 𝒳 => F (y, x)) = fun _ => (0 : Vec d) := by
          ext x
          simp [F, Set.indicator, hy]
        simp [hF_eq]
    simp_rw [hinner]
    simp
  have hB_cond : condExp (MeasurableSpace.comap (Prod.fst : Vec d × 𝒳 → Vec d) inferInstance)
      μP B =ᵐ[μP] 0 := by
    have hcond := ae_eq_condExp_of_forall_setIntegral_eq
      (μ := μP)
      (m := MeasurableSpace.comap (Prod.fst : Vec d × 𝒳 → Vec d) inferInstance)
      (m₀ := (inferInstance : MeasurableSpace (Vec d × 𝒳)))
      hmG (f := B) (g := fun _ : Vec d × 𝒳 => (0 : Vec d))
      hB_int
      (by
        intro s hs _
        exact (integrable_const (0 : Vec d)).integrableOn)
      (by
        intro s hs hsfin
        rw [integral_zero]
        exact (hsetint_zero s hs hsfin).symm)
      aestronglyMeasurable_const
    exact hcond.symm
  let Ustep : Vec d × 𝒳 → Vec d := fun z => sgdUpdate H γ z.2 z.1
  let S : Vec d × 𝒳 → Vec d := fun z => Ustep z - θs
  have hAB_eq : (fun z : Vec d × 𝒳 => A z + B z) = S := by
    ext z
    simp [A, B, S, Ustep, sgdUpdate, sub_eq_add_neg, smul_add, smul_sub, neg_smul]
    abel
  have hUstep_meas : Measurable Ustep := by
    dsimp [Ustep, sgdUpdate]
    exact measurable_fst.sub (hH_meas.const_smul γ)
  have hmap_step : Measure.map Ustep μP = π := by
    simpa [Ustep, μP, pushForwardStep] using hπ.2
  have hAB_norm_eq : eLpNorm (fun z : Vec d × 𝒳 => A z + B z) q μP =
      eLpNorm (fun y : Vec d => y - θs) q π := by
    have h_ae_map : AEStronglyMeasurable (fun y : Vec d => y - θs)
        (Measure.map Ustep μP) := by
      rw [hmap_step]
      exact hg_mem.aestronglyMeasurable
    have hmap := eLpNorm_map_measure (μ := μP) (f := Ustep)
      (g := fun y : Vec d => y - θs) (p := q) h_ae_map hUstep_meas.aemeasurable
    have hS_eq : S = (fun y : Vec d => y - θs) ∘ Ustep := rfl
    rw [hAB_eq, hS_eq, ← hmap, hmap_step]
  have h_ext := @ExternalRevision_eda2d2c9c6d67746b350100524d19e05124702bef99f67dd476e66f0db63f46b.citation
    d hd (Vec d × 𝒳)
    (inferInstance : MeasurableSpace (Vec d × 𝒳))
    (MeasurableSpace.comap (Prod.fst : Vec d × 𝒳 → Vec d) inferInstance)
    hmG μP inferInstance p hp A B hA_meas_mG hB_meas hA_mem hB_mem hB_cond
  let IA : ℝ := ∫ z : Vec d × 𝒳, ‖A z‖ ^ p ∂μP
  let IB : ℝ := ∫ z : Vec d × 𝒳, ‖B z‖ ^ p ∂μP
  let IS : ℝ := ∫ z : Vec d × 𝒳, ‖A z + B z‖ ^ p ∂μP
  let I0 : ℝ := ∫ y : Vec d, ‖y - θs‖ ^ p ∂π
  let M : ℝ := (eLpNorm (fun y : Vec d => y - θs) q π).toReal
  have hIA_nonneg : 0 ≤ IA :=
    integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have hIB_nonneg : 0 ≤ IB :=
    integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have hIS_nonneg : 0 ≤ IS :=
    integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have hI0_nonneg : 0 ≤ I0 :=
    integral_nonneg (fun y => Real.rpow_nonneg (norm_nonneg _) _)
  have hsum_mem : MemLp (fun z : Vec d × 𝒳 => A z + B z) q μP :=
    hA_mem.add hB_mem
  have hIA_root : eLpNorm A q μP = ENNReal.ofReal (IA ^ p⁻¹) := by
    have h := MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm
      hq_ne0 hq_ne_top hA_mem
    simpa [q, IA, ENNReal.toReal_ofReal hp_pos.le] using h
  have hIB_root : eLpNorm B q μP = ENNReal.ofReal (IB ^ p⁻¹) := by
    have h := MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm
      hq_ne0 hq_ne_top hB_mem
    simpa [q, IB, ENNReal.toReal_ofReal hp_pos.le] using h
  have hIS_root : eLpNorm (fun z : Vec d × 𝒳 => A z + B z) q μP
      = ENNReal.ofReal (IS ^ p⁻¹) := by
    have h := MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm
      hq_ne0 hq_ne_top hsum_mem
    simpa [q, IS, ENNReal.toReal_ofReal hp_pos.le] using h
  have hI0_root : eLpNorm (fun y : Vec d => y - θs) q π
      = ENNReal.ofReal (I0 ^ p⁻¹) := by
    have h := MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm
      hq_ne0 hq_ne_top hg_mem
    simpa [q, I0, ENNReal.toReal_ofReal hp_pos.le] using h
  have hIS_I0_root : IS ^ p⁻¹ = I0 ^ p⁻¹ := by
    have h_eq : ENNReal.ofReal (IS ^ p⁻¹) = ENNReal.ofReal (I0 ^ p⁻¹) := by
      rw [← hIS_root, hAB_norm_eq, hI0_root]
    have hnon1 : 0 ≤ IS ^ p⁻¹ := Real.rpow_nonneg hIS_nonneg _
    have hnon2 : 0 ≤ I0 ^ p⁻¹ := Real.rpow_nonneg hI0_nonneg _
    have h := congrArg ENNReal.toReal h_eq
    simpa [ENNReal.toReal_ofReal hnon1, ENNReal.toReal_ofReal hnon2] using h
  have hIS_eq : IS = I0 := by
    have h1 : (IS ^ p⁻¹) ^ p = IS := by
      rw [← Real.rpow_mul hIS_nonneg]
      have hmul : p⁻¹ * p = 1 := by
        field_simp [ne_of_gt hp_pos]
      rw [hmul, Real.rpow_one]
    have h2 : (I0 ^ p⁻¹) ^ p = I0 := by
      rw [← Real.rpow_mul hI0_nonneg]
      have hmul : p⁻¹ * p = 1 := by
        field_simp [ne_of_gt hp_pos]
      rw [hmul, Real.rpow_one]
    have h := congrArg (fun x : ℝ => x ^ p) hIS_I0_root
    simpa [h1, h2] using h
  have hM_eq : M = I0 ^ p⁻¹ := by
    have hnon : 0 ≤ I0 ^ p⁻¹ := Real.rpow_nonneg hI0_nonneg _
    simp [M, hI0_root, ENNReal.toReal_ofReal hnon]
  have hpow2 : ∀ x : ℝ, 0 ≤ x → x ^ ((2 : ℝ) / p) = (x ^ p⁻¹) ^ (2 : ℕ) := by
    intro x hx
    have h2 : (2 : ℝ) / p = p⁻¹ * 2 := by
      field_simp [ne_of_gt hp_pos]
    calc
      x ^ ((2 : ℝ) / p) = x ^ (p⁻¹ * (2 : ℝ)) := by rw [h2]
      _ = (x ^ p⁻¹) ^ (2 : ℝ) := Real.rpow_mul hx p⁻¹ 2
      _ = (x ^ p⁻¹) ^ (2 : ℕ) := by rw [Real.rpow_two]
  have h_ext_norm : M ^ (2 : ℕ) ≤
      (IA ^ p⁻¹) ^ (2 : ℕ) + (p - 1) * (IB ^ p⁻¹) ^ (2 : ℕ) := by
    have h := h_ext
    rw [hpow2 IS hIS_nonneg, hpow2 IA hIA_nonneg,
      hpow2 IB hIB_nonneg, hIS_eq, ← hM_eq] at h
    exact h
  have hG_norm_eq : eLpNorm G q μP = eLpNorm (fun y : Vec d => y - θs) q π := by
    have hg_ae_map : AEStronglyMeasurable (fun y : Vec d => y - θs)
        (Measure.map Prod.fst μP) := by
      rw [hmap_fst]
      exact hg_mem.aestronglyMeasurable
    have hmap := eLpNorm_map_measure (μ := μP) (f := Prod.fst)
      (g := fun y : Vec d => y - θs) (p := q) hg_ae_map measurable_fst.aemeasurable
    have hG_eq : G = (fun y : Vec d => y - θs) ∘ Prod.fst := rfl
    rw [hG_eq, ← hmap, hmap_fst]
  let c : ℝ := 1 - 2 * γ * μ + γ ^ (2 : ℕ) * L ^ (2 : ℕ)
  have hDpos : 0 < (6 * p - 5) * L ^ 2 := mul_pos h6 hL2
  have hγγ0' : γ < μ / ((6 * p - 5) * L ^ 2) := by simpa [γ0] using hγγ0
  have hγD : γ * ((6 * p - 5) * L ^ 2) < μ := (lt_div_iff₀ hDpos).mp hγγ0'
  have hDge : 6 * L ^ 2 ≤ (6 * p - 5) * L ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)
  have hγ6L2 : γ * (6 * L ^ 2) < L := by
    have h1 : γ * (6 * L ^ 2) ≤ γ * ((6 * p - 5) * L ^ 2) :=
      mul_le_mul_of_nonneg_left hDge hγ.le
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hγD hμL)
  have hγ6L : γ * (6 * L) < 1 := by
    have hdiv : γ * (6 * L ^ 2) / L < 1 := by
      rw [div_lt_iff₀ hL]
      simpa using hγ6L2
    field_simp [ne_of_gt hL] at hdiv
    simpa [mul_assoc] using hdiv
  have hγL_lt : γ * L < 1 := by nlinarith [hγ6L, hγ, hL]
  have hc_pos : 0 < c := by
    have h1 : 0 < 1 - γ * L := by linarith
    have hsq : 0 < (1 - γ * L) ^ (2 : ℕ) := sq_pos_of_pos h1
    have hdiff : (1 - γ * L) ^ (2 : ℕ) ≤ c := by
      dsimp [c]
      have hnon : 0 ≤ γ * (L - μ) := mul_nonneg hγ.le (sub_nonneg.mpr hμL)
      nlinarith [hnon]
    exact lt_of_lt_of_le hsq hdiff
  have hA_point : ∀ z : Vec d × 𝒳, ‖A z‖ ≤ Real.sqrt c * ‖G z‖ := by
    intro z
    have hinner0 := hμ_mono z.1 θs
    have hinner_ge : μ * ‖z.1 - θs‖ ^ (2 : ℕ) ≤
        inner ℝ (meanGrad ν H z.1) (z.1 - θs) := by
      simpa [hmean_zero] using hinner0
    have hinner_symm : μ * ‖z.1 - θs‖ ^ (2 : ℕ) ≤
        inner ℝ (z.1 - θs) (meanGrad ν H z.1) := by
      rw [real_inner_comm]
      exact hinner_ge
    have hm2 : ‖meanGrad ν H z.1‖ ^ (2 : ℕ) ≤
        L ^ (2 : ℕ) * ‖z.1 - θs‖ ^ (2 : ℕ) := by
      have hs := pow_le_pow_left₀ (norm_nonneg (meanGrad ν H z.1)) (hm_bound z.1) 2
      simpa [mul_pow] using hs
    have hAsq_eq : ‖A z‖ ^ (2 : ℕ) =
        ‖z.1 - θs‖ ^ (2 : ℕ)
          - 2 * γ * inner ℝ (z.1 - θs) (meanGrad ν H z.1)
          + γ ^ (2 : ℕ) * ‖meanGrad ν H z.1‖ ^ (2 : ℕ) := by
      dsimp [A]
      rw [norm_sub_sq_real, norm_smul, inner_smul_right]
      simp [Real.norm_eq_abs, abs_of_pos hγ]
      ring
    have hAsq_le : ‖A z‖ ^ (2 : ℕ) ≤ c * ‖G z‖ ^ (2 : ℕ) := by
      calc
        ‖A z‖ ^ (2 : ℕ)
            = ‖z.1 - θs‖ ^ (2 : ℕ)
                - 2 * γ * inner ℝ (z.1 - θs) (meanGrad ν H z.1)
                + γ ^ (2 : ℕ) * ‖meanGrad ν H z.1‖ ^ (2 : ℕ) := hAsq_eq
        _ ≤ c * ‖G z‖ ^ (2 : ℕ) := by
          dsimp [c, G]
          nlinarith [hinner_symm, hm2, hγ, sq_nonneg γ]
    have hsq : ‖A z‖ ^ (2 : ℕ) ≤
        (Real.sqrt c * ‖G z‖) ^ (2 : ℕ) := by
      rw [mul_pow, Real.sq_sqrt hc_pos.le]
      exact hAsq_le
    have hle_abs := (sq_le_sq).mp hsq
    simpa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] using hle_abs
  have hA_eLpNorm_le : eLpNorm A q μP ≤
      ENNReal.ofReal (Real.sqrt c) * eLpNorm G q μP := by
    calc
      eLpNorm A q μP ≤ eLpNorm (fun z : Vec d × 𝒳 => Real.sqrt c • G z) q μP := by
        apply eLpNorm_mono
        intro z
        have h := hA_point z
        simpa [norm_smul, abs_of_nonneg (Real.sqrt_nonneg c)] using h
      _ = ‖(Real.sqrt c : ℝ)‖ₑ * eLpNorm G q μP :=
        eLpNorm_const_smul (Real.sqrt c) G q μP
      _ = ENNReal.ofReal (Real.sqrt c) * eLpNorm G q μP := by
        rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg c)]
  have hIA_le : IA ^ p⁻¹ ≤ Real.sqrt c * M := by
    have hIA_real : IA ^ p⁻¹ = (eLpNorm A q μP).toReal := by
      rw [hIA_root]
      exact (ENNReal.toReal_ofReal (Real.rpow_nonneg hIA_nonneg _)).symm
    have hRHS_fin : (ENNReal.ofReal (Real.sqrt c) * eLpNorm G q μP) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_fin
    calc
      IA ^ p⁻¹ = (eLpNorm A q μP).toReal := hIA_real
      _ ≤ (ENNReal.ofReal (Real.sqrt c) * eLpNorm G q μP).toReal :=
        ENNReal.toReal_mono hRHS_fin.ne hA_eLpNorm_le
      _ = Real.sqrt c * (eLpNorm G q μP).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg c)]
      _ = Real.sqrt c * M := by
        rw [hG_norm_eq]
  have hV_real_le : (eLpNorm V q μP).toReal ≤ L * M := by
    have hRHS_fin : (ENNReal.ofReal L * eLpNorm G q μP) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_fin
    calc
      (eLpNorm V q μP).toReal
          ≤ (ENNReal.ofReal L * eLpNorm G q μP).toReal :=
        ENNReal.toReal_mono hRHS_fin.ne hV_eLpNorm_le
      _ = L * (eLpNorm G q μP).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le]
      _ = L * M := by
        rw [hG_norm_eq]
  have hW_norm_eq : eLpNorm W q μP = eLpNorm (fun x : 𝒳 => H θs x) q ν := by
    have hWν_mem : MemLp (fun x : 𝒳 => H θs x) q ν :=
      ⟨(hH_slice_meas θs).aestronglyMeasurable, hσ⟩
    have hW_ae_map : AEStronglyMeasurable (fun x : 𝒳 => H θs x)
        (Measure.map Prod.snd μP) := by
      rw [hmap_snd]
      exact hWν_mem.aestronglyMeasurable
    have hmap := eLpNorm_map_measure (μ := μP) (f := Prod.snd)
      (g := fun x : 𝒳 => H θs x) (p := q) hW_ae_map measurable_snd.aemeasurable
    have hW_eq : W = (fun x : 𝒳 => H θs x) ∘ Prod.snd := rfl
    rw [hW_eq, ← hmap, hmap_snd]
  have hW_real_eq : (eLpNorm W q μP).toReal = σs := by
    rw [hW_norm_eq]
  let IU : ENNReal := ∫⁻ z : Vec d × 𝒳, ‖U z‖ₑ ^ p ∂μP
  let IG : ENNReal := ∫⁻ y : Vec d, ENNReal.ofReal (‖y - θs‖ ^ p) ∂π
  let J : ENNReal := ∫⁻ y : Vec d, ‖y - θs‖ₑ ^ p ∂π
  have hIG_fin : IG < ⊤ := hg_lint_lt
  have hIG_eq_J : IG = J := by
    apply lintegral_congr
    intro y
    rw [← ofReal_norm_eq_enorm]
    exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (y - θs)) hp_pos.le).symm
  have hM_IG : M = (IG.toReal) ^ (1 / p) := by
    have hlin : eLpNorm (fun y : Vec d => y - θs) q π = J ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm hq_ne0 hq_ne_top]
      simp [q, J, ENNReal.toReal_ofReal hp_pos.le]
    change (eLpNorm (fun y : Vec d => y - θs) q π).toReal = _
    rw [hlin]
    calc
      (J ^ (1 / p)).toReal = J.toReal ^ (1 / p) :=
        (ENNReal.toReal_rpow J (1 / p)).symm
      _ = (IG.toReal) ^ (1 / p) := by rw [hIG_eq_J]
  have hU_lint_eq : IU = ∫⁻ y : Vec d,
      ∫⁻ x : 𝒳, ‖H y x - H θs x‖ₑ ^ p ∂ν ∂π := by
    dsimp [IU, μP, U]
    apply lintegral_prod
    exact (hU_meas.enorm.pow_const p).aemeasurable
  have hinner_le : ∀ y : Vec d,
      (∫⁻ x : 𝒳, ‖H y x - H θs x‖ₑ ^ p ∂ν)
        ≤ ENNReal.ofReal ((L * ‖y - θs‖) ^ p) := by
    intro y
    have h_e := hL_lip y θs
    rw [eLpNorm_eq_lintegral_rpow_enorm hq_ne0 hq_ne_top] at h_e
    rw [show q.toReal = p by simp [q, ENNReal.toReal_ofReal hp_pos.le]] at h_e
    have h_pow := ENNReal.rpow_le_rpow h_e hp_pos.le
    have hleft : ((∫⁻ x : 𝒳, ‖H y x - H θs x‖ₑ ^ p ∂ν) ^ (1 / p)) ^ p
        = ∫⁻ x : 𝒳, ‖H y x - H θs x‖ₑ ^ p ∂ν := by
      rw [← ENNReal.rpow_mul]
      have hmul : (1 / p) * p = 1 := by
        field_simp [ne_of_gt hp_pos]
      rw [hmul, ENNReal.rpow_one]
    have hright : (ENNReal.ofReal (L * ‖y - θs‖)) ^ p
        = ENNReal.ofReal ((L * ‖y - θs‖) ^ p) :=
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hL.le (norm_nonneg _)) hp_pos.le
    rw [hleft, hright] at h_pow
    exact h_pow
  have houter_le : (∫⁻ y : Vec d,
        ∫⁻ x : 𝒳, ‖H y x - H θs x‖ₑ ^ p ∂ν ∂π)
      ≤ ∫⁻ y : Vec d, ENNReal.ofReal ((L * ‖y - θs‖) ^ p) ∂π :=
    lintegral_mono hinner_le
  have houter_eq : (∫⁻ y : Vec d,
        ENNReal.ofReal ((L * ‖y - θs‖) ^ p) ∂π)
      = ENNReal.ofReal (L ^ p) * IG := by
    have hpoint : ∀ y : Vec d,
        ENNReal.ofReal ((L * ‖y - θs‖) ^ p)
          = ENNReal.ofReal (L ^ p) * ENNReal.ofReal (‖y - θs‖ ^ p) := by
      intro y
      rw [Real.mul_rpow hL.le (norm_nonneg _)]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hL.le p)]
    simp_rw [hpoint]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hU_lint_le : IU ≤ ENNReal.ofReal (L ^ p) * IG := by
    rw [hU_lint_eq]
    exact le_trans houter_le (le_of_eq houter_eq)
  have hU_RHS_fin : (ENNReal.ofReal (L ^ p) * IG) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIG_fin
  have hIU_fin : IU < ⊤ := lt_of_le_of_lt hU_lint_le hU_RHS_fin
  have hIU_real_le : IU.toReal ≤ L ^ p * IG.toReal := by
    calc
      IU.toReal ≤ (ENNReal.ofReal (L ^ p) * IG).toReal :=
        ENNReal.toReal_mono hU_RHS_fin.ne hU_lint_le
      _ = L ^ p * IG.toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hL.le p)]
  have hIU_root_le : IU.toReal ^ (1 / p) ≤ L * M := by
    have hroot := Real.rpow_le_rpow ENNReal.toReal_nonneg hIU_real_le
      (one_div_pos.mpr hp_pos).le
    have hLroot : (L ^ p) ^ (1 / p) = L := by
      have h1 : (L ^ p) ^ p⁻¹ = L := by
        rw [← Real.rpow_mul hL.le]
        rw [mul_inv_cancel₀ (ne_of_gt hp_pos), Real.rpow_one]
      simpa [one_div] using h1
    calc
      IU.toReal ^ (1 / p) ≤ (L ^ p * IG.toReal) ^ (1 / p) := hroot
      _ = (L ^ p) ^ (1 / p) * IG.toReal ^ (1 / p) :=
        Real.mul_rpow (Real.rpow_nonneg hL.le p) ENNReal.toReal_nonneg
      _ = L * M := by
        rw [hLroot, ← hM_IG]
  have hU_real_le : (eLpNorm U q μP).toReal ≤ L * M := by
    have hlin : eLpNorm U q μP = IU ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm hq_ne0 hq_ne_top]
      simp [q, IU, ENNReal.toReal_ofReal hp_pos.le]
    calc
      (eLpNorm U q μP).toReal = IU.toReal ^ (1 / p) := by
        rw [hlin]
        exact (ENNReal.toReal_rpow IU (1 / p)).symm
      _ ≤ L * M := hIU_root_le
  let K : Vec d × 𝒳 → Vec d := fun z => H z.1 z.2 - meanGrad ν H z.1
  have hK_eq : K = U + W - V := by
    ext z
    simp [K, U, W, V, sub_eq_add_neg]
  have hUW_ae : AEStronglyMeasurable (U + W) μP :=
    (hU_meas.add hW_meas).aestronglyMeasurable
  have hK_eLpNorm_le_sum : eLpNorm K q μP ≤
      eLpNorm U q μP + eLpNorm W q μP + eLpNorm V q μP := by
    have h1 := eLpNorm_sub_le (μ := μP) (f := U + W) (g := V)
      hUW_ae hV_meas.aestronglyMeasurable h1q
    have h2 := eLpNorm_add_le (μ := μP) (f := U) (g := W)
      hU_meas.aestronglyMeasurable hW_meas.aestronglyMeasurable h1q
    calc
      eLpNorm K q μP = eLpNorm (U + W - V) q μP := by rw [hK_eq]
      _ ≤ eLpNorm (U + W) q μP + eLpNorm V q μP := h1
      _ ≤ (eLpNorm U q μP + eLpNorm W q μP) + eLpNorm V q μP :=
        add_le_add h2 le_rfl
  have hB_norm_eq : eLpNorm B q μP =
      ENNReal.ofReal γ * eLpNorm K q μP := by
    have h := eLpNorm_const_smul (-γ) K q μP
    have hB_eq : B = (-γ) • K := rfl
    rw [hB_eq, h]
    have hnorm : ‖(-γ : ℝ)‖ₑ = ENNReal.ofReal γ := by
      rw [← ofReal_norm_eq_enorm]
      have : ‖(-γ : ℝ)‖ = γ := by
        rw [Real.norm_eq_abs, abs_neg, abs_of_pos hγ]
      rw [this]
    rw [hnorm]
  have hUW_fin : (eLpNorm U q μP + eLpNorm W q μP) < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hU_mem.eLpNorm_lt_top, hW_mem.eLpNorm_lt_top⟩
  have hsum_fin : (eLpNorm U q μP + eLpNorm W q μP + eLpNorm V q μP) < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hUW_fin, hV_mem.eLpNorm_lt_top⟩
  have hK_real_le_sum : (eLpNorm K q μP).toReal ≤
      (eLpNorm U q μP).toReal + (eLpNorm W q μP).toReal + (eLpNorm V q μP).toReal := by
    calc
      (eLpNorm K q μP).toReal
          ≤ (eLpNorm U q μP + eLpNorm W q μP + eLpNorm V q μP).toReal :=
        ENNReal.toReal_mono hsum_fin.ne hK_eLpNorm_le_sum
      _ = ((eLpNorm U q μP + eLpNorm W q μP).toReal) + (eLpNorm V q μP).toReal := by
        rw [ENNReal.toReal_add hUW_fin.ne (ne_of_lt hV_mem.eLpNorm_lt_top)]
      _ = (eLpNorm U q μP).toReal + (eLpNorm W q μP).toReal
            + (eLpNorm V q μP).toReal := by
        rw [ENNReal.toReal_add (ne_of_lt hU_mem.eLpNorm_lt_top)
          (ne_of_lt hW_mem.eLpNorm_lt_top)]
  have hK_real_le : (eLpNorm K q μP).toReal ≤ 2 * L * M + σs := by
    linarith [hK_real_le_sum, hU_real_le, hW_real_eq, hV_real_le]
  have hB_real_le : (eLpNorm B q μP).toReal ≤ γ * (2 * L * M + σs) := by
    rw [hB_norm_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ.le]
    exact mul_le_mul_of_nonneg_left hK_real_le hγ.le
  have hIB_le : IB ^ p⁻¹ ≤ γ * (2 * L * M + σs) := by
    have hIB_real : IB ^ p⁻¹ = (eLpNorm B q μP).toReal := by
      rw [hIB_root]
      exact (ENNReal.toReal_ofReal (Real.rpow_nonneg hIB_nonneg _)).symm
    exact le_trans (le_of_eq hIB_real) hB_real_le
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hσ_nonneg : 0 ≤ σs := ENNReal.toReal_nonneg
  have hIBroot_nonneg : 0 ≤ IB ^ p⁻¹ := Real.rpow_nonneg hIB_nonneg _
  have h2sum_nonneg : 0 ≤ γ * (2 * L * M + σs) := by positivity
  have hIBroot_sq_le_factor : (IB ^ p⁻¹) ^ (2 : ℕ) ≤
      (γ * (2 * L * M + σs)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ hIBroot_nonneg hIB_le 2
  have h3sq : (2 * L * M + σs) ^ (2 : ℕ) ≤
      6 * L ^ (2 : ℕ) * M ^ (2 : ℕ) + 3 * σs ^ (2 : ℕ) := by
    have ha : 0 ≤ L * M := mul_nonneg hL.le hM_nonneg
    have hsq := (show (L * M + L * M + σs) ^ (2 : ℕ) ≤
        3 * ((L * M) ^ (2 : ℕ) + (L * M) ^ (2 : ℕ) + σs ^ (2 : ℕ)) by
      nlinarith [sq_nonneg ((L * M) - (L * M)),
        sq_nonneg ((L * M) - σs), sq_nonneg (σs - L * M)])
    have h2eq : 2 * L * M + σs = L * M + L * M + σs := by ring
    rw [h2eq]
    refine le_trans hsq ?_
    ring_nf
    exact le_rfl
  have hIBroot_sq_le : (IB ^ p⁻¹) ^ (2 : ℕ) ≤
      γ ^ (2 : ℕ) * (6 * L ^ (2 : ℕ) * M ^ (2 : ℕ) + 3 * σs ^ (2 : ℕ)) := by
    calc
      (IB ^ p⁻¹) ^ (2 : ℕ) ≤ (γ * (2 * L * M + σs)) ^ (2 : ℕ) := hIBroot_sq_le_factor
      _ = γ ^ (2 : ℕ) * (2 * L * M + σs) ^ (2 : ℕ) := by ring
      _ ≤ γ ^ (2 : ℕ) * (6 * L ^ (2 : ℕ) * M ^ (2 : ℕ) + 3 * σs ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left h3sq (sq_nonneg γ)
  have hIAroot_nonneg : 0 ≤ IA ^ p⁻¹ := Real.rpow_nonneg hIA_nonneg _
  have hIAroot_sq_le : (IA ^ p⁻¹) ^ (2 : ℕ) ≤ c * M ^ (2 : ℕ) := by
    have hsq := pow_le_pow_left₀ hIAroot_nonneg hIA_le 2
    calc
      (IA ^ p⁻¹) ^ (2 : ℕ) ≤ (Real.sqrt c * M) ^ (2 : ℕ) := hsq
      _ = c * M ^ (2 : ℕ) := by
        rw [mul_pow, Real.sq_sqrt hc_pos.le]
  have hp1_nonneg : 0 ≤ p - 1 := by linarith
  have h_step1 : M ^ (2 : ℕ) ≤
      c * M ^ (2 : ℕ) +
        (p - 1) * (γ ^ (2 : ℕ) *
          (6 * L ^ (2 : ℕ) * M ^ (2 : ℕ) + 3 * σs ^ (2 : ℕ))) := by
    calc
      M ^ (2 : ℕ) ≤ (IA ^ p⁻¹) ^ (2 : ℕ) +
          (p - 1) * (IB ^ p⁻¹) ^ (2 : ℕ) := h_ext_norm
      _ ≤ c * M ^ (2 : ℕ) +
          (p - 1) * (γ ^ (2 : ℕ) *
            (6 * L ^ (2 : ℕ) * M ^ (2 : ℕ) + 3 * σs ^ (2 : ℕ))) :=
        add_le_add hIAroot_sq_le
          (mul_le_mul_of_nonneg_left hIBroot_sq_le hp1_nonneg)
  have h_step2 : M ^ (2 : ℕ) ≤
      (1 - 2 * γ * μ + (6 * p - 5) * γ ^ (2 : ℕ) * L ^ (2 : ℕ)) * M ^ (2 : ℕ)
        + 3 * (p - 1) * γ ^ (2 : ℕ) * σs ^ (2 : ℕ) := by
    have h := h_step1
    have heq : c * M ^ (2 : ℕ) +
        (p - 1) * (γ ^ (2 : ℕ) *
          (6 * L ^ (2 : ℕ) * M ^ (2 : ℕ) + 3 * σs ^ (2 : ℕ))) =
        (1 - 2 * γ * μ + (6 * p - 5) * γ ^ (2 : ℕ) * L ^ (2 : ℕ)) * M ^ (2 : ℕ)
          + 3 * (p - 1) * γ ^ (2 : ℕ) * σs ^ (2 : ℕ) := by
      dsimp [c]
      ring
    rwa [heq] at h
  have hγD' : γ * ((6 * p - 5) * L ^ 2) < μ := hγD
  have hcoef : μ ≤ 2 * μ - γ * ((6 * p - 5) * L ^ 2) := by linarith
  have hrearr : γ * (2 * μ - γ * ((6 * p - 5) * L ^ 2)) * M ^ (2 : ℕ) ≤
      3 * (p - 1) * γ ^ (2 : ℕ) * σs ^ (2 : ℕ) := by
    have h_step2' : M ^ (2 : ℕ) ≤
        (1 - 2 * γ * μ + γ * (γ * ((6 * p - 5) * L ^ 2))) * M ^ (2 : ℕ)
          + 3 * (p - 1) * γ ^ (2 : ℕ) * σs ^ (2 : ℕ) := by
      convert h_step2 using 2 <;> ring
    nlinarith [h_step2']
  have hcombine : γ * μ * M ^ (2 : ℕ) ≤
      3 * (p - 1) * γ ^ (2 : ℕ) * σs ^ (2 : ℕ) := by
    have hM2_nonneg : 0 ≤ M ^ (2 : ℕ) := sq_nonneg M
    have hleft : γ * μ * M ^ (2 : ℕ) ≤
        γ * (2 * μ - γ * ((6 * p - 5) * L ^ 2)) * M ^ (2 : ℕ) := by
      have hc : γ * μ ≤ γ * (2 * μ - γ * ((6 * p - 5) * L ^ 2)) :=
        mul_le_mul_of_nonneg_left hcoef hγ.le
      exact mul_le_mul_of_nonneg_right hc hM2_nonneg
    exact le_trans hleft hrearr
  have hμM2 : μ * M ^ (2 : ℕ) ≤ 3 * (p - 1) * γ * σs ^ (2 : ℕ) := by
    have h' : (μ * M ^ (2 : ℕ)) * γ ≤
        (3 * (p - 1) * γ * σs ^ (2 : ℕ)) * γ := by
      calc
        (μ * M ^ (2 : ℕ)) * γ = γ * μ * M ^ (2 : ℕ) := by ring
        _ ≤ 3 * (p - 1) * γ ^ (2 : ℕ) * σs ^ (2 : ℕ) := hcombine
        _ = (3 * (p - 1) * γ * σs ^ (2 : ℕ)) * γ := by ring
    exact (mul_le_mul_iff_left₀ hγ).mp h'
  have hM2_div : M ^ (2 : ℕ) ≤ (3 * (p - 1) * σs ^ (2 : ℕ) / μ) * γ := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hμ).mpr
    simpa [mul_comm, mul_left_comm, mul_assoc] using hμM2
  have hCdom : 3 * (p - 1) * σs ^ (2 : ℕ) / μ ≤ C := le_max_right _ _
  have hM2_C : M ^ (2 : ℕ) ≤ C * γ :=
    le_trans hM2_div (mul_le_mul_of_nonneg_right hCdom hγ.le)
  have hM_le_sqrt : M ≤ Real.sqrt (C * γ) := by
    have hsq : M ^ (2 : ℕ) ≤ (Real.sqrt (C * γ)) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt (mul_nonneg hC.le hγ.le)]
      exact hM2_C
    have habs := (sq_le_sq).mp hsq
    simpa [abs_of_nonneg hM_nonneg, abs_of_nonneg (Real.sqrt_nonneg _)] using habs
  have hg_eq_ofReal : eLpNorm (fun y : Vec d => y - θs) q π = ENNReal.ofReal M := by
    dsimp [M]
    exact (ENNReal.ofReal_toReal (ne_of_lt hg_fin)).symm
  rw [hg_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal hM_le_sqrt
  /- @proof-region region.target-node.session.498c4b59bb870e85 end -/

end Statlib.Imported

