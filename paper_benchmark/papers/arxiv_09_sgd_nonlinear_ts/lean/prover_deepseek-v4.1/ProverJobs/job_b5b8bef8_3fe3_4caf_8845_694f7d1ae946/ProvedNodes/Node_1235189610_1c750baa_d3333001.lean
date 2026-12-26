import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base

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
theorem iterated_contraction_1c750baa : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (T : 𝒳 → Vec d → Vec d)
    (hT_meas : Measurable (fun q : 𝒳 × Vec d => T q.1 q.2))
    (Y : ℕ → Ω → 𝒳)
    (hY_indep : iIndepFun Y μΩ)
    (hY_meas : ∀ k, AEMeasurable (Y k) μΩ)
    (hY_law : ∀ k, Measure.map (Y k) μΩ = ν)
    (p : ℝ) (hp : 1 < p)
    (r : ℝ) (hr : 0 ≤ r)
    (h_contract : ∀ θ θ' : Vec d,
      eLpNorm (fun x : 𝒳 => T x θ - T x θ') (ENNReal.ofReal p) ν
        ≤ ENNReal.ofReal (r * ‖θ - θ'‖)),
    ∀ (n : ℕ) (θ θ' : Vec d),
      eLpNorm
        (fun ω : Ω =>
          Nat.rec (motive := fun _ => Vec d) θ (fun k ih => T (Y k ω) ih) n
            - Nat.rec (motive := fun _ => Vec d) θ' (fun k ih => T (Y k ω) ih) n)
        (ENNReal.ofReal p) μΩ
        ≤ ENNReal.ofReal (r ^ n * ‖θ - θ'‖) := by
  /- @proof-region region.target-node.session.48a7c94496ddf730 begin -/
  intro d hd 𝒳 _ Ω _ ν _ μΩ _ T hT_meas Y hY_indep hY_meas hY_law p hp r hr h_contract n
  induction n with
  | zero =>
    intro θ θ'
    have hp0 : ENNReal.ofReal p ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      linarith
    have hμ0 : μΩ ≠ 0 := by
      intro h
      have h1 := (inferInstance : IsProbabilityMeasure μΩ).measure_univ
      rw [h] at h1
      simp at h1
    change eLpNorm (fun _ : Ω => θ - θ') (ENNReal.ofReal p) μΩ ≤
      ENNReal.ofReal (r ^ 0 * ‖θ - θ'‖)
    rw [eLpNorm_const _ hp0 hμ0]
    simp [ENNReal.ofReal_ne_top]
  | succ n ih =>
    intro θ θ'
    set X : ℕ → Ω → 𝒳 := fun k => AEMeasurable.mk (Y k) (hY_meas k) with hXdef
    have hX_meas : ∀ k, Measurable (X k) := fun k => (hY_meas k).measurable_mk
    have hX_ae : ∀ k, Y k =ᵐ[μΩ] X k := fun k => (hY_meas k).ae_eq_mk
    have hX_indep : iIndepFun X μΩ :=
      ProbabilityTheory.iIndepFun.congr hX_ae hY_indep
    have hX_law : ∀ k, Measure.map (X k) μΩ = ν := by
      intro k
      rw [← hY_law k]
      exact Measure.map_congr (hX_ae k).symm
    let F : Vec d → (m : ℕ) → (Fin m → 𝒳) → Vec d :=
      fun θ m => Nat.rec (motive := fun m => (Fin m → 𝒳) → Vec d)
        (fun _ => θ)
        (fun m ih x => T (x (Fin.last m)) (ih (fun i : Fin m => x i.castSucc)))
        m
    have hF_meas : ∀ (θ : Vec d) (m : ℕ), Measurable (F θ m) := by
      intro θ m
      induction m with
      | zero =>
          dsimp [F]
          exact measurable_const
      | succ m ihm =>
          have hlast : Measurable (fun x : Fin (m + 1) → 𝒳 => x (Fin.last m)) :=
            measurable_pi_apply (Fin.last m)
          have hpre : Measurable
              (fun x : Fin (m + 1) → 𝒳 => fun i : Fin m => x i.castSucc) := by
            exact measurable_pi_iff.mpr (fun i => measurable_pi_apply i.castSucc)
          have hpair : Measurable (fun x : Fin (m + 1) → 𝒳 =>
              (x (Fin.last m), F θ m (fun i : Fin m => x i.castSucc))) :=
            hlast.prodMk (ihm.comp hpre)
          have hcomp := hT_meas.comp hpair
          simpa [F, Function.comp] using hcomp
    have htuple_meas : ∀ m : ℕ, Measurable (fun ω : Ω => fun i : Fin m => X i ω) := by
      intro m
      exact measurable_pi_iff.mpr (fun i => hX_meas i)
    have hF_eq : ∀ (θ : Vec d) (m : ℕ) (ω : Ω),
        F θ m (fun i : Fin m => X i ω) =
          Nat.rec (motive := fun _ => Vec d) θ (fun k ih => T (X k ω) ih) m := by
      intro θ m
      induction m with
      | zero =>
          intro ω
          rfl
      | succ m ihm =>
          intro ω
          simp [F, ihm]
    have hX_fin_indep : ∀ m : ℕ, iIndepFun (fun i : Fin m => X i) μΩ := by
      intro m
      rw [ProbabilityTheory.iIndepFun_iff]
      intro s f' hf'
      let g' : ℕ → Set Ω := fun k => if h : k < m then f' ⟨k, h⟩ else Set.univ
      have hg' : ∀ k ∈ s.image Fin.val,
          MeasurableSet[MeasurableSpace.comap (X k) (inferInstance : MeasurableSpace 𝒳)] (g' k) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        simpa [g', i.isLt] using hf' i hi
      have hmain := (ProbabilityTheory.iIndepFun_iff
        (fun _ : ℕ => (inferInstance : MeasurableSpace 𝒳)) X μΩ).mp
        hX_indep (s.image Fin.val) hg'
      have hset : (⋂ k ∈ s.image Fin.val, g' k) = ⋂ i ∈ s, f' i := by
        ext ω
        simp [g', Finset.mem_image]
      have hprod : (∏ k ∈ s.image Fin.val, μΩ (g' k)) = ∏ i ∈ s, μΩ (f' i) := by
        rw [Finset.prod_image]
        · simp [g']
        · intro a b ha hb hab
          exact Fin.ext hab
      rw [hset, hprod] at hmain
      exact hmain
    have htuple_law : ∀ m : ℕ,
        Measure.map (fun ω : Ω => fun i : Fin m => X i ω) μΩ =
          Measure.pi (fun _ : Fin m => ν) := by
      intro m
      have hmeas : ∀ i : Fin m, AEMeasurable (X i) μΩ :=
        fun i => (hX_meas i).aemeasurable
      have h := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
        (μ := μΩ) (f := fun i : Fin m => X i) hmeas).mp (hX_fin_indep m)
      simpa [hX_law] using h
    have hmp_tuple : ∀ m : ℕ,
        MeasurePreserving (fun ω : Ω => fun i : Fin m => X i ω)
          μΩ (Measure.pi (fun _ : Fin m => ν)) := by
      intro m
      exact ⟨htuple_meas m, htuple_law m⟩
    have hpair_mp :
        MeasurePreserving (fun ω : Ω => (X n ω, fun i : Fin n => X i ω))
          μΩ (ν.prod (Measure.pi (fun _ : Fin n => ν))) := by
      let e : MeasurableEquiv (Fin (n + 1) → 𝒳) (𝒳 × (Fin n → 𝒳)) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => 𝒳) (Fin.last n)
      have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)
      have hcomp := he.comp (hmp_tuple (n + 1))
      simpa [e, Function.comp, Fin.succAbove_last] using hcomp
    have hp_pos : 0 < p := by linarith
    have hpE_ne_zero : ENNReal.ofReal p ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      linarith
    have hpE_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hUX_UY : ∀ (θ : Vec d) (m : ℕ),
        (fun ω : Ω => Nat.rec (motive := fun _ => Vec d) θ
            (fun k ih => T (X k ω) ih) m) =ᵐ[μΩ]
          (fun ω : Ω => Nat.rec (motive := fun _ => Vec d) θ
            (fun k ih => T (Y k ω) ih) m) := by
      intro θ m
      induction m with
      | zero => exact Eventually.of_forall fun _ => rfl
      | succ m hm =>
          have hXm : (fun ω : Ω => X m ω) =ᵐ[μΩ] (fun ω : Ω => Y m ω) :=
            (hX_ae m).symm
          filter_upwards [hXm.and hm] with ω h
          exact congrArg₂ T h.1 h.2
    have hXdiff_ae : ∀ (θ θ' : Vec d),
        (fun ω : Ω => Nat.rec (motive := fun _ => Vec d) θ
              (fun k ih => T (X k ω) ih) n
            - Nat.rec (motive := fun _ => Vec d) θ'
              (fun k ih => T (X k ω) ih) n) =ᵐ[μΩ]
          (fun ω : Ω => Nat.rec (motive := fun _ => Vec d) θ
              (fun k ih => T (Y k ω) ih) n
            - Nat.rec (motive := fun _ => Vec d) θ'
              (fun k ih => T (Y k ω) ih) n) := by
      intro θ θ'
      filter_upwards [hUX_UY θ n, hUX_UY θ' n] with ω hθ hθ'
      rw [hθ, hθ']
    have ihX : ∀ (θ θ' : Vec d),
        eLpNorm
          (fun ω : Ω => Nat.rec (motive := fun _ => Vec d) θ
                (fun k ih => T (X k ω) ih) n
              - Nat.rec (motive := fun _ => Vec d) θ'
                (fun k ih => T (X k ω) ih) n)
          (ENNReal.ofReal p) μΩ ≤ ENNReal.ofReal (r ^ n * ‖θ - θ'‖) := by
      intro θ θ'
      rw [eLpNorm_congr_ae (hXdiff_ae θ θ')]
      exact ih θ θ'
    have hlin_ih : ∀ (θ θ' : Vec d),
        ∫⁻ ω : Ω, ‖Nat.rec (motive := fun _ => Vec d) θ
                (fun k ih => T (X k ω) ih) n
              - Nat.rec (motive := fun _ => Vec d) θ'
                (fun k ih => T (X k ω) ih) n‖ₑ ^ p ∂μΩ
          ≤ ENNReal.ofReal ((r ^ n * ‖θ - θ'‖) ^ p) := by
      intro θ θ'
      have h := ihX θ θ'
      rw [eLpNorm_eq_lintegral_rpow_enorm hpE_ne_zero hpE_ne_top] at h
      rw [ENNReal.toReal_ofReal hp_pos.le] at h
      have hD : 0 ≤ r ^ n * ‖θ - θ'‖ :=
        mul_nonneg (pow_nonneg hr n) (norm_nonneg _)
      have hpow := ENNReal.rpow_le_rpow h hp_pos.le
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one] at hpow
      rw [ENNReal.ofReal_rpow_of_nonneg hD hp_pos.le] at hpow
      exact hpow
    have hstep_inner : ∀ a b : Vec d,
        ∫⁻ x : 𝒳, ‖T x a - T x b‖ₑ ^ p ∂ν
          ≤ ENNReal.ofReal ((r * ‖a - b‖) ^ p) := by
      intro a b
      have h := h_contract a b
      rw [eLpNorm_eq_lintegral_rpow_enorm hpE_ne_zero hpE_ne_top] at h
      rw [ENNReal.toReal_ofReal hp_pos.le] at h
      have hC : 0 ≤ r * ‖a - b‖ := mul_nonneg hr (norm_nonneg _)
      have hpow := ENNReal.rpow_le_rpow h hp_pos.le
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one] at hpow
      rw [ENNReal.ofReal_rpow_of_nonneg hC hp_pos.le] at hpow
      exact hpow
    have hJ_le : ∀ (θ θ' : Vec d),
        ∫⁻ w : Fin n → 𝒳, ‖F θ n w - F θ' n w‖ₑ ^ p
            ∂(Measure.pi (fun _ : Fin n => ν))
          ≤ ENNReal.ofReal ((r ^ n * ‖θ - θ'‖) ^ p) := by
      intro θ θ'
      let q : (Fin n → 𝒳) → Vec d := fun w => F θ n w - F θ' n w
      have hq_meas : Measurable q := (hF_meas θ n).sub (hF_meas θ' n)
      have hq_asm : AEStronglyMeasurable q (Measure.pi (fun _ : Fin n => ν)) :=
        hq_meas.aestronglyMeasurable
      have heq_eLp := MeasureTheory.eLpNorm_comp_measurePreserving
        (p := ENNReal.ofReal p) (μ := μΩ)
        (ν := Measure.pi (fun _ : Fin n => ν))
        (f := fun ω : Ω => fun i : Fin n => X i ω) (g := q)
        hq_asm (hmp_tuple n)
      have heq_lin :
          (∫⁻ ω : Ω, ‖q (fun i : Fin n => X i ω)‖ₑ ^ p ∂μΩ) =
            ∫⁻ w : Fin n → 𝒳, ‖q w‖ₑ ^ p
              ∂(Measure.pi (fun _ : Fin n => ν)) := by
        have hpw := congrArg (fun z : ENNReal => z ^ p) heq_eLp
        simp only [eLpNorm_eq_lintegral_rpow_enorm hpE_ne_zero hpE_ne_top,
          ENNReal.toReal_ofReal hp_pos.le] at hpw
        simpa only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp_pos.ne',
          ENNReal.rpow_one] using hpw
      have hlin_X :
          ∫⁻ ω : Ω, ‖q (fun i : Fin n => X i ω)‖ₑ ^ p ∂μΩ
            ≤ ENNReal.ofReal ((r ^ n * ‖θ - θ'‖) ^ p) := by
        simpa [q, hF_eq] using hlin_ih θ θ'
      rw [heq_lin] at hlin_X
      exact hlin_X
    let μpast : Measure (Fin n → 𝒳) := Measure.pi (fun _ : Fin n => ν)
    let G : 𝒳 × (Fin n → 𝒳) → Vec d :=
      fun z => T z.1 (F θ n z.2) - T z.1 (F θ' n z.2)
    have hG_meas : Measurable G := by
      have hA : Measurable (fun z : 𝒳 × (Fin n → 𝒳) => (z.1, F θ n z.2)) :=
        measurable_fst.prodMk ((hF_meas θ n).comp measurable_snd)
      have hB : Measurable (fun z : 𝒳 × (Fin n → 𝒳) => (z.1, F θ' n z.2)) :=
        measurable_fst.prodMk ((hF_meas θ' n).comp measurable_snd)
      exact (hT_meas.comp hA).sub (hT_meas.comp hB)
    have hK_meas : Measurable (fun z : 𝒳 × (Fin n → 𝒳) => ‖G z‖ₑ ^ p) := by
      measurability
    have hpair_eLp := MeasureTheory.eLpNorm_comp_measurePreserving
      (p := ENNReal.ofReal p) (μ := μΩ) (ν := ν.prod μpast)
      (f := fun ω : Ω => (X n ω, fun i : Fin n => X i ω)) (g := G)
      hG_meas.aestronglyMeasurable hpair_mp
    have hpair_lin :
        (∫⁻ ω : Ω, ‖G (X n ω, fun i : Fin n => X i ω)‖ₑ ^ p ∂μΩ) =
          ∫⁻ z : 𝒳 × (Fin n → 𝒳), ‖G z‖ₑ ^ p ∂ν.prod μpast := by
      have hpw := congrArg (fun z : ENNReal => z ^ p) hpair_eLp
      simp only [Function.comp_apply, eLpNorm_eq_lintegral_rpow_enorm hpE_ne_zero hpE_ne_top,
        ENNReal.toReal_ofReal hp_pos.le] at hpw
      simpa only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp_pos.ne',
        ENNReal.rpow_one] using hpw
    have hswap_meas : AEMeasurable
        (fun z : (Fin n → 𝒳) × 𝒳 => ‖G z.swap‖ₑ ^ p) (μpast.prod ν) := by
      simpa [Function.comp] using (hK_meas.comp measurable_swap).aemeasurable
    have hfubini :
        (∫⁻ z : 𝒳 × (Fin n → 𝒳), ‖G z‖ₑ ^ p ∂ν.prod μpast) =
          ∫⁻ w : Fin n → 𝒳,
            ∫⁻ x : 𝒳, ‖G (x, w)‖ₑ ^ p ∂ν ∂μpast := by
      rw [← MeasureTheory.lintegral_prod_swap
        (μ := ν) (ν := μpast)
        (f := fun z : 𝒳 × (Fin n → 𝒳) => ‖G z‖ₑ ^ p)]
      rw [MeasureTheory.lintegral_prod
        (f := fun z : (Fin n → 𝒳) × 𝒳 => ‖G z.swap‖ₑ ^ p) hswap_meas]
      simp
    have hinner_le : ∀ w : Fin n → 𝒳,
        (∫⁻ x : 𝒳, ‖G (x, w)‖ₑ ^ p ∂ν)
          ≤ ENNReal.ofReal ((r * ‖F θ n w - F θ' n w‖) ^ p) := by
      intro w
      simpa [G] using hstep_inner (F θ n w) (F θ' n w)
    have hbound1 :
        (∫⁻ w : Fin n → 𝒳,
            ∫⁻ x : 𝒳, ‖G (x, w)‖ₑ ^ p ∂ν ∂μpast)
          ≤ ∫⁻ w : Fin n → 𝒳,
            ENNReal.ofReal ((r * ‖F θ n w - F θ' n w‖) ^ p) ∂μpast := by
      exact lintegral_mono hinner_le
    have hconst_point : ∀ w : Fin n → 𝒳,
        ENNReal.ofReal ((r * ‖F θ n w - F θ' n w‖) ^ p)
          = ENNReal.ofReal (r ^ p) * ‖F θ n w - F θ' n w‖ₑ ^ p := by
      intro w
      set D : ℝ := ‖F θ n w - F θ' n w‖
      have hD : 0 ≤ D := norm_nonneg _
      rw [Real.mul_rpow hr hD]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr p)]
      rw [← ENNReal.ofReal_rpow_of_nonneg hD hp_pos.le]
      rw [← ofReal_norm_eq_enorm]
    have hbound2 :
        (∫⁻ w : Fin n → 𝒳,
            ENNReal.ofReal ((r * ‖F θ n w - F θ' n w‖) ^ p) ∂μpast)
          = ENNReal.ofReal (r ^ p) *
            ∫⁻ w : Fin n → 𝒳, ‖F θ n w - F θ' n w‖ₑ ^ p ∂μpast := by
      simp_rw [hconst_point]
      exact lintegral_const_mul (ENNReal.ofReal (r ^ p)) (by measurability)
    have hstep_lin_eq :
        (∫⁻ ω : Ω, ‖Nat.rec (motive := fun _ => Vec d) θ
              (fun k ih => T (X k ω) ih) (n + 1)
            - Nat.rec (motive := fun _ => Vec d) θ'
              (fun k ih => T (X k ω) ih) (n + 1)‖ₑ ^ p ∂μΩ)
          = ∫⁻ z : 𝒳 × (Fin n → 𝒳), ‖G z‖ₑ ^ p ∂ν.prod μpast := by
      simpa [G, hF_eq] using hpair_lin
    have hcombine :
        ENNReal.ofReal (r ^ p) *
            ENNReal.ofReal ((r ^ n * ‖θ - θ'‖) ^ p)
          = ENNReal.ofReal ((r ^ (n + 1) * ‖θ - θ'‖) ^ p) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr p)]
      congr 1
      have hD0 : 0 ≤ ‖θ - θ'‖ := norm_nonneg _
      have hrn : 0 ≤ r ^ n := pow_nonneg hr n
      have hrn1 : 0 ≤ r ^ (n + 1) := pow_nonneg hr (n + 1)
      calc
        r ^ p * (r ^ n * ‖θ - θ'‖) ^ p
            = r ^ p * ((r ^ n) ^ p * ‖θ - θ'‖ ^ p) := by
                rw [Real.mul_rpow hrn hD0]
        _ = (r ^ p * (r ^ n) ^ p) * ‖θ - θ'‖ ^ p := by ring
        _ = (r * r ^ n) ^ p * ‖θ - θ'‖ ^ p := by
                rw [← Real.mul_rpow hr hrn]
        _ = (r ^ (n + 1)) ^ p * ‖θ - θ'‖ ^ p := by
                rw [pow_succ']
        _ = (r ^ (n + 1) * ‖θ - θ'‖) ^ p := by
                rw [← Real.mul_rpow hrn1 hD0]
    have hI_le :
        (∫⁻ ω : Ω, ‖Nat.rec (motive := fun _ => Vec d) θ
              (fun k ih => T (X k ω) ih) (n + 1)
            - Nat.rec (motive := fun _ => Vec d) θ'
              (fun k ih => T (X k ω) ih) (n + 1)‖ₑ ^ p ∂μΩ)
          ≤ ENNReal.ofReal ((r ^ (n + 1) * ‖θ - θ'‖) ^ p) := by
      rw [hstep_lin_eq]
      calc
        (∫⁻ z : 𝒳 × (Fin n → 𝒳), ‖G z‖ₑ ^ p ∂ν.prod μpast)
            = ∫⁻ w : Fin n → 𝒳,
                ∫⁻ x : 𝒳, ‖G (x, w)‖ₑ ^ p ∂ν ∂μpast := hfubini
        _ ≤ ∫⁻ w : Fin n → 𝒳,
              ENNReal.ofReal ((r * ‖F θ n w - F θ' n w‖) ^ p) ∂μpast := hbound1
        _ = ENNReal.ofReal (r ^ p) *
              ∫⁻ w : Fin n → 𝒳, ‖F θ n w - F θ' n w‖ₑ ^ p ∂μpast := hbound2
        _ ≤ ENNReal.ofReal (r ^ p) *
              ENNReal.ofReal ((r ^ n * ‖θ - θ'‖) ^ p) := by
              gcongr
              exact hJ_le θ θ'
        _ = ENNReal.ofReal ((r ^ (n + 1) * ‖θ - θ'‖) ^ p) := hcombine
    have hXgoal :
        eLpNorm
          (fun ω : Ω => Nat.rec (motive := fun _ => Vec d) θ
                (fun k ih => T (X k ω) ih) (n + 1)
              - Nat.rec (motive := fun _ => Vec d) θ'
                (fun k ih => T (X k ω) ih) (n + 1))
          (ENNReal.ofReal p) μΩ
          ≤ ENNReal.ofReal (r ^ (n + 1) * ‖θ - θ'‖) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm hpE_ne_zero hpE_ne_top]
      rw [ENNReal.toReal_ofReal hp_pos.le]
      have hC : 0 ≤ r ^ (n + 1) * ‖θ - θ'‖ :=
        mul_nonneg (pow_nonneg hr (n + 1)) (norm_nonneg _)
      have hrpow_le := ENNReal.rpow_le_rpow hI_le (one_div_pos.mpr hp_pos).le
      have hmul : p * (1 / p) = 1 := by field_simp [hp_pos.ne']
      have hrootreal : ((r ^ (n + 1) * ‖θ - θ'‖) ^ p) ^ (1 / p) =
          r ^ (n + 1) * ‖θ - θ'‖ := by
        rw [← Real.rpow_mul hC p (1 / p), hmul, Real.rpow_one]
      have hroot :
          (ENNReal.ofReal ((r ^ (n + 1) * ‖θ - θ'‖) ^ p)) ^ (1 / p) =
            ENNReal.ofReal (r ^ (n + 1) * ‖θ - θ'‖) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC p)
            (one_div_nonneg.mpr hp_pos.le), hrootreal]
      rw [hroot] at hrpow_le
      exact hrpow_le
    have hdiff_ae_succ :
        (fun ω : Ω => Nat.rec (motive := fun _ => Vec d) θ
              (fun k ih => T (X k ω) ih) (n + 1)
            - Nat.rec (motive := fun _ => Vec d) θ'
              (fun k ih => T (X k ω) ih) (n + 1)) =ᵐ[μΩ]
          (fun ω : Ω => Nat.rec (motive := fun _ => Vec d) θ
              (fun k ih => T (Y k ω) ih) (n + 1)
            - Nat.rec (motive := fun _ => Vec d) θ'
              (fun k ih => T (Y k ω) ih) (n + 1)) := by
      filter_upwards [hUX_UY θ (n + 1), hUX_UY θ' (n + 1)] with ω hθ hθ'
      rw [hθ, hθ']
    rw [← eLpNorm_congr_ae hdiff_ae_succ]
    exact hXgoal
  /- @proof-region region.target-node.session.48a7c94496ddf730 end -/

end Statlib.Imported

