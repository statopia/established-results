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
theorem sgd_iterate_lp_contraction_396d7b9d : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]
    (dataDist : Measure 𝒳) [IsProbabilityMeasure dataDist]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (X : ℕ → Ω → 𝒳)
    (hX_indep : iIndepFun X μΩ)
    (hX_meas : ∀ k, AEMeasurable (X k) μΩ)
    (hX_law : ∀ k, Measure.map (X k) μΩ = dataDist)
    (gradG : Vec d → 𝒳 → Vec d)
    (hgrad_meas : Measurable (fun q : Vec d × 𝒳 => gradG q.1 q.2))
    (γ : ℝ) (hγ : 0 < γ)
    (p : ℝ) (hp : 1 < p)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontr : ∀ θ θ' : Vec d,
      eLpNorm (fun x : 𝒳 => sgdUpdate gradG γ x θ - sgdUpdate gradG γ x θ')
        (ENNReal.ofReal p) dataDist
      ≤ ENNReal.ofReal (r * ‖θ - θ'‖)),
    ∀ (θ θ' : Vec d) (n : ℕ),
      eLpNorm (fun ω : Ω =>
          sgdIter gradG γ X θ n ω - sgdIter gradG γ X θ' n ω)
        (ENNReal.ofReal p) μΩ
      ≤ ENNReal.ofReal ((r ^ n) * ‖θ - θ'‖) := by
  /- @proof-region region.target-node.session.946888fa4f3c59b5 begin -/
  intro d hd 𝒳 _ Ω _ dataDist _ μΩ _ X hX_indep hX_meas hX_law
    gradG hgrad_meas γ hγ p hp r hr0 hr1 hcontr θ θ' n
  let F : (k : ℕ) → Vec d → (Fin k → 𝒳) → Vec d :=
    fun k => Nat.rec
      (motive := fun m => Vec d → (Fin m → 𝒳) → Vec d)
      (fun θ _ => θ)
      (fun m f θ v =>
        sgdUpdate gradG γ (v (Fin.last m))
          (f θ (fun i : Fin m => v (Fin.castSucc i))))
      k
  have hF_iter : ∀ (k : ℕ) (θ : Vec d) (ω : Ω),
      sgdIter gradG γ X θ k ω =
        F k θ (fun i : Fin k => X (i.1 + 1) ω) := by
    intro k θ ω
    induction k with
    | zero => simp [sgdIter, sgdIterFrom, F]
    | succ k ih =>
        change sgdUpdate gradG γ (X (k + 1) ω) (sgdIter gradG γ X θ k ω) =
          F (k + 1) θ (fun i : Fin (k + 1) => X (i.1 + 1) ω)
        rw [ih]
        simp [F, Fin.val_castSucc, Fin.val_last]
  have hs_meas : Measurable (fun q : Vec d × 𝒳 => sgdUpdate gradG γ q.2 q.1) := by
    unfold sgdUpdate
    exact measurable_fst.sub (hgrad_meas.const_smul γ)
  have hF_meas : ∀ (k : ℕ) (θ : Vec d),
      Measurable (fun v : Fin k → 𝒳 => F k θ v) := by
    intro k
    induction k with
    | zero =>
        intro θ
        exact measurable_const
    | succ k ih =>
        intro θ
        have hprev : Measurable (fun v : Fin (k + 1) → 𝒳 =>
            F k θ (fun i : Fin k => v (Fin.castSucc i))) :=
          (ih θ).comp
            (measurable_pi_iff.mpr (fun i => measurable_pi_apply (Fin.castSucc i)))
        have hlast : Measurable (fun v : Fin (k + 1) → 𝒳 => v (Fin.last k)) :=
          measurable_pi_apply (Fin.last k)
        exact hs_meas.comp (Measurable.prodMk hprev hlast)
  let Y : (k : ℕ) → Ω → (Fin k → 𝒳) :=
    fun k ω i => X (i.1 + 1) ω
  have hY_meas : ∀ k, AEMeasurable (Y k) μΩ :=
    fun k => aemeasurable_pi_iff.mpr (fun i => hX_meas (i.1 + 1))
  have hY_indep : ∀ k,
      iIndepFun (fun i : Fin k => fun ω : Ω => X (i.1 + 1) ω) μΩ := by
    intro k
    exact iIndepFun.precomp (g := fun i : Fin k => i.1 + 1)
      (by
        intro i j hij
        exact Fin.ext (Nat.succ.inj hij))
      hX_indep
  have hY_law : ∀ k, Measure.map (Y k) μΩ =
      Measure.pi (fun _ : Fin k => dataDist) := by
    intro k
    have hiff := (iIndepFun_iff_map_fun_eq_pi_map (μ := μΩ)
      (f := fun i : Fin k => fun ω : Ω => X (i.1 + 1) ω)
      (fun i => hX_meas (i.1 + 1))).mp (hY_indep k)
    simpa [Y, hX_law] using hiff
  have hp_nonneg : 0 ≤ p := by linarith
  have hp0 : ENNReal.ofReal p ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (lt_trans zero_lt_one hp))
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hstep : ∀ u v : Vec d,
      ∫⁻ x : 𝒳,
          ‖sgdUpdate gradG γ x u - sgdUpdate gradG γ x v‖ₑ ^ p ∂dataDist
        ≤ (ENNReal.ofReal (r * ‖u - v‖)) ^ p := by
    intro u v
    have hraise := ENNReal.rpow_le_rpow (hcontr u v) hp_nonneg
    have hnorm := eLpNorm_eq_lintegral_rpow_enorm (μ := dataDist) hp0 hptop
      (f := fun x : 𝒳 => sgdUpdate gradG γ x u - sgdUpdate gradG γ x v)
    have hcongr :
        eLpNorm (fun x : 𝒳 => sgdUpdate gradG γ x u - sgdUpdate gradG γ x v)
            (ENNReal.ofReal p) dataDist =
          (∫⁻ x : 𝒳,
            ‖sgdUpdate gradG γ x u - sgdUpdate gradG γ x v‖ₑ ^ p ∂dataDist) ^
            p⁻¹ := by
      simpa [ENNReal.toReal_ofReal hp_nonneg] using hnorm
    have hleft :
        ((∫⁻ x : 𝒳,
          ‖sgdUpdate gradG γ x u - sgdUpdate gradG γ x v‖ₑ ^ p ∂dataDist) ^
            p⁻¹) ^ p =
          ∫⁻ x : 𝒳,
            ‖sgdUpdate gradG γ x u - sgdUpdate gradG γ x v‖ₑ ^ p ∂dataDist := by
      rw [← ENNReal.rpow_mul,
        inv_mul_cancel₀ (ne_of_gt (lt_trans zero_lt_one hp)), ENNReal.rpow_one]
    rw [hcongr] at hraise
    rw [hleft] at hraise
    exact hraise
  have hstep_factor : ∀ u v : Vec d,
      (ENNReal.ofReal (r * ‖u - v‖)) ^ p =
        ENNReal.ofReal (r ^ p) * ‖u - v‖ₑ ^ p := by
    intro u v
    rw [ENNReal.ofReal_mul hr0, ENNReal.mul_rpow_of_nonneg _ _ hp_nonneg,
      ENNReal.ofReal_rpow_of_nonneg hr0 hp_nonneg, ofReal_norm_eq_enorm]
  have h_int : ∀ (k : ℕ) (θ θ' : Vec d),
      ∫⁻ ω : Ω,
          ‖sgdIter gradG γ X θ k ω - sgdIter gradG γ X θ' k ω‖ₑ ^ p ∂μΩ
        ≤ (ENNReal.ofReal (r ^ k * ‖θ - θ'‖)) ^ p := by
    intro k
    induction k with
    | zero =>
        intro θ θ'
        simp [sgdIter, sgdIterFrom]
    | succ n ih =>
        intro θ θ'
        let G : (Fin (n + 1) → 𝒳) → ENNReal := fun v =>
          ‖F (n + 1) θ v - F (n + 1) θ' v‖ₑ ^ p
        have hG_meas : Measurable G := by
          exact (ENNReal.continuous_rpow_const (y := p)).measurable.comp
            (((hF_meas (n + 1) θ).sub (hF_meas (n + 1) θ')).enorm)
        let e : (Fin (n + 1) → 𝒳) ≃ᵐ 𝒳 × (Fin n → 𝒳) :=
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => 𝒳) (Fin.last n)
        have hmp : MeasurePreserving e
            (Measure.pi (fun _ : Fin (n + 1) => dataDist))
            (dataDist.prod (Measure.pi (fun _ : Fin n => dataDist))) := by
          simpa [e] using measurePreserving_piFinSuccAbove
            (μ := fun _ : Fin (n + 1) => dataDist) (Fin.last n)
        have he_apply : ∀ (u : Vec d) (x : 𝒳) (past : Fin n → 𝒳),
            F (n + 1) u (e.symm (x, past)) =
              sgdUpdate gradG γ x (F n u past) := by
          intro u x past
          simp [F, e]
        let J : (Fin n → 𝒳) → ENNReal := fun past =>
          ‖F n θ past - F n θ' past‖ₑ ^ p
        have hJ_meas : Measurable J :=
          (ENNReal.continuous_rpow_const (y := p)).measurable.comp
            (((hF_meas n θ).sub (hF_meas n θ')).enorm)
        have hJ_eq :
            ∫⁻ past : Fin n → 𝒳, J past ∂Measure.pi (fun _ : Fin n => dataDist) =
              ∫⁻ ω : Ω,
                ‖sgdIter gradG γ X θ n ω - sgdIter gradG γ X θ' n ω‖ₑ ^ p ∂μΩ := by
          calc
            ∫⁻ past : Fin n → 𝒳, J past ∂Measure.pi (fun _ : Fin n => dataDist)
                = ∫⁻ ω : Ω, J (Y n ω) ∂μΩ := by
                    rw [← hY_law n]
                    exact lintegral_map' hJ_meas.aemeasurable (hY_meas n)
            _ = ∫⁻ ω : Ω,
                ‖sgdIter gradG γ X θ n ω - sgdIter gradG γ X θ' n ω‖ₑ ^ p ∂μΩ := by
                  apply lintegral_congr
                  intro ω
                  simp [J, Y, hF_iter]
        have hinner : ∀ past : Fin n → 𝒳,
            ∫⁻ x : 𝒳, G (e.symm (x, past)) ∂dataDist ≤
              (ENNReal.ofReal (r * ‖F n θ past - F n θ' past‖)) ^ p := by
          intro past
          have hfun : (fun x : 𝒳 => G (e.symm (x, past))) =
              fun x : 𝒳 => ‖sgdUpdate gradG γ x (F n θ past) -
                  sgdUpdate gradG γ x (F n θ' past)‖ₑ ^ p := by
            funext x
            simp only [G]
            rw [he_apply θ x past, he_apply θ' x past]
          rw [hfun]
          exact hstep (F n θ past) (F n θ' past)
        have hF_eq :
            ∫⁻ past : Fin n → 𝒳,
                (ENNReal.ofReal (r * ‖F n θ past - F n θ' past‖)) ^ p
                ∂Measure.pi (fun _ : Fin n => dataDist) =
              ENNReal.ofReal (r ^ p) *
                ∫⁻ past : Fin n → 𝒳, J past
                  ∂Measure.pi (fun _ : Fin n => dataDist) := by
          calc
            ∫⁻ past : Fin n → 𝒳,
                (ENNReal.ofReal (r * ‖F n θ past - F n θ' past‖)) ^ p
                ∂Measure.pi (fun _ : Fin n => dataDist)
                = ∫⁻ past : Fin n → 𝒳,
                    ENNReal.ofReal (r ^ p) * J past
                    ∂Measure.pi (fun _ : Fin n => dataDist) := by
                      apply lintegral_congr
                      intro past
                      exact hstep_factor (F n θ past) (F n θ' past)
            _ = ENNReal.ofReal (r ^ p) *
                  ∫⁻ past : Fin n → 𝒳, J past
                    ∂Measure.pi (fun _ : Fin n => dataDist) := by
                      rw [lintegral_const_mul' (ENNReal.ofReal (r ^ p)) J ENNReal.ofReal_ne_top]
        have hd : 0 ≤ ‖θ - θ'‖ := norm_nonneg _
        have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
        have hcombine :
            ENNReal.ofReal (r ^ p) *
                (ENNReal.ofReal (r ^ n * ‖θ - θ'‖)) ^ p =
              (ENNReal.ofReal (r ^ (n + 1) * ‖θ - θ'‖)) ^ p := by
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hrn hd) hp_nonneg,
            ENNReal.ofReal_rpow_of_nonneg
              (mul_nonneg (pow_nonneg hr0 (n + 1)) hd) hp_nonneg,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0 p)]
          congr 1
          have hpow_succ : r ^ (n + 1) = r * r ^ n := by ring
          rw [hpow_succ, mul_assoc, Real.mul_rpow hr0 (mul_nonneg hrn hd)]
        have hmul := mul_le_mul_left' (ih θ θ') (ENNReal.ofReal (r ^ p))
        rw [hcombine] at hmul
        calc
          ∫⁻ ω : Ω,
              ‖sgdIter gradG γ X θ (n + 1) ω -
                  sgdIter gradG γ X θ' (n + 1) ω‖ₑ ^ p ∂μΩ
              = ∫⁻ ω : Ω, G (Y (n + 1) ω) ∂μΩ := by
                apply lintegral_congr
                intro ω
                simp [G, Y, hF_iter]
          _ = ∫⁻ v : Fin (n + 1) → 𝒳, G v
                ∂Measure.map (Y (n + 1)) μΩ :=
              (lintegral_map' hG_meas.aemeasurable (hY_meas (n + 1))).symm
          _ = ∫⁻ v : Fin (n + 1) → 𝒳, G v
                ∂Measure.pi (fun _ : Fin (n + 1) => dataDist) := by
              rw [hY_law (n + 1)]
          _ = ∫⁻ q : 𝒳 × (Fin n → 𝒳), G (e.symm q)
                ∂(dataDist.prod (Measure.pi (fun _ : Fin n => dataDist))) := by
              simpa using hmp.lintegral_comp
                (f := fun q : 𝒳 × (Fin n → 𝒳) => G (e.symm q))
                (hG_meas.comp e.symm.measurable)
          _ = ∫⁻ past : Fin n → 𝒳,
                ∫⁻ x : 𝒳, G (e.symm (x, past)) ∂dataDist
                  ∂Measure.pi (fun _ : Fin n => dataDist) :=
              lintegral_prod_symm
                (fun q : 𝒳 × (Fin n → 𝒳) => G (e.symm q))
                ((hG_meas.comp e.symm.measurable).aemeasurable)
          _ ≤ ∫⁻ past : Fin n → 𝒳,
                (ENNReal.ofReal (r * ‖F n θ past - F n θ' past‖)) ^ p
                  ∂Measure.pi (fun _ : Fin n => dataDist) :=
              lintegral_mono hinner
          _ = ENNReal.ofReal (r ^ p) *
                ∫⁻ past : Fin n → 𝒳, J past
                  ∂Measure.pi (fun _ : Fin n => dataDist) := hF_eq
          _ = ENNReal.ofReal (r ^ p) *
                ∫⁻ ω : Ω,
                  ‖sgdIter gradG γ X θ n ω -
                      sgdIter gradG γ X θ' n ω‖ₑ ^ p ∂μΩ := by
              rw [hJ_eq]
          _ ≤ ENNReal.ofReal (r ^ p) *
                (ENNReal.ofReal (r ^ n * ‖θ - θ'‖)) ^ p :=
              mul_le_mul_left' (ih θ θ') (ENNReal.ofReal (r ^ p))
          _ = (ENNReal.ofReal (r ^ (n + 1) * ‖θ - θ'‖)) ^ p := hcombine
  rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hptop]
  have hpow := ENNReal.rpow_le_rpow (h_int n θ θ') (by positivity : 0 ≤ 1 / p)
  have hright : ((ENNReal.ofReal (r ^ n * ‖θ - θ'‖)) ^ p) ^ (1 / p) =
      ENNReal.ofReal (r ^ n * ‖θ - θ'‖) := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt (lt_trans zero_lt_one hp)),
      ENNReal.rpow_one]
  simpa [ENNReal.toReal_ofReal hp_nonneg] using hpow.trans_eq hright
  /- @proof-region region.target-node.session.946888fa4f3c59b5 end -/

end Statlib.Imported

