import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_1
    {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]
    (dataDist : Measure 𝒳) [IsProbabilityMeasure dataDist]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (X : ℕ → Ω → 𝒳)
    (hX_indep : iIndepFun X μΩ)
    (hX_meas : ∀ k, AEMeasurable (X k) μΩ)
    (hX_law : ∀ k, Measure.map (X k) μΩ = dataDist)
    (g : Vec d → 𝒳 → ℝ) (gradG : Vec d → 𝒳 → Vec d) (θs : Vec d)
    (hg_diff : ∀ x, ContDiff ℝ 1 (fun θ => g θ x))
    (hg_grad : ∀ x θ v, fderiv ℝ (fun θ => g θ x) θ v = inner ℝ (gradG θ x) v)
    (hgrad_meas : Measurable (fun q : Vec d × 𝒳 => gradG q.1 q.2))
    (hg_int : ∀ θ, Integrable (fun x => g θ x) dataDist)
    (hgrad_int : ∀ θ, Integrable (fun x => gradG θ x) dataDist)
    (hθs_min : ∀ θ : Vec d, ∫ x, g θs x ∂dataDist ≤ ∫ x, g θ x ∂dataDist)
    (μ : ℝ) (hμ_pos : 0 < μ)
    (hμ_conv : ∀ θ θ' : Vec d,
      μ * ‖θ - θ'‖ ^ (2 : ℕ) ≤
        inner ℝ (meanGrad dataDist gradG θ - meanGrad dataDist gradG θ') (θ - θ'))
    (p : ℝ) (hp : 1 < p)
    (hp_moment : eLpNorm (fun x => gradG θs x) (ENNReal.ofReal p) dataDist < ⊤)
    (Lp : ℝ) (hL_pos : 0 < Lp)
    (hL_lip : ∀ θ θ' : Vec d,
      eLpNorm (fun x => gradG θ x - gradG θ' x) (ENNReal.ofReal p) dataDist
        ≤ ENNReal.ofReal (Lp * ‖θ - θ'‖)) :
    (∀ γ : ℝ, 0 < γ → γ < gammaBound p μ Lp →
      rhoPow p μ Lp γ < 1 ∧
      (rhoVal p μ Lp γ) ^ p = rhoPow p μ Lp γ ∧
      (∀ θ θ' : Vec d,
        eLpNorm (fun x => sgdUpdate gradG γ x θ - sgdUpdate gradG γ x θ')
          (ENNReal.ofReal p) dataDist
          ≤ ENNReal.ofReal (rhoVal p μ Lp γ * ‖θ - θ'‖)) ∧
      (∃ π : Measure (Vec d),
        IsStationary dataDist gradG γ π ∧
        (∀ π' : Measure (Vec d), IsStationary dataDist gradG γ π' → π' = π) ∧
        (pMoment π p < ⊤) ∧
        (∀ θ0 : Vec d,
          WeakConvergesToMeasure μΩ (fun k => sgdIter gradG γ X θ0 k) π) ∧
        (∀ θ0 : Vec d, ∀ k : ℕ,
          eLpNorm
            (fun q : Ω × Vec d =>
              sgdIter gradG γ (liftX (d := d) X) θ0 k q
                - sgdIterFrom gradG γ (liftX (d := d) X) (fun q => q.2) k q)
            (ENNReal.ofReal p) (μΩ.prod π)
            ≤ ENNReal.ofReal
                ((rhoVal p μ Lp γ) ^ k *
                  (∫ y : Vec d, ‖θ0 - y‖ ^ p ∂π) ^ (1 / p)))))
    ∧
    (p ≥ 2 →
      ∃ C γ0 : ℝ, 0 < C ∧ 0 < γ0 ∧
        ∀ γ' : ℝ, 0 < γ' → γ' < γ0 → γ' < gammaBound p μ Lp →
          ∀ π' : Measure (Vec d), IsStationary dataDist gradG γ' π' →
            eLpNorm (fun y : Vec d => y - θs) (ENNReal.ofReal p) π'
              ≤ ENNReal.ofReal (Real.sqrt (C * γ')))
:= by
  /- @proof-region region.root.64f92b489f1d begin -/
  constructor
  · intro γ hγ0 hγbound
    obtain ⟨hρ0, hρlt, hρpow, hr0, hr1, hcontract⟩ :=
      rho_step_range_and_one_step_contraction_119b3b38 hd dataDist gradG
        hgrad_meas hgrad_int μ hμ_pos p hp Lp hL_pos hμ_conv hL_lip γ hγ0 hγbound
    obtain ⟨π, hπstat, hπuniq, hπmom, hπweak⟩ :=
      unique_stationary_law_and_weak_convergence_d76b1c75 hd dataDist μΩ X
        hX_indep hX_meas hX_law gradG hgrad_meas θs p hp hp_moment γ hγ0
        (rhoVal p μ Lp γ) hr0 hr1 hcontract
    haveI : IsProbabilityMeasure π := hπstat.1
    have hGswap : Measurable (fun q : 𝒳 × Vec d => gradG q.2 q.1) := by
      simpa using hgrad_meas.comp measurable_swap
    have hTmeas : Measurable (fun q : 𝒳 × Vec d => sgdUpdate gradG γ q.1 q.2) := by
      simpa [sgdUpdate] using measurable_snd.sub (hGswap.const_smul γ)
    have hYindep : iIndepFun (fun j : ℕ => X (j + 1)) μΩ := by
      simpa using hX_indep.precomp (g := Nat.succ) Nat.succ_injective
    have hYmeas : ∀ j : ℕ, AEMeasurable (X (j + 1)) μΩ := fun j => hX_meas (j + 1)
    have hYlaw : ∀ j : ℕ, Measure.map (X (j + 1)) μΩ = dataDist := fun j => hX_law (j + 1)
    have hrec : ∀ (θinit : Ω × Vec d → Vec d) (k : ℕ) (q : Ω × Vec d),
        sgdIterFrom gradG γ (liftX (d := d) X) θinit k q =
          Nat.rec (motive := fun _ => Vec d) (θinit q)
            (fun j ih => sgdUpdate gradG γ (X (j + 1) q.1) ih) k := by
      intro θinit k
      induction k with
      | zero =>
          intro q
          rfl
      | succ k ih =>
          intro q
          simp only [sgdIterFrom, liftX]
          rw [ih q]
    have hcouple := coupling_bound_46ead592 hd dataDist μΩ
      (fun x θ => sgdUpdate gradG γ x θ) hTmeas
      (fun j : ℕ => X (j + 1)) hYindep hYmeas hYlaw
      p hp (rhoVal p μ Lp γ) hr0 hr1 hcontract π hπmom
    refine ⟨hρlt, hρpow, hcontract, π, hπstat, hπuniq, hπmom, hπweak, ?_⟩
    intro θ0 k
    have hk := hcouple θ0 k
    have hdiff :
        (fun q : Ω × Vec d =>
          sgdIter gradG γ (liftX (d := d) X) θ0 k q
            - sgdIterFrom gradG γ (liftX (d := d) X) (fun q => q.2) k q) =
        (fun q : Ω × Vec d =>
          Nat.rec (motive := fun _ => Vec d) θ0
            (fun j ih => sgdUpdate gradG γ (X (j + 1) q.1) ih) k
            - Nat.rec (motive := fun _ => Vec d) q.2
              (fun j ih => sgdUpdate gradG γ (X (j + 1) q.1) ih) k) := by
      funext q
      simp only [sgdIter]
      rw [hrec (fun _ => θ0) k q, hrec (fun q => q.2) k q]
    rw [hdiff]
    exact hk
  · intro hp2
    have hmzero := theta_s_first_order_mean_grad_zero_3d5b195f
      hd dataDist g gradG θs hgrad_meas hg_diff hg_grad hg_int hgrad_int hθs_min
      p hp hp_moment Lp hL_pos hL_lip
    exact stationary_bias_8d4382f0 hd dataDist gradG hgrad_meas θs hgrad_int
      μ hμ_pos hμ_conv p hp2 hp_moment Lp hL_pos hL_lip hmzero
  /- @proof-region region.root.64f92b489f1d end -/

end Statlib.Imported

-- Paper root revision ec93d412-ae5c-4802-ace2-7e26757463e0

