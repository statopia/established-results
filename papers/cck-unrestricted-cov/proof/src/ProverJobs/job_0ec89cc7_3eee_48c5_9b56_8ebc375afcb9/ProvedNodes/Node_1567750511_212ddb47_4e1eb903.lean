import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ProvedNodes.Node_3681997683_9ed13eb1_1610441b
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ProvedNodes.Node_824950450_228ca975_2e70bc7f
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ProvedNodes.Node_975121693_2aa9e0e0_066a7a78


set_option maxHeartbeats 8000000
set_option maxSynthPendingDepth 3

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9

open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem calibrated_taylor_identity_212ddb47 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n r : ℕ) (hn : 0 < n) (hr : 0 < r)
    (X Z Ztilde : Fin n → Ω → Fin r → ℝ) (G : Ω → Fin r → ℝ)
    (hXmeas : ∀ i : Fin n, Measurable (X i))
    (hCenter : ∀ i : Fin n, (∫ ω : Ω, X i ω ∂P) = 0)
    (hBounded : ∃ M : ℝ, ∀ i : Fin n, ∀ᵐ ω : Ω ∂P, ‖X i ω‖ ≤ M)
    (hIsotropic : ∀ j k : Fin r,
      (∑ i : Fin n, ∫ ω : Ω, X i ω j * X i ω k ∂P) = if j = k then 1 else 0)
    (hG : HasLaw G (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r) P)
    (hCopy : ∀ i : Fin n, IdentDistrib (Z i) (X i) P P)
    (hCopyTilde : ∀ i : Fin n, IdentDistrib (Ztilde i) (X i) P P)
    (hIndependent : iIndepFun (β := fun _ => Fin r → ℝ)
      (fun j : Option (Fin n ⊕ (Fin n ⊕ Fin n)) =>
        match j with
        | none => G
        | some (.inl i) => X i
        | some (.inr (.inl i)) => Z i
        | some (.inr (.inr i)) => Ztilde i) P)
    (ε : ℝ) (hε : 0 ≤ ε) (γ : ℝ → ℝ)
    (hSmoothGamma : ContDiffOn ℝ 1 γ (Set.Ioo (0 : ℝ) 1))
    (hPosGamma : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → 0 < γ t)
    (hRetention : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → (1 - t) / (γ t)^2 ≤ 1)
    (B : ℝ → Fin n → Ω → Bool)
    (hMaskMeas : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → ∀ i : Fin n, Measurable (B t i))
    (hMaskLaw : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → ∀ i : Fin n,
      P.real {ω : Ω | B t i ω = true} = (1 - t) / (γ t)^2)
    (hMasksIndependent : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → iIndepFun (B t) P)
    (hMasksIndependentOfVectors : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 →
      IndepFun (fun ω : Ω => fun i : Fin n => B t i ω)
        (fun ω : Ω => (G ω, (fun i : Fin n => X i ω),
          (fun i : Fin n => Z i ω), (fun i : Fin n => Ztilde i ω))) P)
    (f : (Fin r → ℝ) → ℝ) (hf : ContDiff ℝ 4 f)
    (hTestBounded : ∃ M : ℝ, ∀ x : Fin r → ℝ,
      |f x| ≤ M ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k f x‖ ≤ M),
    let mask := fun (t : ℝ) (i : Fin n) (ω : Ω) => if B t i ω then (1 : ℝ) else 0
    let Y := fun (t : ℝ) (ω : Ω) =>
      γ t • (∑ i : Fin n, mask t i ω • X i ω) + Real.sqrt (t + ε) • G ω
    let H := fun (i : Fin n) (t : ℝ) (ω : Ω) => Y t ω - (γ t * mask t i ω) • X i ω
    let K3 := fun j : Fin 3 → Fin r =>
      ∑ i : Fin n, ∫ ω : Ω, ∏ k : Fin 3, X i ω (j k) ∂P
    let basisVec := fun j k : Fin r => if j = k then (1 : ℝ) else 0
    let q3 := fun t : ℝ => (1 - t) * γ t
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 →
      let eta := (1 - t) * deriv γ t / γ t
      let a := fun s : ℝ => (γ t)^2 * (1 - s)^2 * (eta - 1 + (1 + 2 * eta) * s) / 6
      let b := fun s : ℝ => (1 - t) * (1 - s) / 2
      let c := (1 - t) * (1 - eta) / 6
      HasDerivAt (fun u : ℝ => ∫ ω : Ω, f (Y u ω) ∂P)
        (deriv q3 t / 6 *
          (∫ ω : Ω, ∑ j : Fin 3 → Fin r,
            iteratedFDeriv ℝ 3 f (Y t ω) (fun k : Fin 3 => basisVec (j k)) * K3 j ∂P) +
          ∑ i : Fin n, ∫ s in (0 : ℝ)..1,
            (∫ ω : Ω,
              let D4 := iteratedFDeriv ℝ 4 f (H i t ω + (s * γ t) • Z i ω)
              a s * D4 (fun _ : Fin 4 => Z i ω) +
              b s * D4 ![Ztilde i ω, Ztilde i ω, Z i ω, Z i ω] +
              c * D4 ![Ztilde i ω, Ztilde i ω, Ztilde i ω, Z i ω] ∂P)) t := by
  /- @proof-region region.target-node.session.830b19e0dec6613c begin -/
  intro Ω _ P _ n r hn hr X Z Ztilde G hXmeas hCenter hBounded hIsotropic hG
    hCopy hCopyTilde hIndependent ε hε γ hSmoothGamma hPosGamma hRetention B
    hMaskMeas hMaskLaw hMasksIndependent hMasksIndependentOfVectors f hf hTestBounded
    mask Y H K3 basisVec q3 t ht eta a b c
  have hγ0 : 0 < γ t := hPosGamma t ht
  have htε : 0 < t + ε := add_pos_of_pos_of_nonneg ht.1 hε
  let p : ℝ → ℝ := fun u => (1 - u) / (γ u)^2
  have hp0 : 0 ≤ p t := div_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg _)
  have hp1 : p t ≤ 1 := hRetention t ht
  have hcal : p t * (γ t)^2 = 1 - t := by
    dsimp [p]
    field_simp
  have hGae : AEMeasurable G P := hG.1
  have hGi : Integrable G P := by
    have hi : Integrable (fun x : Fin r → ℝ => x) (Measure.map G P) := by
      rw [hG.map_eq]
      exact Statlib.StatFoundation.RandomVariable.Gaussian.integrable_id_standardPi r
    exact (integrable_map_measure (by fun_prop) hGae).mp hi
  obtain ⟨MX, hMX⟩ := hBounded
  have hXbdd : ∀ i : Fin n, ∃ K : ℝ, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ K :=
    fun i => ⟨MX, hMX i⟩
  obtain ⟨Mf, hMf⟩ := hTestBounded
  have hfb : ∃ K : ℝ, ∀ x : Fin r → ℝ, ‖f x‖ ≤ K :=
    ⟨Mf, fun x => by simpa only [Real.norm_eq_abs] using (hMf x).1⟩
  have hDfb : ∃ K : ℝ, ∀ x : Fin r → ℝ, ‖fderiv ℝ f x‖ ≤ K := by
    refine ⟨Mf, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_one f]
    exact (hMf x).2 1 (by norm_num) (by norm_num)
  let mk : Bool → ℝ := fun v => if v then 1 else 0
  have hmk : Measurable mk := measurable_of_finite _
  have hmmeas : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ i, Measurable (mask u i) :=
    fun u hu i => hmk.comp (hMaskMeas u hu i)
  have hmvalues : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ i ω,
      mask u i ω = 0 ∨ mask u i ω = 1 := by
    intro u hu i ω
    cases hb : B u i ω <;> simp [mask, hb]
  have hmlaw : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ i,
      P.real {ω : Ω | mask u i ω = 1} = p u := by
    intro u hu i
    convert hMaskLaw u hu i using 2
    ext ω
    cases hb : B u i ω <;> simp [mask, hb]
  have hmind : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → iIndepFun (mask u) P :=
    fun u hu => (hMasksIndependent u hu).comp (fun _ => mk) (fun _ => hmk)
  have hmindvec : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
      IndepFun (fun ω : Ω => fun i : Fin n => mask u i ω)
        (fun ω : Ω => (G ω, fun i : Fin n => X i ω)) P := by
    intro u hu
    exact (hMasksIndependentOfVectors u hu).comp
      (show Measurable (fun (m : Fin n → Bool) i => mk (m i)) by fun_prop)
      (show Measurable (fun (v : (Fin r → ℝ) × (Fin n → Fin r → ℝ) ×
          (Fin n → Fin r → ℝ) × (Fin n → Fin r → ℝ)) => (v.1, v.2.1)) by fun_prop)
  let d : ℝ → ℝ := fun u => Real.sqrt (u + ε)
  have hd : ContDiffOn ℝ 1 d (Set.Ioo (0 : ℝ) 1) := by
    intro u hu
    have hs : 0 < u + ε := add_pos_of_pos_of_nonneg hu.1 hε
    have he : ContDiffAt ℝ 1 (fun v : ℝ => v + ε) u := by fun_prop
    exact ((Real.contDiffAt_sqrt hs.ne').comp u he).contDiffWithinAt
  have hγd : DifferentiableAt ℝ γ t :=
    (hSmoothGamma.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
  have hone : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
    (hasDerivAt_id t).const_sub 1
  have hpd := hone.fun_div (hγd.hasDerivAt.pow 2) (pow_ne_zero 2 hγ0.ne')
  have hp : DifferentiableAt ℝ p t := hpd.differentiableAt
  have hq3 : deriv q3 t = (1 - t) * deriv γ t - γ t := by
    convert (hone.fun_mul hγd.hasDerivAt).deriv using 1 <;> ring
  let Gm := hGae.mk G
  have hGGm : G =ᶠ[ae P] Gm := hGae.ae_eq_mk
  have hmvec' : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
      IndepFun (fun ω : Ω => fun i : Fin n => mask u i ω)
        (fun ω : Ω => (Gm ω, fun i : Fin n => X i ω)) P := by
    intro u hu
    refine (hmindvec u hu).congr (Filter.EventuallyEq.rfl) ?_
    filter_upwards [hGGm] with ω hω using congrArg (fun z => (z, fun i => X i ω)) hω
  let Ym : ℝ → Ω → Fin r → ℝ := fun u ω =>
    γ u • (∑ i : Fin n, mask u i ω • X i ω) + d u • Gm ω
  let Hm : Fin n → Ω → Fin r → ℝ := fun i ω =>
    Ym t ω - (γ t * mask t i ω) • X i ω
  have hYm (u : ℝ) : Y u =ᶠ[ae P] Ym u := by
    filter_upwards [hGGm] with ω hω
    simp only [Y, Ym, d, hω]
  have hHm (i : Fin n) : H i t =ᶠ[ae P] Hm i := by
    filter_upwards [hYm t] with ω hω
    simp only [H, Hm, hω]
  have hraw := bernoulli_mask_expectation_has_deriv_at_228ca975 P hn hr X Gm hXmeas
    hXbdd hGae.measurable_mk (hGi.congr hGGm) p γ d t ht hp hSmoothGamma hd mask
    hmmeas hmvalues hmlaw hmind hmvec' f (hf.of_le (by norm_num)) hfb hDfb
  have hraw' : HasDerivAt (fun u : ℝ => ∫ ω, f (Y u ω) ∂P)
      (deriv d t * (∫ ω, fderiv ℝ f (Y t ω) (G ω) ∂P) +
        ∑ i : Fin n,
          (deriv p t * (∫ ω, f (H i t ω + γ t • X i ω) - f (H i t ω) ∂P) +
            p t * deriv γ t * (∫ ω, fderiv ℝ f (H i t ω + γ t • X i ω) (X i ω) ∂P))) t := by
    have hpath : (fun u : ℝ => ∫ ω, f (Y u ω) ∂P) =
        (fun u : ℝ => ∫ ω, f (Ym u ω) ∂P) := by
      funext u
      apply integral_congr_ae
      filter_upwards [hYm u] with ω hω using congrArg f hω
    have hscale : (∫ ω, fderiv ℝ f (Y t ω) (G ω) ∂P) =
        (∫ ω, fderiv ℝ f (Ym t ω) (Gm ω) ∂P) := by
      apply integral_congr_ae
      filter_upwards [hYm t, hGGm] with ω hω hgω
      rw [hω, hgω]
    have hinc (i : Fin n) : (∫ ω, f (H i t ω + γ t • X i ω) - f (H i t ω) ∂P) =
        (∫ ω, f (Hm i ω + γ t • X i ω) - f (Hm i ω) ∂P) := by
      apply integral_congr_ae
      filter_upwards [hHm i] with ω hω
      rw [hω]
    have hamp (i : Fin n) : (∫ ω, fderiv ℝ f (H i t ω + γ t • X i ω) (X i ω) ∂P) =
        (∫ ω, fderiv ℝ f (Hm i ω + γ t • X i ω) (X i ω) ∂P) := by
      apply integral_congr_ae
      filter_upwards [hHm i] with ω hω
      rw [hω]
    simp only [hpath, hscale, hinc, hamp]
    exact hraw
  have hdp : deriv p t * (γ t)^2 = -1 - 2 * eta := by
    have hpval : deriv p t = ((-1) * (γ t)^2 - (1 - t) * (2 * γ t * deriv γ t)) /
        ((γ t)^2)^2 := by
      change deriv (fun y => (1 - y) / (γ ^ 2) y) t = _
      rw [hpd.deriv]
      simp
    rw [hpval]
    dsimp [eta]
    field_simp [hγ0.ne']
    <;> ring
  have hpg : p t * deriv γ t * γ t = eta := by
    dsimp [p, eta]
    field_simp [hγ0.ne']
  have hd' : deriv d t = 1 / (2 * d t) := by
    have he : HasDerivAt (fun u : ℝ => u + ε) 1 t := by
      simpa using (hasDerivAt_id t).add_const ε
    simpa only [d, Function.comp_apply, mul_one] using
      ((Real.hasDerivAt_sqrt htε.ne').comp t he).deriv
  have hd0 : 0 < d t := Real.sqrt_pos.2 htε
  let A : Ω → Fin r → ℝ := fun ω => γ t • ∑ i : Fin n, mask t i ω • X i ω
  have hA : Measurable A := by
    have hm : ∀ i, Measurable (mask t i) := hmmeas t ht
    dsimp [A]
    fun_prop
  have hYat : ∀ ω : Ω, Y t ω = A ω + d t • G ω := fun _ => rfl
  have hHform (i : Fin n) (ω : Ω) : H i t ω =
      γ t • (∑ j ∈ Finset.univ.erase i, mask t j ω • X j ω) + d t • G ω := by
    have hsum := Finset.sum_erase_add Finset.univ (fun j : Fin n => mask t j ω • X j ω)
      (Finset.mem_univ i)
    change γ t • (∑ j : Fin n, mask t j ω • X j ω) + d t • G ω -
      (γ t * mask t i ω) • X i ω = _
    rw [← hsum, smul_add, mul_smul]
    abel
  have hTraceBound : ∃ M : ℝ, ∀ x : Fin r → ℝ,
      ‖fderiv ℝ f x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ M := by
    refine ⟨Mf, fun x => ⟨?_, (hMf x).2 2 (by norm_num) (by norm_num)⟩⟩
    rw [← norm_iteratedFDeriv_one f]
    exact (hMf x).2 1 (by norm_num) (by norm_num)
  let E := Fin r → ℝ
  let I := Option (Fin n ⊕ (Fin n ⊕ Fin n))
  let V : I → Ω → E := fun j => match j with
    | none => G
    | some (.inl i) => X i
    | some (.inr (.inl i)) => Z i
    | some (.inr (.inr i)) => Ztilde i
  have hVi : iIndepFun V P := hIndependent
  have hVae : ∀ j, AEMeasurable (V j) P := by
    rintro (_ | i | i | i)
    · exact hGae
    · exact (hXmeas i).aemeasurable
    · exact (hCopy i).aemeasurable_fst
    · exact (hCopyTilde i).aemeasurable_fst
  have hFull : IndepFun (fun ω i => mask t i ω) (fun ω j => V j ω) P := by
    let project : E × (Fin n → E) × (Fin n → E) × (Fin n → E) → I → E :=
      fun v j => match j with
      | none => v.1
      | some (.inl i) => v.2.1 i
      | some (.inr (.inl i)) => v.2.2.1 i
      | some (.inr (.inr i)) => v.2.2.2 i
    have hproject : Measurable project := by
      apply measurable_pi_lambda
      rintro (_ | i | i | i) <;> dsimp [project] <;> fun_prop
    have he : (fun ω j => V j ω) =
        project ∘ (fun ω => (G ω, (fun i => X i ω), (fun i => Z i ω), (fun i => Ztilde i ω))) := by
      funext ω j
      rcases j with (_ | i | i | i) <;> rfl
    rw [he]
    exact (hMasksIndependentOfVectors t ht).comp
      (show Measurable (fun (m : Fin n → Bool) i => mk (m i)) by fun_prop) hproject
  let J := Fin n ⊕ I
  let T : J → Type := Sum.elim (fun _ => ℝ) (fun _ => E)
  letI mT : ∀ j : J, MeasurableSpace (T j) := fun j =>
    match j with
    | .inl _ => inferInstanceAs (MeasurableSpace ℝ)
    | .inr _ => inferInstanceAs (MeasurableSpace E)
  let W : (j : J) → Ω → T j := fun j => match j with
    | .inl i => mask t i
    | .inr j => V j
  have hWi : iIndepFun W P := by
    classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hs
    let US : Set (Fin n → ℝ) := ⋂ i ∈ S.toLeft, (fun m : Fin n → ℝ => m i) ⁻¹' sets (.inl i)
    let VS : Set (I → E) := ⋂ j ∈ S.toRight, (fun v : I → E => v j) ⁻¹' sets (.inr j)
    have hUS : MeasurableSet US := by
      apply MeasurableSet.biInter (Set.to_countable _)
      intro i hi
      exact (measurable_pi_apply i) (hs _ (Finset.mem_toLeft.mp hi))
    have hVS : MeasurableSet VS := by
      apply MeasurableSet.biInter (Set.to_countable _)
      intro j hj
      exact (measurable_pi_apply j) (hs _ (Finset.mem_toRight.mp hj))
    have hinter : (⋂ j ∈ S, W j ⁻¹' sets j) =
        (fun ω i => mask t i ω) ⁻¹' US ∩ (fun ω j => V j ω) ⁻¹' VS := by
      ext ω
      simp only [US, VS, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage,
        Finset.mem_toLeft, Finset.mem_toRight]
      constructor
      · intro h
        exact ⟨fun i hi => h (.inl i) hi, fun j hj => h (.inr j) hj⟩
      · rintro ⟨hl, hr⟩ (i | j) hj
        · exact hl i hj
        · exact hr j hj
    have hprobL : P ((fun ω i => mask t i ω) ⁻¹' US) =
        ∏ i ∈ S.toLeft, P (mask t i ⁻¹' sets (.inl i)) := by
      have he : (fun ω i => mask t i ω) ⁻¹' US = ⋂ i ∈ S.toLeft, mask t i ⁻¹' sets (.inl i) := by
        ext ω
        simp [US]
      rw [he]
      exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hmind t ht) S.toLeft
        (fun i hi => hs _ (Finset.mem_toLeft.mp hi))
    have hprobR : P ((fun ω j => V j ω) ⁻¹' VS) =
        ∏ j ∈ S.toRight, P (V j ⁻¹' sets (.inr j)) := by
      have he : (fun ω j => V j ω) ⁻¹' VS = ⋂ j ∈ S.toRight, V j ⁻¹' sets (.inr j) := by
        ext ω
        simp [VS]
      rw [he]
      exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hVi S.toRight
        (fun j hj => hs _ (Finset.mem_toRight.mp hj))
    rw [hinter, indepFun_iff_measure_inter_preimage_eq_mul.mp hFull US VS hUS hVS, hprobL, hprobR]
    have hdecomp : S.toLeft.disjSum S.toRight = S := by
      ext (i | j) <;> simp
    have hprod := Finset.prod_disjSum S.toLeft S.toRight (fun j => P (W j ⁻¹' sets j))
    rw [hdecomp] at hprod
    exact hprod.symm
  have hWae : ∀ j, AEMeasurable (W j) P := by
    rintro (i | j)
    · exact (hmmeas t ht i).aemeasurable
    · exact hVae j
  have hblocks (S U : Finset J) (hSU : Disjoint S U) :
      IndepFun (fun ω (j : S) => W j ω) (fun ω (j : U) => W j ω) P := by
    let Wm : (j : J) → Ω → T j := fun j => (hWae j).mk (W j)
    have hWm : ∀ j, Measurable (Wm j) := fun j => (hWae j).measurable_mk
    have he : ∀ j, W j =ᶠ[ae P] Wm j := fun j => (hWae j).ae_eq_mk
    have hEe : ∀ᵐ ω ∂P, ∀ j, W j ω = Wm j ω := Filter.eventually_all.mpr he
    have hi := (hWi.congr he).indepFun_finset S U hSU hWm
    refine hi.congr ?_ ?_
    · filter_upwards [hEe] with ω hω using funext (fun j => (hω j).symm)
    · filter_upwards [hEe] with ω hω using funext (fun j => (hω j).symm)
  let gi : J := .inr none
  let mi : Fin n ↪ J := ⟨Sum.inl, Sum.inl_injective⟩
  let xi : Fin n ↪ J := ⟨fun i => .inr (some (.inl i)), by intro i j h; cases h; rfl⟩
  let zi : Fin n ↪ J := ⟨fun i => .inr (some (.inr (.inl i))), by intro i j h; cases h; rfl⟩
  let zti : Fin n ↪ J := ⟨fun i => .inr (some (.inr (.inr i))), by intro i j h; cases h; rfl⟩
  let S : Finset J := Finset.univ.map mi ∪ Finset.univ.map xi
  have hSg : Disjoint S {gi} := by
    rw [Finset.disjoint_left]
    intro j hj hjg
    have he : j = gi := by simpa using hjg
    subst j
    rcases Finset.mem_union.mp hj with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      change Sum.inl i = Sum.inr (none : I) at hi
      cases hi
    · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      change Sum.inr (some (.inl i) : I) = Sum.inr none at hi
      cases hi
  have hAG : IndepFun A G P := by
    let FA : ((j : S) → T j) → E := fun w => γ t • ∑ i : Fin n,
      (show ℝ from w ⟨mi i, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩) •
      (show E from w ⟨xi i, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩)
    let FG : ((j : (↑({gi} : Finset J) : Set J)) → T j) → E := fun w => w ⟨gi, by simp⟩
    have hFA : Measurable FA := by
      dsimp [FA]
      fun_prop
    have hFG : Measurable FG := measurable_pi_apply _
    have hleft : FA ∘ (fun ω (j : S) => W j ω) = A := by
      funext ω
      rfl
    have hright : FG ∘ (fun ω (j : (↑({gi} : Finset J) : Set J)) => W j ω) = G := by
      funext ω
      rfl
    rw [← hleft, ← hright]
    exact (hblocks S {gi} hSg).comp hFA hFG
  have hscale : deriv d t * (∫ ω, fderiv ℝ f (Y t ω) (G ω) ∂P) =
      (1 / 2) * (∫ ω, ∑ j : Fin r,
        iteratedFDeriv ℝ 2 f (Y t ω) (fun _ : Fin 2 => Pi.single j (1 : ℝ)) ∂P) := by
    have htrace := independent_gaussian_scale_trace_2aa9e0e0 P r hr A G hA.aemeasurable hAG hG
      (d t) f (hf.of_le (by norm_num)) hTraceBound
    simp only [← hYat] at htrace
    rw [htrace, hd']
    field_simp [hd0.ne']
  rw [hscale] at hraw'
  have hqrel : deriv q3 t = γ t * (eta - 1) := by
    rw [hq3]
    dsimp [eta]
    field_simp [hγ0.ne']
  have hremc : -(deriv q3 t / 6) * (p t * γ t) = c := by
    rw [hqrel]
    dsimp [c]
    rw [← hcal]
    ring
  have hremb (s : ℝ) : p t * (γ t)^2 * (1 - s) / 2 = b s := by
    rw [hcal]
  have hremA (s : ℝ) :
      deriv p t * (γ t)^4 * (1 - s)^3 / 6 +
        p t * deriv γ t * (γ t)^3 * (1 - s)^2 / 2 = a s := by
    calc
      _ = (deriv p t * (γ t)^2) * ((γ t)^2 * (1-s)^3 / 6) +
          (p t * deriv γ t * γ t) * ((γ t)^2 * (1-s)^2 / 2) := by ring
      _ = _ := by rw [hdp, hpg]; dsimp [a]; ring
  have hcoef2 : deriv p t * (γ t)^2 / 2 + p t * deriv γ t * γ t = -(1 / 2) := by
    rw [hdp, hpg]
    ring
  have hcoef3 : deriv p t * (γ t)^3 / 6 + p t * deriv γ t * (γ t)^2 / 2 =
      deriv q3 t / 6 := by
    calc
      _ = (deriv p t * (γ t)^2) * (γ t / 6) +
          (p t * deriv γ t * γ t) * (γ t / 2) := by ring
      _ = _ := by rw [hdp, hpg, hqrel]; ring
  let D := fun (k : ℕ) (x : E) (v : Fin k → E) => iteratedFDeriv ℝ k f x v
  have hDline (k : ℕ) (hk : k < 4) (x u : E) (v : Fin k → E) (s : ℝ) :
      HasDerivAt (fun z : ℝ => D k (x + z • u) v)
        (D (k+1) (x + s • u) (Fin.cons u v)) s := by
    have hdif : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
      ContDiff.differentiable_iteratedFDeriv (by exact_mod_cast hk) hf
    have hpath : HasDerivAt (fun z : ℝ => x + z • u) u s := by
      simpa only [one_smul] using ((hasDerivAt_id s).smul_const u).const_add x
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ v
    have hcomp := ev.hasFDerivAt.comp_hasDerivAt s
      ((hdif (x + s • u)).hasFDerivAt.comp_hasDerivAt s hpath)
    change HasDerivAt (fun z : ℝ => D k (x + z • u) v)
      ((fderiv ℝ (iteratedFDeriv ℝ k f) (x + s • u) u) v) s at hcomp
    simpa only [D, iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons] using hcomp
  have hFTC (F F' : ℝ → ℝ) (hF : ∀ s, HasDerivAt F (F' s) s)
      (hc : Continuous F') : (∫ s in (0 : ℝ)..1, F' s) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s) (hc.intervalIntegrable _ _)
  have hParts (F F' : ℝ → ℝ) (hF : ∀ s, HasDerivAt F (F' s) s)
      (hc : Continuous F') (m : ℕ) :
      (∫ s in (0 : ℝ)..1, (1-s)^(m+1) * F' s) =
        -(F 0) + ((m : ℝ) + 1) * (∫ s in (0 : ℝ)..1, (1-s)^m * F s) := by
    have hw (k : ℕ) : Continuous (fun s : ℝ => (1-s)^k) := by fun_prop
    have hFc : Continuous F := continuous_iff_continuousAt.2 (fun s => (hF s).continuousAt)
    have hwd (s : ℝ) : HasDerivAt (fun z : ℝ => (1-z)^(m+1))
        (-((m : ℝ)+1) * (1-s)^m) s := by
      have hdw := ((hasDerivAt_id s).const_sub (1 : ℝ)).fun_pow (m+1)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, id_eq, mul_neg, mul_one,
        neg_mul] at hdw ⊢
      exact hdw
    have he := hFTC (fun s => (1-s)^(m+1) * F s)
      (fun s => (1-s)^(m+1) * F' s - ((m : ℝ)+1) * ((1-s)^m * F s))
      (fun s => by convert (hwd s).fun_mul (hF s) using 1 <;> ring)
      ((hw (m+1)).mul hc |>.sub (continuous_const.mul ((hw m).mul hFc)))
    rw [intervalIntegral.integral_sub (((hw (m+1)).mul hc).intervalIntegrable _ _)
      ((continuous_const.mul ((hw m).mul hFc)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at he
    simp only [sub_self, zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero, one_pow, one_mul,
      zero_sub] at he
    linarith
  have hScalTaylor (F0 F1 F2 F3 F4 : ℝ → ℝ)
      (h01 : ∀ s, HasDerivAt F0 (F1 s) s) (h12 : ∀ s, HasDerivAt F1 (F2 s) s)
      (h23 : ∀ s, HasDerivAt F2 (F3 s) s) (h34 : ∀ s, HasDerivAt F3 (F4 s) s)
      (hc4 : Continuous F4) :
      (F0 1 - F0 0 = F1 0 + F2 0 / 2 + F3 0 / 6 +
        (∫ s in (0 : ℝ)..1, (1-s)^3 * F4 s) / 6) ∧
      (F1 1 = F1 0 + F2 0 + F3 0 / 2 +
        (∫ s in (0 : ℝ)..1, (1-s)^2 * F4 s) / 2) ∧
      (F2 1 - F2 0 = F3 0 + (∫ s in (0 : ℝ)..1, (1-s) * F4 s)) ∧
      (F3 1 - F3 0 = ∫ s in (0 : ℝ)..1, F4 s) := by
    have hc1 : Continuous F1 := continuous_iff_continuousAt.2 (fun s => (h12 s).continuousAt)
    have hc2 : Continuous F2 := continuous_iff_continuousAt.2 (fun s => (h23 s).continuousAt)
    have hc3 : Continuous F3 := continuous_iff_continuousAt.2 (fun s => (h34 s).continuousAt)
    refine ⟨?_, ?_, ?_, (hFTC F3 F4 h34 hc4).symm⟩
    · have h0 := hFTC F0 F1 h01 hc1
      have h1 := hParts F1 F2 h12 hc2 0
      have h2 := hParts F2 F3 h23 hc3 1
      have h3 := hParts F3 F4 h34 hc4 2
      norm_num at h1 h2 h3
      linarith
    · have h1 := hFTC F1 F2 h12 hc2
      have h2 := hParts F2 F3 h23 hc3 0
      have h3 := hParts F3 F4 h34 hc4 1
      norm_num at h2 h3
      linarith
    · have h2 := hFTC F2 F3 h23 hc3
      have h3 := hParts F3 F4 h34 hc4 0
      norm_num at h3
      linarith
  have hDline' (k : ℕ) (hk : k < 4) (x u : E) (v : Fin k → E) (s : ℝ) :
      HasDerivAt (fun z : ℝ => D k (x + (z * γ t) • u) v)
        (γ t * D (k+1) (x + (s * γ t) • u) (Fin.cons u v)) s := by
    have he := hDline k hk x (γ t • u) v s
    simp only [smul_smul] at he
    have hsmul (y : E) : D (k+1) y (Fin.cons (γ t • u) v) =
        γ t * D (k+1) y (Fin.cons u v) := by
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ v
      simp only [D, iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons, map_smul]
      exact ev.map_smul (γ t) _
    rw [hsmul] at he
    exact he
  have hDcont (k : ℕ) (hk : k ≤ 4) (x u : E) (v : Fin k → E) :
      Continuous (fun s : ℝ => D k (x + (s * γ t) • u) v) := by
    have hc : Continuous (iteratedFDeriv ℝ k f) :=
      ContDiff.continuous_iteratedFDeriv (by exact_mod_cast hk) hf
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ v).continuous.comp
      (hc.comp (by fun_prop))
  have hdiagLine (k : ℕ) (hk : k < 4) (x u : E) (s : ℝ) :
      HasDerivAt (fun z : ℝ => D k (x + (z * γ t) • u) (fun _ => u))
        (γ t * D (k+1) (x + (s * γ t) • u) (fun _ => u)) s := by
    have he : Fin.cons u (fun _ : Fin k => u) = fun _ : Fin (k+1) => u := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    simpa only [he] using hDline' k hk x u (fun _ => u) s
  have hDiagTaylor (x u : E) :
      (f (x + γ t • u) - f x =
        γ t * fderiv ℝ f x u + (γ t)^2 * D 2 x (fun _ => u) / 2 +
        (γ t)^3 * D 3 x (fun _ => u) / 6 +
        (γ t)^4 * (∫ s in (0 : ℝ)..1, (1-s)^3 * D 4 (x + (s * γ t) • u) (fun _ => u)) / 6) ∧
      (fderiv ℝ f (x + γ t • u) u =
        fderiv ℝ f x u + γ t * D 2 x (fun _ => u) +
        (γ t)^2 * D 3 x (fun _ => u) / 2 +
        (γ t)^3 * (∫ s in (0 : ℝ)..1, (1-s)^2 * D 4 (x + (s * γ t) • u) (fun _ => u)) / 2) := by
    let F (k : ℕ) (s : ℝ) := (γ t)^k * D k (x + (s * γ t) • u) (fun _ => u)
    have hF (k : ℕ) (hk : k < 4) (s : ℝ) : HasDerivAt (F k) (F (k+1) s) s := by
      dsimp [F]
      rw [pow_succ, mul_assoc]
      exact (hdiagLine k hk x u s).const_mul ((γ t)^k)
    have hcF : Continuous (F 4) := continuous_const.mul (hDcont 4 (by omega) x u (fun _ => u))
    obtain ⟨h0, h1, _, _⟩ := hScalTaylor (F 0) (F 1) (F 2) (F 3) (F 4)
      (hF 0 (by omega)) (hF 1 (by omega)) (hF 2 (by omega)) (hF 3 (by omega)) hcF
    have hInt (k : ℕ) : (∫ s in (0 : ℝ)..1, (1-s)^k * F 4 s) =
        (γ t)^4 * (∫ s in (0 : ℝ)..1, (1-s)^k * D 4 (x + (s * γ t) • u) (fun _ => u)) := by
      simp only [F, mul_left_comm ((1 - _) ^ k) ((γ t)^4), intervalIntegral.integral_const_mul]
    rw [hInt] at h0 h1
    simp only [F, zero_mul, one_mul, zero_smul, add_zero, pow_zero, pow_one, D,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply] at h0 h1
    refine ⟨h0, ?_⟩
    dsimp [D]
    apply (mul_left_cancel₀ hγ0.ne')
    calc
      γ t * fderiv ℝ f (x + γ t • u) u = _ := h1
      _ = _ := by ring
  have hNegPoint (x u : E) :
      deriv p t * (f (x + γ t • u) - f x) + p t * deriv γ t * fderiv ℝ f (x + γ t • u) u =
        (deriv p t * γ t + p t * deriv γ t) * fderiv ℝ f x u -
          (1 / 2) * D 2 x (fun _ => u) + (deriv q3 t / 6) * D 3 x (fun _ => u) +
            ∫ s in (0 : ℝ)..1, a s * D 4 (x + (s * γ t) • u) (fun _ => u) := by
    let F : ℝ → ℝ := fun s => D 4 (x + (s * γ t) • u) (fun _ => u)
    have hF : Continuous F := hDcont 4 (by omega) x u (fun _ => u)
    have h3 : Continuous (fun s : ℝ => (1-s)^3 * F s) := by fun_prop
    have h2 : Continuous (fun s : ℝ => (1-s)^2 * F s) := by fun_prop
    have hI : (∫ s in (0 : ℝ)..1, a s * F s) =
        (deriv p t * (γ t)^4 / 6) * (∫ s in (0 : ℝ)..1, (1-s)^3 * F s) +
        (p t * deriv γ t * (γ t)^3 / 2) * (∫ s in (0 : ℝ)..1, (1-s)^2 * F s) := by
      have he (s : ℝ) : a s * F s =
          (deriv p t * (γ t)^4 / 6) * ((1-s)^3 * F s) +
          (p t * deriv γ t * (γ t)^3 / 2) * ((1-s)^2 * F s) := by rw [← hremA]; ring
      simp only [he]
      rw [intervalIntegral.integral_add ((continuous_const.mul h3).intervalIntegrable _ _)
        ((continuous_const.mul h2).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    obtain ⟨hf0, hf1⟩ := hDiagTaylor x u
    change _ = _ - _ + _ + ∫ s in (0 : ℝ)..1, a s * F s
    rw [hf0, hf1, hI]
    linear_combination (D 2 x (fun _ => u)) * hcoef2 + (D 3 x (fun _ => u)) * hcoef3
  have hYae : AEMeasurable (Y t) P := by
    change AEMeasurable (fun ω => A ω + d t • G ω) P
    exact hA.aemeasurable.add (aemeasurable_const.smul hGae)
  have hHae (i : Fin n) : AEMeasurable (H i t) P := by
    dsimp [H]
    exact hYae.sub (((measurable_const.mul (hmmeas t ht i)).smul (hXmeas i)).aemeasurable)
  have hZae (i : Fin n) : AEMeasurable (Z i) P := (hCopy i).aemeasurable_fst
  have hZtae (i : Fin n) : AEMeasurable (Ztilde i) P := (hCopyTilde i).aemeasurable_fst
  have hnormSet : MeasurableSet {x : E | ‖x‖ ≤ MX} :=
    isClosed_le continuous_norm continuous_const |>.measurableSet
  have hZbdd (i : Fin n) : ∀ᵐ ω ∂P, ‖Z i ω‖ ≤ MX :=
    (hCopy i).symm.ae_mem_snd hnormSet (hMX i)
  have hZtbdd (i : Fin n) : ∀ᵐ ω ∂P, ‖Ztilde i ω‖ ≤ MX :=
    (hCopyTilde i).symm.ae_mem_snd hnormSet (hMX i)
  have hMFn : 0 ≤ Mf := (abs_nonneg (f 0)).trans (hMf 0).1
  have hMXn : 0 ≤ MX := by
    obtain ⟨ω, hω⟩ := (hMX (⟨0, hn⟩ : Fin n)).exists
    exact (norm_nonneg _).trans hω
  have hDjoint (k : ℕ) (hk : k ≤ 4) :
      Continuous (fun xv : E × (Fin k → E) => D k xv.1 xv.2) := by
    have hc : Continuous (iteratedFDeriv ℝ k f) :=
      ContDiff.continuous_iteratedFDeriv (by exact_mod_cast hk) hf
    dsimp [D]
    fun_prop
  have hDint (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (U : Ω → E) (v : Ω → Fin k → E)
      (hU : AEMeasurable U P) (hv : AEMeasurable v P)
      (hb : ∀ᵐ ω ∂P, ∀ j, ‖v ω j‖ ≤ MX) :
      Integrable (fun ω => D k (U ω) (v ω)) P := by
    have hae := (hDjoint k hk4).measurable.comp_aemeasurable (hU.prodMk hv)
    apply Integrable.of_bound hae.aestronglyMeasurable (Mf * MX^k)
    filter_upwards [hb] with ω hω
    calc
      _ ≤ ‖iteratedFDeriv ℝ k f (U ω)‖ * ∏ j : Fin k, ‖v ω j‖ :=
        (iteratedFDeriv ℝ k f (U ω)).le_opNorm _
      _ ≤ Mf * ∏ j : Fin k, MX := mul_le_mul ((hMf (U ω)).2 k hk1 hk4)
        (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hω j)) (by positivity) hMFn
      _ = _ := by simp
  have hProdLaw {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (U : Ω → α) (R : Ω → β) (hU : AEMeasurable U P) (hR : AEMeasurable R P)
      (hi : IndepFun U R P) (F : α × β → ℝ) (hF : Measurable F) :
      (∫ ω, F (U ω, R ω) ∂P) = ∫ v, F v ∂(Measure.map U P).prod (Measure.map R P) := by
    have he := (indepFun_iff_map_prod_eq_prod_map_map hU hR).1 hi
    rw [← he]
    exact (integral_map (hU.prodMk hR) hF.aemeasurable.aestronglyMeasurable).symm
  have hSubCopy {α : Type} [MeasurableSpace α] (U : Ω → α) (R R' : Ω → E)
      (hU : AEMeasurable U P) (hRR' : IdentDistrib R R' P P)
      (hi : IndepFun U R P) (hi' : IndepFun U R' P) (F : α × E → ℝ) (hF : Measurable F) :
      (∫ ω, F (U ω, R ω) ∂P) = ∫ ω, F (U ω, R' ω) ∂P := by
    have h1 := hProdLaw U R hU hRR'.aemeasurable_fst hi F hF
    have h2 := hProdLaw U R' hU hRR'.symm.aemeasurable_fst hi' F hF
    rw [h1, h2, hRR'.map_eq]
  let base (L : Finset (Fin n)) : Finset J := insert gi (L.map mi ∪ L.map xi)
  let pack (L : Finset (Fin n)) (ω : Ω) : E :=
    γ t • (∑ j ∈ L, mask t j ω • X j ω) + d t • G ω
  have hbaseMeas (L : Finset (Fin n)) (F : Finset J) (hL : base L ⊆ F) :
      ∃ Ψ : ((j : F) → T j) → E, Measurable Ψ ∧
        Ψ ∘ (fun ω (j : F) => W j ω) = pack L := by
    have hgF : gi ∈ F := hL (Finset.mem_insert_self ..)
    have hmF (j : Fin n) (hj : j ∈ L) : mi j ∈ F := hL (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩)))
    have hxF (j : Fin n) (hj : j ∈ L) : xi j ∈ F := hL (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩)))
    let Ψ : ((j : F) → T j) → E := fun w => γ t • (∑ j ∈ L, if hj : j ∈ L then
        (show ℝ from w ⟨mi j, hmF j hj⟩) • (show E from w ⟨xi j, hxF j hj⟩) else 0) +
        d t • (show E from w ⟨gi, hgF⟩)
    refine ⟨Ψ, ?_, ?_⟩
    · have hg : Measurable (fun w : (j : F) → T j => (show E from w ⟨gi, hgF⟩)) :=
        measurable_pi_apply (⟨gi, hgF⟩ : F)
      dsimp [Ψ]
      refine (measurable_const.smul (L.measurable_sum (fun j hj => ?_))).add (measurable_const.smul hg)
      simp only [dif_pos hj]
      have hm : Measurable (fun w : (j : F) → T j => (show ℝ from w ⟨mi j, hmF j hj⟩)) :=
        measurable_pi_apply (⟨mi j, hmF j hj⟩ : F)
      have hx : Measurable (fun w : (j : F) → T j => (show E from w ⟨xi j, hxF j hj⟩)) :=
        measurable_pi_apply (⟨xi j, hxF j hj⟩ : F)
      exact hm.smul hx
    · funext ω
      dsimp [Function.comp_apply, Ψ, pack]
      congr 2
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_pos hj]
  have hbase_mem (L : Finset (Fin n)) (j : J) : j ∈ base L ↔
      j = gi ∨ (∃ k ∈ L, mi k = j) ∨ (∃ k ∈ L, xi k = j) := by
    simp only [base, Finset.mem_insert, Finset.mem_union, Finset.mem_map]
  have hpackY : pack Finset.univ = Y t := rfl
  have hpackH (i : Fin n) : pack (Finset.univ.erase i) = H i t := by
    funext ω
    exact (hHform i ω).symm
  have hprojInd {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (F U : Finset J) (hFU : Disjoint F U)
      (P₁ : ((j : F) → T j) → α) (P₂ : ((j : U) → T j) → β)
      (h₁ : Measurable P₁) (h₂ : Measurable P₂) :
      IndepFun (fun ω => P₁ (fun j => W j ω)) (fun ω => P₂ (fun j => W j ω)) P :=
    (hblocks F U hFU).comp h₁ h₂
  have hproj_single (j : J) (F : Finset J) (hj : j ∉ F) :
      IndepFun (fun ω (k : F) => W k ω) (W j) P := by
    have hdj : Disjoint F {j} := by simpa only [Finset.disjoint_singleton_right] using hj
    let proj : ((k : (↑({j} : Finset J) : Set J)) → T k) → T j :=
      fun w => w ⟨j, Finset.mem_singleton.mpr rfl⟩
    have hpj : Measurable proj := measurable_pi_apply _
    exact hprojInd F {j} hdj id proj measurable_id hpj
  have hbaseInd (L : Finset (Fin n)) (j : J) (hj : j ∉ base L) :
      IndepFun (pack L) (W j) P := by
    obtain ⟨Ψ, hΨ, he⟩ := hbaseMeas L (base L) (fun _ h => h)
    rw [← he]
    exact (hproj_single j (base L) hj).comp hΨ measurable_id
  have hmemZ (L : Finset (Fin n)) (i : Fin n) : zi i ∉ base L := by
    simp [hbase_mem, gi, mi, xi, zi, Function.Embedding.coeFn_mk, I, J]
  have hmemZt (L : Finset (Fin n)) (i : Fin n) : zti i ∉ base L := by
    simp [hbase_mem, gi, mi, xi, zti, Function.Embedding.coeFn_mk, I, J]
  have hmemX (i : Fin n) : xi i ∉ base (Finset.univ.erase i) := by
    simp [hbase_mem, gi, mi, xi, Function.Embedding.coeFn_mk, I, J]
  have hmemM (i : Fin n) : mi i ∉ base (Finset.univ.erase i) := by
    simp [hbase_mem, gi, mi, xi, Function.Embedding.coeFn_mk, I, J]
  have hHX (i : Fin n) : IndepFun (H i t) (X i) P := by
    rw [← hpackH]
    exact hbaseInd _ (xi i) (hmemX i)
  have hHZ (i : Fin n) : IndepFun (H i t) (Z i) P := by
    rw [← hpackH]
    exact hbaseInd _ (zi i) (hmemZ _ i)
  have hHZt (i : Fin n) : IndepFun (H i t) (Ztilde i) P := by
    rw [← hpackH]
    exact hbaseInd _ (zti i) (hmemZt _ i)
  have hYZt (i : Fin n) : IndepFun (Y t) (Ztilde i) P := by
    rw [← hpackY]
    exact hbaseInd _ (zti i) (hmemZt _ i)
  have hPairInd (i : Fin n) (j : J) (hj : j ∉ insert (zti i) (base (Finset.univ.erase i))) :
      IndepFun (fun ω => (H i t ω, Ztilde i ω)) (W j) P := by
    let F := insert (zti i) (base (Finset.univ.erase i))
    obtain ⟨Ψ, hΨ, hΨeq⟩ := hbaseMeas (Finset.univ.erase i) F (fun _ h => Finset.mem_insert_of_mem h)
    let v : F := ⟨zti i, Finset.mem_insert_self ..⟩
    have hv : Measurable (fun w : (j : F) → T j => (show E from w v)) := measurable_pi_apply v
    let Q := fun w => (Ψ w, (show E from w v))
    have he : Q ∘ (fun ω (j : F) => W j ω) = (fun ω => (H i t ω, Ztilde i ω)) := by
      funext ω
      have h := congrFun (hΨeq.trans (hpackH i)) ω
      exact Prod.ext h rfl
    rw [← he]
    exact (hproj_single j F hj).comp (hΨ.prodMk hv) measurable_id
  have hHZX (i : Fin n) : IndepFun (fun ω => (H i t ω, Ztilde i ω)) (X i) P := by
    apply hPairInd i (xi i)
    simp only [Finset.mem_insert, not_or]
    refine ⟨?_, hmemX i⟩
    intro he
    change Sum.inr (some (.inl i) : I) = Sum.inr (some (.inr (.inr i))) at he
    cases he
  have hHZZ (i : Fin n) : IndepFun (fun ω => (H i t ω, Ztilde i ω)) (Z i) P := by
    apply hPairInd i (zi i)
    simp only [Finset.mem_insert, not_or]
    refine ⟨?_, hmemZ _ i⟩
    intro he
    change Sum.inr (some (.inr (.inl i)) : I) = Sum.inr (some (.inr (.inr i))) at he
    cases he
  have hMtrip (i : Fin n) : IndepFun (mask t i) (fun ω => (H i t ω, Ztilde i ω, X i ω)) P := by
    let F := insert (xi i) (insert (zti i) (base (Finset.univ.erase i)))
    obtain ⟨Ψ, hΨ, hΨeq⟩ := hbaseMeas (Finset.univ.erase i) F
      (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    let v : F := ⟨zti i, Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩
    let w : F := ⟨xi i, Finset.mem_insert_self ..⟩
    have hv : Measurable (fun q : (j : F) → T j => (show E from q v)) := measurable_pi_apply v
    have hw : Measurable (fun q : (j : F) → T j => (show E from q w)) := measurable_pi_apply w
    have hnot : mi i ∉ F := by
      change mi i ∉ insert (xi i) (insert (zti i) (base (Finset.univ.erase i)))
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, ?_, hmemM i⟩ <;> intro he <;> cases he
    let Q := fun q => (Ψ q, (show E from q v), (show E from q w))
    have he : Q ∘ (fun ω (j : F) => W j ω) = (fun ω => (H i t ω, Ztilde i ω, X i ω)) := by
      funext ω
      exact Prod.ext (congrFun (hΨeq.trans (hpackH i)) ω) rfl
    rw [← he]
    exact ((hproj_single (mi i) F hnot).comp (hΨ.prodMk (hv.prodMk hw)) measurable_id).symm
  have hBasis (v : E) : ∑ j : Fin r, v j • basisVec j = v := by
    ext k
    rw [Finset.sum_apply]
    simp [basisVec, apply_ite, mul_ite]
  have hExpand (k : ℕ) (L : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
      (v : Fin k → E) :
      L v = ∑ j : Fin k → Fin r, L (fun l => basisVec (j l)) * ∏ l : Fin k, v l (j l) := by
    calc
      _ = L (fun l => ∑ j : Fin r, v l j • basisVec j) := by simp only [hBasis]
      _ = ∑ j : Fin k → Fin r, L (fun l => v l (j l) • basisVec (j l)) :=
        L.map_sum (fun l j => v l j • basisVec j)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [L.map_smul_univ]
        exact mul_comm _ _
  have hCenterCoord (i : Fin n) (j : Fin r) : (∫ ω, X i ω j ∂P) = 0 := by
    have hi : Integrable (X i) P := Integrable.of_bound
      (hXmeas i).aemeasurable.aestronglyMeasurable MX (hMX i)
    let pj : E →L[ℝ] ℝ := ContinuousLinearMap.proj j
    change (∫ ω, pj (X i ω) ∂P) = 0
    rw [pj.integral_comp_comm hi, hCenter, map_zero]
  have hContract (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) (U R : Ω → E)
      (hU : AEMeasurable U P) (hR : AEMeasurable R P) (hIR : IndepFun U R P)
      (hRb : ∀ᵐ ω ∂P, ‖R ω‖ ≤ MX) :
      (∫ ω, D k (U ω) (fun _ => R ω) ∂P) =
        ∑ j : Fin k → Fin r,
          (∫ ω, D k (U ω) (fun l => basisVec (j l)) ∂P) *
            (∫ ω, ∏ l : Fin k, R ω (j l) ∂P) := by
    let A₀ (j : Fin k → Fin r) (x : E) := D k x (fun l => basisVec (j l))
    let B₀ (j : Fin k → Fin r) (x : E) := ∏ l : Fin k, x (j l)
    have hA₀ (j : Fin k → Fin r) : Continuous (A₀ j) :=
      (hDjoint k hk').comp (continuous_id.prodMk continuous_const)
    have hB₀ (j : Fin k → Fin r) : Continuous (B₀ j) := by
      dsimp [B₀]
      fun_prop
    have hi (j : Fin k → Fin r) : Integrable (fun ω => A₀ j (U ω) * B₀ j (R ω)) P := by
      let Cj := ∏ l : Fin k, ‖basisVec (j l)‖
      have hm := ((hA₀ j).measurable.comp_aemeasurable hU).mul
        ((hB₀ j).measurable.comp_aemeasurable hR)
      apply Integrable.of_bound hm.aestronglyMeasurable (Mf * Cj * MX^k)
      filter_upwards [hRb] with ω hω
      have hb : ‖B₀ j (R ω)‖ ≤ MX^k := by
        change ‖∏ l : Fin k, R ω (j l)‖ ≤ MX^k
        rw [norm_prod]
        calc
          _ ≤ ∏ _ : Fin k, MX := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun l _ => (norm_le_pi_norm (R ω) (j l)).trans hω)
          _ = _ := by simp
      have ha : ‖A₀ j (U ω)‖ ≤ Mf * Cj :=
        ((iteratedFDeriv ℝ k f (U ω)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((hMf (U ω)).2 k hk hk') (by positivity))
      rw [norm_mul]
      exact mul_le_mul ha hb (norm_nonneg _) (by positivity)
    calc
      _ = ∫ ω, ∑ j : Fin k → Fin r, A₀ j (U ω) * B₀ j (R ω) ∂P := by
        congr 1
        funext ω
        exact hExpand k (iteratedFDeriv ℝ k f (U ω)) (fun _ => R ω)
      _ = ∑ j : Fin k → Fin r, ∫ ω, A₀ j (U ω) * B₀ j (R ω) ∂P :=
        integral_finset_sum _ (fun j _ => hi j)
      _ = _ := Finset.sum_congr rfl fun j _ =>
        ((hIR.comp (hA₀ j).measurable (hB₀ j).measurable).integral_mul
          ((hA₀ j).measurable.comp_aemeasurable hU).aestronglyMeasurable
          ((hB₀ j).measurable.comp_aemeasurable hR).aestronglyMeasurable)
  have hCenterAt (i : Fin n) : (∫ ω, fderiv ℝ f (H i t ω) (X i ω) ∂P) = 0 := by
    have h := hContract 1 (by omega) (by omega) (H i t) (X i) (hHae i)
      (hXmeas i).aemeasurable (hHX i) (hMX i)
    rw [show (fun ω => fderiv ℝ f (H i t ω) (X i ω)) =
        (fun ω => D 1 (H i t ω) (fun _ => X i ω)) by
      funext ω; exact (iteratedFDeriv_one_apply (fun _ => X i ω)).symm, h]
    apply Finset.sum_eq_zero
    intro j _
    have he : (∫ ω, ∏ l : Fin 1, X i ω (j l) ∂P) = 0 := by
      simpa only [Fin.prod_univ_one] using hCenterCoord i (j 0)
    rw [he, mul_zero]
  have hHessCopy (i : Fin n) :
      (∫ ω, D 2 (H i t ω) (fun _ => X i ω) ∂P) =
        (∫ ω, D 2 (H i t ω) (fun _ => Ztilde i ω) ∂P) := by
    let F : E × E → ℝ := fun q => D 2 q.1 (fun _ => q.2)
    have hm : Measurable F := (hDjoint 2 (by omega)).measurable.comp
      (show Measurable (fun q : E × E => (q.1, fun _ : Fin 2 => q.2)) by fun_prop)
    exact hSubCopy (H i t) (X i) (Ztilde i) (hHae i) (hCopyTilde i).symm (hHX i) (hHZt i) F hm
  have hCubicCopy (i : Fin n) :
      (∫ ω, D 3 (H i t ω) (fun _ => X i ω) ∂P) =
        (∫ ω, D 3 (H i t ω) (fun _ => Ztilde i ω) ∂P) := by
    let F : E × E → ℝ := fun q => D 3 q.1 (fun _ => q.2)
    have hm : Measurable F := (hDjoint 3 (by omega)).measurable.comp
      (show Measurable (fun q : E × E => (q.1, fun _ : Fin 3 => q.2)) by fun_prop)
    exact hSubCopy (H i t) (X i) (Ztilde i) (hHae i) (hCopyTilde i).symm (hHX i) (hHZt i) F hm
  have hCoordMom (k : ℕ) (i : Fin n) (j : Fin k → Fin r) :
      (∫ ω, ∏ l : Fin k, Ztilde i ω (j l) ∂P) = (∫ ω, ∏ l : Fin k, X i ω (j l) ∂P) := by
    have hc : Continuous (fun x : E => ∏ l : Fin k, x (j l)) := by fun_prop
    exact ((hCopyTilde i).comp hc.measurable).integral_eq
  have hBasisB (j : Fin r) : ‖basisVec j‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro k
    by_cases he : j = k <;> simp [basisVec, he]
  have hBasisInt (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) (j : Fin k → Fin r) :
      Integrable (fun ω => D k (Y t ω) (fun l => basisVec (j l))) P := by
    have hm := (hDjoint k hk').measurable.comp_aemeasurable
      (hYae.prodMk (aemeasurable_const (b := fun l => basisVec (j l))))
    apply Integrable.of_bound hm.aestronglyMeasurable Mf
    filter_upwards with ω
    calc
      _ ≤ ‖iteratedFDeriv ℝ k f (Y t ω)‖ * ∏ l : Fin k, ‖basisVec (j l)‖ :=
        (iteratedFDeriv ℝ k f (Y t ω)).le_opNorm _
      _ ≤ Mf * ∏ _ : Fin k, (1 : ℝ) := mul_le_mul ((hMf _).2 k hk hk')
        (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun l _ => hBasisB (j l))) (by positivity) hMFn
      _ = _ := by simp
  have hYCubic :
      (∑ i : Fin n, ∫ ω, D 3 (Y t ω) (fun _ => Ztilde i ω) ∂P) =
        ∫ ω, ∑ j : Fin 3 → Fin r, D 3 (Y t ω) (fun l => basisVec (j l)) * K3 j ∂P := by
    simp only [fun i => hContract 3 (by omega) (by omega) (Y t) (Ztilde i) hYae
      (hZtae i) (hYZt i) (hZtbdd i), hCoordMom]
    rw [Finset.sum_comm, integral_finset_sum _ (fun j _ => (hBasisInt 3 (by omega) (by omega) j).mul_const _)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_mul_const, Finset.mul_sum]
  have hYHess :
      (∑ i : Fin n, ∫ ω, D 2 (Y t ω) (fun _ => Ztilde i ω) ∂P) =
        ∫ ω, ∑ j : Fin r, D 2 (Y t ω) (fun _ => Pi.single j (1 : ℝ)) ∂P := by
    simp only [fun i => hContract 2 (by omega) (by omega) (Y t) (Ztilde i) hYae
      (hZtae i) (hYZt i) (hZtbdd i), hCoordMom]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Fin.prod_univ_two, hIsotropic, mul_ite, mul_one, mul_zero]
    let e : (Fin 2 → Fin r) ≃ Fin r × Fin r :=
      { toFun := fun j => (j 0, j 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := by intro j; funext l; fin_cases l <;> rfl
        right_inv := by intro p; rfl }
    have hsingle (j : Fin r) : Pi.single j (1 : ℝ) = basisVec j := by
      ext k
      by_cases h : j = k
      · subst k; simp [basisVec]
      · simp [basisVec, h, Ne.symm h, Pi.single]
    simp only [hsingle]
    have he : (∑ j : Fin 2 → Fin r, if j 0 = j 1 then
          (∫ ω, D 2 (Y t ω) (fun l => basisVec (j l)) ∂P) else 0) =
        ∑ q : Fin r × Fin r, if q.1 = q.2 then
          (∫ ω, D 2 (Y t ω) (fun l => basisVec ((e.symm q) l)) ∂P) else 0 := by
      apply Fintype.sum_equiv e
      intro j
      simp only [Equiv.symm_apply_apply]
      rfl
    rw [he, Fintype.sum_prod_type]
    have hdiag (j : Fin r) : (fun l : Fin 2 => basisVec ((e.symm (j, j)) l)) = fun _ => basisVec j := by
      funext l
      fin_cases l <;> rfl
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, hdiag]
    exact (integral_finset_sum _ (fun j _ => hBasisInt 2 (by omega) (by omega) (fun _ => j))).symm
  have hD4bound (x : E) (v : Fin 4 → E) (hv : ∀ j, ‖v j‖ ≤ MX) :
      ‖D 4 x v‖ ≤ Mf * MX^4 := by
    calc
      _ ≤ ‖iteratedFDeriv ℝ 4 f x‖ * ∏ j : Fin 4, ‖v j‖ :=
        (iteratedFDeriv ℝ 4 f x).le_opNorm v
      _ ≤ Mf * ∏ _ : Fin 4, MX := mul_le_mul ((hMf x).2 4 (by omega) (by omega))
        (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hv j)) (by positivity) hMFn
      _ = _ := by simp
  have hag : Continuous a := by dsimp [a]; fun_prop
  have hbg : Continuous b := by dsimp [b]; fun_prop
  have hShift (i : Fin n) (ω : Ω) :
      Y t ω = H i t ω + (γ t * mask t i ω) • X i ω := by
    dsimp [H]
    abel
  let μI := (volume : Measure ℝ).restrict (Set.uIoc (0 : ℝ) 1)
  letI : IsFiniteMeasure μI := isFiniteMeasure_restrict.2 <| ne_of_lt <|
    (measure_mono Set.uIoc_subset_uIcc).trans_lt (isCompact_uIcc.measure_lt_top)
  have hWeighted (w : ℝ → ℝ) (hw : Continuous w) (U R : Ω → E) (v : Ω → Fin 4 → E)
      (hU : AEMeasurable U P) (hR : AEMeasurable R P) (hv : AEMeasurable v P)
      (hb : ∀ᵐ ω ∂P, ∀ l, ‖v ω l‖ ≤ MX) :
      Integrable (fun q : ℝ × Ω => w q.1 * D 4 (U q.2 + (q.1 * γ t) • R q.2) (v q.2))
        (μI.prod P) := by
    let μ := μI.prod P
    have hs : AEMeasurable (Prod.fst : ℝ × Ω → ℝ) μ := measurable_fst.aemeasurable
    have hq : Measure.QuasiMeasurePreserving (Prod.snd : ℝ × Ω → Ω) μ P :=
      Measure.quasiMeasurePreserving_snd
    have hUm := hU.comp_quasiMeasurePreserving hq
    have hRm := hR.comp_quasiMeasurePreserving hq
    have hvm := hv.comp_quasiMeasurePreserving hq
    have hsm : AEMeasurable (fun q : ℝ × Ω => U q.2 + (q.1 * γ t) • R q.2) μ :=
      hUm.add ((hs.mul aemeasurable_const).smul hRm)
    have hm := (hw.measurable.comp_aemeasurable hs).mul
      ((hDjoint 4 (by omega)).measurable.comp_aemeasurable (hsm.prodMk hvm))
    obtain ⟨C, hC⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := (1 : ℝ))).bddAbove_image
      (hw.norm.continuousOn)
    have hI : ∀ᵐ q : ℝ × Ω ∂μ, q.1 ∈ Set.uIoc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_uIoc)
    apply Integrable.of_bound hm.aestronglyMeasurable (C * (Mf * MX^4))
    filter_upwards [hI, hq.ae hb] with q hqI hqb
    rw [norm_mul]
    exact mul_le_mul (hC (Set.mem_image_of_mem _ (Set.uIoc_subset_uIcc hqI)))
      (hD4bound _ _ hqb) (norm_nonneg _)
      ((norm_nonneg (w q.1)).trans (hC (Set.mem_image_of_mem _ (Set.uIoc_subset_uIcc hqI))))
  have hRemDiag (w : ℝ → ℝ) (hw : Continuous w) (i : Fin n) :
      (∫ ω, (∫ s in (0 : ℝ)..1, w s * D 4 (H i t ω + (s * γ t) • X i ω) (fun _ => X i ω)) ∂P) =
        ∫ s in (0 : ℝ)..1,
          (∫ ω, w s * D 4 (H i t ω + (s * γ t) • Z i ω) (fun _ => Z i ω) ∂P) := by
    have hi := hWeighted w hw (H i t) (X i) (fun ω _ => X i ω) (hHae i)
      (hXmeas i).aemeasurable (aemeasurable_pi_lambda _ (fun _ => (hXmeas i).aemeasurable))
      (by filter_upwards [hMX i] with ω hω using fun _ => hω)
    rw [← intervalIntegral_integral_swap hi]
    congr 1
    funext s
    let F : E × E → ℝ := fun q => w s * D 4 (q.1 + (s * γ t) • q.2) (fun _ => q.2)
    have hF : Measurable F := measurable_const.mul ((hDjoint 4 (by omega)).measurable.comp
      (show Measurable (fun q : E × E => (q.1 + (s * γ t) • q.2, fun _ : Fin 4 => q.2)) by fun_prop))
    exact hSubCopy (H i t) (X i) (Z i) (hHae i) (hCopy i).symm (hHX i) (hHZ i) F hF
  let RA (i : Fin n) (s : ℝ) (ω : Ω) := a s * D 4 (H i t ω + (s * γ t) • Z i ω) (fun _ => Z i ω)
  have hNeg (i : Fin n) :
      deriv p t * (∫ ω, f (H i t ω + γ t • X i ω) - f (H i t ω) ∂P) +
        p t * deriv γ t * (∫ ω, fderiv ℝ f (H i t ω + γ t • X i ω) (X i ω) ∂P) =
      -(1/2) * (∫ ω, D 2 (H i t ω) (fun _ => Ztilde i ω) ∂P) +
        (deriv q3 t / 6) * (∫ ω, D 3 (H i t ω) (fun _ => Ztilde i ω) ∂P) +
        ∫ s in (0 : ℝ)..1, (∫ ω, RA i s ω ∂P) := by
    let U := H i t
    let X₀ := X i
    let U₁ : Ω → E := fun ω => U ω + γ t • X₀ ω
    have hU := hHae i
    have hX₀ : AEMeasurable X₀ P := (hXmeas i).aemeasurable
    have hU₁ : AEMeasurable U₁ P := hU.add (aemeasurable_const.smul hX₀)
    have hfbI (V : Ω → E) (hv : AEMeasurable V P) : Integrable (fun ω => f (V ω)) P :=
      Integrable.of_bound (hf.continuous.measurable.comp_aemeasurable hv).aestronglyMeasurable Mf
        (Filter.Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using (hMf (V ω)).1))
    have hID (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (V : Ω → E) (hv : AEMeasurable V P) :
        Integrable (fun ω => D k (V ω) (fun _ => X₀ ω)) P := by
      apply hDint k hk1 hk4 V _ hv (aemeasurable_pi_lambda _ (fun _ => hX₀))
      filter_upwards [hMX i] with ω hω using fun _ => hω
    have hDf (V : Ω → E) (hv : AEMeasurable V P) :
        Integrable (fun ω => fderiv ℝ f (V ω) (X₀ ω)) P := by
      simpa only [D, iteratedFDeriv_one_apply] using hID 1 (by omega) (by omega) V hv
    let R : Ω → ℝ := fun ω => ∫ s in (0 : ℝ)..1,
      a s * D 4 (U ω + (s * γ t) • X₀ ω) (fun _ => X₀ ω)
    have hi := hWeighted a hag U X₀ (fun ω _ => X₀ ω) hU hX₀
      (aemeasurable_pi_lambda _ (fun _ => hX₀)) (by filter_upwards [hMX i] with ω hω using fun _ => hω)
    have hR : Integrable R P := by
      simpa only [R, μI, Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hi.integral_prod_right
    let L : Ω → ℝ := fun ω => (deriv p t * γ t + p t * deriv γ t) * fderiv ℝ f (U ω) (X₀ ω)
    let Q : Ω → ℝ := fun ω => (1/2) * D 2 (U ω) (fun _ => X₀ ω)
    let C : Ω → ℝ := fun ω => (deriv q3 t / 6) * D 3 (U ω) (fun _ => X₀ ω)
    have hL : Integrable L P := (hDf U hU).const_mul _
    have hQ : Integrable Q P := (hID 2 (by omega) (by omega) U hU).const_mul _
    have hC : Integrable C P := (hID 3 (by omega) (by omega) U hU).const_mul _
    have he : (∫ ω, deriv p t * (f (U₁ ω) - f (U ω)) +
          p t * deriv γ t * fderiv ℝ f (U₁ ω) (X₀ ω) ∂P) =
        ∫ ω, L ω - Q ω + C ω + R ω ∂P := by
      congr 1
      funext ω
      exact hNegPoint (U ω) (X₀ ω)
    have hi1 : Integrable (fun ω => deriv p t * (f (U₁ ω) - f (U ω))) P :=
      ((hfbI U₁ hU₁).sub (hfbI U hU)).const_mul _
    have hi2 : Integrable (fun ω => p t * deriv γ t * fderiv ℝ f (U₁ ω) (X₀ ω)) P :=
      (hDf U₁ hU₁).const_mul _
    have hi3 : Integrable (fun ω => L ω - Q ω) P := hL.sub hQ
    have hi4 : Integrable (fun ω => L ω - Q ω + C ω) P := hi3.add hC
    rw [integral_add hi1 hi2, integral_add hi4 hR, integral_add hi3 hC,
      integral_sub hL hQ] at he
    simp only [L, Q, C, U, X₀, U₁, R, integral_const_mul, hCenterAt, mul_zero,
      zero_sub, hHessCopy, hCubicCopy, hRemDiag a hag] at he
    simpa only [RA, integral_const_mul, neg_mul] using he
  have hSwapFirst (k : ℕ) (hk : k ≤ 2) (x u w : E) (v : Fin k → E)
      (hs : IsSymmSndFDerivAt ℝ (iteratedFDeriv ℝ k f) x) :
      D (k+2) x (Fin.cons u (Fin.cons w v)) =
      D (k+2) x (Fin.cons w (Fin.cons u v)) := by
    let C : ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => E) ℝ →L[ℝ]
        (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    have hC : fderiv ℝ (iteratedFDeriv ℝ k f) = C ∘ iteratedFDeriv ℝ (k+1) f := fderiv_iteratedFDeriv
    have hdif : Differentiable ℝ (iteratedFDeriv ℝ (k+1) f) :=
      ContDiff.differentiable_iteratedFDeriv (by exact_mod_cast (show k+1 < 4 by omega)) hf
    have hCD : HasFDerivAt (fun L => C L) C (iteratedFDeriv ℝ (k+1) f x) := by
      exact @ContinuousLinearMap.hasFDerivAt ℝ _
        (ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => E) ℝ) _ _
        (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ) _ _ C _
    have hcomp := @HasFDerivAt.comp ℝ _ E _ _
      (ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => E) ℝ) _ _
      (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ) _ _
      _ _ x _ _ hCD (hdif x).hasFDerivAt
    have hd := hcomp.fderiv
    have he := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ => L v) (hs u w)
    change ((fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ k f)) x u) w) v =
      ((fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ k f)) x w) u) v at he
    rw [hC, hd] at he
    change ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) ℝ
      (fderiv ℝ (iteratedFDeriv ℝ (k+1) f) x u)) w) v =
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) ℝ
      (fderiv ℝ (iteratedFDeriv ℝ (k+1) f) x w)) u) v at he
    simpa only [D, iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons,
      continuousMultilinearCurryLeftEquiv_apply] using he
  have hQuadPoint (x u w : E) :
      D 2 (x + γ t • u) (fun _ => w) - D 2 x (fun _ => w) =
        γ t * D 3 x (Fin.cons u (fun _ => w)) + (γ t)^2 *
          (∫ s in (0 : ℝ)..1, (1-s) * D 4 (x + (s * γ t) • u) (Fin.cons u (Fin.cons u (fun _ => w)))) := by
    let V : Fin 2 → E := fun _ => w
    let F (s : ℝ) := D 2 (x + (s * γ t) • u) V
    let F' (s : ℝ) := γ t * D 3 (x + (s * γ t) • u) (Fin.cons u V)
    let F'' (s : ℝ) := (γ t)^2 * D 4 (x + (s * γ t) • u) (Fin.cons u (Fin.cons u V))
    have h1 (s : ℝ) : HasDerivAt F (F' s) s := hDline' 2 (by omega) x u V s
    have h2 (s : ℝ) : HasDerivAt F' (F'' s) s := by
      convert (hDline' 3 (by omega) x u (Fin.cons u V) s).const_mul (γ t) using 1
      dsimp [F'']; ring
    have hc1 : Continuous F' := continuous_const.mul (hDcont 3 (by omega) x u _)
    have hc2 : Continuous F'' := continuous_const.mul (hDcont 4 (by omega) x u _)
    have h0 := hFTC F F' h1 hc1
    have hh := hParts F' F'' h2 hc2 0
    norm_num at hh
    have he : F 1 - F 0 = F' 0 + (∫ s in (0 : ℝ)..1, (1-s) * F'' s) := by linarith
    simpa only [F, F', F'', V, one_mul, zero_mul, zero_smul, add_zero,
      mul_left_comm (1 - _) ((γ t)^2), intervalIntegral.integral_const_mul] using he
  have hCubePoint (x u w : E) :
      D 3 (x + γ t • u) (fun _ => w) - D 3 x (fun _ => w) =
        γ t * (∫ s in (0 : ℝ)..1, D 4 (x + (s * γ t) • u) (Fin.cons u (fun _ => w))) := by
    have he := hFTC _ _ (hDline' 3 (by omega) x u (fun _ => w))
      (continuous_const.mul (hDcont 4 (by omega) x u _))
    simpa only [one_mul, zero_mul, zero_smul, add_zero, intervalIntegral.integral_const_mul] using he.symm
  have hD0smooth : ContDiff ℝ 4 (iteratedFDeriv ℝ 0 f) := by
    let C := continuousMultilinearCurryFin0 ℝ E ℝ
    have he : iteratedFDeriv ℝ 0 f = C.symm ∘ f := by
      funext x
      apply ContinuousMultilinearMap.ext
      intro v
      exact (iteratedFDeriv_zero_apply v).trans
        (continuousMultilinearCurryFin0_symm_apply (f x) v).symm
    rw [he]
    exact C.symm.toContinuousLinearEquiv.contDiff.comp hf
  have hsmoothStep (k : ℕ) (m : WithTop ℕ∞) (hc : ContDiff ℝ (m+1) (iteratedFDeriv ℝ k f)) :
      ContDiff ℝ m (iteratedFDeriv ℝ (k+1) f) := by
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) ℝ
    have he : iteratedFDeriv ℝ (k+1) f = C.symm ∘ fderiv ℝ (iteratedFDeriv ℝ k f) := by
      rw [fderiv_iteratedFDeriv]
      funext x
      exact (C.symm_apply_apply (iteratedFDeriv ℝ (k+1) f x)).symm
    rw [he]
    exact C.symm.toContinuousLinearEquiv.contDiff.comp (hc.fderiv_right le_rfl)
  have hD1smooth : ContDiff ℝ 3 (iteratedFDeriv ℝ 1 f) := hsmoothStep 0 3 (by simpa using hD0smooth)
  have hD2smooth : ContDiff ℝ 2 (iteratedFDeriv ℝ 2 f) := hsmoothStep 1 2 (by simpa using hD1smooth)
  have hSchwarz (k : ℕ) (hk : k ≤ 2) (x : E) : IsSymmSndFDerivAt ℝ (iteratedFDeriv ℝ k f) x := by
    have he : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    have hm : minSmoothness ℝ 2 ≤ 2 := by rw [minSmoothness_of_isRCLikeNormedField]
    rcases he with rfl | rfl | rfl
    · exact (hD0smooth.of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)).contDiffAt.isSymmSndFDerivAt hm
    · exact (hD1smooth.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).contDiffAt.isSymmSndFDerivAt hm
    · exact hD2smooth.contDiffAt.isSymmSndFDerivAt hm
  have hLift (k : ℕ) (hk : k < 4) (v v' : Fin k → E)
      (he : ∀ x, D k x v = D k x v') (x u : E) : D (k+1) x (Fin.cons u v) = D (k+1) x (Fin.cons u v') := by
    have h₁ := hDline k hk x u v 0
    have h₂ := hDline k hk x u v' 0
    simp only [zero_smul, add_zero] at h₁ h₂
    have hf' : (fun s : ℝ => D k (x + s • u) v) = (fun s : ℝ => D k (x + s • u) v') := funext fun _ => he _
    rw [hf'] at h₁
    exact h₁.deriv.symm.trans h₂.deriv
  have hSwapB (x u w : E) :
      D 4 x (Fin.cons u (Fin.cons u (fun _ => w))) = D 4 x ![w,w,u,u] := by
    let v₂ (a b : E) : Fin 2 → E := Fin.cons a (Fin.cons b (fun _ : Fin 0 => b))
    let F (a b c d : E) : Fin 4 → E := Fin.cons a (Fin.cons b (v₂ c d))
    have h1 (a b c d : E) : D 4 x (F a b c d) = D 4 x (F b a c d) :=
      hSwapFirst 2 (by omega) x a b (v₂ c d) (hSchwarz 2 (by omega) x)
    have h2 (a b c d : E) : D 4 x (F a b c d) = D 4 x (F a c b d) :=
      hLift 3 (by omega) _ _ (fun y => hSwapFirst 1 (by omega) y b c _ (hSchwarz 1 (by omega) y)) x a
    have h3 (a b c d : E) : D 4 x (F a b c d) = D 4 x (F a b d c) :=
      hLift 3 (by omega) _ _ (fun y => hLift 2 (by omega) _ _
        (fun z => by
          have h := hSwapFirst 0 (by omega) z c d (fun i => Fin.elim0 i) (hSchwarz 0 (by omega) z)
          have hv (p q : E) : v₂ p q = Fin.cons p (Fin.cons q (fun i => Fin.elim0 i)) := by
            funext i; fin_cases i <;> rfl
          simpa only [← hv] using h) y b) x a
    have hl : Fin.cons u (Fin.cons u (fun _ => w)) = F u u w w := by funext i; fin_cases i <;> rfl
    have hr : ![w,w,u,u] = F w w u u := by funext i; fin_cases i <;> rfl
    rw [hl, hr, h2 u u w w, h1 u w u w, h3 w u u w, h2 w u w u]
  have hSwapC (x u w : E) : D 4 x (Fin.cons u (fun _ => w)) = D 4 x ![w,w,w,u] := by
    let v₀ : Fin 0 → E := fun i => Fin.elim0 i
    let F (a b c d : E) : Fin 4 → E := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d v₀)))
    have h1 : D 4 x (F u w w w) = D 4 x (F w u w w) :=
      hSwapFirst 2 (by omega) x u w _ (hSchwarz 2 (by omega) x)
    have h2 : D 4 x (F w u w w) = D 4 x (F w w u w) :=
      hLift 3 (by omega) _ _ (fun y => hSwapFirst 1 (by omega) y u w _ (hSchwarz 1 (by omega) y)) x w
    have h3 : D 4 x (F w w u w) = D 4 x (F w w w u) :=
      hLift 3 (by omega) _ _ (fun y => hLift 2 (by omega) _ _
        (fun z => hSwapFirst 0 (by omega) z u w v₀ (hSchwarz 0 (by omega) z)) y w) x w
    have hl : Fin.cons u (fun _ => w) = F u w w w := by funext i; fin_cases i <;> rfl
    have hr : ![w,w,w,u] = F w w w u := by funext i; fin_cases i <;> rfl
    exact (congrArg (D 4 x) hl).trans (h1.trans (h2.trans (h3.trans (congrArg (D 4 x) hr.symm))))
  have hMeanMask (i : Fin n) : (∫ ω, mask t i ω ∂P) = p t := by
    let S₁ : Set Ω := {ω | mask t i ω = 1}
    have hS₁ : MeasurableSet S₁ := (hmmeas t ht i) (measurableSet_singleton 1)
    have he : mask t i = S₁.indicator (1 : Ω → ℝ) := by
      funext ω
      rcases hmvalues t ht i ω with h | h
      · have hnot : ω ∉ S₁ := by simp [S₁, h]
        simp only [Set.indicator_of_notMem hnot, h]
      · have hmem : ω ∈ S₁ := h
        simp only [Set.indicator_of_mem hmem, Pi.one_apply, h]
    rw [he, integral_indicator_one hS₁]
    exact hmlaw t ht i
  let trio (i : Fin n) (ω : Ω) := (H i t ω, Ztilde i ω, X i ω)
  have htrio (i : Fin n) : AEMeasurable (trio i) P :=
    (hHae i).prodMk ((hZtae i).prodMk (hXmeas i).aemeasurable)
  have hMaskLinear (i : Fin n) (F : E × E × E → ℝ) (hF : Measurable F) :
      (∫ ω, mask t i ω * F (trio i ω) ∂P) = p t * (∫ ω, F (trio i ω) ∂P) := by
    have hi := ((hMtrip i).comp measurable_id hF).integral_mul
      (hmmeas t ht i).aemeasurable.aestronglyMeasurable
      (hF.comp_aemeasurable (htrio i)).aestronglyMeasurable
    simpa only [Function.comp_apply, Pi.mul_apply, id_eq, hMeanMask] using hi
  have hMaskDiff (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) (i : Fin n) :
      (∫ ω, D k (Y t ω) (fun _ => Ztilde i ω) ∂P) -
      (∫ ω, D k (H i t ω) (fun _ => Ztilde i ω) ∂P) =
      p t * (∫ ω, (D k (H i t ω + γ t • X i ω) (fun _ => Ztilde i ω) -
        D k (H i t ω) (fun _ => Ztilde i ω)) ∂P) := by
    let F : E × E × E → ℝ := fun q => D k (q.1 + γ t • q.2.2) (fun _ => q.2.1) - D k q.1 (fun _ => q.2.1)
    have hF : Measurable F :=
      ((hDjoint k hk').measurable.comp (show Measurable (fun q : E × E × E =>
        (q.1 + γ t • q.2.2, fun _ : Fin k => q.2.1)) by fun_prop)).sub
      ((hDjoint k hk').measurable.comp (show Measurable (fun q : E × E × E =>
        (q.1, fun _ : Fin k => q.2.1)) by fun_prop))
    have hI (U : Ω → E) (hU : AEMeasurable U P) : Integrable (fun ω => D k (U ω) (fun _ => Ztilde i ω)) P :=
      hDint k hk hk' U _ hU (aemeasurable_pi_lambda _ (fun _ => hZtae i))
        (by filter_upwards [hZtbdd i] with ω hω using fun _ => hω)
    have hYI := hI (Y t) hYae
    have hHI := hI (H i t) (hHae i)
    have hdiff := integral_sub hYI hHI
    rw [← hdiff]
    change _ = p t * (∫ ω, F (trio i ω) ∂P)
    rw [← hMaskLinear i F hF]
    apply integral_congr_ae
    filter_upwards with ω
    change D k (Y t ω) (fun _ => Ztilde i ω) - D k (H i t ω) (fun _ => Ztilde i ω) =
      mask t i ω * (D k (H i t ω + γ t • X i ω) (fun _ => Ztilde i ω) -
        D k (H i t ω) (fun _ => Ztilde i ω))
    rw [hShift i ω]
    rcases hmvalues t ht i ω with h | h <;> rw [h] <;>
      simp only [mul_zero, mul_one, zero_smul, add_zero, sub_self, zero_mul, one_mul]
  have hMixedCenter (i : Fin n) :
      (∫ ω, D 3 (H i t ω) (Fin.cons (X i ω) (fun _ => Ztilde i ω)) ∂P) = 0 := by
    let U : Ω → E × E := fun ω => (H i t ω, Ztilde i ω)
    let A₀ (j : Fin r) (v : E × E) := D 3 v.1 (Fin.cons (basisVec j) (fun _ => v.2))
    have hA₀ (j : Fin r) : Continuous (A₀ j) := by
      have hc : Continuous (fun v : E × E => (v.1, (Fin.cons (basisVec j) (fun _ : Fin 2 => v.2) : Fin 3 → E))) := by
        apply continuous_fst.prodMk
        apply continuous_pi
        intro k
        refine Fin.cases (motive := fun k => Continuous (fun v : E × E =>
          (Fin.cons (basisVec j) (fun _ : Fin 2 => v.2) : Fin 3 → E) k)) ?_ (fun l => ?_) k
        · simpa only [Fin.cons_zero] using (continuous_const : Continuous (fun _ : E × E => basisVec j))
        · simpa only [Fin.cons_succ] using (continuous_snd : Continuous (fun v : E × E => v.2))
      exact (hDjoint 3 (by omega)).comp hc
    have hU : AEMeasurable U P := (hHae i).prodMk (hZtae i)
    let L (v : E × E) : E →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ (fun _ => v.2)).comp
        (fderiv ℝ (iteratedFDeriv ℝ 2 f) v.1)
    have hLe (v : E × E) (u : E) : L v u = D 3 v.1 (Fin.cons u (fun _ => v.2)) := by
      simp only [L, D, iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
      rfl
    have hpw (ω : Ω) : D 3 (H i t ω) (Fin.cons (X i ω) (fun _ => Ztilde i ω)) =
        ∑ j : Fin r, A₀ j (U ω) * X i ω j := by
      change D 3 (U ω).1 (Fin.cons (X i ω) (fun _ => (U ω).2)) = _
      rw [← hLe]
      calc
        _ = L (U ω) (∑ j, X i ω j • basisVec j) := congrArg (L (U ω)) (hBasis (X i ω)).symm
        _ = _ := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [map_smul, hLe]
          exact mul_comm _ _
    have hAint (j : Fin r) : Integrable (fun ω => A₀ j (U ω) * X i ω j) P := by
      have hm := ((hA₀ j).measurable.comp_aemeasurable hU).mul
        ((measurable_pi_apply j).comp (hXmeas i)).aemeasurable
      let M := max 1 MX
      have hM : 0 ≤ M := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
      apply Integrable.of_bound hm.aestronglyMeasurable (Mf * M^3 * MX)
      filter_upwards [hMX i, hZtbdd i] with ω hx hz
      let vv : Fin 3 → E := Fin.cons (basisVec j) (fun _ : Fin 2 => Ztilde i ω)
      have hb (l : Fin 3) : ‖vv l‖ ≤ M := by
        refine Fin.cases (motive := fun l => ‖vv l‖ ≤ M) ?_ (fun l => ?_) l
        · exact (hBasisB j).trans (le_max_left 1 MX)
        · exact hz.trans (le_max_right 1 MX)
      have ha : ‖A₀ j (U ω)‖ ≤ Mf * M^3 := by
        calc
          _ ≤ ‖iteratedFDeriv ℝ 3 f (H i t ω)‖ * ∏ l : Fin 3,
              ‖vv l‖ :=
            (iteratedFDeriv ℝ 3 f (H i t ω)).le_opNorm _
          _ ≤ Mf * ∏ _ : Fin 3, M := mul_le_mul ((hMf _).2 3 (by omega) (by omega))
            (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun l _ => hb l)) (by positivity) hMFn
          _ = _ := by simp
      rw [norm_mul]
      exact mul_le_mul ha ((norm_le_pi_norm (X i ω) j).trans hx) (norm_nonneg _) (by positivity)
    simp only [hpw]
    rw [integral_finset_sum _ (fun j _ => hAint j)]
    apply Finset.sum_eq_zero
    intro j _
    have hi := ((hHZX i).comp (hA₀ j).measurable (measurable_pi_apply j)).integral_mul
      ((hA₀ j).measurable.comp_aemeasurable hU).aestronglyMeasurable
      (((measurable_pi_apply j).comp (hXmeas i)).aemeasurable.aestronglyMeasurable)
    change (∫ ω, A₀ j (U ω) * X i ω j ∂P) =
      (∫ ω, A₀ j (U ω) ∂P) * (∫ ω, X i ω j ∂P) at hi
    exact hi.trans (by rw [hCenterCoord, mul_zero])
  let vb (w u : E) : Fin 4 → E := ![w,w,u,u]
  let vc (w u : E) : Fin 4 → E := ![w,w,w,u]
  have hvb : Continuous (fun q : E × E => vb q.1 q.2) := by
    apply continuous_pi
    intro j
    fin_cases j <;> first | exact continuous_fst | exact continuous_snd
  have hvc : Continuous (fun q : E × E => vc q.1 q.2) := by
    apply continuous_pi
    intro j
    fin_cases j <;> first | exact continuous_fst | exact continuous_snd
  have hbV (w u : E) (hw : ‖w‖ ≤ MX) (hu : ‖u‖ ≤ MX) (j : Fin 4) : ‖vb w u j‖ ≤ MX := by
    fin_cases j <;> first | exact hw | exact hu
  have hcV (w u : E) (hw : ‖w‖ ≤ MX) (hu : ‖u‖ ≤ MX) (j : Fin 4) : ‖vc w u j‖ ≤ MX := by
    fin_cases j <;> first | exact hw | exact hu
  let R (v : E → E → Fin 4 → E) (w : ℝ → ℝ) (i : Fin n) (U : Ω → E) (s : ℝ) (ω : Ω) :=
    w s * D 4 (H i t ω + (s * γ t) • U ω) (v (Ztilde i ω) (U ω))
  have hMixWeight (v : E → E → Fin 4 → E) (hv : Continuous (fun q : E × E => v q.1 q.2))
      (hb : ∀ w u : E, ‖w‖ ≤ MX → ‖u‖ ≤ MX → ∀ j, ‖v w u j‖ ≤ MX)
      (w : ℝ → ℝ) (hw : Continuous w) (i : Fin n) (U : Ω → E)
      (hU : AEMeasurable U P) (hUb : ∀ᵐ ω ∂P, ‖U ω‖ ≤ MX) :
      Integrable (Function.uncurry (R v w i U)) (μI.prod P) :=
    hWeighted w hw (H i t) U _ (hHae i) hU
      (hv.measurable.comp_aemeasurable ((hZtae i).prodMk hU))
      (by filter_upwards [hZtbdd i, hUb] with ω h₁ h₂ using hb _ _ h₁ h₂)
  have hMixR (v : E → E → Fin 4 → E) (hv : Continuous (fun q : E × E => v q.1 q.2))
      (hb : ∀ w u : E, ‖w‖ ≤ MX → ‖u‖ ≤ MX → ∀ j, ‖v w u j‖ ≤ MX)
      (w : ℝ → ℝ) (hw : Continuous w) (i : Fin n) :
      (∫ ω, (∫ s in (0 : ℝ)..1, R v w i (X i) s ω) ∂P) =
        ∫ s in (0 : ℝ)..1, (∫ ω, R v w i (Z i) s ω ∂P) := by
    rw [← intervalIntegral_integral_swap (hMixWeight v hv hb w hw i (X i) (hXmeas i).aemeasurable (hMX i))]
    congr 1
    funext s
    let F : (E × E) × E → ℝ := fun q => w s * D 4 (q.1.1 + (s * γ t) • q.2) (v q.1.2 q.2)
    have hArg : Measurable (fun q : (E × E) × E => q.1.1 + (s * γ t) • q.2) := by fun_prop
    have hVarg : Measurable (fun q : (E × E) × E => (q.1.2, q.2)) := by fun_prop
    have hVec : Measurable (fun q : (E × E) × E => v q.1.2 q.2) := hv.measurable.comp hVarg
    have hVal : Measurable (fun q : (E × E) × E =>
      D 4 (q.1.1 + (s * γ t) • q.2) (v q.1.2 q.2)) := (hDjoint 4 (by omega)).measurable.comp (hArg.prodMk hVec)
    have hm : Measurable F := measurable_const.mul hVal
    exact hSubCopy (fun ω => (H i t ω, Ztilde i ω)) (X i) (Z i)
      ((hHae i).prodMk (hZtae i)) (hCopy i).symm (hHZX i) (hHZZ i) F hm
  let RB (i : Fin n) := R vb b i (Z i)
  let RC (i : Fin n) := R vc (fun _ => c) i (Z i)
  have hQuad (i : Fin n) :
      (1/2) * ((∫ ω, D 2 (Y t ω) (fun _ => Ztilde i ω) ∂P) -
        (∫ ω, D 2 (H i t ω) (fun _ => Ztilde i ω) ∂P)) =
      ∫ s in (0 : ℝ)..1, (∫ ω, RB i s ω ∂P) := by
    let w : ℝ → ℝ := fun s => 1-s
    have hw : Continuous w := by dsimp [w]; fun_prop
    let Q : Ω → ℝ := fun ω => ∫ s in (0 : ℝ)..1, R vb w i (X i) s ω
    have hQ : Integrable Q P := by
      simpa only [Q, μI, Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
        (hMixWeight vb hvb hbV w hw i (X i) (hXmeas i).aemeasurable (hMX i)).integral_prod_right
    let L : Ω → ℝ := fun ω => D 3 (H i t ω) (Fin.cons (X i ω) (fun _ => Ztilde i ω))
    have hL : Integrable L P := by
      apply hDint 3 (by omega) (by omega) _ _ (hHae i)
      · apply aemeasurable_pi_lambda
        intro j
        refine Fin.cases (motive := fun j => AEMeasurable (fun ω =>
          (Fin.cons (X i ω) (fun _ : Fin 2 => Ztilde i ω) : Fin 3 → E) j) P) ?_ (fun _ => ?_) j
        · simpa only [Fin.cons_zero] using (show AEMeasurable (X i) P from (hXmeas i).aemeasurable)
        · simpa only [Fin.cons_succ] using hZtae i
      · filter_upwards [hMX i, hZtbdd i] with ω hx hz
        intro j
        refine Fin.cases (motive := fun j => ‖(Fin.cons (X i ω)
          (fun _ : Fin 2 => Ztilde i ω) : Fin 3 → E) j‖ ≤ MX) ?_ (fun _ => ?_) j
        · simpa only [Fin.cons_zero] using hx
        · simpa only [Fin.cons_succ] using hz
    rw [hMaskDiff 2 (by omega) (by omega)]
    have he (ω : Ω) : D 2 (H i t ω + γ t • X i ω) (fun _ => Ztilde i ω) -
        D 2 (H i t ω) (fun _ => Ztilde i ω) = γ t * L ω + (γ t)^2 * Q ω := by
      simpa only [L, Q, R, w, vb, hSwapB] using hQuadPoint (H i t ω) (X i ω) (Ztilde i ω)
    simp only [he]
    have hLI : Integrable (fun ω => γ t * L ω) P := hL.const_mul _
    have hQI : Integrable (fun ω => (γ t)^2 * Q ω) P := hQ.const_mul _
    rw [integral_add hLI hQI, integral_const_mul, integral_const_mul]
    change (1/2) * (p t * (γ t * (∫ ω, D 3 (H i t ω) (Fin.cons (X i ω) (fun _ => Ztilde i ω)) ∂P) +
      (γ t)^2 * (∫ ω, (∫ s in (0 : ℝ)..1, R vb w i (X i) s ω) ∂P))) = _
    rw [hMixedCenter i, mul_zero, zero_add, hMixR vb hvb hbV w hw i]
    let cB := (1/2) * p t * (γ t)^2
    have heB (s : ℝ) (ω : Ω) : RB i s ω = cB * R vb w i (Z i) s ω := by
      change b s * _ = cB * ((1-s) * _)
      rw [← hremb]
      dsimp [cB]
      ring
    simp only [heB, integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp [cB]
    ring
  have hCubicR (i : Fin n) :
      (deriv q3 t / 6) * ((∫ ω, D 3 (H i t ω) (fun _ => Ztilde i ω) ∂P) -
        (∫ ω, D 3 (Y t ω) (fun _ => Ztilde i ω) ∂P)) =
      ∫ s in (0 : ℝ)..1, (∫ ω, RC i s ω ∂P) := by
    let w : ℝ → ℝ := fun _ => 1
    have hEq : (∫ ω, D 3 (H i t ω) (fun _ => Ztilde i ω) ∂P) -
        (∫ ω, D 3 (Y t ω) (fun _ => Ztilde i ω) ∂P) =
        - (p t * (∫ ω, (D 3 (H i t ω + γ t • X i ω) (fun _ => Ztilde i ω) -
          D 3 (H i t ω) (fun _ => Ztilde i ω)) ∂P)) := by
      rw [← hMaskDiff 3 (by omega) (by omega) i]
      ring
    rw [hEq]
    have he (ω : Ω) : D 3 (H i t ω + γ t • X i ω) (fun _ => Ztilde i ω) -
        D 3 (H i t ω) (fun _ => Ztilde i ω) = γ t * (∫ s in (0 : ℝ)..1, R vc w i (X i) s ω) := by
      simpa only [R, w, vc, one_mul, hSwapC] using hCubePoint (H i t ω) (X i ω) (Ztilde i ω)
    simp only [he, integral_const_mul, hMixR vc hvc hcV w continuous_const]
    have heC (s : ℝ) (ω : Ω) : RC i s ω = c * R vc w i (Z i) s ω := by
      simp only [RC, R, w, one_mul]
    simp only [heC, integral_const_mul, intervalIntegral.integral_const_mul, ← hremc]
    ring
  have hIV (i : Fin n) (s : ℝ) (U : Ω → E) (hU : AEMeasurable U P)
      (v : Ω → Fin 4 → E) (hv : AEMeasurable v P) (hb : ∀ᵐ ω ∂P, ∀ j, ‖v ω j‖ ≤ MX) :
      Integrable (fun ω => D 4 (H i t ω + (s * γ t) • U ω) (v ω)) P :=
    hDint 4 (by omega) (by omega) _ _ ((hHae i).add (aemeasurable_const.smul hU)) hv hb
  have hRAI (i : Fin n) (s : ℝ) : Integrable (RA i s) P :=
    (hIV i s (Z i) (hZae i) _ (aemeasurable_pi_lambda _ (fun _ => hZae i))
      (by filter_upwards [hZbdd i] with ω hω using fun _ => hω)).const_mul _
  have hRMI (i : Fin n) (s : ℝ) (v : E → E → Fin 4 → E) (hv : Continuous (fun q : E × E => v q.1 q.2))
      (hb : ∀ w u : E, ‖w‖ ≤ MX → ‖u‖ ≤ MX → ∀ j, ‖v w u j‖ ≤ MX) (w : ℝ → ℝ) :
      Integrable (R v w i (Z i) s) P :=
    (hIV i s (Z i) (hZae i) _ (hv.measurable.comp_aemeasurable ((hZtae i).prodMk (hZae i)))
      (by filter_upwards [hZtbdd i, hZbdd i] with ω h₁ h₂ using hb _ _ h₁ h₂)).const_mul _
  have hRAJ (i : Fin n) : IntervalIntegrable (fun s => ∫ ω, RA i s ω ∂P) volume 0 1 := by
    apply intervalIntegrable_iff.2
    exact (hWeighted a hag (H i t) (Z i) (fun ω _ => Z i ω) (hHae i) (hZae i)
      (aemeasurable_pi_lambda _ (fun _ => hZae i)) (by filter_upwards [hZbdd i] with ω hω using fun _ => hω)).integral_prod_left
  have hRMJ (i : Fin n) (v : E → E → Fin 4 → E) (hv : Continuous (fun q : E × E => v q.1 q.2))
      (hb : ∀ w u : E, ‖w‖ ≤ MX → ‖u‖ ≤ MX → ∀ j, ‖v w u j‖ ≤ MX) (w : ℝ → ℝ) (hw : Continuous w) :
      IntervalIntegrable (fun s => ∫ ω, R v w i (Z i) s ω ∂P) volume 0 1 :=
    intervalIntegrable_iff.2 (hMixWeight v hv hb w hw i (Z i) (hZae i) (hZbdd i)).integral_prod_left
  let JI (F : ℝ → Ω → ℝ) := ∫ s in (0 : ℝ)..1, (∫ ω, F s ω ∂P)
  have hMerge (i : Fin n) : JI (RA i) + JI (RB i) + JI (RC i) =
      JI (fun s ω => RA i s ω + RB i s ω + RC i s ω) := by
    have hBI (s : ℝ) : Integrable (RB i s) P := hRMI i s vb hvb hbV b
    have hCI (s : ℝ) : Integrable (RC i s) P := hRMI i s vc hvc hcV (fun _ => c)
    have hBJ : IntervalIntegrable (fun s => ∫ ω, RB i s ω ∂P) volume 0 1 := hRMJ i vb hvb hbV b hbg
    have hCJ : IntervalIntegrable (fun s => ∫ ω, RC i s ω ∂P) volume 0 1 :=
      hRMJ i vc hvc hcV (fun _ => c) continuous_const
    have he (s : ℝ) : (∫ ω, RA i s ω + RB i s ω + RC i s ω ∂P) =
        (∫ ω, RA i s ω ∂P) + (∫ ω, RB i s ω ∂P) + (∫ ω, RC i s ω ∂P) := by
      have hi : Integrable (fun ω => RA i s ω + RB i s ω) P := (hRAI i s).add (hBI s)
      rw [integral_add hi (hCI s), integral_add (hRAI i s) (hBI s)]
    simp only [JI, he]
    have hABJ : IntervalIntegrable (fun s => (∫ ω, RA i s ω ∂P) + (∫ ω, RB i s ω ∂P)) volume 0 1 :=
      (hRAJ i).add hBJ
    rw [intervalIntegral.integral_add hABJ hCJ, intervalIntegral.integral_add (hRAJ i) hBJ]
  let QY (i : Fin n) := ∫ ω, D 2 (Y t ω) (fun _ => Ztilde i ω) ∂P
  let QH (i : Fin n) := ∫ ω, D 2 (H i t ω) (fun _ => Ztilde i ω) ∂P
  let CY (i : Fin n) := ∫ ω, D 3 (Y t ω) (fun _ => Ztilde i ω) ∂P
  let CH (i : Fin n) := ∫ ω, D 3 (H i t ω) (fun _ => Ztilde i ω) ∂P
  have hJoin (i : Fin n) :
      (1/2) * QY i + (-(1/2) * QH i + (deriv q3 t / 6) * CH i + JI (RA i)) =
      (deriv q3 t / 6) * CY i + JI (fun s ω => RA i s ω + RB i s ω + RC i s ω) := by
    have hb : (1/2) * (QY i - QH i) = JI (RB i) := hQuad i
    have hc : (deriv q3 t / 6) * (CH i - CY i) = JI (RC i) := hCubicR i
    rw [← hMerge, ← hb, ← hc]
    ring
  have hQY : (∑ i, QY i) = ∫ ω, ∑ j : Fin r,
      iteratedFDeriv ℝ 2 f (Y t ω) (fun _ : Fin 2 => Pi.single j (1 : ℝ)) ∂P := hYHess
  rw [← hQY] at hraw'
  simp only [hNeg] at hraw'
  change HasDerivAt _ ((1/2) * (∑ i, QY i) + ∑ i : Fin n,
    (-(1/2) * QH i + (deriv q3 t / 6) * CH i + JI (RA i))) t at hraw'
  rw [Finset.mul_sum, ← Finset.sum_add_distrib] at hraw'
  simp only [hJoin] at hraw'
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hraw'
  have hcY : (∑ i : Fin n, CY i) = _ := hYCubic
  rw [hcY] at hraw'
  exact hraw'
  /- @proof-region region.target-node.session.830b19e0dec6613c end -/

end Statlib.Imported

