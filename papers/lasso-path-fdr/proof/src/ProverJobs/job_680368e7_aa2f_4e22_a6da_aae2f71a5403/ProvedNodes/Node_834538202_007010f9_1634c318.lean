import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1041065077_c5b1b2dd_7154ba95
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1575861129_b2646f5f_28cc4d52
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1929077745_c193304f_9fa0c521
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_2925636261_f267d7a5_8a5fa610
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_857842466_5d24d087_205515ea

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403




open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem joint_same_prior_approach_007010f9 : ∀ (delta eps : ℝ) (hDelta : 0 < delta)
    (hEpsPos : 0 < eps) (hEpsLt : eps < 1) (n p : ℕ → ℕ)
    (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m))
    (sStar : ℝ≥0) (hsStar : 0 < sStar)
    (u : ℝ) (huPos : 0 < u) (huLt : u < lassoUStar delta eps)
    (O : Set (ℝ × ℝ)) (hO : IsOpen O) (hBoundary : (u, lassoQStar delta eps u) ∈ O),
    let selected := fun (lam : ℝ) (m : ℕ) (sample : LassoSample (n m) (p m)) =>
      lassoSupport ((fitPath m).fit sample.1 (lassoResponse sample) lam)
    let countConverges := fun (prior : Measure ℝ) (s : ℝ≥0)
        (indices : ∀ m : ℕ, LassoSample (n m) (p m) → Finset (Fin (p m))) (limit : ℝ) =>
      ∀ tol : ℝ, 0 < tol →
        Tendsto (fun m : ℕ => (lassoWorkingLaw (n m) (p m) prior s).real
          {sample : LassoSample (n m) (p m) |
            tol < |((indices m sample).card : ℝ) / (p m : ℝ) - limit|}) atTop (𝓝 (0 : ℝ))
    let approaches := fun (prior : Measure ℝ) (s : ℝ≥0) (lam f d : ℝ) =>
      0 < lam ∧
      countConverges prior s (fun m sample => selected lam m sample \ lassoSupport sample.2.1) f ∧
      countConverges prior s (fun m sample => selected lam m sample ∩ lassoSupport sample.2.1) d ∧
      0 < f + d ∧ 0 < d / eps ∧ d / eps < lassoUStar delta eps ∧
      (d / eps, f / (f + d)) ∈ O
    ∃ (prior : Measure ℝ) (M rho lam0 lamPlus f0 d0 fPlus dPlus : ℝ),
      LassoPrior eps prior ∧ 1 < M ∧ 0 < rho ∧ rho < eps ∧
      prior = (ENNReal.ofReal (1 - eps) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal rho • Measure.dirac M +
        ENNReal.ofReal (eps - rho) • Measure.dirac (M⁻¹)) ∧
      approaches prior 0 lam0 f0 d0 ∧ approaches prior sStar lamPlus fPlus dPlus := by
  /- @proof-region region.target-node.session.668598f058be1014 begin -/
  classical
  intro delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio fitPath
    sStar hsStar u huPos huLt O hO hBoundary selected countConverges approaches
  let P (a : ℝ) := 2 * lassoPhi (-a)
  let A (a : ℝ) := 1 + a ^ 2
  let R0 (a : ℝ) := A a * P a - 2 * a * lassoPhiDensity a
  let rho (a : ℝ) := (delta - R0 a) / (A a - R0 a)
  let G (a : ℝ) := P a + (1 - P a) * rho a / eps
  obtain ⟨_, _, _, _, tb, htb, _, hAnti, hBij, hForm, hInterior, _⟩ :=
    closed_boundary_branch_b2646f5f delta eps hDelta hEpsPos hEpsLt
  have hBij' : Set.BijOn G (Set.Ici tb) (Set.Ioc 0 (lassoUStar delta eps)) := hBij
  have hu : u ∈ Set.Ioc 0 (lassoUStar delta eps) := ⟨huPos, huLt.le⟩
  obtain ⟨t, ht, hGt⟩ := hBij'.surjOn hu
  have hGtb : G tb = lassoUStar delta eps := by
    have htop : lassoUStar delta eps ∈ Set.Ioc 0 (lassoUStar delta eps) :=
      ⟨huPos.trans huLt, le_rfl⟩
    obtain ⟨b, hb, hbG⟩ := hBij'.surjOn htop
    have hGle : G tb ≤ lassoUStar delta eps := (hBij'.mapsTo (Set.mem_Ici.mpr le_rfl)).2
    by_contra hne
    have hblt : tb < b := lt_of_le_of_ne hb (fun he => hne (he ▸ hbG))
    have hh : G b < G tb := hAnti (Set.mem_Ici.mpr le_rfl) hb hblt
    exact (not_lt_of_ge hGle) (hbG ▸ hh)
  have htlt : tb < t := lt_of_le_of_ne ht (fun he => (ne_of_lt huLt) (hGt.symm.trans (he ▸ hGtb)))
  have htPos : 0 < t := htb.trans htlt
  let e := rho t
  obtain ⟨hePos, heLt, hSel, hRisk, k, hk, hDeriv⟩ := hInterior t htlt
  have hePos' : 0 < e := hePos
  have heLt' : e < eps := heLt
  have hSel' : P t + (1 - P t) * e < delta := hSel
  have hRisk' : lassoRisk e t = delta := hRisk
  have hDeriv' : HasDerivAt (lassoRisk e) k t := hDeriv
  have hQ : lassoQStar delta eps u =
      (1 - eps) * P t / ((1 - eps) * P t + eps * u) := (hForm u hu t ht hGt).2
  have hTrue : e + (eps - e) * P t = eps * u := by
    change P t + (1 - P t) * e / eps = u at hGt
    apply_fun (fun x : ℝ => x * eps) at hGt
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hEpsPos)] at hGt
    nlinarith
  let F (a : ℝ) := (1 - eps) * P a
  let W : Set (ℝ × ℝ) := {z | 0 < z.1 + z.2 ∧ 0 < z.2 / eps ∧
    z.2 / eps < lassoUStar delta eps}
  let transform (z : ℝ × ℝ) := (z.2 / eps, z.1 / (z.1 + z.2))
  let V := W ∩ transform ⁻¹' O
  have hSum : Continuous (fun z : ℝ × ℝ => z.1 + z.2) := continuous_fst.add continuous_snd
  have hPow : Continuous (fun z : ℝ × ℝ => z.2 / eps) := continuous_snd.div_const eps
  have hW : IsOpen W :=
    (isOpen_lt continuous_const hSum).inter
      ((isOpen_lt continuous_const hPow).inter (isOpen_lt hPow continuous_const))
  have hTransform : ContinuousOn transform W :=
    hPow.continuousOn.prodMk (continuous_fst.continuousOn.div hSum.continuousOn
      (fun z hz => ne_of_gt hz.1))
  have hV : IsOpen V := hTransform.isOpen_inter_preimage hW hO
  have hFP : 0 ≤ F t := by
    have hh := cdf_nonneg (gaussianReal 0 1) (-t)
    change 0 ≤ lassoPhi (-t) at hh
    exact mul_nonneg (sub_nonneg.mpr hEpsLt.le) (mul_nonneg (by norm_num) hh)
  have hCenter : (F t, e + (eps - e) * P t) ∈ V := by
    rw [hTrue]
    have hPower : eps * u / eps = u := by field_simp
    change (0 < F t + eps * u ∧ 0 < eps * u / eps ∧
      eps * u / eps < lassoUStar delta eps) ∧
      (eps * u / eps, F t / (F t + eps * u)) ∈ O
    rw [hPower, ← hQ]
    exact ⟨⟨add_pos_of_nonneg_of_pos hFP (mul_pos hEpsPos huPos), huPos, huLt⟩, hBoundary⟩
  have hk' : 0 < deriv (lassoRisk e) t := hDeriv'.deriv.symm ▸ hk
  have hsStarR : 0 < (sStar : ℝ) := by exact_mod_cast hsStar
  obtain ⟨M, aLo, aHi, kappa, hM, hLo, _, _, hkap, hprior, hH, _, hbr, hroot⟩ :=
    three_atom_scalar_bracket_c5b1b2dd delta eps e t (sStar : ℝ) hDelta hEpsPos hEpsLt
      hePos' heLt' htPos hsStarR hRisk' hk' hSel' V hV hCenter
  let prior : Measure ℝ := ENNReal.ofReal (1 - eps) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal e • Measure.dirac M + ENNReal.ofReal (eps - e) • Measure.dirac (M⁻¹)
  let tau := Real.sqrt M
  let J := prior.prod (gaussianReal 0 1)
  let H (a : ℝ) := J.real {z : ℝ × ℝ | a * tau < |z.1 + tau * z.2|}
  let D (a : ℝ) := J.real {z : ℝ × ℝ | z.1 ≠ 0 ∧ a * tau < |z.1 + tau * z.2|}
  let I := Set.Icc aLo aHi
  let lam (a : ℝ) := a * tau * (1 - H a / delta)
  have htau : 0 < tau := Real.sqrt_pos.2 (by linarith)
  have hlam : ∀ a ∈ I, 0 < lam a := by
    intro a ha
    have hGap : H a ≤ delta - kappa := (hbr a ha).1
    have hAlpha : 0 < a := hLo.trans_le ha.1
    have hFac : 0 < 1 - H a / delta := sub_pos.mpr ((div_lt_one hDelta).2 (by linarith))
    exact mul_pos (mul_pos hAlpha htau) hFac
  have hlamCont : ContinuousOn lam I := by
    have hHC : ContinuousOn H I := hH
    exact (continuous_id.continuousOn.mul continuous_const.continuousOn).mul
      (continuous_const.continuousOn.sub (hHC.div_const delta))
  let calibrated (s : ℝ≥0) (ell : ℝ) (z : ℝ × ℝ) :=
    0 < z.1 ∧ 0 < z.2 ∧
    z.2 ^ 2 = (s : ℝ) ^ 2 + (∫ bw : ℝ × ℝ,
      (Statlib.HighDim.MatrixAnalysis.soft (bw.1 + z.2 * bw.2) (z.1 * z.2) - bw.1) ^ 2 ∂J) / delta ∧
    ell = z.1 * z.2 * (1 - J.real {bw : ℝ × ℝ | z.1 * z.2 < |bw.1 + z.2 * bw.2|} / delta)
  have hCalRoot : ∀ s : ℝ≥0, 0 < s → s ≤ sStar →
      ∃ a ∈ I, calibrated s (lam a) (a, tau) := by
    intro s hs hsle
    have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
    have hsleR : (s : ℝ) ≤ (sStar : ℝ) := by exact_mod_cast hsle
    obtain ⟨a, ha, hv⟩ := hroot (s : ℝ) hsR hsleR
    refine ⟨a, ha, hLo.trans_le ha.1, htau, ?_, rfl⟩
    simpa only [Statlib.HighDim.MatrixAnalysis.soft, div_eq_mul_inv, mul_comm delta⁻¹] using hv
  obtain ⟨ap, hap, hCalp⟩ := hCalRoot sStar hsStar le_rfl
  obtain ⟨ap', tp', _, _, hUnique, hfp, hdp, _⟩ :=
    noisy_anchor_bands_c193304f delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio
      prior hprior sStar hsStar fitPath (lam ap) (hlam ap hap)
  have hpEq : (ap, tau) = (ap', tp') := hUnique (ap, tau) hCalp
  have hApproach : ∀ (s : ℝ≥0) (ell a : ℝ), a ∈ I → 0 < ell →
      countConverges prior s (fun m sample => selected ell m sample \ lassoSupport sample.2.1) (F a) →
      countConverges prior s (fun m sample => selected ell m sample ∩ lassoSupport sample.2.1) (D a) →
      approaches prior s ell (F a) (D a) := by
    intro s ell a ha hell hf hd
    have hv := (hbr a ha).2
    change (0 < F a + D a ∧ 0 < D a / eps ∧ D a / eps < lassoUStar delta eps) ∧
      (D a / eps, F a / (F a + D a)) ∈ O at hv
    exact ⟨hell, hf, hd, hv.1.1, hv.1.2.1, hv.1.2.2, hv.2⟩
  have hPlus : approaches prior sStar (lam ap) (F ap) (D ap) := by
    have hpa : ap = ap' := congrArg Prod.fst hpEq
    have hpt : tau = tp' := congrArg Prod.snd hpEq
    subst ap'
    subst tp'
    apply hApproach sStar (lam ap) ap hap (hlam ap hap)
    · have heq : F ap = 2 * (1 - eps) * lassoPhi (-ap) := by dsimp [F, P]; ring
      rw [heq]
      exact hfp
    · exact hdp
  let s (i : ℕ) : ℝ≥0 := sStar * ((i : ℝ≥0) + 1)⁻¹
  have hs : ∀ i, 0 < s i := by intro i; dsimp [s]; positivity
  have hsle : ∀ i, s i ≤ sStar := by
    intro i
    have hi : 1 ≤ (i : ℝ≥0) + 1 := by simp
    have hInv : ((i : ℝ≥0) + 1)⁻¹ ≤ 1 := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      simp
    simpa [s] using mul_le_mul_right hInv sStar
  have hsLim : Tendsto s atTop (𝓝 0) := by
    have hnat : Tendsto (fun i : ℕ => (i : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
    have hshift : Tendsto (fun i : ℕ => (i : ℝ≥0) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i => by simp) hnat
    simpa [s, Function.comp_def] using
      (tendsto_const_nhds (x := sStar)).mul (tendsto_inv_atTop_zero.comp hshift)
  choose as has hcas using fun i => hCalRoot (s i) (hs i) (hsle i)
  have hCompact : IsCompact I := isCompact_Icc
  obtain ⟨a0, ha0, phi, hphi, halim⟩ := hCompact.tendsto_subseq has
  have hWithin : Tendsto (as ∘ phi) atTop (𝓝[I] a0) :=
    tendsto_nhdsWithin_iff.mpr ⟨halim, Eventually.of_forall fun i => has (phi i)⟩
  have hLamAt : Tendsto lam (𝓝[I] a0) (𝓝 (lam a0)) := hlamCont a0 ha0
  have hEllLim : Tendsto (fun i => lam (as (phi i))) atTop (𝓝 (lam a0)) :=
    hLamAt.comp hWithin
  have hStateLim : Tendsto (fun i => (as (phi i), tau)) atTop (𝓝 (a0, tau)) :=
    halim.prodMk_nhds tendsto_const_nhds
  obtain ⟨f0, d0, _, _, hUniform, hTransfer⟩ :=
    noiseless_compact_transfer_f267d7a5 delta eps hDelta hEpsPos hEpsLt
      n p hnPos hpPos hn hp hRatio prior hprior fitPath
  have hRep := (hTransfer (lam a0) (fun i => s (phi i)) (fun i => lam (as (phi i)))
    (hlam a0 ha0) (fun i => hs (phi i)) (fun i => hlam _ (has (phi i)))
    (hsLim.comp hphi.tendsto_atTop) hEllLim).2 (a0, tau)
      ⟨fun i => (as (phi i), tau), fun i => hcas (phi i), hStateLim.mapClusterPt⟩
  have hf0 : f0 (lam a0) = F a0 := by
    calc
      _ = 2 * (1 - eps) * lassoPhi (-a0) := hRep.2.1
      _ = F a0 := by dsimp [F, P]; ring
  have hd0 : d0 (lam a0) = D a0 := hRep.2.2
  letI : IsProbabilityMeasure prior := hprior.1
  have hZeroCount (indices : ∀ m : ℕ, LassoSample (n m) (p m) → Finset (Fin (p m)))
      (L : ℝ) (hBound : ∀ tol : ℝ, 0 < tol →
        ∃ E : ∀ m, Set (LassoSample (n m) (p m)),
          (∀ m, MeasurableSet (E m)) ∧
          Tendsto (fun m => (lassoWorkingLaw (n m) (p m) prior 0).real (E m)) atTop (𝓝 1) ∧
          ∀ m sample, sample ∈ E m → |((indices m sample).card : ℝ) / (p m : ℝ) - L| ≤ tol) :
      countConverges prior 0 indices L := by
    intro tol htol
    obtain ⟨E, hE, hELim, hEBound⟩ := hBound tol htol
    have hUpper : Tendsto (fun m => 1 - (lassoWorkingLaw (n m) (p m) prior 0).real (E m))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hELim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun m => measureReal_nonneg) (fun m => ?_)
    let mu := lassoWorkingLaw (n m) (p m) prior 0
    letI : IsProbabilityMeasure mu := by dsimp [mu, lassoWorkingLaw]; infer_instance
    change mu.real _ ≤ 1 - mu.real (E m)
    rw [← probReal_compl_eq_one_sub (hE m)]
    refine measureReal_mono ?_ (measure_ne_top mu (E m)ᶜ)
    intro sample hbad hgood
    exact (not_lt_of_ge (hEBound m sample hgood)) hbad
  have hZero : approaches prior 0 (lam a0) (F a0) (D a0) := by
    apply hApproach 0 (lam a0) a0 ha0 (hlam a0 ha0)
    · apply hZeroCount
      intro tol htol
      obtain ⟨E, hE, hELim, hEBound⟩ := hUniform (lam a0) (lam a0) tol (hlam a0 ha0) le_rfl htol
      refine ⟨E, hE, hELim, fun m sample hsamp => ?_⟩
      rw [← hf0]
      exact (hEBound m sample hsamp (lam a0) ⟨le_rfl, le_rfl⟩).1
    · apply hZeroCount
      intro tol htol
      obtain ⟨E, hE, hELim, hEBound⟩ := hUniform (lam a0) (lam a0) tol (hlam a0 ha0) le_rfl htol
      refine ⟨E, hE, hELim, fun m sample hsamp => ?_⟩
      rw [← hd0]
      exact (hEBound m sample hsamp (lam a0) ⟨le_rfl, le_rfl⟩).2
  exact ⟨prior, M, e, lam a0, lam ap, F a0, D a0, F ap, D ap,
    hprior, hM, hePos', heLt', rfl, hZero, hPlus⟩
  /- @proof-region region.target-node.session.668598f058be1014 end -/

end

end Statlib.Imported

