import Lean
import ProverJobs.job_paper_0a565700c25942ebb317cb116b1f2d12.Vocabulary
import ProverJobs.job_paper_0a565700c25942ebb317cb116b1f2d12.Base

namespace PaperProofTasks.job_paper_0a565700c25942ebb317cb116b1f2d12

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_0a565700c25942ebb317cb116b1f2d12.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_0a565700c25942ebb317cb116b1f2d12.Statlib
open MeasureTheory Filter Topology
open scoped Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_0a565700c25942ebb317cb116b1f2d12.Statlib
open MeasureTheory Filter Topology
open scoped Topology

set_option autoImplicit false in
theorem smooth_segment_score_approximation_5d04a66f : ∀ (p : ℕ) (f : ℝ → (Fin p → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 (fun z : ℝ × (Fin p → ℝ) => f z.1 z.2))
    (γstar hatG wstar hatW : Fin p → ℝ),
    |hatS0 f hatG hatW - hatS0 f γstar wstar|
      ≤ |∑ j : Fin p, (wstar j - hatW j) * dGamma f 0 γstar j|
        + (⨆ v ∈ Set.Icc (0 : ℝ) 1, ‖stabilityVec f hatG γstar hatW v‖)
            * Statlib.HighDim.Vocabulary.l1Norm (hatG - γstar) := by
  /- @proof-region region.target-node.session.6c25492c78209fa8 begin -/
  intro p f hf γstar hatG wstar hatW
  let g : ℝ → ℝ := fun v =>
    dTheta f 0 (gammaPath γstar hatG v)
      - ∑ j : Fin p, hatW j * dGamma f 0 (gammaPath γstar hatG v) j
  let M : ℝ := ⨆ v ∈ Set.Icc (0 : ℝ) 1, ‖stabilityVec f hatG γstar hatW v‖
  let F : ℝ × (Fin p → ℝ) → ℝ := fun z => f z.1 z.2
  have hF : ContDiff ℝ 2 F := hf
  have hdTheta_fderiv : ∀ (θ : ℝ) (γ : Fin p → ℝ),
      dTheta f θ γ = fderiv ℝ F (θ, γ) (1, (0 : Fin p → ℝ)) := by
    intro θ γ
    have hFat : DifferentiableAt ℝ F (θ, γ) :=
      hF.contDiffAt.differentiableAt (by norm_num)
    have hline : HasDerivAt (fun t : ℝ => (t, γ)) ((1 : ℝ), (0 : Fin p → ℝ)) θ := by
      have hbase : HasDerivAt
          (fun t : ℝ => ((0 : ℝ), γ) + t • ((1 : ℝ), (0 : Fin p → ℝ)))
          ((1 : ℝ), (0 : Fin p → ℝ)) θ := by
        have h := (hasDerivAt_id θ).smul_const ((1 : ℝ), (0 : Fin p → ℝ))
        simpa using h.const_add ((0 : ℝ), γ)
      simpa using hbase
    have hcomp := (hFat.hasFDerivAt).comp_hasDerivAt θ hline
    simpa [dTheta, F, Function.comp] using hcomp.deriv
  have hdGamma_fderiv : ∀ (θ : ℝ) (γ : Fin p → ℝ) (j : Fin p),
      dGamma f θ γ j = fderiv ℝ F (θ, γ) (0, Pi.single j (1 : ℝ)) := by
    intro θ γ j
    let c : ℝ × (Fin p → ℝ) := (θ, Function.update γ j 0)
    let v : ℝ × (Fin p → ℝ) := (0, Pi.single j (1 : ℝ))
    have hline_eq : (fun t : ℝ => c + t • v)
        = fun t : ℝ => (θ, Function.update γ j t) := by
      funext t
      apply Prod.ext
      · simp [c, v]
      · funext i
        by_cases hi : i = j
        · subst hi
          simp [c, v, Function.update, Pi.single]
        · simp [c, v, Function.update, Pi.single, hi]
    have hline : HasDerivAt (fun t : ℝ => (θ, Function.update γ j t)) v (γ j) := by
      rw [← hline_eq]
      have h := (hasDerivAt_id (γ j)).smul_const v
      simpa using h.const_add c
    have hFat : DifferentiableAt ℝ F (θ, Function.update γ j (γ j)) := by
      simpa using (hF.contDiffAt (x := (θ, γ))).differentiableAt (by norm_num)
    have hcomp := (hFat.hasFDerivAt).comp_hasDerivAt (γ j) hline
    simpa [dGamma, F, Function.comp] using hcomp.deriv
  have hF_fderiv : ContDiff ℝ 1 (fderiv ℝ F) := by
    exact hF.fderiv_right (by norm_num)
  have hpair : ContDiff ℝ 1 (fun γ : Fin p → ℝ => ((0 : ℝ), γ)) := by
    exact contDiff_const.prodMk contDiff_id
  have hmap_fderiv : ContDiff ℝ 1 (fun γ : Fin p → ℝ => fderiv ℝ F (0, γ)) := by
    exact hF_fderiv.comp hpair
  let Hθ : (Fin p → ℝ) → ℝ := fun γ => dTheta f 0 γ
  have hHθ_cont : ContDiff ℝ 1 Hθ := by
    have happly := hmap_fderiv.clm_apply
      (contDiff_const (c := ((1 : ℝ), (0 : Fin p → ℝ))))
    rw [show Hθ = fun γ => (fderiv ℝ F (0, γ)) ((1 : ℝ), (0 : Fin p → ℝ)) from by
      funext γ
      exact hdTheta_fderiv 0 γ]
    exact happly
  have hHk_cont : ∀ k : Fin p,
      ContDiff ℝ 1 (fun γ => dGamma f 0 γ k) := by
    intro k
    have happly := hmap_fderiv.clm_apply
      (contDiff_const (c := ((0 : ℝ), Pi.single k (1 : ℝ))))
    rw [show (fun γ => dGamma f 0 γ k)
        = fun γ => (fderiv ℝ F (0, γ)) (0, Pi.single k (1 : ℝ)) from by
      funext γ
      exact hdGamma_fderiv 0 γ k]
    exact happly
  have hg0 : g 0 = hatS0 f hatG hatW := by
    dsimp only [g, hatS0]
    unfold gammaPath
    simp
  have hg1 : g 1 = hatS0 f γstar wstar
      + ∑ j : Fin p, (wstar j - hatW j) * dGamma f 0 γstar j := by
    dsimp only [g, hatS0]
    unfold gammaPath
    simp only [one_mul, sub_self, zero_mul, add_zero]
    have hsum : (∑ j : Fin p, (wstar j - hatW j) * dGamma f 0 γstar j)
        = (∑ j : Fin p, wstar j * dGamma f 0 γstar j)
          - ∑ j : Fin p, hatW j * dGamma f 0 γstar j := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    change dTheta f 0 γstar - ∑ x : Fin p, hatW x * dGamma f 0 γstar x
      = dTheta f 0 γstar - ∑ j : Fin p, wstar j * dGamma f 0 γstar j
        + ((∑ j : Fin p, wstar j * dGamma f 0 γstar j)
          - ∑ j : Fin p, hatW j * dGamma f 0 γstar j)
    ring
  have hupdate_hasDeriv : ∀ (γ : Fin p → ℝ) (j : Fin p) (t : ℝ),
      HasDerivAt (fun s : ℝ => Function.update γ j s) (Pi.single j (1 : ℝ)) t := by
    intro γ j t
    rw [hasDerivAt_pi]
    intro i
    by_cases hi : i = j
    · subst i
      simpa [Pi.single] using hasDerivAt_id t
    · have hfun : (fun s : ℝ => Function.update γ j s i) = fun _ => γ i := by
        funext s
        simp [Function.update, hi]
      rw [hfun]
      have hzero : (Pi.single j (1 : ℝ) : Fin p → ℝ) i = 0 := by
        simp [Pi.single, hi]
      rw [hzero]
      exact hasDerivAt_const t (γ i)
  have hHθ_coord : ∀ (γ : Fin p → ℝ) (j : Fin p),
      fderiv ℝ Hθ γ (Pi.single j (1 : ℝ)) = dThetaGamma f 0 γ j := by
    intro γ j
    have hHdiff : DifferentiableAt ℝ Hθ γ :=
      hHθ_cont.contDiffAt.differentiableAt (by norm_num)
    have hFderivAt : HasFDerivAt Hθ (fderiv ℝ Hθ γ) (Function.update γ j (γ j)) := by
      simpa using hHdiff.hasFDerivAt
    have hder := hFderivAt.comp_hasDerivAt (γ j) (hupdate_hasDeriv γ j (γ j))
    simpa [dThetaGamma, Hθ, Function.comp] using hder.deriv.symm
  have hHk_coord : ∀ (γ : Fin p → ℝ) (i j : Fin p),
      fderiv ℝ (fun γ => dGamma f 0 γ i) γ (Pi.single j (1 : ℝ))
        = dGammaGamma f 0 γ i j := by
    intro γ i j
    have hHdiff : DifferentiableAt ℝ (fun γ => dGamma f 0 γ i) γ :=
      (hHk_cont i).contDiffAt.differentiableAt (by norm_num)
    have hFderivAt : HasFDerivAt (fun γ => dGamma f 0 γ i)
        (fderiv ℝ (fun γ => dGamma f 0 γ i) γ) (Function.update γ j (γ j)) := by
      simpa using hHdiff.hasFDerivAt
    have hder := hFderivAt.comp_hasDerivAt (γ j) (hupdate_hasDeriv γ j (γ j))
    simpa [dGammaGamma, Function.comp] using hder.deriv.symm
  have hfderiv_pi_apply : ∀ (H : (Fin p → ℝ) → ℝ) (x w : Fin p → ℝ),
      fderiv ℝ H x w
        = ∑ j : Fin p, w j * fderiv ℝ H x (Pi.single j (1 : ℝ)) := by
    intro H x w
    have hw_apply : ∀ k : Fin p,
        (∑ j : Fin p, w j • (Pi.single j (1 : ℝ) : Fin p → ℝ)) k = w k := by
      intro k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · simp [Pi.single]
      · intro j _ hj
        have hsingle : (Pi.single j (1 : ℝ) : Fin p → ℝ) k = 0 := by
          simp [Pi.single, Ne.symm hj]
        simp [hsingle]
      · intro hk
        simp at hk
    have hw : w = ∑ j : Fin p, w j • (Pi.single j (1 : ℝ) : Fin p → ℝ) := by
      funext k
      exact (hw_apply k).symm
    calc fderiv ℝ H x w
        = fderiv ℝ H x
            (∑ j : Fin p, w j • (Pi.single j (1 : ℝ) : Fin p → ℝ)) := by
          exact congrArg (fun z => fderiv ℝ H x z) hw
      _ = ∑ j : Fin p, w j * fderiv ℝ H x (Pi.single j (1 : ℝ)) := by
          simp only [map_sum, map_smul, smul_eq_mul]
  let W : Fin p → ℝ := fun j => γstar j - hatG j
  have hgammaPath_hasDeriv : ∀ v : ℝ,
      HasDerivAt (fun s : ℝ => gammaPath γstar hatG s) W v := by
    intro v
    rw [hasDerivAt_pi]
    intro j
    have hA : HasDerivAt (fun s : ℝ => s * γstar j) (γstar j) v := by
      simpa using (hasDerivAt_id v).mul_const (γstar j)
    have hB : HasDerivAt (fun s : ℝ => (1 - s) * hatG j) (-hatG j) v := by
      have h := ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).mul_const (hatG j)
      simpa using h
    have hsum := hA.add hB
    have hlin : HasDerivAt (fun s : ℝ => s * γstar j + (1 - s) * hatG j)
        (γstar j - hatG j) v := by
      simpa [sub_eq_add_neg] using hsum
    simpa [gammaPath, W] using hlin
  have hg_hasDeriv : ∀ v : ℝ,
      HasDerivAt g
        (fderiv ℝ Hθ (gammaPath γstar hatG v) W
          - ∑ k : Fin p, hatW k *
              fderiv ℝ (fun γ => dGamma f 0 γ k) (gammaPath γstar hatG v) W) v := by
    intro v
    let γv : Fin p → ℝ := gammaPath γstar hatG v
    have hθ_diff : DifferentiableAt ℝ Hθ γv :=
      hHθ_cont.contDiffAt.differentiableAt (by norm_num)
    have hθ_fderivAt : HasFDerivAt Hθ (fderiv ℝ Hθ γv)
        (gammaPath γstar hatG v) := by
      simpa [γv] using hθ_diff.hasFDerivAt
    have hθ_comp : HasDerivAt (fun s : ℝ => Hθ (gammaPath γstar hatG s))
        (fderiv ℝ Hθ γv W) v := by
      simpa [Function.comp] using
        hθ_fderivAt.comp_hasDerivAt v (hgammaPath_hasDeriv v)
    have hk_comp : ∀ k : Fin p,
        HasDerivAt (fun s : ℝ => dGamma f 0 (gammaPath γstar hatG s) k)
          (fderiv ℝ (fun γ => dGamma f 0 γ k) γv W) v := by
      intro k
      have hk_diff : DifferentiableAt ℝ (fun γ => dGamma f 0 γ k) γv :=
        (hHk_cont k).contDiffAt.differentiableAt (by norm_num)
      have hk_fderivAt : HasFDerivAt (fun γ => dGamma f 0 γ k)
          (fderiv ℝ (fun γ => dGamma f 0 γ k) γv)
          (gammaPath γstar hatG v) := by
        simpa [γv] using hk_diff.hasFDerivAt
      simpa [Function.comp] using
        hk_fderivAt.comp_hasDerivAt v (hgammaPath_hasDeriv v)
    have hsum_comp : HasDerivAt
        (fun s : ℝ => ∑ k : Fin p, hatW k * dGamma f 0 (gammaPath γstar hatG s) k)
        (∑ k : Fin p, hatW k *
          fderiv ℝ (fun γ => dGamma f 0 γ k) γv W) v := by
      have h := HasDerivAt.sum (u := Finset.univ) (fun k _ =>
        (hk_comp k).const_mul (hatW k))
      have hfun : (∑ k : Fin p, fun y : ℝ =>
            hatW k * dGamma f 0 (gammaPath γstar hatG y) k)
          = fun s : ℝ => ∑ k : Fin p,
              hatW k * dGamma f 0 (gammaPath γstar hatG s) k := by
        funext s
        simp only [Finset.sum_apply]
      rw [hfun] at h
      exact h
    have hg_v := hθ_comp.sub hsum_comp
    simpa [g, Hθ, γv] using hg_v
  have hdiff : ∀ v ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ g v := by
    intro v _
    exact (hg_hasDeriv v).differentiableAt
  have hderiv : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      deriv g v = -∑ j : Fin p,
        stabilityVec f hatG γstar hatW v j * (hatG j - γstar j) := by
    intro v _
    let γv : Fin p → ℝ := gammaPath γstar hatG v
    have hθ_expand : fderiv ℝ Hθ γv W
        = ∑ j : Fin p, W j * dThetaGamma f 0 γv j := by
      rw [hfderiv_pi_apply Hθ γv W]
      apply Finset.sum_congr rfl
      intro j _
      rw [hHθ_coord γv j]
    have hk_expand : ∀ k : Fin p,
        fderiv ℝ (fun γ => dGamma f 0 γ k) γv W
          = ∑ j : Fin p, W j * dGammaGamma f 0 γv k j := by
      intro k
      rw [hfderiv_pi_apply (fun γ => dGamma f 0 γ k) γv W]
      apply Finset.sum_congr rfl
      intro j _
      rw [hHk_coord γv k j]
    rw [(hg_hasDeriv v).deriv, hθ_expand]
    have hsum_expand :
        (∑ k : Fin p, hatW k *
          fderiv ℝ (fun γ => dGamma f 0 γ k) γv W)
          = ∑ k : Fin p, hatW k * ∑ j : Fin p,
              W j * dGammaGamma f 0 γv k j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hk_expand k]
    rw [hsum_expand]
    have hswap :
        (∑ k : Fin p, hatW k * ∑ j : Fin p,
            W j * dGammaGamma f 0 γv k j)
          = ∑ j : Fin p, W j * ∑ k : Fin p,
              hatW k * dGammaGamma f 0 γv k j := by
      calc (∑ k : Fin p, hatW k * ∑ j : Fin p,
              W j * dGammaGamma f 0 γv k j)
          = ∑ k : Fin p, ∑ j : Fin p,
              hatW k * (W j * dGammaGamma f 0 γv k j) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.mul_sum]
        _ = ∑ j : Fin p, ∑ k : Fin p,
              hatW k * (W j * dGammaGamma f 0 γv k j) := by
            rw [Finset.sum_comm]
        _ = ∑ j : Fin p, W j * ∑ k : Fin p,
              hatW k * dGammaGamma f 0 γv k j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            ring
    rw [hswap, ← Finset.sum_sub_distrib]
    rw [show -(∑ j : Fin p, stabilityVec f hatG γstar hatW v j
          * (hatG j - γstar j))
        = ∑ j : Fin p, -(stabilityVec f hatG γstar hatW v j
          * (hatG j - γstar j)) by simp]
    apply Finset.sum_congr rfl
    intro j _
    simp only [stabilityVec, γv, W]
    ring
  have hdThetaGamma_cont : ∀ j : Fin p,
      Continuous (fun γ => dThetaGamma f 0 γ j) := by
    intro j
    have hfd : ContDiff ℝ 0 (fderiv ℝ Hθ) :=
      hHθ_cont.fderiv_right (m := 0) (by norm_num)
    have happly := hfd.clm_apply
      (contDiff_const (c := (Pi.single j (1 : ℝ) : Fin p → ℝ)))
    rw [show (fun γ => dThetaGamma f 0 γ j)
        = fun γ => (fderiv ℝ Hθ γ) (Pi.single j (1 : ℝ) : Fin p → ℝ) from by
      funext γ
      exact (hHθ_coord γ j).symm]
    exact happly.continuous
  have hdGammaGamma_cont : ∀ k j : Fin p,
      Continuous (fun γ => dGammaGamma f 0 γ k j) := by
    intro k j
    have hfd : ContDiff ℝ 0
        (fderiv ℝ (fun γ : Fin p → ℝ => dGamma f 0 γ k)) :=
      (hHk_cont k).fderiv_right (m := 0) (by norm_num)
    have happly := hfd.clm_apply
      (contDiff_const (c := (Pi.single j (1 : ℝ) : Fin p → ℝ)))
    rw [show (fun γ => dGammaGamma f 0 γ k j)
        = fun γ => (fderiv ℝ (fun γ : Fin p → ℝ => dGamma f 0 γ k) γ)
            (Pi.single j (1 : ℝ) : Fin p → ℝ) from by
      funext γ
      exact (hHk_coord γ k j).symm]
    exact happly.continuous
  have hgammaPath_cont : Continuous (fun v : ℝ => gammaPath γstar hatG v) := by
    apply continuous_pi
    intro j
    unfold gammaPath
    exact (continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)
  have hstab_coord_cont : ∀ j : Fin p,
      Continuous (fun v : ℝ => stabilityVec f hatG γstar hatW v j) := by
    intro j
    have hθv : Continuous (fun v : ℝ =>
        dThetaGamma f 0 (gammaPath γstar hatG v) j) :=
      (hdThetaGamma_cont j).comp hgammaPath_cont
    have hsumv : Continuous (fun v : ℝ =>
        ∑ k : Fin p, hatW k * dGammaGamma f 0 (gammaPath γstar hatG v) k j) := by
      classical
      let term : Fin p → ℝ → ℝ := fun k v =>
        hatW k * dGammaGamma f 0 (gammaPath γstar hatG v) k j
      have hterm_cont : ∀ k : Fin p, Continuous (term k) := by
        intro k
        exact continuous_const.mul ((hdGammaGamma_cont k j).comp hgammaPath_cont)
      have hsum_all : ∀ s : Finset (Fin p),
          Continuous (fun v : ℝ => s.sum fun k => term k v) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty]
            exact continuous_const
        | insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact (hterm_cont a).add ih
      simpa [term] using hsum_all Finset.univ
    unfold stabilityVec
    exact hθv.sub hsumv
  have hstab_cont : Continuous (fun v : ℝ =>
      stabilityVec f hatG γstar hatW v) :=
    continuous_pi (fun j => hstab_coord_cont j)
  have hnorm_cont : Continuous (fun v : ℝ =>
      ‖stabilityVec f hatG γstar hatW v‖) :=
    continuous_norm.comp hstab_cont
  have hcompact : IsCompact (Set.Icc (0 : ℝ) 1) :=
    CompactIccSpace.isCompact_Icc
  have hbdd_img : BddAbove ((fun v : ℝ =>
      ‖stabilityVec f hatG γstar hatW v‖) '' Set.Icc (0 : ℝ) 1) :=
    hcompact.bddAbove_image hnorm_cont.continuousOn
  have hbdd_sub : BddAbove (Set.range (fun v :
      {v : ℝ // v ∈ Set.Icc (0 : ℝ) 1} =>
        ‖stabilityVec f hatG γstar hatW v.1‖)) := by
    rcases hbdd_img with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro y ⟨x, rfl⟩
    exact hC ⟨x.1, x.2, rfl⟩
  let x0 : {v : ℝ // v ∈ Set.Icc (0 : ℝ) 1} := ⟨0, by norm_num⟩
  haveI : Nonempty {v : ℝ // v ∈ Set.Icc (0 : ℝ) 1} := ⟨x0⟩
  have hsup_nonneg : sSup (∅ : Set ℝ) ≤
      ⨆ x : {v : ℝ // v ∈ Set.Icc (0 : ℝ) 1},
        ‖stabilityVec f hatG γstar hatW x.1‖ := by
    rw [Real.sSup_empty]
    exact (norm_nonneg _).trans (le_ciSup hbdd_sub x0)
  have hM_eq : M = ⨆ x : {v : ℝ // v ∈ Set.Icc (0 : ℝ) 1},
        ‖stabilityVec f hatG γstar hatW x.1‖ := by
    dsimp only [M]
    exact ciSup_subtype' hbdd_sub hsup_nonneg
  have hMbound : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ‖stabilityVec f hatG γstar hatW v‖ ≤ M := by
    intro v hv
    rw [hM_eq]
    exact le_ciSup hbdd_sub ⟨v, hv⟩
  have hbound : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv g v‖ ≤ M * Statlib.HighDim.Vocabulary.l1Norm (hatG - γstar) := by
    intro v hv
    have hM_nonneg : 0 ≤ M := by
      have hv0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
      exact (norm_nonneg (stabilityVec f hatG γstar hatW 0)).trans (hMbound 0 hv0)
    have hcoord : ∀ j : Fin p, |stabilityVec f hatG γstar hatW v j| ≤ M := by
      intro j
      have h1 : |stabilityVec f hatG γstar hatW v j|
          ≤ ‖stabilityVec f hatG γstar hatW v‖ := by
        simpa [Real.norm_eq_abs] using
          norm_le_pi_norm (stabilityVec f hatG γstar hatW v) j
      exact h1.trans (hMbound v hv)
    have hsum_le :=
      Statlib.HighDim.Vocabulary.abs_sum_mul_le_l1Norm_mul_coord_bound
        (hatG - γstar) (stabilityVec f hatG γstar hatW v) M hM_nonneg hcoord
    rw [hderiv v hv, norm_neg]
    have hsum_eq : (∑ j : Fin p,
          stabilityVec f hatG γstar hatW v j * (hatG j - γstar j))
        = ∑ j : Fin p,
          (hatG - γstar) j * stabilityVec f hatG γstar hatW v j := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.sub_apply]
      ring
    rw [hsum_eq]
    simpa [Real.norm_eq_abs, mul_comm] using hsum_le
  have hseg : ‖g 1 - g 0‖ ≤ M * Statlib.HighDim.Vocabulary.l1Norm (hatG - γstar) := by
    have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := g) (s := Set.Icc (0 : ℝ) 1) (x := (0 : ℝ)) (y := (1 : ℝ))
      (C := M * Statlib.HighDim.Vocabulary.l1Norm (hatG - γstar))
      hdiff hbound (convex_Icc (0 : ℝ) 1) hmem0 hmem1
    simpa using h
  have hkey : |hatS0 f hatG hatW - hatS0 f γstar wstar|
      ≤ |g 1 - g 0| + |∑ j : Fin p, (wstar j - hatW j) * dGamma f 0 γstar j| := by
    have hdiff_eq : hatS0 f hatG hatW - hatS0 f γstar wstar
        = -(g 1 - g 0)
          + ∑ j : Fin p, (wstar j - hatW j) * dGamma f 0 γstar j := by
      rw [← hg0, hg1]
      ring
    rw [hdiff_eq]
    calc |-(g 1 - g 0)
          + ∑ j : Fin p, (wstar j - hatW j) * dGamma f 0 γstar j|
        ≤ |-(g 1 - g 0)|
          + |∑ j : Fin p, (wstar j - hatW j) * dGamma f 0 γstar j| := abs_add_le _ _
      _ = |g 1 - g 0|
          + |∑ j : Fin p, (wstar j - hatW j) * dGamma f 0 γstar j| := by rw [abs_neg]
  have hcombine : |hatS0 f hatG hatW - hatS0 f γstar wstar|
      ≤ |∑ j : Fin p, (wstar j - hatW j) * dGamma f 0 γstar j|
        + M * Statlib.HighDim.Vocabulary.l1Norm (hatG - γstar) := by
    calc |hatS0 f hatG hatW - hatS0 f γstar wstar|
        ≤ |g 1 - g 0|
            + |∑ j : Fin p, (wstar j - hatW j) * dGamma f 0 γstar j| := hkey
      _ ≤ M * Statlib.HighDim.Vocabulary.l1Norm (hatG - γstar)
            + |∑ j : Fin p, (wstar j - hatW j) * dGamma f 0 γstar j| :=
          add_le_add hseg le_rfl
      _ = |∑ j : Fin p, (wstar j - hatW j) * dGamma f 0 γstar j|
            + M * Statlib.HighDim.Vocabulary.l1Norm (hatG - γstar) := by ring
  simpa only [M] using hcombine
  /- @proof-region region.target-node.session.6c25492c78209fa8 end -/

end Statlib.Imported

