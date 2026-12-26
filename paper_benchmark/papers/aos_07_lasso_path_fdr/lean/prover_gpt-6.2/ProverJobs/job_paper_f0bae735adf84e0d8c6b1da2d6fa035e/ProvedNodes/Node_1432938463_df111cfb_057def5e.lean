import Lean
import ProverJobs.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.Vocabulary
import ProverJobs.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.Base
import ProverJobs.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.ProvedNodes.Node_1075416440_b137b180_ba5c17ba
import ProverJobs.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.ProvedNodes.Node_1969201982_b0c277c5_a7eb4a5c

namespace PaperProofTasks.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.Statlib.Imported
open ProbabilityTheory
open scoped NNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open ProbabilityTheory
open scoped NNReal
noncomputable section

set_option autoImplicit false in
theorem boundary_power_branch_df111cfb : ∀ (delta eps : ℝ)
    (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1),
    let I : Set ℝ := Set.Ioo 0 (lassoUStar delta eps)
    ∃ tau : ℝ → ℝ, StrictAntiOn tau I ∧
      ∀ u : ℝ, u ∈ I →
        0 < tau u ∧
        lassoBoundaryRoot delta eps u (tau u) ∧
        lassoTStar delta eps u = (tau u : EReal) := by
  /- @proof-region region.target-node.session.6a86057b1abb9e37 begin -/
  intro delta eps hDelta hEpsPos hEpsLt
  classical
  let e := lassoEpsStar delta
  let roots : ℝ → Set ℝ := fun a => {t | 0 < t ∧ lassoRisk a t = delta}
  let A : Set ℝ := {a | 0 < a ∧ a < 1 ∧ (1 ≤ delta ∨ a ≤ e)}
  let T : ℝ → ℝ := fun a => sSup (roots a)
  rcases risk_maximal_root_branch_b137b180 delta hDelta with
    ⟨hPhase, _, hGreat, hAnti, hCont, hInf, hRight, hCrit⟩
  have hRoot (a : ℝ) (ha : a ∈ A) : 0 < T a ∧ lassoRisk a (T a) = delta :=
    (hGreat a ha).1
  let P : ℝ → ℝ := fun t => lassoPhi (-t)
  let B : ℝ → ℝ := fun t => 1 - 2 * P t
  let D : ℝ → ℝ := fun t => (1 + t ^ 2) * B t + 2 * t * lassoPhiDensity t
  let H : ℝ → ℝ := fun t => (1 + t ^ 2) * P t - t * lassoPhiDensity t
  rcases gaussian_tail_moment_calculus_b0c277c5 with ⟨hP0, _, hPInf, _, hGauss⟩
  have hPd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt P (-lassoPhiDensity t) t :=
    (hGauss t ht).2.2.2.2.2.2.1
  have hDensity (t : ℝ) (ht : 0 ≤ t) : 0 < lassoPhiDensity t :=
    (hGauss t ht).2.2.2.2.1
  have hPCont : ContinuousOn P (Set.Ici 0) := fun t ht =>
    (hPd t ht).continuousAt.continuousWithinAt
  have hPAnti : StrictAntiOn P (Set.Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0) hPCont
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(hPd t ht').deriv]
    linarith [hDensity t ht']
  have hBmono {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : B s < B t := by
    have h := hPAnti hs (hs.trans hst.le) hst
    change P t < P s at h
    dsimp [B]
    linarith
  have hBpos {t : ℝ} (ht : 0 < t) : 0 < B t := by
    have hz : B 0 = 0 := by
      have hh : P 0 = (1 : ℝ) / 2 := hP0
      dsimp [B]
      linarith
    rw [← hz]
    exact hBmono le_rfl ht
  have hDpos {t : ℝ} (ht : 0 < t) : 0 < D t := by
    have hb := hBpos ht
    have hd := hDensity t ht.le
    dsimp [D]
    positivity
  have hAffine (a t : ℝ) : lassoRisk a t = 2 * H t + a * D t := by
    unfold lassoRisk H D B P
    ring
  have hBoundary {u t : ℝ} (ht : 0 < t) : lassoBoundaryRoot delta eps u t ↔
      lassoRisk (eps * (1 - (1 - u) / B t)) t = delta := by
    have hd := (mul_pos hEpsPos (hDpos ht)).ne'
    change (0 < t ∧ (lassoRisk eps t - delta) / (eps * D t) = (1 - u) / B t) ↔ _
    rw [and_iff_right ht, div_eq_iff hd, hAffine eps, hAffine (eps * (1 - (1 - u) / B t))]
    constructor <;> intro hh <;> linarith only [hh, show
        eps * (1 - (1 - u) / B t) * D t = eps * D t - (1 - u) / B t * (eps * D t) by ring]
  let b : ℝ := if delta < 1 ∧ e < eps then e else eps
  let J : Set ℝ := Set.Ioc 0 b
  have hbpos : 0 < b := by
    dsimp [b]
    split
    · rename_i h
      exact (hPhase h.1).1
    · exact hEpsPos
  have hble : b ≤ eps := by
    dsimp [b]
    split
    · rename_i h
      exact h.2.le
    · exact le_rfl
  have hJA : J ⊆ A := by
    intro a ha
    change 0 < a ∧ a ≤ b at ha
    refine ⟨ha.1, (ha.2.trans hble).trans_lt hEpsLt, ?_⟩
    by_cases hd : delta < 1
    · right
      apply ha.2.trans
      dsimp [b]
      split
      · exact le_rfl
      · rename_i h
        exact le_of_not_gt (fun hh => h ⟨hd, hh⟩)
    · exact Or.inl (le_of_not_gt hd)
  let F : ℝ → ℝ := fun a => 1 - (1 - a / eps) * B (T a)
  have hFmono : StrictMonoOn F J := by
    intro a ha c hc hac
    have hta := (hRoot a (hJA ha)).1
    have htc := (hRoot c (hJA hc)).1
    have hbt : B (T c) < B (T a) := hBmono htc.le (hAnti (hJA ha) (hJA hc) hac)
    have hq : c / eps ≤ 1 := by
      apply (div_le_iff₀ hEpsPos).2
      simpa using hc.2.trans hble
    have hq' : a / eps < c / eps := (div_lt_div_iff_of_pos_right hEpsPos).2 hac
    have hm : (1 - c / eps) * B (T c) < (1 - a / eps) * B (T a) := by
      calc
        _ < (1 - a / eps) * B (T c) := mul_lt_mul_of_pos_right (by linarith) (hBpos htc)
        _ ≤ _ := mul_le_mul_of_nonneg_left hbt.le (by linarith)
    dsimp [F]
    linarith
  have hPTCont : ContinuousOn (fun a => P (T a)) J :=
    hPCont.comp (hCont.mono hJA) (fun a ha => (hRoot a (hJA ha)).1.le)
  have hFCont : ContinuousOn F J := by
    have hQ : ContinuousOn (fun a : ℝ => a / eps) J := (continuous_id.div_const eps).continuousOn
    have hBCont : ContinuousOn (fun a => B (T a)) J :=
      continuousOn_const.sub (continuousOn_const.mul hPTCont)
    exact continuousOn_const.sub ((continuousOn_const.sub hQ).mul hBCont)
  have hFEnd : F b = lassoUStar delta eps := by
    change F b = if delta < 1 ∧ e < eps then
      1 - (1 - delta) * (eps - e) / (eps * (1 - e)) else 1
    by_cases hc : delta < 1 ∧ e < eps
    · rw [if_pos hc]
      have hbe : b = e := if_pos hc
      have hden : 0 < 1 - e := sub_pos.mpr (hPhase hc.1).2.1
      have hp : delta = e + 2 * (1 - e) * P (T e) := hCrit hc.1
      have hbt : B (T e) = (1 - delta) / (1 - e) := by
        apply (eq_div_iff hden.ne').2
        dsimp [B]
        nlinarith only [hp]
      change 1 - (1 - b / eps) * B (T b) = _
      rw [hbe, hbt]
      field_simp [hEpsPos.ne', hden.ne']
      <;> ring
    · rw [if_neg hc]
      have hbe : b = eps := if_neg hc
      change 1 - (1 - b / eps) * B (T b) = 1
      simp [hbe, hEpsPos.ne']
  have hFLim : Filter.Tendsto F (nhdsWithin 0 J) (nhds 0) := by
    have hTLim : Filter.Tendsto T (nhdsWithin 0 J) Filter.atTop :=
      hInf.mono_left (nhdsWithin_mono 0 hJA)
    have hPLim : Filter.Tendsto (fun a => P (T a)) (nhdsWithin 0 J) (nhds 0) :=
      hPInf.comp hTLim
    have hc (v : ℝ) : Filter.Tendsto (fun _ : ℝ => v) (nhdsWithin 0 J) (nhds v) :=
      tendsto_const_nhds
    have hid : Filter.Tendsto (fun a : ℝ => a) (nhdsWithin 0 J) (nhds 0) :=
      continuousWithinAt_id
    have hh := (hc 1).sub (((hc 1).sub (hid.div_const eps)).mul ((hc 1).sub ((hc 2).mul hPLim)))
    simpa only [F, B, zero_div, mul_zero, sub_zero, mul_one, sub_self] using hh
  let I : Set ℝ := Set.Ioo 0 (lassoUStar delta eps)
  have hFind (u : ℝ) (hu : u ∈ I) : ∃ a ∈ Set.Ioo 0 b, F a = u := by
    haveI : (nhdsWithin 0 J).NeBot := left_nhdsWithin_Ioc_neBot hbpos
    have hmem : ∀ᶠ a in nhdsWithin 0 J, a ∈ J := self_mem_nhdsWithin
    obtain ⟨x, hxu, hx⟩ := ((hFLim.eventually_lt_const hu.1).and hmem).exists
    have hsub : Set.Icc x b ⊆ J := fun a ha => ⟨hx.1.trans_le ha.1, ha.2⟩
    have hub : u < F b := hFEnd ▸ hu.2
    obtain ⟨a, ha, hau⟩ := intermediate_value_Icc hx.2 (hFCont.mono hsub)
      (show u ∈ Set.Icc (F x) (F b) from ⟨hxu.le, hub.le⟩)
    refine ⟨a, ⟨(hsub ha).1, lt_of_le_of_ne ha.2 ?_⟩, hau⟩
    intro hab
    rw [hab] at hau
    exact (ne_of_gt hub) hau
  let a (u : ℝ) : ℝ := if hu : u ∈ I then Classical.choose (hFind u hu) else 0
  have haSpec (u : ℝ) (hu : u ∈ I) : a u ∈ Set.Ioo 0 b ∧ F (a u) = u := by
    simpa only [a, dif_pos hu] using Classical.choose_spec (hFind u hu)
  have haJ (u : ℝ) (hu : u ∈ I) : a u ∈ J :=
    ⟨(haSpec u hu).1.1, (haSpec u hu).1.2.le⟩
  have haMono : StrictMonoOn a I := by
    intro u hu v hv huv
    by_contra! hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hh := hFmono (haJ v hv) (haJ u hu) hlt
      rw [(haSpec v hv).2, (haSpec u hu).2] at hh
      exact huv.not_gt hh
    · have hh : F (a v) = F (a u) := congrArg F heq
      rw [(haSpec v hv).2, (haSpec u hu).2] at hh
      exact huv.ne hh.symm
  refine ⟨fun u => T (a u), fun u hu v hv huv =>
    hAnti (hJA (haJ u hu)) (hJA (haJ v hv)) (haMono hu hv huv), ?_⟩
  intro u hu
  have haA := hJA (haJ u hu)
  obtain ⟨ht, htr⟩ := hRoot (a u) haA
  have hab : a u < eps := (haSpec u hu).1.2.trans_le hble
  have hPower : 1 - u = (1 - a u / eps) * B (T (a u)) := by
    calc
      1 - u = 1 - F (a u) := congrArg (fun v : ℝ => 1 - v) (haSpec u hu).2.symm
      _ = _ := by dsimp only [F]; ring
  have hRatio : (1 - u) / B (T (a u)) = 1 - a u / eps := by
    apply (div_eq_iff (hBpos ht).ne').2
    exact hPower
  have hArt : eps * (1 - (1 - u) / B (T (a u))) = a u := by
    rw [hRatio]
    field_simp [hEpsPos.ne'] <;> ring
  have htBoundary : lassoBoundaryRoot delta eps u (T (a u)) := by
    apply (hBoundary ht).2
    rw [hArt, htr]
  have hPowerPos : 0 < 1 - u := by
    rw [hPower]
    exact mul_pos (sub_pos.mpr ((div_lt_iff₀ hEpsPos).2 (by simpa using hab))) (hBpos ht)
  have hMax (s : ℝ) (hs : lassoBoundaryRoot delta eps u s) : s ≤ T (a u) := by
    apply le_of_not_gt
    intro hts
    have hspos : 0 < s := hs.1
    have hBs : B (T (a u)) < B s := hBmono ht.le hts
    have hRat : (1 - u) / B s ≤ (1 - u) / B (T (a u)) :=
      div_le_div_of_nonneg_left hPowerPos.le (hBpos ht) hBs.le
    have hpar : a u ≤ eps * (1 - (1 - u) / B s) := by
      rw [← hArt]
      exact mul_le_mul_of_nonneg_left (by linarith only [hRat]) hEpsPos.le
    have hRiskLe : lassoRisk (a u) s ≤ lassoRisk (eps * (1 - (1 - u) / B s)) s := by
      rw [hAffine (a u), hAffine (eps * (1 - (1 - u) / B s))]
      linarith only [mul_le_mul_of_nonneg_right hpar (hDpos hspos).le]
    exact ((hRight (a u) haA s hts).trans_le hRiskLe).ne' ((hBoundary hspos).1 hs)
  refine ⟨ht, htBoundary, ?_⟩
  unfold lassoTStar
  apply le_antisymm
  · apply sSup_le
    intro s hs
    rcases hs with htop | ⟨r, hr, rfl⟩
    · exact False.elim (hu.1.ne' htop.1)
    · exact_mod_cast hMax r hr
  · exact le_sSup (Or.inr ⟨T (a u), htBoundary, rfl⟩)
  /- @proof-region region.target-node.session.6a86057b1abb9e37 end -/

end

end Statlib.Imported

