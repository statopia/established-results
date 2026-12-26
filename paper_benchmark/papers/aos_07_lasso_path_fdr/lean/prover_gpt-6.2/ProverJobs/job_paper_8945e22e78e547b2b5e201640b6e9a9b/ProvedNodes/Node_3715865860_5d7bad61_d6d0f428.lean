import Lean
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Vocabulary
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Base
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.ProvedNodes.Node_2160563587_bd24ba76_c8469cdf

namespace PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

set_option autoImplicit false in
theorem critical_sparsity_5d7bad61 : ∀ (delta : ℝ) (hDeltaPos : 0 < delta) (hDeltaLt : delta < 1),
    let t0 := lassoAlphaZero delta
    let eStar := lassoEpsStar delta
    let Q (e t : ℝ) : ℝ := (1 - e) * 2 * lassoPhi (-t) + e
    0 < eStar ∧ eStar < 1 ∧
      (∃ alphaStar : ℝ, max t0 0 < alphaStar ∧
        lassoRisk eStar alphaStar = delta ∧ Q eStar alphaStar = delta) ∧
      (∀ a t : ℝ, eStar ≤ a → a < 1 → 0 < t → delta ≤ lassoRisk a t) := by
  /- @proof-region region.target-node.session.15e88d4b952aad2f begin -/
  intro delta hDeltaPos hDeltaLt
  dsimp only
  obtain ⟨hHnonneg, hHanti, hH0, hHderiv, hRoot⟩ := alpha_zero_threshold_bd24ba76
  let t0 := lassoAlphaZero delta
  have ht0 : 0 < t0 := (hRoot delta hDeltaPos).2.1 hDeltaLt
  have hHt0 : lassoH t0 = delta / 2 := (hRoot delta hDeltaPos).1
  let L : ℝ → ℝ := fun t => 1 + t ^ 2
  let D : ℝ → ℝ := fun t => L t - 2 * lassoH t
  have hDsq (t : ℝ) (ht : 0 < t) : t ^ 2 < D t := by
    have h := hHanti ht
    rw [hH0] at h
    dsimp [D, L]
    linarith
  have hD (t : ℝ) (ht : 0 < t) : 0 < D t :=
    lt_of_le_of_lt (sq_nonneg t) (hDsq t ht)
  have hRisk (e t : ℝ) : lassoRisk e t = 2 * lassoH t + e * D t := by
    unfold lassoRisk D L
    ring
  have hRiskMono (t : ℝ) (ht : 0 < t) : StrictMono (fun e => lassoRisk e t) := by
    intro a b hab
    dsimp only
    rw [hRisk, hRisk]
    exact add_lt_add_right (mul_lt_mul_of_pos_right hab (hD t ht)) _
  have hHC : Continuous lassoH := continuous_iff_continuousAt.mpr fun t =>
    (hHderiv t).1.continuousAt
  have hLC : Continuous L := by
    dsimp only [L]
    fun_prop
  have hRC (e : ℝ) : Continuous (lassoRisk e) := by
    change Continuous (fun t => 2 * (1 - e) * lassoH t + e * L t)
    fun_prop
  let A : ℝ → ℝ := fun t => (delta - 2 * lassoH t) / D t
  have hA0 : A t0 = 0 := by
    have hn : delta - 2 * lassoH t0 = 0 := by linarith
    simp [A, hn]
  have hApos (t : ℝ) (ht : t0 < t) : 0 < A t := by
    have hh := hHanti ht
    exact div_pos (by linarith) (hD t (ht0.trans ht))
  have hAlt (t : ℝ) (ht : 0 < t) : A t < 1 := by
    apply (div_lt_iff₀ (hD t ht)).2
    dsimp only [D, L]
    nlinarith [sq_nonneg t]
  let u : ℝ := t0 + 1
  have hu : t0 < u := by dsimp [u]; linarith
  have hAu : 0 < A u := hApos u hu
  let T : ℝ := u + 1 + delta / A u
  have hT : u < T := by
    have := div_pos hDeltaPos hAu
    dsimp [T]
    linarith
  have hT1 : 1 < T := by
    have hupos := ht0.trans hu
    have := div_pos hDeltaPos hAu
    dsimp [T]
    linarith
  have hTquot : delta / A u < T := by
    have hupos := ht0.trans hu
    dsimp [T]
    linarith
  have hTail (t : ℝ) (ht : T < t) : A t < A u := by
    have ht1 := hT1.trans ht
    have htp : 0 < t := by linarith
    have hsq : t < t ^ 2 := by nlinarith [mul_pos htp (sub_pos.mpr ht1)]
    have hlow : delta / A u < D t := hTquot.trans (ht.trans (hsq.trans (hDsq t htp)))
    have hmul := (div_lt_iff₀ hAu).1 hlow
    exact (div_lt_iff₀ (hD t htp)).2 (by linarith [hHnonneg t])
  have hAC : ContinuousOn A (Set.Icc t0 T) := by
    have hN : Continuous (fun t : ℝ => delta - 2 * lassoH t) := by fun_prop
    have hDC : Continuous D := by
      dsimp only [D]
      fun_prop
    exact hN.continuousOn.div hDC.continuousOn (fun t ht => (hD t (ht0.trans_le ht.1)).ne')
  obtain ⟨alpha, haI, haMax⟩ : ∃ x ∈ Set.Icc t0 T, IsMaxOn A (Set.Icc t0 T) x := by
    have hc : IsCompact (Set.Icc t0 T) := ConditionallyCompleteLinearOrder.isCompact_Icc t0 T
    exact hc.exists_isMaxOn ⟨u, hu.le, hT.le⟩ hAC
  have huMax : A u ≤ A alpha := haMax ⟨hu.le, hT.le⟩
  have hAalpha : 0 < A alpha := hAu.trans_le huMax
  have ha : t0 < alpha := by
    refine lt_of_le_of_ne haI.1 ?_
    intro heq
    rw [← heq, hA0] at hAalpha
    exact (lt_irrefl _ hAalpha)
  let e0 := A alpha
  have he0 : 0 < e0 := hAalpha
  have he1 : e0 < 1 := hAlt alpha (ht0.trans ha)
  have haGlobal (t : ℝ) (ht : t0 ≤ t) : A t ≤ e0 := by
    by_cases h : t ≤ T
    · exact haMax ⟨ht, h⟩
    · exact (hTail t (lt_of_not_ge h)).le.trans huMax
  have hEq : lassoRisk e0 alpha = delta := by
    rw [hRisk]
    have hmul : e0 * D alpha = delta - 2 * lassoH alpha := by
      exact div_mul_cancel₀ _ (hD alpha (ht0.trans ha)).ne'
    linarith
  have hMin (t : ℝ) (ht : 0 < t) : delta ≤ lassoRisk e0 t := by
    rw [hRisk]
    by_cases h : t0 ≤ t
    · have hm := (div_le_iff₀ (hD t ht)).1 (haGlobal t h)
      linarith
    · have hh := hHanti (lt_of_not_ge h)
      linarith [mul_nonneg he0.le (hD t ht).le]
  let Hp : ℝ → ℝ := fun t => 2 * t * lassoPhi (-t) - 2 * lassoPhiDensity t
  let Rp : ℝ → ℝ → ℝ := fun e t => 2 * (1 - e) * Hp t + 2 * e * t
  have hRderiv (e t : ℝ) : HasDerivAt (lassoRisk e) (Rp e t) t := by
    have hs : HasDerivAt L (2 * t) t := by
      convert ((hasDerivAt_id t).pow 2).const_add (1 : ℝ) using 1 <;>
        simp <;> ring
    have h := ((hHderiv t).1.const_mul (2 * (1 - e))).add (hs.const_mul e)
    convert h using 1
    dsimp [Rp, Hp]
    ring
  have hRpderiv (e t : ℝ) : HasDerivAt (Rp e) (4 * (1 - e) * lassoPhi (-t) + 2 * e) t := by
    have h := ((hHderiv t).2.const_mul (2 * (1 - e))).add
      ((hasDerivAt_id t).const_mul (2 * e))
    convert h using 1 <;> ring
  have hConv : StrictConvexOn ℝ Set.univ (lassoRisk e0) := by
    apply strictConvexOn_univ_of_deriv2_pos (hRC e0)
    intro t
    rw [Function.iterate_succ_apply', Function.iterate_one]
    have hd : deriv (lassoRisk e0) = Rp e0 := funext fun s => (hRderiv e0 s).deriv
    rw [hd, (hRpderiv e0 t).deriv]
    have hPhi : 0 ≤ lassoPhi (-t) := ProbabilityTheory.cdf_nonneg _ _
    have hterm := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sub_nonneg.mpr he1.le)) hPhi
    linarith
  have hUnique (t : ℝ) (ht : 0 < t) (heq : lassoRisk e0 t = delta) : t = alpha := by
    by_contra hne
    have htU : t ∈ (Set.univ : Set ℝ) := by trivial
    have haU : alpha ∈ (Set.univ : Set ℝ) := by trivial
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hsum : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
    have hmid := hConv.2 htU haU hne hhalf hhalf hsum
    change lassoRisk e0 (1 / 2 * t + 1 / 2 * alpha) <
      1 / 2 * lassoRisk e0 t + 1 / 2 * lassoRisk e0 alpha at hmid
    have hm := hMin (1 / 2 * t + 1 / 2 * alpha) (by linarith [ht0.trans ha])
    rw [heq, hEq] at hmid
    linarith
  have hMinOn : IsMinOn (lassoRisk e0) (Set.Ioi 0) alpha := by
    intro t ht
    rw [hEq]
    exact hMin t ht
  have hRp0 : Rp e0 alpha = 0 :=
    (hMinOn.isLocalMin (Ioi_mem_nhds (ht0.trans ha))).hasDerivAt_eq_zero (hRderiv e0 alpha)
  have hId (e t : ℝ) : lassoRisk e t - ((1 - e) * 2 * lassoPhi (-t) + e) = t * Rp e t / 2 := by
    unfold lassoRisk lassoH Rp Hp
    ring
  have hQ : (1 - e0) * 2 * lassoPhi (-alpha) + e0 = delta := by
    have h := hId e0 alpha
    rw [hEq, hRp0] at h
    linarith
  have h0 (e : ℝ) : lassoRisk e 0 = 1 := by
    unfold lassoRisk
    rw [hH0]
    ring
  have hNotUnique (e : ℝ) (he : 0 < e) (helt : e < e0) :
      ¬ (∃! t : ℝ, 0 < t ∧ lassoRisk e t = delta) := by
    have hBelow : lassoRisk e alpha < delta := by
      rw [← hEq]
      exact hRiskMono alpha (ht0.trans ha) helt
    let B : ℝ := alpha + 1 + delta / e
    have hquot := div_pos hDeltaPos he
    have haPos := ht0.trans ha
    have hB : alpha < B := by dsimp [B]; linarith
    have hB1 : 1 < B := by dsimp [B]; linarith
    have hBpos := haPos.trans hB
    have hBs : B < B ^ 2 := by nlinarith [mul_pos hBpos (sub_pos.mpr hB1)]
    have hBquot : delta / e < B := by dsimp [B]; linarith
    have hHigh : delta < lassoRisk e B := by
      have hlo := (div_lt_iff₀ he).1 (hBquot.trans hBs)
      have hnon := mul_nonneg (by linarith [helt.trans he1] : 0 ≤ 2 * (1 - e)) (hHnonneg B)
      unfold lassoRisk
      nlinarith
    have hleft : delta ∈ Set.Icc (lassoRisk e alpha) (lassoRisk e 0) :=
      ⟨hBelow.le, (h0 e).symm ▸ hDeltaLt.le⟩
    have hright : delta ∈ Set.Icc (lassoRisk e alpha) (lassoRisk e B) :=
      ⟨hBelow.le, hHigh.le⟩
    obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc' haPos.le (hRC e).continuousOn hleft
    obtain ⟨y, hy, hyeq⟩ := intermediate_value_Icc hB.le (hRC e).continuousOn hright
    have hxpos : 0 < x := by
      refine lt_of_le_of_ne hx.1 ?_
      intro hz
      rw [← hz, h0] at hxeq
      linarith
    have hxlt : x < alpha := by
      refine lt_of_le_of_ne hx.2 ?_
      intro hz
      rw [hz] at hxeq
      exact (ne_of_lt hBelow) hxeq
    intro ⟨z, _, hz⟩
    have hxy := (hz x ⟨hxpos, hxeq⟩).trans (hz y ⟨haPos.trans_le hy.1, hyeq⟩).symm
    exact (ne_of_lt (hxlt.trans_le hy.1)) hxy
  have hSet : {e : ℝ | 0 < e ∧ e < 1 ∧ (∃! t : ℝ, 0 < t ∧ lassoRisk e t = delta)} = {e0} := by
    ext e
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨he, he', hex⟩
      rcases lt_trichotomy e e0 with hlt | heq | hgt
      · exact (hNotUnique e he hlt hex).elim
      · exact heq
      · obtain ⟨t, ⟨ht, hteq⟩, _⟩ := hex
        have hl := hRiskMono t ht hgt
        change lassoRisk e0 t < lassoRisk e t at hl
        rw [hteq] at hl
        exact (not_lt_of_ge (hMin t ht) hl).elim
    · rintro rfl
      exact ⟨he0, he1, alpha, ⟨ht0.trans ha, hEq⟩, fun t ht => hUnique t ht.1 ht.2⟩
  have hStar : lassoEpsStar delta = e0 := by
    unfold lassoEpsStar
    rw [hSet, csSup_singleton]
  rw [hStar]
  refine ⟨he0, he1, ⟨alpha, max_lt ha (ht0.trans ha), hEq, hQ⟩, ?_⟩
  intro a t hea _ ht
  exact (hMin t ht).trans ((hRiskMono t ht).monotone hea)
  /- @proof-region region.target-node.session.15e88d4b952aad2f end -/

end

end Statlib.Imported

