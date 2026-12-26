import Lean
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Vocabulary
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Base
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.ProvedNodes.Node_3301559640_b3085826_56dd3cda

namespace PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5
open scoped NNReal
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported

open scoped NNReal
open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem gaussian_threshold_chord_daa930d4 : let X : ℝ → ℝ → ℝ := fun c s => (gaussianReal 0 1).real {w : ℝ | c < |s + w|}
    let Y : ℝ → ℝ → ℝ := fun c s =>
      ∫ w : ℝ, (lassoSoftThreshold c (s + w) - s) ^ 2 ∂(gaussianReal 0 1)
    let b : ℝ → ℝ := fun c => 2 * lassoPhi (-c)
    let R : ℝ → ℝ := fun c => 2 * lassoH c
    let L : ℝ → ℝ := fun c => 1 + c ^ 2
    (∀ (c : ℝ), 0 < c →
      X c 0 = b c ∧ Y c 0 = R c ∧
      (∃ f : ℝ → ℝ,
        ContinuousOn f (Set.Icc (b c) 1) ∧ StrictConcaveOn ℝ (Set.Icc (b c) 1) f ∧
        f (b c) = R c ∧ f 1 = L c ∧
        insert (1, L c) ((fun s : ℝ => (X c s, Y c s)) '' Set.Ici (0 : ℝ)) =
          (fun x : ℝ => (x, f x)) '' Set.Icc (b c) 1) ∧
      (∀ (s : ℝ), 0 < s → b c < X c s ∧ X c s < 1) ∧
      (∀ (s : ℝ), 0 ≤ s →
        R c + (L c - R c) * (X c s - b c) / (1 - b c) ≤ Y c s)) ∧
    ContinuousOn (fun p : ℝ × ℝ => (X p.1 p.2, Y p.1 p.2))
      (Set.prod (Set.Ioi (0 : ℝ)) (Set.Ici (0 : ℝ))) ∧
    (∀ (a d : ℝ), 0 < a → a ≤ d → ∀ (tol : ℝ), 0 < tol →
      ∃ S : ℝ, 0 ≤ S ∧ ∀ (c s : ℝ), c ∈ Set.Icc a d → S ≤ s →
        |X c s - 1| < tol ∧ |Y c s - L c| < tol) := by
  /- @proof-region region.target-node.session.9126fb96246a3a22 begin -/
  dsimp only
  let X : ℝ → ℝ → ℝ := fun c s => (gaussianReal 0 1).real {w : ℝ | c < |s + w|}
  let Y : ℝ → ℝ → ℝ := fun c s =>
    ∫ w : ℝ, (lassoSoftThreshold c (s + w) - s) ^ 2 ∂(gaussianReal 0 1)
  let b : ℝ → ℝ := fun c => 2 * lassoPhi (-c)
  let R : ℝ → ℝ := fun c => 2 * lassoH c
  let L : ℝ → ℝ := fun c => 1 + c ^ 2
  change (∀ c : ℝ, 0 < c → X c 0 = b c ∧ Y c 0 = R c ∧
    (∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc (b c) 1) ∧
      StrictConcaveOn ℝ (Set.Icc (b c) 1) f ∧ f (b c) = R c ∧ f 1 = L c ∧
      insert (1, L c) ((fun s : ℝ => (X c s, Y c s)) '' Set.Ici (0 : ℝ)) =
        (fun x : ℝ => (x, f x)) '' Set.Icc (b c) 1) ∧
    (∀ s : ℝ, 0 < s → b c < X c s ∧ X c s < 1) ∧
    (∀ s : ℝ, 0 ≤ s → R c + (L c - R c) * (X c s - b c) / (1 - b c) ≤ Y c s)) ∧
    ContinuousOn (fun p : ℝ × ℝ => (X p.1 p.2, Y p.1 p.2))
      (Set.prod (Set.Ioi (0 : ℝ)) (Set.Ici (0 : ℝ))) ∧
    (∀ a d : ℝ, 0 < a → a ≤ d → ∀ tol : ℝ, 0 < tol →
      ∃ S : ℝ, 0 ≤ S ∧ ∀ c s : ℝ, c ∈ Set.Icc a d → S ≤ s →
      |X c s - 1| < tol ∧ |Y c s - L c| < tol)
  have hd := gaussian_soft_threshold_analytic_data_b3085826
  dsimp only at hd
  obtain ⟨hreg, htail', hzero, hderiv⟩ := hd
  have hreg : ContinuousOn (fun p : ℝ × ℝ => (X p.1 p.2, Y p.1 p.2))
      (Set.prod (Set.Ioi (0 : ℝ)) (Set.Ici (0 : ℝ))) := hreg
  have htail : ∀ a d : ℝ, 0 < a → a ≤ d → ∀ tol : ℝ, 0 < tol →
      ∃ S : ℝ, 0 ≤ S ∧ ∀ c s : ℝ, c ∈ Set.Icc a d → S ≤ s →
      |X c s - 1| < tol ∧ |Y c s - L c| < tol := by
    intro a d ha had tol ht
    exact htail' a d tol ha had ht
  refine ⟨?_, hreg, htail⟩
  intro c hc
  have hcurve : X c 0 = b c ∧ Y c 0 = R c ∧
      (∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc (b c) 1) ∧
        StrictConcaveOn ℝ (Set.Icc (b c) 1) f ∧ f (b c) = R c ∧ f 1 = L c ∧
        insert (1, L c) ((fun s : ℝ => (X c s, Y c s)) '' Set.Ici (0 : ℝ)) =
          (fun x : ℝ => (x, f x)) '' Set.Icc (b c) 1) ∧
      (∀ s : ℝ, 0 < s → b c < X c s ∧ X c s < 1) := by
    obtain ⟨hx0, hy0⟩ : X c 0 = b c ∧ Y c 0 = R c := hzero c hc
    let D (s : ℝ) := lassoPhiDensity (c - s) - lassoPhiDensity (-c - s)
    let E (s : ℝ) := 2 * s * (∫ w in (-c - s)..(c - s), lassoPhiDensity w)
    have hDX (s : ℝ) (hs : 0 < s) : HasDerivAt (X c) (D s) s := (hderiv c s hc hs).1
    have hDY (s : ℝ) (hs : 0 < s) : HasDerivAt (Y c) (E s) s := (hderiv c s hc hs).2.1
    have hD (s : ℝ) (hs : 0 < s) : 0 < D s := by
      change 0 < lassoPhiDensity (c - s) - lassoPhiDensity (-c - s)
      apply sub_pos.mpr
      simp only [lassoPhiDensity, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      apply mul_lt_mul_of_pos_left _ (by positivity)
      apply Real.exp_lt_exp.mpr
      nlinarith [mul_pos hc hs]
    have hsec : Set.MapsTo (fun s : ℝ => (c, s)) (Set.Ici 0)
        (Set.prod (Set.Ioi (0 : ℝ)) (Set.Ici (0 : ℝ))) := fun _ hs => ⟨hc, hs⟩
    have hcp : Continuous (fun s : ℝ => (c, s)) := by fun_prop
    have hxc : ContinuousOn (X c) (Set.Ici 0) := hreg.fst.comp hcp.continuousOn hsec
    have hyc : ContinuousOn (Y c) (Set.Ici 0) := hreg.snd.comp hcp.continuousOn hsec
    have hmono : StrictMonoOn (X c) (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) hxc
      rw [interior_Ici]
      intro s hs
      rw [(hDX s hs).deriv]
      exact hD s hs
    have hlt (s : ℝ) (hs : 0 ≤ s) : X c s < 1 :=
      (hmono hs (show s + 1 ∈ Set.Ici (0 : ℝ) by change 0 ≤ s + 1; linarith)
        (show s < s + 1 by linarith)).trans_le (by dsimp [X]; exact measureReal_le_one)
    have hb : b c < 1 := hx0 ▸ hlt 0 le_rfl
    have hlow (s : ℝ) (hs : 0 ≤ s) : b c ≤ X c s := by
      rw [← hx0]
      exact hmono.monotoneOn (show (0 : ℝ) ∈ Set.Ici 0 from (le_rfl : (0 : ℝ) ≤ 0)) hs hs
    refine ⟨hx0, hy0, ?_, fun s hs => ⟨?_, hlt s hs.le⟩⟩
    · classical
      have hsurj (x : ℝ) (hbx : b c ≤ x) (hx1 : x < 1) :
          ∃ s : ℝ, 0 ≤ s ∧ X c s = x := by
        obtain ⟨S, hS, hh⟩ := htail c c hc le_rfl (1 - x) (sub_pos.mpr hx1)
        have hxs : x ≤ X c S := by
          have hh' := (hh c S ⟨le_rfl, le_rfl⟩ le_rfl).1
          linarith [(abs_lt.mp hh').1]
        have hm : x ∈ Set.Icc (X c 0) (X c S) := ⟨hx0.symm ▸ hbx, hxs⟩
        obtain ⟨s, hs, he⟩ := intermediate_value_Icc hS
          (hxc.mono (fun _ (ht : _ ∈ Set.Icc (0 : ℝ) S) => ht.1)) hm
        exact ⟨s, hs.1, he⟩
      let g (x : ℝ) : ℝ := if h : b c ≤ x ∧ x < 1 then (hsurj x h.1 h.2).choose else 0
      have hg (x : ℝ) (hx : b c ≤ x ∧ x < 1) : 0 ≤ g x ∧ X c (g x) = x := by
        simpa only [g, dif_pos hx] using (hsurj x hx.1 hx.2).choose_spec
      have hgX (s : ℝ) (hs : 0 ≤ s) : g (X c s) = s :=
        hmono.injOn (hg _ ⟨hlow s hs, hlt s hs⟩).1 hs (hg _ ⟨hlow s hs, hlt s hs⟩).2
      have hgmono : StrictMonoOn g (Set.Ico (b c) 1) := by
        intro x hx y hy hxy
        have hxg := hg x ⟨hx.1, hx.2⟩
        have hyg := hg y ⟨hy.1, hy.2⟩
        by_contra! hn
        have hh := hmono.monotoneOn hyg.1 hxg.1 hn
        rw [hyg.2, hxg.2] at hh
        exact (not_le_of_gt hxy) hh
      let f (x : ℝ) := if x = 1 then L c else Y c (g x)
      have hfX (s : ℝ) (hs : 0 ≤ s) : f (X c s) = Y c s := by
        simp only [f, if_neg (hlt s hs).ne, hgX s hs]
      have hf1 : f 1 = L c := by simp [f]
      have hfb : f (b c) = R c := by rw [← hx0, hfX 0 le_rfl, hy0]
      have hgraph : insert (1, L c) ((fun s : ℝ => (X c s, Y c s)) '' Set.Ici (0 : ℝ)) =
          (fun x : ℝ => (x, f x)) '' Set.Icc (b c) 1 := by
        ext p
        constructor
        · intro hp
          rcases Set.mem_insert_iff.mp hp with rfl | hp
          · exact ⟨1, ⟨hb.le, le_rfl⟩, congrArg (fun y : ℝ => ((1 : ℝ), y)) hf1⟩
          · obtain ⟨s, hs, rfl⟩ := hp
            exact ⟨X c s, ⟨hlow s hs, (hlt s hs).le⟩, congrArg (fun y : ℝ => (X c s, y)) (hfX s hs)⟩
        · rintro ⟨x, hx, rfl⟩
          rcases eq_or_lt_of_le hx.2 with rfl | hh
          · change (1, f 1) ∈ _
            rw [hf1]
            exact Set.mem_insert _ _
          · obtain ⟨s, hs, rfl⟩ := hsurj x hx.1 hh
            exact Set.mem_insert_of_mem _ ⟨s, hs, congrArg (fun y : ℝ => (X c s, y)) (hfX s hs).symm⟩
      have hgc : ContinuousOn g (Set.Ico (b c) 1) := by
        intro x hx
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hxg := hg x ⟨hx.1, hx.2⟩
        let u := g x + ε
        let l := max 0 (g x - ε / 2)
        have hu : 0 ≤ u := by dsimp [u]; linarith [hxg.1]
        have hl : 0 ≤ l := le_max_left _ _
        have hxu : x < X c u := by
          rw [← hxg.2]
          exact hmono hxg.1 hu (by dsimp [u]; linarith)
        by_cases hxl : l < g x
        · have hxl' : X c l < x := by
            rw [← hxg.2]
            exact hmono hl hxg.1 hxl
          refine ⟨min (X c u - x) (x - X c l), lt_min (sub_pos.mpr hxu) (sub_pos.mpr hxl'), ?_⟩
          intro y hy hdist
          rw [Real.dist_eq, abs_lt] at hdist ⊢
          have hyu : y < X c u := by linarith [hdist.2.trans_le (min_le_left _ _)]
          have hyl : X c l < y := by linarith [hdist.1, min_le_right (X c u - x) (x - X c l)]
          have hlu := hgmono (show X c l ∈ Set.Ico (b c) 1 from ⟨hlow l hl, hlt l hl⟩) hy hyl
          have huu := hgmono hy (show X c u ∈ Set.Ico (b c) 1 from ⟨hlow u hu, hlt u hu⟩) hyu
          rw [hgX l hl] at hlu
          rw [hgX u hu] at huu
          exact ⟨by linarith [le_max_right 0 (g x - ε / 2)], by dsimp [u] at huu; linarith⟩
        · have hg0 : g x = 0 := by
            have hle : g x ≤ l := le_of_not_gt hxl
            dsimp [l] at hle
            rcases le_max_iff.mp hle with h | h <;> linarith [hxg.1]
          refine ⟨X c u - x, sub_pos.mpr hxu, ?_⟩
          intro y hy hdist
          rw [Real.dist_eq, abs_lt] at hdist ⊢
          have hyu : y < X c u := by linarith [hdist.2]
          have huu := hgmono hy (show X c u ∈ Set.Ico (b c) 1 from ⟨hlow u hu, hlt u hu⟩) hyu
          rw [hgX u hu] at huu
          exact ⟨by linarith [(hg y ⟨hy.1, hy.2⟩).1], by dsimp [u] at huu; linarith⟩
      have hfc₀ : ContinuousOn f (Set.Ico (b c) 1) := by
        have hh := hyc.comp hgc (show Set.MapsTo g (Set.Ico (b c) 1) (Set.Ici 0) from
          fun x hx => (hg x ⟨hx.1, hx.2⟩).1)
        apply hh.congr
        intro x hx
        exact if_neg hx.2.ne
      have hfc : ContinuousOn f (Set.Icc (b c) 1) := by
        intro x hx
        rcases eq_or_lt_of_le hx.2 with rfl | hx1
        · rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨S, hS, hbig⟩ := htail c c hc le_rfl ε hε
          refine ⟨1 - X c S, sub_pos.mpr (hlt S hS), ?_⟩
          intro y hy hdist
          rcases eq_or_lt_of_le hy.2 with rfl | hy1
          · simpa using hε
          · rw [Real.dist_eq, hf1]
            rw [Real.dist_eq, abs_lt] at hdist
            have hyS : X c S < y := by linarith [hdist.1]
            have hSS := hgmono (show X c S ∈ Set.Ico (b c) 1 from ⟨hlow S hS, hlt S hS⟩)
              (show y ∈ Set.Ico (b c) 1 from ⟨hy.1, hy1⟩) hyS
            rw [hgX S hS] at hSS
            simpa only [f, if_neg hy1.ne] using (hbig c (g y) ⟨le_rfl, le_rfl⟩ hSS.le).2
        · rw [Metric.continuousWithinAt_iff]
          have hh := Metric.continuousWithinAt_iff.mp (hfc₀ x ⟨hx.1, hx1⟩)
          intro ε hε
          obtain ⟨δ, hδ, hh⟩ := hh ε hε
          refine ⟨min δ (1 - x), lt_min hδ (sub_pos.mpr hx1), ?_⟩
          intro y hy hdist
          have hdist' := hdist.trans_le (min_le_right δ (1 - x))
          rw [Real.dist_eq, abs_lt] at hdist'
          exact hh ⟨hy.1, by linarith [hdist'.2]⟩ (hdist.trans_le (min_le_left _ _))
      have hfd (x : ℝ) (hx : x ∈ Set.Ioo (b c) 1) :
          HasDerivAt f (E (g x) / D (g x)) x := by
        have hneigh : Set.Ioo (b c) (1 : ℝ) ∈ nhds x := isOpen_Ioo.mem_nhds hx
        have hgc' : ContinuousAt g x := (hgc x ⟨hx.1.le, hx.2⟩).continuousAt
          (Filter.mem_of_superset hneigh (fun _ hy => ⟨hy.1.le, hy.2⟩))
        have hs : 0 < g x := by
          have hxg := hg x ⟨hx.1.le, hx.2⟩
          by_contra! hn
          have hz : g x = 0 := le_antisymm hn hxg.1
          rw [hz, hx0] at hxg
          exact hx.1.ne hxg.2
        have hge : ∀ᶠ y : ℝ in nhds x, X c (g y) = y :=
          Filter.mem_of_superset hneigh (fun y hy => (hg y ⟨hy.1.le, hy.2⟩).2)
        have hgder := (hDX (g x) hs).of_local_left_inverse hgc' (hD _ hs).ne' hge
        rw [div_eq_mul_inv]
        apply ((hDY (g x) hs).comp x hgder).congr_of_eventuallyEq
        exact Filter.mem_of_superset hneigh (fun y hy => if_neg hy.2.ne)
      let k : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
      let A (r : ℝ) := Real.exp (-r ^ 2 / 2)
      let W (s r : ℝ) := Real.cosh (s * r)
      let M (s : ℝ) := ∫ r in (0 : ℝ)..c, A r * W s r
      let N (s : ℝ) := ∫ r in (0 : ℝ)..c, W s r
      have hφ (w : ℝ) : lassoPhiDensity w = k * A w := by
        simp only [lassoPhiDensity, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, k, A]
      have hk : 0 < k := by dsimp [k]; positivity
      have hA : Continuous A := by dsimp [A]; fun_prop
      have hφc : Continuous lassoPhiDensity := by
        simp only [show lassoPhiDensity = fun w => k * A w from funext hφ]
        exact continuous_const.mul hA
      have hW (s : ℝ) : Continuous (W s) := by dsimp [W]; fun_prop
      have hN (s : ℝ) : 0 < N s := intervalIntegral.intervalIntegral_pos_of_pos
        ((hW s).intervalIntegrable 0 c) (fun _ => Real.cosh_pos _) hc
      have hNform (s : ℝ) (hs : 0 < s) : N s = Real.sinh (s * c) / s := by
        have hh : ∀ r : ℝ, HasDerivAt (fun r : ℝ => Real.sinh (s * r) / s) (W s r) r := by
          intro r
          have hmul : HasDerivAt (fun r : ℝ => s * r) s r := by
            simpa using (hasDerivAt_id r).const_mul s
          have ht := ((Real.hasDerivAt_sinh (s * r)).comp r hmul).div_const s
          change HasDerivAt (fun u : ℝ => Real.sinh (s * u) / s) (Real.cosh (s * r) * s / s) r at ht
          simpa only [mul_div_cancel_right₀ _ hs.ne', W] using ht
        simpa only [N, mul_zero, Real.sinh_zero, zero_div, sub_zero] using
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hh r) ((hW s).intervalIntegrable 0 c))
      have hfactor (s r : ℝ) : lassoPhiDensity (r - s) = k * A s * A r * Real.exp (s * r) := by
        rw [hφ, show A (r - s) = A s * A r * Real.exp (s * r) by
          simp only [A, ← Real.exp_add]
          congr 1
          ring]
        ring
      have hDform (s : ℝ) : D s = 2 * (k * A s) * A c * Real.sinh (s * c) := by
        change lassoPhiDensity (c - s) - lassoPhiDensity (-c - s) = _
        rw [hfactor, hfactor, show A (-c) = A c by dsimp [A]; congr 1; ring,
          mul_neg, Real.sinh_eq]
        ring
      have hEform (s : ℝ) : E s = 2 * s * (2 * (k * A s) * M s) := by
        change 2 * s * (∫ w in (-c - s)..(c - s), lassoPhiDensity w) = _
        congr 1
        rw [← intervalIntegral.integral_comp_sub_right lassoPhiDensity s]
        have hf : Continuous (fun r : ℝ => lassoPhiDensity (r - s)) := hφc.comp (by fun_prop)
        rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
          (hf.intervalIntegrable (-c) 0) (hf.intervalIntegrable 0 c)]
        have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := c)
          (fun r : ℝ => lassoPhiDensity (r - s))
        rw [neg_zero] at hneg
        have hfn : Continuous (fun r : ℝ => lassoPhiDensity (-r - s)) :=
          hf.comp (by fun_prop : Continuous (fun r : ℝ => -r))
        rw [← hneg, ← intervalIntegral.integral_add
          (hfn.intervalIntegrable 0 c) (hf.intervalIntegrable 0 c)]
        change _ = 2 * (k * A s) * (∫ r in (0 : ℝ)..c, A r * W s r)
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro r _
        change lassoPhiDensity (-r - s) + lassoPhiDensity (r - s) = 2 * (k * A s) * (A r * W s r)
        rw [hfactor, hfactor, show A (-r) = A r by dsimp [A]; congr 1; ring,
          mul_neg, show W s r = (Real.exp (s * r) + Real.exp (-(s * r))) / 2 from Real.cosh_eq _]
        ring
      have hratio (s : ℝ) (hs : 0 < s) : E s / D s = (2 / A c) * (M s / N s) := by
        rw [hDform, hEform, hNform s hs]
        have ha (r : ℝ) : A r ≠ 0 := (Real.exp_pos _).ne'
        have hh : Real.sinh (s * c) ≠ 0 := by
          have hp := hN s
          rw [hNform s hs] at hp
          intro hz
          simp [hz] at hp
        field_simp [hk.ne', hs.ne', ha, hh]
        <;> ring
      have hslope : StrictAntiOn (fun s => E s / D s) (Set.Ioi 0) := by
        intro s hs t _ hst
        change 0 < s at hs
        change s < t at hst
        have ht : 0 < t := hs.trans hst
        change E t / D t < E s / D s
        rw [hratio s hs, hratio t ht]
        apply mul_lt_mul_of_pos_left _ (by dsimp [A]; positivity)
        apply (div_lt_div_iff₀ (hN t) (hN s)).2
        have hSinh (x : ℝ) (hx : 0 < x) : 0 < Real.sinh x := by
          rw [Real.sinh_eq]
          exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)
        have hquot : StrictMonoOn (fun r => W t r / W s r) (Set.Ici 0) := by
          apply strictMonoOn_of_deriv_pos (convex_Ici _)
          · exact ((hW t).div (hW s) (fun _ => (Real.cosh_pos _).ne')).continuousOn
          rw [interior_Ici]
          intro r hr
          change 0 < r at hr
          have hWd (u : ℝ) : HasDerivAt (W u) (u * Real.sinh (u * r)) r := by
            have hmul : HasDerivAt (fun v : ℝ => u * v) u r := by
              simpa using (hasDerivAt_id r).const_mul u
            simpa only [W, mul_comm (Real.sinh (u * r)) u] using
              (Real.hasDerivAt_cosh (u * r)).comp r hmul
          change 0 < deriv (W t / W s) r
          rw [((hWd t).div (hWd s) (Real.cosh_pos _).ne').deriv]
          apply div_pos _ (pow_pos (Real.cosh_pos _) _)
          change 0 < t * Real.sinh (t * r) * Real.cosh (s * r) -
            Real.cosh (t * r) * (s * Real.sinh (s * r))
          have hrew : t * Real.sinh (t * r) * Real.cosh (s * r) -
              Real.cosh (t * r) * (s * Real.sinh (s * r)) =
              t * Real.sinh (t * r - s * r) +
                (t - s) * Real.cosh (t * r) * Real.sinh (s * r) := by
            rw [Real.sinh_sub]
            ring
          rw [hrew]
          exact add_pos (mul_pos ht (hSinh _ (by nlinarith [mul_pos (sub_pos.mpr hst) hr])))
            (mul_pos (mul_pos (sub_pos.mpr hst) (Real.cosh_pos _)) (hSinh _ (mul_pos hs hr)))
        let K (r v : ℝ) := (A r - A v) * (W s r * W t v - W t r * W s v)
        have hKlt (r v : ℝ) (hr : 0 ≤ r) (hrv : r < v) : 0 < K r v := by
          have hq := hquot hr (hr.trans hrv.le) hrv
          have hprod := (div_lt_div_iff₀ (Real.cosh_pos (s * r)) (Real.cosh_pos (s * v))).mp hq
          have hA' : A v < A r := by
            apply Real.exp_lt_exp.mpr
            nlinarith [mul_pos (sub_pos.mpr hrv) (show 0 < v + r by linarith)]
          exact mul_pos (sub_pos.mpr hA') (sub_pos.mpr (by linarith only [hprod]))
        have hKsym (r v : ℝ) : K r v = K v r := by dsimp only [K]; ring
        have hK0 (r v : ℝ) (hr : 0 ≤ r) (hv : 0 ≤ v) : 0 ≤ K r v := by
          rcases lt_trichotomy r v with h | rfl | h
          · exact (hKlt r v hr h).le
          · simp [K]
          · rw [hKsym]
            exact (hKlt v r hv h).le
        let J (r : ℝ) := ∫ v in (0 : ℝ)..c, K r v
        have hlin (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (a d : ℝ) :
            (∫ v in (0 : ℝ)..c, a * f v - d * g v) =
              a * (∫ v in (0 : ℝ)..c, f v) - d * (∫ v in (0 : ℝ)..c, g v) := by
          rw [intervalIntegral.integral_sub ((continuous_const.mul hf).intervalIntegrable 0 c)
            ((continuous_const.mul hg).intervalIntegrable 0 c),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hJ (r : ℝ) : J r = A r * (W s r * N t - W t r * N s) -
            (W s r * M t - W t r * M s) := by
          calc
            J r = ∫ v in (0 : ℝ)..c, A r * (W s r * W t v - W t r * W s v) -
                (W s r * (A v * W t v) - W t r * (A v * W s v)) := by
              apply intervalIntegral.integral_congr
              intro v _
              dsimp only [K]
              ring
            _ = _ := by
              have hhf : Continuous (fun v => A r * (W s r * W t v - W t r * W s v)) :=
                continuous_const.mul ((continuous_const.mul (hW t)).sub (continuous_const.mul (hW s)))
              have hhg : Continuous (fun v => W s r * (A v * W t v) - W t r * (A v * W s v)) :=
                (continuous_const.mul (hA.mul (hW t))).sub (continuous_const.mul (hA.mul (hW s)))
              rw [intervalIntegral.integral_sub (hhf.intervalIntegrable 0 c) (hhg.intervalIntegrable 0 c),
                intervalIntegral.integral_const_mul, hlin _ _ (hW t) (hW s),
                hlin _ _ (hA.mul (hW t)) (hA.mul (hW s))]
        have hJc : Continuous J := by
          rw [show J = _ from funext hJ]
          exact (hA.mul (((hW s).mul continuous_const).sub ((hW t).mul continuous_const))).sub
            (((hW s).mul continuous_const).sub ((hW t).mul continuous_const))
        have hJ0 (r : ℝ) (hr : 0 ≤ r) : 0 ≤ J r :=
          intervalIntegral.integral_nonneg hc.le (fun v hv => hK0 r v hr hv.1)
        have hJpos : 0 < J 0 := by
          apply intervalIntegral.integral_pos hc
          · exact (((continuous_const.sub hA).mul
              ((continuous_const.mul (hW t)).sub (continuous_const.mul (hW s)))) :
                Continuous (K 0)).continuousOn
          · exact fun v hv => hK0 0 v le_rfl hv.1.le
          · exact ⟨c, ⟨hc.le, le_rfl⟩, hKlt 0 c le_rfl hc⟩
        have hJint : 0 < ∫ r in (0 : ℝ)..c, J r :=
          intervalIntegral.integral_pos hc hJc.continuousOn
            (fun r hr => hJ0 r hr.1.le) ⟨0, ⟨le_rfl, hc.le⟩, hJpos⟩
        have he : (∫ r in (0 : ℝ)..c, J r) = 2 * (M s * N t - M t * N s) := by
          calc
            (∫ r in (0 : ℝ)..c, J r) = ∫ r in (0 : ℝ)..c,
                N t * (A r * W s r) - N s * (A r * W t r) -
                  (M t * W s r - M s * W t r) := by
              apply intervalIntegral.integral_congr
              intro r _
              rw [hJ]
              ring
            _ = _ := by
              have hhf : Continuous (fun r => N t * (A r * W s r) - N s * (A r * W t r)) :=
                (continuous_const.mul (hA.mul (hW s))).sub (continuous_const.mul (hA.mul (hW t)))
              have hhg : Continuous (fun r => M t * W s r - M s * W t r) :=
                (continuous_const.mul (hW s)).sub (continuous_const.mul (hW t))
              rw [intervalIntegral.integral_sub (hhf.intervalIntegrable 0 c) (hhg.intervalIntegrable 0 c),
                hlin _ _ (hA.mul (hW s)) (hA.mul (hW t)), hlin _ _ (hW s) (hW t)]
              change N t * M s - N s * M t - (M t * N s - M s * N t) = _
              ring
        rw [he] at hJint
        nlinarith only [hJint]
      refine ⟨f, hfc, StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) hfc ?_, hfb, hf1, hgraph⟩
      rw [interior_Icc]
      intro x hx y hy hxy
      rw [(hfd x hx).deriv, (hfd y hy).deriv]
      have hpos (z : ℝ) (hz : z ∈ Set.Ioo (b c) 1) : g z ∈ Set.Ioi (0 : ℝ) := by
        have h := hgmono (show b c ∈ Set.Ico (b c) 1 from ⟨le_rfl, hb⟩)
          (show z ∈ Set.Ico (b c) 1 from ⟨hz.1.le, hz.2⟩) hz.1
        rw [← hx0, hgX 0 le_rfl] at h
        exact h
      exact hslope (hpos x hx) (hpos y hy)
        (hgmono (show x ∈ Set.Ico (b c) 1 from ⟨hx.1.le, hx.2⟩)
          (show y ∈ Set.Ico (b c) 1 from ⟨hy.1.le, hy.2⟩) hxy)
    · rw [← hx0]
      exact hmono (show (0 : ℝ) ∈ Set.Ici 0 from (le_rfl : (0 : ℝ) ≤ 0)) hs.le hs
  obtain ⟨hx0, hy0, ⟨f, hfcont, hfcon, hfb, hf1, hfgraph⟩, hbnd⟩ := hcurve
  refine ⟨hx0, hy0, ⟨f, hfcont, hfcon, hfb, hf1, hfgraph⟩, hbnd, ?_⟩
  intro s hs
  have hm : (X c s, Y c s) ∈ (fun x : ℝ => (x, f x)) '' Set.Icc (b c) 1 := by
    rw [← hfgraph]
    exact Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩
  obtain ⟨x, hx, he⟩ := hm
  have hxe : x = X c s := congrArg Prod.fst he
  have hye : f x = Y c s := congrArg Prod.snd he
  have hb : b c < 1 := (hbnd 1 (by norm_num)).1.trans (hbnd 1 (by norm_num)).2
  let t := (x - b c) / (1 - b c)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hb.le)
  have ht1 : t ≤ 1 := (div_le_iff₀ (sub_pos.mpr hb)).2 (by linarith [hx.2])
  have hlin : (1 - t) * b c + t * 1 = x := by
    dsimp [t]
    field_simp [ne_of_gt (sub_pos.mpr hb)]
    <;> ring
  have hchord := hfcon.concaveOn.2 (show b c ∈ Set.Icc (b c) 1 from ⟨le_rfl, hb.le⟩)
    (show (1 : ℝ) ∈ Set.Icc (b c) 1 from ⟨hb.le, le_rfl⟩)
    (sub_nonneg.mpr ht1) ht0 (show 1 - t + t = 1 by ring)
  simp only [smul_eq_mul, hlin, hfb, hf1, hye] at hchord
  rw [← hxe]
  rw [mul_div_assoc]
  change R c + (L c - R c) * t ≤ Y c s
  linarith
  /- @proof-region region.target-node.session.9126fb96246a3a22 end -/

end

end Statlib.Imported

