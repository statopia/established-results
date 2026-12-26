import Lean
import ProverJobs.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.Vocabulary
import ProverJobs.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.Base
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
theorem boundary_scalar_monotonicities_88efc4de : let P : ℝ → ℝ := fun t => lassoPhi (-t)
    let phi : ℝ → ℝ := lassoPhiDensity
    let B : ℝ → ℝ := fun t => 1 - 2 * P t
    let H : ℝ → ℝ := fun t => (1 + t ^ 2) * P t - t * phi t
    let D : ℝ → ℝ := fun t => (1 + t ^ 2) * B t + 2 * t * phi t
    let f1 : ℝ → ℝ := fun t => B t / (P t * D t)
    let f2 : ℝ → ℝ := fun t => B t * H t / (P t * D t)
    StrictMonoOn f1 (Set.Ioi (0 : ℝ)) ∧ StrictAntiOn f2 (Set.Ioi (0 : ℝ)) := by
  /- @proof-region region.target-node.session.0a0d7f541094bf18 begin -/
  dsimp only
  let P : ℝ → ℝ := fun t => lassoPhi (-t)
  let phi : ℝ → ℝ := lassoPhiDensity
  let H : ℝ → ℝ := fun t => (1 + t ^ 2) * P t - t * phi t
  let B : ℝ → ℝ := fun t => 1 - 2 * P t
  let D : ℝ → ℝ := fun t => (1 + t ^ 2) * B t + 2 * t * phi t
  change StrictMonoOn (fun t => B t / (P t * D t)) (Set.Ioi 0) ∧
    StrictAntiOn (fun t => B t * H t / (P t * D t)) (Set.Ioi 0)
  obtain ⟨hP0, _, _, hHlim, hdata⟩ := gaussian_tail_moment_calculus_b0c277c5
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < P t := (hdata t ht).2.1
  have hh (t : ℝ) (ht : 0 ≤ t) : 0 < H t := (hdata t ht).2.2.2.1
  have hf (t : ℝ) (ht : 0 ≤ t) : 0 < phi t := (hdata t ht).2.2.2.2.1
  have hdf (t : ℝ) (ht : 0 ≤ t) : HasDerivAt phi (-t * phi t) t :=
    (hdata t ht).2.2.2.2.2.1
  have hdp (t : ℝ) (ht : 0 ≤ t) : HasDerivAt P (-phi t) t :=
    (hdata t ht).2.2.2.2.2.2.1
  have hdh (t : ℝ) (ht : 0 ≤ t) : HasDerivAt H (2 * (t * P t - phi t)) t :=
    (hdata t ht).2.2.2.2.2.2.2.1
  have hddh (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (deriv H) (2 * P t) t :=
    (hdata t ht).2.2.2.2.2.2.2.2
  have hid (t : ℝ) : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have hsq (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    convert (hid t).pow 2 using 1 <;> simp
  have hanti {f d : ℝ → ℝ} (h : ∀ t > 0, HasDerivAt f (d t) t)
      (hs : ∀ t > 0, d t < 0) : StrictAntiOn f (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    · intro t ht
      exact (h t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(h t ht).deriv]
      exact hs t ht
  have hmono {f d : ℝ → ℝ} (h : ∀ t ≥ 0, HasDerivAt f (d t) t)
      (hs : ∀ t > 0, 0 < d t) : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    · intro t ht
      exact (h t ht).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(h t (le_of_lt ht)).deriv]
      exact hs t ht
  let K : ℝ → ℝ := fun t => phi t - t * P t
  have hdk (t : ℝ) (ht : 0 ≤ t) : HasDerivAt K (-P t) t := by
    refine ((hdf t ht).sub ((hid t).mul (hdp t ht))).congr_deriv ?_
    ring
  have hkanti : StrictAntiOn K (Set.Ioi 0) :=
    hanti (fun t ht => hdk t (le_of_lt ht)) (fun t ht => neg_neg_of_pos (hp t (le_of_lt ht)))
  have hk (t : ℝ) (ht : 0 < t) : 0 < K t := by
    by_contra! hn
    have hm : MonotoneOn H (Set.Ici t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici t)
      · intro x hx
        exact (hdh x (ht.le.trans hx)).continuousAt.continuousWithinAt
      · rw [interior_Ici]
        intro x hx
        exact (hdh x (ht.le.trans (le_of_lt hx))).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro x hx
        have htx : t < x := hx
        have hx0 := ht.trans htx
        have hlt := hkanti ht hx0 htx
        change phi x - x * P x < K t at hlt
        rw [(hdh x hx0.le).deriv]
        linarith
    have hlim : H t ≤ 0 := by
      have hlim' : Filter.Tendsto (fun x => -H x) Filter.atTop (nhds (0 : ℝ)) := by
        simpa only [neg_zero] using hHlim.neg
      have hz : 0 ≤ -H t := le_of_tendsto hlim' (by
        filter_upwards [Filter.eventually_ge_atTop t] with x hx
        exact neg_le_neg (hm (le_refl t) hx hx))
      linarith
    exact (not_le_of_gt (hh t ht.le)) hlim
  let J : ℝ → ℝ := fun t => 1 / 2 - P t
  let U : ℝ → ℝ := fun t => t * phi t
  have hJ0 : J 0 = 0 := by
    change 1 / 2 - P 0 = 0
    rw [show P 0 = 1 / 2 from hP0, sub_self]
  have hdj (t : ℝ) (ht : 0 ≤ t) : HasDerivAt J (phi t) t := by
    simpa only [neg_neg] using (hdp t ht).const_sub (1 / 2)
  have hdu (t : ℝ) (ht : 0 ≤ t) : HasDerivAt U ((1 - t ^ 2) * phi t) t := by
    refine ((hid t).mul (hdf t ht)).congr_deriv ?_
    ring
  have hj (t : ℝ) (ht : 0 < t) : 0 < J t := by
    have hjm := hmono hdj (fun x hx => hf x hx.le)
    simpa only [hJ0] using hjm (le_refl (0 : ℝ)) ht.le ht
  have hbnd (t : ℝ) (ht : 0 < t) : U t < J t := by
    have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt (fun y => J y - U y) (x ^ 2 * phi x) x := by
      refine ((hdj x hx).sub (hdu x hx)).congr_deriv ?_
      ring
    have hm := hmono hd (fun x hx => mul_pos (sq_pos_of_pos hx) (hf x hx.le))
    have hh' := hm (le_refl (0 : ℝ)) ht.le ht
    change J 0 - 0 * phi 0 < J t - U t at hh'
    simpa only [hJ0, zero_mul, sub_zero, sub_pos] using hh'
  have hbnd' (t : ℝ) (ht : 0 < t) : (1 - t ^ 2) * J t < U t := by
    have hd (x : ℝ) (hx : 0 ≤ x) :
        HasDerivAt (fun y => U y - (1 - y ^ 2) * J y) (2 * x * J x) x := by
      refine ((hdu x hx).sub (((hsq x).const_sub (1 : ℝ)).mul (hdj x hx))).congr_deriv ?_
      ring
    have hm := hmono hd (fun x hx => mul_pos (mul_pos (by norm_num) hx) (hj x hx))
    have hh' := hm (le_refl (0 : ℝ)) ht.le ht
    change 0 * phi 0 - (1 - 0 ^ 2) * J 0 < U t - (1 - t ^ 2) * J t at hh'
    simpa only [hJ0, zero_mul, mul_zero, sub_zero, sub_pos] using hh'
  let b : ℝ → ℝ := fun t => U t / J t
  let G : ℝ → ℝ := fun t => 1 + t ^ 2 + b t
  have hb (t : ℝ) (ht : 0 < t) : 0 < b t := div_pos (mul_pos ht (hf t ht.le)) (hj t ht)
  have hb1 (t : ℝ) (ht : 0 < t) : b t < 1 :=
    (div_lt_iff₀ (hj t ht)).2 (by simpa only [one_mul] using hbnd t ht)
  have hb2 (t : ℝ) (ht : 0 < t) : 1 - t ^ 2 < b t :=
    (lt_div_iff₀ (hj t ht)).2 (hbnd' t ht)
  have hdb (t : ℝ) (ht : 0 < t) : HasDerivAt b ((phi t / J t) * (1 - t ^ 2 - b t)) t := by
    refine ((hdu t ht.le).div (hdj t ht.le) (hj t ht).ne').congr_deriv ?_
    dsimp only [b]
    field_simp [(hj t ht).ne']
    <;> ring
  have hba : StrictAntiOn b (Set.Ioi 0) :=
    hanti hdb (fun t ht => mul_neg_of_pos_of_neg (div_pos (hf t ht.le) (hj t ht))
      (sub_neg.mpr (hb2 t ht)))
  have hg (t : ℝ) (ht : 0 < t) : 0 < G t := by
    dsimp only [G]
    linarith [sq_nonneg t, hb t ht]
  have hdg (t : ℝ) (ht : 0 < t) :
      HasDerivAt G (t * (2 - b t) + (phi t / J t) * (1 - b t)) t := by
    refine (((hsq t).const_add (1 : ℝ)).add (hdb t ht)).congr_deriv ?_
    have he : b t = t * (phi t / J t) := by
      dsimp only [b, U]
      ring
    rw [he]
    ring
  have hgm : StrictMonoOn G (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    · intro t ht
      exact (hdg t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(hdg t ht).deriv]
      exact add_pos (mul_pos ht (by linarith [hb1 t ht]))
        (mul_pos (div_pos (hf t (le_of_lt ht)) (hj t ht)) (by linarith [hb1 t ht]))
  let V : ℝ → ℝ := fun t => (t + t⁻¹) * phi t - 2 * P t
  have hdv (t : ℝ) (ht : 0 < t) : HasDerivAt V (-(t - t⁻¹)^2 * phi t) t := by
    refine ((((hid t).add ((hid t).inv ht.ne')).mul (hdf t ht.le)).sub
      ((hdp t ht.le).const_mul 2)).congr_deriv ?_
    change (1 + -1 / t ^ 2) * phi t + (t + t⁻¹) * (-t * phi t) - 2 * (-phi t) = _
    field_simp [ht.ne']
    <;> ring
  have hva : AntitoneOn V (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
    · intro t ht
      exact (hdv t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      intro t ht
      exact (hdv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(hdv t ht).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg (t - t⁻¹)])
        (hf t (le_of_lt ht)).le
  have hv (t : ℝ) (ht : 0 < t) : 0 < V t := by
    have hlarge (x : ℝ) (hx : 1 ≤ x) : 0 < V x := by
      have hx0 : 0 < x := by linarith
      have he : V x = (x + x⁻¹) * K x + (x ^ 2 - 1) * P x := by
        dsimp only [V, K]
        field_simp [hx0.ne']
        <;> ring
      rw [he]
      exact add_pos_of_pos_of_nonneg (mul_pos (add_pos hx0 (inv_pos.mpr hx0)) (hk x hx0))
        (mul_nonneg (by nlinarith [sq_nonneg (x - 1)]) (hp x hx0.le).le)
    by_cases h : 1 ≤ t
    · exact hlarge t h
    · exact (hlarge 1 (le_refl 1)).trans_le (hva ht (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by linarith))
  have hpa : StrictAntiOn P (Set.Ioi 0) :=
    hanti (fun t ht => hdp t ht.le) (fun t ht => neg_neg_of_pos (hf t ht.le))
  have hpta : StrictAntiOn (fun t => P t * (1 + t ^ 2)) (Set.Ioi 0) := by
    refine hanti (d := fun t => -(t * V t)) ?_ ?_
    · intro t ht
      refine ((hdp t ht.le).mul ((hsq t).const_add (1 : ℝ))).congr_deriv ?_
      dsimp only [V]
      field_simp [ht.ne']
      <;> ring
    · intro t ht
      exact neg_neg_of_pos (mul_pos ht (hv t ht))
  have hpga : StrictAntiOn (fun t => P t * G t) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hpba : P y * b y < P x * b x :=
      (mul_lt_mul_of_pos_left (hba hx hy hxy) (hp y hy.le)).trans
        (mul_lt_mul_of_pos_right (hpa hx hy hxy) (hb x hx))
    have hpta' : P y * (1 + y ^ 2) < P x * (1 + x ^ 2) := hpta hx hy hxy
    change P y * G y < P x * G x
    simp only [G, mul_add]
    linarith
  have hB (t : ℝ) : B t = 2 * J t := by
    dsimp only [B, J]
    ring
  have hD (t : ℝ) (ht : 0 < t) : D t = B t * G t := by
    dsimp only [D, G, b]
    rw [hB]
    dsimp only [U]
    field_simp [(hj t ht).ne']
    <;> ring
  have hBpos (t : ℝ) (ht : 0 < t) : 0 < B t := by
    rw [hB]
    exact mul_pos (by norm_num) (hj t ht)
  have he1 (t : ℝ) (ht : 0 < t) : B t / (P t * D t) = 1 / (P t * G t) := by
    rw [hD t ht]
    field_simp [(hp t ht.le).ne', (hBpos t ht).ne', (hg t ht).ne']
    <;> ring
  have he2 (t : ℝ) (ht : 0 < t) : B t * H t / (P t * D t) = (H t / P t) / G t := by
    rw [hD t ht]
    field_simp [(hp t ht.le).ne', (hBpos t ht).ne', (hg t ht).ne']
    <;> ring
  let r : ℝ → ℝ := fun t => phi t / P t
  have hrm : StrictMonoOn r (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    · intro t ht
      exact ((hdf t ht.le).div (hdp t ht.le) (hp t ht.le).ne').continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      intro t ht
      have hd : HasDerivAt r (phi t * K t / P t ^ 2) t := by
        refine ((hdf t ht.le).div (hdp t ht.le) (hp t ht.le).ne').congr_deriv ?_
        dsimp only [K]
        ring
      rw [hd.deriv]
      exact div_pos (mul_pos (hf t (le_of_lt ht)) (hk t ht)) (sq_pos_of_pos (hp t (le_of_lt ht)))
  have hrat (a c : ℝ) (ha : 0 < a) (hac : a < c) : H c / P c ≤ H a / P a := by
    have hc := ha.trans hac
    have hpa' (s : ℝ) (hs : 0 ≤ s) : 0 < a + s := add_pos_of_pos_of_nonneg ha hs
    have hpc' (s : ℝ) (hs : 0 ≤ s) : 0 < c + s := add_pos_of_pos_of_nonneg hc hs
    have htail (s : ℝ) (hs : 0 < s) : P (c + s) / P c < P (a + s) / P a := by
      let S : ℝ → ℝ := fun u => P (a + u) / P (c + u)
      have hdS (u : ℝ) (hu : 0 ≤ u) :
          HasDerivAt S ((r (c + u) - r (a + u)) * S u) u := by
        have h₁ := (hdp (a + u) (hpa' u hu).le).comp_const_add a u
        have h₂ := (hdp (c + u) (hpc' u hu).le).comp_const_add c u
        refine (h₁.div h₂ (hp (c + u) (hpc' u hu).le).ne').congr_deriv ?_
        dsimp only [r, S]
        field_simp [(hp (a + u) (hpa' u hu).le).ne', (hp (c + u) (hpc' u hu).le).ne']
        <;> ring
      have hm := hmono hdS (fun u hu =>
        mul_pos (sub_pos.mpr (hrm (hpa' u hu.le) (hpc' u hu.le) (by linarith)))
          (div_pos (hp _ (hpa' u hu.le).le) (hp _ (hpc' u hu.le).le)))
      have hS : P a / P c < P (a + s) / P (c + s) := by
        simpa only [S, add_zero] using hm (le_refl (0 : ℝ)) hs.le hs
      have hm' := (div_lt_div_iff₀ (hp c hc.le) (hp (c + s) (hpc' s hs.le).le)).1 hS
      exact (div_lt_div_iff₀ (hp c hc.le) (hp a ha.le)).2 (by simpa only [mul_comm] using hm')
    let F : ℝ → ℝ := fun u => H (a + u) / P a - H (c + u) / P c
    let L : ℝ → ℝ := fun u => deriv H (a + u) / P a - deriv H (c + u) / P c
    have hdF (u : ℝ) (hu : 0 ≤ u) : HasDerivAt F (L u) u := by
      refine ((((hdh _ (hpa' u hu).le).comp_const_add a u).div_const (P a)).sub
        (((hdh _ (hpc' u hu).le).comp_const_add c u).div_const (P c))).congr_deriv ?_
      dsimp only [L]
      rw [(hdh _ (hpa' u hu).le).deriv, (hdh _ (hpc' u hu).le).deriv]
    have hdL (u : ℝ) (hu : 0 ≤ u) :
        HasDerivAt L (2 * (P (a + u) / P a - P (c + u) / P c)) u := by
      refine ((((hddh _ (hpa' u hu).le).comp_const_add a u).div_const (P a)).sub
        (((hddh _ (hpc' u hu).le).comp_const_add c u).div_const (P c))).congr_deriv ?_
      ring
    have hLm := hmono hdL (fun u hu => mul_pos (by norm_num) (sub_pos.mpr (htail u hu)))
    have hshift (e : ℝ) : Filter.Tendsto (fun u : ℝ => e + u) Filter.atTop Filter.atTop := by
      simpa only [add_comm] using Filter.tendsto_atTop_add_const_right Filter.atTop e Filter.tendsto_id
    have hlim (e : ℝ) : Filter.Tendsto (fun u => H (e + u)) Filter.atTop (nhds (0 : ℝ)) :=
      hHlim.comp (hshift e)
    have hFlim : Filter.Tendsto F Filter.atTop (nhds (0 : ℝ)) := by
      simpa only [zero_div, sub_zero] using ((hlim a).div_const (P a)).sub ((hlim c).div_const (P c))
    have hFle (s : ℝ) (hs : 0 ≤ s) : F s ≤ F 0 := by
      rcases eq_or_lt_of_le hs with he | hs'
      · rw [← he]
      let Q : ℝ → ℝ := fun u => F (s + u) - F u
      have hdQ (u : ℝ) (hu : 0 ≤ u) : HasDerivAt Q (L (s + u) - L u) u :=
        ((hdF _ (add_nonneg hs hu)).comp_const_add s u).sub (hdF u hu)
      have hQm := hmono hdQ (fun u hu => sub_pos.mpr
        (hLm hu.le (add_nonneg hs hu.le) (by linarith)))
      have hQs : Filter.Tendsto (fun u => F (s + u)) Filter.atTop (nhds (0 : ℝ)) := hFlim.comp (hshift s)
      have hQlim : Filter.Tendsto Q Filter.atTop (nhds (0 : ℝ)) := by
        simpa only [sub_zero] using hQs.sub hFlim
      have hz : Q 0 ≤ 0 := ge_of_tendsto hQlim (by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
        have hu' : 0 < u := by linarith
        exact (hQm (le_refl (0 : ℝ)) hu'.le hu').le)
      change F (s + 0) - F 0 ≤ 0 at hz
      rw [add_zero] at hz
      linarith
    have hz : 0 ≤ F 0 := le_of_tendsto hFlim (by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
      exact hFle s hs)
    change 0 ≤ H (a + 0) / P a - H (c + 0) / P c at hz
    simpa only [add_zero, sub_nonneg] using hz
  constructor
  · intro x hx y hy hxy
    change B x / (P x * D x) < B y / (P y * D y)
    rw [he1 x hx, he1 y hy]
    exact one_div_lt_one_div_of_lt (mul_pos (hp y hy.le) (hg y hy)) (hpga hx hy hxy)
  · intro x hx y hy hxy
    change B y * H y / (P y * D y) < B x * H x / (P x * D x)
    rw [he2 x hx, he2 y hy]
    apply (div_lt_div_iff₀ (hg y hy) (hg x hx)).2
    exact (mul_le_mul_of_nonneg_right (hrat x y hx hxy) (hg x hx).le).trans_lt
      (mul_lt_mul_of_pos_left (hgm hx hy hxy) (div_pos (hh x hx.le) (hp x hx.le)))
  /- @proof-region region.target-node.session.0a0d7f541094bf18 end -/

end

end Statlib.Imported

