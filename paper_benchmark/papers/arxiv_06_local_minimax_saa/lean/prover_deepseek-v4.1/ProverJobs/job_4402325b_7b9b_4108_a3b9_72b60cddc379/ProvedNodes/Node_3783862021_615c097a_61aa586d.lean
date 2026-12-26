import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem local_taylor_remainder_limit_615c097a : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (wstar : Vec d → Vec d)
    (hwstar_meas : Measurable wstar)
    (hwstar_argmax : ∀ z : Vec d, wstar z ∈ Omega ∧
      ∀ w ∈ Omega, eucDot w z ≤ eucDot (wstar z) z)
    (mu : Vec d)
    (hf : ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) mu)
    (M : ℝ) (hM : 0 < M),
    Tendsto
      (fun n : ℕ =>
        sSup { y : ℝ | ∃ t : Vec d, t ∈ localBall M ∧
          y = |(n : ℝ) *
                (supportFunction Omega (localMean n mu t) -
                  supportFunction Omega mu -
                  eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
              (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)| })
      atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.5dc5bad89bc1e19e begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero wstar hwstar_meas hwstar_argmax mu hf M hM
  have hBdd : ∀ z : Vec d, BddAbove (Set.range fun w : Omega => eucDot (w : Vec d) z) := by
    intro z
    refine ⟨eucDot (wstar z) z, ?_⟩
    rintro y ⟨w, rfl⟩
    exact (hwstar_argmax z).2 w w.2
  have hsup_eq : ∀ z : Vec d, supportFunction Omega z = eucDot (wstar z) z := by
    intro z
    haveI : Nonempty Omega := ⟨⟨wstar z, (hwstar_argmax z).1⟩⟩
    unfold supportFunction
    apply le_antisymm
    · exact ciSup_le (fun w : Omega => (hwstar_argmax z).2 (w : Vec d) w.2)
    · exact le_ciSup (hBdd z) ⟨wstar z, (hwstar_argmax z).1⟩
  have hle_sup : ∀ z : Vec d,
      eucDot (wstar mu) z ≤ supportFunction Omega z := by
    intro z
    haveI : Nonempty Omega := ⟨⟨wstar mu, (hwstar_argmax mu).1⟩⟩
    unfold supportFunction
    exact le_ciSup (hBdd z) ⟨wstar mu, (hwstar_argmax mu).1⟩
  have hfirst : ∀ h : Vec d,
      (fderiv ℝ (supportFunction Omega) mu) h = eucDot (wstar mu) h := by
    intro h
    let q : ℝ → ℝ := fun s =>
      supportFunction Omega (mu + s • h) - supportFunction Omega mu -
        s * eucDot (wstar mu) h
    have hq_nonneg : ∀ s : ℝ, 0 ≤ q s := by
      intro s
      have hdot : eucDot (wstar mu) (mu + s • h) =
          eucDot (wstar mu) mu + s * eucDot (wstar mu) h := by
        simp [eucDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mul_add, Finset.sum_add_distrib, Finset.mul_sum,
          mul_assoc, mul_left_comm, mul_comm]
      have hs := hle_sup (mu + s • h)
      dsimp [q]
      rw [hsup_eq mu]
      linarith
    have hq0 : q 0 = 0 := by simp [q]
    have hline : HasDerivAt (fun s : ℝ => mu + s • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add mu
    have hF : HasFDerivAt (supportFunction Omega)
        (fderiv ℝ (supportFunction Omega) mu) mu :=
      (hf.differentiableAt (by norm_num)).hasFDerivAt
    have hF0 : HasFDerivAt (supportFunction Omega)
        (fderiv ℝ (supportFunction Omega) mu) (mu + (0 : ℝ) • h) := by
      simpa using hF
    have hcomp : HasDerivAt (fun s : ℝ => supportFunction Omega (mu + s • h))
        ((fderiv ℝ (supportFunction Omega) mu) h) 0 := by
      simpa [Function.comp_def] using hF0.comp_hasDerivAt 0 hline
    have hlin : HasDerivAt (fun s : ℝ => s * eucDot (wstar mu) h)
        (eucDot (wstar mu) h) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (eucDot (wstar mu) h)
    have hqderiv : HasDerivAt q
        ((fderiv ℝ (supportFunction Omega) mu) h - eucDot (wstar mu) h) 0 := by
      dsimp [q]
      exact (hcomp.sub_const (supportFunction Omega mu)).sub hlin
    have hmin : IsLocalMin q 0 := by
      filter_upwards with s
      rw [hq0]
      exact hq_nonneg s
    have hzero := hmin.hasDerivAt_eq_zero hqderiv
    linarith
  have hcont : ContinuousAt
      (fun x : Vec d => fderiv ℝ (fderiv ℝ (supportFunction Omega)) x) mu := by
    have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞)
        (fderiv ℝ (supportFunction Omega)) mu :=
      hf.fderiv_right (by norm_num)
    have h2 : ContDiffAt ℝ (0 : WithTop ℕ∞)
        (fderiv ℝ (fderiv ℝ (supportFunction Omega))) mu :=
      h1.fderiv_right (by norm_num)
    exact h2.continuousAt
  let L : Vec d →L[ℝ] ℝ := fderiv ℝ (supportFunction Omega) mu
  let H : Vec d →L[ℝ] (Vec d →L[ℝ] ℝ) :=
    fderiv ℝ (fderiv ℝ (supportFunction Omega)) mu
  have hbasis_sum : ∀ x : Vec d, (∑ i : Fin d, x i • standardBasis i) = x := by
    intro x
    funext j
    simp [standardBasis]
  have hHmatrix : ∀ t : Vec d, H t t = eucDot t ((hessian Omega mu).mulVec t) := by
    intro t
    have h1 : H t t =
        ∑ i : Fin d, t i * ∑ j : Fin d,
          t j * H (standardBasis i) (standardBasis j) := by
      have hlin1 : H (∑ i : Fin d, t i • standardBasis i) =
          ∑ i : Fin d, t i • H (standardBasis i) := by
        simp [map_sum, map_smul]
      calc
        H t t = H (∑ i : Fin d, t i • standardBasis i)
                  (∑ j : Fin d, t j • standardBasis j) := by
          rw [hbasis_sum]
        _ = (∑ i : Fin d, t i • H (standardBasis i))
              (∑ j : Fin d, t j • standardBasis j) := by
          rw [hlin1]
        _ = ∑ i : Fin d, t i * ∑ j : Fin d,
              t j * H (standardBasis i) (standardBasis j) := by
          simp [map_sum, map_smul, Finset.mul_sum]
          conv_lhs => rw [Finset.sum_comm]
          simp [mul_assoc, mul_left_comm, mul_comm]
    rw [h1]
    simp [H, hessian, Matrix.mulVec, dotProduct, eucDot,
      Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  have hnorm_le_eucNorm : ∀ x : Vec d, ‖x‖ ≤ eucNorm x := by
    intro x
    rw [eucNorm, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    have hsq : (x i) ^ 2 ≤ ∑ j : Fin d, (x j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    calc
      |x i| = Real.sqrt ((x i) ^ 2) := (Real.sqrt_sq_eq_abs (x i)).symm
      _ ≤ Real.sqrt (∑ j : Fin d, (x j) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (eucDot x x) := by simp [eucDot, sq]
  have hTaylor : ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧
      ∀ u : Vec d, ‖u‖ < δ →
        |supportFunction Omega (mu + u) - supportFunction Omega mu -
            L u - (1 / 2 : ℝ) * H u u| ≤ ρ * ‖u‖ ^ 2 := by
    intro ρ hρ
    have hcoord : ∀ i j : Fin d, ContinuousAt (fun x : Vec d =>
        ((fderiv ℝ (fderiv ℝ (supportFunction Omega)) x) (standardBasis i))
          (standardBasis j)) mu := by
      intro i j
      let evalOuter : (Vec d →L[ℝ] (Vec d →L[ℝ] ℝ)) →L[ℝ] (Vec d →L[ℝ] ℝ) :=
        (ContinuousLinearMap.apply ℝ (Vec d →L[ℝ] ℝ)) (standardBasis i)
      let evalInner : (Vec d →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ) (standardBasis j)
      have hcomp : ContinuousAt (fun x : Vec d => evalInner (evalOuter
          (fderiv ℝ (fderiv ℝ (supportFunction Omega)) x))) mu :=
        (evalInner.comp evalOuter).continuous.continuousAt.comp hcont
      simpa [evalOuter, evalInner] using hcomp
    have hbasis_coord_le : ∀ (x : Vec d) (i : Fin d), |x i| ≤ ‖x‖ := by
      intro x i
      have h := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl i
      simpa [Real.norm_eq_abs] using h
    have hdual : ∀ φ : Vec d →L[ℝ] ℝ,
        ‖φ‖ ≤ ∑ j : Fin d, |φ (standardBasis j)| := by
      intro φ
      refine ContinuousLinearMap.opNorm_le_bound φ
        (Finset.sum_nonneg fun j _ => abs_nonneg _) ?_
      intro w
      have hw : φ w = ∑ j : Fin d, w j * φ (standardBasis j) := by
        conv_lhs => rw [← hbasis_sum w]
        simp [map_sum, map_smul]
      rw [hw, Real.norm_eq_abs]
      calc
        |∑ j : Fin d, w j * φ (standardBasis j)|
            ≤ ∑ j : Fin d, |w j * φ (standardBasis j)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |w j| * |φ (standardBasis j)| := by
          simp [abs_mul]
        _ ≤ ∑ j : Fin d, ‖w‖ * |φ (standardBasis j)| := by
          refine Finset.sum_le_sum ?_
          intro j _
          exact mul_le_mul_of_nonneg_right (hbasis_coord_le w j) (abs_nonneg _)
        _ = ‖w‖ * ∑ j : Fin d, |φ (standardBasis j)| := by
          rw [Finset.mul_sum]
        _ = (∑ j : Fin d, |φ (standardBasis j)|) * ‖w‖ := by
          rw [mul_comm]
    have houter : ∀ A : Vec d →L[ℝ] (Vec d →L[ℝ] ℝ),
        ‖A‖ ≤ ∑ i : Fin d, ∑ j : Fin d,
          |A (standardBasis i) (standardBasis j)| := by
      intro A
      refine ContinuousLinearMap.opNorm_le_bound A
        (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => abs_nonneg _) ?_
      intro v
      have hAv : A v = ∑ i : Fin d, v i • A (standardBasis i) := by
        conv_lhs => rw [← hbasis_sum v]
        simp [map_sum, map_smul]
      rw [hAv]
      calc
        ‖∑ i : Fin d, v i • A (standardBasis i)‖
            ≤ ∑ i : Fin d, ‖v i • A (standardBasis i)‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, |v i| * ‖A (standardBasis i)‖ := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin d, ‖v‖ * ‖A (standardBasis i)‖ := by
          refine Finset.sum_le_sum ?_
          intro i _
          exact mul_le_mul_of_nonneg_right (hbasis_coord_le v i) (norm_nonneg _)
        _ ≤ ∑ i : Fin d, ‖v‖ * ∑ j : Fin d,
              |A (standardBasis i) (standardBasis j)| := by
          refine Finset.sum_le_sum ?_
          intro i _
          exact mul_le_mul_of_nonneg_left (hdual (A (standardBasis i))) (norm_nonneg v)
        _ = ‖v‖ * (∑ i : Fin d, ∑ j : Fin d,
              |A (standardBasis i) (standardBasis j)|) := by
          rw [Finset.mul_sum]
        _ = (∑ i : Fin d, ∑ j : Fin d,
              |A (standardBasis i) (standardBasis j)|) * ‖v‖ := by
          rw [mul_comm]
    let D : ℝ := (d : ℝ) ^ 2 + 1
    have hDpos : 0 < D := by
      dsimp [D]
      positivity
    let η : ℝ := ρ / D
    have hηpos : 0 < η := div_pos hρ hDpos
    have hev : ∀ᶠ x : Vec d in 𝓝 mu,
        ∀ i j : Fin d,
          |((fderiv ℝ (fderiv ℝ (supportFunction Omega)) x) (standardBasis i))
              (standardBasis j) -
            ((fderiv ℝ (fderiv ℝ (supportFunction Omega)) mu) (standardBasis i))
              (standardBasis j)| < η := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      obtain ⟨δij, hδijpos, hδij⟩ :=
        Metric.continuousAt_iff.mp (hcoord i j) η hηpos
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hδijpos)] with x hx
      have hdist := hδij (Metric.mem_ball.mp hx)
      simpa [dist_eq_norm, Real.norm_eq_abs] using hdist
    obtain ⟨δc, hδcpos, hδcball⟩ := Metric.mem_nhds_iff.mp hev
    have hδc : ∀ x : Vec d, dist x mu < δc →
        ‖fderiv ℝ (fderiv ℝ (supportFunction Omega)) x - H‖ < ρ := by
      intro x hx
      have hentries := hδcball (Metric.mem_ball.mpr hx)
      have hsum_lt : ∑ i : Fin d, ∑ j : Fin d,
          |((fderiv ℝ (fderiv ℝ (supportFunction Omega)) x) (standardBasis i))
              (standardBasis j) -
            ((fderiv ℝ (fderiv ℝ (supportFunction Omega)) mu) (standardBasis i))
              (standardBasis j)| < ρ := by
        calc
          ∑ i : Fin d, ∑ j : Fin d,
              |((fderiv ℝ (fderiv ℝ (supportFunction Omega)) x) (standardBasis i))
                  (standardBasis j) -
                ((fderiv ℝ (fderiv ℝ (supportFunction Omega)) mu) (standardBasis i))
                  (standardBasis j)|
              ≤ ∑ i : Fin d, ∑ j : Fin d, η := by
            refine Finset.sum_le_sum ?_
            intro i _
            refine Finset.sum_le_sum ?_
            intro j _
            exact le_of_lt (hentries i j)
          _ = (d : ℝ) * ((d : ℝ) * η) := by
            simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]
          _ = (d : ℝ) ^ 2 * η := by ring
          _ < ((d : ℝ) ^ 2 + 1) * η := by
            nlinarith [sq_nonneg (d : ℝ), hηpos]
          _ = ρ := by
            dsimp [η, D]
            field_simp [hDpos.ne']
      calc
        ‖fderiv ℝ (fderiv ℝ (supportFunction Omega)) x - H‖
            ≤ ∑ i : Fin d, ∑ j : Fin d,
                |(fderiv ℝ (fderiv ℝ (supportFunction Omega)) x - H)
                  (standardBasis i) (standardBasis j)| := houter _
        _ = ∑ i : Fin d, ∑ j : Fin d,
              |((fderiv ℝ (fderiv ℝ (supportFunction Omega)) x) (standardBasis i))
                  (standardBasis j) -
                ((fderiv ℝ (fderiv ℝ (supportFunction Omega)) mu) (standardBasis i))
                  (standardBasis j)| := by
          simp [H, ContinuousLinearMap.sub_apply]
        _ < ρ := hsum_lt
    have hF_event : ∀ᶠ x : Vec d in 𝓝 mu,
        ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) x :=
      hf.eventually (by simp)
    obtain ⟨δf, hδfpos, hδf⟩ := Metric.mem_nhds_iff.mp hF_event
    let δ : ℝ := min δc δf
    have hδpos : 0 < δ := lt_min hδcpos hδfpos
    have hball_cont : ∀ x : Vec d, dist x mu < δ →
        ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) x := by
      intro x hx
      exact hδf (Metric.mem_ball.mpr (lt_of_lt_of_le hx (min_le_right _ _)))
    have hball_norm : ∀ x : Vec d, dist x mu < δ →
        ‖fderiv ℝ (fderiv ℝ (supportFunction Omega)) x - H‖ < ρ := by
      intro x hx
      exact hδc x (lt_of_lt_of_le hx (min_le_left _ _))
    have hMVT_DF : ∀ x : Vec d, dist x mu < δ →
        ‖fderiv ℝ (supportFunction Omega) x - L - H (x - mu)‖ ≤
          ρ * ‖x - mu‖ := by
      intro x hx
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le'
        (f := fderiv ℝ (supportFunction Omega))
        (C := ρ) (s := Metric.ball mu δ) (x := mu) (y := x) (φ := H)
        ?_ ?_ (convex_ball mu δ) ?_ ?_
      · simpa [L] using h
      · intro y hy
        have hyd : dist y mu < δ := Metric.mem_ball.mp hy
        have hcy := hball_cont y hyd
        have hcy1 : ContDiffAt ℝ (1 : WithTop ℕ∞)
            (fderiv ℝ (supportFunction Omega)) y :=
          hcy.fderiv_right (by norm_num)
        exact hcy1.differentiableAt (by norm_num)
      · intro y hy
        have hyd : dist y mu < δ := Metric.mem_ball.mp hy
        exact le_of_lt (hball_norm y hyd)
      · exact Metric.mem_ball.mpr (by simpa using hδpos)
      · exact Metric.mem_ball.mpr hx
    refine ⟨δ, hδpos, ?_⟩
    intro u hu
    let ψ : ℝ → ℝ := fun s =>
      supportFunction Omega (mu + s • u) - s * L u -
        ((1 / 2 : ℝ) * H u u) * s ^ 2
    have hxnorm_le_of_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖(mu + s • u) - mu‖ ≤ ‖u‖ := by
      intro s hs
      have hsabs : |s| ≤ 1 := by
        rw [abs_of_nonneg hs.1]
        exact hs.2
      calc
        ‖(mu + s • u) - mu‖ = ‖s • u‖ := by rw [add_sub_cancel_left]
        _ = ‖s‖ * ‖u‖ := norm_smul s u
        _ = |s| * ‖u‖ := by rw [Real.norm_eq_abs]
        _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hsabs (norm_nonneg u)
        _ = ‖u‖ := one_mul _
    have hxdist_of_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        dist (mu + s • u) mu < δ := by
      intro s hs
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hxnorm_le_of_mem s hs) hu
    have hψ_hasderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ψ
          ((fderiv ℝ (supportFunction Omega) (mu + s • u)) u - L u -
            s * H u u) s := by
      intro s hs
      let x : Vec d := mu + s • u
      have hxdist : dist x mu < δ := by simpa [x] using hxdist_of_mem s hs
      have hcx := hball_cont x hxdist
      have hFdiff : DifferentiableAt ℝ (supportFunction Omega) x :=
        hcx.differentiableAt (by norm_num)
      have hline : HasDerivAt (fun t : ℝ => mu + t • u) u s := by
        simpa using ((hasDerivAt_id s).smul_const u).const_add mu
      have hFline : HasDerivAt (fun t : ℝ => supportFunction Omega (mu + t • u))
          ((fderiv ℝ (supportFunction Omega) x) u) s := by
        have hFxA : HasFDerivAt (supportFunction Omega)
            (fderiv ℝ (supportFunction Omega) x) x := hFdiff.hasFDerivAt
        simpa [x, Function.comp_def] using hFxA.comp_hasDerivAt s hline
      have hlin : HasDerivAt (fun t : ℝ => t * L u) (L u) s := by
        simpa using (hasDerivAt_id s).mul_const (L u)
      have hquad : HasDerivAt
          (fun t : ℝ => ((1 / 2 : ℝ) * H u u) * t ^ 2) (s * H u u) s := by
        have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
          simpa using (hasDerivAt_id s).pow 2
        have h := hpow.const_mul ((1 / 2 : ℝ) * H u u)
        simpa [mul_assoc, mul_left_comm, mul_comm] using h
      dsimp [ψ]
      exact (hFline.sub hlin).sub hquad
    have hψ_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖deriv ψ s‖ ≤ ρ * ‖u‖ ^ 2 := by
      intro s hs
      let x : Vec d := mu + s • u
      have hxdist : dist x mu < δ := by simpa [x] using hxdist_of_mem s hs
      have hB := hMVT_DF x hxdist
      have hB_u : ‖(fderiv ℝ (supportFunction Omega) x - L - H (x - mu)) u‖ ≤
          ρ * ‖u‖ ^ 2 := by
        calc
          ‖(fderiv ℝ (supportFunction Omega) x - L - H (x - mu)) u‖
              ≤ ‖fderiv ℝ (supportFunction Omega) x - L - H (x - mu)‖ * ‖u‖ :=
            ContinuousLinearMap.le_opNorm _ u
          _ ≤ (ρ * ‖x - mu‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right hB (norm_nonneg u)
          _ ≤ (ρ * ‖u‖) * ‖u‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
            exact mul_le_mul_of_nonneg_left (by simpa [x] using hxnorm_le_of_mem s hs) hρ.le
          _ = ρ * ‖u‖ ^ 2 := by ring
      have hderiv := hψ_hasderiv s hs
      have hderiv_eq :
          (fderiv ℝ (supportFunction Omega) x) u - L u - s * H u u =
            (fderiv ℝ (supportFunction Omega) x - L - H (x - mu)) u := by
        dsimp [x]
        rw [show mu + s • u - mu = s • u by abel]
        simp [ContinuousLinearMap.sub_apply, map_smul,
          ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]
      calc
        ‖deriv ψ s‖ =
            ‖(fderiv ℝ (supportFunction Omega) x) u - L u - s * H u u‖ := by
          rw [hderiv.deriv]
        _ = ‖(fderiv ℝ (supportFunction Omega) x - L - H (x - mu)) u‖ := by
          rw [hderiv_eq]
        _ ≤ ρ * ‖u‖ ^ 2 := hB_u
    have hψ_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ ψ s := by
      intro s hs
      exact (hψ_hasderiv s hs).differentiableAt
    have hMVT_psi := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := ψ) (s := Set.Icc (0 : ℝ) 1) (x := (0 : ℝ)) (y := (1 : ℝ))
      (C := ρ * ‖u‖ ^ 2) hψ_diff hψ_bound (convex_Icc (0 : ℝ) 1)
      (by simp) (by simp)
    have hconv : ψ 1 - ψ 0 =
        supportFunction Omega (mu + u) - supportFunction Omega mu - L u -
          (1 / 2 : ℝ) * H u u := by
      dsimp [ψ]
      simp [one_smul, smul_eq_mul]
      ring
    have h := hMVT_psi
    rw [hconv] at h
    simpa [Real.norm_eq_abs] using h
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ρ : ℝ := ε / (2 * M ^ 2)
  have hM2pos : 0 < M ^ 2 := pow_pos hM 2
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρM_lt : ρ * M ^ 2 < ε := by
    have h1 : ρ * M ^ 2 = ε / 2 := by
      dsimp [ρ]
      field_simp [hM2pos.ne']
    rw [h1]
    linarith
  obtain ⟨δ, hδpos, hTaylorδ⟩ := hTaylor ρ hρ
  have hmul_tendsto : Tendsto
      (fun n : ℕ => ((Real.sqrt (n : ℝ))⁻¹) * M) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    simpa using hinv.mul_const M
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hmul_tendsto) δ hδpos
  refine ⟨max N₀ 1, ?_⟩
  intro n hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos_nat : 0 < n := lt_of_lt_of_le (by norm_num) hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos_nat
  let s : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hsqrt_nonneg : 0 ≤ s := by
    dsimp [s]
    positivity
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hdist0 := hN₀ n hn0
  have hsM_nonneg : 0 ≤ s * M := mul_nonneg hsqrt_nonneg hM.le
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hsM_nonneg] at hdist0
  have hns : (n : ℝ) * (s * s) = 1 := by
    have hs_sq : s * s = ((Real.sqrt (n : ℝ)) ^ 2)⁻¹ := by
      dsimp [s]
      rw [← inv_pow]
      ring
    rw [hs_sq, Real.sq_sqrt (le_of_lt hnpos), mul_inv_cancel₀ (ne_of_gt hnpos)]
  let Sn : Set ℝ := { y : ℝ | ∃ t : Vec d, t ∈ localBall M ∧
    y = |(n : ℝ) *
          (supportFunction Omega (localMean n mu t) -
            supportFunction Omega mu -
            eucDot (wstar mu) (s • t)) -
        (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)| }
  change dist (sSup Sn) 0 < ε
  have hbound_t : ∀ t : Vec d, t ∈ localBall M →
      |(n : ℝ) *
          (supportFunction Omega (localMean n mu t) -
            supportFunction Omega mu -
            eucDot (wstar mu) (s • t)) -
        (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)| ≤
      ρ * M ^ 2 := by
    intro t ht
    have htM : ‖t‖ ≤ M := le_trans (hnorm_le_eucNorm t) ht
    let u : Vec d := s • t
    have hu_le : ‖u‖ ≤ s * M := by
      dsimp [u]
      calc
        ‖s • t‖ = ‖s‖ * ‖t‖ := norm_smul s t
        _ = s * ‖t‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg hsqrt_nonneg]
        _ ≤ s * M := mul_le_mul_of_nonneg_left htM hsqrt_nonneg
    have hu_lt : ‖u‖ < δ := lt_of_le_of_lt hu_le hdist0
    have hres := hTaylorδ u hu_lt
    have hLu : L u = eucDot (wstar mu) u := hfirst u
    have hHuu_scale : (n : ℝ) * H u u = H t t := by
      have hHuu : H u u = (s * s) * H t t := by
        dsimp [u]
        simp [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hHuu]
      calc
        (n : ℝ) * ((s * s) * H t t) = ((n : ℝ) * (s * s)) * H t t := by
          ring
        _ = H t t := by rw [hns, one_mul]
    have hlocal : localMean n mu t = mu + u := rfl
    have hbody_eq :
        (n : ℝ) *
            (supportFunction Omega (localMean n mu t) -
              supportFunction Omega mu -
              eucDot (wstar mu) (s • t)) -
          (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)
        = (n : ℝ) *
            (supportFunction Omega (mu + u) - supportFunction Omega mu -
              L u - (1 / 2 : ℝ) * H u u) := by
      rw [hlocal, ← hLu]
      rw [← hHmatrix t, ← hHuu_scale]
      ring
    have hu_sq_le : ‖u‖ ^ 2 ≤ (s * M) ^ 2 := by
      have h1 : ‖u‖ * ‖u‖ ≤ (s * M) * (s * M) :=
        mul_le_mul hu_le hu_le (norm_nonneg u) hsM_nonneg
      nlinarith
    have hnu_sq_le : (n : ℝ) * ‖u‖ ^ 2 ≤ M ^ 2 := by
      calc
        (n : ℝ) * ‖u‖ ^ 2 ≤ (n : ℝ) * (s * M) ^ 2 :=
          mul_le_mul_of_nonneg_left hu_sq_le (le_of_lt hnpos)
        _ = (n : ℝ) * (s * s) * M ^ 2 := by ring
        _ = M ^ 2 := by rw [hns, one_mul]
    calc
      |(n : ℝ) *
          (supportFunction Omega (localMean n mu t) -
            supportFunction Omega mu -
            eucDot (wstar mu) (s • t)) -
        (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)|
          = |(n : ℝ) *
              (supportFunction Omega (mu + u) - supportFunction Omega mu -
                L u - (1 / 2 : ℝ) * H u u)| := by
            rw [hbody_eq]
      _ = (n : ℝ) * |supportFunction Omega (mu + u) -
              supportFunction Omega mu - L u - (1 / 2 : ℝ) * H u u| := by
            rw [abs_mul, abs_of_nonneg (le_of_lt hnpos)]
      _ ≤ (n : ℝ) * (ρ * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hres (le_of_lt hnpos)
      _ = ρ * ((n : ℝ) * ‖u‖ ^ 2) := by ring
      _ ≤ ρ * M ^ 2 := mul_le_mul_of_nonneg_left hnu_sq_le hρ.le
  have hzero_mem : (0 : Vec d) ∈ localBall M := by
    simp [localBall, eucNorm, eucDot, hM.le]
  have hSn_nonempty : Sn.Nonempty := by
    refine ⟨|(n : ℝ) *
        (supportFunction Omega (localMean n mu 0) -
          supportFunction Omega mu - eucDot (wstar mu) (s • 0)) -
      (1 / 2 : ℝ) * eucDot 0 ((hessian Omega mu).mulVec 0)|, ?_⟩
    refine ⟨0, hzero_mem, ?_⟩
    ring_nf
  have hSn_bdd : BddAbove Sn := by
    refine ⟨ρ * M ^ 2, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact hbound_t t ht
  have hSn_le : sSup Sn ≤ ρ * M ^ 2 := by
    refine csSup_le hSn_nonempty ?_
    rintro y ⟨t, ht, rfl⟩
    exact hbound_t t ht
  have hSn_nonneg : 0 ≤ sSup Sn := by
    have hmem : |(n : ℝ) *
        (supportFunction Omega (localMean n mu 0) -
          supportFunction Omega mu - eucDot (wstar mu) (s • 0)) -
      (1 / 2 : ℝ) * eucDot 0 ((hessian Omega mu).mulVec 0)| ∈ Sn := by
      refine ⟨0, hzero_mem, ?_⟩
      ring_nf
    have h0 : 0 ≤ |(n : ℝ) *
        (supportFunction Omega (localMean n mu 0) -
          supportFunction Omega mu - eucDot (wstar mu) (s • 0)) -
      (1 / 2 : ℝ) * eucDot 0 ((hessian Omega mu).mulVec 0)| := abs_nonneg _
    exact le_trans h0 (le_csSup hSn_bdd hmem)
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hSn_nonneg]
  exact lt_of_le_of_lt hSn_le hρM_lt
  /- @proof-region region.target-node.session.5dc5bad89bc1e19e end -/

end Statlib.Imported

