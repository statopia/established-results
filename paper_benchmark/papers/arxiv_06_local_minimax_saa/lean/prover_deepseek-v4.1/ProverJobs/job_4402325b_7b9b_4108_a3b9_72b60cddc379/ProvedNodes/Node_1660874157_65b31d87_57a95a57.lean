import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3523334333_f95d0dcf_0b823cb9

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
theorem uniform_local_remainder_65b31d87 : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (wstar : Vec d → Vec d)
    (hwstar_argmax : ∀ z : Vec d, wstar z ∈ Omega ∧
      ∀ w ∈ Omega, eucDot w z ≤ eucDot (wstar z) z)
    (mu : Vec d)
    (hf : ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) mu),
    ∀ M : ℝ, 0 < M → Tendsto
      (fun n : ℕ =>
        sSup { y : ℝ | ∃ t : Vec d, eucNorm t ≤ M ∧
          y = |(n : ℝ) *
                (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
                  supportFunction Omega mu -
                  eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
                (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)| })
      atTop (𝓝 0) := by
  /- @proof-region region.target-node.session.5a3c3027f1ee06cb begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero wstar hwstar_argmax mu hf M hM
  have hs := support_hessian_regularity_f95d0dcf d Omega hOmega_compact hOmega_convex
    hOmega_zero wstar hwstar_argmax
  have hgrad : ∀ h : Vec d,
      eucDot (wstar mu) h = (fderiv ℝ (supportFunction Omega) mu) h :=
    hs.1 mu (hf.differentiableAt (by norm_num))
  obtain ⟨r, hr, C_r, hC_r, U, hUopen, hballU, hC2U, hHbound⟩ := hs.2.2 mu hf
  let f : Vec d → ℝ := supportFunction Omega
  let L : Vec d →L[ℝ] ℝ := fderiv ℝ f mu
  let B : Vec d →L[ℝ] (Vec d →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ f) mu
  have hFdiff : ∀ z ∈ U, DifferentiableAt ℝ (fderiv ℝ f) z := by
    intro z hz
    have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (fderiv ℝ f) z :=
      (hC2U z hz).fderiv_right (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hD2cont : ContinuousAt (fun x : Vec d => fderiv ℝ (fderiv ℝ f) x) mu := by
    have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (fderiv ℝ f) mu :=
      hf.fderiv_right (by norm_num)
    have h0 : ContDiffAt ℝ (0 : WithTop ℕ∞)
        (fun x : Vec d => fderiv ℝ (fderiv ℝ f) x) mu :=
      h1.fderiv_right (by norm_num)
    exact h0.continuousAt
  have hnorm_le_euc : ∀ x : Vec d, ‖x‖ ≤ (d : ℝ) * eucNorm x := by
    intro x
    have hcoord : ∀ i : Fin d, |x i| ≤ eucNorm x := by
      intro i
      have hsingle : x i * x i ≤ eucDot x x := by
        unfold eucDot
        exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
      have hsqrt := Real.sqrt_le_sqrt hsingle
      rw [← Real.sqrt_sq_eq_abs (x i)]
      simpa [eucNorm, sq] using hsqrt
    calc
      ‖x‖ ≤ ∑ i : Fin d, |x i| :=
        Statlib.StatFoundation.RandomVariable.Gaussian.pi_norm_le_sum_abs d x
      _ ≤ ∑ i : Fin d, eucNorm x := Finset.sum_le_sum (fun i _ => hcoord i)
      _ = (d : ℝ) * eucNorm x := by simp
  have heuc_smul : ∀ (c : ℝ) (x : Vec d), eucNorm (c • x) = |c| * eucNorm x := by
    intro c x
    unfold eucNorm eucDot
    have hsum : ∑ i : Fin d, (c • x) i * (c • x) i = c ^ 2 * ∑ i : Fin d, x i * x i := by
      simp [sq, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    rw [hsum]
    have hx : 0 ≤ ∑ i : Fin d, x i * x i :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have hbasis : ∀ v : Vec d, v = ∑ i : Fin d, v i • standardBasis i := by
    intro v
    funext j
    simp [standardBasis]
  have hCLM_eval : ∀ (A : Vec d →L[ℝ] ℝ) (x : Vec d),
      A x = ∑ i : Fin d, x i * A (standardBasis i) := by
    intro A x
    calc
      A x = A (∑ i : Fin d, x i • standardBasis i) := congrArg A (hbasis x)
      _ = ∑ i : Fin d, A (x i • standardBasis i) := by rw [map_sum]
      _ = ∑ i : Fin d, x i * A (standardBasis i) := by simp
  have hB_apply : ∀ v : Vec d,
      B v = ∑ i : Fin d, v i • B (standardBasis i) := by
    intro v
    calc
      B v = B (∑ i : Fin d, v i • standardBasis i) := congrArg B (hbasis v)
      _ = ∑ i : Fin d, B (v i • standardBasis i) := by rw [map_sum]
      _ = ∑ i : Fin d, v i • B (standardBasis i) := by simp
  have hB_eval : ∀ v w : Vec d,
      (B v) w =
        ∑ i : Fin d, ∑ j : Fin d,
          v i * w j * (B (standardBasis i) (standardBasis j)) := by
    intro v w
    calc
      (B v) w = ∑ j : Fin d, w j * (B v) (standardBasis j) :=
        hCLM_eval (B v) w
      _ = ∑ j : Fin d, w j *
            (∑ i : Fin d, v i * (B (standardBasis i)) (standardBasis j)) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        congr 1
        calc
          (B v) (standardBasis j) =
              (∑ i : Fin d, v i • B (standardBasis i)) (standardBasis j) :=
            congrArg (fun A : Vec d →L[ℝ] ℝ => A (standardBasis j)) (hB_apply v)
          _ = ∑ i : Fin d, v i * (B (standardBasis i)) (standardBasis j) := by
            simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply,
              ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
      _ = ∑ j : Fin d, ∑ i : Fin d,
            w j * (v i * (B (standardBasis i)) (standardBasis j)) := by
        simp [Finset.mul_sum]
      _ = ∑ i : Fin d, ∑ j : Fin d,
            v i * w j * (B (standardBasis i) (standardBasis j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro i _
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
  have hBt : ∀ t : Vec d,
      (B t) t = eucDot t ((hessian Omega mu).mulVec t) := by
    intro t
    calc
      (B t) t = ∑ i : Fin d, ∑ j : Fin d,
          t i * t j * (B (standardBasis i) (standardBasis j)) := hB_eval t t
      _ = eucDot t ((hessian Omega mu).mulVec t) := by
        simp [eucDot, hessian, B, f, Matrix.mulVec, dotProduct, Finset.mul_sum,
          mul_assoc, mul_comm, mul_left_comm]
  have hTaylor : ∀ (h : Vec d) (δ : ℝ), 0 ≤ δ →
      (∀ z : Vec d, z ∈ segment ℝ mu (mu + h) →
        ContDiffAt ℝ (2 : WithTop ℕ∞) f z) →
      (∀ z : Vec d, z ∈ segment ℝ mu (mu + h) →
        ‖fderiv ℝ (fderiv ℝ f) z - B‖ ≤ δ) →
      |f (mu + h) - f mu - L h - (1 / 2 : ℝ) * (B h) h| ≤
        δ * ‖h‖ ^ 2 := by
    intro h δ hδ htwo hBclose
    let S : Set (Vec d) := segment ℝ mu (mu + h)
    have hSconv : Convex ℝ S := convex_segment _ _
    have hmuS : mu ∈ S := left_mem_segment ℝ _ _
    have hseg_image : S = (fun s : ℝ => mu + s • h) '' Set.Icc (0 : ℝ) 1 := by
      simpa [S] using (segment_eq_image' ℝ mu (mu + h))
    have hFdiffS : ∀ z ∈ S, DifferentiableAt ℝ (fderiv ℝ f) z := by
      intro z hz
      have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (fderiv ℝ f) z :=
        (htwo z hz).fderiv_right (by norm_num)
      exact h1.differentiableAt (by norm_num)
    let g : ℝ → ℝ := fun s =>
      f (mu + s • h) - f mu - s * L h -
        s ^ 2 * ((1 / 2 : ℝ) * (B h) h)
    have hgderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g
          ((fderiv ℝ f (mu + s • h)) h - L h - s * (B h) h) s := by
      intro s hs
      have hzseg : mu + s • h ∈ S := by
        rw [hseg_image]
        exact ⟨s, hs, rfl⟩
      have hf2 : ContDiffAt ℝ (2 : WithTop ℕ∞) f (mu + s • h) := htwo _ hzseg
      have hzderiv : HasDerivAt (fun s : ℝ => mu + s • h) h s := by
        simpa using ((hasDerivAt_id s).smul_const h).const_add mu
      have hcomp : HasDerivAt (fun s : ℝ => f (mu + s • h))
          ((fderiv ℝ f (mu + s • h)) h) s := by
        have hfd := (hf2.differentiableAt (by norm_num)).hasFDerivAt
        simpa [Function.comp_def] using hfd.comp_hasDerivAt s hzderiv
      have hconst : HasDerivAt (fun _ : ℝ => f mu) 0 s := by
        simpa using hasDerivAt_const s (f mu)
      have hlin : HasDerivAt (fun s : ℝ => s * L h) (L h) s := by
        simpa using (hasDerivAt_id s).mul_const (L h)
      have hquad : HasDerivAt
          (fun s : ℝ => s ^ 2 * ((1 / 2 : ℝ) * (B h) h))
          (s * (B h) h) s := by
        have hp := (hasDerivAt_id s).pow 2
        have hp2 := hp.mul_const ((1 / 2 : ℝ) * (B h) h)
        convert hp2 using 1
        simp only [id]
        ring
      have hsub := ((hcomp.sub hconst).sub hlin).sub hquad
      convert hsub using 1
      ring
    have hgdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ g s := by
      intro s hs
      exact (hgderiv s hs).differentiableAt
    have hg_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖deriv g s‖ ≤ δ * ‖h‖ ^ 2 := by
      intro s hs
      have hzseg : mu + s • h ∈ S := by
        rw [hseg_image]
        exact ⟨s, hs, rfl⟩
      have hE : ‖fderiv ℝ f (mu + s • h) - L - B ((mu + s • h) - mu)‖ ≤
          δ * ‖(mu + s • h) - mu‖ := by
        have h := Convex.norm_image_sub_le_of_norm_fderiv_le'
          (f := fderiv ℝ f) (C := δ) (s := S) (x := mu) (y := mu + s • h)
          (φ := B) hFdiffS hBclose hSconv hmuS hzseg
        simpa [L, B] using h
      have hzm : (mu + s • h) - mu = s • h := by abel
      have hsle : s ≤ 1 := hs.2
      have hs0 : 0 ≤ s := hs.1
      have hnorm_s : ‖s • h‖ ≤ ‖h‖ := by
        rw [norm_smul]
        have : ‖s‖ = s := by rw [Real.norm_eq_abs, abs_of_nonneg hs0]
        rw [this]
        exact mul_le_of_le_one_left (norm_nonneg h) hsle
      have hE' : ‖fderiv ℝ f (mu + s • h) - L - B (s • h)‖ ≤
          δ * ‖s • h‖ := by
        simpa [hzm] using hE
      have hEapp : ‖(fderiv ℝ f (mu + s • h) - L - B (s • h)) h‖ ≤
          δ * ‖h‖ ^ 2 := by
        calc
          ‖(fderiv ℝ f (mu + s • h) - L - B (s • h)) h‖
              ≤ ‖fderiv ℝ f (mu + s • h) - L - B (s • h)‖ * ‖h‖ :=
                ContinuousLinearMap.le_opNorm _ h
          _ ≤ (δ * ‖s • h‖) * ‖h‖ :=
                mul_le_mul_of_nonneg_right hE' (norm_nonneg h)
          _ ≤ (δ * ‖h‖) * ‖h‖ := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hnorm_s hδ) (norm_nonneg h)
          _ = δ * ‖h‖ ^ 2 := by ring
      rw [(hgderiv s hs).deriv]
      have hrew : (fderiv ℝ f (mu + s • h)) h - L h - s * (B h) h =
          (fderiv ℝ f (mu + s • h) - L - B (s • h)) h := by
        simp [map_smul, ContinuousLinearMap.sub_apply]
      rw [hrew]
      exact hEapp
    have hMVT := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := g) (s := Set.Icc (0 : ℝ) 1) (x := 0) (y := 1)
      (C := δ * ‖h‖ ^ 2) hgdiff hg_bound (convex_Icc (0 : ℝ) 1)
      (by simp) (by simp)
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g 1 = f (mu + h) - f mu - L h - (1 / 2 : ℝ) * (B h) h := by
      simp [g]
    simpa [hg0, hg1] using hMVT
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := (d : ℝ) * M
  have hK_nonneg : 0 ≤ K := by
    exact mul_nonneg (Nat.cast_nonneg d) hM.le
  let δ : ℝ := ε / (2 * (K ^ 2 + 1))
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hK2_lt : K ^ 2 < K ^ 2 + 1 := by linarith
  have hU_lt : δ * K ^ 2 < ε := by
    have h1 : δ * K ^ 2 < δ * (K ^ 2 + 1) :=
      mul_lt_mul_of_pos_left hK2_lt hδpos
    have h2 : δ * (K ^ 2 + 1) = ε / 2 := by
      dsimp [δ]
      field_simp
    linarith
  have hρ_event : ∀ᶠ x : Vec d in 𝓝 mu,
      dist (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ f) mu) < δ :=
    (Metric.continuousAt_iff'.mp hD2cont) δ hδpos
  have hρ_exists : ∃ ρ : ℝ, 0 < ρ ∧ ∀ ⦃x : Vec d⦄,
      ‖x - mu‖ < ρ → dist (fderiv ℝ (fderiv ℝ f) x)
        (fderiv ℝ (fderiv ℝ f) mu) < δ := by
    have hmem : { x : Vec d |
        dist (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ f) mu) < δ } ∈
        𝓝 mu := hρ_event
    have hpi : { x : Vec d |
        dist (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ f) mu) < δ } ∈
        Filter.pi (fun i : Fin d => 𝓝 (mu i)) := by
      simpa [nhds_pi] using hmem
    rcases Filter.mem_pi.mp hpi with ⟨I, hIfin, tcoord, htcoord, hboxsub⟩
    have hcoord : ∀ i : Fin d,
        ∃ e : ℝ, 0 < e ∧ Metric.ball (mu i) e ⊆ tcoord i := by
      intro i
      exact Metric.mem_nhds_iff.mp (htcoord i)
    choose e hepos hesub using hcoord
    let S : ℝ := ∑ i : Fin d, (1 / e i)
    have hS_nonneg : 0 ≤ S := by
      dsimp [S]
      exact Finset.sum_nonneg (fun i _ => div_nonneg zero_le_one (hepos i).le)
    let ρ0 : ℝ := 1 / (1 + S)
    have hρ0pos : 0 < ρ0 := by
      dsimp [ρ0]
      positivity
    have hρ0_lt_e : ∀ i : Fin d, ρ0 < e i := by
      intro i
      have hterm : 1 / e i ≤ S := by
        dsimp [S]
        exact Finset.single_le_sum
          (fun j _ => div_nonneg zero_le_one (hepos j).le) (Finset.mem_univ i)
      have hinvpos : 0 < 1 / e i := div_pos zero_lt_one (hepos i)
      have hden : 1 / e i < 1 + S := by linarith
      have hdenpos : 0 < 1 + S := by linarith
      have h1 := (div_lt_iff₀ (hepos i)).mp hden
      dsimp [ρ0]
      rw [div_lt_iff₀ hdenpos]
      simpa [mul_comm] using h1
    refine ⟨ρ0, hρ0pos, ?_⟩
    intro x hx
    have hxbox : x ∈ I.pi tcoord := by
      intro i hi
      have hcoord_le : ‖(x - mu) i‖ ≤ ‖x - mu‖ :=
        norm_le_pi_norm (x - mu) i
      have hcoord_le' : |x i - mu i| ≤ ‖x - mu‖ := by
        simpa [Real.norm_eq_abs] using hcoord_le
      have hlt_e : |x i - mu i| < e i := by
        exact lt_of_le_of_lt hcoord_le' (lt_trans hx (hρ0_lt_e i))
      apply hesub i
      simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hlt_e
    exact hboxsub hxbox
  obtain ⟨ρ, hρpos, hρ⟩ := hρ_exists
  let c0 : ℝ := min (r / M) (ρ / (2 * (K + 1)))
  have hc0pos : 0 < c0 := by
    apply lt_min
    · exact div_pos hr hM
    · have hK1 : 0 < K + 1 := by linarith
      positivity
  have haT : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp haT c0 hc0pos
  refine ⟨max N0 1, ?_⟩
  intro n hn
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnposNat : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnposNat
  have hnnonneg : 0 ≤ (n : ℝ) := hnpos.le
  let a : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    positivity
  have ha_lt_c0 : a < c0 := by
    have hdist := hN0 n hnN0
    simpa [a, Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg (n : ℝ))] using hdist
  have ha_lt_c1 : a < r / M := lt_of_lt_of_le ha_lt_c0 (min_le_left _ _)
  have ha_lt_c2 : a < ρ / (2 * (K + 1)) :=
    lt_of_lt_of_le ha_lt_c0 (min_le_right _ _)
  have haM_lt_r : a * M < r := by
    have h := mul_lt_mul_of_pos_right ha_lt_c1 hM
    rwa [div_mul_cancel₀ r hM.ne'] at h
  have haK_lt_ρ : a * K < ρ := by
    have hden : 0 < 2 * (K + 1) := by linarith
    have h1 : a * K ≤ (ρ / (2 * (K + 1))) * K :=
      mul_le_mul_of_nonneg_right ha_lt_c2.le hK_nonneg
    have h2 : (ρ / (2 * (K + 1))) * K ≤
        (ρ / (2 * (K + 1))) * (K + 1) := by
      apply mul_le_mul_of_nonneg_left
      · linarith
      · positivity
    have h3 : (ρ / (2 * (K + 1))) * (K + 1) = ρ / 2 := by
      field_simp
    linarith
  have hset_upper :
      ∀ y ∈ { y : ℝ | ∃ t : Vec d, eucNorm t ≤ M ∧
        y = |(n : ℝ) *
              (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
                supportFunction Omega mu -
                eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
              (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)| },
      y ≤ δ * K ^ 2 := by
    intro y hy
    rcases hy with ⟨t, ht, rfl⟩
    let v : Vec d := a • t
    let z0 : ℝ := f (mu + v) - f mu - L v - (1 / 2 : ℝ) * (B v) v
    have hv_euc : eucNorm v ≤ a * M := by
      dsimp [v]
      rw [heuc_smul, abs_of_nonneg ha_nonneg]
      exact mul_le_mul_of_nonneg_left ht ha_nonneg
    have hv_euc_lt_r : eucNorm v < r := lt_of_le_of_lt hv_euc haM_lt_r
    have hv_norm_le : ‖v‖ ≤ a * K := by
      have ht_norm : ‖t‖ ≤ K := by
        calc
          ‖t‖ ≤ (d : ℝ) * eucNorm t := hnorm_le_euc t
          _ ≤ (d : ℝ) * M := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d)
          _ = K := rfl
      dsimp [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha_nonneg]
      exact mul_le_mul_of_nonneg_left ht_norm ha_nonneg
    have hv_norm_lt_ρ : ‖v‖ < ρ := lt_of_le_of_lt hv_norm_le haK_lt_ρ
    have hseg_image : segment ℝ mu (mu + v) =
        (fun s : ℝ => mu + s • v) '' Set.Icc (0 : ℝ) 1 := by
      simpa using (segment_eq_image' ℝ mu (mu + v))
    have htwo : ∀ z : Vec d, z ∈ segment ℝ mu (mu + v) →
        ContDiffAt ℝ (2 : WithTop ℕ∞) f z := by
      intro z hz
      rw [hseg_image] at hz
      rcases hz with ⟨s, hs, rfl⟩
      have hzU : mu + s • v ∈ U := by
        apply hballU
        have hsub : mu + s • v - mu = s • v := by abel
        rw [hsub]
        calc
          eucNorm (s • v) = |s| * eucNorm v := heuc_smul s v
          _ = s * eucNorm v := by rw [abs_of_nonneg hs.1]
          _ ≤ 1 * eucNorm v :=
            mul_le_mul_of_nonneg_right hs.2
              (show 0 ≤ eucNorm v by unfold eucNorm; exact Real.sqrt_nonneg _)
          _ = eucNorm v := one_mul _
          _ ≤ r := hv_euc_lt_r.le
      exact hC2U _ hzU
    have hBclose : ∀ z : Vec d, z ∈ segment ℝ mu (mu + v) →
        ‖fderiv ℝ (fderiv ℝ f) z - B‖ ≤ δ := by
      intro z hz
      rw [hseg_image] at hz
      rcases hz with ⟨s, hs, rfl⟩
      have hzmu_eq : (mu + s • v) - mu = s • v := by abel
      have hs_norm_le : ‖s • v‖ ≤ ‖v‖ := by
        rw [norm_smul]
        have : ‖s‖ = s := by rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
        rw [this]
        exact mul_le_of_le_one_left (norm_nonneg v) hs.2
      have hdistlt : ‖(mu + s • v) - mu‖ < ρ := by
        rw [hzmu_eq]
        exact lt_of_le_of_lt hs_norm_le hv_norm_lt_ρ
      have hcont := hρ hdistlt
      simpa [dist_eq_norm, B] using hcont.le
    have hrem := hTaylor v δ hδpos.le htwo hBclose
    have hgrad_v : eucDot (wstar mu) v = L v := by
      simpa [L, f] using hgrad v
    have hBt_v : eucDot t ((hessian Omega mu).mulVec t) = (B t) t :=
      (hBt t).symm
    have hB_vv : (B v) v = a ^ 2 * (B t) t := by
      dsimp [v]
      simp [map_smul, smul_eq_mul, pow_two, mul_assoc, mul_comm, mul_left_comm]
    have hna2 : (n : ℝ) * a ^ 2 = 1 := by
      dsimp [a]
      rw [inv_pow, Real.sq_sqrt hnpos.le]
      exact mul_inv_cancel₀ hnpos.ne'
    have hscal_eq : (n : ℝ) * z0 =
        (n : ℝ) * (f (mu + v) - f mu - L v) -
          (1 / 2 : ℝ) * (B t) t := by
      dsimp [z0]
      rw [hB_vv]
      calc
        (n : ℝ) * (f (mu + v) - f mu - L v -
            (1 / 2 : ℝ) * (a ^ 2 * (B t) t))
            = (n : ℝ) * (f (mu + v) - f mu - L v) -
                (n : ℝ) * ((1 / 2 : ℝ) * (a ^ 2 * (B t) t)) := by ring
        _ = (n : ℝ) * (f (mu + v) - f mu - L v) -
                (n : ℝ) * a ^ 2 * ((1 / 2 : ℝ) * (B t) t) := by ring
        _ = (n : ℝ) * (f (mu + v) - f mu - L v) -
                (1 / 2 : ℝ) * (B t) t := by
          rw [hna2]
          ring
    have horig_eq :
        |(n : ℝ) *
              (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
                supportFunction Omega mu -
                eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
              (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)|
          = |(n : ℝ) * z0| := by
      change |(n : ℝ) * (f (mu + v) - f mu - eucDot (wstar mu) v) -
          (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)|
        = |(n : ℝ) * z0|
      rw [hgrad_v, hBt_v]
      exact congrArg abs hscal_eq.symm
    have hnorm_v : ‖v‖ = a * ‖t‖ := by
      dsimp [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha_nonneg]
    have hnv_sq : (n : ℝ) * ‖v‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [hnorm_v]
      calc
        (n : ℝ) * (a * ‖t‖) ^ 2 = ((n : ℝ) * a ^ 2) * ‖t‖ ^ 2 := by ring
        _ = ‖t‖ ^ 2 := by rw [hna2]; ring
    have hnorm_t_le_K : ‖t‖ ≤ K := by
      calc
        ‖t‖ ≤ (d : ℝ) * eucNorm t := hnorm_le_euc t
        _ ≤ (d : ℝ) * M := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d)
        _ = K := rfl
    have h_t_sq : ‖t‖ ^ 2 ≤ K ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg t) hnorm_t_le_K 2
    have hscaled_le : |(n : ℝ) * z0| ≤ δ * K ^ 2 := by
      rw [abs_mul, abs_of_nonneg hnnonneg]
      calc
        (n : ℝ) * |z0| ≤ (n : ℝ) * (δ * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrem hnnonneg
        _ = δ * ((n : ℝ) * ‖v‖ ^ 2) := by ring
        _ = δ * ‖t‖ ^ 2 := by rw [hnv_sq]
        _ ≤ δ * K ^ 2 := mul_le_mul_of_nonneg_left h_t_sq hδpos.le
    rw [horig_eq]
    exact hscaled_le
  have h0mem : (0 : ℝ) ∈ { y : ℝ | ∃ t : Vec d, eucNorm t ≤ M ∧
        y = |(n : ℝ) *
              (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
                supportFunction Omega mu -
                eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
              (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)| } := by
    refine ⟨0, ?_, ?_⟩
    · have h0 : (0 : ℝ) ≤ M := hM.le
      simpa [eucNorm, eucDot] using h0
    · simp [eucDot]
  have hset_nonempty :
      ({ y : ℝ | ∃ t : Vec d, eucNorm t ≤ M ∧
        y = |(n : ℝ) *
              (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
                supportFunction Omega mu -
                eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
              (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)| } : Set ℝ).Nonempty :=
    ⟨0, h0mem⟩
  have hset_bdd : BddAbove { y : ℝ | ∃ t : Vec d, eucNorm t ≤ M ∧
        y = |(n : ℝ) *
              (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
                supportFunction Omega mu -
                eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
              (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)| } :=
    ⟨δ * K ^ 2, hset_upper⟩
  have hsup_le :
      sSup { y : ℝ | ∃ t : Vec d, eucNorm t ≤ M ∧
        y = |(n : ℝ) *
              (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
                supportFunction Omega mu -
                eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
              (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)| } ≤
      δ * K ^ 2 :=
    csSup_le hset_nonempty hset_upper
  have hsup_nonneg :
      0 ≤ sSup { y : ℝ | ∃ t : Vec d, eucNorm t ≤ M ∧
        y = |(n : ℝ) *
              (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
                supportFunction Omega mu -
                eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
              (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)| } :=
    le_csSup hset_bdd h0mem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  exact lt_of_le_of_lt hsup_le hU_lt
  /- @proof-region region.target-node.session.5a3c3027f1ee06cb end -/

end Statlib.Imported

