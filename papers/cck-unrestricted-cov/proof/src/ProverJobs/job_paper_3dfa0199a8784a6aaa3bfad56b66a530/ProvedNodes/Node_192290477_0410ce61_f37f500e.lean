import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_187443440_f8e9f8d4_f2b93810

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem finite_mask_replacement_calculus_0410ce61 : ∀ {S : Type*} [MeasurableSpace S] (mu : Measure S) [IsProbabilityMeasure mu]
    (n m : ℕ) (eta : Fin n → S → Fin m → ℝ) (delta : ℝ)
    (hdelta : 0 ≤ delta) (hmeas : ∀ i : Fin n, Measurable (eta i))
    (hindep : iIndepFun eta mu)
    (hcenter : ∀ i : Fin n, (∫ omega : S, eta i omega ∂mu) = 0)
    (hbound : ∀ i : Fin n, ∀ᵐ omega ∂mu, ‖eta i omega‖ ≤ delta)
    (d : Fin m → ℝ) (B : ℝ) (hB : 0 < B)
    (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hsupport : nu (Set.Icc (0 : ℝ) B)ᶜ = 0)
    (t : ℝ) (htpos : 0 < t) (htlt : t < (1 : ℝ) / 2),
    let E : Type := Fin m → ℝ
    let Mat : Type := Matrix (Fin m) (Fin m) ℝ
    let Ci : Fin n → Mat := fun i j k =>
      ∫ omega : S, eta i omega j * eta i omega k ∂mu
    let C : Mat := ∑ i : Fin n, Ci i
    let a : ℝ → ℝ := fun s => 1 + s
    let rho : ℝ → ℝ := fun s => (1 - s) / (a s) ^ (2 : ℕ)
    let M : ℝ → Finset (Fin n) → S → E := fun s J omega =>
      a s • (∑ i ∈ J, eta i omega)
    let X : ℝ → Finset (Fin n) → S → ℝ → E := fun s J omega z =>
      M s J omega - d - z • (fun _ : Fin m => (1 : ℝ))
    let L : ℝ → (E → E → ℝ) → ℝ := fun s f =>
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ i : Fin n, if i ∈ J then rho s else 1 - rho s) *
          (∫ pair : S × ℝ, f (M s J pair.1) (X s J pair.1 pair.2) ∂(mu.prod nu))
    let dot : E → E → ℝ := fun v u => ∑ j : Fin m, v j * u j
    let quad : Mat → E → ℝ := fun T v => dot v (T.mulVec v)
    let basisVec : Fin m → E := fun j => Pi.single j (1 : ℝ)
    (∀ (w : ℝ → E → ℝ) (Q : E → Mat),
      (∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
        ContDiffOn ℝ 1 (fun p : ℝ × E => w p.1 p.2) {p : ℝ × E | p.1 ∈ U}) →
      ContDiff ℝ 2 (w t) → Continuous Q →
      let H : E → Mat := fun x j k =>
        fderiv ℝ (fderiv ℝ (w t)) x (basisVec j) (basisVec k)
      let A : E → ℝ := fun x => deriv (fun s : ℝ => w s x) t
      let F : ℝ → ℝ := fun s => L s (fun _ x => w s x)
      (∀ x x' v : E, ‖x' - x‖ ≤ 4 * delta →
        |quad (H x' - H x) v| ≤ 144 * delta * quad (Q x) v) →
      ∃ fprime : ℝ, HasDerivAt F fprime t ∧
        |fprime - L t (fun _ x => A x - Matrix.trace (C * H x) / 2)| ≤
          576 * delta * L t (fun _ x => Matrix.trace (C * Q x))) ∧
    (∀ (V : E → E) (D : E → Mat), ContDiff ℝ 1 V → Continuous D →
      (∀ x x' v : E, ‖x' - x‖ ≤ 4 * delta →
        dot v (fderiv ℝ V x' v) ≤ quad (D x) v) →
      L t (fun y x => dot y (V x)) ≤
        (1 - t) * L t (fun _ x => Matrix.trace (C * D x))) := by
  /- @proof-region region.target-node.session.f60bf68af9ebe42a begin -/
  classical
  intro S instS mu instMu n m eta delta hdelta hmeas hindep hcenter hbound
  intro d B hB nu instNu hsupport t htpos htlt E Mat Ci C a rho M X L dot quad basisVec
  have ha : 0 < a t := by dsimp [a]; linarith
  have ha_le : a t ≤ 2 := by dsimp [a]; linarith
  have hr : 0 ≤ rho t := by
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hr_le : rho t ≤ 1 := by
    change (1 - t) / (a t)^2 ≤ 1
    rw [div_le_iff₀ (pow_pos ha 2)]
    dsimp [a]
    nlinarith [sq_nonneg t]
  have hcal : rho t * (a t)^2 = 1 - t := by
    exact div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')
  let masks : Finset (Finset (Fin n)) := Finset.univ.powerset
  let rest (i : Fin n) : Finset (Finset (Fin n)) := (Finset.univ.erase i).powerset
  let weight (s : ℝ) (J : Finset (Fin n)) (i : Fin n) : ℝ :=
    if i ∈ J then rho s else 1 - rho s
  let W (s : ℝ) (J : Finset (Fin n)) := ∏ i : Fin n, weight s J i
  let P (s : ℝ) (i : Fin n) (J : Finset (Fin n)) :=
    ∏ j ∈ Finset.univ.erase i, weight s J j
  have hW (s : ℝ) (J : Finset (Fin n)) (i : Fin n) :
      W s J = P s i J * weight s J i :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  have hP (s : ℝ) (i : Fin n) (J : Finset (Fin n)) :
      P s i (insert i J) = P s i J := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [weight, hji]
  have hnot (i : Fin n) (J : Finset (Fin n)) (hj : J ∈ rest i) : i ∉ J :=
    fun h => Finset.notMem_erase i Finset.univ (Finset.mem_powerset.mp hj h)
  have hsplit (i : Fin n) (f : Finset (Fin n) → ℝ) :
      ∑ J ∈ masks, f J = ∑ J ∈ rest i, (f J + f (insert i J)) := by
    rw [Finset.sum_add_distrib]
    have hi : insert i (Finset.univ.erase i) = Finset.univ :=
      Finset.insert_erase (Finset.mem_univ i)
    simpa only [hi, masks, rest] using
      (Finset.sum_powerset_insert (Finset.notMem_erase i Finset.univ) f)
  have hsplitW (i : Fin n) (f : Finset (Fin n) → ℝ) :
      ∑ J ∈ masks, W t J * f J =
        ∑ J ∈ rest i, P t i J * ((1 - rho t) * f J + rho t * f (insert i J)) := by
    rw [hsplit i]
    apply Finset.sum_congr rfl
    intro J hJ
    rw [hW t J i, hW t (insert i J) i, hP]
    simp only [weight, if_neg (hnot i J hJ), Finset.mem_insert_self, if_true]
    ring
  have hnonneg (i : Fin n) (J : Finset (Fin n)) : 0 ≤ P t i J := by
    apply Finset.prod_nonneg
    intro j _
    by_cases hj : j ∈ J
    · simpa [weight, hj] using hr
    · simpa [weight, hj] using sub_nonneg.mpr hr_le
  let UJ (J : Finset (Fin n)) (ω : S) : E := ∑ i ∈ J, eta i ω
  have hXinsert (i : Fin n) (J : Finset (Fin n)) (hi : i ∉ J) (p : S × ℝ) :
      X t (insert i J) p.1 p.2 = X t J p.1 p.2 + a t • eta i p.1 := by
    change a t • (∑ k ∈ insert i J, eta k p.1) - d - p.2 • _ =
      (a t • (∑ k ∈ J, eta k p.1) - d - p.2 • _) + a t • eta i p.1
    rw [Finset.sum_insert hi, smul_add]
    abel
  let mp := mu.prod nu
  have hcopy (i : Fin n) (J : Finset (Fin n)) (hi : i ∉ J)
      (g : E × E → ℝ) (hg : Continuous g) :
      let orig : S × ℝ → ℝ := fun p => g (X t J p.1 p.2, eta i p.1)
      let cp : S × ℝ → ℝ := fun p => ∫ ω : S, g (X t J p.1 p.2, eta i ω) ∂mu
      (∫ p, orig p ∂mp) = (∫ p, cp p ∂mp) ∧
        Integrable orig mp ∧ Integrable cp mp :=
    integral_independent_mask_copy_f8e9f8d4 mu eta delta hdelta hmeas hindep hbound
      nu B hB hsupport J i hi (a t) d g hg
  have hUJmeas (J : Finset (Fin n)) : Measurable (UJ J) :=
    J.measurable_sum (fun i _ => hmeas i)
  have hUJb (J : Finset (Fin n)) : ∀ᵐ ω ∂mu, ‖UJ J ω‖ ≤ (J.card : ℝ) * delta := by
    have hall : ∀ᵐ ω ∂mu, ∀ i : Fin n, ‖eta i ω‖ ≤ delta := by
      exact ae_all_iff.mpr hbound
    filter_upwards [hall] with ω hω
    exact (norm_sum_le J (fun i => eta i ω)).trans (by
      simpa using Finset.sum_le_sum (s := J) (fun i _ => hω i))
  have hz : ∀ᵐ z ∂nu, z ∈ Set.Icc (0 : ℝ) B := ae_iff.mpr hsupport
  have hpb (J : Finset (Fin n)) :
      ∀ᵐ p : S × ℝ ∂mp, (UJ J p.1, p.2) ∈
        (Metric.closedBall (0 : E) ((J.card : ℝ) * delta)) ×ˢ Set.Icc 0 B := by
    have h₁ : ∀ᵐ p : S × ℝ ∂mp, ‖UJ J p.1‖ ≤ (J.card : ℝ) * delta :=
      Measure.quasiMeasurePreserving_fst.ae (hUJb J)
    have h₂ : ∀ᵐ p : S × ℝ ∂mp, p.2 ∈ Set.Icc (0 : ℝ) B :=
      Measure.quasiMeasurePreserving_snd.ae hz
    filter_upwards [h₁, h₂] with p hp hp'
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hp, hp'⟩
  have hInt (J : Finset (Fin n)) {g : E × ℝ → ℝ} (hg : Continuous g) :
      Integrable (fun p : S × ℝ => g (UJ J p.1, p.2)) mp := by
    obtain ⟨c, hc⟩ := ((ProperSpace.isCompact_closedBall (0 : E) ((J.card : ℝ) * delta)).prod
      (isCompact_Icc (α := ℝ) (a := 0) (b := B))).exists_bound_of_continuousOn hg.continuousOn
    apply Integrable.of_bound
      (hg.measurable.comp (((hUJmeas J).comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable c
    filter_upwards [hpb J] with p hp using hc _ hp
  have hIntEta (i : Fin n) {g : E → ℝ} (hg : Continuous g) :
      Integrable (fun ω => g (eta i ω)) mu := by
    obtain ⟨c, hc⟩ := (ProperSpace.isCompact_closedBall (0 : E) delta).exists_bound_of_continuousOn hg.continuousOn
    apply Integrable.of_bound (hg.measurable.comp (hmeas i)).aestronglyMeasurable c
    filter_upwards [hbound i] with ω hω
    exact hc _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hω)
  have hη (i : Fin n) : Integrable (eta i) mu :=
    Integrable.of_bound (hmeas i).aestronglyMeasurable delta (hbound i)
  have hlin (i : Fin n) (g : E →L[ℝ] ℝ) :
      (∫ ω, g (eta i ω) ∂mu) = 0 := by
    rw [g.integral_comp_comm (hη i), hcenter i, map_zero]
  have hdotzero (i : Fin n) (u : E) : (∫ ω, dot (eta i ω) u ∂mu) = 0 := by
    change (∫ ω, ∑ j : Fin m, eta i ω j * u j ∂mu) = 0
    rw [integral_finset_sum _ (fun j _ => hIntEta i (g := fun v => v j * u j) (by fun_prop))]
    apply Finset.sum_eq_zero
    intro j _
    simp only [mul_comm _ (u j), integral_const_mul]
    rw [show (∫ ω, eta i ω j ∂mu) = 0 from hlin i (ContinuousLinearMap.proj j), mul_zero]
  have hquad (i : Fin n) (T : Mat) :
      (∫ ω, quad T (eta i ω) ∂mu) = Matrix.trace (Ci i * T) := by
    rw [Matrix.trace_mul_comm]
    change (∫ ω, ∑ j : Fin m, eta i ω j * (∑ k : Fin m, T j k * eta i ω k) ∂mu) = _
    simp only [Finset.mul_sum]
    rw [integral_finset_sum _ (fun j _ => hIntEta i
      (g := fun v => ∑ k : Fin m, v j * (T j k * v k)) (by fun_prop))]
    change _ = ∑ j : Fin m, (T * Ci i) j j
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_apply, integral_finset_sum _ (fun k _ => hIntEta i
      (g := fun v => v j * (T j k * v k)) (by fun_prop))]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Ci]
    rw [← integral_const_mul]
    congr 1
    funext ω
    ring
  have htrace (T : Mat) : Matrix.trace (C * T) = ∑ i : Fin n, Matrix.trace (Ci i * T) := by
    dsimp only [C]
    rw [Matrix.sum_mul, Matrix.trace_sum]
  have hnear (i : Fin n) (J : Finset (Fin n)) (hi : i ∉ J) (p : S × ℝ)
      (v : E) (hv : ‖v‖ ≤ delta) (ho : ‖eta i p.1‖ ≤ delta) (r : ℝ)
      (hr' : r ∈ Set.Icc 0 (a t)) :
      ‖(X t J p.1 p.2 + r • v) - X t J p.1 p.2‖ ≤ 4 * delta ∧
      ‖(X t J p.1 p.2 + r • v) - X t (insert i J) p.1 p.2‖ ≤ 4 * delta := by
    have hrb : ‖r • v‖ ≤ 2 * delta := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr'.1]
      exact mul_le_mul (hr'.2.trans ha_le) hv (norm_nonneg _) (by norm_num)
    have hob : ‖a t • eta i p.1‖ ≤ 2 * delta := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      exact mul_le_mul ha_le ho (norm_nonneg _) (by norm_num)
    constructor
    · simpa using hrb.trans (by linarith : 2 * delta ≤ 4 * delta)
    · rw [hXinsert i J hi]
      have he : (X t J p.1 p.2 + r • v) - (X t J p.1 p.2 + a t • eta i p.1) =
          r • v - a t • eta i p.1 := by abel
      rw [he]
      linarith [norm_sub_le (r • v) (a t • eta i p.1)]
  change (_ ∧ _)
  constructor
  · intro w Q hw hw₂ hQ H A F hH
    obtain ⟨U, hU, htU, hwU⟩ := hw
    let wj : ℝ × E → ℝ := fun q => w q.1 q.2
    let cyl : Set (ℝ × E) := {q | q.1 ∈ U}
    have hcyl : IsOpen cyl := hU.preimage continuous_fst
    have hwj (s : ℝ) (x : E) (hs : s ∈ U) :
        HasFDerivAt wj (fderiv ℝ wj (s,x)) (s,x) :=
      ((hwU.differentiableOn (by norm_num) (s,x) hs).differentiableAt (hcyl.mem_nhds hs)).hasFDerivAt
    let path (s : ℝ) (q : E × ℝ) : E := a s • q.1 - d - q.2 • (show E from fun _ => 1)
    let src (s : ℝ) (q : E × ℝ) : ℝ × E := (s, path s q)
    let dif (s : ℝ) (q : E × ℝ) : ℝ := fderiv ℝ wj (src s q) (1, q.1)
    have hdif (s : ℝ) (q : E × ℝ) (hs : s ∈ U) :
        HasDerivAt (fun r => w r (path r q)) (dif s q) s := by
      have haa : HasDerivAt a 1 s := (hasDerivAt_id s).const_add 1
      have hp : HasDerivAt (fun r => path r q) q.1 s := by
        simpa only [one_smul] using (((haa.smul_const q.1).sub_const d).sub_const
          (q.2 • (show E from fun _ => 1)))
      exact (hwj s (path s q) hs).comp_hasDerivAt s ((hasDerivAt_id s).prodMk hp)
    have hdtime (x : E) : A x = fderiv ℝ wj (t,x) (1, (0 : E)) := by
      exact ((hwj t x htU).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
    have hdspace (x u : E) : fderiv ℝ (w t) x u = fderiv ℝ wj (t,x) (0, u) := by
      have hp : HasDerivAt (fun r : ℝ => x + r • u) u 0 := by
        simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x)
      have hwx := (hw₂.differentiable (by norm_num) x).hasFDerivAt
      have h₁ : HasDerivAt (fun r : ℝ => w t (x + r • u)) (fderiv ℝ (w t) x u) 0 := by
        have hwx' : HasFDerivAt (w t) (fderiv ℝ (w t) x) (x + (0 : ℝ) • u) := by simpa using hwx
        exact hwx'.comp_hasDerivAt 0 hp
      have h₂ : HasDerivAt (fun r : ℝ => w t (x + r • u)) (fderiv ℝ wj (t,x) (0,u)) 0 := by
        have hwx' : HasFDerivAt wj (fderiv ℝ wj (t,x)) (t, x + (0 : ℝ) • u) := by
          simpa using hwj t x htU
        exact hwx'.comp_hasDerivAt 0 ((hasDerivAt_const 0 t).prodMk hp)
      exact h₁.deriv.symm.trans h₂.deriv
    have hdsplit (q : E × ℝ) : dif t q = A (path t q) + fderiv ℝ (w t) (path t q) q.1 := by
      rw [hdtime, hdspace]
      change fderiv ℝ wj (t, path t q) (1, q.1) = _
      rw [← map_add]
      congr 1
      simp
    have hAc : Continuous A := by
      have hc : Continuous (fun x : E => fderiv ℝ wj (t,x)) := by
        apply continuousOn_univ.mp
        exact (hwU.continuousOn_fderiv_of_isOpen hcyl le_rfl).comp
          (continuous_const.prodMk continuous_id).continuousOn (fun x _ => htU)
      rw [show A = (fun x : E => fderiv ℝ wj (t,x) (1, (0 : E))) from funext hdtime]
      exact hc.clm_apply continuous_const
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds htU)
    let rad := ε / 2
    have hrad : 0 < rad := by dsimp [rad]; linarith
    have hclosed : Metric.closedBall t rad ⊆ U :=
      (Metric.closedBall_subset_ball (show rad < ε by dsimp [rad]; linarith)).trans hεU
    have hball : Metric.ball t rad ⊆ U := Metric.ball_subset_closedBall.trans hclosed
    have hnh : Metric.ball t rad ∈ nhds t := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrad)
    have hslice (s : ℝ) (hs : s ∈ U) : Continuous (fun q : E × ℝ => w s (path s q)) := by
      apply continuousOn_univ.mp
      exact hwU.continuousOn.comp (show ContinuousOn (src s) Set.univ from
        (show Continuous (src s) by dsimp [src, path]; fun_prop).continuousOn) (fun q _ => hs)
    have hcontdif (J : Finset (Fin n)) : ContinuousOn (fun z : ℝ × (E × ℝ) => dif z.1 z.2)
        (Metric.closedBall t rad ×ˢ (Metric.closedBall (0 : E) ((J.card : ℝ) * delta) ×ˢ Set.Icc 0 B)) := by
      have hwc := hwU.continuousOn_fderiv_of_isOpen hcyl le_rfl
      apply ContinuousOn.clm_apply
      · exact hwc.comp (show Continuous (fun z : ℝ × (E × ℝ) => src z.1 z.2) by
          dsimp [src, path]; fun_prop).continuousOn (fun z hz' => hclosed hz'.1)
      · exact (show Continuous (fun z : ℝ × (E × ℝ) => ((1 : ℝ), z.2.1)) by fun_prop).continuousOn
    let I (s : ℝ) (J : Finset (Fin n)) := ∫ p : S × ℝ, w s (X s J p.1 p.2) ∂mp
    have hId (J : Finset (Fin n)) :
        HasDerivAt (fun s => I s J)
          (∫ p : S × ℝ, A (X t J p.1 p.2) + fderiv ℝ (w t) (X t J p.1 p.2) (UJ J p.1) ∂mp) t := by
      obtain ⟨c, hc⟩ := ((ProperSpace.isCompact_closedBall t rad).prod
        ((ProperSpace.isCompact_closedBall (0 : E) ((J.card : ℝ) * delta)).prod
          (isCompact_Icc (α := ℝ) (a := 0) (b := B)))).exists_bound_of_continuousOn (hcontdif J)
      have hc' : Continuous (dif t) := by
        rw [show dif t = _ from funext hdsplit]
        have hf := hw₂.continuous_fderiv (by norm_num)
        dsimp [path]
        fun_prop
      have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := mp) (F := fun s (p : S × ℝ) => w s (path s (UJ J p.1,p.2)))
        (F' := fun s (p : S × ℝ) => dif s (UJ J p.1,p.2)) (bound := fun _ => c) hnh
        (Filter.Eventually.mono (show ∀ᶠ s in nhds t, s ∈ Metric.ball t rad from hnh)
          (fun s hs => (hInt J (hslice s (hball hs))).aestronglyMeasurable))
        (hInt J (hslice t htU)) (hInt J hc').aestronglyMeasurable
        (by filter_upwards [hpb J] with p hp s hs using hc (s, (UJ J p.1,p.2)) ⟨Metric.ball_subset_closedBall hs, hp⟩)
        (integrable_const c) (by exact Filter.Eventually.of_forall (fun p s hs => hdif s _ (hball hs)))
      simpa only [I, hdsplit] using hint.2
    let rp : ℝ := (t - 3) / (a t)^3
    have hrp : HasDerivAt rho rp t := by
      have haa : HasDerivAt a 1 t := (hasDerivAt_id t).const_add 1
      have hb := ((hasDerivAt_id t).const_sub (1 : ℝ)).div (haa.pow 2) (pow_ne_zero _ ha.ne')
      apply hb.congr_deriv
      dsimp [rp, a]
      push_cast
      field_simp
      <;> ring
    have hcoef : rp * (a t)^2 / 2 + rho t * a t = -1 / 2 := by
      dsimp [rp, rho, a]
      field_simp
      <;> ring
    have herrcoef : |rp| * (a t)^2 + rho t * a t ≤ 4 := by
      have hneg : rp ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg ha.le 3)
      rw [abs_of_nonpos hneg]
      have he : -rp * (a t)^2 + rho t * a t = (4 - 2 * t) / a t := by
        dsimp [rp, rho, a]
        field_simp
        <;> ring
      rw [he, div_le_iff₀ ha]
      dsimp [a]
      linarith
    let Wd (J : Finset (Fin n)) := ∑ i : Fin n, P t i J * (if i ∈ J then rp else -rp)
    have hWd (J : Finset (Fin n)) : HasDerivAt (fun s => W s J) (Wd J) t := by
      have hwd (i : Fin n) : HasDerivAt (fun s => weight s J i) (if i ∈ J then rp else -rp) t := by
        by_cases hi : i ∈ J
        · simpa only [weight, if_pos hi] using hrp
        · simpa only [weight, if_neg hi] using hrp.const_sub 1
      have he : (fun s => W s J) = ∏ i : Fin n, fun s => weight s J i := by
        funext s
        exact (Finset.prod_apply s Finset.univ (fun i : Fin n => fun s => weight s J i)).symm
      rw [he]
      simpa only [Wd, P, smul_eq_mul] using
        HasDerivAt.finset_prod (u := Finset.univ) (fun i _ => hwd i)
    have hwc := hw₂.continuous
    have hwc₁ := hw₂.continuous_fderiv (by norm_num)
    let R (i : Fin n) (J : Finset (Fin n)) := ∫ p : S × ℝ,
      fderiv ℝ (w t) (X t J p.1 p.2) (eta i p.1) ∂mp
    let gr : E × E → ℝ := fun q => fderiv ℝ (w t) (q.1 + a t • q.2) q.2
    have hgr : Continuous gr := by dsimp [gr]; fun_prop
    have hRInt (J : Finset (Fin n)) (i : Fin n) (hi : i ∈ J) :
        Integrable (fun p : S × ℝ => fderiv ℝ (w t) (X t J p.1 p.2) (eta i p.1)) mp := by
      have hh := (hcopy i (J.erase i) (Finset.notMem_erase i J) gr hgr).2.1
      have he (p : S × ℝ) := hXinsert i (J.erase i) (Finset.notMem_erase i J) p
      simp only [Finset.insert_erase hi] at he
      simpa only [gr, ← he] using hh
    let IA (J : Finset (Fin n)) := ∫ p : S × ℝ, A (X t J p.1 p.2) ∂mp
    have hAInt (J : Finset (Fin n)) : Integrable (fun p : S × ℝ => A (X t J p.1 p.2)) mp :=
      hInt J (g := fun q => A (path t q)) (by dsimp [path]; fun_prop)
    have hId' (J : Finset (Fin n)) : HasDerivAt (fun s => I s J) (IA J + ∑ i ∈ J, R i J) t := by
      apply (hId J).congr_deriv
      simp only [UJ, map_sum]
      rw [integral_add (hAInt J) (integrable_finset_sum _ (fun i hi => hRInt J i hi)),
        integral_finset_sum _ (fun i hi => hRInt J i hi)]
    let Z (i : Fin n) (J : Finset (Fin n)) :=
      rp * (I t (insert i J) - I t J) + rho t * R i (insert i J)
    let corr := ∑ i : Fin n, ∑ J ∈ rest i, P t i J * Z i J
    have hFd : HasDerivAt F (L t (fun _ x => A x) + corr) t := by
      change HasDerivAt (fun s => ∑ J ∈ masks, W s J * I s J) _ t
      apply (HasDerivAt.fun_sum (fun J _ => (hWd J).mul (hId' J))).congr_deriv
      have he (J : Finset (Fin n)) : (∑ i ∈ J, R i J) =
          ∑ i : Fin n, if i ∈ J then R i J else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp
      have hj (J : Finset (Fin n)) : Wd J * I t J + W t J * (IA J + ∑ i ∈ J, R i J) =
          W t J * IA J + ∑ i : Fin n, (P t i J * (if i ∈ J then rp else -rp) * I t J +
            W t J * (if i ∈ J then R i J else 0)) := by
        rw [he, mul_add, Finset.sum_add_distrib]
        simp only [Wd, Finset.sum_mul, Finset.mul_sum]
        abel
      simp_rw [hj, Finset.sum_add_distrib (s := masks), Finset.sum_comm (s := masks) (t := Finset.univ)]
      change (∑ J ∈ masks, W t J * IA J) + _ = (∑ J ∈ masks, W t J * IA J) + _
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hsplit i]
      apply Finset.sum_congr rfl
      intro J hJ
      have hi := hnot i J hJ
      rw [hW t (insert i J) i, hP]
      simp only [if_neg hi, Finset.mem_insert_self, if_true, mul_zero, add_zero, weight, Z]
      ring
    have hbase (v : E) : (∑ j : Fin m, v j • basisVec j) = v := by
      funext k
      rw [Finset.sum_apply]
      calc
        (∑ j : Fin m, (v j • basisVec j) k) = ∑ j : Fin m, Pi.single j (v j) k := by
          apply Finset.sum_congr rfl
          intro j _
          change v j * basisVec j k = _
          by_cases hj : j = k
          · subst j
            simp [basisVec]
          · simp [basisVec, Ne.symm hj]
        _ = v k := Fintype.sum_pi_single k v
    let DD (x : E) := fderiv ℝ (fderiv ℝ (w t)) x
    have hDDreg : ContDiff ℝ 1 (fderiv ℝ (w t)) := hw₂.fderiv_right (by norm_num)
    have hDDc : Continuous DD := hDDreg.continuous_fderiv (by norm_num)
    have hHc : Continuous H := by
      change Continuous (fun x j k => DD x (basisVec j) (basisVec k))
      fun_prop
    have hbil (x v : E) : DD x v v = quad (H x) v := by
      have hj (j : Fin m) : DD x (basisVec j) v = ∑ k : Fin m, H x j k * v k := by
        conv_lhs => rw [← hbase v]
        simp only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro k _
        exact mul_comm _ _
      calc
        DD x v v = ∑ j : Fin m, v j * DD x (basisVec j) v := by
          have he := congrArg (fun z : E => DD x z v) (hbase v).symm
          simpa only [map_sum, ContinuousLinearMap.map_smul, ContinuousLinearMap.sum_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul] using he
        _ = quad (H x) v := by
          change _ = ∑ j : Fin m, v j * ∑ k : Fin m, H x j k * v k
          simp_rw [hj]
    have hquadsub (T₁ T₂ : Mat) (v : E) : quad (T₁ - T₂) v = quad T₁ v - quad T₂ v := by
      change (∑ j : Fin m, v j * ∑ k : Fin m, (T₁ j k - T₂ j k) * v k) =
        (∑ j : Fin m, v j * ∑ k : Fin m, T₁ j k * v k) - ∑ j : Fin m, v j * ∑ k : Fin m, T₂ j k * v k
      simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
    let G (q : E × E) :=
      rp * (w t (q.1 + a t • q.2) - w t q.1 - a t * fderiv ℝ (w t) q.1 q.2) +
        rho t * (gr q - fderiv ℝ (w t) q.1 q.2)
    have hG : Continuous G := by dsimp [G, gr]; fun_prop
    have hseg (x x₀ v : E) (hh : ∀ r ∈ Set.Icc 0 (a t), ‖(x₀ + r • v) - x‖ ≤ 4 * delta) :
        |G (x₀,v) + quad (H x) v / 2| ≤ 576 * delta * quad (Q x) v := by
      let h := quad (H x) v
      let b := 144 * delta * quad (Q x) v
      let f (r : ℝ) := w t (x₀ + r • v)
      let f₁ (r : ℝ) := fderiv ℝ (w t) (x₀ + r • v) v
      let u (r : ℝ) := f₁ r - f₁ 0 - r * h
      let e (r : ℝ) := f r - f 0 - r * f₁ 0 - r^2 * h / 2
      have hp (r : ℝ) : HasDerivAt (fun r : ℝ => x₀ + r • v) v r := by
        simpa only [id_eq, one_smul] using (((hasDerivAt_id r).smul_const v).const_add x₀)
      have hf (r : ℝ) : HasDerivAt f (f₁ r) r :=
        ((hw₂.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt r (hp r)
      have hf₁ (r : ℝ) : HasDerivAt f₁ (quad (H (x₀ + r • v)) v) r := by
        rw [← hbil]
        have hd := ((hDDreg.differentiable (by norm_num) (x₀ + r • v)).hasFDerivAt).comp_hasDerivAt r (hp r)
        simpa only [f₁, Function.comp_apply, DD, map_zero, add_zero] using hd.clm_apply (hasDerivAt_const r v)
      have hu (r : ℝ) : HasDerivAt u (quad (H (x₀ + r • v)) v - h) r := by
        simpa only [id_eq, one_mul] using ((hf₁ r).sub_const (f₁ 0)).fun_sub ((hasDerivAt_id r).mul_const h)
      have he (r : ℝ) : HasDerivAt e (u r) r := by
        have hu' := ((hf r).sub_const (f 0)).fun_sub ((hasDerivAt_id r).mul_const (f₁ 0))
        have hr' := ((hasDerivAt_pow 2 r).mul_const h).div_const 2
        apply (hu'.fun_sub hr').congr_deriv
        dsimp [u]
        push_cast
        ring
      have h₀u : u 0 = 0 := by simp [u]
      have h₀e : e 0 = 0 := by simp [e]
      have hb (r : ℝ) (hr' : r ∈ Set.Icc 0 (a t)) :
          ‖quad (H (x₀ + r • v)) v - h‖ ≤ b := by
        rw [Real.norm_eq_abs, show h = quad (H x) v from rfl, ← hquadsub]
        exact hH x _ v (hh r hr')
      have hb₀ : 0 ≤ b := (norm_nonneg _).trans (hb 0 (Set.left_mem_Icc.mpr ha.le))
      have hu_bound (r : ℝ) (hr' : r ∈ Set.Icc 0 (a t)) : |u r| ≤ b * r := by
        have htmp := norm_image_sub_le_of_norm_deriv_le_segment' (f := u)
          (fun y _ => (hu y).hasDerivWithinAt) (fun y hy => hb y ⟨hy.1, hy.2.le⟩) r hr'
        simpa only [h₀u, sub_zero, Real.norm_eq_abs] using htmp
      have he_bound : |e (a t)| ≤ (a t)^2 * b := by
        have htmp := norm_image_sub_le_of_norm_deriv_le_segment' (f := e)
          (C := b * a t) (fun y _ => (he y).hasDerivWithinAt) (fun y hy => by
            rw [Real.norm_eq_abs]
            exact (hu_bound y ⟨hy.1, hy.2.le⟩).trans (mul_le_mul_of_nonneg_left hy.2.le hb₀))
          (a t) (Set.right_mem_Icc.mpr ha.le)
        simpa only [h₀e, sub_zero, Real.norm_eq_abs, pow_two, mul_assoc, mul_comm b] using htmp
      have heq : G (x₀,v) + quad (H x) v / 2 = rp * e (a t) + rho t * u (a t) := by
        have hc := congrArg (fun k : ℝ => k * h) hcoef
        have h₀ : x₀ + (0 : ℝ) • v = x₀ := by simp
        change rp * (w t (x₀ + a t • v) - w t x₀ - a t * fderiv ℝ (w t) x₀ v) +
          rho t * (f₁ (a t) - fderiv ℝ (w t) x₀ v) + h / 2 = _
        rw [← show f 0 = w t x₀ by dsimp [f]; rw [h₀],
          ← show f₁ 0 = fderiv ℝ (w t) x₀ v by dsimp [f₁]; rw [h₀]]
        change rp * (f (a t) - f 0 - a t * f₁ 0) + rho t * (f₁ (a t) - f₁ 0) + h / 2 = _
        dsimp only [e, u]
        linarith only [hc]
      rw [heq]
      calc
        |rp * e (a t) + rho t * u (a t)| ≤ |rp * e (a t)| + |rho t * u (a t)| := abs_add_le _ _
        _ ≤ |rp| * ((a t)^2 * b) + rho t * (b * a t) := by
          simp only [abs_mul, abs_of_nonneg hr]
          exact add_le_add (mul_le_mul_of_nonneg_left he_bound (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hu_bound _ (Set.right_mem_Icc.mpr ha.le)) hr)
        _ = (|rp| * (a t)^2 + rho t * a t) * b := by ring
        _ ≤ 4 * b := mul_le_mul_of_nonneg_right herrcoef hb₀
        _ = _ := by dsimp [b]; ring
    have hIInt (J : Finset (Fin n)) : Integrable (fun p : S × ℝ => w t (X t J p.1 p.2)) mp :=
      hInt J (hslice t htU)
    have hZeq (i : Fin n) (J : Finset (Fin n)) (hi : i ∉ J) :
        Z i J = ∫ p : S × ℝ, (∫ ω, G (X t J p.1 p.2, eta i ω) ∂mu) ∂mp := by
      let g₀ : E × E → ℝ := fun q => fderiv ℝ (w t) q.1 q.2
      have hg₀ : Continuous g₀ := by dsimp [g₀]; fun_prop
      let base : S × ℝ → ℝ := fun p => g₀ (X t J p.1 p.2, eta i p.1)
      have hh := hcopy i J hi g₀ hg₀
      have hb : Integrable base mp := hh.2.1
      have hzero : (∫ p, base p ∂mp) = 0 := by
        dsimp only [base]
        rw [hh.1]
        simp [g₀, hlin]
      rw [← (hcopy i J hi G hG).1]
      let wi : S × ℝ → ℝ := fun p => w t (X t (insert i J) p.1 p.2)
      let wj' : S × ℝ → ℝ := fun p => w t (X t J p.1 p.2)
      let ri : S × ℝ → ℝ := fun p => fderiv ℝ (w t) (X t (insert i J) p.1 p.2) (eta i p.1)
      have hri : Integrable ri mp := hRInt _ _ (Finset.mem_insert_self i J)
      have hwi : Integrable wi mp := hIInt _
      have hwj' : Integrable wj' mp := hIInt _
      have hfun (p : S × ℝ) : G (X t J p.1 p.2, eta i p.1) =
          rp * (wi p - wj' p - a t * base p) + rho t * (ri p - base p) := by
        simp only [G, wi, wj', ri, base, g₀, gr, hXinsert i J hi]
      simp_rw [hfun]
      have h₁ : Integrable (fun p => wi p - wj' p) mp := hwi.sub hwj'
      have h₂ : Integrable (fun p => a t * base p) mp := hb.const_mul _
      have h₃ : Integrable (fun p => wi p - wj' p - a t * base p) mp := h₁.sub h₂
      have h₄ : Integrable (fun p => ri p - base p) mp := hri.sub hb
      rw [integral_add (h₃.const_mul rp) (h₄.const_mul (rho t))]
      simp only [integral_const_mul]
      rw [integral_sub h₁ h₂, integral_sub hwi hwj', integral_sub hri hb,
        integral_const_mul, hzero, mul_zero, sub_zero, sub_zero]
    have hTraceInt {T : E → Mat} (hT : Continuous T) (K : Finset (Fin n)) (L₀ : Mat) :
        Integrable (fun p : S × ℝ => Matrix.trace (L₀ * T (X t K p.1 p.2))) mp := by
      apply hInt K (g := fun q => Matrix.trace (L₀ * T (path t q)))
      simp only [Matrix.trace, Matrix.diag, path]
      fun_prop
    let TH (i : Fin n) (K : Finset (Fin n)) := ∫ p : S × ℝ,
      Matrix.trace (Ci i * H (X t K p.1 p.2)) ∂mp
    let TQ (i : Fin n) (K : Finset (Fin n)) := ∫ p : S × ℝ,
      Matrix.trace (Ci i * Q (X t K p.1 p.2)) ∂mp
    have hZbound (i : Fin n) (J : Finset (Fin n)) (hi : i ∉ J) (K : Finset (Fin n))
        (hK : K = J ∨ K = insert i J) : |Z i J + TH i K / 2| ≤ (576 * delta) * TQ i K := by
      let cp : S × ℝ → ℝ := fun p => ∫ ω, G (X t J p.1 p.2, eta i ω) ∂mu
      have hc : Integrable cp mp := (hcopy i J hi G hG).2.2
      have hHi := hTraceInt hHc K (Ci i)
      have hQi := hTraceInt hQ K (Ci i)
      change |Z i J + (∫ p : S × ℝ, Matrix.trace (Ci i * H (X t K p.1 p.2)) ∂mp) / 2| ≤
        (576 * delta) * ∫ p : S × ℝ, Matrix.trace (Ci i * Q (X t K p.1 p.2)) ∂mp
      rw [hZeq i J hi, ← integral_div, ← integral_add hc (hHi.div_const _), ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono_ae (hc.add (hHi.div_const _)).abs (hQi.const_mul _) ?_)
      have hob : ∀ᵐ p : S × ℝ ∂mp, ‖eta i p.1‖ ≤ delta :=
        Measure.quasiMeasurePreserving_fst.ae (hbound i)
      filter_upwards [hob] with p hp
      change |(∫ ω, G (X t J p.1 p.2, eta i ω) ∂mu) + (Ci i * H (X t K p.1 p.2)).trace / 2| ≤ _
      have ig : Integrable (fun ω => G (X t J p.1 p.2, eta i ω)) mu :=
        hIntEta i (hG.comp (by fun_prop))
      have ih : Integrable (fun ω => quad (H (X t K p.1 p.2)) (eta i ω)) mu :=
        hIntEta i (g := fun v => quad (H (X t K p.1 p.2)) v) (by
          dsimp [quad, dot, Matrix.mulVec, dotProduct]; fun_prop)
      have iq : Integrable (fun ω => quad (Q (X t K p.1 p.2)) (eta i ω)) mu :=
        hIntEta i (g := fun v => quad (Q (X t K p.1 p.2)) v) (by
          dsimp [quad, dot, Matrix.mulVec, dotProduct]; fun_prop)
      rw [← hquad, ← integral_div, ← integral_add ig (ih.div_const _), ← hquad, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono_ae (ig.add (ih.div_const _)).abs (iq.const_mul _) ?_)
      filter_upwards [hbound i] with ω hω
      apply hseg
      intro r hr₀
      rcases hK with he | he
      · rw [he]
        exact (hnear i J hi p (eta i ω) hω hp r hr₀).1
      · rw [he]
        exact (hnear i J hi p (eta i ω) hω hp r hr₀).2
    let PH (i : Fin n) (J : Finset (Fin n)) :=
      (1 - rho t) * TH i J + rho t * TH i (insert i J)
    let PQ (i : Fin n) (J : Finset (Fin n)) :=
      (1 - rho t) * TQ i J + rho t * TQ i (insert i J)
    have hpair (i : Fin n) (J : Finset (Fin n)) (hi : i ∉ J) :
        |Z i J + PH i J / 2| ≤ (576 * delta) * PQ i J := by
      have he : Z i J + PH i J / 2 =
          (1 - rho t) * (Z i J + TH i J / 2) + rho t * (Z i J + TH i (insert i J) / 2) := by
        dsimp [PH]
        ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_of_nonneg hr, abs_of_nonneg (sub_nonneg.mpr hr_le)]
      calc
        _ ≤ (1 - rho t) * ((576 * delta) * TQ i J) + rho t * ((576 * delta) * TQ i (insert i J)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hZbound i J hi J (Or.inl rfl)) (sub_nonneg.mpr hr_le))
            (mul_le_mul_of_nonneg_left (hZbound i J hi (insert i J) (Or.inr rfl)) hr)
        _ = _ := by dsimp [PQ]; ring
    have hcontract (T : E → Mat) (hT : Continuous T) :
        L t (fun _ x => Matrix.trace (C * T x)) =
          ∑ i : Fin n, ∑ J ∈ rest i, P t i J *
            ((1 - rho t) * (∫ p : S × ℝ, Matrix.trace (Ci i * T (X t J p.1 p.2)) ∂mp) +
              rho t * (∫ p : S × ℝ, Matrix.trace (Ci i * T (X t (insert i J) p.1 p.2)) ∂mp)) := by
      change (∑ J ∈ masks, W t J * ∫ p : S × ℝ, Matrix.trace (C * T (X t J p.1 p.2)) ∂mp) = _
      have hj (J : Finset (Fin n)) : (∫ p : S × ℝ, Matrix.trace (C * T (X t J p.1 p.2)) ∂mp) =
          ∑ i : Fin n, ∫ p : S × ℝ, Matrix.trace (Ci i * T (X t J p.1 p.2)) ∂mp := by
        simp_rw [htrace]
        exact integral_finset_sum _ (fun i _ => hTraceInt hT J (Ci i))
      simp_rw [hj, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact hsplitW i _
    have hCH : L t (fun _ x => Matrix.trace (C * H x)) =
        ∑ i : Fin n, ∑ J ∈ rest i, P t i J * PH i J := hcontract H hHc
    have hCQ : L t (fun _ x => Matrix.trace (C * Q x)) =
        ∑ i : Fin n, ∑ J ∈ rest i, P t i J * PQ i J := hcontract Q hQ
    have hAf : L t (fun _ x => A x - Matrix.trace (C * H x) / 2) =
        L t (fun _ x => A x) - L t (fun _ x => Matrix.trace (C * H x)) / 2 := by
      change (∑ J ∈ masks, W t J * ∫ p : S × ℝ,
        A (X t J p.1 p.2) - Matrix.trace (C * H (X t J p.1 p.2)) / 2 ∂mp) = _
      have hj (J : Finset (Fin n)) :
          (∫ p : S × ℝ, A (X t J p.1 p.2) - Matrix.trace (C * H (X t J p.1 p.2)) / 2 ∂mp) =
          IA J - (∫ p : S × ℝ, Matrix.trace (C * H (X t J p.1 p.2)) ∂mp) / 2 := by
        rw [integral_sub (hAInt J) ((hTraceInt hHc J C).div_const _), integral_div]
      simp_rw [hj, mul_sub, Finset.sum_sub_distrib]
      congr 1
      change (∑ J ∈ masks, W t J * ((∫ p : S × ℝ, Matrix.trace (C * H (X t J p.1 p.2)) ∂mp) / 2)) =
        (∑ J ∈ masks, W t J * (∫ p : S × ℝ, Matrix.trace (C * H (X t J p.1 p.2)) ∂mp)) / 2
      simp only [div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
    refine ⟨_, hFd, ?_⟩
    rw [hAf, show L t (fun _ x => A x) + corr -
        (L t (fun _ x => A x) - L t (fun _ x => Matrix.trace (C * H x)) / 2) =
          corr + L t (fun _ x => Matrix.trace (C * H x)) / 2 by ring, hCH, hCQ]
    have he : corr + (∑ i : Fin n, ∑ J ∈ rest i, P t i J * PH i J) / 2 =
        ∑ i : Fin n, ∑ J ∈ rest i, P t i J * (Z i J + PH i J / 2) := by
      simp only [corr, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib, mul_add, mul_assoc]
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro J hJ
    rw [abs_mul, abs_of_nonneg (hnonneg i J)]
    calc
      _ ≤ P t i J * ((576 * delta) * PQ i J) :=
        mul_le_mul_of_nonneg_left (hpair i J (hnot i J hJ)) (hnonneg i J)
      _ = _ := by ring
  · intro V D hV hD hVD
    let g : E × E → ℝ := fun xv => dot xv.2 (V (xv.1 + a t • xv.2) - V xv.1)
    have hg : Continuous g := by
      have := hV.continuous
      dsimp [g, dot]
      fun_prop
    have hseg (x x₀ v : E) (hh : ∀ r ∈ Set.Icc 0 (a t), ‖(x₀ + r • v) - x‖ ≤ 4 * delta) :
        g (x₀, v) ≤ a t * quad (D x) v := by
      let f : ℝ → ℝ := fun r => dot v (V (x₀ + r • v))
      have hf (r : ℝ) : HasDerivAt f (dot v (fderiv ℝ V (x₀ + r • v) v)) r := by
        have hp : HasDerivAt (fun r : ℝ => x₀ + r • v) v r := by
          simpa only [id_eq, one_smul] using (((hasDerivAt_id r).smul_const v).const_add x₀)
        have hq := ((hV.differentiable (by norm_num) (x₀ + r • v)).hasFDerivAt).comp_hasDerivAt r hp
        change HasDerivAt (fun r => ∑ j : Fin m, v j * V (x₀ + r • v) j) _ r
        apply HasDerivAt.fun_sum
        intro j _
        let hj : E →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
        simpa only [hj, ContinuousLinearMap.proj_apply, Function.comp_apply] using
          (hj.hasFDerivAt.comp_hasDerivAt r hq).const_mul (v j)
      have hdf : Differentiable ℝ f := fun r => (hf r).differentiableAt
      have hb := (convex_Icc (𝕜 := ℝ) 0 (a t)).image_sub_le_mul_sub_of_deriv_le
        hdf.continuous.continuousOn hdf.differentiableOn
        (C := quad (D x) v) (fun r hr₀ => by
          rw [(hf r).deriv]
          exact hVD x (x₀ + r • v) v (hh r (interior_subset hr₀)))
        0 (Set.left_mem_Icc.mpr ha.le) (a t) (Set.right_mem_Icc.mpr ha.le) ha.le
      have he : g (x₀, v) = f (a t) - f 0 := by
        change (∑ j : Fin m, v j * (V (x₀ + a t • v) j - V x₀ j)) =
          (∑ j : Fin m, v j * V (x₀ + a t • v) j) - (∑ j : Fin m, v j * V (x₀ + (0 : ℝ) • v) j)
        simp only [zero_smul, add_zero, mul_sub, Finset.sum_sub_distrib]
      rw [he]
      simpa only [sub_zero, mul_comm] using hb
    let T (i : Fin n) (J : Finset (Fin n)) := ∫ p : S × ℝ,
      Matrix.trace (Ci i * D (X t J p.1 p.2)) ∂mp
    have hTInt (i : Fin n) (J : Finset (Fin n)) : Integrable (fun p : S × ℝ =>
        Matrix.trace (Ci i * D (X t J p.1 p.2))) mp := by
      apply hInt J (g := fun q : E × ℝ =>
        Matrix.trace (Ci i * D (a t • q.1 - d - q.2 • (show E from fun _ => 1))))
      simp only [Matrix.trace, Matrix.diag]
      fun_prop
    let R (i : Fin n) (J : Finset (Fin n)) := ∫ p : S × ℝ,
      dot (eta i p.1) (V (X t J p.1 p.2)) ∂mp
    have hRbound (i : Fin n) (J : Finset (Fin n)) (hi : i ∉ J) (K : Finset (Fin n))
        (hK : K = J ∨ K = insert i J) : R i (insert i J) ≤ a t * T i K := by
      let cp : S × ℝ → ℝ := fun p => ∫ ω, g (X t J p.1 p.2, eta i ω) ∂mu
      have heq : R i (insert i J) = ∫ p, cp p ∂mp := by
        let g₀ : E × E → ℝ := fun xv => dot xv.2 (V xv.1)
        have hg₀ : Continuous g₀ := by
          have := hV.continuous
          dsimp [g₀, dot]
          fun_prop
        have hc₀ := hcopy i J hi g₀ hg₀
        have hcz : (∫ p : S × ℝ, g₀ (X t J p.1 p.2, eta i p.1) ∂mp) = 0 := by
          rw [hc₀.1]
          simp [g₀, hdotzero]
        have hc := hcopy i J hi g hg
        rw [← hc.1]
        have he : (fun p : S × ℝ => g (X t J p.1 p.2, eta i p.1)) =
          (fun p => dot (eta i p.1) (V (X t (insert i J) p.1 p.2)) -
            g₀ (X t J p.1 p.2, eta i p.1)) := by
          funext p
          rw [hXinsert i J hi p]
          change (∑ j : Fin m, eta i p.1 j *
            (V (X t J p.1 p.2 + a t • eta i p.1) j - V (X t J p.1 p.2) j)) = _
          simp only [g₀, dot, mul_sub, Finset.sum_sub_distrib]
        have hri : Integrable (fun p : S × ℝ => dot (eta i p.1) (V (X t (insert i J) p.1 p.2))) mp := by
          have hh := hc.2.1.add hc₀.2.1
          rw [he] at hh
          have he' : ((fun p : S × ℝ => dot (eta i p.1) (V (X t (insert i J) p.1 p.2)) -
              g₀ (X t J p.1 p.2, eta i p.1)) + (fun p => g₀ (X t J p.1 p.2, eta i p.1))) =
              (fun p => dot (eta i p.1) (V (X t (insert i J) p.1 p.2))) := by
            funext p
            exact sub_add_cancel _ _
          rwa [he'] at hh
        rw [he, integral_sub hri hc₀.2.1, hcz, sub_zero]
      rw [heq, ← integral_const_mul]
      apply integral_mono_ae (hcopy i J hi g hg).2.2 ((hTInt i K).const_mul _)
      have hob : ∀ᵐ p : S × ℝ ∂mp, ‖eta i p.1‖ ≤ delta :=
        Measure.quasiMeasurePreserving_fst.ae (hbound i)
      filter_upwards [hob] with p hp
      change cp p ≤ a t * _
      rw [← hquad, ← integral_const_mul]
      apply integral_mono_ae (hIntEta i (hg.comp (by fun_prop)))
        ((hIntEta i (g := fun v => quad (D (X t K p.1 p.2)) v) (by
          dsimp [quad, dot, Matrix.mulVec, dotProduct]
          fun_prop)).const_mul _)
      filter_upwards [hbound i] with ω hω
      apply hseg
      intro r hr₀
      rcases hK with hK | hK
      · rw [hK]
        exact (hnear i J hi p (eta i ω) hω hp r hr₀).1
      · rw [hK]
        exact (hnear i J hi p (eta i ω) hω hp r hr₀).2
    have hRInt (J : Finset (Fin n)) (i : Fin n) (hi : i ∈ J) :
        Integrable (fun p : S × ℝ => dot (eta i p.1) (V (X t J p.1 p.2))) mp := by
      let g₁ : E × E → ℝ := fun xv => dot xv.2 (V (xv.1 + a t • xv.2))
      have hg₁ : Continuous g₁ := by
        have := hV.continuous
        dsimp [g₁, dot]
        fun_prop
      have hh := (hcopy i (J.erase i) (Finset.notMem_erase i J) g₁ hg₁).2.1
      have he (p : S × ℝ) := hXinsert i (J.erase i) (Finset.notMem_erase i J) p
      simp only [Finset.insert_erase hi] at he
      simpa only [g₁, ← he] using hh
    have hsumR (J : Finset (Fin n)) :
        (∫ p : S × ℝ, dot (M t J p.1) (V (X t J p.1 p.2)) ∂mp) =
          ∑ i ∈ J, a t * R i J := by
      have he (p : S × ℝ) : dot (M t J p.1) (V (X t J p.1 p.2)) =
          a t * ∑ i ∈ J, dot (eta i p.1) (V (X t J p.1 p.2)) := by
        change (∑ j : Fin m, (a t * (∑ i ∈ J, eta i p.1) j) * V (X t J p.1 p.2) j) = _
        simp only [Finset.sum_apply, mul_assoc, Finset.sum_mul, ← Finset.mul_sum, dot]
        rw [Finset.sum_comm]
      simp_rw [he]
      rw [integral_const_mul, integral_finset_sum _ (fun i hi => hRInt J i hi), Finset.mul_sum]
    have hmask (i : Fin n) :
        (∑ J ∈ masks, W t J * (if i ∈ J then a t * R i J else 0)) ≤
        (1 - t) * ∑ J ∈ masks, W t J * T i J := by
      rw [hsplitW i, hsplitW i]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro J hJ
      have hi := hnot i J hJ
      simp only [if_neg hi, Finset.mem_insert_self, if_true, mul_zero, zero_add]
      have h₀ := hRbound i J hi J (Or.inl rfl)
      have h₁ := hRbound i J hi (insert i J) (Or.inr rfl)
      have hb : R i (insert i J) ≤ a t * ((1 - rho t) * T i J + rho t * T i (insert i J)) := by
        calc
          R i (insert i J) = (1 - rho t) * R i (insert i J) + rho t * R i (insert i J) := by ring
          _ ≤ (1 - rho t) * (a t * T i J) + rho t * (a t * T i (insert i J)) :=
            add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hr_le)) (mul_le_mul_of_nonneg_left h₁ hr)
          _ = _ := by ring
      calc
        P t i J * (rho t * (a t * R i (insert i J))) ≤
            P t i J * (rho t * (a t * (a t * ((1 - rho t) * T i J + rho t * T i (insert i J))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb ha.le) hr) (hnonneg i J)
        _ = _ := by rw [← hcal]; ring
    have hsumT (J : Finset (Fin n)) :
        (∫ p : S × ℝ, Matrix.trace (C * D (X t J p.1 p.2)) ∂mp) = ∑ i : Fin n, T i J := by
      simp_rw [htrace]
      exact integral_finset_sum _ (fun i _ => hTInt i J)
    change (∑ J ∈ masks, W t J * ∫ p : S × ℝ, dot (M t J p.1) (V (X t J p.1 p.2)) ∂mp) ≤
      (1 - t) * ∑ J ∈ masks, W t J * ∫ p : S × ℝ, Matrix.trace (C * D (X t J p.1 p.2)) ∂mp
    simp_rw [hsumR, hsumT]
    have he (J : Finset (Fin n)) : (∑ i ∈ J, a t * R i J) =
        ∑ i : Fin n, if i ∈ J then a t * R i J else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    simp_rw [he, Finset.mul_sum]
    rw [Finset.sum_comm (s := masks), Finset.sum_comm (s := masks)]
    exact Finset.sum_le_sum (fun i _ => by simpa only [Finset.mul_sum] using hmask i)
  /- @proof-region region.target-node.session.f60bf68af9ebe42a end -/

end Statlib.Imported

