import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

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
theorem weighted_laplacian_integrated_identities_75e98f9a : ∀ (r : ℕ) (hr : 1 ≤ r)
    (V : EuclideanSpace ℝ (Fin r) → ℝ)
    (hV : ContDiff ℝ (↑(⊤ : ENat)) V)
    (hVint : Integrable (fun y : EuclideanSpace ℝ (Fin r) => Real.exp (-V y)) volume)
    (hZ : 0 < ∫ y : EuclideanSpace ℝ (Fin r), Real.exp (-V y) ∂volume)
    (f : EuclideanSpace ℝ (Fin r) → ℝ)
    (hf : ContDiff ℝ (↑(⊤ : ENat)) f) (hfcompact : HasCompactSupport f),
    let E := EuclideanSpace ℝ (Fin r)
    let Z : ℝ := ∫ y : E, Real.exp (-V y) ∂volume
    let mu : Measure E := volume.withDensity (fun y : E => ENNReal.ofReal (Z⁻¹ * Real.exp (-V y)))
    let e : Fin r → E := EuclideanSpace.basisFun (Fin r) ℝ
    let hess (u : E → ℝ) (y a b : E) : ℝ := iteratedFDeriv ℝ 2 u y ![a, b]
    let Lf (y : E) : ℝ :=
      (∑ i : Fin r, hess f y (e i) (e i)) - inner ℝ (gradient V y) (gradient f y)
    let energy (y : E) : ℝ :=
      hess V y (gradient f y) (gradient f y) +
        ∑ i : Fin r, ∑ k : Fin r, (hess f y (e i) (e k)) ^ (2 : ℕ)
    (∀ g : E → ℝ, ContDiff ℝ (↑(⊤ : ENat)) g →
      Integrable (fun y : E => g y * Lf y) mu ∧
      Integrable (fun y : E => inner ℝ (gradient g y) (gradient f y)) mu ∧
      (∫ y : E, g y * Lf y ∂mu) = -(∫ y : E, inner ℝ (gradient g y) (gradient f y) ∂mu)) ∧
    (Integrable (fun y : E => (Lf y) ^ (2 : ℕ)) mu ∧
      Integrable energy mu ∧
      (∫ y : E, (Lf y) ^ (2 : ℕ) ∂mu) = ∫ y : E, energy y ∂mu) := by
  /- @proof-region region.target-node.session.d21c72a0c51a08cc begin -/
  intro r hr V hV hVint hZ f hf hfcompact
  dsimp only
  let E := EuclideanSpace ℝ (Fin r)
  let Z : ℝ := ∫ y : E, Real.exp (-V y) ∂volume
  let ρ : E → ℝ := fun y => Z⁻¹ * Real.exp (-V y)
  let μ : Measure E := volume.withDensity (fun y => ENNReal.ofReal (ρ y))
  let b := EuclideanSpace.basisFun (Fin r) ℝ
  let D (a : E) (u : E → ℝ) : E → ℝ := fun y => fderiv ℝ u y a
  let S (u : E → ℝ) : Prop := ContDiff ℝ (↑(⊤ : ENat)) u
  have Ds (u : E → ℝ) (hu : S u) (a : E) : S (D a u) := by
    exact (ContDiff.contDiff_fderiv_apply hu (by simp)).comp
      (contDiff_id.prodMk contDiff_const)
  have Dc (u : E → ℝ) (hu : HasCompactSupport u) (a : E) : HasCompactSupport (D a u) := by
    have hc := HasCompactSupport.fderiv ℝ hu
    apply hc.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro y hy hz
    apply hy
    exact congrFun (congrArg DFunLike.coe hz) a
  have ρs : S ρ := by
    exact contDiff_const.mul hV.neg.exp
  have ρnonneg (y : E) : 0 ≤ ρ y := by
    exact mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le
  have ρm : Measurable ρ := ρs.continuous.measurable
  letI : IsFiniteMeasure μ := by
    apply isFiniteMeasure_withDensity
    have hi : Integrable ρ volume := hVint.const_mul Z⁻¹
    exact ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall ρnonneg)).mp
      hi.hasFiniteIntegral).ne
  have weighted (q : E → ℝ) : (∫ y, q y ∂μ) = ∫ y, ρ y * q y ∂volume := by
    let w : E → NNReal := fun y => Real.toNNReal (ρ y)
    have hw : Measurable w := by fun_prop
    have hco (y : E) : (w y : ℝ) = ρ y := by
      change ((ρ y).toNNReal : ℝ) = ρ y
      rw [Real.toNNReal_of_nonneg (ρnonneg y)]
      rfl
    have hm : μ = volume.withDensity (fun y => (w y : ENNReal)) := rfl
    rw [hm, integral_withDensity_eq_integral_smul hw]
    congr 1
    funext y
    change (w y : ℝ) * q y = ρ y * q y
    rw [hco]
  have coords (u : E → ℝ) (hu : S u) (y : E) :
      ∑ i, D (b i) u y • b i = gradient u y := by
    convert b.sum_repr (gradient u y) using 2
    rw [b.repr_apply_apply, real_inner_comm, inner_gradient_left (hu.differentiable (by simp) y)]
  have innerD (u w : E → ℝ) (hu : S u) (hw : S w) (y : E) :
      inner ℝ (gradient u y) (gradient w y) = ∑ i, D (b i) u y * D (b i) w y := by
    calc
      _ = fderiv ℝ u y (gradient w y) := inner_gradient_left (hu.differentiable (by simp) y)
      _ = _ := by rw [← coords w hw y, map_sum]; simp [D, mul_comm]
  have diff (u : E → ℝ) (hu : S u) : Differentiable ℝ u := hu.differentiable (by simp)
  have D_eval (u : E → ℝ) (hu : S u) (a c y : E) :
      D a (D c u) y = fderiv ℝ (fderiv ℝ u) y a c := by
    have h := hu.fderiv_right (m := (↑(⊤ : ENat) : WithTop ENat)) (by simp)
    change (fderiv ℝ (fun x => fderiv ℝ u x c) y) a = _
    rw [fderiv_clm_apply (h.differentiable (by simp) y) (differentiableAt_const c)]
    simp
  have hessD (u : E → ℝ) (hu : S u) (y a c : E) :
      iteratedFDeriv ℝ 2 u y ![a, c] = D a (D c u) y := by
    rw [D_eval u hu, iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
    rfl
  have Dcomm (u : E → ℝ) (hu : S u) (a c : E) : D a (D c u) = D c (D a u) := by
    funext y
    rw [D_eval u hu, D_eval u hu]
    have hs := hu.contDiffAt (x := y) |>.isSymmSndFDerivAt (by simpa [minSmoothness] using (show (2 : WithTop ENat) ≤ ↑(⊤ : ENat) by change (↑(2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat); exact WithTop.coe_le_coe.mpr le_top))
    exact hs a c
  have Dmul (u w : E → ℝ) (hu : S u) (hw : S w) (a y : E) :
      D a (fun x => u x * w x) y = D a u y * w y + u y * D a w y := by
    have h := ((diff u hu y).hasFDerivAt.mul (diff w hw y).hasFDerivAt).fderiv
    change (fderiv ℝ (u * w) y) a = _
    rw [h]
    simp [D, mul_comm, add_comm]
  have Dρ (a y : E) : D a ρ y = -(ρ y * D a V y) := by
    have h := (((diff V hV y).hasFDerivAt.neg.exp).const_mul Z⁻¹).fderiv
    change (fderiv ℝ (fun x => Z⁻¹ * Real.exp ((-V) x)) y) a = _
    rw [h]
    simp [ρ, D, mul_assoc, Pi.neg_apply] <;> exact Or.inl rfl
  have Dsubsupport (u : E → ℝ) (a : E) : tsupport (D a u) ⊆ tsupport u := by
    apply Set.Subset.trans _ (tsupport_fderiv_subset ℝ)
    apply closure_mono
    intro y hy hz
    exact hy (congrFun (congrArg DFunLike.coe hz) a)
  have outsideD (u : E → ℝ) (a y : E) (hy : y ∉ tsupport u) : D a u y = 0 := by
    by_contra hn
    exact hy (Dsubsupport u a (subset_closure hn))
  have compactOf (u q : E → ℝ) (hc : HasCompactSupport u)
      (hq : ∀ y ∉ tsupport u, q y = 0) : HasCompactSupport q := by
    apply hc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro y hy
    by_contra hn
    exact hy (hq y hn)
  let A (i : Fin r) (u : E → ℝ) : E → ℝ := fun y =>
    D (b i) (D (b i) u) y - D (b i) V y * D (b i) u y
  let L (u : E → ℝ) : E → ℝ := fun y => ∑ i, A i u y
  have As (u : E → ℝ) (hu : S u) (i : Fin r) : S (A i u) :=
    (Ds _ (Ds u hu _) _).sub ((Ds V hV _).mul (Ds u hu _))
  have Ac (u : E → ℝ) (hu : HasCompactSupport u) (i : Fin r) : HasCompactSupport (A i u) := by
    apply compactOf u _ hu
    intro y hy
    have h' : y ∉ tsupport (D (b i) u) := fun h => hy (Dsubsupport u _ h)
    simp [A, outsideD u _ y hy, outsideD _ _ y h']
  have Ls (u : E → ℝ) (hu : S u) : S (L u) := ContDiff.sum (fun i _ => As u hu i)
  have Lc (u : E → ℝ) (hu : HasCompactSupport u) : HasCompactSupport (L u) := by
    apply compactOf u _ hu
    intro y hy
    apply Finset.sum_eq_zero
    intro i _
    have h' : y ∉ tsupport (D (b i) u) := fun h => hy (Dsubsupport u _ h)
    simp [A, outsideD u _ y hy, outsideD _ _ y h']
  have greenOne (u g : E → ℝ) (hu : S u) (hc : HasCompactSupport u) (hg : S g)
      (i : Fin r) : (∫ y, g y * A i u y ∂μ) = -(∫ y, D (b i) g y * D (b i) u y ∂μ) := by
    let w : E → ℝ := fun y => ρ y * D (b i) u y
    have ws : S w := ρs.mul (Ds u hu _)
    have wc : HasCompactSupport w := (Dc u hc _).mul_left
    have hi₁ : Integrable (fun y => D (b i) g y * w y) volume :=
      ((Ds g hg _).continuous.mul ws.continuous).integrable_of_hasCompactSupport wc.mul_left
    have hi₂ : Integrable (fun y => g y * D (b i) w y) volume :=
      (hg.continuous.mul (Ds w ws _).continuous).integrable_of_hasCompactSupport (Dc w wc _).mul_left
    have hi₃ : Integrable (fun y => g y * w y) volume :=
      (hg.continuous.mul ws.continuous).integrable_of_hasCompactSupport wc.mul_left
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₃ (diff g hg) (diff w ws)
    rw [weighted, weighted]
    convert h using 2 <;> first | funext y | (apply integral_congr_ae; filter_upwards [] with y)
    · change ρ y * (g y * A i u y) = g y * D (b i) w y
      change ρ y * (g y * A i u y) = g y * D (b i) (fun x => ρ x * D (b i) u x) y
      rw [Dmul ρ (D (b i) u) ρs (Ds u hu _), Dρ]
      dsimp [A]
      ring
    · change ρ y * (D (b i) g y * D (b i) u y) = D (b i) g y * w y
      dsimp [w]
      ring
  have green (u g : E → ℝ) (hu : S u) (hc : HasCompactSupport u) (hg : S g) :
      Integrable (fun y => g y * L u y) μ ∧
      Integrable (fun y => ∑ i, D (b i) g y * D (b i) u y) μ ∧
      (∫ y, g y * L u y ∂μ) = -(∫ y, ∑ i, D (b i) g y * D (b i) u y ∂μ) := by
    have hAi (i : Fin r) : Integrable (fun y => g y * A i u y) μ :=
      (hg.continuous.mul (As u hu i).continuous).integrable_of_hasCompactSupport (Ac u hc i).mul_left
    have hDi (i : Fin r) : Integrable (fun y => D (b i) g y * D (b i) u y) μ :=
      ((Ds g hg _).continuous.mul (Ds u hu _).continuous).integrable_of_hasCompactSupport (Dc u hc _).mul_left
    refine ⟨(hg.continuous.mul (Ls u hu).continuous).integrable_of_hasCompactSupport (Lc u hc).mul_left,
      integrable_finset_sum _ (fun i _ => hDi i), ?_⟩
    simp only [L, Finset.mul_sum]
    rw [integral_finset_sum _ (fun i _ => hAi i), integral_finset_sum _ (fun i _ => hDi i),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => greenOne u g hu hc hg i)
  have L_eq : (fun y : E => (∑ i, iteratedFDeriv ℝ 2 f y ![b i, b i]) -
      inner ℝ (gradient V y) (gradient f y)) = L f := by
    funext y
    rw [innerD V f hV hf]
    change (∑ i, iteratedFDeriv ℝ 2 f y ![b i, b i]) - _ = ∑ i, A i f y
    simp only [A, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => hessD f hf y (b i) (b i))
  let Q (y : E) : ℝ := iteratedFDeriv ℝ 2 V y ![gradient f y, gradient f y] +
    ∑ i, ∑ k, (iteratedFDeriv ℝ 2 f y ![b i, b k]) ^ (2 : ℕ)
  have Lpoint (y : E) : (∑ i, iteratedFDeriv ℝ 2 f y ![b i, b i]) -
      inner ℝ (gradient V y) (gradient f y) = L f y := congrFun L_eq y
  let p (i : Fin r) := D (b i) f
  let B (i : Fin r) (y : E) : ℝ := ∑ k, D (b i) (D (b k) V) y * p k y
  have ps (i : Fin r) : S (p i) := Ds f hf _
  have pc (i : Fin r) : HasCompactSupport (p i) := Dc f hfcompact _
  have Bs (i : Fin r) : S (B i) :=
    ContDiff.sum (fun k _ => (Ds _ (Ds V hV _) _).mul (ps k))
  have commuteA (i k : Fin r) (y : E) : D (b i) (A k f) y =
      A k (p i) y - D (b i) (D (b k) V) y * p k y := by
    let v := D (b k) V
    let q := D (b k) (p k)
    have hd := ((diff q (Ds _ (ps k) _) y).hasFDerivAt.fun_sub
      (diff (fun x => v x * p k x) ((Ds V hV _).mul (ps k)) y).hasFDerivAt).fderiv
    have hsub : D (b i) (A k f) y = D (b i) q y - D (b i) (fun x => v x * p k x) y := by
      change (fderiv ℝ (fun x => q x - v x * p k x) y) (b i) = _
      rw [hd]
      rfl
    have h₂ : D (b i) (p k) = D (b k) (p i) := Dcomm f hf _ _
    have h₃ : D (b i) q = D (b k) (D (b k) (p i)) := by
      change D (b i) (D (b k) (p k)) = _
      rw [Dcomm (p k) (ps k) (b i) (b k), h₂]
    rw [hsub, Dmul v (p k) (Ds V hV _) (ps k), h₃, h₂]
    change _ = (D (b k) (D (b k) (p i)) y - v y * D (b k) (p i) y) - D (b i) v y * p k y
    ring
  have commuteL (i : Fin r) (y : E) : D (b i) (L f) y = L (p i) y - B i y := by
    have hd := (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun k _ => (diff (A k f) (As f hf k) y).hasFDerivAt)).fderiv
    change (fderiv ℝ (fun x => ∑ k, A k f x) y) (b i) = _
    rw [hd, ContinuousLinearMap.sum_apply]
    change (∑ k, D (b i) (A k f) y) = _
    simp only [commuteA, Finset.sum_sub_distrib, L, B]
  have Qform (y : E) : Q y = ∑ i, (B i y * p i y + ∑ k, (D (b k) (p i) y)^2) := by
    have hVform : iteratedFDeriv ℝ 2 V y ![gradient f y, gradient f y] = ∑ i, B i y * p i y := by
      rw [hessD V hV, D_eval V hV]
      conv_lhs => rw [← coords f hf y]
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [B]
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hs : (fderiv ℝ (fderiv ℝ V) y) (b k) (b i) =
          (fderiv ℝ (fderiv ℝ V) y) (b i) (b k) := by
        rw [← D_eval V hV, ← D_eval V hV]
        exact congrFun (Dcomm V hV (b k) (b i)) y
      rw [D_eval V hV, hs]
      change p i y * (p k y * _) = _
      ring
    change iteratedFDeriv ℝ 2 V y ![gradient f y, gradient f y] + _ = _
    rw [hVform, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (B i y * p i y + ·)
    apply Finset.sum_congr rfl
    intro k _
    rw [hessD f hf, Dcomm f hf (b i) (b k)]
  constructor
  · intro g hg
    let W : E → ℝ := fun y => (∑ i, iteratedFDeriv ℝ 2 f y ![b i, b i]) -
      inner ℝ (gradient V y) (gradient f y)
    change Integrable (fun y => g y * W y) μ ∧
      Integrable (fun y => inner ℝ (gradient g y) (gradient f y)) μ ∧
      (∫ y, g y * W y ∂μ) = -(∫ y, inner ℝ (gradient g y) (gradient f y) ∂μ)
    have hW : W = L f := L_eq
    rw [hW]
    simpa only [innerD g f hg hf] using green f g hf hfcompact hg
  · change Integrable (fun y => ((∑ i, iteratedFDeriv ℝ 2 f y ![b i, b i]) -
        inner ℝ (gradient V y) (gradient f y)) ^ (2 : ℕ)) μ ∧
      Integrable Q μ ∧ (∫ y, ((∑ i, iteratedFDeriv ℝ 2 f y ![b i, b i]) -
        inner ℝ (gradient V y) (gradient f y)) ^ (2 : ℕ) ∂μ) = ∫ y, Q y ∂μ
    simp only [Lpoint]
    let T (i : Fin r) (y : E) : ℝ := ∑ k, (D (b k) (p i) y)^2
    have hT (i : Fin r) : Integrable (T i) μ := by
      apply integrable_finset_sum
      intro k _
      have hc : HasCompactSupport (fun y => D (b k) (p i) y * D (b k) (p i) y) :=
        (Dc _ (pc i) _).mul_left
      simpa only [pow_two] using ((Ds _ (ps i) (b k)).continuous.mul
        (Ds _ (ps i) (b k)).continuous).integrable_of_hasCompactSupport (μ := μ) hc
    have hB (i : Fin r) : Integrable (fun y => B i y * p i y) μ :=
      ((Bs i).continuous.mul (ps i).continuous).integrable_of_hasCompactSupport (pc i).mul_left
    have hD (i : Fin r) : Integrable (fun y => D (b i) (L f) y * p i y) μ :=
      ((Ds _ (Ls f hf) _).continuous.mul (ps i).continuous).integrable_of_hasCompactSupport (pc i).mul_left
    have hG (i : Fin r) := green (p i) (p i) (ps i) (pc i) (ps i)
    have hI (i : Fin r) : -(∫ y, D (b i) (L f) y * p i y ∂μ) =
        ∫ y, B i y * p i y + T i y ∂μ := by
      have hcomm : (fun y => D (b i) (L f) y * p i y) =
          fun y => p i y * L (p i) y - B i y * p i y := by
        funext y
        rw [commuteL]
        ring
      have hgI : (∫ y, p i y * L (p i) y ∂μ) = -(∫ y, T i y ∂μ) := by
        simpa only [T, pow_two] using (hG i).2.2
      rw [hcomm, integral_sub (hG i).1 (hB i), hgI, integral_add (hB i) (hT i)]
      ring
    have hET (i : Fin r) : Integrable (fun y => B i y * p i y + T i y) μ := (hB i).add (hT i)
    have hE : Q = fun y => ∑ i, (B i y * p i y + T i y) := funext Qform
    have hgL := green f (L f) hf hfcompact (Ls f hf)
    refine ⟨by simpa only [pow_two] using hgL.1, ?_, ?_⟩
    · rw [hE]
      exact integrable_finset_sum _ (fun i _ => hET i)
    · rw [hE, integral_finset_sum _ (fun i _ => hET i)]
      calc
        (∫ y, (L f y)^2 ∂μ) = -(∫ y, ∑ i, D (b i) (L f) y * p i y ∂μ) := by
          simpa only [pow_two] using hgL.2.2
        _ = ∑ i, -(∫ y, D (b i) (L f) y * p i y ∂μ) := by
          rw [integral_finset_sum _ (fun i _ => hD i), Finset.sum_neg_distrib]
        _ = _ := Finset.sum_congr rfl (fun i _ => hI i)
  /- @proof-region region.target-node.session.d21c72a0c51a08cc end -/

end Statlib.Imported

