import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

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
theorem standard_euclidean_gaussian_pair_coordinates_e7f2ea40 : ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (r : ℕ) (hr : 0 < r) (G : Ω → Fin r → ℝ)
    (hG : Measurable G) (hGaussian : IsGaussian (Measure.map G Q))
    (hMean : (∫ ω : Ω, G ω ∂Q) = 0)
    (hCov : ∀ j k : Fin r,
      covariance (fun ω : Ω => G ω j) (fun ω : Ω => G ω k) Q =
        (1 : Matrix (Fin r) (Fin r) ℝ) j k)
    (a c : EuclideanSpace ℝ (Fin r)) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1)
    (hac : Inner.inner (𝕜 := ℝ) a c = 0),
    let Z : Ω → EuclideanSpace ℝ (Fin r) := fun ω =>
      (EuclideanSpace.equiv (Fin r) ℝ).symm (G ω)
    let P : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) := fun z =>
      z - Inner.inner (𝕜 := ℝ) a z • a - Inner.inner (𝕜 := ℝ) c z • c
    let H : Measure (EuclideanSpace ℝ (Fin r)) := Measure.map (P ∘ Z) Q
    let gamma : Measure ℝ := gaussianReal 0 1
    Measure.map (fun ω : Ω =>
      (P (Z ω), Inner.inner (𝕜 := ℝ) a (Z ω), Inner.inner (𝕜 := ℝ) c (Z ω))) Q =
        H.prod (gamma.prod gamma) ∧
      H {h : EuclideanSpace ℝ (Fin r) |
        Inner.inner (𝕜 := ℝ) a h = 0 ∧ Inner.inner (𝕜 := ℝ) c h = 0} = 1 ∧
      ∀ (F : EuclideanSpace ℝ (Fin r) → ℝ≥0∞), Measurable F →
        (∫⁻ ω : Ω, F (Z ω) ∂Q) =
          ∫⁻ h : EuclideanSpace ℝ (Fin r),
            (∫⁻ t : ℝ, (∫⁻ s : ℝ, F (h + t • a + s • c) ∂gamma) ∂gamma) ∂H := by
  /- @proof-region region.target-node.session.e60d711b4f7e367f begin -/
  intro Ω mΩ Q hQ r hr G hG hGaussian hMean hCov a c ha hc hac Z P H gamma
  let E := EuclideanSpace ℝ (Fin r)
  let A : E → ℝ := fun z => Inner.inner (𝕜 := ℝ) a z
  let C : E → ℝ := fun z => Inner.inner (𝕜 := ℝ) c z
  let J : Ω → E × ℝ × ℝ := fun ω => (P (Z ω), A (Z ω), C (Z ω))
  have mZ : Measurable Z := by
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℝ)).symm.continuous.measurable.comp hG
  have mA : Measurable A := by fun_prop
  have mC : Measurable C := by fun_prop
  have mP : Measurable P := by
    change Measurable (fun z : E => z - A z • a - C z • c)
    fun_prop
  have mJ : Measurable J := (mP.comp mZ).prodMk ((mA.comp mZ).prodMk (mC.comp mZ))
  have hca : Inner.inner (𝕜 := ℝ) c a = 0 := (real_inner_comm a c).trans hac
  have hPa (z : E) : A (P z) = 0 := by
    dsimp [A, P]
    simp [inner_sub_right, inner_smul_right, ha, hac]
  have hPc (z : E) : C (P z) = 0 := by
    dsimp [C, P]
    simp [inner_sub_right, inner_smul_right, hc, hca]
  let M : Measure (Fin r → ℝ) := Measure.map G Q
  haveI : IsGaussian M := hGaussian
  haveI : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map hG.aemeasurable
  have hIntG : Integrable G Q := by
    exact (IsGaussian.memLp_two_id (μ := M)).comp_of_map hG.aemeasurable |>.integrable (by norm_num)
  have hMeanDual (L : (Fin r → ℝ) →L[ℝ] ℝ) : (∫ x, L x ∂M) = 0 := by
    rw [integral_map hG.aemeasurable L.continuous.aestronglyMeasurable,
      L.integral_comp_comm hIntG, hMean, map_zero]
  let D := InnerProductSpace.toDualMap ℝ E
  let U := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℝ)).symm
  let B (v : E) : (Fin r → ℝ) →L[ℝ] ℝ := (D v).comp U.toContinuousLinearMap
  have hLp (v : E) : MemLp (fun ω => D v (Z ω)) 2 Q := by
    exact (IsGaussian.memLp_dual (μ := M) (B v) 2 (by norm_num)).comp_of_map hG.aemeasurable
  have hcoord (j : Fin r) : MemLp (fun ω => G ω j) 2 Q := by
    exact (IsGaussian.memLp_dual (μ := M) (ContinuousLinearMap.proj j) 2
      (by norm_num)).comp_of_map hG.aemeasurable
  have hsum (v : E) : (fun ω => D v (Z ω)) =
      ∑ j : Fin r, v.ofLp j • (fun ω => G ω j) := by
    funext ω
    rw [InnerProductSpace.toDualMap_apply_apply, PiLp.inner_apply, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [RCLike.inner_apply]
    change G ω j * v.ofLp j = v.ofLp j * G ω j
    ring
  have hIso (v w : E) : covariance (fun ω => D v (Z ω)) (fun ω => D w (Z ω)) Q =
      Inner.inner (𝕜 := ℝ) v w := by
    have hl (u : E) (j : Fin r) : MemLp (u.ofLp j • (fun ω => G ω j)) 2 Q :=
      (hcoord j).const_smul _
    rw [hsum v, covariance_sum_left (hl v) (hLp w)]
    simp_rw [covariance_smul_left, hsum w, covariance_sum_right (hl w) (hcoord _),
      covariance_smul_right, hCov, Matrix.one_apply]
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [RCLike.inner_apply]
    change v.ofLp j * (∑ i : Fin r, w.ofLp i * (if j = i then 1 else 0)) = w.ofLp j * v.ofLp j
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hChar (v : E) : charFunDual M (B v) =
      Complex.exp (- (Inner.inner (𝕜 := ℝ) v v : ℝ) / 2) := by
    rw [IsGaussian.charFunDual_eq_of_forall_strongDual_eq_zero hMeanDual,
      ← covariance_self (B v).continuous.measurable.aemeasurable,
      covariance_map (B v).continuous.aestronglyMeasurable
        (B v).continuous.aestronglyMeasurable hG.aemeasurable]
    change Complex.exp (- (covariance (fun ω => D v (Z ω)) (fun ω => D v (Z ω)) Q : ℝ) / 2) = _
    rw [hIso]
  have hSym (w z : E) : Inner.inner (𝕜 := ℝ) w (P z) = Inner.inner (𝕜 := ℝ) (P w) z := by
    change Inner.inner (𝕜 := ℝ) w (z - A z • a - C z • c) =
      Inner.inner (𝕜 := ℝ) (w - A w • a - C w • c) z
    simp only [inner_sub_right, inner_sub_left, inner_smul_right, real_inner_smul_left, A, C]
    rw [real_inner_comm a w, real_inner_comm c w]
    ring
  have hQuad (w : E) (t s : ℝ) :
      Inner.inner (𝕜 := ℝ) (P w + t • a + s • c) (P w + t • a + s • c) =
        Inner.inner (𝕜 := ℝ) (P w) (P w) + t ^ 2 + s ^ 2 := by
    have h1 : Inner.inner (𝕜 := ℝ) a (P w) = 0 := hPa w
    have h2 : Inner.inner (𝕜 := ℝ) c (P w) = 0 := hPc w
    have h3 : Inner.inner (𝕜 := ℝ) (P w) a = 0 := (real_inner_comm a (P w)).trans h1
    have h4 : Inner.inner (𝕜 := ℝ) (P w) c = 0 := (real_inner_comm c (P w)).trans h2
    simp only [inner_add_left, inner_add_right, inner_smul_right, real_inner_smul_left,
      h1, h2, h3, h4, hac, hca, real_inner_self_eq_norm_sq a, real_inner_self_eq_norm_sq c, ha, hc]
    ring
  let PP : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (D a).smulRight a - (D c).smulRight c
  let T : E →L[ℝ] (E × ℝ × ℝ) := PP.prod ((D a).prod (D c))
  have hPP (z : E) : PP z = P z := rfl
  have hT (z : E) : T z = (P z, A z, C z) := rfl
  have hRepr (L : StrongDual ℝ ℝ) : charFunDual gamma L = Complex.exp (- (L 1 : ℂ) ^ 2 / 2) := by
    have h : (InnerProductSpace.toDual ℝ ℝ).symm L = L 1 := by
      simpa [RCLike.inner_apply] using (InnerProductSpace.toDual_symm_apply (x := (1 : ℝ)) (y := L))
    rw [← charFun_toDual_symm_eq_charFunDual, h]
    simp [gamma, charFun_gaussianReal] <;> congr 1 <;> ring
  have hJ : Measure.map J Q = H.prod (gamma.prod gamma) := by
    haveI : IsProbabilityMeasure (Measure.map J Q) := Measure.isProbabilityMeasure_map mJ.aemeasurable
    haveI : IsProbabilityMeasure H := Measure.isProbabilityMeasure_map (mP.comp mZ).aemeasurable
    haveI : IsProbabilityMeasure gamma := by dsimp [gamma]; infer_instance
    apply Measure.ext_of_charFunDual
    funext L
    let L₁ := L.comp (ContinuousLinearMap.inl ℝ E (ℝ × ℝ))
    let L₂ := L.comp (ContinuousLinearMap.inr ℝ E (ℝ × ℝ))
    let La := L₂.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
    let Lc := L₂.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
    let w := (InnerProductSpace.toDual ℝ E).symm L₁
    let t := La 1
    let s := Lc 1
    have hL₁ (z : E) : L₁ z = Inner.inner (𝕜 := ℝ) w z :=
      InnerProductSpace.toDual_symm_apply.symm
    have hL (z : E) (x y : ℝ) : L (z, x, y) = L₁ z + x * t + y * s := by
      have heq : (z, x, y) = (z, (0 : ℝ), (0 : ℝ)) +
          x • ((0 : E), (1 : ℝ), (0 : ℝ)) + y • ((0 : E), (0 : ℝ), (1 : ℝ)) := by
        simp
      rw [heq, map_add, map_add, map_smul, map_smul]
      rfl
    let T' := T.comp U.toContinuousLinearMap
    let PP' := PP.comp U.toContinuousLinearMap
    have hmapJ : Measure.map J Q = Measure.map T' M := by
      rw [Measure.map_map T'.continuous.measurable hG]
      rfl
    have hmapH : H = Measure.map PP' M := by
      rw [Measure.map_map PP'.continuous.measurable hG]
      rfl
    have hcompJ : L.comp T' = B (P w + t • a + s • c) := by
      ext x
      change L (T (U x)) = D (P w + t • a + s • c) (U x)
      rw [hT, hL, hL₁, hSym, InnerProductSpace.toDualMap_apply_apply]
      simp only [inner_add_left, real_inner_smul_left, A, C]
      ring
    have hcompH : L₁.comp PP' = B (P w) := by
      ext x
      change L₁ (PP (U x)) = D (P w) (U x)
      rw [hPP, hL₁, hSym, InnerProductSpace.toDualMap_apply_apply]
    rw [hmapJ, charFunDual_map, charFunDual_prod, charFunDual_prod]
    change charFunDual M (L.comp T') = charFunDual H L₁ * (charFunDual gamma La * charFunDual gamma Lc)
    rw [hmapH, charFunDual_map, hcompJ, hcompH, hChar, hChar, hRepr, hRepr, hQuad]
    change Complex.exp (- (↑(Inner.inner (𝕜 := ℝ) (P w) (P w) + t ^ 2 + s ^ 2) : ℂ) / 2) = _
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine ⟨hJ, ?_, ?_⟩
  · change Measure.map (P ∘ Z) Q {h : E | A h = 0 ∧ C h = 0} = 1
    have mS : MeasurableSet {h : E | A h = 0 ∧ C h = 0} :=
      (measurableSet_eq_fun mA measurable_const).inter (measurableSet_eq_fun mC measurable_const)
    rw [Measure.map_apply (mP.comp mZ) mS]
    have hpre : (P ∘ Z) ⁻¹' {h : E | A h = 0 ∧ C h = 0} = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ, iff_true, Function.comp_apply]
      exact ⟨hPa (Z ω), hPc (Z ω)⟩
    rw [hpre]
    simp
  · intro F mF
    let R : E × ℝ × ℝ → E := fun x => x.1 + x.2.1 • a + x.2.2 • c
    have mR : Measurable R := by fun_prop
    have hR (ω : Ω) : R (J ω) = Z ω := by
      change Z ω - A (Z ω) • a - C (Z ω) • c + A (Z ω) • a + C (Z ω) • c = Z ω
      abel
    have eqR : (fun ω => F (Z ω)) = fun ω => (F ∘ R) (J ω) := by
      funext ω
      exact congrArg F (hR ω).symm
    rw [eqR, ← lintegral_map (mF.comp mR) mJ, hJ]
    haveI : IsProbabilityMeasure gamma := by dsimp [gamma]; infer_instance
    rw [lintegral_prod (F ∘ R) (mF.comp mR).aemeasurable]
    congr 1
    funext h
    have mh : Measurable (fun y : ℝ × ℝ => (F ∘ R) (h, y)) :=
      (mF.comp mR).comp (measurable_const.prodMk measurable_id)
    exact lintegral_prod _ mh.aemeasurable
  /- @proof-region region.target-node.session.e60d711b4f7e367f end -/

end Statlib.Imported

