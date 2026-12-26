import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base

namespace PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1
open Proposition1

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1

set_option autoImplicit false in
theorem support_relative_moment_transport_3e76aba4 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n p r : ℕ) (xi : Fin n → Ω → Fin p → ℝ) (delta : ℝ)
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
    (s3 s4 : ℝ) (hdelta : 0 ≤ delta)
    (hmeas : ∀ i : Fin n, Measurable (xi i))
    (henvelope : ∀ i : Fin n, ∀ᵐ omega ∂P, ‖xi i omega‖ ≤ delta)
    (hMom : relativeMoments P xi Sigma s3 s4),
    let B : Matrix (Fin r) (Fin p) ℝ := (Gamma.transpose * Gamma)⁻¹ * Gamma.transpose
    B * Sigma * B.transpose = (1 : Matrix (Fin r) (Fin r) ℝ) →
    (∀ i : Fin n, ∀ᵐ omega ∂P, Matrix.mulVec (Gamma * B) (xi i omega) = xi i omega) →
    let zeta0 : Fin n → Ω → Support r := fun i omega => toSupport Gamma (xi i omega)
    let x : Fin n → Ω → Fin r → ℝ :=
      fun i omega => EuclideanSpace.equiv (Fin r) ℝ (zeta0 i omega)
    let face : Fin (p + p) → Fin n → Ω → ℝ := fun j i omega =>
      ∑ k : Fin r, signedNormal Gamma j k * x i omega k
    let second : Fin n → Matrix (Fin r) (Fin r) ℝ :=
      fun i k l => ∫ omega, x i omega k * x i omega l ∂P
    ∀ j : Fin (p + p),
      let T : Matrix (Fin r) (Fin r) ℝ := fun k l =>
        ∑ i : Fin n, ∫ omega, x i omega k * x i omega l * face j i omega ∂P
      let Q : Matrix (Fin r) (Fin r) ℝ := fun k l =>
        ∑ i : Fin n, ∫ omega, x i omega k * x i omega l * (face j i omega)^2 ∂P
      let Qtilde : Matrix (Fin r) (Fin r) ℝ := fun k l =>
        ∑ i : Fin n, second i k l * (∫ omega, (face j i omega)^2 ∂P)
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin r)) T‖ ≤ s3 ∧
        Matrix.PosSemidef (s4 • (1 : Matrix (Fin r) (Fin r) ℝ) - Q) ∧
        Matrix.PosSemidef (s4 • (1 : Matrix (Fin r) (Fin r) ℝ) - Qtilde) := by
  /- @proof-region region.target-node.session.db543543133b5688 begin -/
  classical
  intro Ω _ P _ n p r xi delta Sigma Gamma s3 s4 hdelta hmeas henvelope hMom
  intro B hwhite hproj zeta0 x face second j T Q Qtilde
  have hx : ∀ i omega, x i omega = B.mulVec (xi i omega) := by
    intro i omega
    exact Matrix.mulVec_mulVec (xi i omega) (Gamma.transpose * Gamma)⁻¹ Gamma.transpose
  obtain ⟨a, e, he, hf⟩ : ∃ (a : Fin p) (e : ℝ), (e = 1 ∨ e = -1) ∧
      ∀ i, ∀ᵐ omega ∂P, face j i omega = e * xi i omega a := by
    refine Fin.addCases (motive := fun j => ∃ (a : Fin p) (e : ℝ),
      (e = 1 ∨ e = -1) ∧ ∀ i, ∀ᵐ omega ∂P, face j i omega = e * xi i omega a) ?_ ?_ j
    · intro a
      refine ⟨a, 1, Or.inl rfl, fun i => ?_⟩
      filter_upwards [hproj i] with omega h
      rw [one_mul, ← h, ← Matrix.mulVec_mulVec, ← hx]
      change (∑ k, signedNormal Gamma (Fin.castAdd p a) k * x i omega k) = _
      simp only [signedNormal, Fin.addCases_left]
      rfl
    · intro a
      refine ⟨a, -1, Or.inr rfl, fun i => ?_⟩
      filter_upwards [hproj i] with omega h
      rw [← h, ← Matrix.mulVec_mulVec, ← hx]
      change (∑ k, signedNormal Gamma (Fin.natAdd p a) k * x i omega k) =
        -1 * (∑ k, Gamma a k * x i omega k)
      simp only [signedNormal, Fin.addCases_right, Pi.neg_apply, neg_mul, one_mul, Finset.sum_neg_distrib]
  let Bdd : (Ω → ℝ) → Prop := fun f => Measurable f ∧ ∃ C : ℝ, ∀ᵐ omega ∂P, ‖f omega‖ ≤ C
  have bi (f : Ω → ℝ) (h : Bdd f) : Integrable f P := by
    obtain ⟨hm, C, hC⟩ := h
    exact (integrable_const C).mono' hm.aestronglyMeasurable hC
  have bc (c : ℝ) : Bdd (fun _ => c) :=
    ⟨measurable_const, ‖c‖, Filter.Eventually.of_forall (fun _ => le_rfl)⟩
  have bm (f g : Ω → ℝ) (h : Bdd f) (h' : Bdd g) : Bdd (fun o => f o * g o) := by
    obtain ⟨hm, C, hC⟩ := h
    obtain ⟨hm', D, hD⟩ := h'
    refine ⟨hm.mul hm', max C 0 * max D 0, ?_⟩
    filter_upwards [hC, hD] with o ho ho'
    rw [norm_mul]
    exact mul_le_mul (ho.trans (le_max_left _ _)) (ho'.trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  have bxi (i : Fin n) (k : Fin p) : Bdd (fun o => xi i o k) := by
    refine ⟨(measurable_pi_apply k).comp (hmeas i), delta, ?_⟩
    filter_upwards [henvelope i] with o ho
    exact (norm_le_pi_norm (xi i o) k).trans ho
  have bs {ι : Type} [Fintype ι] (f : ι → Ω → ℝ) (h : ∀ k, Bdd (f k)) :
      Bdd (fun o => ∑ k, f k o) := by
    choose C hC using fun k => (h k).2
    refine ⟨Finset.measurable_sum _ (fun k _ => (h k).1), ∑ k, C k, ?_⟩
    filter_upwards [Filter.eventually_all.mpr hC] with o ho
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ho k)
  have bx (i : Fin n) (k : Fin r) : Bdd (fun o => x i o k) := by
    simp only [hx]
    change Bdd (fun o => ∑ l : Fin p, B k l * xi i o l)
    exact bs (fun (l : Fin p) o => B k l * xi i o l)
      (fun l => bm (fun _ => B k l) (fun o => xi i o l) (bc (B k l)) (bxi i l))
  have bf (i : Fin n) : Bdd (face j i) :=
    bs (fun (k : Fin r) o => signedNormal Gamma j k * x i o k)
      (fun k => bm (fun _ => signedNormal Gamma j k) (fun o => x i o k)
        (bc (signedNormal Gamma j k)) (bx i k))
  have bpow (f : Ω → ℝ) (hf : Bdd f) : Bdd (fun o => f o ^ 2) := by
    simpa only [pow_two] using bm f f hf hf
  have expand {d : ℕ} (y : Fin n → Ω → Fin d → ℝ)
      (g : Fin n → Ω → ℝ) (c : Fin n → ℝ)
      (hy : ∀ i k, Bdd (fun o => y i o k)) (hg : ∀ i, Bdd (g i)) (v : Fin d → ℝ) :
      quadratic (fun k l => ∑ i, c i * ∫ o, y i o k * y i o l * g i o ∂P) v =
        ∑ i, c i * ∫ o, (v ⬝ᵥ y i o) ^ 2 * g i o ∂P := by
    have hint (i : Fin n) (k l : Fin d) : Integrable (fun o => y i o k * y i o l * g i o) P :=
      bi _ (bm (fun o => y i o k * y i o l) (g i)
        (bm (fun o => y i o k) (fun o => y i o l) (hy i k) (hy i l)) (hg i))
    have H (i : Fin n) : (∫ o, (v ⬝ᵥ y i o)^2 * g i o ∂P) =
        ∑ k, ∑ l, v k * (v l * ∫ o, y i o k * y i o l * g i o ∂P) := by
      have hp (o : Ω) : (v ⬝ᵥ y i o)^2 * g i o =
          ∑ k, ∑ l, v k * (v l * (y i o k * y i o l * g i o)) := by
        simp only [dotProduct, pow_two, Finset.sum_mul, Finset.mul_sum]
        congr 1
        funext k
        congr 1
        funext l
        ring
      simp only [hp]
      have hsum (k : Fin d) : Integrable
          (fun o => ∑ l, v k * (v l * (y i o k * y i o l * g i o))) P := by
        exact integrable_finset_sum _ (fun l _ => ((hint i k l).const_mul (v l)).const_mul (v k))
      rw [integral_finset_sum _ (fun k _ => hsum k)]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_finset_sum _ (fun l _ => ((hint i k l).const_mul (v l)).const_mul (v k))]
      simp only [integral_const_mul]
    simp only [H]
    simp only [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      enter [2, k]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have transport (v : Fin r → ℝ) : ∀ i o,
      v ⬝ᵥ x i o = B.transpose.mulVec v ⬝ᵥ xi i o := by
    intro i o
    rw [hx, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have white (v : Fin r → ℝ) : quadratic Sigma (B.transpose.mulVec v) = v ⬝ᵥ v := by
    change B.transpose.mulVec v ⬝ᵥ Sigma.mulVec (B.transpose.mulVec v) = _
    conv_lhs =>
      arg 1
      rw [Matrix.mulVec_transpose B v]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hwhite, Matrix.one_mulVec]
  have hfs (i : Fin n) : ∀ᵐ o ∂P, face j i o ^ 2 = xi i o a ^ 2 := by
    filter_upwards [hf i] with o ho
    rw [ho]
    rcases he with h | h <;> rw [h] <;> ring
  have moment_bounds (v : Fin r → ℝ) :
      |quadratic T v| ≤ s3 * (v ⬝ᵥ v) ∧
        quadratic Q v ≤ s4 * (v ⬝ᵥ v) ∧ quadratic Qtilde v ≤ s4 * (v ⬝ᵥ v) := by
    let w := B.transpose.mulVec v
    have hv (i : Fin n) (o : Ω) : v ⬝ᵥ x i o = w ⬝ᵥ xi i o := transport v i o
    have hT : quadratic T v = e * quadratic (momentT P xi a) w := by
      have ht := expand x (face j) (fun _ => 1) bx bf v
      simp only [one_mul] at ht
      change quadratic T v = _ at ht
      have hu := expand xi (fun i o => xi i o a) (fun _ => 1) bxi (fun i => bxi i a) w
      simp only [one_mul] at hu
      have hm : quadratic (momentT P xi a) w =
          ∑ i, ∫ o, (w ⬝ᵥ xi i o)^2 * xi i o a ∂P := by
        have eqM : momentT P xi a = (fun k l => ∑ i, ∫ o, xi i o k * xi i o l * xi i o a ∂P) := by
          funext k l
          exact Finset.sum_congr rfl (fun i _ => congrArg _ (funext fun o => by ring))
        rwa [eqM]
      rw [ht, hm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hf i] with o ho
      rw [hv, ho]
      ring
    have hQ : quadratic Q v = quadratic (momentQ P xi a) w := by
      have ht := expand x (fun i o => face j i o ^ 2) (fun _ => 1) bx
        (fun i => bpow (face j i) (bf i)) v
      simp only [one_mul] at ht
      change quadratic Q v = _ at ht
      have hu := expand xi (fun i o => xi i o a ^ 2) (fun _ => 1) bxi
        (fun i => bpow (fun o => xi i o a) (bxi i a)) w
      simp only [one_mul] at hu
      have hm : quadratic (momentQ P xi a) w =
          ∑ i, ∫ o, (w ⬝ᵥ xi i o)^2 * xi i o a ^ 2 ∂P := by
        have eqM : momentQ P xi a = (fun k l => ∑ i, ∫ o, xi i o k * xi i o l * xi i o a ^ 2 ∂P) := by
          funext k l
          exact Finset.sum_congr rfl (fun i _ => congrArg _ (funext fun o => by ring))
        rwa [eqM]
      rw [ht, hm]
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      filter_upwards [hfs i] with o ho
      rw [hv, ho]
    have hQt : quadratic Qtilde v = quadratic (momentQtilde P xi a) w := by
      have ht := expand x (fun _ _ => 1) (fun i => ∫ o, face j i o ^ 2 ∂P) bx
        (fun _ => bc 1) v
      simp only [mul_one] at ht
      have ht' : quadratic Qtilde v =
          ∑ i, (∫ o, face j i o ^ 2 ∂P) * ∫ o, (v ⬝ᵥ x i o)^2 ∂P := by
        have eqM : Qtilde = (fun k l => ∑ i,
            (∫ o, face j i o ^ 2 ∂P) * ∫ o, x i o k * x i o l ∂P) := by
          funext k l
          exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
        rwa [eqM]
      have hu := expand xi (fun _ _ => 1) (fun i => ∫ o, xi i o a ^ 2 ∂P) bxi
        (fun _ => bc 1) w
      simp only [mul_one] at hu
      change quadratic (momentQtilde P xi a) w = _ at hu
      rw [ht', hu]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_congr_ae (hfs i)]
      simp only [hv]
    have habs : |e| = 1 := by rcases he with h | h <;> norm_num [h]
    rw [hT, hQ, hQt, abs_mul, habs, one_mul, ← white v]
    exact hMom.2.2 a w
  have hT : T.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro k l
    change T l k = T k l
    exact Finset.sum_congr rfl (fun i _ => congrArg _ (funext fun o => by ring))
  have hQ : Q.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro k l
    change Q l k = Q k l
    exact Finset.sum_congr rfl (fun i _ => congrArg _ (funext fun o => by ring))
  have hQt : Qtilde.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro k l
    change Qtilde l k = Qtilde k l
    apply Finset.sum_congr rfl
    intro i _
    have hs : second i l k = second i k l := congrArg _ (funext fun o => mul_comm _ _)
    change second i l k * _ = second i k l * _
    rw [hs]
  have psd (M : Matrix (Fin r) (Fin r) ℝ) (hM : M.IsHermitian)
      (hub : ∀ v, quadratic M v ≤ s4 * (v ⬝ᵥ v)) :
      (s4 • (1 : Matrix (Fin r) (Fin r) ℝ) - M).PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨Matrix.IsHermitian.sub ?_ hM, ?_⟩
    · apply Matrix.IsHermitian.ext
      intro k l
      change (s4 • (1 : Matrix (Fin r) (Fin r) ℝ)) l k = _
      simp only [Matrix.smul_apply, Matrix.one_apply, eq_comm (a := l)]
    · intro v
      change 0 ≤ v ⬝ᵥ (s4 • (1 : Matrix (Fin r) (Fin r) ℝ) - M).mulVec v
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul]
      exact sub_nonneg.mpr (hub v)
  refine ⟨?_, psd Q hQ (fun v => (moment_bounds v).2.1),
    psd Qtilde hQt (fun v => (moment_bounds v).2.2)⟩
  let A : Support r →L[ℝ] Support r := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin r)) T
  let b := hT.eigenvectorBasis
  let lam := hT.eigenvalues
  have hA (k : Fin r) : A (b k) = lam k • b k := by
    have hlin : (A : Support r →ₗ[ℝ] Support r) = Matrix.toEuclideanLin T :=
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin T
    change (A : Support r →ₗ[ℝ] Support r) (b k) = _
    rw [hlin, Matrix.toEuclideanLin_apply]
    change WithLp.toLp 2 (T.mulVec (b k).ofLp) = _
    rw [hT.mulVec_eigenvectorBasis k, WithLp.toLp_smul]
  have normvec (u : Support r) : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro k _
    rw [Real.norm_eq_abs]
    rcases le_total 0 (u.ofLp k) with h | h
    · rw [abs_of_nonneg h, pow_two]
    · rw [abs_of_nonpos h]
      ring
  have hl (k : Fin r) : |lam k| ≤ s3 := by
    let v := (b k).ofLp
    have hunit : v ⬝ᵥ v = 1 := by
      change (b k).ofLp ⬝ᵥ (b k).ofLp = _
      rw [normvec, b.norm_eq_one, one_pow]
    have h := (moment_bounds v).1
    change |v ⬝ᵥ T.mulVec v| ≤ _ at h
    rw [hT.mulVec_eigenvectorBasis k, dotProduct_smul] at h
    change |lam k * (v ⬝ᵥ v)| ≤ _ at h
    simpa only [hunit, mul_one] using h
  change ‖A‖ ≤ s3
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hMom.1
  intro u hu
  let d : Support r := WithLp.toLp 2 (fun k => lam k * (b.repr u).ofLp k)
  have hAu : A u = b.repr.symm d := by
    calc
      A u = ∑ k, (b.repr u).ofLp k • (lam k • b k) := by
        calc
          A u = A (∑ k, (b.repr u).ofLp k • b k) := congrArg (fun w => A w) (b.sum_repr u).symm
          _ = _ := by simp only [map_sum, map_smul, hA]
      _ = ∑ k, d.ofLp k • b k := by
        apply Finset.sum_congr rfl
        intro k _
        change (b.repr u).ofLp k • (lam k • b k) =
          (lam k * (b.repr u).ofLp k) • b k
        rw [smul_smul, mul_comm ((b.repr u).ofLp k)]
      _ = b.repr.symm d := by
        simpa only [LinearIsometryEquiv.apply_symm_apply] using b.sum_repr (b.repr.symm d)
  rw [hAu, LinearIsometryEquiv.norm_map]
  apply (sq_le_sq₀ (norm_nonneg _) hMom.1).mp
  have hrepr : ‖b.repr u‖ = 1 := (b.repr.norm_map u).trans hu
  have hs : (∑ k, ‖(b.repr u).ofLp k‖ ^ 2) = 1 := by
    rw [← PiLp.norm_sq_eq_of_L2, hrepr, one_pow]
  calc
    ‖d‖ ^ 2 = ∑ k, ‖lam k * (b.repr u).ofLp k‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ d
    _ ≤ ∑ k, s3 ^ 2 * ‖(b.repr u).ofLp k‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, mul_pow, Real.norm_eq_abs (lam k)]
      exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hMom.1).mpr (hl k)) (sq_nonneg _)
    _ = s3 ^ 2 := by rw [← Finset.mul_sum, hs, mul_one]
  /- @proof-region region.target-node.session.db543543133b5688 end -/

end

end Statlib.Imported

