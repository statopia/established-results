import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base

namespace PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CLTTrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CLTTrial))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem bounded_product_charfun_approx_0280ed67 : ∀ {I : Type*} [Fintype I]
    (M : I → Measure ℝ) [∀ j : I, IsProbabilityMeasure (M j)]
    (B : ℝ) (hB : 0 < B) (hsupport : ∀ j : I, M j (Icc (-B) B) = 1)
    (b : I → ℝ) (t D : ℝ) (hD : 0 ≤ D) (hDOne : D ≤ 1)
    (hsmall : ∀ j : I, 2 * B * |t * b j| ≤ D),
    let nu : Measure (I → ℝ) := Measure.pi M
    let m : I → ℝ := fun j => ∫ x : ℝ, x ∂(M j)
    let v : I → ℝ := fun j => ∫ x : ℝ, (x - m j) ^ (2 : ℕ) ∂(M j)
    let s : ℝ := ∑ j : I, (t * b j) ^ (2 : ℕ) * v j
    ‖(∫ y : I → ℝ,
        Complex.exp (Complex.I * ((t * (∑ j : I, b j * (y j - m j)) : ℝ) : ℂ)) ∂nu) -
      Complex.exp ((-s / 2 : ℝ) : ℂ)‖ ≤ (Real.exp 1 + 1) * D * s := by
  /- @proof-region region.target-node.session.754e2be32fae02ad begin -/
  classical
  intro I _ M _ B hB hsupport b t D hD hDOne hsmall nu m v s
  let X : I → ℝ → ℝ := fun j x => (t * b j) * (x - m j)
  let S : I → ℝ := fun j => ∫ x, X j x ^ 2 ∂(M j)
  let f : I → ℝ → ℂ := fun j x => Complex.exp (Complex.I * (X j x : ℂ))
  let φ : I → ℂ := fun j => ∫ x, f j x ∂(M j)
  let g : I → ℂ := fun j => Complex.exp ((-S j / 2 : ℝ) : ℂ)
  have hsupp : ∀ j, ∀ᵐ x ∂(M j), x ∈ Icc (-B) B := by
    intro j
    rw [ae_iff]
    change M j (Icc (-B) B)ᶜ = 0
    rw [measure_compl measurableSet_Icc (by rw [hsupport]; simp), hsupport]
    simp
  have hident : ∀ j, Integrable (fun x : ℝ => x) (M j) := by
    intro j
    apply Integrable.of_bound (by fun_prop) B
    filter_upwards [hsupp j] with x hx
    exact abs_le.mpr hx
  have hm : ∀ j, |m j| ≤ B := by
    intro j
    change ‖∫ x : ℝ, x ∂(M j)‖ ≤ B
    refine (norm_integral_le_integral_norm (fun x : ℝ => x)).trans ?_
    calc
      (∫ x : ℝ, ‖x‖ ∂(M j)) ≤ ∫ _ : ℝ, B ∂(M j) := by
        apply integral_mono_ae (hident j).norm (by fun_prop)
        filter_upwards [hsupp j] with x hx
        exact abs_le.mpr hx
      _ = B := by simp
  have hX : ∀ j, ∀ᵐ x ∂(M j), |X j x| ≤ D := by
    intro j
    filter_upwards [hsupp j] with x hx
    have hsub : |x - m j| ≤ 2 * B := by
      have := (abs_le.mp (hm j))
      exact abs_le.mpr ⟨by linarith [hx.1, this.2], by linarith [hx.2, this.1]⟩
    calc
      |X j x| = |t * b j| * |x - m j| := abs_mul _ _
      _ ≤ |t * b j| * (2 * B) := mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
      _ ≤ D := by rw [mul_comm]; exact hsmall j
  have hXi : ∀ j, Integrable (X j) (M j) := by
    intro j
    exact Integrable.of_bound (by dsimp [X]; fun_prop) D (hX j)
  have hX2i : ∀ j, Integrable (fun x => X j x ^ 2) (M j) := by
    intro j
    apply Integrable.of_bound (by dsimp [X]; fun_prop) (D ^ 2)
    filter_upwards [hX j] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    gcongr
  have hmean : ∀ j, (∫ x, X j x ∂(M j)) = 0 := by
    intro j
    simp [X, integral_const_mul, integral_sub (hident j) (show Integrable (fun _ : ℝ => m j) (M j) by fun_prop), m]
  have hSnonneg : ∀ j, 0 ≤ S j := by
    intro j
    exact integral_nonneg (fun x => sq_nonneg (X j x))
  have hSle : ∀ j, S j ≤ D ^ 2 := by
    intro j
    calc
      S j ≤ ∫ _ : ℝ, D ^ 2 ∂(M j) := by
        apply integral_mono_ae (hX2i j) (by fun_prop)
        filter_upwards [hX j] with x hx
        rw [← sq_abs (X j x)]
        gcongr
      _ = D ^ 2 := by simp
  have hsum : (∑ j, S j) = s := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [S, X, mul_pow, integral_const_mul, v]
  have hfNorm : ∀ j x, ‖f j x‖ = 1 := by
    intro j x
    dsimp only [f]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hfi : ∀ j, Integrable (f j) (M j) := by
    intro j
    apply Integrable.of_bound (by dsimp [f, X]; fun_prop) 1
    exact ae_of_all _ (fun x => (hfNorm j x).le)
  have hφNorm : ∀ j, ‖φ j‖ ≤ 1 := by
    intro j
    refine (norm_integral_le_integral_norm (f j)).trans ?_
    simp [hfNorm]
  have hgNorm : ∀ j, ‖g j‖ ≤ 1 := by
    intro j
    dsimp only [g]
    rw [Complex.norm_exp_ofReal, Real.exp_le_one_iff]
    linarith [hSnonneg j]
  let P : ℝ → ℂ := fun u => 1 + Complex.I * (u : ℂ) + (-(1 / 2) : ℂ) * ((u ^ 2 : ℝ) : ℂ)
  have hTaylor : ∀ u : ℝ, |u| ≤ 1 → ‖Complex.exp (Complex.I * (u : ℂ)) - P u‖ ≤ Real.exp 1 * |u| ^ 3 := by
    intro u hu
    let z : ℂ := Complex.I * (u : ℂ)
    have hz : ‖z‖ = |u| := by
      simp [z, Complex.norm_real, Real.norm_eq_abs]
    have hP : (∑ k ∈ Finset.range 3, z ^ k / (k.factorial : ℂ)) = P u := by
      have hz2 : z ^ 2 = -((u : ℂ) ^ 2) := by
        rw [show z = Complex.I * (u : ℂ) from rfl, mul_pow, Complex.I_sq]
        ring
      rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0]
      norm_num [P, hz2, Complex.ofReal_pow]
      dsimp only [z]
      ring
    calc
      ‖Complex.exp z - P u‖ ≤ ‖z‖ ^ 3 * Real.exp ‖z‖ := by
        rw [← hP]
        exact Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
      _ ≤ Real.exp 1 * |u| ^ 3 := by
        rw [hz, mul_comm (Real.exp 1)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (by positivity)
  have hpoly : ∀ j, Integrable (fun x => P (X j x)) (M j) ∧
      (∫ x, P (X j x) ∂(M j)) = ((1 - S j / 2 : ℝ) : ℂ) := by
    intro j
    have hi : Integrable (fun x => Complex.I * (X j x : ℂ)) (M j) :=
      ((hXi j).ofReal (𝕜 := ℂ)).const_mul Complex.I
    have hq : Integrable (fun x => (-(1 / 2) : ℂ) * ((X j x ^ 2 : ℝ) : ℂ)) (M j) :=
      ((hX2i j).ofReal (𝕜 := ℂ)).const_mul _
    refine ⟨((integrable_const (1 : ℂ)).add hi).add hq, ?_⟩
    dsimp only [P]
    have hi' : Integrable (fun x => (1 : ℂ) + Complex.I * (X j x : ℂ)) (M j) :=
      (integrable_const (1 : ℂ)).add hi
    rw [integral_add hi' hq, integral_add (integrable_const (1 : ℂ)) hi]
    rw [integral_const_mul, integral_const_mul]
    have hcastMean : (∫ x, (X j x : ℂ) ∂(M j)) = ((∫ x, X j x ∂(M j) : ℝ) : ℂ) := integral_ofReal
    have hcastSq : (∫ x, ((X j x ^ 2 : ℝ) : ℂ) ∂(M j)) = (S j : ℂ) := integral_ofReal
    rw [hcastMean, hcastSq, hmean]
    push_cast
    simp
    ring
  have hφPoly : ∀ j, ‖φ j - ((1 - S j / 2 : ℝ) : ℂ)‖ ≤ Real.exp 1 * D * S j := by
    intro j
    rw [← (hpoly j).2, show φ j = ∫ x, f j x ∂(M j) from rfl,
      ← integral_sub (hfi j) (hpoly j).1]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      (∫ x, ‖f j x - P (X j x)‖ ∂(M j)) ≤ ∫ x, (Real.exp 1 * D) * X j x ^ 2 ∂(M j) := by
        apply integral_mono_ae ((hfi j).sub (hpoly j).1).norm ((hX2i j).const_mul _)
        filter_upwards [hX j] with x hx
        refine (hTaylor (X j x) (hx.trans hDOne)).trans ?_
        rw [pow_succ, ← sq_abs (X j x)]
        calc
          Real.exp 1 * (|X j x| ^ 2 * |X j x|) ≤ Real.exp 1 * (|X j x| ^ 2 * D) := by gcongr
          _ = Real.exp 1 * D * |X j x| ^ 2 := by ring
      _ = _ := integral_const_mul _ _
  have hPolyG : ∀ j, ‖((1 - S j / 2 : ℝ) : ℂ) - g j‖ ≤ D * S j := by
    intro j
    have hSD : S j ≤ D := (hSle j).trans (by nlinarith [mul_nonneg hD (sub_nonneg.mpr hDOne)])
    have hq0 : 0 ≤ S j / 2 := by linarith [hSnonneg j]
    have hqD : S j / 2 ≤ D := by linarith
    have habs : |(-S j / 2)| ≤ 1 := by
      rw [abs_of_nonpos (by linarith : -S j / 2 ≤ 0)]
      linarith
    have hcast : ((1 - S j / 2 : ℝ) : ℂ) - g j =
        ((1 - S j / 2 - Real.exp (-S j / 2) : ℝ) : ℂ) := by simp [g]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    calc
      |1 - S j / 2 - Real.exp (-S j / 2)| = |Real.exp (-S j / 2) - 1 - (-S j / 2)| := by
        rw [← abs_neg (Real.exp (-S j / 2) - 1 - (-S j / 2))]
        congr 1
        ring
      _ ≤ (-S j / 2) ^ 2 := Real.abs_exp_sub_one_sub_id_le habs
      _ ≤ D * S j := by
        have hp := mul_le_mul hqD (show S j / 2 ≤ S j by linarith) hq0 hD
        nlinarith
  have hErr : ∀ j, ‖φ j - g j‖ ≤ (Real.exp 1 + 1) * D * S j := by
    intro j
    calc
      ‖φ j - g j‖ ≤ ‖φ j - ((1 - S j / 2 : ℝ) : ℂ)‖ + ‖((1 - S j / 2 : ℝ) : ℂ) - g j‖ := by
        convert norm_add_le (φ j - ((1 - S j / 2 : ℝ) : ℂ)) (((1 - S j / 2 : ℝ) : ℂ) - g j) using 1 <;> abel
      _ ≤ Real.exp 1 * D * S j + D * S j := add_le_add (hφPoly j) (hPolyG j)
      _ = _ := by ring
  have hprodφ : (∫ y : I → ℝ,
      Complex.exp (Complex.I * ((t * (∑ j : I, b j * (y j - m j)) : ℝ) : ℂ)) ∂nu) = ∏ j, φ j := by
    have hpoint (y : I → ℝ) :
        Complex.exp (Complex.I * ((t * (∑ j : I, b j * (y j - m j)) : ℝ) : ℂ)) = ∏ j, f j (y j) := by
      have hxsum : t * (∑ j : I, b j * (y j - m j)) = ∑ j, X j (y j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        exact (mul_assoc t (b j) (y j - m j)).symm
      rw [hxsum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    simp_rw [hpoint]
    exact integral_fintype_prod_eq_prod f
  have hprodg : (∏ j, g j) = Complex.exp ((-s / 2 : ℝ) : ℂ) := by
    dsimp only [g]
    rw [← Complex.exp_sum, ← Complex.ofReal_sum, ← Finset.sum_div, Finset.sum_neg_distrib, hsum]
  have hgProdNorm (u : Finset I) : ‖∏ j ∈ u, g j‖ ≤ 1 := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert k w hk hw =>
      rw [Finset.prod_insert hk, norm_mul]
      exact mul_le_one₀ (hgNorm k) (norm_nonneg _) hw
  have htele (u : Finset I) : ‖(∏ j ∈ u, φ j) - (∏ j ∈ u, g j)‖ ≤ ∑ j ∈ u, ‖φ j - g j‖ := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hu := hgProdNorm u
      calc
        ‖φ a * (∏ j ∈ u, φ j) - g a * (∏ j ∈ u, g j)‖ =
            ‖(φ a - g a) * (∏ j ∈ u, g j) + φ a * ((∏ j ∈ u, φ j) - (∏ j ∈ u, g j))‖ := by
          congr 1
          ring
        _ ≤ ‖(φ a - g a) * (∏ j ∈ u, g j)‖ + ‖φ a * ((∏ j ∈ u, φ j) - (∏ j ∈ u, g j))‖ := norm_add_le _ _
        _ ≤ ‖φ a - g a‖ + ∑ j ∈ u, ‖φ j - g j‖ := by
          rw [norm_mul, norm_mul]
          have hright : ‖φ a‖ * ‖(∏ j ∈ u, φ j) - (∏ j ∈ u, g j)‖ ≤
              ‖(∏ j ∈ u, φ j) - (∏ j ∈ u, g j)‖ := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hφNorm a)
              (norm_nonneg ((∏ j ∈ u, φ j) - (∏ j ∈ u, g j)))
          exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (norm_nonneg (φ a - g a)))
            (hright.trans ih)
  rw [hprodφ, ← hprodg]
  calc
    ‖(∏ j, φ j) - ∏ j, g j‖ ≤ ∑ j, ‖φ j - g j‖ := htele Finset.univ
    _ ≤ ∑ j, (Real.exp 1 + 1) * D * S j := Finset.sum_le_sum (fun j _ => hErr j)
    _ = (Real.exp 1 + 1) * D * s := by rw [← Finset.mul_sum, hsum]
  /- @proof-region region.target-node.session.754e2be32fae02ad end -/

end

end Statlib.Imported

