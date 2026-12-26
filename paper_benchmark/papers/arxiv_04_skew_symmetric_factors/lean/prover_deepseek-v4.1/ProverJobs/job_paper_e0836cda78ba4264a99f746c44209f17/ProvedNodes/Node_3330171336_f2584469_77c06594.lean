import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base

namespace PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem positive_real_cutoff_admissible_f2584469 : ∃ Nc : ℕ, 3 ≤ Nc ∧
      ∀ N : ℕ, Nc ≤ N →
        let S : Matrix (Fin N) (Fin N) ℂ :=
          Matrix.of fun i j =>
            if i = j then 0 else (((N - 1 : ℕ) : ℂ)⁻¹)
        let r : ℂ → ℂ := fun w =>
          (-w + Complex.sqrt (w ^ 2 - 4)) / (2 : ℂ)
        let Gamma : ℂ → ℝ := fun w =>
          sSup {x : ℝ |
            ∃ u : Fin N → ℂ,
              (∑ j : Fin N, u j) = 0 ∧ ‖u‖ = 1 ∧
                x = ‖(((1 : Matrix (Fin N) (Fin N) ℂ) - (r w) ^ 2 • S)⁻¹).mulVec u‖}
        ∀ E : ℝ, 0 ≤ E → E ≤ ((19 : ℝ) / 2) →
          let A : Set ℝ :=
            {eta' : ℝ |
              0 < eta' ∧
                ∀ t : ℝ, eta' ≤ t → t ≤ 10 →
                  ((((N - 1 : ℕ) : ℝ) * eta')⁻¹) ≤
                    min
                      ((((N - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 10)) /
                        (Gamma ((E : ℂ) + (t : ℂ) * Complex.I)) ^ 3)
                      ((((N - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 5)) /
                        ((Gamma ((E : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
                          (r ((E : ℂ) + (t : ℂ) * Complex.I)).im))}
          ∀ eta : ℝ,
            (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ eta →
            eta ≤ ((19 : ℝ) / 2) →
              eta ∈ A ∧ sInf A ≤ eta := by
  /- @proof-region region.target-node.session.4c41b39225e59859 begin -/
  refine ⟨1048576, by norm_num, ?_⟩
  intro N hN
  dsimp only
  intro E hE0 hEhi
  intro eta heta_low heta_high
  have heta_pos : 0 < eta := by
    refine lt_of_lt_of_le ?_ heta_low
    exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have sqrt_sq_general : ∀ z : ℂ, (Complex.sqrt z) ^ 2 = z := by
    intro z
    let A : ℝ := Real.sqrt ((‖z‖ + z.re) / 2)
    let B : ℝ := Real.sqrt ((‖z‖ - z.re) / 2)
    let s : ℝ := if 0 ≤ z.im then 1 else -1
    have hre := abs_le.mp (Complex.abs_re_le_norm z)
    have hAarg : 0 ≤ (‖z‖ + z.re) / 2 := by linarith [hre.1, hre.2]
    have hBarg : 0 ≤ (‖z‖ - z.re) / 2 := by linarith [hre.1, hre.2]
    have hA2 : A ^ 2 = (‖z‖ + z.re) / 2 := by
      dsimp [A]
      rw [Real.sq_sqrt hAarg]
    have hB2 : B ^ 2 = (‖z‖ - z.re) / 2 := by
      dsimp [B]
      rw [Real.sq_sqrt hBarg]
    have hA0 : 0 ≤ A := by dsimp [A]; exact Real.sqrt_nonneg _
    have hB0 : 0 ≤ B := by dsimp [B]; exact Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 1 := by
      dsimp [s]
      split_ifs <;> norm_num
    have hABsq : (2 * A * B) ^ 2 = z.im ^ 2 := by
      have hnorm : ‖z‖ ^ 2 = Complex.normSq z := Complex.sq_norm z
      have hn : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
      nlinarith [hA2, hB2, hnorm, hn]
    have hAB0 : 0 ≤ 2 * A * B := by
      have hAB : 0 ≤ A * B := mul_nonneg hA0 hB0
      nlinarith
    have hABeq_aux : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 = y ^ 2 → x = y := by
      intro x y hx hy hsq
      have hprod : (x - y) * (x + y) = 0 := by nlinarith
      rcases mul_eq_zero.mp hprod with h | h
      · linarith
      · have hx0 : x = 0 := by linarith
        have hy0 : y = 0 := by linarith
        linarith
    have hsAB : s * (2 * A * B) = z.im := by
      dsimp [s]
      by_cases him : 0 ≤ z.im
      · simp [him]
        exact hABeq_aux hAB0 him hABsq
      · have hneg : z.im < 0 := lt_of_not_ge him
        have hneg0 : 0 ≤ -z.im := by linarith
        have heq : 2 * A * B = -z.im := by
          apply hABeq_aux hAB0 hneg0
          nlinarith [hABsq]
        simp [him]
        linarith
    have hsqrt_eq : Complex.sqrt z = (A : ℂ) + (s : ℂ) * (B : ℂ) * Complex.I := by
      rw [Complex.sqrt_eq_real_add_ite]
      by_cases h : 0 ≤ z.im <;> simp [A, B, s, h]
    rw [hsqrt_eq]
    apply Complex.ext
    · simp [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
      nlinarith [hA2, hB2, hs2]
    · simp [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
      nlinarith [hsAB]
  set S : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j => if i = j then 0 else (((N - 1 : ℕ) : ℂ)⁻¹) with hS
  set r : ℂ → ℂ := fun w =>
    (-w + Complex.sqrt (w ^ 2 - 4)) / (2 : ℂ) with hr
  set Gamma : ℂ → ℝ := fun w =>
    sSup {x : ℝ |
      ∃ u : Fin N → ℂ,
        (∑ j : Fin N, u j) = 0 ∧ ‖u‖ = 1 ∧
          x = ‖(((1 : Matrix (Fin N) (Fin N) ℂ) - (r w) ^ 2 • S)⁻¹).mulVec u‖} with hGamma
  set A : Set ℝ :=
    {eta' : ℝ |
      0 < eta' ∧
        ∀ t : ℝ, eta' ≤ t → t ≤ 10 →
          ((((N - 1 : ℕ) : ℝ) * eta')⁻¹) ≤
            min
              ((((N - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 10)) /
                (Gamma ((E : ℂ) + (t : ℂ) * Complex.I)) ^ 3)
              ((((N - 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 5)) /
                ((Gamma ((E : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
                  (r ((E : ℂ) + (t : ℂ) * Complex.I)).im))} with hA
  have r_basic : ∀ E t : ℝ, 0 ≤ E → 0 < t →
      0 < (r ((E : ℂ) + (t : ℂ) * Complex.I)).im ∧
      (r ((E : ℂ) + (t : ℂ) * Complex.I)).im < 1 ∧
      ‖r ((E : ℂ) + (t : ℂ) * Complex.I)‖ < 1 := by
    intro E t hE ht
    let w : ℂ := (E : ℂ) + (t : ℂ) * Complex.I
    let z : ℂ := w ^ 2 - 4
    have hw_im : w.im = t := by
      dsimp [w]
      simp
    have hz_re : z.re = E ^ 2 - t ^ 2 - 4 := by
      dsimp [z, w]
      simp [pow_two, Complex.mul_re, Complex.mul_im]
    have hz_im : z.im = 2 * E * t := by
      dsimp [z, w]
      simp [pow_two, Complex.mul_re, Complex.mul_im]
      ring
    have hz_im_nonneg : 0 ≤ z.im := by
      rw [hz_im]
      positivity
    have hQnorm : ‖z‖ ^ 2 = (E ^ 2 + t ^ 2 - 4) ^ 2 + 16 * t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]
      ring
    have hQ_lt_norm : E ^ 2 + t ^ 2 - 4 < ‖z‖ := by
      have hz_norm_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
      have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht
      have hsq_gt : (E ^ 2 + t ^ 2 - 4) ^ 2 < ‖z‖ ^ 2 := by
        rw [hQnorm]
        nlinarith
      by_cases hQ : E ^ 2 + t ^ 2 - 4 ≤ 0
      · have hnorm_ne0 : ‖z‖ ≠ 0 := by
          intro h0
          rw [h0] at hsq_gt
          nlinarith [sq_nonneg (E ^ 2 + t ^ 2 - 4)]
        have hnorm_pos : 0 < ‖z‖ :=
          lt_of_le_of_ne hz_norm_nonneg (Ne.symm hnorm_ne0)
        linarith
      · have hQpos : 0 < E ^ 2 + t ^ 2 - 4 := lt_of_not_ge hQ
        by_contra hle
        push_neg at hle
        have hsqle : ‖z‖ ^ 2 ≤ (E ^ 2 + t ^ 2 - 4) ^ 2 := by
          have h1 : 0 ≤ (E ^ 2 + t ^ 2 - 4) - ‖z‖ := by linarith
          have h2 : 0 ≤ (E ^ 2 + t ^ 2 - 4) + ‖z‖ := by linarith
          have hprod : 0 ≤ ((E ^ 2 + t ^ 2 - 4) - ‖z‖) *
              ((E ^ 2 + t ^ 2 - 4) + ‖z‖) := mul_nonneg h1 h2
          nlinarith
        linarith
    have hsqrt_im_eq : (Complex.sqrt z).im =
        Real.sqrt ((‖z‖ - z.re) / 2) := by
      rw [Complex.sqrt_eq_real_add_ite]
      simp [hz_im_nonneg]
    have hrad_nonneg : 0 ≤ (‖z‖ - z.re) / 2 := by
      have hre_le := Complex.re_le_norm z
      linarith
    have hsqrt_im_sq : ((Complex.sqrt z).im) ^ 2 = (‖z‖ - z.re) / 2 := by
      rw [hsqrt_im_eq, Real.sq_sqrt hrad_nonneg]
    have hrad_gt : t ^ 2 < (‖z‖ - z.re) / 2 := by
      rw [hz_re]
      linarith
    have hsqrt_im_gt_t : t < (Complex.sqrt z).im := by
      have hb0 : 0 ≤ (Complex.sqrt z).im := by
        rw [hsqrt_im_eq]
        exact Real.sqrt_nonneg _
      have hb_sq_gt : t ^ 2 < ((Complex.sqrt z).im) ^ 2 := by
        rw [hsqrt_im_sq]
        exact hrad_gt
      by_contra hle
      push_neg at hle
      have hprod : 0 ≤ (t - (Complex.sqrt z).im) * (t + (Complex.sqrt z).im) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hr_w : r w = (-w + Complex.sqrt z) / (2 : ℂ) := by
      rw [hr]
    have hdiv_im : ((-w + Complex.sqrt z) / (2 : ℂ)).im =
        ((-w + Complex.sqrt z).im) / 2 := by
      rw [div_eq_mul_inv, Complex.mul_im]
      have hinv_re : ((2 : ℂ)⁻¹).re = (1 : ℝ) / 2 := by
        rw [Complex.inv_re]
        norm_num [Complex.normSq_apply]
      have hinv_im : ((2 : ℂ)⁻¹).im = 0 := by
        rw [Complex.inv_im]
        norm_num [Complex.normSq_apply]
      rw [hinv_re, hinv_im]
      ring
    have hr_im_pos : 0 < (r w).im := by
      rw [hr_w, hdiv_im]
      simp [Complex.add_im, Complex.neg_im, hw_im]
      linarith
    have hroot : (r w) ^ 2 + w * r w + 1 = 0 := by
      rw [hr_w]
      have hsq : (Complex.sqrt z) ^ 2 = z := sqrt_sq_general z
      dsimp [z] at hsq ⊢
      linear_combination (1 / 4 : ℂ) * hsq
    have hr_ne0 : r w ≠ 0 := by
      intro h0
      have := hroot
      rw [h0] at this
      norm_num at this
    have hw_formula : w = -(r w + (r w)⁻¹) := by
      field_simp [hr_ne0]
      linear_combination hroot
    have hw_im_eq : t = -((r w).im + (r w)⁻¹.im) := by
      have h := congrArg Complex.im hw_formula
      simpa [w, Complex.neg_im, Complex.add_im] using h
    have hrel : t = (r w).im * (1 / Complex.normSq (r w) - 1) := by
      rw [Complex.inv_im] at hw_im_eq
      have hqne : Complex.normSq (r w) ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hr_ne0)
      field_simp [hqne] at hw_im_eq ⊢
      ring_nf at hw_im_eq ⊢
      exact hw_im_eq
    have hqpos : 0 < Complex.normSq (r w) := Complex.normSq_pos.mpr hr_ne0
    have hcoef_pos : 0 < 1 / Complex.normSq (r w) - 1 := by
      by_contra hle
      push_neg at hle
      have hnonpos : (r w).im * (1 / Complex.normSq (r w) - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr_im_pos) hle
      rw [← hrel] at hnonpos
      linarith
    have hnormSq_lt : Complex.normSq (r w) < 1 := by
      have hmul : 0 < Complex.normSq (r w) * (1 / Complex.normSq (r w) - 1) :=
        mul_pos hqpos hcoef_pos
      have hqne : Complex.normSq (r w) ≠ 0 := ne_of_gt hqpos
      field_simp [hqne] at hmul
      linarith
    have hrnorm_lt : ‖r w‖ < 1 := by
      have hsq_lt : ‖r w‖ ^ 2 < 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        exact hnormSq_lt
      by_contra hle
      push_neg at hle
      have hprod : 0 ≤ (‖r w‖ - 1) * (‖r w‖ + 1) :=
        mul_nonneg (by linarith) (by linarith [norm_nonneg (r w)])
      nlinarith
    have him_lt : (r w).im < 1 := by
      have h1 : (r w).im ≤ |(r w).im| := le_abs_self _
      have h2 : |(r w).im| ≤ ‖r w‖ := Complex.abs_im_le_norm (r w)
      linarith
    exact ⟨hr_im_pos, him_lt, hrnorm_lt⟩
  let a : ℂ := (((N - 1 : ℕ) : ℂ))⁻¹
  let J : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun _ _ => (1 : ℂ)
  have hJ2 : J * J = (N : ℂ) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  have hS_J : S = a • (J - (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    ext i j
    rw [hS]
    by_cases hij : i = j <;> simp [a, J, hij]
  have hJ_mulVec_zero : ∀ u : Fin N → ℂ, (∑ j : Fin N, u j) = 0 →
      J.mulVec u = 0 := by
    intro u hu
    ext i
    simp [J, Matrix.mulVec, dotProduct, hu]
  have hS_mulVec_zero : ∀ u : Fin N → ℂ, (∑ j : Fin N, u j) = 0 →
      S.mulVec u = (-a) • u := by
    intro u hu
    rw [hS_J, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      hJ_mulVec_zero u hu, zero_sub]
    simp
  have hex_u : ∃ u : Fin N → ℂ, (∑ j : Fin N, u j) = 0 ∧ ‖u‖ = 1 := by
    let j0 : Fin N := ⟨0, by omega⟩
    let j1 : Fin N := ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := by
      intro h
      have hv := congrArg Fin.val h
      simp [j0, j1] at hv
    let v : Fin N → ℂ := Pi.single j0 (1 : ℂ) - Pi.single j1 (1 : ℂ)
    have hv_ne : v ≠ 0 := by
      intro h0
      have hv0 := congrFun h0 j0
      simp [v, j0, j1, hj01, Ne.symm hj01] at hv0
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv_sum : ∑ j : Fin N, v j = 0 := by
      simp [v, Pi.single_apply, hj01, Ne.symm hj01]
    let u : Fin N → ℂ := ((‖v‖)⁻¹ : ℝ) • v
    refine ⟨u, ?_, ?_⟩
    · dsimp [u]
      rw [← Finset.mul_sum, hv_sum, mul_zero]
    · dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_norm_pos]
      field_simp [ne_of_gt hv_norm_pos]
  have Gamma_bounds : ∀ E t : ℝ, 0 ≤ E → 0 < t →
      0 < Gamma ((E : ℂ) + (t : ℂ) * Complex.I) ∧
      Gamma ((E : ℂ) + (t : ℂ) * Complex.I) ≤ 2 := by
    intro E t hE ht
    let w : ℂ := (E : ℂ) + (t : ℂ) * Complex.I
    obtain ⟨hrpos, hrimlt, hrnormlt⟩ := r_basic E t hE ht
    let c : ℂ := (r w) ^ 2
    let α : ℂ := 1 + c * a
    let δ : ℂ := 1 - c
    let γ : ℂ := c * a
    let A0 : Matrix (Fin N) (Fin N) ℂ := (1 : Matrix (Fin N) (Fin N) ℂ) - c • S
    let B0 : Matrix (Fin N) (Fin N) ℂ :=
      α⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) + (γ * (α * δ)⁻¹) • J
    have hc_norm_lt : ‖c‖ < 1 := by
      have hc_eq : ‖c‖ = ‖r w‖ ^ 2 := by
        dsimp [c]
        rw [norm_pow]
      rw [hc_eq]
      have hrn : 0 ≤ ‖r w‖ := norm_nonneg _
      by_contra hle
      push_neg at hle
      have h1 : 0 < 1 - ‖r w‖ := by linarith
      have h2 : 0 < 1 + ‖r w‖ := by linarith
      have hprod : 0 < (1 - ‖r w‖) * (1 + ‖r w‖) := mul_pos h1 h2
      nlinarith
    have hδ_ne : δ ≠ 0 := by
      intro h0
      dsimp [δ] at h0
      have hc1 : c = 1 := (sub_eq_zero.mp h0).symm
      have : ‖c‖ = 1 := by rw [hc1]; simp
      linarith
    have hNm1_ge2 : (2 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ N - 1)
    have hNm1_pos : 0 < ((N - 1 : ℕ) : ℝ) := by linarith
    have hnorm_a : ‖a‖ = (((N - 1 : ℕ) : ℝ))⁻¹ := by
      dsimp [a]
      rw [norm_inv]
      congr 1
      simp
    have hnorm_a_le : ‖a‖ ≤ (1 / 2 : ℝ) := by
      rw [hnorm_a]
      by_contra hle
      push_neg at hle
      have hqne : ((N - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hNm1_pos
      field_simp [hqne] at hle
      nlinarith
    have hca_norm_le : ‖c * a‖ ≤ (1 / 2 : ℝ) := by
      rw [norm_mul]
      have h1 : ‖c‖ ≤ 1 := le_of_lt hc_norm_lt
      have h2 : 0 ≤ ‖a‖ := norm_nonneg _
      have h3 : 0 ≤ ‖c‖ := norm_nonneg _
      nlinarith
    have hα_norm_ge : (1 / 2 : ℝ) ≤ ‖α‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-(c * a))
      rw [norm_one, norm_neg, sub_neg_eq_add] at htri
      dsimp [α]
      linarith
    have hα_ne : α ≠ 0 := by
      intro h0
      have : ‖α‖ = 0 := by rw [h0]; simp
      linarith
    have hNm1c_ne : (((N - 1 : ℕ) : ℂ)) ≠ 0 := by
      exact_mod_cast (by omega : N - 1 ≠ 0)
    have hNc : (N : ℂ) = ((N - 1 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (by omega : N = (N - 1) + 1)
    have hδeq : δ = α - γ * (N : ℂ) := by
      dsimp [δ, α, γ, a]
      rw [hNc]
      field_simp [hNm1c_ne]
      ring
    have hA_form : A0 = α • (1 : Matrix (Fin N) (Fin N) ℂ) - γ • J := by
      dsimp [A0, α, γ]
      rw [hS_J, smul_smul, smul_sub, add_smul, one_smul]
      abel
    have hcoef : α * (γ * (α * δ)⁻¹) - γ * α⁻¹ -
        γ * (γ * (α * δ)⁻¹) * (N : ℂ) = 0 := by
      have hαδ_ne : α * δ ≠ 0 := mul_ne_zero hα_ne hδ_ne
      field_simp [hαδ_ne, hα_ne]
      rw [hδeq]
      ring
    have hAB : A0 * B0 = 1 := by
      rw [hA_form]
      dsimp [B0]
      rw [sub_mul, mul_add, mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        hJ2, smul_smul]
      rw [inv_mul_cancel₀ hα_ne, one_smul]
      have hcoef2 : γ * (α * δ)⁻¹ * α -
          (α⁻¹ * γ + γ * (α * δ)⁻¹ * (γ * (N : ℂ))) = 0 := by
        linear_combination hcoef
      rw [← add_smul, add_sub_assoc, ← sub_smul, hcoef2, zero_smul, add_zero]
    have hA0_inv : A0⁻¹ = B0 := Matrix.inv_eq_right_inv hAB
    have hA0_mulVec : ∀ u : Fin N → ℂ, (∑ j : Fin N, u j) = 0 →
        A0.mulVec u = α • u := by
      intro u hu
      dsimp [A0]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        hS_mulVec_zero u hu]
      rw [neg_smul, smul_neg, smul_smul, sub_neg_eq_add]
      dsimp [α]
      rw [add_smul, one_smul]
    have h_inv_action : ∀ u : Fin N → ℂ, (∑ j : Fin N, u j) = 0 → ‖u‖ = 1 →
        A0⁻¹.mulVec u = α⁻¹ • u := by
      intro u hu hun
      rw [hA0_inv]
      dsimp [B0]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hJ_mulVec_zero u hu]
      simp
    have hαinv_norm_le : ‖α⁻¹‖ ≤ (2 : ℝ) := by
      rw [norm_inv]
      have hpos : 0 < ‖α‖ := by linarith
      have h := mul_le_mul_of_nonneg_right hα_norm_ge (inv_nonneg.mpr (le_of_lt hpos))
      rw [mul_inv_cancel₀ (ne_of_gt hpos)] at h
      linarith
    let Bset : Set ℝ :=
      {x : ℝ | ∃ u : Fin N → ℂ,
        (∑ j : Fin N, u j) = 0 ∧ ‖u‖ = 1 ∧ x = ‖(A0⁻¹).mulVec u‖}
    have hGamma_eq : Gamma w = sSup Bset := by
      rw [hGamma]
    have hle2 : ∀ x ∈ Bset, x ≤ (2 : ℝ) := by
      rintro x ⟨u, hu, hun, rfl⟩
      rw [h_inv_action u hu hun, norm_smul, hun, mul_one]
      exact hαinv_norm_le
    obtain ⟨u0, hu0sum, hu0norm⟩ := hex_u
    let x0 : ℝ := ‖(A0⁻¹).mulVec u0‖
    have hx0_mem : x0 ∈ Bset := ⟨u0, hu0sum, hu0norm, rfl⟩
    have hx0_pos : 0 < x0 := by
      dsimp [x0]
      rw [h_inv_action u0 hu0sum hu0norm, norm_smul, hu0norm, mul_one]
      exact norm_pos_iff.mpr (inv_ne_zero hα_ne)
    have hBddAbove : BddAbove Bset := ⟨2, hle2⟩
    have hGamma_le : Gamma w ≤ 2 := by
      rw [hGamma_eq]
      exact csSup_le ⟨x0, hx0_mem⟩ hle2
    have hGamma_pos : 0 < Gamma w := by
      rw [hGamma_eq]
      exact lt_of_lt_of_le hx0_pos (le_csSup hBddAbove hx0_mem)
    exact ⟨hGamma_pos, hGamma_le⟩
  have hA_mem : eta ∈ A := by
    rw [hA]
    refine ⟨heta_pos, ?_⟩
    intro t ht_low ht_high
    let q : ℝ := ((N - 1 : ℕ) : ℝ)
    let w : ℂ := (E : ℂ) + (t : ℂ) * Complex.I
    let y : ℝ := (r w).im
    let G : ℝ := Gamma w
    have ht_pos : 0 < t := lt_of_lt_of_le heta_pos ht_low
    have hr_t := r_basic E t hE0 ht_pos
    have hy_pos : 0 < y := by dsimp [y, w]; exact hr_t.1
    have hy_lt : y < 1 := by dsimp [y, w]; exact hr_t.2.1
    have hG_t := Gamma_bounds E t hE0 ht_pos
    have hG_pos : 0 < G := by dsimp [G, w]; exact hG_t.1
    have hG_le2 : G ≤ 2 := by dsimp [G, w]; exact hG_t.2
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (by omega : 0 < N)
    have hqpos : 0 < q := by
      dsimp [q]
      exact_mod_cast (by omega : 0 < N - 1)
    have hq_le_N : q ≤ (N : ℝ) := by
      dsimp [q]
      exact_mod_cast (by omega : N - 1 ≤ N)
    have hq_ge_half : (N : ℝ) / 2 ≤ q := by
      have hnat : N ≤ 2 * (N - 1) := by omega
      have hreal : (N : ℝ) ≤ 2 * q := by
        dsimp [q]
        exact_mod_cast hnat
      linarith
    let A : ℝ := (N : ℝ) ^ (1 / 2 : ℝ)
    let B : ℝ := (N : ℝ) ^ (1 / 10 : ℝ)
    let C : ℝ := (N : ℝ) ^ (1 / 5 : ℝ)
    have hApos : 0 < A := by
      dsimp [A]
      exact Real.rpow_pos_of_pos hNpos _
    have hBpos : 0 < B := by
      dsimp [B]
      exact Real.rpow_pos_of_pos hNpos _
    have hCpos : 0 < C := by
      dsimp [C]
      exact Real.rpow_pos_of_pos hNpos _
    have hNhalf_neg : (N : ℝ) ^ (-(1 : ℝ) / 2) = A⁻¹ := by
      dsimp [A]
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (le_of_lt hNpos)]
    have hNtenth_neg : (N : ℝ) ^ (-(1 : ℝ) / 10) = B⁻¹ := by
      dsimp [B]
      rw [show (-(1 : ℝ) / 10) = -(1 / 10 : ℝ) by norm_num,
        Real.rpow_neg (le_of_lt hNpos)]
    have hNfifth_neg : (N : ℝ) ^ (-(1 : ℝ) / 5) = C⁻¹ := by
      dsimp [C]
      rw [show (-(1 : ℝ) / 5) = -(1 / 5 : ℝ) by norm_num,
        Real.rpow_neg (le_of_lt hNpos)]
    have hNmix : (N : ℝ) * A⁻¹ = A := by
      have hdiv : (N : ℝ) / A = A := by
        dsimp [A]
        have h := (Real.rpow_sub hNpos (1 : ℝ) (1 / 2 : ℝ)).symm
        rw [Real.rpow_one, show (1 : ℝ) - 1 / 2 = (1 / 2 : ℝ) by norm_num] at h
        exact h
      simpa [div_eq_mul_inv] using hdiv
    have hN_ge_cut : (2 : ℝ) ^ 20 ≤ (N : ℝ) := by
      have hcut : (1048576 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hcut_eq : (1048576 : ℝ) = (2 : ℝ) ^ 20 := by norm_num
      linarith
    have hpow25 : (16 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) := by
      have hle := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ) ^ 20)
        hN_ge_cut (by norm_num : 0 ≤ (2 : ℝ) / 5)
      have hbase : ((2 : ℝ) ^ 20) ^ ((2 : ℝ) / 5) = (256 : ℝ) := by
        rw [← Real.rpow_natCast (2 : ℝ) 20,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [show ((20 : ℕ) : ℝ) * ((2 : ℝ) / 5) = ((8 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        norm_num
      linarith
    have hpow310 : (32 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 10) := by
      have hle := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ) ^ 20)
        hN_ge_cut (by norm_num : 0 ≤ (3 : ℝ) / 10)
      have hbase : ((2 : ℝ) ^ 20) ^ ((3 : ℝ) / 10) = (64 : ℝ) := by
        rw [← Real.rpow_natCast (2 : ℝ) 20,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [show ((20 : ℕ) : ℝ) * ((3 : ℝ) / 10) = ((6 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        norm_num
      linarith
    have hratio25 : (16 : ℝ) ≤ A / B := by
      have heq : A / B = (N : ℝ) ^ ((2 : ℝ) / 5) := by
        dsimp [A, B]
        calc (N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ) ^ ((1 : ℝ) / 10)
            = (N : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / 10) :=
              (Real.rpow_sub hNpos _ _).symm
          _ = (N : ℝ) ^ ((2 : ℝ) / 5) := by norm_num
      linarith
    have hAB : 16 * B ≤ A := by
      have htmp := hratio25
      field_simp [ne_of_gt hBpos] at htmp
      linarith
    have hratio310 : (32 : ℝ) ≤ A / C := by
      have heq : A / C = (N : ℝ) ^ ((3 : ℝ) / 10) := by
        dsimp [A, C]
        calc (N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ) ^ ((1 : ℝ) / 5)
            = (N : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / 5) :=
              (Real.rpow_sub hNpos _ _).symm
          _ = (N : ℝ) ^ ((3 : ℝ) / 10) := by norm_num
      linarith
    have hAC : 32 * C ≤ A := by
      have htmp := hratio310
      field_simp [ne_of_gt hCpos] at htmp
      linarith
    have hhalf_tenth : 2 * A⁻¹ ≤ B⁻¹ / 8 := by
      field_simp [ne_of_gt hApos, ne_of_gt hBpos]
      linarith
    have hhalf_fifth : 2 * A⁻¹ ≤ C⁻¹ / 16 := by
      field_simp [ne_of_gt hApos, ne_of_gt hCpos]
      linarith
    have heta_ge_Ainv : A⁻¹ ≤ eta := by
      simpa [hNhalf_neg] using heta_low
    have hprod_ge_half : A / 2 ≤ q * eta := by
      have hmul := mul_le_mul hq_ge_half heta_ge_Ainv
        (inv_nonneg.mpr (le_of_lt hApos)) (le_of_lt hqpos)
      have heq : ((N : ℝ) / 2) * A⁻¹ = A / 2 := by
        calc ((N : ℝ) / 2) * A⁻¹ = ((N : ℝ) * A⁻¹) / 2 := by ring
          _ = A / 2 := by rw [hNmix]
      linarith
    have hqeta_pos : 0 < q * eta := mul_pos hqpos heta_pos
    have hleft_2Ainv : (q * eta)⁻¹ ≤ 2 * A⁻¹ := by
      field_simp [ne_of_gt hqeta_pos, ne_of_gt hApos]
      linarith
    have hleft_le_2Nhalf : (q * eta)⁻¹ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
      simpa [hNhalf_neg] using hleft_2Ainv
    let D : ℝ := q ^ (1 / 10 : ℝ)
    have hDpos : 0 < D := by
      dsimp [D]
      exact Real.rpow_pos_of_pos hqpos _
    have hD_le_B : D ≤ B := by
      dsimp [D, B]
      exact Real.rpow_le_rpow (le_of_lt hqpos) hq_le_N (by norm_num)
    have hNtenth_le_q : (N : ℝ) ^ (-(1 : ℝ) / 10) ≤ q ^ (-(1 : ℝ) / 10) := by
      have hq_neg : q ^ (-(1 : ℝ) / 10) = D⁻¹ := by
        dsimp [D]
        rw [show (-(1 : ℝ) / 10) = -(1 / 10 : ℝ) by norm_num,
          Real.rpow_neg (le_of_lt hqpos)]
      rw [hNtenth_neg, hq_neg]
      field_simp [ne_of_gt hBpos, ne_of_gt hDpos]
      linarith
    let F : ℝ := q ^ (1 / 5 : ℝ)
    have hFpos : 0 < F := by
      dsimp [F]
      exact Real.rpow_pos_of_pos hqpos _
    have hF_le_C : F ≤ C := by
      dsimp [F, C]
      exact Real.rpow_le_rpow (le_of_lt hqpos) hq_le_N (by norm_num)
    have hNfifth_le_q : (N : ℝ) ^ (-(1 : ℝ) / 5) ≤ q ^ (-(1 : ℝ) / 5) := by
      have hq_neg : q ^ (-(1 : ℝ) / 5) = F⁻¹ := by
        dsimp [F]
        rw [show (-(1 : ℝ) / 5) = -(1 / 5 : ℝ) by norm_num,
          Real.rpow_neg (le_of_lt hqpos)]
      rw [hNfifth_neg, hq_neg]
      field_simp [ne_of_gt hCpos, ne_of_gt hFpos]
      linarith
    have h2Nhalf_le_tenthN : 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤
        (N : ℝ) ^ (-(1 : ℝ) / 10) / 8 := by
      simpa [hNhalf_neg, hNtenth_neg] using hhalf_tenth
    have h2Nhalf_le_fifthN : 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤
        (N : ℝ) ^ (-(1 : ℝ) / 5) / 16 := by
      simpa [hNhalf_neg, hNfifth_neg] using hhalf_fifth
    have hL_tenthN : (q * eta)⁻¹ ≤ (N : ℝ) ^ (-(1 : ℝ) / 10) / 8 :=
      le_trans hleft_le_2Nhalf h2Nhalf_le_tenthN
    have hL_fifthN : (q * eta)⁻¹ ≤ (N : ℝ) ^ (-(1 : ℝ) / 5) / 16 :=
      le_trans hleft_le_2Nhalf h2Nhalf_le_fifthN
    have hL_tenthQ : (q * eta)⁻¹ ≤ q ^ (-(1 : ℝ) / 10) / 8 := by
      have hdivle : (N : ℝ) ^ (-(1 : ℝ) / 10) / 8 ≤ q ^ (-(1 : ℝ) / 10) / 8 := by
        linarith
      exact le_trans hL_tenthN hdivle
    have hL_fifthQ : (q * eta)⁻¹ ≤ q ^ (-(1 : ℝ) / 5) / 16 := by
      have hdivle : (N : ℝ) ^ (-(1 : ℝ) / 5) / 16 ≤ q ^ (-(1 : ℝ) / 5) / 16 := by
        linarith
      exact le_trans hL_fifthN hdivle
    have hG3_le : G ^ 3 ≤ 8 := by
      have h := pow_le_pow_left₀ (le_of_lt hG_pos) hG_le2 3
      norm_num at h ⊢
      exact h
    have hG4_le : G ^ 4 ≤ 16 := by
      have h := pow_le_pow_left₀ (le_of_lt hG_pos) hG_le2 4
      norm_num at h ⊢
      exact h
    have hfrac3 : q ^ (-(1 : ℝ) / 10) / 8 ≤
        q ^ (-(1 : ℝ) / 10) / G ^ 3 := by
      have hden : 0 < G ^ 3 := pow_pos hG_pos 3
      have hnum : 0 < q ^ (-(1 : ℝ) / 10) := Real.rpow_pos_of_pos hqpos _
      field_simp [ne_of_gt hden]
      nlinarith [mul_le_mul_of_nonneg_left hG3_le (le_of_lt hnum)]
    have hG4y_le : G ^ 4 * y ≤ 16 := by
      have h := mul_le_mul hG4_le (le_of_lt hy_lt) (le_of_lt hy_pos) (by norm_num : (0 : ℝ) ≤ 16)
      simpa using h
    have hfrac5 : q ^ (-(1 : ℝ) / 5) / 16 ≤
        q ^ (-(1 : ℝ) / 5) / (G ^ 4 * y) := by
      have hden : 0 < G ^ 4 * y := mul_pos (pow_pos hG_pos 4) hy_pos
      have hnum : 0 < q ^ (-(1 : ℝ) / 5) := Real.rpow_pos_of_pos hqpos _
      field_simp [ne_of_gt hden]
      nlinarith [mul_le_mul_of_nonneg_left hG4y_le (le_of_lt hnum)]
    have hL1 : (q * eta)⁻¹ ≤ q ^ (-(1 : ℝ) / 10) / G ^ 3 :=
      le_trans hL_tenthQ hfrac3
    have hL2 : (q * eta)⁻¹ ≤ q ^ (-(1 : ℝ) / 5) / (G ^ 4 * y) :=
      le_trans hL_fifthQ hfrac5
    exact le_min hL1 hL2
  have hBdd : BddBelow A := by
    refine ⟨0, ?_⟩
    intro x hx
    rw [hA] at hx
    exact le_of_lt hx.1
  refine ⟨hA_mem, ?_⟩
  exact csInf_le hBdd hA_mem
  /- @proof-region region.target-node.session.4c41b39225e59859 end -/

end Statlib.Imported

