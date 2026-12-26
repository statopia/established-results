import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_1589924602_bacc96e2_cce36335
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_3993626152_f6f7b869_24b556b5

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
theorem resolvent_event_pushforward_transfer_corrected_81e46246 : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p)),
    ∀ (eps : ℝ), 0 < eps → ∀ (N : ℕ), 3 ≤ N → ∀ (D : ℝ), 0 < D →
      ∀ (z : ℂ), |z.re| ≤ (19 : ℝ) / 2 →
        (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ z.im →
        z.im ≤ (19 : ℝ) / 2 →
        let w : ℂ := if 0 ≤ z.re then z else -star z;
        let r : ℂ := (-w + Complex.sqrt (w ^ 2 - 4)) / 2;
        let m : ℂ := ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure;
        let μ₀ : Measure (UpperTriIndex → ℝ) :=
          μ.map (fun ω : Ω => fun p : UpperTriIndex => upperTriX ε p ω);
        (μ₀ {x : UpperTriIndex → ℝ |
            let Hx : Matrix (Fin N) (Fin N) ℂ :=
              (((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) •
                ((skewNoiseMatrix (fun a b (x : UpperTriIndex → ℝ) =>
                    if h : a < b then x ⟨(a, b), h⟩ else 0) N x).map
                  (fun t : ℝ => Complex.I * (t : ℂ)));
            (N : ℝ) ^ (eps / 2) *
                (Real.sqrt (r.im / (((N : ℝ) - 1) * w.im)) +
                  1 / (((N : ℝ) - 1) * w.im)) <
              ⨆ i : Fin N, ⨆ j : Fin N,
                ‖((Hx - w • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j -
                  (if i = j then r else 0)‖} ≤ ENNReal.ofReal ((N : ℝ) ^ (-D))) →
        (μ {ω : Ω |
            let Hω : Matrix (Fin N) (Fin N) ℂ :=
              (((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) •
                ((skewNoiseMatrix ε N ω).map (fun t : ℝ => Complex.I * (t : ℂ)));
            (N : ℝ) ^ eps *
                (Real.sqrt (m.im / (((N : ℝ) - 1) * z.im)) +
                  1 / (((N : ℝ) - 1) * z.im)) <
              ⨆ i : Fin N, ⨆ j : Fin N,
                ‖((Hω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j -
                  (if i = j then m else 0)‖} ≤ ENNReal.ofReal ((N : ℝ) ^ (-D))) := by
  /- @proof-region region.target-node.session.9406382486776748 begin -/
  intro Ω _ μ _ ε hε_meas eps heps N hN D hD z hz_re hzlow hzhigh
  dsimp only
  intro hcoord
  let F : Ω → (UpperTriIndex → ℝ) := fun ω p => upperTriX ε p ω
  let μ0 : Measure (UpperTriIndex → ℝ) := μ.map F
  let w : ℂ := if 0 ≤ z.re then z else -star z
  let r : ℂ := (-w + Complex.sqrt (w ^ 2 - 4)) / 2
  let m : ℂ :=
    ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure
  let mw : ℂ :=
    ∫ t : ℝ, ((t : ℂ) - w)⁻¹ ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (by omega : 0 < N)
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hNpos _
  have hzpos : 0 < z.im := lt_of_lt_of_le hpow_pos hzlow
  have hw_re : 0 ≤ w.re := by
    dsimp [w]
    split_ifs with h
    · exact h
    · have hlt : z.re < 0 := lt_of_not_ge h
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re]
      linarith
  have hw_im_eq : w.im = z.im := by
    dsimp [w]
    split_ifs <;> simp [Complex.star_def]
  have hw_im_pos : 0 < w.im := by
    rw [hw_im_eq]
    exact hzpos
  have hroot :=
    principal_root_eq_semicircle_stieltjes_f6f7b869 w hw_re hw_im_pos
  have hr_eq_mw : r = mw := by
    simpa [r, mw] using hroot.1
  have hz_rules := semicircle_stieltjes_properties_bacc96e2.1 z hzpos
  have hm_eq0 : m + m⁻¹ + z = 0 := by simpa [m] using hz_rules.1
  have hm_im_pos : 0 < m.im := by simpa [m] using hz_rules.2
  have hw_rules := semicircle_stieltjes_properties_bacc96e2.1 w hw_im_pos
  have hmw_eq0 : mw + mw⁻¹ + w = 0 := by simpa [mw] using hw_rules.1
  have hmw_im_pos : 0 < mw.im := by simpa [mw] using hw_rules.2
  have quad_of : ∀ u c : ℂ, u + u⁻¹ + c = 0 → 0 < u.im →
      u ^ 2 + c * u + 1 = 0 := by
    intro u c hu hui
    have hune : u ≠ 0 := by
      intro h0
      rw [h0] at hui
      simp at hui
    calc
      u ^ 2 + c * u + 1 = u * (u + u⁻¹ + c) := by
        field_simp [hune]
        ring
      _ = 0 := by rw [hu, mul_zero]
  have hm_quad : m ^ 2 + z * m + 1 = 0 := quad_of m z hm_eq0 hm_im_pos
  have hmw_quad : mw ^ 2 + w * mw + 1 = 0 := quad_of mw w hmw_eq0 hmw_im_pos
  have root_unique : ∀ a b c : ℂ, a ^ 2 + c * a + 1 = 0 →
      b ^ 2 + c * b + 1 = 0 → 0 < a.im → 0 < b.im → 0 < c.im → a = b := by
    intro a b c ha hb hia hib hic
    by_cases hab : a = b
    · exact hab
    · exfalso
      have hfac : (a - b) * (a + b + c) = 0 := by
        linear_combination ha - hb
      have hsum : a + b + c = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hab)
      have him := congrArg Complex.im hsum
      simp at him
      linarith
  have hr_im_pos : 0 < r.im := by
    rw [hr_eq_mw]
    exact hmw_im_pos
  let Hx : (UpperTriIndex → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun x =>
    (((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) •
      ((skewNoiseMatrix (fun a b (x : UpperTriIndex → ℝ) =>
          if h : a < b then x ⟨(a, b), h⟩ else 0) N x).map
        (fun t : ℝ => Complex.I * (t : ℂ)))
  let Hω : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω =>
    (((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) •
      ((skewNoiseMatrix ε N ω).map (fun t : ℝ => Complex.I * (t : ℂ)))
  let Acoord : Set (UpperTriIndex → ℝ) :=
    {x : UpperTriIndex → ℝ |
      (N : ℝ) ^ (eps / 2) *
          (Real.sqrt (r.im / (((N : ℝ) - 1) * w.im)) +
            1 / (((N : ℝ) - 1) * w.im)) <
        ⨆ i : Fin N, ⨆ j : Fin N,
          ‖((Hx x - w • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j -
            (if i = j then r else 0)‖}
  let E : Set Ω :=
    {ω : Ω |
      (N : ℝ) ^ eps *
          (Real.sqrt (m.im / (((N : ℝ) - 1) * z.im)) +
            1 / (((N : ℝ) - 1) * z.im)) <
        ⨆ i : Fin N, ⨆ j : Fin N,
          ‖((Hω ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j -
            (if i = j then m else 0)‖}
  have hF_meas : Measurable F := by
    simpa [F] using measurable_pi_iff.mpr hε_meas
  have hHx_apply : ∀ ω : Ω, Hx (F ω) = Hω ω := by
    intro ω
    ext i j
    have hs :
        skewNoiseMatrix (fun a b (x : UpperTriIndex → ℝ) =>
          if h : a < b then x ⟨(a, b), h⟩ else 0) N (F ω) i j =
        skewNoiseMatrix ε N ω i j := by
      simp only [skewNoiseMatrix, Matrix.of_apply]
      by_cases hij : (i : ℕ) < (j : ℕ)
      · simp [hij, F, upperTriX]
      · by_cases hji : (j : ℕ) < (i : ℕ)
        · simp [hij, hji, F, upperTriX]
        · simp [hij, hji]
    simp only [Hx, Hω, Matrix.smul_apply, Matrix.map_apply, hs]
  have hcoord' : μ0 Acoord ≤ ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
    simpa [Acoord, Hx, μ0, F, w, r, m] using hcoord
  have hAmeas : MeasurableSet Acoord := by
    haveI hcount : Countable UpperTriIndex := by
      change Countable {p : ℕ × ℕ // p.1 < p.2}
      infer_instance
    haveI hopen_fun : OpensMeasurableSpace (UpperTriIndex → ℝ) := Pi.opensMeasurableSpace
    haveI hborel_fun : BorelSpace (UpperTriIndex → ℝ) := Pi.borelSpace
    haveI hopen_mat : OpensMeasurableSpace (Matrix (Fin N) (Fin N) ℂ) := Pi.opensMeasurableSpace
    haveI hborel_mat : BorelSpace (Matrix (Fin N) (Fin N) ℂ) := Pi.borelSpace
    have hHx_cont : Continuous Hx := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      by_cases hijFin : i < j
      · have hij : (i : ℕ) < (j : ℕ) := hijFin
        let p : UpperTriIndex := ⟨((i : ℕ), (j : ℕ)), hij⟩
        have hp : Continuous fun x : UpperTriIndex → ℝ => (x p : ℂ) :=
          Complex.continuous_ofReal.comp (continuous_apply p)
        have hfun : Continuous fun x : UpperTriIndex → ℝ =>
            (((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
              (Complex.I * (x p : ℂ)) :=
          continuous_const.mul (continuous_const.mul hp)
        simpa [Hx, Matrix.smul_apply, Matrix.map_apply, skewNoiseMatrix, hijFin, hij, p] using hfun
      · by_cases hjiFin : j < i
        · have hji : (j : ℕ) < (i : ℕ) := hjiFin
          let p : UpperTriIndex := ⟨((j : ℕ), (i : ℕ)), hji⟩
          have hp : Continuous fun x : UpperTriIndex → ℝ => (x p : ℂ) :=
            Complex.continuous_ofReal.comp (continuous_apply p)
          have hfun : Continuous fun x : UpperTriIndex → ℝ =>
              (((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
                (Complex.I * (-(x p : ℂ))) :=
            continuous_const.mul (continuous_const.mul hp.neg)
          simpa [Hx, Matrix.smul_apply, Matrix.map_apply, skewNoiseMatrix, hijFin, hjiFin, hji, p] using hfun
        · have hconst : Continuous fun _ : UpperTriIndex → ℝ => (0 : ℂ) := continuous_const
          simpa [Hx, Matrix.smul_apply, Matrix.map_apply, skewNoiseMatrix, hijFin, hjiFin] using hconst
    have hM_cont : Continuous fun x : UpperTriIndex → ℝ =>
        Hx x - w • (1 : Matrix (Fin N) (Fin N) ℂ) :=
      hHx_cont.sub continuous_const
    have hdet_cont : Continuous fun x : UpperTriIndex → ℝ =>
        (Hx x - w • (1 : Matrix (Fin N) (Fin N) ℂ)).det :=
      hM_cont.matrix_det
    have hadj_cont : Continuous fun x : UpperTriIndex → ℝ =>
        (Hx x - w • (1 : Matrix (Fin N) (Fin N) ℂ)).adjugate :=
      hM_cont.matrix_adjugate
    have hinv_entry_meas : ∀ i j : Fin N,
        Measurable fun x : UpperTriIndex → ℝ =>
          ((Hx x - w • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j := by
      intro i j
      have hd : Measurable fun x : UpperTriIndex → ℝ =>
          ((Hx x - w • (1 : Matrix (Fin N) (Fin N) ℂ)).det)⁻¹ :=
        hdet_cont.measurable.inv
      have ha_cont : Continuous fun x : UpperTriIndex → ℝ =>
          (Hx x - w • (1 : Matrix (Fin N) (Fin N) ℂ)).adjugate i j := by
        simpa [Function.comp_def] using
          ((continuous_apply j).comp (continuous_apply i)).comp hadj_cont
      have ha : Measurable fun x : UpperTriIndex → ℝ =>
          (Hx x - w • (1 : Matrix (Fin N) (Fin N) ℂ)).adjugate i j :=
        ha_cont.measurable
      have hmul := hd.mul ha
      simpa [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv] using hmul
    have herr_meas : ∀ i j : Fin N,
        Measurable fun x : UpperTriIndex → ℝ =>
          ‖((Hx x - w • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j -
            (if i = j then r else 0)‖ := by
      intro i j
      have hsub : Measurable fun x : UpperTriIndex → ℝ =>
          ((Hx x - w • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j -
            (if i = j then r else 0) :=
        (hinv_entry_meas i j).sub measurable_const
      exact continuous_norm.measurable.comp hsub
    have hsup_meas : Measurable fun x : UpperTriIndex → ℝ =>
        ⨆ i : Fin N, ⨆ j : Fin N,
          ‖((Hx x - w • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j -
            (if i = j then r else 0)‖ := by
      apply Measurable.iSup
      intro i
      apply Measurable.iSup
      intro j
      exact herr_meas i j
    let C : ℝ :=
      (N : ℝ) ^ (eps / 2) *
        (Real.sqrt (r.im / (((N : ℝ) - 1) * w.im)) +
          1 / (((N : ℝ) - 1) * w.im))
    have hpre : MeasurableSet
        ((fun x : UpperTriIndex → ℝ =>
          ⨆ i : Fin N, ⨆ j : Fin N,
            ‖((Hx x - w • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j -
              (if i = j then r else 0)‖) ⁻¹' Set.Ioi C) :=
      hsup_meas measurableSet_Ioi
    simpa [Acoord, C, Set.preimage, Set.mem_Ioi] using hpre
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ N)
  have hpow_le : (N : ℝ) ^ (eps / 2) ≤ (N : ℝ) ^ eps := by
    exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hden_w : 0 < ((N : ℝ) - 1) * w.im := mul_pos hNm1 hw_im_pos
  have hratio_w : 0 < r.im / (((N : ℝ) - 1) * w.im) :=
    div_pos hr_im_pos hden_w
  have hA_w_pos : 0 < Real.sqrt (r.im / (((N : ℝ) - 1) * w.im)) +
      1 / (((N : ℝ) - 1) * w.im) :=
    add_pos (Real.sqrt_pos.mpr hratio_w) (div_pos one_pos hden_w)
  have hHω_conj : ∀ ω : Ω, (Hω ω).map star = -Hω ω := by
    intro ω
    ext i j
    simp only [Matrix.map_apply, Matrix.neg_apply, Hω, Matrix.smul_apply,
      Matrix.map_apply]
    simp [Complex.star_def]
  have map_star_inv : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      (M⁻¹).map star = (M.map star)⁻¹ := by
    intro M
    have hdet : (M.map star).det = star M.det := by
      have h := RingHom.map_det (starRingEnd ℂ) M
      simpa [Matrix.map_apply] using h.symm
    have hadj : (M.adjugate).map star = (M.map star).adjugate := by
      have h := RingHom.map_adjugate (starRingEnd ℂ) M
      simpa [Matrix.map_apply] using h
    ext i j
    simp only [Matrix.map_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
    rw [star_mul, ← Ring.inverse_star (M.det)]
    rw [hdet, ← hadj, Matrix.map_apply]
    ring
  have matrix_inv_neg : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      (-M)⁻¹ = -M⁻¹ := by
    intro M
    rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse]
    by_cases hM : IsUnit M
    · obtain ⟨u, rfl⟩ := hM
      change Ring.inverse (-(↑u : Matrix (Fin N) (Fin N) ℂ)) =
        -Ring.inverse (↑u : Matrix (Fin N) (Fin N) ℂ)
      have hneg : -(↑u : Matrix (Fin N) (Fin N) ℂ) = ↑(-u) := by rfl
      rw [hneg, Ring.inverse_unit, Ring.inverse_unit]
      simp
    · have hneg : ¬ IsUnit (-M) := by
        intro h
        exact hM (by simpa using h.neg)
      simp [Ring.inverse, hM, hneg]
  have hsub : E ⊆ F ⁻¹' Acoord := by
    intro ω hω
    simp only [Set.mem_preimage]
    simp only [E, Acoord, Set.mem_setOf_eq] at hω ⊢
    by_cases hz_nonneg : 0 ≤ z.re
    · have hw_eq_z : w = z := by
        dsimp [w]
        simp [hz_nonneg]
      have hm_eq_r : m = r := by
        have hm_mw : m = mw := by
          simp [m, mw, hw_eq_z]
        exact hm_mw.trans hr_eq_mw.symm
      have hcoord_err_eq :
          (⨆ i : Fin N, ⨆ j : Fin N,
            ‖((Hx (F ω) - w • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j -
              (if i = j then r else 0)‖) =
          (⨆ i : Fin N, ⨆ j : Fin N,
            ‖((Hω ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j -
              (if i = j then m else 0)‖) := by
        rw [hHx_apply ω, hw_eq_z, ← hm_eq_r]
      have hA_eq :
          Real.sqrt (m.im / (((N : ℝ) - 1) * z.im)) +
              1 / (((N : ℝ) - 1) * z.im) =
          Real.sqrt (r.im / (((N : ℝ) - 1) * w.im)) +
              1 / (((N : ℝ) - 1) * w.im) := by
        rw [hm_eq_r, ← hw_eq_z]
      rw [hA_eq, ← hcoord_err_eq] at hω
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow_le hA_w_pos.le) hω
    · have hneg_re : z.re < 0 := lt_of_not_ge hz_nonneg
      have hw_eq_neg : w = -star z := by
        dsimp [w]
        simp [hz_nonneg]
      have hz_eq : z = -star w := by
        rw [hw_eq_neg]
        simp
      have hstar_z : star z = -w := by
        rw [hz_eq]
        simp
      have hu_im : 0 < (-star mw).im := by simpa using hmw_im_pos
      have hu_quad : (-star mw) ^ 2 + z * (-star mw) + 1 = 0 := by
        have hconj : star (mw ^ 2 + w * mw + 1) = 0 := by
          simpa using congrArg star hmw_quad
        have hconj' : (star mw) ^ 2 + (star w) * (star mw) + 1 = 0 := by
          simpa [star_mul, sq, mul_comm, mul_left_comm, mul_assoc] using hconj
        rw [hz_eq]
        simpa [sq] using hconj'
      have hm_eq_neg : m = -star mw := by
        exact root_unique m (-star mw) z hm_quad hu_quad hm_im_pos hu_im hzpos
      let A : Matrix (Fin N) (Fin N) ℂ := Hω ω - z • (1 : Matrix (Fin N) (Fin N) ℂ)
      let B : Matrix (Fin N) (Fin N) ℂ := Hω ω - w • (1 : Matrix (Fin N) (Fin N) ℂ)
      have hAstar : A.map star = -B := by
        dsimp [A, B]
        ext i j
        have hHentry : star (Hω ω i j) = -Hω ω i j := by
          have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) (hHω_conj ω)
          simpa using h
        simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        have hHentry_f : (starRingEnd ℂ) (Hω ω i j) = -Hω ω i j := by
          simpa using hHentry
        have hz_f : (starRingEnd ℂ) z = -w := by
          simpa using hstar_z
        rw [map_sub (starRingEnd ℂ), map_mul (starRingEnd ℂ), hHentry_f, hz_f]
        by_cases hij : i = j <;> simp [hij] <;> ring
      have hAinv_map : (A⁻¹).map star = -B⁻¹ := by
        rw [map_star_inv A, hAstar, matrix_inv_neg B]
      have hAinv_entry : ∀ i j : Fin N,
          (A⁻¹) i j = -star ((B⁻¹) i j) := by
        intro i j
        have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) hAinv_map
        simpa using congrArg star h
      have hcoord_err_eq :
          (⨆ i : Fin N, ⨆ j : Fin N,
            ‖((Hx (F ω) - w • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j -
              (if i = j then r else 0)‖) =
          (⨆ i : Fin N, ⨆ j : Fin N,
            ‖((Hω ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j -
              (if i = j then m else 0)‖) := by
        rw [hHx_apply ω]
        refine iSup_congr (fun i => iSup_congr (fun j => ?_))
        have hinner :
            (A⁻¹) i j - (if i = j then m else 0) =
              -star ((B⁻¹) i j - (if i = j then r else 0)) := by
          rw [hAinv_entry i j]
          by_cases hij : i = j
          · rw [if_pos hij, hm_eq_neg, hr_eq_mw]
            rw [star_sub]
            simp [hij]
            ring
          · simp [hij]
        rw [hinner, norm_neg, norm_star]
      have hA_eq :
          Real.sqrt (m.im / (((N : ℝ) - 1) * z.im)) +
              1 / (((N : ℝ) - 1) * z.im) =
          Real.sqrt (r.im / (((N : ℝ) - 1) * w.im)) +
              1 / (((N : ℝ) - 1) * w.im) := by
        have hm_im_eq : m.im = mw.im := by
          rw [hm_eq_neg]
          simp
        rw [hm_im_eq, ← hr_eq_mw, ← hw_im_eq]
      rw [hA_eq, ← hcoord_err_eq] at hω
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow_le hA_w_pos.le) hω
  calc
    μ E ≤ μ (F ⁻¹' Acoord) := measure_mono hsub
    _ = μ0 Acoord := by
      dsimp [μ0]
      exact (Measure.map_apply hF_meas hAmeas).symm
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (-D)) := hcoord'
  /- @proof-region region.target-node.session.9406382486776748 end -/

end Statlib.Imported

