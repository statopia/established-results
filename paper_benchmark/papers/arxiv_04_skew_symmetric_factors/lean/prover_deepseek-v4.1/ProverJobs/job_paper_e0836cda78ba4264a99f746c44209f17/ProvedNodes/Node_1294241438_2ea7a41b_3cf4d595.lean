import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_1589924602_bacc96e2_cce36335
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_2228897900_f127a27d_feccbf44
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_3751157486_25824a20_ac5858ae
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ExternalNodes.Node_db4d645b77957b8d955d
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ExternalNodes.Node_1387dd035df18a2fa812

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
theorem standardized_simultaneous_sup_v2_2ea7a41b : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_ident : ∀ p : UpperTriIndex,
      ProbabilityTheory.IdentDistrib (upperTriX ε p)
        (upperTriX ε upperTriIndex01) μ μ)
    (hε_memLp : ∀ p : UpperTriIndex, ∀ k : ℕ, 1 ≤ k →
      MeasureTheory.MemLp (upperTriX ε p) (k : ENNReal) μ)
    (hε_mean : ∀ p : UpperTriIndex, ∫ ω, upperTriX ε p ω ∂μ = 0)
    (hε_second : ∀ p : UpperTriIndex, ∫ ω, (upperTriX ε p ω) ^ 2 ∂μ = 1)
    (v w : (n : ℕ) → Fin n → ℂ)
    (hv : ∀ n : ℕ, 1 ≤ n → ∑ i : Fin n, ‖v n i‖ ^ 2 = (1 : ℝ))
    (hw : ∀ n : ℕ, 1 ≤ n → ∑ i : Fin n, ‖w n i‖ ^ 2 = (1 : ℝ)),
    ∀ᵐ ω ∂μ,
      ∀ᶠ n : ℕ in atTop,
        ∀ z : ℂ,
          (|z.re| ≤ (19 : ℝ) / 2 ∧
            (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ z.im ∧
            z.im ≤ (19 : ℝ) / 2) →
          let Hω : Matrix (Fin n) (Fin n) ℂ :=
            (((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℝ) : ℂ) •
              ((skewNoiseMatrix ε n ω).map (fun t : ℝ => Complex.I * (t : ℂ)));
          let m : ℂ :=
            ∫ t : ℝ, (((t : ℂ) - z)⁻¹) ∂
              (Statlib.RandomMatrix.Vocabulary.semicircleMeasure : Measure ℝ);
          ‖conjInner (w n)
            ((((Hω - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ -
              m • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec (v n)))‖ ≤
            (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
  /- @proof-region region.target-node.session.dd122b4df00c5379 begin -/
  intro Ω mΩ μ isProb ε hε_meas hε_indep hε_ident hε_memLp hε_mean hε_second v w hv hw
  let H : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℂ := fun n ω =>
    (((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℝ) : ℂ) •
      ((skewNoiseMatrix ε n ω).map (fun t : ℝ => Complex.I * (t : ℂ)))
  have hMatEq : ∀ (N : ℕ) (ω : Ω), 2 ≤ N →
      (Matrix.of fun i j : Fin N =>
        if h : (i : ℕ) < (j : ℕ) then
          Complex.I * (((ε i.val j.val ω : ℝ) : ℂ)) /
            ((Real.sqrt (((N - 1 : ℕ) : ℝ))) : ℂ)
        else if h' : (j : ℕ) < (i : ℕ) then
          -(Complex.I * (((ε j.val i.val ω : ℝ) : ℂ)) /
            ((Real.sqrt (((N - 1 : ℕ) : ℝ))) : ℂ))
        else 0) = H N ω := by
    intro N ω hN2
    ext i j
    have hCast : (((N - 1 : ℕ) : ℝ)) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]
      norm_num
    have hsq : Real.sqrt (((N - 1 : ℕ) : ℝ)) = Real.sqrt ((N : ℝ) - 1) := by
      rw [hCast]
    dsimp [H, skewNoiseMatrix, Matrix.map]
    by_cases hij : (i : ℕ) < (j : ℕ)
    · have hji : ¬ (j : ℕ) < (i : ℕ) := by omega
      simp only [hij, hji, if_true, if_false, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsq, div_eq_mul_inv, Complex.ofReal_inv]
      ring
    · by_cases hji : (j : ℕ) < (i : ℕ)
      · simp only [hij, hji, if_true, if_false, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
        rw [hsq, div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_neg]
        ring
      · simp only [hij, hji, if_false, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
        rw [Complex.ofReal_zero]
        simp
  refine (pointwise_to_simultaneous_sup_resolvent_25824a20 (H := H) (v := v) (w := w) ?_ ?_ ?_ ?_ ?_).mono ?_
  · intro n hn i j
    dsimp [H, skewNoiseMatrix, Matrix.map, Matrix.of_apply]
    by_cases hij : (i : ℕ) < (j : ℕ)
    · have hmeas : Measurable (fun ω => ε i.val j.val ω) :=
        hε_meas ⟨(i.val, j.val), hij⟩
      simp only [hij, if_true]
      have hc : Measurable (fun ω : Ω =>
          (((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℝ) : ℂ) * (Complex.I * (ε i.val j.val ω : ℂ))) := by
        fun_prop
      exact hc
    · by_cases hji : (j : ℕ) < (i : ℕ)
      · have hmeas : Measurable (fun ω => ε j.val i.val ω) :=
          hε_meas ⟨(j.val, i.val), hji⟩
        simp only [hij, hji, if_false, if_true]
        fun_prop
      · simp only [hij, hji, if_false]
        fun_prop
  · intro n hn ω
    refine Matrix.IsHermitian.ext ?_
    intro i j
    dsimp [H, skewNoiseMatrix, Matrix.map]
    by_cases hij : (i : ℕ) < (j : ℕ)
    · have hji : ¬ (j : ℕ) < (i : ℕ) := by omega
      simp only [hij, hji, if_true, if_false, Matrix.of_apply]
      simp [Complex.star_def]
    · by_cases hji : (j : ℕ) < (i : ℕ)
      · simp only [hij, hji, if_true, if_false, Matrix.of_apply]
        simp [Complex.star_def]
      · simp only [hij, hji, if_false, Matrix.of_apply]
        simp
  · intro n hn
    exact hv n (by omega)
  · intro n hn
    exact hw n (by omega)
  · intro ε0 D hε0 hD
    let msc : ℂ → ℂ := fun z =>
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹
        ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    let Pi : (n : ℕ) → ℂ → ℝ := fun n z =>
      Real.sqrt ((msc z).im / (((n : ℝ) - 1) * z.im)) +
        ((((n : ℝ) - 1) * z.im)⁻¹)
    rcases semicircle_stieltjes_properties_bacc96e2 with
      ⟨hm_quad, c0, C0, hc0, hC0, hm_bounds⟩
    let c : ℝ := min (min c0 (1 / 4)) (1 / 20)
    have hc : 0 < c := lt_min (lt_min hc0 (by norm_num)) (by norm_num)
    have hc_le_c0 : c ≤ c0 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hc_le_quarter : c ≤ 1 / 4 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have hc_le_twentieth : c ≤ 1 / 20 := min_le_right _ _
    let Sdom : (n : ℕ) → Set ℂ := fun n =>
      {z : ℂ | |z.re| ≤ (19 : ℝ) / 2 ∧
        (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ z.im ∧ z.im ≤ (19 : ℝ) / 2}
    let Psi : (n : ℕ) → ℂ → ℝ := fun n _ => (n : ℝ) ^ (-(1 / 4 : ℝ))
    have hPi_upper : ∃ Cpi : ℝ, 0 < Cpi ∧ ∃ Npi : ℕ, 4 ≤ Npi ∧
        ∀ (N : ℕ), Npi ≤ N → ∀ z ∈ Sdom N,
          Pi N z ≤ Cpi * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      let Cpi : ℝ := Real.sqrt (2 * C0) + 2
      have hCpi_pos : 0 < Cpi := by dsimp [Cpi]; positivity
      refine ⟨Cpi, hCpi_pos, 8, by norm_num, ?_⟩
      intro N hN z hz
      have hN4 : 4 ≤ N := le_trans (by norm_num) hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hNm1_ge : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by
        have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
        linarith
      have himpos : 0 < z.im :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos (-(1 / 2 : ℝ))) hz.2.1
      have hm_im_le : (msc z).im ≤ C0 :=
        (hm_bounds z himpos hz.2.2 hz.1).2.2.2
      have him_nonneg : 0 ≤ (msc z).im := le_of_lt
        (hm_bounds z himpos hz.2.2 hz.1).2.2.1
      have hNhalf : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc
          (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))
              = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
                rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := by
                rw [Real.rpow_add hNpos]
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      have hNm1_nonneg : 0 ≤ (N : ℝ) - 1 := by linarith [hNm1_ge, hNpos]
      have hden_ge : (N : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ ((N : ℝ) - 1) * z.im := by
        calc
          (N : ℝ) ^ (1 / 2 : ℝ) / 2
              = ((N : ℝ) / 2) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
                rw [← hNhalf]
                ring
          _ ≤ ((N : ℝ) - 1) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
                exact mul_le_mul_of_nonneg_right hNm1_ge
                  (Real.rpow_nonneg hNpos.le _)
          _ ≤ ((N : ℝ) - 1) * z.im := by
                exact mul_le_mul_of_nonneg_left hz.2.1 hNm1_nonneg
      have hden_pos : 0 < ((N : ℝ) - 1) * z.im := by
        have hNh : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
        linarith
      have hsqrt_term : Real.sqrt ((msc z).im / (((N : ℝ) - 1) * z.im)) ≤
          Real.sqrt (2 * C0) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have hquot_le : (msc z).im / (((N : ℝ) - 1) * z.im) ≤
            (2 * C0) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have hNhalf_pos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
          have hinv : (((N : ℝ) ^ (1 / 2 : ℝ))⁻¹) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_neg hNpos.le]
          calc
            (msc z).im / (((N : ℝ) - 1) * z.im)
                ≤ C0 / (((N : ℝ) - 1) * z.im) := by
                  gcongr
            _ ≤ C0 / ((N : ℝ) ^ (1 / 2 : ℝ) / 2) := by
                  gcongr
            _ = (2 * C0) * (((N : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
                  field_simp [hNhalf_pos.ne']
            _ = (2 * C0) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hinv]
        have hpow_sq : ((N : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 4 : ℝ))) 2,
            ← Real.rpow_mul hNpos.le]
          norm_num
        have hsquare : (msc z).im / (((N : ℝ) - 1) * z.im) ≤
            (Real.sqrt (2 * C0) * (N : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), hpow_sq]
          exact hquot_le
        calc
          Real.sqrt ((msc z).im / (((N : ℝ) - 1) * z.im))
              ≤ Real.sqrt ((Real.sqrt (2 * C0) * (N : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2) :=
                Real.sqrt_le_sqrt hsquare
          _ = Real.sqrt (2 * C0) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
                rw [Real.sqrt_sq (by positivity)]
      have hinv_term : ((((N : ℝ) - 1) * z.im)⁻¹) ≤
          2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have hinv_le : ((((N : ℝ) - 1) * z.im)⁻¹) ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have hNhalf_pos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
          have hden_ge' : (N : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ ((N : ℝ) - 1) * z.im := hden_ge
          calc
            ((((N : ℝ) - 1) * z.im)⁻¹) ≤ ((N : ℝ) ^ (1 / 2 : ℝ) / 2)⁻¹ := by
              exact inv_anti₀ (by positivity) hden_ge'
            _ = 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [inv_div]
              have hinv : (((N : ℝ) ^ (1 / 2 : ℝ))⁻¹) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_neg hNpos.le]
              rw [div_eq_mul_inv, hinv]
        have hpowle : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          by_cases hN1 : N = 1
          · subst N; simp
          · have hNgt1 : (1 : ℝ) < (N : ℝ) := by
              have : 1 < N := by omega
              exact_mod_cast this
            exact (Real.rpow_le_rpow_left_iff hNgt1).2 (by norm_num)
        linarith
      dsimp [Pi, Cpi]
      linarith
    have hHermExt : ∀ (N : ℕ) (ω : Ω), star (H N ω) = H N ω := by
      intro N ω
      ext i j
      change star (H N ω j i) = H N ω i j
      dsimp [H, skewNoiseMatrix, Matrix.map]
      by_cases hij : (i : ℕ) < (j : ℕ)
      · have hji : ¬ (j : ℕ) < (i : ℕ) := by omega
        simp only [hij, hji, if_true, if_false, Matrix.of_apply]
        simp [Complex.star_def]
      · by_cases hji : (j : ℕ) < (i : ℕ)
        · simp only [hij, hji, if_true, if_false, Matrix.of_apply]
          simp [Complex.star_def]
        · simp only [hij, hji, if_false, Matrix.of_apply]
          simp
    have hIndepExt : ∀ N : ℕ,
        ProbabilityTheory.iIndepFun
          (fun p : {p : Fin N × Fin N // (p.1 : ℕ) ≤ (p.2 : ℕ)} =>
            fun ω : Ω => H N ω p.1.1 p.1.2) μ := by
      intro N
      let ι := {p : Fin N × Fin N // (p.1 : ℕ) ≤ (p.2 : ℕ)}
      let phi : ι → UpperTriIndex := fun p =>
        if h : (p.1.1 : ℕ) < (p.1.2 : ℕ) then
          ⟨((p.1.1 : ℕ), (p.1.2 : ℕ)), h⟩
        else
          ⟨(N, N + 1 + (p.1.1 : ℕ)), by omega⟩
      have hphi_inj : Function.Injective phi := by
        intro p q hpq
        have hp_le : (p.1.1 : ℕ) ≤ (p.1.2 : ℕ) := p.2
        have hq_le : (q.1.1 : ℕ) ≤ (q.1.2 : ℕ) := q.2
        by_cases hp : (p.1.1 : ℕ) < (p.1.2 : ℕ)
        · by_cases hq : (q.1.1 : ℕ) < (q.1.2 : ℕ)
          · simp only [phi, hp, hq, dif_pos] at hpq
            have h1 : (p.1.1 : ℕ) = (q.1.1 : ℕ) := by
              exact congrArg (fun r : UpperTriIndex => r.1.1) hpq
            have h2 : (p.1.2 : ℕ) = (q.1.2 : ℕ) := by
              exact congrArg (fun r : UpperTriIndex => r.1.2) hpq
            apply Subtype.ext
            apply Prod.ext
            · exact Fin.ext h1
            · exact Fin.ext h2
          · simp only [phi, hp, hq, dif_pos, dif_neg] at hpq
            have h1 : (p.1.1 : ℕ) = N := by
              exact congrArg (fun r : UpperTriIndex => r.1.1) hpq
            have hpl : (p.1.1 : ℕ) < N := p.1.1.isLt
            omega
        · have hp_eq : (p.1.1 : ℕ) = (p.1.2 : ℕ) := by omega
          by_cases hq : (q.1.1 : ℕ) < (q.1.2 : ℕ)
          · simp only [phi, hp, hq, dif_neg, dif_pos] at hpq
            have h1 : N = (q.1.1 : ℕ) := by
              exact congrArg (fun r : UpperTriIndex => r.1.1) hpq
            have hql : (q.1.1 : ℕ) < N := q.1.1.isLt
            omega
          · have hq_eq : (q.1.1 : ℕ) = (q.1.2 : ℕ) := by omega
            simp only [phi, hp, hq, dif_neg] at hpq
            have h1 : N + 1 + (p.1.1 : ℕ) = N + 1 + (q.1.1 : ℕ) := by
              exact congrArg (fun r : UpperTriIndex => r.1.2) hpq
            have hval : (p.1.1 : ℕ) = (q.1.1 : ℕ) := by omega
            apply Subtype.ext
            apply Prod.ext
            · exact Fin.ext hval
            · exact Fin.ext (by omega)
      let f : ι → Ω → ℂ := fun p ω => H N ω p.1.1 p.1.2
      let g : ι → ℝ → ℂ := fun p x =>
        if h : (p.1.1 : ℕ) < (p.1.2 : ℕ) then
          (((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) * (Complex.I * (x : ℂ))
        else 0
      have hfg : ∀ (p : ι) (ω : Ω), f p ω = g p (upperTriX ε (phi p) ω) := by
        intro p ω
        have hp_le : (p.1.1 : ℕ) ≤ (p.1.2 : ℕ) := p.2
        dsimp [f, g, phi, H, skewNoiseMatrix, Matrix.map, upperTriX]
        by_cases hj : (p.1.1 : ℕ) < (p.1.2 : ℕ)
        · simp [hj]
        · have hji : ¬ (p.1.2 : ℕ) < (p.1.1 : ℕ) := by omega
          simp [hj, hji]
      have hg_meas : ∀ p : ι, Measurable (g p) := by
        intro p
        dsimp [g]
        split_ifs <;> fun_prop
      rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S A hA
      classical
      let B : UpperTriIndex → Set ℝ := fun q =>
        if h : ∃ p : ι, phi p = q then
          g (Classical.choose h) ⁻¹' A (Classical.choose h)
        else Set.univ
      have hB : ∀ p : ι, p ∈ S → B (phi p) = g p ⁻¹' A p := by
        intro p hpS
        have hex : ∃ p' : ι, phi p' = phi p := ⟨p, rfl⟩
        dsimp [B]
        rw [dif_pos hex]
        have hspec : phi (Classical.choose hex) = phi p := Classical.choose_spec hex
        have heq : Classical.choose hex = p := hphi_inj hspec
        rw [heq]
      have hBmeas : ∀ q ∈ S.image phi, MeasurableSet (B q) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hpS, rfl⟩
        rw [hB p hpS]
        exact (hg_meas p) (hA p hpS)
      have hInter : (⋂ p ∈ S, f p ⁻¹' A p) =
          ⋂ q ∈ S.image phi, upperTriX ε q ⁻¹' B q := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage]
        constructor
        · intro h q hq
          rcases Finset.mem_image.mp hq with ⟨p, hpS, rfl⟩
          have hpω : g p (upperTriX ε (phi p) ω) ∈ A p := by
            have := h p hpS
            simpa [f, hfg p ω] using this
          simpa [hB p hpS] using hpω
        · intro h p hpS
          have hq := h (phi p) (Finset.mem_image_of_mem phi hpS)
          have hpω : g p (upperTriX ε (phi p) ω) ∈ A p := by
            simpa [hB p hpS] using hq
          simpa [f, hfg p ω] using hpω
      have hε_ind := (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul).1 hε_indep
      have hmeasure := hε_ind (S.image phi) (sets := B) hBmeas
      change μ (⋂ p ∈ S, f p ⁻¹' A p) = ∏ p ∈ S, μ (f p ⁻¹' A p)
      calc
        μ (⋂ p ∈ S, f p ⁻¹' A p)
            = μ (⋂ q ∈ S.image phi, upperTriX ε q ⁻¹' B q) := by rw [hInter]
        _ = ∏ q ∈ S.image phi, μ (upperTriX ε q ⁻¹' B q) := hmeasure
        _ = ∏ p ∈ S, μ (f p ⁻¹' A p) := by
          rw [Finset.prod_image (s := S) (g := phi)
            (f := fun q : UpperTriIndex => μ (upperTriX ε q ⁻¹' B q)) (hphi_inj.injOn)]
          refine Finset.prod_congr rfl ?_
          intro p hpS
          rw [hB p hpS]
          have hf_eq : f p = (g p) ∘ (upperTriX ε (phi p)) := by
            funext ω
            exact hfg p ω
          rw [hf_eq]
          rfl
    have hMeanExt : ∀ (N : ℕ) (i j : Fin N),
        ∫ ω : Ω, H N ω i j ∂μ = (0 : ℂ) := by
      intro N i j
      dsimp [H, skewNoiseMatrix, Matrix.map]
      by_cases hij : (i : ℕ) < (j : ℕ)
      · simp only [hij, if_true, Matrix.of_apply]
        have hint_real : Integrable (fun ω : Ω => ε i.val j.val ω) μ := by
          exact (hε_memLp ⟨(i.val, j.val), hij⟩ 1 le_rfl).integrable (by norm_num)
        have hint_c : Integrable (fun ω : Ω => (ε i.val j.val ω : ℂ)) μ := hint_real.ofReal
        have hint_Ic : Integrable (fun ω : Ω => Complex.I * (ε i.val j.val ω : ℂ)) μ :=
          hint_c.const_mul Complex.I
        rw [integral_const_mul, integral_const_mul]
        rw [integral_complex_ofReal]
        have hpmean : (∫ ω : Ω, ε i.val j.val ω ∂μ) = 0 :=
          hε_mean ⟨(i.val, j.val), hij⟩
        rw [hpmean]
        simp
      · by_cases hji : (j : ℕ) < (i : ℕ)
        · simp only [hij, hji, if_false, if_true, Matrix.of_apply]
          have hint_real : Integrable (fun ω : Ω => ε j.val i.val ω) μ := by
            exact (hε_memLp ⟨(j.val, i.val), hji⟩ 1 le_rfl).integrable (by norm_num)
          have hint_c : Integrable (fun ω : Ω => (ε j.val i.val ω : ℂ)) μ := hint_real.ofReal
          have hEq :
              (fun ω : Ω =>
                (((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
                  (Complex.I * (-(ε j.val i.val ω : ℂ)))) =
              fun ω : Ω =>
                (-((((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) * Complex.I)) *
                  (ε j.val i.val ω : ℂ) := by
            funext ω
            ring
          simp only [Complex.ofReal_neg]
          rw [hEq, integral_const_mul, integral_complex_ofReal]
          have hpmean : (∫ ω : Ω, ε j.val i.val ω ∂μ) = 0 :=
            hε_mean ⟨(j.val, i.val), hji⟩
          rw [hpmean]
          simp
        · simp only [hij, hji, if_false, Matrix.of_apply]
          simp
    have hMomExt : ∀ p : ℕ, ∃ Cp : ℝ, 0 ≤ Cp ∧
        ∀ (N : ℕ) (i j : Fin N),
          ∫ ω : Ω, ‖((Real.sqrt (N : ℝ)) : ℂ) * H N ω i j‖ ^ p ∂μ ≤ Cp := by
      intro p
      by_cases hp0 : p = 0
      · refine ⟨1, by norm_num, ?_⟩
        intro N i j
        subst p
        simp
      · have hp1 : 1 ≤ p := by omega
        let M : ℝ := ∫ ω : Ω,
          |upperTriX ε upperTriIndex01 ω| ^ p ∂μ
        have hM_nonneg : 0 ≤ M := by
          dsimp [M]
          exact integral_nonneg (fun ω => by positivity)
        refine ⟨(2 : ℝ) ^ p * M, mul_nonneg (by positivity) hM_nonneg, ?_⟩
        intro N i j
        dsimp [H, skewNoiseMatrix, Matrix.map]
        by_cases hij : (i : ℕ) < (j : ℕ)
        · simp only [hij, if_true, Matrix.of_apply]
          have hN2 : 2 ≤ N := by
            have : (i : ℕ) < N := i.isLt
            omega
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          have hNm1pos : (0 : ℝ) < (N : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
            linarith
          have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) - 1) := Real.sqrt_pos.2 hNm1pos
          let r : ℝ := Real.sqrt (N : ℝ) * (Real.sqrt ((N : ℝ) - 1))⁻¹
          have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
          have hr_le_two : r ≤ 2 := by
            have hsq : (Real.sqrt (N : ℝ)) ^ 2 ≤ (2 * Real.sqrt ((N : ℝ) - 1)) ^ 2 := by
              rw [Real.sq_sqrt (le_of_lt hNpos), mul_pow,
                Real.sq_sqrt (le_of_lt hNm1pos)]
              have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
              nlinarith
            have hle_sqrt : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) - 1) := by
              have h := sq_le_sq.mp hsq
              simpa [abs_of_nonneg (Real.sqrt_nonneg (N : ℝ)),
                abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt ((N : ℝ) - 1))] using h
            dsimp [r]
            calc
              Real.sqrt (N : ℝ) * (Real.sqrt ((N : ℝ) - 1))⁻¹
                  ≤ (2 * Real.sqrt ((N : ℝ) - 1)) *
                      (Real.sqrt ((N : ℝ) - 1))⁻¹ := by
                    gcongr
              _ = 2 := by field_simp [hsqrt_pos.ne']
          have hInt_abs : Integrable
              (fun ω : Ω => |ε i.val j.val ω| ^ p) μ := by
            have h := (hε_memLp ⟨(i.val, j.val), hij⟩ p hp1).integrable_norm_pow hp0
            simpa [upperTriX, Real.norm_eq_abs] using h
          have hInt_eq : (∫ ω : Ω, |ε i.val j.val ω| ^ p ∂μ) = M := by
            have hdist := (hε_ident ⟨(i.val, j.val), hij⟩).comp
              (by fun_prop : Measurable (fun x : ℝ => |x| ^ p))
            have heq : (∫ ω : Ω, |ε i.val j.val ω| ^ p ∂μ) =
                ∫ ω : Ω, |upperTriX ε upperTriIndex01 ω| ^ p ∂μ := by
              simpa [upperTriX, Function.comp_def] using hdist.integral_eq
            exact heq
          have hfun : (fun ω : Ω =>
              ‖((Real.sqrt (N : ℝ)) : ℂ) *
                ((((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
                  (Complex.I * (ε i.val j.val ω : ℂ)))‖ ^ p) =
              fun ω : Ω => r ^ p * |ε i.val j.val ω| ^ p := by
            funext ω
            have hprod : ((Real.sqrt (N : ℝ) : ℂ) *
                ((((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
                  (Complex.I * (ε i.val j.val ω : ℂ)))) =
                (r : ℂ) * (Complex.I * (ε i.val j.val ω : ℂ)) := by
              dsimp [r]
              push_cast
              ring
            rw [hprod, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
            rw [Complex.norm_real, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hr_nonneg]
          rw [hfun, integral_const_mul, hInt_eq]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hr_nonneg hr_le_two p) hM_nonneg
        · by_cases hji : (j : ℕ) < (i : ℕ)
          · simp only [hij, hji, if_false, if_true, Matrix.of_apply]
            have hN2 : 2 ≤ N := by
              have : (j : ℕ) < N := j.isLt
              omega
            have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
            have hNm1pos : (0 : ℝ) < (N : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
              linarith
            have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) - 1) := Real.sqrt_pos.2 hNm1pos
            let r : ℝ := Real.sqrt (N : ℝ) * (Real.sqrt ((N : ℝ) - 1))⁻¹
            have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
            have hr_le_two : r ≤ 2 := by
              have hsq : (Real.sqrt (N : ℝ)) ^ 2 ≤ (2 * Real.sqrt ((N : ℝ) - 1)) ^ 2 := by
                rw [Real.sq_sqrt (le_of_lt hNpos), mul_pow,
                  Real.sq_sqrt (le_of_lt hNm1pos)]
                have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
                nlinarith
              have hle_sqrt : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) - 1) := by
                have h := sq_le_sq.mp hsq
                simpa [abs_of_nonneg (Real.sqrt_nonneg (N : ℝ)),
                  abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt ((N : ℝ) - 1))] using h
              dsimp [r]
              calc
                Real.sqrt (N : ℝ) * (Real.sqrt ((N : ℝ) - 1))⁻¹
                    ≤ (2 * Real.sqrt ((N : ℝ) - 1)) *
                        (Real.sqrt ((N : ℝ) - 1))⁻¹ := by
                      gcongr
                _ = 2 := by field_simp [hsqrt_pos.ne']
            have hInt_abs : Integrable
                (fun ω : Ω => |ε j.val i.val ω| ^ p) μ := by
              have h := (hε_memLp ⟨(j.val, i.val), hji⟩ p hp1).integrable_norm_pow hp0
              simpa [upperTriX, Real.norm_eq_abs] using h
            have hInt_eq : (∫ ω : Ω, |ε j.val i.val ω| ^ p ∂μ) = M := by
              have hdist := (hε_ident ⟨(j.val, i.val), hji⟩).comp
                (by fun_prop : Measurable (fun x : ℝ => |x| ^ p))
              have heq : (∫ ω : Ω, |ε j.val i.val ω| ^ p ∂μ) =
                  ∫ ω : Ω, |upperTriX ε upperTriIndex01 ω| ^ p ∂μ := by
                simpa [upperTriX, Function.comp_def] using hdist.integral_eq
              exact heq
            have hfun : (fun ω : Ω =>
                ‖((Real.sqrt (N : ℝ)) : ℂ) *
                  ((((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
                    (Complex.I * (-(ε j.val i.val ω : ℂ))))‖ ^ p) =
                fun ω : Ω => r ^ p * |ε j.val i.val ω| ^ p := by
              funext ω
              have hprod : ((Real.sqrt (N : ℝ) : ℂ) *
                  ((((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
                    (Complex.I * (-(ε j.val i.val ω : ℂ))))) =
                  (r : ℂ) * (Complex.I * (-(ε j.val i.val ω : ℂ))) := by
                dsimp [r]
                push_cast
                ring
              rw [hprod, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
                Complex.norm_real]
              rw [Complex.norm_real, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg hr_nonneg]
            simp only [Complex.ofReal_neg]
            rw [hfun, integral_const_mul, hInt_eq]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hr_nonneg hr_le_two p) hM_nonneg
          · simp only [hij, hji, if_false, Matrix.of_apply]
            have hp_pos : 0 < p := by omega
            simpa [hp_pos.ne'] using
              (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p) hM_nonneg)
    have hVarExt : ∃ Ch : ℝ, 0 < Ch ∧
        ∀ (N : ℕ) (i j : Fin N),
          ∫ ω : Ω, ‖H N ω i j‖ ^ (2 : ℕ) ∂μ ≤ Ch * ((N : ℝ))⁻¹ := by
      refine ⟨2, by norm_num, ?_⟩
      intro N i j
      dsimp [H, skewNoiseMatrix, Matrix.map]
      by_cases hij : (i : ℕ) < (j : ℕ)
      · simp only [hij, if_true, Matrix.of_apply]
        have hN2 : 2 ≤ N := by
          have : (i : ℕ) < N := i.isLt
          omega
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hNm1pos : (0 : ℝ) < (N : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
          linarith
        have hint_sq : Integrable (fun ω : Ω => (ε i.val j.val ω) ^ 2) μ := by
          have h := (hε_memLp ⟨(i.val, j.val), hij⟩ 2 (by norm_num)).integrable_norm_pow
            (by norm_num)
          simpa [upperTriX, Real.norm_eq_abs, sq_abs] using h
        have hfun : (fun ω : Ω =>
            ‖(((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
              (Complex.I * (ε i.val j.val ω : ℂ))‖ ^ (2 : ℕ)) =
            fun ω : Ω => (((N : ℝ) - 1)⁻¹) * (ε i.val j.val ω) ^ 2 := by
          funext ω
          have hsqrt : (Real.sqrt ((N : ℝ) - 1)) ^ 2 = (N : ℝ) - 1 :=
            Real.sq_sqrt (le_of_lt hNm1pos)
          have hs : 0 ≤ (Real.sqrt ((N : ℝ) - 1))⁻¹ := by positivity
          simp only [norm_mul, Complex.norm_I, one_mul, mul_one, Complex.norm_real]
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
            mul_pow, sq_abs, inv_pow, hsqrt]
        rw [hfun, integral_const_mul]
        have hpsecond : (∫ ω : Ω, ε i.val j.val ω ^ 2 ∂μ) = 1 :=
          hε_second ⟨(i.val, j.val), hij⟩
        rw [hpsecond]
        simp only [mul_one]
        rw [inv_eq_one_div]
        have : (1 : ℝ) / ((N : ℝ) - 1) ≤ 2 * (N : ℝ)⁻¹ := by
          field_simp [hNpos.ne', hNm1pos.ne']
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
          nlinarith
        simpa [div_eq_mul_inv] using this
      · by_cases hji : (j : ℕ) < (i : ℕ)
        · simp only [hij, hji, if_false, if_true, Matrix.of_apply]
          have hN2 : 2 ≤ N := by
            have : (j : ℕ) < N := j.isLt
            omega
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          have hNm1pos : (0 : ℝ) < (N : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
            linarith
          have hint_sq : Integrable (fun ω : Ω => (ε j.val i.val ω) ^ 2) μ := by
            have h := (hε_memLp ⟨(j.val, i.val), hji⟩ 2 (by norm_num)).integrable_norm_pow
              (by norm_num)
            simpa [upperTriX, Real.norm_eq_abs, sq_abs] using h
          have hfun : (fun ω : Ω =>
              ‖(((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
                (Complex.I * (-(ε j.val i.val ω : ℂ)))‖ ^ (2 : ℕ)) =
              fun ω : Ω => (((N : ℝ) - 1)⁻¹) * (ε j.val i.val ω) ^ 2 := by
            funext ω
            have hsqrt : (Real.sqrt ((N : ℝ) - 1)) ^ 2 = (N : ℝ) - 1 :=
              Real.sq_sqrt (le_of_lt hNm1pos)
            have hs : 0 ≤ (Real.sqrt ((N : ℝ) - 1))⁻¹ := by positivity
            simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, mul_one,
              Complex.norm_real]
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
              mul_pow, sq_abs, inv_pow, hsqrt]
          simp only [Complex.ofReal_neg]
          rw [hfun, integral_const_mul]
          have hpsecond : (∫ ω : Ω, ε j.val i.val ω ^ 2 ∂μ) = 1 :=
            hε_second ⟨(j.val, i.val), hji⟩
          rw [hpsecond]
          simp only [mul_one]
          rw [inv_eq_one_div]
          have : (1 : ℝ) / ((N : ℝ) - 1) ≤ 2 * (N : ℝ)⁻¹ := by
            field_simp [hNpos.ne', hNm1pos.ne']
            have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
            nlinarith
          simpa [div_eq_mul_inv] using this
        · simp only [hij, hji, if_false, Matrix.of_apply]
          simp
    have hSdomExt : ∀ (N : ℕ), 1 ≤ N →
        ∀ z ∈ Sdom N, |z.re| ≤ (1 / 10 : ℝ)⁻¹ ∧
          (N : ℝ) ^ (-1 + (1 / 10 : ℝ)) ≤ z.im ∧ z.im ≤ (1 / 10 : ℝ)⁻¹ := by
      intro N hN z hz
      refine ⟨?_, ?_, ?_⟩
      · norm_num
        linarith [hz.1]
      · have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hN)
        by_cases hN1 : N = 1
        · subst N
          simpa using hz.2.1
        · have h2 : 2 ≤ N := by omega
          have hbase : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
          have hpow : (N : ℝ) ^ (-1 + (1 / 10 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
            (Real.rpow_le_rpow_left_iff hbase).2 (by norm_num)
          exact hpow.trans hz.2.1
      · norm_num
        linarith [hz.2.2]
    have hmLowerExt : ∀ (N : ℕ), 1 ≤ N →
        ∀ z ∈ Sdom N, c ≤ ‖msc z‖ := by
      intro N hN z hz
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hN)
      have himpos : 0 < z.im :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos (-(1 / 2 : ℝ))) hz.2.1
      exact le_trans hc_le_c0 ((hm_bounds z himpos hz.2.2 hz.1).1)
    have hmUpperExt : ∀ (N : ℕ), 1 ≤ N →
        ∀ z ∈ Sdom N, ‖msc z‖ ≤ C0 := by
      intro N hN z hz
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hN)
      have himpos : 0 < z.im :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos (-(1 / 2 : ℝ))) hz.2.1
      exact (hm_bounds z himpos hz.2.2 hz.1).2.1
    have hPsiLowerExt : ∀ (N : ℕ), 1 ≤ N →
        ∀ z ∈ Sdom N, c * ((N : ℝ)⁻¹) ≤ Psi N z := by
      intro N hN z hz
      have hc1 : c ≤ 1 := by linarith [hc_le_twentieth]
      by_cases hN1 : N = 1
      · subst N
        simp [Psi]
        linarith [hc_le_twentieth]
      · have hbase : (1 : ℝ) < (N : ℝ) := by
          have h2 : 2 ≤ N := by omega
          exact_mod_cast (by omega : 1 < N)
        have hNnonneg : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
        have hpow := (Real.rpow_le_rpow_left_iff hbase).2 (show (-1 : ℝ) ≤ -(1 / 4 : ℝ) by norm_num)
        simp only [Psi]
        calc
          c * ((N : ℝ)⁻¹) ≤ 1 * ((N : ℝ)⁻¹) := by gcongr
          _ = ((N : ℝ)⁻¹) := by ring
          _ = (N : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
          _ ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := hpow
    have hPsiUpperExt : ∀ (N : ℕ), 1 ≤ N →
        ∀ z ∈ Sdom N, Psi N z ≤ (N : ℝ) ^ (-c) := by
      intro N hN z hz
      by_cases hN1 : N = 1
      · subst N
        simp [Psi]
      · have hbase : (1 : ℝ) < (N : ℝ) := by
          have h2 : 2 ≤ N := by omega
          exact_mod_cast (by omega : 1 < N)
        have hexp : -(1 / 4 : ℝ) ≤ -c := by linarith [hc_le_quarter]
        exact (Real.rpow_le_rpow_left_iff hbase).2 hexp
    have hPsiNonnegExt : ∀ (N : ℕ), 1 ≤ N →
        ∀ z ∈ Sdom N, 0 ≤ Psi N z := by
      intro N hN z hz
      exact Real.rpow_nonneg (Nat.cast_nonneg N) _

    have hEntryExt : ∀ eps : ℝ, 0 < eps → ∀ D : ℝ, 0 < D →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z ∈ Sdom N, ∀ i j : Fin N,
          μ (Set.preimage (fun ω : Ω =>
              ‖((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j
                - (if i = j then msc z else 0)‖)
              (Set.Ioi ((N : ℝ) ^ eps * Psi N z)))
            ≤ ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
      intro eps heps D hD
      have hchild := standardized_entrywise_resolvent_bound_f127a27d
        ε hε_meas hε_indep hε_ident hε_memLp hε_mean hε_second
        (eps / 2) (by linarith) D hD
      obtain ⟨N1, hN1⟩ := hchild
      rcases hPi_upper with ⟨Cpi, hCpi_pos, Npi, hNpi4, hPiN⟩
      obtain ⟨Npow, hNpow⟩ := exists_nat_gt (Cpi ^ (2 / eps))
      let N₀ : ℕ := max (max N1 Npi) (max Npow 8)
      refine ⟨N₀, ?_⟩
      intro N hN z hz i j
      have hNN1 : N1 ≤ N := by dsimp [N₀] at hN; omega
      have hNNpi : Npi ≤ N := by dsimp [N₀] at hN; omega
      have hNNpow : Npow ≤ N := by dsimp [N₀] at hN; omega
      have hN8 : 8 ≤ N := by dsimp [N₀] at hN; omega
      have hN3 : 3 ≤ N := by omega
      have hN2 : 2 ≤ N := by omega
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hNatCast : (((N - 1 : ℕ) : ℝ)) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N)]
        norm_num
      have hNge_pow : Cpi ≤ (N : ℝ) ^ (eps / 2) := by
        have hNgt : Cpi ^ (2 / eps) < (N : ℝ) := by
          have hle_nat : (Npow : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNNpow
          exact lt_of_lt_of_le hNpow hle_nat
        have hNpow_nonneg : 0 ≤ Cpi ^ (2 / eps) := Real.rpow_nonneg hCpi_pos.le _
        have hstep : (Cpi ^ (2 / eps)) ^ (eps / 2) ≤ (N : ℝ) ^ (eps / 2) := by
          refine Real.rpow_le_rpow hNpow_nonneg (le_of_lt hNgt) ?_
          linarith
        have hcomp : (Cpi ^ (2 / eps)) ^ (eps / 2) = Cpi := by
          rw [← Real.rpow_mul hCpi_pos.le]
          have hmul : (2 / eps) * (eps / 2) = (1 : ℝ) := by
            field_simp [heps.ne']
          rw [hmul, Real.rpow_one]
        exact hcomp ▸ hstep
      have hPi_z : Pi N z ≤ Cpi * (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
        hPiN N hNNpi z hz
      have hNhalf_nonneg : 0 ≤ (N : ℝ) ^ (eps / 2) := Real.rpow_nonneg hNpos.le _
      have hquarter_nonneg : 0 ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_nonneg hNpos.le _
      have hbound : (N : ℝ) ^ (eps / 2) * Pi N z ≤
          (N : ℝ) ^ eps * Psi N z := by
        have h1 : (N : ℝ) ^ (eps / 2) * Pi N z ≤
            (N : ℝ) ^ (eps / 2) * (Cpi * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hPi_z hNhalf_nonneg
        have h2 : Cpi * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
            (N : ℝ) ^ (eps / 2) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          exact mul_le_mul_of_nonneg_right hNge_pow hquarter_nonneg
        have h3 : (N : ℝ) ^ (eps / 2) *
              (Cpi * (N : ℝ) ^ (-(1 / 4 : ℝ))) ≤
            (N : ℝ) ^ (eps / 2) *
              ((N : ℝ) ^ (eps / 2) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left h2 hNhalf_nonneg
        have hpows : (N : ℝ) ^ (eps / 2) * (N : ℝ) ^ (eps / 2) =
            (N : ℝ) ^ eps := by
          rw [← Real.rpow_add hNpos]
          congr 1
          ring
        have h4 : (N : ℝ) ^ (eps / 2) *
              ((N : ℝ) ^ (eps / 2) * (N : ℝ) ^ (-(1 / 4 : ℝ))) =
            (N : ℝ) ^ eps * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [← mul_assoc, hpows]
        calc
          (N : ℝ) ^ (eps / 2) * Pi N z
              ≤ (N : ℝ) ^ (eps / 2) * (Cpi * (N : ℝ) ^ (-(1 / 4 : ℝ))) := h1
          _ ≤ (N : ℝ) ^ (eps / 2) *
                ((N : ℝ) ^ (eps / 2) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := h3
          _ = (N : ℝ) ^ eps * (N : ℝ) ^ (-(1 / 4 : ℝ)) := h4
          _ = (N : ℝ) ^ eps * Psi N z := by rfl
      have hzlow : (N : ℝ) ^ (-1 / 2 : ℝ) ≤ z.im := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
        exact hz.2.1
      have hEvent := hN1 N hNN1 z hz.1 hzlow hz.2.2
      let ChildSet : Set Ω := {ω : Ω |
        (N : ℝ) ^ (eps / 2) * Pi N z <
          ⨆ k : Fin N, ⨆ l : Fin N,
            ‖((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) k l
              - (if k = l then msc z else 0)‖}
      have hChildM : μ ChildSet ≤ ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
        dsimp [ChildSet]
        simpa [Pi, msc, H, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hEvent
      refine le_trans (measure_mono ?_) hChildM
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_Ioi] at hω
      have hω' : (N : ℝ) ^ eps * Psi N z <
          ‖((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j
            - (if i = j then msc z else 0)‖ := by
        simpa [H] using hω
      have hlt : (N : ℝ) ^ (eps / 2) * Pi N z <
          ⨆ k : Fin N, ⨆ l : Fin N,
            ‖((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) k l
              - (if k = l then msc z else 0)‖ := by
        refine lt_of_le_of_lt hbound (lt_of_lt_of_le hω' ?_)
        exact le_trans
          (Finite.le_ciSup (fun l : Fin N =>
            ‖((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i l
              - (if i = l then msc z else 0)‖) j)
          (Finite.le_ciSup (fun k : Fin N => ⨆ l : Fin N,
            ‖((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) k l
              - (if k = l then msc z else 0)‖) i)
      dsimp [ChildSet]
      exact hlt
    have hExt := ext_a_bloemendal_l_erdos_a_knowles_h_t_yau_and_j_yin_4e38c0b2
      (fun _ : ℕ => Ω) (fun _ => mΩ) (fun _ => μ) (fun _ => isProb)
      H hHermExt hIndepExt hMeanExt hMomExt hVarExt
      (1 / 10 : ℝ) (by norm_num) (by norm_num)
      Sdom hSdomExt
      (fun _ z => msc z) Psi c C0 hc hC0
      hmLowerExt hmUpperExt hPsiLowerExt hPsiUpperExt hPsiNonnegExt hEntryExt
    have hInner_le_one : ∀ N : ℕ, 2 ≤ N → ‖conjInner (w N) (v N)‖ ≤ 1 := by
      intro N hN
      have hN1 : 1 ≤ N := by omega
      calc
        ‖conjInner (w N) (v N)‖
            = ‖∑ i : Fin N, star (w N i) * v N i‖ := rfl
        _ ≤ ∑ i : Fin N, ‖star (w N i) * v N i‖ := norm_sum_le _ _
        _ = ∑ i : Fin N, ‖w N i‖ * ‖v N i‖ := by simp [norm_mul]
        _ ≤ ∑ i : Fin N, (‖w N i‖ ^ 2 + ‖v N i‖ ^ 2) / 2 := by
              apply Finset.sum_le_sum
              intro i hi
              nlinarith [sq_nonneg (‖w N i‖ - ‖v N i‖)]
        _ = ((∑ i : Fin N, ‖w N i‖ ^ 2) + ∑ i : Fin N, ‖v N i‖ ^ 2) / 2 := by
              rw [← Finset.sum_div, ← Finset.sum_add_distrib]
        _ = 1 := by rw [hw N hN1, hv N hN1]; norm_num
    let e : ℝ := ε0 / 4
    have he : 0 < e := by dsimp [e]; linarith
    have he_diff : 0 < ε0 - e := by dsimp [e]; linarith
    let Daux : ℝ := D + 2
    have hDaux : 0 < Daux := by dsimp [Daux]; linarith
    obtain ⟨Nvec, hNvec⟩ := hExt e he Daux hDaux
    have hDiagEv := standardized_entrywise_resolvent_bound_f127a27d
      ε hε_meas hε_indep hε_ident hε_memLp hε_mean hε_second e he Daux hDaux
    obtain ⟨Ndiag, hNdiag⟩ := hDiagEv
    rcases hPi_upper with ⟨Cpi, hCpi_pos, Npi, hNpi4, hPiN⟩
    obtain ⟨Nabs, hNabs⟩ := exists_nat_gt ((1 + Cpi) ^ (1 / (ε0 - e)))
    let N0 : ℕ := max (max Nvec Ndiag) (max Npi (max Nabs 2))
    refine Exists.intro N0 ?_
    refine ⟨?_, ?_⟩
    · dsimp [N0]; omega
    · intro N hN z hz
      have hNNvec : Nvec ≤ N := by dsimp [N0] at hN; omega
      have hNNdiag : Ndiag ≤ N := by dsimp [N0] at hN; omega
      have hNNpi : Npi ≤ N := by dsimp [N0] at hN; omega
      have hNNabs : Nabs ≤ N := by dsimp [N0] at hN; omega
      have hN2 : 2 ≤ N := by dsimp [N0] at hN; omega
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hCabs : (1 + Cpi) ≤ (N : ℝ) ^ (ε0 - e) := by
        have hNgt : (1 + Cpi) ^ (1 / (ε0 - e)) < (N : ℝ) := by
          have hle_nat : (Nabs : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNNabs
          exact lt_of_lt_of_le hNabs hle_nat
        have hunit : 0 ≤ (1 + Cpi) ^ (1 / (ε0 - e)) :=
          Real.rpow_nonneg (by positivity) _
        have hstep : ((1 + Cpi) ^ (1 / (ε0 - e))) ^ (ε0 - e) ≤
            (N : ℝ) ^ (ε0 - e) := by
          refine Real.rpow_le_rpow hunit (le_of_lt hNgt) (le_of_lt he_diff)
        have hcomp : ((1 + Cpi) ^ (1 / (ε0 - e))) ^ (ε0 - e) = (1 + Cpi) := by
          rw [← Real.rpow_mul (by positivity : 0 ≤ (1 + Cpi))]
          have hmul : (1 / (ε0 - e)) * (ε0 - e) = 1 := by
            field_simp [he_diff.ne']
          rw [hmul, Real.rpow_one]
        exact hcomp ▸ hstep
      have hPi_z : Pi N z ≤ Cpi * (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
        hPiN N hNNpi z hz
      let G : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω =>
        (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹
      let Sext : Set Ω :=
        {ω : Ω | (N : ℝ) ^ e * Psi N z <
          ‖conjInner (w N) ((G ω).mulVec (v N)) -
            (N : ℂ)⁻¹ * Matrix.trace (G ω) * conjInner (w N) (v N)‖}
      let Sdiag : Set Ω :=
        {ω : Ω | ∃ i j : Fin N,
          (N : ℝ) ^ e * Pi N z <
            ‖(G ω) i j - (if i = j then msc z else 0)‖}
      let Tset : Set Ω :=
        {ω : Ω | (N : ℝ) ^ ε0 * (N : ℝ) ^ (-(1 / 4 : ℝ)) <
          ‖conjInner (w N)
            (((G ω - msc z • (1 : Matrix (Fin N) (Fin N) ℂ)).mulVec (v N)))‖}
      have hExtMeas : μ Sext ≤ ENNReal.ofReal ((N : ℝ) ^ (-Daux)) := by
        simpa [Sext, G] using hNvec N hNNvec z hz (v N) (w N)
      have hzlow : (N : ℝ) ^ (-1 / 2 : ℝ) ≤ z.im := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
        exact hz.2.1
      have hDiagCore := hNdiag N hNNdiag z hz.1 hzlow hz.2.2
      have hDiagSup : μ {ω : Ω |
          (N : ℝ) ^ e * Pi N z <
            ⨆ i : Fin N, ⨆ j : Fin N,
              ‖(G ω) i j - (if i = j then msc z else 0)‖}
          ≤ ENNReal.ofReal ((N : ℝ) ^ (-Daux)) := by
        simpa [G, Pi, msc, H, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hDiagCore
      have hDiagMeas : μ Sdiag ≤ ENNReal.ofReal ((N : ℝ) ^ (-Daux)) := by
        refine le_trans (measure_mono ?_) hDiagSup
        intro ω hω
        dsimp [Sdiag] at hω
        rcases hω with ⟨i, j, hij⟩
        exact lt_of_lt_of_le hij <| le_trans
          (Finite.le_ciSup (fun l : Fin N =>
            ‖(G ω) i l - (if i = l then msc z else 0)‖) j)
          (Finite.le_ciSup (fun k : Fin N => ⨆ l : Fin N,
            ‖(G ω) k l - (if k = l then msc z else 0)‖) i)
      have hTsubset : Tset ⊆ Sext ∪ Sdiag := by
        intro ω hω
        by_contra hnot
        have hnotExt : ω ∉ Sext := fun h => hnot (Or.inl h)
        have hnotDiag : ω ∉ Sdiag := fun h => hnot (Or.inr h)
        have hExtLe : ‖conjInner (w N) ((G ω).mulVec (v N)) -
            (N : ℂ)⁻¹ * Matrix.trace (G ω) * conjInner (w N) (v N)‖ ≤
            (N : ℝ) ^ e * Psi N z := by
          exact le_of_not_gt (by simpa [Sext] using hnotExt)
        have hDiagAll : ∀ i j : Fin N,
            ‖(G ω) i j - (if i = j then msc z else 0)‖ ≤ (N : ℝ) ^ e * Pi N z := by
          intro i j
          refine le_of_not_gt ?_
          intro hlt
          apply hnotDiag
          simp only [Sdiag, Set.mem_setOf_eq]
          exact ⟨i, j, hlt⟩
        have hCI_sub : ∀ a b : Fin N → ℂ,
            conjInner (w N) (a - b) = conjInner (w N) a - conjInner (w N) b := by
          intro a b
          simp [conjInner, mul_sub, Finset.sum_sub_distrib]
        have hCI_smul : ∀ (c : ℂ) (a : Fin N → ℂ),
            conjInner (w N) (c • a) = c * conjInner (w N) a := by
          intro c a
          simp only [conjInner, _root_.Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        let C : ℂ := conjInner (w N) (v N)
        have hdecomp :
            conjInner (w N)
                (((G ω - msc z • (1 : Matrix (Fin N) (Fin N) ℂ)).mulVec (v N))) =
              (conjInner (w N) ((G ω).mulVec (v N)) -
                  (N : ℂ)⁻¹ * Matrix.trace (G ω) * C) +
                (((N : ℂ)⁻¹ * Matrix.trace (G ω)) - msc z) * C := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          rw [hCI_sub, hCI_smul]
          dsimp [C]
          ring
        have htrace_le : ‖(N : ℂ)⁻¹ * Matrix.trace (G ω) - msc z‖ ≤
            (N : ℝ) ^ e * Pi N z := by
          have hdiag : ∀ i : Fin N, ‖(G ω) i i - msc z‖ ≤ (N : ℝ) ^ e * Pi N z := by
            intro i
            simpa using hDiagAll i i
          have htrace_id : (N : ℂ)⁻¹ * Matrix.trace (G ω) - msc z =
              (N : ℂ)⁻¹ * ∑ i : Fin N, ((G ω) i i - msc z) := by
            have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
            have hsum_sub : (∑ i : Fin N, ((G ω) i i - msc z)) =
                (∑ i : Fin N, (G ω) i i) - (N : ℂ) * msc z := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
            simp only [Matrix.trace, Matrix.diag]
            rw [hsum_sub, mul_sub]
            have hmul : (N : ℂ)⁻¹ * ((N : ℂ) * msc z) = msc z := by
              field_simp [hNc]
            rw [hmul]
          rw [htrace_id]
          calc
            ‖(N : ℂ)⁻¹ * ∑ i : Fin N, ((G ω) i i - msc z)‖
                = ‖(N : ℂ)⁻¹‖ * ‖∑ i : Fin N, ((G ω) i i - msc z)‖ :=
                  norm_mul _ _
            _ ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(G ω) i i - msc z‖ := by
                  have hinvnorm : ‖(N : ℂ)⁻¹‖ = (N : ℝ)⁻¹ := by simp
                  rw [hinvnorm]
                  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            _ ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N, ((N : ℝ) ^ e * Pi N z) := by
                  exact mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum (fun i hi => hdiag i)) (by positivity)
            _ = ((N : ℝ)⁻¹) * ((N : ℝ) * ((N : ℝ) ^ e * Pi N z)) := by
                  congr 1
                  simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
            _ = (N : ℝ) ^ e * Pi N z := by
                  field_simp [hNpos.ne']
        have hPi_nonneg : 0 ≤ Pi N z := by
          have himpos : 0 < z.im := by
            have hpowpos : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_pos_of_pos hNpos _
            linarith [hz.2.1]
          have hNm1pos : 0 < (N : ℝ) - 1 := by
            have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
            linarith
          dsimp [Pi]
          positivity
        have hNepos : 0 ≤ (N : ℝ) ^ e := Real.rpow_nonneg hNpos.le _
        have hNormBC :
            ‖(((N : ℂ)⁻¹ * Matrix.trace (G ω)) - msc z) * C‖ =
              ‖(N : ℂ)⁻¹ * Matrix.trace (G ω) - msc z‖ * ‖C‖ :=
          norm_mul _ _
        have hCnorm : ‖C‖ ≤ 1 := by
          dsimp [C]
          exact hInner_le_one N hN2
        have hdelta_nonneg : 0 ≤ (N : ℝ) ^ e * Pi N z := mul_nonneg hNepos hPi_nonneg
        have hvec_plus :
            ‖(conjInner (w N) ((G ω).mulVec (v N)) -
                (N : ℂ)⁻¹ * Matrix.trace (G ω) * C) +
              (((N : ℂ)⁻¹ * Matrix.trace (G ω)) - msc z) * C‖ ≤
            (1 + Cpi) * ((N : ℝ) ^ e * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
          calc
            ‖(conjInner (w N) ((G ω).mulVec (v N)) -
                  (N : ℂ)⁻¹ * Matrix.trace (G ω) * C) +
                (((N : ℂ)⁻¹ * Matrix.trace (G ω)) - msc z) * C‖
                ≤ ‖conjInner (w N) ((G ω).mulVec (v N)) -
                    (N : ℂ)⁻¹ * Matrix.trace (G ω) * C‖ +
                  ‖(((N : ℂ)⁻¹ * Matrix.trace (G ω)) - msc z) * C‖ :=
                    norm_add_le _ _
            _ ≤ (N : ℝ) ^ e * Psi N z +
                  ((N : ℝ) ^ e * Pi N z) * 1 := by
                  rw [hNormBC]
                  gcongr
            _ = (N : ℝ) ^ e * (N : ℝ) ^ (-(1 / 4 : ℝ)) +
                  (N : ℝ) ^ e * Pi N z := by
                  simp [Psi]
            _ ≤ (N : ℝ) ^ e * (N : ℝ) ^ (-(1 / 4 : ℝ)) +
                  (N : ℝ) ^ e * (Cpi * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
                  gcongr
            _ = (1 + Cpi) * ((N : ℝ) ^ e * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
                  ring
        have hCmul : (1 + Cpi) * ((N : ℝ) ^ e * (N : ℝ) ^ (-(1 / 4 : ℝ))) ≤
            (N : ℝ) ^ ε0 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          have hquarter : 0 ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
            Real.rpow_nonneg hNpos.le _
          have hprod_nonneg : 0 ≤ (N : ℝ) ^ e * (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
            mul_nonneg hNepos hquarter
          have h1 := mul_le_mul_of_nonneg_right hCabs hprod_nonneg
          have hpowe : (N : ℝ) ^ (ε0 - e) *
                ((N : ℝ) ^ e * (N : ℝ) ^ (-(1 / 4 : ℝ))) =
              (N : ℝ) ^ ε0 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
            have hmul : (N : ℝ) ^ (ε0 - e) * (N : ℝ) ^ e = (N : ℝ) ^ ε0 := by
              rw [← Real.rpow_add hNpos]
              congr 1
              ring
            calc
              (N : ℝ) ^ (ε0 - e) *
                    ((N : ℝ) ^ e * (N : ℝ) ^ (-(1 / 4 : ℝ)))
                  = ((N : ℝ) ^ (ε0 - e) * (N : ℝ) ^ e) *
                      (N : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
              _ = (N : ℝ) ^ ε0 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hmul]
          exact h1.trans_eq hpowe
        have htarget_le :
            ‖conjInner (w N)
                (((G ω - msc z • (1 : Matrix (Fin N) (Fin N) ℂ)).mulVec (v N)))‖ ≤
              (N : ℝ) ^ ε0 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [hdecomp]
          exact (hvec_plus.trans hCmul)
        have hω' : (N : ℝ) ^ ε0 * (N : ℝ) ^ (-(1 / 4 : ℝ)) <
            ‖conjInner (w N)
              (((G ω - msc z • (1 : Matrix (Fin N) (Fin N) ℂ)).mulVec (v N)))‖ := by
          simpa [Tset] using hω
        exact not_lt_of_ge htarget_le hω'
      have hMeasUnion : μ Tset ≤ μ Sext + μ Sdiag := by
        exact le_trans (measure_mono hTsubset) (measure_union_le Sext Sdiag)
      have hMeasT : μ Tset ≤ ENNReal.ofReal ((N : ℝ) ^ (-Daux)) +
          ENNReal.ofReal ((N : ℝ) ^ (-Daux)) := by
        exact le_trans hMeasUnion (add_le_add hExtMeas hDiagMeas)
      have hRealT : μ.real Tset ≤ 2 * (N : ℝ) ^ (-Daux) := by
        rw [MeasureTheory.measureReal_def]
        have htop : ENNReal.ofReal ((N : ℝ) ^ (-Daux)) +
            ENNReal.ofReal ((N : ℝ) ^ (-Daux)) ≠ ⊤ := by simp
        have hto := ENNReal.toReal_mono htop hMeasT
        refine hto.trans_eq ?_
        have hnn : 0 ≤ (N : ℝ) ^ (-Daux) := Real.rpow_nonneg hNpos.le _
        simp [ENNReal.toReal_add, ENNReal.toReal_ofReal hnn]
        ring
      have hFinal : 2 * (N : ℝ) ^ (-Daux) ≤ (N : ℝ) ^ (-D) := by
        have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        have hN2pow : (2 : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          nlinarith [sq_nonneg ((N : ℝ) - 2)]
        have hmul := mul_le_mul_of_nonneg_right hN2pow
          (Real.rpow_nonneg hNpos.le (-Daux))
        have hsumexp : (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-Daux) =
            (N : ℝ) ^ (-D) := by
          rw [← Real.rpow_add hNpos]
          congr 1
          dsimp [Daux]
          ring
        exact hmul.trans_eq hsumexp
      change μ.real Tset ≤ (N : ℝ) ^ (-D)
      exact hRealT.trans hFinal
  · intro ω hω
    have hge : ∀ᶠ n : ℕ in atTop, 2 ≤ n :=
      Filter.eventually_atTop.2 ⟨2, fun n hn => hn⟩
    filter_upwards [hω, hge] with n hn hn2 z hz
    simpa [H] using hn z hz
  /- @proof-region region.target-node.session.dd122b4df00c5379 end -/

end Statlib.Imported

