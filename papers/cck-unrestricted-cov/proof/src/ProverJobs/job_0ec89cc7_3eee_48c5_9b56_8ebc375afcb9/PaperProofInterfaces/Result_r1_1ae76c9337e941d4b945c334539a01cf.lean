import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530
set_option maxHeartbeats 2000000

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

theorem paper_3dfa0199a8784a6aaa3bfad56b66a530 :
    ∃ A cStar C : ℝ, 8 ≤ A ∧ 0 < cStar ∧ 0 < C ∧
      ∀ {Ω : Type u} {ΩG : Type v} [MeasurableSpace Ω] [MeasurableSpace ΩG]
        (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (n p r : ℕ) (delta : ℝ) (xi : Fin n → Ω → Fin p → ℝ)
        (W : Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
        (Gamma : Matrix (Fin p) (Fin r) ℝ) (G : ΩG → Fin r → ℝ),
        0 < n → 0 < p → 0 ≤ delta →
        (∀ i : Fin n, Measurable (xi i)) → iIndepFun xi P →
        (∀ i : Fin n, (∫ ω, xi i ω ∂P) = 0) →
        (∀ i : Fin n, ∀ᵐ ω ∂P, ‖xi i ω‖ ≤ delta) →
        Measurable W → (W =ᵐ[P] (fun ω : Ω => ∑ i : Fin n, xi i ω)) →
        (∀ j k : Fin p, Sigma j k = covariance (fun ω => W ω j) (fun ω => W ω k) P) →
        (∀ j : Fin p, Sigma j j = 1) →
        r = Sigma.rank → Gamma.rank = r → Sigma = Gamma * Gamma.transpose →
        Measurable G → IsGaussian (Measure.map G Q) → (∫ ωG, G ωG ∂Q) = 0 →
        (∀ j k : Fin r, covariance (fun ωG => G ωG j) (fun ωG => G ωG k) Q =
          (1 : Matrix (Fin r) (Fin r) ℝ) j k) →
        let zeta : Fin n → Ω → Fin r → ℝ :=
          fun i ω => h1SupportCoordinates Gamma (xi i ω)
        let Z : ΩG → Fin p → ℝ := fun ωG => Gamma.mulVec (G ωG)
        let m : ℕ := p + p
        let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
        let gSigma : ℝ := ∫ ωG, ‖Z ωG‖ ∂Q
        let kappa : ℝ := min (Real.sqrt L) (1 + max (∫ ω, ‖W ω‖ ∂P) gSigma)
        ∀ h : ℝ, 0 < h → A * delta ≤ h → h * L ≤ cStar →
          let eps : ℝ := L * h ^ (2 : ℕ)
          let path : (Fin (p + p) → ℝ) → ℝ → ℝ :=
            fun a t => h1SeededExpectation P Q zeta G Gamma a h eps t
          ∀ b c : ℝ, 0 ≤ b → b ≤ c → c ≤ (1 : ℝ) / 2 →
            (c ≤ h ^ (2 : ℕ) * (m : ℝ) ^ (6 : ℕ) ∨ b ≥ ((m : ℝ) ^ (6 : ℕ))⁻¹) →
            sSup (Set.range (fun a : Fin (p + p) → ℝ => |path a c - path a b|)) ≤
              C * h * kappa * L
:= by
  /- @proof-region region.root.e602b66e65a6 begin -/
  classical
  obtain ⟨Creg, hCreg, hreg⟩ := regularization_loss_31af689f
  obtain ⟨Cdrift, hCdrift, hdrift⟩ := paired_drift_44b9da0c.{0, v, 0}
  let A : ℝ := 10000000
  let cStar : ℝ := 1 / 8
  have hmain : ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} {ΩG : Type v} [MeasurableSpace Ω] [MeasurableSpace ΩG]
        (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (n p r : ℕ) (delta : ℝ) (xi : Fin n → Ω → Fin p → ℝ)
        (W : Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
        (Gamma : Matrix (Fin p) (Fin r) ℝ) (G : ΩG → Fin r → ℝ),
        0 < n → 0 < p → 0 ≤ delta →
        (∀ i : Fin n, Measurable (xi i)) → iIndepFun xi P →
        (∀ i : Fin n, (∫ ω, xi i ω ∂P) = 0) →
        (∀ i : Fin n, ∀ᵐ ω ∂P, ‖xi i ω‖ ≤ delta) →
        Measurable W → (W =ᵐ[P] (fun ω : Ω => ∑ i : Fin n, xi i ω)) →
        (∀ j k : Fin p, Sigma j k = covariance (fun ω => W ω j) (fun ω => W ω k) P) →
        (∀ j : Fin p, Sigma j j = 1) →
        r = Sigma.rank → Gamma.rank = r → Sigma = Gamma * Gamma.transpose →
        Measurable G → IsGaussian (Measure.map G Q) → (∫ ωG, G ωG ∂Q) = 0 →
        (∀ j k : Fin r, covariance (fun ωG => G ωG j) (fun ωG => G ωG k) Q =
          (1 : Matrix (Fin r) (Fin r) ℝ) j k) →
        let zeta : Fin n → Ω → Fin r → ℝ :=
          fun i ω => h1SupportCoordinates Gamma (xi i ω)
        let Z : ΩG → Fin p → ℝ := fun ωG => Gamma.mulVec (G ωG)
        let m : ℕ := p + p
        let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
        let gSigma : ℝ := ∫ ωG, ‖Z ωG‖ ∂Q
        let kappa : ℝ := min (Real.sqrt L) (1 + max (∫ ω, ‖W ω‖ ∂P) gSigma)
        ∀ h : ℝ, 0 < h → A * delta ≤ h → h * L ≤ cStar →
          let eps : ℝ := L * h ^ (2 : ℕ)
          let path : (Fin (p + p) → ℝ) → ℝ → ℝ :=
            fun a t => h1SeededExpectation P Q zeta G Gamma a h eps t
          ∀ b c : ℝ, 0 ≤ b → b ≤ c → c ≤ (1 : ℝ) / 2 →
            (c ≤ h ^ (2 : ℕ) * (m : ℝ) ^ (6 : ℕ) ∨ b ≥ ((m : ℝ) ^ (6 : ℕ))⁻¹) →
            sSup (Set.range (fun a : Fin (p + p) → ℝ => |path a c - path a b|)) ≤
              C * h * kappa * L := by
    let C0 : ℝ := 1000000000000
    let C : ℝ := 16 * C0 * (Creg + Cdrift + 1)
    have hC0 : 0 < C0 := by norm_num [C0]
    have hC : 0 < C := mul_pos (mul_pos (by norm_num) hC0) (by linarith)
    have hcoef : C0 * (Creg + 3 * Cdrift + 2) * 2 ≤ C := by
      dsimp only [C]
      nlinarith only [mul_nonneg hC0.le hCreg.le, mul_nonneg hC0.le hCdrift.le, hC0.le]
    have hfinalScale (ell h k L : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k) (hL : 0 ≤ L)
        (hs : ell ≤ 2 * h) :
        C0 * (Creg + 3 * Cdrift) * (ell * L) * k + 2 * (C0 * (ell * L) * k) ≤ C * h * k * L := by
      have hleft : 0 ≤ C0 * (Creg + 3 * Cdrift + 2) :=
        mul_nonneg hC0.le (by linarith only [hCreg, hCdrift])
      calc
        _ = (C0 * (Creg + 3 * Cdrift + 2)) * ell * (k * L) := by ring
        _ ≤ (C0 * (Creg + 3 * Cdrift + 2)) * (2 * h) * (k * L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hleft) (mul_nonneg hk hL)
        _ = (C0 * (Creg + 3 * Cdrift + 2) * 2) * h * k * L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hh) hk) hL
    refine ⟨C, hC, ?_⟩
    intro Ω ΩG _ _ P Q _ _ n p r delta xi W Sigma Gamma G
    intro hn hp hdelta hxi_meas hxi_indep hxi_center hxi_bound hW_meas hW_sum
    intro hSigma hdiag hrank hGamma_rank hfactor hG_meas hG_gauss hG_center hG_cov
    intro zeta Z m L gSigma kappa h hh hAdelta hhL eps path b c hb hbc hc hbranch
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hL : 1 ≤ L := by
      change 1 ≤ Real.log (Real.exp 1 * (p : ℝ))
      rw [Real.log_mul (Real.exp_ne_zero _) (by linarith : (p : ℝ) ≠ 0), Real.log_exp]
      linarith [Real.log_nonneg hpR]
    have hLpos : 0 < L := by linarith
    have hkappa : 1 ≤ kappa := by
      apply le_min
      · exact (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) hLpos.le).mpr (by simpa using hL)
      · have hWn : 0 ≤ ∫ ω, ‖W ω‖ ∂P := by positivity
        linarith [le_max_left (∫ ω, ‖W ω‖ ∂P) gSigma]
    have hkappa_pos : 0 < kappa := by linarith
    have hmR : 2 ≤ (m : ℝ) := by
      change (2 : ℝ) ≤ ((p + p : ℕ) : ℝ)
      push_cast
      linarith
    have heps : 0 ≤ eps := mul_nonneg hLpos.le (sq_nonneg h)
    have hsmall : h * L ≤ 1 / 8 := hhL
    have hhsmall : h ≤ 1 / 8 := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hL)]
    have hepssmall : eps ≤ 1 / 64 := by
      change L * h ^ 2 ≤ 1 / 64
      calc
        L * h ^ 2 = (h * L) * h := by ring
        _ ≤ (1 / 8) * (1 / 8) := mul_le_mul hsmall hhsmall hh.le (by norm_num)
        _ = 1 / 64 := by norm_num
    let ell : ℝ := h * Real.sqrt (1 + eps)
    have hhell : h ≤ ell := by
      have hs : 1 ≤ Real.sqrt (1 + eps) :=
        (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith)).mpr (by nlinarith)
      simpa [ell] using (mul_le_mul_of_nonneg_left hs hh.le)
    have hell : 0 < ell := lt_of_lt_of_le hh hhell
    have hellh : ell ≤ 2 * h := by
      have hs : Real.sqrt (1 + eps) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
      simpa [ell, mul_comm] using (mul_le_mul_of_nonneg_left hs hh.le)
    have hA : (10000000 : ℝ) * delta ≤ h := hAdelta
    have hwidth : 6 * delta ≤ ell / 10000 := by linarith
    have habsorb : 2304 * delta ≤ ell / 4096 := by linarith
    have hdell : delta ≤ ell := by linarith
    have hdsmall : delta * L ≤ 1 := by
      nlinarith [mul_nonneg hLpos.le (sub_nonneg.mpr hA), hsmall]
    let B : ℝ := ell * L
    have hB : 0 < B := mul_pos hell hLpos
    have hdB : delta ≤ B := by nlinarith [mul_nonneg hell.le (sub_nonneg.mpr hL)]
    have hnonempty : (Set.range (fun a : Fin (p + p) → ℝ => |path a c - path a b|)).Nonempty :=
      ⟨_, ⟨0, rfl⟩⟩
    apply csSup_le hnonempty
    rintro _ ⟨a, rfl⟩
    change |path a c - path a b| ≤ _
    rcases eq_or_lt_of_le hbc with rfl | hbc'
    · rw [sub_self, abs_zero]
      positivity
    · have hm0 : 0 < (m : ℝ) := by linarith
      have hm1 : 1 ≤ (m : ℝ) := by linarith
      have hc0 : 0 ≤ c := le_trans hb hbc
      let beta : ℝ := if c ≤ h ^ 2 * (m : ℝ) ^ 6 then ell else 1
      have hbeta : 0 < beta := by
        dsimp [beta]
        split <;> positivity
      let tau : ℝ := ((m : ℝ) ^ 60)⁻¹ / beta
      have htau : 0 < tau := by positivity
      have htaubeta : tau * beta = ((m : ℝ) ^ 60)⁻¹ := by
        dsimp [tau]
        field_simp
      have hcsqrt : Real.sqrt c ≤ beta * (m : ℝ) ^ 3 := by
        dsimp [beta]
        split
        next hearly =>
          apply Real.sqrt_le_iff.mpr
          refine ⟨by positivity, hearly.trans ?_⟩
          rw [mul_pow, ← pow_mul]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hhell 2) (by positivity)
        next _ =>
          rw [one_mul]
          apply Real.sqrt_le_iff.mpr
          refine ⟨by positivity, hc.trans ?_⟩
          rw [← pow_mul]
          exact le_trans (by norm_num) (one_le_pow₀ hm1)
      have hfac : (m : ℝ) * Real.sqrt tau * c ^ (1 / 4 : ℝ) ≤ 1 := by
        have hpow : (c ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt c := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc0, Real.sqrt_eq_rpow]
          norm_num
        have hmpow : (m : ℝ) ^ (5 : ℕ) ≤ (m : ℝ) ^ (60 : ℕ) := by
          rw [show (60 : ℕ) = 5 + 55 by decide, pow_add]
          simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hm1 (n := 55))
            (show 0 ≤ (m : ℝ) ^ (5 : ℕ) by positivity)
        have hscaled : (m : ℝ) ^ (5 : ℕ) * ((m : ℝ) ^ (60 : ℕ))⁻¹ ≤ 1 := by
          calc
            _ ≤ (m : ℝ) ^ (60 : ℕ) * ((m : ℝ) ^ (60 : ℕ))⁻¹ :=
              mul_le_mul_of_nonneg_right hmpow (by positivity)
            _ = 1 := mul_inv_cancel₀ (by positivity)
        have hsquared : ((m : ℝ) * Real.sqrt tau * c ^ (1 / 4 : ℝ)) ^ (2 : ℕ) ≤ 1 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt htau.le, hpow]
          calc
            _ ≤ (m : ℝ) ^ 2 * tau * (beta * (m : ℝ) ^ 3) := by gcongr
            _ = (m : ℝ) ^ 5 * (tau * beta) := by ring
            _ ≤ 1 := by rw [htaubeta]; exact hscaled
        have hnneg : 0 ≤ (m : ℝ) * Real.sqrt tau * c ^ (1 / 4 : ℝ) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg hc0 _)
        by_contra! hlt
        have hge := mul_le_mul_of_nonneg_left hlt.le hnneg
        nlinarith only [hge, hlt, hsquared]
      have hincr_sign (fPlus fMinus unperturbed : ℝ → ℝ) (D E : ℝ)
          (hp' : fPlus c - fPlus b ≤ D) (hm' : -(fMinus c - fMinus b) ≤ D)
          (hpb : |fPlus b - unperturbed b| ≤ E) (hpc : |fPlus c - unperturbed c| ≤ E)
          (hmb : |fMinus b - unperturbed b| ≤ E) (hmc : |fMinus c - unperturbed c| ≤ E) :
          |unperturbed c - unperturbed b| ≤ D + 2 * E := by
        rw [abs_le] at hpb hpc hmb hmc ⊢
        exact ⟨by linarith only [hm', hmc.2, hmb.1], by linarith only [hp', hpc.1, hpb.2]⟩
      have hcurvature_absorb (lam k i e drift w : ℝ) (hlam : |lam| = ell / 1024)
          (hi : 0 ≤ i) (he : 0 ≤ e)
          (hw : w ≤ -(|lam| / 4) * i + 576 * delta * k)
          (hk : k ≤ 4 * (i + e + |drift|)) :
          w ≤ (ell / 4096) * (e + |drift|) := by
        have hk' := mul_le_mul_of_nonneg_left hk (show 0 ≤ 576 * delta by positivity)
        have ha := mul_le_mul_of_nonneg_right habsorb hi
        have hb' := mul_le_mul_of_nonneg_right habsorb (show 0 ≤ e + |drift| by positivity)
        rw [hlam] at hw
        nlinarith only [hw, hk', ha, hb']
      let R : Matrix (Fin (p + p)) (Fin r) ℝ :=
        fun j k => Fin.addCases (fun i : Fin p => Gamma i k) (fun i : Fin p => -Gamma i k) j
      let eta : Fin n → Ω → Fin (p + p) → ℝ := fun i w => R.mulVec (zeta i w)
      have hsigned (x : Fin r → ℝ) : R.mulVec x =
          Fin.addCases (fun j : Fin p => Gamma.mulVec x j) (fun j : Fin p => -Gamma.mulVec x j) := by
        funext j
        refine Fin.addCases ?_ ?_ j
        · intro k
          simp [R, Matrix.mulVec, dotProduct]
        · intro k
          simp only [R, Matrix.mulVec, dotProduct, Fin.addCases_right, neg_mul,
            Finset.sum_neg_distrib]
      have hrows (j : Fin (p + p)) : ∑ k : Fin r, R j k ^ (2 : ℕ) = 1 := by
        have row (j : Fin p) : ∑ k : Fin r, Gamma j k ^ (2 : ℕ) = 1 := by
          have hh' := hdiag j
          rw [hfactor] at hh'
          simpa [Matrix.mul_apply, pow_two] using hh'
        refine Fin.addCases (motive := fun j => ∑ k : Fin r, R j k ^ (2 : ℕ) = 1) ?_ ?_ j
        · intro k
          simpa [R] using row k
        · intro k
          calc
            ∑ k' : Fin r, R (Fin.natAdd p k) k' ^ (2 : ℕ) =
                ∑ k' : Fin r, Gamma k k' ^ (2 : ℕ) := by
              apply Finset.sum_congr rfl
              intro k' _
              simp only [R, Fin.addCases_right]
              ring
            _ = 1 := row k
      let F : (Fin (p + p) → ℝ) → ℝ := fun x => (1 + ∑ j, Real.exp (x j / ell))⁻¹
      have hnormpos : 0 < Real.sqrt (1 + eps) := Real.sqrt_pos.mpr (by linarith)
      have hsmoother (t : ℝ) (J : Finset (Fin n)) (w : Ω) (g : Fin r → ℝ)
          (q : Fin (p + p) → ℝ) :
          h1LogisticSmoother Gamma q h (h1SeededVector (fun i => zeta i w) g J eps t) =
            F ((1 + t) • (∑ i ∈ J, eta i w) + Real.sqrt (t + eps) • R.mulVec g -
              Real.sqrt (1 + eps) • q) := by
        have heq : h1SeededVector (fun i => zeta i w) g J eps t =
            (Real.sqrt (1 + eps))⁻¹ •
              ((1 + t) • (∑ i ∈ J, zeta i w) + Real.sqrt (t + eps) • g) := by
          funext k
          simp [h1SeededVector, Finset.sum_apply, div_eq_mul_inv, mul_comm]
        dsimp only [h1LogisticSmoother, F]
        congr 2
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        rw [← congrFun (hsigned (h1SeededVector (fun i => zeta i w) g J eps t)) j]
        rw [heq, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Matrix.mulVec_sum]
        change (((Real.sqrt (1 + eps))⁻¹ *
          ((1 + t) • (∑ i ∈ J, eta i w) + Real.sqrt (t + eps) • R.mulVec g) j) - q j) / h =
          (((1 + t) • (∑ i ∈ J, eta i w) + Real.sqrt (t + eps) • R.mulVec g) j -
            Real.sqrt (1 + eps) * q j) / (h * Real.sqrt (1 + eps))
        field_simp
      let den : (Fin (p + p) → ℝ) → ℝ := fun x => 1 + ∑ j, Real.exp (x j / ell)
      have hden_ge (x : Fin (p + p) → ℝ) : 1 ≤ den x := by
        have hsum : 0 ≤ ∑ j : Fin (p + p), Real.exp (x j / ell) := by positivity
        change 1 ≤ 1 + ∑ j : Fin (p + p), Real.exp (x j / ell)
        linarith only [hsum]
      have hden_pos (x : Fin (p + p) → ℝ) : 0 < den x := lt_of_lt_of_le (by norm_num) (hden_ge x)
      have hFcont : Continuous F := by
        have hcont : Continuous den := by dsimp [den]; fun_prop
        change Continuous (fun x => (den x)⁻¹)
        exact hcont.inv₀ (fun x => (hden_pos x).ne')
      have hFbounds (x : Fin (p + p) → ℝ) : 0 ≤ F x ∧ F x ≤ 1 := by
        change 0 ≤ (den x)⁻¹ ∧ (den x)⁻¹ ≤ 1
        exact ⟨inv_nonneg.mpr (hden_pos x).le, (inv_le_one₀ (hden_pos x)).2 (hden_ge x)⟩
      let rho : ℝ → ℝ := fun t => (1 - t) / (1 + t) ^ (2 : ℕ)
      let M : ℝ → Finset (Fin n) → Ω → (Fin (p + p) → ℝ) :=
        fun t J w => (1 + t) • (∑ i ∈ J, eta i w)
      let maskWeight : ℝ → Finset (Fin n) → ℝ :=
        fun t J => ∏ i : Fin n, if i ∈ J then rho t else 1 - rho t
      have hrho (t : ℝ) (ht : t ∈ Set.Icc b c) : 0 ≤ rho t ∧ rho t ≤ 1 := by
        have ht0 : 0 ≤ t := hb.trans ht.1
        have ht1 : t ≤ 1 / 2 := ht.2.trans hc
        have hden : 0 < (1 + t) ^ (2 : ℕ) := by positivity
        constructor
        · exact div_nonneg (by linarith) hden.le
        · change (1 - t) / (1 + t) ^ (2 : ℕ) ≤ 1
          apply (div_le_iff₀ hden).mpr
          nlinarith only [ht0, sq_nonneg t]
      have hmaskWeight (t : ℝ) (ht : t ∈ Set.Icc b c) (J : Finset (Fin n)) :
          0 ≤ maskWeight t J := by
        dsimp [maskWeight]
        apply Finset.prod_nonneg
        intro i _
        split
        · exact (hrho t ht).1
        · linarith [(hrho t ht).2]
      have hzeta_meas (i : Fin n) : Measurable (zeta i) := by
        let D := ((Gamma.transpose * Gamma)⁻¹ : Matrix (Fin r) (Fin r) ℝ) * Gamma.transpose
        exact D.mulVecLin.toContinuousLinearMap.measurable.comp (hxi_meas i)
      have heta_meas (i : Fin n) : Measurable (eta i) :=
        R.mulVecLin.toContinuousLinearMap.measurable.comp (hzeta_meas i)
      have hM_meas (t : ℝ) (J : Finset (Fin n)) : Measurable (M t J) := by
        dsimp [M]
        fun_prop
      have hF_integrable {S : Type u} [MeasurableSpace S] (mu : Measure S)
          [IsFiniteMeasure mu] (f : S → Fin (p + p) → ℝ) (hf : Measurable f) :
          Integrable (fun w => F (f w)) mu := by
        apply Integrable.of_bound (hFcont.measurable.comp hf).aestronglyMeasurable 1
        filter_upwards [] with w
        change ‖F (f w)‖ ≤ 1
        rw [Real.norm_of_nonneg (hFbounds (f w)).1]
        exact (hFbounds (f w)).2
      have hpath_sum (q : Fin (p + p) → ℝ) (t : ℝ) : path q t =
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset, maskWeight t J *
            (∫ pair : Ω × ΩG,
              F (M t J pair.1 + Real.sqrt (t + eps) • R.mulVec (G pair.2) -
                Real.sqrt (1 + eps) • q) ∂(P.prod Q)) := by
        change h1SeededExpectation P Q zeta G Gamma q h eps t = _
        unfold h1SeededExpectation
        dsimp only
        apply Finset.sum_congr rfl
        intro J _
        congr 1
        exact integral_congr_ae (by filter_upwards [] with z; exact hsmoother t J z.1 (G z.2) q)
      have hRmeas : Measurable (fun g : Fin r → ℝ => R.mulVec g) :=
        R.mulVecLin.toContinuousLinearMap.measurable
      have hpath_iter (q : Fin (p + p) → ℝ) (t : ℝ) : path q t =
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset, maskWeight t J *
            (∫ w : Ω, ∫ g : ΩG,
              F (M t J w + Real.sqrt (t + eps) • R.mulVec (G g) -
                Real.sqrt (1 + eps) • q) ∂Q ∂P) := by
        rw [hpath_sum]
        apply Finset.sum_congr rfl
        intro J _
        congr 1
        let f : Ω × ΩG → Fin (p + p) → ℝ := fun z =>
          M t J z.1 + Real.sqrt (t + eps) • R.mulVec (G z.2) -
            Real.sqrt (1 + eps) • q
        have hm : Measurable f := by
          have hm1 : Measurable (fun z : Ω × ΩG => M t J z.1) := (hM_meas t J).comp measurable_fst
          have hm2 : Measurable (fun z : Ω × ΩG => R.mulVec (G z.2)) :=
            (hRmeas.comp hG_meas).comp measurable_snd
          change Measurable (fun z : Ω × ΩG => M t J z.1 + Real.sqrt (t + eps) •
            R.mulVec (G z.2) - Real.sqrt (1 + eps) • q)
          fun_prop
        have hfi : Integrable (fun z => F (f z)) (P.prod Q) := by
          apply Integrable.of_bound (hFcont.measurable.comp hm).aestronglyMeasurable 1
          filter_upwards [] with z
          change ‖F (f z)‖ ≤ 1
          rw [Real.norm_of_nonneg (hFbounds (f z)).1]
          exact (hFbounds (f z)).2
        exact integral_prod _ hfi
      have hkappa' : min (Real.sqrt L) (∫ w, ‖W w‖ ∂P) ≤ kappa := by
        apply le_min
        · exact min_le_left _ _
        · linarith only [min_le_right (Real.sqrt L) (∫ w, ‖W w‖ ∂P),
            le_max_left (∫ w, ‖W w‖ ∂P) gSigma]
      have hrpos : 0 < r := by
        by_contra! hnpos
        have hz : r = 0 := by omega
        have hj : p + p ≠ 0 := by omega
        let j : Fin (p + p) := ⟨0, by omega⟩
        have hcontr := hrows j
        haveI : IsEmpty (Fin r) := by rw [hz]; infer_instance
        simp at hcontr
      let gamma : Measure (Fin r → ℝ) :=
        Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r
      have hgamma_proj (v' : Fin r → ℝ) :
          Measure.map (fun x : Fin r → ℝ => ∑ j, v' j * x j) gamma =
            gaussianReal 0 (∑ j : Fin r, ⟨(v' j) ^ (2 : ℕ), sq_nonneg _⟩) :=
        Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian r hrpos v'
      have hG_memLp : MemLp G 2 Q := by
        letI : IsGaussian (Measure.map G Q) := hG_gauss
        exact (IsGaussian.memLp_id (Measure.map G Q) 2 (by norm_num)).comp_of_map hG_meas.aemeasurable
      have hG_integrable : Integrable G Q := hG_memLp.integrable (by norm_num)
      have hG_coord_center (j : Fin r) : (∫ ωG, G ωG j ∂Q) = 0 := by
        let L' : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
        change (∫ ωG, L' (G ωG) ∂Q) = 0
        rw [L'.integral_comp_comm hG_integrable, hG_center]
        simp
      have hG_proj (v' : Fin r → ℝ) :
          Measure.map (fun w : ΩG => ∑ j, v' j * G w j) Q =
            gaussianReal 0 (∑ j : Fin r, ⟨(v' j) ^ (2 : ℕ), sq_nonneg _⟩) := by
        let L' : (Fin r → ℝ) →L[ℝ] ℝ := ∑ j : Fin r, v' j • ContinuousLinearMap.proj j
        have hL' (x : Fin r → ℝ) : L' x = ∑ j, v' j * x j := by simp [L']
        have hLm : (∫ x, L' x ∂(Measure.map G Q)) = 0 := by
          rw [integral_map hG_meas.aemeasurable L'.measurable.aestronglyMeasurable,
            L'.integral_comp_comm hG_integrable, hG_center]
          simp
        have hLp (j : Fin r) : MemLp (fun w : ΩG => v' j * G w j) 2 Q := by
          let E' : (Fin r → ℝ) →L[ℝ] ℝ := v' j • ContinuousLinearMap.proj j
          exact E'.comp_memLp' hG_memLp
        have hLcov : covariance (fun w : ΩG => L' (G w)) (fun w : ΩG => L' (G w)) Q =
            ∑ j, (v' j) ^ (2 : ℕ) := by
          simp only [hL']
          have hsumLp : MemLp (fun w : ΩG => ∑ j, v' j * G w j) 2 Q := by
            simpa only [Function.comp_def, hL'] using L'.comp_memLp' hG_memLp
          rw [covariance_fun_sum_left hLp hsumLp]
          apply Finset.sum_congr rfl
          intro j _
          rw [covariance_fun_sum_right hLp (hLp j)]
          simp only [covariance_const_mul_left, covariance_const_mul_right, hG_cov, Matrix.one_apply]
          simp [mul_ite, pow_two]
        have hVar : Var[⇑L'; Measure.map G Q] = ∑ j, (v' j) ^ (2 : ℕ) := by
          rw [variance_map L'.measurable.aemeasurable hG_meas.aemeasurable,
            ← covariance_self (L'.measurable.comp hG_meas).aemeasurable]
          exact hLcov
        letI : IsGaussian (Measure.map G Q) := hG_gauss
        have he := IsGaussian.map_eq_gaussianReal (μ := Measure.map G Q) L'
        rw [Measure.map_map L'.measurable hG_meas, hLm] at he
        have hvar' : (Var[⇑L'; Measure.map G Q]).toNNReal =
            ∑ j : Fin r, (⟨(v' j) ^ (2 : ℕ), sq_nonneg _⟩ : NNReal) := by
          rw [hVar]
          apply NNReal.eq
          rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_sum]
          rfl
        rw [hvar'] at he
        simpa only [Function.comp_def, hL'] using he
      have hdual_repr (D : (Fin r → ℝ) →L[ℝ] ℝ) (x : Fin r → ℝ) :
          D x = ∑ j : Fin r, D (Pi.single j (1 : ℝ)) * x j := by
        have hx : (∑ j : Fin r, x j • (Pi.single j (1 : ℝ) : Fin r → ℝ)) = x := by
          funext k
          simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.sum_apply,
            Fintype.sum_pi_single]
        calc
          D x = D (∑ j : Fin r, x j • (Pi.single j (1 : ℝ) : Fin r → ℝ)) := congrArg D hx.symm
          _ = _ := by simp only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
      have hgaussian_ext (mu nu : Measure (Fin r → ℝ)) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
          (hproj : ∀ v' : Fin r → ℝ,
            Measure.map (fun x : Fin r → ℝ => ∑ j, v' j * x j) mu =
            Measure.map (fun x : Fin r → ℝ => ∑ j, v' j * x j) nu) : mu = nu := by
        apply Measure.ext_of_charFunDual
        funext D
        have he : Measure.map D mu = Measure.map D nu := by
          have hfun : (⇑D : (Fin r → ℝ) → ℝ) =
              (fun x : Fin r → ℝ => ∑ j, D (Pi.single j (1 : ℝ)) * x j) :=
            funext (hdual_repr D)
          rw [hfun]
          exact hproj _
        have hD (m' : Measure (Fin r → ℝ)) : charFunDual m' D =
            ∫ y : ℝ, Complex.exp ((y : ℂ) * Complex.I) ∂(Measure.map D m') := by
          rw [charFunDual_apply, integral_map D.measurable.aemeasurable
            (show AEStronglyMeasurable (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I))
              (Measure.map D m') by fun_prop)]
        rw [hD mu, hD nu, he]
      haveI hgamma_prob : IsProbabilityMeasure gamma := by
        exact Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability r
      have hG_law : Measure.map G Q = gamma := by
        letI : IsProbabilityMeasure (Measure.map G Q) :=
          Measure.isProbabilityMeasure_map hG_meas.aemeasurable
        apply hgaussian_ext
        intro v'
        have hv : Measurable (fun x : Fin r → ℝ => ∑ j, v' j * x j) := by fun_prop
        rw [Measure.map_map hv hG_meas, hgamma_proj]
        exact hG_proj v'
      have hsplit_gauss (t : ℝ) (ht : 0 ≤ t) :
          Measure.map (fun z : ΩG × ΩG => Real.sqrt eps • G z.1 + Real.sqrt t • G z.2)
              (Q.prod Q) =
            Measure.map (fun z : ΩG => Real.sqrt (t + eps) • G z) Q := by
        let S : ΩG × ΩG → (Fin r → ℝ) := fun z => Real.sqrt eps • G z.1 + Real.sqrt t • G z.2
        let T : ΩG → (Fin r → ℝ) := fun z => Real.sqrt (t + eps) • G z
        have hSm : Measurable S := by dsimp [S]; fun_prop
        have hTm : Measurable T := by dsimp [T]; fun_prop
        letI : IsProbabilityMeasure (Measure.map S (Q.prod Q)) :=
          Measure.isProbabilityMeasure_map hSm.aemeasurable
        letI : IsProbabilityMeasure (Measure.map T Q) := Measure.isProbabilityMeasure_map hTm.aemeasurable
        change Measure.map S (Q.prod Q) = Measure.map T Q
        apply hgaussian_ext
        intro v'
        let D : (Fin r → ℝ) → ℝ := fun x => ∑ j, v' j * x j
        let V : NNReal := ∑ j : Fin r, ⟨v' j ^ (2 : ℕ), sq_nonneg _⟩
        have hD : Measurable D := by dsimp [D]; fun_prop
        have hcomp : Measurable (fun z => D (G z)) := hD.comp hG_meas
        let X : ℝ → ΩG → ℝ := fun s w => Real.sqrt s * D (G w)
        have hXm (s : ℝ) : Measurable (X s) := by dsimp [X]; fun_prop
        have hXlaw (s : ℝ) (hs : 0 ≤ s) :
            Measure.map (X s) Q = gaussianReal 0 (s.toNNReal * V) := by
          have hf : Measurable (fun x : ℝ => Real.sqrt s * x) := by fun_prop
          calc
            Measure.map (X s) Q = Measure.map (fun x : ℝ => Real.sqrt s * x)
                (Measure.map (fun z => D (G z)) Q) := (Measure.map_map hf hcomp).symm
            _ = gaussianReal 0 (s.toNNReal * V) := by
              have hlaw : Measure.map (fun z => D (G z)) Q = gaussianReal 0 V := hG_proj v'
              rw [hlaw, gaussianReal_map_const_mul, mul_zero]
              congr 2
              apply NNReal.eq
              exact (Real.sq_sqrt hs).trans (Real.coe_toNNReal s hs).symm
        have hDS : D ∘ S = (fun z : ΩG × ΩG => X eps z.1) + (fun z : ΩG × ΩG => X t z.2) := by
          funext z
          simp only [D, S, X, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            mul_add, Finset.sum_add_distrib]
          change (∑ j, v' j * (Real.sqrt eps * G z.1 j)) +
              (∑ j, v' j * (Real.sqrt t * G z.2 j)) =
            Real.sqrt eps * (∑ j, v' j * G z.1 j) + Real.sqrt t * (∑ j, v' j * G z.2 j)
          rw [Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
        have hDT : D ∘ T = X (t + eps) := by
          funext z
          simp only [D, T, X, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        change Measure.map D (Measure.map S (Q.prod Q)) = Measure.map D (Measure.map T Q)
        rw [Measure.map_map hD hSm, Measure.map_map hD hTm, hDS, hDT, hXlaw _ (add_nonneg ht heps)]
        have h1 : Measure.map (fun z : ΩG × ΩG => X eps z.1) (Q.prod Q) =
            gaussianReal 0 (eps.toNNReal * V) := by
          change Measure.map (X eps ∘ Prod.fst) (Q.prod Q) = _
          rw [← Measure.map_map (hXm eps) measurable_fst, Measure.map_fst_prod]
          simpa using hXlaw eps heps
        have h2 : Measure.map (fun z : ΩG × ΩG => X t z.2) (Q.prod Q) =
            gaussianReal 0 (t.toNNReal * V) := by
          change Measure.map (X t ∘ Prod.snd) (Q.prod Q) = _
          rw [← Measure.map_map (hXm t) measurable_snd, Measure.map_snd_prod]
          simpa using hXlaw t ht
        rw [gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod (hXm eps) (hXm t)) h1 h2, zero_add]
        congr 1
        apply NNReal.eq
        push_cast
        rw [Real.coe_toNNReal _ heps, Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (add_nonneg ht heps)]
        ring
      let V : ℝ → (Fin (p + p) → ℝ) → ℝ :=
        fun t x => ∫ g : ΩG, F (x + Real.sqrt t • R.mulVec (G g)) ∂Q
      have hVmeas (t : ℝ) : Measurable (V t) := by
        have hm : Measurable (fun z : (Fin (p + p) → ℝ) × ΩG =>
          F (z.1 + Real.sqrt t • R.mulVec (G z.2))) := by fun_prop
        exact hm.stronglyMeasurable.integral_prod_right.measurable
      have hVbound (t : ℝ) (x : Fin (p + p) → ℝ) : 0 ≤ V t x ∧ V t x ≤ 1 := by
        let f : ΩG → ℝ := fun g => F (x + Real.sqrt t • R.mulVec (G g))
        have hfm : Measurable f := by dsimp [f]; fun_prop
        have hfi : Integrable f Q := by
          apply Integrable.of_bound hfm.aestronglyMeasurable 1
          filter_upwards [] with z
          change ‖F (x + Real.sqrt t • R.mulVec (G z))‖ ≤ 1
          rw [Real.norm_of_nonneg (hFbounds _).1]
          exact (hFbounds _).2
        change 0 ≤ (∫ g, f g ∂Q) ∧ (∫ g, f g ∂Q) ≤ 1
        constructor
        · simpa using integral_mono (integrable_const (μ := Q) (0 : ℝ)) hfi
            (fun z => (hFbounds (x + Real.sqrt t • R.mulVec (G z))).1)
        · simpa using integral_mono hfi (integrable_const (μ := Q) (1 : ℝ))
            (fun z => (hFbounds (x + Real.sqrt t • R.mulVec (G z))).2)
      let unseeded : ℝ → (Fin (p + p) → ℝ) → ℝ := fun t d =>
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset, maskWeight t J *
          (∫ w : Ω, V t (M t J w - d) ∂P)
      let thresh : (Fin (p + p) → ℝ) → ΩG → (Fin (p + p) → ℝ) := fun q g =>
        Real.sqrt (1 + eps) • q - Real.sqrt eps • R.mulVec (G g)
      have hthresh (q : Fin (p + p) → ℝ) : Measurable (thresh q) := by dsimp [thresh]; fun_prop
      have hseed_term (q : Fin (p + p) → ℝ) (t : ℝ) (ht : 0 ≤ t) (J : Finset (Fin n)) (w : Ω) :
          (∫ g : ΩG, F (M t J w + Real.sqrt (t + eps) • R.mulVec (G g) -
            Real.sqrt (1 + eps) • q) ∂Q) =
            ∫ g0 : ΩG, V t (M t J w - thresh q g0) ∂Q := by
        let f : (Fin r → ℝ) → ℝ := fun g => F (M t J w + R.mulVec g - Real.sqrt (1 + eps) • q)
        let S : ΩG × ΩG → (Fin r → ℝ) := fun z => Real.sqrt eps • G z.1 + Real.sqrt t • G z.2
        let T : ΩG → (Fin r → ℝ) := fun z => Real.sqrt (t + eps) • G z
        have hfm : Measurable f := by dsimp [f]; fun_prop
        have hSm : Measurable S := by dsimp [S]; fun_prop
        have hTm : Measurable T := by dsimp [T]; fun_prop
        have hfi : Integrable (fun z => f (S z)) (Q.prod Q) := by
          apply Integrable.of_bound (hfm.comp hSm).aestronglyMeasurable 1
          filter_upwards [] with z
          change ‖F (M t J w + R.mulVec (S z) - Real.sqrt (1 + eps) • q)‖ ≤ 1
          rw [Real.norm_of_nonneg (hFbounds _).1]
          exact (hFbounds _).2
        calc
          _ = ∫ z : ΩG, f (T z) ∂Q := by
            apply integral_congr_ae
            filter_upwards [] with g
            dsimp only [f, T]
            rw [Matrix.mulVec_smul]
          _ = ∫ z, f z ∂(Measure.map T Q) :=
            (integral_map hTm.aemeasurable hfm.aestronglyMeasurable).symm
          _ = ∫ z, f z ∂(Measure.map S (Q.prod Q)) := by
            rw [show Measure.map S (Q.prod Q) = Measure.map T Q from hsplit_gauss t ht]
          _ = ∫ z, f (S z) ∂(Q.prod Q) := integral_map hSm.aemeasurable hfm.aestronglyMeasurable
          _ = ∫ g0 : ΩG, ∫ g1 : ΩG, f (S (g0, g1)) ∂Q ∂Q := integral_prod _ hfi
          _ = _ := by
            apply integral_congr_ae
            filter_upwards [] with g0
            apply integral_congr_ae
            filter_upwards [] with g1
            dsimp only [f, S, V, thresh]
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
            congr 1
            abel
      have hseed_integrable (q : Fin (p + p) → ℝ) (t : ℝ) (J : Finset (Fin n)) :
          Integrable (fun z : Ω × ΩG => V t (M t J z.1 - thresh q z.2)) (P.prod Q) := by
        have hm : Measurable (fun z : Ω × ΩG => M t J z.1 - thresh q z.2) := by fun_prop
        apply Integrable.of_bound ((hVmeas t).comp hm).aestronglyMeasurable 1
        filter_upwards [] with z
        change ‖V t (M t J z.1 - thresh q z.2)‖ ≤ 1
        rw [Real.norm_of_nonneg (hVbound _ _).1]
        exact (hVbound _ _).2
      have hseed_identity (q : Fin (p + p) → ℝ) (t : ℝ) (ht : 0 ≤ t) :
          path q t = ∫ g : ΩG, unseeded t (thresh q g) ∂Q := by
        rw [hpath_iter]
        change _ = ∫ g : ΩG, ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
          maskWeight t J * (∫ w : Ω, V t (M t J w - thresh q g) ∂P) ∂Q
        rw [integral_finset_sum]
        · apply Finset.sum_congr rfl
          intro J _
          rw [integral_const_mul]
          congr 1
          calc
            _ = ∫ w : Ω, ∫ g : ΩG, V t (M t J w - thresh q g) ∂Q ∂P := by
              exact integral_congr_ae (by filter_upwards [] with w; exact hseed_term q t ht J w)
            _ = _ := integral_integral_swap (hseed_integrable q t J)
        · intro J _
          exact (hseed_integrable q t J).integral_prod_right.const_mul (maskWeight t J)
      have hunseeded_integrable (q : Fin (p + p) → ℝ) (t : ℝ) :
          Integrable (fun g : ΩG => unseeded t (thresh q g)) Q := by
        dsimp only [unseeded]
        apply integrable_finset_sum
        intro J _
        exact (hseed_integrable q t J).integral_prod_right.const_mul (maskWeight t J)
      have hseed_close (K : ℝ)
          (hK : ∀ d : Fin (p + p) → ℝ, |unseeded c d - unseeded b d| ≤ K) :
          |path a c - path a b| ≤ K := by
        rw [hseed_identity a c hc0, hseed_identity a b hb,
          ← integral_sub (hunseeded_integrable a c) (hunseeded_integrable a b)]
        have hnorm := norm_integral_le_integral_norm
          (μ := Q) (fun g => unseeded c (thresh a g) - unseeded b (thresh a g))
        change ‖∫ g, unseeded c (thresh a g) - unseeded b (thresh a g) ∂Q‖ ≤ K
        refine hnorm.trans ?_
        have hmono := integral_mono ((hunseeded_integrable a c).sub (hunseeded_integrable a b)).norm
          (integrable_const (μ := Q) K) (fun g => hK (thresh a g))
        simpa using hmono
      have hxiLp (i : Fin n) : MemLp (xi i) 2 P :=
        MemLp.of_bound (hxi_meas i).aestronglyMeasurable delta (hxi_bound i)
      have hxiLpCoord (i : Fin n) (j : Fin p) : MemLp (fun w => xi i w j) 2 P :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) j).comp_memLp' (hxiLp i)
      have hxiMeanCoord (i : Fin n) (j : Fin p) : (∫ w, xi i w j ∂P) = 0 := by
        let D : (Fin p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
        change (∫ w, D (xi i w) ∂P) = 0
        rw [D.integral_comp_comm ((hxiLp i).integrable (by norm_num)), hxi_center i]
        simp
      have hxiCovSum (j k : Fin p) :
          covariance (fun w => ∑ i : Fin n, xi i w j) (fun w => ∑ i : Fin n, xi i w k) P =
            ∑ i : Fin n, ∫ w, xi i w j * xi i w k ∂P := by
        have hsumLp := memLp_finset_sum Finset.univ (fun i (_ : i ∈ Finset.univ) => hxiLpCoord i k)
        rw [covariance_fun_sum_left (fun i => hxiLpCoord i j) hsumLp]
        apply Finset.sum_congr rfl
        intro i _
        rw [covariance_fun_sum_right (fun i' => hxiLpCoord i' k) (hxiLpCoord i j)]
        rw [Finset.sum_eq_single i]
        · rw [covariance_eq_sub (hxiLpCoord i j) (hxiLpCoord i k), hxiMeanCoord i j]
          simp
        · intro i' _ hne
          have hI : IndepFun (fun w => xi i w j) (fun w => xi i' w k) P :=
            (hxi_indep.indepFun hne.symm).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) j).measurable
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) k).measurable
          exact hI.covariance_eq_zero (hxiLpCoord i j) (hxiLpCoord i' k)
        · simp
      have haeSum (j : Fin p) : (fun w => W w j) =ᵐ[P] (fun w => ∑ i : Fin n, xi i w j) := by
        filter_upwards [hW_sum] with w hw
        simpa only [Finset.sum_apply] using congrFun hw j
      have hSigma_sum (j k : Fin p) : Sigma j k = ∑ i : Fin n, ∫ w, xi i w j * xi i w k ∂P := by
        rw [hSigma, ← hxiCovSum]
        unfold covariance
        rw [integral_congr_ae (haeSum j), integral_congr_ae (haeSum k)]
        apply integral_congr_ae
        filter_upwards [haeSum j, haeSum k] with w hj hk
        change (W w j - _) * (W w k - _) = _
        rw [hj, hk]
      have hEtaIndep : iIndepFun eta P := by
        let D := ((Gamma.transpose * Gamma)⁻¹ : Matrix (Fin r) (Fin r) ℝ) * Gamma.transpose
        let f : (Fin p → ℝ) → (Fin (p + p) → ℝ) := fun x => R.mulVec (D.mulVec x)
        have hf : Measurable f := hRmeas.comp D.mulVecLin.toContinuousLinearMap.measurable
        exact hxi_indep.comp (fun _ => f) (fun _ => hf)
      have hEtaCenter (i : Fin n) : (∫ w, eta i w ∂P) = 0 := by
        let D := ((Gamma.transpose * Gamma)⁻¹ : Matrix (Fin r) (Fin r) ℝ) * Gamma.transpose
        let f : (Fin p → ℝ) →L[ℝ] (Fin (p + p) → ℝ) :=
          R.mulVecLin.toContinuousLinearMap.comp D.mulVecLin.toContinuousLinearMap
        change (∫ w, f (xi i w) ∂P) = 0
        rw [f.integral_comp_comm ((hxiLp i).integrable (by norm_num)), hxi_center i]
        simp
      let gram : Matrix (Fin r) (Fin r) ℝ := Gamma.transpose * Gamma
      let B0 : Matrix (Fin r) (Fin p) ℝ := gram⁻¹ * Gamma.transpose
      have hGammaKer : Gamma.mulVecLin.ker = ⊥ := by
        have hfin : Module.finrank ℝ ↥Gamma.mulVecLin.range = r := by
          have h := Matrix.rank_eq_finrank_range_toLin Gamma (Pi.basisFun ℝ (Fin p))
            (Pi.basisFun ℝ (Fin r))
          rw [Matrix.toLin_eq_toLin', hGamma_rank] at h
          exact h.symm
        have hker : Module.finrank ℝ ↥Gamma.mulVecLin.ker = 0 := by
          have h := LinearMap.finrank_range_add_finrank_ker Gamma.mulVecLin
          rw [hfin, Module.finrank_fintype_fun_eq_card] at h
          simpa using h
        exact Submodule.finrank_eq_zero.mp hker
      have hGramDet : IsUnit gram.det := by
        apply (Matrix.isUnit_iff_isUnit_det gram).mp
        apply Matrix.mulVec_injective_iff_isUnit.mp
        change Function.Injective gram.mulVecLin
        apply LinearMap.ker_eq_bot.mp
        exact (Matrix.ker_mulVecLin_transpose_mul_self Gamma).trans hGammaKer
      have hB0Gamma : B0 * Gamma = 1 := by
        change (gram⁻¹ * Gamma.transpose) * Gamma = 1
        rw [Matrix.mul_assoc]
        exact Matrix.nonsing_inv_mul gram hGramDet
      let A0 : Matrix (Fin p) (Fin p) ℝ := 1 - Gamma * B0
      have hA0Gamma : A0 * Gamma = 0 := by
        change (1 - Gamma * B0) * Gamma = 0
        rw [Matrix.sub_mul, Matrix.mul_assoc Gamma, hB0Gamma]
        simp
      have hA0Sigma : A0 * Sigma = 0 := by
        rw [hfactor, ← Matrix.mul_assoc, hA0Gamma]
        simp
      have hsecondTransform (q : Fin p → ℝ) (r' : Fin p → ℝ) :
          (∑ i : Fin n, ∫ w, dotProduct q (xi i w) * dotProduct r' (xi i w) ∂P) =
            ∑ j : Fin p, ∑ k : Fin p, q j * r' k * Sigma j k := by
        have hxiprod (i : Fin n) (j k : Fin p) :
            Integrable (fun w => xi i w j * xi i w k) P :=
          (hxiLpCoord i j).integrable_mul (hxiLpCoord i k)
        have hi (i : Fin n) :
            (∫ w, dotProduct q (xi i w) * dotProduct r' (xi i w) ∂P) =
              ∑ j : Fin p, ∑ k : Fin p, q j * r' k * (∫ w, xi i w j * xi i w k ∂P) := by
          calc
            _ = ∫ w, ∑ j : Fin p, ∑ k : Fin p, q j * r' k * (xi i w j * xi i w k) ∂P := by
              apply integral_congr_ae
              filter_upwards [] with w
              simp only [dotProduct]
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              ring
            _ = _ := by
              rw [integral_finset_sum]
              · apply Finset.sum_congr rfl
                intro j _
                rw [integral_finset_sum]
                · simp only [integral_const_mul]
                · intro k _
                  exact (hxiprod i j k).const_mul _
              · intro j _
                apply integrable_finset_sum
                intro k _
                exact (hxiprod i j k).const_mul _
        simp only [hi, hSigma_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      have hresidZero (j : Fin p) :
          (∑ i : Fin n, ∫ w, (A0.mulVec (xi i w) j) ^ (2 : ℕ) ∂P) = 0 := by
        have hzero (k : Fin p) : ∑ l : Fin p, A0 j l * Sigma l k = 0 := by
          rw [← Matrix.mul_apply, hA0Sigma, Matrix.zero_apply]
        simp only [pow_two]
        change (∑ i : Fin n, ∫ w, dotProduct (A0 j) (xi i w) * dotProduct (A0 j) (xi i w) ∂P) = 0
        rw [hsecondTransform, Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro k _
        rw [← mul_zero (A0 j k), ← hzero k, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      have hresidAE (i : Fin n) : ∀ᵐ w ∂P, A0.mulVec (xi i w) = 0 := by
        have hcoord (j : Fin p) : ∀ᵐ w ∂P, A0.mulVec (xi i w) j = 0 := by
          have hnonneg (i' : Fin n) : 0 ≤ ∫ w, (A0.mulVec (xi i' w) j) ^ (2 : ℕ) ∂P :=
            integral_nonneg (fun w => sq_nonneg _)
          have hle := Finset.single_le_sum (s := Finset.univ)
            (fun i' _ => hnonneg i') (Finset.mem_univ i)
          rw [hresidZero j] at hle
          let L' : (Fin p → ℝ) →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) j).comp
              A0.mulVecLin.toContinuousLinearMap
          have hLp : MemLp (fun w => A0.mulVec (xi i w) j) 2 P := L'.comp_memLp' (hxiLp i)
          have hint : Integrable (fun w => (A0.mulVec (xi i w) j) ^ (2 : ℕ)) P := by
            simpa only [pow_two, Pi.mul_apply] using hLp.integrable_mul hLp
          have hzero := (integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg _) hint).mp
            (le_antisymm hle (hnonneg i))
          filter_upwards [hzero] with w hw
          change (A0.mulVec (xi i w) j) ^ (2 : ℕ) = 0 at hw
          exact pow_eq_zero hw
        filter_upwards [ae_all_iff.mpr hcoord] with w hw
        funext j
        exact hw j
      have hsuppAE (i : Fin n) : ∀ᵐ w ∂P, Gamma.mulVec (zeta i w) = xi i w := by
        filter_upwards [hresidAE i] with w hw
        change (1 - Gamma * B0).mulVec (xi i w) = 0 at hw
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hw
        exact (sub_eq_zero.mp hw).symm
      let lift : (Fin p → ℝ) → Fin (p + p) → ℝ := fun x =>
        Fin.addCases (fun j : Fin p => x j) (fun j : Fin p => -x j)
      have hEtaAE (i : Fin n) : ∀ᵐ w ∂P, eta i w = lift (xi i w) := by
        filter_upwards [hsuppAE i] with w hw
        change R.mulVec (zeta i w) = _
        rw [hsigned]
        change lift (Gamma.mulVec (zeta i w)) = lift (xi i w)
        rw [hw]
      have hLiftNorm (x : Fin p → ℝ) : ‖lift x‖ = ‖x‖ := by
        apply le_antisymm
        · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
          intro j
          refine Fin.addCases (motive := fun j => ‖lift x j‖ ≤ ‖x‖) ?_ ?_ j
          · intro k
            simpa only [lift, Fin.addCases_left] using norm_le_pi_norm x k
          · intro k
            simpa only [lift, Fin.addCases_right, norm_neg] using norm_le_pi_norm x k
        · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (lift x))).mpr
          intro k
          simpa only [lift, Fin.addCases_left] using norm_le_pi_norm (lift x) (Fin.castAdd p k)
      have hEtaBound (i : Fin n) : ∀ᵐ w ∂P, ‖eta i w‖ ≤ delta := by
        filter_upwards [hEtaAE i, hxi_bound i] with w hw hbnd
        rwa [hw, hLiftNorm]
      have hdeltaPos : 0 < delta := by
        by_contra! hδ
        let j : Fin p := ⟨0, hp⟩
        have hz (i : Fin n) : ∀ᵐ w ∂P, xi i w = 0 := by
          filter_upwards [hxi_bound i] with w hw
          exact norm_eq_zero.mp (le_antisymm (hw.trans hδ) (norm_nonneg _))
        have hzero (i : Fin n) : (∫ w, xi i w j * xi i w j ∂P) = 0 := by
          calc
            _ = ∫ _w : Ω, (0 : ℝ) ∂P := by
              apply integral_congr_ae
              filter_upwards [hz i] with w hw
              simp [hw]
            _ = _ := by simp
        have hone := hdiag j
        rw [hSigma_sum] at hone
        simp only [hzero, Finset.sum_const_zero] at hone
        norm_num at hone
      have hLiftSum (x : Fin n → Fin p → ℝ) : ∑ i : Fin n, lift (x i) = lift (∑ i : Fin n, x i) := by
        funext j
        refine Fin.addCases
          (motive := fun j => (∑ i : Fin n, lift (x i)) j = lift (∑ i : Fin n, x i) j) ?_ ?_ j
        · intro k
          simp only [Finset.sum_apply, lift, Fin.addCases_left]
        · intro k
          simp only [Finset.sum_apply, lift, Fin.addCases_right, Finset.sum_neg_distrib]
      have hEtaNormSum : (∫ w, ‖∑ i : Fin n, eta i w‖ ∂P) = ∫ w, ‖W w‖ ∂P := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hEtaAE, hW_sum] with w hw hsum
        rw [show ∑ i : Fin n, eta i w = ∑ i : Fin n, lift (xi i w) from Finset.sum_congr rfl (fun i _ => hw i),
          hLiftSum, hLiftNorm, hsum]
      have hEtaSecond (j k : Fin (p + p)) :
          (∑ i : Fin n, ∫ w, eta i w j * eta i w k ∂P) = (R * R.transpose) j k := by
        have hi (i : Fin n) : (∫ w, eta i w j * eta i w k ∂P) =
            ∫ w, lift (xi i w) j * lift (xi i w) k ∂P := by
          apply integral_congr_ae
          filter_upwards [hEtaAE i] with w hw
          rw [hw]
        simp only [hi]
        have hCov (s t : Fin p) :
            (∑ i : Fin n, ∫ w, xi i w s * xi i w t ∂P) = ∑ l : Fin r, Gamma s l * Gamma t l := by
          rw [← hSigma_sum, hfactor]
          rfl
        clear hi
        revert j k
        intro j
        refine Fin.addCases (motive := fun j => ∀ k : Fin (p + p),
          (∑ i : Fin n, ∫ w, lift (xi i w) j * lift (xi i w) k ∂P) = (R * R.transpose) j k) ?_ ?_ j
        · intro s k
          refine Fin.addCases (motive := fun k =>
            (∑ i : Fin n, ∫ w, lift (xi i w) (Fin.castAdd p s) * lift (xi i w) k ∂P) =
              (R * R.transpose) (Fin.castAdd p s) k) ?_ ?_ k
          · intro t
            simpa only [lift, R, Matrix.mul_apply, Matrix.transpose_apply, Fin.addCases_left] using hCov s t
          · intro t
            simp only [lift, R, Matrix.mul_apply, Matrix.transpose_apply, Fin.addCases_left,
              Fin.addCases_right, mul_neg, integral_neg, Finset.sum_neg_distrib]
            rw [hCov]
        · intro s k
          refine Fin.addCases (motive := fun k =>
            (∑ i : Fin n, ∫ w, lift (xi i w) (Fin.natAdd p s) * lift (xi i w) k ∂P) =
              (R * R.transpose) (Fin.natAdd p s) k) ?_ ?_ k
          · intro t
            simp only [lift, R, Matrix.mul_apply, Matrix.transpose_apply, Fin.addCases_left,
              Fin.addCases_right, neg_mul, integral_neg, Finset.sum_neg_distrib]
            rw [hCov]
          · intro t
            simpa only [lift, R, Matrix.mul_apply, Matrix.transpose_apply, Fin.addCases_right, neg_mul_neg] using hCov s t
      have hVgamma (t : ℝ) (x : Fin (p + p) → ℝ) :
          V t x = ∫ g : Fin r → ℝ, F (x + Real.sqrt t • R.mulVec g) ∂gamma := by
        let f : (Fin r → ℝ) → ℝ := fun g => F (x + Real.sqrt t • R.mulVec g)
        have hfm : Measurable f := by dsimp [f]; fun_prop
        change (∫ g : ΩG, f (G g) ∂Q) = ∫ g, f g ∂gamma
        rw [← integral_map hG_meas.aemeasurable hfm.aestronglyMeasurable, hG_law]
      let gammaE : Measure (EuclideanSpace ℝ (Fin r)) :=
        Measure.map (MeasurableEquiv.toLp 2 (Fin r → ℝ))
          (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
      let TE (t : ℝ) : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin (p + p) → ℝ) :=
        LinearMap.toContinuousLinearMap
          ((Matrix.mulVecLin (Real.sqrt (max t 0) • R)).comp
            (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toLinearMap)
      let UE (t : ℝ) (x : Fin (p + p) → ℝ) : ℝ := -(∫ g, F (x + TE t g) ∂gammaE)
      have hUEquiv (t : ℝ) (ht : 0 ≤ t) (x : Fin (p + p) → ℝ) : UE t x = -V t x := by
        let f : EuclideanSpace ℝ (Fin r) → ℝ := fun g => F (x + TE t g)
        have hTm : Measurable (TE t) := (TE t).measurable
        have hfm : Measurable f := by dsimp only [f]; fun_prop
        change -(∫ g, f g ∂gammaE) = -V t x
        rw [hVgamma]
        congr 1
        have hgammaE : gammaE = Measure.map (MeasurableEquiv.toLp 2 (Fin r → ℝ)) gamma := rfl
        rw [hgammaE, integral_map (MeasurableEquiv.toLp 2 (Fin r → ℝ)).measurable.aemeasurable
          hfm.aestronglyMeasurable]
        apply integral_congr_ae
        filter_upwards [] with g
        change F (x + (Real.sqrt (max t 0) • R).mulVec g) = F (x + Real.sqrt t • R.mulVec g)
        rw [max_eq_left ht, Matrix.smul_mulVec]
      have hintegrate_upper (f g : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc b c))
          (hg : IntervalIntegrable g volume b c)
          (hgc : ∀ t ∈ Set.Ioo b c, ContinuousAt g t)
          (hf' : ∀ t ∈ Set.Ioo b c, HasDerivAt f (deriv f t) t)
          (hmajor : ∀ t ∈ Set.Ioo b c, deriv f t ≤ g t) :
          f c - f b ≤ ∫ t in b..c, g t := by
        let primitive : ℝ → ℝ := fun t => ∫ s in b..t, g s
        have hprim : ContinuousOn primitive (Set.Icc b c) := by
          have hbi : b ∈ Set.uIcc b c := by rw [Set.uIcc_of_le hbc]; exact ⟨le_rfl, hbc⟩
          simpa only [Set.uIcc_of_le hbc] using intervalIntegral.continuousOn_primitive_interval' hg hbi
        have hprim' (t : ℝ) (ht : t ∈ Set.Ioo b c) : HasDerivAt primitive (g t) t := by
          have hbtc : IntervalIntegrable g volume b t := by
            apply hg.mono_set
            rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le hbc]
            exact fun _ hx => ⟨hx.1, hx.2.trans ht.2.le⟩
          exact intervalIntegral.integral_hasDerivAt_right hbtc
            (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hgc t ht) (hgc t ht)
        have hmono : MonotoneOn (fun t => primitive t - f t) (Set.Icc b c) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc b c) (hprim.sub hf)
          · rw [interior_Icc]
            intro t ht
            exact ((hprim' t ht).sub (hf' t ht)).differentiableAt.differentiableWithinAt
          · rw [interior_Icc]
            intro t ht
            change 0 ≤ deriv (primitive - f) t
            rw [((hprim' t ht).sub (hf' t ht)).deriv]
            exact sub_nonneg.mpr (hmajor t ht)
        have hbc0 := hmono ⟨le_rfl, hbc⟩ ⟨hbc, le_rfl⟩ hbc
        change (∫ t in b..b, g t) - f b ≤ (∫ t in b..c, g t) - f c at hbc0
        rw [intervalIntegral.integral_same] at hbc0
        linarith only [hbc0]
      let singular : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹ + delta / ell
      have hsing_formula (t : ℝ) (ht : 0 ≤ t) : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2) : ℝ) := by
        rw [Real.rpow_neg ht, Real.sqrt_eq_rpow]
      have hsingInt : IntervalIntegrable singular volume b c := by
        have hpow : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume b c :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have hcInt : IntervalIntegrable (fun _ : ℝ => delta / ell) volume b c :=
          continuous_const.intervalIntegrable b c
        apply (hpow.add hcInt).congr_ae
        have hmeas : MeasurableSet (Set.uIoc b c) := by rw [Set.uIoc_of_le hbc]; exact measurableSet_Ioc
        filter_upwards [ae_restrict_mem hmeas] with t ht
        rw [Set.uIoc_of_le hbc] at ht
        change t ^ (-(1 / 2) : ℝ) + delta / ell = (Real.sqrt t)⁻¹ + delta / ell
        rw [hsing_formula t (hb.trans ht.1.le)]
      have hsingCont (t : ℝ) (ht : t ∈ Set.Ioo b c) : ContinuousAt singular t := by
        have ht0 : 0 < t := hb.trans_lt ht.1
        exact (Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr ht0).ne').add continuousAt_const
      have hsing_bound : ∫ t in b..c, singular t ≤ 3 := by
        have hpInt : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume b c :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have hcInt : IntervalIntegrable (fun _ : ℝ => delta / ell) volume b c :=
          continuous_const.intervalIntegrable b c
        have heq : (∫ t in b..c, singular t) = ∫ t in b..c, t ^ (-(1 / 2) : ℝ) + delta / ell := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hbc] at ht
          change (Real.sqrt t)⁻¹ + delta / ell = _
          rw [hsing_formula t (hb.trans ht.1)]
        rw [heq, intervalIntegral.integral_add hpInt hcInt, integral_rpow (Or.inl (by norm_num)),
          intervalIntegral.integral_const]
        norm_num
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        have hs : Real.sqrt c ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
        have hd : delta / ell ≤ 1 := (div_le_iff₀ hell).mpr (by simpa using hdell)
        have hp := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hbc)
        change (Real.sqrt c - Real.sqrt b) / (1 / 2) + (c - b) * (delta / ell) ≤ 3
        linarith only [hp, hs, Real.sqrt_nonneg b, hb, hc]
      have hsign_int (lam : ℝ) (fl kt it et drift : ℝ → ℝ) (hlam : |lam| = ell / 1024)
          (hflc : ContinuousOn fl (Set.Icc b c)) (hfld : ContDiffOn ℝ 1 fl (Set.Ioo b c))
          (hparam : ∀ t ∈ Set.Ioo b c,
            Real.sign lam * deriv fl t ≤ -(|lam| / 4) * it t + 576 * delta * kt t ∧
            kt t ≤ 4 * (it t + et t + |drift t|))
          (hnonneg : ∀ t ∈ Set.Ioo b c, 0 ≤ it t ∧ 0 ≤ et t)
          (hetc : ContinuousOn et (Set.Icc b c))
          (hetb : (∫ t in b..c, et t) ≤ Creg * C0 * kappa)
          (hdrb : ∀ t ∈ Set.Ioo b c, |drift t| ≤ Cdrift * C0 * kappa * L * singular t) :
          Real.sign lam * (fl c - fl b) ≤ C0 * (Creg + 3 * Cdrift) * B * kappa := by
        let D : ℝ := Cdrift * C0 * kappa * L
        let f : ℝ → ℝ := fun t => Real.sign lam * fl t
        let major : ℝ → ℝ := fun t => ell / 4096 * (et t + D * singular t)
        have hstep (t : ℝ) (ht : t ∈ Set.Ioo b c) : HasDerivAt f (Real.sign lam * deriv fl t) t := by
          exact (((hfld.differentiableOn (by norm_num)).differentiableAt
            (isOpen_Ioo.mem_nhds ht)).hasDerivAt).const_mul (Real.sign lam)
        have hD : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg hCdrift.le hC0.le) hkappa_pos.le) hLpos.le
        have hetInt : IntervalIntegrable et volume b c := by
          apply ContinuousOn.intervalIntegrable
          simpa only [Set.uIcc_of_le hbc] using hetc
        have hmajInt : IntervalIntegrable major volume b c :=
          (hetInt.add (hsingInt.const_mul D)).const_mul (ell / 4096)
        have hmajCont (t : ℝ) (ht : t ∈ Set.Ioo b c) : ContinuousAt major t := by
          have hce : ContinuousAt et t :=
            (hetc.mono (fun _ (hx : _ ∈ Set.Ioo b c) => ⟨hx.1.le, hx.2.le⟩)).continuousAt
              (isOpen_Ioo.mem_nhds ht)
          exact continuousAt_const.mul (hce.add (continuousAt_const.mul (hsingCont t ht)))
        have hmainInt : f c - f b ≤ ∫ t in b..c, major t := by
          apply hintegrate_upper f major (continuousOn_const.mul hflc) hmajInt hmajCont
          · intro t ht
            rw [(hstep t ht).deriv]
            exact hstep t ht
          · intro t ht
            rw [(hstep t ht).deriv]
            refine (hcurvature_absorb lam _ _ _ _ _ hlam (hnonneg t ht).1 (hnonneg t ht).2
              (hparam t ht).1 (hparam t ht).2).trans ?_
            exact mul_le_mul_of_nonneg_left (add_le_add_right (hdrb t ht) _) (by positivity)
        have hcalc : (∫ t in b..c, major t) ≤ C0 * (Creg + 3 * Cdrift) * B * kappa := by
          dsimp only [major]
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hetInt (hsingInt.const_mul D),
            intervalIntegral.integral_const_mul]
          calc
            _ ≤ ell / 4096 * (Creg * C0 * kappa + D * 3) :=
              mul_le_mul_of_nonneg_left (add_le_add hetb (mul_le_mul_of_nonneg_left hsing_bound hD)) (by positivity)
            _ ≤ ell * (Creg * C0 * kappa * L + D * 3) := by
              apply mul_le_mul (by linarith only [hell]) _ (by positivity) hell.le
              apply add_le_add_left
              simpa using mul_le_mul_of_nonneg_left hL (show 0 ≤ Creg * C0 * kappa by positivity)
            _ = _ := by dsimp [D, B]; ring
        calc
          _ = f c - f b := by dsimp [f]; ring
          _ ≤ _ := hmainInt.trans hcalc
      have hlogm : Real.log (m : ℝ) ≤ L := by
        have he : Real.log 2 ≤ (1 : ℝ) := by
          have hh' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith only [hh']
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith only [hpR]
        have hmEq : (m : ℝ) = 2 * (p : ℝ) := by
          change ((p + p : ℕ) : ℝ) = _
          push_cast
          ring
        rw [hmEq, Real.log_mul (by norm_num) hp0.ne']
        change Real.log 2 + Real.log (p : ℝ) ≤ Real.log (Real.exp 1 * (p : ℝ))
        rw [Real.log_mul (Real.exp_ne_zero _) hp0.ne', Real.log_exp]
        exact add_le_add_left he _
      have hm_pos : 0 < p + p := Nat.add_pos_left hp p
      have hdeltaSqL : delta ^ (2 : ℕ) * L ≤ (1 : ℝ) / 100 := by
        have hd₁ : delta ≤ (1 : ℝ) / 100 := by linarith only [hA, hhsmall]
        calc
          _ = delta * (delta * L) := by ring
          _ ≤ delta * 1 := mul_le_mul_of_nonneg_left hdsmall hdeltaPos.le
          _ ≤ _ := by simpa only [mul_one] using hd₁
      have hetaSq (j : Fin (p + p)) :
          (∑ i : Fin n, ∫ w, (eta i w j) ^ (2 : ℕ) ∂P) = 1 := by
        calc
          _ = (R * R.transpose) j j := by simpa only [pow_two] using hEtaSecond j j
          _ = 1 := by simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] using hrows j
      obtain ⟨I, hmasked⟩ := masked_group_coarse_shell_6eca7b8a P (Nat.succ_le_of_lt hm_pos)
        eta L delta hL hlogm hdeltaPos hdsmall hdeltaSqL heta_meas hEtaIndep hEtaCenter hEtaBound hetaSq
      have hKappaSum : min (Real.sqrt L) (∫ w, ‖∑ i : Fin n, eta i w‖ ∂P) ≤ kappa := by
        rw [hEtaNormSum]
        exact hkappa'
      let Eface := Fin (p + p) → ℝ
      let Amask := Fin n → Eface × Bool
      let groups : Fin 2 → Finset (Fin n) := fun l => if l = 0 then I else Iᶜ
      let bern (t : ℝ) : Measure Bool := ENNReal.ofReal (rho t) • Measure.dirac true +
        ENNReal.ofReal (1 - rho t) • Measure.dirac false
      let muA (t : ℝ) : Measure Amask := Measure.pi (fun i : Fin n => (Measure.map (eta i) P).prod (bern t))
      let Mpart (t : ℝ) (l : Fin 2) (a : Amask) : Eface :=
        (1 + t) • (∑ i ∈ groups l, if (a i).2 = true then (a i).1 else 0)
      let Mtot (t : ℝ) (aa : Amask × Amask) : Eface := Mpart t 0 aa.1 + Mpart t 1 aa.2
      let maskLaw (t : ℝ) : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n => bern t)
      let splice (aa : Amask × Amask) (i : Fin n) : Eface × Bool := if i ∈ I then aa.1 i else aa.2 i
      let tuple (aa : Amask × Amask) : (Fin n → Eface) × (Fin n → Bool) :=
        ((fun i => (splice aa i).1), (fun i => (splice aa i).2))
      let etaTuple (w : Ω) : Fin n → Eface := fun i => eta i w
      let subset (q : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter (fun i => q i = true)
      let maskedTuple (t : ℝ) (xb : (Fin n → Eface) × (Fin n → Bool)) : Eface :=
        (1 + t) • (∑ i ∈ subset xb.2, xb.1 i)
      have htupleMeas : Measurable tuple := by
        have hs (i : Fin n) : Measurable (fun aa => splice aa i) := by
          by_cases hi : i ∈ I
          · simpa only [splice, if_pos hi] using (measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : Amask × Amask → Amask))
          · simpa only [splice, if_neg hi] using (measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : Amask × Amask → Amask))
        exact (measurable_pi_lambda _ fun i => measurable_fst.comp (hs i)).prodMk
          (measurable_pi_lambda _ fun i => measurable_snd.comp (hs i))
      have hetaTupleMeas : Measurable etaTuple := measurable_pi_lambda _ heta_meas
      have htupleLaw (t : ℝ) (ht : t ∈ Set.Icc b c) :
          Measure.map tuple ((muA t).prod (muA t)) = (Measure.map etaTuple P).prod (maskLaw t) :=
        (hmasked t (hb.trans ht.1) (ht.2.trans hc)).2.1
      have hsubset (q : Fin n → Bool) (i : Fin n) : i ∈ subset q ↔ q i = true := by
        simp only [subset, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmaskAtom (t : ℝ) (ht : t ∈ Set.Icc b c) (q : Fin n → Bool) :
          (maskLaw t).real {q} = maskWeight t (subset q) := by
        change ((maskLaw t) {q}).toReal = _
        rw [(hmasked t (hb.trans ht.1) (ht.2.trans hc)).2.2 q, ENNReal.toReal_prod]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : q i = true
        · rw [if_pos hi, ENNReal.toReal_ofReal (hrho t ht).1]
          exact (if_pos ((hsubset q i).2 hi)).symm
        · rw [if_neg hi, ENNReal.toReal_ofReal (sub_nonneg.mpr (hrho t ht).2)]
          exact (if_neg (fun hh => hi ((hsubset q i).1 hh))).symm
      have hsubset_sum (f : Finset (Fin n) → ℝ) :
          ∑ q : Fin n → Bool, f (subset q) = ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset, f J := by
        apply Finset.sum_bij (fun q _ => subset q)
        · intro q _
          exact Finset.mem_powerset.mpr (Finset.subset_univ _)
        · intro q₁ _ q₂ _ he
          funext i
          have hmem : i ∈ subset q₁ ↔ i ∈ subset q₂ := by rw [he]
          have hh : q₁ i = true ↔ q₂ i = true := (hsubset q₁ i).symm.trans (hmem.trans (hsubset q₂ i))
          cases h₁ : q₁ i <;> cases h₂ : q₂ i
          · rfl
          · exact (Bool.false_ne_true (h₁.symm.trans (hh.mpr h₂))).elim
          · exact (Bool.false_ne_true (h₂.symm.trans (hh.mp h₁))).elim
          · rfl
        · intro J _
          refine ⟨fun i => decide (i ∈ J), Finset.mem_univ _, ?_⟩
          ext i
          rw [hsubset, decide_eq_true_eq]
        · exact fun _ _ => rfl
      have hmaskedTupleMeas (t : ℝ) : Measurable (maskedTuple t) := by
        have hf (i : Fin n) : Measurable (fun xb : (Fin n → Eface) × (Fin n → Bool) =>
            if xb.2 i = true then xb.1 i else (0 : Eface)) := by
          have hbool : Measurable (fun xb : (Fin n → Eface) × (Fin n → Bool) => xb.2 i) :=
            (measurable_pi_apply i).comp measurable_snd
          exact Measurable.ite (hbool (measurableSet_singleton true))
            ((measurable_pi_apply i).comp measurable_fst) measurable_const
        have he (xb : (Fin n → Eface) × (Fin n → Bool)) : maskedTuple t xb =
            (1 + t) • (∑ i : Fin n, if xb.2 i = true then xb.1 i else (0 : Eface)) := by
          change (1 + t) • (∑ i ∈ subset xb.2, xb.1 i) = _
          rw [← Finset.sum_filter]
        have he' : maskedTuple t = fun xb =>
            (1 + t) • (∑ i : Fin n, if xb.2 i = true then xb.1 i else (0 : Eface)) := funext he
        rw [he']
        exact measurable_const.smul (Finset.measurable_sum _ fun i _ => hf i)
      have hgroups0 : groups 0 = I := if_pos rfl
      have hgroups1 : groups 1 = Iᶜ := if_neg (by decide)
      have hgroupsDisj : Disjoint (groups 0) (groups 1) := by
        rw [hgroups0, hgroups1, Finset.disjoint_left]
        exact fun _ hi hj => Finset.mem_compl.mp hj hi
      have hgroupsCover : groups 0 ∪ groups 1 = Finset.univ := by
        rw [hgroups0, hgroups1, Finset.union_compl]
      have hMtotTuple (t : ℝ) (aa : Amask × Amask) : maskedTuple t (tuple aa) = Mtot t aa := by
        change (1 + t) • (∑ i ∈ subset (fun i => (splice aa i).2), (splice aa i).1) =
          (1 + t) • (∑ i ∈ groups 0, if (aa.1 i).2 = true then (aa.1 i).1 else 0) +
          (1 + t) • (∑ i ∈ groups 1, if (aa.2 i).2 = true then (aa.2 i).1 else 0)
        rw [show (∑ i ∈ subset (fun i => (splice aa i).2), (splice aa i).1) =
            ∑ i : Fin n, if (splice aa i).2 = true then (splice aa i).1 else (0 : Eface) from
          Finset.sum_filter (fun i => (splice aa i).2 = true) (fun i => (splice aa i).1)]
        rw [← hgroupsCover, Finset.sum_union hgroupsDisj, smul_add]
        congr 1
        · apply congrArg (fun v : Eface => (1 + t) • v)
          apply Finset.sum_congr rfl
          intro i hi
          rw [hgroups0] at hi
          simp only [splice, if_pos hi]
        · apply congrArg (fun v : Eface => (1 + t) • v)
          apply Finset.sum_congr rfl
          intro i hi
          rw [hgroups1] at hi
          simp only [splice, if_neg (Finset.mem_compl.mp hi)]
      have hbern (t : ℝ) (ht : t ∈ Set.Icc b c) : IsProbabilityMeasure (bern t) := by
        constructor
        change (ENNReal.ofReal (rho t) • Measure.dirac true +
          ENNReal.ofReal (1 - rho t) • Measure.dirac false) Set.univ = 1
        simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
          smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (hrho t ht).1 (sub_nonneg.mpr (hrho t ht).2), add_sub_cancel, ENNReal.ofReal_one]
      have hmuA (t : ℝ) (ht : t ∈ Set.Icc b c) : IsProbabilityMeasure (muA t) := by
        letI : IsProbabilityMeasure (bern t) := hbern t ht
        letI (i : Fin n) : IsProbabilityMeasure (Measure.map (eta i) P) :=
          Measure.isProbabilityMeasure_map (heta_meas i).aemeasurable
        dsimp only [muA]
        infer_instance
      have hpartMeas (t : ℝ) (l : Fin 2) : Measurable (Mpart t l) := by
        apply measurable_const.smul
        apply Finset.measurable_sum
        intro i _
        have hb_i : Measurable (fun a : Amask => (a i).2) := measurable_snd.comp (measurable_pi_apply i)
        exact Measurable.ite (hb_i (measurableSet_singleton true))
          (measurable_fst.comp (measurable_pi_apply i)) measurable_const
      have htotMeas (t : ℝ) : Measurable (Mtot t) :=
        ((hpartMeas t 0).comp measurable_fst).add ((hpartMeas t 1).comp measurable_snd)
      have hpartShell (t : ℝ) (ht : t ∈ Set.Icc b c) (l : Fin 2) (z : Eface) (lo hi : ℝ)
          (hlo : lo ≤ hi) :
          (muA t).real {a | (⨆ j : Fin (p + p), Mpart t l a j + z j) ∈ Set.Icc lo hi} ≤
            1000 * (hi - lo + 8 * delta) * kappa := by
        have hs := (hmasked t (hb.trans ht.1) (ht.2.trans hc)).1 l z lo hi hlo
        exact hs.trans (mul_le_mul_of_nonneg_left hKappaSum
          (mul_nonneg (by norm_num) (by linarith only [hlo, hdeltaPos.le])))
      have htotShell (t : ℝ) (ht : t ∈ Set.Icc b c) (z : Eface) (lo hi : ℝ) (hlo : lo ≤ hi) :
          ((muA t).prod (muA t)).real
            {aa | (⨆ j : Fin (p + p), Mtot t aa j + z j) ∈ Set.Icc lo hi} ≤
              1000 * (hi - lo + 8 * delta) * kappa := by
        letI : IsProbabilityMeasure (muA t) := hmuA t ht
        let D := {aa : Amask × Amask | (⨆ j : Fin (p + p), Mtot t aa j + z j) ∈ Set.Icc lo hi}
        let bound : ℝ := 1000 * (hi - lo + 8 * delta) * kappa
        have hbound : 0 ≤ bound := mul_nonneg (mul_nonneg (by norm_num)
          (by linarith only [hlo, hdeltaPos.le])) hkappa_pos.le
        have hD : MeasurableSet D := (Measurable.iSup fun j : Fin (p + p) =>
          ((measurable_pi_apply j).comp (htotMeas t)).add measurable_const) measurableSet_Icc
        have hsect (a : Amask) : (muA t) (Prod.mk a ⁻¹' D) ≤ ENNReal.ofReal bound := by
          have heq : Prod.mk a ⁻¹' D =
              {a' : Amask | (⨆ j : Fin (p + p), Mpart t 1 a' j + (Mpart t 0 a + z) j) ∈ Set.Icc lo hi} := by
            ext a'
            change (⨆ j : Fin (p + p), Mpart t 0 a j + Mpart t 1 a' j + z j) ∈ Set.Icc lo hi ↔
              (⨆ j : Fin (p + p), Mpart t 1 a' j + (Mpart t 0 a j + z j)) ∈ Set.Icc lo hi
            have harg (j : Fin (p + p)) : Mpart t 0 a j + Mpart t 1 a' j + z j =
                Mpart t 1 a' j + (Mpart t 0 a j + z j) := by abel
            simp only [harg]
          have hs : (muA t).real (Prod.mk a ⁻¹' D) ≤ bound := by
            rw [heq]
            exact hpartShell t ht 1 (Mpart t 0 a + z) lo hi hlo
          rw [← ENNReal.ofReal_toReal (measure_ne_top (muA t) _)]
          exact ENNReal.ofReal_le_ofReal hs
        have hmass : ((muA t).prod (muA t)) D ≤ ENNReal.ofReal bound := by
          rw [Measure.prod_apply hD]
          exact (lintegral_mono hsect).trans_eq (by simp)
        change (((muA t).prod (muA t)) D).toReal ≤ bound
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq (ENNReal.toReal_ofReal hbound)
      let ShockSpace := ℝ × (Fin (p + p) → ℝ)
      let Qexp : Measure ShockSpace := (expMeasure 1).prod (Measure.pi (fun _ : Fin (p + p) => expMeasure 1))
      let shocks (j : Option (Fin (p + p))) (s : ShockSpace) : ℝ :=
        Option.elim j s.1 (fun k => s.2 k)
      haveI hexpProb : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
      haveI hQexp : IsProbabilityMeasure Qexp := by dsimp only [Qexp]; infer_instance
      have hshockMeas (j : Option (Fin (p + p))) : Measurable (shocks j) := by
        cases j with
        | none => exact measurable_fst
        | some k => exact (measurable_pi_apply k).comp measurable_snd
      have hshockLaw (j : Option (Fin (p + p))) : Measure.map (shocks j) Qexp = expMeasure 1 := by
        cases j with
        | none =>
          change Measure.map Prod.fst ((expMeasure 1).prod
            (Measure.pi (fun _ : Fin (p + p) => expMeasure 1))) = _
          rw [Measure.map_fst_prod]
          simp
        | some k =>
          let μ := Measure.pi (fun _ : Fin (p + p) => expMeasure 1)
          have hsnd : Measure.map (Prod.snd : ShockSpace → (Fin (p + p) → ℝ)) Qexp = μ := by
            change Measure.map Prod.snd ((expMeasure 1).prod μ) = μ
            rw [Measure.map_snd_prod]
            simp
          change Measure.map ((Function.eval k) ∘ Prod.snd) Qexp = _
          rw [← Measure.map_map (measurable_pi_apply k) measurable_snd, hsnd]
          exact (measurePreserving_eval (fun _ : Fin (p + p) => expMeasure 1) k).map_eq
      have hshockIndep : iIndepFun shocks Qexp := by
        apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hshockMeas j).aemeasurable)).2
        simp only [hshockLaw]
        symm
        apply Measure.pi_eq
        intro D hD
        have hme : Measurable (fun s : ShockSpace => fun j => shocks j s) := measurable_pi_lambda _ hshockMeas
        rw [Measure.map_apply hme (MeasurableSet.pi Set.countable_univ (fun j _ => hD j)), Fintype.prod_option]
        have he : (fun (s : ShockSpace) j => shocks j s) ⁻¹' Set.univ.pi D =
            D none ×ˢ (Set.univ.pi fun k => D (some k)) := by
          ext s
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
          constructor
          · intro hs
            exact ⟨hs none, fun k _ => hs (some k)⟩
          · rintro ⟨hs, hs'⟩ j
            cases j with
            | none => exact hs
            | some k => exact hs' k (Set.mem_univ k)
        rw [he]
        change ((expMeasure 1).prod (Measure.pi (fun _ : Fin (p + p) => expMeasure 1))) _ = _
        rw [Measure.prod_prod, Measure.pi_pi]
      have hexpTail (s : ℝ) (hs : 0 ≤ s) : (expMeasure 1).real (Set.Ioi s) = Real.exp (-s) := by
        have hc : (expMeasure 1).real (Set.Iic s) = 1 - Real.exp (-s) := by
          rw [← cdf_eq_real, cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1), if_pos hs, one_mul]
        have hcomp := measureReal_compl (μ := expMeasure 1) (measurableSet_Iic (a := s))
        have heq : (Set.Iic s)ᶜ = Set.Ioi s := by ext x; simp
        rw [heq, hc] at hcomp
        have htotal : (expMeasure 1).real Set.univ = 1 := by simp [Measure.real]
        linarith only [hcomp, htotal]
      have hexpPos : ∀ᵐ s : ℝ ∂expMeasure 1, 0 < s := by
        have hzero : (expMeasure 1) (Set.Iic 0) = 0 := by
          change ((volume : Measure ℝ).withDensity (exponentialPDF 1)) (Set.Iic 0) = 0
          rw [withDensity_apply _ measurableSet_Iic, lintegral_exponentialPDF_eq_antiDeriv (by norm_num : (0 : ℝ) < 1)]
          simp
        change (expMeasure 1) {s : ℝ | ¬ 0 < s} = 0
        simpa only [not_lt] using hzero
      have hexpTailClosed (s : ℝ) (hs : 0 ≤ s) :
          (expMeasure 1) (Set.Ici s) = ENNReal.ofReal (Real.exp (-s)) := by
        have hnull : (expMeasure 1) {s} = 0 := by
          change ((volume : Measure ℝ).withDensity (exponentialPDF 1)) {s} = 0
          rw [withDensity_apply _ (measurableSet_singleton s)]
          simp
        have hset : Set.Ici s = Set.Ioi s ∪ {s} := by
          ext y
          simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
          exact le_iff_lt_or_eq.trans (or_congr Iff.rfl eq_comm)
        rw [hset]
        have hupper := measure_union_le (μ := expMeasure 1) (Set.Ioi s) {s}
        rw [hnull, add_zero] at hupper
        have he := le_antisymm hupper (measure_mono Set.subset_union_left)
        rw [he, ← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) (Set.Ioi s))]
        exact congrArg ENNReal.ofReal (hexpTail s hs)
      have hexpLaplace (a : ℝ) (ha : 0 ≤ a) :
          (∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-(s * a))) ∂expMeasure 1) =
            ENNReal.ofReal (1 + a)⁻¹ := by
        have hpos : 0 < 1 + a := by linarith only [ha]
        have hd (r : ℝ) : Measurable (exponentialPDF r) := by
          simp only [funext (exponentialPDF_eq r)]
          exact ((measurable_const.mul ((measurable_const.mul measurable_id).neg.exp)).ite
            (measurableSet_le measurable_const measurable_id) measurable_const).ennreal_ofReal
        change (∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-(s * a)))
          ∂(volume : Measure ℝ).withDensity (exponentialPDF 1)) = _
        have hg : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-(s * a)))) :=
          (measurable_id.mul measurable_const).neg.exp.ennreal_ofReal
        rw [lintegral_withDensity_eq_lintegral_mul _ (hd 1) hg]
        have hprod (s : ℝ) :
            (exponentialPDF 1 * fun s : ℝ => ENNReal.ofReal (Real.exp (-(s * a)))) s =
            ENNReal.ofReal (1 + a)⁻¹ * exponentialPDF (1 + a) s := by
          change exponentialPDF 1 s * ENNReal.ofReal (Real.exp (-(s * a))) = _
          by_cases hs : 0 ≤ s
          · rw [exponentialPDF_of_nonneg hs, exponentialPDF_of_nonneg hs, one_mul,
                ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
                ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
            have heq : -s + -(s * a) = -((1 + a) * s) := by ring
            rw [one_mul, heq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
          · rw [exponentialPDF_of_neg (lt_of_not_ge hs), exponentialPDF_of_neg (lt_of_not_ge hs), zero_mul, mul_zero]
        rw [show (exponentialPDF 1 * fun s : ℝ => ENNReal.ofReal (Real.exp (-(s * a)))) =
          fun s => ENNReal.ofReal (1 + a)⁻¹ * exponentialPDF (1 + a) s from funext hprod]
        rw [lintegral_const_mul _ (hd (1 + a)), lintegral_exponentialPDF_eq_one hpos, mul_one]
      let threshold (s : ShockSpace) (j : Fin (p + p)) : ℝ := ell * Real.log (s.2 j / s.1)
      have hthreshold : Measurable threshold := measurable_pi_lambda _ fun j =>
        measurable_const.mul ((((measurable_pi_apply j).comp (measurable_snd : Measurable (Prod.snd : ShockSpace → (Fin (p + p) → ℝ)))).div measurable_fst).log)
      have hrepr (x : Eface) : F x = Qexp.real {s : ShockSpace |
          (⨆ j : Fin (p + p), x j - threshold s j) ≤ 0} := by
        letI : Nonempty (Fin (p + p)) := ⟨⟨0, hm_pos⟩⟩
        let μ := Measure.pi (fun _ : Fin (p + p) => expMeasure 1)
        let D := {s : ShockSpace | (⨆ j : Fin (p + p), x j - threshold s j) ≤ 0}
        have hD : MeasurableSet D := (Measurable.iSup fun j : Fin (p + p) =>
          measurable_const.sub ((measurable_pi_apply j).comp hthreshold)) measurableSet_Iic
        let a := ∑ j : Fin (p + p), Real.exp (x j / ell)
        have ha : 0 ≤ a := Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
        have hsection (s : ℝ) (hs : 0 < s) : μ (Prod.mk s ⁻¹' D) = ENNReal.ofReal (Real.exp (-(s * a))) := by
          let U := Set.univ.pi (fun j : Fin (p + p) => Set.Ici (s * Real.exp (x j / ell)))
          have hypos : ∀ᵐ y : Eface ∂μ, ∀ j : Fin (p + p), 0 < y j := by
            apply Filter.eventually_all.mpr
            intro j
            exact (measurePreserving_eval (fun _ : Fin (p + p) => expMeasure 1) j).quasiMeasurePreserving.ae hexpPos
          have hsets : Prod.mk s ⁻¹' D =ᶠ[ae μ] U := by
            filter_upwards [hypos] with y hy
            apply propext
            change ((⨆ j : Fin (p + p), x j - ell * Real.log (y j / s)) ≤ 0) ↔ y ∈ U
            rw [ciSup_le_iff (Set.finite_range _).bddAbove]
            simp only [U, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ici, sub_nonpos]
            constructor
            · intro hx j
              have hh : x j / ell ≤ Real.log (y j / s) := (div_le_iff₀ hell).2 (by simpa only [mul_comm] using hx j)
              have hx' := (Real.le_log_iff_exp_le (div_pos (hy j) hs)).1 hh
              simpa only [mul_comm] using (le_div_iff₀ hs).1 hx'
            · intro hx j
              have hh : Real.exp (x j / ell) ≤ y j / s := (le_div_iff₀ hs).2 (by simpa only [mul_comm] using hx j)
              simpa only [mul_comm] using (div_le_iff₀ hell).1 ((Real.le_log_iff_exp_le (div_pos (hy j) hs)).2 hh)
          rw [hsets.measure_eq]
          change (Measure.pi (fun _ : Fin (p + p) => expMeasure 1)) U = _
          rw [Measure.pi_pi]
          have hprod (f : Fin (p + p) → ℝ) (hf : ∀ j, 0 ≤ f j) :
              (∏ j : Fin (p + p), ENNReal.ofReal (f j)) = ENNReal.ofReal (∏ j, f j) := by
            have hh (J : Finset (Fin (p + p))) :
                (∏ j ∈ J, ENNReal.ofReal (f j)) = ENNReal.ofReal (∏ j ∈ J, f j) := by
              induction J using Finset.induction_on with
              | empty => simp
              | insert j J hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, ih, ENNReal.ofReal_mul (hf j)]
            exact hh Finset.univ
          simp only [hexpTailClosed _ (mul_nonneg hs.le (Real.exp_pos _).le)]
          rw [hprod _ (fun _ => (Real.exp_pos _).le), ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
        change F x = (Qexp D).toReal
        have hmass : Qexp D = ENNReal.ofReal (1 + a)⁻¹ := by
          change ((expMeasure 1).prod μ) D = _
          rw [Measure.prod_apply hD, ← hexpLaplace a ha]
          apply lintegral_congr_ae
          filter_upwards [hexpPos] with s hs
          exact hsection s hs
        rw [hmass, ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith only [ha]))]
      obtain ⟨hweightShell, hdiffShell⟩ := logistic_expectation_from_shell_68762163.{0,0}
        Qexp (p + p) hm_pos ell hell threshold hthreshold hrepr
      apply hseed_close
      intro d
      have htest (lam : ℝ) (hlam : lam = -(ell / 1024) ∨ lam = ell / 1024) :=
        centered_mask_comparisons_94f4ab40 P n (p + p) r R hrows eta delta heta_meas hEtaIndep
          hEtaCenter hEtaBound hEtaSecond ell hell hwidth b c hb hbc' hc tau beta lam htau hbeta
          hlam d B hB
      let Smean : ℝ → ℝ := fun t => -unseeded t d
      let Dbound : ℝ := C0 * (Creg + 3 * Cdrift) * B * kappa
      let Ebound : ℝ := C0 * B * kappa
      have hsigned_endpoint (lam : ℝ) (hlam : lam = -(ell / 1024) ∨ lam = ell / 1024) :
          ∃ fl : ℝ → ℝ, Real.sign lam * (fl c - fl b) ≤ Dbound ∧
            |fl b - Smean b| ≤ Ebound ∧ |fl c - Smean c| ≤ Ebound := by
        obtain ⟨Y, hYeq, hcont, hdiff, hderiv⟩ := htest lam hlam
        let E := Fin (p + p) → ℝ
        let Mat := Matrix (Fin (p + p)) (Fin (p + p)) ℝ
        let nu : Measure ℝ := (ENNReal.ofReal B)⁻¹ • (volume.restrict (Set.Icc (0 : ℝ) B))
        haveI hnu : IsProbabilityMeasure nu := by
          constructor
          dsimp only [nu]
          rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
          change (ENNReal.ofReal B)⁻¹ * ENNReal.ofReal B = 1
          exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hB) ENNReal.ofReal_ne_top
        have hweightSum (t : ℝ) :
            ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset, maskWeight t J = 1 := by
          have hp' := Finset.prod_add (fun _ : Fin n => rho t) (fun _ => 1 - rho t) Finset.univ
          have hleft : rho t + (1 - rho t) = 1 := by ring
          simp only [hleft, Finset.prod_const_one] at hp'
          calc
            _ = ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
                (∏ _i ∈ J, rho t) * ∏ _i ∈ Finset.univ \ J, (1 - rho t) := by
              apply Finset.sum_congr rfl
              intro J _
              simp only [maskWeight, Finset.prod_ite, Finset.filter_mem_eq_inter,
                Finset.filter_notMem_eq_sdiff, Finset.univ_inter]
            _ = 1 := hp'.symm
        let X (t : ℝ) (J : Finset (Fin n)) (w : Ω) (s : ℝ) : E :=
          M t J w - d - s • (fun _ : Fin (p + p) => (1 : ℝ))
        let mean (t : ℝ) (f : E → E → ℝ) : ℝ :=
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset, maskWeight t J *
            (∫ pair : Ω × ℝ, f (M t J pair.1) (X t J pair.1 pair.2) ∂(P.prod nu))
        let fullLaw (t : ℝ) : Measure ((Amask × Amask) × ℝ) := ((muA t).prod (muA t)).prod nu
        let VX (t : ℝ) (as_ : (Amask × Amask) × ℝ) : E × E :=
          (Mtot t as_.1, Mtot t as_.1 - d - as_.2 • (1 : E))
        let VXJ (t : ℝ) (J : Finset (Fin n)) (ws : Ω × ℝ) : E × E :=
          (M t J ws.1, X t J ws.1 ws.2)
        have hVXMeas (t : ℝ) : Measurable (VX t) := by
          have hM' := (htotMeas t).comp (measurable_fst : Measurable (Prod.fst : (Amask × Amask) × ℝ → Amask × Amask))
          exact hM'.prodMk ((hM'.sub measurable_const).sub (measurable_snd.smul measurable_const))
        have hVXJMeas (t : ℝ) (J : Finset (Fin n)) : Measurable (VXJ t J) := by
          have hM' := (hM_meas t J).comp (measurable_fst : Measurable (Prod.fst : Ω × ℝ → Ω))
          exact hM'.prodMk ((hM'.sub measurable_const).sub (measurable_snd.smul measurable_const))
        have hfullTuple (t : ℝ) (ht : t ∈ Set.Icc b c) :
            Measure.map (Prod.map tuple id) (fullLaw t) =
              ((Measure.map etaTuple P).prod (maskLaw t)).prod nu := by
          letI : IsProbabilityMeasure (muA t) := hmuA t ht
          change Measure.map (Prod.map tuple id) (((muA t).prod (muA t)).prod nu) = _
          rw [← Measure.map_prod_map _ _ htupleMeas measurable_id, htupleLaw t ht, Measure.map_id]
        have hvxMix (t : ℝ) (ht : t ∈ Set.Icc b c) :
            Measure.map (VX t) (fullLaw t) = ∑ q : Fin n → Bool,
              (maskLaw t) {q} • Measure.map (VXJ t (subset q)) (P.prod nu) := by
          letI : IsProbabilityMeasure (muA t) := hmuA t ht
          let Tab := (Fin n → E) × (Fin n → Bool)
          let f : Tab × ℝ → E × E := fun x =>
            (maskedTuple t x.1, maskedTuple t x.1 - d - x.2 • (1 : E))
          let g : ((Amask × Amask) × ℝ) → Tab × ℝ := Prod.map tuple id
          have hg : Measurable g := (htupleMeas.comp measurable_fst).prodMk measurable_snd
          have hfm : Measurable (fun x : Tab × ℝ => maskedTuple t x.1) :=
            (hmaskedTupleMeas t).comp measurable_fst
          have hf : Measurable f := hfm.prodMk ((hfm.sub measurable_const).sub (measurable_snd.smul measurable_const))
          have hfg : f ∘ g = VX t := by
            funext x
            change (maskedTuple t (tuple x.1), maskedTuple t (tuple x.1) - d - x.2 • (1 : E)) = VX t x
            rw [hMtotTuple]
          rw [← hfg, ← Measure.map_map hf hg, hfullTuple t ht]
          let ins (q : Fin n → Bool) : Ω → Tab := fun w => (etaTuple w, q)
          have hins (q : Fin n → Bool) : Measurable (ins q) := hetaTupleMeas.prodMk measurable_const
          have hsplit : (Measure.map etaTuple P).prod (maskLaw t) = Measure.sum (fun q : Fin n → Bool =>
              (maskLaw t) {q} • Measure.map (ins q) P) := by
            let μT := Measure.map etaTuple P
            letI : IsProbabilityMeasure μT := Measure.isProbabilityMeasure_map hetaTupleMeas.aemeasurable
            change μT.prod (maskLaw t) = _
            conv_lhs => rw [← Measure.sum_smul_dirac (maskLaw t)]
            rw [Measure.prod_sum_right]
            congr 1
            funext q
            rw [Measure.prod_smul_right, Measure.prod_dirac]
            have hj : Measurable (fun x : Fin n → E => (x, q)) := measurable_id.prodMk measurable_const
            change (maskLaw t) {q} • Measure.map (fun x : Fin n → E => (x, q)) (Measure.map etaTuple P) = _
            rw [Measure.map_map hj hetaTupleMeas]
            rfl
          rw [hsplit, Measure.prod_sum_left, Measure.map_sum hf.aemeasurable, Measure.sum_fintype]
          apply Finset.sum_congr rfl
          intro q _
          have hfins : f ∘ Prod.map (ins q) id = VXJ t (subset q) := rfl
          have hpmap : (Measure.map (ins q) P).prod nu =
              Measure.map (Prod.map (ins q) id) (P.prod nu) := by
            simpa only [Measure.map_id] using Measure.map_prod_map P nu (hins q) (measurable_id : Measurable (id : ℝ → ℝ))
          have hg' : Measurable (Prod.map (ins q) (id : ℝ → ℝ)) :=
            ((hins q).comp measurable_fst).prodMk measurable_snd
          rw [Measure.prod_smul_left, Measure.map_smul, hpmap, Measure.map_map hf hg', hfins]
        have hmeanFull (t : ℝ) (ht : t ∈ Set.Icc b c) (f : E → E → ℝ)
            (hf : Measurable (fun vx : E × E => f vx.1 vx.2))
            (hint : ∀ J : Finset (Fin n), Integrable (fun ws : Ω × ℝ => f (VXJ t J ws).1 (VXJ t J ws).2) (P.prod nu)) :
            mean t f = ∫ as_ : (Amask × Amask) × ℝ, f (VX t as_).1 (VX t as_).2 ∂(fullLaw t) := by
          let g : E × E → ℝ := fun vx => f vx.1 vx.2
          have hmap (J : Finset (Fin n)) : Integrable g (Measure.map (VXJ t J) (P.prod nu)) :=
            (integrable_map_measure hf.aestronglyMeasurable (hVXJMeas t J).aemeasurable).2 (hint J)
          have hmp (q : Fin n → Bool) : (maskLaw t) {q} ≠ ⊤ := by
            letI : IsProbabilityMeasure (bern t) := hbern t ht
            letI : IsProbabilityMeasure (maskLaw t) := by dsimp only [maskLaw]; infer_instance
            exact measure_ne_top _ _
          calc
            _ = ∑ q : Fin n → Bool, maskWeight t (subset q) *
                (∫ ws : Ω × ℝ, g (VXJ t (subset q) ws) ∂(P.prod nu)) := by
              symm
              exact hsubset_sum (fun J => maskWeight t J * (∫ ws : Ω × ℝ, g (VXJ t J ws) ∂(P.prod nu)))
            _ = ∫ vx : E × E, g vx ∂(∑ q : Fin n → Bool,
                (maskLaw t) {q} • Measure.map (VXJ t (subset q)) (P.prod nu)) := by
              symm
              rw [integral_finset_sum_measure (fun q _ => (hmap (subset q)).smul_measure (hmp q))]
              apply Finset.sum_congr rfl
              intro q _
              rw [integral_smul_measure, integral_map (hVXJMeas t (subset q)).aemeasurable hf.aestronglyMeasurable]
              change (maskLaw t).real {q} * _ = _
              rw [hmaskAtom t ht q]
            _ = _ := by
              rw [← hvxMix t ht, integral_map (hVXMeas t).aemeasurable hf.aestronglyMeasurable]
        let Om : Mat := R * R.transpose
        let e (j : Fin (p + p)) : E := Pi.single j (1 : ℝ)
        let face (t : ℝ) (x : E) : E := fun j => fderiv ℝ (UE t) x (e j)
        let H (t : ℝ) (x : E) : Mat := fun j k => iteratedFDeriv ℝ 2 (UE t) x ![e j, e k]
        let Pdiag (t : ℝ) (x : E) : Mat := Matrix.diagonal (face t x)
        let q (t : ℝ) (x : E) : ℝ := ∑ j : Fin (p + p), face t x j
        let D2q (t : ℝ) (x : E) : Mat := fun j k => iteratedFDeriv ℝ 2 (q t) x ![e j, e k]
        let Ip (t : ℝ) (x : E) : Mat := H t x * (Pdiag t x)⁻¹ * H t x
        let Itau (t : ℝ) (x : E) : Mat := H t x * (Pdiag t x + tau • (1 : Mat))⁻¹ * H t x
        let K (t : ℝ) (x : E) : Mat := (2 : ℝ) • Ip t x - D2q t x
        let Phi (v : E) : ℝ := ∑ j : Fin (p + p), (∫ s in (0 : ℝ)..v j, Real.log (beta * (s + tau)))
        let u (t : ℝ) (x : E) : ℝ :=
          let y := Y t x
          UE t y + (∑ j : Fin (p + p), face t y j * (x j - y j)) + lam * Phi (face t y)
        let fl : ℝ → ℝ := fun t => mean t (fun _ x => u t x)
        let kt : ℝ → ℝ := fun t => mean t (fun _ x => Matrix.trace (Om * K t (Y t x)))
        let it : ℝ → ℝ := fun t => mean t (fun _ x => Matrix.trace (Om * Itau t (Y t x)))
        let et : ℝ → ℝ := fun t => mean t (fun _ x => Matrix.trace (Om * (Ip t (Y t x) - Itau t (Y t x))))
        let drift : ℝ → ℝ := fun t => mean t (fun v x =>
          ∑ j : Fin (p + p), v j * fderiv ℝ (q t) (Y t x) (e j))
        change ContinuousOn fl (Set.Icc b c) at hcont
        change ContDiffOn ℝ 1 fl (Set.Ioo b c) at hdiff
        change (∀ t ∈ Set.Ioo b c,
          Real.sign lam * deriv fl t ≤ -(|lam| / 4) * it t + 576 * delta * kt t ∧
          kt t ≤ 4 * (it t + et t + |drift t|)) at hderiv
        have hlam' : |lam| = ell / 1024 := by
          rcases hlam with hneg | hpos
          · rw [hneg, abs_neg, abs_of_pos (by positivity : 0 < ell / 1024)]
          · rw [hpos, abs_of_pos (by positivity : 0 < ell / 1024)]
        have hregFace := logistic_gaussian_face_regularity_0d4b1a79 (p + p) r
          (by omega) hrpos R hrows ell hell
        dsimp only at hregFace
        let coords := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℝ)
        have hTE' (t : ℝ) : Real.sqrt (max t 0) •
            (R.mulVecLin.toContinuousLinearMap.comp coords.toContinuousLinearMap) = TE t := by
          ext g j
          change Real.sqrt (max t 0) * R.mulVec g j = (Real.sqrt (max t 0) • R).mulVec g j
          rw [Matrix.smul_mulVec]
          rfl
        dsimp only [coords] at hTE'
        simp only [hTE'] at hregFace
        obtain ⟨hUsmooth, hfaceCont, hHcont', hfaceSpec, hfaceLate, hfaceRatio⟩ := hregFace
        have hUsmooth' (t : ℝ) : ContDiff ℝ 2 (UE t) := hUsmooth t
        have hfacePos (t : ℝ) (x : E) (j : Fin (p + p)) : 0 < face t x j :=
          (hfaceSpec t x j).2.1
        have hHcont (j k : Fin (p + p)) : Continuous (fun tx : ℝ × E => H tx.1 tx.2 j k) := by
          simpa only [H, e, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hHcont' j k
        have hHsymm (t : ℝ) (y : E) : (H t y).transpose = H t y := by
          ext j k
          change H t y k j = H t y j k
          simp only [H, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hs := (hUsmooth' t).contDiffAt.isSymmSndFDerivAt (x := y) (by norm_num [minSmoothness])
          exact hs (e k) (e j)
        have htraceDiag (t : ℝ) (y v : E) :
            Matrix.trace (Om * (H t y * Matrix.diagonal v * H t y)) =
              ∑ j : Fin (p + p), v j * ∑ k : Fin r, ((H t y * R) j k) ^ 2 := by
          calc
            _ = Matrix.trace (((R * R.transpose) * H t y) * (Matrix.diagonal v * H t y)) := by
              change Matrix.trace ((R * R.transpose) * ((H t y * Matrix.diagonal v) * H t y)) = _
              congr 1
              rw [Matrix.mul_assoc (H t y), Matrix.mul_assoc (R * R.transpose)]
            _ = Matrix.trace ((Matrix.diagonal v * H t y) * ((R * R.transpose) * H t y)) :=
              Matrix.trace_mul_comm _ _
            _ = Matrix.trace (Matrix.diagonal v * ((H t y * R) * (H t y * R).transpose)) := by
              rw [Matrix.transpose_mul, hHsymm t y]
              congr 1
              rw [Matrix.mul_assoc (Matrix.diagonal v), Matrix.mul_assoc R, Matrix.mul_assoc (H t y)]
            _ = _ := by
              simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
              apply Finset.sum_congr rfl
              intro j _
              apply congrArg (fun z : ℝ => v j * z)
              simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
        have hdiagInv (v : E) (hv : ∀ j, 0 < v j) : (Matrix.diagonal v)⁻¹ =
            Matrix.diagonal (fun j => (v j)⁻¹) := by
          rw [Matrix.inv_diagonal]
          apply congrArg Matrix.diagonal
          funext j
          have hu : IsUnit v := Pi.isUnit_iff.mpr (fun i => (hv i).ne'.isUnit)
          have hh := congrFun (Ring.inverse_mul_cancel v hu) j
          rw [Pi.mul_apply, Pi.one_apply] at hh
          apply (eq_div_iff (hv j).ne').mpr at hh
          simpa [one_div] using hh
        have hItauTrace (t : ℝ) (y : E) : Matrix.trace (Om * Itau t y) =
            ∑ j : Fin (p + p), (face t y j + tau)⁻¹ * ∑ k : Fin r, ((H t y * R) j k) ^ 2 := by
          have hh : Pdiag t y + tau • (1 : Mat) = Matrix.diagonal (fun j => face t y j + tau) := by
            ext j k
            change (Matrix.diagonal (face t y) + tau • (1 : Matrix (Fin (p + p)) (Fin (p + p)) ℝ)) j k = _
            by_cases hjk : j = k
            · subst k; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
                Matrix.one_apply_eq, smul_eq_mul, mul_one]
            · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hjk,
                Matrix.one_apply_ne hjk, smul_zero, add_zero]
          change Matrix.trace (Om * (H t y * (Pdiag t y + tau • (1 : Mat))⁻¹ * H t y)) = _
          rw [hh, hdiagInv _ (fun j => add_pos (hfacePos t y j) htau), htraceDiag]
        have hIpTrace (t : ℝ) (y : E) : Matrix.trace (Om * Ip t y) =
            ∑ j : Fin (p + p), (face t y j)⁻¹ * ∑ k : Fin r, ((H t y * R) j k) ^ 2 := by
          change Matrix.trace (Om * (H t y * (Matrix.diagonal (face t y))⁻¹ * H t y)) = _
          rw [hdiagInv _ (hfacePos t y), htraceDiag]
        have hLossTrace (t : ℝ) (y : E) : Matrix.trace (Om * (Ip t y - Itau t y)) =
            ∑ j : Fin (p + p), ((face t y j)⁻¹ - (face t y j + tau)⁻¹) *
              ∑ k : Fin r, ((H t y * R) j k) ^ 2 := by
          rw [Matrix.mul_sub, Matrix.trace_sub, hIpTrace, hItauTrace, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        have hnonneg : ∀ t ∈ Set.Ioo b c, 0 ≤ it t ∧ 0 ≤ et t := by
          intro t ht
          have ht' : t ∈ Set.Icc b c := ⟨ht.1.le, ht.2.le⟩
          have hmean_nonneg (f : E → E → ℝ) (hf : ∀ v x, 0 ≤ f v x) : 0 ≤ mean t f := by
            apply Finset.sum_nonneg
            intro J _
            exact mul_nonneg (hmaskWeight t ht' J) (integral_nonneg fun z => hf _ _)
          constructor
          · refine hmean_nonneg (fun _ x => Matrix.trace (Om * Itau t (Y t x))) ?_
            intro v x
            change 0 ≤ Matrix.trace (Om * Itau t (Y t x))
            rw [hItauTrace]
            exact Finset.sum_nonneg fun j _ => mul_nonneg
              (inv_nonneg.mpr (add_pos (hfacePos t (Y t x) j) htau).le)
              (Finset.sum_nonneg fun k _ => sq_nonneg _)
          · refine hmean_nonneg (fun _ x => Matrix.trace (Om * (Ip t (Y t x) - Itau t (Y t x)))) ?_
            intro v x
            change 0 ≤ Matrix.trace (Om * (Ip t (Y t x) - Itau t (Y t x)))
            rw [hLossTrace]
            exact Finset.sum_nonneg fun j _ => mul_nonneg
              (sub_nonneg.mpr (inv_anti₀ (hfacePos t (Y t x) j) (by linarith only [htau])))
              (Finset.sum_nonneg fun k _ => sq_nonneg _)
        let corr (t : ℝ) (y : E) : E := fun j => lam * Real.log (beta * (face t y j + tau))
        have hcorrCont : Continuous (fun tx : ℝ × E => corr tx.1 tx.2) := by
          apply continuous_pi
          intro j
          have hf : Continuous (fun tx : ℝ × E => beta * (face tx.1 tx.2 j + tau)) :=
            continuous_const.mul ((hfaceCont j).add continuous_const)
          have hl : Continuous (fun tx : ℝ × E => Real.log (beta * (face tx.1 tx.2 j + tau))) := by
            apply continuous_iff_continuousAt.mpr
            intro tx
            have hlog : ContinuousAt Real.log (beta * (face tx.1 tx.2 j + tau)) :=
              Real.continuousAt_log (mul_pos hbeta (add_pos (hfacePos tx.1 tx.2 j) htau)).ne'
            change ContinuousAt (Real.log ∘ (fun q : ℝ × E => beta * (face q.1 q.2 j + tau))) tx
            exact hlog.comp (f := fun q : ℝ × E => beta * (face q.1 q.2 j + tau)) (hf.continuousAt (x := tx))
          exact continuous_const.mul hl
        have hcorrLip (t : ℝ) (x y : E) : ‖corr t x - corr t y‖ ≤ (3 / 1024) * ‖x - y‖ := by
          let a : ℝ := 3 * ‖x - y‖ / ell
          have ha : 0 ≤ a := by dsimp [a]; positivity
          have hexp : 1 ≤ Real.exp a := Real.one_le_exp ha
          apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (3 / 1024 : ℝ) * ‖x - y‖)).2
          intro j
          have hp (u : E) : 0 < face t u j + tau := add_pos (hfacePos t u j) htau
          have hupper : ∀ u v : E, ‖u - v‖ = ‖x - y‖ →
              Real.log (beta * (face t u j + tau)) ≤ a + Real.log (beta * (face t v j + tau)) := by
            intro u v huv
            have hr : face t u j ≤ Real.exp a * face t v j := by
              simpa only [a, ← huv] using (hfaceRatio t u v j).2
            have ha' : face t u j + tau ≤ Real.exp a * (face t v j + tau) := by
              rw [mul_add]
              exact add_le_add hr (le_mul_of_one_le_left htau.le hexp)
            have hm := mul_le_mul_of_nonneg_left ha' hbeta.le
            rw [mul_left_comm beta] at hm
            have hl := Real.log_le_log (mul_pos hbeta (hp u)) hm
            rwa [Real.log_mul (Real.exp_pos a).ne' (mul_pos hbeta (hp v)).ne', Real.log_exp] at hl
          have habs : |Real.log (beta * (face t x j + tau)) - Real.log (beta * (face t y j + tau))| ≤ a := by
            apply abs_le.mpr
            constructor
            · have hh := hupper y x (norm_sub_rev y x)
              linarith only [hh]
            · have hh := hupper x y rfl
              linarith only [hh]
          change ‖lam * Real.log (beta * (face t x j + tau)) -
             lam * Real.log (beta * (face t y j + tau))‖ ≤ _
          rw [← mul_sub, Real.norm_eq_abs, abs_mul, hlam']
          calc
            _ ≤ (ell / 1024) * a := mul_le_mul_of_nonneg_left habs (by positivity)
            _ = _ := by dsimp [a]; field_simp
        have hYfixed (t : ℝ) (ht : t ∈ Set.Icc b c) (x : E) : Y t x = x + corr t (Y t x) :=
          (hYeq t ht x (Y t x)).mp rfl
        have hYestimate (s t : ℝ) (hs : s ∈ Set.Icc b c) (ht : t ∈ Set.Icc b c) (x y : E) :
            ‖Y s x - Y t y‖ ≤ 2 * (‖x - y‖ + ‖corr s (Y t y) - corr t (Y t y)‖) := by
          have he : Y s x - Y t y = (x - y) +
              (corr s (Y s x) - corr s (Y t y) + (corr s (Y t y) - corr t (Y t y))) := by
            conv_lhs => rw [hYfixed s hs x, hYfixed t ht y]
            abel
          have hnorm : ‖Y s x - Y t y‖ ≤ ‖x - y‖ +
                ((3 / 1024) * ‖Y s x - Y t y‖ + ‖corr s (Y t y) - corr t (Y t y)‖) := by
            calc
              ‖Y s x - Y t y‖ = ‖(x - y) +
                  (corr s (Y s x) - corr s (Y t y) + (corr s (Y t y) - corr t (Y t y)))‖ := congrArg norm he
              _ ≤ ‖x - y‖ + ‖corr s (Y s x) - corr s (Y t y) + (corr s (Y t y) - corr t (Y t y))‖ :=
                norm_add_le _ _
              _ ≤ ‖x - y‖ + (‖corr s (Y s x) - corr s (Y t y)‖ + ‖corr s (Y t y) - corr t (Y t y)‖) :=
                add_le_add_right (norm_add_le _ _) _
              _ ≤ _ := add_le_add_right (add_le_add_left (hcorrLip s (Y s x) (Y t y)) _) _
          linarith only [hnorm, norm_nonneg (Y s x - Y t y)]
        have hregularizer : beta * tau = ((m : ℝ) ^ 60)⁻¹ := by
          rw [mul_comm, htaubeta]
        have hregSmall : beta * tau ≤ 1 := by
          rw [hregularizer]
          exact (inv_le_one₀ (pow_pos hm0 _)).2 (one_le_pow₀ hm1)
        have hfaceBeta (t : ℝ) (ht : t ∈ Set.Icc b c) (x : E) (j : Fin (p + p)) :
            beta * face t x j ≤ (m : ℝ) ^ 3 := by
          by_cases hearly : c ≤ h ^ 2 * (m : ℝ) ^ 6
          · have hbe : beta = ell := if_pos hearly
            rw [hbe]
            calc
              ell * face t x j ≤ ell * (1 / ell) :=
                mul_le_mul_of_nonneg_left (hfaceSpec t x j).2.2 hell.le
              _ = 1 := by field_simp
              _ ≤ _ := one_le_pow₀ hm1
          · have hbe : beta = 1 := if_neg hearly
            have hbt : ((m : ℝ) ^ 6)⁻¹ ≤ t :=
              (hbranch.resolve_left hearly).trans ht.1
            have hm3 : 0 < (m : ℝ) ^ 3 := pow_pos hm0 _
            have hm3inv : 0 < ((m : ℝ) ^ 3)⁻¹ := inv_pos.mpr hm3
            have hts : ((m : ℝ) ^ 3)⁻¹ ≤ Real.sqrt t := by
              apply (Real.le_sqrt hm3inv.le ((inv_pos.mpr (pow_pos hm0 6)).le.trans hbt)).2
              convert hbt using 1
              rw [inv_pow, ← pow_mul]
            rw [hbe, one_mul]
            calc
              face t x j ≤ 1 / Real.sqrt t := hfaceLate t x j ((inv_pos.mpr (pow_pos hm0 6)).trans_le hbt)
              _ ≤ 1 / ((m : ℝ) ^ 3)⁻¹ := one_div_le_one_div_of_le hm3inv hts
              _ = _ := by simp [one_div]
        have hlogBound (t : ℝ) (ht : t ∈ Set.Icc b c) (x : E) (j : Fin (p + p)) :
            |Real.log (beta * (face t x j + tau))| ≤ 60 * L := by
          have hp0 := hfacePos t x j
          have harg0 : 0 < beta * (face t x j + tau) := mul_pos hbeta (add_pos hp0 htau)
          apply abs_le.mpr
          constructor
          · have harg : beta * tau ≤ beta * (face t x j + tau) :=
              mul_le_mul_of_nonneg_left (by linarith only [hp0]) hbeta.le
            have hh' := Real.log_le_log (mul_pos hbeta htau) harg
            rw [hregularizer, Real.log_inv, Real.log_pow] at hh'
            norm_num at hh'
            linarith only [hh', hlogm]
          · have harg : beta * (face t x j + tau) ≤ 2 * (m : ℝ) ^ 3 := by
              rw [mul_add]
              linarith only [hfaceBeta t ht x j, hregSmall, (one_le_pow₀ hm1 : 1 ≤ (m : ℝ) ^ 3)]
            have hh' := Real.log_le_log harg0 harg
            rw [Real.log_mul (by norm_num) (pow_pos hm0 3).ne', Real.log_pow] at hh'
            have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            norm_num at hh' hlog2
            linarith only [hh', hlog2, hlogm, hL]
        have hPhiBound (t : ℝ) (ht : t ∈ Set.Icc b c) (y : E) :
            |Phi (face t y)| ≤ (60 * L) * q t y := by
          have hj (j : Fin (p + p)) : |∫ s in (0 : ℝ)..face t y j, Real.log (beta * (s + tau))| ≤
              (60 * L) * face t y j := by
            have hpos := hfacePos t y j
            have hnorm : ‖∫ s in (0 : ℝ)..face t y j, Real.log (beta * (s + tau))‖ ≤
                (60 * L) * |face t y j - 0| := by
              apply intervalIntegral.norm_integral_le_of_norm_le_const
              intro s hs
              rw [Set.uIoc_of_le hpos.le] at hs
              rw [Real.norm_eq_abs]
              apply abs_le.mpr
              have hspos : 0 < beta * (s + tau) := mul_pos hbeta (by linarith only [hs.1, htau])
              have hlo := Real.log_le_log (mul_pos hbeta htau)
                (mul_le_mul_of_nonneg_left (by linarith only [hs.1]) hbeta.le : beta * tau ≤ beta * (s + tau))
              have hhi := Real.log_le_log hspos
                (mul_le_mul_of_nonneg_left (show s + tau ≤ face t y j + tau by linarith only [hs.2]) hbeta.le)
              rw [hregularizer, Real.log_inv, Real.log_pow] at hlo
              exact ⟨by push_cast at hlo; linarith only [hlo, hlogm],
                hhi.trans (abs_le.mp (hlogBound t ht y j)).2⟩
            simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hpos] using hnorm
          change |∑ j : Fin (p + p), ∫ s in (0 : ℝ)..face t y j, Real.log (beta * (s + tau))| ≤ _
          calc
            _ ≤ ∑ j : Fin (p + p), |∫ s in (0 : ℝ)..face t y j, Real.log (beta * (s + tau))| := by
              simpa only [Real.norm_eq_abs] using norm_sum_le (s := (Finset.univ : Finset (Fin (p + p))))
                (fun j => ∫ s in (0 : ℝ)..face t y j, Real.log (beta * (s + tau)))
            _ ≤ ∑ j : Fin (p + p), (60 * L) * face t y j := Finset.sum_le_sum fun j _ => hj j
            _ = (60 * L) * q t y := by rw [Finset.mul_sum]
        have hYmove (t : ℝ) (ht : t ∈ Set.Icc b c) (x : E) : ‖Y t x - x‖ ≤ B := by
          apply (pi_norm_le_iff_of_nonneg hB.le).2
          intro j
          have heq : Y t x - x = corr t (Y t x) := by
            conv_lhs => rw [hYfixed t ht x]
            abel
          rw [heq]
          change ‖lam * Real.log (beta * (face t (Y t x) j + tau))‖ ≤ _
          rw [Real.norm_eq_abs, abs_mul, hlam']
          calc
            _ ≤ (ell / 1024) * (60 * L) := mul_le_mul_of_nonneg_left (hlogBound t ht (Y t x) j) (by positivity)
            _ ≤ B := by dsimp only [B]; nlinarith only [hB]
        have hYnearTranslation (t : ℝ) (ht : t ∈ Set.Icc b c) (x y : E) :
            ‖(Y t x - Y t y) - (x - y)‖ ≤ (1 / 2) * ‖x - y‖ := by
          have heq : (Y t x - Y t y) - (x - y) = corr t (Y t x) - corr t (Y t y) := by
            conv_lhs => rw [hYfixed t ht x, hYfixed t ht y]
            abel
          have hnear : ‖Y t x - Y t y‖ ≤ 2 * ‖x - y‖ := by
            simpa only [sub_self, norm_zero, add_zero] using hYestimate t t ht ht x y
          rw [heq]
          have hc' := hcorrLip t (Y t x) (Y t y)
          linarith only [hc', hnear, norm_nonneg (x - y)]
        haveI hfaces : Nonempty (Fin (p + p)) := ⟨⟨0, hm_pos⟩⟩
        let shifted (x : E) (s : ℝ) : E := x - s • (fun _ : Fin (p + p) => (1 : ℝ))
        have hshiftCoord (t : ℝ) (ht : t ∈ Set.Icc b c) (x : E) (s₀ s₁ : ℝ)
            (hs : s₀ ≤ s₁) (j : Fin (p + p)) :
            Y t (shifted x s₁) j + (s₁ - s₀) / 2 ≤ Y t (shifted x s₀) j := by
          have hdist : ‖shifted x s₀ - shifted x s₁‖ ≤ s₁ - s₀ := by
            apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr hs)).2
            intro k
            change ‖(x k - s₀ * 1) - (x k - s₁ * 1)‖ ≤ s₁ - s₀
            have heq : (x k - s₀ * 1) - (x k - s₁ * 1) = s₁ - s₀ := by ring
            rw [heq, Real.norm_of_nonneg (sub_nonneg.mpr hs)]
          have hvec := hYnearTranslation t ht (shifted x s₀) (shifted x s₁)
          have hj := (norm_le_pi_norm ((Y t (shifted x s₀) - Y t (shifted x s₁)) -
            (shifted x s₀ - shifted x s₁)) j).trans hvec
          change |(Y t (shifted x s₀) j - Y t (shifted x s₁) j) -
            ((x j - s₀ * 1) - (x j - s₁ * 1))| ≤ (1 / 2) * ‖shifted x s₀ - shifted x s₁‖ at hj
          have hj' := (abs_le.mp hj).1
          linarith only [hj', hdist]
        have hshiftMax (t : ℝ) (ht : t ∈ Set.Icc b c) (x z : E) (s₀ s₁ : ℝ) (hs : s₀ ≤ s₁) :
            (⨆ j : Fin (p + p), Y t (shifted x s₁) j + z j) + (s₁ - s₀) / 2 ≤
              ⨆ j : Fin (p + p), Y t (shifted x s₀) j + z j := by
          apply (le_sub_iff_add_le).mp
          apply ciSup_le
          intro j
          apply (le_sub_iff_add_le).mpr
          have hj := hshiftCoord t ht x s₀ s₁ hs j
          have hsup := le_ciSup (Set.finite_range (fun k : Fin (p + p) => Y t (shifted x s₀) k + z k)).bddAbove j
          linarith only [hj, hsup]
        have hshiftInterval (f : ℝ → ℝ) (hf : Measurable f)
            (hdec : ∀ s₀ s₁ : ℝ, s₀ ≤ s₁ → f s₁ + (s₁ - s₀) / 2 ≤ f s₀)
            (lo hi : ℝ) (hlo : lo ≤ hi) :
            nu (f ⁻¹' Set.Icc lo hi) ≤ ENNReal.ofReal (4 * (hi - lo) / B) := by
          let cut := f ⁻¹' Set.Icc lo hi ∩ Set.Icc 0 B
          change ((ENNReal.ofReal B)⁻¹ • volume.restrict (Set.Icc 0 B)) (f ⁻¹' Set.Icc lo hi) ≤ _
          rw [Measure.smul_apply, Measure.restrict_apply (hf measurableSet_Icc)]
          change (ENNReal.ofReal B)⁻¹ * volume cut ≤ _
          by_cases hcut : cut.Nonempty
          · obtain ⟨s, hs⟩ := hcut
            have hsub : cut ⊆ Set.Icc (s - 2 * (hi - lo)) (s + 2 * (hi - lo)) := by
              intro a ha
              have hfa : f a ∈ Set.Icc lo hi := ha.1
              have hfs : f s ∈ Set.Icc lo hi := hs.1
              by_cases has : a ≤ s
              · have h := hdec a s has
                exact ⟨by linarith only [h, hfa.2, hfs.1], by linarith only [has, hlo]⟩
              · have hsa := le_of_not_ge has
                have h := hdec s a hsa
                exact ⟨by linarith only [hsa, hlo], by linarith only [h, hfs.2, hfa.1]⟩
            have hlen : (s + 2 * (hi - lo)) - (s - 2 * (hi - lo)) = 4 * (hi - lo) := by ring
            calc
              _ ≤ (ENNReal.ofReal B)⁻¹ * volume (Set.Icc (s - 2 * (hi - lo)) (s + 2 * (hi - lo))) :=
                mul_le_mul_left' (measure_mono hsub) _
              _ = _ := by rw [Real.volume_Icc, hlen, ENNReal.ofReal_div_of_pos hB, div_eq_mul_inv, mul_comm]
          · have he : cut = ∅ := Set.not_nonempty_iff_eq_empty.mp hcut
            simp [he]
        have hYcont : Continuous (fun tx : Set.Icc b c × E => Y tx.1.val tx.2) := by
          apply continuous_iff_continuousAt.mpr
          intro tx
          let y := Y tx.1.val tx.2
          have hcarg : Continuous (fun sx : Set.Icc b c × E => (sx.1.val, y)) :=
            (continuous_subtype_val.comp continuous_fst).prodMk continuous_const
          have hbase : Continuous (fun sx : Set.Icc b c × E =>
              2 * (‖sx.2 - tx.2‖ + ‖corr sx.1.val y - corr tx.1.val y‖)) :=
            continuous_const.mul ((continuous_snd.sub continuous_const).norm.add
              (((hcorrCont.comp hcarg).sub continuous_const).norm))
          have hz : Filter.Tendsto (fun sx : Set.Icc b c × E =>
              2 * (‖sx.2 - tx.2‖ + ‖corr sx.1.val y - corr tx.1.val y‖)) (nhds tx) (nhds 0) := by
            simpa only [sub_self, norm_zero, add_zero, mul_zero] using (hbase.continuousAt (x := tx)).tendsto
          have hy0 : Filter.Tendsto (fun sx : Set.Icc b c × E => Y sx.1.val sx.2 - y) (nhds tx) (nhds 0) :=
            squeeze_zero_norm (fun sx => hYestimate sx.1.val tx.1.val sx.1.property tx.1.property sx.2 tx.2) hz
          change Filter.Tendsto (fun sx : Set.Icc b c × E => Y sx.1.val sx.2) (nhds tx) (nhds y)
          simpa only [sub_add_cancel, zero_add] using hy0.add (show Filter.Tendsto (fun _ : Set.Icc b c × E => y)
            (nhds tx) (nhds y) from tendsto_const_nhds)
        have hYslice (t : ℝ) (ht : t ∈ Set.Icc b c) : Continuous (Y t) := by
          let s : Set.Icc b c := ⟨t, ht⟩
          have harg : Continuous (fun x : E => (s, x)) := continuous_const.prodMk continuous_id
          exact hYcont.comp harg
        let maxCoord (x : E) : ℝ := ⨆ j : Fin (p + p), x j
        have hmaxMeas : Measurable maxCoord := Measurable.iSup fun j => measurable_pi_apply j
        have hmaxMono (x y : E) (hxy : ∀ j, x j ≤ y j) : maxCoord x ≤ maxCoord y :=
          ciSup_le fun j => (hxy j).trans (le_ciSup (Set.finite_range y).bddAbove j)
        have hmaxBounds (x y : E) : |maxCoord x - maxCoord y| ≤ ‖x - y‖ := by
          have hle (u v : E) : maxCoord u ≤ maxCoord v + ‖u - v‖ := by
            apply ciSup_le
            intro j
            have hj : |u j - v j| ≤ ‖u - v‖ := norm_le_pi_norm (u - v) j
            have hv := le_ciSup (Set.finite_range v).bddAbove j
            change v j ≤ maxCoord v at hv
            linarith only [hv, (abs_le.mp hj).2]
          apply abs_le.mpr
          have hxy := hle x y
          have hyx := hle y x
          rw [norm_sub_rev y x] at hyx
          exact ⟨by linarith only [hyx], by linarith only [hxy]⟩
        have hlocalize (t : ℝ) (ht : t ∈ Set.Icc b c) (x z : E) (s lo hi : ℝ)
            (hs : s ∈ Set.Icc 0 B) (hy : maxCoord (Y t (shifted x s) + z) ∈ Set.Icc lo hi) :
            maxCoord (x + z) ∈ Set.Icc (lo - 2 * B) (hi + 2 * B) := by
          have hs' : ‖shifted x s - x‖ ≤ B := by
            apply (pi_norm_le_iff_of_nonneg hB.le).2
            intro j
            change ‖x j - s * 1 - x j‖ ≤ B
            have he : x j - s * 1 - x j = -s := by ring
            rw [he, norm_neg, Real.norm_of_nonneg hs.1]
            exact hs.2
          have he : (Y t (shifted x s) + z) - (x + z) =
              (Y t (shifted x s) - shifted x s) + (shifted x s - x) := by abel
          have hnorm : ‖(Y t (shifted x s) + z) - (x + z)‖ ≤ 2 * B := by
            rw [he]
            exact (norm_add_le _ _).trans (by simpa only [two_mul] using add_le_add (hYmove t ht _) hs')
          have hmax := abs_le.mp ((hmaxBounds _ _).trans hnorm)
          exact ⟨by linarith only [hmax.2, hy.1], by linarith only [hmax.1, hy.2]⟩
        have hshortFromCoarse (t : ℝ) (ht : t ∈ Set.Icc b c) (μ : Measure E) [IsProbabilityMeasure μ]
            (z : E) (lo hi D : ℝ) (hlo : lo ≤ hi) (hD : 0 ≤ D)
            (hcoarse : μ.real {x : E | maxCoord (x + z) ∈ Set.Icc (lo - 2 * B) (hi + 2 * B)} ≤ D) :
            (μ.prod nu).real {xs : E × ℝ | maxCoord (Y t (shifted xs.1 xs.2) + z) ∈ Set.Icc lo hi} ≤
              min 1 (4 * (hi - lo) / B) * D := by
          let U := {x : E | maxCoord (x + z) ∈ Set.Icc (lo - 2 * B) (hi + 2 * B)}
          let V := {xs : E × ℝ | maxCoord (Y t (shifted xs.1 xs.2) + z) ∈ Set.Icc lo hi}
          have hU : MeasurableSet U := (hmaxMeas.comp (measurable_id.add measurable_const)) measurableSet_Icc
          have hYarg : Measurable (fun xs : E × ℝ => shifted xs.1 xs.2) :=
            measurable_fst.sub (measurable_snd.smul measurable_const)
          have hVfun : Measurable (fun xs : E × ℝ => maxCoord (Y t (shifted xs.1 xs.2) + z)) :=
            hmaxMeas.comp (((hYslice t ht).measurable.comp hYarg).add measurable_const)
          have hV : MeasurableSet V := hVfun measurableSet_Icc
          let wt := ENNReal.ofReal (min 1 (4 * (hi - lo) / B))
          have hsection (x : E) : nu (Prod.mk x ⁻¹' V) ≤ U.indicator (fun _ => wt) x := by
            let f : ℝ → ℝ := fun s => maxCoord (Y t (shifted x s) + z)
            have hf : Measurable f := hVfun.comp (measurable_const.prodMk measurable_id)
            by_cases hx : x ∈ U
            · rw [Set.indicator_of_mem hx]
              change nu (f ⁻¹' Set.Icc lo hi) ≤ ENNReal.ofReal (min 1 (4 * (hi - lo) / B))
              rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
              refine le_min ?_ (hshiftInterval f hf (hshiftMax t ht x z) lo hi hlo)
              exact (measure_mono (Set.subset_univ _)).trans_eq (by simp)
            · rw [Set.indicator_of_notMem hx]
              change nu (f ⁻¹' Set.Icc lo hi) ≤ 0
              have he : f ⁻¹' Set.Icc lo hi ∩ Set.Icc (0 : ℝ) B = ∅ := by
                apply Set.eq_empty_iff_forall_notMem.mpr
                rintro s ⟨hs, hsB⟩
                exact hx (hlocalize t ht x z s lo hi hsB hs)
              change ((ENNReal.ofReal B)⁻¹ • volume.restrict (Set.Icc 0 B)) (f ⁻¹' Set.Icc lo hi) ≤ _
              rw [Measure.smul_apply, Measure.restrict_apply (hf measurableSet_Icc), he, measure_empty, smul_zero]
          have hμ : μ U ≤ ENNReal.ofReal D := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ U)]
            exact ENNReal.ofReal_le_ofReal hcoarse
          have hm : (μ.prod nu) V ≤ wt * ENNReal.ofReal D := by
            rw [Measure.prod_apply hV]
            calc
              _ ≤ ∫⁻ x, U.indicator (fun _ => wt) x ∂μ := lintegral_mono hsection
              _ = wt * μ U := by rw [lintegral_indicator hU, setLIntegral_const]
              _ ≤ wt * ENNReal.ofReal D := mul_le_mul_left' hμ wt
          have hnon : 0 ≤ min 1 (4 * (hi - lo) / B) := le_min zero_le_one
            (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hlo)) hB.le)
          rw [show wt * ENNReal.ofReal D = ENNReal.ofReal (min 1 (4 * (hi - lo) / B) * D) from
            (ENNReal.ofReal_mul hnon).symm] at hm
          dsimp only [Measure.real]
          simpa only [ENNReal.toReal_ofReal (mul_nonneg hnon hD)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
        have hshort (t : ℝ) (ht : t ∈ Set.Icc b c) (μ : Measure E) [IsProbabilityMeasure μ]
            (hcoarse : ∀ (z : E) (lo hi : ℝ), lo ≤ hi →
              μ.real {x : E | maxCoord (x + z) ∈ Set.Icc lo hi} ≤ 1000 * (hi - lo + 8 * delta) * kappa)
            (z : E) (lo hi : ℝ) (hlo : lo ≤ hi) :
            (μ.prod nu).real {xs : E × ℝ | maxCoord (Y t (shifted xs.1 xs.2) + z) ∈ Set.Icc lo hi} ≤
              52000 * kappa * (hi - lo) := by
          let w := hi - lo
          have hw : 0 ≤ w := sub_nonneg.mpr hlo
          let D : ℝ := 1000 * (w + 12 * B) * kappa
          have hD : 0 ≤ D := mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hw, hB])) hkappa_pos.le
          have hwin : lo - 2 * B ≤ hi + 2 * B := by linarith only [hlo, hB]
          have hco := hcoarse z (lo - 2 * B) (hi + 2 * B) hwin
          have hscale : 1000 * ((hi + 2 * B) - (lo - 2 * B) + 8 * delta) * kappa ≤ D := by
            apply mul_le_mul_of_nonneg_right _ hkappa_pos.le
            change 1000 * ((hi + 2 * B) - (lo - 2 * B) + 8 * delta) ≤ 1000 * ((hi - lo) + 12 * B)
            linarith only [hdB]
          refine (hshortFromCoarse t ht μ z lo hi D hlo hD (hco.trans hscale)).trans ?_
          change min 1 (4 * w / B) * D ≤ 52000 * kappa * w
          by_cases hs : w ≤ B
          · have hD' : D ≤ 13000 * B * kappa := by
              apply mul_le_mul_of_nonneg_right _ hkappa_pos.le
              change 1000 * (w + 12 * B) ≤ 13000 * B
              linarith only [hs]
            calc
              _ ≤ (4 * w / B) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD
              _ ≤ (4 * w / B) * (13000 * B * kappa) :=
                mul_le_mul_of_nonneg_left hD' (div_nonneg (mul_nonneg (by norm_num) hw) hB.le)
              _ = _ := by field_simp; ring
          · have hs' : B ≤ w := le_of_lt (lt_of_not_ge hs)
            calc
              _ ≤ 1 * D := mul_le_mul_of_nonneg_right (min_le_left _ _) hD
              _ = 1000 * (w + 12 * B) * kappa := one_mul _
              _ ≤ 13000 * w * kappa := by
                apply mul_le_mul_of_nonneg_right _ hkappa_pos.le
                linarith only [hs']
              _ ≤ 52000 * kappa * w := by nlinarith only [mul_nonneg hw hkappa_pos.le]
        let traceLoss (t : ℝ) (y : E) := Matrix.trace (Om * (Ip t y - Itau t y))
        have hLossCont : Continuous (fun tx : ℝ × E => traceLoss tx.1 tx.2) := by
          have heq : (fun tx : ℝ × E => traceLoss tx.1 tx.2) = fun tx =>
              ∑ j : Fin (p + p), ((face tx.1 tx.2 j)⁻¹ - (face tx.1 tx.2 j + tau)⁻¹) *
                ∑ k : Fin r, ((H tx.1 tx.2 * R) j k) ^ 2 := by
            funext tx
            exact hLossTrace tx.1 tx.2
          rw [heq]
          apply continuous_finset_sum
          intro j _
          have hleft := ((hfaceCont j).inv₀ (fun tx => (hfacePos tx.1 tx.2 j).ne')).sub
            (((hfaceCont j).add continuous_const).inv₀ (fun tx =>
              (add_pos (hfacePos tx.1 tx.2 j) htau).ne'))
          apply hleft.mul
          apply continuous_finset_sum
          intro k _
          apply Continuous.pow
          change Continuous (fun tx : ℝ × E => ∑ s : Fin (p + p), H tx.1 tx.2 j s * R s k)
          apply continuous_finset_sum
          intro s _
          exact (hHcont j s).mul continuous_const
        have hXmeas (t : ℝ) (J : Finset (Fin n)) : Measurable (fun z : Ω × ℝ => X t J z.1 z.2) := by
          change Measurable (fun z : Ω × ℝ => M t J z.1 - d - z.2 • (fun _ : Fin (p + p) => (1 : ℝ)))
          exact (((hM_meas t J).comp measurable_fst).sub measurable_const).sub (measurable_snd.smul measurable_const)
        let Xradius : ℝ := 2 * ((n : ℝ) * delta) + ‖d‖ + B * ‖(fun _ : Fin (p + p) => (1 : ℝ))‖
        have hXbound (J : Finset (Fin n)) : ∀ᵐ z : Ω × ℝ ∂(P.prod nu),
            ∀ t ∈ Set.Icc b c, ‖X t J z.1 z.2‖ ≤ Xradius := by
          have heta : ∀ᵐ w ∂P, ∀ i : Fin n, ‖eta i w‖ ≤ delta := by
            exact Filter.eventually_all.mpr hEtaBound
          have hs : ∀ᵐ s ∂nu, s ∈ Set.Icc 0 B :=
            Measure.ae_smul_measure (ae_restrict_mem (μ := volume) measurableSet_Icc) _
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae heta,
            Measure.quasiMeasurePreserving_snd.ae hs] with z hz hzs t ht
          have hsum : ‖∑ i ∈ J, eta i z.1‖ ≤ (n : ℝ) * delta := by
            calc
              _ ≤ ∑ i ∈ J, ‖eta i z.1‖ := norm_sum_le J _
              _ ≤ ∑ _i ∈ J, delta := Finset.sum_le_sum fun i _ => hz i
              _ = (J.card : ℝ) * delta := by simp
              _ ≤ _ := mul_le_mul_of_nonneg_right (by
                have hcJ : J.card ≤ n := by simpa using J.card_le_univ
                exact_mod_cast hcJ) hdelta
          have ht0 : 0 ≤ t := hb.trans ht.1
          have ht1 : t ≤ (1 : ℝ) / 2 := ht.2.trans hc
          have hscale0 : 0 ≤ 1 + t := add_nonneg (by norm_num) ht0
          have hscale2 : 1 + t ≤ 2 := by linarith only [ht1]
          have hMnorm : ‖M t J z.1‖ ≤ 2 * ((n : ℝ) * delta) := by
            change ‖(1 + t) • (∑ i ∈ J, eta i z.1)‖ ≤ _
            rw [norm_smul, Real.norm_of_nonneg hscale0]
            exact mul_le_mul hscale2 hsum (norm_nonneg _) (by norm_num)
          have hshift : ‖z.2 • (fun _ : Fin (p + p) => (1 : ℝ))‖ ≤
              B * ‖(fun _ : Fin (p + p) => (1 : ℝ))‖ := by
            rw [norm_smul, Real.norm_of_nonneg hzs.1]
            exact mul_le_mul_of_nonneg_right hzs.2 (norm_nonneg _)
          change ‖M t J z.1 - d - z.2 • (fun _ : Fin (p + p) => (1 : ℝ))‖ ≤ Xradius
          exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add_left hMnorm _)) hshift)
        let segment := Set.Icc b c
        let fLoss (tx : segment × E) : ℝ := traceLoss tx.1.val (Y tx.1.val tx.2)
        have hfLoss : Continuous fLoss := by
          have harg : Continuous (fun tx : segment × E => (tx.1.val, Y tx.1.val tx.2)) :=
            (continuous_subtype_val.comp continuous_fst).prodMk hYcont
          change Continuous ((fun tx : ℝ × E => traceLoss tx.1 tx.2) ∘
            (fun tx : segment × E => (tx.1.val, Y tx.1.val tx.2)))
          exact hLossCont.comp harg
        haveI : CompactSpace segment := isCompact_iff_compactSpace.mp isCompact_Icc
        have hcompact : IsCompact ((Set.univ : Set segment) ×ˢ Metric.closedBall (0 : E) Xradius) :=
          isCompact_univ.prod (ProperSpace.isCompact_closedBall (0 : E) Xradius)
        obtain ⟨lossBound, hlossBound⟩ := hcompact.exists_bound_of_continuousOn (f := fLoss) hfLoss.continuousOn
        have hLossAE (t : segment) (J : Finset (Fin n)) : ∀ᵐ z : Ω × ℝ ∂(P.prod nu),
            ‖traceLoss t.val (Y t.val (X t.val J z.1 z.2))‖ ≤ lossBound := by
          filter_upwards [hXbound J] with z hz
          exact hlossBound (t, X t.val J z.1 z.2) ⟨Set.mem_univ _,
            Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz t.val t.property)⟩
        have hetc : ContinuousOn et (Set.Icc b c) := by
          apply continuousOn_iff_continuous_restrict.mpr
          change Continuous (fun t : segment => ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
            maskWeight t.val J * (∫ z : Ω × ℝ, fLoss (t, X t.val J z.1 z.2) ∂(P.prod nu)))
          have hrhoC : Continuous (fun t : segment => rho t.val) := by
            change Continuous (fun t : segment => (1 - t.val) / (1 + t.val) ^ (2 : ℕ))
            exact (continuous_const.sub continuous_subtype_val).div
              ((continuous_const.add continuous_subtype_val).pow _) (fun t => by
                have ht0 : 0 ≤ t.val := hb.trans t.property.1
                exact pow_ne_zero _ (by linarith only [ht0]))
          apply continuous_finset_sum
          intro J _
          have hw : Continuous (fun t : segment => maskWeight t.val J) := by
            change Continuous (fun t : segment => ∏ i : Fin n, if i ∈ J then rho t.val else 1 - rho t.val)
            apply continuous_finset_prod
            intro i _
            by_cases hi : i ∈ J
            · simpa only [hi, if_true] using hrhoC
            · simpa only [hi, if_false] using continuous_const.sub hrhoC
          refine hw.mul (continuous_of_dominated (bound := fun _ => lossBound) ?_ ?_ (integrable_const _) ?_)
          · intro t
            exact (hfLoss.measurable.comp (measurable_const.prodMk (hXmeas t.val J))).aestronglyMeasurable
          · exact fun t => hLossAE t J
          · filter_upwards [] with z
            have hcX : Continuous (fun t : segment => X t.val J z.1 z.2) := by
              change Continuous (fun t : segment => (1 + t.val) • (∑ i ∈ J, eta i z.1) - d -
                z.2 • (fun _ : Fin (p + p) => (1 : ℝ)))
              exact (((continuous_const.add continuous_subtype_val).smul continuous_const).sub
                continuous_const).sub continuous_const
            exact hfLoss.comp (continuous_id.prodMk hcX)
        let Full := (Amask × Amask) × ℝ
        let obs (t : ℝ) (a : Full) : E := Y t (VX t a).2
        have hobs (t : ℝ) (ht : t ∈ Set.Icc b c) : Measurable (obs t) :=
          (hYslice t ht).measurable.comp (measurable_snd.comp (hVXMeas t))
        have hFullShort (t : ℝ) (ht : t ∈ Set.Icc b c) (z : E) (lo hi : ℝ) (hlo : lo ≤ hi) :
            (Measure.map (obs t) (fullLaw t)).real {y | maxCoord (y + z) ∈ Set.Icc lo hi} ≤
              52000 * kappa * (hi - lo) := by
          letI : IsProbabilityMeasure (muA t) := hmuA t ht
          let μ := (muA t).prod (muA t)
          let g : Amask × Amask → E := fun aa => Mtot t aa - d
          have hg : Measurable g := (htotMeas t).sub measurable_const
          let μg := Measure.map g μ
          letI : IsProbabilityMeasure μg := Measure.isProbabilityMeasure_map hg.aemeasurable
          have hcs (z' : E) (lo' hi' : ℝ) (hlo' : lo' ≤ hi') :
              μg.real {x : E | maxCoord (x + z') ∈ Set.Icc lo' hi'} ≤
                1000 * (hi' - lo' + 8 * delta) * kappa := by
            let D := {x : E | maxCoord (x + z') ∈ Set.Icc lo' hi'}
            have hD : MeasurableSet D := (hmaxMeas.comp (measurable_id.add measurable_const)) measurableSet_Icc
            change (Measure.map g μ D).toReal ≤ _
            rw [Measure.map_apply hg hD]
            have hs : g ⁻¹' D = {aa : Amask × Amask | maxCoord (Mtot t aa + (z' - d)) ∈ Set.Icc lo' hi'} := by
              ext aa
              change maxCoord (Mtot t aa - d + z') ∈ Set.Icc lo' hi' ↔ maxCoord (Mtot t aa + (z' - d)) ∈ Set.Icc lo' hi'
              rw [show Mtot t aa - d + z' = Mtot t aa + (z' - d) by abel]
            rw [hs]
            exact htotShell t ht (z' - d) lo' hi' hlo'
          have hs := hshort t ht μg hcs z lo hi hlo
          let V : Set (E × ℝ) := {xs | maxCoord (Y t (shifted xs.1 xs.2) + z) ∈ Set.Icc lo hi}
          have hh : Measurable (fun xs : E × ℝ => Y t (shifted xs.1 xs.2)) :=
            (hYslice t ht).measurable.comp (measurable_fst.sub (measurable_snd.smul measurable_const))
          have hV : MeasurableSet V := (hmaxMeas.comp (hh.add measurable_const)) measurableSet_Icc
          have hpmap : μg.prod nu = Measure.map (Prod.map g (id : ℝ → ℝ)) (fullLaw t) := by
            simpa only [Measure.map_id] using Measure.map_prod_map μ nu hg (measurable_id : Measurable (id : ℝ → ℝ))
          change (μg.prod nu V).toReal ≤ _ at hs
          have hg' : Measurable (Prod.map g (id : ℝ → ℝ)) := (hg.comp measurable_fst).prodMk measurable_snd
          rw [hpmap, Measure.map_apply hg' hV] at hs
          have hd : MeasurableSet {y : E | maxCoord (y + z) ∈ Set.Icc lo hi} :=
            (hmaxMeas.comp (measurable_id.add measurable_const)) measurableSet_Icc
          change (Measure.map (obs t) (fullLaw t) _).toReal ≤ _
          rw [Measure.map_apply (hobs t ht) hd]
          exact hs
        have hetb : (∫ t in b..c, et t) ≤ Creg * C0 * kappa := by
          let loss := traceLoss
          let displaced (t : ℝ) (J : Finset (Fin n)) (z : Ω × ℝ) : E := Y t (X t J z.1 z.2)
          let component (t : ℝ) (J : Finset (Fin n)) : Measure E := Measure.map (displaced t J) (P.prod nu)
          let subsets := (Finset.univ : Finset (Fin n)).powerset
          let law (t : ℝ) : Measure E := ∑ J ∈ subsets, ENNReal.ofReal (maskWeight t J) • component t J
          have hdisplaced (t : ℝ) (ht : t ∈ Set.Icc b c) (J : Finset (Fin n)) :
              Measurable (displaced t J) ∧ Integrable (loss t) (component t J) := by
            have hm : Measurable (displaced t J) := (hYslice t ht).measurable.comp (hXmeas t J)
            refine ⟨hm, ?_⟩
            have hlc : Continuous (loss t) := by
              change Continuous ((fun tx : ℝ × E => traceLoss tx.1 tx.2) ∘ (fun x : E => (t, x)))
              exact hLossCont.comp (continuous_const.prodMk continuous_id)
            haveI : IsProbabilityMeasure (component t J) := Measure.isProbabilityMeasure_map hm.aemeasurable
            apply Integrable.of_bound hlc.measurable.aestronglyMeasurable lossBound
            change ∀ᵐ y ∂Measure.map (displaced t J) (P.prod nu), ‖loss t y‖ ≤ lossBound
            apply (ae_map_iff hm.aemeasurable (measurableSet_le hlc.norm.measurable measurable_const)).2
            exact hLossAE ⟨t, ht⟩ J
          have hlawFull (t : ℝ) (ht : t ∈ Set.Icc b c) : law t =
              Measure.map (fun as_ : (Amask × Amask) × ℝ => Y t ((VX t as_).2)) (fullLaw t) := by
            let f : E × E → E := fun vx => Y t vx.2
            have hf : Measurable f := (hYslice t ht).measurable.comp measurable_snd
            change law t = Measure.map (f ∘ VX t) (fullLaw t)
            rw [← Measure.map_map hf (hVXMeas t), hvxMix t ht, ← Measure.sum_fintype,
              Measure.map_sum hf.aemeasurable, Measure.sum_fintype]
            ext D hD
            rw [Measure.finset_sum_apply, Measure.finset_sum_apply]
            have hatom (q : Fin n → Bool) : (maskLaw t) {q} = ENNReal.ofReal (maskWeight t (subset q)) := by
              letI : IsProbabilityMeasure (bern t) := hbern t ht
              letI : IsProbabilityMeasure (maskLaw t) := by dsimp only [maskLaw]; infer_instance
              rw [← hmaskAtom t ht q]
              exact (ENNReal.ofReal_toReal (measure_ne_top (maskLaw t) {q})).symm
            have hcmp (q : Fin n → Bool) :
                Measure.map f ((maskLaw t) {q} • Measure.map (VXJ t (subset q)) (P.prod nu)) =
                ENNReal.ofReal (maskWeight t (subset q)) • component t (subset q) := by
              rw [Measure.map_smul, Measure.map_map hf (hVXJMeas t (subset q)), hatom q]
              rfl
            simp only [hcmp, Measure.smul_apply, smul_eq_mul]
            let g : Finset (Fin n) → ℝ := fun J => maskWeight t J * (component t J).real D
            have hg (J : Finset (Fin n)) : 0 ≤ g J :=
              mul_nonneg (hmaskWeight t ht J) ENNReal.toReal_nonneg
            have hterm (J : Finset (Fin n)) :
                ENNReal.ofReal (g J) = ENNReal.ofReal (maskWeight t J) * component t J D := by
              haveI : IsProbabilityMeasure (component t J) :=
                Measure.isProbabilityMeasure_map (hdisplaced t ht J).1.aemeasurable
              change ENNReal.ofReal (maskWeight t J * (component t J D).toReal) = _
              rw [ENNReal.ofReal_mul (hmaskWeight t ht J), ENNReal.ofReal_toReal (measure_ne_top (component t J) D)]
            simp only [← hterm]
            rw [← ENNReal.ofReal_sum_of_nonneg (fun J _ => hg J),
              ← ENNReal.ofReal_sum_of_nonneg (fun q _ => hg (subset q))]
            exact congrArg ENNReal.ofReal (hsubset_sum g).symm
          have hlaw_prob (t : ℝ) (ht : t ∈ Set.Icc b c) : IsProbabilityMeasure (law t) := by
            constructor
            change (∑ J ∈ subsets, ENNReal.ofReal (maskWeight t J) • component t J) Set.univ = 1
            rw [Measure.finset_sum_apply]
            have hcomponent (J : Finset (Fin n)) : component t J Set.univ = 1 := by
              change Measure.map (displaced t J) (P.prod nu) Set.univ = 1
              rw [Measure.map_apply (hdisplaced t ht J).1 MeasurableSet.univ]
              simp
            simp only [Measure.smul_apply, hcomponent, smul_eq_mul, mul_one]
            rw [← ENNReal.ofReal_sum_of_nonneg (fun J _ => hmaskWeight t ht J)]
            change ENNReal.ofReal (∑ J ∈ (Finset.univ : Finset (Fin n)).powerset, maskWeight t J) = 1
            simp only [hweightSum, ENNReal.ofReal_one]
          have hlaw_max (t : ℝ) (ht : t ∈ Set.Icc b c) (z : E) (lo hi : ℝ) (hlo : lo ≤ hi) :
              (law t).real {y : E | maxCoord (y + z) ∈ Set.Icc lo hi} ≤ 52000 * kappa * (hi - lo) := by
            rw [hlawFull t ht]
            exact hFullShort t ht z lo hi hlo
          have hlaw_marginal (t : ℝ) (ht : t ∈ Set.Icc b c) (j : Fin (p + p)) (lo hi : ℝ)
              (hlo : lo ≤ hi) : (law t).real {y : E | y j ∈ Set.Icc lo hi} ≤ C0 * kappa * (hi - lo) := by
            let D := {y : E | y j ∈ Set.Icc lo hi}
            let Dn (N : ℕ) : Set E := {y | y ∈ D ∧ ∀ k : Fin (p + p), k ≠ j → y k - (N : ℝ) ≤ hi}
            have hmono : Monotone Dn := by
              intro N M hNM y hy
              refine ⟨hy.1, fun k hk => ?_⟩
              have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
              exact (sub_le_sub_left hNM' (y k)).trans (hy.2 k hk)
            have hUnion : (⋃ N : ℕ, Dn N) = D := by
              ext y
              constructor
              · intro hy
                obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hy
                exact hN.1
              · intro hy
                obtain ⟨N, hN⟩ := exists_nat_ge (maxCoord y - hi)
                apply Set.mem_iUnion.mpr
                refine ⟨N, hy, fun k _ => ?_⟩
                have hk := le_ciSup (Set.finite_range y).bddAbove k
                change y k ≤ maxCoord y at hk
                linarith only [hN, hk]
            let bound := 52000 * kappa * (hi - lo)
            have hbound : 0 ≤ bound := mul_nonneg (mul_nonneg (by norm_num) hkappa_pos.le) (sub_nonneg.mpr hlo)
            haveI : IsProbabilityMeasure (law t) := hlaw_prob t ht
            have hDn (N : ℕ) : (law t) (Dn N) ≤ ENNReal.ofReal bound := by
              let z : E := fun k => if k = j then 0 else -(N : ℝ)
              let S := {y : E | maxCoord (y + z) ∈ Set.Icc lo hi}
              have hs : Dn N ⊆ S := by
                intro y hy
                have hj : y j ∈ Set.Icc lo hi := hy.1
                have hzj : z j = 0 := if_pos rfl
                change maxCoord (y + z) ∈ Set.Icc lo hi
                constructor
                · have hl := le_ciSup (Set.finite_range (y + z)).bddAbove j
                  change y j + z j ≤ maxCoord (y + z) at hl
                  rw [hzj, add_zero] at hl
                  exact hj.1.trans hl
                · apply ciSup_le
                  intro k
                  change y k + z k ≤ hi
                  by_cases hk : k = j
                  · subst k
                    rw [hzj, add_zero]
                    exact hj.2
                  · change y k + (if k = j then 0 else -(N : ℝ)) ≤ hi
                    rw [if_neg hk, ← sub_eq_add_neg]
                    exact hy.2 k hk
              refine (measure_mono hs).trans ?_
              rw [← ENNReal.ofReal_toReal (measure_ne_top (law t) S)]
              exact ENNReal.ofReal_le_ofReal (hlaw_max t ht z lo hi hlo)
            have hD : (law t) D ≤ ENNReal.ofReal bound := by
              rw [← hUnion, hmono.measure_iUnion]
              exact iSup_le hDn
            have hr : (law t).real D ≤ bound :=
              (ENNReal.toReal_mono ENNReal.ofReal_ne_top hD).trans_eq (ENNReal.toReal_ofReal hbound)
            refine hr.trans ?_
            change 52000 * kappa * (hi - lo) ≤ 1000000000000 * kappa * (hi - lo)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hkappa_pos.le) (sub_nonneg.mpr hlo)
          have hlaw_integral (t : ℝ) (ht : t ∈ Set.Icc b c) : (∫ y, loss t y ∂(law t)) = et t := by
            have hint (J : Finset (Fin n)) : Integrable (loss t)
                (ENNReal.ofReal (maskWeight t J) • component t J) :=
              (hdisplaced t ht J).2.smul_measure ENNReal.ofReal_ne_top
            change (∫ y, loss t y ∂(∑ J ∈ subsets, ENNReal.ofReal (maskWeight t J) • component t J)) = et t
            rw [integral_finset_sum_measure (fun J _ => hint J)]
            change _ = ∑ J ∈ subsets, maskWeight t J * (∫ z : Ω × ℝ, loss t (displaced t J z) ∂(P.prod nu))
            apply Finset.sum_congr rfl
            intro J _
            rw [integral_smul_measure, ENNReal.toReal_ofReal (hmaskWeight t ht J)]
            congr 1
            exact integral_map (hdisplaced t ht J).1.aemeasurable (hdisplaced t ht J).2.aestronglyMeasurable
          let Treg (t : ℝ) : EuclideanSpace ℝ (Fin r) →L[ℝ] E :=
            Real.sqrt t • (R.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toLinearMap).toContinuousLinearMap
          let Ureg (t : ℝ) (x : E) : ℝ := -(∫ g, F (x + Treg t g) ∂gammaE)
          have hUreg : Ureg = UE := by
            funext t x
            have hs : Real.sqrt (max t 0) = Real.sqrt t := by
              by_cases ht : 0 ≤ t
              · rw [max_eq_left ht]
              · rw [max_eq_right (le_of_not_ge ht), Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ht), Real.sqrt_zero]
            change -(∫ g, F (x + Treg t g) ∂gammaE) = -(∫ g, F (x + TE t g) ∂gammaE)
            congr 1
            apply integral_congr_ae
            filter_upwards [] with g
            change F (x + Real.sqrt t • R.mulVec ((WithLp.linearEquiv 2 ℝ (Fin r → ℝ)) g)) =
              F (x + (Real.sqrt (max t 0) • R).mulVec ((WithLp.linearEquiv 2 ℝ (Fin r → ℝ)) g))
            rw [hs, Matrix.smul_mulVec]
          let pr (t : ℝ) (x : E) : E := fun j => fderiv ℝ (Ureg t) x (e j)
          let Hr (t : ℝ) (x : E) : Mat := fun j k => iteratedFDeriv ℝ 2 (Ureg t) x ![e j, e k]
          let Pr (t : ℝ) (x : E) : Mat := Matrix.diagonal (pr t x)
          let lr (t : ℝ) : ℝ := ∫ y, Matrix.trace (Om *
            (Hr t y * (Pr t y)⁻¹ * Hr t y - Hr t y * (Pr t y + tau • (1 : Mat))⁻¹ * Hr t y)) ∂(law t)
          have hraw := hreg (p + p) r R hrows ell tau kappa C0 b c hell htau hkappa_pos hb hbc' hc
            law hlaw_prob hlaw_marginal
          change Measurable (fun t : Set.Icc b c => lr t) →
            0 ≤ (∫ t in b..c, lr t) ∧ (∫ t in b..c, lr t) ≤
              Creg * C0 * (m : ℝ) * kappa * Real.sqrt tau * c ^ (1 / 4 : ℝ) at hraw
          have hlr (t : ℝ) (ht : t ∈ Set.Icc b c) : lr t = et t := by
            rw [← hlaw_integral t ht]
            dsimp only [lr, Hr, Pr, pr, loss, Ip, Itau, H, Pdiag, face]
            rw [hUreg]
          have hlrmeas : Measurable (fun t : Set.Icc b c => lr t) := by
            have heq : (fun t : Set.Icc b c => lr t) = (fun t : Set.Icc b c => et t) :=
              funext (fun t => hlr t t.property)
            rw [heq]
            exact hetc.restrict.measurable
          have hlrint : (∫ t in b..c, lr t) = ∫ t in b..c, et t := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [Set.uIcc_of_le hbc] at ht
            exact hlr t ht
          have hraw' := (hraw hlrmeas).2
          rw [hlrint] at hraw'
          have hnon : 0 ≤ Creg * C0 * kappa := mul_nonneg (mul_nonneg hCreg.le hC0.le) hkappa_pos.le
          have hmultipliers (a x y u v : ℝ) : a * x * y * u * v = (a * y) * (x * u * v) := by ring
          rw [hmultipliers (Creg * C0)] at hraw'
          exact hraw'.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hfac hnon)
        have hdrb : ∀ t ∈ Set.Ioo b c, |drift t| ≤ Cdrift * C0 * kappa * L * singular t := by
          intro t ht
          have ht' : t ∈ Set.Icc b c := ⟨ht.1.le, ht.2.le⟩
          letI : IsProbabilityMeasure (muA t) := hmuA t ht'
          letI : IsProbabilityMeasure (bern t) := hbern t ht'
          letI : IsProbabilityMeasure (maskLaw t) := by dsimp only [maskLaw]; infer_instance
          letI : IsProbabilityMeasure (fullLaw t) := by dsimp only [fullLaw]; infer_instance
          let eta' (i : Fin n) (a : Full) : E := (tuple a.1).1 i
          let mask' (i : Fin n) (a : Full) : Bool := (tuple a.1).2 i
          have htup : Measurable (fun a : Full => tuple a.1) := htupleMeas.comp measurable_fst
          have hem (i : Fin n) : Measurable (eta' i) := (measurable_pi_apply i).comp (measurable_fst.comp htup)
          have hmm (i : Fin n) : Measurable (mask' i) := (measurable_pi_apply i).comp (measurable_snd.comp htup)
          have hjoint : Measure.map (fun a : Full => ((fun i => eta' i a), (fun i => mask' i a))) (fullLaw t) =
              (Measure.map etaTuple P).prod (maskLaw t) := by
            change Measure.map (tuple ∘ (Prod.fst : Full → Amask × Amask)) (fullLaw t) = _
            rw [← Measure.map_map htupleMeas measurable_fst]
            have hp : Measure.map (Prod.fst : Full → Amask × Amask) (fullLaw t) = (muA t).prod (muA t) := by
              change Measure.map Prod.fst (((muA t).prod (muA t)).prod nu) = _
              rw [Measure.map_fst_prod, show nu Set.univ = 1 from measure_univ, one_smul]
            rw [hp, htupleLaw t ht']
          have hetaT : Measure.map (fun a : Full => fun i => eta' i a) (fullLaw t) = Measure.map etaTuple P := by
            change Measure.map (Prod.fst ∘ (fun a : Full => tuple a.1)) (fullLaw t) = _
            rw [← Measure.map_map measurable_fst htup, hjoint, Measure.map_fst_prod,
              show (maskLaw t) Set.univ = 1 from measure_univ, one_smul]
          have hmaskT : Measure.map (fun a : Full => fun i => mask' i a) (fullLaw t) = maskLaw t := by
            change Measure.map (Prod.snd ∘ (fun a : Full => tuple a.1)) (fullLaw t) = _
            rw [← Measure.map_map measurable_snd htup, hjoint, Measure.map_snd_prod,
              Measure.map_apply hetaTupleMeas MeasurableSet.univ, Set.preimage_univ, measure_univ, one_smul]
          have heta_i (i : Fin n) : Measure.map (eta' i) (fullLaw t) = Measure.map (eta i) P := by
            change Measure.map ((Function.eval i) ∘ (fun a : Full => fun j => eta' j a)) (fullLaw t) = _
            rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_lambda _ hem), hetaT,
              Measure.map_map (measurable_pi_apply i) hetaTupleMeas]
            rfl
          have hmask_i (i : Fin n) : Measure.map (mask' i) (fullLaw t) = bern t := by
            change Measure.map ((Function.eval i) ∘ (fun a : Full => fun j => mask' j a)) (fullLaw t) = _
            rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_lambda _ hmm), hmaskT]
            exact (measurePreserving_eval (fun _ : Fin n => bern t) i).map_eq
          have hei : iIndepFun eta' (fullLaw t) := by
            apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hem i).aemeasurable)).2
            simp only [heta_i, hetaT]
            exact (iIndepFun_iff_map_fun_eq_pi_map (fun i => (heta_meas i).aemeasurable)).1 hEtaIndep
          have hmi : iIndepFun mask' (fullLaw t) := by
            apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmm i).aemeasurable)).2
            simp only [hmask_i, hmaskT, maskLaw]
          have hti : IndepFun (fun a : Full => fun i => eta' i a) (fun a : Full => fun i => mask' i a) (fullLaw t) := by
            apply (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_lambda _ hem).aemeasurable
              (measurable_pi_lambda _ hmm).aemeasurable).2
            rw [hjoint, hetaT, hmaskT]
          have hcenter' (i : Fin n) : (∫ a : Full, eta' i a ∂(fullLaw t)) = 0 := by
            have hm₀ : Measurable (fun y : E => y) := measurable_id
            calc
              _ = ∫ y : E, y ∂Measure.map (eta' i) (fullLaw t) :=
                (integral_map (hem i).aemeasurable hm₀.aestronglyMeasurable).symm
              _ = ∫ y : E, y ∂Measure.map (eta i) P := by rw [heta_i i]
              _ = 0 := (integral_map (heta_meas i).aemeasurable hm₀.aestronglyMeasurable).trans (hEtaCenter i)
          have hbnd' (i : Fin n) : ∀ᵐ a : Full ∂fullLaw t, ‖eta' i a‖ ≤ delta := by
            have hD : MeasurableSet {y : E | ‖y‖ ≤ delta} := measurableSet_le continuous_norm.measurable measurable_const
            apply (ae_map_iff (hem i).aemeasurable hD).1
            rw [heta_i i]
            exact (ae_map_iff (heta_meas i).aemeasurable hD).2 (hEtaBound i)
          have hsecond' (j k : Fin (p + p)) :
              (∑ i : Fin n, ∫ a : Full, eta' i a j * eta' i a k ∂(fullLaw t)) = (R * R.transpose) j k := by
            have hme : Measurable (fun x : E => x j * x k) := (measurable_pi_apply j).mul (measurable_pi_apply k)
            rw [← hEtaSecond j k]
            apply Finset.sum_congr rfl
            intro i _
            exact (integral_map (hem i).aemeasurable hme.aestronglyMeasurable).symm.trans
              ((congrArg (fun μ : Measure E => ∫ x, x j * x k ∂μ) (heta_i i)).trans
                (integral_map (heta_meas i).aemeasurable hme.aestronglyMeasurable))
          have hret' (i : Fin n) : (fullLaw t).real {a : Full | mask' i a = true} = rho t := by
            have hw : (Measure.map (mask' i) (fullLaw t)) {true} = (fullLaw t) {a : Full | mask' i a = true} :=
              Measure.map_apply (hmm i) (measurableSet_singleton true)
            change ((fullLaw t) {a : Full | mask' i a = true}).toReal = _
            rw [← hw, hmask_i i]
            change (ENNReal.ofReal (rho t) * Measure.dirac true {true} +
              ENNReal.ofReal (1 - rho t) * Measure.dirac false {true}).toReal = _
            simp only [Measure.dirac_apply_of_mem (Set.mem_singleton _),
              show Measure.dirac false ({true} : Set Bool) = 0 from by simp, mul_one, mul_zero, add_zero,
              ENNReal.toReal_ofReal (hrho t ht').1]
          let Fs (l : Fin 2) : MeasurableSpace Full :=
            ⨆ i : {i : Fin n // i ∈ groups l},
              MeasurableSpace.comap (fun a : Full => (eta' i.val a, mask' i.val a)) inferInstance
          let side (l : Fin 2) (a : Full) : Amask := if l = 0 then a.1.1 else a.1.2
          let other (l : Fin 2) : Fin 2 := if l = 0 then 1 else 0
          have hsides (l : Fin 2) (i : Fin n) (hi : i ∈ groups l) (a : Full) :
              (eta' i a, mask' i a) = side l a i := by
            fin_cases l
            · have hi' : i ∈ I := hgroups0 ▸ hi
              change ((splice a.1 i).1, (splice a.1 i).2) = a.1.1 i
              simp only [splice, if_pos hi', side, if_pos rfl]
            · have hi' : i ∉ I := Finset.mem_compl.mp (hgroups1 ▸ hi)
              change ((splice a.1 i).1, (splice a.1 i).2) = a.1.2 i
              simp only [splice, if_neg hi']
          have hSub (l : Fin 2) : Fs l ≤ MeasurableSpace.comap (side l) inferInstance := by
            apply iSup_le
            intro i
            apply measurable_iff_comap_le.mp
            have hfun : (fun a : Full => (eta' i.val a, mask' i.val a)) =
                (fun x : Amask => x i.val) ∘ side l := funext (hsides l i.val i.property)
            rw [hfun]
            exact (measurable_pi_apply i.val).comp (measurable_iff_comap_le.mpr le_rfl)
          let frozen (l : Fin 2) (a : Full) := Mpart t l (side l a)
          have hfrozen (l : Fin 2) : @Measurable Full E (Fs l) inferInstance (frozen l) := by
            have hpair (i : Fin n) (hi : i ∈ groups l) :
                @Measurable Full (E × Bool) (Fs l) inferInstance (fun a => (eta' i a, mask' i a)) :=
              measurable_iff_comap_le.mpr (le_iSup (fun j : {i : Fin n // i ∈ groups l} =>
                MeasurableSpace.comap (fun a : Full => (eta' j.val a, mask' j.val a)) inferInstance) ⟨i,hi⟩)
            have heq : frozen l = fun a => (1 + t) • (∑ i ∈ groups l, if mask' i a = true then eta' i a else 0) := by
              funext a
              apply congrArg (fun v : E => (1 + t) • v)
              apply Finset.sum_congr rfl
              intro i hi
              rw [← hsides l i hi a]
            rw [heq]
            apply measurable_const.smul
            apply Finset.measurable_sum
            intro i hi
            have hm : @Measurable Full Bool (Fs l) inferInstance (mask' i) := measurable_snd.comp (hpair i hi)
            exact Measurable.ite (hm (measurableSet_singleton true)) (measurable_fst.comp (hpair i hi)) measurable_const
          let make (l : Fin 2) (vx : E × (Amask × ℝ)) : E :=
            Y t (shifted (vx.1 + Mpart t (other l) vx.2.1 - d) vx.2.2)
          have hmake (l : Fin 2) : Measurable (make l) := by
            have hp : Measurable (fun vx : E × (Amask × ℝ) => Mpart t (other l) vx.2.1) :=
              (hpartMeas t (other l)).comp (measurable_fst.comp measurable_snd)
            exact (hYslice t ht').measurable.comp (((measurable_fst.add hp).sub measurable_const).sub
              ((measurable_snd.comp measurable_snd).smul measurable_const))
          let Kbase (l : Fin 2) : Kernel E E :=
            (Kernel.id ×ₖ Kernel.const E ((muA t).prod nu)).map (make l)
          haveI hKb (l : Fin 2) : IsMarkovKernel (Kbase l) := Kernel.IsMarkovKernel.map _ (hmake l)
          let K' (l : Fin 2) : @Kernel Full E (Fs l) inferInstance := (Kbase l).comap (frozen l) (hfrozen l)
          have hKm (l : Fin 2) : @IsMarkovKernel Full E (Fs l) inferInstance (K' l) :=
            Kernel.IsMarkovKernel.comap _ (hfrozen l)
          have hKform (l : Fin 2) (a : Full) : K' l a =
              Measure.map (fun u : Amask × ℝ => make l (frozen l a, u)) ((muA t).prod nu) := by
            change ((Kbase l).comap (frozen l) (hfrozen l)) a = _
            rw [Kernel.comap_apply]
            change ((Kernel.id ×ₖ Kernel.const E ((muA t).prod nu)).map (make l)) (frozen l a) = _
            rw [Kernel.map_apply _ (hmake l), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
            ext D hD
            rw [Measure.map_apply (hmake l) hD, Measure.prod_apply (hmake l hD)]
            have hg : Measurable (fun u : Amask × ℝ => make l (frozen l a, u)) :=
              (hmake l).comp (measurable_const.prodMk measurable_id)
            rw [Measure.map_apply hg hD, lintegral_dirac]
            rfl
          let ordered (l : Fin 2) (a : Full) : Amask × (Amask × ℝ) :=
            (side l a, (side (other l) a, a.2))
          have hord (l : Fin 2) : MeasurePreserving (ordered l) (fullLaw t) ((muA t).prod ((muA t).prod nu)) := by
            have hAssoc := measurePreserving_prodAssoc (muA t) (muA t) nu
            fin_cases l
            · exact hAssoc
            · have hSwap : MeasurePreserving (Prod.swap : Amask × Amask → Amask × Amask)
                  ((muA t).prod (muA t)) ((muA t).prod (muA t)) :=
                ⟨measurable_snd.prodMk measurable_fst, Measure.prod_swap⟩
              have hId : MeasurePreserving (id : ℝ → ℝ) nu nu := ⟨measurable_id, Measure.map_id⟩
              exact hAssoc.comp (hSwap.prod hId)
          have hobsOrder (l : Fin 2) (a : Full) : obs t a =
              make l (frozen l a, (ordered l a).2) := by
            fin_cases l
            · rfl
            · change Y t (shifted (Mpart t 0 a.1.1 + Mpart t 1 a.1.2 - d) a.2) =
                Y t (shifted (Mpart t 1 a.1.2 + Mpart t 0 a.1.1 - d) a.2)
              rw [add_comm (Mpart t 0 a.1.1) (Mpart t 1 a.1.2)]
          have hKlaw (l : Fin 2) (D : Set E) (H : Set Full) (hD : MeasurableSet D)
              (hH : @MeasurableSet Full (Fs l) H) :
              (∫⁻ a in H, K' l a D ∂(fullLaw t)) = fullLaw t (H ∩ obs t ⁻¹' D) := by
            obtain ⟨H₀, hH₀, rfl⟩ := MeasurableSpace.measurableSet_comap.mp (MeasurableSpace.le_def.mp (hSub l) H hH)
            let mk (a : Amask × (Amask × ℝ)) := make l (Mpart t l a.1, a.2)
            have hmk : Measurable mk := (hmake l).comp (((hpartMeas t l).comp measurable_fst).prodMk measurable_snd)
            have hside : Measurable (side l) := measurable_fst.comp (hord l).measurable
            let D₀ := Prod.fst ⁻¹' H₀ ∩ mk ⁻¹' D
            have hD₀ : MeasurableSet D₀ := (measurable_fst hH₀).inter (hmk hD)
            have hpull : side l ⁻¹' H₀ ∩ obs t ⁻¹' D = ordered l ⁻¹' D₀ := by
              ext a
              change (side l a ∈ H₀ ∧ obs t a ∈ D) ↔ (side l a ∈ H₀ ∧ mk (ordered l a) ∈ D)
              rw [hobsOrder]
            rw [hpull, (hord l).measure_preimage hD₀.nullMeasurableSet, Measure.prod_apply hD₀,
              ← lintegral_indicator (hside hH₀)]
            let f : Amask → ENNReal := fun a => Kbase l (Mpart t l a) D
            have hf : Measurable f := ((Kbase l).measurable_coe hD).comp (hpartMeas t l)
            have hff : (side l ⁻¹' H₀).indicator (fun a : Full => K' l a D) =
                (fun a : Full => H₀.indicator f (ordered l a).1) := by
              funext a
              by_cases ha : side l a ∈ H₀
              · rw [Set.indicator_of_mem (show a ∈ side l ⁻¹' H₀ from ha),
                  Set.indicator_of_mem (show (ordered l a).1 ∈ H₀ from ha)]
                rfl
              · rw [Set.indicator_of_notMem (show a ∉ side l ⁻¹' H₀ from ha),
                  Set.indicator_of_notMem (show (ordered l a).1 ∉ H₀ from ha)]
            let ff : Amask × (Amask × ℝ) → ENNReal := fun x => H₀.indicator f x.1
            have hmm' : Measurable ff := (hf.indicator hH₀).comp measurable_fst
            rw [hff]
            change (∫⁻ a, ff (ordered l a) ∂(fullLaw t)) = _
            rw [(hord l).lintegral_comp hmm', lintegral_prod ff hmm'.aemeasurable]
            change (∫⁻ a, ∫⁻ _ : Amask × ℝ, H₀.indicator f a ∂((muA t).prod nu) ∂(muA t)) = _
            apply lintegral_congr
            intro a
            rw [lintegral_const, measure_univ, mul_one]
            by_cases ha : a ∈ H₀
            · rw [Set.indicator_of_mem ha]
              have htwin : Kbase l (Mpart t l a) = Measure.map
                  (fun u : Amask × ℝ => mk (a,u)) ((muA t).prod nu) := by
                let x : Full := ((a,a),0)
                have hx : frozen l x = Mpart t l a := by
                  dsimp only [frozen, side, x]
                  split <;> rfl
                have hh := hKform l x
                change Kbase l (frozen l x) = _ at hh
                rw [hx] at hh
                exact hh
              change Kbase l (Mpart t l a) D = _
              have hs : Measurable (fun u : Amask × ℝ => mk (a,u)) :=
                hmk.comp (measurable_const.prodMk measurable_id)
              rw [htwin, Measure.map_apply hs hD]
              congr 1
              ext u
              change mk (a,u) ∈ D ↔ a ∈ H₀ ∧ mk (a,u) ∈ D
              exact ⟨fun hu => ⟨ha, hu⟩, And.right⟩
            · rw [Set.indicator_of_notMem ha]
              have he : Prod.mk a ⁻¹' D₀ = ∅ := by
                ext u
                change (a ∈ H₀ ∧ mk (a,u) ∈ D) ↔ False
                exact ⟨fun hu => ha hu.1, False.elim⟩
              rw [he, measure_empty]
          have hKshort (l : Fin 2) (a : Full) (z : E) (lo hi : ℝ) (hlo : lo ≤ hi) :
              (K' l a).real {y | maxCoord (y + z) ∈ Set.Icc lo hi} ≤ 52000 * kappa * (hi - lo) := by
            let g : Amask → E := fun x => frozen l a + Mpart t (other l) x - d
            have hg : Measurable g := (measurable_const.add (hpartMeas t (other l))).sub measurable_const
            let μg := Measure.map g (muA t)
            letI : IsProbabilityMeasure μg := Measure.isProbabilityMeasure_map hg.aemeasurable
            have hcs (z' : E) (lo' hi' : ℝ) (hh' : lo' ≤ hi') :
                μg.real {x : E | maxCoord (x + z') ∈ Set.Icc lo' hi'} ≤ 1000 * (hi' - lo' + 8 * delta) * kappa := by
              let D := {x : E | maxCoord (x + z') ∈ Set.Icc lo' hi'}
              have hD : MeasurableSet D := (hmaxMeas.comp (measurable_id.add measurable_const)) measurableSet_Icc
              change (Measure.map g (muA t) D).toReal ≤ _
              rw [Measure.map_apply hg hD]
              have hpull : g ⁻¹' D = {x : Amask | maxCoord (Mpart t (other l) x + (frozen l a - d + z')) ∈ Set.Icc lo' hi'} := by
                ext x
                change maxCoord (frozen l a + Mpart t (other l) x - d + z') ∈ Set.Icc lo' hi' ↔ _
                rw [show frozen l a + Mpart t (other l) x - d + z' = Mpart t (other l) x + (frozen l a - d + z') by abel]
                rfl
              rw [hpull]
              exact hpartShell t ht' (other l) (frozen l a - d + z') lo' hi' hh'
            have hs := hshort t ht' μg hcs z lo hi hlo
            let D : Set E := {y | maxCoord (y + z) ∈ Set.Icc lo hi}
            have hD : MeasurableSet D := (hmaxMeas.comp (measurable_id.add measurable_const)) measurableSet_Icc
            let gy : E × ℝ → E := fun xs => Y t (shifted xs.1 xs.2)
            have hgy : Measurable gy := (hYslice t ht').measurable.comp (measurable_fst.sub (measurable_snd.smul measurable_const))
            have hpmap : μg.prod nu = Measure.map (Prod.map g (id : ℝ → ℝ)) ((muA t).prod nu) := by
              simpa only [Measure.map_id] using Measure.map_prod_map (muA t) nu hg (measurable_id : Measurable (id : ℝ → ℝ))
            have hg' : Measurable (Prod.map g (id : ℝ → ℝ)) := (hg.comp measurable_fst).prodMk measurable_snd
            change (μg.prod nu (gy ⁻¹' D)).toReal ≤ _ at hs
            rw [hpmap, Measure.map_apply hg' (hgy hD)] at hs
            have hma : Measurable (fun u : Amask × ℝ => make l (frozen l a,u)) :=
              (hmake l).comp (measurable_const.prodMk measurable_id)
            change (K' l a D).toReal ≤ _
            rw [hKform l a, Measure.map_apply hma hD]
            exact hs
          have hKcond : ∀ᵐ a ∂(fullLaw t), ∀ l : Fin 2,
              (∀ (z : E) (lo width : ℝ), 0 < width →
                (K' l a).real {y | maxCoord (y + z) ∈ Set.Icc lo (lo + width)} ≤ C0 * kappa * width) ∧
              (∀ z : E, (∫ y : E, ∑ j : Fin (p+p), F (y + z) * (F (y + z) * Real.exp ((y + z) j / ell)) / ell ∂(K' l a)) ≤ C0 * kappa) := by
            apply Filter.Eventually.of_forall
            intro a l
            letI : @IsMarkovKernel Full E (Fs l) inferInstance (K' l) := hKm l
            letI : IsProbabilityMeasure (K' l a) := IsMarkovKernel.isProbabilityMeasure a
            have hsc : 52000 * kappa ≤ C0 * kappa :=
              mul_le_mul_of_nonneg_right (by norm_num [C0]) hkappa_pos.le
            constructor
            · intro z lo width hw
              have hh := hKshort l a z lo (lo + width) (by linarith only [hw])
              rw [add_sub_cancel_left] at hh
              exact hh.trans (mul_le_mul_of_nonneg_right hsc hw.le)
            · intro z
              have hh := hweightShell (K' l a) (52000 * kappa) (mul_nonneg (by norm_num) hkappa_pos.le) (hKshort l a) z
              change (∫ y : E, ∑ j : Fin (p+p), F (y + z) ^ 2 * Real.exp ((y + z) j / ell) / ell ∂(K' l a)) ≤ _ at hh
              simp only [pow_two, mul_assoc] at hh
              exact hh.trans (by dsimp only [C0]; linarith only [hkappa_pos.le])
          have htpos : 0 < t := hb.trans_lt ht.1
          have htdrift := hdrift (fullLaw t) n p r hp R hrows ell delta kappa t C0
            hell hdeltaPos hkappa_pos htpos (ht.2.le.trans hc)
            eta' hem hei hcenter' hbnd' hsecond' mask' hmm hmi hti hret'
            groups hgroupsDisj hgroupsCover (obs t) (hobs t ht') Q Qexp G hG_meas hG_gauss hG_center hG_cov
            shocks hshockMeas hshockIndep hshockLaw hdsmall hrepr K' hKm hKlaw hKcond
          let Uq : E → ℝ := fun x => -V t x
          let Qq : E → ℝ := fun x => ∑ j : Fin (p+p), fderiv ℝ Uq x (e j)
          let mgr (l : Fin 2) (a : Full) : E := fun j =>
            (1 + t) * ∑ i ∈ groups l, (if mask' i a = true then (1 : ℝ) else 0) * eta' i a j
          change (∫ a : Full, |fderiv ℝ Qq (obs t a) (mgr 0 a + mgr 1 a)| ∂(fullLaw t)) ≤
            Cdrift * C0 * kappa * L * singular t at htdrift
          have hQq : Qq = q t := by
            have huu : Uq = UE t := (funext (hUEquiv t htpos.le)).symm
            change (fun x : E => ∑ j : Fin (p+p), fderiv ℝ Uq x (e j)) = q t
            rw [huu]
          have hMgr (l : Fin 2) (a : Full) : mgr l a = frozen l a := by
            ext j
            change (1 + t) * (∑ i ∈ groups l, (if mask' i a = true then (1 : ℝ) else 0) * eta' i a j) =
              (1 + t) * ((∑ i ∈ groups l, if (side l a i).2 = true then (side l a i).1 else 0) j)
            rw [Finset.sum_apply]
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            rw [← hsides l i hi a]
            change (if mask' i a = true then (1 : ℝ) else 0) * eta' i a j =
              (if mask' i a = true then eta' i a else (0 : E)) j
            split
            · exact one_mul _
            · exact zero_mul _
          have hMgrFull (a : Full) : mgr 0 a + mgr 1 a = (VX t a).1 := by
            rw [hMgr, hMgr]
            rfl
          let fd (v x : E) := fderiv ℝ (q t) (Y t x) v
          have htdrift' : (∫ a : Full, |fd (VX t a).1 (VX t a).2| ∂(fullLaw t)) ≤
              Cdrift * C0 * kappa * L * singular t := by
            rw [hQq] at htdrift
            simpa only [hMgrFull] using htdrift
          have hfdEq (v x : E) : fd v x = ∑ j : Fin (p+p), v j * fderiv ℝ (q t) (Y t x) (e j) := by
            have hsum : (∑ j : Fin (p+p), v j • e j) = v := by
              funext k
              rw [Finset.sum_apply]
              have hs (i : Fin (p+p)) : v i • e i = Pi.single i (v i) := by
                change v i • (Pi.single i (1 : ℝ) : E) = (Pi.single i (v i) : E)
                have h : (Pi.single i (v i • (1 : ℝ)) : E) = v i • (Pi.single i (1 : ℝ) : E) :=
                  Pi.single_smul (f := fun _ : Fin (p+p) => ℝ) i (v i) (1 : ℝ)
                simpa only [smul_eq_mul, mul_one] using h.symm
              simp only [hs, Fintype.sum_pi_single]
            let f := fderiv ℝ (q t) (Y t x)
            change f v = _
            calc
              f v = f (∑ j : Fin (p+p), v j • e j) := congrArg f hsum.symm
              _ = ∑ j : Fin (p+p), v j * f (e j) := by simp only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul]
          have hqdiff : ContDiff ℝ 1 (q t) := by
            change ContDiff ℝ 1 (fun x : E => ∑ j : Fin (p+p), fderiv ℝ (UE t) x (e j))
            have hdu : ContDiff ℝ 1 (fun x : E => fderiv ℝ (UE t) x) :=
              (hUsmooth' t).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
            exact ContDiff.sum fun j _ => hdu.clm_apply contDiff_const
          let fdPair : E × E → ℝ := fun a => fd a.1 a.2
          have hfdCont : Continuous fdPair := by
            have hdq : Continuous (fun x : E => fderiv ℝ (q t) x) := hqdiff.continuous_fderiv (by norm_num)
            exact (hdq.comp ((hYslice t ht').comp continuous_snd)).clm_apply continuous_fst
          have hfdInt (J : Finset (Fin n)) : Integrable (fun ws : Ω × ℝ => fdPair (VXJ t J ws)) (P.prod nu) := by
            let rad := max (2 * ((n : ℝ) * delta)) Xradius
            have hcompact := ProperSpace.isCompact_closedBall (0 : E × E) rad
            obtain ⟨D, hD⟩ := hcompact.exists_bound_of_continuousOn hfdCont.continuousOn
            apply Integrable.of_bound (hfdCont.measurable.comp (hVXJMeas t J)).aestronglyMeasurable D
            have heta : ∀ᵐ w ∂P, ∀ i : Fin n, ‖eta i w‖ ≤ delta := Filter.eventually_all.mpr hEtaBound
            filter_upwards [Measure.quasiMeasurePreserving_fst.ae heta, hXbound J] with ws hw hx
            have hsum : ‖∑ i ∈ J, eta i ws.1‖ ≤ (n : ℝ) * delta := by
              calc
                _ ≤ ∑ i ∈ J, ‖eta i ws.1‖ := norm_sum_le J _
                _ ≤ ∑ _i ∈ J, delta := Finset.sum_le_sum fun i _ => hw i
                _ = (J.card : ℝ) * delta := by simp
                _ ≤ _ := mul_le_mul_of_nonneg_right (by
                  have hcJ : J.card ≤ n := by simpa using J.card_le_univ
                  exact_mod_cast hcJ) hdelta
            have hMnorm : ‖M t J ws.1‖ ≤ 2 * ((n : ℝ) * delta) := by
              change ‖(1 + t) • (∑ i ∈ J, eta i ws.1)‖ ≤ _
              rw [norm_smul, Real.norm_of_nonneg (by linarith only [htpos])]
              have hbnd := ht.2.le.trans hc
              exact mul_le_mul (by linarith only [hbnd]) hsum (norm_nonneg _) (by norm_num)
            apply hD
            change VXJ t J ws ∈ Metric.closedBall (0 : E × E) rad
            rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
            exact max_le_max hMnorm (hx t ht')
          have hfdMean : drift t = ∫ a : Full, fd (VX t a).1 (VX t a).2 ∂(fullLaw t) := by
            have heq : (fun v x => ∑ j : Fin (p+p), v j * fderiv ℝ (q t) (Y t x) (e j)) = fd :=
              funext fun v => funext fun x => (hfdEq v x).symm
            change mean t (fun v x => ∑ j : Fin (p+p), v j * fderiv ℝ (q t) (Y t x) (e j)) = _
            rw [heq]
            exact hmeanFull t ht' fd hfdCont.measurable hfdInt
          rw [hfdMean]
          have hab : |∫ a : Full, fd (VX t a).1 (VX t a).2 ∂(fullLaw t)| ≤
              ∫ a : Full, |fd (VX t a).1 (VX t a).2| ∂(fullLaw t) := by
            simpa only [Real.norm_eq_abs] using
              (norm_integral_le_integral_norm (μ := fullLaw t) (fun a : Full => fd (VX t a).1 (VX t a).2))
          exact hab.trans htdrift'
        have hend (t : ℝ) (ht : t ∈ Set.Icc b c) : |fl t - Smean t| ≤ Ebound := by
          letI : IsProbabilityMeasure (muA t) := hmuA t ht
          letI : IsProbabilityMeasure (fullLaw t) := by dsimp only [fullLaw]; infer_instance
          let x0 : Full → E := fun a => Mtot t a.1 - d
          have hx0 : Measurable x0 := ((htotMeas t).comp measurable_fst).sub measurable_const
          have hy := hobs t ht
          have hclose : ∀ᵐ a ∂fullLaw t, ‖obs t a - x0 a‖ ≤ 2 * B := by
            have hs : ∀ᵐ s ∂nu, s ∈ Set.Icc 0 B :=
              Measure.ae_smul_measure (ae_restrict_mem (μ := volume) measurableSet_Icc) _
            filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with a ha
            have he : obs t a - x0 a = (obs t a - (VX t a).2) + ((VX t a).2 - x0 a) := by abel
            have hsecond : ‖(VX t a).2 - x0 a‖ ≤ B := by
              apply (pi_norm_le_iff_of_nonneg hB.le).2
              intro j
              change ‖x0 a j - a.2 * 1 - x0 a j‖ ≤ B
              have he' : x0 a j - a.2 * 1 - x0 a j = -a.2 := by ring
              rw [he', norm_neg, Real.norm_of_nonneg ha.1]
              exact ha.2
            rw [he]
            exact (norm_add_le _ _).trans (by simpa only [two_mul] using add_le_add (hYmove t ht (VX t a).2) hsecond)
          have hbaseShell (z : E) : (fullLaw t).real {a : Full | maxCoord (x0 a + z) ∈ Set.Icc (-(2 * B)) (2 * B)} ≤ 12000 * B * kappa := by
            let D := {aa : Amask × Amask | maxCoord (Mtot t aa + (z - d)) ∈ Set.Icc (-(2 * B)) (2 * B)}
            have he : {a : Full | maxCoord (x0 a + z) ∈ Set.Icc (-(2 * B)) (2 * B)} = D ×ˢ Set.univ := by
              ext a
              change (maxCoord (Mtot t a.1 - d + z) ∈ Set.Icc (-(2 * B)) (2 * B)) ↔
                (maxCoord (Mtot t a.1 + (z - d)) ∈ Set.Icc (-(2 * B)) (2 * B) ∧ a.2 ∈ Set.univ)
              rw [show Mtot t a.1 - d + z = Mtot t a.1 + (z - d) by abel]
              exact ⟨fun h => ⟨h, Set.mem_univ _⟩, And.left⟩
            rw [he]
            change ((((muA t).prod (muA t)).prod nu) (D ×ˢ Set.univ)).toReal ≤ _
            rw [Measure.prod_prod, measure_univ, mul_one]
            refine (htotShell t ht (z - d) (-(2 * B)) (2 * B) (by linarith only [hB])).trans ?_
            apply mul_le_mul_of_nonneg_right _ hkappa_pos.le
            linarith only [hdB]
          have hD : 0 ≤ 12000 * B * kappa := mul_nonneg (mul_nonneg (by norm_num) hB.le) hkappa_pos.le
          have hdiffPoint (z : E) : (∫ a : Full, |F (obs t a + z) - F (x0 a + z)| ∂(fullLaw t)) ≤ 12000 * B * kappa :=
            hdiffShell (fullLaw t) x0 (obs t) (2 * B) (12000 * B * kappa) hx0 hy (by linarith only [hB]) hD hclose hbaseShell z
          haveI : IsProbabilityMeasure gammaE := Measure.isProbabilityMeasure_map
            (MeasurableEquiv.toLp 2 (Fin r → ℝ)).measurable.aemeasurable
          let GE := EuclideanSpace ℝ (Fin r)
          have hUclose : (∫ a : Full, |UE t (obs t a) - UE t (x0 a)| ∂(fullLaw t)) ≤ 12000 * B * kappa := by
            let f (ag : Full × GE) : ℝ := F (obs t ag.1 + TE t ag.2)
            let g (ag : Full × GE) : ℝ := F (x0 ag.1 + TE t ag.2)
            have hfi {S : Type} [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
                (v : S → E) (hv : Measurable v) : Integrable (fun a => F (v a)) μ := by
              apply Integrable.of_bound (hFcont.measurable.comp hv).aestronglyMeasurable 1
              exact Filter.Eventually.of_forall fun a => by
                change ‖F (v a)‖ ≤ 1
                rw [Real.norm_eq_abs, abs_of_nonneg (hFbounds (v a)).1]
                exact (hFbounds (v a)).2
            have hf : Integrable f ((fullLaw t).prod gammaE) := hfi _ _
              ((hy.comp measurable_fst).add ((TE t).measurable.comp measurable_snd))
            have hg : Integrable g ((fullLaw t).prod gammaE) := hfi _ _
              ((hx0.comp measurable_fst).add ((TE t).measurable.comp measurable_snd))
            have hdif : Integrable (fun ag => |f ag - g ag|) ((fullLaw t).prod gammaE) := (hf.sub hg).norm
            calc
              _ ≤ ∫ a : Full, ∫ g' : GE, |f (a,g') - g (a,g')| ∂gammaE ∂(fullLaw t) := by
                apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hdif.integral_prod_left
                filter_upwards [] with a
                have hf' : Integrable (fun g' : GE => f (a,g')) gammaE :=
                  hfi gammaE (fun g' : GE => obs t a + TE t g') (measurable_const.add (TE t).measurable)
                have hg' : Integrable (fun g' : GE => g (a,g')) gammaE :=
                  hfi gammaE (fun g' : GE => x0 a + TE t g') (measurable_const.add (TE t).measurable)
                have hh := norm_integral_le_integral_norm (μ := gammaE) (fun g' : GE => f (a,g') - g (a,g'))
                rw [integral_sub hf' hg', Real.norm_eq_abs] at hh
                change |-(∫ g', f (a,g') ∂gammaE) - -(∫ g', g (a,g') ∂gammaE)| ≤ _
                rw [neg_sub_neg, abs_sub_comm]
                exact hh
              _ = ∫ g' : GE, ∫ a : Full, |f (a,g') - g (a,g')| ∂(fullLaw t) ∂gammaE :=
                (integral_prod _ hdif).symm.trans (integral_prod_symm _ hdif)
              _ ≤ _ := by
                have hfull : gammaE Set.univ = 1 := measure_univ
                have hconst : (∫ _ : GE, 12000 * B * kappa ∂gammaE) = 12000 * B * kappa := by
                  rw [integral_const]
                  change (gammaE Set.univ).toReal • (12000 * B * kappa) = _
                  rw [hfull, ENNReal.toReal_one, one_smul]
                exact (integral_mono hdif.integral_prod_right (integrable_const (12000 * B * kappa))
                    (fun g' => hdiffPoint (TE t g'))).trans_eq hconst
          let w (j : Fin (p + p)) (y : E) := F y ^ (2 : ℕ) * Real.exp (y j / ell) / ell
          have hwc (j : Fin (p + p)) : Continuous (w j) := by
            have hj : Continuous (fun y : E => y j) := continuous_apply j
            have he : Continuous (fun y : E => Real.exp (y j / ell)) :=
              Real.continuous_exp.comp (hj.div_const ell)
            exact ((hFcont.pow 2).mul he).div_const ell
          have hwb (j : Fin (p + p)) (y : E) : ‖w j y‖ ≤ 1 / ell := by
            have hy0 := (hFbounds y).1
            have hy1 := (hFbounds y).2
            have hterm := Finset.single_le_sum (f := fun j : Fin (p + p) => Real.exp (y j / ell))
              (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ j)
            have hterm' : F y * Real.exp (y j / ell) ≤ 1 := by
              change (den y)⁻¹ * Real.exp (y j / ell) ≤ 1
              rw [mul_comm, ← div_eq_mul_inv]
              apply (div_le_one (hden_pos y)).2
              change Real.exp (y j / ell) ≤ 1 + ∑ k : Fin (p + p), Real.exp (y k / ell)
              linarith only [hterm]
            change ‖F y ^ 2 * Real.exp (y j / ell) / ell‖ ≤ _
            rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hell.le)]
            apply (div_le_div_iff_of_pos_right hell).2
            calc
              F y ^ 2 * Real.exp (y j / ell) = F y * (F y * Real.exp (y j / ell)) := by ring
              _ ≤ F y * 1 := mul_le_mul_of_nonneg_left hterm' hy0
              _ ≤ 1 := by rwa [mul_one]
          have hwint {S : Type} [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ] (f : S → E)
              (hf : Measurable f) (j : Fin (p + p)) : Integrable (fun a => w j (f a)) μ :=
            Integrable.of_bound ((hwc j).measurable.comp hf).aestronglyMeasurable _
              (Filter.Eventually.of_forall fun a => hwb j (f a))
          have hqavg : (∫ a : Full, q t (obs t a) ∂(fullLaw t)) ≤ 104000 * kappa := by
            let g (ag : Full × GE) : ℝ := ∑ j : Fin (p + p), w j (obs t ag.1 + TE t ag.2)
            have hg : Integrable g ((fullLaw t).prod gammaE) := by
              apply integrable_finset_sum
              intro j _
              exact hwint _ _ ((hy.comp measurable_fst).add ((TE t).measurable.comp measurable_snd)) j
            have hgq (a : Full) : (∫ g' : GE, g (a,g') ∂gammaE) = q t (obs t a) := by
              change (∫ g' : GE, ∑ j : Fin (p + p), w j (obs t a + TE t g') ∂gammaE) = _
              rw [integral_finset_sum _ (fun j _ => hwint gammaE (fun g' : GE => obs t a + TE t g')
                (measurable_const.add (TE t).measurable) j)]
              apply Finset.sum_congr rfl
              exact fun j _ => (hfaceSpec t (obs t a) j).1.symm
            have hk (g' : GE) : (∫ a : Full, g (a,g') ∂(fullLaw t)) ≤ 104000 * kappa := by
              let μ := Measure.map (obs t) (fullLaw t)
              letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hy.aemeasurable
              have hs := hweightShell μ (52000 * kappa) (mul_nonneg (by norm_num) hkappa_pos.le)
                (hFullShort t ht) (TE t g')
              let f : E → ℝ := fun y => ∑ j : Fin (p + p), w j (y + TE t g')
              have hf : Measurable f := Finset.measurable_sum _ fun j _ =>
                (hwc j).measurable.comp (measurable_id.add measurable_const)
              change (∫ y, f y ∂μ) ≤ _ at hs
              rw [integral_map hy.aemeasurable hf.aestronglyMeasurable] at hs
              exact hs.trans_eq (by ring)
            calc
              _ = ∫ a : Full, ∫ g' : GE, g (a,g') ∂gammaE ∂(fullLaw t) := by
                apply integral_congr_ae
                exact Filter.Eventually.of_forall fun a => (hgq a).symm
              _ = ∫ g' : GE, ∫ a : Full, g (a,g') ∂(fullLaw t) ∂gammaE :=
                (integral_prod _ hg).symm.trans (integral_prod_symm _ hg)
              _ ≤ _ := by
                have hconst : (∫ _ : GE, 104000 * kappa ∂gammaE) = 104000 * kappa := by
                  rw [integral_const]
                  change (gammaE Set.univ).toReal • (104000 * kappa) = _
                  rw [show gammaE Set.univ = 1 from measure_univ, ENNReal.toReal_one, one_smul]
                exact (integral_mono hg.integral_prod_right (integrable_const _) hk).trans_eq hconst
          have hcface (j : Fin (p + p)) : Continuous (fun y : E => face t y j) := by
            change Continuous ((fun tx : ℝ × E => face tx.1 tx.2 j) ∘ (fun x : E => (t, x)))
            have hj : Continuous (fun tx : ℝ × E => face tx.1 tx.2 j) := hfaceCont j
            exact hj.comp (continuous_const.prodMk continuous_id)
          have hprim : ContinuousOn (fun v : ℝ => ∫ s in (0 : ℝ)..v, Real.log (beta * (s + tau)))
              (Set.Icc 0 (1 / ell)) := by
            have he : Set.uIcc (0 : ℝ) (1 / ell) = Set.Icc 0 (1 / ell) :=
              Set.uIcc_of_le (div_nonneg zero_le_one hell.le)
            have hl : ContinuousOn (fun v : ℝ => Real.log (beta * (v + tau))) (Set.Icc 0 (1 / ell)) := by
              intro v hv
              exact ((Real.continuousAt_log (mul_pos hbeta (add_pos_of_nonneg_of_pos hv.1 htau)).ne').comp
                (f := fun s : ℝ => beta * (s + tau))
                (continuous_const.mul (continuous_id.add continuous_const)).continuousAt).continuousWithinAt
            rw [← he]
            apply intervalIntegral.continuousOn_primitive_interval
            rw [he]
            exact hl.integrableOn_compact isCompact_Icc
          have hucont : Continuous (u t) := by
            have hcY := hYslice t ht
            change Continuous (fun x : E => UE t (Y t x) +
                (∑ j : Fin (p + p), face t (Y t x) j * (x j - Y t x j)) + lam * Phi (face t (Y t x)))
            apply Continuous.add
            · apply ((hUsmooth' t).continuous.comp hcY).add
              apply continuous_finset_sum
              intro j _
              exact ((hcface j).comp hcY).mul ((continuous_apply j).sub ((continuous_apply j).comp hcY))
            · apply continuous_const.mul
              apply continuous_finset_sum
              intro j _
              exact hprim.comp_continuous ((hcface j).comp hcY) (fun x =>
                ⟨(hfacePos t (Y t x) j).le, (hfaceSpec t (Y t x) j).2.2⟩)
          have hq0 (y : E) : 0 ≤ q t y := Finset.sum_nonneg fun j _ => (hfacePos t y j).le
          have hqbd (y : E) : q t y ≤ (m : ℝ) * (1 / ell) := by
            calc
              _ ≤ ∑ _ : Fin (p + p), (1 / ell : ℝ) := Finset.sum_le_sum fun j _ => (hfaceSpec t y j).2.2
              _ = _ := by simp [m, nsmul_eq_mul]
          have hcor (x : E) : |u t x - UE t (Y t x)| ≤ 2 * B * q t (Y t x) := by
            let y := Y t x
            have hd (j : Fin (p + p)) : |x j - y j| ≤ B :=
              (abs_sub_comm _ _).trans_le ((norm_le_pi_norm (y - x) j).trans (hYmove t ht x))
            have hsum : |∑ j : Fin (p + p), face t y j * (x j - y j)| ≤ B * q t y := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              rw [Finset.mul_sum]
              apply Finset.sum_le_sum
              intro j _
              rw [abs_mul, abs_of_pos (hfacePos t y j), mul_comm B]
              exact mul_le_mul_of_nonneg_left (hd j) (hfacePos t y j).le
            have hmul : |lam * Phi (face t y)| ≤ B * q t y := by
              rw [abs_mul, hlam']
              refine (mul_le_mul_of_nonneg_left (hPhiBound t ht y) (div_nonneg hell.le (by norm_num))).trans ?_
              rw [← mul_assoc]
              apply mul_le_mul_of_nonneg_right _ (hq0 y)
              change ell / 1024 * (60 * L) ≤ ell * L
              nlinarith only [hB]
            have he : u t x - UE t y = (∑ j : Fin (p + p), face t y j * (x j - y j)) + lam * Phi (face t y) := by
              change UE t y + _ + _ - UE t y = _
              ring
            rw [he]
            exact (abs_add_le _ _).trans (by linarith only [hsum, hmul])
          have hUE (x : E) : ‖UE t x‖ ≤ 1 := by
            rw [hUEquiv t (hb.trans ht.1), norm_neg, Real.norm_of_nonneg (hVbound t x).1]
            exact (hVbound t x).2
          have hUbd (x : E) : ‖u t x‖ ≤ 1 + 2 * B * ((m : ℝ) * (1 / ell)) := by
            calc
              _ = ‖UE t (Y t x) + (u t x - UE t (Y t x))‖ := by rw [add_sub_cancel]
              _ ≤ ‖UE t (Y t x)‖ + ‖u t x - UE t (Y t x)‖ := norm_add_le _ _
              _ ≤ _ := add_le_add (hUE _) ((hcor x).trans
                (mul_le_mul_of_nonneg_left (hqbd _) (mul_nonneg (by norm_num) hB.le)))
          have huMe : Measurable (fun vx : E × E => u t vx.2) := hucont.measurable.comp measurable_snd
          have hfl : fl t = ∫ a : Full, u t (VX t a).2 ∂(fullLaw t) := by
            apply hmeanFull t ht (fun _ x => u t x) huMe
            intro J
            apply Integrable.of_bound (huMe.comp (hVXJMeas t J)).aestronglyMeasurable
            exact Filter.Eventually.of_forall fun a => hUbd (VXJ t J a).2
          have hbaseMe : Measurable (fun vx : E × E => UE t (vx.1 - d)) :=
            (hUsmooth' t).continuous.measurable.comp (measurable_fst.sub measurable_const)
          have hbmean : Smean t = ∫ a : Full, UE t (x0 a) ∂(fullLaw t) := by
            rw [← hmeanFull t ht (fun v _ => UE t (v - d)) hbaseMe]
            · change -(∑ J ∈ (Finset.univ : Finset (Fin n)).powerset, maskWeight t J *
                  (∫ w : Ω, V t (M t J w - d) ∂P)) = _
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro J _
              rw [neg_mul_eq_mul_neg]
              congr 1
              change -(∫ w : Ω, V t (M t J w - d) ∂P) = ∫ a : Ω × ℝ, UE t (M t J a.1 - d) ∂(P.prod nu)
              rw [integral_fun_fst (fun w : Ω => UE t (M t J w - d))]
              have hn : nu.real Set.univ = 1 := by change (nu Set.univ).toReal = 1; rw [show nu Set.univ = 1 from measure_univ, ENNReal.toReal_one]
              rw [hn, one_smul, ← integral_neg]
              exact integral_congr_ae (Filter.Eventually.of_forall fun a => (hUEquiv t (hb.trans ht.1) _).symm)
            · intro J
              apply Integrable.of_bound (hbaseMe.comp (hVXJMeas t J)).aestronglyMeasurable 1
              exact Filter.Eventually.of_forall fun a => hUE ((VXJ t J a).1 - d)
          have hiU : Integrable (fun a : Full => u t (VX t a).2) (fullLaw t) :=
            Integrable.of_bound (huMe.comp (hVXMeas t)).aestronglyMeasurable _
              (Filter.Eventually.of_forall fun a => hUbd (VX t a).2)
          have hi0 : Integrable (fun a : Full => UE t (x0 a)) (fullLaw t) :=
            Integrable.of_bound ((hUsmooth' t).continuous.measurable.comp hx0).aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun a => hUE (x0 a))
          have hiY : Integrable (fun a : Full => UE t (obs t a)) (fullLaw t) :=
            Integrable.of_bound ((hUsmooth' t).continuous.measurable.comp hy).aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun a => hUE (obs t a))
          have hiq : Integrable (fun a : Full => q t (obs t a)) (fullLaw t) := by
            have hqM : Measurable (fun a : Full => q t (obs t a)) :=
              Finset.measurable_sum _ fun j _ => (hcface j).measurable.comp hy
            apply Integrable.of_bound hqM.aestronglyMeasurable ((m : ℝ) * (1 / ell))
            exact Filter.Eventually.of_forall fun a => by
              change ‖q t (obs t a)‖ ≤ _
              rw [Real.norm_of_nonneg (hq0 _)]
              exact hqbd _
          rw [hfl, hbmean, ← integral_sub hiU hi0]
          calc
            _ ≤ ∫ a : Full, |u t (VX t a).2 - UE t (x0 a)| ∂(fullLaw t) := by
              simpa only [Real.norm_eq_abs] using
                (norm_integral_le_integral_norm (μ := fullLaw t) (fun a : Full => u t (VX t a).2 - UE t (x0 a)))
            _ ≤ ∫ a : Full, 2 * B * q t (obs t a) + |UE t (obs t a) - UE t (x0 a)| ∂(fullLaw t) := by
              apply integral_mono ((hiU.sub hi0).norm) ((hiq.const_mul (2 * B)).add ((hiY.sub hi0).norm))
              intro a
              have he : u t (VX t a).2 - UE t (x0 a) =
                  (u t (VX t a).2 - UE t (obs t a)) + (UE t (obs t a) - UE t (x0 a)) := by ring
              change |u t (VX t a).2 - UE t (x0 a)| ≤ 2 * B * q t (obs t a) + |UE t (obs t a) - UE t (x0 a)|
              rw [he]
              exact (abs_add_le _ _).trans (add_le_add (hcor (VX t a).2) le_rfl)
            _ ≤ 2 * B * (104000 * kappa) + 12000 * B * kappa := by
              have hiabs : Integrable (fun a : Full => |UE t (obs t a) - UE t (x0 a)|) (fullLaw t) :=
                (hiY.sub hi0).norm
              rw [integral_add (hiq.const_mul (2 * B)) hiabs, integral_const_mul]
              exact add_le_add (mul_le_mul_of_nonneg_left hqavg (mul_nonneg (by norm_num) hB.le)) hUclose
            _ ≤ Ebound := by
              change _ ≤ 1000000000000 * B * kappa
              nlinarith only [mul_nonneg hB.le hkappa_pos.le]
        exact ⟨fl, hsign_int lam fl kt it et drift hlam' hcont hdiff hderiv hnonneg hetc hetb hdrb,
          hend b ⟨le_rfl, hbc⟩, hend c ⟨hbc, le_rfl⟩⟩
      have hlampos : 0 < ell / 1024 := by positivity
      obtain ⟨fp, hfp, hfpb, hfpc⟩ := hsigned_endpoint (ell / 1024) (Or.inr rfl)
      obtain ⟨fm, hfm, hfmb, hfmc⟩ := hsigned_endpoint (-(ell / 1024)) (Or.inl rfl)
      rw [Real.sign_of_pos hlampos, one_mul] at hfp
      rw [Real.sign_of_neg (neg_neg_of_pos hlampos), neg_one_mul] at hfm
      have hdiff := hincr_sign fp fm Smean Dbound Ebound hfp hfm hfpb hfpc hfmb hfmc
      have hdiff' : |unseeded c d - unseeded b d| ≤ Dbound + 2 * Ebound := by
        have hneg (x y : ℝ) : -x - -y = -(x - y) := by ring
        change |-unseeded c d - -unseeded b d| ≤ Dbound + 2 * Ebound at hdiff
        rw [hneg, abs_neg] at hdiff
        exact hdiff
      exact hdiff'.trans (hfinalScale ell h kappa L hh.le hkappa_pos.le hLpos.le hellh)
  obtain ⟨C, hC, hbound⟩ := hmain
  exact ⟨A, cStar, C, by norm_num [A], by norm_num [cStar], hC, hbound⟩
  /- @proof-region region.root.e602b66e65a6 end -/

end Statlib.Imported

