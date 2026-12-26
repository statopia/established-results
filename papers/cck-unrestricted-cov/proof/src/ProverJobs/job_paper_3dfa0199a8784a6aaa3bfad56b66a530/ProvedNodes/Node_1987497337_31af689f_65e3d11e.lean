import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_1325763312_e46c0c32_70c8b716
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_3900280040_c2bc98f1_b50d00d6
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_4104186709_2d16c1c4_c16f01b8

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
theorem regularization_loss_31af689f : ∃ C : ℝ, 0 < C ∧
      ∀ (m r : ℕ) (R : Matrix (Fin m) (Fin r) ℝ)
        (hR : ∀ j : Fin m, (∑ k : Fin r, (R j k) ^ (2 : ℕ)) = 1)
        (ell tau kappa C0 b c : ℝ) (hell : 0 < ell) (htau : 0 < tau)
        (hkappa : 0 < kappa) (hb : 0 ≤ b) (hbc : b < c) (hc : c ≤ 1 / 2)
        (Y : ℝ → Measure (Fin m → ℝ))
        (hY : ∀ t : ℝ, t ∈ Set.Icc b c → IsProbabilityMeasure (Y t))
        (hMarginal : ∀ t : ℝ, t ∈ Set.Icc b c →
          ∀ (j : Fin m) (lo hi : ℝ), lo ≤ hi →
            (Y t).real {y : Fin m → ℝ | y j ∈ Set.Icc lo hi} ≤
              C0 * kappa * (hi - lo)),
        let Omega : Matrix (Fin m) (Fin m) ℝ := R * R.transpose
        let gamma : Measure (EuclideanSpace ℝ (Fin r)) :=
          Measure.map (MeasurableEquiv.toLp 2 (Fin r → ℝ))
            (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
        let T (t : ℝ) : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin m → ℝ) :=
          Real.sqrt t • (R.mulVecLin.comp
            (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toLinearMap).toContinuousLinearMap
        let F (x : Fin m → ℝ) : ℝ := (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹
        let w (j : Fin m) (x : Fin m → ℝ) : ℝ :=
          F x ^ (2 : ℕ) * Real.exp (x j / ell) / ell
        let U (t : ℝ) (x : Fin m → ℝ) : ℝ := -(∫ g, F (x + T t g) ∂gamma)
        let e (j : Fin m) : Fin m → ℝ := Pi.single j (1 : ℝ)
        let p (t : ℝ) (x : Fin m → ℝ) (j : Fin m) : ℝ := fderiv ℝ (U t) x (e j)
        let H (t : ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
          fun j k => iteratedFDeriv ℝ 2 (U t) x ![e j, e k]
        let P (t : ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
          Matrix.diagonal (p t x)
        let Ip (t : ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
          H t x * (P t x)⁻¹ * H t x
        let Itau (t : ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
          H t x * (P t x + tau • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * H t x
        let loss (t : ℝ) : ℝ :=
          ∫ y, Matrix.trace (Omega * (Ip t y - Itau t y)) ∂(Y t)
        Measurable (fun t : Set.Icc b c => loss (t : ℝ)) →
          let total : ℝ := ∫ t in b..c, loss t
          0 ≤ total ∧ total ≤ C * C0 * (m : ℝ) * kappa * Real.sqrt tau * c ^ ((1 : ℝ) / 4) := by
  /- @proof-region region.target-node.session.7dcd003e1dc99ac2 begin -/
  suffices h : ∃ A : ℝ, 0 < A ∧
      ∀ (m r : ℕ) (R : Matrix (Fin m) (Fin r) ℝ)
        (hrows : ∀ j : Fin m, (∑ k : Fin r, (R j k) ^ (2 : ℕ)) = 1)
        (ell tau : ℝ) (hell : 0 < ell) (htau : 0 < tau)
        (t : ℝ) (ht : 0 < t) (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
        (L : ℝ)
        (hμ : ∀ (j : Fin m) (a d : ℝ), a ≤ d →
          μ.real {y : Fin m → ℝ | y j ∈ Set.Icc a d} ≤ L * (d - a)),
        let gamma : Measure (EuclideanSpace ℝ (Fin r)) :=
          Measure.map (MeasurableEquiv.toLp 2 (Fin r → ℝ))
            (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
        let T : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin m → ℝ) :=
          Real.sqrt t • (R.mulVecLin.comp
            (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toLinearMap).toContinuousLinearMap
        let F (x : Fin m → ℝ) : ℝ := (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹
        let U : (Fin m → ℝ) → ℝ := fun x => -(∫ g, F (x + T g) ∂gamma)
        let e : Fin m → Fin m → ℝ := fun j => Pi.single j (1 : ℝ)
        let P : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ :=
          fun x => Matrix.diagonal (fun j => fderiv ℝ U x (e j))
        let H : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ :=
          fun x j k => iteratedFDeriv ℝ 2 U x ![e j, e k]
        let l : ℝ := ∫ y : Fin m → ℝ, Matrix.trace ((R * R.transpose) *
          (H y * (P y)⁻¹ * H y -
            H y * (P y + tau • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * H y)) ∂μ
        0 ≤ l ∧ l ≤ A * L * (m : ℝ) * Real.sqrt tau * t ^ (-(3 : ℝ) / 4) by
    obtain ⟨A, hA, hpoint⟩ := h
    refine ⟨4 * A, by positivity, ?_⟩
    intro m r R hrows ell tau kappa C0 b c hell htau hkappa hb hbc hc
    intro Y hprob hmarginal Omega gamma T F weight U e p H P Ip Itau loss hloss totalLoss
    by_cases hm : m = 0
    · subst m
      have hzero (t : ℝ) : loss t = 0 := by simp [loss]
      simp [totalLoss, hzero]
    have hpoint' (t : ℝ) (ht : t ∈ Set.Icc b c) (ht0 : 0 < t) :
        0 ≤ loss t ∧
          loss t ≤ A * (C0 * kappa) * (m : ℝ) * Real.sqrt tau * t ^ (-(3 : ℝ) / 4) := by
      letI := hprob t ht
      exact hpoint m r R hrows ell tau hell htau t ht0 (Y t) (C0 * kappa) (hmarginal t ht)
    obtain ⟨j⟩ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    have hL : 0 ≤ C0 * kappa := by
      have hbound := hmarginal b ⟨le_rfl, hbc.le⟩ j 0 1 (by norm_num)
      rw [sub_zero, mul_one] at hbound
      exact (show 0 ≤ (Y b).real {y | y j ∈ Set.Icc (0 : ℝ) 1} by
        unfold Measure.real
        positivity).trans hbound
    let D := A * (C0 * kappa) * (m : ℝ) * Real.sqrt tau
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hmeas : AEStronglyMeasurable loss (volume.restrict (Set.Ioc b c)) := by
      let f : Set.Icc b c → ℝ := fun t => loss t
      let g : ℝ → ℝ := fun _ => 0
      have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := b) (b := c))
      have hext : Measurable (Function.extend Subtype.val f g) :=
        hemb.measurable_extend hloss measurable_const
      apply hext.aestronglyMeasurable.congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact hemb.injective.extend_apply f g (⟨t, ht.1.le, ht.2⟩ : Set.Icc b c)
    have hbounds : ∀ᵐ t ∂volume.restrict (Set.Ioc b c),
        0 ≤ loss t ∧ loss t ≤ D * t ^ (-(3 : ℝ) / 4) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact hpoint' t ⟨ht.1.le, ht.2⟩ (hb.trans_lt ht.1)
    have hpow : IntegrableOn (fun t : ℝ => t ^ (-(3 : ℝ) / 4)) (Set.Ioc b c) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hbc.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have hdom : IntegrableOn (fun t : ℝ => D * t ^ (-(3 : ℝ) / 4)) (Set.Ioc b c) volume :=
      hpow.const_mul D
    have hint : IntegrableOn loss (Set.Ioc b c) volume := by
      apply hdom.mono' hmeas
      filter_upwards [hbounds] with t ht
      simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
    have hformula : (∫ t in b..c, t ^ (-(3 : ℝ) / 4)) =
        (c ^ ((1 : ℝ) / 4) - b ^ ((1 : ℝ) / 4)) / (1 / 4) := by
      rw [integral_rpow (Or.inl (by norm_num))]
      norm_num
    change 0 ≤ (∫ t in b..c, loss t) ∧
      (∫ t in b..c, loss t) ≤ 4 * A * C0 * (m : ℝ) * kappa * Real.sqrt tau * c ^ ((1 : ℝ) / 4)
    rw [intervalIntegral.integral_of_le hbc.le]
    refine ⟨integral_nonneg_of_ae (hbounds.mono fun _ ht => ht.1), ?_⟩
    calc
      (∫ t in Set.Ioc b c, loss t) ≤ ∫ t in Set.Ioc b c, D * t ^ (-(3 : ℝ) / 4) :=
        integral_mono_ae hint hdom (hbounds.mono fun _ ht => ht.2)
      _ = D * ((c ^ ((1 : ℝ) / 4) - b ^ ((1 : ℝ) / 4)) / (1 / 4)) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hbc.le, hformula]
      _ ≤ D * (4 * c ^ ((1 : ℝ) / 4)) := by
        apply mul_le_mul_of_nonneg_left _ hD
        have hn : 0 ≤ b ^ ((1 : ℝ) / 4) := by positivity
        linarith
      _ = _ := by dsimp [D]; ring
  · obtain ⟨K, hK, henvelope⟩ := gaussian_face_score_envelope_2d16c1c4
    refine ⟨32 * Real.sqrt K, by positivity, ?_⟩
    intro m r R hrows ell tau hell htau t ht μ inst L hμ gamma T F U e P H l
    by_cases hm : m = 0
    · subst m
      simp [l]
    let j0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have hr : 1 ≤ r := by
      by_contra! h
      have hz : r = 0 := by omega
      subst r
      simpa using hrows j0
    let a := ell + Real.sqrt t
    have ha : 0 < a := by dsimp [a]; positivity
    let p (x : Fin m → ℝ) (j : Fin m) : ℝ := fderiv ℝ U x (e j)
    have hs := henvelope m r (Nat.pos_of_ne_zero hm) hr R hrows ell t hell ht
    have hU : ContDiff ℝ 2 U := hs.1
    have hscore (x : Fin m → ℝ) (j : Fin m) : 0 < p x j ∧
        (∑ k : Fin r, ((H x * R) j k)^2)^2 ≤
          (p x j)^3 * K * (a^5)⁻¹ * Real.exp (-|x j| / (2 * a)) := hs.2 x j
    have hsymm (x : Fin m → ℝ) : (H x).transpose = H x := by
      ext j k
      change H x k j = H x j k
      dsimp only [H]
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs := hU.contDiffAt.isSymmSndFDerivAt (x := x) (by norm_num [minSmoothness])
      exact hs (e k) (e j)
    let d (x : Fin m → ℝ) (j : Fin m) := (p x j)⁻¹ - (p x j + tau)⁻¹
    let q (x : Fin m → ℝ) (j : Fin m) := ∑ k : Fin r, ((H x * R) j k)^2
    have htrace (x : Fin m → ℝ) : Matrix.trace ((R * R.transpose) *
          (H x * (P x)⁻¹ * H x -
            H x * (P x + tau • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * H x)) =
        ∑ j : Fin m, d x j * q x j := by
      have hdiag : P x + tau • (1 : Matrix (Fin m) (Fin m) ℝ) =
          Matrix.diagonal (fun j => p x j + tau) := by
        ext j k
        by_cases hjk : j = k
        · subst k; simp [P, p]
        · simp [P, p, Matrix.diagonal, hjk]
      have hinv : (P x)⁻¹ - (P x + tau • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ =
          Matrix.diagonal (d x) := by
        rw [hdiag]
        change (Matrix.diagonal (p x))⁻¹ - (Matrix.diagonal (fun j => p x j + tau))⁻¹ = _
        rw [Matrix.inv_diagonal, Matrix.inv_diagonal, Matrix.diagonal_sub]
        apply congrArg Matrix.diagonal
        funext j
        have hcomponent (v : Fin m → ℝ) (hv : ∀ i, 0 < v i) : Ring.inverse v j = (v j)⁻¹ := by
          have hu : IsUnit v := Pi.isUnit_iff.mpr (fun i => (hv i).ne'.isUnit)
          have hc := congrFun (Ring.inverse_mul_cancel v hu) j
          rw [Pi.mul_apply, Pi.one_apply] at hc
          apply (eq_div_iff (hv j).ne').mpr at hc
          simpa [one_div] using hc
        rw [hcomponent (p x) (fun i => (hscore x i).1),
          hcomponent (fun i => p x i + tau) (fun i => add_pos (hscore x i).1 htau)]
      have hcombine : H x * (P x)⁻¹ * H x -
          H x * (P x + tau • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * H x =
          H x * Matrix.diagonal (d x) * H x := by
        rw [← hinv, Matrix.mul_sub, Matrix.sub_mul]
      rw [hcombine]
      calc
        _ = Matrix.trace (((R * R.transpose) * H x) * (Matrix.diagonal (d x) * H x)) := by
          simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((Matrix.diagonal (d x) * H x) * ((R * R.transpose) * H x)) :=
          Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Matrix.diagonal (d x) * ((H x * R) * (H x * R).transpose)) := by
          rw [Matrix.transpose_mul, hsymm x]
          simp only [Matrix.mul_assoc]
        _ = _ := by
          simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
          apply Finset.sum_congr rfl
          intro j _
          apply congrArg (fun z : ℝ => d x j * z)
          simp only [q, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
    let E (j : Fin m) (x : Fin m → ℝ) := Real.exp (-|x j| / (4 * a))
    let B := Real.sqrt K * Real.sqrt tau / Real.sqrt (a^5)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hd (x : Fin m → ℝ) (j : Fin m) : d x j = tau / (p x j * (p x j + tau)) := by
      have hp := (hscore x j).1
      have hpt := add_pos hp htau
      dsimp [d]
      field_simp
      <;> ring
    have hrow (x : Fin m → ℝ) (j : Fin m) : 0 ≤ d x j * q x j ∧ d x j * q x j ≤ B * E j x := by
      have hp := (hscore x j).1
      have hpt := add_pos hp htau
      have hd0 : 0 ≤ d x j := by rw [hd]; positivity
      have hq0 : 0 ≤ q x j := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hqt : (q x j)^2 ≤ (p x j)^3 * K * (a^5)⁻¹ * Real.exp (-|x j| / (2 * a)) :=
        (hscore x j).2
      have hdp : (d x j)^2 * (p x j)^3 ≤ tau := by
        calc
          _ = tau^2 * p x j / (p x j + tau)^2 := by
            rw [hd]
            field_simp
            <;> ring
          _ ≤ tau := by
            apply (div_le_iff₀ (sq_pos_of_pos hpt)).2
            have hsum : tau * p x j ≤ (p x j + tau)^2 := by
              nlinarith [sq_nonneg (p x j), sq_nonneg tau, mul_nonneg hp.le htau.le]
            nlinarith only [mul_le_mul_of_nonneg_left hsum htau.le]
      have hE2 : (E j x)^2 = Real.exp (-|x j| / (2 * a)) := by
        dsimp [E]
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      have hB2 : B^2 = tau * K * (a^5)⁻¹ := by
        dsimp [B]
        rw [div_pow, mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt htau.le,
          Real.sq_sqrt (by positivity : 0 ≤ a^5)]
        ring
      have hsq : (d x j * q x j)^2 ≤ (B * E j x)^2 := by
        calc
          _ = (d x j)^2 * (q x j)^2 := by ring
          _ ≤ (d x j)^2 * ((p x j)^3 * K * (a^5)⁻¹ * Real.exp (-|x j| / (2 * a))) :=
            mul_le_mul_of_nonneg_left hqt (sq_nonneg _)
          _ = ((d x j)^2 * (p x j)^3) * (K * (a^5)⁻¹ * Real.exp (-|x j| / (2 * a))) := by ring
          _ ≤ tau * (K * (a^5)⁻¹ * Real.exp (-|x j| / (2 * a))) :=
            mul_le_mul_of_nonneg_right hdp (by positivity)
          _ = _ := by rw [mul_pow, hB2, hE2]; ring
      have hn := mul_nonneg hd0 hq0
      have hn' : 0 ≤ B * E j x := mul_nonneg hB (Real.exp_pos _).le
      exact ⟨hn, by simpa only [Real.sqrt_sq hn, Real.sqrt_sq hn'] using Real.sqrt_le_sqrt hsq⟩
    have hL : 0 ≤ L := by
      have hh := hμ j0 0 1 (by norm_num)
      rw [sub_zero, mul_one] at hh
      exact measureReal_nonneg.trans hh
    have hEcont (j : Fin m) : Continuous (E j) := by
      dsimp [E]
      fun_prop
    have hEone (j : Fin m) (x : Fin m → ℝ) : E j x ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by positivity))
    have hEi (j : Fin m) : Integrable (E j) μ := by
      apply (integrable_const (1 : ℝ)).mono' (hEcont j).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact hEone j x
    let tail (j : Fin m) (s : ℝ) := μ.real {x | s < E j x}
    have htail_meas (j : Fin m) : Measurable (tail j) := by
      apply Antitone.measurable
      intro u v huv
      exact measureReal_mono (fun x hx => lt_of_le_of_lt huv hx)
    have htail_zero (j : Fin m) (s : ℝ) (hs : 1 ≤ s) : tail j s = 0 := by
      have he : {x | s < E j x} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact not_lt_of_ge ((hEone j x).trans hs)
      simp [tail, he]
    have htail_bound (j : Fin m) (s : ℝ) (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
        tail j s ≤ (8 * L * a) * (-Real.log s) := by
      let w := (4 * a) * (-Real.log s)
      have hw : 0 ≤ w := mul_nonneg (by positivity) (neg_nonneg.mpr (Real.log_nonpos hs.1.le hs.2))
      have hsub : {x | s < E j x} ⊆ {x : Fin m → ℝ | x j ∈ Set.Icc (-w) w} := by
        intro x hx
        change s < Real.exp (-|x j| / (4 * a)) at hx
        rw [← Real.exp_log hs.1, Real.exp_lt_exp] at hx
        apply (abs_le.mp ?_)
        have hh := (lt_div_iff₀ (show 0 < 4 * a by positivity)).1 hx
        dsimp [w]
        nlinarith only [hh]
      calc
        tail j s ≤ μ.real {x : Fin m → ℝ | x j ∈ Set.Icc (-w) w} := measureReal_mono hsub
        _ ≤ L * (w - (-w)) := hμ j (-w) w (by linarith)
        _ = _ := by dsimp [w]; ring
    have hEint (j : Fin m) : (∫ x, E j x ∂μ) ≤ 8 * L * a := by
      let I := Set.Ioc (0 : ℝ) 1
      have heq : (∫ x, E j x ∂μ) = ∫ s in I, tail j s := by
        rw [(hEi j).integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
        change (∫ s, tail j s ∂volume.restrict (Set.Ioi 0)) = _
        have hglob : (∫ s in I, tail j s ∂volume.restrict (Set.Ioi 0)) =
            ∫ s, tail j s ∂volume.restrict (Set.Ioi 0) := by
          rw [← integral_indicator (show MeasurableSet I from measurableSet_Ioc)]
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
          by_cases h : s ∈ I
          · simp [Set.indicator_of_mem h]
          · have hs' : 1 ≤ s := by by_contra! hn; exact h ⟨hs, hn.le⟩
            rw [Set.indicator_of_notMem h, htail_zero j s hs']
        rw [← hglob, Measure.restrict_restrict (show MeasurableSet I from measurableSet_Ioc)]
        rw [Set.inter_eq_left.mpr (show I ⊆ Set.Ioi (0 : ℝ) from fun _ hs => hs.1)]
      have hlog : IntegrableOn Real.log I volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 intervalIntegral.intervalIntegrable_log'
      have hdom : IntegrableOn (fun s => (8 * L * a) * (-Real.log s)) I volume := hlog.neg.const_mul _
      have htail : IntegrableOn (tail j) I volume := by
        apply hdom.mono' (htail_meas j).aestronglyMeasurable
        filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet I from measurableSet_Ioc)] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ tail j s from measureReal_nonneg)]
        exact htail_bound j s hs
      calc
        (∫ x, E j x ∂μ) = ∫ s in I, tail j s := heq
        _ ≤ ∫ s in I, (8 * L * a) * (-Real.log s) :=
          integral_mono_ae htail hdom (by
            filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet I from measurableSet_Ioc)] with s hs
            exact htail_bound j s hs)
        _ = 8 * L * a := by
          rw [integral_const_mul]
          have hlogInt : (∫ s in I, -Real.log s) = 1 := by
            change (∫ s in Set.Ioc (0 : ℝ) 1, -Real.log s) = 1
            rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
            simp [intervalIntegral.integral_neg, integral_log]
          rw [hlogInt, mul_one]
    have hpcont (j : Fin m) : Continuous (fun x => p x j) :=
      (hU.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hHcont (j k : Fin m) : Continuous (fun x => H x j k) := by
      let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Fin m → ℝ) ℝ ![e j, e k]
      exact eval.continuous.comp (hU.continuous_iteratedFDeriv (m := 2) (by norm_num))
    have hdcont (j : Fin m) : Continuous (fun x => d x j) := by
      exact ((hpcont j).inv₀ (fun x => (hscore x j).1.ne')).sub
        (((hpcont j).add continuous_const).inv₀ (fun x => (add_pos (hscore x j).1 htau).ne'))
    have hqcont (j : Fin m) : Continuous (fun x => q x j) := by
      simp only [q, Matrix.mul_apply]
      fun_prop
    have hqi (j : Fin m) : Integrable (fun x => d x j * q x j) μ := by
      apply ((hEi j).const_mul B).mono' ((hdcont j).mul (hqcont j)).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hrow x j).1]
        exact (hrow x j).2
    have hint_eq : l = ∫ x, (∑ j : Fin m, d x j * q x j) ∂μ := by
      dsimp only [l]
      exact integral_congr_ae (Filter.Eventually.of_forall htrace)
    have hdecay : a / Real.sqrt (a^5) ≤ t ^ (-(3 : ℝ) / 4) := by
      have hsqrt : Real.sqrt (a^5) = a ^ ((5 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul ha.le]
        norm_num
      have hpow : a / Real.sqrt (a^5) = a ^ (-(3 : ℝ) / 2) := by
        rw [hsqrt, show -(3 : ℝ) / 2 = 1 - 5 / 2 by norm_num,
          Real.rpow_sub ha, Real.rpow_one]
      rw [hpow]
      calc
        a ^ (-(3 : ℝ) / 2) ≤ (Real.sqrt t) ^ (-(3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr ht) (by dsimp [a]; linarith) (by norm_num)
        _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; norm_num
    rw [hint_eq]
    refine ⟨integral_nonneg_of_ae (Filter.Eventually.of_forall fun x =>
      Finset.sum_nonneg fun j _ => (hrow x j).1), ?_⟩
    calc
      (∫ x, (∑ j : Fin m, d x j * q x j) ∂μ) = ∑ j : Fin m, ∫ x, d x j * q x j ∂μ :=
        integral_finset_sum _ (fun j _ => hqi j)
      _ ≤ ∑ _j : Fin m, B * (8 * L * a) := by
        apply Finset.sum_le_sum
        intro j _
        calc
          (∫ x, d x j * q x j ∂μ) ≤ ∫ x, B * E j x ∂μ :=
            integral_mono_ae (hqi j) ((hEi j).const_mul B)
              (Filter.Eventually.of_forall fun x => (hrow x j).2)
          _ = B * (∫ x, E j x ∂μ) := integral_const_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hEint j) hB
      _ = 8 * Real.sqrt K * L * (m : ℝ) * Real.sqrt tau * (a / Real.sqrt (a^5)) := by
        simp [B]
        ring
      _ ≤ 8 * Real.sqrt K * L * (m : ℝ) * Real.sqrt tau * t ^ (-(3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ ≤ _ := by
        have hn : 0 ≤ Real.sqrt K * L * (m : ℝ) * Real.sqrt tau * t ^ (-(3 : ℝ) / 4) := by positivity
        linarith only [hn]
  /- @proof-region region.target-node.session.7dcd003e1dc99ac2 end -/

end Statlib.Imported

