import Lean
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Vocabulary
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.ProvedNodes
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Base

namespace PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

theorem paper_5e7b2c73c01c47b79bc40fb11b93d4e2 :
    ∀ (L : ℝ), 0 < L →
    ∀ (sigma : ℝ), 0 < sigma →
      ∃ K : ℝ, 0 < K ∧
        ∀ (a : ℝ), 0 < a → a ≤ (1 : ℝ) / 192 →
        ∀ (c : ℝ), (3 : ℝ) ≤ c / 2 - 1 →
        ∀ (p : ℕ) (chi : Set (Fin p → ℝ)) (_hchi : MeasurableSet chi)
          (μ : Measure (Covariate p chi)) (_hμ : IsProbabilityMeasure μ)
          (F : Set (Func p chi)),
            (∀ f ∈ F, Measurable f ∧ MemLp f 2 μ) →
            IsStarShaped F →
            BernsteinMoment μ L F →
          ∀ (d : ℝ), IsFiniteL2Diameter μ F d →
          ∀ (n : ℕ), 1 ≤ n → Even n →
          ∀ (eps : ℝ), 0 ≤ eps → eps ≤ (1 : ℝ) / 64 →
          ∀ (fstar : Func p chi), fstar ∈ F →
          ∀ (PxiX : Measure (ℝ × Covariate p chi)),
            IsAdmissibleNoiseLaw μ sigma PxiX →
          ∀ (Q : Measure (ObsSample p chi n × ObsSample p chi n)),
            IsStrongAdversary eps fstar PxiX Q →
          ∀ (f : Func p chi), f ∈ F →
          ∀ (g : Func p chi), g ∈ F →
          ∀ (delta : ℝ), 0 < delta →
            l2Dist μ g fstar ≤ delta →
            (c / 2 - 1) * delta ≤ l2Dist μ f g →
            eps ≤ K * delta ^ 2 →
            (let rho_delta : ℝ :=
               4 * Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2)));
              rho_delta < 1 →
              Real.exp (-(n : ℝ) / 2) / 4 ≤ rho_delta →
              trimZeta eps rho_delta n < (1 : ℝ) / 4 →
              Q.real {q : ObsSample p chi n × ObsSample p chi n |
                trimmedMean μ eps rho_delta n q.2 f g ≤ 0}
                ≤ rho_delta)
:= by
  /- @proof-region region.root.334a425d22c6 begin -/
  classical
  intro L hL sigma hsigma
  let W : ℝ := L + sigma ^ 2
  have hW : 0 < W := by positivity
  let K : ℝ := 1 / ((10 : ℝ) ^ 10 * W)
  have hK : 0 < K := by positivity
  refine ⟨K, hK, ?_⟩
  intro a ha ha192 c hc p chi hchi μ hμ F hmeas hstar hbern d hdiam n hn hEven eps heps0 heps64 fstar hfstar PxiX hPxiX Q hQadv f hf g hg delta hdelta hdistg hdistfg hepsK
  dsimp only
  intro hrho_lt hrho_ge hzeta
  let C : ℝ := c / 2 - 1
  let N : ℕ := n / 2
  let V : ℝ := 4 * W
  have hC : (3 : ℝ) ≤ C := hc
  have hV : 0 < V := by dsimp [V]; positivity
  have hn_eq : n = 2 * N := by
    rcases hEven with ⟨k, hk⟩
    dsimp [N]
    omega
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hn_cast : (n : ℝ) = 2 * (N : ℝ) := by exact_mod_cast hn_eq
  let r : ℝ := l2Dist μ f g
  let Pclean : Measure (Covariate p chi × ℝ) := cleanObservationLaw fstar PxiX
  let Z : Covariate p chi × ℝ → ℝ := normalizedLossDiff μ f g
  let m : ℝ := ∫ z, Z z ∂Pclean
  have hclean := clean_loss_mean_variance_and_l2_bound_c38e202c L hL sigma hsigma c hc p chi hchi μ hμ F hmeas hbern fstar hfstar PxiX hPxiX f hf g hg delta hdelta hdistg hdistfg
  dsimp only [r, Pclean, Z, m] at hclean
  rcases hclean with ⟨⟨hr_pos, hZmeas⟩, ⟨hZint, hZ2int, hZmean⟩, hmge, hvariance, hr2le⟩
  have hWgeL : L ≤ W := by dsimp [W]; nlinarith [sq_nonneg sigma]
  let q : ℝ := delta ^ 2 / V
  have hq_pos : 0 < q := by dsimp [q, V]; positivity
  have hq_le : q ≤ (1 : ℝ) / 36 := by
    have hr_ge : C * delta ≤ r := hdistfg
    have h3δle : 3 * delta ≤ r := by
      have hC' : (3 : ℝ) ≤ C := hC
      have hδnonneg : 0 ≤ delta := le_of_lt hdelta
      have hmul := mul_le_mul_of_nonneg_right hC' hδnonneg
      exact le_trans hmul hr_ge
    have h9 : 9 * delta ^ 2 ≤ r ^ 2 := by nlinarith [h3δle, hdelta, hr_pos]
    have hδ2leW : delta ^ 2 ≤ W / 9 := by nlinarith [h9, hr2le, hWgeL]
    dsimp [q, V]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * W)]
    nlinarith
  let E : ℝ := a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2)
  have hrho_pos : 0 < 4 * Real.exp (-E) := by dsimp [E]; positivity
  have hlog_lt : Real.log 4 < E := by
    have hlog := Real.log_lt_log hrho_pos (by simpa [E] using hrho_lt)
    have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    have hlogcalc : Real.log (4 * Real.exp (-E)) = Real.log 4 - E := by
      rw [Real.log_mul (by norm_num) (Real.exp_ne_zero (-E)), Real.log_exp]
      ring
    rw [hlogcalc, Real.log_one] at hlog
    nlinarith
  have hEeq : E = 8 * a * (N : ℝ) * q := by
    dsimp [E, q, V, W]
    rw [hn_cast]
    field_simp [hNpos.ne']
    norm_num
  have hE_lower : Real.log 4 < 8 * a * (N : ℝ) * q := by
    simpa [hEeq] using hlog_lt
  have hlog4rho : Real.log (4 / (4 * Real.exp (-E))) = E := by
    have hratio : (4 : ℝ) / (4 * Real.exp (-E)) = Real.exp E := by
      have hpos : Real.exp (-E) ≠ 0 := Real.exp_ne_zero _
      field_simp [hpos]
      rw [← Real.exp_add]
      rw [show -E + E = 0 by ring, Real.exp_zero]
    rw [hratio, Real.log_exp]
  let tau : ℝ := 8 * eps + 96 * a * q
  have htau_eq : trimZeta eps (4 * Real.exp (-E)) n = tau := by
    dsimp [trimZeta, tau] at *
    have hlog : Real.log (4 / (4 * Real.exp (-E))) = E := hlog4rho
    rw [hlog]
    rw [hn_cast, hEeq]
    field_simp [hNpos.ne']
    ring
  have heta_le : eps ≤ q / (10 : ℝ) ^ 8 := by
    have hKmul : K * delta ^ 2 = delta ^ 2 / ((10 : ℝ) ^ 10 * W) := by
      dsimp [K]; field_simp
    have heps_le : eps ≤ delta ^ 2 / ((10 : ℝ) ^ 10 * W) := by
      rw [← hKmul]
      exact hepsK
    have hqeq : q / (10 : ℝ) ^ 8 = delta ^ 2 / (4 * W * (10 : ℝ) ^ 8) := by
      dsimp [q, V]
      field_simp [hW.ne']
    rw [hqeq]
    have hden_le : (4 : ℝ) * W * (10 : ℝ) ^ 8 ≤ (10 : ℝ) ^ 10 * W := by
      have hnum : (4 : ℝ) * (10 : ℝ) ^ 8 ≤ (10 : ℝ) ^ 10 := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right hnum (le_of_lt hW)]
    have hfrac := div_le_div_of_nonneg_left (sq_nonneg delta)
      (by positivity : (0 : ℝ) < 4 * W * (10 : ℝ) ^ 8) hden_le
    exact le_trans heps_le hfrac
  have htau_pos : 0 < tau := by dsimp [tau]; positivity
  have htau_lt : tau < 1 / 4 := by
    have := hzeta
    rw [htau_eq] at this
    exact this
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hlog4_gt1 : (1 : ℝ) < Real.log 4 := by
    rw [hlog4_eq]
    nlinarith [Real.log_two_gt_d9]
  have h8aq_le : 8 * a * q ≤ 1 / 864 := by
    have h1 : a * q ≤ (1 / 192 : ℝ) * q := mul_le_mul_of_nonneg_right ha192 (le_of_lt hq_pos)
    have h2 : (1 / 192 : ℝ) * q ≤ (1 / 192 : ℝ) * (1 / 36) :=
      mul_le_mul_of_nonneg_left hq_le (by norm_num)
    have h3 : 8 * a * q = 8 * (a * q) := by ring
    rw [h3]
    nlinarith
  have hNbig : (100 : ℝ) < (N : ℝ) := by
    have hle : 8 * a * (N : ℝ) * q ≤ (N : ℝ) / 864 := by
      have h8aqN : 8 * a * (N : ℝ) * q = (8 * a * q) * (N : ℝ) := by ring
      rw [h8aqN]
      have := mul_le_mul_of_nonneg_right h8aq_le (le_of_lt hNpos)
      nlinarith
    nlinarith [hE_lower, hle, hlog4_gt1]
  have hceil_pos : 0 < Nat.ceil (tau * (N : ℝ)) := by
    rw [Nat.ceil_pos]
    positivity
  have hhalf : (1 / 2 : ℝ) ≤ 1 - tau := by linarith
  have hgap_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ (1 - tau) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hhalf (le_of_lt hNpos)
  have hfloor_pos : 0 < Nat.floor ((1 - tau) * (N : ℝ)) := by
    have hhalfN : (1 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) := by nlinarith [hNbig]
    have hge1 : (1 : ℝ) ≤ (1 - tau) * (N : ℝ) := le_trans hhalfN hgap_ge
    exact Nat.le_floor (by simpa using hge1)
  have hceil_le_floor : Nat.ceil (tau * (N : ℝ)) ≤ Nat.floor ((1 - tau) * (N : ℝ)) := by
    have hy_nonneg : 0 ≤ (1 - tau) * (N : ℝ) :=
      le_trans (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ)) hgap_ge
    rw [Nat.le_floor_iff hy_nonneg]
    have hceil_lt : ((Nat.ceil (tau * (N : ℝ)) : ℕ) : ℝ) < tau * (N : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have htauN_le : tau * (N : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (le_of_lt htau_lt) (le_of_lt hNpos)
    have hquarterN : (1 : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) := by nlinarith [hNbig]
    have hgap_ge1 : tau * (N : ℝ) + 1 ≤ (1 - tau) * (N : ℝ) := by
      nlinarith [hgap_ge, htauN_le, hquarterN]
    linarith [hceil_lt, hgap_ge1]
  have hQprob : IsProbabilityMeasure Q := hQadv.1
  have hQmap : Q.map Prod.fst = cleanSampleLaw n fstar PxiX := hQadv.2.1
  have hQcorr : ∀ᵐ q ∂Q, corruptionCount q ≤ Nat.floor (eps * (n : ℝ)) := hQadv.2.2
  have hPxiProb : IsProbabilityMeasure PxiX := hPxiX.1
  let idx : Fin 2 → Fin N → Fin n := fun r i =>
    ⟨r.val * N + i.val, by
      have hrle : r.val ≤ 1 := by omega
      have hmul : r.val * N ≤ N := by
        simpa using Nat.mul_le_mul_right N hrle
      have hsum : r.val * N + i.val < N + N := Nat.add_lt_add_of_le_of_lt hmul i.isLt
      omega⟩
  let Y : Fin 2 → Fin N → (ObsSample p chi n × ObsSample p chi n) → ℝ :=
    fun r i ω => Z (ω.1 (idx r i)) - m
  let Yhat : Fin 2 → Fin N → (ObsSample p chi n × ObsSample p chi n) → ℝ :=
    fun r i ω => Z (ω.2 (idx r i)) - m
  have hY_meas : ∀ r i, Measurable (Y r i) := by
    intro r i
    dsimp [Y, Z]
    exact (hZmeas.comp ((measurable_pi_apply (idx r i)).comp measurable_fst)).sub_const m
  have hYhat_meas : ∀ r i, Measurable (Yhat r i) := by
    intro r i
    dsimp [Yhat, Z]
    exact (hZmeas.comp ((measurable_pi_apply (idx r i)).comp measurable_snd)).sub_const m
  haveI hQinst : IsProbabilityMeasure Q := hQprob
  haveI hPxiInst : IsProbabilityMeasure PxiX := hPxiProb
  have hfstar_meas : Measurable fstar := (hmeas fstar hfstar).1
  haveI hPcleanProb : IsProbabilityMeasure Pclean := by
    dsimp [Pclean, cleanObservationLaw]
    exact Measure.isProbabilityMeasure_map
      (measurable_snd.prodMk ((hfstar_meas.comp measurable_snd).add measurable_fst)).aemeasurable
  let g0 : Covariate p chi × ℝ → ℝ := fun z => Z z - m
  have hGmeas : Measurable g0 := by
    dsimp [g0]
    exact hZmeas.sub_const m
  have hGint : Integrable g0 Pclean := by
    dsimp [g0]
    exact hZint.sub (integrable_const m)
  have hGsqint : Integrable (fun z => (g0 z) ^ 2) Pclean := by
    have hterm1 : Integrable (fun z => (Z z) ^ 2) Pclean := hZ2int
    have hterm2 : Integrable (fun z => (-(2 * m)) * Z z) Pclean := hZint.const_mul (-(2 * m))
    have hterm3 : Integrable (fun _ : Covariate p chi × ℝ => m ^ 2) Pclean := integrable_const (m ^ 2)
    have hadd : Integrable (fun z => (Z z) ^ 2 + (-(2 * m)) * Z z + m ^ 2) Pclean :=
      (hterm1.add hterm2).add hterm3
    have heq : (fun z => (g0 z) ^ 2) = fun z => (Z z) ^ 2 + (-(2 * m)) * Z z + m ^ 2 := by
      funext z
      dsimp [g0]
      ring
    rw [heq]
    exact hadd
  have hEvalMeas : ∀ k : Fin n, Measurable (Function.eval k : ObsSample p chi n → Covariate p chi × ℝ) :=
    fun k => measurable_pi_apply k
  have hEvalMap : ∀ k : Fin n,
      (cleanSampleLaw n fstar PxiX).map (Function.eval k) = Pclean := by
    intro k
    change (Measure.pi (fun _ : Fin n => Pclean)).map (Function.eval k) = Pclean
    rw [Measure.pi_map_eval]
    simp
  have hEvalMP : ∀ k : Fin n,
      MeasurePreserving (Function.eval k) (cleanSampleLaw n fstar PxiX) Pclean :=
    fun k => ⟨hEvalMeas k, hEvalMap k⟩
  have hFstMP : MeasurePreserving Prod.fst Q (cleanSampleLaw n fstar PxiX) :=
    ⟨measurable_fst, hQmap⟩
  have hEvalCompMeas : ∀ k : Fin n, Measurable (fun x : ObsSample p chi n => g0 (x k)) :=
    fun k => hGmeas.comp (hEvalMeas k)
  have hEvalInt : ∀ k : Fin n, Integrable (fun x : ObsSample p chi n => g0 (x k))
      (cleanSampleLaw n fstar PxiX) := by
    intro k
    exact ((hEvalMP k).integrable_comp hGmeas.aestronglyMeasurable).mpr hGint
  have hEvalSqMeas : ∀ k : Fin n, Measurable (fun x : ObsSample p chi n => (g0 (x k)) ^ 2) :=
    fun k => (hEvalCompMeas k).pow_const 2
  have hEvalSqInt : ∀ k : Fin n, Integrable (fun x : ObsSample p chi n => (g0 (x k)) ^ 2)
      (cleanSampleLaw n fstar PxiX) := by
    intro k
    exact ((hEvalMP k).integrable_comp
      (Measurable.aestronglyMeasurable (hGmeas.pow_const 2))).mpr hGsqint
  have hY_int : ∀ r i, Integrable (Y r i) Q := by
    intro r i
    have hobs := hEvalInt (idx r i)
    have hmeasObs : AEStronglyMeasurable (fun x : ObsSample p chi n => g0 (x (idx r i)))
        (cleanSampleLaw n fstar PxiX) := (hEvalCompMeas (idx r i)).aestronglyMeasurable
    have hq := (hFstMP.integrable_comp hmeasObs).mpr hobs
    simpa [Y, g0] using hq
  have hY_sq_int : ∀ r i, Integrable (fun ω => (Y r i ω) ^ 2) Q := by
    intro r i
    have hobs := hEvalSqInt (idx r i)
    have hmeasObs : AEStronglyMeasurable (fun x : ObsSample p chi n => (g0 (x (idx r i))) ^ 2)
        (cleanSampleLaw n fstar PxiX) := (hEvalSqMeas (idx r i)).aestronglyMeasurable
    have hq := (hFstMP.integrable_comp hmeasObs).mpr hobs
    simpa [Y, g0] using hq
  have hEvalCompMap : ∀ k : Fin n,
      (cleanSampleLaw n fstar PxiX).map (fun x : ObsSample p chi n => g0 (x k)) =
        Pclean.map g0 := by
    intro k
    change (cleanSampleLaw n fstar PxiX).map (g0 ∘ Function.eval k) = Pclean.map g0
    rw [← Measure.map_map hGmeas (hEvalMeas k), hEvalMap k]
  have hYmap : ∀ r i, Q.map (Y r i) = Pclean.map g0 := by
    intro r i
    change Q.map ((fun x : ObsSample p chi n => g0 (x (idx r i))) ∘ Prod.fst) = Pclean.map g0
    rw [← Measure.map_map (hEvalCompMeas (idx r i)) measurable_fst, hQmap]
    exact hEvalCompMap (idx r i)
  have hY_ident : ∀ (r₁ r₂ : Fin 2) (i₁ i₂ : Fin N),
      Q.map (Y r₁ i₁) = Q.map (Y r₂ i₂) := by
    intro r₁ r₂ i₁ i₂
    rw [hYmap r₁ i₁, hYmap r₂ i₂]
  have hQIntegral : ∀ (g : Covariate p chi × ℝ → ℝ) (hg : Measurable g) (k : Fin n),
      ∫ ω, g (ω.1 k) ∂Q = ∫ z, g z ∂Pclean := by
    intro g hg k
    have hclean : ∫ x : ObsSample p chi n, g (x k) ∂cleanSampleLaw n fstar PxiX =
        ∫ z, g z ∂Pclean := by
      rw [← hEvalMap k]
      exact (integral_map (hEvalMeas k).aemeasurable
        (by rw [hEvalMap k]; exact hg.aestronglyMeasurable)).symm
    have hq : ∫ ω, g (ω.1 k) ∂Q =
        ∫ x : ObsSample p chi n, g (x k) ∂cleanSampleLaw n fstar PxiX := by
      let h : ObsSample p chi n → ℝ := fun x => g (x k)
      have hhmeas : Measurable h := hg.comp (hEvalMeas k)
      change ∫ ω, h (Prod.fst ω) ∂Q = ∫ x, h x ∂cleanSampleLaw n fstar PxiX
      rw [← hQmap]
      exact (integral_map measurable_fst.aemeasurable
        (by simpa [h, hQmap] using hhmeas.aestronglyMeasurable)).symm
    exact hq.trans hclean
  have hY_mean : ∀ r i, (∫ ω, Y r i ω ∂Q) = 0 := by
    intro r i
    have hint := hQIntegral g0 hGmeas (idx r i)
    have hzero : ∫ z, g0 z ∂Pclean = 0 := by
      simpa [g0, Z, m, Pclean] using hZmean
    simpa [Y, g0] using hint.trans hzero
  have hY_second : ∀ r i, (∫ ω, (Y r i ω) ^ 2 ∂Q) ≤ V := by
    intro r i
    have hint := hQIntegral (fun z => (g0 z) ^ 2) (hGmeas.pow_const 2) (idx r i)
    have hvar : (∫ z, (g0 z) ^ 2 ∂Pclean) ≤ V := by
      dsimp [V, W]
      simpa [g0, Z, m, Pclean] using hvariance
    exact hint.trans_le hvar
  have hidx_inj : Function.Injective (fun ij : Fin 2 × Fin N => idx ij.1 ij.2) := by
    intro x y hxy
    rcases x with ⟨r1, i1⟩
    rcases y with ⟨r2, i2⟩
    have hval : (idx r1 i1).val = (idx r2 i2).val := congrArg Fin.val hxy
    fin_cases r1 <;> fin_cases r2 <;> simp [idx] at hval
    · have hi : i1 = i2 := Fin.ext (by omega)
      subst i2
      rfl
    · omega
    · omega
    · have hi : i1 = i2 := Fin.ext (by omega)
      subst i2
      rfl
  have hIndepId : iIndepFun (fun k : Fin n => Function.eval k)
      (cleanSampleLaw n fstar PxiX) := by
    change iIndepFun (fun k : Fin n => fun x : ObsSample p chi n => x k)
      (Measure.pi (fun _ : Fin n => Pclean))
    exact iIndepFun_pi (fun _ : Fin n => measurable_id.aemeasurable)
  have hIndepClean : iIndepFun
      (fun k : Fin n => fun x : ObsSample p chi n => g0 (x k))
      (cleanSampleLaw n fstar PxiX) := by
    exact hIndepId.comp (fun _ : Fin n => g0) (fun _ => hGmeas)
  have hIndepIdx : iIndepFun
      (fun ij : Fin 2 × Fin N => fun x : ObsSample p chi n => g0 (x (idx ij.1 ij.2)))
      (cleanSampleLaw n fstar PxiX) := by
    exact hIndepClean.precomp hidx_inj
  have hIndepQ : iIndepFun (fun ij : Fin 2 × Fin N => Y ij.1 ij.2) Q := by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let B : Fin 2 × Fin N → Set (ObsSample p chi n) :=
      fun ij => (fun x : ObsSample p chi n => g0 (x (idx ij.1 ij.2))) ⁻¹' sets ij
    let BI : Set (ObsSample p chi n) := ⋂ ij ∈ S, B ij
    have hBmeas : MeasurableSet BI := by
      dsimp [BI]
      refine Finset.measurableSet_biInter S ?_
      intro ij hij
      dsimp [B]
      exact hEvalCompMeas (idx ij.1 ij.2) (hsets ij hij)
    have hpre : (⋂ ij ∈ S, (Y ij.1 ij.2) ⁻¹' sets ij) = Prod.fst ⁻¹' BI := by
      dsimp [BI, B]
      ext ω
      simp [Y, g0]
    have hIndClean := (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hIndepIdx) S hsets
    have hIndClean' :
        (cleanSampleLaw n fstar PxiX) (⋂ ij ∈ S, B ij) =
          ∏ ij ∈ S, (cleanSampleLaw n fstar PxiX) (B ij) := by
      simpa [B] using hIndClean
    calc
      Q (⋂ ij ∈ S, (Y ij.1 ij.2) ⁻¹' sets ij)
          = Q (Prod.fst ⁻¹' BI) := by rw [hpre]
      _ = (Q.map Prod.fst) BI := by rw [Measure.map_apply measurable_fst hBmeas]
      _ = (cleanSampleLaw n fstar PxiX) BI := by rw [hQmap]
      _ = ∏ ij ∈ S, (cleanSampleLaw n fstar PxiX) (B ij) := by
            simpa [BI] using hIndClean'
      _ = ∏ ij ∈ S, Q ((Y ij.1 ij.2) ⁻¹' sets ij) := by
            apply Finset.prod_congr rfl
            intro ij hij
            have hBij_meas : MeasurableSet (B ij) := by
              dsimp [B]
              exact hEvalCompMeas (idx ij.1 ij.2) (hsets ij hij)
            have hpreij : (Y ij.1 ij.2) ⁻¹' sets ij = Prod.fst ⁻¹' B ij := by
              ext ω
              simp [Y, g0, B]
            have hQij : Q ((Y ij.1 ij.2) ⁻¹' sets ij) =
                (cleanSampleLaw n fstar PxiX) (B ij) := by
              rw [hpreij, ← Measure.map_apply measurable_fst hBij_meas, hQmap]
            exact hQij.symm
  have hcard_bound : ∀ ω,
      corruptionCount ω ≤ Nat.floor (eps * (n : ℝ)) →
        (Finset.univ.filter (fun ij : Fin 2 × Fin N =>
          Yhat ij.1 ij.2 ω ≠ Y ij.1 ij.2 ω)).card ≤
          Nat.floor (2 * (N : ℝ) * eps) := by
    intro ω hω
    let s : Finset (Fin 2 × Fin N) :=
      Finset.univ.filter (fun ij : Fin 2 × Fin N => Yhat ij.1 ij.2 ω ≠ Y ij.1 ij.2 ω)
    let cset : Finset (Fin n) :=
      Finset.univ.filter (fun k : Fin n => ω.1 k ≠ ω.2 k)
    have hsub : s.image (fun ij : Fin 2 × Fin N => idx ij.1 ij.2) ⊆ cset := by
      intro k hk
      simp only [Finset.mem_image] at hk
      rcases hk with ⟨ij, hij_s, rfl⟩
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hij_s
      have hne : ω.1 (idx ij.1 ij.2) ≠ ω.2 (idx ij.1 ij.2) := by
        intro hcoord
        apply hij_s
        dsimp [Y, Yhat]
        rw [hcoord]
      simpa [cset] using hne
    have hcard_img : (s.image (fun ij : Fin 2 × Fin N => idx ij.1 ij.2)).card = s.card := by
      exact Finset.card_image_of_injective s hidx_inj
    have hle := Finset.card_le_card hsub
    rw [hcard_img] at hle
    have hle_c : s.card ≤ corruptionCount ω := by
      simpa [cset, corruptionCount] using hle
    have hfloor_eq : Nat.floor (eps * (n : ℝ)) = Nat.floor (2 * (N : ℝ) * eps) := by
      congr 1
      rw [hn_cast]
      ring
    have hω' : corruptionCount ω ≤ Nat.floor (2 * (N : ℝ) * eps) := by
      simpa [hfloor_eq] using hω
    exact hle_c.trans hω'
  have h_corrupt : ∀ᵐ ω ∂Q,
      (Finset.univ.filter (fun ij : Fin 2 × Fin N =>
        Yhat ij.1 ij.2 ω ≠ Y ij.1 ij.2 ω)).card
        ≤ Nat.floor (2 * (N : ℝ) * eps) :=
    hQcorr.mono (fun _ h => hcard_bound _ h)
  have hScalar := scalar_two_half_trimmed_mean_tail_07573e4c
    (μ := Q) N hN1 Y Yhat hY_meas hYhat_meas hIndepQ hY_ident hY_int hY_mean hY_sq_int
    V hV hY_second delta hdelta q rfl hq_pos hq_le eps heps0 heta_le a ha ha192
    tau rfl hE_lower hceil_pos hfloor_pos hceil_le_floor h_corrupt
  have htake_ofFn : ∀ (a : Fin n → ℝ),
      (List.ofFn a).take N = List.ofFn (fun i : Fin N => a (idx 0 i)) := by
    intro a
    apply List.ext_getElem
    · rw [List.length_take, List.length_ofFn, List.length_ofFn]
      exact Nat.min_eq_left (by omega)
    · intro k h1 h2
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
      congr 1
      apply Fin.ext
      simp [idx]
  have hdrop_take_ofFn : ∀ (a : Fin n → ℝ),
      ((List.ofFn a).drop N).take N = List.ofFn (fun i : Fin N => a (idx 1 i)) := by
    intro a
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, List.length_ofFn, List.length_ofFn]
      have hsub : n - N = N := by omega
      rw [hsub, Nat.min_self]
    · intro k h1 h2
      rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
      congr 1
      apply Fin.ext
      simp [idx]
  have hofFn_map_add : ∀ (g : Fin N → ℝ) (c : ℝ),
      (List.ofFn (fun i : Fin N => g i + c)) = (List.ofFn g).map (fun x => x + c) := by
    intro g c
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      rw [List.getElem_ofFn, List.getElem_map, List.getElem_ofFn]
  have hmerge_add : ∀ (l : List ℝ) (c : ℝ),
      (l.map (fun x => x + c)).mergeSort (fun x y => decide (x ≤ y)) =
        (l.mergeSort (fun x y => decide (x ≤ y))).map (fun x => x + c) := by
    intro l c
    have hmap := List.map_mergeSort (r := fun x y : ℝ => decide (x ≤ y))
      (s := fun x y : ℝ => decide (x ≤ y)) (f := fun x => x + c) (l := l) (by
        intro a _ b _
        rw [decide_eq_decide]
        exact (add_le_add_iff_right c).symm)
    exact hmap.symm
  have hnth_add : ∀ (l : List ℝ) (c : ℝ) (k : ℕ), 0 < k → k ≤ l.length →
      nthOrderStat (l.map (fun x => x + c)) k = nthOrderStat l k + c := by
    intro l c k hkpos hkle
    dsimp [nthOrderStat]
    have hidx : k - 1 < l.length := by omega
    have hidx_map : k - 1 < (l.map (fun x => x + c)).length := by simpa using hidx
    rw [List.getD_eq_getElem _ _ hidx_map, List.getD_eq_getElem _ _ hidx]
    rw [List.getElem_map]
  have htrunc_add : ∀ (aa bb x c : ℝ),
      truncateAB (aa + c) (bb + c) (x + c) = truncateAB aa bb x + c := by
    intro aa bb x c
    dsimp [truncateAB]
    by_cases h1 : x ≤ aa
    · have h1' : x + c ≤ aa + c := by linarith
      simp [h1, h1']
    · have h1' : ¬ x + c ≤ aa + c := by linarith
      by_cases h2 : x ≤ bb
      · have h2' : x + c ≤ bb + c := by linarith
        simp [h1, h2, h1', h2']
      · have h2' : ¬ x + c ≤ bb + c := by linarith
        simp [h1, h2, h1', h2']
  have hsum_const : ∀ (l : List ℝ) (c : ℝ),
      (l.map (fun _ => c)).sum = (l.length : ℝ) * c := by
    intro l c
    induction l with
    | nil => simp
    | cons a l ih =>
        simp [ih, Nat.cast_add, Nat.cast_one]
        ring
  have hsum_trunc_add : ∀ (aa bb c : ℝ) (l : List ℝ),
      ((l.map (fun x => x + c)).map (fun x => truncateAB (aa + c) (bb + c) x)).sum =
        (l.map (fun x => truncateAB aa bb x)).sum + (l.length : ℝ) * c := by
    intro aa bb c l
    have hlist :
        (l.map (fun x => x + c)).map (fun x => truncateAB (aa + c) (bb + c) x) =
          l.map (fun x => truncateAB aa bb x + c) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro x _
      change truncateAB (aa + c) (bb + c) (x + c) = truncateAB aa bb x + c
      exact htrunc_add aa bb x c
    rw [hlist, List.sum_map_add]
    have hc : (l.map (fun _ : ℝ => c)).sum = (l.length : ℝ) * c := hsum_const l c
    rw [hc]
  have hbeta_le_N : Nat.floor ((1 - tau) * (N : ℝ)) ≤ N := by
    have harg_le : (1 - tau) * (N : ℝ) ≤ (N : ℝ) := by
      have htauN_nonneg : 0 ≤ tau * (N : ℝ) := by positivity
      nlinarith
    have hf := Nat.floor_le_floor harg_le
    simpa using hf
  have hceil_le_N : Nat.ceil (tau * (N : ℝ)) ≤ N :=
    le_trans hceil_le_floor hbeta_le_N
  have hceil_cast : Nat.ceil (tau * (n : ℝ) / 2) = Nat.ceil (tau * (N : ℝ)) := by
    congr 1
    rw [hn_cast]
    ring
  have hfloor_cast : Nat.floor ((1 - tau) * (n : ℝ) / 2) =
      Nat.floor ((1 - tau) * (N : ℝ)) := by
    congr 1
    rw [hn_cast]
    ring
  have htrans : ∀ ω,
      trimmedMean μ eps (4 * Real.exp (-E)) n ω.2 f g =
        m + (let firstVals : List ℝ := List.ofFn (fun i : Fin N => Yhat 0 i ω)
             let sorted : List ℝ := firstVals.mergeSort (fun x y => decide (x ≤ y))
             let alpha : ℝ := nthOrderStat sorted (Nat.ceil (tau * (N : ℝ)))
             let beta : ℝ := nthOrderStat sorted (Nat.floor ((1 - tau) * (N : ℝ)))
             let secondVals : List ℝ := List.ofFn (fun i : Fin N => Yhat 1 i ω)
             ((1 : ℝ) / (N : ℝ)) *
               ((secondVals.map (fun x => truncateAB alpha beta x)).sum)) := by
    intro ω
    let L1 : List ℝ := List.ofFn (fun i : Fin N => Yhat 0 i ω)
    let L2 : List ℝ := List.ofFn (fun i : Fin N => Yhat 1 i ω)
    have hFirstList :
        (List.ofFn (fun i : Fin n => normalizedLossDiff μ f g (ω.2 i))).take N =
          L1.map (fun x => x + m) := by
      rw [htake_ofFn]
      have h := hofFn_map_add (fun i : Fin N => Z (ω.2 (idx 0 i)) - m) m
      simpa [L1, Yhat, Z] using h
    have hSecondList :
        ((List.ofFn (fun i : Fin n => normalizedLossDiff μ f g (ω.2 i))).drop N).take N =
          L2.map (fun x => x + m) := by
      rw [hdrop_take_ofFn]
      have h := hofFn_map_add (fun i : Fin N => Z (ω.2 (idx 1 i)) - m) m
      simpa [L2, Yhat, Z] using h
    have hlen1 : (L1.mergeSort (fun x y => decide (x ≤ y))).length = N := by
      simp [L1]
    have hlen2 : L2.length = N := by simp [L2]
    have halpha :
        nthOrderStat ((L1.map (fun x => x + m)).mergeSort
          (fun x y => decide (x ≤ y))) (Nat.ceil (tau * (N : ℝ))) =
          nthOrderStat (L1.mergeSort (fun x y => decide (x ≤ y)))
            (Nat.ceil (tau * (N : ℝ))) + m := by
      rw [hmerge_add]
      exact hnth_add _ m _ hceil_pos (by simpa [hlen1] using hceil_le_N)
    have hbeta :
        nthOrderStat ((L1.map (fun x => x + m)).mergeSort
          (fun x y => decide (x ≤ y))) (Nat.floor ((1 - tau) * (N : ℝ))) =
          nthOrderStat (L1.mergeSort (fun x y => decide (x ≤ y)))
            (Nat.floor ((1 - tau) * (N : ℝ))) + m := by
      rw [hmerge_add]
      exact hnth_add _ m _ hfloor_pos (by simpa [hlen1] using hbeta_le_N)
    dsimp only [trimmedMean]
    rw [htau_eq, hceil_cast, hfloor_cast]
    rw [show (List.ofFn (fun i : Fin n => normalizedLossDiff μ f g (ω.2 i))).take N = _ from hFirstList]
    rw [show ((List.ofFn (fun i : Fin n => normalizedLossDiff μ f g (ω.2 i))).drop N).take N = _ from hSecondList]
    rw [halpha, hbeta]
    have hsum := hsum_trunc_add
      (nthOrderStat (L1.mergeSort (fun x y => decide (x ≤ y)))
        (Nat.ceil (tau * (N : ℝ))))
      (nthOrderStat (L1.mergeSort (fun x y => decide (x ≤ y)))
        (Nat.floor ((1 - tau) * (N : ℝ)))) m L2
    rw [hsum, hlen2]
    have hcoef : (2 : ℝ) / (n : ℝ) = 1 / (N : ℝ) := by
      rw [hn_cast]
      field_simp [hNpos.ne']
    rw [hcoef]
    field_simp [hNpos.ne']
    ring
  let scalarEvent : Set (ObsSample p chi n × ObsSample p chi n) :=
    {ω | (let firstVals : List ℝ := List.ofFn (fun i : Fin N => Yhat 0 i ω)
          let sorted : List ℝ := firstVals.mergeSort (fun x y => decide (x ≤ y))
          let alpha : ℝ := nthOrderStat sorted (Nat.ceil (tau * (N : ℝ)))
          let beta : ℝ := nthOrderStat sorted (Nat.floor ((1 - tau) * (N : ℝ)))
          let secondVals : List ℝ := List.ofFn (fun i : Fin N => Yhat 1 i ω)
          ((1 : ℝ) / (N : ℝ)) *
            ((secondVals.map (fun x => truncateAB alpha beta x)).sum)) ≤ -delta}
  have hsubset : {ω : ObsSample p chi n × ObsSample p chi n |
      trimmedMean μ eps (4 * Real.exp (-E)) n ω.2 f g ≤ 0} ⊆ scalarEvent := by
    intro ω hω
    change trimmedMean μ eps (4 * Real.exp (-E)) n ω.2 f g ≤ 0 at hω
    rw [htrans ω] at hω
    change (let firstVals : List ℝ := List.ofFn (fun i : Fin N => Yhat 0 i ω)
          let sorted : List ℝ := firstVals.mergeSort (fun x y => decide (x ≤ y))
          let alpha : ℝ := nthOrderStat sorted (Nat.ceil (tau * (N : ℝ)))
          let beta : ℝ := nthOrderStat sorted (Nat.floor ((1 - tau) * (N : ℝ)))
          let secondVals : List ℝ := List.ofFn (fun i : Fin N => Yhat 1 i ω)
          ((1 : ℝ) / (N : ℝ)) *
            ((secondVals.map (fun x => truncateAB alpha beta x)).sum)) ≤ -delta
    linarith [hω, hmge]
  have hmono : Q.real {ω : ObsSample p chi n × ObsSample p chi n |
      trimmedMean μ eps (4 * Real.exp (-E)) n ω.2 f g ≤ 0} ≤ Q.real scalarEvent :=
    measureReal_mono hsubset
  have hScalar' : Q.real scalarEvent ≤ 4 * Real.exp (-E) := by
    simpa [scalarEvent, ← hEeq] using hScalar
  exact le_trans hmono hScalar'
  /- @proof-region region.root.334a425d22c6 end -/

end

end Statlib.Imported
-- Main formalization revision 5009f740ac3effbdc31a60e6
-- Main formalization revision ff8f7b4be0e3933b50560ddb

-- Main formalization revision ff8f7b4be0e3933b50560ddbaf879572a510cb989c8963d3f15270cd284917f0

