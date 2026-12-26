import Lean
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.ExternalNodes.Node_b6ce66dfd86e496f8846
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Vocabulary
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.ProvedNodes
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Base

namespace PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PairedDerivatives then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PairedDerivatives))
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives
open scoped Matrix.Norms.Elementwise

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
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives in

theorem paper_fc010abe39464249a2995b3bed299544
    (C0 : ℝ) (hC0 : 0 < C0) :
    ∀ (b : ℝ), 0 ≤ b → ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ {Ω : Type*} [mOmega : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n p r : ℕ) (delta : ℝ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
        (zeta0 : Fin n → Ω → Support r),
        0 < n → 0 < p → 0 < delta → Gamma.rank = r →
        (∀ j : Fin (p + p), ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
          (signedNormal Gamma j)‖ = 1) →
        (∀ i : Fin n, Measurable (zeta0 i)) → iIndepFun zeta0 P →
        (∀ i : Fin n, MemLp (zeta0 i) 2 P) →
        (∀ i : Fin n, (∫ omega, zeta0 i omega ∂P) = 0) →
        (∀ i : Fin n, ∀ᵐ omega ∂P, faceNorm Gamma (zeta0 i omega) ≤ delta) →
        (∀ k l : Fin r,
          (∑ i : Fin n, ∫ omega, EuclideanSpace.equiv (Fin r) ℝ (zeta0 i omega) k *
            EuclideanSpace.equiv (Fin r) ℝ (zeta0 i omega) l ∂P) =
              (1 : Matrix (Fin r) (Fin r) ℝ) k l) →
        ∀ (H : MeasurableSpace Ω) (V0 G : Ω → Support r) (kappa sigma : ℝ),
          H ≤ mOmega → @Measurable Ω (Support r) H inferInstance V0 →
          1 ≤ kappa →
          (∀ (a : Fin (p + p) → ℝ) (w : ℝ), 0 < w →
            P.real (V0 ⁻¹' (polyhedron Gamma a w \ polyhedron Gamma a (-w))) ≤
              C0 * kappa * (w + delta)) →
          @Measurable Ω (Support r) mOmega inferInstance G →
          IsGaussian (@Measure.map Ω (Support r) mOmega inferInstance G P) →
          (∫ omega, G omega ∂P) = 0 →
          (∀ k l : Fin r, @covariance Ω mOmega
            (fun omega => EuclideanSpace.equiv (Fin r) ℝ (G omega) k)
            (fun omega => EuclideanSpace.equiv (Fin r) ℝ (G omega) l) P =
              (1 : Matrix (Fin r) (Fin r) ℝ) k l) →
          @Indep Ω H (MeasurableSpace.comap G inferInstance) mOmega P →
          delta * Real.sqrt (L p) ≤ sigma → sigma ≤ 1 →
          ∀ (s : ℕ), (s = 1 ∨ s = 2) →
            ∀ (Z : Fin n → Ω → Support r) (D : Fin n → Fin s → Ω → Support r)
              (shift : Fin n → Ω → Support r),
              (∀ i : Fin n, @Measurable Ω (Support r) mOmega inferInstance (Z i) ∧
                @MemLp (Support r) inferInstance Ω mOmega inferInstance (Z i) 2 P) →
              (∀ (i : Fin n) (d : Fin s),
                @Measurable Ω (Support r) mOmega inferInstance (D i d)) →
              (∀ i : Fin n, @Measurable Ω (Support r) mOmega inferInstance (shift i)) →
              @condIndepFields Ω mOmega P H
                (MeasurableSpace.comap
                  (fun omega (i : Fin n) => (Z i omega, (fun d : Fin s => D i d omega),
                    shift i omega)) inferInstance)
                (MeasurableSpace.comap G inferInstance) →
              (∀ᵐ omega ∂P,
                ((1 : Matrix (Fin r) (Fin r) ℝ) -
                  @condSecond Ω mOmega n r P H Z (fun _ _ => (1 : ℝ)) omega).PosSemidef ∧
                (∀ (i : Fin n) (d : Fin s), faceNorm Gamma (D i d omega) ≤ delta) ∧
                (∀ i : Fin n, faceNorm Gamma (shift i omega) ≤ b * delta)) →
              ∀ (a : Fin (p + p) → ℝ) (h : ℝ), A * delta ≤ h →
                let U : Ω → Support r := fun omega => V0 omega + sigma • G omega
                let F : Support r → ℝ := smoother Gamma a h
                let lhs : ℝ := |@pairedSum Ω mOmega n r s P F U Z D shift|
                let rhs : ℝ → ℝ := fun M =>
                  C / sigma ^ 2 * M * h ^ (1 - (s : ℤ)) * kappa * L p
                lhs ≤ rhs (delta ^ s) ∧
                (s = 1 → ∀ (M1 : ℝ), 0 ≤ M1 →
                  (∀ᵐ omega ∂P, ∀ i : Fin n, shift i omega = 0) →
                  (∀ᵐ omega ∂P, ∀ (j : Fin (p + p)) (d : Fin s),
                    opNorm (@condSecond Ω mOmega n r P H Z
                      (fun i sample => face Gamma j (D i d sample)) omega) ≤ M1) →
                  lhs ≤ rhs M1) ∧
                (s = 2 → ∀ (M2 : ℝ), 0 ≤ M2 →
                  (∀ᵐ omega ∂P, ∀ (j : Fin (p + p)) (d : Fin s),
                    (M2 • (1 : Matrix (Fin r) (Fin r) ℝ) - @condSecond Ω mOmega n r P H Z
                      (fun i sample => face Gamma j (D i d sample) ^ 2) omega).PosSemidef) →
                  lhs ≤ rhs M2)
:= by
  /- @proof-region region.root.62e41a8f9a68 begin -/
  intro b hb
  classical
  obtain ⟨C1, hC1, hB4⟩ :=
    PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.paper_bf7981984b764f51b5f93fb0305e3835.{u_1} C0 hC0
  have hC1pos : 0 < C1 := by linarith
  let q : ℝ := 1 + 1 / (2 * C1)
  have hq : 1 < q := by
    have hz : 0 < 1 / (2 * C1) := by positivity
    dsimp [q]
    linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq
  let A : ℝ := max 1 (b / Real.log q)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := by linarith
  have hba : b / A ≤ Real.log q := by
    apply (div_le_iff₀ hApos).2
    have he : b / Real.log q ≤ A := le_max_right _ _
    simpa [mul_comm] using (div_le_iff₀ hlogq).1 he
  let C : ℝ := 24 * Real.exp (2 * (b / A)) * C1 ^ 3
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨A, C, hApos, hCpos, ?_⟩
  intro Ω mOmega P hP n p r delta Gamma zeta0 hn hp hd hRank hUnit hzMeas hzInd hzLp hzMean hzCovBound hzCov
  intro H V0 G kappa sigma hH hV0 hkappa hShell hG hGaussian hMean hCov hInd hScale hSigma1
  have hLp1 : 1 ≤ L p := by
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hpPos : (0 : ℝ) < p := by linarith
    rw [L, Real.log_mul (by positivity) (ne_of_gt hpPos), Real.log_exp]
    linarith [Real.log_nonneg hpR]
  have hSigma : 0 < sigma := by
    have hl : 0 < L p := by linarith
    exact lt_of_lt_of_le (by positivity) hScale
  have hr : 0 < r := by
    by_contra! he
    have heq : r = 0 := by omega
    subst r
    have hj := hUnit ⟨0, by omega⟩
    simp [EuclideanSpace.norm_eq] at hj
  intro s hs Z D shift hZ hD hShift hCond hBounds a h hhA
  have hdh : delta ≤ h := calc
    delta = 1 * delta := by ring
    _ ≤ A * delta := mul_le_mul_of_nonneg_right hA1 hd.le
    _ ≤ h := hhA
  have hh : 0 < h := hd.trans_le hdh
  let t : ℝ := b * delta
  have ht : 0 ≤ t := mul_nonneg hb hd.le
  have hth : t / h ≤ b / A := by
    apply (div_le_iff₀ hh).2
    have hx : delta ≤ h / A := (le_div_iff₀ hApos).2 (by simpa [mul_comm] using hhA)
    simpa [t, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hx hb
  let eta := Real.exp (t / h) - 1
  have heta0 : 0 ≤ eta := by
    have he := Real.exp_le_exp.2 (div_nonneg ht hh.le)
    simpa [eta] using he
  have hetaC : C1 * eta ≤ 1 / 2 := by
    have he := Real.exp_le_exp.2 (hth.trans hba)
    rw [Real.exp_log (lt_trans zero_lt_one hq)] at he
    have hbnd : eta ≤ 1 / (2 * C1) := by dsimp [q] at he; dsimp [eta]; linarith
    calc
      C1 * eta ≤ C1 * (1 / (2 * C1)) := mul_le_mul_of_nonneg_left hbnd hC1pos.le
      _ = 1 / 2 := by field_simp
  have heta : eta < 1 := by
    have he := mul_le_mul_of_nonneg_right hC1 heta0
    linarith
  have hFace (x : Support r) (j : Fin (p + p)) : |face Gamma j x| ≤ faceNorm Gamma x :=
    norm_le_pi_norm (fun j => face Gamma j x) j
  have hSecond := hBounds.mono (fun _ hw => hw.1)
  have hDbd := hBounds.mono (fun _ hw => hw.2.1)
  have hVbd (i : Fin n) : ∀ᵐ omega ∂P, faceNorm Gamma (shift i omega) ≤ t :=
    hBounds.mono (fun _ hw => hw.2.2 i)
  have hBaseMeas : @Measurable Ω (Support r) mOmega inferInstance V0 :=
    measurable_iff_comap_le.2 (hV0.comap_le.trans hH)
  have hBaseInd : IndepFun V0 G P :=
    indep_of_indep_of_le_left hInd hV0.comap_le
  have hRows (j : Fin p) : ∑ k : Fin r, Gamma j k ^ 2 = 1 := by
    have hj := hUnit (Fin.castAdd p j)
    rw [EuclideanSpace.norm_eq] at hj
    have he := congrArg (fun x : ℝ => x ^ (2 : ℕ)) hj
    simp only [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at he
    simpa [signedNormal, Real.norm_eq_abs, sq_abs] using he
  have hzFaces (i : Fin n) : ∀ᵐ omega ∂P, ∀ j : Fin (p + p),
      |PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix.faceDot Gamma j (zeta0 i omega)| ≤ delta := by
    filter_upwards [hzCovBound i] with omega hw
    intro j
    change |face Gamma j (zeta0 i omega)| ≤ delta
    exact (hFace _ _).trans hw
  have hLaw : @Measure.map Ω (Support r) mOmega inferInstance G P =
      PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix.standardLaw r := by
    exact @gaussian_map_eq_standard_pi_1513dab9 Ω mOmega P hP r hr G hG hGaussian hMean hCov
  have hWeights := @hB4 Ω mOmega P hP n p r Gamma zeta0 V0 G delta kappa sigma h hn hp hd.le hRank
    hRows hzMeas hzInd hzLp hzMean hzCov hzFaces hBaseMeas hkappa hShell hG hLaw hBaseInd
    hScale hSigma1 hdh a
  let arr (omega : Ω) (i : Fin n) := (Z i omega, (fun d : Fin s => D i d omega), shift i omega)
  have hArr : @Measurable Ω _ mOmega inferInstance arr :=
    @measurable_pi_lambda Ω _ _ mOmega _ arr (fun i =>
      (hZ i).1.prodMk ((@measurable_pi_lambda Ω _ _ mOmega _ _ (hD i)).prodMk (hShift i)))
  have hStein := @paired_stein_reduction_4ba600b6 Ω mOmega P hP n p r s hp hr hs
    Gamma a h sigma delta hh hSigma hd H hH V0 G hV0 hG hGaussian hMean hCov hInd
    Z D shift hArr hCond (fun i => (hZ i).2) hDbd
  letI : MeasurableSpace Ω := mOmega
  let J := Fin (p + p)
  let mArr : MeasurableSpace Ω := MeasurableSpace.comap arr inferInstance
  have hmArr : mArr ≤ mOmega := hArr.comap_le
  have hArrSelf : @Measurable Ω _ mArr inferInstance arr := measurable_iff_comap_le.2 le_rfl
  have hArri (i : Fin n) : @Measurable Ω _ mArr inferInstance (fun omega => arr omega i) :=
    (measurable_pi_apply i).comp hArrSelf
  have hZA (i : Fin n) : @Measurable Ω _ mArr inferInstance (Z i) := (hArri i).fst
  have hvA (i : Fin n) : @Measurable Ω _ mArr inferInstance (shift i) := (hArri i).snd.snd
  have hDA (i : Fin n) (d : Fin s) : @Measurable Ω _ mArr inferInstance (D i d) :=
    (measurable_pi_apply d).comp (hArri i).snd.fst
  have hfaceC (j : J) : Continuous (face Gamma j) := by
    unfold face
    exact continuous_finset_sum _ fun l _ => continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) l)
  let F := smoother Gamma a h
  let pi (j : J) (x : Support r) := F x * Real.exp ((face Gamma j x - a j) / h)
  let W (k : ℕ) (alpha : Fin k → J) (x : Support r) := F x * ∏ j : Fin k, pi (alpha j) x
  let U (omega : Ω) := V0 omega + sigma • G omega
  let outer (x : Support r) := Matrix.vecMulVec (EuclideanSpace.equiv (Fin r) ℝ x)
    (EuclideanSpace.equiv (Fin r) ℝ x)
  let Q (g : Support r) := outer g - 1
  let gamma := @Measure.map Ω (Support r) mOmega inferInstance G P
  let M (k : ℕ) (alpha : Fin k → J) (x : Support r) :=
    ∫ g : Support r, W k alpha (x + sigma • g) • Q g ∂gamma
  let matGroup : NormedAddCommGroup (Matrix (Fin r) (Fin r) ℝ) := Matrix.normedAddCommGroup
  letI : NormedAddCommGroup (Matrix (Fin r) (Fin r) ℝ) := matGroup
  letI : Norm (Matrix (Fin r) (Fin r) ℝ) := matGroup.toNorm
  letI : ContinuousENorm (Matrix (Fin r) (Fin r) ℝ) :=
    @SeminormedAddGroup.toContinuousENorm _ Matrix.seminormedAddCommGroup.toSeminormedAddGroup
  letI : SecondCountableTopology (Matrix (Fin r) (Fin r) ℝ) := by
    change SecondCountableTopology (Fin r → Fin r → ℝ)
    infer_instance
  have hFc : Continuous F := by
    unfold F smoother
    apply Continuous.inv₀
    · exact continuous_const.add (continuous_finset_sum _ fun j _ =>
        Real.continuous_exp.comp ((hfaceC j).sub continuous_const |>.div_const h))
    · intro x
      positivity
  have hWc (k : ℕ) (alpha : Fin k → J) : Continuous (W k alpha) :=
    hFc.mul (continuous_finset_prod _ fun j _ =>
      hFc.mul (Real.continuous_exp.comp ((hfaceC (alpha j)).sub continuous_const |>.div_const h)))
  have hFpos (x : Support r) : 0 < F x := by dsimp [F, smoother]; positivity
  have hpi0 (j : J) (x : Support r) : 0 ≤ pi j x :=
    mul_nonneg (hFpos x).le (Real.exp_pos _).le
  have hpiSum (x : Support r) : F x + ∑ j : J, pi j x = 1 := by
    dsimp only [pi]
    rw [← Finset.mul_sum, ← mul_one_add]
    dsimp [F, smoother]
    apply inv_mul_cancel₀
    positivity
  have hWbd (k : ℕ) (alpha : Fin k → J) (x : Support r) : |W k alpha x| ≤ 1 := by
    have hsum0 := Finset.sum_nonneg (s := (Finset.univ : Finset J)) (fun j _ => hpi0 j x)
    have hF1 : F x ≤ 1 := by linarith [hpiSum x]
    have hj (j : J) : pi j x ≤ 1 := by
      have hle : pi j x ≤ ∑ j : J, pi j x :=
        Finset.single_le_sum (fun l _ => hpi0 l x) (Finset.mem_univ j)
      linarith [hpiSum x, hFpos x]
    change |F x * (∏ j, pi (alpha j) x)| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (hFpos x).le (Finset.prod_nonneg fun j _ => hpi0 (alpha j) x))]
    exact mul_le_one₀ hF1 (Finset.prod_nonneg fun j _ => hpi0 (alpha j) x)
      (Finset.prod_le_one (fun j _ => hpi0 (alpha j) x) (fun j _ => hj (alpha j)))
  have hQcont : Continuous Q := by
    apply Continuous.sub _ continuous_const
    apply continuous_pi
    intro u
    apply continuous_pi
    intro v
    exact (PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) u).mul
      (PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) v)
  have hQint : Integrable Q gamma := by
    haveI : IsGaussian gamma := hGaussian
    have hg2 : MemLp (id : Support r → Support r) 2 gamma := IsGaussian.memLp_two_id
    have hsq : Integrable (fun x : Support r => ‖x‖ ^ 2) gamma :=
      hg2.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    haveI : IsProbabilityMeasure gamma := Measure.isProbabilityMeasure_map hG.aemeasurable
    refine (hsq.add (integrable_const ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖)).mono'
      hQcont.aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
    have ho : ‖outer g‖ ≤ ‖g‖ ^ 2 := by
      rw [Matrix.norm_le_iff (sq_nonneg ‖g‖)]
      intro u v
      change ‖g.ofLp u * g.ofLp v‖ ≤ _
      rw [norm_mul, pow_two]
      exact mul_le_mul (PiLp.norm_apply_le g u) (PiLp.norm_apply_le g v)
        (norm_nonneg _) (norm_nonneg _)
    exact (norm_sub_le _ _).trans (add_le_add_left ho _)
  have hIntegrandC (k : ℕ) (alpha : Fin k → J) (x : Support r) :
      Continuous (fun g => W k alpha (x + sigma • g) • Q g) :=
    ((hWc k alpha).comp (continuous_const.add (continuous_const.smul continuous_id))).smul hQcont
  have hIntegrand (k : ℕ) (alpha : Fin k → J) (x : Support r) :
      Integrable (fun g => W k alpha (x + sigma • g) • Q g) gamma := by
    refine hQint.norm.mono' (hIntegrandC k alpha x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hWbd k alpha _)
  have hM_eq (k : ℕ) (alpha : Fin k → J) (x : Support r) : M k alpha x =
      @PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix.weightedHermiteMean
        Ω mOmega p r k P G Gamma a h sigma alpha x := by
    ext u v
    let pr : Matrix (Fin r) (Fin r) ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) v).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℝ) u)
    change pr (∫ g : Support r, W k alpha (x + sigma • g) • Q g ∂gamma) = _
    rw [← pr.integral_comp_comm (hIntegrand k alpha x)]
    have hm := @integral_map Ω ℝ _ _ mOmega P (Support r) _ G hG.aemeasurable
      (fun g => pr (W k alpha (x + sigma • g) • Q g))
      (pr.continuous.comp (hIntegrandC k alpha x)).aestronglyMeasurable
    rw [show (∫ g : Support r, pr (W k alpha (x + sigma • g) • Q g) ∂gamma) = _ from hm]
    unfold PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix.weightedHermiteMean
    congr 1
    funext omega
    change (F (x + sigma • G omega) * ∏ b, pi (alpha b) (x + sigma • G omega)) *
      (outer (G omega) u v - (1 : Matrix (Fin r) (Fin r) ℝ) u v) = _
    clear * - F pi outer Gamma a h sigma G omega alpha u v
    let y := x + sigma • G omega
    have hSmooth : PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix.smoother Gamma a h y = F y := rfl
    have hPi (j : J) : PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix.faceWeight Gamma a h y j = pi j y := by
      unfold PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix.faceWeight
      change _ = F y * Real.exp ((face Gamma j y - a j) / h)
      first | rfl | (rw [hSmooth]; ring)
    change (F y * ∏ b, pi (alpha b) y) * (outer (G omega) u v - _) =
      (outer (G omega) u v - _) *
        PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix.smoother Gamma a h y *
        ∏ b, PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix.faceWeight Gamma a h y (alpha b)
    rw [hSmooth]
    simp only [hPi]
    ring
  have hMweight (k : ℕ) (hk : 0 < k) :
      (∫ omega, ∑ alpha : Fin k → J, Statlib.HighDim.Vocabulary.nuclearNorm (M k alpha (V0 omega)) ∂P)
        ≤ C1 ^ (k + 1) * h * kappa * L p := by
    simp only [hM_eq]
    exact hWeights k hk
  have hTrace (X Y : Matrix (Fin r) (Fin r) ℝ) (hX : X.transpose = X) :
      |Matrix.trace (X * Y)| ≤ opNorm X * Statlib.HighDim.Vocabulary.nuclearNorm Y := by
    have hId (B : Matrix (Fin r) (Fin r) ℝ) (hB : B.transpose = B) :
        Statlib.HighDim.MatrixAnalysis.traceInner Y B = (B * Y).trace := by
      unfold Statlib.HighDim.MatrixAnalysis.traceInner Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [show B j i = B i j from congrFun (congrFun hB i) j]
      exact mul_comm (Y j i) (B i j)
    have hp := Statlib.HighDim.MatrixAnalysis.trace_dual_nuclear_op Y X
    have hn := Statlib.HighDim.MatrixAnalysis.trace_dual_nuclear_op Y (-X)
    rw [hId X hX] at hp
    rw [hId (-X) (by simp [hX]), Matrix.neg_mul, Matrix.trace_neg] at hn
    change _ ≤ _ * opNorm X at hp
    have hneg : Statlib.HighDim.MatrixAnalysis.opNorm (-X) = opNorm X := by
      change opNorm (-X) = opNorm X
      unfold opNorm
      rw [map_neg]
      have he : (-Matrix.toEuclideanLin X).toContinuousLinearMap =
          -(Matrix.toEuclideanLin X).toContinuousLinearMap := by rfl
      rw [he, ContinuousLinearMap.opNorm_neg]
    rw [hneg] at hn
    rw [mul_comm (opNorm X), abs_le]
    exact ⟨by linarith, hp⟩
  have hMsm (k : ℕ) (alpha : Fin k → J) : StronglyMeasurable (M k alpha) := by
    haveI : IsProbabilityMeasure gamma := Measure.isProbabilityMeasure_map hG.aemeasurable
    have he : Continuous (fun z : Support r × Support r => W k alpha (z.1 + sigma • z.2) • Q z.2) :=
      ((hWc k alpha).comp (continuous_fst.add (continuous_const.smul continuous_snd))).smul
        (hQcont.comp continuous_snd)
    exact he.stronglyMeasurable.integral_prod_right
  have hMbd (k : ℕ) (alpha : Fin k → J) (x : Support r) : ‖M k alpha x‖ ≤ ∫ g, ‖Q g‖ ∂gamma := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae (hIntegrand k alpha x).norm hQint.norm (Filter.Eventually.of_forall fun g => ?_)
    change ‖W k alpha (x + sigma • g) • Q g‖ ≤ ‖Q g‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hWbd k alpha _)
  let nuc : Matrix (Fin r) (Fin r) ℝ → ℝ := Statlib.HighDim.Vocabulary.nuclearNorm
  have hnuc0 (X : Matrix (Fin r) (Fin r) ℝ) : 0 ≤ nuc X :=
    (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg X).1
  have hFrob (X : Matrix (Fin r) (Fin r) ℝ) :
      Statlib.HighDim.MatrixAnalysis.frobeniusNorm X ≤ (r : ℝ) * ‖X‖ := by
    unfold Statlib.HighDim.MatrixAnalysis.frobeniusNorm
    have hnx (i j : Fin r) : |X i j| ≤ ‖X‖ :=
      (Matrix.norm_le_iff (norm_nonneg X)).1 le_rfl i j
    have hsum : (∑ i : Fin r, ∑ j : Fin r, (X i j) ^ 2) ≤
        (∑ _i : Fin r, ∑ _j : Fin r, ‖X‖ ^ 2) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hnx i j) 2
    refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
    have he : (∑ _i : Fin r, ∑ _j : Fin r, ‖X‖ ^ 2) = ((r : ℝ) * ‖X‖) * ((r : ℝ) * ‖X‖) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [he, Real.sqrt_mul_self (by positivity)]
  let Kmat : ℝ := Real.sqrt (r : ℝ) * r
  have hKmat : 0 ≤ Kmat := by dsimp [Kmat]; positivity
  have hnucBd (X : Matrix (Fin r) (Fin r) ℝ) : nuc X ≤ Kmat * ‖X‖ := by
    have hrank : (X.rank : ℝ) ≤ r := by exact_mod_cast Matrix.rank_le_width X
    refine (Statlib.HighDim.MatrixAnalysis.nuclear_norm_le_sqrt_rank_mul_frobenius X).trans ?_
    calc
      _ ≤ Real.sqrt (X.rank : ℝ) * ((r : ℝ) * ‖X‖) := mul_le_mul_of_nonneg_left (hFrob X) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (r : ℝ) * ((r : ℝ) * ‖X‖) := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrank) (by positivity)
      _ = Kmat * ‖X‖ := by dsimp [Kmat]; ring
  have hnucC : Continuous nuc := by
    let fro : Matrix (Fin r) (Fin r) ℝ → ℝ := Statlib.HighDim.MatrixAnalysis.frobeniusNorm
    have hf0 (X : Matrix (Fin r) (Fin r) ℝ) : 0 ≤ fro X := Real.sqrt_nonneg _
    have hfC : Continuous fro := by
      change Continuous (fun X : Matrix (Fin r) (Fin r) ℝ => √(∑ i, ∑ j, (X i j) ^ 2))
      apply Real.continuous_sqrt.comp
      apply continuous_finset_sum
      intro i hi
      apply continuous_finset_sum
      intro j hj
      exact ((continuous_apply j).comp (continuous_apply i)).pow 2
    have hs (X Y : Matrix (Fin r) (Fin r) ℝ) : nuc X - nuc Y ≤ √(r : ℝ) * fro (X - Y) := by
      have he := Statlib.HighDim.MatrixAnalysis.nuclearNorm_add_le (X - Y) Y
      rw [sub_add_cancel] at he
      have hrank : ((X - Y).rank : ℝ) ≤ r := by exact_mod_cast Matrix.rank_le_width (X - Y)
      exact ((sub_le_iff_le_add.2 he).trans
        (Statlib.HighDim.MatrixAnalysis.nuclear_norm_le_sqrt_rank_mul_frobenius (X - Y))).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrank) (hf0 _))
    rw [continuous_iff_continuousAt]
    intro Y
    apply Metric.tendsto_nhds.2
    intro eps heps
    let bound (X : Matrix (Fin r) (Fin r) ℝ) := √(r : ℝ) * (fro (X - Y) + fro (Y - X))
    have hbC : Continuous bound := continuous_const.mul
      ((hfC.comp (continuous_id.sub continuous_const)).add (hfC.comp (continuous_const.sub continuous_id)))
    have hbY : bound Y = 0 := by simp [bound, fro, Statlib.HighDim.MatrixAnalysis.frobeniusNorm]
    have hEv := Metric.tendsto_nhds.1 (hbC.tendsto Y) eps heps
    filter_upwards [hEv] with X hx
    rw [Real.dist_eq, hbY, sub_zero] at hx
    rw [Real.dist_eq]
    have h1 := hs X Y
    have h2 := hs Y X
    have h3 := mul_nonneg (Real.sqrt_nonneg (r : ℝ)) (hf0 (X - Y))
    have h4 := mul_nonneg (Real.sqrt_nonneg (r : ℝ)) (hf0 (Y - X))
    have hle : |nuc X - nuc Y| ≤ bound X := by
      dsimp only [bound]
      rw [mul_add, abs_le]
      constructor <;> linarith
    exact hle.trans_lt ((le_abs_self _).trans_lt hx)
  have hnucInt (k : ℕ) (alpha : Fin k → J) :
      Integrable (fun omega => nuc (M k alpha (V0 omega))) P := by
    have hMeas := hnucC.measurable.comp ((hMsm k alpha).measurable.comp hBaseMeas)
    refine (integrable_const (Kmat * ∫ g, ‖Q g‖ ∂gamma)).mono' hMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun omega => ?_)
    change |nuc (M k alpha (V0 omega))| ≤ _
    rw [abs_of_nonneg (hnuc0 _)]
    exact (hnucBd _).trans (mul_le_mul_of_nonneg_left (hMbd k alpha _) hKmat)
  let E (k : ℕ) := Real.exp ((k : ℝ) * t / h)
  let d (j : J) (y : Support r) := Real.exp (face Gamma j y / h) - 1
  let rho (k ell : ℕ) (alpha : Fin k → J) (beta : Fin ell → J) (y : Support r) :=
    Real.exp ((∑ j : Fin k, face Gamma (alpha j) y) / h) * ∏ j : Fin ell, d (beta j) y
  have hrhoC (k ell : ℕ) (alpha : Fin k → J) (beta : Fin ell → J) :
      Continuous (rho k ell alpha beta) :=
    (Real.continuous_exp.comp ((continuous_finset_sum _ fun j _ => hfaceC (alpha j)).div_const h)).mul
      (continuous_finset_prod _ fun j _ =>
        (Real.continuous_exp.comp ((hfaceC (beta j)).div_const h)).sub continuous_const)
  have hdBound (y : Support r) (hy : faceNorm Gamma y ≤ t) (j : J) : |d j y| ≤ eta := by
    have hj := abs_le.mp ((hFace y j).trans hy)
    have hupper := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hj.2 hh.le)
    have hlower : Real.exp (-(t / h)) ≤ Real.exp (face Gamma j y / h) := by
      rw [← neg_div]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hj.1 hh.le)
    have hprod : Real.exp (t / h) * Real.exp (-(t / h)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : 1 ≤ Real.exp (t / h) := by simpa [eta] using add_le_add_left heta0 1
    have h2 : Real.exp (-(t / h)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (div_nonneg ht hh.le))
    have hadd : 2 ≤ Real.exp (t / h) + Real.exp (-(t / h)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    change |Real.exp (face Gamma j y / h) - 1| ≤ Real.exp (t / h) - 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hrhoBound (k ell : ℕ) (alpha : Fin k → J) (beta : Fin ell → J)
      (y : Support r) (hy : faceNorm Gamma y ≤ t) : |rho k ell alpha beta y| ≤ E k * eta ^ ell := by
    have he : Real.exp ((∑ j : Fin k, face Gamma (alpha j) y) / h) ≤ E k := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ hh.le
      calc
        _ ≤ ∑ _j : Fin k, t := Finset.sum_le_sum fun j _ => (abs_le.mp ((hFace y (alpha j)).trans hy)).2
        _ = (k : ℝ) * t := by simp
    have hp : (∏ j, |d (beta j) y|) ≤ eta ^ ell := by
      calc
        _ ≤ ∏ _j : Fin ell, eta := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => hdBound y hy (beta j)
        _ = _ := by simp
    change |Real.exp ((∑ j : Fin k, face Gamma (alpha j) y) / h) * ∏ j, d (beta j) y| ≤ _
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have habs : |∏ j, d (beta j) y| = ∏ j, |d (beta j) y| := by
      simp only [← Real.norm_eq_abs, norm_prod]
    rw [habs]
    exact mul_le_mul he hp (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Real.exp_pos _).le
  have hrhoZero (k ell : ℕ) (alpha : Fin k → J) (beta : Fin ell → J) :
      rho k ell alpha beta 0 = if ell = 0 then 1 else 0 := by
    have hfaceZero (j : J) : face Gamma j 0 = 0 := by
      unfold face
      change (∑ l : Fin r, signedNormal Gamma j l * (0 : ℝ)) = 0
      simp
    cases ell <;> simp [rho, d, hfaceZero]
  let R (k ell : ℕ) := E k * eta ^ ell
  have hR0 (k ell : ℕ) : 0 ≤ R k ell := mul_nonneg (Real.exp_pos _).le (pow_nonneg heta0 _)
  let Xi (k : ℕ) (c : Fin n → (Fin k → J) → Ω → ℝ) (ell : ℕ)
      (alpha : Fin k → J) (beta : Fin ell → J) :=
    @condSecond Ω mOmega n r P H Z (fun i omega => c i alpha omega * rho k ell alpha beta (shift i omega))
  let traceTerm (k : ℕ) (c : Fin n → (Fin k → J) → Ω → ℝ) (ell : ℕ)
      (alpha : Fin k → J) (beta : Fin ell → J) (omega : Ω) :=
    Matrix.trace (Xi k c ell alpha beta omega * M (k + ell) (Fin.append alpha beta) (V0 omega))
  let T (k : ℕ) (c : Fin n → (Fin k → J) → Ω → ℝ) :=
    ∑ alpha : Fin k → J, ∑ i : Fin n, ∫ omega,
      Matrix.trace (Q (G omega) * outer (Z i omega)) * c i alpha omega * W k alpha (U omega + shift i omega) ∂P
  let S (k : ℕ) (c : Fin n → (Fin k → J) → Ω → ℝ) (ell : ℕ) (omega : Ω) :=
    ∑ alpha : Fin k → J, ∑ beta : Fin ell → J, traceTerm k c ell alpha beta omega
  let Sabs (k : ℕ) (c : Fin n → (Fin k → J) → Ω → ℝ) (ell : ℕ) (omega : Ω) :=
    ∑ alpha : Fin k → J, ∑ beta : Fin ell → J, |traceTerm k c ell alpha beta omega|
  let ch (k ell : ℕ) : ℝ := (k + ell).choose ell
  have hch0 (k ell : ℕ) : 0 ≤ ch k ell := by dsimp [ch]; positivity
  let matRing := Statlib.HighDim.MatrixAnalysis.matrixNormedRing r
  let ringGroup : NormedAddCommGroup (Matrix (Fin r) (Fin r) ℝ) :=
    @NonUnitalNormedRing.toNormedAddCommGroup _ matRing.toNonUnitalNormedRing
  let ringSpace : @NormedSpace ℝ (Matrix (Fin r) (Fin r) ℝ) _ ringGroup.toSeminormedAddCommGroup :=
    @NormedAlgebra.toNormedSpace ℝ _ _ matRing.toSeminormedRing
      (Statlib.HighDim.MatrixAnalysis.matrixNormedAlgebra r)
  let M' (k : ℕ) (alpha : Fin k → J) (x : Support r) :=
    @integral (Support r) (Matrix (Fin r) (Fin r) ℝ) ringGroup ringSpace _ gamma
      (fun g => W k alpha (x + sigma • g) • Q g)
  have hM' (k : ℕ) (alpha : Fin k → J) (x : Support r) : M' k alpha x = M k alpha x := by
    let I : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ)
        (Matrix (Fin r) (Fin r) ℝ) matGroup.toUniformSpace.toTopologicalSpace _
        (Matrix (Fin r) (Fin r) ℝ) ringGroup.toUniformSpace.toTopologicalSpace _ _ _ :=
      ⟨LinearMap.id, continuous_id⟩
    exact @ContinuousLinearMap.integral_comp_comm (Support r) _ _ _ gamma ℝ _
      matGroup Matrix.normedSpace ringGroup ringSpace ringSpace _ Matrix.normedSpace _
      I _ (hIntegrand k alpha x)
  have hseries (k : ℕ) (hk : 0 < k) (c : Fin n → (Fin k → J) → Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
      (hc : ∀ i alpha, @Measurable Ω ℝ mArr inferInstance (c i alpha))
      (hcbd : ∀ i alpha, ∀ᵐ omega ∂P, |c i alpha omega| ≤ K) :
      T k c = ∑' ell : ℕ, (-1 : ℝ) ^ ell * ch k ell * (∫ omega, S k c ell omega ∂P) ∧
        (∀ ell, Integrable (Sabs k c ell) P) := by
    have he := @translated_trace_series_a6694805 Ω mOmega P hP n p r k hp hr hk Gamma a h t K sigma
      hh ht hK heta hSigma H mArr hH hmArr V0 G hV0 hG hGaussian hMean hCov hInd hCond Z shift c
      hZA (fun i => (hZ i).2) hvA hVbd hc hcbd
    first
    | exact ⟨he.2.1, he.2.2.1⟩
    | constructor
      · have he' : T k c = ∑' ell : ℕ, (-1 : ℝ) ^ ell * ch k ell *
            (∫ omega, ∑ alpha : Fin k → J, ∑ beta : Fin ell → J,
              (Xi k c ell alpha beta omega * M' (k + ell) (Fin.append alpha beta) (V0 omega)).trace ∂P) := he.2.1
        simpa only [hM', S, traceTerm] using he'
      · intro ell
        have he' : Integrable (fun omega => ∑ alpha : Fin k → J, ∑ beta : Fin ell → J,
          |(Xi k c ell alpha beta omega * M' (k + ell) (Fin.append alpha beta) (V0 omega)).trace|) P :=
          he.2.2.1 ell
        simpa only [hM', Sabs, traceTerm] using he'
  have hOrder (k ell : ℕ) (hk : 0 < k) (c : Fin n → (Fin k → J) → Ω → ℝ)
      (m : ℝ) (hm : 0 ≤ m) (hAbs : Integrable (Sabs k c ell) P)
      (hXi : ∀ alpha beta, ∀ᵐ omega ∂P,
        (Xi k c ell alpha beta omega).transpose = Xi k c ell alpha beta omega ∧
          opNorm (Xi k c ell alpha beta omega) ≤ m * R k ell) :
      |∫ omega, S k c ell omega ∂P| ≤ m * R k ell * (C1 ^ (k + ell + 1) * h * kappa * L p) := by
    let N (omega : Ω) := ∑ tau : Fin (k + ell) → J, nuc (M (k + ell) tau (V0 omega))
    have hNint : Integrable N P := integrable_finset_sum _ (fun tau _ => hnucInt _ tau)
    have hN (omega : Ω) : (∑ alpha : Fin k → J, ∑ beta : Fin ell → J,
        nuc (M (k + ell) (Fin.append alpha beta) (V0 omega))) = N omega := by
      let f (tau : Fin (k + ell) → J) := nuc (M (k + ell) tau (V0 omega))
      calc
        _ = ∑ ab : (Fin k → J) × (Fin ell → J), f ((Fin.appendEquiv k ell) ab) :=
          (Fintype.sum_prod_type _).symm
        _ = _ := (Fin.appendEquiv k ell).sum_comp f
    have hAE : ∀ᵐ omega ∂P, Sabs k c ell omega ≤ (m * R k ell) * N omega := by
      filter_upwards [Filter.eventually_all.2 (fun alpha => Filter.eventually_all.2 (hXi alpha))] with omega hXi'
      rw [← hN omega, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro alpha _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro beta _
      exact (hTrace _ _ (hXi' alpha beta).1).trans
        (mul_le_mul_of_nonneg_right (hXi' alpha beta).2 (hnuc0 _))
    have hpoint (omega : Ω) : |S k c ell omega| ≤ Sabs k c ell omega :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∫ omega, |S k c ell omega| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ omega, Sabs k c ell omega ∂P := by
        letI : MeasurableSpace Ω := mOmega
        have hXiMeas (alpha : Fin k → J) (beta : Fin ell → J) : @Measurable Ω _ mOmega inferInstance (Xi k c ell alpha beta) := by
          apply measurable_pi_iff.2
          intro u
          apply measurable_pi_iff.2
          intro v
          exact Finset.measurable_sum _ fun i _ => (stronglyMeasurable_condExp.mono hH).measurable
        have hSmeas : @Measurable Ω ℝ mOmega inferInstance (S k c ell) := by
          apply Finset.measurable_sum
          intro alpha _
          apply Finset.measurable_sum
          intro beta _
          have hm := ((hMsm (k + ell) (Fin.append alpha beta)).measurable.comp hBaseMeas)
          show @Measurable Ω ℝ mOmega inferInstance (fun omega => Matrix.trace (Xi k c ell alpha beta omega *
            M (k + ell) (Fin.append alpha beta) (V0 omega)))
          unfold Matrix.trace Matrix.diag
          apply Finset.measurable_sum
          intro u _
          simp only [Matrix.mul_apply]
          apply Finset.measurable_sum
          intro v _
          exact ((measurable_pi_apply v).comp ((measurable_pi_apply u).comp (hXiMeas alpha beta))).mul
            ((measurable_pi_apply u).comp ((measurable_pi_apply v).comp hm))
        have hSint : Integrable (S k c ell) P := hAbs.mono' hSmeas.aestronglyMeasurable
          (Filter.Eventually.of_forall hpoint)
        exact integral_mono hSint.abs hAbs hpoint
      _ ≤ ∫ omega, (m * R k ell) * N omega ∂P := integral_mono_ae hAbs (hNint.const_mul _) hAE
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hMweight (k + ell) (by omega)) (mul_nonneg hm (hR0 k ell))
  let Cstar := 8 * Real.exp (2 * (b / A)) * C1 ^ 3
  have hCstar0 : 0 ≤ Cstar := by dsimp [Cstar]; positivity
  have hL0 : 0 ≤ L p := by linarith
  have hk0 : 0 ≤ kappa := by linarith
  have hContribution (k : ℕ) (hk : k = 1 ∨ k = 2)
      (c : Fin n → (Fin k → J) → Ω → ℝ) (K m : ℝ) (hK : 0 ≤ K) (hm : 0 ≤ m)
      (hc : ∀ i alpha, @Measurable Ω ℝ mArr inferInstance (c i alpha))
      (hcbd : ∀ i alpha, ∀ᵐ omega ∂P, |c i alpha omega| ≤ K)
      (hXi : ∀ ell alpha beta, ∀ᵐ omega ∂P,
        (Xi k c ell alpha beta omega).transpose = Xi k c ell alpha beta omega ∧
          opNorm (Xi k c ell alpha beta omega) ≤ m * R k ell) :
      |T k c| ≤ Cstar * m * h * kappa * L p := by
    have hkpos : 0 < k := by omega
    obtain ⟨he, hint⟩ := hseries k hkpos c K hK hc hcbd
    let u := C1 * eta
    let pref := m * E k * C1 ^ (k + 1) * h * kappa * L p
    let f (ell : ℕ) := (-1 : ℝ) ^ ell * ch k ell * (∫ omega, S k c ell omega ∂P)
    let g (ell : ℕ) := pref * (ch k ell * u ^ ell)
    have hu0 : 0 ≤ u := mul_nonneg hC1pos.le heta0
    have hu : ‖u‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hu0]; linarith [hetaC]
    have hch (ell : ℕ) : ch k ell = ((ell + k).choose k : ℝ) := by
      dsimp [ch]
      rw [Nat.add_comm ell k]
      exact_mod_cast (Nat.choose_symm_add (a := k) (b := ell)).symm
    have hg : HasSum g (pref * (1 / (1 - u) ^ (k + 1))) := by
      simpa only [g, hch] using (hasSum_choose_mul_geometric_of_norm_lt_one k hu).mul_left pref
    have hfg (ell : ℕ) : ‖f ell‖ ≤ g ell := by
      change |(-1 : ℝ) ^ ell * ch k ell * (∫ omega, S k c ell omega ∂P)| ≤ g ell
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hch0 _ _)]
      calc
        _ ≤ ch k ell * (m * R k ell * (C1 ^ (k + ell + 1) * h * kappa * L p)) :=
          mul_le_mul_of_nonneg_left (hOrder k ell hkpos c m hm (hint ell) (hXi ell)) (hch0 _ _)
        _ = g ell := by
          dsimp only [g, pref, R, u]
          rw [show k + ell + 1 = k + 1 + ell by omega, pow_add C1, mul_pow]
          ring
    have hf : Summable (fun ell => ‖f ell‖) := hg.summable.of_norm_bounded (fun ell => by
      rw [norm_norm]; exact hfg ell)
    have hsum : |T k c| ≤ pref * (1 / (1 - u) ^ (k + 1)) := by
      calc
        |T k c| = ‖∑' ell, f ell‖ := congrArg abs he
        _ ≤ ∑' ell, ‖f ell‖ := norm_tsum_le_tsum_norm hf
        _ ≤ ∑' ell, g ell := Summable.tsum_le_tsum hfg hf hg.summable
        _ = _ := hg.tsum_eq
    have hExp : E k ≤ Real.exp (2 * (b / A)) := by
      apply Real.exp_le_exp.mpr
      change (k : ℝ) * t / h ≤ _
      rw [mul_div_assoc]
      have hkR : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
      exact (mul_le_mul_of_nonneg_right hkR (div_nonneg ht hh.le)).trans
        (mul_le_mul_of_nonneg_left hth (by norm_num))
    have hPow : C1 ^ (k + 1) ≤ C1 ^ 3 := by
      rcases hk with rfl | rfl
      · norm_num
        nlinarith [mul_nonneg (sub_nonneg.mpr hC1) (sq_nonneg C1)]
      · exact le_rfl
    have huv : (1 : ℝ) / 2 ≤ 1 - u := by change C1 * eta ≤ 1 / 2 at hetaC; dsimp [u]; linarith
    have hInv : 1 / (1 - u) ^ (k + 1) ≤ 8 := by
      have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ) / 2) huv (k + 1)
      have hh' : (1 : ℝ) / 8 ≤ (1 - u) ^ (k + 1) := by
        rcases hk with rfl | rfl <;> norm_num at hh ⊢ <;> linarith
      apply (div_le_iff₀ (by positivity : 0 < (1 - u) ^ (k + 1))).2
      linarith
    have hPref0 : 0 ≤ pref := by dsimp [pref, E]; positivity
    have hPref : pref ≤ m * Real.exp (2 * (b / A)) * C1 ^ 3 * h * kappa * L p := by
      dsimp only [pref]
      have h1 := mul_le_mul_of_nonneg_left hExp hm
      have h2 := mul_le_mul h1 hPow (pow_nonneg hC1pos.le _) (by positivity : 0 ≤ m * Real.exp (2 * (b / A)))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 hh.le) hk0) hL0
    exact hsum.trans (calc
      _ ≤ pref * 8 := mul_le_mul_of_nonneg_left hInv hPref0
      _ ≤ (m * Real.exp (2 * (b / A)) * C1 ^ 3 * h * kappa * L p) * 8 :=
        mul_le_mul_of_nonneg_right hPref (by norm_num)
      _ = _ := by dsimp [Cstar]; ring)
  let x (j : J) (d : Fin s) (i : Fin n) (omega : Ω) := face Gamma j (D i d omega)
  have hxA (j : J) (d : Fin s) (i : Fin n) : @Measurable Ω ℝ mArr inferInstance (x j d i) :=
    (hfaceC j).measurable.comp (hDA i d)
  have hx0 (j : J) (d : Fin s) (i : Fin n) : @Measurable Ω ℝ mOmega inferInstance (x j d i) :=
    (hfaceC j).measurable.comp (hD i d)
  have hxBd : ∀ᵐ omega ∂P, ∀ (j : J) (d : Fin s) (i : Fin n), |x j d i omega| ≤ delta :=
    hDbd.mono (fun omega hwd j d i => (hFace _ _).trans (hwd i d))
  let p1 (m : ℝ) : Prop := (∀ᵐ omega ∂P, ∀ i : Fin n, shift i omega = 0) ∧
    (∀ᵐ omega ∂P, ∀ (j : J) (d : Fin s),
      opNorm (@condSecond Ω mOmega n r P H Z (x j d) omega) ≤ m)
  let p2 (m : ℝ) : Prop := ∀ᵐ omega ∂P, ∀ (j : J) (d : Fin s),
    (m • (1 : Matrix (Fin r) (Fin r) ℝ) -
      @condSecond Ω mOmega n r P H Z (fun i omega => x j d i omega ^ (2 : ℕ)) omega).PosSemidef
  have hCoeffs (k : ℕ) (hk : k = 1 ∨ k = 2)
      (j1 j2 : (Fin k → J) → J) (d1 d2 : Fin s) (m : ℝ) (hm : 0 ≤ m)
      (hsharp : m = delta ^ s ∨ (s = 1 ∧ p1 m) ∨ (s = 2 ∧ p2 m)) :
      |T k (fun i alpha omega => if s = 1 then x (j1 alpha) d1 i omega
        else x (j1 alpha) d1 i omega * x (j2 alpha) d2 i omega)| ≤ Cstar * m * h * kappa * L p := by
    let c (i : Fin n) (alpha : Fin k → J) (omega : Ω) := if s = 1 then x (j1 alpha) d1 i omega
      else x (j1 alpha) d1 i omega * x (j2 alpha) d2 i omega
    refine hContribution k hk c (delta ^ s) m (pow_nonneg hd.le _) hm ?_ ?_ ?_
    · intro i alpha
      by_cases hs1 : s = 1
      · simpa only [c, if_pos hs1] using hxA (j1 alpha) d1 i
      · simpa only [c, if_neg hs1] using (hxA (j1 alpha) d1 i).mul (hxA (j2 alpha) d2 i)
    · intro i alpha
      filter_upwards [hxBd] with omega hd'
      rcases hs with hs1 | hs2
      · simpa only [c, if_pos hs1, hs1, pow_one] using hd' (j1 alpha) d1 i
      · have hs21 : s ≠ 1 := by omega
        dsimp only [c]
        rw [if_neg hs21, abs_mul, hs2, pow_two]
        exact mul_le_mul (hd' (j1 alpha) d1 i) (hd' (j2 alpha) d2 i) (abs_nonneg _) hd.le
    · intro ell alpha beta
      let v (i : Fin n) (omega : Ω) := rho k ell alpha beta (shift i omega)
      have hv0 (i : Fin n) : @Measurable Ω ℝ mOmega inferInstance (v i) :=
        (hrhoC k ell alpha beta).measurable.comp (hShift i)
      have hvbd : ∀ᵐ omega ∂P, ∀ i, |v i omega| ≤ R k ell :=
        hBounds.mono (fun omega hω i => hrhoBound k ell alpha beta (shift i omega) (hω.2.2 i))
      have hall : ∀ᵐ omega ∂P, ∀ i : Fin n,
          |x (j1 alpha) d1 i omega| ≤ delta ∧ |x (j2 alpha) d2 i omega| ≤ delta ∧
            |v i omega| ≤ R k ell := by
        filter_upwards [hxBd, hvbd] with omega hx hv i
        exact ⟨hx _ _ _, hx _ _ _, hv i⟩
      have hco := @ambient_conditional_coefficient_norm_1876c224 Ω mOmega P hP H hH n r Z
        (x (j1 alpha) d1) (x (j2 alpha) d2) v delta (R k ell) hd.le (hR0 k ell)
        hZ (hx0 _ _) (hx0 _ _) hv0 hall hSecond s hs
      have hsym : ∀ᵐ omega ∂P, (Xi k c ell alpha beta omega).transpose = Xi k c ell alpha beta omega :=
        Filter.Eventually.of_forall hco.1
      rcases hsharp with heq | ⟨hs1, hz, hSigned⟩ | ⟨hs2, hSquared⟩
      · rw [heq]
        filter_upwards [hsym, hco.2.1] with omega hsym' hbd'
        exact ⟨hsym', hbd'⟩
      · have hvEq : ∀ᵐ omega ∂P, ∀ i : Fin n, v i omega = if ell = 0 then 1 else 0 := by
          filter_upwards [hz] with omega hz' i
          dsimp only [v]
          rw [hz' i, hrhoZero]
        by_cases hell : ell = 0
        · have hOne : ∀ᵐ omega ∂P, ∀ i : Fin n, v i omega = 1 := by simpa [hell] using hvEq
          have he := hco.2.2.2.1 hs1 hOne
          have hr1 : 1 ≤ R k ell := by
            have he := Real.exp_le_exp.2 (show 0 ≤ (k : ℝ) * t / h by positivity)
            simpa [R, hell, E] using he
          filter_upwards [hsym, he, hSigned] with omega hs' he' hsig
          refine ⟨hs', ?_⟩
          change Xi k c ell alpha beta omega = _ at he'
          rw [he']
          exact (hsig _ _).trans (by simpa using mul_le_mul_of_nonneg_left hr1 hm)
        · have hZero : ∀ᵐ omega ∂P, ∀ i : Fin n, v i omega = 0 := by simpa [hell] using hvEq
          have he := hco.2.2.2.2 hZero
          filter_upwards [hsym, he] with omega hs' he'
          refine ⟨hs', ?_⟩
          change Xi k c ell alpha beta omega = 0 at he'
          rw [he']
          have hzOp : opNorm (0 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
            unfold opNorm
            rw [map_zero]
            exact norm_zero
          rw [hzOp]
          exact mul_nonneg hm (hR0 k ell)
      · have hSq := hSquared.mono (fun omega hw => And.intro (hw (j1 alpha) d1) (hw (j2 alpha) d2))
        have hb := hco.2.2.1 hs2 m hm hSq
        filter_upwards [hsym, hb] with omega hs' hb'
        exact ⟨hs', hb'⟩
  have hSum1 (f : J → ℝ) : (∑ alpha : Fin 1 → J, f (alpha 0)) = ∑ j, f j := by
    exact (Equiv.funUnique (Fin 1) J).sum_comp f
  have hSum2 (f : J → J → ℝ) : (∑ alpha : Fin 2 → J, f (alpha 0) (alpha 1)) = ∑ j, ∑ l, f j l := by
    let e : (Fin 2 → J) ≃ J × J :=
      { toFun := fun alpha => (alpha 0, alpha 1)
        invFun := fun jl => ![jl.1, jl.2]
        left_inv := by intro alpha; funext i; fin_cases i <;> rfl
        right_inv := by intro jl; rfl }
    exact (e.sum_comp (fun jl => f jl.1 jl.2)).trans (Fintype.sum_prod_type _)
  let LHS := @pairedSum Ω mOmega n r s P F U Z D shift
  let RHS (m : ℝ) := C / sigma ^ 2 * m * h ^ (1 - (s : ℤ)) * kappa * L p
  have hResult (m : ℝ) (hm : 0 ≤ m)
      (hsharp : m = delta ^ s ∨ (s = 1 ∧ p1 m) ∨ (s = 2 ∧ p2 m)) : |LHS| ≤ RHS m := by
    let BB (i : Fin n) (omega : Ω) := Matrix.trace (Q (G omega) * outer (Z i omega))
    let XX (i : Fin n) (omega : Ω) := U omega + shift i omega
    have hsig0 : 0 ≤ (sigma ^ (2 : ℕ))⁻¹ := by positivity
    have hthree : C = 3 * Cstar := by dsimp only [C, Cstar]; ring
    rcases hs with hs1 | hs2
    · let d1 : Fin s := Fin.cast hs1.symm (0 : Fin 1)
      let T1 := T 1 (fun i alpha omega => x (alpha 0) d1 i omega)
      have h1 : |T1| ≤ Cstar * m * h * kappa * L p := by
        simpa only [T1, if_pos hs1] using hCoeffs 1 (Or.inl rfl) (fun alpha => alpha 0)
          (fun alpha => alpha 0) d1 d1 m hm hsharp
      have hT1 : T1 = ∑ i : Fin n, ∑ j : J, ∫ omega,
          BB i omega * x j d1 i omega * (F (XX i omega) * pi j (XX i omega)) ∂P := by
        dsimp only [T1, T, W, BB, XX]
        simp only [Fin.prod_univ_one]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => hSum1 (fun j => ∫ omega,
          BB i omega * x j d1 i omega * (F (XX i omega) * pi j (XX i omega)) ∂P))
      have hStein1 : LHS = -(sigma ^ (2 : ℕ))⁻¹ * h⁻¹ * T1 := by
        rw [hT1]
        exact (hStein.2.1 hs1).2
      have hcoef : 0 ≤ (sigma ^ (2 : ℕ))⁻¹ * h⁻¹ := by positivity
      have hC3 : Cstar ≤ C := by rw [hthree]; linarith
      calc
        |LHS| = (sigma ^ (2 : ℕ))⁻¹ * h⁻¹ * |T1| := by
          rw [hStein1, abs_mul, abs_mul, abs_neg, abs_of_nonneg hsig0, abs_of_nonneg (inv_nonneg.mpr hh.le)]
        _ ≤ (sigma ^ (2 : ℕ))⁻¹ * h⁻¹ * (Cstar * m * h * kappa * L p) :=
          mul_le_mul_of_nonneg_left h1 hcoef
        _ ≤ (sigma ^ (2 : ℕ))⁻¹ * h⁻¹ * (C * m * h * kappa * L p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 hm) hh.le) hk0) hL0) hcoef
        _ = RHS m := by
          dsimp only [RHS]
          rw [hs1]
          norm_num
          field_simp
    · let d1 : Fin s := Fin.cast hs2.symm (0 : Fin 2)
      let d2 : Fin s := Fin.cast hs2.symm (1 : Fin 2)
      let T21 := T 1 (fun i alpha omega => x (alpha 0) d1 i omega * x (alpha 0) d2 i omega)
      let T22 := T 2 (fun i alpha omega => x (alpha 0) d1 i omega * x (alpha 1) d2 i omega)
      have hs21 : s ≠ 1 := by omega
      have h21 : |T21| ≤ Cstar * m * h * kappa * L p := by
        simpa only [T21, if_neg hs21] using hCoeffs 1 (Or.inl rfl) (fun alpha => alpha 0)
          (fun alpha => alpha 0) d1 d2 m hm hsharp
      have h22 : |T22| ≤ Cstar * m * h * kappa * L p := by
        simpa only [T22, if_neg hs21] using hCoeffs 2 (Or.inr rfl) (fun alpha => alpha 0)
          (fun alpha => alpha 1) d1 d2 m hm hsharp
      have hT21 : T21 = ∑ i : Fin n, ∑ j : J, ∫ omega,
          BB i omega * x j d1 i omega * x j d2 i omega * (F (XX i omega) * pi j (XX i omega)) ∂P := by
        dsimp only [T21, T, W, BB, XX]
        simp only [Fin.prod_univ_one, mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => hSum1 (fun j => ∫ omega,
          BB i omega * (x j d1 i omega * (x j d2 i omega * (F (XX i omega) * pi j (XX i omega)))) ∂P))
      have hT22 : T22 = ∑ i : Fin n, ∑ j : J, ∑ l : J, ∫ omega,
          BB i omega * x j d1 i omega * x l d2 i omega *
            (F (XX i omega) * pi j (XX i omega) * pi l (XX i omega)) ∂P := by
        dsimp only [T22, T, W, BB, XX]
        simp only [Fin.prod_univ_two, mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => hSum2 (fun j l => ∫ omega,
          BB i omega * (x j d1 i omega * (x l d2 i omega *
            (F (XX i omega) * (pi j (XX i omega) * pi l (XX i omega))))) ∂P))
      have hStein2 : LHS = (sigma ^ (2 : ℕ))⁻¹ * (h ^ (2 : ℕ))⁻¹ * (2 * T22 - T21) := by
        rw [hT21, hT22]
        exact (hStein.2.2 hs2).2.2
      have hcomb : |2 * T22 - T21| ≤ C * m * h * kappa * L p := by
        calc
          _ ≤ |2 * T22| + |T21| := abs_sub _ _
          _ = 2 * |T22| + |T21| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ _ := by rw [hthree]; linarith
      have hcoef : 0 ≤ (sigma ^ (2 : ℕ))⁻¹ * (h ^ (2 : ℕ))⁻¹ := by positivity
      calc
        |LHS| = (sigma ^ (2 : ℕ))⁻¹ * (h ^ (2 : ℕ))⁻¹ * |2 * T22 - T21| := by
          rw [hStein2, abs_mul, abs_of_nonneg hcoef]
        _ ≤ (sigma ^ (2 : ℕ))⁻¹ * (h ^ (2 : ℕ))⁻¹ * (C * m * h * kappa * L p) :=
          mul_le_mul_of_nonneg_left hcomb hcoef
        _ = RHS m := by
          dsimp only [RHS]
          rw [hs2]
          norm_num
          field_simp
  change |LHS| ≤ RHS (delta ^ s) ∧
    (s = 1 → ∀ m : ℝ, 0 ≤ m → _ → _ → |LHS| ≤ RHS m) ∧
    (s = 2 → ∀ m : ℝ, 0 ≤ m → p2 m → |LHS| ≤ RHS m)
  refine ⟨hResult _ (pow_nonneg hd.le _) (Or.inl rfl), ?_, ?_⟩
  · intro hs1 m hm hzero hSigned
    exact hResult m hm (Or.inr (Or.inl ⟨hs1, hzero, hSigned⟩))
  · intro hs2 m hm hSquared
    exact hResult m hm (Or.inr (Or.inr ⟨hs2, hSquared⟩))
  /- @proof-region region.root.62e41a8f9a68 end -/

end

end Statlib.Imported

