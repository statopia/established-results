import Lean
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.Vocabulary
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.Base
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.ProvedNodes.Node_570950928_01f471bb_8e5eb503

namespace PaperProofTasks.job_099925c1_5dbe_4a98_9581_06e544a15ec2

open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_099925c1_5dbe_4a98_9581_06e544a15ec2.Statlib.Imported

open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem squared_loss_layer_cake_bound_fc8220c4 : ∀ (p : ℕ) (chi : Set (Fin p → ℝ)) (hchi : MeasurableSet chi)
    (μ : Measure (Covariate p chi)) (hmu : IsProbabilityMeasure μ)
    (L : ℝ) (hL : 0 < L)
    (sigma : ℝ) (hsigma : 0 < sigma)
    (c : ℝ) (hc : 8 ≤ c)
    (a : ℝ) (ha0 : 0 < a) (ha : a ≤ (1 : ℝ) / 192)
    (d : ℝ) (hd : 0 < d)
    (n : ℕ) (hn1 : 1 ≤ n) (hneven : Even n)
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps : eps ≤ (1 : ℝ) / 64)
    (F : Set (Func p chi))
    (hF : ∀ f ∈ F, Measurable f ∧ MemLp f 2 μ)
    (hstar : IsStarShaped F)
    (hbern : BernsteinMoment μ L F)
    (hdiam : IsFiniteL2Diameter μ F d)
    (Nstar : ℕ) (hJ : IsJStar μ F L sigma a c d n Nstar)
    (T : PackingTree (Func p chi))
    (hT : IsPackingTreeUpTo μ F d c Nstar T)
    (est : ObsSample p chi n → Func p chi)
    (halg : IsAlgorithm2Output μ L sigma a c eps d Nstar T est)
    (hmeas : MeasurableEstimatorIntoF F Nstar T est)
    (fstar : Func p chi) (hfstar : fstar ∈ F)
    (PxiX : Measure (ℝ × Covariate p chi))
    (hPxi : IsAdmissibleNoiseLaw μ sigma PxiX)
    (Q : Measure (ObsSample p chi n × ObsSample p chi n))
    (hQ : IsStrongAdversary eps fstar PxiX Q)
    (b : ℝ) (hb : 0 < b)
    (hb_furnished : b = Classical.choose
      (PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.paper_69a0ee5d99834c55ace141d18e44b847
        a ha0 ha L hL sigma hsigma c (by linarith : (3 : ℝ) ≤ c / 2 - 1))),
    (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
      ENNReal.ofReal ((l2Dist μ (est q.2) fstar) ^ 2) ∂Q).toReal
      ≤ (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) ^ 2
        * (1 + (64 : ℝ) / Real.log 2)
        * (etaSeq L sigma a c d
            (max (1 : ℕ) (((Finset.range (Nstar + 1)).filter
              (fun k : ℕ => 2 ≤ k ∧
                eps ≤ b * (deltaSeq d c k) ^ 2 / (L + sigma ^ 2))).sup
              (fun k : ℕ => k)))) ^ 2 := by
  /- @proof-region region.target-node.session.4f62e8c6e4e28432 begin -/
  intro p chi hchi μ hmu L hL sigma hsigma c hc a ha0 ha d hd n hn1 hneven
    eps heps0 heps F hF hstar hbern hdiam Nstar hJ T hT est halg hmeas
    fstar hfstar PxiX hPxi Q hQ b hb hb_furnished
  let J : ℕ := max (1 : ℕ) (((Finset.range (Nstar + 1)).filter
      (fun k : ℕ => 2 ≤ k ∧
        eps ≤ b * (deltaSeq d c k) ^ 2 / (L + sigma ^ 2))).sup
      (fun k : ℕ => k))
  let kappa : ℝ := ((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)
  let Y : ObsSample p chi n × ObsSample p chi n → ℝ :=
    fun q => l2Dist μ (est q.2) fstar
  have hY_nonneg : ∀ q, 0 ≤ Y q := fun q => Real.sqrt_nonneg _
  haveI hQprob : IsProbabilityMeasure Q := hQ.1
  have hY_meas : Measurable Y := by
    classical
    have hfun : Y = fun q : ObsSample p chi n × ObsSample p chi n =>
        ∑ f ∈ nodesUpTo T Nstar,
          if est q.2 = f then l2Dist μ f fstar else 0 := by
      funext q
      have hmem := hmeas.2.1 q.2
      rw [Finset.sum_eq_single (est q.2)]
      · simp [Y]
      · intro g _ hg
        simp [eq_comm, hg]
      · intro hnot
        exact (hnot hmem).elim
    rw [hfun]
    refine Finset.measurable_sum (nodesUpTo T Nstar) (fun f hf => ?_)
    have hset : MeasurableSet
        {q : ObsSample p chi n × ObsSample p chi n | est q.2 = f} :=
      (hmeas.2.2 f hf).preimage measurable_snd
    exact Measurable.ite hset measurable_const measurable_const
  have hY_le_d : ∀ q, Y q ≤ d := by
    intro q
    have hmem : Y q ∈ pairwiseL2Distances μ F :=
      ⟨est q.2, hmeas.1 q.2, fstar, hfstar, rfl⟩
    rw [hdiam.2.1]
    exact le_csSup hdiam.1 hmem
  have hLsigma : 0 < L + sigma ^ 2 := by positivity
  have hcpos : 0 < c := by linarith
  have hsqrt_coeff_pos : 0 < Real.sqrt (a / (L + sigma ^ 2)) :=
    Real.sqrt_pos.mpr (div_pos ha0 hLsigma)
  have hdelta_pos : ∀ j : ℕ, 0 < deltaSeq d c j := by
    intro j
    unfold deltaSeq localScale
    exact div_pos (div_pos (mul_pos (by norm_num) hd)
      (pow_pos (by norm_num) _)) hcpos
  have heta_pos : ∀ j : ℕ, 0 < etaSeq L sigma a c d j := by
    intro j
    unfold etaSeq
    exact mul_pos hsqrt_coeff_pos (hdelta_pos j)
  have hkappa_pos : 0 < kappa := by
    dsimp only [kappa]
    exact mul_pos (by linarith)
      (Real.sqrt_pos.mpr (div_pos hLsigma ha0))
  have hJ_le_Nstar : J ≤ Nstar := by
    dsimp only [J]
    apply max_le hJ.1
    apply Finset.sup_le
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    omega
  have hdelta_anti : ∀ j N : ℕ, 1 ≤ j → j ≤ N →
      deltaSeq d c N ≤ deltaSeq d c j := by
    intro j N hj1 hjN
    have hp : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ (N - 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right hjN 1)
    unfold deltaSeq localScale
    have h1 : (2 * d) / (2 : ℝ) ^ (N - 1) ≤
        (2 * d) / (2 : ℝ) ^ (j - 1) := by
      exact div_le_div_of_nonneg_left (by positivity)
        (pow_pos (by norm_num) _) hp
    exact div_le_div_of_nonneg_right h1 hcpos.le
  have heta_anti : ∀ j N : ℕ, 1 ≤ j → j ≤ N →
      etaSeq L sigma a c d N ≤ etaSeq L sigma a c d j := by
    intro j N hj1 hjN
    exact mul_le_mul_of_nonneg_left (hdelta_anti j N hj1 hjN) hsqrt_coeff_pos.le
  change (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
      ENNReal.ofReal ((Y q) ^ 2) ∂Q).toReal ≤
    (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) ^ 2
      * (1 + (64 : ℝ) / Real.log 2)
      * (etaSeq L sigma a c d J) ^ 2
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hJone : J = 1
  · have hsqrt_mul :
        Real.sqrt ((L + sigma ^ 2) / a) * Real.sqrt (a / (L + sigma ^ 2)) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hLsigma.le ha0.le)]
      have hmul : ((L + sigma ^ 2) / a) * (a / (L + sigma ^ 2)) = 1 := by
        field_simp [ha0.ne', hLsigma.ne']
      rw [hmul, Real.sqrt_one]
    have heta1_eq : etaSeq L sigma a c d 1 =
        Real.sqrt (a / (L + sigma ^ 2)) * (2 * d / c) := by
      simp [etaSeq, deltaSeq, localScale]
    have hkappa_eta1 : kappa * etaSeq L sigma a c d 1 = d * (1 + 3 * c) / c := by
      calc
        kappa * etaSeq L sigma a c d 1
            = (((1 + 3 * c) / 2) * Real.sqrt ((L + sigma ^ 2) / a)) *
                (Real.sqrt (a / (L + sigma ^ 2)) * (2 * d / c)) := by
              rw [heta1_eq]
        _ = ((1 + 3 * c) / 2) *
              (Real.sqrt ((L + sigma ^ 2) / a) *
                Real.sqrt (a / (L + sigma ^ 2))) * (2 * d / c) := by
              ring
        _ = ((1 + 3 * c) / 2) * 1 * (2 * d / c) := by rw [hsqrt_mul]
        _ = d * (1 + 3 * c) / c := by
              field_simp [hcpos.ne']
    have hcoef_ge : (1 : ℝ) ≤ (1 + 3 * c) / c := by
      rw [le_div_iff₀ hcpos]
      nlinarith
    have hd_le_kappa_eta1 : d ≤ kappa * etaSeq L sigma a c d 1 := by
      rw [hkappa_eta1]
      calc
        d = d * 1 := by ring
        _ ≤ d * ((1 + 3 * c) / c) :=
              mul_le_mul_of_nonneg_left hcoef_ge hd.le
        _ = d * (1 + 3 * c) / c := by ring
    have hsq_le : ∀ q, (Y q) ^ 2 ≤
        (kappa * etaSeq L sigma a c d 1) ^ 2 := by
      intro q
      exact pow_le_pow_left₀ (hY_nonneg q)
        ((hY_le_d q).trans hd_le_kappa_eta1) 2
    have hlin_le :
        (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
          ENNReal.ofReal ((Y q) ^ 2) ∂Q) ≤
          ENNReal.ofReal ((kappa * etaSeq L sigma a c d 1) ^ 2) := by
      calc
        (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
            ENNReal.ofReal ((Y q) ^ 2) ∂Q)
            ≤ ∫⁻ q : ObsSample p chi n × ObsSample p chi n,
                ENNReal.ofReal ((kappa * etaSeq L sigma a c d 1) ^ 2) ∂Q := by
              exact lintegral_mono (fun q => ENNReal.ofReal_le_ofReal (hsq_le q))
        _ = ENNReal.ofReal ((kappa * etaSeq L sigma a c d 1) ^ 2) := by
              simp
    have hEto :
        (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
          ENNReal.ofReal ((Y q) ^ 2) ∂Q).toReal ≤
          (kappa * etaSeq L sigma a c d 1) ^ 2 := by
      calc
        (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
            ENNReal.ofReal ((Y q) ^ 2) ∂Q).toReal
            ≤ (ENNReal.ofReal ((kappa * etaSeq L sigma a c d 1) ^ 2)).toReal := by
              exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le
        _ = (kappa * etaSeq L sigma a c d 1) ^ 2 :=
              ENNReal.toReal_ofReal (sq_nonneg _)
    have hfac_ge : (1 : ℝ) ≤ 1 + (64 : ℝ) / Real.log 2 := by
      have hpos : 0 < (64 : ℝ) / Real.log 2 :=
        div_pos (by norm_num) hlogpos
      linarith
    have hsq_prod_nonneg : 0 ≤ kappa ^ 2 * (etaSeq L sigma a c d 1) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have htarget :
        (kappa * etaSeq L sigma a c d 1) ^ 2 ≤
          (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) ^ 2
            * (1 + (64 : ℝ) / Real.log 2)
            * (etaSeq L sigma a c d 1) ^ 2 := by
      calc
        (kappa * etaSeq L sigma a c d 1) ^ 2 =
            kappa ^ 2 * (etaSeq L sigma a c d 1) ^ 2 := by ring
        _ ≤ kappa ^ 2 * (etaSeq L sigma a c d 1) ^ 2 *
              (1 + (64 : ℝ) / Real.log 2) := by
              simpa [mul_assoc] using
                mul_le_mul_of_nonneg_left hfac_ge hsq_prod_nonneg
        _ = (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) ^ 2
              * (1 + (64 : ℝ) / Real.log 2)
              * (etaSeq L sigma a c d 1) ^ 2 := by
              dsimp only [kappa]
              ring
    simpa [hJone] using hEto.trans htarget
  · have hJge2 : 2 ≤ J := by omega
    have hNstar_ge2 : 2 ≤ Nstar := le_trans hJge2 hJ_le_Nstar
    have hJcondN : JStarCondition μ F L sigma a c d n Nstar :=
      hJ.2.2.resolve_left (by omega)
    have hEReal_lt :
        ((Real.log 2 : ℝ) : EReal) <
          (((n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2 : ℝ) : EReal) := by
      exact lt_of_le_of_lt (le_max_right _ _) hJcondN.2
    have hlog_lt_N : Real.log 2 <
        (n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2 :=
      EReal.coe_lt_coe_iff.mp hEReal_lt
    have hetaN_le_J : etaSeq L sigma a c d Nstar ≤ etaSeq L sigma a c d J :=
      heta_anti J Nstar (by omega) hJ_le_Nstar
    have hlog_lt_J : Real.log 2 <
        (n : ℝ) * (etaSeq L sigma a c d J) ^ 2 := by
      have hsq_le : (etaSeq L sigma a c d Nstar) ^ 2 ≤
          (etaSeq L sigma a c d J) ^ 2 :=
        pow_le_pow_left₀ (heta_pos Nstar).le hetaN_le_J 2
      have hn_nonneg : (0 : ℝ) ≤ n := by positivity
      exact lt_of_lt_of_le hlog_lt_N
        (mul_le_mul_of_nonneg_left hsq_le hn_nonneg)
    let tau : ℝ := kappa * etaSeq L sigma a c d J
    have htau_pos : 0 < tau := mul_pos hkappa_pos (heta_pos J)
    let layerF : ℝ → ENNReal := fun t =>
      Q {q : ObsSample p chi n × ObsSample p chi n | t ≤ Y q} * ENNReal.ofReal t
    have hlayer :
        (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
            ENNReal.ofReal ((Y q) ^ 2) ∂Q) =
          (2 : ENNReal) *
            ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), layerF t ∂volume := by
      have h := MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul Q
        (Filter.Eventually.of_forall hY_nonneg) hY_meas.aemeasurable
        (p := 2) (by norm_num)
      norm_num at h
      simpa [layerF, Real.rpow_one] using h
    have hsplit :
        (∫⁻ t : ℝ in Set.Ioi (0 : ℝ), layerF t ∂volume) =
          (∫⁻ t : ℝ in Set.Ioc (0 : ℝ) tau, layerF t ∂volume) +
            (∫⁻ t : ℝ in Set.Ioi tau, layerF t ∂volume) := by
      have hunion : Set.Ioc (0 : ℝ) tau ∪ Set.Ioi tau = Set.Ioi (0 : ℝ) := by
        ext t
        simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · rintro (⟨h0, _⟩ | hτ)
          · exact h0
          · linarith
        · intro h0
          by_cases ht : t ≤ tau
          · exact Or.inl ⟨h0, ht⟩
          · exact Or.inr (lt_of_not_ge ht)
      rw [← hunion]
      refine MeasureTheory.lintegral_union (measurableSet_Ioi) ?_
      rw [Set.disjoint_left]
      intro t ht1 ht2
      exact (not_lt_of_ge ht1.2) ht2
    have hQle1 : ∀ s : Set (ObsSample p chi n × ObsSample p chi n), Q s ≤ 1 := by
      intro s
      have h := measure_mono (μ := Q) (Set.subset_univ s)
      simpa using h
    have hlow_cmp :
        (∫⁻ t : ℝ in Set.Ioc (0 : ℝ) tau, layerF t ∂volume) ≤
          ∫⁻ t : ℝ in Set.Ioc (0 : ℝ) tau, ENNReal.ofReal t ∂volume := by
      apply MeasureTheory.setLIntegral_mono ENNReal.measurable_ofReal
      intro t ht
      have hsetle := hQle1 {q : ObsSample p chi n × ObsSample p chi n | t ≤ Y q}
      calc
        layerF t = Q {q : ObsSample p chi n × ObsSample p chi n | t ≤ Y q}
              * ENNReal.ofReal t := rfl
        _ ≤ 1 * ENNReal.ofReal t :=
              mul_le_mul_of_nonneg_right hsetle (zero_le _)
        _ = ENNReal.ofReal t := one_mul _
    have hlow_eq :
        (∫⁻ t : ℝ in Set.Ioc (0 : ℝ) tau, ENNReal.ofReal t ∂volume) =
          ENNReal.ofReal (tau ^ 2 / 2) := by
      have hint_on : IntegrableOn (fun t : ℝ => t) (Set.Ioc (0 : ℝ) tau) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le htau_pos.le).mp
          intervalIntegral.intervalIntegrable_id
      have hint : Integrable (fun t : ℝ => t)
          (volume.restrict (Set.Ioc (0 : ℝ) tau)) := by
        simpa only [MeasureTheory.IntegrableOn] using hint_on
      have hnonneg_ae : (fun _ : ℝ => (0 : ℝ)) ≤ᶠ[ae (volume.restrict (Set.Ioc (0 : ℝ) tau))]
          (fun t : ℝ => t) := by
        change ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) tau)), (0 : ℝ) ≤ t
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall (fun t ht => le_of_lt ht.1)
      have hEq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (μ := volume.restrict (Set.Ioc (0 : ℝ) tau)) hint hnonneg_ae
      rw [← hEq]
      have hInt : (∫ t : ℝ in Set.Ioc (0 : ℝ) tau, t ∂volume) = tau ^ 2 / 2 := by
        rw [← intervalIntegral.integral_of_le htau_pos.le]
        simpa using integral_id (a := (0 : ℝ)) (b := tau)
      rw [hInt]
    have hlow_bound :
        (∫⁻ t : ℝ in Set.Ioc (0 : ℝ) tau, layerF t ∂volume) ≤
          ENNReal.ofReal (tau ^ 2 / 2) := by
      rw [← hlow_eq]
      exact hlow_cmp
    let bexp : ℝ := (n : ℝ) / (8 * kappa ^ 2)
    have hnpos_nat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn1
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hnpos_nat
    have hkappasq_pos : 0 < kappa ^ 2 := sq_pos_of_ne_zero hkappa_pos.ne'
    have hbexp_pos : 0 < bexp := by
      dsimp only [bexp]
      exact div_pos hnpos (mul_pos (by norm_num) hkappasq_pos)
    have hexp_eq : ∀ t : ℝ,
        (n : ℝ) * (t / kappa) ^ 2 / 8 = bexp * t ^ 2 := by
      intro t
      dsimp only [bexp]
      field_simp [hkappa_pos.ne']
    have htail_bound : ∀ t : ℝ, tau < t →
        Q {q : ObsSample p chi n × ObsSample p chi n | t ≤ Y q}
          ≤ ENNReal.ofReal (8 * Real.exp (-(bexp * t ^ 2))) := by
      intro t ht
      have hxge : etaSeq L sigma a c d J ≤ t / kappa := by
        rw [le_div_iff₀ hkappa_pos]
        have htau_lt : kappa * etaSeq L sigma a c d J < t := ht
        nlinarith
      have hcont := continuous_tail_bound_01f471bb
        p chi hchi μ hmu L hL sigma hsigma c hc a ha0 ha d hd n hn1 hneven
        eps heps0 heps F hF hstar hbern hdiam Nstar hJ T hT est halg hmeas
        fstar hfstar PxiX hPxi Q hQ b hb hb_furnished (t / kappa) hxge
      have hmuldiv : kappa * (t / kappa) = t := by
        field_simp [hkappa_pos.ne']
      have hset :
          {q : ObsSample p chi n × ObsSample p chi n |
              kappa * (t / kappa) ≤ l2Dist μ (est q.2) fstar}
            = {q : ObsSample p chi n × ObsSample p chi n | t ≤ Y q} := by
        ext q
        simp [Y, hmuldiv]
      have hreal :
          Q.real {q : ObsSample p chi n × ObsSample p chi n | t ≤ Y q} ≤
            8 * Real.exp (-(bexp * t ^ 2)) := by
        have hraw : Q.real
            {q : ObsSample p chi n × ObsSample p chi n |
              kappa * (t / kappa) ≤ l2Dist μ (est q.2) fstar}
            ≤ 8 * Real.exp (-((n : ℝ) * (t / kappa) ^ 2 / 8)) := by
          simpa using hcont
        simpa [hset, hexp_eq t] using hraw
      have hQfin : Q {q : ObsSample p chi n × ObsSample p chi n | t ≤ Y q} ≠ ⊤ :=
        measure_ne_top Q _
      rw [← ENNReal.ofReal_toReal hQfin]
      exact ENNReal.ofReal_le_ofReal hreal
    have hF_up_le : ∀ t : ℝ, t ∈ Set.Ioi tau →
        layerF t ≤ ENNReal.ofReal (8 * t * Real.exp (-(bexp * t ^ 2))) := by
      intro t ht
      have hq := htail_bound t ht
      have h8_nonneg : 0 ≤ 8 * Real.exp (-(bexp * t ^ 2)) := by positivity
      have hmulof :
          ENNReal.ofReal (8 * Real.exp (-(bexp * t ^ 2))) * ENNReal.ofReal t =
            ENNReal.ofReal (8 * t * Real.exp (-(bexp * t ^ 2))) := by
        rw [← ENNReal.ofReal_mul h8_nonneg]
        congr 1
        ring
      calc
        layerF t = Q {q : ObsSample p chi n × ObsSample p chi n | t ≤ Y q}
              * ENNReal.ofReal t := rfl
        _ ≤ ENNReal.ofReal (8 * Real.exp (-(bexp * t ^ 2)))
              * ENNReal.ofReal t :=
              mul_le_mul_of_nonneg_right hq (zero_le _)
        _ = ENNReal.ofReal (8 * t * Real.exp (-(bexp * t ^ 2))) := hmulof
    let fU : ℝ → ℝ := fun t => 8 * t * Real.exp (-(bexp * t ^ 2))
    have hfU_cont : Continuous fU := by
      dsimp only [fU]
      fun_prop
    have hfU_global : Integrable fU volume := by
      simpa [fU, mul_assoc] using
        (integrable_mul_exp_neg_mul_sq (b := bexp) hbexp_pos).const_mul 8
    have hfU_on : IntegrableOn fU (Set.Ioi tau) volume :=
      hfU_global.integrableOn
    have hfU_int : Integrable fU (volume.restrict (Set.Ioi tau)) := by
      simpa only [MeasureTheory.IntegrableOn] using hfU_on
    have hfU_nonneg_ae : (fun _ : ℝ => (0 : ℝ)) ≤ᶠ[ae (volume.restrict (Set.Ioi tau))]
        fU := by
      change ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi tau)), (0 : ℝ) ≤ fU t
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      apply Filter.Eventually.of_forall
      intro t ht
      have htpos : 0 < t := lt_trans htau_pos ht
      dsimp only [fU]
      exact (mul_pos (mul_pos (by norm_num) htpos) (Real.exp_pos _)).le
    have hup_cmp :
        (∫⁻ t : ℝ in Set.Ioi tau, layerF t ∂volume) ≤
          ENNReal.ofReal (∫ t : ℝ in Set.Ioi tau, fU t ∂volume) := by
      have hcmp :
          (∫⁻ t : ℝ in Set.Ioi tau, layerF t ∂volume) ≤
            ∫⁻ t : ℝ in Set.Ioi tau, ENNReal.ofReal (fU t) ∂volume := by
        apply MeasureTheory.setLIntegral_mono
          (ENNReal.measurable_ofReal.comp hfU_cont.measurable)
        intro t ht
        exact hF_up_le t ht
      have hEq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (μ := volume.restrict (Set.Ioi tau)) hfU_int hfU_nonneg_ae
      exact hcmp.trans (by rw [hEq])
    have hIntU :
        (∫ t : ℝ in Set.Ioi tau, fU t) =
          4 / bexp * Real.exp (-(bexp * tau ^ 2)) := by
      let G : ℝ → ℝ := fun t => -(4 / bexp) * Real.exp (-(bexp * t ^ 2))
      have hG_deriv : ∀ t : ℝ, HasDerivAt G (fU t) t := by
        intro t
        dsimp only [G, fU]
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have hpoly : HasDerivAt (fun y : ℝ => -(bexp * y ^ 2))
            ((-bexp) * (2 * t)) t := by
          have h := hsq.const_mul (-bexp)
          simpa [neg_mul] using h
        have hexp := (Real.hasDerivAt_exp (-(bexp * t ^ 2))).comp t hpoly
        have hexp' : HasDerivAt (fun x : ℝ => Real.exp (-(bexp * x ^ 2)))
            (Real.exp (-(bexp * t ^ 2)) * ((-bexp) * (2 * t))) t := by
          simpa [Function.comp_def] using hexp
        have hconst := hexp'.const_mul (-(4 / bexp))
        have hderiv_eq :
            (4 / bexp) *
                (Real.exp (-(bexp * t ^ 2)) * (bexp * (2 * t))) =
              8 * t * Real.exp (-(bexp * t ^ 2)) := by
          field_simp [hbexp_pos.ne']
          try ring
        simpa [hderiv_eq] using hconst
      have hsq_atTop : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
        Filter.tendsto_pow_atTop (by norm_num)
      have hneg_sq : Tendsto (fun x : ℝ => -(x ^ 2)) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp hsq_atTop
      have hpoly_atBot : Tendsto (fun x : ℝ => -bexp * x ^ 2) atTop atBot := by
        have h := Filter.Tendsto.const_mul_atBot hbexp_pos hneg_sq
        convert h using 1
        ext x
        ring
      have hexp_atBot : Tendsto (fun x : ℝ => Real.exp (-bexp * x ^ 2)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hpoly_atBot
      have htendG : Tendsto G atTop (nhds 0) := by
        have h := hexp_atBot.const_mul (-(4 / bexp))
        simpa [G] using h
      have hmain := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
        (f := G) (f' := fU) (a := tau) (m := 0)
        (fun x _ => hG_deriv x) hfU_on htendG
      simpa [G] using hmain
    let Eexp : ℝ := Real.exp (-(bexp * tau ^ 2))
    have hup_bound :
        (∫⁻ t : ℝ in Set.Ioi tau, layerF t ∂volume) ≤
          ENNReal.ofReal (4 / bexp * Eexp) := by
      simpa [Eexp, hIntU] using hup_cmp
    have hI_bound :
        (∫⁻ t : ℝ in Set.Ioi (0 : ℝ), layerF t ∂volume) ≤
          ENNReal.ofReal (tau ^ 2 / 2) +
            ENNReal.ofReal (4 / bexp * Eexp) := by
      calc
        (∫⁻ t : ℝ in Set.Ioi (0 : ℝ), layerF t ∂volume)
            = (∫⁻ t : ℝ in Set.Ioc (0 : ℝ) tau, layerF t ∂volume) +
                (∫⁻ t : ℝ in Set.Ioi tau, layerF t ∂volume) := hsplit
        _ ≤ ENNReal.ofReal (tau ^ 2 / 2) +
              ENNReal.ofReal (4 / bexp * Eexp) :=
              add_le_add hlow_bound hup_bound
    have hA_nonneg : 0 ≤ tau ^ 2 / 2 := by positivity
    have hB_nonneg : 0 ≤ 4 / bexp * Eexp := by
      dsimp only [Eexp]
      exact mul_nonneg (div_nonneg (by norm_num) hbexp_pos.le) (Real.exp_pos _).le
    have hE_le :
        (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
            ENNReal.ofReal ((Y q) ^ 2) ∂Q) ≤
          ENNReal.ofReal
            (2 * (tau ^ 2 / 2 + 4 / bexp * Eexp)) := by
      rw [hlayer]
      calc
        (2 : ENNReal) * (∫⁻ t : ℝ in Set.Ioi (0 : ℝ), layerF t ∂volume)
            ≤ (2 : ENNReal) *
                (ENNReal.ofReal (tau ^ 2 / 2) +
                  ENNReal.ofReal (4 / bexp * Eexp)) :=
              mul_le_mul_of_nonneg_left hI_bound (zero_le _)
        _ = ENNReal.ofReal (2 * (tau ^ 2 / 2 + 4 / bexp * Eexp)) := by
              rw [← ENNReal.ofReal_add hA_nonneg hB_nonneg]
              norm_num
    have hE_real_le :
        (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
            ENNReal.ofReal ((Y q) ^ 2) ∂Q).toReal ≤
          2 * (tau ^ 2 / 2 + 4 / bexp * Eexp) := by
      have hRHS_nonneg : 0 ≤ 2 * (tau ^ 2 / 2 + 4 / bexp * Eexp) := by
        positivity
      calc
        (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
            ENNReal.ofReal ((Y q) ^ 2) ∂Q).toReal
            ≤ (ENNReal.ofReal
                (2 * (tau ^ 2 / 2 + 4 / bexp * Eexp))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_le
        _ = 2 * (tau ^ 2 / 2 + 4 / bexp * Eexp) :=
              ENNReal.toReal_ofReal hRHS_nonneg
    have h8_over_bexp : (8 : ℝ) / bexp = 64 * kappa ^ 2 / (n : ℝ) := by
      dsimp only [bexp]
      field_simp [hnpos.ne', hkappasq_pos.ne']
      try ring
    have hE_real_le' :
        (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
            ENNReal.ofReal ((Y q) ^ 2) ∂Q).toReal ≤
          tau ^ 2 + (8 / bexp) * Eexp := by
      calc
        (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
            ENNReal.ofReal ((Y q) ^ 2) ∂Q).toReal
            ≤ 2 * (tau ^ 2 / 2 + 4 / bexp * Eexp) := hE_real_le
        _ = tau ^ 2 + (8 / bexp) * Eexp := by ring
    have hE_real_le'' :
        (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
            ENNReal.ofReal ((Y q) ^ 2) ∂Q).toReal ≤
          tau ^ 2 + (64 * kappa ^ 2 / (n : ℝ)) * Eexp := by
      calc
        _ ≤ tau ^ 2 + (8 / bexp) * Eexp := hE_real_le'
        _ = tau ^ 2 + (64 * kappa ^ 2 / (n : ℝ)) * Eexp := by rw [h8_over_bexp]
    have hEexp_le_one : Eexp ≤ 1 := by
      dsimp only [Eexp]
      have harg : -(bexp * tau ^ 2) ≤ 0 := by
        have hmul_nonneg : 0 ≤ bexp * tau ^ 2 :=
          mul_nonneg hbexp_pos.le (sq_nonneg tau)
        linarith
      simpa using Real.exp_le_exp.mpr harg
    have hInv_le : (1 : ℝ) / (n : ℝ) ≤
        (etaSeq L sigma a c d J) ^ 2 / Real.log 2 := by
      have hlt : (1 : ℝ) / (n : ℝ) <
          (etaSeq L sigma a c d J) ^ 2 / Real.log 2 := by
        rw [div_lt_div_iff₀ hnpos hlogpos]
        simpa [mul_comm] using hlog_lt_J
      exact le_of_lt hlt
    have h64k_nonneg : 0 ≤ 64 * kappa ^ 2 := by positivity
    have hterm_le : (64 * kappa ^ 2 / (n : ℝ)) * Eexp ≤
        64 * kappa ^ 2 * ((etaSeq L sigma a c d J) ^ 2 / Real.log 2) := by
      have hstep1 : (64 * kappa ^ 2 / (n : ℝ)) * Eexp ≤
          (64 * kappa ^ 2 / (n : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hEexp_le_one
          (div_nonneg h64k_nonneg hnpos.le)
      have hstep2 : (64 * kappa ^ 2 / (n : ℝ)) * 1 ≤
          64 * kappa ^ 2 * ((etaSeq L sigma a c d J) ^ 2 / Real.log 2) := by
        have h := mul_le_mul_of_nonneg_left hInv_le h64k_nonneg
        calc
          (64 * kappa ^ 2 / (n : ℝ)) * 1 = (64 * kappa ^ 2) * (1 / (n : ℝ)) := by
            ring
          _ ≤ 64 * kappa ^ 2 *
                ((etaSeq L sigma a c d J) ^ 2 / Real.log 2) := h
      exact hstep1.trans hstep2
    have htau_sq : tau ^ 2 = kappa ^ 2 * (etaSeq L sigma a c d J) ^ 2 := by
      dsimp only [tau]
      ring
    have hbound_final :
        tau ^ 2 + (64 * kappa ^ 2 / (n : ℝ)) * Eexp ≤
          ((1 + 3 * c) / (2 : ℝ) * Real.sqrt ((L + sigma ^ 2) / a)) ^ 2
            * (1 + (64 : ℝ) / Real.log 2)
            * (etaSeq L sigma a c d J) ^ 2 := by
      calc
        tau ^ 2 + (64 * kappa ^ 2 / (n : ℝ)) * Eexp
            ≤ tau ^ 2 +
                64 * kappa ^ 2 *
                  ((etaSeq L sigma a c d J) ^ 2 / Real.log 2) :=
              add_le_add (le_refl (tau ^ 2)) hterm_le
        _ = kappa ^ 2 * (etaSeq L sigma a c d J) ^ 2 +
              64 * kappa ^ 2 *
                ((etaSeq L sigma a c d J) ^ 2 / Real.log 2) := by
              rw [htau_sq]
        _ = ((1 + 3 * c) / (2 : ℝ) *
                Real.sqrt ((L + sigma ^ 2) / a)) ^ 2
              * (1 + (64 : ℝ) / Real.log 2)
              * (etaSeq L sigma a c d J) ^ 2 := by
              dsimp only [kappa]
              ring
    exact hE_real_le''.trans hbound_final
  /- @proof-region region.target-node.session.4f62e8c6e4e28432 end -/

end

end Statlib.Imported

