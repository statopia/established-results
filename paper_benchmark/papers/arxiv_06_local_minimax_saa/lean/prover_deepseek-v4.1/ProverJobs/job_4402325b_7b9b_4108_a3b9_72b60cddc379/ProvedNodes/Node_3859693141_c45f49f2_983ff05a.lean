import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2622946452_7978d42f_116b99bd

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem gaussian_sample_residual_averaging_c45f49f2 : ∀ (d n : ℕ) (hn : 0 < n)
    (mu : Vec d)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (phi : (Fin n → Vec d) → ℝ)
    (hphi_meas : Measurable phi)
    (C : ℝ)
    (hphi_bound : ∀ x : Fin n → Vec d, |phi x| ≤ C),
    ∃ Psi : Vec d → ℝ,
      Measurable Psi ∧
      (∀ y : Vec d, |Psi y| ≤ C) ∧
      ∀ (t : Vec d) (h : Vec d → ℝ),
        Measurable h →
        (∃ B : ℝ, ∀ y : Vec d, |h y| ≤ B) →
        Integrable
            (fun x : Fin n → Vec d =>
              phi x * h (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
            (sampleMeasure n (localMean n mu t) Sigma) ∧
          Integrable
            (fun z : Vec d => Psi (t + z) * h (t + z))
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma) ∧
          (∫ x : Fin n → Vec d,
              phi x * h (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
            ∂(sampleMeasure n (localMean n mu t) Sigma))
            =
          (∫ z : Vec d, Psi (t + z) * h (t + z)
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma)) := by
  /- @proof-region region.target-node.session.eb61eb70b1adce53 begin -/
  intro d n hn mu Sigma hSigma_symm phi hphi_meas C hphi_bound
  classical
  have hC_nonneg : 0 ≤ C :=
    le_trans (abs_nonneg (phi 0)) (hphi_bound 0)
  by_cases hPSD : Sigma.PosSemidef
  · have hcond : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
      have hhalf : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
        rw [hSigma_symm, smul_add, ← add_smul]
        norm_num
      rw [hhalf]
      exact hPSD
    have hG_prob :
        IsProbabilityMeasure
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hcond]
      have hmeas : Measurable
          (fun y : Vec d => (0 : Vec d) + hcond.sqrt *ᵥ y) := by
        measurability
      exact Measure.isProbabilityMeasure_map hmeas.aemeasurable
    let P : Measure (Fin n → Vec d) := sampleMeasure n (0 : Vec d) Sigma
    let W : (Fin n → Vec d) → Vec d :=
      fun x => Real.sqrt (n : ℝ) • sampleMean n x
    let R : (Fin n → Vec d) → (Fin n → Vec d) :=
      fun x i => x i - sampleMean n x
    have hdec := gaussian_sample_residual_decomposition_c45f49f2_7978d42f
      d n hn mu Sigma hSigma_symm hPSD
    have hP_prob : IsProbabilityMeasure P := hdec.1
    have htrans : ∀ m : Vec d,
        sampleMeasure n m Sigma =
          Measure.map (fun x : Fin n → Vec d => fun i : Fin n => m + x i) P :=
      hdec.2.1
    have hWR := hdec.2.2.1
    have hW_meas : Measurable W := hWR.1
    have hR_meas : Measurable R := hWR.2.1
    have hIndep : IndepFun W R P := hWR.2.2
    have hWlaw : Measure.map W P =
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma := hdec.2.2.2
    let Phi : Vec d → (Fin n → Vec d) → (Fin n → Vec d) :=
      fun y r i => mu + (Real.sqrt (n : ℝ))⁻¹ • y + r i
    let nu : Measure (Fin n → Vec d) := Measure.map R P
    let Psi : Vec d → ℝ :=
      fun y => ∫ r : Fin n → Vec d, phi (Phi y r) ∂nu
    haveI hPprobI : IsProbabilityMeasure P := hP_prob
    have hnu_prob : IsProbabilityMeasure nu := by
      dsimp [nu]
      exact Measure.isProbabilityMeasure_map hR_meas.aemeasurable
    haveI hnu_probI : IsProbabilityMeasure nu := hnu_prob
    have hPhi_meas : Measurable
        (fun p : Vec d × (Fin n → Vec d) => Phi p.1 p.2) := by
      rw [measurable_pi_iff]
      intro i
      rw [measurable_pi_iff]
      intro j
      change Measurable (fun p : Vec d × (Fin n → Vec d) =>
        mu j + (Real.sqrt (n : ℝ))⁻¹ * p.1 j + p.2 i j)
      have h1 : Measurable (fun p : Vec d × (Fin n → Vec d) => p.1 j) :=
        (measurable_pi_apply j).comp measurable_fst
      have h2r : Measurable (fun r : Fin n → Vec d => r i j) :=
        (measurable_pi_apply (δ := Fin d) j).comp
          (measurable_pi_apply (δ := Fin n) i)
      have h2 : Measurable (fun p : Vec d × (Fin n → Vec d) => p.2 i j) :=
        h2r.comp measurable_snd
      have h3 : Measurable (fun p : Vec d × (Fin n → Vec d) =>
          (Real.sqrt (n : ℝ))⁻¹ * p.1 j) :=
        measurable_const.mul h1
      exact (measurable_const.add h3).add h2
    have hF_meas : Measurable
        (fun p : Vec d × (Fin n → Vec d) => phi (Phi p.1 p.2)) :=
      hphi_meas.comp hPhi_meas
    have hPsi_meas : Measurable Psi := by
      have hstrong :
          StronglyMeasurable
            (fun y : Vec d =>
              ∫ r : Fin n → Vec d, phi (Phi y r) ∂nu) :=
        hF_meas.stronglyMeasurable.integral_prod_right
      exact hstrong.measurable
    have hPsi_bound : ∀ y : Vec d, |Psi y| ≤ C := by
      intro y
      have hpair_y : Measurable
          (fun r : Fin n → Vec d => (y, r)) := by
        refine Measurable.prod ?_ ?_
        · exact measurable_const
        · exact measurable_id
      have hPhiy_meas : Measurable
          (fun r : Fin n → Vec d => Phi y r) :=
        hPhi_meas.comp hpair_y
      have hfy_meas : Measurable
          (fun r : Fin n → Vec d => phi (Phi y r)) :=
        hphi_meas.comp hPhiy_meas
      have hint : Integrable (fun r : Fin n → Vec d => phi (Phi y r)) nu := by
        refine Integrable.of_bound hfy_meas.aestronglyMeasurable C ?_
        filter_upwards with r
        simpa [Real.norm_eq_abs] using hphi_bound (Phi y r)
      have habs_int : Integrable
          (fun r : Fin n → Vec d => |phi (Phi y r)|) nu := by
        refine Integrable.of_bound ?_ C ?_
        · exact continuous_abs.measurable.comp hfy_meas |>.aestronglyMeasurable
        · filter_upwards with r
          simpa [Real.norm_eq_abs] using hphi_bound (Phi y r)
      calc
        |Psi y| = |∫ r : Fin n → Vec d, phi (Phi y r) ∂nu| := by
          rfl
        _ ≤ ∫ r : Fin n → Vec d, |phi (Phi y r)| ∂nu :=
          abs_integral_le_integral_abs
        _ ≤ ∫ r : Fin n → Vec d, C ∂nu := by
          refine integral_mono habs_int (integrable_const C) ?_
          intro r
          exact hphi_bound (Phi y r)
        _ = C := by simp
    refine ⟨Psi, hPsi_meas, hPsi_bound, ?_⟩
    intro t hfun hh_meas hbdd
    obtain ⟨B, hB⟩ := hbdd
    have hB_nonneg : 0 ≤ B :=
      le_trans (abs_nonneg (hfun 0)) (hB 0)
    have hnR_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hnR_pos)
    have hinv_mul_sqrt : (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ) = 1 :=
      inv_mul_cancel₀ hsqrt_ne
    have hmul_inv_sqrt : Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = 1 :=
      mul_inv_cancel₀ hsqrt_ne
    let tr : (Fin n → Vec d) → (Fin n → Vec d) :=
      fun x i => localMean n mu t + x i
    let score : (Fin n → Vec d) → Vec d :=
      fun x => Real.sqrt (n : ℝ) • (sampleMean n x - mu)
    let F : (Fin n → Vec d) → ℝ :=
      fun x => phi x * hfun (score x)
    have hinvW : ∀ x : Fin n → Vec d,
        (Real.sqrt (n : ℝ))⁻¹ • W x = sampleMean n x := by
      intro x
      dsimp [W]
      rw [smul_smul, hinv_mul_sqrt, one_smul]
    have htr_eq : ∀ x : Fin n → Vec d,
        tr x = Phi (t + W x) (R x) := by
      intro x
      funext i
      simp only [tr, Phi, R, localMean]
      rw [smul_add, hinvW x]
      abel
    have hsmean_tr : ∀ x : Fin n → Vec d,
        sampleMean n (tr x) = localMean n mu t + sampleMean n x := by
      intro x
      simp only [sampleMean, tr]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [smul_add]
      have hnR_ne : (n : ℝ) ≠ 0 := ne_of_gt hnR_pos
      have hsum_const : (1 / (n : ℝ)) • ((n : ℕ) • localMean n mu t) =
          localMean n mu t := by
        rw [← Nat.cast_smul_eq_nsmul ℝ n]
        rw [smul_smul, one_div, inv_mul_cancel₀ hnR_ne, one_smul]
      rw [hsum_const]
    have hscore_tr : ∀ x : Fin n → Vec d, score (tr x) = t + W x := by
      intro x
      dsimp [score]
      rw [hsmean_tr x]
      have hinner : localMean n mu t + sampleMean n x - mu =
          (Real.sqrt (n : ℝ))⁻¹ • t + sampleMean n x := by
        simp only [localMean]
        abel
      rw [hinner, smul_add, smul_smul, hmul_inv_sqrt, one_smul]
    have hscore_meas : Measurable score := by
      have h' : Measurable
          (fun x : Fin n → Vec d => W x - Real.sqrt (n : ℝ) • mu) :=
        hW_meas.sub measurable_const
      have heq : (fun x : Fin n → Vec d => W x - Real.sqrt (n : ℝ) • mu) = score := by
        funext x
        dsimp [score, W]
        rw [smul_sub]
      rw [← heq]
      exact h'
    have hF_meas : Measurable F :=
      hphi_meas.mul (hh_meas.comp hscore_meas)
    have htr_meas : Measurable tr := by
      rw [measurable_pi_iff]
      intro i
      rw [measurable_pi_iff]
      intro j
      change Measurable (fun x : Fin n → Vec d => localMean n mu t j + x i j)
      have heval : Measurable (fun x : Fin n → Vec d => x i j) :=
        (measurable_pi_apply (δ := Fin d) j).comp
          (measurable_pi_apply (δ := Fin n) i)
      exact measurable_const.add heval
    haveI hsample_probI : IsProbabilityMeasure
        (sampleMeasure n (localMean n mu t) Sigma) := by
      rw [htrans (localMean n mu t)]
      exact Measure.isProbabilityMeasure_map htr_meas.aemeasurable
    have hF_bound : ∀ x : Fin n → Vec d, |F x| ≤ C * B := by
      intro x
      dsimp [F]
      calc
        |phi x * hfun (score x)| = |phi x| * |hfun (score x)| := abs_mul _ _
        _ ≤ C * B :=
          mul_le_mul (hphi_bound x) (hB (score x)) (abs_nonneg _) hC_nonneg
    have hF_int : Integrable F (sampleMeasure n (localMean n mu t) Sigma) := by
      refine Integrable.of_bound hF_meas.aestronglyMeasurable (C * B) ?_
      filter_upwards with x
      simpa [Real.norm_eq_abs] using hF_bound x
    have htz_meas : Measurable (fun z : Vec d => t + z) :=
      measurable_const.add measurable_id
    have hRhs_meas : Measurable
        (fun z : Vec d => Psi (t + z) * hfun (t + z)) :=
      (hPsi_meas.comp htz_meas).mul (hh_meas.comp htz_meas)
    have hRhs_bound : ∀ z : Vec d,
        |Psi (t + z) * hfun (t + z)| ≤ C * B := by
      intro z
      calc
        |Psi (t + z) * hfun (t + z)| =
            |Psi (t + z)| * |hfun (t + z)| := abs_mul _ _
        _ ≤ C * B :=
          mul_le_mul (hPsi_bound (t + z)) (hB (t + z)) (abs_nonneg _) hC_nonneg
    haveI hGprobI :
        IsProbabilityMeasure
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma) := hG_prob
    have hRhs_int : Integrable
        (fun z : Vec d => Psi (t + z) * hfun (t + z))
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) := by
      refine Integrable.of_bound hRhs_meas.aestronglyMeasurable (C * B) ?_
      filter_upwards with z
      simpa [Real.norm_eq_abs] using hRhs_bound z
    refine ⟨hF_int, hRhs_int, ?_⟩
    let G : Vec d × (Fin n → Vec d) → ℝ :=
      fun p => phi (Phi (t + p.1) p.2) * hfun (t + p.1)
    have hmap_t_meas : Measurable
        (fun p : Vec d × (Fin n → Vec d) => (t + p.1, p.2)) := by
      refine Measurable.prod ?_ ?_
      · exact measurable_const.add measurable_fst
      · exact measurable_snd
    have hG_meas : Measurable G := by
      dsimp [G]
      exact (hphi_meas.comp (hPhi_meas.comp hmap_t_meas)).mul
        (hh_meas.comp (measurable_const.add measurable_fst))
    have hG_bound : ∀ p : Vec d × (Fin n → Vec d), |G p| ≤ C * B := by
      intro p
      dsimp [G]
      calc
        |phi (Phi (t + p.1) p.2) * hfun (t + p.1)| =
            |phi (Phi (t + p.1) p.2)| * |hfun (t + p.1)| := abs_mul _ _
        _ ≤ C * B :=
          mul_le_mul (hphi_bound (Phi (t + p.1) p.2))
            (hB (t + p.1)) (abs_nonneg _) hC_nonneg
    haveI hmapW_probI : IsProbabilityMeasure (Measure.map W P) :=
      Measure.isProbabilityMeasure_map hW_meas.aemeasurable
    haveI hmapR_probI : IsProbabilityMeasure (Measure.map R P) :=
      Measure.isProbabilityMeasure_map hR_meas.aemeasurable
    have hG_prod_int : Integrable G
        ((Measure.map W P).prod (Measure.map R P)) := by
      refine Integrable.of_bound hG_meas.aestronglyMeasurable (C * B) ?_
      filter_upwards with p
      simpa [Real.norm_eq_abs] using hG_bound p
    have hpair_meas : Measurable
        (fun x : Fin n → Vec d => (W x, R x)) := by
      refine Measurable.prod ?_ ?_
      · exact hW_meas
      · exact hR_meas
    have hpair_law :
        Measure.map (fun x : Fin n → Vec d => (W x, R x)) P =
          (Measure.map W P).prod (Measure.map R P) :=
      (indepFun_iff_map_prod_eq_prod_map_map
        hW_meas.aemeasurable hR_meas.aemeasurable).mp hIndep
    have hpoint : ∀ x : Fin n → Vec d,
        F (tr x) = G (W x, R x) := by
      intro x
      dsimp [F, G]
      rw [hscore_tr x, htr_eq x]
    have hinner : ∀ w : Vec d,
        (∫ r : Fin n → Vec d, G (w, r) ∂Measure.map R P) =
          Psi (t + w) * hfun (t + w) := by
      intro w
      dsimp [G, Psi, nu]
      rw [MeasureTheory.integral_mul_const]
    calc
      (∫ x : Fin n → Vec d, F x
          ∂(sampleMeasure n (localMean n mu t) Sigma))
          = ∫ x : Fin n → Vec d, F x ∂Measure.map tr P := by
              rw [htrans (localMean n mu t)]
      _ = ∫ x : Fin n → Vec d, F (tr x) ∂P := by
              rw [MeasureTheory.integral_map htr_meas.aemeasurable
                hF_meas.aestronglyMeasurable]
      _ = ∫ x : Fin n → Vec d, G (W x, R x) ∂P := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards with x
              exact hpoint x
      _ = ∫ p : Vec d × (Fin n → Vec d), G p
            ∂Measure.map (fun x : Fin n → Vec d => (W x, R x)) P := by
              exact (MeasureTheory.integral_map hpair_meas.aemeasurable
                hG_meas.aestronglyMeasurable).symm
      _ = ∫ p : Vec d × (Fin n → Vec d), G p
            ∂((Measure.map W P).prod (Measure.map R P)) := by
              rw [hpair_law]
      _ = ∫ w : Vec d, ∫ r : Fin n → Vec d,
              G (w, r) ∂(Measure.map R P) ∂(Measure.map W P) := by
              exact MeasureTheory.integral_prod G hG_prod_int
      _ = ∫ w : Vec d, Psi (t + w) * hfun (t + w)
            ∂(Measure.map W P) := by
              congr 1
              funext w
              exact hinner w
      _ = ∫ z : Vec d, Psi (t + z) * hfun (t + z)
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma) := by
              rw [hWlaw]
  · have hcoord : ∀ m : Vec d,
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma = 0 := by
      intro m
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_neg]
      intro hc
      apply hPSD
      have hhalf : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
        rw [hSigma_symm, smul_add, ← add_smul]
        norm_num
      rwa [hhalf] at hc
    refine ⟨fun _ => 0, measurable_const, ?_, ?_⟩
    · simpa using hC_nonneg
    · intro t h hh_meas hbdd
      have hsample0 : sampleMeasure n (localMean n mu t) Sigma = 0 := by
        unfold sampleMeasure
        have hfam :
            (fun _ : Fin n =>
              Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (localMean n mu t) Sigma) = fun _ : Fin n => (0 : Measure (Vec d)) := by
          funext i
          exact hcoord (localMean n mu t)
        rw [hfam]
        refine Measure.pi_eq ?_
        intro s hs
        change (0 : ENNReal) = ∏ i : Fin n, (0 : Measure (Vec d)) (s i)
        rw [show (∏ i : Fin n, (0 : Measure (Vec d)) (s i)) = 0 from
          Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) rfl]
      have hG0 :
          Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma = 0 := hcoord 0
      refine ⟨?_, ?_, ?_⟩
      · rw [hsample0]
        exact integrable_zero_measure
      · rw [hG0]
        exact integrable_zero_measure
      · rw [hsample0, hG0]
        simp
  /- @proof-region region.target-node.session.eb61eb70b1adce53 end -/

end Statlib.Imported

