import Lean
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.ExternalNodes.Node_46c2d163a1254feca8cb
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.Vocabulary
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.ProvedNodes
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.Base

namespace PaperProofTasks.job_099925c1_5dbe_4a98_9581_06e544a15ec2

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

theorem Theorem_3_11 :
    ∃ c0 : ℝ, (8 : ℝ) ≤ c0 ∧
    ∃ a : ℝ, 0 < a ∧ a ≤ (1 : ℝ) / 192 ∧
      (∀ (L : ℝ), 0 < L →
      ∀ (sigma : ℝ), 0 < sigma →
      ∀ (c : ℝ), c0 ≤ c →
        ∃ K : ℝ, 0 < K ∧
          ∀ (p : ℕ) (chi : Set (Fin p → ℝ)) (_hchi : MeasurableSet chi)
            (μ : Measure (Covariate p chi)) (_hμ : IsProbabilityMeasure μ)
            (F : Set (Func p chi)),
              (∀ f ∈ F, Measurable f ∧ MemLp f 2 μ) →
              IsStarShaped F →
              BernsteinMoment μ L F →
            ∀ (d : ℝ), IsFiniteL2Diameter μ F d →
            ∀ (n : ℕ), 1 ≤ n → Even n →
            ∀ (eps : ℝ), 0 ≤ eps → eps ≤ (1 : ℝ) / 64 →
            ∀ (J : ℕ), IsJStar μ F L sigma a c d n J →
            ∀ (tree : PackingTree (Func p chi)),
              IsPackingTreeUpTo μ F d c J tree →
            ∀ (est : ObsSample p chi n → Func p chi),
              IsAlgorithm2Output μ L sigma a c eps d J tree est →
              MeasurableEstimatorIntoF F J tree est →
            ∀ (fstar : Func p chi), fstar ∈ F →
            ∀ (PxiX : Measure (ℝ × Covariate p chi)),
              IsAdmissibleNoiseLaw μ sigma PxiX →
            ∀ (Q : Measure (ObsSample p chi n × ObsSample p chi n)),
              IsStrongAdversary eps fstar PxiX Q →
              (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
                ENNReal.ofReal ((l2Dist μ (est q.2) fstar) ^ 2) ∂Q).toReal
                ≤ K * min (max ((etaSeq L sigma a c d J) ^ 2) eps) (d ^ 2))
:= by
  /- @proof-region region.root.11c9f5f8d26d begin -/
  refine ⟨(8 : ℝ), by norm_num, (1 : ℝ) / 192, by norm_num, by norm_num, ?_⟩
  intro L hL sigma hsigma c hc
  have hc3 : (3 : ℝ) ≤ c / 2 - 1 := by linarith
  let b : ℝ := Classical.choose
    (PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.paper_69a0ee5d99834c55ace141d18e44b847
      ((1 : ℝ) / 192) (by norm_num) (by norm_num)
      L hL sigma hsigma c hc3)
  have hb_spec := Classical.choose_spec
    (PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.paper_69a0ee5d99834c55ace141d18e44b847
      ((1 : ℝ) / 192) (by norm_num) (by norm_num)
      L hL sigma hsigma c hc3)
  have hb : 0 < b := hb_spec.1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfactor_pos :
      0 < ((1 + 3 * c) / (2 : ℝ)) *
        Real.sqrt ((L + sigma ^ 2) / ((1 : ℝ) / 192)) := by
    have hcpos : 0 < (1 + 3 * c) / (2 : ℝ) := by linarith
    have hsqrt : 0 < Real.sqrt ((L + sigma ^ 2) / ((1 : ℝ) / 192)) := by
      apply Real.sqrt_pos.mpr
      positivity
    exact mul_pos hcpos hsqrt
  have hf2pos :
      0 < (((1 + 3 * c) / (2 : ℝ)) *
        Real.sqrt ((L + sigma ^ 2) / ((1 : ℝ) / 192))) ^ 2 :=
    sq_pos_of_ne_zero (ne_of_gt hfactor_pos)
  have hBpos : 0 < 1 + (64 : ℝ) / Real.log 2 := by
    have h64 : 0 < (64 : ℝ) / Real.log 2 := div_pos (by norm_num) hlog2
    linarith
  let R : ℝ :=
    (((1 + 3 * c) / (2 : ℝ)) *
      Real.sqrt ((L + sigma ^ 2) / ((1 : ℝ) / 192))) ^ 2 *
      (1 + (64 : ℝ) / Real.log 2)
  have hRpos : 0 < R := by
    dsimp [R]
    exact mul_pos hf2pos hBpos
  let C4 : ℝ := R * (4 * ((1 : ℝ) / 192) / b)
  let K : ℝ := max (1 : ℝ) (max R C4)
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKge1 : (1 : ℝ) ≤ K := le_max_left _ _
  have hKgeR : R ≤ K :=
    le_trans (le_max_left R C4) (le_max_right (1 : ℝ) (max R C4))
  have hKgeC4 : C4 ≤ K :=
    le_trans (le_max_right R C4) (le_max_right (1 : ℝ) (max R C4))
  refine ⟨K, hKpos, ?_⟩
  intro p chi hchi μ hμ F hF hstar hbern d hdiam n hn1 hneven eps heps0 heps
  intro J hJ tree hT est halg hmeas fstar hfstar PxiX hPxi Q hQ
  let Y : ObsSample p chi n × ObsSample p chi n → ℝ :=
    fun q => l2Dist μ (est q.2) fstar
  let I : ℝ :=
    (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
      ENNReal.ofReal (Y q ^ 2) ∂Q).toReal
  change I ≤ K * min (max ((etaSeq L sigma ((1 : ℝ) / 192) c d J) ^ 2) eps) (d ^ 2)
  have hY_le_d : ∀ q : ObsSample p chi n × ObsSample p chi n, Y q ≤ d := by
    intro q
    have hmem : l2Dist μ (est q.2) fstar ∈ pairwiseL2Distances μ F := by
      exact ⟨est q.2, hmeas.1 q.2, fstar, hfstar, rfl⟩
    have hle : l2Dist μ (est q.2) fstar ≤ sSup (pairwiseL2Distances μ F) :=
      le_csSup hdiam.1 hmem
    dsimp [Y]
    simpa [hdiam.2.1] using hle
  have hY2_le_d2 : ∀ q : ObsSample p chi n × ObsSample p chi n, Y q ^ 2 ≤ d ^ 2 := by
    intro q
    have hx0 : 0 ≤ Y q := by
      dsimp [Y]
      exact Real.sqrt_nonneg _
    have hmul : Y q * Y q ≤ d * d :=
      mul_le_mul (hY_le_d q) (hY_le_d q) hx0 hdiam.2.2
    simpa [sq] using hmul
  have hInt_le_enn :
      (∫⁻ q : ObsSample p chi n × ObsSample p chi n,
        ENNReal.ofReal (Y q ^ 2) ∂Q) ≤ ENNReal.ofReal (d ^ 2) := by
    haveI : IsProbabilityMeasure Q := hQ.1
    have hconst :
        (∫⁻ _q : ObsSample p chi n × ObsSample p chi n,
          ENNReal.ofReal (d ^ 2) ∂Q) = ENNReal.ofReal (d ^ 2) := by
      simp
    rw [← hconst]
    exact lintegral_mono (fun q => ENNReal.ofReal_le_ofReal (hY2_le_d2 q))
  have hInt_le_d : I ≤ d ^ 2 := by
    dsimp [I]
    have hmono := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := d ^ 2)) hInt_le_enn
    simpa [ENNReal.toReal_ofReal (sq_nonneg d)] using hmono
  by_cases hd0 : d = 0
  · have hI0 : I = 0 := by
      refine le_antisymm ?_ ?_
      · simpa [hd0] using hInt_le_d
      · dsimp [I]
        exact ENNReal.toReal_nonneg
    have hmax_nonneg :
        0 ≤ max ((etaSeq L sigma ((1 : ℝ) / 192) c d J) ^ 2) eps :=
      le_trans (sq_nonneg _) (le_max_left _ _)
    have hmin0 :
        min (max ((etaSeq L sigma ((1 : ℝ) / 192) c d J) ^ 2) eps) (d ^ 2) = 0 := by
      have hd20 : d ^ 2 = 0 := by simp [hd0]
      rw [hd20]
      exact min_eq_right hmax_nonneg
    rw [hI0, hmin0]
    simp
  · have hdpos : 0 < d := hdiam.2.1 |> fun _ => lt_of_le_of_ne hdiam.2.2 (Ne.symm hd0)
    let S : Finset ℕ :=
      (Finset.range (J + 1)).filter
        (fun k : ℕ =>
          2 ≤ k ∧ eps ≤ b * (deltaSeq d c k) ^ 2 / (L + sigma ^ 2))
    let Jeps : ℕ := max (1 : ℕ) (S.sup (fun k : ℕ => k))
    have hsup_le_J : S.sup (fun k : ℕ => k) ≤ J := by
      apply Finset.sup_le
      intro k hk
      have hkrange : k ∈ Finset.range (J + 1) := (Finset.mem_filter.mp hk).1
      have hklt : k < J + 1 := Finset.mem_range.mp hkrange
      omega
    have hJeps_le_J : Jeps ≤ J := by
      dsimp [Jeps]
      exact max_le hJ.1 hsup_le_J
    have hJeps_ge1 : 1 ≤ Jeps := le_max_left _ _
    have hJeps_lt_fail : Jeps < J →
        eps > b * (deltaSeq d c (Jeps + 1)) ^ 2 / (L + sigma ^ 2) := by
      intro hlt
      by_contra hnot
      have hle : eps ≤ b * (deltaSeq d c (Jeps + 1)) ^ 2 / (L + sigma ^ 2) :=
        le_of_not_gt hnot
      have hm_range : Jeps + 1 < J + 1 := by omega
      have hm_cond :
          2 ≤ Jeps + 1 ∧
            eps ≤ b * (deltaSeq d c (Jeps + 1)) ^ 2 / (L + sigma ^ 2) :=
        ⟨by omega, hle⟩
      have hmS : Jeps + 1 ∈ S := by
        simp [S, Finset.mem_range, hm_range, hm_cond]
      have hle_sup : Jeps + 1 ≤ S.sup (fun k : ℕ => k) := by
        simpa using Finset.le_sup (s := S) (f := fun k : ℕ => k) hmS
      have hle_Jeps : Jeps + 1 ≤ Jeps :=
        le_trans hle_sup (le_max_right (1 : ℕ) (S.sup (fun k : ℕ => k)))
      omega
    have hsq := squared_loss_layer_cake_bound_fc8220c4
      p chi hchi μ hμ L hL sigma hsigma c hc
      ((1 : ℝ) / 192) (by norm_num) (by norm_num)
      d hdpos n hn1 hneven eps heps0 heps
      F hF hstar hbern hdiam J hJ tree hT est halg hmeas
      fstar hfstar PxiX hPxi Q hQ b hb rfl
    have hI_le_R : I ≤ R * (etaSeq L sigma ((1 : ℝ) / 192) c d Jeps) ^ 2 := by
      simpa only [I, Y, R, Jeps, S] using hsq
    have hdenpos : 0 < L + sigma ^ 2 := by positivity
    have ha0 : 0 < (1 : ℝ) / 192 := by norm_num
    have heta_sq :
        (etaSeq L sigma ((1 : ℝ) / 192) c d Jeps) ^ 2 =
          ((1 : ℝ) / 192) / (L + sigma ^ 2) *
            (deltaSeq d c Jeps) ^ 2 := by
      unfold etaSeq
      rw [mul_pow]
      rw [Real.sq_sqrt (le_of_lt (div_pos ha0 hdenpos))]
    have hdelta_two : deltaSeq d c Jeps = 2 * deltaSeq d c (Jeps + 1) := by
      unfold deltaSeq localScale
      have hsub : Jeps + 1 - 1 = Jeps := by omega
      have hpow : (2 : ℝ) ^ Jeps = (2 : ℝ) ^ (Jeps - 1) * 2 := by
        have hj : Jeps = (Jeps - 1) + 1 := by omega
        calc
          (2 : ℝ) ^ Jeps = (2 : ℝ) ^ ((Jeps - 1) + 1) :=
            congrArg (fun m : ℕ => (2 : ℝ) ^ m) hj
          _ = (2 : ℝ) ^ (Jeps - 1) * 2 := pow_succ _ _
      rw [hsub, hpow]
      have hcne : c ≠ 0 := by linarith
      have hpne : (2 : ℝ) ^ (Jeps - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hcne, hpne]
    have hdelta_sq :
        (deltaSeq d c Jeps) ^ 2 = 4 * (deltaSeq d c (Jeps + 1)) ^ 2 := by
      rw [hdelta_two]
      ring
    have heta_delta :
        (etaSeq L sigma ((1 : ℝ) / 192) c d Jeps) ^ 2 =
          4 * (((1 : ℝ) / 192) * (deltaSeq d c (Jeps + 1)) ^ 2 /
            (L + sigma ^ 2)) := by
      rw [heta_sq, hdelta_sq]
      ring
    have h_eta_eps_of_lt : Jeps < J →
        (etaSeq L sigma ((1 : ℝ) / 192) c d Jeps) ^ 2 <
          (4 * ((1 : ℝ) / 192) / b) * eps := by
      intro hlt
      have hfail := hJeps_lt_fail hlt
      have hdenne : L + sigma ^ 2 ≠ 0 := ne_of_gt hdenpos
      have hbne : b ≠ 0 := ne_of_gt hb
      have hdelta_fail :
          (deltaSeq d c (Jeps + 1)) ^ 2 / (L + sigma ^ 2) < eps / b := by
        refine (div_lt_iff₀ hdenpos).mpr ?_
        have hcross : b * (deltaSeq d c (Jeps + 1)) ^ 2 < eps * (L + sigma ^ 2) :=
          (div_lt_iff₀ hdenpos).mp hfail
        have hdiv := div_lt_div_of_pos_right hcross hb
        rw [mul_div_cancel_left₀ _ hbne] at hdiv
        calc
          (deltaSeq d c (Jeps + 1)) ^ 2 < eps * (L + sigma ^ 2) / b := hdiv
          _ = eps / b * (L + sigma ^ 2) := by
            field_simp [hbne]
      have hratio_lt :
          ((1 : ℝ) / 192) * ((deltaSeq d c (Jeps + 1)) ^ 2 / (L + sigma ^ 2)) <
            ((1 : ℝ) / 192) * (eps / b) :=
        mul_lt_mul_of_pos_left hdelta_fail ha0
      rw [heta_delta]
      calc
        4 * (((1 : ℝ) / 192) * (deltaSeq d c (Jeps + 1)) ^ 2 / (L + sigma ^ 2))
            = 4 * (((1 : ℝ) / 192) *
                ((deltaSeq d c (Jeps + 1)) ^ 2 / (L + sigma ^ 2))) := by ring
        _ < 4 * (((1 : ℝ) / 192) * (eps / b)) :=
              mul_lt_mul_of_pos_left hratio_lt (by norm_num)
        _ = (4 * ((1 : ℝ) / 192) / b) * eps := by
              field_simp [hbne]
    have hI_le_KX :
        I ≤ K * max ((etaSeq L sigma ((1 : ℝ) / 192) c d J) ^ 2) eps := by
      by_cases hEq : Jeps = J
      · calc
          I ≤ R * (etaSeq L sigma ((1 : ℝ) / 192) c d Jeps) ^ 2 := hI_le_R
          _ ≤ K * (etaSeq L sigma ((1 : ℝ) / 192) c d Jeps) ^ 2 :=
                mul_le_mul_of_nonneg_right hKgeR (sq_nonneg _)
          _ = K * (etaSeq L sigma ((1 : ℝ) / 192) c d J) ^ 2 := by rw [hEq]
          _ ≤ K * max ((etaSeq L sigma ((1 : ℝ) / 192) c d J) ^ 2) eps :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) hKpos.le
      · have hlt : Jeps < J := by omega
        have heta_lt := h_eta_eps_of_lt hlt
        calc
          I ≤ R * (etaSeq L sigma ((1 : ℝ) / 192) c d Jeps) ^ 2 := hI_le_R
          _ ≤ R * ((4 * ((1 : ℝ) / 192) / b) * eps) :=
                le_of_lt (mul_lt_mul_of_pos_left heta_lt hRpos)
          _ = C4 * eps := by dsimp [C4]; ring
          _ ≤ K * eps := mul_le_mul_of_nonneg_right hKgeC4 heps0
          _ ≤ K * max ((etaSeq L sigma ((1 : ℝ) / 192) c d J) ^ 2) eps :=
                mul_le_mul_of_nonneg_left (le_max_right _ _) hKpos.le
    have hI_le_Kd2 : I ≤ K * d ^ 2 := by
      have hd2nonneg : 0 ≤ d ^ 2 := sq_nonneg d
      have hd2_le : d ^ 2 ≤ K * d ^ 2 :=
        by simpa [one_mul] using mul_le_mul_of_nonneg_right hKge1 hd2nonneg
      exact le_trans hInt_le_d hd2_le
    by_cases hXY :
        max ((etaSeq L sigma ((1 : ℝ) / 192) c d J) ^ 2) eps ≤ d ^ 2
    · rw [min_eq_left hXY]
      exact hI_le_KX
    · have hYX :
          d ^ 2 ≤ max ((etaSeq L sigma ((1 : ℝ) / 192) c d J) ^ 2) eps :=
        le_of_not_ge hXY
      rw [min_eq_right hYX]
      exact hI_le_Kd2
  /- @proof-region region.root.11c9f5f8d26d end -/

end

end Statlib.Imported

-- Paper root revision f1932385-8596-4d9f-84e8-a23b9305181f

