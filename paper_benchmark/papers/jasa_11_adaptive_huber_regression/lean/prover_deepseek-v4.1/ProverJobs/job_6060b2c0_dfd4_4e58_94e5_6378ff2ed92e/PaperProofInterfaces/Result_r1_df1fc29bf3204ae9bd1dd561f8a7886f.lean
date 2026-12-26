import Lean
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.ExternalNodes.Node_6515c10a3b2a6920f75d
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.ExternalNodes.Node_d9db76e08f2b4f2fb0d5
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Vocabulary
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.ProvedNodes
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Base

namespace PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_1 :
    ∃ Cfn : ℝ → ℝ → ℝ,
      (∀ L c_l : ℝ, 0 ≤ L → 0 < c_l → 0 < Cfn L c_l) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
        (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → Fin d → ℝ)
        (betaStar : Fin d → ℝ)
        (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
        (hiid : iIndepFun (fun i ω => (Y i ω, X i ω)) μ)
        (hint : ∀ i, Integrable (fun ω => resid (Y i ω) (X i ω) betaStar) μ)
        (hcenter : ∀ i, condExp (MeasurableSpace.comap (X i)
            (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
            (fun ω => resid (Y i ω) (X i ω) betaStar) =ᵐ[μ] 0)
        (c_l c_u : ℝ) (hcl : 0 < c_l)
        (hcond1 : ∀ᵐ ω ∂μ,
          (empiricalGram n (fun i j => X i ω j)).PosDef ∧
          ∀ v : Fin d → ℝ,
            c_l * Statlib.HighDim.Vocabulary.l2NormSq v ≤
              dotProduct v ((empiricalGram n (fun i j => X i ω j)).mulVec v) ∧
            dotProduct v ((empiricalGram n (fun i j => X i ω j)).mulVec v) ≤
              c_u * Statlib.HighDim.Vocabulary.l2NormSq v)
        (delta : ℝ) (hdelta : 0 < delta)
        (hmoment : avgErrMoment μ Y X betaStar (1 + delta) < ⊤)
        (t : ℝ) (ht : 0 < t)
        (tau0 : ℝ) (htau0 : 0 < tau0)
        (hnu : nuDelta μ Y X betaStar delta ≤ tau0)
        (hscale : ∀ᵐ ω ∂μ,
          (n : ℝ) ≥ Cfn (maxInfNorm (fun i j => X i ω j)) c_l * (d : ℝ) ^ 2 * t)
        (hatBeta : (Fin n → Fin d → ℝ) → (Fin n → ℝ) → Fin d → ℝ)
        (hmin : ∀ (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ),
          IsMinOn (fun beta => empiricalHuberLoss n x y
            (tau0 * ((n : ℝ) / t) ^ (max (1 / (1 + delta)) (1 / 2 : ℝ))) beta)
            Set.univ (hatBeta x y)),
        μ.real {ω | ell2Norm (hatBeta (fun i j => X i ω j) (fun i => Y i ω) - betaStar) ≤
          4 * c_l⁻¹ * maxInfNorm (fun i j => X i ω j) * tau0 * Real.sqrt (d : ℝ) *
            ((t / (n : ℝ)) ^ (min (delta / (1 + delta)) (1 / 2 : ℝ)))} ≥
          1 - (2 * (d : ℝ) + 1) * Real.exp (-t)
:= by
  /- @proof-region region.root.5a57431de1fb begin -/
  refine ⟨fun L c_l =>
      1 + 2 * max (max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l))
        (16 * Real.sqrt 2 * L ^ 2 / c_l), ?_, ?_⟩
  · intro L c_l hL hcl
    positivity
  · intro Ω inst μ inst_1 n d hn hd Y X betaStar hY hX hiid hint hcenter
      c_l c_u hcl hcond1 delta hdelta hmoment t ht tau0 htau0 hnu hscale hatBeta hmin
    let beta : ℝ := 1 + min delta 1
    have hdelta0_pos : 0 < min delta 1 := lt_min hdelta zero_lt_one
    have hdelta0_le : min delta 1 ≤ 1 := min_le_right delta 1
    have hbeta_gt : 1 < beta := by
      dsimp [beta]
      linarith
    have hbeta_le : beta ≤ 2 := by
      dsimp [beta]
      linarith
    let tau : ℝ := tau0 * ((n : ℝ) / t) ^ (1 / beta)
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have htau : 0 < tau := by
      dsimp [tau]
      positivity
    have hmoment_beta : avgErrMoment μ Y X betaStar beta < ⊤ := by
      by_cases hdel : delta ≤ 1
      · have hδeq : min delta 1 = delta := min_eq_left hdel
        simpa [beta, hδeq] using hmoment
      · have hdelta_ge : 1 ≤ delta := le_of_lt (lt_of_not_ge hdel)
        have hδeq : min delta 1 = 1 := min_eq_right hdelta_ge
        have hlp :=
          averaged_error_lp_monotonicity_aca80083 μ n hn d Y X betaStar hY hX
            2 (1 + delta) (by norm_num) (by linarith) hmoment
        have hbeta_two : beta = 2 := by norm_num [beta, hδeq]
        simpa [hbeta_two] using hlp.1
    have hmoment_root_le : (avgErrMoment μ Y X betaStar beta).toReal ^ (1 / beta) ≤ tau0 := by
      by_cases hdel : delta ≤ 1
      · have hδeq : min delta 1 = delta := min_eq_left hdel
        have hbeta_eq : beta = 1 + delta := by simp [beta, hδeq]
        have hminor :
            (min ((avgErrMoment μ Y X betaStar (1 + delta)) ^ ((1 + delta)⁻¹))
              ((avgErrMoment μ Y X betaStar 2) ^ (1 / 2 : ℝ))).toReal ≤ tau0 := by
          simpa [nuDelta] using hnu
        have hroot_le :
            (avgErrMoment μ Y X betaStar (1 + delta)) ^ ((1 + delta)⁻¹) ≤
              (avgErrMoment μ Y X betaStar 2) ^ (1 / 2 : ℝ) := by
          by_cases hB : avgErrMoment μ Y X betaStar 2 < ⊤
          · have hlp :=
              averaged_error_lp_monotonicity_aca80083 μ n hn d Y X betaStar hY hX
                (1 + delta) 2 (by linarith) (by linarith) hB
            have hA_ne : avgErrMoment μ Y X betaStar (1 + delta) ≠ ⊤ := ne_of_lt hmoment
            have hB_ne : avgErrMoment μ Y X betaStar 2 ≠ ⊤ := ne_of_lt hB
            have hpow_pos : 0 < (1 + delta)⁻¹ := by positivity
            have hhalf_pos : 0 < (1 / 2 : ℝ) := by norm_num
            have hA_rpow_ne :
                (avgErrMoment μ Y X betaStar (1 + delta)) ^ ((1 + delta)⁻¹) ≠ ⊤ := by
              intro hh
              rw [ENNReal.rpow_eq_top_iff] at hh
              rcases hh with ⟨hh0, hneg⟩ | ⟨hhtop, _⟩
              · linarith
              · exact hA_ne hhtop
            have hB_rpow_ne :
                (avgErrMoment μ Y X betaStar 2) ^ (1 / 2 : ℝ) ≠ ⊤ := by
              intro hh
              rw [ENNReal.rpow_eq_top_iff] at hh
              rcases hh with ⟨hh0, hneg⟩ | ⟨hhtop, _⟩
              · norm_num at hneg
              · exact hB_ne hhtop
            apply (ENNReal.toReal_le_toReal hA_rpow_ne hB_rpow_ne).mp
            rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
            simpa [one_div] using hlp.2
          · have hBtop : avgErrMoment μ Y X betaStar 2 = ⊤ :=
              le_antisymm le_top (not_lt.mp hB)
            have hBroot_top :
                (avgErrMoment μ Y X betaStar 2) ^ (1 / 2 : ℝ) = ⊤ := by
              exact (ENNReal.rpow_eq_top_iff).mpr (Or.inr ⟨hBtop, by norm_num⟩)
            rw [hBroot_top]
            exact le_top
        have hmin_eq :
            min ((avgErrMoment μ Y X betaStar (1 + delta)) ^ ((1 + delta)⁻¹))
              ((avgErrMoment μ Y X betaStar 2) ^ (1 / 2 : ℝ)) =
            (avgErrMoment μ Y X betaStar (1 + delta)) ^ ((1 + delta)⁻¹) :=
          min_eq_left hroot_le
        rw [hmin_eq] at hminor
        rw [← ENNReal.toReal_rpow] at hminor
        simpa [hbeta_eq, one_div] using hminor
      · have hdelta_ge : 1 ≤ delta := le_of_lt (lt_of_not_ge hdel)
        have hδeq : min delta 1 = 1 := min_eq_right hdelta_ge
        have hbeta_eq : beta = 2 := by norm_num [beta, hδeq]
        have hlp :=
          averaged_error_lp_monotonicity_aca80083 μ n hn d Y X betaStar hY hX
            2 (1 + delta) (by norm_num) (by linarith) hmoment
        have hminor :
            (min ((avgErrMoment μ Y X betaStar (1 + delta)) ^ ((1 + delta)⁻¹))
              ((avgErrMoment μ Y X betaStar 2) ^ (1 / 2 : ℝ))).toReal ≤ tau0 := by
          simpa [nuDelta] using hnu
        have hA_ne : avgErrMoment μ Y X betaStar (1 + delta) ≠ ⊤ := ne_of_lt hmoment
        have hB_ne : avgErrMoment μ Y X betaStar 2 ≠ ⊤ := ne_of_lt hlp.1
        have hA_rpow_ne :
            (avgErrMoment μ Y X betaStar (1 + delta)) ^ ((1 + delta)⁻¹) ≠ ⊤ := by
          intro hh
          rw [ENNReal.rpow_eq_top_iff] at hh
          rcases hh with ⟨hh0, hneg⟩ | ⟨hhtop, _⟩
          · have hpos : 0 < (1 + delta)⁻¹ := by positivity
            linarith
          · exact hA_ne hhtop
        have hB_rpow_ne :
            (avgErrMoment μ Y X betaStar 2) ^ (1 / 2 : ℝ) ≠ ⊤ := by
          intro hh
          rw [ENNReal.rpow_eq_top_iff] at hh
          rcases hh with ⟨hh0, hneg⟩ | ⟨hhtop, _⟩
          · norm_num at hneg
          · exact hB_ne hhtop
        have hroot_le :
            (avgErrMoment μ Y X betaStar 2) ^ (1 / 2 : ℝ) ≤
              (avgErrMoment μ Y X betaStar (1 + delta)) ^ ((1 + delta)⁻¹) := by
          apply (ENNReal.toReal_le_toReal hB_rpow_ne hA_rpow_ne).mp
          rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
          simpa [one_div] using hlp.2
        have hmin_eq :
            min ((avgErrMoment μ Y X betaStar (1 + delta)) ^ ((1 + delta)⁻¹))
              ((avgErrMoment μ Y X betaStar 2) ^ (1 / 2 : ℝ)) =
            (avgErrMoment μ Y X betaStar 2) ^ (1 / 2 : ℝ) :=
          min_eq_right hroot_le
        rw [hmin_eq] at hminor
        rw [← ENNReal.toReal_rpow] at hminor
        simpa [hbeta_eq] using hminor
    have hthresh : (avgErrMoment μ Y X betaStar beta).toReal * (n : ℝ) / t ≤ tau ^ beta := by
      have hbeta_pos : 0 < beta := by linarith
      have hm_nonneg : 0 ≤ (avgErrMoment μ Y X betaStar beta).toReal := ENNReal.toReal_nonneg
      have hnt_pos : 0 < (n : ℝ) / t := div_pos hnR ht
      have hroot' : (avgErrMoment μ Y X betaStar beta).toReal ^ (beta⁻¹) ≤ tau0 := by
        simpa [one_div] using hmoment_root_le
      have hraise :
          ((avgErrMoment μ Y X betaStar beta).toReal ^ (beta⁻¹)) ^ beta ≤ tau0 ^ beta :=
        Real.rpow_le_rpow (Real.rpow_nonneg hm_nonneg _) hroot' (le_of_lt hbeta_pos)
      have hm_le : (avgErrMoment μ Y X betaStar beta).toReal ≤ tau0 ^ beta := by
        rwa [Real.rpow_inv_rpow hm_nonneg (ne_of_gt hbeta_pos)] at hraise
      have htau_pow : tau ^ beta = tau0 ^ beta * ((n : ℝ) / t) := by
        dsimp [tau]
        rw [Real.mul_rpow (le_of_lt htau0) (Real.rpow_nonneg (le_of_lt hnt_pos) _)]
        have hpow : (((n : ℝ) / t) ^ (1 / beta)) ^ beta = (n : ℝ) / t := by
          simpa [one_div] using Real.rpow_inv_rpow (le_of_lt hnt_pos) (ne_of_gt hbeta_pos)
        rw [hpow]
      rw [htau_pow]
      calc
        (avgErrMoment μ Y X betaStar beta).toReal * (n : ℝ) / t
            = (avgErrMoment μ Y X betaStar beta).toReal * ((n : ℝ) / t) := by ring
        _ ≤ tau0 ^ beta * ((n : ℝ) / t) :=
            mul_le_mul_of_nonneg_right hm_le (le_of_lt hnt_pos)
    have hExpMax : max (1 / (1 + delta)) (1 / 2 : ℝ) = 1 / beta := by
      by_cases hdel : delta ≤ 1
      · have hδeq : min delta 1 = delta := min_eq_left hdel
        have hbeta_eq : beta = 1 + delta := by simp [beta, hδeq]
        have hhalf : (1 / 2 : ℝ) ≤ 1 / (1 + delta) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]
          linarith
        rw [hbeta_eq, max_eq_left hhalf]
      · have hdelta_ge : 1 ≤ delta := le_of_lt (lt_of_not_ge hdel)
        have hδeq : min delta 1 = 1 := min_eq_right hdelta_ge
        have hbeta_eq : beta = 2 := by norm_num [beta, hδeq]
        have hhalf : 1 / (1 + delta) ≤ (1 / 2 : ℝ) := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        rw [hbeta_eq, max_eq_right hhalf]
    have hExpMin : min (delta / (1 + delta)) (1 / 2 : ℝ) = 1 - 1 / beta := by
      by_cases hdel : delta ≤ 1
      · have hδeq : min delta 1 = delta := min_eq_left hdel
        have hbeta_eq : beta = 1 + delta := by simp [beta, hδeq]
        have hle : delta / (1 + delta) ≤ (1 / 2 : ℝ) := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        rw [hbeta_eq, min_eq_left hle]
        field_simp
        ring
      · have hdelta_ge : 1 ≤ delta := le_of_lt (lt_of_not_ge hdel)
        have hδeq : min delta 1 = 1 := min_eq_right hdelta_ge
        have hbeta_eq : beta = 2 := by norm_num [beta, hδeq]
        have hge : (1 / 2 : ℝ) ≤ delta / (1 + delta) := by
          rw [le_div_iff₀ (by linarith)]
          linarith
        rw [hbeta_eq, min_eq_right hge]
        norm_num
    have hExpMax' : max ((1 + delta)⁻¹) (2⁻¹ : ℝ) = beta⁻¹ := by
      simpa [one_div] using hExpMax
    have hmin_tau : ∀ (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ),
        IsMinOn (fun beta => empiricalHuberLoss n x y tau beta) Set.univ (hatBeta x y) := by
      intro x y
      simpa [tau, hExpMax'] using hmin x y
    have hgrad_tail :=
      huber_truncated_score_tail_bound_2d1dc581 μ n d hn hd Y X betaStar hY hX hiid
        hint hcenter beta t tau hbeta_gt hbeta_le ht htau hmoment_beta hthresh
    have hcurvature :=
      PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.paper_d5a89b5e7d314643be300b43f4c1088d
        μ n d hn hd Y X betaStar hY hX hiid hint hcenter c_l c_u hcl hcond1
        (min delta 1) hdelta0_pos hdelta0_le hmoment_beta t tau ht htau
    have hM_le : ∀ x : Fin n → Fin d → ℝ,
        _root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.maxL2Norm x ≤ Real.sqrt (d : ℝ) * maxInfNorm x := by
      intro x
      classical
      haveI : Nonempty (Fin n) := ⟨0, hn⟩
      haveI : Nonempty (Fin d) := ⟨0, hd⟩
      have hrow : ∀ u : Fin d → ℝ,
          ell2Norm u ≤ Real.sqrt (d : ℝ) * ellInfNorm u := by
        intro u
        have hM_nonneg : 0 ≤ ellInfNorm u := by
          unfold ellInfNorm
          rw [dif_pos (⟨0, hd⟩ : Nonempty (Fin d))]
          exact le_trans (abs_nonneg (u ⟨0, hd⟩))
            (Finset.le_sup' (fun j => |u j|) (Finset.mem_univ (⟨0, hd⟩ : Fin d)))
        have hcoord : ∀ j : Fin d, |u j| ≤ ellInfNorm u := by
          intro j
          unfold ellInfNorm
          rw [dif_pos (⟨0, hd⟩ : Nonempty (Fin d))]
          exact Finset.le_sup' (fun k => |u k|) (Finset.mem_univ j)
        have hsum : HighDim.Vocabulary.l2NormSq u ≤
            (d : ℝ) * (ellInfNorm u) ^ 2 := by
          unfold HighDim.Vocabulary.l2NormSq
          calc
            ∑ j : Fin d, (u j) ^ 2 ≤ ∑ _j : Fin d, (ellInfNorm u) ^ 2 := by
              refine Finset.sum_le_sum ?_
              intro j _
              have h1 := hcoord j
              nlinarith [abs_nonneg (u j), sq_abs (u j)]
            _ = (d : ℝ) * (ellInfNorm u) ^ 2 := by
              simp [Finset.card_univ]
        have hsqrt := Real.sqrt_le_sqrt hsum
        have hsqrtM : Real.sqrt ((ellInfNorm u) ^ 2) = ellInfNorm u := by
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hM_nonneg]
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (d : ℝ)), hsqrtM] at hsqrt
        unfold ell2Norm
        exact hsqrt
      simp only [PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.maxL2Norm,
        maxInfNorm, dif_pos (⟨0, hn⟩ : Nonempty (Fin n))]
      refine Finset.sup'_le (Finset.univ_nonempty) _ ?_
      intro i _
      change ell2Norm (x i) ≤ Real.sqrt (d : ℝ) * Finset.univ.sup' Finset.univ_nonempty
        (fun k => ellInfNorm (x k))
      exact (hrow (x i)).trans
        (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun k => ellInfNorm (x k)) (Finset.mem_univ i))
          (Real.sqrt_nonneg (d : ℝ)))
    have hM_pos : ∀ x : Fin n → Fin d → ℝ,
        (∀ v : Fin d → ℝ, c_l * HighDim.Vocabulary.l2NormSq v ≤
          dotProduct v ((empiricalGram n x).mulVec v)) →
          0 < _root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.maxL2Norm x := by
      intro x hquad
      classical
      haveI : Nonempty (Fin n) := ⟨0, hn⟩
      have hM_nonneg :
          0 ≤ _root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.maxL2Norm x := by
        unfold PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.maxL2Norm
        rw [dif_pos (⟨0, hn⟩ : Nonempty (Fin n))]
        exact le_trans (Real.sqrt_nonneg _)
          (Finset.le_sup' (fun i => PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.ell2Norm (x i))
            (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
      by_contra hpos
      have hMle0 :
          _root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.maxL2Norm x ≤ 0 :=
        le_of_not_gt hpos
      have hMzero :
          _root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.maxL2Norm x = 0 :=
        le_antisymm hMle0 hM_nonneg
      have hrow_zero : ∀ i : Fin n, ∀ j : Fin d, x i j = 0 := by
        intro i j
        have hrow_le :
            PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.ell2Norm (x i) ≤
              PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.maxL2Norm x := by
          unfold PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.maxL2Norm
          rw [dif_pos (⟨0, hn⟩ : Nonempty (Fin n))]
          exact Finset.le_sup' (fun k => PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.ell2Norm (x k))
            (Finset.mem_univ i)
        have hnorm_zero :
            PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.ell2Norm (x i) = 0 :=
          le_antisymm (by simpa [hMzero] using hrow_le) (Real.sqrt_nonneg _)
        have hnorm_zero' : Real.sqrt (HighDim.Vocabulary.l2NormSq (x i)) = 0 := by
          simpa [PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.ell2Norm] using hnorm_zero
        have hl2_nonneg : 0 ≤ HighDim.Vocabulary.l2NormSq (x i) := by
          unfold HighDim.Vocabulary.l2NormSq
          exact Finset.sum_nonneg (by intro k _; exact sq_nonneg _)
        have hl2zero : HighDim.Vocabulary.l2NormSq (x i) = 0 := by
          have hsquare := congrArg (fun z : ℝ => z ^ 2) hnorm_zero'
          simpa [Real.sq_sqrt hl2_nonneg] using hsquare
        have hsum_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin d)), 0 ≤ (x i k) ^ 2 := by
          intro k _
          exact sq_nonneg _
        have hle : (x i j) ^ 2 ≤ ∑ k : Fin d, (x i k) ^ 2 :=
          Finset.single_le_sum hsum_nonneg (Finset.mem_univ j)
        have hsum_zero : ∑ k : Fin d, (x i k) ^ 2 = 0 := by
          simpa [HighDim.Vocabulary.l2NormSq] using hl2zero
        have hsquare_zero : (x i j) ^ 2 = 0 :=
          le_antisymm (by simpa [hsum_zero] using hle) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsquare_zero
      have hgram_zero : empiricalGram n x = 0 := by
        ext j k
        simp only [empiricalGram, Matrix.zero_apply]
        have hprod : ∀ i : Fin n, x i j * x i k = 0 := by
          intro i
          rw [hrow_zero i j, zero_mul]
        simp [hprod]
      let v : Fin d → ℝ := fun j => if j = (⟨0, hd⟩ : Fin d) then 1 else 0
      have hvnorm : HighDim.Vocabulary.l2NormSq v = 1 := by
        simp [v, HighDim.Vocabulary.l2NormSq]
      have hquadv := hquad v
      rw [hvnorm, hgram_zero] at hquadv
      simp at hquadv
      linarith
    have hlambda_quad : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (a : ℝ),
        a ≤ _root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.lambdaMin A → ∀ v : Fin d → ℝ,
          a * HighDim.Vocabulary.l2NormSq v ≤ dotProduct v (A.mulVec v) := by
      intro A a ha v
      classical
      by_cases hv : v = 0
      · subst v
        simp [HighDim.Vocabulary.l2NormSq, dotProduct, Matrix.mulVec]
      · let B : ℝ := ∑ j : Fin d, ∑ k : Fin d, |A j k|
        have hbdd : BddBelow {x : ℝ | ∃ u : Fin d → ℝ,
            HighDim.Vocabulary.l2NormSq u = 1 ∧ x = dotProduct u (A.mulVec u)} := by
          refine ⟨-B, ?_⟩
          rintro x ⟨u, hu1, rfl⟩
          have hu_abs : ∀ j : Fin d, |u j| ≤ 1 := by
            intro j
            have hsum_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin d)), 0 ≤ (u k) ^ 2 := by
              intro k _
              exact sq_nonneg _
            have hle_sum : (u j) ^ 2 ≤ ∑ k : Fin d, (u k) ^ 2 :=
              Finset.single_le_sum hsum_nonneg (Finset.mem_univ j)
            have hsum_one : ∑ k : Fin d, (u k) ^ 2 = 1 := by
              simpa [HighDim.Vocabulary.l2NormSq] using hu1
            have hle_one : (u j) ^ 2 ≤ 1 := by linarith
            nlinarith [sq_abs (u j), abs_nonneg (u j)]
          have hterm : ∀ j : Fin d, -(∑ k : Fin d, |A j k|) ≤ u j * (A.mulVec u j) := by
            intro j
            have hmv_abs : |A.mulVec u j| ≤ ∑ k : Fin d, |A j k| := by
              have hmv_eq : A.mulVec u j = ∑ k : Fin d, A j k * u k := by
                simp [Matrix.mulVec, dotProduct]
              rw [hmv_eq]
              calc
                |∑ k : Fin d, A j k * u k| ≤ ∑ k : Fin d, |A j k * u k| :=
                  Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ k : Fin d, |A j k| := by
                  refine Finset.sum_le_sum ?_
                  intro k _
                  rw [abs_mul]
                  nlinarith [abs_nonneg (A j k), hu_abs k]
            have hprod_abs : |u j * (A.mulVec u j)| ≤ ∑ k : Fin d, |A j k| := by
              rw [abs_mul]
              calc
                |u j| * |A.mulVec u j| ≤ 1 * |A.mulVec u j| :=
                  mul_le_mul_of_nonneg_right (hu_abs j) (abs_nonneg _)
                _ = |A.mulVec u j| := one_mul _
                _ ≤ ∑ k : Fin d, |A j k| := hmv_abs
            have hneg := neg_abs_le (u j * (A.mulVec u j))
            linarith
          have hsummed := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d)))
            (fun j _ => hterm j)
          have hleft : (∑ j : Fin d, -(∑ k : Fin d, |A j k|)) = -B := by
            simp [B, Finset.sum_neg_distrib]
          have hright :
              (∑ j : Fin d, u j * (A.mulVec u j)) = dotProduct u (A.mulVec u) := by
            simp [dotProduct]
          rw [hleft, hright] at hsummed
          exact hsummed
        have hl2_nonneg : 0 ≤ HighDim.Vocabulary.l2NormSq v := by
          unfold HighDim.Vocabulary.l2NormSq
          exact Finset.sum_nonneg (by intro j _; exact sq_nonneg _)
        have hl2_pos : 0 < HighDim.Vocabulary.l2NormSq v := by
          have hcoord_nonzero : ∃ j : Fin d, v j ≠ 0 := by
            by_contra h
            push_neg at h
            exact hv (funext h)
          rcases hcoord_nonzero with ⟨j, hj⟩
          unfold HighDim.Vocabulary.l2NormSq
          have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin d)), 0 ≤ (v k) ^ 2 := by
            intro k _
            exact sq_nonneg _
          have hle_sum : (v j) ^ 2 ≤ ∑ k : Fin d, (v k) ^ 2 :=
            Finset.single_le_sum hnonneg (Finset.mem_univ j)
          have hsq_pos : 0 < (v j) ^ 2 := sq_pos_of_ne_zero hj
          linarith
        let s : ℝ := Real.sqrt (HighDim.Vocabulary.l2NormSq v)
        have hs_pos : 0 < s := Real.sqrt_pos.2 hl2_pos
        let u : Fin d → ℝ := s⁻¹ • v
        have hu_smul : u = s⁻¹ • v := rfl
        have hu_norm : HighDim.Vocabulary.l2NormSq u = 1 := by
          rw [hu_smul, Statlib.HighDim.Geometry.l2NormSq_smul]
          have hs_sq : s ^ 2 = HighDim.Vocabulary.l2NormSq v := Real.sq_sqrt (le_of_lt hl2_pos)
          rw [← hs_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hs_pos))]
        have hmem : dotProduct u (A.mulVec u) ∈ {x : ℝ | ∃ u' : Fin d → ℝ,
            HighDim.Vocabulary.l2NormSq u' = 1 ∧ x = dotProduct u' (A.mulVec u')} :=
          ⟨u, hu_norm, rfl⟩
        have hinf_le :
            _root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.lambdaMin A ≤
              dotProduct u (A.mulVec u) := by
          unfold PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.lambdaMin
          exact csInf_le hbdd hmem
        have ha_u : a ≤ dotProduct u (A.mulVec u) := le_trans ha hinf_le
        have hscale : dotProduct u (A.mulVec u) = (s⁻¹) ^ 2 * dotProduct v (A.mulVec v) := by
          rw [hu_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
          simp [smul_eq_mul, pow_two, mul_assoc]
        have hs_sq : s ^ 2 = HighDim.Vocabulary.l2NormSq v := Real.sq_sqrt (le_of_lt hl2_pos)
        have hq_scale : dotProduct v (A.mulVec v) =
            HighDim.Vocabulary.l2NormSq v * dotProduct u (A.mulVec u) := by
          rw [← hs_sq, hscale]
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          field_simp [hs_ne]
        rw [hq_scale, mul_comm a]
        exact mul_le_mul_of_nonneg_left ha_u hl2_nonneg
    let Bset : Set Ω := {ω : Ω |
      0 < maxInfNorm (fun i j => X i ω j) ∧
        2 * maxInfNorm (fun i j => X i ω j) * Real.sqrt (d : ℝ) * tau * t / (n : ℝ) ≤
          Real.sqrt (∑ j : Fin d,
            ((-(n : ℝ)⁻¹) * ∑ i : Fin n,
              X i ω j * max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) ^ 2)}
    have hB_tail : μ.real Bset ≤ 2 * (d : ℝ) * Real.exp (-t) := by
      simpa [Bset] using hgrad_tail
    let Cset : Set Ω := {ω : Ω |
      ∀ (r : ℝ), 0 < r →
        2 * _root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.maxL2Norm (fun i j => X i ω j) * r < tau →
          ∀ beta' : Fin d → ℝ,
            ell2Norm (beta' - betaStar) ≤ r →
              _root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.lambdaMin
                (_root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.huberHessian n (fun i j => X i ω j) (fun i => Y i ω) tau beta') ≥
                (1 - (2 * _root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.maxL2Norm (fun i j => X i ω j) * r / tau) ^ 2) * c_l -
                  (_root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.maxL2Norm (fun i j => X i ω j)) ^ 2 *
                    ((2 / tau) ^ (1 + min delta 1) *
                        _root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.vDelta μ Y X betaStar (min delta 1) +
                      (2 * (n : ℝ)) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ))}
    have hC_tail : μ.real Cset > 1 - Real.exp (-t) := by
      simpa [Cset] using hcurvature
    let Tset : Set Ω := {ω : Ω |
      ell2Norm (hatBeta (fun i j => X i ω j) (fun i => Y i ω) - betaStar) ≤
        4 * c_l⁻¹ * maxInfNorm (fun i j => X i ω j) * tau0 * Real.sqrt (d : ℝ) *
          ((t / (n : ℝ)) ^ min (delta / (1 + delta)) (1 / 2 : ℝ))}
    have hB_meas : MeasurableSet Bset := by
      classical
      haveI : Nonempty (Fin n) := ⟨0, hn⟩
      haveI : Nonempty (Fin d) := ⟨0, hd⟩
      have hXcoord : ∀ (i : Fin n) (j : Fin d), Measurable (fun ω => X i ω j) := by
        intro i j
        exact (measurable_pi_apply j).comp (hX i)
      have hYmeas : ∀ i : Fin n, Measurable (fun ω => Y i ω) := hY
      have habs_coord : ∀ (i : Fin n) (j : Fin d),
          Measurable (fun ω => |X i ω j|) := by
        intro i j
        exact measurable_abs.comp (hXcoord i j)
      have hEllInf : ∀ i : Fin n,
          Measurable (fun ω => ellInfNorm (fun j => X i ω j)) := by
        intro i
        have hsup := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin d)))
          Finset.univ_nonempty (f := fun j (ω : Ω) => |X i ω j|)
          (fun j _ => habs_coord i j)
        convert hsup using 1
        funext ω
        simp [ellInfNorm, dif_pos (⟨0, hd⟩ : Nonempty (Fin d))]
      have hLmeas :
          Measurable (fun ω => maxInfNorm (fun i j => X i ω j)) := by
        have hsup := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin n)))
          Finset.univ_nonempty (f := fun i (ω : Ω) => ellInfNorm (fun j => X i ω j))
          (fun i _ => hEllInf i)
        convert hsup using 1
        funext ω
        simp [maxInfNorm, dif_pos (⟨0, hn⟩ : Nonempty (Fin n))]
      have hres : ∀ i : Fin n, Measurable
          (fun ω => resid (Y i ω) (X i ω) betaStar) := by
        intro i
        have hdot : Measurable (fun ω => dotProduct (X i ω) betaStar) := by
          have hsum : Measurable
              (fun ω => ∑ j : Fin d, X i ω j * betaStar j) := by
            refine Finset.measurable_sum _ ?_
            intro j _
            exact (hXcoord i j).mul measurable_const
          simpa [dotProduct] using hsum
        exact (hY i).sub hdot
      have hclip : ∀ i : Fin n, Measurable
          (fun ω => max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) := by
        intro i
        have hmin : Measurable
            (fun ω => min (resid (Y i ω) (X i ω) betaStar) tau) :=
          (hres i).min measurable_const
        exact measurable_const.max hmin
      have hscore : ∀ j : Fin d, Measurable
          (fun ω => (-(n : ℝ)⁻¹) * ∑ i : Fin n,
            X i ω j * max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) := by
        intro j
        have hsum : Measurable
            (fun ω => ∑ i : Fin n, X i ω j *
              max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) := by
          refine Finset.measurable_sum _ ?_
          intro i _
          exact (hXcoord i j).mul (hclip i)
        exact measurable_const.mul hsum
      have hsqsum : Measurable
          (fun ω => ∑ j : Fin d,
            ((-(n : ℝ)⁻¹) * ∑ i : Fin n,
              X i ω j * max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) ^ 2) := by
        refine Finset.measurable_sum _ ?_
        intro j _
        have hsq : Measurable
            (fun ω => ((-(n : ℝ)⁻¹) * ∑ i : Fin n,
              X i ω j * max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) ^ 2) := by
          simpa [pow_two] using (hscore j).mul (hscore j)
        exact hsq
      have hsqrt : Measurable
          (fun ω => Real.sqrt (∑ j : Fin d,
            ((-(n : ℝ)⁻¹) * ∑ i : Fin n,
              X i ω j * max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) ^ 2)) :=
        Real.continuous_sqrt.measurable.comp hsqsum
      have hbound : Measurable
          (fun ω => 2 * maxInfNorm (fun i j => X i ω j) * Real.sqrt (d : ℝ) * tau * t / (n : ℝ)) := by
        have h2 : Measurable (fun _ : Ω => (2 : ℝ)) := measurable_const
        have hsqrtd : Measurable (fun _ : Ω => Real.sqrt (d : ℝ)) := measurable_const
        have htau : Measurable (fun _ : Ω => tau) := measurable_const
        have ht' : Measurable (fun _ : Ω => t) := measurable_const
        have hn' : Measurable (fun _ : Ω => (n : ℝ)) := measurable_const
        exact ((((h2.mul hLmeas).mul hsqrtd).mul htau).mul ht').div hn'
      have hset1 : MeasurableSet {ω : Ω | 0 < maxInfNorm (fun i j => X i ω j)} :=
        hLmeas measurableSet_Ioi
      have hset2 : MeasurableSet {ω : Ω |
          2 * maxInfNorm (fun i j => X i ω j) * Real.sqrt (d : ℝ) * tau * t / (n : ℝ) ≤
            Real.sqrt (∑ j : Fin d,
              ((-(n : ℝ)⁻¹) * ∑ i : Fin n,
                X i ω j * max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) ^ 2)} := by
        have hdiff : Measurable
            (fun ω => Real.sqrt (∑ j : Fin d,
              ((-(n : ℝ)⁻¹) * ∑ i : Fin n,
                X i ω j * max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) ^ 2) -
              2 * maxInfNorm (fun i j => X i ω j) * Real.sqrt (d : ℝ) * tau * t / (n : ℝ)) :=
          hsqrt.sub hbound
        have hpre := hdiff (t := Set.Ici (0 : ℝ)) measurableSet_Ici
        convert hpre using 1
        ext ω
        simp [sub_nonneg]
      have hB_eq : Bset = {ω : Ω | 0 < maxInfNorm (fun i j => X i ω j)} ∩
          {ω : Ω |
            2 * maxInfNorm (fun i j => X i ω j) * Real.sqrt (d : ℝ) * tau * t / (n : ℝ) ≤
              Real.sqrt (∑ j : Fin d,
                ((-(n : ℝ)⁻¹) * ∑ i : Fin n,
                  X i ω j * max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) ^ 2)} := by
        ext ω
        simp [Bset, Set.mem_inter_iff]
      rw [hB_eq]
      exact hset1.inter hset2
    let Hcond : Set Ω := {ω : Ω |
      (empiricalGram n (fun i j => X i ω j)).PosDef ∧
        ∀ v : Fin d → ℝ,
          c_l * HighDim.Vocabulary.l2NormSq v ≤
            dotProduct v ((empiricalGram n (fun i j => X i ω j)).mulVec v) ∧
          dotProduct v ((empiricalGram n (fun i j => X i ω j)).mulVec v) ≤
            c_u * HighDim.Vocabulary.l2NormSq v}
    let Hscale : Set Ω := {ω : Ω |
      (n : ℝ) ≥
        (1 + 2 * max (max (8 * (maxInfNorm (fun i j => X i ω j)) ^ 4 / c_l ^ 2)
          (32 * (maxInfNorm (fun i j => X i ω j)) ^ 2 / c_l))
          (16 * Real.sqrt 2 * (maxInfNorm (fun i j => X i ω j)) ^ 2 / c_l)) *
        (d : ℝ) ^ 2 * t}
    have hcond_ae : ∀ᵐ ω ∂μ, ω ∈ Hcond := by
      simpa [Hcond] using hcond1
    have hscale_ae : ∀ᵐ ω ∂μ, ω ∈ Hscale := by
      simpa [Hscale] using hscale
    have hpoint : ∀ ω : Ω, ω ∈ Cset \ Bset → ω ∈ Hcond → ω ∈ Hscale → ω ∈ Tset := by
      intro ω hω hcondω hscaleω
      classical
      rcases hω with ⟨hCω, hnotBω⟩
      let x : Fin n → Fin d → ℝ := fun i j => X i ω j
      let y : Fin n → ℝ := fun i => Y i ω
      let L : ℝ := maxInfNorm x
      let M : ℝ :=
        PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.maxL2Norm x
      have hquadx : ∀ v : Fin d → ℝ, c_l * HighDim.Vocabulary.l2NormSq v ≤
          dotProduct v ((empiricalGram n x).mulVec v) := by
        have hcondω' : ω ∈ Hcond := hcondω
        simp only [Hcond, Set.mem_setOf_eq] at hcondω'
        intro v
        have hv := (hcondω'.2 v).1
        simpa [x] using hv
      have hMpos : 0 < M := hM_pos x hquadx
      have hMle : M ≤ Real.sqrt (d : ℝ) * L := hM_le x
      have hMnonneg : 0 ≤ M := le_of_lt hMpos
      have hLpos : 0 < L := by
        by_contra hL
        have hLle : L ≤ 0 := le_of_not_gt hL
        have hsqrt_nonneg : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
        have : Real.sqrt (d : ℝ) * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsqrt_nonneg hLle
        linarith
      have hLnonneg : 0 ≤ L := le_of_lt hLpos
      let C0 : ℝ := 1 + 2 * max
        (max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l))
        (16 * Real.sqrt 2 * L ^ 2 / c_l)
      have hscale_ineq : (n : ℝ) ≥ C0 * (d : ℝ) ^ 2 * t := by
        simpa [Hscale, x, L, C0] using hscaleω
      have hC1 : 16 * L ^ 4 / c_l ^ 2 ≤ C0 := by
        dsimp [C0]
        have h1 : 8 * L ^ 4 / c_l ^ 2 ≤ max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l) :=
          le_max_left _ _
        have h2 : 8 * L ^ 4 / c_l ^ 2 ≤
            max (max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l))
              (16 * Real.sqrt 2 * L ^ 2 / c_l) :=
          le_trans h1 (le_max_left _ _)
        calc
          16 * L ^ 4 / c_l ^ 2 = 2 * (8 * L ^ 4 / c_l ^ 2) := by ring
          _ ≤ 2 * max (max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l))
              (16 * Real.sqrt 2 * L ^ 2 / c_l) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ ≤ 1 + 2 * max (max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l))
              (16 * Real.sqrt 2 * L ^ 2 / c_l) := by linarith
      have hC2 : 64 * L ^ 2 / c_l ≤ C0 := by
        dsimp [C0]
        have h1 : 32 * L ^ 2 / c_l ≤ max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l) :=
          le_max_right _ _
        have h2 : 32 * L ^ 2 / c_l ≤
            max (max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l))
              (16 * Real.sqrt 2 * L ^ 2 / c_l) :=
          le_trans h1 (le_max_left _ _)
        calc
          64 * L ^ 2 / c_l = 2 * (32 * L ^ 2 / c_l) := by ring
          _ ≤ 2 * max (max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l))
              (16 * Real.sqrt 2 * L ^ 2 / c_l) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ ≤ 1 + 2 * max (max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l))
              (16 * Real.sqrt 2 * L ^ 2 / c_l) := by linarith
      have hC3 : 32 * Real.sqrt 2 * L ^ 2 / c_l ≤ C0 := by
        dsimp [C0]
        have h1 : 16 * Real.sqrt 2 * L ^ 2 / c_l ≤
            max (max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l))
              (16 * Real.sqrt 2 * L ^ 2 / c_l) :=
          le_max_right _ _
        calc
          32 * Real.sqrt 2 * L ^ 2 / c_l = 2 * (16 * Real.sqrt 2 * L ^ 2 / c_l) := by ring
          _ ≤ 2 * max (max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l))
              (16 * Real.sqrt 2 * L ^ 2 / c_l) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ ≤ 1 + 2 * max (max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l))
              (16 * Real.sqrt 2 * L ^ 2 / c_l) := by linarith
      have hM_sq_le : M ^ 2 ≤ (d : ℝ) * L ^ 2 := by
        have hsqrt_nonneg : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
        have hmul := mul_le_mul hMle hMle hMnonneg
          (mul_nonneg hsqrt_nonneg hLnonneg)
        calc
          M ^ 2 = M * M := by ring
          _ ≤ (Real.sqrt (d : ℝ) * L) * (Real.sqrt (d : ℝ) * L) := hmul
          _ = (Real.sqrt (d : ℝ)) ^ 2 * L ^ 2 := by ring
          _ = (d : ℝ) * L ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      have hM4_le : M ^ 4 ≤ (d : ℝ) ^ 2 * L ^ 4 := by
        have hmul := mul_le_mul hM_sq_le hM_sq_le (sq_nonneg M) (by positivity : 0 ≤ (d : ℝ) * L ^ 2)
        calc
          M ^ 4 = (M ^ 2) * (M ^ 2) := by ring
          _ ≤ ((d : ℝ) * L ^ 2) * ((d : ℝ) * L ^ 2) := hmul
          _ = (d : ℝ) ^ 2 * L ^ 4 := by ring
      have hS1 : 8 * M ^ 4 / c_l ^ 2 * t ≤ (n : ℝ) := by
        have hd2t_nonneg : 0 ≤ (d : ℝ) ^ 2 * t := by positivity
        have hbase : (16 * L ^ 4 / c_l ^ 2) * ((d : ℝ) ^ 2 * t) ≤ (n : ℝ) := by
          calc
            (16 * L ^ 4 / c_l ^ 2) * ((d : ℝ) ^ 2 * t)
                ≤ C0 * ((d : ℝ) ^ 2 * t) :=
                  mul_le_mul_of_nonneg_right hC1 hd2t_nonneg
            _ = C0 * (d : ℝ) ^ 2 * t := by ring
            _ ≤ (n : ℝ) := hscale_ineq
        have hleft : 8 * M ^ 4 / c_l ^ 2 * t ≤
            (16 * L ^ 4 / c_l ^ 2) * ((d : ℝ) ^ 2 * t) := by
          have hdiv : 8 * M ^ 4 / c_l ^ 2 ≤ 8 * ((d : ℝ) ^ 2 * L ^ 4) / c_l ^ 2 := by
            gcongr
          have step1 : 8 * M ^ 4 / c_l ^ 2 * t ≤
              8 * ((d : ℝ) ^ 2 * L ^ 4) / c_l ^ 2 * t :=
            mul_le_mul_of_nonneg_right hdiv (le_of_lt ht)
          have step2 : 8 * ((d : ℝ) ^ 2 * L ^ 4) / c_l ^ 2 * t ≤
              (16 * L ^ 4 / c_l ^ 2) * ((d : ℝ) ^ 2 * t) := by
            have hrhs : (16 * L ^ 4 / c_l ^ 2) * ((d : ℝ) ^ 2 * t) =
                2 * (8 * ((d : ℝ) ^ 2 * L ^ 4) / c_l ^ 2 * t) := by ring
            rw [hrhs]
            have hnonneg : 0 ≤ 8 * ((d : ℝ) ^ 2 * L ^ 4) / c_l ^ 2 * t := by positivity
            linarith
          exact le_trans step1 step2
        exact le_trans hleft hbase
      have hS2 : 32 * M ^ 2 / c_l * t ≤ (n : ℝ) := by
        have hd2t_nonneg : 0 ≤ (d : ℝ) ^ 2 * t := by positivity
        have hbase : (64 * L ^ 2 / c_l) * ((d : ℝ) ^ 2 * t) ≤ (n : ℝ) := by
          calc
            (64 * L ^ 2 / c_l) * ((d : ℝ) ^ 2 * t)
                ≤ C0 * ((d : ℝ) ^ 2 * t) :=
                  mul_le_mul_of_nonneg_right hC2 hd2t_nonneg
            _ = C0 * (d : ℝ) ^ 2 * t := by ring
            _ ≤ (n : ℝ) := hscale_ineq
        have hdR_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hd2_ge_d : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [hdR_ge1]
        have hleft : 32 * M ^ 2 / c_l * t ≤ (64 * L ^ 2 / c_l) * ((d : ℝ) ^ 2 * t) := by
          have hdiv : 32 * M ^ 2 / c_l ≤ 32 * ((d : ℝ) * L ^ 2) / c_l := by
            gcongr
          have step1 : 32 * M ^ 2 / c_l * t ≤ 32 * ((d : ℝ) * L ^ 2) / c_l * t :=
            mul_le_mul_of_nonneg_right hdiv (le_of_lt ht)
          have step2 : 32 * ((d : ℝ) * L ^ 2) / c_l * t ≤
              (64 * L ^ 2 / c_l) * ((d : ℝ) ^ 2 * t) := by
            have hc_pos : 0 < c_l := hcl
            have hdt : 32 * (d : ℝ) * L ^ 2 / c_l * t ≤
                32 * (d : ℝ) ^ 2 * L ^ 2 / c_l * t := by
              gcongr
            have hfin : 32 * (d : ℝ) ^ 2 * L ^ 2 / c_l * t ≤
                64 * (d : ℝ) ^ 2 * L ^ 2 / c_l * t := by
              have hrhs : 64 * (d : ℝ) ^ 2 * L ^ 2 / c_l * t =
                  2 * (32 * (d : ℝ) ^ 2 * L ^ 2 / c_l * t) := by ring
              rw [hrhs]
              have hnonneg : 0 ≤ 32 * (d : ℝ) ^ 2 * L ^ 2 / c_l * t := by positivity
              linarith
            have hrhs_eq : (64 * L ^ 2 / c_l) * ((d : ℝ) ^ 2 * t) =
                64 * (d : ℝ) ^ 2 * L ^ 2 / c_l * t := by ring
            rw [hrhs_eq]
            calc
              32 * ((d : ℝ) * L ^ 2) / c_l * t =
                  32 * (d : ℝ) * L ^ 2 / c_l * t := by ring
              _ ≤ 32 * (d : ℝ) ^ 2 * L ^ 2 / c_l * t := hdt
              _ ≤ 64 * (d : ℝ) ^ 2 * L ^ 2 / c_l * t := hfin
          exact le_trans step1 step2
        exact le_trans hleft hbase
      have hS3 : 16 * Real.sqrt 2 * L * M * Real.sqrt (d : ℝ) * t / c_l < (n : ℝ) := by
        have hd2t_pos : 0 < (d : ℝ) ^ 2 * t := by positivity
        have hbase : (32 * Real.sqrt 2 * L ^ 2 / c_l) * ((d : ℝ) ^ 2 * t) < (n : ℝ) := by
          have hle : (32 * Real.sqrt 2 * L ^ 2 / c_l) * ((d : ℝ) ^ 2 * t) ≤
              C0 * ((d : ℝ) ^ 2 * t) :=
            mul_le_mul_of_nonneg_right hC3 (le_of_lt hd2t_pos)
          have hlt : (32 * Real.sqrt 2 * L ^ 2 / c_l) * ((d : ℝ) ^ 2 * t) <
              C0 * (d : ℝ) ^ 2 * t := by
            have hC0_gt : (32 * Real.sqrt 2 * L ^ 2 / c_l) < C0 := by
              have h1 : 16 * Real.sqrt 2 * L ^ 2 / c_l ≤
                  max (max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l))
                    (16 * Real.sqrt 2 * L ^ 2 / c_l) :=
                le_max_right _ _
              dsimp [C0]
              calc
                32 * Real.sqrt 2 * L ^ 2 / c_l =
                    2 * (16 * Real.sqrt 2 * L ^ 2 / c_l) := by ring
                _ ≤ 2 * max (max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l))
                    (16 * Real.sqrt 2 * L ^ 2 / c_l) :=
                  mul_le_mul_of_nonneg_left h1 (by norm_num)
                _ < 1 + 2 * max (max (8 * L ^ 4 / c_l ^ 2) (32 * L ^ 2 / c_l))
                    (16 * Real.sqrt 2 * L ^ 2 / c_l) := by linarith
            -- strict from positive d^2*t
            have := mul_lt_mul_of_pos_right hC0_gt hd2t_pos
            simpa [mul_assoc] using this
          exact lt_of_lt_of_le hlt hscale_ineq
        have hM_le_sqrtL : M ≤ Real.sqrt (d : ℝ) * L := hMle
        have hcross : L * M * Real.sqrt (d : ℝ) ≤ L ^ 2 * (d : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hM_le_sqrtL hLnonneg
          calc
            L * M * Real.sqrt (d : ℝ) = (L * M) * Real.sqrt (d : ℝ) := by ring
            _ ≤ (L * (Real.sqrt (d : ℝ) * L)) * Real.sqrt (d : ℝ) := by
              exact mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)
            _ = L ^ 2 * (Real.sqrt (d : ℝ)) ^ 2 := by ring
            _ = L ^ 2 * (d : ℝ) := by rw [Real.sq_sqrt (by positivity)]
        have hd2_ge_d : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
          have hdR_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith [hdR_ge1]
        have hcomp : 16 * Real.sqrt 2 * L * M * Real.sqrt (d : ℝ) * t / c_l ≤
            16 * Real.sqrt 2 * L ^ 2 * (d : ℝ) * t / c_l := by
          have hsqrt2_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
          calc
            16 * Real.sqrt 2 * L * M * Real.sqrt (d : ℝ) * t / c_l
                = 16 * Real.sqrt 2 * (L * M * Real.sqrt (d : ℝ)) * t / c_l := by ring
            _ ≤ 16 * Real.sqrt 2 * (L ^ 2 * (d : ℝ)) * t / c_l := by
              gcongr
            _ = 16 * Real.sqrt 2 * L ^ 2 * (d : ℝ) * t / c_l := by ring
        have hmargin : 16 * Real.sqrt 2 * L ^ 2 * (d : ℝ) * t / c_l <
            32 * Real.sqrt 2 * L ^ 2 / c_l * ((d : ℝ) ^ 2 * t) := by
          have hpos : 0 < 16 * Real.sqrt 2 * L ^ 2 * (d : ℝ) * t / c_l := by positivity
          have hstrict : 16 * Real.sqrt 2 * L ^ 2 * (d : ℝ) * t / c_l <
              2 * (16 * Real.sqrt 2 * L ^ 2 * (d : ℝ) * t / c_l) := by linarith
          have hmul := mul_le_mul_of_nonneg_left hd2_ge_d
            (by positivity : 0 ≤ 32 * Real.sqrt 2 * L ^ 2 * t / c_l)
          have hge : 2 * (16 * Real.sqrt 2 * L ^ 2 * (d : ℝ) * t / c_l) ≤
              32 * Real.sqrt 2 * L ^ 2 / c_l * ((d : ℝ) ^ 2 * t) := by
            calc
              2 * (16 * Real.sqrt 2 * L ^ 2 * (d : ℝ) * t / c_l) =
                  (32 * Real.sqrt 2 * L ^ 2 * t / c_l) * (d : ℝ) := by ring
              _ ≤ (32 * Real.sqrt 2 * L ^ 2 * t / c_l) * (d : ℝ) ^ 2 := hmul
              _ = 32 * Real.sqrt 2 * L ^ 2 / c_l * ((d : ℝ) ^ 2 * t) := by ring
          exact lt_of_lt_of_le hstrict hge
        exact lt_of_le_of_lt hcomp (lt_of_lt_of_le hmargin (le_of_lt hbase))
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      let r0 : ℝ := tau / (4 * Real.sqrt 2 * M)
      have hr0_pos : 0 < r0 := by
        dsimp [r0]
        positivity
      have htwoMr_eq : 2 * M * r0 = tau / (2 * Real.sqrt 2) := by
        dsimp [r0]
        field_simp [ne_of_gt hMpos, ne_of_gt hsqrt2_pos]
        ring
      have htwoMr_lt : 2 * M * r0 < tau := by
        rw [htwoMr_eq]
        have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        have hden_gt1 : 1 < 2 * Real.sqrt 2 := by
          nlinarith [Real.sqrt_nonneg 2, hs2]
        rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt 2)]
        nlinarith [htau]
      have hCuse : ∀ (r : ℝ), 0 < r → 2 * M * r < tau →
          ∀ beta' : Fin d → ℝ, ell2Norm (beta' - betaStar) ≤ r →
            PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.lambdaMin
                (PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.huberHessian n x y tau beta') ≥
              (1 - (2 * M * r / tau) ^ 2) * c_l -
                M ^ 2 * ((2 / tau) ^ (1 + min delta 1) *
                    PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.vDelta μ Y X betaStar (min delta 1) +
                  (2 * (n : ℝ)) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) := by
        have hCω' : ω ∈ Cset := hCω
        simp only [Cset, Set.mem_setOf_eq] at hCω'
        intro r hr h2r beta' hbeta'
        have := hCω' r hr (by simpa [M, x] using h2r) beta' (by simpa [x, y] using hbeta')
        simpa [M, x, y] using this
      have hcurv_r := hCuse r0 hr0_pos htwoMr_lt
      have hratio : 2 * M * r0 / tau = 1 / (2 * Real.sqrt 2) := by
        rw [htwoMr_eq]
        field_simp [ne_of_gt htau]
      have hratio_sq : (2 * M * r0 / tau) ^ 2 = 1 / 8 := by
        rw [hratio]
        have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        rw [div_pow]
        have hden : (2 * Real.sqrt 2) ^ 2 = 8 := by
          calc
            (2 * Real.sqrt 2) ^ 2 = 4 * (Real.sqrt 2) ^ 2 := by ring
            _ = 8 := by rw [hs2]; norm_num
        rw [hden]
        norm_num
      have hvDelta :
          PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.vDelta μ Y X betaStar (min delta 1) =
            (avgErrMoment μ Y X betaStar beta).toReal := by
        dsimp [PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.vDelta, beta]
        rfl
      let m0 : ℝ := (avgErrMoment μ Y X betaStar beta).toReal
      have hm0_nonneg : 0 ≤ m0 := ENNReal.toReal_nonneg
      have hmtau : m0 ≤ tau ^ beta * t / (n : ℝ) := by
        have htn_pos : 0 < t / (n : ℝ) := div_pos ht hnR
        have hmul := mul_le_mul_of_nonneg_right hthresh (le_of_lt htn_pos)
        calc
          m0 = (m0 * (n : ℝ) / t) * (t / (n : ℝ)) := by
            dsimp [m0]
            field_simp [ne_of_gt hnR, ne_of_gt ht]
          _ ≤ tau ^ beta * (t / (n : ℝ)) := hmul
          _ = tau ^ beta * t / (n : ℝ) := by ring
      have htau_pow_pos : 0 < tau ^ beta := Real.rpow_pos_of_pos htau beta
      have hquot : m0 / tau ^ beta ≤ t / (n : ℝ) := by
        rw [div_le_iff₀ htau_pow_pos]
        have hrew : (t / (n : ℝ)) * tau ^ beta = tau ^ beta * t / (n : ℝ) := by ring
        rw [hrew]
        exact hmtau
      have htermA_raw : (2 / tau) ^ beta * m0 ≤ 2 ^ beta * t / (n : ℝ) := by
        calc
          (2 / tau) ^ beta * m0 = 2 ^ beta * (m0 / tau ^ beta) := by
            rw [Real.div_rpow (by norm_num) (le_of_lt htau)]
            ring
          _ ≤ 2 ^ beta * (t / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hquot (Real.rpow_nonneg (by norm_num) beta)
          _ = 2 ^ beta * t / (n : ℝ) := by ring
      have h2beta_le : (2 : ℝ) ^ beta ≤ 4 := by
        have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hbeta_le
        have h2r : (2 : ℝ) ^ (2 : ℝ) = 4 := by
          rw [Real.rpow_two]
          norm_num
        simpa [h2r] using hle
      have htdiv_nonneg : 0 ≤ t / (n : ℝ) := by positivity
      have h2beta_nonneg : 0 ≤ (2 : ℝ) ^ beta := Real.rpow_nonneg (by norm_num) beta
      have htermA_raw2 : (2 / tau) ^ beta * m0 ≤ 4 * t / (n : ℝ) := by
        calc
          (2 / tau) ^ beta * m0 ≤ 2 ^ beta * t / (n : ℝ) := htermA_raw
          _ = 2 ^ beta * (t / (n : ℝ)) := by ring
          _ ≤ 4 * (t / (n : ℝ)) := mul_le_mul_of_nonneg_right h2beta_le htdiv_nonneg
          _ = 4 * t / (n : ℝ) := by ring
      have h4le : 4 * M ^ 2 * t / (n : ℝ) ≤ c_l / 8 := by
        rw [div_le_iff₀ hnR]
        have hS2c := mul_le_mul_of_nonneg_right hS2 (le_of_lt hcl)
        have h32 : 32 * M ^ 2 * t ≤ (n : ℝ) * c_l := by
          have heq : (32 * M ^ 2 / c_l * t) * c_l = 32 * M ^ 2 * t := by
            field_simp [ne_of_gt hcl]
          rw [heq] at hS2c
          simpa [mul_comm] using hS2c
        nlinarith [h32]
      have htermA : M ^ 2 * ((2 / tau) ^ beta * m0) ≤ c_l / 8 := by
        calc
          M ^ 2 * ((2 / tau) ^ beta * m0)
              ≤ M ^ 2 * (4 * t / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left htermA_raw2 (sq_nonneg M)
          _ = 4 * M ^ 2 * t / (n : ℝ) := by ring
          _ ≤ c_l / 8 := h4le
      let z : ℝ := M ^ 2 * (2 * (n : ℝ)) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)
      have h2n_pos : 0 < 2 * (n : ℝ) := by positivity
      have hz_eq : z = M ^ 2 * Real.sqrt t / Real.sqrt (2 * (n : ℝ)) := by
        dsimp [z]
        rw [Real.rpow_neg (le_of_lt h2n_pos), ← Real.sqrt_eq_rpow (2 * (n : ℝ)),
          ← Real.sqrt_eq_rpow t]
        have hsqrt_ne : Real.sqrt (2 * (n : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h2n_pos)
        field_simp [hsqrt_ne]
      have hz_sq : z ^ 2 = M ^ 4 * t / (2 * (n : ℝ)) := by
        rw [hz_eq]
        have hsqrt2n_sq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
        have hsqrtt_sq := Real.sq_sqrt (le_of_lt ht)
        calc
          (M ^ 2 * Real.sqrt t / Real.sqrt (2 * (n : ℝ))) ^ 2
              = (M ^ 2) ^ 2 * (Real.sqrt t) ^ 2 / (Real.sqrt (2 * (n : ℝ))) ^ 2 := by ring
          _ = M ^ 4 * t / (2 * (n : ℝ)) := by
            rw [hsqrt2n_sq, hsqrtt_sq]
            ring
      have hz_sq_le : z ^ 2 ≤ (c_l / 4) ^ 2 := by
        have hfrac_nonneg : 0 ≤ c_l ^ 2 / (16 * (n : ℝ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hS1 hfrac_nonneg
        have hL : (8 * M ^ 4 / c_l ^ 2 * t) * (c_l ^ 2 / (16 * (n : ℝ))) =
            M ^ 4 * t / (2 * (n : ℝ)) := by
          field_simp [ne_of_gt hnR, ne_of_gt hcl]
          ring
        have hR : (n : ℝ) * (c_l ^ 2 / (16 * (n : ℝ))) = c_l ^ 2 / 16 := by
          field_simp [ne_of_gt hnR]
        rw [hL, hR] at hmul
        rw [hz_sq]
        calc
          M ^ 4 * t / (2 * (n : ℝ)) ≤ c_l ^ 2 / 16 := hmul
          _ = (c_l / 4) ^ 2 := by ring
      have hz_nonneg : 0 ≤ z := by
        dsimp [z]
        positivity
      have hz_le : z ≤ c_l / 4 := by
        by_contra hle
        have hgt : c_l / 4 < z := lt_of_not_ge hle
        have hc4_nonneg : 0 ≤ c_l / 4 := by positivity
        have hsub_pos : 0 < z - c_l / 4 := sub_pos.mpr hgt
        have hadd_pos : 0 < z + c_l / 4 := by linarith
        have hprod : 0 < (z - c_l / 4) * (z + c_l / 4) := mul_pos hsub_pos hadd_pos
        have hprod_eq : (z - c_l / 4) * (z + c_l / 4) = z ^ 2 - (c_l / 4) ^ 2 := by ring
        rw [hprod_eq] at hprod
        linarith [hz_sq_le]
      have htermB : M ^ 2 * ((2 * (n : ℝ)) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) ≤ c_l / 4 := by
        have hzeq : M ^ 2 * ((2 * (n : ℝ)) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) = z := by
          dsimp [z]
          ring
        rw [hzeq]
        exact hz_le
      have hcurv_RHS :
          c_l / 2 ≤ (1 - (2 * M * r0 / tau) ^ 2) * c_l -
            M ^ 2 * ((2 / tau) ^ (1 + min delta 1) *
                PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.vDelta μ Y X betaStar (min delta 1) +
              (2 * (n : ℝ)) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) := by
        rw [hratio_sq, hvDelta]
        have hbeta_plus : 1 + min delta 1 = beta := rfl
        rw [hbeta_plus]
        have hAB : M ^ 2 * ((2 / tau) ^ beta * m0 +
            (2 * (n : ℝ)) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) =
            M ^ 2 * ((2 / tau) ^ beta * m0) +
              M ^ 2 * ((2 * (n : ℝ)) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) := by ring
        rw [hAB]
        linarith [htermA, htermB, hcl]
      have hcurv_all : ∀ beta' : Fin d → ℝ, ell2Norm (beta' - betaStar) ≤ r0 →
          PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.lambdaMin
              (PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.huberHessian n x y tau beta') ≥
            c_l / 2 := by
        intro beta' hbeta'
        exact le_trans hcurv_RHS (hcurv_r beta' hbeta')
      have hcurv_child : ∀ beta' : Fin d → ℝ, ell2Norm (beta' - betaStar) ≤ r0 →
          ∀ v : Fin d → ℝ, (c_l / 2) * HighDim.Vocabulary.l2NormSq v ≤
            dotProduct v
              (Matrix.mulVec (fun j k : Fin d => (n : ℝ)⁻¹ * ∑ i : Fin n,
                x i j * x i k *
                  (if |y i - dotProduct (x i) beta'| ≤ tau then (1 : ℝ) else 0)) v) := by
        intro beta' hbeta' v
        have hlow := hcurv_all beta' hbeta'
        have hquad := hlambda_quad
          (PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.huberHessian n x y tau beta')
          (c_l / 2) hlow v
        have hmat : PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.huberHessian n x y tau beta' =
            (fun j k : Fin d => (n : ℝ)⁻¹ * ∑ i : Fin n,
              x i j * x i k *
                (if |y i - dotProduct (x i) beta'| ≤ tau then (1 : ℝ) else 0)) := by
          ext j k
          simp only [PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported.huberHessian]
        rw [hmat] at hquad
        exact hquad
      let g : ℝ := 2 * L * Real.sqrt (d : ℝ) * tau * t / (n : ℝ)
      have hsqrt_sum_lt :
          Real.sqrt (∑ j : Fin d,
            ((-(n : ℝ)⁻¹) * ∑ i : Fin n,
              X i ω j * max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) ^ 2) < g := by
        by_contra hge
        have hle : g ≤ Real.sqrt (∑ j : Fin d,
            ((-(n : ℝ)⁻¹) * ∑ i : Fin n,
              X i ω j * max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) ^ 2) :=
          le_of_not_gt hge
        apply hnotBω
        have hLpos_raw : 0 < maxInfNorm (fun i j => X i ω j) := by
          simpa [x, L] using hLpos
        simpa [Bset, g, x, L] using And.intro hLpos_raw hle
      have hclip_eq : ∀ s : ℝ,
          (if 0 ≤ s then min s tau else max s (-tau)) = max (-tau) (min s tau) := by
        intro s
        by_cases hs : 0 ≤ s
        · have hmin_nonneg : 0 ≤ min s tau := le_min hs (le_of_lt htau)
          rw [if_pos hs, max_eq_right (by linarith)]
        · have hsneg : s < 0 := lt_of_not_ge hs
          have hmin_eq : min s tau = s := min_eq_left (le_of_lt (lt_trans hsneg htau))
          rw [if_neg hs, hmin_eq, max_comm]
      let gradVec : Fin d → ℝ := fun j =>
        -((n : ℝ)⁻¹ * ∑ i : Fin n, x i j *
          (let s : ℝ := y i - dotProduct (x i) betaStar
           if 0 ≤ s then min s tau else max s (-tau)))
      have hcoord_eq : ∀ j : Fin d,
          gradVec j =
            (-(n : ℝ)⁻¹) * ∑ i : Fin n,
              X i ω j * max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau) := by
        intro j
        have hsum_eq :
            (∑ i : Fin n, x i j *
              (let s : ℝ := y i - dotProduct (x i) betaStar
               if 0 ≤ s then min s tau else max s (-tau))) =
            ∑ i : Fin n,
              X i ω j * max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          have hc := congrArg (fun z => x i j * z)
            (hclip_eq (resid (Y i ω) (X i ω) betaStar))
          simpa [x, y, resid] using hc
        dsimp [gradVec]
        rw [hsum_eq]
        ring
      have hnorm_eq : ell2Norm gradVec =
          Real.sqrt (∑ j : Fin d,
            ((-(n : ℝ)⁻¹) * ∑ i : Fin n,
              X i ω j * max (-tau) (min (resid (Y i ω) (X i ω) betaStar) tau)) ^ 2) := by
        unfold ell2Norm HighDim.Vocabulary.l2NormSq
        congr 1
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hcoord_eq j]
      have hgrad_le_g : ell2Norm gradVec ≤ g := by
        rw [hnorm_eq]
        exact le_of_lt hsqrt_sum_lt
      have hS3_mul :
          16 * Real.sqrt 2 * L * M * Real.sqrt (d : ℝ) * t < (n : ℝ) * c_l := by
        have := hS3
        rw [div_lt_iff₀ hcl] at this
        simpa [mul_assoc] using this
      have hg : g < (c_l / 2) * r0 := by
        dsimp [g, r0]
        have hfrac_pos : 0 < tau / (8 * Real.sqrt 2 * M) := by positivity
        have hmul := mul_lt_mul_of_pos_right hS3_mul hfrac_pos
        have hleft_eq : (16 * Real.sqrt 2 * L * M * Real.sqrt (d : ℝ) * t) *
            (tau / (8 * Real.sqrt 2 * M)) = 2 * L * Real.sqrt (d : ℝ) * tau * t := by
          field_simp [ne_of_gt hMpos, ne_of_gt hsqrt2_pos]
          ring
        have hright_eq : ((n : ℝ) * c_l) * (tau / (8 * Real.sqrt 2 * M)) =
            (n : ℝ) * (c_l * tau / (8 * Real.sqrt 2 * M)) := by ring
        rw [hleft_eq, hright_eq] at hmul
        rw [div_lt_iff₀ hnR]
        have hrhs : ((c_l / 2) * (tau / (4 * Real.sqrt 2 * M))) * (n : ℝ) =
            (n : ℝ) * (c_l * tau / (8 * Real.sqrt 2 * M)) := by
          field_simp [ne_of_gt hMpos, ne_of_gt hsqrt2_pos]
          ring
        rw [hrhs]
        exact hmul
      have hdet :=
        huber_local_curvature_minimizer_distance_b12a2fbb n d hn hd x y betaStar
          (hatBeta x y) tau r0 (c_l / 2) g htau hr0_pos (by positivity) hg
          (hmin_tau x y) hcurv_child hgrad_le_g
      have hdet_simpl : g / (c_l / 2) = 4 * L * Real.sqrt (d : ℝ) * tau * t / (c_l * (n : ℝ)) := by
        dsimp [g]
        field_simp [ne_of_gt hcl, ne_of_gt hnR]
        ring
      have ha_pos : 0 < t / (n : ℝ) := div_pos ht hnR
      have hnt_eq : (n : ℝ) / t = (t / (n : ℝ))⁻¹ := by
        field_simp [ne_of_gt hnR, ne_of_gt ht]
      have hpow_eq :
          ((n : ℝ) / t) ^ (1 / beta) * (t / (n : ℝ)) =
            (t / (n : ℝ)) ^ (1 - 1 / beta) := by
        rw [hnt_eq, Real.inv_rpow (le_of_lt ha_pos) (1 / beta)]
        calc
          ((t / (n : ℝ)) ^ (1 / beta))⁻¹ * (t / (n : ℝ))
              = (t / (n : ℝ)) ^ (1 : ℝ) / (t / (n : ℝ)) ^ (1 / beta) := by
                rw [Real.rpow_one, div_eq_mul_inv]
                ring
          _ = (t / (n : ℝ)) ^ ((1 : ℝ) - 1 / beta) := by
                rw [Real.rpow_sub ha_pos (1 : ℝ) (1 / beta)]
      have hpow_exp_min :
          (t / (n : ℝ)) ^ (1 - 1 / beta) =
            (t / (n : ℝ)) ^ min (delta / (1 + delta)) (1 / 2 : ℝ) := by
        rw [← hExpMin]
      have hfinal_bound :
          g / (c_l / 2) ≤
            4 * c_l⁻¹ * L * tau0 * Real.sqrt (d : ℝ) *
              ((t / (n : ℝ)) ^ min (delta / (1 + delta)) (1 / 2 : ℝ)) := by
        rw [hdet_simpl]
        have hfirst : 4 * L * Real.sqrt (d : ℝ) * tau * t / (c_l * (n : ℝ)) =
            4 * c_l⁻¹ * L * tau0 * Real.sqrt (d : ℝ) *
              (((n : ℝ) / t) ^ (1 / beta) * (t / (n : ℝ))) := by
          dsimp [tau]
          field_simp [ne_of_gt hcl, ne_of_gt hnR]
        rw [hfirst, hpow_eq, hpow_exp_min]
      have hbound : ell2Norm (hatBeta x y - betaStar) ≤
          4 * c_l⁻¹ * L * tau0 * Real.sqrt (d : ℝ) *
            ((t / (n : ℝ)) ^ min (delta / (1 + delta)) (1 / 2 : ℝ)) := by
        exact le_trans hdet hfinal_bound
      have hTmem : ω ∈ Tset := by
        have hbound' : ell2Norm (hatBeta (fun i j => X i ω j) (fun i => Y i ω) - betaStar) ≤
            4 * c_l⁻¹ * maxInfNorm (fun i j => X i ω j) * tau0 * Real.sqrt (d : ℝ) *
              ((t / (n : ℝ)) ^ min (delta / (1 + delta)) (1 / 2 : ℝ)) := by
          simpa [x, y, L] using hbound
        simpa [Tset] using hbound'
      exact hTmem
    let N : Set Ω := {ω : Ω | ω ∉ Hcond} ∪ {ω : Ω | ω ∉ Hscale}
    have hN1 : μ {ω : Ω | ω ∉ Hcond} = 0 := by
      simpa [Set.mem_setOf_eq] using (MeasureTheory.ae_iff.mp hcond_ae)
    have hN2 : μ {ω : Ω | ω ∉ Hscale} = 0 := by
      simpa [Set.mem_setOf_eq] using (MeasureTheory.ae_iff.mp hscale_ae)
    have hN : μ N = 0 := MeasureTheory.measure_union_null hN1 hN2
    have hNreal : μ.real N = 0 :=
      (MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top μ N)).mpr hN
    have hdiff_sub : Cset \ Bset ⊆ Tset ∪ N := by
      intro ω hω
      by_cases hc : ω ∈ Hcond
      · by_cases hs : ω ∈ Hscale
        · exact Or.inl (hpoint ω hω hc hs)
        · exact Or.inr (Or.inr hs)
      · exact Or.inr (Or.inl hc)
    have hCT : μ.real (Cset \ Bset) ≤ μ.real Tset := by
      calc
        μ.real (Cset \ Bset) ≤ μ.real (Tset ∪ N) :=
          MeasureTheory.measureReal_mono hdiff_sub
        _ ≤ μ.real Tset + μ.real N := MeasureTheory.measureReal_union_le Tset N
        _ = μ.real Tset := by rw [hNreal, add_zero]
    have hsplit := MeasureTheory.measureReal_inter_add_diff (μ := μ) (s := Cset) (t := Bset) hB_meas
    have hinter_le : μ.real (Cset ∩ Bset) ≤ μ.real Bset :=
      MeasureTheory.measureReal_mono Set.inter_subset_right
    have hdiff_ge : μ.real Cset - μ.real Bset ≤ μ.real (Cset \ Bset) := by
      linarith
    have hfinal : μ.real Tset ≥ 1 - (2 * (d : ℝ) + 1) * Real.exp (-t) := by
      linarith
    simpa [Tset] using hfinal
  /- @proof-region region.root.5a57431de1fb end -/

end Statlib.Imported

-- Paper root revision 3bc05e24-01de-4ab3-96a3-9ce8a0042f31

