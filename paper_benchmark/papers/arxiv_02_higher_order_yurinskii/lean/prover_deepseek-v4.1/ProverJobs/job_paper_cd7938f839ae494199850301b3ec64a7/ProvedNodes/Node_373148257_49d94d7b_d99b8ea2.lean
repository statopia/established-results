import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base

namespace PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem g_smooth_increment_bound_49d94d7b : ∀ (d : ℕ) (hd : 1 ≤ d)
    (A : Set (Fin d → ℝ))
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (η : ℝ) (hη : 0 < η)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (x y : Fin d → ℝ),
    |gSmooth A p η (x + y) - gSmooth A p η x| ≤ (lpNorm p y) ^ γ / η ^ γ := by
  /- @proof-region region.target-node.session.9bccd5773cd17a86 begin -/
  intro d hd A p hp η hη γ hγ0 hγ1 x y
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  letI : Fact (1 ≤ p) := ⟨hp⟩
  have hlpNorm_eq_norm (z : Fin d → ℝ) :
      lpNorm p z = ‖(WithLp.toLp p z : PiLp p (fun _ : Fin d => ℝ))‖ := by
    by_cases hp_top : p = ⊤
    · subst p
      rw [lpNorm, if_pos rfl, PiLp.norm_eq_ciSup]
      simp only [Real.norm_eq_abs]
      apply le_antisymm
      · have hne : (Set.range fun j : Fin d => |z j|).Nonempty :=
          ⟨|z ⟨0, by omega⟩|, Set.mem_range_self _⟩
        have hbdd : BddAbove (Set.range fun j : Fin d => |z j|) := by
          refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d => |z j|), ?_⟩
          rintro a ⟨j, rfl⟩
          exact Finset.le_sup' (fun j : Fin d => |z j|) (Finset.mem_univ j)
        refine csSup_le hne ?_
        rintro a ⟨j, rfl⟩
        exact le_ciSup hbdd j
      · refine ciSup_le ?_
        intro j
        have hbdd : BddAbove (Set.range fun j : Fin d => |z j|) := by
          refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d => |z j|), ?_⟩
          rintro a ⟨i, rfl⟩
          exact Finset.le_sup' (fun j : Fin d => |z j|) (Finset.mem_univ i)
        exact le_csSup hbdd ⟨j, rfl⟩
    · have hp0 : 0 < p.toReal :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (show (0 : ℝ≥0∞) < 1 by norm_num) hp)) hp_top
      rw [lpNorm, if_neg hp_top, PiLp.norm_eq_sum hp0]
      simp
  have hlpNorm_nonneg (z : Fin d → ℝ) : 0 ≤ lpNorm p z := by
    rw [hlpNorm_eq_norm]
    exact norm_nonneg _
  have hlpNorm_neg (z : Fin d → ℝ) : lpNorm p (-z) = lpNorm p z := by
    rw [hlpNorm_eq_norm, hlpNorm_eq_norm]
    have hneg : (WithLp.toLp p (-z) : PiLp p (fun _ : Fin d => ℝ)) =
        -(WithLp.toLp p z : PiLp p (fun _ : Fin d => ℝ)) := rfl
    rw [hneg, norm_neg]
  have hlpNorm_add_le (z w : Fin d → ℝ) :
      lpNorm p (z + w) ≤ lpNorm p z + lpNorm p w := by
    rw [hlpNorm_eq_norm, hlpNorm_eq_norm, hlpNorm_eq_norm]
    have hadd : (WithLp.toLp p (z + w) : PiLp p (fun _ : Fin d => ℝ)) =
        (WithLp.toLp p z : PiLp p (fun _ : Fin d => ℝ)) +
          (WithLp.toLp p w : PiLp p (fun _ : Fin d => ℝ)) := rfl
    rw [hadd]
    exact norm_add_le _ _
  let B : Set (Fin d → ℝ) := strictEnlarge A p η
  by_cases hB : B = ∅
  · have hB' : strictEnlarge A p η = ∅ := by simpa [B] using hB
    have hg0 : ∀ z, gSmooth A p η z = 0 := by
      intro z
      have htop : distSet p (strictEnlarge A p η) z = ⊤ := by
        rw [hB']
        simp [distSet]
      simp [gSmooth, htop]
    rw [hg0 (x + y), hg0 x]
    simp only [sub_self, abs_zero]
    exact div_nonneg (Real.rpow_nonneg (hlpNorm_nonneg y) γ)
      (Real.rpow_pos_of_pos hη γ).le
  · have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hB
    have hdist_ne_top (z : Fin d → ℝ) : distSet p B z ≠ ⊤ := by
      obtain ⟨b0, hb0⟩ := hBne
      have hle : distSet p B z ≤
          ENNReal.ofReal (lpNorm p (z - b0)) := by
        exact iInf_le (fun b : B => ENNReal.ofReal (lpNorm p (z - (b : Fin d → ℝ))))
          ⟨b0, hb0⟩
      have hlt : distSet p B z < ⊤ :=
        lt_of_le_of_lt hle ENNReal.ofReal_lt_top
      exact ne_of_lt hlt
    have hdist_step (w v : Fin d → ℝ) :
        (distSet p B (w + v)).toReal ≤ lpNorm p v + (distSet p B w).toReal := by
      apply _root_.le_of_forall_pos_le_add
      intro ε hε
      have hDne := hdist_ne_top w
      have hsum_nonneg : 0 ≤ (distSet p B w).toReal + ε :=
        add_nonneg ENNReal.toReal_nonneg hε.le
      have hD_lt : distSet p B w < ENNReal.ofReal ((distSet p B w).toReal + ε) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hDne]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)).mpr (by linarith [hε])
      have hex : ∃ b : B, ENNReal.ofReal (lpNorm p (w - (b : Fin d → ℝ))) <
          ENNReal.ofReal ((distSet p B w).toReal + ε) := by
        by_contra h
        push_neg at h
        have hle_all : ENNReal.ofReal ((distSet p B w).toReal + ε) ≤ distSet p B w :=
          le_iInf h
        exact (not_le_of_gt hD_lt) hle_all
      obtain ⟨b, hb⟩ := hex
      have hb_le : lpNorm p (w - (b : Fin d → ℝ)) ≤
          (distSet p B w).toReal + ε :=
        (ENNReal.ofReal_le_ofReal_iff hsum_nonneg).mp (le_of_lt hb)
      have hle_b : distSet p B (w + v) ≤
          ENNReal.ofReal (lpNorm p ((w + v) - (b : Fin d → ℝ))) :=
        iInf_le (fun b : B => ENNReal.ofReal (lpNorm p ((w + v) - (b : Fin d → ℝ)))) b
      have htri : lpNorm p ((w + v) - (b : Fin d → ℝ)) ≤
          lpNorm p v + lpNorm p (w - (b : Fin d → ℝ)) := by
        have hvec : (w + v) - (b : Fin d → ℝ) = v + (w - (b : Fin d → ℝ)) := by abel
        rw [hvec]
        exact hlpNorm_add_le v (w - (b : Fin d → ℝ))
      calc
        (distSet p B (w + v)).toReal
            ≤ lpNorm p ((w + v) - (b : Fin d → ℝ)) := by
                have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_b
                simpa [hlpNorm_nonneg] using hmono
        _ ≤ lpNorm p v + lpNorm p (w - (b : Fin d → ℝ)) := htri
        _ ≤ lpNorm p v + ((distSet p B w).toReal + ε) := by linarith
        _ = lpNorm p v + (distSet p B w).toReal + ε := by ring
    let δx : ℝ := (distSet p B x).toReal
    let δxy : ℝ := (distSet p B (x + y)).toReal
    have hdist_abs : |δxy - δx| ≤ lpNorm p y := by
      have hfwd : δxy ≤ lpNorm p y + δx := hdist_step x y
      have hback : δx ≤ lpNorm p y + δxy := by
        have h := hdist_step (x + y) (-y)
        have hvec : (x + y) + (-y) = x := by abel
        rw [hvec, hlpNorm_neg y] at h
        exact h
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hgxy : gSmooth A p η (x + y) = max 0 (1 - δxy / η) := by
      have hne : distSet p (strictEnlarge A p η) (x + y) ≠ ⊤ := by
        simpa [B] using hdist_ne_top (x + y)
      rw [gSmooth, if_neg hne]
    have hgx : gSmooth A p η x = max 0 (1 - δx / η) := by
      have hne : distSet p (strictEnlarge A p η) x ≠ ⊤ := by
        simpa [B] using hdist_ne_top x
      rw [gSmooth, if_neg hne]
    have hmax_lip (a b : ℝ) :
        |max 0 (1 - a / η) - max 0 (1 - b / η)| ≤ |a - b| / η := by
      have hmax : |max 0 (1 - a / η) - max 0 (1 - b / η)| ≤
          |(1 - a / η) - (1 - b / η)| := by
        simpa [max_comm] using
          (abs_max_sub_max_le_abs (α := ℝ) (1 - a / η) (1 - b / η) 0)
      have huv : |(1 - a / η) - (1 - b / η)| = |a - b| / η := by
        have hsub : (1 - a / η) - (1 - b / η) = (b - a) / η := by
          field_simp [hη.ne']
          ring
        rw [hsub, abs_div, abs_of_pos hη, abs_sub_comm]
      linarith
    have hg_lip : |gSmooth A p η (x + y) - gSmooth A p η x| ≤
        lpNorm p y / η := by
      rw [hgxy, hgx]
      calc
        |max 0 (1 - δxy / η) - max 0 (1 - δx / η)| ≤ |δxy - δx| / η :=
          hmax_lip δxy δx
        _ ≤ lpNorm p y / η := div_le_div_of_nonneg_right hdist_abs hη.le
    have hdelta_nonneg : 0 ≤ δxy ∧ 0 ≤ δx :=
      ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
    have hgxy_range : 0 ≤ max 0 (1 - δxy / η) ∧ max 0 (1 - δxy / η) ≤ 1 := by
      constructor
      · exact le_max_left _ _
      · refine max_le zero_le_one ?_
        have : 0 ≤ δxy / η := div_nonneg hdelta_nonneg.1 hη.le
        linarith
    have hgx_range : 0 ≤ max 0 (1 - δx / η) ∧ max 0 (1 - δx / η) ≤ 1 := by
      constructor
      · exact le_max_left _ _
      · refine max_le zero_le_one ?_
        have : 0 ≤ δx / η := div_nonneg hdelta_nonneg.2 hη.le
        linarith
    have hg_one :
        |gSmooth A p η (x + y) - gSmooth A p η x| ≤ 1 := by
      rw [hgxy, hgx]
      exact abs_le.mpr ⟨by linarith [hgxy_range.1, hgx_range.2],
        by linarith [hgxy_range.2, hgx_range.1]⟩
    have hg_min :
        |gSmooth A p η (x + y) - gSmooth A p η x| ≤
          min (lpNorm p y / η) 1 :=
      le_min hg_lip hg_one
    have ht_nonneg : 0 ≤ lpNorm p y / η :=
      div_nonneg (hlpNorm_nonneg y) hη.le
    have hmin_rpow : min (lpNorm p y / η) 1 ≤
        (lpNorm p y / η) ^ γ := by
      by_cases ht : lpNorm p y / η ≤ 1
      · rw [min_eq_left ht]
        have hγinv : 1 ≤ 1 / γ := by
          rw [le_div_iff₀ hγ0]
          simpa using hγ1
        have hpow_le : (lpNorm p y / η) ^ (1 / γ) ≤ lpNorm p y / η :=
          Real.rpow_le_self_of_le_one ht_nonneg ht hγinv
        have hraise : ((lpNorm p y / η) ^ (1 / γ)) ^ γ ≤
            (lpNorm p y / η) ^ γ :=
          Real.rpow_le_rpow (Real.rpow_nonneg ht_nonneg _) hpow_le hγ0.le
        have hmul : ((lpNorm p y / η) ^ (1 / γ)) ^ γ = lpNorm p y / η := by
          rw [← Real.rpow_mul ht_nonneg]
          have hprod : (1 / γ) * γ = 1 := by
            field_simp [hγ0.ne']
          rw [hprod, Real.rpow_one]
        rwa [hmul] at hraise
      · rw [min_eq_right (le_of_not_ge ht)]
        exact Real.one_le_rpow (le_of_not_ge ht) hγ0.le
    have hbound :
        |gSmooth A p η (x + y) - gSmooth A p η x| ≤
          (lpNorm p y / η) ^ γ :=
      le_trans hg_min hmin_rpow
    simpa [Real.div_rpow (hlpNorm_nonneg y) hη.le γ] using hbound
  /- @proof-region region.target-node.session.9bccd5773cd17a86 end -/

end Statlib.Imported

