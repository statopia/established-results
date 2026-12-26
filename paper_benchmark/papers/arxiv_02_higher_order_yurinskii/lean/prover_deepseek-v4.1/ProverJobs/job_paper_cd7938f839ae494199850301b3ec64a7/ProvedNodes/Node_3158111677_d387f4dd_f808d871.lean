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
theorem g_smooth_increment_bound_d387f4dd : ∀ (d : ℕ) (hd : 1 ≤ d) (A : Set (Fin d → ℝ))
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (η : ℝ) (hη : 0 < η) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (u h : Fin d → ℝ),
    |gSmooth A p η (u + h) - gSmooth A p η u| ≤
      lpNorm p h ^ γ / η ^ γ := by
  /- @proof-region region.target-node.session.af418e576c1d2e1b begin -/
  intro d hd A p hp η hη γ hγ0 hγ1 u h
  have hlp_nonneg : ∀ x : Fin d → ℝ, 0 ≤ lpNorm p x := by
    intro x
    by_cases hptop : p = ⊤
    · simp only [lpNorm, hptop, if_true]
      have hbdd : BddAbove (Set.range fun j : Fin d => |x j|) :=
        (Set.finite_range (fun j : Fin d => |x j|)).bddAbove
      have hmem : |x ⟨0, by omega⟩| ∈ Set.range fun j : Fin d => |x j| :=
        ⟨⟨0, by omega⟩, rfl⟩
      exact le_trans (abs_nonneg _) (le_csSup hbdd hmem)
    · simp only [lpNorm, hptop, if_false]
      exact Real.rpow_nonneg
        (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg (x j)) _) _
  have hlp_tri : ∀ a b : Fin d → ℝ,
      lpNorm p (a + b) ≤ lpNorm p a + lpNorm p b := by
    intro a b
    by_cases hptop : p = ⊤
    · simp only [lpNorm, hptop, if_true]
      apply csSup_le
      · exact ⟨_, ⟨⟨0, by omega⟩, rfl⟩⟩
      · rintro _ ⟨j, rfl⟩
        have hbA : BddAbove (Set.range fun k : Fin d => |a k|) :=
          (Set.finite_range (fun k : Fin d => |a k|)).bddAbove
        have hbB : BddAbove (Set.range fun k : Fin d => |b k|) :=
          (Set.finite_range (fun k : Fin d => |b k|)).bddAbove
        calc
          |(a + b) j| = |a j + b j| := by rfl
          _ ≤ |a j| + |b j| := abs_add_le _ _
          _ ≤ sSup (Set.range fun k : Fin d => |a k|) +
              sSup (Set.range fun k : Fin d => |b k|) :=
            add_le_add (le_csSup hbA ⟨j, rfl⟩) (le_csSup hbB ⟨j, rfl⟩)
    · simp only [lpNorm, hptop, if_false]
      have hp_real : 1 ≤ p.toReal := by
        have hmono := ENNReal.toReal_mono hptop hp
        simpa using hmono
      simpa using Real.Lp_add_le (Finset.univ : Finset (Fin d))
        (fun j => a j) (fun j => b j) (p := p.toReal) hp_real
  have hlp_symm : ∀ x : Fin d → ℝ, lpNorm p (-x) = lpNorm p x := by
    intro x
    simp only [lpNorm, Pi.neg_apply, abs_neg]
  let B : Set (Fin d → ℝ) := strictEnlarge A p η
  by_cases hB : B.Nonempty
  · rcases hB with ⟨y0, hy0⟩
    have hfinite : ∀ x : Fin d → ℝ, distSet p B x ≠ ⊤ := by
      intro x
      have hle : distSet p B x ≤ ENNReal.ofReal (lpNorm p (x - y0)) := by
        exact iInf_le (fun y : B => ENNReal.ofReal (lpNorm p (x - (y : Fin d → ℝ))))
          ⟨y0, hy0⟩
      exact ne_of_lt (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
    have hdist_step : ∀ x k : Fin d → ℝ,
        distSet p B (x + k) ≤
          distSet p B x + ENNReal.ofReal (lpNorm p k) := by
      intro x k
      have hterm : ∀ y : B,
          ENNReal.ofReal (lpNorm p (x + k - (y : Fin d → ℝ))) ≤
            ENNReal.ofReal (lpNorm p (x - (y : Fin d → ℝ))) +
              ENNReal.ofReal (lpNorm p k) := by
        intro y
        have heq : x + k - (y : Fin d → ℝ) =
            (x - (y : Fin d → ℝ)) + k := by abel
        rw [heq]
        calc
          ENNReal.ofReal (lpNorm p ((x - (y : Fin d → ℝ)) + k))
              ≤ ENNReal.ofReal (lpNorm p (x - (y : Fin d → ℝ)) + lpNorm p k) :=
                ENNReal.ofReal_le_ofReal (hlp_tri _ _)
          _ = ENNReal.ofReal (lpNorm p (x - (y : Fin d → ℝ))) +
                ENNReal.ofReal (lpNorm p k) :=
                ENNReal.ofReal_add (hlp_nonneg _) (hlp_nonneg _)
      have hleinf : distSet p B (x + k) ≤
          ⨅ y : B, (ENNReal.ofReal (lpNorm p (x - (y : Fin d → ℝ))) +
            ENNReal.ofReal (lpNorm p k)) :=
        iInf_mono hterm
      calc
        distSet p B (x + k) ≤ _ := hleinf
        _ = (⨅ y : B, ENNReal.ofReal (lpNorm p (x - (y : Fin d → ℝ)))) +
              ENNReal.ofReal (lpNorm p k) := by
          rw [← ENNReal.iInf_add]
        _ = distSet p B x + ENNReal.ofReal (lpNorm p k) := rfl
    have hreal_step : ∀ x k : Fin d → ℝ,
        (distSet p B (x + k)).toReal ≤
          (distSet p B x).toReal + lpNorm p k := by
      intro x k
      have hbne : distSet p B x + ENNReal.ofReal (lpNorm p k) ≠ ⊤ := by
        apply ne_of_lt
        exact ENNReal.add_lt_top.mpr
          ⟨lt_top_iff_ne_top.mpr (hfinite x), ENNReal.ofReal_lt_top⟩
      have htr := ENNReal.toReal_mono hbne (hdist_step x k)
      simpa [ENNReal.toReal_add (hfinite x) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (hlp_nonneg k)] using htr
    have hbound_real :
        |(distSet p B (u + h)).toReal - (distSet p B u).toReal| ≤ lpNorm p h := by
      have h1 := hreal_step u h
      have h2a := hreal_step (u + h) (-h)
      have hcancel : u + h + (-h) = u := by abel
      have h2 : (distSet p B u).toReal ≤
          (distSet p B (u + h)).toReal + lpNorm p h := by
        simpa [hcancel, hlp_symm h] using h2a
      rw [abs_le]
      constructor <;> linarith
    let d1 := (distSet p B (u + h)).toReal
    let d0 := (distSet p B u).toReal
    have hfin1 : distSet p (strictEnlarge A p η) (u + h) ≠ ⊤ := by
      simpa [B] using hfinite (u + h)
    have hfin0 : distSet p (strictEnlarge A p η) u ≠ ⊤ := by
      simpa [B] using hfinite u
    have hg1 : gSmooth A p η (u + h) = max 0 (1 - d1 / η) := by
      rw [gSmooth, if_neg hfin1]
    have hg0 : gSmooth A p η u = max 0 (1 - d0 / η) := by
      rw [gSmooth, if_neg hfin0]
    have hmax_lip : ∀ x y : ℝ, |max 0 x - max 0 y| ≤ |x - y| := by
      intro x y
      have hx_le : x ≤ y + |x - y| := by
        have := le_abs_self (x - y)
        linarith
      have hy_le : y ≤ x + |x - y| := by
        have := neg_le_abs (x - y)
        linarith
      have hy_max : y ≤ max 0 y := le_max_right _ _
      have hx_max : x ≤ max 0 x := le_max_right _ _
      have hmaxx : max 0 x ≤ max 0 y + |x - y| := by
        apply max_le
        · exact le_trans (le_max_left _ _) (le_add_of_nonneg_right (abs_nonneg _))
        · linarith
      have hmaxy : max 0 y ≤ max 0 x + |x - y| := by
        apply max_le
        · exact le_trans (le_max_left _ _) (le_add_of_nonneg_right (abs_nonneg _))
        · linarith
      rw [abs_le]
      constructor <;> linarith
    have hdiff_g_lip :
        |gSmooth A p η (u + h) - gSmooth A p η u| ≤ lpNorm p h / η := by
      rw [hg1, hg0]
      calc
        |max 0 (1 - d1 / η) - max 0 (1 - d0 / η)|
            ≤ |(1 - d1 / η) - (1 - d0 / η)| := hmax_lip _ _
        _ = |d1 - d0| / η := by
          have hxy : (1 - d1 / η) - (1 - d0 / η) = (d0 - d1) / η := by ring
          rw [hxy, abs_div, abs_sub_comm d0 d1, abs_of_pos hη]
        _ ≤ lpNorm p h / η :=
          div_le_div_of_nonneg_right hbound_real hη.le
    have hg1_nonneg : 0 ≤ gSmooth A p η (u + h) := by
      rw [hg1]
      exact le_max_left _ _
    have hg1_le_one : gSmooth A p η (u + h) ≤ 1 := by
      rw [hg1]
      apply max_le zero_le_one
      have hd1_nonneg : 0 ≤ d1 := ENNReal.toReal_nonneg
      have hdiv : 0 ≤ d1 / η := div_nonneg hd1_nonneg hη.le
      linarith
    have hg0_nonneg : 0 ≤ gSmooth A p η u := by
      rw [hg0]
      exact le_max_left _ _
    have hg0_le_one : gSmooth A p η u ≤ 1 := by
      rw [hg0]
      apply max_le zero_le_one
      have hd0_nonneg : 0 ≤ d0 := ENNReal.toReal_nonneg
      have hdiv : 0 ≤ d0 / η := div_nonneg hd0_nonneg hη.le
      linarith
    have hdiff_g_one :
        |gSmooth A p η (u + h) - gSmooth A p η u| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hdiff_g_min :
        |gSmooth A p η (u + h) - gSmooth A p η u| ≤
          min 1 (lpNorm p h / η) :=
      le_min hdiff_g_one hdiff_g_lip
    let t : ℝ := lpNorm p h / η
    have ht_nonneg : 0 ≤ t := div_nonneg (hlp_nonneg h) hη.le
    have hmin_rpow : min 1 t ≤ t ^ γ := by
      by_cases ht0 : t = 0
      · simp [ht0, Real.zero_rpow hγ0.ne']
      · have h0ne : (0 : ℝ) ≠ t := by
          intro h0
          exact ht0 h0.symm
        have ht_pos : 0 < t := lt_of_le_of_ne ht_nonneg h0ne
        by_cases ht1 : t ≤ 1
        · have hmin : min 1 t = t := min_eq_right ht1
          rw [hmin]
          simpa using Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hγ1
        · have hge1 : 1 ≤ t := le_of_lt (not_le.mp ht1)
          have hmin : min 1 t = 1 := min_eq_left hge1
          rw [hmin]
          exact Real.one_le_rpow hge1 hγ0.le
    have ht_rpow : t ^ γ = lpNorm p h ^ γ / η ^ γ := by
      dsimp [t]
      exact Real.div_rpow (hlp_nonneg h) hη.le γ
    calc
      |gSmooth A p η (u + h) - gSmooth A p η u|
          ≤ min 1 (lpNorm p h / η) := hdiff_g_min
      _ = min 1 t := rfl
      _ ≤ t ^ γ := hmin_rpow
      _ = lpNorm p h ^ γ / η ^ γ := ht_rpow
  · have hBempty : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hB
    have hBempty' : strictEnlarge A p η = ∅ := by simpa [B] using hBempty
    have htop1 : distSet p (strictEnlarge A p η) (u + h) = ⊤ := by
      simp [distSet, hBempty']
    have htop0 : distSet p (strictEnlarge A p η) u = ⊤ := by
      simp [distSet, hBempty']
    have hg1zero : gSmooth A p η (u + h) = 0 := by
      rw [gSmooth, if_pos htop1]
    have hg0zero : gSmooth A p η u = 0 := by
      rw [gSmooth, if_pos htop0]
    simpa [hg1zero, hg0zero] using
      div_nonneg (Real.rpow_nonneg (hlp_nonneg h) γ) (Real.rpow_nonneg hη.le γ)
  /- @proof-region region.target-node.session.af418e576c1d2e1b end -/

end Statlib.Imported

