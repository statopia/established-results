import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base

namespace PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

set_option autoImplicit false in
theorem lp_norm_and_smoothing_kernel_properties_da481fd4 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (x y : Fin d → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (A : Set (Fin d → ℝ)) (η : ℝ) (hη : 0 < η),
    Continuous (fun z : Fin d → ℝ => lpNorm p z) ∧
    (∀ z : Fin d → ℝ, 0 ≤ lpNorm p z) ∧
    lpNorm p (0 : Fin d → ℝ) = 0 ∧
    lpNorm p (-x) = lpNorm p x ∧
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y ∧
    lpNorm p (c • x) = c * lpNorm p x ∧
    (∀ z : Fin d → ℝ, 0 ≤ smoothG A p η z ∧ smoothG A p η z ≤ 1) ∧
    (∀ z a : Fin d → ℝ, a ∈ A → lpNorm p (z - a) ≤ η →
      smoothG A p η z = 1) ∧
    (∀ z : Fin d → ℝ, 0 < smoothG A p η z →
      ∃ a ∈ A, lpNorm p (z - a) < 2 * η) := by
  /- @proof-region region.target-node.session.8308368b9690f700 begin -/
  intro d hd p hp x y c hc A η hη
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  haveI : Fact (1 ≤ p) := ⟨hp⟩
  have hpi : ∀ z : Fin d → ℝ, lpNorm p z = ‖WithLp.toLp p z‖ := by
    intro z
    by_cases htop : p = ⊤
    · subst p
      rw [lpNorm, if_pos rfl, PiLp.norm_eq_ciSup]
      simp only [Real.norm_eq_abs]
      apply le_antisymm
      · apply csSup_le
        · exact Set.range_nonempty _
        · rintro _ ⟨j, rfl⟩
          exact le_ciSup (Set.finite_range (fun j : Fin d => |z j|)).bddAbove j
      · apply ciSup_le
        intro j
        exact le_csSup (Set.finite_range (fun j : Fin d => |z j|)).bddAbove
          (Set.mem_range_self j)
    · rw [lpNorm, if_neg htop]
      have hp0 : 0 < p.toReal :=
        ENNReal.toReal_pos
          (ne_of_gt (lt_of_lt_of_le (zero_lt_one : (0 : ℝ≥0∞) < 1) hp)) htop
      rw [PiLp.norm_eq_sum hp0]
      simp [Real.norm_eq_abs]
  have hcont : Continuous (fun z : Fin d → ℝ => lpNorm p z) := by
    have h : Continuous (fun z : Fin d → ℝ => ‖WithLp.toLp p z‖) :=
      continuous_norm.comp (PiLp.continuous_toLp p (fun _ : Fin d => ℝ))
    simpa only [hpi] using h
  have hnonneg : ∀ z : Fin d → ℝ, 0 ≤ lpNorm p z := by
    intro z
    rw [hpi z]
    exact norm_nonneg _
  have hzero : lpNorm p (0 : Fin d → ℝ) = 0 := by
    rw [hpi (0 : Fin d → ℝ)]
    have h0 : WithLp.toLp p (0 : Fin d → ℝ) = (0 : PiLp p (fun _ : Fin d => ℝ)) := by
      ext j
      simp
    rw [h0, norm_zero]
  have hneg : ∀ u : Fin d → ℝ, lpNorm p (-u) = lpNorm p u := by
    intro u
    rw [hpi (-u), hpi u]
    have h0 : WithLp.toLp p (-u) = -(WithLp.toLp p u) := by
      ext j
      simp
    rw [h0, norm_neg]
  have hadd : ∀ u v : Fin d → ℝ,
      lpNorm p (u + v) ≤ lpNorm p u + lpNorm p v := by
    intro u v
    rw [hpi (u + v), hpi u, hpi v]
    have h0 : WithLp.toLp p (u + v) = WithLp.toLp p u + WithLp.toLp p v := by
      ext j
      simp
    rw [h0]
    exact norm_add_le _ _
  have hscale : ∀ (s : ℝ), 0 ≤ s → ∀ u : Fin d → ℝ,
      lpNorm p (s • u) = s * lpNorm p u := by
    intro s hs u
    rw [hpi (s • u), hpi u]
    have h0 : WithLp.toLp p (s • u) = s • WithLp.toLp p u := by
      ext j
      simp
    rw [h0, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  refine ⟨hcont, hnonneg, hzero, hneg x, hadd x y, hscale c hc x, ?_, ?_, ?_⟩
  · intro z
    rw [smoothG]
    split_ifs with htop
    · exact ⟨le_refl 0, zero_le_one⟩
    · have hq : 0 ≤ (setLpDist p (strictEnlarge A p η) z).toReal / η :=
        div_nonneg ENNReal.toReal_nonneg (le_of_lt hη)
      constructor
      · exact le_max_right _ _
      · rw [max_le_iff]
        exact ⟨by linarith, zero_le_one⟩
  · intro z a ha hza
    have happrox : ∀ eps : ℝ, 0 < eps →
        ∃ y : Fin d → ℝ, y ∈ strictEnlarge A p η ∧ lpNorm p (z - y) < eps := by
      intro eps heps
      let D := lpNorm p (z - a)
      have hD0 : 0 ≤ D := hnonneg (z - a)
      have hDη : D ≤ η := hza
      let t := max 0 (1 - eps / (2 * (D + 1)))
      have hD1 : 0 < D + 1 := by linarith
      have ht0 : 0 ≤ t := le_max_left _ _
      have hqpos : 0 < eps / (2 * (D + 1)) := by positivity
      have ht1 : t < 1 := max_lt zero_lt_one (by linarith [hqpos])
      let y := a + t • (z - a)
      have hy_eq : y - a = t • (z - a) := by
        ext j
        simp [y]
      have hy_norm : lpNorm p (y - a) = t * D := by
        rw [hy_eq, hscale t ht0 (z - a)]
      have hprod_lt : t * D < η := by
        by_cases hDzero : D = 0
        · rw [hDzero]
          simpa using hη
        · have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDzero)
          have hm : t * D < D := by
            simpa using mul_lt_mul_of_pos_right ht1 hDpos
          linarith
      have hyB : y ∈ strictEnlarge A p η := by
        exact ⟨a, ha, by rw [hy_norm]; exact hprod_lt⟩
      have hz_eq : z - y = (1 - t) • (z - a) := by
        ext j
        simp [y]
        ring
      have hzt_nonneg : 0 ≤ 1 - t := by linarith
      have hz_norm : lpNorm p (z - y) = (1 - t) * D := by
        rw [hz_eq, hscale (1 - t) hzt_nonneg (z - a)]
      have h1t_le : 1 - t ≤ eps / (2 * (D + 1)) := by
        have hle : 1 - eps / (2 * (D + 1)) ≤ t := le_max_right _ _
        linarith
      have hdist_lt : lpNorm p (z - y) < eps := by
        rw [hz_norm]
        have hmul_le : (1 - t) * D ≤ (eps / (2 * (D + 1))) * D :=
          mul_le_mul_of_nonneg_right h1t_le hD0
        have hterm_le : (eps / (2 * (D + 1))) * D ≤ eps / 2 := by
          calc
            (eps / (2 * (D + 1))) * D ≤ (eps / (2 * (D + 1))) * (D + 1) := by
              gcongr
              linarith
            _ = eps / 2 := by
              field_simp [ne_of_gt hD1]
        linarith
      exact ⟨y, hyB, hdist_lt⟩
    have hset0 : setLpDist p (strictEnlarge A p η) z = 0 := by
      rw [eq_comm]
      apply le_antisymm
      · exact zero_le _
      · rw [setLpDist, iInf_le_iff]
        intro b hb
        by_contra hnot
        have hbpos : 0 < b := lt_of_not_ge hnot
        by_cases hbtop : b = ⊤
        · rcases happrox 1 zero_lt_one with ⟨y, hyB, _⟩
          have hb_le := hb ⟨y, hyB⟩
          rw [hbtop] at hb_le
          simp at hb_le
        · have hb0 : b ≠ 0 := ne_of_gt hbpos
          have hb_real_pos : 0 < b.toReal := ENNReal.toReal_pos hb0 hbtop
          let eps := b.toReal / 2
          have heps : 0 < eps := by positivity
          rcases happrox eps heps with ⟨y, hyB, hdist⟩
          have hb_le := hb ⟨y, hyB⟩
          have hterm_lt_eps :
              ENNReal.ofReal (lpNorm p (z - y)) < ENNReal.ofReal eps :=
            (ENNReal.ofReal_lt_ofReal_iff heps).2 hdist
          have heps_lt_b : ENNReal.ofReal eps < b := by
            rw [← ENNReal.ofReal_toReal hbtop]
            exact (ENNReal.ofReal_lt_ofReal_iff hb_real_pos).2 (by dsimp [eps]; linarith)
          exact (not_lt_of_ge hb_le) (hterm_lt_eps.trans heps_lt_b)
    rw [smoothG, hset0]
    simp
  · intro z hpos
    unfold smoothG at hpos
    split_ifs at hpos with htop
    · simp at hpos
    · have hquotpos : 0 < 1 - (setLpDist p (strictEnlarge A p η) z).toReal / η := by
        by_contra hnot
        have hle : 1 - (setLpDist p (strictEnlarge A p η) z).toReal / η ≤ 0 :=
          le_of_not_gt hnot
        have hmax : max (1 - (setLpDist p (strictEnlarge A p η) z).toReal / η) 0 = 0 :=
          max_eq_right hle
        linarith
      have hquot_lt : (setLpDist p (strictEnlarge A p η) z).toReal / η < 1 := by
        linarith
      have hdist_real_lt : (setLpDist p (strictEnlarge A p η) z).toReal < η := by
        simpa using (div_lt_iff₀ hη).mp hquot_lt
      have hdist_lt : setLpDist p (strictEnlarge A p η) z < ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hη).2 hdist_real_lt
      have hexB : ∃ b ∈ strictEnlarge A p η, lpNorm p (z - b) < η := by
        by_contra hno
        push_neg at hno
        have hle : ENNReal.ofReal η ≤ setLpDist p (strictEnlarge A p η) z := by
          rw [setLpDist]
          apply le_iInf
          intro b
          exact ENNReal.ofReal_le_ofReal (hno b.1 b.2)
        exact (not_lt_of_ge hle) hdist_lt
      rcases hexB with ⟨b, hbB, hzb⟩
      rcases hbB with ⟨a, ha, hba⟩
      refine ⟨a, ha, ?_⟩
      have hdecomp : z - a = (z - b) + (b - a) := by
        abel
      rw [hdecomp]
      exact lt_of_le_of_lt (hadd (z - b) (b - a)) (by linarith)
  /- @proof-region region.target-node.session.8308368b9690f700 end -/

end Statlib.Imported

