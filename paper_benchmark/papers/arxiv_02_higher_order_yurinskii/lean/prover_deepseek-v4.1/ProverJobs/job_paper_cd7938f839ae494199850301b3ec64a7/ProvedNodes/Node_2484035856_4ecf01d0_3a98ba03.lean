import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3158111677_d387f4dd_f808d871
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3390535027_2e30a56a_d6c9562d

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
theorem gaussian_increment_hermite_integral_bound_4ecf01d0 : ∀ (d : ℕ) (hd : 1 ≤ d) (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (η σ : ℝ) (hη : 0 < η) (hσ : 0 < σ)
    (q : ℕ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (x h : Fin d → ℝ) (c : (Fin d → ℕ) → ℝ),
    (∀ α : Fin d → ℕ,
      Integrable (fun z : Fin d → ℝ =>
        gSmooth A p η (x + h + σ • z) *
          (∏ j : Fin d,
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j)))
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) ∧
    (∀ α : Fin d → ℕ,
      Integrable (fun z : Fin d → ℝ =>
        gSmooth A p η (x + σ • z) *
          (∏ j : Fin d,
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j)))
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) ∧
    MemLp (fun z : Fin d → ℝ =>
      multiSum q (fun α =>
        c α * (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j)))) 2
      (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) ∧
    (∫ z : Fin d → ℝ,
      (multiSum q (fun α =>
        c α * (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j)))) ^ 2
      ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) =
      multiSum q (fun α => multiFact α * c α ^ 2) ∧
    |∫ z : Fin d → ℝ,
      (gSmooth A p η (x + h + σ • z) - gSmooth A p η (x + σ • z)) *
        (multiSum q (fun α =>
          c α * (∏ j : Fin d,
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j))))
      ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)| ≤
      (lpNorm p h ^ γ / η ^ γ) *
        Real.sqrt (multiSum q (fun α => multiFact α * c α ^ 2)) := by
  /- @proof-region region.target-node.session.185c3c2523c5b94a begin -/
  intro d hd A hA p hp η σ hη hσ q γ hγ0 hγ1 x h c
  let μ := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d
  haveI : IsProbabilityMeasure μ := by
    dsimp [μ]
    exact Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability d
  let H : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun α z =>
    ∏ j : Fin d,
      Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j)
  let g := gSmooth A p η
  have hspec := statopia_math_node_3390535027_2e30a56a d hd
  have hHermNormL2 : ∀ α : Fin d → ℕ,
      MemLp (fun z : Fin d → ℝ => H α z / Real.sqrt (multiFact α)) 2 μ := by
    intro α
    exact (hspec 0 0).2.1 α
  have hfact_pos : ∀ α : Fin d → ℕ, 0 < multiFact α := by
    intro α
    unfold multiFact
    exact Finset.prod_pos (fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hHermL2 : ∀ α : Fin d → ℕ,
      MemLp (fun z : Fin d → ℝ => H α z) 2 μ := by
    intro α
    have hsqrt_ne : Real.sqrt (multiFact α) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (hfact_pos α))
    have hmul := (hHermNormL2 α).const_mul (Real.sqrt (multiFact α))
    have heq : (fun z : Fin d → ℝ =>
        Real.sqrt (multiFact α) * (H α z / Real.sqrt (multiFact α))) =
        (fun z : Fin d → ℝ => H α z) := by
      funext z
      exact mul_div_cancel₀ _ hsqrt_ne
    simpa [μ, H] using heq ▸ hmul
  have hHermInt : ∀ α : Fin d → ℕ,
      Integrable (fun z : Fin d → ℝ => H α z) μ := by
    intro α
    exact (hHermL2 α).integrable (by norm_num)
  have hg_nonneg : ∀ u : Fin d → ℝ, 0 ≤ g u := by
    intro u
    dsimp [g, gSmooth]
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have hg_le_one : ∀ u : Fin d → ℝ, g u ≤ 1 := by
    intro u
    dsimp [g, gSmooth]
    split_ifs
    · exact zero_le_one
    · apply max_le zero_le_one
      have hd_nonneg : 0 ≤ (distSet p (strictEnlarge A p η) u).toReal := ENNReal.toReal_nonneg
      have hdiv_nonneg : 0 ≤ (distSet p (strictEnlarge A p η) u).toReal / η :=
        div_nonneg hd_nonneg hη.le
      linarith
  have hlp_nonneg : ∀ z : Fin d → ℝ, 0 ≤ lpNorm p z := by
    intro z
    by_cases hptop : p = ⊤
    · simp only [lpNorm, hptop, if_true]
      have hbdd : BddAbove (Set.range fun j : Fin d => |z j|) :=
        (Set.finite_range (fun j : Fin d => |z j|)).bddAbove
      have hmem : |z ⟨0, by omega⟩| ∈ Set.range fun j : Fin d => |z j| :=
        ⟨⟨0, by omega⟩, rfl⟩
      exact le_trans (abs_nonneg _) (le_csSup hbdd hmem)
    · simp only [lpNorm, hptop, if_false]
      exact Real.rpow_nonneg
        (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg (z j)) _) _
  have hlp_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin d → ℝ, lpNorm p z ≤ C * ‖z‖ := by
    by_cases hptop : p = ⊤
    · refine ⟨1, zero_le_one, ?_⟩
      intro z
      simp only [lpNorm, hptop, if_true, one_mul]
      apply csSup_le
      · exact ⟨_, ⟨⟨0, by omega⟩, rfl⟩⟩
      · rintro _ ⟨j, rfl⟩
        simpa using norm_le_pi_norm z j
    · have hr1 : 1 ≤ p.toReal := by
        have hmono := ENNReal.toReal_mono hptop hp
        simpa using hmono
      have hrpos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr1
      refine ⟨(d : ℝ) ^ (1 / p.toReal), Real.rpow_nonneg (Nat.cast_nonneg d) _, ?_⟩
      intro z
      simp only [lpNorm, hptop, if_false]
      have hsum_le : ∑ j : Fin d, |z j| ^ p.toReal ≤
          (d : ℝ) * ‖z‖ ^ p.toReal := by
        calc
          ∑ j : Fin d, |z j| ^ p.toReal
              ≤ ∑ _j : Fin d, ‖z‖ ^ p.toReal := by
                apply Finset.sum_le_sum
                intro j _
                exact Real.rpow_le_rpow (abs_nonneg _) (by simpa using norm_le_pi_norm z j) hrpos.le
          _ = (d : ℝ) * ‖z‖ ^ p.toReal := by simp
      have hsum_nonneg : 0 ≤ ∑ j : Fin d, |z j| ^ p.toReal :=
        Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg (z j)) _)
      have hinv_nonneg : 0 ≤ 1 / p.toReal := div_nonneg zero_le_one hrpos.le
      calc
        (∑ j : Fin d, |z j| ^ p.toReal) ^ (1 / p.toReal)
            ≤ ((d : ℝ) * ‖z‖ ^ p.toReal) ^ (1 / p.toReal) :=
              Real.rpow_le_rpow hsum_nonneg hsum_le hinv_nonneg
        _ = (d : ℝ) ^ (1 / p.toReal) * (‖z‖ ^ p.toReal) ^ (1 / p.toReal) := by
              exact Real.mul_rpow (Nat.cast_nonneg d)
                (Real.rpow_nonneg (norm_nonneg z) _)
        _ = (d : ℝ) ^ (1 / p.toReal) * ‖z‖ := by
              congr 1
              rw [← Real.rpow_mul (norm_nonneg z)]
              have hmul : p.toReal * (1 / p.toReal) = 1 := by
                field_simp [ne_of_gt hrpos]
              rw [hmul, Real.rpow_one]
  have hg_continuous : Continuous g := by
    rcases hlp_bound with ⟨C, hC0, hCbound⟩
    rw [continuous_iff_continuousAt]
    intro u
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hγη_pos : 0 < η ^ γ := Real.rpow_pos_of_pos hη γ
    have hepshalf_pos : 0 < ε / 2 := by linarith
    let t : ℝ := ((ε / 2) * η ^ γ) ^ (1 / γ)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (mul_pos hepshalf_pos hγη_pos) _
    have hden_pos : 0 < C + 1 := by linarith
    let δ : ℝ := t / (C + 1)
    have hδ_pos : 0 < δ := div_pos ht_pos hden_pos
    refine ⟨δ, hδ_pos, ?_⟩
    intro v hv
    have hnorm_lt : ‖v - u‖ < δ := by
      simpa [dist_eq_norm] using hv
    have hinc := g_smooth_increment_bound_d387f4dd
      d hd A p hp η hη γ hγ0 hγ1 u (v - u)
    have huv : u + (v - u) = v := by abel
    have hgdiff : |g v - g u| ≤ lpNorm p (v - u) ^ γ / η ^ γ := by
      simpa [g, huv] using hinc
    have hratio : C / (C + 1) < 1 := by
      rw [div_lt_one hden_pos]
      linarith
    have hCt : C * (t / (C + 1)) < t := by
      calc
        C * (t / (C + 1)) = (C / (C + 1)) * t := by
          field_simp [ne_of_gt hden_pos]
        _ < 1 * t := mul_lt_mul_of_pos_right hratio ht_pos
        _ = t := one_mul t
    have hCmul_lt_t : C * ‖v - u‖ < t :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnorm_lt.le hC0) (by simpa [δ] using hCt)
    have hlp_lt_t : lpNorm p (v - u) < t :=
      lt_of_le_of_lt (hCbound (v - u)) hCmul_lt_t
    have hpow_le : lpNorm p (v - u) ^ γ ≤ t ^ γ :=
      Real.rpow_le_rpow (hlp_nonneg (v - u)) hlp_lt_t.le hγ0.le
    have htpow : t ^ γ = (ε / 2) * η ^ γ := by
      dsimp [t]
      rw [← Real.rpow_mul (mul_nonneg hepshalf_pos.le hγη_pos.le)]
      have hmul : (1 / γ) * γ = 1 := by
        field_simp [ne_of_gt hγ0]
      rw [hmul, Real.rpow_one]
    have hdiv_le : lpNorm p (v - u) ^ γ / η ^ γ ≤ ε / 2 := by
      calc
        lpNorm p (v - u) ^ γ / η ^ γ ≤ t ^ γ / η ^ γ :=
          div_le_div_of_nonneg_right hpow_le hγη_pos.le
        _ = ε / 2 := by
          rw [htpow]
          field_simp [ne_of_gt hγη_pos]
    have hfinal : |g v - g u| < ε :=
      lt_of_le_of_lt (le_trans hgdiff hdiv_le) (by linarith)
    simpa [Real.dist_eq] using hfinal
  let J := Fin d → Fin (q + 1)
  let αa : J → Fin d → ℕ := fun a j => (a j : ℕ)
  let F : J → (Fin d → ℝ) → ℝ := fun a z =>
    if (∑ j : Fin d, (a j : ℕ)) = q then c (αa a) * H (αa a) z else 0
  have hF_memLp : ∀ a : J, MemLp (F a) 2 μ := by
    intro a
    dsimp [F]
    split_ifs
    · exact (hHermL2 (αa a)).const_mul (c (αa a))
    · exact MeasureTheory.MemLp.zero
  have hF_int : ∀ a : J, Integrable (F a) μ := by
    intro a
    exact (hF_memLp a).integrable (by norm_num)
  have hsum_memLp : ∀ s : Finset J,
      MemLp (fun z : Fin d → ℝ => ∑ a ∈ s, F a z) 2 μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact MeasureTheory.MemLp.zero
    | insert a s ha ih =>
        have hfun : (fun z : Fin d → ℝ => ∑ b ∈ insert a s, F b z) =
            (F a + fun z : Fin d → ℝ => ∑ b ∈ s, F b z) := by
          funext z
          simp [Finset.sum_insert ha]
        rw [hfun]
        exact (hF_memLp a).add ih
  have hP_memLp : MemLp
      (fun z : Fin d → ℝ => multiSum q (fun α => c α * H α z)) 2 μ := by
    have h := hsum_memLp Finset.univ
    simpa [multiSum, F, αa, J] using h
  have hHermSqInt : ∀ α : Fin d → ℕ,
      Integrable (fun z : Fin d → ℝ => (H α z) ^ 2) μ := by
    intro α
    exact (MeasureTheory.memLp_two_iff_integrable_sq
      (hHermL2 α).aestronglyMeasurable).mp (hHermL2 α)
  have hHermProdInt : ∀ α β : Fin d → ℕ,
      Integrable (fun z : Fin d → ℝ => H α z * H β z) μ := by
    intro α β
    have hsum_int := (hHermSqInt α).add (hHermSqInt β)
    have hmeas_prod : AEStronglyMeasurable
        (fun z : Fin d → ℝ => H α z * H β z) μ :=
      (hHermL2 α).aestronglyMeasurable.mul (hHermL2 β).aestronglyMeasurable
    refine MeasureTheory.Integrable.mono' hsum_int hmeas_prod ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    change |H α z * H β z| ≤ (H α z) ^ 2 + (H β z) ^ 2
    have h1 : H α z * H β z ≤ (H α z) ^ 2 + (H β z) ^ 2 := by
      nlinarith [sq_nonneg (H α z - H β z)]
    have h2 : -((H α z) ^ 2 + (H β z) ^ 2) ≤ H α z * H β z := by
      nlinarith [sq_nonneg (H α z + H β z)]
    exact abs_le.mpr ⟨h2, h1⟩
  have hF_prod_int : ∀ a b : J,
      Integrable (fun z : Fin d → ℝ => F a z * F b z) μ := by
    intro a b
    by_cases hca : (∑ j : Fin d, (a j : ℕ)) = q
    · by_cases hcb : (∑ j : Fin d, (b j : ℕ)) = q
      · have hfun : (fun z : Fin d → ℝ => F a z * F b z) =
            (fun z : Fin d → ℝ =>
              (c (αa a) * c (αa b)) * (H (αa a) z * H (αa b) z)) := by
          funext z
          simp [F, hca, hcb]
          ring
        rw [hfun]
        exact (hHermProdInt (αa a) (αa b)).const_mul _
      · have hzero : (fun z : Fin d → ℝ => F a z * F b z) =
            (fun _ : Fin d → ℝ => (0 : ℝ)) := by
          funext z
          simp [F, hca, hcb]
        rw [hzero]
        exact MeasureTheory.integrable_zero (Fin d → ℝ) ℝ μ
    · have hzero : (fun z : Fin d → ℝ => F a z * F b z) =
          (fun _ : Fin d → ℝ => (0 : ℝ)) := by
        funext z
        simp [F, hca]
      rw [hzero]
      exact MeasureTheory.integrable_zero (Fin d → ℝ) ℝ μ
  have hαa_inj : Function.Injective αa := by
    intro a b hab
    funext j
    apply Fin.ext
    exact congrFun hab j
  have hpair_val : ∀ a b : J,
      (∫ z : Fin d → ℝ, F a z * F b z ∂μ) =
        (if (∑ j : Fin d, (a j : ℕ)) = q then
          (if a = b then multiFact (αa a) * (c (αa a)) ^ 2 else 0)
        else 0) := by
    intro a b
    by_cases hca : (∑ j : Fin d, (a j : ℕ)) = q
    · by_cases hcb : (∑ j : Fin d, (b j : ℕ)) = q
      · have hfun : (fun z : Fin d → ℝ => F a z * F b z) =
            (fun z : Fin d → ℝ =>
              (c (αa a) * c (αa b)) * (H (αa a) z * H (αa b) z)) := by
          funext z
          simp [F, hca, hcb]
          ring
        have hint : (∫ z : Fin d → ℝ, F a z * F b z ∂μ) =
            (c (αa a) * c (αa b)) *
              (if αa a = αa b then multiFact (αa a) else 0) := by
          rw [hfun, MeasureTheory.integral_const_mul]
          rw [(hspec (αa a) (αa b)).1]
        rw [hint, if_pos hca]
        by_cases hab : a = b
        · subst b
          simp
          ring
        · rw [if_neg hab]
          have hαne : αa a ≠ αa b := fun h => hab (hαa_inj h)
          rw [if_neg hαne]
          ring
      · have hab : a ≠ b := by
          intro h
          subst b
          exact hcb hca
        have hzero : (fun z : Fin d → ℝ => F a z * F b z) =
            (fun _ : Fin d → ℝ => (0 : ℝ)) := by
          funext z
          simp [F, hca, hcb]
        rw [hzero]
        simp [hca, hab]
    · have hzero : (fun z : Fin d → ℝ => F a z * F b z) =
          (fun _ : Fin d → ℝ => (0 : ℝ)) := by
        funext z
        simp [F, hca]
      rw [hzero]
      simp [hca]
  have hinner_sum_int : ∀ (a : J) (s : Finset J),
      Integrable (fun z : Fin d → ℝ => ∑ b ∈ s, F a z * F b z) μ := by
    intro a s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact MeasureTheory.integrable_zero (Fin d → ℝ) ℝ μ
    | insert b s hb ih =>
        have hfun : (fun z : Fin d → ℝ => ∑ b' ∈ insert b s, F a z * F b' z) =
            (fun z : Fin d → ℝ => F a z * F b z +
              ∑ b' ∈ s, F a z * F b' z) := by
          funext z
          rw [Finset.sum_insert hb]
        rw [hfun]
        exact (hF_prod_int a b).add ih
  have hinner_int : ∀ a : J,
      Integrable (fun z : Fin d → ℝ => ∑ b : J, F a z * F b z) μ := by
    intro a
    exact hinner_sum_int a Finset.univ
  have hP_sq_fun : (fun z : Fin d → ℝ =>
      (multiSum q (fun α => c α * H α z)) ^ 2) =
      (fun z : Fin d → ℝ => ∑ a : J, ∑ b : J, F a z * F b z) := by
    funext z
    have hPz : multiSum q (fun α => c α * H α z) = ∑ a : J, F a z := by
      simp [multiSum, F, αa, J]
    rw [hPz, sq]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have h_int_outer :
      (∫ z : Fin d → ℝ, (∑ a : J, ∑ b : J, F a z * F b z) ∂μ) =
        ∑ a : J, ∫ z : Fin d → ℝ, (∑ b : J, F a z * F b z) ∂μ := by
    exact MeasureTheory.integral_finset_sum Finset.univ (fun a _ => hinner_int a)
  have h_int_inner : ∀ a : J,
      (∫ z : Fin d → ℝ, (∑ b : J, F a z * F b z) ∂μ) =
        ∑ b : J, ∫ z : Fin d → ℝ, F a z * F b z ∂μ := by
    intro a
    exact MeasureTheory.integral_finset_sum Finset.univ (fun b _ => hF_prod_int a b)
  have hcollapse : ∀ a : J,
      (∑ b : J,
        (if (∑ j : Fin d, (a j : ℕ)) = q then
          (if a = b then multiFact (αa a) * (c (αa a)) ^ 2 else 0)
        else 0)) =
        (if (∑ j : Fin d, (a j : ℕ)) = q then
          multiFact (αa a) * (c (αa a)) ^ 2 else 0) := by
    intro a
    by_cases ha : (∑ j : Fin d, (a j : ℕ)) = q
    · rw [if_pos ha]
      simp_rw [if_pos ha]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        rw [if_neg]
        intro hab
        exact hba hab.symm
      · intro ha_not
        exact absurd (Finset.mem_univ a) ha_not
    · rw [if_neg ha]
      simp [ha]
  have hIntEqGlobal :
      (∫ z : Fin d → ℝ,
        (multiSum q (fun α => c α * H α z)) ^ 2 ∂μ) =
        multiSum q (fun α => multiFact α * c α ^ 2) := by
    calc
      (∫ z : Fin d → ℝ,
          (multiSum q (fun α => c α * H α z)) ^ 2 ∂μ)
          = ∫ z : Fin d → ℝ,
              (∑ a : J, ∑ b : J, F a z * F b z) ∂μ := by
            rw [hP_sq_fun]
      _ = ∑ a : J,
            ∫ z : Fin d → ℝ, (∑ b : J, F a z * F b z) ∂μ := h_int_outer
      _ = ∑ a : J, ∑ b : J,
            ∫ z : Fin d → ℝ, F a z * F b z ∂μ := by
            apply Finset.sum_congr rfl
            intro a _
            exact h_int_inner a
      _ = ∑ a : J, ∑ b : J,
            (if (∑ j : Fin d, (a j : ℕ)) = q then
              (if a = b then multiFact (αa a) * (c (αa a)) ^ 2 else 0)
            else 0) := by
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            exact hpair_val a b
      _ = ∑ a : J,
            (if (∑ j : Fin d, (a j : ℕ)) = q then
              multiFact (αa a) * (c (αa a)) ^ 2 else 0) := by
            apply Finset.sum_congr rfl
            intro a _
            exact hcollapse a
      _ = multiSum q (fun α => multiFact α * c α ^ 2) := by
            simp [multiSum, αa, J]
  have haff1 : Continuous (fun z : Fin d → ℝ => x + h + σ • z) := by fun_prop
  have haff2 : Continuous (fun z : Fin d → ℝ => x + σ • z) := by fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α
    have hmeas : AEStronglyMeasurable
        (fun z : Fin d → ℝ => gSmooth A p η (x + h + σ • z)) μ := by
      apply Continuous.aestronglyMeasurable
      exact hg_continuous.comp haff1
    have hbdd : ∀ᵐ z ∂μ,
        ‖gSmooth A p η (x + h + σ • z)‖ ≤ (1 : ℝ) := by
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg _)]
      exact hg_le_one _
    have hprod : Integrable
        (fun z : Fin d → ℝ => gSmooth A p η (x + h + σ • z) * H α z) μ :=
      MeasureTheory.Integrable.bdd_mul (hHermInt α) hmeas hbdd
    simpa [μ, H] using hprod
  · intro α
    have hmeas : AEStronglyMeasurable
        (fun z : Fin d → ℝ => gSmooth A p η (x + σ • z)) μ := by
      apply Continuous.aestronglyMeasurable
      exact hg_continuous.comp haff2
    have hbdd : ∀ᵐ z ∂μ,
        ‖gSmooth A p η (x + σ • z)‖ ≤ (1 : ℝ) := by
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg _)]
      exact hg_le_one _
    have hprod : Integrable
        (fun z : Fin d → ℝ => gSmooth A p η (x + σ • z) * H α z) μ :=
      MeasureTheory.Integrable.bdd_mul (hHermInt α) hmeas hbdd
    simpa [μ, H] using hprod
  · simpa [μ, H] using hP_memLp
  · simpa [μ, H] using hIntEqGlobal
  · let B : ℝ := lpNorm p h ^ γ / η ^ γ
    let Pfun : (Fin d → ℝ) → ℝ := fun z =>
      multiSum q (fun α => c α * H α z)
    let Δ : (Fin d → ℝ) → ℝ := fun z =>
      g (x + h + σ • z) - g (x + σ • z)
    have hγη_pos : 0 < η ^ γ := Real.rpow_pos_of_pos hη γ
    have hB_nonneg : 0 ≤ B := by
      dsimp [B]
      exact div_nonneg (Real.rpow_nonneg (hlp_nonneg h) γ) hγη_pos.le
    have hΔ_point : ∀ z : Fin d → ℝ, |Δ z| ≤ B := by
      intro z
      have hinc := g_smooth_increment_bound_d387f4dd
        d hd A p hp η hη γ hγ0 hγ1 (x + σ • z) h
      have harg : (x + σ • z) + h = x + h + σ • z := by abel
      simpa [Δ, g, B, harg] using hinc
    have hΔ_cont : Continuous Δ := by
      dsimp [Δ]
      have h1 : Continuous (fun z : Fin d → ℝ => g (x + h + σ • z)) :=
        hg_continuous.comp haff1
      have h2 : Continuous (fun z : Fin d → ℝ => g (x + σ • z)) :=
        hg_continuous.comp haff2
      exact h1.sub h2
    have hPfun_memLp : MemLp Pfun 2 μ := by
      simpa [Pfun] using hP_memLp
    have hPfun_int : Integrable Pfun μ :=
      hPfun_memLp.integrable (by norm_num)
    have hPfun_abs_int : Integrable (fun z : Fin d → ℝ => |Pfun z|) μ :=
      hPfun_int.abs
    have hPfun_abs_memLp : MemLp (fun z : Fin d → ℝ => |Pfun z|) 2 μ :=
      hPfun_memLp.abs
    have hOne_memLp : MemLp (fun _ : Fin d → ℝ => (1 : ℝ)) 2 μ :=
      MeasureTheory.memLp_const (1 : ℝ)
    have hof2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    have hPfun_abs_memLp' :
        MemLp (fun z : Fin d → ℝ => |Pfun z|) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa [hof2] using hPfun_abs_memLp
    have hOne_memLp' :
        MemLp (fun _ : Fin d → ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa [hof2] using hOne_memLp
    have hprod_int : Integrable
        (fun z : Fin d → ℝ => Δ z * Pfun z) μ := by
      have hbdd : ∀ᵐ z ∂μ, ‖Δ z‖ ≤ B := by
        filter_upwards with z
        rw [Real.norm_eq_abs]
        exact hΔ_point z
      exact MeasureTheory.Integrable.bdd_mul
        (g := Pfun) (f := Δ) hPfun_int hΔ_cont.aestronglyMeasurable hbdd
    have hCSraw := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
      (f := fun z : Fin d → ℝ => |Pfun z|)
      (g := fun _ : Fin d → ℝ => (1 : ℝ))
      (Filter.Eventually.of_forall (fun z => abs_nonneg (Pfun z)))
      (Filter.Eventually.of_forall (fun _ => zero_le_one))
      hPfun_abs_memLp' hOne_memLp'
    have hL1_le_rpow : (∫ z : Fin d → ℝ, |Pfun z| ∂μ) ≤
        (∫ z : Fin d → ℝ, (Pfun z) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
      simpa [Real.rpow_two, mul_one, one_pow, integral_const] using hCSraw
    have hP2_eq : (∫ z : Fin d → ℝ, (Pfun z) ^ 2 ∂μ) =
        multiSum q (fun α => multiFact α * c α ^ 2) := by
      simpa [Pfun, H, μ] using hIntEqGlobal
    have hL1_le_sqrt : (∫ z : Fin d → ℝ, |Pfun z| ∂μ) ≤
        Real.sqrt (multiSum q (fun α => multiFact α * c α ^ 2)) := by
      calc
        (∫ z : Fin d → ℝ, |Pfun z| ∂μ)
            ≤ (∫ z : Fin d → ℝ, (Pfun z) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := hL1_le_rpow
        _ = Real.sqrt (∫ z : Fin d → ℝ, (Pfun z) ^ 2 ∂μ) :=
              (Real.sqrt_eq_rpow _).symm
        _ = Real.sqrt (multiSum q (fun α => multiFact α * c α ^ 2)) := by
              rw [hP2_eq]
    have hpoint_le : ∀ z : Fin d → ℝ,
        |Δ z * Pfun z| ≤ B * |Pfun z| := by
      intro z
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hΔ_point z) (abs_nonneg _)
    have habsprod_int : Integrable (fun z : Fin d → ℝ => |Δ z * Pfun z|) μ :=
      hprod_int.abs
    have hBabsP_int : Integrable (fun z : Fin d → ℝ => B * |Pfun z|) μ :=
      hPfun_abs_int.const_mul B
    have hintegral_abs_le :
        (∫ z : Fin d → ℝ, |Δ z * Pfun z| ∂μ) ≤
          ∫ z : Fin d → ℝ, B * |Pfun z| ∂μ :=
      MeasureTheory.integral_mono_ae habsprod_int hBabsP_int
        (Filter.Eventually.of_forall hpoint_le)
    have hmain :
        |∫ z : Fin d → ℝ, Δ z * Pfun z ∂μ| ≤
          B * Real.sqrt (multiSum q (fun α => multiFact α * c α ^ 2)) := by
      calc
        |∫ z : Fin d → ℝ, Δ z * Pfun z ∂μ|
            ≤ ∫ z : Fin d → ℝ, |Δ z * Pfun z| ∂μ :=
              MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ z : Fin d → ℝ, B * |Pfun z| ∂μ := hintegral_abs_le
        _ = B * ∫ z : Fin d → ℝ, |Pfun z| ∂μ := by
              rw [MeasureTheory.integral_const_mul]
        _ ≤ B * Real.sqrt (multiSum q (fun α => multiFact α * c α ^ 2)) :=
              mul_le_mul_of_nonneg_left hL1_le_sqrt hB_nonneg
    simpa [μ, H, g, Pfun, Δ, B] using hmain
  /- @proof-region region.target-node.session.185c3c2523c5b94a end -/

end Statlib.Imported

