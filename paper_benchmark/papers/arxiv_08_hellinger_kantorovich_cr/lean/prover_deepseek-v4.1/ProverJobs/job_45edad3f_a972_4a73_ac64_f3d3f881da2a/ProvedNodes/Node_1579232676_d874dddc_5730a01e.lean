import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2960100722_35bc4ddd_fe78ad36

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem c1_rational_polynomial_approximation_compact_d874dddc : ∀ (d : ℕ) (f : DataSpace d → ℝ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (K : Set (DataSpace d)) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε),
    ∃ P : MvPolynomial (Fin d) ℚ,
      ∀ x ∈ K,
        |MvPolynomial.eval₂ (algebraMap ℚ ℝ) x P - f x| ≤ ε ∧
        ∀ a : Fin d,
          |pderiv (fun y : DataSpace d => MvPolynomial.eval₂ (algebraMap ℚ ℝ) y P) x a -
            pderiv f x a| ≤ ε := by
  /- @proof-region region.target-node.session.cd439e8a511321e9 begin -/
  intro d f hf K hK ε hε
  classical
  by_cases hKempty : K = ∅
  · refine ⟨0, ?_⟩
    intro x hx
    simp [hKempty] at hx
  · have hreal : ∃ P : MvPolynomial (Fin d) ℝ,
        ∀ x ∈ K,
          |MvPolynomial.eval x P - f x| ≤ ε / 2 ∧
          ∀ a : Fin d,
            |pderiv (fun y : DataSpace d => MvPolynomial.eval y P) x a -
              pderiv f x a| ≤ ε / 2 :=
      real_polynomial_c1_approx_compact_35bc4ddd d f hf K hK (ε / 2) (by linarith)
    have hderiv : ∀ (R : Type) [CommSemiring R] (φ : R →+* ℝ)
        (P : MvPolynomial (Fin d) R),
        Differentiable ℝ (fun y : DataSpace d => MvPolynomial.eval₂ φ y P) ∧
        ∀ (x : DataSpace d) (a : Fin d),
          pderiv (fun y : DataSpace d => MvPolynomial.eval₂ φ y P) x a =
            MvPolynomial.eval₂ φ x (MvPolynomial.pderiv a P) := by
      intro R _ φ P
      induction P using MvPolynomial.induction_on with
      | C c =>
          constructor
          · simpa using differentiable_const (c := φ c)
          · intro x a
            simp [pderiv, MvPolynomial.eval₂_C, MvPolynomial.pderiv_C]
      | add P Q ihP ihQ =>
          constructor
          · simpa only [MvPolynomial.eval₂_add] using ihP.1.add ihQ.1
          · intro x a
            have hP := ihP.1
            have hQ := ihQ.1
            have hp := ihP.2
            have hq := ihQ.2
            simp only [pderiv, MvPolynomial.eval₂_add]
            rw [fderiv_fun_add hP.differentiableAt hQ.differentiableAt]
            rw [ContinuousLinearMap.add_apply]
            rw [show (MvPolynomial.pderiv a) (P + Q) =
              (MvPolynomial.pderiv a) P + (MvPolynomial.pderiv a) Q from map_add _ _ _]
            rw [MvPolynomial.eval₂_add]
            rw [← hp x a, ← hq x a]
            rfl
      | mul_X P n ih =>
          constructor
          · simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using
              ih.1.mul (differentiable_apply (𝕜 := ℝ) (F' := fun _ : Fin d => ℝ) n)
          · intro x a
            have hPdiff : Differentiable ℝ (fun y : DataSpace d => MvPolynomial.eval₂ φ y P) := ih.1
            have hcoord : Differentiable ℝ (fun y : DataSpace d => y n) :=
              differentiable_apply (𝕜 := ℝ) (F' := fun _ : Fin d => ℝ) n
            have hcoord_deriv : fderiv ℝ (fun y : DataSpace d => y n) x =
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) n :=
              ContinuousLinearMap.fderiv (ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : Fin d => ℝ) n)
            simp only [pderiv, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
              MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
            rw [fderiv_fun_mul hPdiff.differentiableAt hcoord.differentiableAt, hcoord_deriv]
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
              smul_eq_mul, ContinuousLinearMap.proj_apply]
            simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
              MvPolynomial.eval₂_X, Pi.single_apply]
            have hsingle : MvPolynomial.eval₂ φ x
                (if n = a then (1 : MvPolynomial (Fin d) R) else 0) =
                (if n = a then (1 : ℝ) else 0) := by
              by_cases h : n = a <;> simp [h]
            rw [hsingle]
            rw [← ih.2 x a]
            simp only [pderiv]
            ring
    rcases hreal with ⟨P, hP⟩
    obtain ⟨Bnorm, hBnorm⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : DataSpace d)).1 hK.isBounded
    let R : ℝ := |Bnorm| + 1
    have hRpos : 0 < R := by positivity
    have hcoord : ∀ x ∈ K, ∀ i : Fin d, |x i| ≤ R := by
      intro x hx i
      have hdist : dist x 0 ≤ Bnorm := Metric.mem_closedBall.1 (hBnorm hx)
      have hnorm : ‖x‖ ≤ Bnorm := by simpa [dist_eq_norm] using hdist
      have hxi : |x i| ≤ ‖x‖ := by simpa using norm_le_pi_norm x i
      have hleabs : Bnorm ≤ |Bnorm| := le_abs_self Bnorm
      dsimp [R]
      linarith
    let D : ℕ := P.totalDegree
    let n : ℕ := P.support.card
    let M : ℝ := 1 + (n : ℝ) * (1 + R) ^ D + (n : ℝ) * (D : ℝ) * (1 + R) ^ D
    have hMpos : 0 < M := by
      dsimp [M]
      positivity
    let δ : ℝ := ε / (4 * M)
    have hδpos : 0 < δ := by
      have h4M : 0 < 4 * M := by linarith
      exact div_pos hε h4M
    let r : (Fin d →₀ ℕ) → ℚ := fun s =>
      if hs : s ∈ P.support then
        Classical.choose (exists_rat_near (P.coeff s) hδpos)
      else 0
    have hr : ∀ s ∈ P.support, |P.coeff s - (r s : ℝ)| < δ := by
      intro s hs
      simp only [r, dif_pos hs]
      exact Classical.choose_spec (exists_rat_near (P.coeff s) hδpos)
    let Q : MvPolynomial (Fin d) ℚ :=
      ∑ s ∈ P.support, MvPolynomial.monomial s (r s)
    refine ⟨Q, ?_⟩
    intro x hx
    have hxcoord : ∀ i : Fin d, |x i| ≤ R := hcoord x hx
    have hprod_bound : ∀ t : Fin d →₀ ℕ,
        t.sum (fun _ e => e) ≤ D →
        |t.prod (fun i e => x i ^ e)| ≤ (1 + R) ^ D := by
      intro t ht
      change |∏ i ∈ t.support, x i ^ t i| ≤ (1 + R) ^ D
      rw [Finset.abs_prod]
      calc
        ∏ i ∈ t.support, |x i ^ t i|
            = ∏ i ∈ t.support, |x i| ^ t i := by
                apply Finset.prod_congr rfl
                intro i hi
                rw [abs_pow]
        _ ≤ ∏ i ∈ t.support, (1 + R) ^ t i := by
              apply Finset.prod_le_prod
              · intro i hi
                positivity
              · intro i hi
                exact pow_le_pow_left₀ (abs_nonneg (x i)) (by linarith [hxcoord i]) (t i)
        _ = (1 + R) ^ (∑ i ∈ t.support, t i) := by
              rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ (1 + R) ^ D := by
              apply pow_le_pow_right₀
              · linarith
              · exact ht
    let m : (Fin d →₀ ℕ) → ℝ := fun s => s.prod fun i e => x i ^ e
    have hEvalQ : MvPolynomial.eval₂ (algebraMap ℚ ℝ) x Q =
        ∑ s ∈ P.support, (r s : ℝ) * m s := by
      simp [Q, m, MvPolynomial.eval₂_monomial]
    have hEvalP : MvPolynomial.eval x P =
        ∑ s ∈ P.support, P.coeff s * m s := by
      conv_lhs => rw [MvPolynomial.as_sum P]
      rw [MvPolynomial.eval_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [← MvPolynomial.eval₂_id, MvPolynomial.eval₂_monomial]
      simp [m]
    have hdiff_eval : MvPolynomial.eval₂ (algebraMap ℚ ℝ) x Q - MvPolynomial.eval x P =
        ∑ s ∈ P.support, ((r s : ℝ) - P.coeff s) * m s := by
      rw [hEvalQ, hEvalP, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      ring
    have heval_bound :
        |MvPolynomial.eval₂ (algebraMap ℚ ℝ) x Q - MvPolynomial.eval x P| ≤ ε / 4 := by
      rw [hdiff_eval]
      calc
        |∑ s ∈ P.support, ((r s : ℝ) - P.coeff s) * m s|
            ≤ ∑ s ∈ P.support, |((r s : ℝ) - P.coeff s) * m s| :=
                Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s ∈ P.support, |(r s : ℝ) - P.coeff s| * |m s| := by
              apply Finset.sum_congr rfl
              intro s hs
              rw [abs_mul]
        _ ≤ ∑ s ∈ P.support, δ * (1 + R) ^ D := by
              apply Finset.sum_le_sum
              intro s hs
              have hcoef : |(r s : ℝ) - P.coeff s| ≤ δ := by
                rw [abs_sub_comm]
                exact le_of_lt (hr s hs)
              have hm : |m s| ≤ (1 + R) ^ D :=
                hprod_bound s (MvPolynomial.le_totalDegree hs)
              exact mul_le_mul hcoef hm (abs_nonneg _) (le_of_lt hδpos)
        _ = (n : ℝ) * δ * (1 + R) ^ D := by
              simp [n, mul_assoc]
        _ ≤ M * δ := by
              have hnval : (n : ℝ) * (1 + R) ^ D ≤ M := by
                have hnonneg : 0 ≤ (n : ℝ) * (D : ℝ) * (1 + R) ^ D := by positivity
                dsimp [M]
                linarith
              have := mul_le_mul_of_nonneg_right hnval (le_of_lt hδpos)
              simpa [mul_assoc, mul_left_comm, mul_comm] using this
        _ = ε / 4 := by
              dsimp [δ]
              field_simp [hMpos.ne']
    constructor
    · have hrealval : |MvPolynomial.eval x P - f x| ≤ ε / 2 := (hP x hx).1
      calc
        |MvPolynomial.eval₂ (algebraMap ℚ ℝ) x Q - f x|
            = |(MvPolynomial.eval₂ (algebraMap ℚ ℝ) x Q - MvPolynomial.eval x P) +
                (MvPolynomial.eval x P - f x)| := by
              congr 1
              ring
        _ ≤ |MvPolynomial.eval₂ (algebraMap ℚ ℝ) x Q - MvPolynomial.eval x P| +
              |MvPolynomial.eval x P - f x| := abs_add_le _ _
        _ ≤ ε / 4 + ε / 2 := add_le_add heval_bound hrealval
        _ ≤ ε := by linarith
    · intro a
      let dm : (Fin d →₀ ℕ) → ℝ := fun s =>
        (s a : ℝ) * ((s - Finsupp.single a 1).prod fun i e => x i ^ e)
      have hsa_le_sum : ∀ s ∈ P.support,
          s a ≤ s.sum (fun _ e => e) := by
        intro s hs
        by_cases h0 : s a = 0
        · simp [h0]
        · have ha : a ∈ s.support := Finsupp.mem_support_iff.mpr h0
          have h := Finset.single_le_sum (fun i hi => Nat.zero_le (s i)) ha
          simpa [Finsupp.sum] using h
      have hsum_sub_le : ∀ s ∈ P.support,
          (s - Finsupp.single a 1).sum (fun _ e => e) ≤ D := by
        intro s hs
        have hsub_le : s - Finsupp.single a 1 ≤ s := by
          rw [Finsupp.le_def]
          intro i
          exact Nat.sub_le _ _
        have hsum_le : (s - Finsupp.single a 1).sum (fun _ e => e) ≤
            s.sum (fun _ e => e) := by
          apply Finsupp.sum_le_sum_index hsub_le
          · intro i hi
            exact fun _ _ h => h
          · intro i hi
            rfl
        exact le_trans hsum_le (MvPolynomial.le_totalDegree hs)
      have hdm_bound : ∀ s ∈ P.support,
          |dm s| ≤ (D : ℝ) * (1 + R) ^ D := by
        intro s hs
        have hsa_nat : s a ≤ D :=
          le_trans (hsa_le_sum s hs) (MvPolynomial.le_totalDegree hs)
        have hsa_real : (s a : ℝ) ≤ (D : ℝ) := by exact_mod_cast hsa_nat
        have hprod := hprod_bound (s - Finsupp.single a 1) (hsum_sub_le s hs)
        calc
          |dm s| = |(s a : ℝ)| * |(s - Finsupp.single a 1).prod
              (fun i e => x i ^ e)| := by simp only [dm, abs_mul]
          _ = (s a : ℝ) * |(s - Finsupp.single a 1).prod
              (fun i e => x i ^ e)| := by
                rw [abs_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ (D : ℝ) * (1 + R) ^ D :=
                mul_le_mul hsa_real hprod (abs_nonneg _) (Nat.cast_nonneg D)
      have hDerivQ :
          pderiv (fun y : DataSpace d =>
            MvPolynomial.eval₂ (algebraMap ℚ ℝ) y Q) x a =
            ∑ s ∈ P.support, (r s : ℝ) * dm s := by
        rw [(hderiv ℚ (algebraMap ℚ ℝ) Q).2 x a]
        dsimp only [Q]
        rw [map_sum, MvPolynomial.eval₂_sum]
        apply Finset.sum_congr rfl
        intro s hs
        rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval₂_monomial]
        simp only [dm]
        push_cast
        ac_rfl
      have hDerivP :
          pderiv (fun y : DataSpace d => MvPolynomial.eval y P) x a =
            ∑ s ∈ P.support, P.coeff s * dm s := by
        have hfun : (fun y : DataSpace d => MvPolynomial.eval y P) =
            (fun y : DataSpace d =>
              MvPolynomial.eval₂ (RingHom.id ℝ) y P) := by
          funext y
          exact (MvPolynomial.eval₂_id (g := y) P).symm
        rw [hfun, (hderiv ℝ (RingHom.id ℝ) P).2 x a]
        conv_lhs => rw [MvPolynomial.as_sum P]
        rw [map_sum, MvPolynomial.eval₂_sum]
        apply Finset.sum_congr rfl
        intro s hs
        rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval₂_monomial]
        simp only [dm]
        push_cast
        simp only [id_eq]
        ac_rfl
      have hdiff_deriv :
          pderiv (fun y : DataSpace d =>
            MvPolynomial.eval₂ (algebraMap ℚ ℝ) y Q) x a -
          pderiv (fun y : DataSpace d => MvPolynomial.eval y P) x a =
            ∑ s ∈ P.support, ((r s : ℝ) - P.coeff s) * dm s := by
        rw [hDerivQ, hDerivP, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s hs
        ring
      have hderiv_bound :
          |pderiv (fun y : DataSpace d =>
              MvPolynomial.eval₂ (algebraMap ℚ ℝ) y Q) x a -
            pderiv (fun y : DataSpace d => MvPolynomial.eval y P) x a| ≤ ε / 4 := by
        rw [hdiff_deriv]
        calc
          |∑ s ∈ P.support, ((r s : ℝ) - P.coeff s) * dm s|
              ≤ ∑ s ∈ P.support, |((r s : ℝ) - P.coeff s) * dm s| :=
                  Finset.abs_sum_le_sum_abs _ _
          _ = ∑ s ∈ P.support, |(r s : ℝ) - P.coeff s| * |dm s| := by
                apply Finset.sum_congr rfl
                intro s hs
                rw [abs_mul]
          _ ≤ ∑ s ∈ P.support, δ * ((D : ℝ) * (1 + R) ^ D) := by
                apply Finset.sum_le_sum
                intro s hs
                have hcoef : |(r s : ℝ) - P.coeff s| ≤ δ := by
                  rw [abs_sub_comm]
                  exact le_of_lt (hr s hs)
                have hdm := hdm_bound s hs
                exact mul_le_mul hcoef hdm (abs_nonneg _) (le_of_lt hδpos)
          _ = (n : ℝ) * δ * ((D : ℝ) * (1 + R) ^ D) := by
                simp [n, mul_assoc]
          _ ≤ M * δ := by
                have hnder : (n : ℝ) * (D : ℝ) * (1 + R) ^ D ≤ M := by
                  have hnonneg : 0 ≤ (n : ℝ) * (1 + R) ^ D := by positivity
                  dsimp [M]
                  linarith
                have := mul_le_mul_of_nonneg_right hnder (le_of_lt hδpos)
                simpa [mul_assoc, mul_left_comm, mul_comm] using this
          _ = ε / 4 := by
                dsimp [δ]
                field_simp [hMpos.ne']
      have hrealderiv :
          |pderiv (fun y : DataSpace d => MvPolynomial.eval y P) x a -
            pderiv f x a| ≤ ε / 2 := (hP x hx).2 a
      calc
        |pderiv (fun y : DataSpace d =>
              MvPolynomial.eval₂ (algebraMap ℚ ℝ) y Q) x a - pderiv f x a|
            = |(pderiv (fun y : DataSpace d =>
                  MvPolynomial.eval₂ (algebraMap ℚ ℝ) y Q) x a -
                pderiv (fun y : DataSpace d => MvPolynomial.eval y P) x a) +
                (pderiv (fun y : DataSpace d => MvPolynomial.eval y P) x a -
                  pderiv f x a)| := by
              congr 1
              ring
        _ ≤ |pderiv (fun y : DataSpace d =>
                  MvPolynomial.eval₂ (algebraMap ℚ ℝ) y Q) x a -
                pderiv (fun y : DataSpace d => MvPolynomial.eval y P) x a| +
              |pderiv (fun y : DataSpace d => MvPolynomial.eval y P) x a -
                pderiv f x a| := abs_add_le _ _
        _ ≤ ε / 4 + ε / 2 := add_le_add hderiv_bound hrealderiv
        _ ≤ ε := by linarith
  /- @proof-region region.target-node.session.cd439e8a511321e9 end -/

end Statlib.Imported

