import ProverJobs.job_a7a0ad1d_9dfd_484b_85ff_c425fa897a4f.Vocabulary
import ProverJobs.job_a7a0ad1d_9dfd_484b_85ff_c425fa897a4f.Base
import ProverJobs.job_a7a0ad1d_9dfd_484b_85ff_c425fa897a4f.ProvedNodes.Node_3481949722_4e8d6020_15611e53

open Statlib.Imported
open scoped BigOperators

namespace Statlib.Imported
open scoped BigOperators

set_option autoImplicit false in
theorem oracle_weighted_objective_gap_fe769dcc : ∀ {p : ℕ}
    (betaStar : Fin p → ℝ)
    (hC : (coordComplement betaStar).Nonempty)
    (betaInit : Fin p → ℝ)
    (betaOracle : Fin p → ℝ)
    (loss : (Fin p → ℝ) → ℝ)
    (hConv : ConvexOn ℝ (Set.univ : Set (Fin p → ℝ)) loss)
    (hDiff : Differentiable ℝ loss)
    (Pderiv : ℝ → ℝ)
    (a1 lam : ℝ)
    (hOracle_ac : ∀ j : Fin p, j ∉ coordSupport betaStar → betaOracle j = 0)
    (hOracle_stat : ∀ j : Fin p, j ∈ coordSupport betaStar →
      gradient loss betaOracle j = 0)
    (hE1_grad : maxAbsOn (coordComplement betaStar) hC
      (fun j => gradient loss betaOracle j) < a1 * lam)
    (hW_A : ∀ j : Fin p, j ∈ coordSupport betaStar →
      Pderiv (|betaInit j|) = 0)
    (hW_C : ∀ j : Fin p, j ∈ coordComplement betaStar →
      a1 * lam ≤ Pderiv (|betaInit j|)),
    (∀ beta : Fin p → ℝ,
        (∑ j ∈ coordComplement betaStar,
            (Pderiv (|betaInit j|) - |gradient loss betaOracle j|) * |beta j|) ≤
          llaWeightedObjective loss Pderiv betaInit beta -
            llaWeightedObjective loss Pderiv betaInit betaOracle) ∧
    (∀ beta : Fin p → ℝ,
        0 ≤ ∑ j ∈ coordComplement betaStar,
          (Pderiv (|betaInit j|) - |gradient loss betaOracle j|) * |beta j|) ∧
    (∀ beta : Fin p → ℝ,
        (∃ j : Fin p, j ∈ coordComplement betaStar ∧ beta j ≠ 0) →
        llaWeightedObjective loss Pderiv betaInit betaOracle <
          llaWeightedObjective loss Pderiv betaInit beta) := by
  /- @proof-region region.target-node.session.c2f3f3bfde1d747b begin -/
  intro p betaStar hC betaInit betaOracle loss hConv hDiff Pderiv a1 lam
    hOracle_ac hOracle_stat hE1_grad hW_A hW_C
  have hCoeff : ∀ j : Fin p, j ∈ coordComplement betaStar →
      0 < Pderiv (|betaInit j|) - |gradient loss betaOracle j| := by
    intro j hj
    have hle : |gradient loss betaOracle j| ≤
        maxAbsOn (coordComplement betaStar) hC (fun k => gradient loss betaOracle k) := by
      simpa [maxAbsOn] using
        (Finset.le_sup' (fun k => |gradient loss betaOracle k|) hj)
    have hlt : |gradient loss betaOracle j| < a1 * lam := lt_of_le_of_lt hle hE1_grad
    have hd : a1 * lam ≤ Pderiv (|betaInit j|) := hW_C j hj
    linarith
  classical
  have hnotA_iff : ∀ j : Fin p,
      j ∉ coordSupport betaStar ↔ j ∈ coordComplement betaStar := by
    intro j
    simp [coordSupport, coordComplement]
  have hLower : ∀ beta : Fin p → ℝ,
      (∑ j ∈ coordComplement betaStar,
        (Pderiv (|betaInit j|) - |gradient loss betaOracle j|) * |beta j|) ≤
        llaWeightedObjective loss Pderiv betaInit beta -
          llaWeightedObjective loss Pderiv betaInit betaOracle := by
    intro beta
    let v : Fin p → ℝ := beta - betaOracle
    let φ : ℝ → ℝ := fun t => loss (betaOracle + t • v)
    have hpath : HasDerivAt (fun t : ℝ => betaOracle + t • v) v 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v)
      have hsum : HasDerivAt
          ((fun _ : ℝ => betaOracle) + fun t : ℝ => t • v) (0 + v) 0 :=
        (hasDerivAt_const (0 : ℝ) betaOracle).add h1
      convert hsum using 1
      ext t
      simp
    have hcomp : HasDerivAt φ (fderiv ℝ loss betaOracle v) 0 := by
      have hF : HasFDerivAt loss (fderiv ℝ loss betaOracle) (betaOracle + (0 : ℝ) • v) := by
        simpa using (hDiff betaOracle).hasFDerivAt
      simpa [φ, Function.comp_def] using hF.comp_hasDerivAt 0 hpath
    have hφconv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b ha hb hab
      have hpt : a • (betaOracle + x • v) + b • (betaOracle + y • v) =
          betaOracle + (a • x + b • y) • v := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (betaOracle k) * hab
      have h := hConv.2 (Set.mem_univ (betaOracle + x • v))
        (Set.mem_univ (betaOracle + y • v)) ha hb hab
      simp only [φ]
      rw [← hpt]
      simpa using h
    have hslope := hφconv.deriv_le_slope (Set.mem_univ (0 : ℝ))
      (Set.mem_univ (1 : ℝ)) zero_lt_one hcomp.differentiableAt
    have hconv_ineq :
        fderiv ℝ loss betaOracle (beta - betaOracle) ≤ loss beta - loss betaOracle := by
      have hderiv : deriv φ 0 = fderiv ℝ loss betaOracle v := hcomp.deriv
      have hsl : slope φ 0 1 = loss beta - loss betaOracle := by
        simp [slope, φ, v]
      rw [hderiv, hsl] at hslope
      simpa [v] using hslope
    have hvsum : v = ∑ j : Fin p,
        v j • (Pi.single j (1 : ℝ) : Fin p → ℝ) := by
      ext k
      simp [Pi.single_apply, Finset.sum_apply]
    have hlin : fderiv ℝ loss betaOracle v =
        ∑ j : Fin p, gradient loss betaOracle j * v j := by
      conv_lhs => rw [hvsum]
      simp [map_sum, map_smul, gradient, mul_comm]
    have hlinC : fderiv ℝ loss betaOracle v =
        ∑ j ∈ coordComplement betaStar, gradient loss betaOracle j * beta j := by
      rw [hlin]
      rw [← Finset.sum_subset (Finset.subset_univ (coordComplement betaStar)) ?_]
      · apply Finset.sum_congr rfl
        intro j hj
        have hjnotA : j ∉ coordSupport betaStar := (hnotA_iff j).mpr hj
        have hbo : betaOracle j = 0 := hOracle_ac j hjnotA
        simp [v, hbo]
      · intro j _ hjnotC
        have hjA : j ∈ coordSupport betaStar := by
          simp [coordSupport, coordComplement] at hjnotC ⊢
          exact hjnotC
        rw [hOracle_stat j hjA]
        simp
    have horacle_pen :
        (∑ j : Fin p, Pderiv (|betaInit j|) * |betaOracle j|) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hjC : j ∈ coordComplement betaStar
      · have hjnotA : j ∉ coordSupport betaStar := (hnotA_iff j).mpr hjC
        have hbo : betaOracle j = 0 := hOracle_ac j hjnotA
        simp [hbo]
      · have hjA : j ∈ coordSupport betaStar := by
          by_contra h
          exact hjC ((hnotA_iff j).mp h)
        rw [hW_A j hjA]
        simp
    have hbeta_pen :
        (∑ j : Fin p, Pderiv (|betaInit j|) * |beta j|) =
          ∑ j ∈ coordComplement betaStar,
            Pderiv (|betaInit j|) * |beta j| := by
      rw [← Finset.sum_subset (Finset.subset_univ (coordComplement betaStar)) ?_]
      intro j _ hjnotC
      have hjA : j ∈ coordSupport betaStar := by
        by_contra h
        exact hjnotC ((hnotA_iff j).mp h)
      rw [hW_A j hjA]
      simp
    have hpen_diff :
        (∑ j : Fin p, Pderiv (|betaInit j|) * |beta j|) -
          (∑ j : Fin p, Pderiv (|betaInit j|) * |betaOracle j|) =
          ∑ j ∈ coordComplement betaStar,
            Pderiv (|betaInit j|) * |beta j| := by
      rw [hbeta_pen, horacle_pen, sub_zero]
    have hWdiff_eq :
        llaWeightedObjective loss Pderiv betaInit beta -
          llaWeightedObjective loss Pderiv betaInit betaOracle =
        (loss beta - loss betaOracle) +
          ((∑ j : Fin p, Pderiv (|betaInit j|) * |beta j|) -
            (∑ j : Fin p, Pderiv (|betaInit j|) * |betaOracle j|)) := by
      simp [llaWeightedObjective]
      ring
    have hterm : ∀ j : Fin p, j ∈ coordComplement betaStar →
        (Pderiv (|betaInit j|) - |gradient loss betaOracle j|) * |beta j| ≤
          Pderiv (|betaInit j|) * |beta j| +
            gradient loss betaOracle j * beta j := by
      intro j _
      have hgb : -(|gradient loss betaOracle j| * |beta j|) ≤
          gradient loss betaOracle j * beta j := by
        calc
          -(|gradient loss betaOracle j| * |beta j|)
              = -|gradient loss betaOracle j * beta j| := by rw [abs_mul]
          _ ≤ gradient loss betaOracle j * beta j := neg_abs_le _
      rw [sub_mul]
      linarith
    have hsum_le := Finset.sum_le_sum hterm
    have hadd : (∑ j ∈ coordComplement betaStar,
          (Pderiv (|betaInit j|) * |beta j| +
            gradient loss betaOracle j * beta j)) =
        (∑ j ∈ coordComplement betaStar,
          Pderiv (|betaInit j|) * |beta j|) +
        (∑ j ∈ coordComplement betaStar,
          gradient loss betaOracle j * beta j) :=
      Finset.sum_add_distrib
    rw [hWdiff_eq, hpen_diff]
    linarith [hconv_ineq, hlinC, hsum_le, hadd]
  refine ⟨hLower, ?_, ?_⟩
  · intro beta
    exact Finset.sum_nonneg
      (fun j hj => mul_nonneg (le_of_lt (hCoeff j hj)) (abs_nonneg _))
  · intro beta hbeta
    have sum_pos_of_exists : ∀ (s : Finset (Fin p)) (f : Fin p → ℝ),
        (∀ j ∈ s, 0 ≤ f j) → (∃ j ∈ s, 0 < f j) → 0 < ∑ j ∈ s, f j := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro f _ hex
          obtain ⟨j, hj, _⟩ := hex
          simp at hj
      | @insert a s ha ih =>
          intro f h0 hex
          rw [Finset.sum_insert ha]
          by_cases hposa : 0 < f a
          · exact add_pos_of_pos_of_nonneg hposa
              (Finset.sum_nonneg fun j hj => h0 j (by simp [hj]))
          · obtain ⟨j, hj, hposj⟩ := hex
            have hja : j ≠ a := by
              intro hEq
              subst hEq
              exact hposa hposj
            have hjs : j ∈ s := by
              simpa [hja] using hj
            have hpossum : 0 < ∑ x ∈ s, f x :=
              ih f (fun x hx => h0 x (by simp [hx])) ⟨j, hjs, hposj⟩
            have hfa_nonneg : 0 ≤ f a := h0 a (by simp)
            have hrest_nonneg : 0 ≤ ∑ x ∈ s, f x :=
              Finset.sum_nonneg fun x hx => h0 x (by simp [hx])
            linarith
    have hsum_pos : 0 < ∑ j ∈ coordComplement betaStar,
        (Pderiv (|betaInit j|) - |gradient loss betaOracle j|) * |beta j| := by
      obtain ⟨j0, hj0C, hbj0⟩ := hbeta
      apply sum_pos_of_exists
      · intro j hj
        exact mul_nonneg (le_of_lt (hCoeff j hj)) (abs_nonneg _)
      · exact ⟨j0, hj0C, mul_pos (hCoeff j0 hj0C) (abs_pos.mpr hbj0)⟩
    have hdiff_pos :
        0 < llaWeightedObjective loss Pderiv betaInit beta -
          llaWeightedObjective loss Pderiv betaInit betaOracle :=
      lt_of_lt_of_le hsum_pos (hLower beta)
    linarith
  /- @proof-region region.target-node.session.c2f3f3bfde1d747b end -/

end Statlib.Imported
