import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_1350624446_52293498_eaf29981
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_2485887233_4704dd4e_3413553a
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_4105803612_b3644a7b_315e9e57
open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_zero_tilt_laplace_transform_e1dfb00b : ∀ (b psi : ℝ) (hb : 0 < b),
    (∫ omega : ℝ, Real.exp (-(omega * psi ^ 2 / 2)) ∂(polyaGammaMeasure b 0)) =
      Real.rpow (Real.cosh (psi / 2)) (-b) := by
  /- @proof-region region.target-node.session.d910556c6de0e8b7 begin -/
  intro b psi hb
  have hpush :
      (∫ omega : ℝ, Real.exp (-(omega * psi ^ 2 / 2)) ∂(polyaGammaMeasure b 0)) =
        ∫ g : ℕ → ℝ,
          Real.exp (-((1 / (2 * Real.pi ^ 2)) *
              (∑' k : ℕ, g k / ((k : ℝ) + 1 / 2) ^ 2) * (psi ^ 2 / 2)))
          ∂(Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)) := by
    simpa only [mul_div_assoc] using
      polya_gamma_zero_pushforward_integral_52293498 b psi hb
  have hproduct :
      (∫ g : ℕ → ℝ,
          Real.exp (-((1 / (2 * Real.pi ^ 2)) *
              (∑' k : ℕ, g k / ((k : ℝ) + 1 / 2) ^ 2) * (psi ^ 2 / 2)))
          ∂(Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1))) =
        ∏' k : ℕ, (1 + psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2)) ^ (-b) := by
    exact polya_gamma_infinite_pi_expectation_4704dd4e b psi hb
  have hcosh :
      (∏' k : ℕ, (1 + psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2)) ^ (-b)) =
        Real.rpow (Real.cosh (psi / 2)) (-b) := by
    obtain ⟨hpos, hlim, hcoshpos⟩ := cosh_half_euler_product_b3644a7b psi
    have ha_pos : ∀ k : ℕ,
        0 < 1 + psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2) := by
      intro k
      simpa using hpos k
    have hlim' : Filter.Tendsto
        (fun N : ℕ => ∏ k ∈ Finset.range N,
          (1 + psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2)))
        Filter.atTop (nhds (Real.cosh (psi / 2))) := by
      simpa using hlim
    have hpowlim : Filter.Tendsto
        (fun N : ℕ => ∏ k ∈ Finset.range N,
          Real.rpow (1 + psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2)) (-b))
        Filter.atTop (nhds (Real.rpow (Real.cosh (psi / 2)) (-b))) := by
      have hP : Filter.Tendsto
          (fun N : ℕ => Real.rpow
            (∏ k ∈ Finset.range N,
              (1 + psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2))) (-b))
          Filter.atTop (nhds (Real.rpow (Real.cosh (psi / 2)) (-b))) := by
        have hpair : Filter.Tendsto
            (fun N : ℕ => ((∏ k ∈ Finset.range N,
              (1 + psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2))), -b))
            Filter.atTop (nhds (Real.cosh (psi / 2), -b)) :=
          hlim'.prodMk_nhds tendsto_const_nhds
        exact (Real.continuousAt_rpow (Real.cosh (psi / 2), -b)
          (Or.inl hcoshpos.ne')).tendsto.comp hpair
      have hEq : (fun N : ℕ => ∏ k ∈ Finset.range N,
          Real.rpow (1 + psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2)) (-b)) =
          fun N : ℕ => Real.rpow
            (∏ k ∈ Finset.range N,
              (1 + psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2))) (-b) := by
        funext N
        exact Real.finset_prod_rpow (Finset.range N) _ (fun k _ => (ha_pos k).le) (-b)
      rw [hEq]
      exact hP
    have hHas : HasProd
        (fun k : ℕ => Real.rpow
          (1 + psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2)) (-b))
        (Real.rpow (Real.cosh (psi / 2)) (-b)) := by
      let q : ℕ → ℝ := fun k =>
        Real.rpow (1 + psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2)) (-b)
      let L : ℝ := Real.rpow (Real.cosh (psi / 2)) (-b)
      have hq_pos : ∀ k : ℕ, 0 < q k := by
        intro k
        exact Real.rpow_pos_of_pos (ha_pos k) (-b)
      have hbase_ge_one : ∀ k : ℕ,
          1 ≤ 1 + psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2) := by
        intro k
        have hden : 0 < Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2 := by positivity
        have hfrac : 0 ≤ psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2) :=
          div_nonneg (sq_nonneg psi) hden.le
        linarith
      have hq_le_one : ∀ k : ℕ, q k ≤ 1 := by
        intro k
        exact Real.rpow_le_one_of_one_le_of_nonpos (hbase_ge_one k) (by linarith)
      have hrange : Filter.Tendsto
          (fun N : ℕ => ∏ k ∈ Finset.range N, q k)
          Filter.atTop (nhds L) := by
        simpa [q, L] using hpowlim
      have prod_le_of_subset : ∀ {s t : Finset ℕ}, s ⊆ t →
          (∏ k ∈ t, q k) ≤ ∏ k ∈ s, q k := by
        intro s t hst
        have hExtra : (∏ k ∈ t \ s, q k) ≤ 1 :=
          Finset.prod_le_one (fun k _ => (hq_pos k).le) (fun k _ => hq_le_one k)
        have hPos : 0 < ∏ k ∈ s, q k := Finset.prod_pos (fun k _ => hq_pos k)
        rw [← Finset.prod_sdiff hst]
        exact mul_le_of_le_one_left hPos.le hExtra
      change HasProd q L
      rw [show HasProd q L ↔
          Filter.Tendsto (fun s : Finset ℕ => ∏ k ∈ s, q k)
            Filter.atTop (nhds L) from Iff.rfl]
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hrange) ε hε
      rw [Filter.eventually_atTop]
      refine ⟨Finset.range (max N 1), ?_⟩
      intro s hs
      let M : ℕ := max (s.sup id + 1) N
      have hN0_ge_N : N ≤ max N 1 := le_max_left N 1
      have hM_ge_N : N ≤ M := le_max_right (s.sup id + 1) N
      have hsup : ∀ k ∈ s, k < s.sup id + 1 := by
        intro k hk
        exact (Finset.sup_lt_iff (Nat.succ_pos (s.sup id))).mp
          (Nat.lt_succ_self (s.sup id)) k hk
      have hs_range : s ⊆ Finset.range M := by
        intro k hk
        rw [Finset.mem_range]
        exact lt_of_lt_of_le (hsup k hk) (le_max_left (s.sup id + 1) N)
      have hPM_le_Qs : (∏ k ∈ Finset.range M, q k) ≤ ∏ k ∈ s, q k :=
        prod_le_of_subset hs_range
      have hQs_le_PN : (∏ k ∈ s, q k) ≤
          ∏ k ∈ Finset.range (max N 1), q k :=
        prod_le_of_subset hs
      have hM_dist : dist (∏ k ∈ Finset.range M, q k) L < ε := hN M hM_ge_N
      have hN_dist : dist (∏ k ∈ Finset.range (max N 1), q k) L < ε :=
        hN (max N 1) hN0_ge_N
      rw [Real.dist_eq] at hM_dist hN_dist
      have hPM_gt : L - ε < ∏ k ∈ Finset.range M, q k := by
        have := (abs_lt.mp hM_dist).1
        linarith
      have hPN_lt : (∏ k ∈ Finset.range (max N 1), q k) < L + ε := by
        have := (abs_lt.mp hN_dist).2
        linarith
      have hQs_gt : L - ε < ∏ k ∈ s, q k :=
        lt_of_lt_of_le hPM_gt hPM_le_Qs
      have hQs_lt : (∏ k ∈ s, q k) < L + ε :=
        lt_of_le_of_lt hQs_le_PN hPN_lt
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    exact hHas.tprod_eq
  exact hpush.trans (hproduct.trans hcosh)
  /- @proof-region region.target-node.session.d910556c6de0e8b7 end -/

end Statlib.Imported
