import Lean
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Vocabulary
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Base
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ProvedNodes.Node_1293088628_4cc625ae_2ce1c776
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ProvedNodes.Node_3739440067_53adf4cc_bd85dde7

namespace PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem regime_two_eventual_bound_9d9515db : ∀ (δ : ℝ), 0 < δ → ∀ (ε : ℝ), 0 < ε → ε < δ →
    ∀ (C0 : ℝ), 0 < C0 →
    ∀ (k : ℕ → ℕ) (μ : ℕ → ℝ),
      (∀ᶠ m : ℕ in atTop, 0 < μ m) →
      (∀ᶠ m : ℕ in atTop,
        (Real.log (m : ℝ)) ^ (1 + δ) ≤ (k m : ℝ) ^ 2 / (m : ℝ)) →
      (∀ᶠ m : ℕ in atTop,
        μ m ≤ C0 * (m : ℝ) / (k m : ℝ) ^ 2) →
      ∃ B : ℝ, 0 < B ∧ B = Real.exp (2 * C0 ^ 2) ∧
        ∀ᶠ m : ℕ in atTop,
          LowDegreeSecondMomentBoundedAt m (k m) (μ m)
            (lowDegree ε m) B := by
  /- @proof-region region.target-node.session.ed3a825e93bdd2f2 begin -/
  intro δ hδ ε hε hεδ C0 hC0 k μ hμpos hlow hup
  refine ⟨Real.exp (2 * C0 ^ 2), Real.exp_pos _, rfl, ?_⟩
  have hlogtop : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_one : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ Real.log (m : ℝ) :=
    hlogtop.eventually (eventually_ge_atTop 1)
  have hpowzero : Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ (-(δ - ε)))
      atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < δ - ε)).comp hlogtop
  have htwo : ∀ᶠ m : ℕ in atTop,
      2 * (Real.log (m : ℝ)) ^ (ε - δ) ≤ 1 := by
    rcases Metric.tendsto_atTop.mp hpowzero (1 / 2 : ℝ) (by norm_num) with ⟨N, hN⟩
    filter_upwards [eventually_ge_atTop N] with m hm
    have hd := hN m hm
    rw [Real.dist_eq, sub_zero] at hd
    have hlt : (Real.log (m : ℝ)) ^ (-(δ - ε)) < (1 / 2 : ℝ) := (abs_lt.mp hd).2
    have he : ε - δ = -(δ - ε) := by ring
    rw [he]
    linarith
  have hMpow : ∀ᶠ m : ℕ in atTop,
      (Real.log (m : ℝ)) ^ (1 + δ) ≤ (m : ℝ) := by
    have hlittle : (fun x : ℝ => Real.log x ^ (1 + δ)) =o[atTop]
        fun x : ℝ => x ^ (1 : ℝ) :=
      isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) (1 + δ) zero_lt_one
    have hboundR := hlittle.bound (c := (1 : ℝ)) zero_lt_one
    have hboundN : ∀ᶠ m : ℕ in atTop,
        ‖Real.log (m : ℝ) ^ (1 + δ)‖ ≤ 1 * ‖(m : ℝ) ^ (1 : ℝ)‖ :=
      tendsto_natCast_atTop_atTop.eventually hboundR
    filter_upwards [hboundN, hlog_one] with m hb hlogm
    have hLogPowPos : 0 < (Real.log (m : ℝ)) ^ (1 + δ) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hlogm) _
    have hmNonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg hmNonneg,
      abs_of_pos hLogPowPos] at hb
    simpa using hb
  filter_upwards [hμpos, hlow, hup, eventually_ge_atTop 2, hlog_one, hMpow, htwo]
      with m hμ hm_low hm_up hm2 hL1 hMpowm htwo_m
  let L : ℝ := Real.log (m : ℝ)
  let D : ℕ := lowDegree ε m
  let k' : ℕ := min (k m) m
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hmposNat : 0 < m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmposNat
  have hLpowpos : 0 < L ^ (1 + δ) := Real.rpow_pos_of_pos hLpos _
  have hRpos : 0 < (k m : ℝ) ^ 2 / (m : ℝ) := lt_of_lt_of_le hLpowpos hm_low
  have hnumpos : 0 < (k m : ℝ) ^ 2 := by
    by_contra hnot
    have hzero : (k m : ℝ) ^ 2 = 0 := by
      apply le_antisymm
      · exact le_of_not_gt hnot
      · exact sq_nonneg _
    rw [hzero, zero_div] at hRpos
    exact lt_irrefl (0 : ℝ) hRpos
  have hkRealNe : (k m : ℝ) ≠ 0 := by
    intro h0
    rw [h0] at hnumpos
    norm_num at hnumpos
  have hkposNat : 0 < k m := Nat.pos_of_ne_zero (by
    intro h0
    exact hkRealNe (by simp [h0]))
  have hk'posNat : 0 < k' := by
    dsimp [k']
    exact Nat.lt_min.mpr ⟨hkposNat, hmposNat⟩
  have hk'1 : 1 ≤ k' := Nat.succ_le_of_lt hk'posNat
  have hk'le : k' ≤ m := Nat.min_le_right _ _
  have hk'leK : k' ≤ k m := Nat.min_le_left _ _
  have hk'pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'posNat
  have hk'ne : (k' : ℝ) ≠ 0 := ne_of_gt hk'pos
  have hV : ∀ π : Equiv.Perm (Fin m),
      cliqueVertices m k' π = cliqueVertices m (k m) π := by
    intro π
    ext i
    simp only [cliqueVertices, Set.mem_setOf_eq]
    constructor
    · intro h
      exact lt_of_lt_of_le h hk'leK
    · intro h
      exact Nat.lt_min.mpr ⟨h, (π i).isLt⟩
  have hE : ∀ π : Equiv.Perm (Fin m),
      cliqueEdges m k' π = cliqueEdges m (k m) π := by
    intro π
    unfold cliqueEdges
    rw [hV π]
  have hcond : ∀ π : Equiv.Perm (Fin m),
      conditionalMeasure m k' (μ m) π = conditionalMeasure m (k m) (μ m) π := by
    intro π
    unfold conditionalMeasure
    congr 1
    funext e
    rw [hE π]
  have hmix : mixtureMeasure m k' (μ m) = mixtureMeasure m (k m) (μ m) := by
    simp only [mixtureMeasure, hcond]
  have hLR : likelihoodRatio m k' (μ m) = likelihoodRatio m (k m) (μ m) := by
    unfold likelihoodRatio
    rw [hmix]
  obtain ⟨g, hg⟩ := projection_existence_53adf4cc m k' D (μ m) hm2
  have hg_orig : IsOrthogonalPolynomialProjection m (k m) (μ m) D g := by
    unfold IsOrthogonalPolynomialProjection at hg ⊢
    simpa [hLR] using hg
  have hsq := squared_norm_overlap_binomial_bound_4cc625ae m hm2 k' hk'1 hk'le
    (μ m) hμ D g hg
  have hlamlow : L ^ (1 + δ) ≤ (k' : ℝ) ^ 2 / (m : ℝ) := by
    by_cases hkm : k m ≤ m
    · have hk'eq : k' = k m := Nat.min_eq_left hkm
      simpa [L, D, k', hk'eq] using hm_low
    · have hkgt : m ≤ k m := le_of_lt (lt_of_not_ge hkm)
      have hk'eq : k' = m := Nat.min_eq_right hkgt
      rw [hk'eq]
      simpa [L, pow_two, hmpos.ne'] using hMpowm
  have hk'sq_le : (k' : ℝ) ^ 2 ≤ (k m : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ hk'pos.le (by exact_mod_cast hk'leK) 2
  have hm_up_eff : μ m ≤ C0 * (m : ℝ) / (k' : ℝ) ^ 2 := by
    have : C0 * (m : ℝ) / (k m : ℝ) ^ 2 ≤ C0 * (m : ℝ) / (k' : ℝ) ^ 2 := by
      gcongr
    exact le_trans hm_up this
  have hlampos : 0 < (k' : ℝ) ^ 2 / (m : ℝ) := div_pos (sq_pos_of_pos hk'pos) hmpos
  have hterm : ∀ d ∈ Finset.Icc 1 D,
      ((2 : ℝ) ^ d * (μ m) ^ (2 * d) / (Nat.factorial d : ℝ)) *
        (((d : ℝ) / Real.log (1 + (2 * (d : ℝ) * (m : ℝ)) / (k' : ℝ) ^ 2)) ^ (2 * d))
      ≤ (2 * C0 ^ 2) ^ d / (Nat.factorial d : ℝ) := by
    intro d hdmem
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdmem).1
    have hdD : d ≤ D := (Finset.mem_Icc.mp hdmem).2
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hDle : (D : ℝ) ≤ L ^ (1 + ε) := by
      dsimp [D, lowDegree]
      exact Nat.floor_le (Real.rpow_nonneg hLpos.le _)
    have hdle : (d : ℝ) ≤ L ^ (1 + ε) := le_trans (by exact_mod_cast hdD) hDle
    let lamr : ℝ := (k' : ℝ) ^ 2 / (m : ℝ)
    have hlamrpos : 0 < lamr := hlampos
    have hPpos : 0 < L ^ (1 + δ) := Real.rpow_pos_of_pos hLpos _
    have hdivlam : (d : ℝ) / lamr ≤ L ^ (ε - δ) := by
      have h1 : (d : ℝ) / lamr ≤ L ^ (1 + ε) / lamr := by
        gcongr
      have h2 : L ^ (1 + ε) / lamr ≤ L ^ (1 + ε) / L ^ (1 + δ) := by
        gcongr
      have h3 : L ^ (1 + ε) / L ^ (1 + δ) = L ^ (ε - δ) := by
        rw [← Real.rpow_sub hLpos]
        ring_nf
      exact (le_trans h1 h2).trans_eq h3
    let x : ℝ := 2 * (d : ℝ) * (m : ℝ) / (k' : ℝ) ^ 2
    have hxeq : x = 2 * ((d : ℝ) / lamr) := by
      dsimp [x, lamr]
      field_simp [hmpos.ne', hk'ne]
    have hxpos : 0 < x := by
      dsimp [x]
      positivity
    have hxle : x ≤ 1 := by
      rw [hxeq]
      linarith [htwo_m, hdivlam]
    have h1xpos : 0 < 1 + x := by linarith
    have hlogineq : x / (1 + x) ≤ Real.log (1 + x) := by
      have hinvpos : 0 < (1 + x)⁻¹ := inv_pos.mpr h1xpos
      have h := Real.log_le_sub_one_of_pos hinvpos
      rw [Real.log_inv] at h
      have hsub : (1 + x)⁻¹ - 1 = -x / (1 + x) := by
        field_simp [ne_of_gt h1xpos]
        ring
      rw [hsub, neg_div] at h
      linarith
    have hfracpos : 0 < x / (1 + x) := div_pos hxpos h1xpos
    have hlogpos : 0 < Real.log (1 + x) := lt_of_lt_of_le hfracpos hlogineq
    have hddiv : (d : ℝ) / Real.log (1 + x) ≤ (lamr / 2) * (1 + x) := by
      have h1 : (d : ℝ) / Real.log (1 + x) ≤ (d : ℝ) / (x / (1 + x)) := by
        gcongr
      have h2 : (d : ℝ) / (x / (1 + x)) = (lamr / 2) * (1 + x) := by
        rw [hxeq]
        field_simp [ne_of_gt hdpos, ne_of_gt hlamrpos, ne_of_gt h1xpos]
      exact h1.trans_eq h2
    have hprod_le : (μ m) * ((d : ℝ) / Real.log (1 + x)) ≤ C0 := by
      have hfacnonneg : 0 ≤ (lamr / 2) * (1 + x) := by positivity
      have h1 : (μ m) * ((d : ℝ) / Real.log (1 + x)) ≤
          (μ m) * ((lamr / 2) * (1 + x)) :=
        mul_le_mul_of_nonneg_left hddiv hμ.le
      have h2 : (μ m) * ((lamr / 2) * (1 + x)) ≤
          (C0 * (m : ℝ) / (k' : ℝ) ^ 2) * ((lamr / 2) * (1 + x)) :=
        mul_le_mul_of_nonneg_right hm_up_eff hfacnonneg
      have h3 : (C0 * (m : ℝ) / (k' : ℝ) ^ 2) * ((lamr / 2) * (1 + x)) =
          C0 * ((1 + x) / 2) := by
        dsimp [lamr]
        field_simp [hmpos.ne', hk'ne]
      have h4 : C0 * ((1 + x) / 2) ≤ C0 := by
        have hhalf : (1 + x) / 2 ≤ 1 := by linarith
        have := mul_le_mul_of_nonneg_left hhalf hC0.le
        simpa using this
      exact le_trans h1 (le_trans h2 (h3.trans_le h4))
    have hpowle : ((μ m) * ((d : ℝ) / Real.log (1 + x))) ^ (2 * d) ≤ C0 ^ (2 * d) := by
      exact pow_le_pow_left₀ (mul_nonneg hμ.le (div_nonneg hdpos.le hlogpos.le)) hprod_le _
    have hleft : ((2 : ℝ) ^ d * (μ m) ^ (2 * d) / (Nat.factorial d : ℝ)) *
        (((d : ℝ) / Real.log (1 + x)) ^ (2 * d)) =
        (2 : ℝ) ^ d * ((μ m) * ((d : ℝ) / Real.log (1 + x))) ^ (2 * d) /
          (Nat.factorial d : ℝ) := by
      rw [mul_pow]
      ring
    have hfactpos : (0 : ℝ) < (Nat.factorial d : ℝ) := by positivity
    have hRHS : (2 : ℝ) ^ d * C0 ^ (2 * d) / (Nat.factorial d : ℝ) =
        (2 * C0 ^ 2) ^ d / (Nat.factorial d : ℝ) := by
      rw [mul_pow, ← pow_mul]
    rw [hleft, ← hRHS]
    gcongr
  have hsum_le :
      (∑ d ∈ Finset.Icc 1 D,
        ((2 : ℝ) ^ d * (μ m) ^ (2 * d) / (Nat.factorial d : ℝ)) *
          (((d : ℝ) / Real.log (1 + (2 * (d : ℝ) * (m : ℝ)) / (k' : ℝ) ^ 2)) ^ (2 * d)))
      ≤ ∑ d ∈ Finset.Icc 1 D,
        (2 * C0 ^ 2) ^ d / (Nat.factorial d : ℝ) :=
    Finset.sum_le_sum hterm
  have hseries : 1 + (∑ d ∈ Finset.Icc 1 D,
        (2 * C0 ^ 2) ^ d / (Nat.factorial d : ℝ)) ≤ Real.exp (2 * C0 ^ 2) := by
    have hXnonneg : (0 : ℝ) ≤ 2 * C0 ^ 2 := by positivity
    let f : ℕ → ℝ := fun i => (2 * C0 ^ 2) ^ i / (Nat.factorial i : ℝ)
    have hshift : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, f (k + 1)) = ∑ d ∈ Finset.Icc 1 n, f d := by
      intro n
      induction n with
      | zero => simp [f]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hfull : (∑ i ∈ Finset.range (D + 1), f i) =
        (∑ k ∈ Finset.range D, f (k + 1)) + 1 := by
      rw [Finset.sum_range_succ' f D]
      simp [f]
    have hexp := Real.sum_le_exp_of_nonneg hXnonneg (D + 1)
    calc
      1 + (∑ d ∈ Finset.Icc 1 D,
          (2 * C0 ^ 2) ^ d / (Nat.factorial d : ℝ))
          = (∑ k ∈ Finset.range D, f (k + 1)) + 1 := by
            change 1 + ∑ d ∈ Finset.Icc 1 D, f d = _
            rw [← hshift D, add_comm]
      _ = ∑ i ∈ Finset.range (D + 1), f i := hfull.symm
      _ ≤ Real.exp (2 * C0 ^ 2) := hexp
  refine ⟨g, hg_orig, ?_⟩
  exact le_trans hsq (le_trans (add_le_add (le_refl (1 : ℝ)) hsum_le) hseries)
  /- @proof-region region.target-node.session.ed3a825e93bdd2f2 end -/

end Statlib.Imported

