import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_3029629315_cef11da1_67a37ebf
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_4066291229_ffa5d3d5_9fbd30ae
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_d7613c4983579c33b2c2
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_f9016d0889b0c03e9436

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1



open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem low_degree_ahle_bound_3cfd61fc : ∀ (k : ℕ → ℕ) (μ : ℕ → ℝ)
    (hk_poly : PositivePolynomialOrder k)
    (hk_le : ∀ᶠ m in atTop, k m ≤ m)
    (hmu_pos : ∀ m, 0 < μ m)
    (hmu : PolyLL μ (muComp k)),
    LowDegreeSecondMomentBounded k μ := by
  /- @proof-region region.target-node.session.1f0471706a35ebdc begin -/
  intro k μ hk_poly hk_le hmu_pos hmu
  classical
  let ε : ℝ := 1 / 20
  have hεpos : 0 < ε := by norm_num [ε]
  let D : ℕ → ℕ := fun m =>
    Nat.ceil ((Real.log (Nat.choose m 2 : ℝ)) ^ (1 + ε))
  refine ⟨ε, hεpos, Real.exp 2, Real.exp_pos 2, D, ?_, ?_⟩
  · filter_upwards with m
    exact Nat.le_ceil _
  · rcases hmu with ⟨c, hcpos, C0, hC0pos, hμ_event⟩
    rcases hk_poly with ⟨α, hαpos, ck, hckpos, hk_event⟩
    let q : ℕ → ℝ := fun m => (m : ℝ) / ((k m : ℝ) ^ 2)
    have hbpos : 0 < 1 + ε := by linarith
    have hLargeLog : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log (m : ℝ) := by
      refine Filter.eventually_atTop.2 ⟨max 2 (Nat.ceil (Real.exp 1)), ?_⟩
      intro m hm
      have hceil_le : (Nat.ceil (Real.exp 1) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) hm)
      have hexp_le : Real.exp 1 ≤ (m : ℝ) :=
        le_trans (Nat.le_ceil (Real.exp 1)) hceil_le
      have hlog := Real.log_le_log (Real.exp_pos 1) hexp_le
      simpa [Real.log_exp] using hlog
    have hm_ge_two : ∀ᶠ m : ℕ in atTop, 2 ≤ m :=
      Filter.eventually_atTop.2 ⟨2, fun m hm => hm⟩
    have hD_bound : ∀ᶠ m : ℕ in atTop,
        (D m : ℝ) + 1 ≤
          3 * (2 : ℝ) ^ (1 + ε) * (Real.log (m : ℝ)) ^ (1 + ε) := by
      filter_upwards [hLargeLog, hm_ge_two] with m hlog1 hm2
      have hchoose_pos_nat : 0 < Nat.choose m 2 := Nat.choose_pos hm2
      have hchoose_pos : 0 < (Nat.choose m 2 : ℝ) := by exact_mod_cast hchoose_pos_nat
      have hchoose_ge_one : (1 : ℝ) ≤ (Nat.choose m 2 : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hchoose_pos_nat
      have hchoose_le_nat : Nat.choose m 2 ≤ m ^ 2 := Nat.choose_le_pow m 2
      have hchoose_le : (Nat.choose m 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast hchoose_le_nat
      have hlogchoose_nonneg : 0 ≤ Real.log (Nat.choose m 2 : ℝ) :=
        Real.log_nonneg hchoose_ge_one
      have hlogchoose_le :
          Real.log (Nat.choose m 2 : ℝ) ≤ 2 * Real.log (m : ℝ) := by
        calc
          Real.log (Nat.choose m 2 : ℝ) ≤ Real.log ((m : ℝ) ^ 2) :=
            Real.log_le_log hchoose_pos hchoose_le
          _ = (2 : ℕ) * Real.log (m : ℝ) := Real.log_pow (m : ℝ) 2
          _ = 2 * Real.log (m : ℝ) := by norm_num
      let A : ℝ := (2 * Real.log (m : ℝ)) ^ (1 + ε)
      have hx_le_A :
          (Real.log (Nat.choose m 2 : ℝ)) ^ (1 + ε) ≤ A :=
        Real.rpow_le_rpow hlogchoose_nonneg hlogchoose_le (le_of_lt hbpos)
      have hA_ge_one : (1 : ℝ) ≤ A := by
        calc
          (1 : ℝ) = (1 : ℝ) ^ (1 + ε) := (Real.one_rpow (1 + ε)).symm
          _ ≤ A :=
            Real.rpow_le_rpow (by norm_num) (by linarith) (le_of_lt hbpos)
      have hx_nonneg : 0 ≤ (Real.log (Nat.choose m 2 : ℝ)) ^ (1 + ε) :=
        Real.rpow_nonneg hlogchoose_nonneg _
      have hceil_lt : (D m : ℝ) <
          (Real.log (Nat.choose m 2 : ℝ)) ^ (1 + ε) + 1 := by
        exact Nat.ceil_lt_add_one hx_nonneg
      have hAeq :
          A = (2 : ℝ) ^ (1 + ε) * (Real.log (m : ℝ)) ^ (1 + ε) :=
        Real.mul_rpow (by norm_num) (by linarith)
      have hR : 3 * (2 : ℝ) ^ (1 + ε) * (Real.log (m : ℝ)) ^ (1 + ε) =
          3 * A := by rw [hAeq]; ring
      rw [hR]
      linarith
    have hKpos : 0 < 3 * (2 : ℝ) ^ (1 + ε) := by positivity
    let K : ℝ := C0 * (3 * (2 : ℝ) ^ (1 + ε))
    have hKpos' : 0 < K := mul_pos hC0pos hKpos
    have hlittle :
        (fun x : ℝ => (Real.log x) ^ (1 + ε)) =o[atTop]
          fun x : ℝ => x ^ c :=
      isLittleO_log_rpow_rpow_atTop (1 + ε) hcpos
    have hio := hlittle.bound (by positivity : 0 < 1 / K)
    rcases Filter.eventually_atTop.1 hio with ⟨R, hR⟩
    have hio_nat : ∀ᶠ m : ℕ in atTop,
        ‖(Real.log (m : ℝ)) ^ (1 + ε)‖ ≤ (1 / K) * ‖(m : ℝ) ^ c‖ := by
      refine Filter.eventually_atTop.2 ⟨Nat.ceil R, fun m hm => ?_⟩
      have hRm : R ≤ (m : ℝ) := by
        exact le_trans (Nat.le_ceil R) (by exact_mod_cast hm)
      exact hR (m : ℝ) hRm
    have hsmall : ∀ᶠ m : ℕ in atTop,
        C0 * (m : ℝ) ^ (-c) * ((D m : ℝ) + 1) ≤ 1 := by
      filter_upwards [hD_bound, hLargeLog, hm_ge_two, hio_nat] with m hDm hlog1 hm2 hio_m
      have hmpos : 0 < (m : ℝ) := by
        exact_mod_cast (by omega : 0 < m)
      have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := by linarith
      have hmpowpos : 0 < (m : ℝ) ^ c := Real.rpow_pos_of_pos hmpos c
      have hlogpow_nonneg : 0 ≤ (Real.log (m : ℝ)) ^ (1 + ε) :=
        Real.rpow_nonneg hlog_nonneg _
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hlogpow_nonneg, abs_of_nonneg (le_of_lt hmpowpos)] at hio_m
      have hKmul : K * (Real.log (m : ℝ)) ^ (1 + ε) ≤ (m : ℝ) ^ c := by
        calc
          K * (Real.log (m : ℝ)) ^ (1 + ε)
              ≤ K * ((1 / K) * (m : ℝ) ^ c) :=
                mul_le_mul_of_nonneg_left hio_m (le_of_lt hKpos')
          _ = (m : ℝ) ^ c := by field_simp [ne_of_gt hKpos']
      have hKsmall :
          K * (m : ℝ) ^ (-c) * (Real.log (m : ℝ)) ^ (1 + ε) ≤ 1 := by
        calc
          K * (m : ℝ) ^ (-c) * (Real.log (m : ℝ)) ^ (1 + ε)
              = (K * (Real.log (m : ℝ)) ^ (1 + ε)) * ((m : ℝ) ^ c)⁻¹ := by
                rw [Real.rpow_neg (le_of_lt hmpos) c]
                ring
          _ ≤ ((m : ℝ) ^ c) * ((m : ℝ) ^ c)⁻¹ :=
                mul_le_mul_of_nonneg_right hKmul
                  (inv_nonneg.mpr (le_of_lt hmpowpos))
          _ = 1 := mul_inv_cancel₀ (ne_of_gt hmpowpos)
      have hfactor_nonneg : 0 ≤ C0 * (m : ℝ) ^ (-c) :=
        mul_nonneg (le_of_lt hC0pos) (Real.rpow_nonneg (le_of_lt hmpos) _)
      calc
        C0 * (m : ℝ) ^ (-c) * ((D m : ℝ) + 1)
            ≤ C0 * (m : ℝ) ^ (-c) *
                (3 * (2 : ℝ) ^ (1 + ε) * (Real.log (m : ℝ)) ^ (1 + ε)) :=
              mul_le_mul_of_nonneg_left hDm hfactor_nonneg
        _ = K * (m : ℝ) ^ (-c) * (Real.log (m : ℝ)) ^ (1 + ε) := by
              dsimp [K]
              ring
        _ ≤ 1 := hKsmall
    have hm_pos_event : ∀ᶠ m : ℕ in atTop, 0 < m :=
      Filter.eventually_atTop.2 ⟨1, fun m hm => by omega⟩
    have hk_pos_event : ∀ᶠ m : ℕ in atTop, 0 < k m := by
      filter_upwards [hk_event, hm_pos_event] with m hklow hmpos
      have hmR : 0 < (m : ℝ) := by exact_mod_cast hmpos
      have hmpow : 0 < (m : ℝ) ^ α := Real.rpow_pos_of_pos hmR α
      have hpos : 0 < ck * (m : ℝ) ^ α := mul_pos hckpos hmpow
      have hkR : 0 < (k m : ℝ) := lt_of_lt_of_le hpos hklow
      exact_mod_cast hkR
    filter_upwards [hμ_event, hk_le, hk_pos_event, hsmall, hm_pos_event]
      with m hμ_m hkle hkpos hsmall_m hmpos
    have hmRpos : 0 < (m : ℝ) := by exact_mod_cast hmpos
    have hkRpos : 0 < (k m : ℝ) := by exact_mod_cast hkpos
    have hqpos : 0 < q m := by
      dsimp [q]
      exact div_pos hmRpos (pow_pos hkRpos 2)
    have hmoment :=
      hermite_projection_norm_identity_ffa5d3d5 m (k m) hkle (μ m) (D m)
    rcases hmoment with ⟨g, hproj, hnorm⟩
    refine ⟨g, hproj, ?_⟩
    rw [hnorm]
    have hμ_m' : μ m ≤ C0 * (m : ℝ) ^ (-c) * min (1 : ℝ) (q m) := by
      simpa [muComp, q] using hμ_m
    have hfactor_nonneg : 0 ≤ C0 * (m : ℝ) ^ (-c) :=
      mul_nonneg (le_of_lt hC0pos) (Real.rpow_nonneg (le_of_lt hmRpos) _)
    have hxi : ∀ d : ℕ, 1 ≤ d → d ≤ D m →
        0 ≤ μ m * ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) * q m)) ∧
          μ m * ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) * q m)) ≤ 1 := by
      intro d hd1 hdle
      have hdposR : 0 < (d : ℝ) := by
        exact_mod_cast (by omega : 0 < d)
      have hxpos : 0 < 2 * (d : ℝ) * q m := by positivity
      have hloglower :
          2 * (2 * (d : ℝ) * q m) / ((2 * (d : ℝ) * q m) + 2) ≤
            Real.log (1 + 2 * (d : ℝ) * q m) :=
        Real.le_log_one_add_of_nonneg (le_of_lt hxpos)
      let L : ℝ := 2 * (2 * (d : ℝ) * q m) /
        ((2 * (d : ℝ) * q m) + 2)
      have hLpos : 0 < L := by
        dsimp [L]
        positivity
      have hlogpos : 0 < Real.log (1 + 2 * (d : ℝ) * q m) :=
        lt_of_lt_of_le hLpos hloglower
      have hdivlog :
          (d : ℝ) / Real.log (1 + 2 * (d : ℝ) * q m) ≤ (d : ℝ) / L :=
        div_le_div_of_nonneg_left (le_of_lt hdposR) hLpos hloglower
      have hratio_eq :
          (d : ℝ) / L = (d : ℝ) / 2 + 1 / (2 * q m) := by
        dsimp [L]
        have hxne : 2 * (d : ℝ) * q m ≠ 0 := ne_of_gt hxpos
        have hx2ne : (2 * (d : ℝ) * q m + 2) ≠ 0 := by positivity
        have hLne : 2 * (2 * (d : ℝ) * q m) /
            ((2 * (d : ℝ) * q m) + 2) ≠ 0 := ne_of_gt hLpos
        field_simp [hxne, hx2ne, hLne, hqpos.ne', hdposR.ne']
      have hratio_le :
          (d : ℝ) / Real.log (1 + 2 * (d : ℝ) * q m) ≤
            (d : ℝ) / 2 + 1 / (2 * q m) := by
        rw [← hratio_eq]
        exact hdivlog
      have hdD : (d : ℝ) ≤ (D m : ℝ) := by exact_mod_cast hdle
      have hDnonneg : (0 : ℝ) ≤ (D m : ℝ) := by positivity
      have hmin_bound : min (1 : ℝ) (q m) *
          ((d : ℝ) / 2 + 1 / (2 * q m)) ≤ (D m : ℝ) + 1 := by
        rcases le_total (q m) 1 with hqle | hqge
        · rw [min_eq_right hqle]
          have hq_mul : q m * ((d : ℝ) / 2 + 1 / (2 * q m)) =
              q m * ((d : ℝ) / 2) + 1 / 2 := by
            field_simp [hqpos.ne']
          rw [hq_mul]
          have hqd : q m * ((d : ℝ) / 2) ≤ (D m : ℝ) / 2 := by
            calc
              q m * ((d : ℝ) / 2) ≤ 1 * ((d : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right hqle (by positivity)
              _ = (d : ℝ) / 2 := by ring
              _ ≤ (D m : ℝ) / 2 := by linarith
          linarith
        · rw [min_eq_left hqge]
          have hrecip : 1 / (2 * q m) ≤ (1 : ℝ) / 2 := by
            have h2q : (2 : ℝ) ≤ 2 * q m := by nlinarith
            exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2q
          nlinarith
      have hratio_nonneg :
          0 ≤ (d : ℝ) / Real.log (1 + 2 * (d : ℝ) * q m) :=
        div_nonneg (le_of_lt hdposR) (le_of_lt hlogpos)
      have hmin_nonneg : 0 ≤ min (1 : ℝ) (q m) :=
        le_min (by norm_num) (le_of_lt hqpos)
      have hxi_le :
          μ m * ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) * q m)) ≤ 1 := by
        calc
          μ m * ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) * q m))
              ≤ (C0 * (m : ℝ) ^ (-c) * min (1 : ℝ) (q m)) *
                  ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) * q m)) :=
                mul_le_mul_of_nonneg_right hμ_m' hratio_nonneg
          _ = C0 * (m : ℝ) ^ (-c) *
                (min (1 : ℝ) (q m) *
                  ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) * q m))) := by ring
          _ ≤ C0 * (m : ℝ) ^ (-c) *
                (min (1 : ℝ) (q m) *
                  ((d : ℝ) / 2 + 1 / (2 * q m))) := by
                apply mul_le_mul_of_nonneg_left _ hfactor_nonneg
                exact mul_le_mul_of_nonneg_left hratio_le hmin_nonneg
          _ ≤ C0 * (m : ℝ) ^ (-c) * ((D m : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left hmin_bound hfactor_nonneg
          _ ≤ 1 := hsmall_m
      exact ⟨mul_nonneg (le_of_lt (hmu_pos m)) hratio_nonneg, hxi_le⟩
    haveI : Nonempty (Equiv.Perm (Fin m)) := ⟨Equiv.refl (Fin m)⟩
    have hcard_pos_nat : 0 < Fintype.card (Equiv.Perm (Fin m)) :=
      Fintype.card_pos
    have hcard_pos_real : (0 : ℝ) <
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
      exact_mod_cast hcard_pos_nat
    have hcard_sq_ne :
        ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2) ≠ 0 := by
      positivity
    have hsum_le :
        (∑ d ∈ Finset.range (D m + 1),
          (μ m) ^ (2 * d) / (Nat.factorial d : ℝ) *
            (((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
              ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
                ((cliqueEdges m (k m) π ∩
                  cliqueEdges m (k m) π').ncard : ℝ) ^ d))
          ≤ ∑ d ∈ Finset.range (D m + 1),
              (2 : ℝ) ^ d / (Nat.factorial d : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hdlt : d < D m + 1 := Finset.mem_range.mp hd
      cases d with
      | zero =>
          have hc : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≠ 0 :=
            ne_of_gt hcard_pos_real
          simp
          field_simp [hc]
          norm_num
      | succ e =>
          have he1 : 1 ≤ e + 1 := by omega
          have heD : e + 1 ≤ D m := by omega
          have hmoment :=
            permutation_edge_intersection_moment_bound_cef11da1
              m (k m) (e + 1) hkpos hkle he1
          have hmoment' :
              ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
                  ((cliqueEdges m (k m) π ∩
                    cliqueEdges m (k m) π').ncard : ℝ) ^ (e + 1)
              ≤ (2 : ℝ) ^ (e + 1) *
                (((e + 1 : ℕ) : ℝ) /
                  Real.log (1 + 2 * ((e + 1 : ℕ) : ℝ) * q m)) ^
                    (2 * (e + 1)) := by
            rw [div_eq_inv_mul] at hmoment
            simpa [q] using hmoment
          have hcoef_nonneg :
              0 ≤ (μ m) ^ (2 * (e + 1)) /
                (Nat.factorial (e + 1) : ℝ) :=
            div_nonneg (pow_nonneg (le_of_lt (hmu_pos m)) _) (by positivity)
          have hξ := hxi (e + 1) he1 heD
          let r : ℝ := ((e + 1 : ℕ) : ℝ) /
            Real.log (1 + 2 * ((e + 1 : ℕ) : ℝ) * q m)
          have hpow_le : (μ m * r) ^ (2 * (e + 1)) ≤ 1 := by
            have hp := pow_le_pow_left₀ hξ.1 hξ.2 (2 * (e + 1))
            simpa [r] using hp
          have hcoef2_nonneg :
              0 ≤ (2 : ℝ) ^ (e + 1) /
                (Nat.factorial (e + 1) : ℝ) :=
            div_nonneg (pow_nonneg (by norm_num) _) (by positivity)
          calc
            (μ m) ^ (2 * (e + 1)) / (Nat.factorial (e + 1) : ℝ) *
                (((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                  ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
                    ((cliqueEdges m (k m) π ∩
                      cliqueEdges m (k m) π').ncard : ℝ) ^ (e + 1))
                ≤ (μ m) ^ (2 * (e + 1)) /
                    (Nat.factorial (e + 1) : ℝ) *
                    ((2 : ℝ) ^ (e + 1) * r ^ (2 * (e + 1))) := by
                  apply mul_le_mul_of_nonneg_left _ hcoef_nonneg
                  simpa [r] using hmoment'
            _ = ((2 : ℝ) ^ (e + 1) /
                  (Nat.factorial (e + 1) : ℝ)) *
                  (μ m * r) ^ (2 * (e + 1)) := by
                  rw [mul_pow]
                  ring
            _ ≤ ((2 : ℝ) ^ (e + 1) /
                  (Nat.factorial (e + 1) : ℝ)) * 1 :=
                  mul_le_mul_of_nonneg_left hpow_le hcoef2_nonneg
            _ = (2 : ℝ) ^ (e + 1) /
                  (Nat.factorial (e + 1) : ℝ) := by ring
    have hexp_bound :
        (∑ d ∈ Finset.range (D m + 1),
            (2 : ℝ) ^ d / (Nat.factorial d : ℝ)) ≤ Real.exp 2 := by
      simpa using Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (D m + 1)
    exact le_trans hsum_le hexp_bound
  /- @proof-region region.target-node.session.1f0471706a35ebdc end -/

end Statlib.Imported

