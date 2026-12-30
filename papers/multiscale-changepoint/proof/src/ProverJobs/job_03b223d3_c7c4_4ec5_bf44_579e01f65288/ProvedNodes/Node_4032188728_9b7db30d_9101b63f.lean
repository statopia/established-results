import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_913348935_be0219e6_c9b5a127

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288
open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem brownian_scan_unit_upper_finite_9b7db30d : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (Q : ProbabilityMeasure Omega)
    (B : ℝ≥0 → Omega → ℝ)
    (hB : T21StandardBrownian (Q : Measure Omega) B),
    ∀ᵐ w ∂(Q : Measure Omega),
      sSup {z : EReal | ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧
        z = ((|B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) -
          Real.sqrt (2 * Real.log (Real.exp 1 / (t - s))) : ℝ) : EReal)} < ⊤ := by
  /- @proof-region region.target-node.session.24f92de4f32f382c begin -/
  intro Omega _ Q B hB
  have hsmall : ∀ᵐ w ∂(Q : Measure Omega), ∃ δ : ℝ, 0 < δ ∧
      ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → t - s ≤ δ →
        |B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) -
          Real.sqrt (2 * Real.log (Real.exp 1 / (t - s))) ≤ 1 := by
    classical
    let q : ℝ := 1 / 2
    have hq : 0 < q := by norm_num [q]
    have hq1 : q < 1 := by norm_num [q]
    have hscale : ∀ᶠ j : ℕ in atTop, ∃ E : Set Omega,
        (Q : Measure Omega) E ≤ ENNReal.ofReal (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ∧
        ∀ w : Omega, w ∉ E → Continuous (fun v : ℝ≥0 => B v w) →
          ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → q ^ (j + 1) ≤ t - s → t - s ≤ q ^ j →
            |B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) -
              Real.sqrt (2 * Real.log (Real.exp 1 / (t - s))) ≤ 1 := by
      let M : ℕ → ℕ := fun j => (j + 1)^4
      let N : ℕ → ℕ := fun j => 2^(j + 1) * M j
      let P : ℕ → ℝ := fun j => Real.sqrt (2 * (1 + (j : ℝ) * Real.log 2))
      let A : ℕ → ℝ := fun j => 2 * Real.exp (-(M j : ℝ) / 128)
      let D : ℕ → ℝ := fun j => 2 * Real.exp (-((P j + 1/2)^2) / 2)
      have hbudget : ∀ᶠ j : ℕ in atTop,
          ((N j + 1 : ℕ) : ℝ) * (A j + ((3 * M j : ℕ) : ℝ) * D j) ≤
            (((j + 1 : ℕ) : ℝ)^2)⁻¹ := by
        let z : ℕ → ℝ := fun j => ((j+1 : ℕ) : ℝ)
        let c : ℝ := Real.sqrt (2 * Real.log 2) / 2
        have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hl1 : Real.log 2 ≤ 1 := by
          have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          norm_num at hh
          exact hh
        have hc : 0 < c := by dsimp [c]; positivity
        have hz : Tendsto z atTop atTop := by
          apply tendsto_atTop.mpr
          intro b
          have hh : ∀ᶠ j : ℕ in atTop, b ≤ (j : ℝ) :=
            tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) b
          filter_upwards [hh] with j hj
          have hj' : (j : ℝ) ≤ z j := by dsimp [z]; exact_mod_cast (show j ≤ j + 1 by omega)
          exact hj.trans hj'
        have hlimA : Tendsto (fun j : ℕ => 4 * (z j)^6 * Real.exp (-(z j))) atTop (𝓝 0) := by
          have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp hz).const_mul (4 : ℝ)
          simpa only [mul_zero, Function.comp_apply, mul_assoc] using hh
        have hlimD : Tendsto (fun j : ℕ => 24 * (Real.sqrt (z j))^20 *
            Real.exp (-c * Real.sqrt (z j))) atTop (𝓝 0) := by
          have hh := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20 : ℝ) c hc
          have hh' : Tendsto (fun x : ℝ => x^20 * Real.exp (-c*x)) atTop (𝓝 0) := by
            simpa only [← Nat.cast_ofNat (R := ℝ) (n := 20), Real.rpow_natCast] using hh
          have hh'' := (hh'.comp (Real.tendsto_sqrt_atTop.comp hz)).const_mul (24 : ℝ)
          simpa only [mul_zero, Function.comp_apply, mul_assoc] using hh''
        have hlarge : ∀ᶠ j : ℕ in atTop, (16 : ℝ) ≤ z j := tendsto_atTop.mp hz 16
        filter_upwards [hlarge, hlimA.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num),
          hlimD.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)] with j hj hAj hDj
        let v := z j
        let b := Real.log 2
        let p := P j
        have hv16 : 16 ≤ v := hj
        have hv : 0 < v := by linarith only [hv16]
        have hb0 : 0 < b := hl0
        have hb1 : b ≤ 1 := hl1
        have hj0 : 0 ≤ (j : ℝ) := by positivity
        have hvj : v = (j : ℝ) + 1 := by simp only [v, z, Nat.cast_add, Nat.cast_one]
        have hp : 0 ≤ p := Real.sqrt_nonneg _
        have hpsq : p^2 = 2 * (1 + (j : ℝ)*b) := Real.sq_sqrt (by positivity)
        have hm : (M j : ℝ) = v^4 := by simp only [M, v, z, Nat.cast_pow]
        have hn : (N j : ℝ) = Real.exp (v*b) * v^4 := by
          simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hm]
          rw [show v = ((j+1 : ℕ) : ℝ) from rfl, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        have hN : ((N j + 1 : ℕ) : ℝ) ≤ 2 * Real.exp (v*b) * v^4 := by
          have hn0 : 0 < N j := by dsimp [N, M]; positivity
          have hn1 : 1 ≤ N j := by omega
          have hx : (1 : ℝ) ≤ (N j : ℝ) := by exact_mod_cast hn1
          push_cast
          rw [mul_assoc, ← hn]
          linarith only [hx]
        have hc1 : c * Real.sqrt v ≤ p / 2 := by
          have hs : Real.sqrt (2*b) * Real.sqrt v ≤ p := by
            rw [← Real.sqrt_mul (show 0 ≤ 2*b by positivity)]
            apply (Real.sqrt_le_left hp).2
            rw [hpsq, hvj]
            nlinarith only [hb1]
          change Real.sqrt (2*b) / 2 * Real.sqrt v ≤ _
          linarith only [hs, show Real.sqrt (2*b) / 2 * Real.sqrt v =
            (Real.sqrt (2*b) * Real.sqrt v) / 2 by ring]
        have hAE : v*b - v^4/128 ≤ -v := by
          have hu := pow_le_pow_left₀ (show (0 : ℝ) ≤ 16 by norm_num) hv16 3
          have ht : (256 : ℝ) ≤ v^3 := by norm_num at hu; linarith only [hu]
          have ht' := mul_le_mul_of_nonneg_right ht hv.le
          have hb := mul_le_mul_of_nonneg_left hb1 hv.le
          nlinarith only [ht', hb]
        have hDE : v*b - (p+1/2)^2/2 ≤ -c * Real.sqrt v := by
          have hvb : v*b = (j : ℝ)*b + b := by rw [hvj]; ring
          rw [hvb]
          nlinarith only [hc1, hpsq, hb1]
        have hAs : ((N j + 1 : ℕ) : ℝ) * A j ≤ 4 * v^4 * Real.exp (-v) := by
          dsimp only [A]
          rw [hm]
          calc
            _ ≤ (2 * Real.exp (v*b) * v^4) * (2 * Real.exp (-(v^4)/128)) :=
              mul_le_mul_of_nonneg_right hN (by positivity)
            _ = 4 * v^4 * Real.exp (v*b - v^4/128) := by rw [sub_eq_add_neg, Real.exp_add, neg_div]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hAE) (by positivity)
        have hDs : ((N j + 1 : ℕ) : ℝ) * (((3 * M j : ℕ) : ℝ) * D j) ≤
            12 * v^8 * Real.exp (-c * Real.sqrt v) := by
          simp only [Nat.cast_mul, Nat.cast_ofNat, hm, D]
          change _ * (3 * v^4 * (2 * Real.exp (-(p+1/2)^2/2))) ≤ _
          calc
            _ ≤ (2 * Real.exp (v*b) * v^4) *
                (3 * v^4 * (2 * Real.exp (-(p+1/2)^2/2))) :=
              mul_le_mul_of_nonneg_right hN (by positivity)
            _ = 12 * v^8 * Real.exp (v*b - (p+1/2)^2/2) := by
              rw [sub_eq_add_neg, Real.exp_add, neg_div]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hDE) (by positivity)
        change ((N j + 1 : ℕ) : ℝ) * (A j + ((3 * M j : ℕ) : ℝ) * D j) ≤ (v^2)⁻¹
        rw [← one_div]
        apply (le_div_iff₀ (show 0 < v^2 by positivity)).2
        have h1 := mul_le_mul_of_nonneg_right hAs (sq_nonneg v)
        have h2 := mul_le_mul_of_nonneg_right hDs (sq_nonneg v)
        change 4 * v^6 * Real.exp (-v) < 1/2 at hAj
        change 24 * (Real.sqrt v)^20 * Real.exp (-c * Real.sqrt v) < 1/2 at hDj
        rw [show (Real.sqrt v)^20 = v^10 by
          rw [show (20 : ℕ) = 2 * 10 by decide, pow_mul, Real.sq_sqrt hv.le]] at hDj
        rw [mul_add, add_mul]
        have hd0 : 0 ≤ v^10 * Real.exp (-c * Real.sqrt v) := by positivity
        nlinarith only [h1, h2, hAj, hDj, hd0]
      have hjlarge : ∀ᶠ j : ℕ in atTop, 2 ≤ j := eventually_atTop.mpr ⟨2, fun _ hj => hj⟩
      filter_upwards [hbudget, hjlarge] with j hjbudget hj
      let m := M j
      let n := N j
      let p := P j
      let h : ℝ≥0 := 1 / (n : ℝ≥0)
      let R : ℝ := q^(j+1)
      let x : ℝ := Real.sqrt R / 8
      let U : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * h
      let L : Fin (3*m) → ℝ≥0 := fun k => U (k.val + 1)
      have hm : 0 < m := by dsimp [m, M]; positivity
      have hn : 0 < n := by dsimp [n, N]; positivity
      have hh : 0 < h := by dsimp [h]; positivity
      have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
      have hR : 0 < R := pow_pos hq _
      have hx : 0 < x := by dsimp [x]; positivity
      have hp : 0 ≤ p := Real.sqrt_nonneg _
      have hL (k : Fin (3*m)) : 0 < L k := by dsimp [L, U]; positivity
      have hnh : (n : ℝ) * (h : ℝ) = 1 := by
        simp only [h, NNReal.coe_div, NNReal.coe_natCast]
        push_cast
        field_simp
      have hR' : R = (m : ℝ) * (h : ℝ) := by
        have hpow : R = ((2 : ℝ) ^ (j+1))⁻¹ := by simp [R, q, div_pow]
        have hnr : (n : ℝ) = (2 : ℝ)^(j+1) * (m : ℝ) := by simp [n, N, m]
        rw [hnr, mul_assoc] at hnh
        rw [hpow, ← one_div]
        apply (div_eq_iff (by positivity : (2 : ℝ)^(j+1) ≠ 0)).2
        rw [mul_comm]
        exact hnh.symm
      have hcell (i : Fin (n+1)) :=
        t21_brownian_cell_oscillation_event_be0219e6 Q B hB (U i.val) h hh x hx
      have hpair (i : Fin (n+1)) (k : Fin (3*m)) :=
        t21_brownian_cell_oscillation_event_be0219e6 Q B hB (U i.val) (L k) (hL k)
          (Real.sqrt (L k : ℝ) * (p + 1/2)) (by positivity)
      choose C hCm hCb hCg hCeq using hcell
      choose G hGm hGb hGg hGeq using hpair
      let E : Set Omega := (⋃ i, C i) ∪ (⋃ i, ⋃ k, G i k)
      have hcellExp : x^2 / (2 * (h : ℝ)) = (m : ℝ) / 128 := by
        dsimp [x]
        rw [div_pow, Real.sq_sqrt hR.le, hR']
        field_simp <;> norm_num
      have hpairExp (k : Fin (3*m)) : (Real.sqrt (L k : ℝ) * (p + 1/2))^2 /
          (2 * (L k : ℝ)) = (p + 1/2)^2 / 2 := by
        have hk : 0 < (L k : ℝ) := by exact_mod_cast hL k
        rw [mul_pow, Real.sq_sqrt hk.le]
        field_simp
      have hUnion {a : ℕ} (F : Fin a → Set Omega) (b : ℝ) (hb : 0 ≤ b)
          (hbF : ∀ i, (Q : Measure Omega) (F i) ≤ ENNReal.ofReal b) :
          (Q : Measure Omega) (⋃ i, F i) ≤ ENNReal.ofReal ((a : ℝ) * b) := by
        calc
          _ ≤ ∑ i, (Q : Measure Omega) (F i) := measure_iUnion_fintype_le _ _
          _ ≤ ∑ _i : Fin a, ENNReal.ofReal b := Finset.sum_le_sum (fun i _ => hbF i)
          _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
            simp [Finset.sum_const, nsmul_eq_mul]
      have hA : 0 ≤ A j := by dsimp [A]; positivity
      have hD : 0 ≤ D j := by dsimp [D]; positivity
      have hCA : (Q : Measure Omega) (⋃ i, C i) ≤ ENNReal.ofReal (((n+1 : ℕ) : ℝ) * A j) := by
        apply hUnion _ _ hA
        intro i
        simpa [A, m, neg_div, hcellExp] using hCb i
      have hGD : (Q : Measure Omega) (⋃ i, ⋃ k, G i k) ≤
          ENNReal.ofReal (((n+1 : ℕ) : ℝ) * (((3*m : ℕ) : ℝ) * D j)) := by
        apply hUnion _ _ (by positivity)
        intro i
        apply hUnion _ _ hD
        intro k
        have hg := hGb i k
        rw [neg_div, hpairExp k] at hg
        simpa only [D, p, neg_div] using hg
      refine ⟨E, ?_, ?_⟩
      · apply (measure_union_le _ _).trans ((add_le_add hCA hGD).trans ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
        exact ENNReal.ofReal_le_ofReal hjbudget
      · intro w hw hwcont s t hs hst ht hlo hhi
        let i := ⌊s / (h : ℝ)⌋₊
        let l := ⌊t / (h : ℝ)⌋₊
        have ht0 : 0 ≤ t := hs.trans hst.le
        have hs1 : s ≤ 1 := hst.le.trans ht
        have hU (a : ℕ) : (U a : ℝ) = (a : ℝ) * (h : ℝ) := by
          simp only [U, NNReal.coe_mul, NNReal.coe_natCast]
        have hfloor (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
            let b := ⌊a / (h : ℝ)⌋₊
            b ≤ n ∧ (U b : ℝ) ≤ a ∧ a < (U b : ℝ) + (h : ℝ) := by
          dsimp only
          have hb := Nat.floor_le (div_nonneg ha hh'.le)
          have hb' := Nat.lt_floor_add_one (a / (h : ℝ))
          have hb0 := (le_div_iff₀ hh').mp hb
          have hb1 := (div_lt_iff₀ hh').mp hb'
          refine ⟨?_, by simpa only [hU] using hb0, ?_⟩
          · have hcast : (⌊a / (h : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) := by
              apply (mul_le_mul_iff_left₀ hh').mp
              exact hb0.trans (ha1.trans hnh.ge)
            exact_mod_cast hcast
          · rw [hU]
            linarith
        obtain ⟨hin, hsi, his⟩ := hfloor s hs hs1
        obtain ⟨hln, htl, hlt⟩ := hfloor t ht0 ht
        let a : Fin (n+1) := ⟨i, by omega⟩
        let b : Fin (n+1) := ⟨l, by omega⟩
        have hgoodC (a : Fin (n+1)) : w ∉ C a := fun hmem =>
          hw (Or.inl (Set.mem_iUnion.mpr ⟨a, hmem⟩))
        have hgoodG (a : Fin (n+1)) (k : Fin (3*m)) : w ∉ G a k := fun hmem =>
          hw (Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨k, hmem⟩⟩))
        have hdS : |B s.toNNReal w - B (U i) w| ≤ x := by
          apply hCg a w (hgoodC a) hwcont s.toNNReal
          constructor
          · exact_mod_cast (show (U i : ℝ) ≤ (s.toNNReal : ℝ) by rwa [Real.coe_toNNReal _ hs])
          · exact_mod_cast (show (s.toNNReal : ℝ) ≤ ((U i + h : ℝ≥0) : ℝ) by
              rw [Real.coe_toNNReal _ hs, NNReal.coe_add]; exact his.le)
        have hdT : |B t.toNNReal w - B (U l) w| ≤ x := by
          apply hCg b w (hgoodC b) hwcont t.toNNReal
          constructor
          · exact_mod_cast (show (U l : ℝ) ≤ (t.toNNReal : ℝ) by rwa [Real.coe_toNNReal _ ht0])
          · exact_mod_cast (show (t.toNNReal : ℝ) ≤ ((U l + h : ℝ≥0) : ℝ) by
              rw [Real.coe_toNNReal _ ht0, NNReal.coe_add]; exact hlt.le)
        have hmge : 3 ≤ m := by
          dsimp [m, M]
          have hj' : 3 ≤ j + 1 := by omega
          calc
            3 ≤ j + 1 := hj'
            _ ≤ (j + 1)^4 := Nat.le_self_pow (by decide) _
        have hhR : (h : ℝ) < R := by
          rw [hR']
          have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmge
          nlinarith
        have hili : i < l := by
          by_contra! hil
          have hcast : (l : ℝ) ≤ (i : ℝ) := by exact_mod_cast hil
          rw [hU] at hlt hsi
          have hmul := mul_le_mul_of_nonneg_right hcast hh'.le
          linarith
        have hR2 : q^j = 2 * R := by
          rw [show R = q^(j+1) from rfl, pow_succ]
          dsimp [q]
          ring
        have hlen : ((U l : ℝ) - (U i : ℝ)) < 3 * R := by
          rw [hR2] at hhi
          linarith
        have huil : (U l : ℝ) - (U i : ℝ) = ((l - i : ℕ) : ℝ) * (h : ℝ) := by
          have hnat : (l - i) + i = l := Nat.sub_add_cancel hili.le
          have hcast : ((l - i : ℕ) : ℝ) + (i : ℝ) = (l : ℝ) := by exact_mod_cast hnat
          rw [hU, hU]
          rw [← hcast, add_mul]
          ring
        have hlen' : l - i < 3*m := by
          rw [huil, hR'] at hlen
          have hlenR : ((l - i : ℕ) : ℝ) < ((3*m : ℕ) : ℝ) := by
            apply (mul_lt_mul_iff_left₀ hh').mp
            push_cast
            linarith
          exact_mod_cast hlenR
        let k : Fin (3*m) := ⟨l - i - 1, by omega⟩
        have hk : k.val + 1 + i = l := by dsimp [k]; omega
        have hu : U i + L k = U l := by
          rw [show U l = U (k.val + 1 + i) from congrArg U hk.symm]
          change (i : ℝ≥0) * h + ((k.val + 1 : ℕ) : ℝ≥0) * h =
            ((k.val + 1 + i : ℕ) : ℝ≥0) * h
          push_cast
          ring
        have hlenL : (L k : ℝ) = (U l : ℝ) - (U i : ℝ) := by
          have huc := congrArg (fun y : ℝ≥0 => (y : ℝ)) hu
          simp only [NNReal.coe_add] at huc
          linarith
        have hdG : |B (U l) w - B (U i) w| ≤ Real.sqrt (L k : ℝ) * (p+1/2) := by
          have hu' : U i ≤ U l := by
            change (i : ℝ≥0) * h ≤ (l : ℝ≥0) * h
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hili.le) (by positivity)
          exact hGg a k w (hgoodG a k) hwcont (U l) ⟨hu', hu.ge⟩
        let r := t - s
        have hr : 0 < r := sub_pos.mpr hst
        have hlo' : R ≤ r := hlo
        have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
        have hhr : (h : ℝ) ≤ r / (m : ℝ) := by
          apply (le_div_iff₀ hm').2
          rwa [mul_comm, ← hR']
        have hlenLe : (L k : ℝ) ≤ r + (h : ℝ) := by
          rw [hlenL]
          change (U i : ℝ) ≤ s at hsi
          change t < (U l : ℝ) + (h : ℝ) at hlt
          change s < (U i : ℝ) + (h : ℝ) at his
          change (U l : ℝ) ≤ t at htl
          dsimp only [r]
          linarith only [his, htl]
        have hfac : 0 ≤ 1 + 1 / (m : ℝ) := by positivity
        have hsqrtL : Real.sqrt (L k : ℝ) ≤ Real.sqrt r * (1 + 1 / (m : ℝ)) := by
          apply (Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) hfac)).2
          rw [mul_pow, Real.sq_sqrt hr.le]
          calc
            _ ≤ r + (h : ℝ) := hlenLe
            _ ≤ r * (1 + 1 / (m : ℝ)) := by linarith only [hhr, show r * (1 + 1 / (m : ℝ)) = r + r / (m : ℝ) by ring]
            _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ hr.le
              nlinarith only [show 0 ≤ 1 / (m : ℝ) by positivity, sq_nonneg (1 / (m : ℝ))]
        have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlog1 : Real.log 2 ≤ 1 := by
          have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          norm_num at hlog
          exact hlog
        have hj0 : 0 ≤ (j : ℝ) := by positivity
        have hpLe : p ≤ 2 * ((j : ℝ) + 1) := by
          apply (Real.sqrt_le_left (by positivity)).2
          have hprod := mul_le_mul_of_nonneg_left hlog1 hj0
          change 2 * (1 + (j : ℝ) * Real.log 2) ≤ _
          nlinarith only [hprod, sq_nonneg (j : ℝ), hj0]
        have hj3 : (3 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (show 3 ≤ j + 1 by omega)
        have hcastM : (m : ℝ) = ((j : ℝ) + 1)^4 := by dsimp [m, M]; push_cast; rfl
        have hmp : p + 1/2 ≤ (m : ℝ) / 4 := by
          rw [hcastM]
          let z : ℝ := (j : ℝ) + 1
          change p + 1/2 ≤ z^4 / 4
          have hz : 3 ≤ z := hj3
          have hz2 : 3*z ≤ z^2 := by nlinarith only [mul_nonneg (show 0 ≤ z by linarith only [hz]) (show 0 ≤ z - 3 by linarith only [hz])]
          have hz9 : 9 ≤ z^2 := by linarith only [hz2, hz]
          have hz4 : 9*z^2 ≤ z^4 := by nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz9)]
          have hpz : p ≤ 2*z := hpLe
          linarith only [hpz, hz4, hz2, hz]
        have hε : (1 + 1 / (m : ℝ)) * (p + 1/2) ≤ p + 3/4 := by
          have hdiv : (p + 1/2) / (m : ℝ) ≤ 1/4 := by
            apply (div_le_iff₀ hm').2
            linarith only [hmp]
          linarith only [hdiv, show (1 + 1 / (m : ℝ)) * (p + 1/2) =
            p + 1/2 + (p + 1/2) / (m : ℝ) by ring]
        have hinc : |B t.toNNReal w - B s.toNNReal w| ≤
            Real.sqrt (L k : ℝ) * (p+1/2) + x + x := by
          let T := B t.toNNReal w
          let S := B s.toNNReal w
          let T' := B (U l) w
          let S' := B (U i) w
          have heS : |S' - S| ≤ x := by rw [abs_sub_comm]; exact hdS
          change |T - S| ≤ _
          rw [show T - S = (T' - S') + (T - T') + (S' - S) by ring]
          exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hdG hdT)) heS)
        have hinc' : |B t.toNNReal w - B s.toNNReal w| ≤ Real.sqrt r * (p+1) := by
          have hsx : x ≤ Real.sqrt r / 8 := by
            exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hlo') (by norm_num)
          have hg0 : 0 ≤ p + 1/2 := by linarith only [hp]
          have hg1 := mul_le_mul_of_nonneg_right hsqrtL hg0
          have hg2 := mul_le_mul_of_nonneg_left hε (Real.sqrt_nonneg r)
          rw [← mul_assoc] at hg2
          linarith only [hinc, hsx, hg1, hg2]
        have hpen : p ≤ Real.sqrt (2 * Real.log (Real.exp 1 / r)) := by
          have hqpow : 0 < q^j := pow_pos hq _
          have hlogq : Real.log q = -Real.log 2 := by
            dsimp [q]
            rw [one_div, Real.log_inv]
          have hple : Real.log (Real.exp 1 / (q^j)) ≤ Real.log (Real.exp 1 / r) := by
            have h₁ : Real.exp 1 / q^j ∈ Set.Ioi (0 : ℝ) := div_pos (Real.exp_pos _) hqpow
            have h₂ : Real.exp 1 / r ∈ Set.Ioi (0 : ℝ) := div_pos (Real.exp_pos _) hr
            exact Real.strictMonoOn_log.monotoneOn h₁ h₂
              (div_le_div_of_nonneg_left (Real.exp_pos _).le hr hhi)
          rw [Real.log_div (Real.exp_pos _).ne' hqpow.ne', Real.log_exp, Real.log_pow, hlogq] at hple
          apply Real.sqrt_le_sqrt
          change 2 * (1 + (j : ℝ) * Real.log 2) ≤ _
          linarith only [hple]
        have hstd := (div_le_iff₀ (show 0 < Real.sqrt r by positivity)).2
          (show |B t.toNNReal w - B s.toNNReal w| ≤ (p+1) * Real.sqrt r by
            rwa [mul_comm])
        change |B t.toNNReal w - B s.toNNReal w| / Real.sqrt r -
          Real.sqrt (2 * Real.log (Real.exp 1 / r)) ≤ 1
        linarith only [hstd, hpen]
    obtain ⟨J, hJ⟩ := eventually_atTop.mp hscale
    choose E hEm hEg using fun n : ℕ => hJ (n + J) (by omega)
    have hfin : (∑' n : ℕ, (Q : Measure Omega) (E n)) ≠ ⊤ := by
      let f : ℕ → ℝ := fun n => ((n : ℝ) ^ 2)⁻¹
      have hf : Summable f := Real.summable_nat_pow_inv.mpr (by decide)
      have hf' : Summable (fun n : ℕ => f (n + (J + 1))) :=
        (summable_nat_add_iff (J + 1)).mpr hf
      refine ((ENNReal.tsum_le_tsum (g := fun n : ℕ => ENNReal.ofReal (f (n + (J + 1)))) ?_).trans_lt hf'.tsum_ofReal_lt_top).ne
      intro n
      simpa only [f, Nat.add_assoc] using hEm n
    filter_upwards [hB.continuous_ae, ae_eventually_notMem hfin] with w hw hgood
    obtain ⟨K, hK⟩ := eventually_atTop.mp hgood
    refine ⟨q ^ (K + J), pow_pos hq _, ?_⟩
    intro s t hs hst ht hr
    have he : ∃ n : ℕ, q ^ ((K + n) + J + 1) ≤ t - s := by
      have hlim : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const (sub_pos.mpr hst))
      exact ⟨N, (hN _ (by omega)).le⟩
    let n := Nat.find he
    have hlo : q ^ (K + n + J + 1) ≤ t - s := Nat.find_spec he
    have hhi : t - s ≤ q ^ (K + n + J) := by
      by_cases hn : n = 0
      · simpa only [hn, Nat.add_zero] using hr
      · have hm : n - 1 < Nat.find he := by change n - 1 < n; omega
        have hn' : ¬ q ^ (K + (n - 1) + J + 1) ≤ t - s := Nat.find_min he hm
        have hi : K + (n - 1) + J + 1 = K + n + J := by omega
        rw [hi] at hn'
        exact (lt_of_not_ge hn').le
    exact hEg (K + n) w (hK _ (by omega)) hw s t hs hst ht hlo hhi
  filter_upwards [hB.continuous_ae, hsmall] with w hw hc
  obtain ⟨δ, hδ, hshort⟩ := hc
  have hcont : Continuous (fun a : ℝ => B a.toNNReal w) :=
    hw.comp continuous_real_toNNReal
  have hcompact : IsCompact (Set.Icc (0 : ℝ) 1) := by
    exact isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hcont.continuousOn
  refine lt_of_le_of_lt (sSup_le ?_) (EReal.coe_lt_top (max 1 ((M + M) / Real.sqrt δ)))
  rintro z ⟨s, t, hs, hst, ht, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  by_cases hr : t - s ≤ δ
  · exact (hshort s t hs hst ht hr).trans (le_max_left _ _)
  · have hMs : |B s.toNNReal w| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM s ⟨hs, hst.le.trans ht⟩
    have hMt : |B t.toNNReal w| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM t ⟨hs.trans hst.le, ht⟩
    have habs : |B t.toNNReal w - B s.toNNReal w| ≤ M + M :=
      (abs_sub _ _).trans (add_le_add hMt hMs)
    have hden : Real.sqrt δ ≤ Real.sqrt (t - s) := Real.sqrt_le_sqrt (le_of_not_ge hr)
    have hpos : 0 < Real.sqrt δ := by positivity
    have hsum : 0 ≤ M + M := (abs_nonneg _).trans habs
    calc
      _ ≤ |B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) :=
        sub_le_self _ (Real.sqrt_nonneg _)
      _ ≤ (M + M) / Real.sqrt (t - s) := div_le_div_of_nonneg_right habs (Real.sqrt_nonneg _)
      _ ≤ (M + M) / Real.sqrt δ := by gcongr
      _ ≤ _ := le_max_right _ _
  /- @proof-region region.target-node.session.24f92de4f32f382c end -/

end Statlib.Imported

