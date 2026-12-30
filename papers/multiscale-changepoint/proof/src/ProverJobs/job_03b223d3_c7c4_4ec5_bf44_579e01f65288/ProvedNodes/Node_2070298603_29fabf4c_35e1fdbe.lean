import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_2528058264_bac4da66_8956cae9
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_3784879145_64bbc60d_b594291b

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288
open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Statlib.Imported
universe u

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
theorem short_scale_band_bound_29fabf4c : ∀ (b : ℕ) (hb : 0 < b) (a C : ℝ) (ha : 0 < a) (hC : 0 < C)
    (eps : ℝ) (hEps : 0 < eps),
    ∃ (J : ℕ) (q : ℕ → ℝ≥0),
      Summable (fun j : ℕ => (q (J + j) : ℝ)) ∧
      ∀ (r : ℕ → ℝ),
        (∀ n : ℕ, 0 < n → 0 < r n) →
        Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (3 : ℕ) / r n) atTop (𝓝 0) →
        ∃ N : ℕ, 0 < N ∧
          ∀ {Omega : Type u} [MeasurableSpace Omega] (P : ProbabilityMeasure Omega)
            (X : (n : ℕ) → Fin n → Omega → ℝ) (block : (n : ℕ) → Fin n → Fin b),
            (∀ n : ℕ, Monotone (block n)) →
            (∀ (n : ℕ) (i : Fin n), Measurable (X n i)) →
            (∀ n : ℕ, 0 < n → iIndepFun (X n) (P : Measure Omega)) →
            (∀ (n : ℕ) (i k : Fin n), block n i = block n k →
              Measure.map (X n i) (P : Measure Omega) =
                Measure.map (X n k) (P : Measure Omega)) →
            (∀ (n : ℕ) (i : Fin n),
              (∫ w : Omega, X n i w ∂(P : Measure Omega)) = 0 ∧
              variance (X n i) (P : Measure Omega) = 1) →
            (∀ (n : ℕ) (i : Fin n) (t : ℝ), |t| ≤ a →
              Integrable (fun w : Omega => Real.exp (t * X n i w)) (P : Measure Omega) ∧
              |cgf (X n i) (P : Measure Omega) t - t ^ (2 : ℕ) / 2| ≤
                C * |t| ^ (3 : ℕ)) →
            let exceedance (n : ℕ) (inRange : ℝ → Prop) : Set Omega :=
              {w | ∃ i k : Fin n, i ≤ k ∧ block n i = block n k ∧
                let len : ℝ := ((k.val - i.val + 1 : ℕ) : ℝ)
                r n ≤ len ∧ inRange len ∧
                eps < |(Finset.Icc i k).sum (fun l : Fin n => X n l w)| / Real.sqrt len -
                  Real.sqrt (2 * Real.log (Real.exp 1 / (len / (n : ℝ))))}
            (∀ (n j : ℕ), N ≤ n → J ≤ j →
              (P : Measure Omega).real (exceedance n (fun len : ℝ =>
                (n : ℝ) / (2 : ℝ) ^ (j + 1) ≤ len ∧
                len ≤ (n : ℝ) / (2 : ℝ) ^ j)) ≤ (q j : ℝ)) ∧
            Tendsto (fun delta : ℝ =>
              limsup (fun n : ℕ => (P : Measure Omega).real
                (exceedance n (fun len : ℝ => len ≤ delta * (n : ℝ)))) atTop)
              (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (𝓝 0) := by
  /- @proof-region region.target-node.session.8e3c90c066ba0e14 begin -/
  intro b hb a C ha hC eps hEps
  have hband : ∃ (J : ℕ) (q : ℕ → ℝ≥0),
      Summable (fun j : ℕ => (q (J + j) : ℝ)) ∧
      ∀ (r : ℕ → ℝ), (∀ n : ℕ, 0 < n → 0 < r n) →
        Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (3 : ℕ) / r n) atTop (𝓝 0) →
        ∃ N : ℕ, 0 < N ∧
          ∀ {Omega : Type u} [MeasurableSpace Omega] (P : ProbabilityMeasure Omega)
            (X : (n : ℕ) → Fin n → Omega → ℝ),
            (∀ (n : ℕ) (i : Fin n), Measurable (X n i)) →
            (∀ n : ℕ, 0 < n → iIndepFun (X n) (P : Measure Omega)) →
            (∀ (n : ℕ) (i : Fin n), (∫ w : Omega, X n i w ∂(P : Measure Omega)) = 0) →
            (∀ (n : ℕ) (i : Fin n) (t : ℝ), |t| ≤ a →
              Integrable (fun w : Omega => Real.exp (t * X n i w)) (P : Measure Omega) ∧
              |cgf (X n i) (P : Measure Omega) t - t ^ (2 : ℕ) / 2| ≤ C * |t| ^ (3 : ℕ)) →
            ∀ (n j : ℕ), N ≤ n → J ≤ j →
              (P : Measure Omega).real {w | ∃ i k : Fin n, i ≤ k ∧
                let len : ℝ := ((k.val - i.val + 1 : ℕ) : ℝ)
                r n ≤ len ∧ ((n : ℝ) / (2 : ℝ) ^ (j + 1) ≤ len ∧
                  len ≤ (n : ℝ) / (2 : ℝ) ^ j) ∧
                eps < |(Finset.Icc i k).sum (fun l : Fin n => X n l w)| / Real.sqrt len -
                  Real.sqrt (2 * Real.log (Real.exp 1 / (len / (n : ℝ))))} ≤ (q j : ℝ) := by
    let z : ℕ → ℝ := fun j => (j : ℝ) + 1
    let p : ℕ → ℝ := fun j => Real.sqrt (2 * (1 + (j : ℝ) * Real.log 2))
    let x : ℕ → ℝ := fun j => p j + eps / 2
    let D : ℝ := 1 / 2 + C * a
    let A₀ : ℝ := 16 / eps
    let Q : ℕ → ℝ := fun j => 80 * (z j) ^ 4 * Real.exp (-(eps / 2) * p j) +
      12 * Real.exp (D * A₀ ^ 2) * (z j) ^ 2 * Real.exp (-z j)
    have hz (j : ℕ) : 1 ≤ z j := by dsimp [z]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hp (j : ℕ) : 0 ≤ p j := Real.sqrt_nonneg _
    have hx (j : ℕ) : 0 < x j := by dsimp [x]; linarith [hp j]
    have hD : 0 < D := by dsimp [D]; positivity
    have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
    have hQ (j : ℕ) : 0 ≤ Q j := by dsimp [Q]; positivity
    let q : ℕ → ℝ≥0 := fun j => ⟨Q j, hQ j⟩
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hs_z (j : ℕ) : 1 ≤ Real.sqrt (z j) := by
      simpa using Real.sqrt_le_sqrt (hz j)
    have hp_sq (j : ℕ) : (p j)^2 = 2 * (1 + (j : ℝ) * Real.log 2) := by
      apply Real.sq_sqrt
      positivity
    let M₀ : ℝ := 2 + eps / 2
    have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
    have hxup (j : ℕ) : x j ≤ M₀ * Real.sqrt (z j) := by
      have hlo : Real.sqrt (z j) ^ 2 = z j := Real.sq_sqrt (by positivity)
      have hps : p j ≤ 2 * Real.sqrt (z j) := by
        apply (Real.sqrt_le_iff).2
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, hlo]
        have hmul := mul_le_mul_of_nonneg_left hlog2' (Nat.cast_nonneg (α := ℝ) j)
        dsimp [z]
        nlinarith
      have hm := mul_le_mul_of_nonneg_left (hs_z j) (by positivity : 0 ≤ eps / 2)
      dsimp [x, M₀]
      nlinarith
    have hJ : ∃ J : ℕ, 1 ≤ J ∧ ∀ j ≥ J, x j / (z j)^2 ≤ eps / 4 := by
      obtain ⟨J₀, hJ₀⟩ := exists_nat_ge (4 * M₀ / eps)
      refine ⟨max 1 J₀, le_max_left _ _, ?_⟩
      intro j hj
      have hj₀ : (J₀ : ℝ) ≤ j := by exact_mod_cast (le_max_right 1 J₀).trans hj
      have hzbig : 4 * M₀ ≤ z j * eps := by
        apply (div_le_iff₀ hEps).mp
        dsimp [z]
        linarith
      have hsz : Real.sqrt (z j) ≤ z j := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        nlinarith [mul_nonneg (sub_nonneg.mpr (hz j)) (show 0 ≤ z j by positivity)]
      apply (div_le_iff₀ (by positivity : 0 < (z j)^2)).2
      calc
        x j ≤ M₀ * Real.sqrt (z j) := hxup j
        _ ≤ M₀ * z j := mul_le_mul_of_nonneg_left hsz hM₀.le
        _ ≤ eps / 4 * (z j)^2 := by
          have hm := mul_le_mul_of_nonneg_right hzbig (show 0 ≤ z j by positivity)
          nlinarith
    obtain ⟨J, hJ, hdist⟩ := hJ
    refine ⟨J, q, ?_, ?_⟩
    · change Summable (fun j => Q (J + j))
      have hbase : Summable (fun j : ℕ => 1 / (z j)^2) := by
        have hs : Summable (fun j : ℕ => (j : ℝ) ^ (-(2 : ℝ))) :=
          Real.summable_nat_rpow.2 (by norm_num)
        have hshift := (summable_nat_add_iff 1).2 hs
        convert hshift using 1
        ext j
        change 1 / (z j)^2 = ((j + 1 : ℕ) : ℝ) ^ (-((2 : ℕ) : ℝ))
        rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
      let d : ℝ := eps / 2 * Real.sqrt (Real.log 2)
      have hd : 0 < d := by dsimp [d]; positivity
      have hmin (j : ℕ) : d * Real.sqrt (z j) ≤ eps / 2 * p j := by
        have hh : Real.log 2 * z j ≤ 2 * (1 + (j : ℝ) * Real.log 2) := by
          dsimp [z]
          nlinarith only [hlog2', mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hlog2.le]
        have hs := Real.sqrt_le_sqrt hh
        rw [Real.sqrt_mul hlog2.le] at hs
        dsimp [d, p]
        linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ eps / 2 by positivity)]
      have hexp (v : ℝ) (hv : 0 < v) (k : ℕ) : Real.exp (-v) ≤ (k.factorial : ℝ) / v^k := by
        have hf : 0 < (k.factorial : ℝ) := by positivity
        have hvk : 0 < v^k := by positivity
        have hb := (div_le_iff₀ hf).1 (Real.pow_div_factorial_le_exp v hv.le k)
        rw [Real.exp_neg]
        apply (le_div_iff₀ hvk).2
        rw [← div_eq_inv_mul]
        apply (div_le_iff₀ (Real.exp_pos v)).2
        simpa only [mul_comm] using hb
      let L₁ : ℝ := 80 * ((12 : ℕ).factorial : ℝ) / d^12
      let L₂ : ℝ := 12 * Real.exp (D * A₀^2) * ((4 : ℕ).factorial : ℝ)
      have hdom (j : ℕ) : Q j ≤ (L₁ + L₂) * (1 / (z j)^2) := by
        have he₁ := (Real.exp_le_exp.mpr (neg_le_neg (hmin j))).trans
          (hexp (d * Real.sqrt (z j)) (by positivity) 12)
        rw [show -(eps / 2 * p j) = -(eps / 2) * p j by ring] at he₁
        have he₂ := hexp (z j) (by positivity) 4
        have hsq : Real.sqrt (z j)^2 = z j := Real.sq_sqrt (by positivity)
        have hpow : (d * Real.sqrt (z j))^12 = d^12 * (z j)^6 := by
          rw [mul_pow]
          congr 1
          calc
            Real.sqrt (z j)^12 = (Real.sqrt (z j)^2)^6 := by ring
            _ = _ := by rw [hsq]
        rw [hpow] at he₁
        change 80 * z j ^ 4 * Real.exp (-(eps / 2) * p j) +
          12 * Real.exp (D * A₀^2) * z j^2 * Real.exp (-z j) ≤ _
        calc
          _ ≤ 80 * z j ^ 4 * (((12 : ℕ).factorial : ℝ) / (d^12 * (z j)^6)) +
              12 * Real.exp (D * A₀^2) * z j^2 * (((4 : ℕ).factorial : ℝ) / (z j)^4) :=
            add_le_add (mul_le_mul_of_nonneg_left he₁ (by positivity))
              (mul_le_mul_of_nonneg_left he₂ (by positivity))
          _ = (L₁ + L₂) * (1 / (z j)^2) := by
            change _ = (80 * ((12 : ℕ).factorial : ℝ) / d^12 +
              12 * Real.exp (D * A₀^2) * ((4 : ℕ).factorial : ℝ)) * (1 / (z j)^2)
            field_simp [ne_of_gt hd, ne_of_gt (show 0 < z j by positivity)] <;> ring
      have hs : Summable Q := Summable.of_nonneg_of_le hQ hdom (hbase.mul_left (L₁ + L₂))
      simpa only [Nat.add_comm] using (summable_nat_add_iff J).2 hs
    intro r hr hrate
    have hNdata : ∃ N : ℕ, 0 < N ∧ ∀ (n j : ℕ), N ≤ n →
        r n ≤ (n : ℝ) / (2 : ℝ)^j →
        let R := (n : ℝ) / (2 : ℝ)^(j+1)
        1 ≤ r n ∧ A₀ * z j / Real.sqrt R ≤ a ∧
          (∀ m : ℝ, R / 2 ≤ m → x j / Real.sqrt m ≤ a ∧
            C * (x j)^3 / Real.sqrt m ≤ 1) := by
      let K : ℝ := 1 + 1 / Real.log 2
      have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < 1 / Real.log 2 by positivity]
      let M : ℝ := M₀ * K
      have hM : 0 < M := mul_pos hM₀ (by linarith)
      let H : ℝ := 1 + 2*M/a + 2*C*M^3 + 2*A₀*K/a
      have haM : 2*M/a ≤ H := by
        dsimp [H]; linarith [show 0 ≤ 2*C*M^3 by positivity, show 0 ≤ 2*A₀*K/a by positivity]
      have hCM : 2*C*M^3 ≤ H := by
        dsimp [H]; linarith [show 0 ≤ 2*M/a by positivity, show 0 ≤ 2*A₀*K/a by positivity]
      have haA : 2*A₀*K/a ≤ H := by
        dsimp [H]; linarith [show 0 ≤ 2*M/a by positivity, show 0 ≤ 2*C*M^3 by positivity]
      have hH : 1 ≤ H := by
        dsimp [H]; linarith [show 0 ≤ 2*M/a by positivity, show 0 ≤ 2*C*M^3 by positivity,
          show 0 ≤ 2*A₀*K/a by positivity]
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp 1)
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp hrate).2 (1/H^2) (by positivity))
      refine ⟨max 1 (max N₀ N₁), by omega, ?_⟩
      intro n j hn hcut
      dsimp only
      let L : ℝ := Real.log (n : ℝ)
      have hn_exp : Real.exp 1 ≤ (n : ℝ) := hN₀.trans (by exact_mod_cast (show N₀ ≤ n by omega))
      have hn_pos : 0 < n := by omega
      have hn_real : (0 : ℝ) < n := by positivity
      have hL : 1 ≤ L := by simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hn_exp
      have hLpos : 0 < L := by linarith
      have hrate' : L^3 / r n < 1/H^2 := hN₁ n (by omega)
      have hrate'' : H^2 * L^3 ≤ r n := by
        have ht := (lt_div_iff₀ (by positivity : 0 < H^2)).mp hrate'
        have he : L^3 / r n * H^2 = (H^2 * L^3) / r n := by ring
        rw [he] at ht
        simpa only [one_mul] using ((div_lt_iff₀ (hr n hn_pos)).mp ht).le
      have hsL : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
      have hsLsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
      have hr1 : 1 ≤ r n := by
        have hH2 : 1 ≤ H^2 := one_le_pow₀ hH
        have hL3 : 1 ≤ L^3 := one_le_pow₀ hL
        have hm := mul_le_mul hH2 hL3 (by norm_num : (0:ℝ) ≤ 1) (by positivity)
        simpa using hm.trans hrate''
      have hjpow : (2 : ℝ)^j ≤ (n : ℝ) := by
        have hm := (le_div_iff₀ (by positivity : (0:ℝ) < 2^j)).mp hcut
        have hh : (2 : ℝ)^j ≤ r n * (2 : ℝ)^j := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 (by positivity : (0:ℝ) ≤ 2^j)
        exact hh.trans hm
      have hjlog : (j : ℝ)*Real.log 2 ≤ L := by
        simpa [Real.log_pow, L] using Real.log_le_log (by positivity : (0:ℝ) < 2^j) hjpow
      have hzL : z j ≤ K * L := by
        have hm := (le_div_iff₀ hlog2).2 hjlog
        dsimp [z, K]
        linarith [show L / Real.log 2 = (1 / Real.log 2) * L by ring]
      have hxL : x j ≤ M * Real.sqrt L := by
        have hsq : K * L ≤ (K * Real.sqrt L)^2 := by
          rw [mul_pow, hsLsq]
          have hk2 : K ≤ K^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hK) (show 0 ≤ K by linarith)]
          exact mul_le_mul_of_nonneg_right hk2 hLpos.le
        have hs := (Real.sqrt_le_iff).2 ⟨by positivity, hzL.trans hsq⟩
        calc
          x j ≤ M₀ * Real.sqrt (z j) := hxup j
          _ ≤ M₀ * (K * Real.sqrt L) := mul_le_mul_of_nonneg_left hs hM₀.le
          _ = _ := by dsimp [M]; ring
      let R : ℝ := (n : ℝ) / (2 : ℝ)^(j+1)
      have hR : 0 < R := by dsimp [R]; positivity
      have hcutR : r n ≤ 2*R := by
        have heq : 2*R = (n : ℝ) / (2:ℝ)^j := by dsimp [R]; rw [pow_succ]; ring
        rwa [heq]
      have hsqrt (m : ℝ) (hm : R/2 ≤ m) : H*L*Real.sqrt L ≤ 2*Real.sqrt m := by
        have hmpos : 0 < m := by linarith
        have hmsq : (2 * Real.sqrt m)^2 = 4*m := by rw [mul_pow, Real.sq_sqrt hmpos.le]; ring
        have hh : (H*L*Real.sqrt L)^2 ≤ (2*Real.sqrt m)^2 := by
          rw [mul_pow, mul_pow, hsLsq, hmsq]
          calc
            H^2 * L^2 * L = H^2 * L^3 := by ring
            _ ≤ r n := hrate''
            _ ≤ 4*m := by linarith
        by_contra! hcontra
        have hpw : (2 * Real.sqrt m)^2 < (H*L*Real.sqrt L)^2 := by gcongr
        exact (not_lt_of_ge hh) hpw
      have htilt (m : ℝ) (hm : R/2 ≤ m) : x j / Real.sqrt m ≤ a ∧
          C * (x j)^3 / Real.sqrt m ≤ 1 := by
        have hms : 0 < Real.sqrt m := Real.sqrt_pos.2 (by linarith)
        have hb := hsqrt m hm
        have hH' : 2*M ≤ a*H := by have hh := (div_le_iff₀ ha).mp haM; linarith
        have h1 : M*Real.sqrt L ≤ a*Real.sqrt m := by
          have hH'' : 2*M ≤ a*H*L := by
            calc
              2*M ≤ a*H := hH'
              _ ≤ (a*H)*L := by simpa using mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ a*H)
          have hmul := mul_le_mul_of_nonneg_right hH'' (Real.sqrt_nonneg L)
          have hmul' := mul_le_mul_of_nonneg_left hb ha.le
          linarith
        have h2 : C*(x j)^3 ≤ Real.sqrt m := by
          have hxc : (x j)^3 ≤ (M*Real.sqrt L)^3 := by gcongr
          have hpw : (M*Real.sqrt L)^3 = M^3*L*Real.sqrt L := by
            rw [mul_pow, pow_succ (Real.sqrt L), hsLsq]; ring
          have hh := mul_le_mul_of_nonneg_right hCM (by positivity : 0 ≤ L*Real.sqrt L)
          have hc := mul_le_mul_of_nonneg_left hxc hC.le
          rw [hpw] at hc
          linarith
        exact ⟨(div_le_iff₀ hms).2 (hxL.trans (by linarith only [h1])),
          (div_le_iff₀ hms).2 (by simpa using h2)⟩
      refine ⟨hr1, ?_, htilt⟩
      apply (div_le_iff₀ (Real.sqrt_pos.2 hR)).2
      have hA' : 2*A₀*K ≤ a*H := by have hh := (div_le_iff₀ ha).mp haA; linarith
      have hmain : 2*A₀*z j ≤ a*H*L*Real.sqrt L := by
        calc
          2*A₀*z j ≤ 2*A₀*(K*L) := mul_le_mul_of_nonneg_left hzL (by positivity)
          _ ≤ a*H*L := by have hh := mul_le_mul_of_nonneg_right hA' hLpos.le; linarith
          _ ≤ a*H*L*Real.sqrt L := by
            simpa using mul_le_mul_of_nonneg_left hsL (by positivity : 0 ≤ a*H*L)
      have hh := mul_le_mul_of_nonneg_left (hsqrt R (by linarith)) ha.le
      linarith
    obtain ⟨N, hN, hNdata⟩ := hNdata
    refine ⟨N, hN, ?_⟩
    intro Omega _ P X hX hind hmean hcgf n j hn hj
    have hn_pos : 0 < n := hN.trans_le hn
    have hn_real : (0 : ℝ) < n := by exact_mod_cast hn_pos
    let R : ℝ := (n : ℝ) / (2 : ℝ)^(j+1)
    have hR : 0 < R := by dsimp [R]; positivity
    let B : ℝ := (z j)^2
    have hB : 0 < B := by dsimp [B]; positivity
    have hdbl : 2 * R = (n : ℝ) / (2 : ℝ)^j := by dsimp [R]; rw [pow_succ]; ring
    by_cases hcut : r n ≤ (n : ℝ) / (2 : ℝ)^j
    swap
    · calc
        _ ≤ (P : Measure Omega).real ∅ := by
          refine measureReal_mono ?_ (measure_ne_top (P : Measure Omega) ∅)
          rintro w ⟨i, k, hik, hlen, hband, he⟩
          exact (hcut (hlen.trans hband.2)).elim
        _ ≤ _ := by
          have hqj : 0 ≤ (q j : ℝ) := hQ j
          simpa only [measureReal_empty] using hqj
    obtain ⟨hr1, htcell, htint⟩ := hNdata n j hn hcut
    obtain ⟨h, cells, pairs, hh, hmesh, hcardC, hcardA, hcvalid, havalid, hround⟩ :=
      dyadic_integer_band_mesh_bac4da66 n j hn_pos (hJ.trans hj)
    let Z : ℕ → Omega → ℝ := fun i w => if hi : i < n then X n ⟨i, hi⟩ w else 0
    let S : ℕ → Omega → ℝ := fun k w => (Finset.range k).sum (fun i => Z i w)
    have hdiff (s k : ℕ) (w : Omega) : S (s+k) w - S s w =
        (Finset.range k).sum (fun i => Z (s+i) w) := by
      dsimp [S]
      rw [Finset.sum_range_add]
      ring
    have hprefixsum (s m k : ℕ) (hk : k ≤ m) (w : Omega) : S (s+k) w - S s w =
        (Finset.univ.filter (fun i : Fin m => i.val < k)).sum (fun i => Z (s+i.val) w) := by
      rw [hdiff]
      apply Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_range.mp hi).trans_le hk⟩ : Fin m))
      · intro i hi
        simp [Finset.mem_range.mp hi]
      · intro i _ i' _ he
        exact congrArg Fin.val he
      · intro i hi
        have hik : i.val < k := (Finset.mem_filter.mp hi).2
        exact ⟨i.val, Finset.mem_range.mpr hik, Fin.ext rfl⟩
      · intros; rfl
    have hprefix (s m : ℕ) (hsm : s + m ≤ n) (tau : ℝ) (ht : 0 < tau) (hta : tau ≤ a)
        (K : ℝ) (hK : tau^2 / 2 + C * tau^3 ≤ K) (y : ℝ) :
        (P : Measure Omega).real {w | ∃ k : ℕ, k ≤ m ∧ y < |S (s+k) w - S s w|} ≤
          2 * Real.exp (-tau*y + (m : ℝ)*K) := by
      let f : Fin m → Fin n := fun i => ⟨s+i.val, by have := i.isLt; omega⟩
      have hf : Function.Injective f := by
        intro i i' he
        apply Fin.ext
        have := congrArg Fin.val he
        change s + i.val = s + i'.val at this
        omega
      let Y : Fin m → Omega → ℝ := fun i => X n (f i)
      have hZ (i : Fin m) (w : Omega) : Z (s+i.val) w = Y i w := by
        have hi : s+i.val < n := (f i).isLt
        simp [Z, hi, Y, f]
      have hsigma (sig : ℝ) (hs : sig = -1 ∨ sig = 1) : |sig*tau| = tau := by
        rcases hs with rfl | rfl <;> simp [abs_of_pos ht]
      have haux := indep_prefix_abs_chernoff_64bbc60d P m Y (fun i => hX n (f i))
        ((hind n hn_pos).precomp hf) tau K ht (fun i => hmean n (f i))
        (fun i sig hs => (hcgf n (f i) (sig*tau) ((hsigma sig hs).trans_le hta)).1) (by
          intro i sig hs
          change cgf (X n (f i)) (P : Measure Omega) (sig*tau) ≤ K
          have hle := (le_abs_self _).trans (hcgf n (f i) (sig*tau) ((hsigma sig hs).trans_le hta)).2
          rw [hsigma sig hs] at hle
          have heq : (sig*tau)^2 = tau^2 := by rcases hs with rfl | rfl <;> ring
          rw [heq] at hle
          linarith) y
      have hum : (P : Measure Omega) {w | ∃ k : ℕ, k ≤ m ∧ y < |S (s+k) w - S s w|} ≤
          ENNReal.ofReal (2 * Real.exp (-tau*y + (m : ℝ)*K)) := by
        refine (measure_mono ?_).trans haux
        rintro w ⟨k, hk, hcross⟩
        refine ⟨k, hk, ?_⟩
        simpa only [hprefixsum s m k hk w, hZ] using hcross
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hum
      rwa [ENNReal.toReal_ofReal (by positivity)] at hreal
    let y : ℝ := eps * Real.sqrt R / 8
    have hy : 0 < y := by dsimp [y]; positivity
    let EI : ℕ × ℕ → Set Omega := fun st => {w |
      x j * Real.sqrt ((st.2 - st.1 : ℕ) : ℝ) < |S st.2 w - S st.1 w|}
    let EC : ℕ → Set Omega := fun s => {w | 1 < h ∧ ∃ l : ℕ,
      s ≤ l ∧ l ≤ min (s+h) n ∧ y < |S l w - S s w|}
    let UI : ℝ := 2 * Real.exp (-(j : ℝ)*Real.log 2 - (eps / 2)*p j)
    let UC : ℝ := 2 * Real.exp (-2*z j + D*A₀^2)
    have hUI : 0 ≤ UI := by dsimp [UI]; positivity
    have hUC : 0 ≤ UC := by dsimp [UC]; positivity
    have hEI (st : ℕ × ℕ) (hst : st ∈ pairs) : (P : Measure Omega).real (EI st) ≤ UI := by
      obtain ⟨_, _, hstlt, htn, hm⟩ := havalid st hst
      let m : ℕ := st.2 - st.1
      have hsmt : st.1 + m = st.2 := by dsimp [m]; omega
      have hmR : R/2 ≤ (m : ℝ) := hm
      have hmpos : 0 < (m : ℝ) := by linarith only [hR, hmR]
      let u : ℝ := Real.sqrt (m : ℝ)
      have hu : 0 < u := Real.sqrt_pos.2 hmpos
      have hu2 : u^2 = (m : ℝ) := Real.sq_sqrt hmpos.le
      let tau : ℝ := x j / u
      have hTau : 0 < tau := div_pos (hx j) hu
      obtain ⟨hta, hcorr⟩ := htint (m : ℝ) hmR
      let K : ℝ := tau^2/2 + C*tau^3
      have hbound := hprefix st.1 m (hsmt.trans_le htn) tau hTau hta K le_rfl (x j*u)
      refine (measureReal_mono ?_ (measure_ne_top (P : Measure Omega) _)).trans (hbound.trans ?_)
      · intro w hw
        refine ⟨m, le_rfl, ?_⟩
        rw [hsmt]
        exact hw
      have heq : -tau * (x j * u) + (m : ℝ) * K = -(x j)^2/2 + C*(x j)^3/u := by
        change -(x j / u) * (x j * u) + (m : ℝ) * ((x j / u)^2/2 + C*(x j / u)^3) = _
        rw [← hu2]
        field_simp [ne_of_gt hu] <;> ring
      have hx2 : (x j)^2 = (p j)^2 + eps * p j + eps^2/4 := by change (p j + eps/2)^2 = _; ring
      have he : -tau * (x j * u) + (m : ℝ) * K ≤ -(j : ℝ)*Real.log 2 - (eps / 2)*p j := by
        rw [heq, hx2, hp_sq]
        have hc' : C*(x j)^3/u ≤ 1 := hcorr
        linarith only [hc', sq_nonneg eps]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)
    have hEC (s : ℕ) (hs : s ∈ cells) : (P : Measure Omega).real (EC s) ≤ UC := by
      by_cases hbig : 1 < h
      swap
      · have he : EC s = ∅ := by ext w; simp [EC, hbig]
        simpa [he] using hUC
      let t : ℕ := min (s+h) n
      let m : ℕ := t-s
      have hst : s ≤ t := le_min (by omega) (hcvalid s hs)
      have hsum : s+m = t := by dsimp [m]; omega
      have htn : t ≤ n := min_le_right _ _
      have hmh : m ≤ h := by have ht : t ≤ s+h := min_le_left _ _; omega
      let u : ℝ := Real.sqrt R
      have hu : 0 < u := Real.sqrt_pos.2 hR
      have hu2 : u^2 = R := Real.sq_sqrt hR.le
      let tau : ℝ := A₀*z j/u
      have hTau : 0 < tau := by dsimp [tau]; positivity
      have htau : tau ≤ a := htcell
      have hK : tau^2/2 + C*tau^3 ≤ D*tau^2 := by
        have hm := mul_le_mul_of_nonneg_left htau (show 0 ≤ C*tau^2 by positivity)
        change tau^2/2 + C*tau^3 ≤ (1/2 + C*a)*tau^2
        linarith only [show C*tau^3 ≤ C*a*tau^2 by simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hm]
      have hbound := hprefix s m (hsum.trans_le htn) tau hTau htau (D*tau^2) hK y
      refine (measureReal_mono ?_ (measure_ne_top (P : Measure Omega) _)).trans (hbound.trans ?_)
      · rintro w ⟨_, l, hsl, hlt, hl⟩
        have hls : s + (l-s) = l := by omega
        exact ⟨l-s, by omega, by rwa [hls]⟩
      have hmR : (m : ℝ) ≤ R/B := (by exact_mod_cast hmh : (m : ℝ) ≤ h).trans (hmesh hbig)
      have hM : (m : ℝ) * (D*tau^2) ≤ D*A₀^2 := by
        calc
          _ ≤ R/B * (D*tau^2) := mul_le_mul_of_nonneg_right hmR (by positivity)
          _ = _ := by
            change R/(z j)^2 * (D*(A₀*z j/u)^2) = _
            rw [← hu2]
            field_simp [ne_of_gt hu, ne_of_gt (show 0 < z j by positivity)] <;> ring
      have hyTau : tau*y = 2*z j := by
        change (16/eps * z j/u) * (eps*u/8) = _
        field_simp [ne_of_gt hEps, ne_of_gt hu] <;> ring
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      linarith only [hM, hyTau]
    have hIcc (i k : Fin n) (hik : i ≤ k) (w : Omega) :
        (Finset.Icc i k).sum (fun l => X n l w) = S (k.val+1) w - S i.val w := by
      have hik' : i.val ≤ k.val := hik
      let m := k.val - i.val + 1
      have hm : i.val + m = k.val+1 := by dsimp [m]; omega
      rw [← hm, hdiff]
      symm
      let f : (d : ℕ) → d ∈ Finset.range m → Fin n := fun d hd =>
        ⟨i.val+d, by have := Finset.mem_range.mp hd; have := k.isLt; omega⟩
      apply Finset.sum_bij f
      · intro d hd
        have hd' := Finset.mem_range.mp hd
        apply Finset.mem_Icc.mpr
        change i.val ≤ i.val+d ∧ i.val+d ≤ k.val
        omega
      · intro d hd d' hd' he
        have he' := congrArg Fin.val he
        change i.val + d = i.val + d' at he'
        omega
      · intro l hl
        obtain ⟨hi, hk⟩ := Finset.mem_Icc.mp hl
        change i.val ≤ l.val at hi
        change l.val ≤ k.val at hk
        have hd : l.val-i.val ∈ Finset.range m := Finset.mem_range.mpr (by omega)
        refine ⟨l.val-i.val, hd, Fin.ext ?_⟩
        change i.val+(l.val-i.val) = l.val
        omega
      · intro d hd
        have hf := (f d hd).isLt
        change i.val+d < n at hf
        simp [Z, hf, f]
    let U : Set Omega := (⋃ st ∈ pairs, EI st) ∪ (⋃ s ∈ cells, EC s)
    have hsub : {w : Omega | ∃ i k : Fin n, i ≤ k ∧
        let len : ℝ := ((k.val-i.val+1 : ℕ) : ℝ)
        r n ≤ len ∧ ((n : ℝ)/(2 : ℝ)^(j+1) ≤ len ∧ len ≤ (n : ℝ)/(2 : ℝ)^j) ∧
        eps < |(Finset.Icc i k).sum (fun l => X n l w)| / Real.sqrt len -
          Real.sqrt (2 * Real.log (Real.exp 1 / (len / (n : ℝ))))} ⊆ U := by
      intro w hw
      by_contra hnot
      obtain ⟨i, k, hik, hlen, hband, he⟩ := hw
      let L : ℝ := ((k.val-i.val+1 : ℕ) : ℝ)
      have hL : 0 < L := by dsimp [L]; positivity
      have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
      have hRle : R ≤ L := hband.1
      have hLup : L ≤ 2*R := hdbl ▸ hband.2
      have hik' : i.val ≤ k.val := hik
      have hlen' : k.val+1-i.val = k.val-i.val+1 := by omega
      have hk' : k.val+1 ≤ n := by have := k.isLt; omega
      obtain ⟨s, t, hpairs, hsi, hist, htk, hkst, hinflate, hexact⟩ :=
        hround i.val (k.val+1) (by omega) hk' (by rwa [hlen']) (by rwa [hlen'])
      obtain ⟨hsc, htc, hst, htn, hm⟩ := havalid (s,t) hpairs
      have hpair : |S t w - S s w| ≤ x j * Real.sqrt ((t-s : ℕ) : ℝ) := by
        apply le_of_not_gt
        intro hgt
        apply hnot
        exact Or.inl (Set.mem_iUnion.mpr ⟨(s,t), Set.mem_iUnion.mpr ⟨hpairs, hgt⟩⟩)
      have herr (a₁ v : ℕ) (ha₁ : a₁ ∈ cells) (hav : a₁ ≤ v) (hvb : v ≤ min (a₁+h) n)
          (hsmall : h = 1 → a₁ = v) : |S v w - S a₁ w| ≤ y := by
        by_cases hh' : 1 < h
        · apply le_of_not_gt
          intro hgt
          apply hnot
          exact Or.inr (Set.mem_iUnion.mpr ⟨a₁, Set.mem_iUnion.mpr ⟨ha₁, hh', v, hav, hvb, hgt⟩⟩)
        · have heq := hsmall (by omega)
          simpa [heq] using hy.le
      have herror₁ := herr s i.val hsc hsi hist (fun hh' => (hexact hh').1)
      have herror₂ := herr t (k.val+1) htc htk hkst (fun hh' => (hexact hh').2)
      have hfactor : Real.sqrt ((t-s : ℕ) : ℝ) ≤ Real.sqrt L * (1+1/B) := by
        apply Real.sqrt_le_iff.2
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt hL.le]
        apply (show ((t-s : ℕ) : ℝ) ≤ L * (1+1/B) by simpa only [hlen'] using hinflate).trans
        apply mul_le_mul_of_nonneg_left _ hL.le
        have hu : 1 ≤ 1+1/B := by linarith only [show 0 < 1/B by positivity]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+1/B by positivity)]
      have hsum : |S (k.val+1) w - S i.val w| ≤ x j * Real.sqrt ((t-s : ℕ) : ℝ) + 2*y := by
        obtain ⟨hl, hu⟩ := abs_le.mp hpair
        obtain ⟨hl₁, hu₁⟩ := abs_le.mp herror₁
        obtain ⟨hl₂, hu₂⟩ := abs_le.mp herror₂
        exact abs_le.mpr ⟨by linarith only [hl, hu₁, hl₂], by linarith only [hu, hl₁, hu₂]⟩
      have hdist' : x j * (1+1/B) ≤ p j + 3*eps/4 := by
        have hd : x j / B ≤ eps/4 := hdist j hj
        have heq : x j * (1+1/B) = p j + eps/2 + x j / B := by
          change (p j + eps/2) * (1+1/B) = p j + eps/2 + (p j + eps/2) / B
          ring
        rw [heq]
        linarith only [hd]
      have hy' : 2*y ≤ eps/4 * Real.sqrt L := by
        have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRle) hEps.le
        change 2*(eps*Real.sqrt R/8) ≤ _
        linarith only [hmul]
      have hsum' : |S (k.val+1) w - S i.val w| ≤ (p j + eps)*Real.sqrt L := by
        have hm₁ := mul_le_mul_of_nonneg_left hfactor (hx j).le
        have hm₂ := mul_le_mul_of_nonneg_right hdist' hsL.le
        linarith only [hsum, hm₁, hm₂, hy']
      have hpen : p j ≤ Real.sqrt (2 * Real.log (Real.exp 1 / (L / (n : ℝ)))) := by
        have hLup' : L ≤ (n : ℝ)/(2 : ℝ)^j := hband.2
        have hpow : (2 : ℝ)^j ≤ (n : ℝ)/L := by
          apply (le_div_iff₀ hL).2
          rw [mul_comm]
          exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2^j)).mp hLup'
        have hlog : (j : ℝ)*Real.log 2 ≤ Real.log ((n : ℝ)/L) := by
          simpa only [Real.log_pow] using Real.log_le_log (by positivity : (0:ℝ) < 2^j) hpow
        have hlog' : Real.log (Real.exp 1 / (L / (n : ℝ))) = 1 + Real.log ((n : ℝ)/L) := by
          rw [Real.log_div (ne_of_gt (Real.exp_pos 1)) (by positivity), Real.log_exp,
            Real.log_div (ne_of_gt hL) (ne_of_gt hn_real), Real.log_div (ne_of_gt hn_real) (ne_of_gt hL)]
          ring
        apply Real.sqrt_le_sqrt
        rw [hlog']
        linarith only [hlog]
      rw [hIcc i k hik w] at he
      change eps < |S (k.val+1) w - S i.val w| / Real.sqrt L - _ at he
      have hle := (div_le_iff₀ hsL).2 hsum'
      linarith only [he, hpen, hle]
    have hUnionA : (P : Measure Omega).real (⋃ st ∈ pairs, EI st) ≤
        (pairs.card : ℝ) * UI := by
      calc
        _ ≤ ∑ st ∈ pairs, (P : Measure Omega).real (EI st) := measureReal_biUnion_finset_le pairs EI
        _ ≤ ∑ _st ∈ pairs, UI := Finset.sum_le_sum hEI
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hUnionC : (P : Measure Omega).real (⋃ s ∈ cells, EC s) ≤
        (cells.card : ℝ) * UC := by
      calc
        _ ≤ ∑ s ∈ cells, (P : Measure Omega).real (EC s) := measureReal_biUnion_finset_le cells EC
        _ ≤ ∑ _s ∈ cells, UC := Finset.sum_le_sum hEC
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hscale : Real.exp ((j : ℝ)*Real.log 2) = (2 : ℝ)^j := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hA : (pairs.card : ℝ) * UI ≤ 80 * (z j)^4 * Real.exp (-(eps/2)*p j) := by
      calc
        _ ≤ (40 * (2 : ℝ)^j * B^2) * UI := mul_le_mul_of_nonneg_right hcardA hUI
        _ = _ := by
          change (40 * (2 : ℝ)^j * ((z j)^2)^2) *
            (2 * Real.exp (-(j : ℝ)*Real.log 2 - (eps/2)*p j)) = _
          rw [show -(j : ℝ)*Real.log 2 - (eps/2)*p j = -((j : ℝ)*Real.log 2) + (-(eps/2)*p j) by ring,
            Real.exp_add, Real.exp_neg, hscale]
          field_simp [show (2 : ℝ) ^ j ≠ 0 by positivity] <;> ring
    have hC' : (cells.card : ℝ) * UC ≤ 12 * Real.exp (D*A₀^2) * (z j)^2 * Real.exp (-z j) := by
      have hpow : (2 : ℝ)^j ≤ Real.exp (z j) := by
        rw [← hscale]
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_left hlog2' (Nat.cast_nonneg (α := ℝ) j)
        change (j : ℝ)*Real.log 2 ≤ (j : ℝ)+1
        linarith only [hm]
      calc
        _ ≤ (6 * (2 : ℝ)^j * B) * UC := mul_le_mul_of_nonneg_right hcardC hUC
        _ ≤ (6 * Real.exp (z j) * B) * UC := by gcongr
        _ = _ := by
          change (6 * Real.exp (z j) * (z j)^2) * (2 * Real.exp (-2*z j + D*A₀^2)) = _
          rw [show -2*z j + D*A₀^2 = (-z j + -z j) + D*A₀^2 by ring,
            Real.exp_add (-z j + -z j) (D*A₀^2), Real.exp_add (-z j) (-z j), Real.exp_neg (z j)]
          field_simp [ne_of_gt (Real.exp_pos (z j))] <;> ring
    have hU : (P : Measure Omega).real U ≤ Q j := by
      exact (measureReal_union_le _ _).trans (add_le_add (hUnionA.trans hA) (hUnionC.trans hC'))
    exact (measureReal_mono hsub (measure_ne_top (P : Measure Omega) U)).trans hU
  obtain ⟨J, q, hq, hband⟩ := hband
  refine ⟨J, q, hq, ?_⟩
  intro r hr hrate
  obtain ⟨N, hN, hband⟩ := hband r hr hrate
  refine ⟨N, hN, ?_⟩
  intro Omega _ P X block hblock hX hind hlaw hmom hcgf exceedance
  have hdyadic : ∀ n j : ℕ, N ≤ n → J ≤ j →
      (P : Measure Omega).real (exceedance n (fun len : ℝ =>
        (n : ℝ) / (2 : ℝ) ^ (j + 1) ≤ len ∧ len ≤ (n : ℝ) / (2 : ℝ) ^ j)) ≤ (q j : ℝ) := by
    intro n j hn hj
    refine le_trans (measureReal_mono ?_) (hband P X hX hind (fun n i => (hmom n i).1) hcgf n j hn hj)
    rintro w ⟨i, k, hik, _, hlen⟩
    exact ⟨i, k, hik, hlen⟩
  refine ⟨hdyadic, ?_⟩
  have hqall : Summable (fun j : ℕ => (q j : ℝ)) :=
    (summable_nat_add_iff J).mp (by simpa [Nat.add_comm] using hq)
  have htail := tendsto_sum_nat_add (fun j : ℕ => (q j : ℝ))
  have hcover : ∀ n K : ℕ, 0 < n → ∀ delta : ℝ, delta < 1 / (2 : ℝ) ^ K →
      exceedance n (fun len => len ≤ delta * (n : ℝ)) ⊆
        ⋃ k : ℕ, exceedance n (fun len => (n : ℝ) / (2 : ℝ) ^ (k + K + 1) ≤ len ∧
          len ≤ (n : ℝ) / (2 : ℝ) ^ (k + K)) := by
    intro n K hn delta hd w
    rintro ⟨i, l, hil, hbl, hlen, hsmall, he⟩
    let L : ℝ := ((l.val - i.val + 1 : ℕ) : ℝ)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : 0 < L := lt_of_lt_of_le (hr n hn) hlen
    have hLK : L < (n : ℝ) / (2 : ℝ) ^ K := by
      calc
        L ≤ delta * (n : ℝ) := hsmall
        _ < (1 / (2 : ℝ) ^ K) * (n : ℝ) := mul_lt_mul_of_pos_right hd hnR
        _ = _ := by ring
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num) (n := K)
    have hone : 1 ≤ (n : ℝ) / L := by
      apply (le_div_iff₀ hL).2
      rw [one_mul]
      exact hLK.le.trans (div_le_self hnR.le hpow)
    obtain ⟨j, hjlow, hjhigh⟩ := exists_nat_pow_near hone (y := (2 : ℝ)) (by norm_num)
    have hjK : K ≤ j := by
      by_contra! hh
      have hjK' : j + 1 ≤ K := by omega
      have hp : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ K := by gcongr <;> norm_num
      have hh' : (2 : ℝ) ^ K < (n : ℝ) / L := by
        apply (lt_div_iff₀ hL).2
        rw [mul_comm]
        exact (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ K)).mp hLK
      linarith
    refine Set.mem_iUnion.mpr ⟨j - K, ?_⟩
    rw [Nat.sub_add_cancel hjK]
    refine ⟨i, l, hil, hbl, hlen, ⟨?_, ?_⟩, he⟩
    · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (j + 1))).2
      rw [mul_comm]
      exact ((div_lt_iff₀ hL).mp hjhigh).le
    · apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ j)).2
      rw [mul_comm]
      exact (le_div_iff₀ hL).mp hjlow
  have htailbound : ∀ K : ℕ, J ≤ K → ∀ delta : ℝ, delta < 1 / (2 : ℝ) ^ K →
      ∀ n : ℕ, N ≤ n →
        (P : Measure Omega).real (exceedance n (fun len => len ≤ delta * (n : ℝ))) ≤
          ∑' k : ℕ, (q (k + K) : ℝ) := by
    intro K hK delta hd n hn
    let F : ℕ → Set Omega := fun k => exceedance n (fun len =>
      (n : ℝ) / (2 : ℝ) ^ (k + K + 1) ≤ len ∧ len ≤ (n : ℝ) / (2 : ℝ) ^ (k + K))
    have hs : Summable (fun k : ℕ => (q (k + K) : ℝ)) := (summable_nat_add_iff K).2 hqall
    have hnon : ∀ k : ℕ, 0 ≤ (q (k + K) : ℝ) := fun k => by positivity
    have hμ : (P : Measure Omega) (exceedance n (fun len => len ≤ delta * (n : ℝ))) ≤
        ENNReal.ofReal (∑' k : ℕ, (q (k + K) : ℝ)) := by
      calc
        _ ≤ (P : Measure Omega) (⋃ k, F k) := measure_mono (hcover n K (hN.trans_le hn) delta hd)
        _ ≤ ∑' k, (P : Measure Omega) (F k) := measure_iUnion_le F
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (q (k + K) : ℝ) := by
          apply ENNReal.tsum_le_tsum
          intro k
          rw [← ENNReal.ofReal_toReal (measure_ne_top (P : Measure Omega) (F k))]
          exact ENNReal.ofReal_le_ofReal (hdyadic n (k + K) hn (by omega))
        _ = _ := (ENNReal.ofReal_tsum_of_nonneg hnon hs).symm
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
    rwa [ENNReal.toReal_ofReal (tsum_nonneg hnon)] at h
  let f : ℝ → ℕ → ℝ := fun delta n =>
    (P : Measure Omega).real (exceedance n (fun len => len ≤ delta * (n : ℝ)))
  have hbdd (delta : ℝ) : IsBoundedUnder (· ≤ ·) atTop (f delta) :=
    ⟨1, Filter.eventually_map.mpr (Eventually.of_forall (fun n => measureReal_le_one))⟩
  have hbelow (delta : ℝ) : IsBoundedUnder (· ≥ ·) atTop (f delta) :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall (fun n => measureReal_nonneg))⟩
  have hlimnon (delta : ℝ) : 0 ≤ limsup (f delta) atTop := by
    apply le_limsup_of_le (hbdd delta)
    intro B hB
    obtain ⟨n, hn⟩ := hB.exists
    exact measureReal_nonneg.trans hn
  change Tendsto (fun delta => limsup (f delta) atTop) _ _
  refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall (fun delta => hc.trans_le (hlimnon delta)), ?_⟩
  intro c hc
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (tendsto_order.1 htail |>.2 c hc)
  let K := max J K₀
  have hK : J ≤ K := le_max_left _ _
  have hsmall : ∑' k : ℕ, (q (k + K) : ℝ) < c := hK₀ K (le_max_right _ _)
  have hd : Set.Iio (1 / (2 : ℝ) ^ K) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hd] with delta hdelta
  apply lt_of_le_of_lt _ hsmall
  exact limsup_le_of_le (hbelow delta).isCoboundedUnder_le
    (Filter.eventually_atTop.2 ⟨N, fun n hn => htailbound K hK delta hdelta n hn⟩)
  /- @proof-region region.target-node.session.8e3c90c066ba0e14 end -/

end Statlib.Imported

