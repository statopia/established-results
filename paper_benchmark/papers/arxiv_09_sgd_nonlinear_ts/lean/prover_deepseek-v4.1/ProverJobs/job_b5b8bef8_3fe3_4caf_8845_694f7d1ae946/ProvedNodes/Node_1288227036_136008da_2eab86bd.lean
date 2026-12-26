import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_1235189610_1c750baa_d3333001
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_4003513930_e3444c60_9c9d16cd

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem backward_composition_limit_136008da : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (T : 𝒳 → Vec d → Vec d)
    (hT_meas : Measurable (fun q : 𝒳 × Vec d => T q.1 q.2))
    (Y : ℕ → Ω → 𝒳)
    (hY_indep : iIndepFun Y μΩ)
    (hY_meas : ∀ k, AEMeasurable (Y k) μΩ)
    (hY_law : ∀ k, Measure.map (Y k) μΩ = ν)
    (p : ℝ) (hp : 1 < p)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h_contract : ∀ θ θ' : Vec d,
      eLpNorm (fun x : 𝒳 => T x θ - T x θ') (ENNReal.ofReal p) ν
        ≤ ENNReal.ofReal (r * ‖θ - θ'‖))
    (barθ : Vec d)
    (h_anchor : eLpNorm (fun ω : Ω => T (Y 0 ω) barθ - barθ) (ENNReal.ofReal p) μΩ < ⊤),
    ∃ Z : Ω → Vec d,
      MemLp Z (ENNReal.ofReal p) μΩ ∧
      ∀ θ : Vec d,
        Tendsto
          (fun n : ℕ =>
            eLpNorm
              (fun ω : Ω =>
                Nat.rec (motive := fun _ => Vec d) θ
                  (fun k ih => T (Y (n - 1 - k) ω) ih) n
                  - Z ω)
              (ENNReal.ofReal p) μΩ)
          atTop (𝓝 (0 : ℝ≥0∞)) := by
  /- @proof-region region.target-node.session.7b7377eb3c27a377 begin -/
  intro d hd 𝒳 _ Ω _ ν _ μΩ _ T hT_meas Y hY_indep hY_meas hY_law p hp r hr0 hr1 h_contract barθ h_anchor
  let B : ℕ → Vec d → Ω → Vec d :=
    fun n θ ω => Nat.rec (motive := fun _ => Vec d) θ
      (fun k ih => T (Y (n - 1 - k) ω) ih) n
  let perm : ℕ → ℕ → ℕ := fun n k => if k < n then n - 1 - k else k
  let Yrev : ℕ → ℕ → Ω → 𝒳 := fun n k => Y (perm n k)
  have hperm_invol : ∀ n k, perm n (perm n k) = k := by
    intro n k
    by_cases hk : k < n
    · have hk' : n - 1 - k < n := by omega
      simp [perm, hk, hk']
      omega
    · simp [perm, hk]
  have hperm_inj : ∀ n, Function.Injective (perm n) := by
    intro n a b hab
    have := congrArg (perm n) hab
    simpa [hperm_invol n] using this
  have hYrev_indep : ∀ n, iIndepFun (Yrev n) μΩ := by
    intro n
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hY_indep ⊢
    intro s sets hsets
    let t : Finset ℕ := s.image (perm n)
    let sets' : ℕ → Set 𝒳 := fun j =>
      if h : ∃ i ∈ s, perm n i = j then sets (Classical.choose h) else Set.univ
    have hp : ∀ i ∈ s, sets' (perm n i) = sets i := by
      intro i hi
      have hex : ∃ i' ∈ s, perm n i' = perm n i := ⟨i, hi, rfl⟩
      dsimp [sets']
      rw [dif_pos hex]
      have hch := Classical.choose_spec hex
      have : Classical.choose hex = i := hperm_inj n hch.2
      rw [this]
    have hsets' : ∀ j ∈ t, MeasurableSet (sets' j) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      rw [hp i hi]
      exact hsets i hi
    have hInter :
        (⋂ j ∈ t, (Y j) ⁻¹' sets' j)
          = ⋂ i ∈ s, (Y (perm n i)) ⁻¹' sets i := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, t, Finset.mem_image]
      constructor
      · intro h i hi
        simpa [hp i hi] using h (perm n i) ⟨i, hi, rfl⟩
      · rintro h j ⟨i, hi, rfl⟩
        simpa [hp i hi] using h i hi
    have hProd :
        (∏ j ∈ t, μΩ ((Y j) ⁻¹' sets' j))
          = ∏ i ∈ s, μΩ ((Y (perm n i)) ⁻¹' sets i) := by
      have hpi := Finset.prod_image
        (s := s) (f := fun j => μΩ ((Y j) ⁻¹' sets' j)) (g := perm n)
        (by intro a ha b hb hab; exact hperm_inj n hab)
      calc
        (∏ j ∈ t, μΩ ((Y j) ⁻¹' sets' j))
            = ∏ i ∈ s, μΩ ((Y (perm n i)) ⁻¹' sets' (perm n i)) := hpi
        _ = ∏ i ∈ s, μΩ ((Y (perm n i)) ⁻¹' sets i) := by
            refine Finset.prod_congr rfl ?_
            intro i hi
            rw [hp i hi]
    have hmain := hY_indep t hsets'
    rw [← hInter, ← hProd]
    exact hmain
  have hYrev_meas : ∀ n k, AEMeasurable (Yrev n k) μΩ := by
    intro n k
    exact hY_meas (perm n k)
  have hYrev_law : ∀ n k, Measure.map (Yrev n k) μΩ = ν := by
    intro n k
    exact hY_law (perm n k)
  have hrec_rev : ∀ (n m : ℕ), m ≤ n → ∀ (θ : Vec d) (ω : Ω),
      Nat.rec (motive := fun _ => Vec d) θ
          (fun k ih => T (Y (n - 1 - k) ω) ih) m
        = Nat.rec (motive := fun _ => Vec d) θ
          (fun k ih => T (Yrev n k ω) ih) m := by
    intro n m hm θ ω
    induction m with
    | zero => rfl
    | succ m ih =>
        have hmn : m < n := Nat.lt_of_succ_le hm
        have him := ih (Nat.le_of_succ_le hm)
        change T (Y (n - 1 - m) ω)
            (Nat.rec (motive := fun _ => Vec d) θ
              (fun k ih => T (Y (n - 1 - k) ω) ih) m)
          = T (Yrev n m ω)
            (Nat.rec (motive := fun _ => Vec d) θ
              (fun k ih => T (Yrev n k ω) ih) m)
        rw [him]
        have hYm : Yrev n m ω = Y (n - 1 - m) ω := by
          dsimp [Yrev, perm]
          rw [if_pos hmn]
        rw [hYm]
  have hcontr_back : ∀ (n : ℕ) (θ θ' : Vec d),
      eLpNorm (fun ω : Ω => B n θ ω - B n θ' ω) (ENNReal.ofReal p) μΩ
        ≤ ENNReal.ofReal (r ^ n * ‖θ - θ'‖) := by
    intro n θ θ'
    have h := iterated_contraction_1c750baa hd ν μΩ T hT_meas (Yrev n)
      (hYrev_indep n) (hYrev_meas n) (hYrev_law n) p hp r hr0 h_contract n θ θ'
    simpa only [B, hrec_rev n n le_rfl] using h
  have hrec_congr : ∀ (n : ℕ) (z : Vec d) (f g : ℕ → Vec d → Vec d),
      (∀ k < n, f k = g k) →
      Nat.rec (motive := fun _ => Vec d) z (fun k ih => f k ih) n
        = Nat.rec (motive := fun _ => Vec d) z (fun k ih => g k ih) n := by
    intro n z f g hfg
    induction n with
    | zero => rfl
    | succ n ih =>
        have hstep : f n = g n := hfg n (Nat.lt_succ_self n)
        have hinner := ih (fun k hk => hfg k (Nat.lt_trans hk (Nat.lt_succ_self n)))
        change f n (Nat.rec (motive := fun _ => Vec d) z (fun k ih => f k ih) n)
          = g n (Nat.rec (motive := fun _ => Vec d) z (fun k ih => g k ih) n)
        rw [hstep, hinner]
  have happend : ∀ (m s : ℕ) (θ : Vec d) (ω : Ω),
      Nat.rec (motive := fun _ => Vec d) (T (Y (s + m) ω) θ)
          (fun k ih => T (Y (s + (m - 1 - k)) ω) ih) m
        = Nat.rec (motive := fun _ => Vec d) θ
          (fun k ih => T (Y (s + (m - k)) ω) ih) (Nat.succ m) := by
    intro m
    induction m with
    | zero =>
        intro s θ ω
        simp
    | succ m ih =>
        intro s θ ω
        change T (Y (s + (Nat.succ m - 1 - m)) ω)
            (Nat.rec (motive := fun _ => Vec d) (T (Y (s + Nat.succ m) ω) θ)
              (fun k ih => T (Y (s + (Nat.succ m - 1 - k)) ω) ih) m)
          = T (Y (s + (Nat.succ m - Nat.succ m)) ω)
            (T (Y (s + (Nat.succ m - m)) ω)
              (Nat.rec (motive := fun _ => Vec d) θ
                (fun k ih => T (Y (s + (Nat.succ m - k)) ω) ih) m))
        have houter1 : s + (Nat.succ m - 1 - m) = s := by omega
        have houter2 : s + (Nat.succ m - Nat.succ m) = s := by omega
        rw [houter1, houter2]
        apply congrArg (T (Y s ω))
        have hP : ∀ k < m,
            (fun x : Vec d => T (Y (s + (Nat.succ m - 1 - k)) ω) x)
              = (fun x : Vec d => T (Y ((s + 1) + (m - 1 - k)) ω) x) := by
          intro k hk
          funext x
          have hk' : s + (Nat.succ m - 1 - k) = (s + 1) + (m - 1 - k) := by omega
          rw [hk']
        rw [hrec_congr m (T (Y (s + Nat.succ m) ω) θ)
          (fun k x => T (Y (s + (Nat.succ m - 1 - k)) ω) x)
          (fun k x => T (Y ((s + 1) + (m - 1 - k)) ω) x) hP]
        have hstart : s + Nat.succ m = (s + 1) + m := by omega
        rw [hstart]
        rw [ih (s + 1) θ ω]
        change T (Y ((s + 1) + (m - m)) ω)
            (Nat.rec (motive := fun _ => Vec d) θ
              (fun k ih => T (Y ((s + 1) + (m - k)) ω) ih) m)
          = T (Y (s + (Nat.succ m - m)) ω)
            (Nat.rec (motive := fun _ => Vec d) θ
              (fun k ih => T (Y (s + (Nat.succ m - k)) ω) ih) m)
        have hidx1 : (s + 1) + (m - m) = s + 1 := by omega
        have hidx2 : s + (Nat.succ m - m) = s + 1 := by omega
        rw [hidx1, hidx2]
        apply congrArg (T (Y (s + 1) ω))
        refine hrec_congr m θ
          (fun k x => T (Y ((s + 1) + (m - k)) ω) x)
          (fun k x => T (Y (s + (Nat.succ m - k)) ω) x) ?_
        intro k hk
        funext x
        dsimp only
        have hk' : (s + 1) + (m - k) = s + (Nat.succ m - k) := by omega
        rw [hk']
  have hC_eq_rev : ∀ (n : ℕ) (θ : Vec d) (ω : Ω),
      (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
        (fun k ih => fun θ : Vec d => ih (T (Y k ω) θ)) n) θ
        = Nat.rec (motive := fun _ => Vec d) θ
          (fun k ih => T (Yrev n k ω) ih) n := by
    intro n
    induction n with
    | zero =>
        intro θ ω
        rfl
    | succ n ih =>
        intro θ ω
        change (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
          (fun k ih => fun θ : Vec d => ih (T (Y k ω) θ)) n) (T (Y n ω) θ)
          = Nat.rec (motive := fun _ => Vec d) θ
            (fun k ih => T (Yrev (Nat.succ n) k ω) ih) (Nat.succ n)
        rw [ih (T (Y n ω) θ) ω]
        have hleft : ∀ k < n,
            (fun x : Vec d => T (Yrev n k ω) x)
              = (fun x : Vec d => T (Y (0 + (n - 1 - k)) ω) x) := by
          intro k hk
          funext x
          have hp : perm n k = n - 1 - k := by simp [perm, hk]
          simp [Yrev, hp]
        rw [hrec_congr n (T (Y n ω) θ)
          (fun k x => T (Yrev n k ω) x)
          (fun k x => T (Y (0 + (n - 1 - k)) ω) x) hleft]
        have hright : ∀ k < Nat.succ n,
            (fun x : Vec d => T (Yrev (Nat.succ n) k ω) x)
              = (fun x : Vec d => T (Y (0 + (n - k)) ω) x) := by
          intro k hk
          funext x
          have hp : perm (Nat.succ n) k = n - k := by
            simp [perm, hk]
          simp [Yrev, hp]
        rw [hrec_congr (Nat.succ n) θ
          (fun k x => T (Yrev (Nat.succ n) k ω) x)
          (fun k x => T (Y (0 + (n - k)) ω) x) hright]
        simpa only [Nat.zero_add] using happend n 0 θ ω
  have hBchild_eq : ∀ (n : ℕ) (ω : Ω),
      (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
        (fun k ih => fun θ : Vec d => ih (T (Y k ω) θ)) n) barθ
        = B n barθ ω := by
    intro n ω
    rw [hC_eq_rev n barθ ω]
    exact (hrec_rev n n le_rfl barθ ω).symm
  have hBchild_succ : ∀ (n : ℕ) (ω : Ω),
      (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
        (fun k ih => fun θ : Vec d => ih (T (Y k ω) θ)) n) (T (Y n ω) barθ)
        = B (n + 1) barθ ω := by
    intro n ω
    change (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
        (fun k ih => fun θ : Vec d => ih (T (Y k ω) θ)) (Nat.succ n)) barθ
        = B (n + 1) barθ ω
    exact hBchild_eq (Nat.succ n) ω
  have hinc : ∀ n : ℕ,
      MemLp (fun ω : Ω => B (n + 1) barθ ω - B n barθ ω) (ENNReal.ofReal p) μΩ ∧
      eLpNorm (fun ω : Ω => B (n + 1) barθ ω - B n barθ ω) (ENNReal.ofReal p) μΩ
        ≤ ENNReal.ofReal (r ^ n) *
          eLpNorm (fun ω : Ω => T (Y n ω) barθ - barθ) (ENNReal.ofReal p) μΩ ∧
      eLpNorm (fun ω : Ω => T (Y n ω) barθ - barθ) (ENNReal.ofReal p) μΩ
        = eLpNorm (fun ω : Ω => T (Y 0 ω) barθ - barθ) (ENNReal.ofReal p) μΩ ∧
      eLpNorm (fun ω : Ω => T (Y n ω) barθ - barθ) (ENNReal.ofReal p) μΩ < ⊤ := by
    intro n
    have h := backward_anchor_increment_bound_e3444c60 hd ν μΩ T hT_meas Y hY_indep
      hY_meas hY_law p hp r hr0 hr1 h_contract barθ h_anchor n
    refine ⟨?_, ?_, h.2.2.1, h.2.2.2⟩
    · simpa only [hBchild_succ, hBchild_eq] using h.1
    · simpa only [hBchild_succ, hBchild_eq] using h.2.1
  let D : ℕ → Ω → Vec d := fun n ω => B n barθ ω - barθ
  have hDmem : ∀ n : ℕ, MemLp (D n) (ENNReal.ofReal p) μΩ := by
    intro n
    induction n with
    | zero =>
        have hzero : MemLp (fun _ : Ω => (0 : Vec d)) (ENNReal.ofReal p) μΩ :=
          MeasureTheory.MemLp.zero
        convert hzero using 1
        funext ω
        simp [D, B]
    | succ n ih =>
        have hadd := ih.add (hinc n).1
        convert hadd using 1
        funext ω
        dsimp [D]
        abel
  let Aenc : ℝ≥0∞ :=
    eLpNorm (fun ω : Ω => T (Y 0 ω) barθ - barθ) (ENNReal.ofReal p) μΩ
  let A : ℝ := Aenc.toReal
  have hAenc : ENNReal.ofReal A = Aenc :=
    ENNReal.ofReal_toReal (ne_of_lt h_anchor)
  have hA_nonneg : 0 ≤ A := ENNReal.toReal_nonneg
  have hΔbound : ∀ n : ℕ,
      eLpNorm (fun ω : Ω => B (n + 1) barθ ω - B n barθ ω) (ENNReal.ofReal p) μΩ
        ≤ ENNReal.ofReal (A * r ^ n) := by
    intro n
    have hb := (hinc n).2.1
    rw [(hinc n).2.2.1] at hb
    have hconv : ENNReal.ofReal (r ^ n) * Aenc = ENNReal.ofReal (A * r ^ n) := by
      rw [← hAenc, ← ENNReal.ofReal_mul (pow_nonneg hr0 n)]
      congr 1
      ring
    rwa [hconv] at hb
  have hCauchyAux : ∀ (n k : ℕ),
      eLpNorm (fun ω : Ω => D (n + k) ω - D n ω) (ENNReal.ofReal p) μΩ
        ≤ ENNReal.ofReal (A * r ^ n * ∑ j ∈ Finset.range k, r ^ j) := by
    intro n k
    induction k with
    | zero =>
        have hz : (fun ω : Ω => D (n + 0) ω - D n ω) = fun _ : Ω => (0 : Vec d) := by
          funext ω
          simp
        rw [hz]
        simp
    | succ k ih =>
        let f : Ω → Vec d := fun ω => D (n + k) ω - D n ω
        let g : Ω → Vec d := fun ω => D (n + k + 1) ω - D (n + k) ω
        have hfmeas : AEStronglyMeasurable f μΩ :=
          ((hDmem (n + k)).sub (hDmem n)).aestronglyMeasurable
        have hgmeas : AEStronglyMeasurable g μΩ :=
          ((hDmem (n + k + 1)).sub (hDmem (n + k))).aestronglyMeasurable
        have hle_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (le_of_lt hp)
        have htri : eLpNorm (f + g) (ENNReal.ofReal p) μΩ
            ≤ eLpNorm f (ENNReal.ofReal p) μΩ + eLpNorm g (ENNReal.ofReal p) μΩ :=
          MeasureTheory.eLpNorm_add_le hfmeas hgmeas hle_p
        have hfg : (fun ω : Ω => D (n + (k + 1)) ω - D n ω) = f + g := by
          funext ω
          dsimp [f, g]
          rw [show n + (k + 1) = n + k + 1 by omega]
          abel
        rw [hfg]
        have hgbound : eLpNorm g (ENNReal.ofReal p) μΩ
            ≤ ENNReal.ofReal (A * r ^ (n + k)) := by
          convert hΔbound (n + k) using 2
          funext ω
          dsimp [g, D]
          abel
        have hsum_nonneg : 0 ≤ A * r ^ n * ∑ j ∈ Finset.range (k + 1), r ^ j := by
          exact mul_nonneg (mul_nonneg hA_nonneg (pow_nonneg hr0 n))
            (Finset.sum_nonneg (fun j hj => pow_nonneg hr0 j))
        have hterm1_nonneg : 0 ≤ A * r ^ n * ∑ j ∈ Finset.range k, r ^ j := by
          exact mul_nonneg (mul_nonneg hA_nonneg (pow_nonneg hr0 n))
            (Finset.sum_nonneg (fun j hj => pow_nonneg hr0 j))
        have hterm2_nonneg : 0 ≤ A * r ^ (n + k) :=
          mul_nonneg hA_nonneg (pow_nonneg hr0 (n + k))
        have hreal : A * r ^ n * ∑ j ∈ Finset.range (k + 1), r ^ j
            = A * r ^ n * ∑ j ∈ Finset.range k, r ^ j + A * r ^ (n + k) := by
          rw [Finset.sum_range_succ, mul_add]
          congr 1
          rw [mul_assoc, ← pow_add]
        calc
          eLpNorm (f + g) (ENNReal.ofReal p) μΩ
              ≤ eLpNorm f (ENNReal.ofReal p) μΩ + eLpNorm g (ENNReal.ofReal p) μΩ := htri
          _ ≤ ENNReal.ofReal (A * r ^ n * ∑ j ∈ Finset.range k, r ^ j)
                + ENNReal.ofReal (A * r ^ (n + k)) := add_le_add ih hgbound
          _ = ENNReal.ofReal
                (A * r ^ n * ∑ j ∈ Finset.range k, r ^ j + A * r ^ (n + k)) := by
              rw [ENNReal.ofReal_add hterm1_nonneg hterm2_nonneg]
          _ = ENNReal.ofReal (A * r ^ n * ∑ j ∈ Finset.range (k + 1), r ^ j) := by
              rw [hreal]
  have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range k, r ^ j ≤ (1 - r)⁻¹ := by
    intro k
    have hne : r ≠ 1 := by linarith
    rw [geom_sum_eq hne]
    have hden : 0 < 1 - r := by linarith
    have hpow : r ^ k ≤ 1 := pow_le_one₀ hr0 (le_of_lt hr1)
    have hrew : (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) := by
      field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]
      ring
    rw [hrew, div_le_iff₀ hden]
    have hmul : (1 - r)⁻¹ * (1 - r) = 1 := by
      field_simp [show 1 - r ≠ 0 by linarith]
    rw [hmul]
    have hpow0 : 0 ≤ r ^ k := pow_nonneg hr0 k
    linarith [hpow, hpow0]
  let q : ℝ := (r + 1) / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hqpos : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hrq : r ≤ q := by dsimp [q]; linarith
  let coef : ℝ := A * (1 - r)⁻¹
  let C : ℝ := coef + 1
  have hden : 0 < 1 - r := by linarith
  have hcoef0 : 0 ≤ coef :=
    mul_nonneg hA_nonneg (inv_nonneg.mpr hden.le)
  have hCpos : 0 < C := by dsimp [C]; linarith
  let Bseq : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (C * q ^ N)
  have hBsum : ∑' i : ℕ, Bseq i ≠ ⊤ := by
    have hsum_real : Summable (fun N : ℕ => C * q ^ N) :=
      (hasSum_geometric_of_lt_one hq0 hq1).summable.mul_left C
    simpa [Bseq] using hsum_real.tsum_ofReal_ne_top
  have hCauchy : ∀ (N n m : ℕ), N ≤ n → N ≤ m →
      eLpNorm (fun ω : Ω => D n ω - D m ω) (ENNReal.ofReal p) μΩ < Bseq N := by
    intro N n m hNn hNm
    have hcase : ∀ {a b : ℕ}, a ≤ b → N ≤ a →
        eLpNorm (fun ω : Ω => D b ω - D a ω) (ENNReal.ofReal p) μΩ < Bseq N := by
      intro a b hab hNa
      have h1 : eLpNorm (fun ω : Ω => D b ω - D a ω) (ENNReal.ofReal p) μΩ
          ≤ ENNReal.ofReal (A * r ^ a * ∑ j ∈ Finset.range (b - a), r ^ j) := by
        simpa [Nat.add_sub_of_le hab] using hCauchyAux a (b - a)
      have hgeom_b := hgeom (b - a)
      have hnonneg : 0 ≤ A * r ^ a := mul_nonneg hA_nonneg (pow_nonneg hr0 a)
      have h2 : ENNReal.ofReal (A * r ^ a * ∑ j ∈ Finset.range (b - a), r ^ j)
          ≤ ENNReal.ofReal (A * r ^ a * (1 - r)⁻¹) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgeom_b hnonneg)
      have hle_bound : eLpNorm (fun ω : Ω => D b ω - D a ω) (ENNReal.ofReal p) μΩ
          ≤ ENNReal.ofReal (A * r ^ a * (1 - r)⁻¹) := le_trans h1 h2
      have hpow_le : r ^ a ≤ q ^ N := by
        have h1' : r ^ a ≤ q ^ a := pow_le_pow_left₀ hr0 hrq a
        have h2' : q ^ a ≤ q ^ N := pow_le_pow_of_le_one hq0 (le_of_lt hq1) hNa
        exact le_trans h1' h2'
      have hreal_le : A * r ^ a * (1 - r)⁻¹ ≤ coef * q ^ N := by
        have := mul_le_mul_of_nonneg_left hpow_le hcoef0
        calc
          A * r ^ a * (1 - r)⁻¹ = coef * r ^ a := by dsimp [coef]; ring
          _ ≤ coef * q ^ N := this
      have hreal_lt : A * r ^ a * (1 - r)⁻¹ < C * q ^ N := by
        have hqNpos : 0 < q ^ N := pow_pos hqpos N
        dsimp [C]
        nlinarith
      have hlt_enn : ENNReal.ofReal (A * r ^ a * (1 - r)⁻¹) < Bseq N := by
        dsimp [Bseq]
        exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hCpos (pow_pos hqpos N))).mpr hreal_lt
      exact lt_of_le_of_lt hle_bound hlt_enn
    by_cases hnm : n ≤ m
    · have hback := hcase hnm hNn
      have hnorm_symm : eLpNorm (fun ω : Ω => D n ω - D m ω) (ENNReal.ofReal p) μΩ
          = eLpNorm (fun ω : Ω => D m ω - D n ω) (ENNReal.ofReal p) μΩ := by
        apply le_antisymm
        · apply MeasureTheory.eLpNorm_mono
          intro ω
          rw [norm_sub_rev]
        · apply MeasureTheory.eLpNorm_mono
          intro ω
          rw [norm_sub_rev]
      rw [hnorm_symm]
      exact hback
    · have hmn : m ≤ n := le_of_not_ge hnm
      exact hcase hmn hNm
  have hle_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hp)
  have hex := Statlib.StatFoundation.Convergence.cauchy_complete_eLpNorm
    (μ := μΩ) (p := ENNReal.ofReal p) hle_p hDmem hBsum hCauchy
  obtain ⟨Xlim, hXlim_mem, hXlim_tendsto⟩ := hex
  let Z : Ω → Vec d := fun ω => Xlim ω + barθ
  have hZmem : MemLp Z (ENNReal.ofReal p) μΩ := by
    have hconst : MemLp (fun _ : Ω => barθ) (ENNReal.ofReal p) μΩ :=
      MeasureTheory.memLp_const barθ
    have hadd := hXlim_mem.add hconst
    simpa [Z] using hadd
  refine ⟨Z, hZmem, ?_⟩
  have hBmeas : ∀ (n : ℕ) (θ : Vec d),
      AEMeasurable (fun ω : Ω => B n θ ω) μΩ := by
    intro n θ
    have hrecmeas : ∀ m : ℕ, m ≤ n →
        AEMeasurable (fun ω : Ω =>
          Nat.rec (motive := fun _ => Vec d) θ
            (fun k ih => T (Yrev n k ω) ih) m) μΩ := by
      intro m hm
      induction m with
      | zero =>
          simpa using (aemeasurable_const (μ := μΩ) (b := θ))
      | succ m ih =>
          have ih' := ih (Nat.le_of_succ_le hm)
          have hpair := (hYrev_meas n m).prodMk ih'
          have hcomp := hT_meas.comp_aemeasurable hpair
          simpa [Function.comp_def] using hcomp
    have hmeq : (fun ω : Ω => B n θ ω)
        = fun ω : Ω =>
          Nat.rec (motive := fun _ => Vec d) θ
            (fun k ih => T (Yrev n k ω) ih) n := by
      funext ω
      exact hrec_rev n n le_rfl θ ω
    rw [hmeq]
    exact hrecmeas n le_rfl
  have hDs : ∀ n : ℕ,
      (fun ω : Ω => D n ω - Xlim ω) = fun ω : Ω => B n barθ ω - Z ω := by
    intro n
    funext ω
    dsimp [D, Z]
    abel
  have hDs_fun :
      (fun n : ℕ => eLpNorm (D n - Xlim) (ENNReal.ofReal p) μΩ)
        = fun n : ℕ =>
          eLpNorm (fun ω : Ω => B n barθ ω - Z ω) (ENNReal.ofReal p) μΩ := by
    funext n
    have hEq : (D n - Xlim) = fun ω : Ω => B n barθ ω - Z ω := by
      simpa [Pi.sub_apply] using hDs n
    rw [hEq]
  have hbar_tendsto :
      Tendsto (fun n : ℕ =>
        eLpNorm (fun ω : Ω => B n barθ ω - Z ω) (ENNReal.ofReal p) μΩ)
        atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [hDs_fun] using hXlim_tendsto
  intro θ
  change Tendsto
    (fun n : ℕ =>
      eLpNorm (fun ω : Ω => B n θ ω - Z ω) (ENNReal.ofReal p) μΩ)
    atTop (𝓝 (0 : ℝ≥0∞))
  have hle_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hp)
  have hfirst :
      Tendsto (fun n : ℕ =>
        eLpNorm (fun ω : Ω => B n θ ω - B n barθ ω) (ENNReal.ofReal p) μΩ)
        atTop (𝓝 (0 : ℝ≥0∞)) := by
    have hreal : Tendsto (fun n : ℕ => r ^ n * ‖θ - barθ‖) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ‖θ - barθ‖
    have hbound :
        Tendsto (fun n : ℕ => ENNReal.ofReal (r ^ n * ‖θ - barθ‖))
          atTop (𝓝 (0 : ℝ≥0∞)) := by
      simpa using ENNReal.tendsto_ofReal hreal
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun n => zero_le _) (fun n => hcontr_back n θ barθ)
  have hsum_tendsto :
      Tendsto (fun n : ℕ =>
        eLpNorm (fun ω : Ω => B n θ ω - B n barθ ω) (ENNReal.ofReal p) μΩ
          + eLpNorm (fun ω : Ω => B n barθ ω - Z ω) (ENNReal.ofReal p) μΩ)
        atTop (𝓝 (0 : ℝ≥0∞)) := by
    have h := hfirst.add hbar_tendsto
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
    (fun n => zero_le _) ?_
  intro n
  have hf : AEStronglyMeasurable (fun ω : Ω => B n θ ω - B n barθ ω) μΩ := by
    exact (AEMeasurable.aestronglyMeasurable (hBmeas n θ)).sub
      (AEMeasurable.aestronglyMeasurable (hBmeas n barθ))
  have hg : AEStronglyMeasurable (fun ω : Ω => B n barθ ω - Z ω) μΩ := by
    exact (AEMeasurable.aestronglyMeasurable (hBmeas n barθ)).sub
      hZmem.aestronglyMeasurable
  have hadd := MeasureTheory.eLpNorm_add_le hf hg hle_p
  have hfun : (fun ω : Ω => B n θ ω - Z ω)
      = (fun ω : Ω => B n θ ω - B n barθ ω)
        + (fun ω : Ω => B n barθ ω - Z ω) := by
    funext ω
    dsimp [Pi.add_apply]
    abel
  dsimp only
  rw [hfun]
  exact hadd
  /- @proof-region region.target-node.session.7b7377eb3c27a377 end -/

end Statlib.Imported

