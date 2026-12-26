import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.ProvedNodes.Node_4014697157_6e763a5d_2fd13bf2

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ridge_distinct_size_row_average_5451799f : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ → ℕ) (gamma : ℝ)
    (hnpos : ∀ k : ℕ, 0 < n k) (hppos : ∀ k : ℕ, 0 < p k)
    (hn : Tendsto n atTop atTop) (hgamma : 0 < gamma)
    (haspect : Tendsto (fun k : ℕ => (p k : ℝ) / (n k : ℝ)) atTop (𝓝 gamma))
    (M : ℝ) (hM : 0 ≤ M)
    (Z : (r d : ℕ) → Ω → Matrix (Fin r) (Fin d) ℝ)
    (hZmeas : ∀ k : ℕ, Measurable (Z (n k) (p k)))
    (hZind : ∀ k : ℕ, iIndepFun
      (fun (a : Fin (n k) × Fin (p k)) (ω : Ω) => Z (n k) (p k) ω a.1 a.2) μ)
    (hZmean : ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
      (∫ ω, Z (n k) (p k) ω i j ∂μ) = 0)
    (hZsecond : ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
      (∫ ω, (Z (n k) (p k) ω i j) ^ (2 : ℕ) ∂μ) = 1)
    (hZtwelfth : ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
      Integrable (fun ω => (Z (n k) (p k) ω i j) ^ (12 : ℕ)) μ ∧
        (∫ ω, (Z (n k) (p k) ω i j) ^ (12 : ℕ) ∂μ) ≤ M)
    (B : (r d : ℕ) → Fin r → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hBother : ∀ (k : ℕ) (i : Fin (n k)),
      ∃ f : ({a : Fin (n k) // a ≠ i} → Fin (p k) → ℝ) →
          Matrix (Fin (p k)) (Fin (p k)) ℝ,
        Measurable f ∧
          ∀ ω : Ω, B (n k) (p k) i ω = f (fun a j => Z (n k) (p k) ω a.val j))
    (b : ℝ) (hb : 0 ≤ b)
    (hBbound : ∀ (k : ℕ) (i : Fin (n k)), ∀ᵐ ω ∂μ,
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (p k))) (B (n k) (p k) i ω)‖ ≤ b),
    let A := fun (r d : ℕ) (ω : Ω) =>
      (r : ℝ)⁻¹ * ∑ i : Fin r,
        |(dotProduct (Z r d ω i) ((B r d i ω).mulVec (Z r d ω i)) -
          Matrix.trace (B r d i ω)) / (r : ℝ)|
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ => A (n k) (p k) ω) atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.433d06027b985ff6 begin -/
  classical
  intro Ω _ μ _ n p gamma hnpos hppos hn hgamma haspect M hM Z hZmeas hZind
    hZmean hZsecond hZtwelfth B hBother b hb hBbound A
  obtain ⟨D, hD, hmoment⟩ := ridge_quadratic_sixth_moment_6e763a5d M hM
  have hmomentμ := @hmoment Ω ‹MeasurableSpace Ω› μ ‹IsProbabilityMeasure μ›
  let Q := fun (r d : ℕ) (i : Fin r) (ω : Ω) =>
    dotProduct (Z r d ω i) ((B r d i ω).mulVec (Z r d ω i)) - Matrix.trace (B r d i ω)
  have hrow (k : ℕ) (i : Fin (n k)) :
      Measurable (Q (n k) (p k) i) ∧
      Integrable (fun ω => |Q (n k) (p k) i ω| ^ (6 : ℕ)) μ ∧
      (∫ ω, |Q (n k) (p k) i ω| ^ (6 : ℕ) ∂μ) ≤ D * (p k : ℝ) ^ 3 * b ^ 6 := by
    let X := fun (a : Fin (n k) × Fin (p k)) (ω : Ω) => Z (n k) (p k) ω a.1 a.2
    have hX (a : Fin (n k) × Fin (p k)) : Measurable (X a) :=
      (measurable_pi_apply a.2).comp ((measurable_pi_apply a.1).comp (hZmeas k))
    let z := fun (ω : Ω) (j : Fin (p k)) => X (i, j) ω
    have hz : Measurable z := measurable_pi_iff.mpr (fun j => hX (i, j))
    have hzi : iIndepFun (fun j ω => z ω j) μ := by
      refine iIndepFun.precomp (g := fun j : Fin (p k) => (i, j)) ?_ (hZind k)
      intro a c h
      exact congrArg Prod.snd h
    obtain ⟨f, hf, heq⟩ := hBother k i
    let S : Finset (Fin (n k) × Fin (p k)) := Finset.univ.filter (fun a => a.1 = i)
    let T : Finset (Fin (n k) × Fin (p k)) := Finset.univ.filter (fun a => a.1 ≠ i)
    have hd : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro a ha hc
      exact (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp ha).2
    have hblocks := iIndepFun.indepFun_finset S T hd (hZind k) hX
    let projS : (S → ℝ) → Fin (p k) → ℝ := fun v j =>
      v ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let projT : (T → ℝ) → {a : Fin (n k) // a ≠ i} → Fin (p k) → ℝ := fun v a j =>
      v ⟨(a.val, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩⟩
    have hpS : Measurable projS := measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
    have hpT : Measurable projT :=
      measurable_pi_iff.mpr (fun _ => measurable_pi_iff.mpr (fun _ => measurable_pi_apply _))
    have hBeq : B (n k) (p k) i = f ∘ projT ∘ (fun ω (a : T) => X a.val ω) := by
      funext ω
      exact heq ω
    have hBm : Measurable (B (n k) (p k) i) := by
      rw [hBeq]
      exact hf.comp (hpT.comp (measurable_pi_iff.mpr (fun a => hX a.val)))
    have hBi : IndepFun z (B (n k) (p k) i) μ := by
      rw [hBeq]
      exact hblocks.comp hpS (hf.comp hpT)
    refine ⟨?_, hmomentμ (p k) (hppos k) z hz hzi (hZmean k i) (hZsecond k i)
      (hZtwelfth k i) (B (n k) (p k) i) hBm hBi b hb (hBbound k i)⟩
    have hBij (a c : Fin (p k)) : Measurable (fun ω => B (n k) (p k) i ω a c) :=
      (measurable_pi_apply c).comp ((measurable_pi_apply a).comp hBm)
    change Measurable (fun ω => (∑ j : Fin (p k), z ω j *
      (∑ l : Fin (p k), B (n k) (p k) i ω j l * z ω l)) -
      ∑ j : Fin (p k), B (n k) (p k) i ω j j)
    exact (Finset.measurable_sum _ (fun j _ => (hX (i, j)).mul
      (Finset.measurable_sum _ (fun l _ => (hBij j l).mul (hX (i, l)))))).sub
      (Finset.measurable_sum _ (fun j _ => hBij j j))
  have hA (k : ℕ) : Measurable (A (n k) (p k)) ∧
      (∀ ω, 0 ≤ A (n k) (p k) ω) ∧
      Integrable (fun ω => A (n k) (p k) ω ^ (6 : ℕ)) μ ∧
      (∫ ω, A (n k) (p k) ω ^ (6 : ℕ) ∂μ) ≤
        D * (p k : ℝ) ^ 3 * b ^ 6 / (n k : ℝ) ^ 6 := by
    let N : ℝ := n k
    have hN : 0 < N := by
      change 0 < (n k : ℝ)
      exact_mod_cast hnpos k
    let U : Fin (n k) → Ω → ℝ := fun i ω => |Q (n k) (p k) i ω| / N
    have hU (i : Fin (n k)) : Measurable (U i) := (hrow k i).1.abs.div_const N
    have hU0 (i : Fin (n k)) (ω : Ω) : 0 ≤ U i ω := by dsimp [U]; positivity
    have hrep (ω : Ω) : A (n k) (p k) ω = N⁻¹ * ∑ i, U i ω := by
      change N⁻¹ * (∑ i, |Q (n k) (p k) i ω / N|) = _
      simp [U, abs_div, abs_of_nonneg hN.le]
    have hm : Measurable (A (n k) (p k)) := by
      show Measurable (fun ω => A (n k) (p k) ω)
      simp only [hrep]
      exact measurable_const.mul (Finset.measurable_sum _ (fun i _ => hU i))
    have ha0 (ω : Ω) : 0 ≤ A (n k) (p k) ω := by
      rw [hrep ω]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hU0 i ω))
    have hp (ω : Ω) : A (n k) (p k) ω ^ (6 : ℕ) ≤ N⁻¹ * ∑ i, U i ω ^ (6 : ℕ) := by
      have hw : (∑ _i : Fin (n k), N⁻¹) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change N * N⁻¹ = 1
        field_simp
      have hc : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ (6 : ℕ)) :=
        Even.convexOn_pow (by decide)
      have hj := hc.map_sum_le (t := (Finset.univ : Finset (Fin (n k))))
        (w := fun _ => N⁻¹) (p := fun i => U i ω)
        (fun _ _ => show 0 ≤ N⁻¹ by positivity) hw (fun _ _ => Set.mem_univ _)
      simpa only [hrep, Finset.mul_sum, smul_eq_mul] using hj
    have he (i : Fin (n k)) : (fun ω => U i ω ^ (6 : ℕ)) =
        (fun ω => (N ^ (6 : ℕ))⁻¹ * |Q (n k) (p k) i ω| ^ (6 : ℕ)) := by
      funext ω
      change (|Q (n k) (p k) i ω| / N) ^ (6 : ℕ) = _
      rw [div_pow, div_eq_mul_inv, mul_comm]
    have hi (i : Fin (n k)) : Integrable (fun ω => U i ω ^ (6 : ℕ)) μ := by
      rw [he i]
      exact (hrow k i).2.1.const_mul _
    have hiSum : Integrable (fun ω => N⁻¹ * ∑ i, U i ω ^ (6 : ℕ)) μ :=
      (integrable_finset_sum _ (fun i _ => hi i)).const_mul _
    have hiA : Integrable (fun ω => A (n k) (p k) ω ^ (6 : ℕ)) μ :=
      hiSum.mono' (hm.pow_const (6 : ℕ)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (ha0 ω) _)]; exact hp ω)
    refine ⟨hm, ha0, hiA, ?_⟩
    apply (integral_mono hiA hiSum hp).trans
    rw [integral_const_mul, integral_finset_sum _ (fun i _ => hi i)]
    let C : ℝ := D * (p k : ℝ) ^ 3 * b ^ 6 / N ^ 6
    change N⁻¹ * (∑ i : Fin (n k), ∫ ω, U i ω ^ (6 : ℕ) ∂μ) ≤ C
    have hj (i : Fin (n k)) : (∫ ω, U i ω ^ (6 : ℕ) ∂μ) ≤ C := by
      rw [he i, integral_const_mul]
      dsimp [C]
      rw [div_eq_mul_inv, mul_comm (D * (p k : ℝ) ^ 3 * b ^ 6)]
      exact mul_le_mul_of_nonneg_left (hrow k i).2.2 (by positivity)
    calc
      _ ≤ N⁻¹ * ∑ _i : Fin (n k), C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hj i)) (by positivity)
      _ = C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change N⁻¹ * (N * C) = C
        rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  have hmark (L : ℕ) (η : ℝ) (hη : 0 < η) (k : ℕ) (hsize : p k ≤ L * n k) :
      μ {ω | η ≤ A (n k) (p k) ω} ≤
        ENNReal.ofReal ((D * (L : ℝ) ^ 3 * b ^ 6 / η ^ 6) / (n k : ℝ) ^ 3) := by
    have hN : 0 < (n k : ℝ) := by exact_mod_cast hnpos k
    have hsz : (p k : ℝ) ≤ (L : ℝ) * (n k : ℝ) := by exact_mod_cast hsize
    rcases hA k with ⟨_, ha0, hi, hm⟩
    have hsub : {ω | η ≤ A (n k) (p k) ω} ⊆ {ω | η ^ (6 : ℕ) ≤ A (n k) (p k) ω ^ (6 : ℕ)} := by
      intro ω hω
      change η ≤ A (n k) (p k) ω at hω
      change η ^ (6 : ℕ) ≤ A (n k) (p k) ω ^ (6 : ℕ)
      gcongr
    refine (show μ _ ≤ μ _ from measure_mono hsub).trans ?_
    refine (Statlib.StatFoundation.BasicAnalysis.ENNRealBridge.meas_ge_le_ofReal_integral_div
      μ (fun ω => A (n k) (p k) ω ^ (6 : ℕ))
      (Eventually.of_forall fun ω => pow_nonneg (ha0 ω) _) hi (η ^ 6) (by positivity)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (D * (p k : ℝ) ^ 3 * b ^ 6 / (n k : ℝ) ^ 6) / η ^ 6 := by gcongr
      _ ≤ (D * ((L : ℝ) * (n k : ℝ)) ^ 3 * b ^ 6 / (n k : ℝ) ^ 6) / η ^ 6 := by gcongr
      _ = _ := by
        field_simp
        <;> ring
  obtain ⟨L, hL⟩ := exists_nat_gt gamma
  have hsize : ∀ᶠ k in atTop, p k ≤ L * n k := by
    filter_upwards [haspect.eventually_lt_const hL] with k hk
    have hN : 0 < (n k : ℝ) := by exact_mod_cast hnpos k
    have hle : (p k : ℝ) ≤ (L : ℝ) * (n k : ℝ) := (div_le_iff₀ hN).mp hk.le
    exact_mod_cast hle
  let E := fun (η : ℝ) (r : ℕ) (d : Fin (L * r + 1)) =>
    if ∃ k, n k = r ∧ p k = d.val then {ω | η ≤ A r d.val ω} else ∅
  let F := fun (η : ℝ) (r : ℕ) => ⋃ d : Fin (L * r + 1), E η r d
  have hBC (η : ℝ) (hη : 0 < η) : ∀ᵐ ω ∂μ, ∀ᶠ r in atTop, ω ∉ F η r := by
    let C : ℝ := D * (L : ℝ) ^ 3 * b ^ 6 / η ^ 6
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hE (r : ℕ) (d : Fin (L * r + 1)) : μ (E η r d) ≤ ENNReal.ofReal (C / (r : ℝ) ^ 3) := by
      dsimp only [E]
      split_ifs with h
      · obtain ⟨k, hk, hd⟩ := h
        have hdk : p k ≤ L * n k := by
          rw [hk, hd]
          exact Nat.lt_succ_iff.mp d.is_lt
        simpa only [hk, hd, C] using hmark L η hη k hdk
      · simp
    let G := fun r : ℕ => C * ((L : ℝ) + 1) * ((r : ℝ) ^ (2 : ℕ))⁻¹
    have hGF (r : ℕ) : μ (F η r) ≤ ENNReal.ofReal (G r) := by
      refine (measure_iUnion_le (E η r)).trans ?_
      rw [tsum_fintype]
      calc
        _ ≤ ∑ _d : Fin (L * r + 1), ENNReal.ofReal (C / (r : ℝ) ^ 3) :=
          Finset.sum_le_sum (fun d _ => hE r d)
        _ = ENNReal.ofReal (((L * r + 1 : ℕ) : ℝ) * (C / (r : ℝ) ^ 3)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          by_cases hr : r = 0
          · subst r
            simp [G]
          · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
              exact_mod_cast (show 1 ≤ r by omega)
            have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
            push_cast
            calc
              _ ≤ (((L : ℝ) + 1) * (r : ℝ)) * (C / (r : ℝ) ^ 3) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                linarith
              _ = G r := by
                dsimp [G]
                field_simp
                <;> ring
    have hGs : Summable G :=
      (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_left _
    have hG0 (r : ℕ) : 0 ≤ G r := by dsimp [G]; positivity
    apply ae_eventually_notMem
    have ht := ENNReal.tsum_le_tsum hGF
    rw [← ENNReal.ofReal_tsum_of_nonneg hG0 hGs] at ht
    exact ne_of_lt (lt_of_le_of_lt ht (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top))
  let η := fun j : ℕ => ((j : ℝ) + 1)⁻¹
  have hη (j : ℕ) : 0 < η j := by dsimp [η]; positivity
  have hgood : ∀ᵐ ω ∂μ, ∀ j : ℕ, ∀ᶠ r in atTop, ω ∉ F (η j) r :=
    ae_all_iff.mpr (fun j => hBC (η j) (hη j))
  filter_upwards [hgood] with ω hω
  apply tendsto_order.mpr
  constructor
  · intro ε hε
    exact Eventually.of_forall (fun k => hε.trans_le ((hA k).2.1 ω))
  · intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt ε⁻¹
    have hjε : η j < ε := by
      have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      exact (inv_lt_comm₀ hjpos hε).mpr (by linarith)
    filter_upwards [hn.eventually (hω j), hsize] with k hk hpk
    apply lt_trans _ hjε
    apply lt_of_not_ge
    intro hbad
    apply hk
    let d : Fin (L * n k + 1) := ⟨p k, Nat.lt_succ_iff.mpr hpk⟩
    change ω ∈ ⋃ d : Fin (L * n k + 1), E (η j) (n k) d
    apply Set.mem_iUnion.mpr
    refine ⟨d, ?_⟩
    have hv : ∃ l, n l = n k ∧ p l = d.val := ⟨k, rfl, rfl⟩
    simpa only [E, if_pos hv] using hbad
  /- @proof-region region.target-node.session.433d06027b985ff6 end -/

end Statlib.Imported

