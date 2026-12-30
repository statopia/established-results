import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_567944530_e9b3904a_b8eeeb0c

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
theorem rounded_partial_sum_cell_bound_9844a7e1 : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (P : ProbabilityMeasure Omega)
    (b : ℕ) (hb : 1 ≤ b)
    (m : ℕ → Fin b → ℕ)
    (hm : ∀ k : Fin b, Tendsto (fun n : ℕ => m n k) atTop atTop)
    (X : (n : ℕ) → (k : Fin b) → Fin (m n k) → Omega → ℝ)
    (hXMeas : ∀ (n : ℕ), 0 < n → ∀ (k : Fin b) (i : Fin (m n k)),
      Measurable (X n k i))
    (hXIndep : ∀ n : ℕ, 0 < n →
      iIndepFun (fun a : Σ k : Fin b, Fin (m n k) => X n a.1 a.2)
        (P : Measure Omega))
    (F : Fin b → ProbabilityMeasure ℝ)
    (hXLaw : ∀ (n : ℕ), 0 < n → ∀ (k : Fin b) (i : Fin (m n k)),
      Measure.map (X n k i) (P : Measure Omega) = (F k : Measure ℝ))
    (hMean : ∀ k : Fin b, (∫ x : ℝ, x ∂(F k : Measure ℝ)) = 0)
    (hSecond : ∀ k : Fin b, (∫ x : ℝ, x ^ (2 : ℕ) ∂(F k : Measure ℝ)) = 1)
    (hFourth : ∀ k : Fin b, Integrable (fun x : ℝ => |x| ^ (4 : ℕ))
      (F k : Measure ℝ)),
    let Z : ℕ → Fin b → ℕ → Omega → ℝ := fun n k l w =>
      if m n k = 0 then 0 else
        (Real.sqrt (m n k : ℝ))⁻¹ *
          (∑ i : Fin (m n k), if i.val < l then X n k i w else 0)
    let r : ℕ → Fin b → ℕ → ℕ → ℕ := fun n k q j => (m n k * j) / q
    let E : ℕ → ℕ → ℝ → Set Omega := fun n q eps =>
      {w : Omega | ∃ (k : Fin b) (j : Fin q) (l : ℕ),
        r n k q j.val ≤ l ∧ l ≤ r n k q (j.val + 1) ∧
        eps < |Z n k l w - Z n k (r n k q j.val) w|}
    let bound : ℝ → ℕ → ℝ → ℝ := fun C q eps =>
      4 * C * (b : ℝ) / ((q : ℝ) * eps ^ (4 : ℕ))
    (∀ (n q : ℕ) (eps : ℝ), 0 < n → 0 < q → 0 < eps →
      MeasurableSet (E n q eps)) ∧
    (∀ C : ℝ, 3 ≤ C →
      (∀ k : Fin b, (∫ x : ℝ, |x| ^ (4 : ℕ) ∂(F k : Measure ℝ)) ≤ C) →
      (∀ (n q : ℕ) (eps : ℝ), 0 < n → 0 < q → 0 < eps →
        (∀ k : Fin b, q ≤ m n k) →
        (P : Measure Omega) (E n q eps) ≤ ENNReal.ofReal (bound C q eps)) ∧
      (∀ (eps delta : ℝ), 0 < eps → 0 < delta →
        ∀ q0 : ℕ, 1 ≤ q0 → bound C q0 eps ≤ delta →
        ∀ q : ℕ, q0 ≤ q →
          ∀ᶠ n : ℕ in atTop,
            (P : Measure Omega) (E n q eps) ≤ ENNReal.ofReal delta)) := by
  /- @proof-region region.target-node.session.6625e47797f777f6 begin -/
  intro Omega _ P b hb m hm X hXMeas hXIndep F hXLaw hMean hSecond hFourth
  intro Z r E bound
  classical
  let A : ℕ → ℕ → ℝ → Fin b → ℕ → Set Omega := fun n q eps k j =>
    {w | ∃ l : ℕ, r n k q j ≤ l ∧ l ≤ r n k q (j + 1) ∧
      eps < |Z n k l w - Z n k (r n k q j) w|}
  have hE (n q : ℕ) (eps : ℝ) : E n q eps = ⋃ p : Fin b × Fin q,
      A n q eps p.1 p.2.val := by
    ext w
    simp only [E, A, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨k, j, l, hl, hu, hw⟩
      exact ⟨(k, j), l, hl, hu, hw⟩
    · rintro ⟨⟨k, j⟩, l, hl, hu, hw⟩
      exact ⟨k, j, l, hl, hu, hw⟩
  have hZ (n : ℕ) (hn : 0 < n) (k : Fin b) (l : ℕ) : Measurable (Z n k l) := by
    by_cases hm0 : m n k = 0
    · simpa only [Z, hm0, if_pos] using (measurable_const : Measurable (fun _ : Omega => (0 : ℝ)))
    · simp only [Z, hm0]
      apply Measurable.const_mul
      refine Finset.measurable_sum _ (fun i _ => ?_)
      by_cases hi : i.val < l <;> simp [hi, hXMeas n hn k i, measurable_const]
  have hAmeas (n q : ℕ) (eps : ℝ) (hn : 0 < n) (k : Fin b) (j : ℕ) :
      MeasurableSet (A n q eps k j) := by
    let B : ℕ → Set Omega := fun l =>
      if r n k q j ≤ l ∧ l ≤ r n k q (j + 1) then
        {w | eps < |Z n k l w - Z n k (r n k q j) w|} else ∅
    have heq : A n q eps k j = ⋃ l, B l := by
      ext w
      simp only [A, Set.mem_setOf_eq, Set.mem_iUnion]
      apply exists_congr
      intro l
      by_cases hl : r n k q j ≤ l ∧ l ≤ r n k q (j + 1)
      · simp [B, hl]
      · simp only [B, if_neg hl, Set.mem_empty_iff_false, iff_false]
        exact fun h => hl ⟨h.1, h.2.1⟩
    rw [heq]
    apply MeasurableSet.iUnion
    intro l
    by_cases hl : r n k q j ≤ l ∧ l ≤ r n k q (j + 1)
    · simpa only [B, if_pos hl] using
        measurableSet_lt measurable_const ((hZ n hn k l).sub (hZ n hn k (r n k q j))).abs
    · simp [B, hl]
  refine ⟨?_, ?_⟩
  · intro n q eps hn _ _
    rw [hE]
    exact MeasurableSet.iUnion fun p => hAmeas n q eps hn p.1 p.2.val
  · intro C hC hCF
    have hfixed (n q : ℕ) (eps : ℝ) (hn : 0 < n) (hq : 0 < q) (heps : 0 < eps)
        (hqle : ∀ k : Fin b, q ≤ m n k) :
        (P : Measure Omega) (E n q eps) ≤ ENNReal.ofReal (bound C q eps) := by
      have hC0 : 0 ≤ C := by linarith
      have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
      have hcell (k : Fin b) (j : Fin q) :
          (P : Measure Omega) (A n q eps k j.val) ≤
            ENNReal.ofReal (4 * C / ((q : ℝ)^2 * eps^4)) := by
        let M := m n k
        let a := r n k q j.val
        let d := r n k q (j.val + 1)
        let h := d - a
        have had : a ≤ d := by
          change M * j.val / q ≤ M * (j.val + 1) / q
          apply Nat.div_le_div_right
          exact Nat.mul_le_mul_left _ (by omega)
        have hdM : d ≤ M := by
          change M * (j.val + 1) / q ≤ M
          calc
            _ ≤ M * q / q := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
            _ = M := Nat.mul_div_cancel _ hq
        have hM : q ≤ M := hqle k
        have hMpos : 0 < M := by omega
        have hMR : 0 < (M : ℝ) := by exact_mod_cast hMpos
        have hsqrt : 0 < Real.sqrt (M : ℝ) := by positivity
        let e (i : Fin h) : Fin M := ⟨a + i.val, by have := i.isLt; omega⟩
        let emb (i : Fin h) : Σ k : Fin b, Fin (m n k) := ⟨k, e i⟩
        have hemb : Function.Injective emb := by
          intro i i' hi
          have hv := congrArg (fun x : Σ k : Fin b, Fin (m n k) => x.2.val) hi
          change a + i.val = a + i'.val at hv
          exact Fin.ext (by omega)
        let Y (i : Fin h) : Omega → ℝ := X n k (e i)
        have hYi : iIndepFun Y (P : Measure Omega) := by
          exact iIndepFun.precomp (g := emb) hemb (hXIndep n hn)
        have hmax := (iid_prefix_maximal_fourth_moment_e9b3904a P h Y
          (fun i => hXMeas n hn k (e i)) hYi (F k : Measure ℝ)
          (fun i => hXLaw n hn k (e i)) (hMean k) (hSecond k) (hFourth k)
          C (eps * Real.sqrt (M : ℝ)) hC (hCF k) (mul_pos heps hsqrt)).1
        have hdiff (l : ℕ) (hal : a ≤ l) (hld : l ≤ d) (w : Omega) :
            Z n k l w - Z n k a w = (Real.sqrt (M : ℝ))⁻¹ *
              ∑ i ∈ (Finset.univ.filter (fun i : Fin h => i.val < l - a)), Y i w := by
          have hsum :
              (∑ i : Fin M, if i.val < l then X n k i w else 0) -
                (∑ i : Fin M, if i.val < a then X n k i w else 0) =
              ∑ i ∈ (Finset.univ.filter (fun i : Fin h => i.val < l - a)), Y i w := by
            calc
              _ = ∑ i ∈ (Finset.univ.filter (fun i : Fin M => a ≤ i.val ∧ i.val < l)),
                    X n k i w := by
                rw [← Finset.sum_sub_distrib, Finset.sum_filter]
                apply Finset.sum_congr rfl
                intro i _
                by_cases hi : i.val < a
                · have hi' : i.val < l := by omega
                  have hn' : ¬ a ≤ i.val := by omega
                  simp [hi, hi', hn']
                · have hi' : a ≤ i.val := by omega
                  simp [hi, hi']
              _ = _ := by
                symm
                refine Finset.sum_bij (fun i _ => e i) ?_ ?_ ?_ ?_
                · intro i hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  change a ≤ a + i.val ∧ a + i.val < l
                  omega
                · intro i _ i' _ hi
                  exact hemb (congrArg (fun v : Fin M => (⟨k, v⟩ : Σ k : Fin b, Fin (m n k))) hi)
                · intro i hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  refine ⟨⟨i.val - a, by omega⟩, ?_, ?_⟩
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    change i.val - a < l - a
                    omega
                  · apply Fin.ext
                    change a + (i.val - a) = i.val
                    omega
                · intro i _
                  rfl
          have hnonzero : m n k ≠ 0 := by exact Nat.ne_of_gt hMpos
          simp only [Z, if_neg hnonzero]
          rw [← mul_sub, hsum]
        have hsub : A n q eps k j.val ⊆
            {w : Omega | ∃ u : ℕ, u ≤ h ∧ eps * Real.sqrt (M : ℝ) <
              |∑ i ∈ (Finset.univ.filter (fun i : Fin h => i.val < u)), Y i w|} := by
          rintro w ⟨l, hal, hld, hw⟩
          change a ≤ l at hal
          change l ≤ d at hld
          change eps < |Z n k l w - Z n k a w| at hw
          rw [hdiff l hal hld w, abs_mul, abs_of_pos (inv_pos.mpr hsqrt)] at hw
          refine ⟨l - a, by omega, ?_⟩
          simpa only [mul_comm (Real.sqrt (M : ℝ)) eps] using (lt_inv_mul_iff₀ hsqrt).1 hw
        refine (measure_mono hsub).trans (hmax.trans (ENNReal.ofReal_le_ofReal ?_))
        have hfloorA : M * j.val < a * q + q := Nat.lt_div_mul_add hq
        have hfloorD : d * q ≤ M * (j.val + 1) := Nat.div_mul_le_self _ _
        have hfloorAR : (M : ℝ) * (j.val : ℝ) < (a : ℝ) * (q : ℝ) + (q : ℝ) := by
          exact_mod_cast hfloorA
        have hfloorDR : (d : ℝ) * (q : ℝ) ≤ (M : ℝ) * ((j.val : ℝ) + 1) := by
          exact_mod_cast hfloorD
        have hhcast : (h : ℝ) = (d : ℝ) - (a : ℝ) := Nat.cast_sub had
        have hhq : (h : ℝ) * (q : ℝ) ≤ 2 * (M : ℝ) := by
          have hmR : (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          rw [hhcast]
          nlinarith only [hfloorAR, hfloorDR, hmR]
        have hratio : (h : ℝ) / (M : ℝ) ≤ 2 / (q : ℝ) := by
          apply (div_le_div_iff₀ hMR hqR).2
          exact hhq
        have hpow : ((h : ℝ) / (M : ℝ)) ^ 2 ≤ (2 / (q : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hratio _
        have hs4 : Real.sqrt (M : ℝ) ^ 4 = (M : ℝ)^2 := by
          calc
            _ = (Real.sqrt (M : ℝ) ^ 2)^2 := by ring
            _ = _ := by rw [Real.sq_sqrt hMR.le]
        calc
          _ = (C / eps^4) * ((h : ℝ) / (M : ℝ))^2 := by
            rw [mul_pow, hs4]
            field_simp
            <;> ring
          _ ≤ (C / eps^4) * (2 / (q : ℝ))^2 :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by
            field_simp
            <;> ring
      rw [hE]
      refine (measure_iUnion_le _).trans ?_
      rw [tsum_fintype]
      refine (Finset.sum_le_sum (fun p _ => hcell p.1 p.2)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, ← ENNReal.ofReal_nsmul]
      apply ENNReal.ofReal_le_ofReal
      change (b * q) • (4 * C / ((q : ℝ)^2 * eps^4)) ≤
        4 * C * (b : ℝ) / ((q : ℝ) * eps^4)
      rw [nsmul_eq_mul, Nat.cast_mul]
      apply le_of_eq
      field_simp
      <;> ring
    refine ⟨hfixed, ?_⟩
    intro eps delta heps _ q0 hq0 hdelta q hq
    have hqpos : 0 < q := by omega
    have hq0pos : 0 < (q0 : ℝ) := by exact_mod_cast (show 0 < q0 by omega)
    have hcast : (q0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hle : bound C q eps ≤ bound C q0 eps := by
      change 4 * C * (b : ℝ) / ((q : ℝ) * eps ^ 4) ≤
        4 * C * (b : ℝ) / ((q0 : ℝ) * eps ^ 4)
      have hC0 : 0 ≤ C := by linarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hcast (by positivity))
    have hm' : ∀ᶠ n in atTop, ∀ k : Fin b, q ≤ m n k :=
      eventually_all.2 fun k => tendsto_atTop.1 (hm k) q
    filter_upwards [eventually_ge_atTop (1 : ℕ), hm'] with n hn hqn
    exact (hfixed n q eps (by omega) hqpos heps hqn).trans
      (ENNReal.ofReal_le_ofReal (hle.trans hdelta))
  /- @proof-region region.target-node.session.6625e47797f777f6 end -/

end Statlib.Imported

