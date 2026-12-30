import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base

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
theorem finite_window_mgf_maximal_29f317f9 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (Y : Fin n → Ω → ℝ)
    (hMeas : ∀ i : Fin n, Measurable (Y i))
    (hIndep : iIndepFun Y μ)
    (a h : ℕ) (hWindow : a + h ≤ n)
    (t q x : ℝ) (ht : 0 < t) (hq : 0 ≤ q)
    (hMgf : ∀ (i : Fin n) (s : ℝ), s = -1 ∨ s = 1 →
      Integrable (fun w : Ω => Real.exp (s * t * Y i w)) μ ∧
      (∫ w : Ω, Real.exp (s * t * Y i w) ∂μ) ≤ Real.exp q),
    let T : ℕ → Ω → ℝ := fun k w =>
      ∑ i : Fin n, if a ≤ i.val ∧ i.val < a + k then Y i w else 0
    let E : Set Ω := {w : Ω | ∃ k : ℕ, k ≤ h ∧ x < |T k w|}
    let bound : ℝ≥0∞ := ENNReal.ofReal (2 * Real.exp ((h : ℝ) * q - t * x))
    MeasurableSet E ∧ μ E ≤ bound ∧ μ {w : Ω | x < |T h w|} ≤ bound := by
  /- @proof-region region.target-node.session.708da9dba2bfac8b begin -/
  classical
  intro Ω mΩ μ mμ n Y hMeas hIndep a h hWindow t q x ht hq hMgf T E bound
  let P (k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => a ≤ i.val ∧ i.val < a + k)
  have memP (k : ℕ) (i : Fin n) : i ∈ P k ↔ a ≤ i.val ∧ i.val < a + k := by simp [P]
  have monoP {j k : ℕ} (hjk : j ≤ k) : P j ⊆ P k := by
    intro i hi
    have hi' := (memP j i).mp hi
    exact (memP k i).mpr ⟨hi'.1, lt_of_lt_of_le hi'.2 (by omega)⟩
  have eqT (k : ℕ) (w : Ω) : T k w = ∑ i ∈ P k, Y i w := by
    simp [T, P, Finset.sum_filter]
  have measT (k : ℕ) : Measurable (T k) := by
    simp only [funext (eqT k)]
    fun_prop
  let C (s : ℝ) : Set Ω := {w | ∃ k : ℕ, k ≤ h ∧ x < s * T k w}
  have measC (s : ℝ) : MeasurableSet (C s) := by
    have he : C s = ⋃ k : Fin (h+1), {w : Ω | x < s * T k w} := by
      ext w
      simp only [C, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨k, hk, hw⟩
        exact ⟨⟨k, by omega⟩, hw⟩
      · rintro ⟨k, hw⟩
        exact ⟨k, by have := k.isLt; omega, hw⟩
    rw [he]
    exact MeasurableSet.iUnion (fun k => measurableSet_lt measurable_const (measurable_const.mul (measT k)))
  have signed (s : ℝ) (hs : s = -1 ∨ s = 1) :
      μ (C s) ≤ ENNReal.ofReal (Real.exp ((h : ℝ) * q - t * x)) := by
    let d (i : Fin n) : ℝ := ∫ w, Real.exp (s * t * Y i w) ∂μ
    have hd (i : Fin n) : 0 < d i := by
      apply (integral_pos_iff_support_of_nonneg (fun w => Real.exp_nonneg _) (hMgf i s hs).1).2
      have hsup : Function.support (fun w : Ω => Real.exp (s * t * Y i w)) = Set.univ := by
        ext w
        simp [Function.support]
      rw [hsup]
      simp
    let g (i : Fin n) (y : ℝ) := Real.exp (s * t * y) / d i
    have mg (i : Fin n) : Measurable (g i) := by dsimp [g]; fun_prop
    have hg (i : Fin n) : ∫ w, g i (Y i w) ∂μ = 1 := by
      change ∫ w, Real.exp (s * t * Y i w) / d i ∂μ = 1
      rw [integral_div]
      exact div_self (hd i).ne'
    let L (S : Finset (Fin n)) (w : Ω) : ℝ := ∏ i ∈ S, g i (Y i w)
    have mL (S : Finset (Fin n)) : Measurable (L S) := by
      dsimp [L]
      fun_prop
    have posL (S : Finset (Fin n)) (w : Ω) : 0 < L S w :=
      Finset.prod_pos (fun i _ => div_pos (Real.exp_pos _) (hd i))
    have meanL (S : Finset (Fin n)) : ∫ w, L S w ∂μ = 1 := by
      have hsub : iIndepFun (fun i : S => Y i.val) μ := hIndep.precomp Subtype.val_injective
      simp only [L, Finset.prod_subtype S (fun _ => Iff.rfl)]
      rw [hsub.integral_fun_prod_comp (f := fun (i : S) => g i.val)
        (fun i => (hMeas i.val).aemeasurable) (fun i => (mg i.val).aestronglyMeasurable)]
      simp [hg]
    have intL (S : Finset (Fin n)) : Integrable (L S) μ := by
      by_contra hn
      have hz := integral_undef hn
      rw [meanL S] at hz
      norm_num at hz
    have cardP (k : ℕ) : (P k).card ≤ k := by
      calc
        (P k).card ≤ (Finset.range k).card := ?_
        _ = k := Finset.card_range k
      apply Finset.card_le_card_of_injOn (fun i : Fin n => i.val - a)
      · intro i hi
        have hm := (memP k i).mp hi
        apply Finset.mem_range.mpr
        change i.val - a < k
        omega
      · intro i hi j hj hij
        have hi' := ((memP k i).mp hi).1
        have hj' := ((memP k j).mp hj).1
        change i.val - a = j.val - a at hij
        exact Fin.val_injective (by omega)
    let B : ℝ := Real.exp (t * x - (h : ℝ) * q)
    have lower (k : ℕ) (hk : k ≤ h) (w : Ω) (hw : x < s * T k w) : B ≤ L (P k) w := by
      let D := ∏ i ∈ P k, d i
      have hD : 0 < D := Finset.prod_pos (fun i _ => hd i)
      have hD' : D ≤ Real.exp ((h : ℝ) * q) := calc
        D ≤ ∏ _i ∈ P k, Real.exp q := Finset.prod_le_prod (fun i _ => (hd i).le) (fun i _ => (hMgf i s hs).2)
        _ = Real.exp (((P k).card : ℝ) * q) := by rw [Finset.prod_const, Real.exp_nat_mul]
        _ ≤ Real.exp ((h : ℝ) * q) := by
          gcongr
          exact_mod_cast (cardP k).trans hk
      have hL : L (P k) w = Real.exp (t * (s * T k w)) / D := by
        rw [eqT, ← mul_assoc, mul_comm t s, Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_div_distrib _ _
      rw [hL, le_div_iff₀ hD]
      calc
        B * D ≤ B * Real.exp ((h : ℝ) * q) := mul_le_mul_of_nonneg_left hD' (Real.exp_nonneg _)
        _ = Real.exp (t * x) := by dsimp [B]; rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (t * (s * T k w)) := by gcongr
    let F (k : ℕ) : Set Ω := {w | x < s * T k w ∧ ∀ j < k, ¬ x < s * T j w}
    have mF (k : ℕ) : MeasurableSet (F k) := by
      have hh : F k = {w | x < s * T k w} ∩ ⋂ j : Fin k, {w | x < s * T j w}ᶜ := by
        ext w
        simp only [F, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff]
        exact and_congr_right (fun _ => ⟨fun H j => H j j.isLt, fun H j hj => H ⟨j, hj⟩⟩)
      rw [hh]
      exact (measurableSet_lt measurable_const (measurable_const.mul (measT k))).inter
        (MeasurableSet.iInter fun j => (measurableSet_lt measurable_const (measurable_const.mul (measT j))).compl)
    have uniqF (w : Ω) {j k : ℕ} (hj : w ∈ F j) (hk : w ∈ F k) : j = k := by
      rcases lt_trichotomy j k with hlt | heq | hgt
      · exact (hk.2 j hlt hj.1).elim
      · exact heq
      · exact (hj.2 k hgt hk.1).elim
    have existsF (w : Ω) (hw : w ∈ C s) : ∃ k ≤ h, w ∈ F k := by
      have he : ∃ j : ℕ, j ≤ h ∧ x < s * T j w := hw
      have hf := Nat.find_spec he
      refine ⟨Nat.find he, hf.1, hf.2, ?_⟩
      intro j hj hc
      exact (not_le_of_gt hj) (Nat.find_min' he ⟨hj.le.trans hf.1, hc⟩)
    have factor (k : ℕ) (hk : k ≤ h) :
        (∫ w, (F k).indicator (L (P h)) w ∂μ) = ∫ w, (F k).indicator (L (P k)) w ∂μ := by
      let R := P h \ P k
      let A (j : ℕ) (z : P k → ℝ) : ℝ := ∑ i ∈ P j, if hi : i ∈ P k then z ⟨i, hi⟩ else 0
      have mA (j : ℕ) : Measurable (A j) := by
        dsimp only [A]
        have hh (i : Fin n) : Measurable (fun z : P k → ℝ => if hi : i ∈ P k then z ⟨i, hi⟩ else 0) := by
          by_cases hi : i ∈ P k
          · simpa only [dif_pos hi] using (measurable_pi_apply (⟨i, hi⟩ : P k))
          · simp only [dif_neg hi]; exact measurable_const
        fun_prop
      have eqA (j : ℕ) (hj : j ≤ k) (w : Ω) : A j (fun i => Y i.val w) = T j w := by
        rw [eqT]
        apply Finset.sum_congr rfl
        intro i hi
        exact dif_pos (monoP hj hi)
      let G : Set (P k → ℝ) := {z | x < s * A k z} ∩ ⋂ j : Fin k, {z | x < s * A j z}ᶜ
      have mG : MeasurableSet G :=
        (measurableSet_lt measurable_const (measurable_const.mul (mA k))).inter
          (MeasurableSet.iInter fun j => (measurableSet_lt measurable_const (measurable_const.mul (mA j))).compl)
      have eqG (w : Ω) : (fun i : P k => Y i.val w) ∈ G ↔ w ∈ F k := by
        simp only [G, F, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff,
          eqA k le_rfl w, eqA _ (Fin.isLt _).le w]
        constructor
        · rintro ⟨hh, H⟩
          exact ⟨hh, fun j hj => by simpa only [eqA j hj.le w] using H ⟨j, hj⟩⟩
        · rintro ⟨hh, H⟩
          exact ⟨hh, fun j => by simpa only [eqA j j.isLt.le w] using H j j.isLt⟩
      let Q (S : Finset (Fin n)) (z : S → ℝ) : ℝ := ∏ i : S, g i.val (z i)
      have mQ (S : Finset (Fin n)) : Measurable (Q S) := by
        dsimp only [Q]
        have hh (i : S) : Measurable (fun z : S → ℝ => g i.val (z i)) := (mg i.val).comp (measurable_pi_apply i)
        fun_prop
      have eqQ (S : Finset (Fin n)) (w : Ω) : Q S (fun i => Y i.val w) = L S w :=
        (Finset.prod_subtype S (fun _ => Iff.rfl) (fun i => g i (Y i w))).symm
      have Hind := iIndepFun.indepFun_finset (P k) R Finset.disjoint_sdiff hIndep hMeas
      have Hind' := Hind.comp ((mQ (P k)).indicator mG) (mQ R)
      have heq : ((F k).indicator (L (P k))) ⟂ᵢ[μ] L R := by
        convert Hind' using 1
        · funext w
          by_cases hw : w ∈ F k
          · have hw' := (eqG w).2 hw
            simp [Function.comp_apply, hw, hw', eqQ]
          · have hw' : (fun i : P k => Y i.val w) ∉ G := fun hh => hw ((eqG w).1 hh)
            simp [Function.comp_apply, hw, hw']
        · exact (funext (eqQ R)).symm
      have hsplit (w : Ω) : L (P k) w * L R w = L (P h) w := by
        rw [mul_comm]
        exact Finset.prod_sdiff (monoP hk)
      calc
        (∫ w, (F k).indicator (L (P h)) w ∂μ) =
            ∫ w, ((F k).indicator (L (P k)) * L R) w ∂μ := by
              apply integral_congr_ae
              filter_upwards with w
              by_cases hw : w ∈ F k <;> simp [Pi.mul_apply, hw, hsplit]
        _ = (∫ w, (F k).indicator (L (P k)) w ∂μ) * (∫ w, L R w ∂μ) :=
          heq.integral_mul ((mL (P k)).indicator (mF k)).aestronglyMeasurable (mL R).aestronglyMeasurable
        _ = _ := by rw [meanL, mul_one]
    let K := Finset.range (h + 1)
    let f (k : ℕ) := (F k).indicator (L (P k))
    let gEnd (k : ℕ) := (F k).indicator (L (P h))
    have intf (k : ℕ) : Integrable (f k) μ := (intL (P k)).indicator (mF k)
    have intEnd (k : ℕ) : Integrable (gEnd k) μ := (intL (P h)).indicator (mF k)
    have sumEnd (w : Ω) : ∑ k ∈ K, gEnd k w ≤ L (P h) w := by
      by_cases hw : w ∈ C s
      · obtain ⟨k, hk, hwk⟩ := existsF w hw
        have hkK : k ∈ K := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single k]
        · simp [gEnd, hwk]
        · intro j _ hj
          have hwj : w ∉ F j := fun hmem => hj (uniqF w hmem hwk)
          simp [gEnd, hwj]
        · exact fun hn => (hn hkK).elim
      · have hz : ∑ k ∈ K, gEnd k w = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk' := Finset.mem_range.mp hk
          have hwk : w ∉ F k := fun hm => hw ⟨k, by omega, hm.1⟩
          simp [gEnd, hwk]
        rw [hz]
        exact (posL _ _).le
    have sumStart (w : Ω) : (C s).indicator (fun _ => B) w ≤ ∑ k ∈ K, f k w := by
      by_cases hw : w ∈ C s
      · obtain ⟨k, hk, hwk⟩ := existsF w hw
        have hkK : k ∈ K := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single k]
        · simpa [hw, f, hwk] using lower k hk w hwk.1
        · intro j _ hj
          have hwj : w ∉ F j := fun hmem => hj (uniqF w hmem hwk)
          simp [f, hwj]
        · exact fun hn => (hn hkK).elim
      · simp only [Set.indicator_of_notMem hw]
        apply Finset.sum_nonneg
        intro k _
        by_cases hwk : w ∈ F k
        · simpa [f, hwk] using (posL (P k) w).le
        · simp [f, hwk]
    have hB : μ.real (C s) * B ≤ 1 := calc
      μ.real (C s) * B = ∫ w, (C s).indicator (fun _ => B) w ∂μ := by
        rw [integral_indicator_const B (measC s), smul_eq_mul]
      _ ≤ ∫ w, ∑ k ∈ K, f k w ∂μ :=
        integral_mono ((integrable_const B).indicator (measC s))
          (integrable_finset_sum K (fun k _ => intf k)) sumStart
      _ = ∫ w, ∑ k ∈ K, gEnd k w ∂μ := by
        rw [integral_finset_sum K (fun k _ => intf k), integral_finset_sum K (fun k _ => intEnd k)]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        exact (factor k (by omega)).symm
      _ ≤ ∫ w, L (P h) w ∂μ :=
        integral_mono (integrable_finset_sum K (fun k _ => intEnd k)) (intL (P h)) sumEnd
      _ = 1 := meanL (P h)
    have hreal : μ.real (C s) ≤ Real.exp ((h : ℝ) * q - t * x) := by
      have hpos : 0 < B := Real.exp_pos _
      have hdiv : μ.real (C s) ≤ 1 / B := (le_div_iff₀ hpos).mpr hB
      rw [one_div, show B⁻¹ = Real.exp ((h : ℝ) * q - t * x) by
        dsimp [B]; rw [← Real.exp_neg]; congr 1; ring] at hdiv
      exact hdiv
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ (C s))] using
      ENNReal.ofReal_le_ofReal hreal
  have he : E = C (-1) ∪ C 1 := by
    ext w
    simp only [E, C, Set.mem_union, Set.mem_setOf_eq, neg_one_mul, one_mul, lt_abs]
    aesop
  have hb : μ E ≤ bound := by
    rw [he]
    calc
      μ (C (-1) ∪ C 1) ≤ μ (C (-1)) + μ (C 1) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp ((h : ℝ) * q - t * x)) +
          ENNReal.ofReal (Real.exp ((h : ℝ) * q - t * x)) :=
        add_le_add (signed (-1) (Or.inl rfl)) (signed 1 (Or.inr rfl))
      _ = bound := by simp [bound, two_mul]
  refine ⟨he ▸ (measC (-1)).union (measC 1), hb, ?_⟩
  have hsub : {w : Ω | x < |T h w|} ⊆ E := by
    intro w hw
    exact ⟨h, le_rfl, hw⟩
  exact (measure_mono hsub).trans hb
  /- @proof-region region.target-node.session.708da9dba2bfac8b end -/

end Statlib.Imported

