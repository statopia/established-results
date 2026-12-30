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
theorem indep_prefix_abs_chernoff_64bbc60d : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (P : ProbabilityMeasure Omega) (m : ℕ) (Y : Fin m → Omega → ℝ)
    (hMeas : ∀ i : Fin m, Measurable (Y i))
    (hIndep : iIndepFun Y (P : Measure Omega))
    (tau K : ℝ) (hTau : 0 < tau)
    (hMean : ∀ i : Fin m, (∫ w, Y i w ∂(P : Measure Omega)) = 0)
    (hExpInt : ∀ (i : Fin m) (sigma : ℝ), sigma = -1 ∨ sigma = 1 →
      Integrable (fun w : Omega => Real.exp (sigma * tau * Y i w)) (P : Measure Omega))
    (hLogExp : ∀ (i : Fin m) (sigma : ℝ), sigma = -1 ∨ sigma = 1 →
      Real.log (∫ w, Real.exp (sigma * tau * Y i w) ∂(P : Measure Omega)) ≤ K)
    (y : ℝ),
    (P : Measure Omega) {w : Omega | ∃ k : ℕ, k ≤ m ∧
      y < |(Finset.univ.filter (fun i : Fin m => i.val < k)).sum (fun i : Fin m => Y i w)|} ≤
      ENNReal.ofReal (2 * Real.exp (-tau * y + (m : ℝ) * K)) := by
  /- @proof-region region.target-node.session.5296ecb2660701dd begin -/
  classical
  intro Omega _ P m Y hMeas hIndep tau K hTau hMean hExpInt hLogExp y
  let μ : Measure Omega := P
  have hYint (i : Fin m) : Integrable (Y i) μ := by
    have hp := hExpInt i 1 (Or.inr rfl)
    have hn := hExpInt i (-1) (Or.inl rfl)
    have hi := (hp.add hn).const_mul tau⁻¹
    refine hi.mono (hMeas i).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    change ‖Y i w‖ ≤ ‖tau⁻¹ * (Real.exp (1 * tau * Y i w) +
      Real.exp (-1 * tau * Y i w))‖
    have hpos := Real.exp_pos (tau * Y i w)
    have hneg := Real.exp_pos (-(tau * Y i w))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (inv_nonneg.mpr hTau.le) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))]
    rw [one_mul, neg_one_mul, neg_mul, mul_comm tau⁻¹, ← div_eq_mul_inv]
    apply (le_div_iff₀ hTau).2
    rw [mul_comm |Y i w| tau]
    by_cases hw : 0 ≤ Y i w
    · rw [abs_of_nonneg hw]
      linarith [Real.add_one_le_exp (tau * Y i w)]
    · rw [abs_of_neg (lt_of_not_ge hw)]
      rw [mul_neg]
      linarith [Real.add_one_le_exp (-(tau * Y i w))]
  have hMom (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) (i : Fin m) :
      1 ≤ (∫ w, Real.exp (σ * tau * Y i w) ∂μ) ∧
      (∫ w, Real.exp (σ * tau * Y i w) ∂μ) ≤ Real.exp K := by
    have hi := (hYint i).const_mul (σ * tau)
    have he : Integrable (fun w => Real.exp (σ * tau * Y i w)) μ := hExpInt i σ hσ
    have hle := integral_mono (hi.add (integrable_const (1 : ℝ))) he
      (fun w => Real.add_one_le_exp (σ * tau * Y i w))
    have hl : 1 ≤ (∫ w, Real.exp (σ * tau * Y i w) ∂μ) := by
      simpa [integral_add hi (integrable_const (1 : ℝ)), integral_const_mul, hMean i, μ] using hle
    refine ⟨hl, ?_⟩
    rw [← Real.exp_log (zero_lt_one.trans_le hl)]
    exact Real.exp_le_exp.mpr (hLogExp i σ hσ)
  let S (s : Finset (Fin m)) (w : Omega) := ∑ i ∈ s, Y i w
  let E (σ : ℝ) (s : Finset (Fin m)) (w : Omega) := Real.exp (σ * tau * S s w)
  let M (σ : ℝ) (i : Fin m) := ∫ w, Real.exp (σ * tau * Y i w) ∂μ
  have hS (s : Finset (Fin m)) : Measurable (S s) := by
    unfold S
    fun_prop
  have hE (σ : ℝ) (s : Finset (Fin m)) : Measurable (E σ s) := by
    unfold E
    fun_prop
  have hProd (σ : ℝ) (s : Finset (Fin m)) : (∫ w, E σ s w ∂μ) = ∏ i ∈ s, M σ i := by
    have hi : iIndepFun (fun i : ↥s => Y i.val) μ :=
      hIndep.precomp Subtype.val_injective
    have hf : Measurable (fun x : ℝ => Real.exp (σ * tau * x)) := by fun_prop
    have hp := hi.integral_fun_prod_comp
      (f := fun _ (x : ℝ) => Real.exp (σ * tau * x))
      (fun i => (hMeas i.val).aemeasurable) (fun _ => hf.aestronglyMeasurable)
    have he (w : Omega) : E σ s w = ∏ i : ↥s, Real.exp (σ * tau * Y i.val w) := by
      unfold E S
      rw [Finset.mul_sum, Real.exp_sum]
      exact (Finset.prod_attach s _).symm
    simp_rw [he]
    exact hp.trans (Finset.prod_attach s (M σ))
  have hELower (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) (s : Finset (Fin m)) :
      1 ≤ ∫ w, E σ s w ∂μ := by
    rw [hProd]
    simpa using (Finset.prod_le_prod (s := s) (f := fun _ => (1 : ℝ)) (g := M σ)
      (fun _ _ => zero_le_one) (fun i _ => (hMom σ hσ i).1))
  have hEInt (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) (s : Finset (Fin m)) :
      Integrable (E σ s) μ := by
    by_contra hn
    have hl := hELower σ hσ s
    rw [integral_undef hn] at hl
    norm_num at hl
  have hEUpper (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) :
      (∫ w, E σ Finset.univ w ∂μ) ≤ Real.exp ((m : ℝ) * K) := by
    rw [hProd]
    calc
      _ ≤ ∏ _i : Fin m, Real.exp K := Finset.prod_le_prod
        (fun i _ => zero_le_one.trans (hMom σ hσ i).1) (fun i _ => (hMom σ hσ i).2)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  let I (k : ℕ) : Finset (Fin m) := Finset.univ.filter (fun i => i.val < k)
  let X (s : Finset (Fin m)) (w : Omega) (i : ↥s) := Y i.val w
  let T (s : Finset (Fin m)) (x : ↥s → ℝ) := ∑ i, x i
  let U (k l : ℕ) (x : ↥(I k) → ℝ) := ∑ i ∈ Finset.univ.filter (fun i : ↥(I k) => i.val.val < l), x i
  have hX (s : Finset (Fin m)) : Measurable (X s) := by
    unfold X
    fun_prop
  have hT (s : Finset (Fin m)) : Measurable (T s) := by
    unfold T
    fun_prop
  have hU (k l : ℕ) : Measurable (U k l) := by
    unfold U
    fun_prop
  have hTX (s : Finset (Fin m)) (w : Omega) : T s (X s w) = S s w :=
    Finset.sum_attach s (fun i => Y i w)
  have hUX (k l : ℕ) (hl : l ≤ k) (w : Omega) : U k l (X (I k) w) = S (I l) w := by
    unfold U
    rw [Finset.sum_filter]
    change (∑ i ∈ (I k).attach, (fun j : Fin m => if j.val < l then Y j w else 0) i.val) = _
    rw [Finset.sum_attach (I k) (fun j : Fin m => if j.val < l then Y j w else 0), ← Finset.sum_filter]
    unfold S
    congr 1
    ext i
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  let C (σ : ℝ) : Set Omega := {w | ∃ k : ℕ, k ≤ m ∧ y < σ * S (I k) w}
  have hSigned (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) :
      μ (C σ) ≤ ENNReal.ofReal (Real.exp (-tau * y + (m : ℝ) * K)) := by
    let B (k : ℕ) : Set (↥(I k) → ℝ) := {x | y < σ * T (I k) x} ∩
      ⋂ l : Fin k, {x | σ * U k l.val x ≤ y}
    let A (k : ℕ) : Set Omega := X (I k) ⁻¹' B k
    have hB (k : ℕ) : MeasurableSet (B k) :=
      (measurableSet_lt measurable_const (measurable_const.mul (hT (I k)))).inter
        (MeasurableSet.iInter fun l => measurableSet_le (measurable_const.mul (hU k l.val)) measurable_const)
    have hA (k : ℕ) : MeasurableSet (A k) := hX (I k) (hB k)
    have hAmem (k : ℕ) (w : Omega) : w ∈ A k ↔
        y < σ * S (I k) w ∧ ∀ l : Fin k, σ * S (I l.val) w ≤ y := by
      simp only [A, B, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter,
        hTX, hUX k _ (Nat.le_of_lt (Fin.isLt _))]
    have hDisj (j k : ℕ) (hne : j ≠ k) (w : Omega) (hj : w ∈ A j) (hk : w ∈ A k) : False := by
      have hj' := (hAmem j w).1 hj
      have hk' := (hAmem k w).1 hk
      rcases lt_or_gt_of_ne hne with h | h
      · exact (not_lt_of_ge (hk'.2 ⟨j, h⟩)) hj'.1
      · exact (not_lt_of_ge (hj'.2 ⟨k, h⟩)) hk'.1
    have hCover (w : Omega) : w ∈ C σ ↔ ∃ k ∈ Finset.range (m + 1), w ∈ A k := by
      constructor
      · intro hw
        change ∃ k : ℕ, k ≤ m ∧ y < σ * S (I k) w at hw
        obtain ⟨k, hkm, hk⟩ := hw
        have hex : ∃ l : ℕ, y < σ * S (I l) w := ⟨k, hk⟩
        have hbound : Nat.find hex ≤ k := Nat.find_min' hex hk
        refine ⟨Nat.find hex, Finset.mem_range.mpr (by omega), (hAmem _ _).2 ⟨Nat.find_spec hex, ?_⟩⟩
        intro l
        exact le_of_not_gt (Nat.find_min hex l.isLt)
      · rintro ⟨k, hk, hw⟩
        have hkm := Finset.mem_range.mp hk
        exact ⟨k, by omega, ((hAmem k w).1 hw).1⟩
    have hC : C σ = ⋃ k ∈ Finset.range (m + 1), A k := by
      ext w
      rw [hCover]
      simp only [Set.mem_iUnion, exists_prop]
    have hPair : (↑(Finset.range (m + 1)) : Set ℕ).PairwiseDisjoint A := by
      intro j _ k _ hjk
      exact Set.disjoint_left.mpr fun _ hj hk => hDisj j k hjk _ hj hk
    let R (k : ℕ) := Finset.univ \ I k
    have hFactor (k : ℕ) :
        (∫ w, (A k).indicator (E σ Finset.univ) w ∂μ) =
          (∫ w, (A k).indicator (E σ (I k)) w ∂μ) * ∫ w, E σ (R k) w ∂μ := by
      let f : (↥(I k) → ℝ) → ℝ := (B k).indicator fun x => Real.exp (σ * tau * T (I k) x)
      let g : (↥(R k) → ℝ) → ℝ := fun x => Real.exp (σ * tau * T (R k) x)
      have hf : Measurable f := by
        apply Measurable.indicator _ (hB k)
        fun_prop
      have hg : Measurable g := by
        unfold g
        fun_prop
      have hd : Disjoint (I k) (R k) := by simp [R, Finset.disjoint_left]
      have hi : IndepFun (f ∘ X (I k)) (g ∘ X (R k)) μ :=
        (iIndepFun.indepFun_finset (I k) (R k) hd hIndep hMeas).comp hf hg
      have hfx : f ∘ X (I k) = (A k).indicator (E σ (I k)) := by
        funext w
        by_cases hw : w ∈ A k
        · have hw' : X (I k) w ∈ B k := hw
          simp [f, hw, hw', hTX, E]
        · have hw' : X (I k) w ∉ B k := hw
          simp [f, hw, hw']
      have hgx : g ∘ X (R k) = E σ (R k) := by
        funext w
        simp [g, hTX, E]
      have hp := hi.integral_mul_eq_mul_integral (hf.comp (hX _)).aestronglyMeasurable
        (hg.comp (hX _)).aestronglyMeasurable
      rw [hfx, hgx] at hp
      have hmul : (A k).indicator (E σ (I k)) * E σ (R k) =
          (A k).indicator (E σ Finset.univ) := by
        funext w
        change (A k).indicator (E σ (I k)) w * E σ (R k) w = _
        by_cases hw : w ∈ A k
        · simp only [Set.indicator_of_mem hw, E, ← Real.exp_add]
          have hs : S (R k) w + S (I k) w = S Finset.univ w :=
            Finset.sum_sdiff (Finset.subset_univ _)
          congr 1
          rw [← hs]
          ring
        · simp [hw]
      rwa [hmul] at hp
    let c := Real.exp (tau * y)
    have hc : 0 < c := Real.exp_pos _
    have hLocal (k : ℕ) : c * μ.real (A k) ≤ ∫ w in A k, E σ Finset.univ w ∂μ := by
      have hPoint : (A k).indicator (fun _ => c) ≤ (A k).indicator (E σ (I k)) := by
        intro w
        by_cases hw : w ∈ A k
        · simp only [Set.indicator_of_mem hw]
          have hlt := ((hAmem k w).1 hw).1
          have hmul := mul_le_mul_of_nonneg_left hlt.le hTau.le
          apply Real.exp_le_exp.mpr
          change tau * y ≤ σ * tau * S (I k) w
          simpa only [mul_left_comm tau σ, mul_assoc] using hmul
        · simp [hw]
      have hl := integral_mono ((integrable_const c).indicator (hA k))
        ((hEInt σ hσ (I k)).indicator (hA k)) hPoint
      have hn : 0 ≤ (∫ w, (A k).indicator (E σ (I k)) w ∂μ) := by
        apply integral_nonneg
        intro w
        by_cases hw : w ∈ A k
        · rw [Set.indicator_of_mem hw]
          exact (Real.exp_pos _).le
        · simp [hw]
      have hl' : c * μ.real (A k) ≤ (∫ w, (A k).indicator (E σ (I k)) w ∂μ) := by
        rw [integral_indicator (hA k), integral_const, smul_eq_mul, measureReal_def,
          Measure.restrict_apply_univ, ← measureReal_def, mul_comm] at hl
        exact hl
      rw [← integral_indicator (hA k), hFactor]
      calc
        _ ≤ (∫ w, (A k).indicator (E σ (I k)) w ∂μ) := hl'
        _ ≤ _ := le_mul_of_one_le_right hn (hELower σ hσ (R k))
    have hs : c * μ.real (C σ) ≤ Real.exp ((m : ℝ) * K) := by
      rw [hC, measureReal_biUnion_finset hPair (fun k _ => hA k) (fun k _ => measure_ne_top μ (A k)),
        Finset.mul_sum]
      calc
        _ ≤ ∑ k ∈ Finset.range (m + 1), ∫ w in A k, E σ Finset.univ w ∂μ :=
          Finset.sum_le_sum (fun k _ => hLocal k)
        _ = ∫ w in ⋃ k ∈ Finset.range (m + 1), A k, E σ Finset.univ w ∂μ :=
          (integral_biUnion_finset _ (fun k _ => hA k) hPair
            (fun _ _ => (hEInt σ hσ Finset.univ).integrableOn)).symm
        _ ≤ ∫ w, E σ Finset.univ w ∂μ :=
          setIntegral_le_integral (hEInt σ hσ Finset.univ)
            (Filter.Eventually.of_forall fun w => (Real.exp_pos _).le)
        _ ≤ _ := hEUpper σ hσ
    rw [← ofReal_measureReal (measure_ne_top μ (C σ))]
    apply ENNReal.ofReal_le_ofReal
    rw [show -tau * y + (m : ℝ) * K = (m : ℝ) * K - tau * y by ring, Real.exp_sub]
    exact (le_div_iff₀ hc).2 (by rwa [mul_comm])
  have hUnion : {w : Omega | ∃ k : ℕ, k ≤ m ∧ y < |S (I k) w|} ⊆ C 1 ∪ C (-1) := by
    rintro w ⟨k, hk, hw⟩
    rcases lt_abs.mp hw with hp | hn
    · exact Or.inl ⟨k, hk, by simpa only [one_mul] using hp⟩
    · exact Or.inr ⟨k, hk, by simpa only [neg_one_mul] using hn⟩
  change μ {w : Omega | ∃ k : ℕ, k ≤ m ∧ y < |S (I k) w|} ≤ _
  calc
    _ ≤ μ (C 1 ∪ C (-1)) := measure_mono hUnion
    _ ≤ μ (C 1) + μ (C (-1)) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-tau * y + (m : ℝ) * K)) +
        ENNReal.ofReal (Real.exp (-tau * y + (m : ℝ) * K)) :=
      add_le_add (hSigned 1 (Or.inr rfl)) (hSigned (-1) (Or.inl rfl))
    _ = _ := by rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  /- @proof-region region.target-node.session.5296ecb2660701dd end -/

end Statlib.Imported

