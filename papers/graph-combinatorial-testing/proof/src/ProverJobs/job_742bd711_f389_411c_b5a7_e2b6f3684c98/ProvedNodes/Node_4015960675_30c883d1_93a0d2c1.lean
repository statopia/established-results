import Lean
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Vocabulary
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Base
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.ProvedNodes.Node_3439363468_d184fadf_617d3ee9

namespace PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

set_option autoImplicit false in
theorem clique_gaussian_midpoint_risk_bounds_30c883d1 : ∀ (m k : ℕ) (mu : ℝ),
    let n : ℝ := (m.choose 2 : ℝ)
    let K : ℝ := (k.choose 2 : ℝ)
    let sumTest : CliqueObs m → Bool := fun y =>
      @decide (mu * K / 2 < ∑ e : CliqueEdge m, y e) (Classical.propDecidable _)
    let outlierTest : CliqueObs m → Bool := fun y =>
      @decide (∃ e : CliqueEdge m, mu / 2 < y e) (Classical.propDecidable _)
    let scanTest : CliqueObs m → Bool := fun y =>
      @decide (∃ S : Finset (Fin m), S.card = k ∧
        mu * K / 2 <
          ∑ e ∈ Finset.univ.filter (fun e : CliqueEdge m => e.val.1 ∈ S ∧ e.val.2 ∈ S), y e)
        (Classical.propDecidable _)
    Measurable sumTest ∧ Measurable outlierTest ∧ Measurable scanTest ∧
      (2 ≤ m → 2 ≤ k → k ≤ m → 0 < mu →
        cliqueRisk m k mu sumTest ≤ 2 * Real.exp (-(mu ^ (2 : ℕ) * K ^ (2 : ℕ)) / (8 * n)) ∧
        cliqueRisk m k mu outlierTest ≤ (n + 1) * Real.exp (-(mu ^ (2 : ℕ)) / 8) ∧
        cliqueRisk m k mu scanTest ≤ ((m : ℝ) ^ k + 1) * Real.exp (-(mu ^ (2 : ℕ) * K) / 8)) := by
  /- @proof-region region.target-node.session.bc2e2c91be7d61ee begin -/
  classical
  intro m k mu n K sumTest outlierTest scanTest
  let edges (S : Finset (Fin m)) : Finset (CliqueEdge m) :=
    Finset.univ.filter (fun e : CliqueEdge m => e.val.1 ∈ S ∧ e.val.2 ∈ S)
  have hmSum (s : Finset (CliqueEdge m)) :
      Measurable (fun y : CliqueObs m => ∑ e ∈ s, y e) :=
    s.measurable_sum (fun e _ => measurable_pi_apply e)
  have hmBool (p : CliqueObs m → Prop) (hp : MeasurableSet {y | p y}) :
      Measurable (fun y => @decide (p y) (Classical.propDecidable _)) := by
    intro t _
    rcases Set.preimage_boolIndicator {y | p y} t with h | h | h | h
    all_goals
      have he : (fun y => @decide (p y) (Classical.propDecidable _)) =
          ({y | p y} : Set (CliqueObs m)).boolIndicator := by
        funext y
        by_cases hy : p y <;> simp [Set.boolIndicator, hy]
      rw [he, h]
      first | exact MeasurableSet.univ | exact hp | exact hp.compl | exact MeasurableSet.empty
  have hSum : Measurable sumTest :=
    hmBool _ (measurableSet_lt measurable_const (hmSum Finset.univ))
  have hOut : Measurable outlierTest := by
    apply hmBool
    have he : {y : CliqueObs m | ∃ e : CliqueEdge m, mu / 2 < y e} =
        ⋃ e : CliqueEdge m, {y : CliqueObs m | mu / 2 < y e} := by
      ext y
      simp
    rw [he]
    exact MeasurableSet.iUnion (fun e => measurableSet_lt measurable_const (measurable_pi_apply e))
  have hScan : Measurable scanTest := by
    apply hmBool
    change MeasurableSet {y : CliqueObs m | ∃ S : Finset (Fin m),
      S.card = k ∧ mu * K / 2 < ∑ e ∈ edges S, y e}
    have he : {y : CliqueObs m | ∃ S : Finset (Fin m),
        S.card = k ∧ mu * K / 2 < ∑ e ∈ edges S, y e} =
        ⋃ S : Finset (Fin m), ({y : CliqueObs m | S.card = k} ∩
          {y : CliqueObs m | mu * K / 2 < ∑ e ∈ edges S, y e}) := by
      ext y
      simp
    rw [he]
    exact MeasurableSet.iUnion (fun S => (MeasurableSet.const (S.card = k)).inter
      (measurableSet_lt measurable_const (hmSum (edges S))))
  refine ⟨hSum, hOut, hScan, ?_⟩
  intro hm hk hkm hmu
  have heMem (S : Finset (Fin m)) (e : CliqueEdge m) :
      e ∈ edges S ↔ e.val.1 ∈ S ∧ e.val.2 ∈ S := by simp [edges]
  have heCard (S : Finset (Fin m)) : (edges S).card = S.card.choose 2 := by
    rw [← Finset.card_powersetCard]
    refine Finset.card_bij (fun e _ => {e.val.1, e.val.2}) ?_ ?_ ?_
    · intro e he
      obtain ⟨h₁, h₂⟩ := (heMem S e).mp he
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt e.property)⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact h₁
      · simpa only [Finset.mem_singleton.mp hv] using h₂
    · intro e _ f _ h
      change ({e.val.1, e.val.2} : Finset (Fin m)) = {f.val.1, f.val.2} at h
      apply Subtype.ext
      have h₁ : e.val.1 = f.val.1 ∨ e.val.1 = f.val.2 := by
        have : e.val.1 ∈ ({f.val.1, f.val.2} : Finset (Fin m)) := by rw [← h]; simp
        simpa only [Finset.mem_insert, Finset.mem_singleton] using this
      have h₂ : e.val.2 = f.val.1 ∨ e.val.2 = f.val.2 := by
        have : e.val.2 ∈ ({f.val.1, f.val.2} : Finset (Fin m)) := by rw [← h]; simp
        simpa only [Finset.mem_insert, Finset.mem_singleton] using this
      have hlt := e.property
      have hlt' := f.property
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact False.elim ((ne_of_lt hlt) (h₁.trans h₂.symm))
      · exact Prod.ext h₁ h₂
      · exact False.elim ((not_lt_of_ge (le_of_lt hlt')) (h₂ ▸ h₁ ▸ hlt))
      · exact False.elim ((ne_of_lt hlt) (h₁.trans h₂.symm))
    · intro A hA
      obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc
      have hu : u ∈ S := hsub (by simp)
      have hv : v ∈ S := hsub (by simp)
      rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨⟨(u, v), h⟩, (heMem _ _).mpr ⟨hu, hv⟩, rfl⟩
      · refine ⟨⟨(v, u), h⟩, (heMem _ _).mpr ⟨hv, hu⟩, ?_⟩
        ext w
        simp [or_comm]
  have hnCard : (Finset.univ : Finset (CliqueEdge m)).card = m.choose 2 := by
    simpa [edges] using heCard (Finset.univ : Finset (Fin m))
  have huNon : (Finset.univ : Finset (CliqueEdge m)).Nonempty :=
    Finset.card_pos.mp (hnCard.symm ▸ Nat.choose_pos hm)
  have hkNon (S : Finset (Fin m)) (hS : S.card = k) : (edges S).Nonempty := by
    apply Finset.card_pos.mp
    rw [heCard, hS]
    exact Nat.choose_pos hk
  let planted (p : Equiv.Perm (Fin m)) : Finset (Fin m) :=
    (Finset.univ.filter (fun v : Fin m => v.val < k)).map p.symm.toEmbedding
  have hpMem (p : Equiv.Perm (Fin m)) (v : Fin m) : v ∈ planted p ↔ (p v).val < k := by
    change v ∈ (Finset.univ.filter (fun w : Fin m => w.val < k)).map p.symm.toEmbedding ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨w, hw, he⟩
      change p.symm w = v at he
      have he' : p v = w := by rw [← he]; simp
      simpa [he'] using (Finset.mem_filter.mp hw).2
    · intro hv
      exact ⟨p v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, by simp⟩
  have hpCard (p : Equiv.Perm (Fin m)) : (planted p).card = k := by
    change ((Finset.univ.filter (fun v : Fin m => v.val < k)).map p.symm.toEmbedding).card = k
    rw [Finset.card_map, Fin.card_filter_val_lt]
    omega
  have hpEdge (p : Equiv.Perm (Fin m)) (e : CliqueEdge m) :
      e ∈ edges (planted p) ↔ cliquePlantedEdge k p e := by
    rw [heMem, hpMem, hpMem]
    rfl
  let b (p : Equiv.Perm (Fin m)) (e : CliqueEdge m) : ℝ :=
    if cliquePlantedEdge k p e then mu else 0
  have hPlantMean (p : Equiv.Perm (Fin m)) : ∑ e ∈ edges (planted p), b p e = mu * K := by
    calc
      _ = ∑ _e ∈ edges (planted p), mu :=
        Finset.sum_congr rfl (fun e he => if_pos ((hpEdge p e).mp he))
      _ = mu * K := by rw [Finset.sum_const, nsmul_eq_mul, heCard, hpCard, mul_comm]
  have hTotalMean (p : Equiv.Perm (Fin m)) : ∑ e : CliqueEdge m, b p e = mu * K := by
    rw [← hPlantMean p]
    simp only [edges, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e.val.1 ∈ planted p ∧ e.val.2 ∈ planted p
    · simp [he]
    · rw [if_neg he]
      exact if_neg (fun h => he ((heMem _ _).mp ((hpEdge p e).mpr h)))
  letI : IsProbabilityMeasure (cliqueNull m) := by unfold cliqueNull; infer_instance
  have hCondInst (p : Equiv.Perm (Fin m)) : IsProbabilityMeasure (cliqueConditional m k mu p) := by
    change IsProbabilityMeasure (Measure.pi (fun e : CliqueEdge m => gaussianReal (b p e) 1))
    infer_instance
  have hMix (A : Set (CliqueObs m)) (c : ℝ)
      (hA : ∀ p : Equiv.Perm (Fin m), (cliqueConditional m k mu p).real A ≤ c) :
      (cliqueAlternative m k mu).real A ≤ c := by
    let w := PMF.uniformOfFintype (Equiv.Perm (Fin m))
    have hw : ∑ p, w p = 1 := by simpa only [tsum_fintype] using w.tsum_coe
    have hfin (p : Equiv.Perm (Fin m)) : cliqueConditional m k mu p A ≠ ⊤ := by
      letI := hCondInst p
      exact (measure_lt_top _ _).ne
    have hweights : ∑ p, (w p).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun p _ => w.apply_ne_top p), hw]
      simp
    change (∑ p : Equiv.Perm (Fin m), w p • cliqueConditional m k mu p).real A ≤ c
    simp only [Measure.real, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum (fun p _ => ENNReal.mul_ne_top (w.apply_ne_top p) (hfin p))]
    calc
      _ = ∑ p, (w p).toReal * (cliqueConditional m k mu p).real A := by
        apply Finset.sum_congr rfl
        intro p _
        rw [ENNReal.toReal_mul]
        rfl
      _ ≤ ∑ p, (w p).toReal * c :=
        Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hA p) ENNReal.toReal_nonneg)
      _ = c := by rw [← Finset.sum_mul, hweights, one_mul]
  have hnPos : 0 < n := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hKPos : 0 < K := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hMid : 0 ≤ mu * K / 2 := by positivity
  have hHalf : 0 ≤ mu / 2 := by positivity
  have hUpper (s : Finset (CliqueEdge m)) (hs : s.Nonempty) (a : ℝ) (ha : 0 ≤ a) :
      (cliqueNull m).real {y | a < ∑ e ∈ s, y e} ≤ Real.exp (-(a ^ 2) / (2 * (s.card : ℝ))) := by
    have h := (gaussian_product_finset_sum_tails_d184fadf m (fun _ => 0) s hs a ha).1
    have h' : (cliqueNull m).real {y | a ≤ ∑ e ∈ s, y e} ≤
        Real.exp (-(a ^ 2) / (2 * (s.card : ℝ))) := by
      simpa [cliqueNull] using h
    refine (measureReal_mono (μ := cliqueNull m) (s₂ := {y | a ≤ ∑ e ∈ s, y e}) ?_).trans h'
    intro y hy
    change a < ∑ e ∈ s, y e at hy
    exact le_of_lt hy
  have hLower (p : Equiv.Perm (Fin m)) (s : Finset (CliqueEdge m))
      (hs : s.Nonempty) (a : ℝ) (ha : 0 ≤ a) :
      (cliqueConditional m k mu p).real {y | ∑ e ∈ s, y e ≤ (∑ e ∈ s, b p e) - a} ≤
        Real.exp (-(a ^ 2) / (2 * (s.card : ℝ))) :=
    (gaussian_product_finset_sum_tails_d184fadf m (b p) s hs a ha).2
  have hUnion {ι : Type} (s : Finset ι) (F : ι → Set (CliqueObs m)) (c : ℝ)
      (hF : ∀ i ∈ s, (cliqueNull m).real (F i) ≤ c) :
      (cliqueNull m).real (⋃ i ∈ s, F i) ≤ (s.card : ℝ) * c := by
    calc
      _ ≤ ∑ i ∈ s, (cliqueNull m).real (F i) := measureReal_biUnion_finset_le s F
      _ ≤ ∑ _i ∈ s, c := Finset.sum_le_sum hF
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  let cSum := Real.exp (-(mu ^ 2 * K ^ 2) / (8 * n))
  let cOut := Real.exp (-(mu ^ 2) / 8)
  let cScan := Real.exp (-(mu ^ 2 * K) / 8)
  have hexSum : Real.exp (-((mu * K / 2) ^ 2) / (2 * n)) = cSum := by
    dsimp [cSum]
    congr 1
    field_simp [ne_of_gt hnPos]
    <;> ring
  have hexOut : Real.exp (-((mu / 2) ^ 2) / (2 * (1 : ℝ))) = cOut := by
    dsimp [cOut]
    congr 1
    ring
  have hexScan : Real.exp (-((mu * K / 2) ^ 2) / (2 * K)) = cScan := by
    dsimp [cScan]
    congr 1
    field_simp [ne_of_gt hKPos]
    <;> ring
  have hSumTrue : {y | sumTest y = true} = {y : CliqueObs m | mu * K / 2 < ∑ e, y e} := by
    ext y
    simp [sumTest]
  have hSumFalse : {y | sumTest y = false} = {y : CliqueObs m | ∑ e, y e ≤ mu * K / 2} := by
    ext y
    simp [sumTest, decide_eq_false_iff_not]
  have hSumNull : (cliqueNull m).real {y | sumTest y = true} ≤ cSum := by
    rw [hSumTrue]
    have h := hUpper Finset.univ huNon (mu * K / 2) hMid
    rw [hnCard, hexSum] at h
    exact h
  have hSumAlt : (cliqueAlternative m k mu).real {y | sumTest y = false} ≤ cSum := by
    apply hMix
    intro p
    rw [hSumFalse]
    have h := hLower p Finset.univ huNon (mu * K / 2) hMid
    rw [hTotalMean, hnCard, hexSum] at h
    have heq : mu * K - mu * K / 2 = mu * K / 2 := by ring
    rwa [heq] at h
  have hOutTrue : {y | outlierTest y = true} =
      ⋃ e ∈ (Finset.univ : Finset (CliqueEdge m)), {y : CliqueObs m | mu / 2 < y e} := by
    ext y
    simp [outlierTest]
  have hOutNull : (cliqueNull m).real {y | outlierTest y = true} ≤ n * cOut := by
    rw [hOutTrue, ← show ((Finset.univ : Finset (CliqueEdge m)).card : ℝ) = n from congrArg (fun t : ℕ => (t : ℝ)) hnCard]
    apply hUnion
    intro e _
    have h := hUpper {e} (Finset.singleton_nonempty e) (mu / 2) hHalf
    simpa only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, hexOut] using h
  have hOutAlt : (cliqueAlternative m k mu).real {y | outlierTest y = false} ≤ cOut := by
    apply hMix
    intro p
    letI := hCondInst p
    obtain ⟨e, he⟩ := hkNon (planted p) (hpCard p)
    have hb : b p e = mu := if_pos ((hpEdge p e).mp he)
    have h := hLower p {e} (Finset.singleton_nonempty e) (mu / 2) hHalf
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, hexOut, hb] at h
    refine (measureReal_mono (μ := cliqueConditional m k mu p)
      (s₂ := {y : CliqueObs m | y e ≤ mu - mu / 2}) ?_).trans h
    intro y hy
    have hne : ¬ ∃ f : CliqueEdge m, mu / 2 < y f := decide_eq_false_iff_not.mp hy
    have hle : y e ≤ mu / 2 := le_of_not_gt (fun hgt => hne ⟨e, hgt⟩)
    change y e ≤ mu - mu / 2
    linarith
  let cand := (Finset.univ : Finset (Fin m)).powersetCard k
  have hCand (S : Finset (Fin m)) : S ∈ cand ↔ S.card = k := by simp [cand, Finset.mem_powersetCard]
  have hCandCount : (cand.card : ℝ) ≤ (m : ℝ) ^ k := by
    have h : cand.card ≤ m ^ k := by
      simpa [cand, Finset.card_powersetCard] using Nat.choose_le_pow m k
    exact_mod_cast h
  have hScanTrue : {y | scanTest y = true} =
      ⋃ S ∈ cand, {y : CliqueObs m | mu * K / 2 < ∑ e ∈ edges S, y e} := by
    ext y
    simp [scanTest, edges, hCand]
  have hScanNull : (cliqueNull m).real {y | scanTest y = true} ≤ (m : ℝ) ^ k * cScan := by
    rw [hScanTrue]
    refine (hUnion cand _ cScan ?_).trans (mul_le_mul_of_nonneg_right hCandCount (Real.exp_pos _).le)
    intro S hS
    have hS' := (hCand S).mp hS
    have h := hUpper (edges S) (hkNon S hS') (mu * K / 2) hMid
    rwa [heCard, hS', hexScan] at h
  have hScanAlt : (cliqueAlternative m k mu).real {y | scanTest y = false} ≤ cScan := by
    apply hMix
    intro p
    letI := hCondInst p
    have h := hLower p (edges (planted p)) (hkNon _ (hpCard p)) (mu * K / 2) hMid
    rw [hPlantMean, heCard, hpCard, hexScan] at h
    have heq : mu * K - mu * K / 2 = mu * K / 2 := by ring
    rw [heq] at h
    refine (measureReal_mono (μ := cliqueConditional m k mu p)
      (s₂ := {y : CliqueObs m | ∑ e ∈ edges (planted p), y e ≤ mu * K / 2}) ?_).trans h
    intro y hy
    have hne : ¬ ∃ S : Finset (Fin m), S.card = k ∧ mu * K / 2 < ∑ e ∈ edges S, y e :=
      decide_eq_false_iff_not.mp hy
    exact le_of_not_gt (fun hgt => hne ⟨planted p, hpCard p, hgt⟩)
  refine ⟨?_, ?_, ?_⟩
  · change (cliqueNull m).real {y | sumTest y = true} +
        (cliqueAlternative m k mu).real {y | sumTest y = false} ≤ 2 * cSum
    linarith
  · change (cliqueNull m).real {y | outlierTest y = true} +
        (cliqueAlternative m k mu).real {y | outlierTest y = false} ≤ (n + 1) * cOut
    rw [add_mul, one_mul]
    exact add_le_add hOutNull hOutAlt
  · change (cliqueNull m).real {y | scanTest y = true} +
        (cliqueAlternative m k mu).real {y | scanTest y = false} ≤ ((m : ℝ) ^ k + 1) * cScan
    rw [add_mul, one_mul]
    exact add_le_add hScanNull hScanAlt
  /- @proof-region region.target-node.session.bc2e2c91be7d61ee end -/

end

end Statlib.Imported

