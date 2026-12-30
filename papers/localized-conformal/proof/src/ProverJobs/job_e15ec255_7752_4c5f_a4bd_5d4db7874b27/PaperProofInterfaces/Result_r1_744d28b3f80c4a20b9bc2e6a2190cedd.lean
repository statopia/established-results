import Lean
import ProverJobs.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.ExternalNodes.Node_ec3bc625b32a49bbbc6b
import ProverJobs.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.Vocabulary
import ProverJobs.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.ProvedNodes
import ProverJobs.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.Base

namespace PaperProofTasks.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

theorem Theorem_2_1 {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (PXY : Measure (LCPObservation p)) [IsProbabilityMeasure PXY]
    (Z : Fin (n + 1) → Ω → LCPObservation p)
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i))
    (hIndep : iIndepFun Z μ)
    (hLaw : ∀ i : Fin (n + 1), IdentDistrib (Z i) id μ PXY)
    (V : LCPObservation p → Set (LCPObservation p) → ℝ)
    (H : LCPFeature p → LCPFeature p → Set (LCPFeature p) → Set.Icc (0 : ℝ) 1)
    (hDiag : ∀ (x : LCPFeature p) (features : Set (LCPFeature p)),
      (H x x features : ℝ) = 1)
    (hV : ∀ i : Fin (n + 1),
      Measurable (fun sample : Fin (n + 1) → LCPObservation p =>
        V (sample i) (Set.range sample)))
    (hH : ∀ i j : Fin (n + 1),
      Measurable (fun features : Fin (n + 1) → LCPFeature p =>
        (H (features i) (features j) (Set.range features) : ℝ)))
    (alpha : ℝ) (hAlpha : alpha ∈ Set.Ioo (0 : ℝ) 1) :
    let X : Fin (n + 1) → Ω → LCPFeature p := fun i ω => (Z i ω).1
    let scores : Ω → Fin (n + 1) → ℝ :=
      fun ω i => V (Z i ω) (Set.range (fun j : Fin (n + 1) => Z j ω))
    let localizer : Ω → Fin (n + 1) → Fin (n + 1) → ℝ :=
      fun ω i j => (H (X i ω) (X j ω) (Set.range (fun k : Fin (n + 1) => X k ω)) : ℝ)
    let weights : Ω → Fin (n + 1) → Fin (n + 1) → ℝ :=
      fun ω => lcpWeights (localizer ω)
    let FhatRow : Ω → Fin (n + 1) → Measure EReal :=
      fun ω i => lcpEmpiricalLaw (weights ω i) (fun j => (scores ω j : EReal))
    let Fhat : Ω → Measure EReal :=
      fun ω => lcpEmpiricalLaw (weights ω (Fin.last n))
        (fun j => if j = Fin.last n then ⊤ else (scores ω j : EReal))
    let admissible : Ω → Set ℝ := fun ω =>
      {level : ℝ | level ∈ lcpGamma (weights ω) ∧
        alpha ≤ lcpEmpiricalCoverage (scores ω) (FhatRow ω) level}
    let alphaTilde : Ω → ℝ := fun ω => sInf (admissible ω)
    (∀ ω : Ω, IsLeast (admissible ω) (alphaTilde ω)) ∧
      alpha ≤ μ.real {ω : Ω | (scores ω (Fin.last n) : EReal) ≤
        lcpQuantile (alphaTilde ω) (FhatRow ω (Fin.last n))} ∧
      alpha ≤ μ.real {ω : Ω | (scores ω (Fin.last n) : EReal) ≤
        lcpQuantile (alphaTilde ω) (Fhat ω)}
:= by
  /- @proof-region region.root.a1ebe30dd4c7 begin -/
  classical
  dsimp only
  let I := Fin (n + 1)
  let T := I → LCPObservation p
  let U : Ω → T := fun ω i => Z i ω
  let feat : T → I → LCPFeature p := fun z i => (z i).1
  let s : T → I → ℝ := fun z i => V (z i) (Set.range z)
  let L : T → I → I → ℝ := fun z i j => (H (feat z i) (feat z j) (Set.range (feat z)) : ℝ)
  let w : T → I → I → ℝ := fun z => lcpWeights (L z)
  let F : T → I → Measure EReal := fun z i => lcpEmpiricalLaw (w z i) (fun j => (s z j : EReal))
  let A : T → Set ℝ := fun z => {a | a ∈ lcpGamma (w z) ∧ alpha ≤ lcpEmpiricalCoverage (s z) (F z) a}
  let a : T → ℝ := fun z => sInf (A z)
  have hmU : Measurable U := measurable_pi_lambda _ hZ
  have hmfeat : Measurable feat :=
    measurable_pi_lambda _ (fun i => (measurable_pi_apply i).fst)
  have hmL (i j : I) : Measurable (fun z => L z i j) := (hH i j).comp hmfeat
  have hL0 (z : T) (i j : I) : 0 ≤ L z i j := (H _ _ _).property.1
  have hL1 (z : T) (i : I) : L z i i = 1 := hDiag _ _
  have hden (z : T) (i : I) : 0 < ∑ k : I, L z i k := by
    apply Finset.sum_pos' (fun j _ => hL0 z i j)
    exact ⟨i, Finset.mem_univ _, by rw [hL1]; norm_num⟩
  have hmw (i j : I) : Measurable (fun z => w z i j) :=
    (hmL i j).div (Finset.measurable_sum _ (fun k _ => hmL i k))
  have hw0 (z : T) (i j : I) : 0 ≤ w z i j := div_nonneg (hL0 z i j) (hden z i).le
  have hws (z : T) (i : I) : (∑ j : I, w z i j) = 1 := by
    change (∑ j : I, L z i j / (∑ k : I, L z i k)) = 1
    rw [← Finset.sum_div, div_self (hden z i).ne']
  have hwd (z : T) (i : I) : 0 < w z i i := by
    change 0 < L z i i / (∑ k : I, L z i k)
    rw [hL1]
    exact div_pos (by norm_num) (hden z i)
  have hleast : Measurable a ∧ ∀ z, IsLeast (A z) (a z) :=
    measurable_least_grid_level_457f3812 s w hV hmw hw0 hws hwd alpha hAlpha
  have hbound (z : T) : alpha ≤ lcpEmpiricalCoverage (s z) (F z) (a z) :=
    (hleast.2 z).1.2
  let B : I → Set T := fun i => {z | (s z i : EReal) ≤ lcpQuantile (a z) (F z i)}
  have range_perm (σ : Equiv.Perm I) {Y : Type} (f : I → Y) :
      Set.range (f ∘ σ) = Set.range f := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨σ i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨σ.symm i, by simp⟩
  have hsP (σ : Equiv.Perm I) (z : T) (i : I) : s (z ∘ σ) i = s z (σ i) := by
    change V (z (σ i)) (Set.range (z ∘ σ)) = V (z (σ i)) (Set.range z)
    rw [range_perm σ z]
  have hLP (σ : Equiv.Perm I) (z : T) (i j : I) : L (z ∘ σ) i j = L z (σ i) (σ j) := by
    change (H (feat z (σ i)) (feat z (σ j)) (Set.range (feat z ∘ σ)) : ℝ) = _
    rw [range_perm σ (feat z)]
  have hwP (σ : Equiv.Perm I) (z : T) (i j : I) : w (z ∘ σ) i j = w z (σ i) (σ j) := by
    change L (z ∘ σ) i j / (∑ k : I, L (z ∘ σ) i k) = L z (σ i) (σ j) / (∑ k : I, L z (σ i) k)
    simp only [hLP, Equiv.sum_comp σ (L z (σ i))]
  have hFP (σ : Equiv.Perm I) (z : T) (i : I) : F (z ∘ σ) i = F z (σ i) := by
    change (∑ j : I, ENNReal.ofReal (w (z ∘ σ) i j) • Measure.dirac (s (z ∘ σ) j : EReal)) = _
    simp only [hwP, hsP]
    exact Equiv.sum_comp σ (fun j => ENNReal.ofReal (w z (σ i) j) • Measure.dirac (s z j : EReal))
  have hGPsub (σ : Equiv.Perm I) (z : T) : lcpGamma (w (z ∘ σ)) ⊆ lcpGamma (w z) := by
    rintro _ ⟨i, J, rfl⟩
    refine ⟨σ i, J.image σ, ?_⟩
    rw [Finset.sum_image σ.injective.injOn]
    exact Finset.sum_congr rfl (fun j _ => hwP σ z i j)
  have hGP (σ : Equiv.Perm I) (z : T) : lcpGamma (w (z ∘ σ)) = lcpGamma (w z) := by
    apply Set.Subset.antisymm (hGPsub σ z)
    have he : (z ∘ σ) ∘ σ.symm = z := by funext i; simp [Function.comp_def]
    simpa only [he] using hGPsub σ.symm (z ∘ σ)
  have hCP (σ : Equiv.Perm I) (z : T) (b : ℝ) :
      lcpEmpiricalCoverage (s (z ∘ σ)) (F (z ∘ σ)) b = lcpEmpiricalCoverage (s z) (F z) b := by
    unfold lcpEmpiricalCoverage
    simp only [hsP, hFP]
    exact Equiv.sum_comp σ (fun i => if (s z i : EReal) ≤ lcpQuantile b (F z i) then 1 / ((n : ℝ) + 1) else 0)
  have haP (σ : Equiv.Perm I) (z : T) : a (z ∘ σ) = a z := by
    have he : A (z ∘ σ) = A z := by
      ext b
      change (b ∈ lcpGamma (w (z ∘ σ)) ∧ alpha ≤ lcpEmpiricalCoverage (s (z ∘ σ)) (F (z ∘ σ)) b) ↔ _
      rw [hGP, hCP]
      rfl
    change sInf (A (z ∘ σ)) = sInf (A z)
    rw [he]
  have hBP (σ : Equiv.Perm I) (z : T) (i : I) : (z ∘ σ) ∈ B i ↔ z ∈ B (σ i) := by
    change ((s (z ∘ σ) i : EReal) ≤ lcpQuantile (a (z ∘ σ)) (F (z ∘ σ) i)) ↔ _
    rw [hsP, haP, hFP]
    rfl
  have hCDF (z : T) (i : I) (t : EReal) : (F z i).real (Set.Iic t) =
      ∑ j : I, if (s z j : EReal) ≤ t then w z i j else 0 := by
    let m : I → Measure EReal := fun j => ENNReal.ofReal (w z i j) • Measure.dirac (s z j : EReal)
    change ((∑ j : I, m j) (Set.Iic t)).toReal = _
    rw [← Measure.sum_fintype m, Measure.sum_apply m measurableSet_Iic, tsum_fintype]
    have hm (j : I) : m j (Set.Iic t) = if (s z j : EReal) ≤ t then ENNReal.ofReal (w z i j) else 0 := by
      dsimp only [m]
      rw [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Iic]
      by_cases hj : (s z j : EReal) ≤ t <;> simp [Set.indicator, hj]
    rw [ENNReal.toReal_sum (fun j _ => by rw [hm]; split_ifs <;> simp [ENNReal.ofReal_ne_top])]
    apply Finset.sum_congr rfl
    intro j _
    rw [hm]
    split_ifs <;> simp [ENNReal.toReal_ofReal (hw0 z i j)]
  let mass : T → I → ℝ := fun z i => ∑ j : I, if s z j < s z i then w z i j else 0
  have hBmass (z : T) (i : I) : z ∈ B i ↔ mass z i < a z := by
    change (s z i : EReal) ≤ sInf {t : EReal | a z ≤ (F z i).real (Set.Iic t)} ↔ _
    constructor
    · intro h
      let J : Finset I := Finset.univ.filter (fun j => s z j < s z i)
      let t : EReal := J.sup (fun j => (s z j : EReal))
      have ht : t < (s z i : EReal) := by
        apply (Finset.sup_lt_iff (EReal.bot_lt_coe _)).2
        intro j hj
        exact EReal.coe_lt_coe_iff.2 (Finset.mem_filter.1 hj).2
      have he : (F z i).real (Set.Iic t) = mass z i := by
        rw [hCDF]
        apply Finset.sum_congr rfl
        intro j _
        have hj : (s z j : EReal) ≤ t ↔ s z j < s z i := by
          refine ⟨fun hj => EReal.coe_lt_coe_iff.1 (hj.trans_lt ht), fun hj => ?_⟩
          exact Finset.le_sup (f := fun j : I => (s z j : EReal))
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩ : j ∈ J)
        exact if_congr hj rfl rfl
      by_contra! hnot
      have hq : sInf {t : EReal | a z ≤ (F z i).real (Set.Iic t)} ≤ t :=
        sInf_le (show a z ≤ (F z i).real (Set.Iic t) by rwa [he])
      exact (not_lt_of_ge (h.trans hq)) ht
    · intro h
      apply le_sInf
      intro t ht
      by_contra! ht'
      have hm : (F z i).real (Set.Iic t) ≤ mass z i := by
        rw [hCDF]
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : (s z j : EReal) ≤ t
        · have hj' : s z j < s z i := EReal.coe_lt_coe_iff.1 (hj.trans_lt ht')
          simp [hj, hj']
        · by_cases hj' : s z j < s z i
          · simp [hj, hj', hw0]
          · simp [hj, hj']
      exact (not_lt_of_ge ((show a z ≤ (F z i).real (Set.Iic t) from ht).trans hm)) h
  have hBm (i : I) : MeasurableSet (B i) := by
    have he : B i = {z | mass z i < a z} := Set.ext (fun z => hBmass z i)
    rw [he]
    apply measurableSet_lt _ hleast.1
    exact Finset.measurable_sum _ (fun j _ => (hmw i j).ite (measurableSet_lt (hV j) (hV i)) measurable_const)
  have htest : alpha ≤ μ.real (U ⁻¹' B (Fin.last n)) := by
    rw [iid_permutation_row_average_9f33f212 μ PXY Z hZ hIndep hLaw B hBm hBP]
    let g : I → Ω → ℝ := fun i ω => (B i).indicator (fun _ : T => (1 : ℝ)) (U ω) / ((n : ℝ) + 1)
    have hg (i : I) : Integrable (g i) μ := by
      have hh : Integrable ((U ⁻¹' B i).indicator (fun _ : Ω => (1 : ℝ))) μ :=
        (integrable_const _).indicator ((hBm i).preimage hmU)
      exact (hh.div_const ((n : ℝ) + 1)).congr (Filter.Eventually.of_forall (fun ω => by
        by_cases h : U ω ∈ B i <;> simp [g, Set.indicator, h]))
    have he (ω : Ω) : (∑ i : I, g i ω) = lcpEmpiricalCoverage (s (U ω)) (F (U ω)) (a (U ω)) := by
      unfold lcpEmpiricalCoverage
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : U ω ∈ B i
      · have hi : (s (U ω) i : EReal) ≤ lcpQuantile (a (U ω)) (F (U ω) i) := h
        simp [g, Set.indicator, h, hi]
      · have hi : ¬ (s (U ω) i : EReal) ≤ lcpQuantile (a (U ω)) (F (U ω) i) := h
        simp [g, Set.indicator, h, hi]
    have hi := integral_mono (integrable_const (μ := μ) alpha)
      (integrable_finset_sum Finset.univ (fun i _ => hg i)) (fun ω => by rw [he]; exact hbound (U ω))
    simpa [integral_const, g] using hi
  refine ⟨fun ω => hleast.2 (U ω), htest, ?_⟩
  have he : U ⁻¹' B (Fin.last n) =
      {ω | (s (U ω) (Fin.last n) : EReal) ≤ lcpQuantile (a (U ω))
        (lcpEmpiricalLaw (w (U ω) (Fin.last n)) (fun j => if j = Fin.last n then ⊤ else (s (U ω) j : EReal)))} := by
    ext ω
    exact PaperProofTasks.job_paper_32b118b64eef422e8d4461aec6a4f567.Statlib.Imported.paper_32b118b64eef422e8d4461aec6a4f567
      (a (U ω)) (s (U ω)) (w (U ω) (Fin.last n)) (hw0 (U ω) (Fin.last n)) (hws (U ω) (Fin.last n))
  rwa [he] at htest
  /- @proof-region region.root.a1ebe30dd4c7 end -/

end

end Statlib.Imported

