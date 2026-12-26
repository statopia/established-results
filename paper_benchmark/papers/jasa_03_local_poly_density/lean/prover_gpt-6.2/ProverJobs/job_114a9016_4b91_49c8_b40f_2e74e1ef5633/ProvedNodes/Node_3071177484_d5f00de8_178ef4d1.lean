import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Vocabulary
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Base

open Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

namespace Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

set_option autoImplicit false in
theorem ordered_degenerate_kernel_second_moment_d5f00de8 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ) (hX : ∀ i : ℕ, Measurable (X i))
    (hIndep : iIndepFun X μ) (hLaw : ∀ i : ℕ, Measure.map (X i) μ = ν)
    (κ : ℝ × ℝ → ℝ) (hKernelMeas : Measurable κ)
    (M : ℝ) (hBound : ∀ z : ℝ × ℝ, |κ z| ≤ M)
    (hZeroSecond : ∀ s : ℝ, (∫ y : ℝ, κ (s, y) ∂ν) = 0)
    (hZeroFirst : ∀ y : ℝ, (∫ s : ℝ, κ (s, y) ∂ν) = 0)
    (n : ℕ),
    let S : Ω → ℝ := fun ω =>
      ∑ i ∈ Finset.range n, ∑ j ∈ (Finset.range n).erase i, κ (X i ω, X j ω)
    let B : ℝ := ∫ s : ℝ, (∫ y : ℝ, (κ (s, y)) ^ 2 ∂ν) ∂ν
    (∫ ω : Ω, (S ω) ^ 2 ∂μ) ≤ 2 * (n : ℝ) ^ 2 * B := by
  /- @proof-region region.target-node.session.a4a9ed4972ba74c2 begin -/
  intro Ω _ μ _ ν _ X hX hIndep hLaw κ hKernelMeas M hBound hZeroSecond hZeroFirst n S B
  let K (i j : ℕ) (ω : Ω) := κ (X i ω, X j ω)
  have hKm (i j : ℕ) : Measurable (K i j) := hKernelMeas.comp ((hX i).prodMk (hX j))
  have hKb (i j : ℕ) (ω : Ω) : |K i j ω| ≤ M := hBound _
  have hKi (i j k l : ℕ) : Integrable (fun ω => K i j ω * K k l ω) μ := by
    refine Integrable.of_bound ((hKm i j).mul (hKm k l)).aestronglyMeasurable (M * M) ?_
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hKb i j ω) (hKb k l ω) (abs_nonneg _) ((abs_nonneg _).trans (hKb i j ω))
  have hB : 0 ≤ B := by
    exact integral_nonneg fun s => integral_nonneg fun y => sq_nonneg _
  have hSq (i j : ℕ) (hij : i ≠ j) : (∫ ω, (K i j ω)^2 ∂μ) = B := by
    have hmap : Measure.map (fun ω => (X i ω, X j ω)) μ = ν.prod ν := by
      have h := (indepFun_iff_map_prod_eq_prod_map_map (hX i).aemeasurable (hX j).aemeasurable).mp
        (hIndep.indepFun hij)
      simpa only [hLaw i, hLaw j] using h
    let f : ℝ × ℝ → ℝ := fun z => (κ z)^2
    have hf : Measurable f := hKernelMeas.pow_const 2
    have hfi : Integrable f (ν.prod ν) := by
      refine Integrable.of_bound hf.aestronglyMeasurable (M * M) ?_
      exact Filter.Eventually.of_forall fun z => by
        change ‖κ z ^ 2‖ ≤ M * M
        rw [Real.norm_eq_abs, pow_two, abs_mul]
        exact mul_le_mul (hBound z) (hBound z) (abs_nonneg _) ((abs_nonneg _).trans (hBound z))
    calc
      (∫ ω, (K i j ω)^2 ∂μ) = ∫ z, f z ∂Measure.map (fun ω => (X i ω, X j ω)) μ :=
        (integral_map ((hX i).prodMk (hX j)).aemeasurable hf.aestronglyMeasurable).symm
      _ = B := by rw [hmap, integral_prod f hfi]
  have hCancel (T : Finset ℕ) (i : ℕ) (hi : i ∉ T)
      (f : (T → ℝ) × ℝ → ℝ) (hf : Measurable f) (C : ℝ)
      (hb : ∀ z, ‖f z‖ ≤ C) (hz : ∀ z : T → ℝ, (∫ y, f (z, y) ∂ν) = 0) :
      (∫ ω, f ((fun j : T => X j ω), X i ω) ∂μ) = 0 := by
    let Y : Ω → T → ℝ := fun ω j => X j ω
    have hY : Measurable Y := measurable_pi_iff.mpr fun j => hX j
    have hd : Disjoint T ({i} : Finset ℕ) := by
      simpa [Finset.disjoint_singleton_right] using hi
    have hin := iIndepFun.indepFun_finset T {i} hd hIndep hX
    let q : ({i} : Finset ℕ) := ⟨i, by simp⟩
    have hYX : IndepFun Y (X i) μ := by
      simpa [Y, Function.comp_def, q] using hin.comp measurable_id (measurable_pi_apply q)
    have hmap : Measure.map (fun ω => (Y ω, X i ω)) μ = (Measure.map Y μ).prod ν := by
      rw [← hLaw i]
      exact (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable (hX i).aemeasurable).mp hYX
    letI : IsProbabilityMeasure (Measure.map Y μ) := Measure.isProbabilityMeasure_map hY.aemeasurable
    have hfi : Integrable f ((Measure.map Y μ).prod ν) :=
      Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hb)
    calc
      (∫ ω, f ((fun j : T => X j ω), X i ω) ∂μ) = ∫ z, f z ∂Measure.map (fun ω => (Y ω, X i ω)) μ :=
        (integral_map (hY.prodMk (hX i)).aemeasurable hf.aestronglyMeasurable).symm
      _ = 0 := by simp only [hmap, integral_prod f hfi, hz, integral_zero]
  have hOne (i j k l : ℕ) (hji : j ≠ i) (hki : k ≠ i) (hli : l ≠ i)
      (g : ℝ × ℝ → ℝ) (hg : Measurable g) (hgb : ∀ z, |g z| ≤ M)
      (hgz : ∀ s, (∫ y, g (s, y) ∂ν) = 0) :
      (∫ ω, g (X j ω, X i ω) * K k l ω ∂μ) = 0 := by
    let T : Finset ℕ := {j, k, l}
    have hi : i ∉ T := by simp [T, Ne.symm hji, Ne.symm hki, Ne.symm hli]
    let a : T := ⟨j, by simp [T]⟩
    let b : T := ⟨k, by simp [T]⟩
    let c : T := ⟨l, by simp [T]⟩
    let f : (T → ℝ) × ℝ → ℝ := fun z => g (z.1 a, z.2) * κ (z.1 b, z.1 c)
    have hf : Measurable f :=
      (hg.comp ((measurable_fst.eval (a := a)).prodMk measurable_snd)).mul
        (hKernelMeas.comp ((measurable_fst.eval (a := b)).prodMk (measurable_fst.eval (a := c))))
    have hfb (z : (T → ℝ) × ℝ) : ‖f z‖ ≤ M * M := by
      change ‖g (z.1 a, z.2) * κ (z.1 b, z.1 c)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hgb _) (hBound _) (abs_nonneg _)
        ((abs_nonneg (g (z.1 a, z.2))).trans (hgb (z.1 a, z.2)))
    have hfz (z : T → ℝ) : (∫ y, f (z, y) ∂ν) = 0 := by
      change (∫ y, g (z a, y) * κ (z b, z c) ∂ν) = 0
      rw [integral_mul_const, hgz, zero_mul]
    exact hCancel T i hi f hf (M * M) hfb hfz
  have hRight (i j k l : ℕ) (hji : j ≠ i) (hki : k ≠ i) (hli : l ≠ i) :
      (∫ ω, K j i ω * K k l ω ∂μ) = 0 :=
    hOne i j k l hji hki hli κ hKernelMeas hBound hZeroSecond
  have hLeft (i j k l : ℕ) (hji : j ≠ i) (hki : k ≠ i) (hli : l ≠ i) :
      (∫ ω, K i j ω * K k l ω ∂μ) = 0 :=
    hOne i j k l hji hki hli (fun z => κ (z.2, z.1))
      (hKernelMeas.comp (measurable_snd.prodMk measurable_fst))
      (fun z => hBound (z.2, z.1)) hZeroFirst
  have hCross (i j k l : ℕ) (hkl : k ≠ l)
      (hNot : ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i))) :
      (∫ ω, K i j ω * K k l ω ∂μ) = 0 := by
    by_cases hk : k = i ∨ k = j
    · by_cases hl : l = i ∨ l = j
      · exfalso
        omega
      · simpa only [mul_comm] using hRight l k i j hkl (by omega) (by omega)
    · simpa only [mul_comm] using hLeft k l i j hkl.symm (by omega) (by omega)
  have hSelf (i j : ℕ) (hij : i ≠ j) : (∫ ω, K i j ω * K i j ω ∂μ) = B := by
    simpa only [pow_two] using hSq i j hij
  have hRev (i j : ℕ) (hij : i ≠ j) : (∫ ω, K i j ω * K j i ω ∂μ) ≤ B := by
    have hint : Integrable (fun ω => (K i j ω * K i j ω + K j i ω * K j i ω) / 2) μ :=
      ((hKi i j i j).add (hKi j i j i)).div_const 2
    calc
      (∫ ω, K i j ω * K j i ω ∂μ) ≤
          ∫ ω, (K i j ω * K i j ω + K j i ω * K j i ω) / 2 ∂μ := by
        apply integral_mono (hKi i j j i) hint
        intro ω
        dsimp
        nlinarith [sq_nonneg (K i j ω - K j i ω)]
      _ = B := by
        rw [integral_div, integral_add (hKi i j i j) (hKi j i j i), hSelf i j hij, hSelf j i hij.symm]
        ring
  let t := Finset.range n
  let E (i j k l : ℕ) := ∫ ω, K i j ω * K k l ω ∂μ
  have hRow (i j k : ℕ) (hi : i ∈ t) (hj : j ∈ t) (hij : i ≠ j) :
      (∑ l ∈ t.erase k, E i j k l) ≤ (if k = i then B else 0) + (if k = j then B else 0) := by
    by_cases hki : k = i
    · subst k
      have hj' : j ∈ t.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      have he : (∑ l ∈ t.erase i, E i j i l) = E i j i j :=
        Finset.sum_eq_single j (fun l hl hlj =>
          hCross i j i l (Finset.mem_erase.mp hl).1.symm (by omega)) (fun h => (h hj').elim)
      rw [he, if_pos rfl, if_neg hij, add_zero]
      exact (hSelf i j hij).le
    · by_cases hkj : k = j
      · subst k
        have hi' : i ∈ t.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
        have he : (∑ l ∈ t.erase j, E i j j l) = E i j j i :=
          Finset.sum_eq_single i (fun l hl hli =>
            hCross i j j l (Finset.mem_erase.mp hl).1.symm (by omega)) (fun h => (h hi').elim)
        rw [he, if_neg hki, if_pos rfl, zero_add]
        exact hRev i j hij
      · have hz : (∑ l ∈ t.erase k, E i j k l) = 0 := by
          calc
            _ = ∑ l ∈ t.erase k, (0 : ℝ) :=
              Finset.sum_congr rfl fun l hl => hCross i j k l (Finset.mem_erase.mp hl).1.symm (by omega)
            _ = 0 := by simp
        simp [hz, hki, hkj]
  have hPair (i j : ℕ) (hi : i ∈ t) (hj : j ∈ t.erase i) :
      (∑ k ∈ t, ∑ l ∈ t.erase k, E i j k l) ≤ B + B := by
    obtain ⟨hji, hj'⟩ := Finset.mem_erase.mp hj
    calc
      _ ≤ ∑ k ∈ t, ((if k = i then B else 0) + (if k = j then B else 0)) :=
        Finset.sum_le_sum fun k _ => hRow i j k hi hj' hji.symm
      _ = B + B := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos hi, if_pos hj']
  have hExpand (ω : Ω) : (S ω)^2 =
      ∑ i ∈ t, ∑ j ∈ t.erase i, ∑ k ∈ t, ∑ l ∈ t.erase k, K i j ω * K k l ω := by
    change (∑ i ∈ t, ∑ j ∈ t.erase i, K i j ω)^2 = _
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum, mul_comm (K _ _ ω) (K _ _ ω)]
  have hInt (i j k : ℕ) : Integrable (fun ω => ∑ l ∈ t.erase k, K i j ω * K k l ω) μ :=
    integrable_finset_sum _ fun l _ => hKi i j k l
  have hInt' (i j : ℕ) :
      Integrable (fun ω => ∑ k ∈ t, ∑ l ∈ t.erase k, K i j ω * K k l ω) μ :=
    integrable_finset_sum _ fun k _ => hInt i j k
  have hInt'' (i : ℕ) :
      Integrable (fun ω => ∑ j ∈ t.erase i, ∑ k ∈ t, ∑ l ∈ t.erase k, K i j ω * K k l ω) μ :=
    integrable_finset_sum _ fun j _ => hInt' i j
  have hCard (i : ℕ) : ((t.erase i).card : ℝ) ≤ n := by
    have h : (t.erase i).card ≤ n := by
      simpa only [t, Finset.card_range] using (Finset.card_erase_le (s := t) (a := i))
    exact_mod_cast h
  calc
    (∫ ω, (S ω)^2 ∂μ) = ∫ ω, ∑ i ∈ t, ∑ j ∈ t.erase i, ∑ k ∈ t,
        ∑ l ∈ t.erase k, K i j ω * K k l ω ∂μ := by simp_rw [hExpand]
    _ = ∑ i ∈ t, ∑ j ∈ t.erase i, ∑ k ∈ t, ∑ l ∈ t.erase k, E i j k l := by
      rw [integral_finset_sum t (fun i _ => hInt'' i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum (t.erase i) (fun j _ => hInt' i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finset_sum t (fun k _ => hInt i j k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact integral_finset_sum (t.erase k) (fun l _ => hKi i j k l)
    _ ≤ ∑ i ∈ t, ∑ _j ∈ t.erase i, (B + B) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hPair i j hi hj
    _ ≤ ∑ _i ∈ t, (n : ℝ) * (B + B) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hCard i) (add_nonneg hB hB)
    _ = 2 * (n : ℝ)^2 * B := by
      rw [Finset.sum_const, nsmul_eq_mul, show t.card = n from Finset.card_range n]
      ring
  /- @proof-region region.target-node.session.a4a9ed4972ba74c2 end -/

end Statlib.Imported
