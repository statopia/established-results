import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_e5bd168de5a04e059679
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_afe69378fa0f4f1fb43c

namespace PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41
open Efficiency41

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41

set_option autoImplicit false in
theorem calibrated_partition_mean_kernel_089f1791 : ∀ {X : Type*} [MeasurableSpace X] {m : ℕ}
    (P0 : Measure X) (part : PositivePartition P0)
    (v : Fin part.size → Vec m) (b : Vec m)
    (epsilon delta : ℕ → ℝ)
    (hprivacy : ∀ n : ℕ, 0 < n → 0 ≤ epsilon n ∧ delta n ∈ Set.Ico (0 : ℝ) 1)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (hgamma : Tendsto (fun n : ℕ => Efficiency41.gamma (epsilon n) (delta n)) atTop (𝓝 0))
    (hgammaPos : ∀ᶠ n : ℕ in atTop, 0 < Efficiency41.gamma (epsilon n) (delta n))
    (hkappaLimit : Tendsto (Efficiency41.kappaSeq epsilon delta) atTop (𝓝 kappa)),
    ∃ (r : ℕ → ℝ) (nu : ProbabilityMeasure (Vec m))
      (M : (n : ℕ) → Kernel (Fin n → X) (Vec m)),
      let eta : ℕ → ℝ := fun n => r n * Efficiency41.gamma (epsilon n) (delta n)
      (∀ n : ℕ, 0 ≤ r n) ∧
      Tendsto r atTop (𝓝 1) ∧
      (∀ᶠ n : ℕ in atTop, 0 < eta n) ∧
      MemLp (fun z : Vec m => z) 2 (nu : Measure (Vec m)) ∧
      (∫ z : Vec m, z ∂(nu : Measure (Vec m))) = 0 ∧
      (∀ n : ℕ, IsMarkovKernel (M n)) ∧
      (∀ n : ℕ, 0 < n → Efficiency41.Private (epsilon n) (delta n) (M n) ∧
        Efficiency41.UsesCounts part (M n)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ x : Fin n → X,
        M n x = Measure.map
          (fun z : Vec m => b + (n : ℝ)⁻¹ • (∑ i : Fin n, v (part.label (x i))) +
            ((n : ℝ) * eta n)⁻¹ • z)
          (nu : Measure (Vec m))) := by
  /- @proof-region region.target-node.session.446e3f7075b459d5 begin -/
  classical
  intro X _ m P0 part v b epsilon delta hprivacy kappa hkappa hgamma hgammaPos hkappaLimit
  let e : ℕ → ℝ := fun n => if 0 < n then epsilon n else 0
  let a : ℕ → ℝ := fun n => if 0 < n then delta n else 0
  have ha : ∀ n : ℕ, 0 ≤ e n ∧ a n ∈ Set.Ico (0 : ℝ) 1 := by
    intro n
    by_cases hn : 0 < n
    · simpa only [e, a, if_pos hn] using hprivacy n hn
    · simp [e, a, hn, Set.mem_Ico]
  have hnEv : ∀ᶠ n : ℕ in atTop, 0 < n := Filter.eventually_gt_atTop 0
  have hgEq : (fun n => Efficiency41.gamma (epsilon n) (delta n)) =ᶠ[atTop]
      (fun n => Efficiency41.gamma (e n) (a n)) := by
    filter_upwards [hnEv] with n hn
    simp [e, a, hn]
  have hkEq : Efficiency41.kappaSeq epsilon delta =ᶠ[atTop] Efficiency41.kappaSeq e a := by
    filter_upwards [hnEv] with n hn
    simp [Efficiency41.kappaSeq, e, a, hn]
  have hg' := (Filter.tendsto_congr' hgEq).mp hgamma
  have hgp' : ∀ᶠ n : ℕ in atTop, 0 < Efficiency41.gamma (e n) (a n) := by
    filter_upwards [hgEq, hgammaPos] with n he hp
    exact he ▸ hp
  have hk' := (Filter.tendsto_congr' hkEq).mp hkappaLimit
  obtain ⟨r, hr, hrLim, hcal⟩ :=
    PaperProofTasks.job_paper_7a89bef7e52a424494ded6432486883a.Statlib.Imported.paper_7a89bef7e52a424494ded6432486883a
      e a ha kappa hkappa hg' hgp' hk'
  let eta : ℕ → ℝ := fun n => r n * Efficiency41.gamma (epsilon n) (delta n)
  have heta : ∀ᶠ n : ℕ in atTop, 0 < eta n := by
    have hp : ∀ᶠ t : ℝ in 𝓝 1, 0 < t := IsOpen.mem_nhds isOpen_Ioi (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    filter_upwards [hrLim.eventually hp, hgammaPos] with n hn hg
    exact mul_pos hn hg
  let D : ℝ := 1 + ∑ j : Fin part.size, ∑ l : Fin part.size, ‖v j - v l‖
  have hD : 0 < D := by
    dsimp [D]
    have h : 0 ≤ ∑ j : Fin part.size, ∑ l : Fin part.size, ‖v j - v l‖ :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => norm_nonneg _
    linarith
  let T : Vec m →L[ℝ] Vec m := D • ContinuousLinearMap.id ℝ (Vec m)
  obtain ⟨nu, hLp, hmean, K, hK, hKlaw⟩ :=
    PaperProofTasks.job_paper_851b789ed48e4a0faf7157b60f7036c1.Statlib.Imported.paper_851b789ed48e4a0faf7157b60f7036c1
      T kappa hkappa
  have hDbound (j l : Fin part.size) : ‖v j - v l‖ ≤ D := by
    have h₁ : ‖v j - v l‖ ≤ ∑ t : Fin part.size, ‖v j - v t‖ :=
      Finset.single_le_sum (fun t _ => norm_nonneg (v j - v t)) (Finset.mem_univ l)
    have h₂ : (∑ t : Fin part.size, ‖v j - v t‖) ≤
        ∑ s : Fin part.size, ∑ t : Fin part.size, ‖v s - v t‖ :=
      Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun t _ => norm_nonneg (v s - v t))
        (Finset.mem_univ j)
    dsimp [D]
    linarith
  let F : (Fin part.size → ℕ) → Vec m := fun c => ∑ j, (c j : ℝ) • v j
  let S (n : ℕ) (x : Fin n → X) : Vec m := ∑ i, v (part.label (x i))
  have hC (n : ℕ) : Measurable (Efficiency41.counts part (n := n)) := by
    apply measurable_pi_iff.mpr
    intro j
    simp only [Efficiency41.counts, Finset.card_filter]
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite ((part.measurable_label.comp (measurable_pi_apply i))
      (measurableSet_singleton j)) measurable_const measurable_const
  have hFS (n : ℕ) (x : Fin n → X) : F (Efficiency41.counts part x) = S n x := by
    calc
      F (Efficiency41.counts part x) =
          ∑ j : Fin part.size, ∑ i ∈ Finset.univ with part.label (x i) = j, v (part.label (x i)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Efficiency41.counts, Nat.cast_smul_eq_nsmul ℝ, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = S n x := Finset.sum_fiberwise Finset.univ (fun i => part.label (x i))
        (fun i => v (part.label (x i)))
  have hSens (n : ℕ) (x y : Fin n → X) (hxy : Efficiency41.Adjacent x y) :
      ‖S n x - S n y‖ ≤ D := by
    by_cases h : ∃ i, x i ≠ y i
    · obtain ⟨i, hi⟩ := h
      have hc : (∑ t ∈ Finset.univ.erase i, v (part.label (x t))) =
          ∑ t ∈ Finset.univ.erase i, v (part.label (y t)) := by
        apply Finset.sum_congr rfl
        intro t ht
        have he : x t = y t := by
          by_contra hne
          exact (Finset.mem_erase.mp ht).1 (hxy t i hne hi)
        rw [he]
      dsimp [S]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ (fun t => v (part.label (y t))) (Finset.mem_univ i), hc,
        add_sub_add_left_eq_sub]
      exact hDbound _ _
    · have he : x = y := by
        funext i
        by_contra hi
        exact h ⟨i, hi⟩
      rw [he, sub_self, norm_zero]
      exact hD.le
  unfold PaperProofTasks.job_paper_851b789ed48e4a0faf7157b60f7036c1.Statlib.Imported.linearQueryProfilePrivate at hK
  obtain ⟨hKmark, hKpriv⟩ := hK
  letI : IsMarkovKernel K := hKmark
  let q (n : ℕ) (c : Fin part.size → ℕ) : Vec m := (eta n / D) • F c
  let g (n : ℕ) (z : Vec m) : Vec m := b + ((n : ℝ) * eta n)⁻¹ • z
  have hg (n : ℕ) : Measurable (g n) := by
    exact (by fun_prop : Continuous (fun z : Vec m => b + ((n : ℝ) * eta n)⁻¹ • z)).measurable
  let H (n : ℕ) : Kernel (Fin part.size → ℕ) (Vec m) :=
    if 0 < n ∧ 0 < eta n then (K.map (g n)).comap (q n) (measurable_of_countable _)
    else Kernel.const _ (Measure.dirac b)
  have hH (n : ℕ) : IsMarkovKernel (H n) := by
    by_cases h : 0 < n ∧ 0 < eta n
    · simp only [H, if_pos h]
      letI : IsMarkovKernel (K.map (g n)) := Kernel.IsMarkovKernel.map K (hg n)
      infer_instance
    · simp only [H, if_neg h]
      infer_instance
  let M (n : ℕ) : Kernel (Fin n → X) (Vec m) := (H n).comap _ (hC n)
  have hM (n : ℕ) : IsMarkovKernel (M n) := by
    letI : IsMarkovKernel (H n) := hH n
    dsimp only [M]
    infer_instance
  have hMapp (n : ℕ) (x : Fin n → X) : M n x = H n (Efficiency41.counts part x) :=
    Kernel.comap_apply _ _ _
  have hActive (n : ℕ) (hn : 0 < n) (het : 0 < eta n) (x : Fin n → X) :
      M n x = Measure.map (g n) (K (q n (Efficiency41.counts part x))) := by
    rw [hMapp]
    simp only [H, if_pos (And.intro hn het), Kernel.comap_apply, Kernel.map_apply _ (hg n)]
  refine ⟨r, nu, M, hr, hrLim, heta, hLp, hmean, hM, ?_, ?_⟩
  · intro n hn
    refine ⟨⟨hM n, ?_⟩, ⟨H n, hH n, hMapp n⟩⟩
    intro x y A hxy hA
    by_cases het : 0 < eta n
    · rw [hActive n hn het x, hActive n hn het y, Measure.map_apply (hg n) hA,
        Measure.map_apply (hg n) hA]
      have hprof := hKpriv (q n (Efficiency41.counts part x)) (q n (Efficiency41.counts part y))
        ((g n) ⁻¹' A) (hg n hA)
      have hbudget := hcal n
      have hd : ‖q n (Efficiency41.counts part x) - q n (Efficiency41.counts part y)‖ ≤ eta n := by
        change ‖(eta n / D) • F (Efficiency41.counts part x) -
          (eta n / D) • F (Efficiency41.counts part y)‖ ≤ eta n
        rw [hFS, hFS, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg het.le hD.le)]
        calc
          _ ≤ (eta n / D) * D := mul_le_mul_of_nonneg_left (hSens n x y hxy) (div_nonneg het.le hD.le)
          _ = eta n := by field_simp [hD.ne']
      refine hprof.trans (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) (ENNReal.ofReal_le_ofReal ?_))
      · calc
          _ ≤ Real.exp (kappa * eta n) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hkappa.1)
          _ ≤ _ := by simpa only [e, a, if_pos hn] using hbudget.1
      · unfold PaperProofTasks.job_paper_851b789ed48e4a0faf7157b60f7036c1.Statlib.Imported.linearQueryProfilePhi
        have hb := hbudget.2
        unfold PaperProofTasks.job_paper_7a89bef7e52a424494ded6432486883a.Statlib.Imported.Calibration24.profileAllowance at hb
        unfold PaperProofTasks.job_paper_7a89bef7e52a424494ded6432486883a.Statlib.Imported.Calibration24.phi at hb
        simp only [e, a, if_pos hn] at hb
        have hExp : Real.exp (kappa * ‖q n (Efficiency41.counts part x) -
            q n (Efficiency41.counts part y)‖) ≤ Real.exp (kappa * eta n) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hkappa.1)
        by_cases hκ : kappa = 0
        · simp only [hκ, if_pos rfl, sub_zero, one_mul] at hb ⊢
          exact hd.trans hb
        · simp only [if_neg hκ] at hb ⊢
          have hDiv := div_le_div_of_nonneg_right (sub_le_sub_right hExp 1) hkappa.1
          exact (mul_le_mul_of_nonneg_left hDiv (sub_nonneg.mpr hkappa.2)).trans hb
    · rw [hMapp n x, hMapp n y]
      simp only [H, if_neg (fun h : 0 < n ∧ 0 < eta n => het h.2), Kernel.const_apply]
      calc
        Measure.dirac b A = 1 * Measure.dirac b A := by rw [one_mul]
        _ ≤ ENNReal.ofReal (Real.exp (epsilon n)) * Measure.dirac b A := by
          apply mul_le_mul_left
          apply ENNReal.one_le_ofReal.mpr
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (hprivacy n hn).1
        _ ≤ _ := le_add_of_nonneg_right bot_le
  · filter_upwards [hnEv, heta] with n hn het
    intro x
    rw [hActive n hn het, hKlaw]
    have hm : Measurable (fun z : Vec m => T (q n (Efficiency41.counts part x)) + z) := by
      exact (by fun_prop : Continuous (fun z : Vec m => T (q n (Efficiency41.counts part x)) + z)).measurable
    rw [Measure.map_map (hg n) hm]
    have hT : T (q n (Efficiency41.counts part x)) = eta n • S n x := by
      change D • ((eta n / D) • F (Efficiency41.counts part x)) = _
      rw [hFS, smul_smul]
      congr 1
      field_simp [hD.ne']
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hscale : ((n : ℝ) * eta n)⁻¹ * eta n = (n : ℝ)⁻¹ := by
      field_simp [hn', het.ne']
    congr 1
    funext z
    change b + ((n : ℝ) * eta n)⁻¹ • (T (q n (Efficiency41.counts part x)) + z) =
      b + (n : ℝ)⁻¹ • S n x + ((n : ℝ) * eta n)⁻¹ • z
    rw [hT, smul_add, smul_smul, hscale, add_assoc]
  /- @proof-region region.target-node.session.446e3f7075b459d5 end -/

end Statlib.Imported

