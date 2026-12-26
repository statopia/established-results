import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Vocabulary
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Base
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.ProvedNodes.Node_1733699460_79ccb3af_1bb93531
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.ProvedNodes.Node_348160097_82d2027f_30ec0b99


open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem dyadic_taylor_error_59e19e9b : ∀ (d : ℕ) (hd : 0 < d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s),
    let u : ℕ := Nat.ceil s - 1
    ∃ C_T : ℝ, 0 < C_T ∧
      ∀ (J : ℕ), 1 ≤ J →
        let K : ℕ := 2 ^ J
        ∀ (f : UnitCube d → ℝ), f ∈ HolderClass d s 1 →
          let a : (Fin d → Fin (K + 1)) → UnitCube d := fun tau j =>
            ⟨((tau j).val : ℝ) / (K : ℝ), by
              have hK : 0 < (K : ℝ) := by
                dsimp [K]
                positivity
              have hTau : (tau j).val ≤ K := Nat.le_of_lt_succ (tau j).isLt
              exact ⟨div_nonneg (Nat.cast_nonneg _) hK.le,
                (div_le_one hK).2 (by exact_mod_cast hTau)⟩⟩
          let hat : (Fin d → Fin (K + 1)) → UnitCube d → ℝ := fun tau x =>
            ∏ j : Fin d, max 0 (1 - |(K : ℝ) * (x j : ℝ) - ((tau j).val : ℝ)|)
          let component : (Fin d → Fin (u + 1)) → UnitCube d → ℝ := fun alpha x =>
            ∑ tau : Fin d → Fin (K + 1),
              hat tau x * multiPartial (fun j => (alpha j).val) f (a tau) *
                (∏ j : Fin d, ((x j : ℝ) - (a tau j : ℝ)) ^ (alpha j).val) /
                (∏ j : Fin d, (Nat.factorial (alpha j).val : ℝ))
          let T : UnitCube d → ℝ := fun x =>
            ∑ alpha ∈ (Finset.univ : Finset (Fin d → Fin (u + 1))).filter
                (fun alpha => (∑ j : Fin d, (alpha j).val) ≤ u),
              component alpha x
          ∀ x : UnitCube d, |f x - T x| ≤ C_T * Real.rpow (K : ℝ) (-s) := by
  /- @proof-region region.target-node.session.d7b6438d11968a01 begin -/
  classical
  intro d hd s hs u
  have hs₀ : 0 < s := by
    have h : 0 ≤ (d : ℝ) / 2 := by positivity
    linarith
  obtain ⟨C, hC, hTaylor⟩ := statopia_math_node_348160097_82d2027f d hd s hs₀
  refine ⟨C, hC, ?_⟩
  intro J hJ K f hf a hat component T x
  have hK₀ : 0 < K := by dsimp [K]; positivity
  have hK : 0 < (K : ℝ) := by exact_mod_cast hK₀
  let coords : UnitCube d → (Fin d → ℝ) := fun y j => (y j : ℝ)
  let Q : Set (Fin d → ℝ) := {z | ∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1}
  let F : (Fin d → ℝ) → ℝ := fun z =>
    letI : Decidable (∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1) := Classical.propDecidable _
    if hz : ∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1 then
      f (fun j => ⟨z j, hz j⟩)
    else 0
  have hreg := holder_cube_regularity_79ccb3af d hd s hs 1 (by norm_num) f hf
  have hQ : Q = Set.Icc (0 : Fin d → ℝ) 1 := by
    ext z
    change (∀ j, 0 ≤ z j ∧ z j ≤ 1) ↔ _
    rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
    exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩,
      fun h j => ⟨h.1 j, h.2 j⟩⟩
  have hF : ContDiffOn ℝ (↑u) F Q := hreg.2.2.2.1
  rw [hQ] at hF
  have hcoords : Function.Injective coords := by
    intro y z hyz
    funext j
    apply Subtype.ext
    exact congrFun hyz j
  have hExt : ContDiffOn ℝ (↑u) (Function.extend coords f (fun _ => 0))
      (Set.Icc (0 : Fin d → ℝ) 1) := by
    apply hF.congr
    intro z hz
    have hz' : ∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1 := by
      have hzQ : z ∈ Q := hQ.symm ▸ hz
      exact hzQ
    let y : UnitCube d := fun j => ⟨z j, hz' j⟩
    have hy : coords y = z := rfl
    have hval : Function.extend coords f (fun _ => 0) z = f y := by
      rw [← hy]
      exact hcoords.extend_apply f (fun _ => 0) y
    rw [hval]
    dsimp only [F]
    rw [dif_pos hz']
  let A : Finset (Fin d → Fin (u + 1)) := Finset.univ.filter
    (fun α => (∑ j : Fin d, (α j).val) ≤ u)
  let P : UnitCube d → ℝ := fun y =>
    ∑ α ∈ A, (multiPartial (fun j => (α j).val) f y /
      (∏ j : Fin d, (Nat.factorial (α j).val : ℝ))) *
      (∏ j : Fin d, (coords x j - coords y j) ^ (α j).val)
  have hP (y : UnitCube d) : |f x - P y| ≤ C * Real.rpow ‖coords x - coords y‖ s := by
    have h := hTaylor 1 f (by norm_num) hExt hreg.2.2.2.2.2 y x
    change |f x - P y| ≤ C * 1 * Real.rpow ‖coords x - coords y‖ s at h
    simpa only [mul_one] using h
  let w : Fin d → Fin (K + 1) → ℝ := fun j i =>
    max 0 (1 - |(K : ℝ) * (x j : ℝ) - (i.val : ℝ)|)
  have hw (j : Fin d) : ∑ i : Fin (K + 1), w j i = 1 := by
    let z : ℝ := (K : ℝ) * (x j : ℝ)
    have hz₀ : 0 ≤ z := mul_nonneg hK.le (x j).property.1
    have hzK : z ≤ (K : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (x j).property.2 hK.le
    let k : ℕ := min (K - 1) (Nat.floor z)
    have hkK : k + 1 ≤ K := by
      have hk : k ≤ K - 1 := min_le_left _ _
      omega
    have hk₀ : (k : ℝ) ≤ z :=
      le_trans (by exact_mod_cast (min_le_right (K - 1) (Nat.floor z))) (Nat.floor_le hz₀)
    have hk₁ : z ≤ (k : ℝ) + 1 := by
      rcases le_total (K - 1) (Nat.floor z) with h | h
      · have he : k + 1 = K := by dsimp [k]; rw [min_eq_left h]; omega
        have he' : (k : ℝ) + 1 = (K : ℝ) := by exact_mod_cast he
        rwa [he']
      · have he : k = Nat.floor z := min_eq_right h
        rw [he]
        exact (Nat.lt_floor_add_one z).le
    let i₀ : Fin (K + 1) := ⟨k, by omega⟩
    let i₁ : Fin (K + 1) := ⟨k + 1, by omega⟩
    have hne : i₀ ≠ i₁ := by
      intro h
      have hv := congrArg Fin.val h
      change k = k + 1 at hv
      omega
    have hzero (i : Fin (K + 1)) (hi₀ : i ≠ i₀) (hi₁ : i ≠ i₁) : w j i = 0 := by
      have hv₀ : i.val ≠ k := fun h => hi₀ (Fin.ext h)
      have hv₁ : i.val ≠ k + 1 := fun h => hi₁ (Fin.ext h)
      have hdist : 1 ≤ |z - (i.val : ℝ)| := by
        rcases lt_or_gt_of_ne hv₀ with hi | hi
        · have h : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show i.val + 1 ≤ k by omega)
          apply le_trans _ (le_abs_self _)
          linarith
        · have h : (k : ℝ) + 2 ≤ (i.val : ℝ) := by exact_mod_cast (show k + 2 ≤ i.val by omega)
          apply le_trans _ (neg_le_abs _)
          linarith
      change max 0 (1 - |z - (i.val : ℝ)|) = 0
      exact max_eq_left (by linarith)
    have hsum : ∑ i ∈ ({i₀, i₁} : Finset (Fin (K + 1))), w j i =
        ∑ i : Fin (K + 1), w j i := by
      apply Finset.sum_subset (by simp)
      intro i _ hi
      apply hzero i
      · intro e; apply hi; simp [e]
      · intro e; apply hi; simp [e]
    rw [← hsum, Finset.sum_pair hne]
    change max 0 (1 - |z - (k : ℝ)|) + max 0 (1 - |z - ((k + 1 : ℕ) : ℝ)|) = 1
    push_cast
    rw [abs_of_nonneg (by linarith : 0 ≤ z - (k : ℝ)),
      abs_of_nonpos (by linarith : z - ((k : ℝ) + 1) ≤ 0),
      max_eq_right (by linarith : 0 ≤ 1 - (z - (k : ℝ))),
      max_eq_right (by linarith : 0 ≤ 1 - -(z - ((k : ℝ) + 1)))]
    ring
  have hsum : ∑ τ : Fin d → Fin (K + 1), hat τ x = 1 := by
    change (∑ τ : Fin d → Fin (K + 1), ∏ j, w j (τ j)) = 1
    rw [← Fintype.prod_sum w]
    simp only [hw, Finset.prod_const_one]
  have hnonneg (τ : Fin d → Fin (K + 1)) : 0 ≤ hat τ x := by
    change 0 ≤ ∏ j, w j (τ j)
    positivity
  have hdist (τ : Fin d → Fin (K + 1)) (hτ : hat τ x ≠ 0) :
      ‖coords x - coords (a τ)‖ ≤ (K : ℝ)⁻¹ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    have hj : w j (τ j) ≠ 0 := by
      intro hj
      apply hτ
      change (∏ l, w l (τ l)) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    have hb : |(K : ℝ) * (x j : ℝ) - ((τ j).val : ℝ)| ≤ 1 := by
      by_contra! hh
      apply hj
      change max 0 (1 - |(K : ℝ) * (x j : ℝ) - ((τ j).val : ℝ)|) = 0
      exact max_eq_left (by linarith)
    change ‖(x j : ℝ) - ((τ j).val : ℝ) / (K : ℝ)‖ ≤ (K : ℝ)⁻¹
    rw [Real.norm_eq_abs, ← one_div]
    have he : (x j : ℝ) - ((τ j).val : ℝ) / (K : ℝ) =
        ((K : ℝ) * (x j : ℝ) - ((τ j).val : ℝ)) / (K : ℝ) := by
      field_simp [ne_of_gt hK]
      <;> ring
    rw [he, abs_div, abs_of_pos hK]
    exact (div_le_div_iff_of_pos_right hK).2 hb
  have hT : T x = ∑ τ : Fin d → Fin (K + 1), hat τ x * P (a τ) := by
    change (∑ α ∈ A, ∑ τ : Fin d → Fin (K + 1),
      hat τ x * multiPartial (fun j => (α j).val) f (a τ) *
        (∏ j : Fin d, ((x j : ℝ) - (a τ j : ℝ)) ^ (α j).val) /
        (∏ j : Fin d, (Nat.factorial (α j).val : ℝ))) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ _
    dsimp only [P]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    change _ = hat τ x * ((multiPartial (fun j => (α j).val) f (a τ) /
      (∏ j : Fin d, (Nat.factorial (α j).val : ℝ))) *
      (∏ j : Fin d, ((x j : ℝ) - (a τ j : ℝ)) ^ (α j).val))
    ring
  have hdiff : f x - T x = ∑ τ : Fin d → Fin (K + 1), hat τ x * (f x - P (a τ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, hT]
  rw [hdiff]
  calc
    |∑ τ : Fin d → Fin (K + 1), hat τ x * (f x - P (a τ))| ≤
        ∑ τ : Fin d → Fin (K + 1), |hat τ x * (f x - P (a τ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ τ : Fin d → Fin (K + 1), hat τ x * (C * Real.rpow (K : ℝ) (-s)) := by
      apply Finset.sum_le_sum
      intro τ _
      by_cases hτ : hat τ x = 0
      · simp [hτ]
      rw [abs_mul, abs_of_nonneg (hnonneg τ)]
      apply mul_le_mul_of_nonneg_left _ (hnonneg τ)
      apply (hP (a τ)).trans
      apply mul_le_mul_of_nonneg_left _ hC.le
      calc
        Real.rpow ‖coords x - coords (a τ)‖ s ≤ Real.rpow (K : ℝ)⁻¹ s :=
          Real.rpow_le_rpow (norm_nonneg _) (hdist τ hτ) hs₀.le
        _ = (Real.rpow (K : ℝ) s)⁻¹ := Real.inv_rpow hK.le s
        _ = Real.rpow (K : ℝ) (-s) := (Real.rpow_neg hK.le s).symm
    _ = C * Real.rpow (K : ℝ) (-s) := by rw [← Finset.sum_mul, hsum, one_mul]
  /- @proof-region region.target-node.session.d7b6438d11968a01 end -/

end Statlib.Imported
