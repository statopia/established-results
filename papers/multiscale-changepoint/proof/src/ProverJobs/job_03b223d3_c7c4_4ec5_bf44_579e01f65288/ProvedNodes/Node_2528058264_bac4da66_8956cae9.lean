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
theorem dyadic_integer_band_mesh_bac4da66 : ∀ (n j : ℕ) (hn : 0 < n) (hj : 1 ≤ j),
    let R : ℝ := (n : ℝ) / (2 : ℝ) ^ (j + 1)
    let B : ℝ := ((j : ℝ) + 1) ^ (2 : ℕ)
    ∃ (h : ℕ) (C : Finset ℕ) (A : Finset (ℕ × ℕ)),
      0 < h ∧
      (1 < h → (h : ℝ) ≤ R / B) ∧
      (C.card : ℝ) ≤ 6 * (2 : ℝ) ^ j * B ∧
      (A.card : ℝ) ≤ 40 * (2 : ℝ) ^ j * B ^ (2 : ℕ) ∧
      (∀ s : ℕ, s ∈ C → s ≤ n) ∧
      (∀ p : ℕ × ℕ, p ∈ A →
        p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 < p.2 ∧ p.2 ≤ n ∧
          R / 2 ≤ ((p.2 - p.1 : ℕ) : ℝ)) ∧
      (∀ i k : ℕ, i < k → k ≤ n →
        R ≤ ((k - i : ℕ) : ℝ) → ((k - i : ℕ) : ℝ) ≤ 2 * R →
        ∃ s t : ℕ, (s, t) ∈ A ∧
          s ≤ i ∧ i ≤ min (s + h) n ∧
          t ≤ k ∧ k ≤ min (t + h) n ∧
          ((t - s : ℕ) : ℝ) ≤ ((k - i : ℕ) : ℝ) * (1 + 1 / B) ∧
          (h = 1 → s = i ∧ t = k)) := by
  /- @proof-region region.target-node.session.1071ab8ccd30cc1d begin -/
  intro n j hn hj R B
  classical
  let P : ℝ := (2 : ℝ) ^ j
  have hp : 1 ≤ P := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hp0 : 0 ≤ P := by linarith
  have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hb : 4 ≤ B := by
    dsimp [B]
    nlinarith [sq_nonneg ((j : ℝ) - 1)]
  have hb0 : 0 < B := by linarith
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < R := by
    dsimp [R]
    positivity
  have hnR : (n : ℝ) = (P * 2) * R := by
    have hden : 0 < P * 2 := by linarith
    dsimp [R]
    rw [pow_succ]
    change (n : ℝ) = (P * 2) * ((n : ℝ) / (P * 2))
    field_simp
  let f : ℕ := ⌊R / B⌋₊
  let h : ℕ := max 1 f
  have hh1 : 1 ≤ h := le_max_left _ _
  have hfh : f ≤ h := le_max_right _ _
  have hh : 0 < h := by omega
  have hh' : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hsmall : 1 < h → (h : ℝ) ≤ R / B := by
    intro hlt
    have hf : 1 ≤ f := by
      by_contra! hc
      have hf0 : f = 0 := by omega
      simp [h, hf0] at hlt
    have he : h = f := max_eq_right hf
    rw [he]
    exact Nat.floor_le (by positivity)
  have hrh : R / (h : ℝ) ≤ 2 * B := by
    have hc : f + 1 ≤ 2 * h := by omega
    have hc' : (f : ℝ) + 1 ≤ 2 * (h : ℝ) := by exact_mod_cast hc
    have hlt : R / B < 2 * (h : ℝ) := (Nat.lt_floor_add_one (R / B)).trans_le hc'
    have hm := (div_lt_iff₀ hb0).mp hlt
    apply (div_le_iff₀ hh').mpr
    linarith only [hm]
  let D : ℕ := ⌊2 * R / (h : ℝ)⌋₊
  let U := Finset.range (n / h + 1)
  let V := Finset.range (D + 2)
  let F : ℕ × ℕ → ℕ × ℕ := fun q => (q.1 * h, (q.1 + q.2) * h)
  let C := U.image (fun u => u * h)
  let Q : ℕ × ℕ → Prop := fun p => p.1 < p.2 ∧ p.2 ≤ n ∧ R / 2 ≤ ((p.2 - p.1 : ℕ) : ℝ)
  let S := (U ×ˢ V).image F
  let A := S.filter Q
  have hmulmem (u : ℕ) (hu : u * h ≤ n) : u * h ∈ C := by
    apply Finset.mem_image.mpr
    refine ⟨u, Finset.mem_range.mpr ?_, rfl⟩
    have := (Nat.le_div_iff_mul_le hh).mpr hu
    omega
  have hU : (U.card : ℝ) ≤ 5 * P * B := by
    have hq : ((n / h : ℕ) : ℝ) ≤ (n : ℝ) / (h : ℝ) := by
      apply (le_div_iff₀ hh').mpr
      exact_mod_cast Nat.div_mul_le_self n h
    have hnq : (n : ℝ) / (h : ℝ) ≤ 4 * P * B := calc
      (n : ℝ) / (h : ℝ) = (P * 2) * (R / (h : ℝ)) := by rw [hnR]; ring
      _ ≤ (P * 2) * (2 * B) := mul_le_mul_of_nonneg_left hrh (by linarith)
      _ = 4 * P * B := by ring
    have hPB := mul_le_mul_of_nonneg_left (show 1 ≤ B by linarith) hp0
    simp only [U, Finset.card_range, Nat.cast_add, Nat.cast_one]
    linarith only [hq, hnq, hPB, hp]
  have hV : (V.card : ℝ) ≤ 6 * B := by
    have hD : (D : ℝ) ≤ 2 * R / (h : ℝ) := Nat.floor_le (by positivity)
    have hD' : (D : ℝ) ≤ 4 * B := by
      calc
        (D : ℝ) ≤ 2 * R / (h : ℝ) := hD
        _ = 2 * (R / (h : ℝ)) := by ring
        _ ≤ 4 * B := by linarith only [hrh]
    simp only [V, Finset.card_range, Nat.cast_add, Nat.cast_ofNat]
    linarith only [hD', hb]
  have hC : (C.card : ℝ) ≤ 6 * P * B := by
    have hc : C.card ≤ U.card := Finset.card_image_le
    have hc' : (C.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hc
    have hpb : 0 ≤ P * B := mul_nonneg hp0 hb0.le
    linarith only [hc', hU, hpb]
  have hA : (A.card : ℝ) ≤ 40 * P * B ^ 2 := by
    have ha : A.card ≤ U.card * V.card := calc
      A.card ≤ S.card := Finset.card_filter_le S Q
      _ ≤ (U ×ˢ V).card := Finset.card_image_le
      _ = U.card * V.card := Finset.card_product U V
    have ha' : (A.card : ℝ) ≤ (U.card : ℝ) * (V.card : ℝ) := by exact_mod_cast ha
    have hv0 : (0 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (show 0 ≤ V.card by omega)
    have hu0 : 0 ≤ 5 * P * B := mul_nonneg (mul_nonneg (by norm_num) hp0) hb0.le
    have hm := mul_le_mul hU hV hv0 hu0
    have hpb : 0 ≤ P * B ^ 2 := mul_nonneg hp0 (sq_nonneg B)
    linarith only [ha', hm, hpb]
  refine ⟨h, C, A, hh, hsmall, hC, hA, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    have hul : u < n / h + 1 := Finset.mem_range.mp hu
    exact (Nat.le_div_iff_mul_le hh).mp (by omega)
  · intro p hpA
    obtain ⟨hpS, hst, htn, hlen⟩ := Finset.mem_filter.mp hpA
    obtain ⟨⟨u, d⟩, _, rfl⟩ := Finset.mem_image.mp hpS
    change u * h < (u + d) * h at hst
    change (u + d) * h ≤ n at htn
    exact ⟨hmulmem u (hst.le.trans htn), hmulmem (u + d) htn, hst, htn, hlen⟩
  · intro i k hik hkn hlow hupp
    let u := i / h
    let v := k / h
    let s := u * h
    let t := v * h
    have huv : u ≤ v := Nat.div_le_div_right hik.le
    have hst : s ≤ t := Nat.mul_le_mul_right h huv
    have hsi : s ≤ i := Nat.div_mul_le_self i h
    have htk : t ≤ k := Nat.div_mul_le_self k h
    have his : i < s + h := by
      have he : i % h + s = i := by simpa [s, u, mul_comm] using Nat.mod_add_div i h
      have hm := Nat.mod_lt i hh
      omega
    have hkt : k < t + h := by
      have he : k % h + t = k := by simpa [t, v, mul_comm] using Nat.mod_add_div k h
      have hm := Nat.mod_lt k hh
      omega
    have hexact (he : h = 1) : s = i ∧ t = k := by simp [s, t, u, v, he]
    let L : ℝ := ((k - i : ℕ) : ℝ)
    let M : ℝ := ((t - s : ℕ) : ℝ)
    change R ≤ L at hlow
    change L ≤ 2 * R at hupp
    have hbounds : L - (h : ℝ) ≤ M ∧ M ≤ L + (h : ℝ) := by
      have hsi' : (s : ℝ) ≤ (i : ℝ) := by exact_mod_cast hsi
      have htk' : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk
      have his' : (i : ℝ) < (s : ℝ) + (h : ℝ) := by exact_mod_cast his
      have hkt' : (k : ℝ) < (t : ℝ) + (h : ℝ) := by exact_mod_cast hkt
      dsimp [L, M]
      rw [Nat.cast_sub hik.le, Nat.cast_sub hst]
      constructor <;> linarith only [hsi', htk', his', hkt']
    have hinflate : L + L / B = L * (1 + 1 / B) := by ring
    have hgood : R / 2 ≤ M ∧ M ≤ L * (1 + 1 / B) := by
      rw [← hinflate]
      by_cases he : h = 1
      · obtain ⟨hs, ht⟩ := hexact he
        have hm : M = L := by simp [M, L, hs, ht]
        have hLB : 0 ≤ L / B := div_nonneg (hr.le.trans hlow) hb0.le
        constructor <;> linarith only [hm, hlow, hr, hLB]
      · have hle := hsmall (show 1 < h by omega)
        have htwo : 2 * (h : ℝ) ≤ R := by
          have hhB := (le_div_iff₀ hb0).mp hle
          have hm := mul_le_mul_of_nonneg_left (show 2 ≤ B by linarith) hh'.le
          linarith only [hhB, hm]
        have hLB := hle.trans (div_le_div_of_nonneg_right hlow hb0.le)
        exact ⟨by linarith only [htwo, hbounds.1, hlow], by linarith only [hLB, hbounds.2]⟩
    have hst' : s < t := by
      by_contra! hc
      have he : s = t := hst.antisymm hc
      have hz : M = 0 := by simp [M, he]
      linarith only [hz, hgood.1, hr]
    let d := v - u
    have huv' : u + d = v := by dsimp [d]; omega
    have hm : M = (d : ℝ) * (h : ℝ) := by
      have he : s + d * h = t := by
        dsimp [s, t]
        rw [← add_mul, huv']
      have hd : t - s = d * h := by omega
      simp only [M, hd, Nat.cast_mul]
    have hd : d < D + 2 := by
      have hlt : 2 * R / (h : ℝ) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle : (d : ℝ) ≤ 2 * R / (h : ℝ) + 1 := by
        have he : (2 * R / (h : ℝ) + 1) * (h : ℝ) = 2 * R + (h : ℝ) := by
          field_simp [ne_of_gt hh'] <;> ring
        have hmul : (d : ℝ) * (h : ℝ) ≤ (2 * R / (h : ℝ) + 1) * (h : ℝ) := by
          rw [he]
          linarith only [hm, hbounds.2, hupp]
        have hdiv := (le_div_iff₀ hh').mpr hmul
        rwa [show ((2 * R / (h : ℝ) + 1) * (h : ℝ)) / (h : ℝ) =
          2 * R / (h : ℝ) + 1 by field_simp [ne_of_gt hh']] at hdiv
      have : (d : ℝ) < (D : ℝ) + 2 := by linarith only [hle, hlt]
      exact_mod_cast this
    have huU : u ∈ U := Finset.mem_range.mpr (by
      have := Nat.div_le_div_right (c := h) (hik.le.trans hkn)
      change i / h < n / h + 1
      omega)
    have hpS : (s, t) ∈ S := Finset.mem_image.mpr
      ⟨(u, d), Finset.mem_product.mpr ⟨huU, Finset.mem_range.mpr hd⟩, by simp [F, s, t, huv']⟩
    exact ⟨s, t, Finset.mem_filter.mpr ⟨hpS, hst', htk.trans hkn, hgood.1⟩,
      hsi, le_min his.le (hik.le.trans hkn), htk, le_min hkt.le hkn, hgood.2, hexact⟩
  /- @proof-region region.target-node.session.1071ab8ccd30cc1d end -/

end Statlib.Imported

