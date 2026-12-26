import ZeroSplit
import HighOrderAcc

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators Matrix.Norms.L2Operator

namespace LipschitzNN

/-! ## Zero-order coefficient envelopes and scanned components -/

noncomputable def zeroMinIndex {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) : Fin (activeList σ).length :=
  Classical.choose (Finset.exists_min_image
    (Finset.univ : Finset (Fin (activeList σ).length))
    (fun j => activeH σ (activeEquiv σ j).1)
    ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hr⟩, Finset.mem_univ _⟩)

lemma zeroMinIndex_le {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (j : Fin (activeList σ).length) :
    activeH σ (activeEquiv σ (zeroMinIndex σ hr)).1 ≤
      activeH σ (activeEquiv σ j).1 :=
  (Classical.choose_spec (Finset.exists_min_image
    (Finset.univ : Finset (Fin (activeList σ).length))
    (fun j => activeH σ (activeEquiv σ j).1)
    ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hr⟩, Finset.mem_univ _⟩)).2 j (Finset.mem_univ j)

noncomputable def zeroMinH {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) : ℝ :=
  activeH σ (activeEquiv σ (zeroMinIndex σ hr)).1

lemma zeroMinH_pos {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) : 0 < zeroMinH σ hr :=
  activeH_pos σ _

lemma zeroMinH_nonneg {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) : 0 ≤ zeroMinH σ hr :=
  (zeroMinH_pos σ hr).le

lemma zeroMinH_le_one {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) : zeroMinH σ hr ≤ 1 :=
  activeH_le_one σ _

lemma zeroMinH_le {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (j : Fin (activeList σ).length) :
    zeroMinH σ hr ≤ activeH σ (activeEquiv σ j).1 :=
  zeroMinIndex_le σ hr j

noncomputable def zeroEnvelope {d J : ℕ} (s : ℝ)
    (σ : Fin d → Option (Fin J)) (hr : 1 ≤ (activeList σ).length) : ℝ :=
  (2 : ℝ) ^ d * zeroMinH σ hr * zeroEnvelopeFactor s σ

lemma zeroEnvelope_pos {d J : ℕ} {s : ℝ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) : 0 < zeroEnvelope s σ hr := by
  unfold zeroEnvelope
  have hfac : 0 < zeroEnvelopeFactor s σ := by
    unfold zeroEnvelopeFactor zeroWeightProduct
    exact Finset.prod_pos (fun j _ => Real.rpow_pos_of_pos (activeH_pos σ _) _)
  exact mul_pos (mul_pos (by positivity) (zeroMinH_pos σ hr)) hfac

lemma zeroEnvelope_nonneg {d J : ℕ} {s : ℝ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) : 0 ≤ zeroEnvelope s σ hr :=
  (zeroEnvelope_pos σ hr).le

/-- The normalized scanner coefficient array for a nonempty active pattern. -/
noncomputable def zeroScannerCoeff {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (σ : Fin d → Option (Fin J)) (hr : 1 ≤ (activeList σ).length)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (a : Scan.OuterCell (zeroLev σ hr)) (a0 : Scan.InnerCell (zeroLev σ hr)) : ℝ :=
  zeroCoeff σ ε f (zeroCellPoint σ hr a a0)
    (zeroCellPoint_mem_cube σ hr a a0) / zeroScale s σ

lemma zeroScannerCoeff_bound {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin d → Option (Fin J)) (hne : σ ≠ fun _ => none)
    (hr : 1 ≤ (activeList σ).length)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (a : Scan.OuterCell (zeroLev σ hr)) (a0 : Scan.InnerCell (zeroLev σ hr)) :
    |zeroScannerCoeff (s := s) (f := f) σ hr ε a a0| ≤
      zeroEnvelope s σ hr := by
  classical
  let r := (activeList σ).length
  have hscale : 0 < zeroScale s σ := zeroScale_pos σ
  by_cases hr2 : 2 ≤ r
  · let j0 := zeroMinIndex σ hr
    have hsharp := zeroCoeff_div_scale_sharp_le (f := f) hf hd hs σ
      (by simpa [r] using hr2) ε (zeroCellPoint σ hr a a0)
      (zeroCellPoint_mem_cube σ hr a a0) j0
    simpa [zeroScannerCoeff, zeroEnvelope, zeroMinH, zeroMinIndex, j0, r,
      abs_div, abs_of_pos hscale] using hsharp
  · have hr1 : r = 1 := by omega
    have hone := zeroCoeff_one_sharp (f := f) hf hd hs σ (by simpa [r] using hr1)
      ε (zeroCellPoint σ hr a a0) (zeroCellPoint_mem_cube σ hr a a0)
    let H := activeH σ (activeEquiv σ (zeroMinIndex σ hr)).1
    have hmin : zeroMinH σ hr = H := rfl
    haveI : Subsingleton (Fin r) := by
      refine ⟨fun i j => Fin.ext ?_⟩
      have hi := i.isLt
      have hj := j.isLt
      omega
    have hprod_eq : (∏ j : Fin r,
        (activeH σ (activeEquiv σ j).1) ^ (2 : ℝ)) = H ^ (2 : ℝ) := by
      simpa [H, r] using Fintype.prod_subsingleton
        (fun j : Fin r => (activeH σ (activeEquiv σ j).1) ^ (2 : ℝ))
        (zeroMinIndex σ hr)
    have hcoeff : |zeroCoeff σ ε f (zeroCellPoint σ hr a a0)
        (zeroCellPoint_mem_cube σ hr a a0)| ≤
        (2 : ℝ) ^ r * H ^ (2 : ℝ) := by
      calc
        _ ≤ (2 : ℝ) ^ r *
            (∏ j : Fin r, (activeH σ (activeEquiv σ j).1) ^ (2 : ℝ)) := by
              simpa [r] using hone
        _ = (2 : ℝ) ^ r * H ^ (2 : ℝ) := by rw [hprod_eq]
    have hdiv : |zeroCoeff σ ε f (zeroCellPoint σ hr a a0)
        (zeroCellPoint_mem_cube σ hr a a0)| / zeroScale s σ ≤
        ((2 : ℝ) ^ r * H ^ (2 : ℝ)) / zeroScale s σ :=
      div_le_div_of_nonneg_right hcoeff hscale.le
    have hRHS : ((2 : ℝ) ^ r * H ^ (2 : ℝ)) / zeroScale s σ ≤
        zeroEnvelope s σ hr := by
      have hHpos : 0 < H := zeroMinH_pos σ hr
      have hHle : H ≤ 1 := zeroMinH_le_one σ hr
      have hκpos : 0 < zeroKappa d s := zeroKappa_pos (by omega) hs
      have hscale_eq : zeroScale s σ = H ^ zeroKappa d s := by
        unfold zeroScale zeroWeightProduct
        change (∏ j : Fin r,
          (activeH σ (activeEquiv σ j).1) ^ zeroKappa d s) = H ^ zeroKappa d s
        simpa [H, r] using Fintype.prod_subsingleton
          (fun j : Fin r => (activeH σ (activeEquiv σ j).1) ^ zeroKappa d s)
          (zeroMinIndex σ hr)
      have hfac_eq : zeroEnvelopeFactor s σ = H ^ zeroEta d s := by
        unfold zeroEnvelopeFactor zeroWeightProduct
        change (∏ j : Fin r,
          (activeH σ (activeEquiv σ j).1) ^ zeroEta d s) = H ^ zeroEta d s
        simpa [H, r] using Fintype.prod_subsingleton
          (fun j : Fin r => (activeH σ (activeEquiv σ j).1) ^ zeroEta d s)
          (zeroMinIndex σ hr)
      have hbase : H ^ (2 : ℝ) / zeroScale s σ ≤ H * zeroEnvelopeFactor s σ := by
        have hexp : (1 : ℝ) + zeroEta d s ≤ 2 - zeroKappa d s := by
          have h1 : zeroEta d s ≤ 1 - zeroKappa d s := by
            have hz : (1 / 2 : ℝ) *
                min (1 / 2 : ℝ) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) ≤ 1 / 4 :=
              zeroZeta_le_quarter d s
            unfold zeroEta zeroKappa zeroZeta
            nlinarith
          linarith
        rw [hscale_eq, hfac_eq]
        calc
          H ^ (2 : ℝ) / H ^ zeroKappa d s
              = H ^ ((2 : ℝ) - zeroKappa d s) := by
                rw [Real.rpow_sub hHpos]
          _ ≤ H ^ ((1 : ℝ) + zeroEta d s) :=
                Real.rpow_le_rpow_of_exponent_ge hHpos hHle hexp
          _ = H ^ (1 : ℝ) * H ^ zeroEta d s := by
                rw [Real.rpow_add hHpos]
          _ = H * H ^ zeroEta d s := by rw [Real.rpow_one]
      have hpow2 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ d := by
        apply pow_le_pow_right₀ (by norm_num)
        have hrle : r ≤ d := by
          dsimp [r]
          simpa using List.length_filter_le (fun i : Fin d => Option.isSome (σ i))
            (List.finRange d)
        exact hrle
      calc
        ((2 : ℝ) ^ r * H ^ (2 : ℝ)) / zeroScale s σ
            = (2 : ℝ) ^ r * (H ^ (2 : ℝ) / zeroScale s σ) := by ring
        _ ≤ (2 : ℝ) ^ d * (H * zeroEnvelopeFactor s σ) := by
          apply mul_le_mul
          · exact hpow2
          · exact hbase
          · exact div_nonneg (by positivity) hscale.le
          · positivity
        _ = zeroEnvelope s σ hr := by
          rw [zeroEnvelope, hmin]
          ring
    calc
      |zeroScannerCoeff (s := s) (f := f) σ hr ε a a0|
          = |zeroCoeff σ ε f (zeroCellPoint σ hr a a0)
              (zeroCellPoint_mem_cube σ hr a a0)| / zeroScale s σ := by
            simp [zeroScannerCoeff, abs_div, abs_of_pos hscale]
      _ ≤ ((2 : ℝ) ^ r * H ^ (2 : ℝ)) / zeroScale s σ := hdiv
      _ ≤ zeroEnvelope s σ hr := hRHS

end LipschitzNN
