import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_1455910016_242a906e_2d08ea81
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_1817259388_f02ce40f_45814894
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_2585676536_91b1ecb8_f2ed983a
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_3245200011_f0d6893b_10b878dc
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_3631311286_cc3b4f03_b9af1f88
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_43605854_9e9ad872_7d436311
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_513411072_06c4c8b0_6ee146de





open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem grouped_taylor_network_80cc1188 : ∀ (d J : ℕ) (hd : 2 ≤ d) (hJ : 1 ≤ J)
    (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s)
    (f : UnitCube d → ℝ) (hf : f ∈ HolderClass d s 1)
    (r : ℕ) (hr : 1 ≤ r) (hr_le : r ≤ min d (Nat.ceil s - 1))
    (α : Fin d → ℕ) (hα : (∑ i : Fin d, α i) = r)
    (η : TaylorDyadic.Parity α) (lam : TaylorDyadic.Group α J)
    (D : ℕ) (hD : 1 ≤ D),
    let K : ℕ := 2 ^ J
    let h : ℝ := TaylorDyadic.mesh J
    let q : ℕ := Fintype.card (TaylorDyadic.Active α)
    let p : ℕ := lam.1.card
    let g : UnitCube d → ℝ := fun y =>
      multiPartial α f y / (∏ i : Fin d, ((α i).factorial : ℝ))
    let U : UnitCube d → ℝ := TaylorDyadic.component (α := α) (J := J) g η lam
    let dStar : ℝ := TaylorDyadic.groupMax (α := α) (J := J) g η lam
    let cLam : ℝ := ∏ j : lam.1,
      Real.rpow (TaylorDyadic.mesh (lam.2.1 j).val) (lowOrderKappa d s)
    let e : TaylorDyadic.Cells lam → ℝ := fun kb =>
      (((2 : ℝ) ^ q)⁻¹ * h ^ r / cLam) *
        TaylorDyadic.groupCoefficient (α := α) (J := J) g η lam kb
    let nLam : ℕ := K ^ q * (∏ j : lam.1, (2 : ℕ) ^ (lam.2.1 j).val)
    let md : ℕ := lowOrderM d
    let bd : ℕ := Nat.ceil (Real.logb 2 (90 * ((2.1 : ℝ) ^ md - 1)))
    let gammaProd : ℝ := (6 * Real.sqrt (2 * Real.exp 1)) ^ md
    let productDepth : ℕ := md * (D + bd) + 1
    let err : ℝ := ((2 : ℝ) ^ (2 * D))⁻¹
    0 < dStar →
    ∀ productNet : ReLUNet (2 * d) productDepth,
      (∀ k : Fin (productDepth + 2), productNet.p k.val ≤ 20 * d) →
      productNet.ssnp ≤ gammaProd →
      (∀ z : UnitCube (2 * d), productNet.eval (fun j => (z j : ℝ)) ∈ Set.Icc (0 : ℝ) 1) →
      (∀ z : UnitCube (2 * d),
        |productNet.eval (fun j => (z j : ℝ)) - (∏ j : Fin (2 * d), (z j : ℝ))| ≤ err) →
      ∃ (L : ℕ) (N : ReLUNet d L),
        0 < L ∧ L ≤ (6 * d + 4) * nLam + productDepth ∧
        (∀ k : Fin (L + 2), N.p k.val ≤ lowOrderW d - d - 1) ∧
        N.ssnp ≤ lowOrderGBase d ∧
        (∀ x : UnitCube d, |N.eval (fun j => (x j : ℝ))| ≤ (4 : ℝ) ^ d) ∧
        (∀ x : UnitCube d, |N.eval (fun j => (x j : ℝ)) - U x / cLam| ≤
          (2 : ℝ) ^ p * h ^ r * dStar * err / cLam) := by
  /- @proof-region region.target-node.session.8f1b25661a222712 begin -/
  intro d J hd hJ s hs f hf r hr hr_le α hα η lam D hD
  intro K h q p g U dStar cLam e nLam md bd gammaProd productDepth err
  intro hStar productNet hProdWidth hProdSSNP hProdRange hProdErr
  have hpartial : ∀ x : UnitCube d, |multiPartial α f x| ≤ 1 := by
    exact (hf.1 α (hα.trans_le (le_trans hr_le (min_le_right _ _)))).2
  have hg : ∀ x : UnitCube d, |g x| ≤ 1 := by
    intro x
    have hfac : (1 : ℝ) ≤ ∏ i : Fin d, ((α i).factorial : ℝ) := by
      apply Finset.one_le_prod
      intro i
      have hpos : 0 < (α i).factorial := Nat.factorial_pos _
      exact_mod_cast (show 1 ≤ (α i).factorial by omega)
    have hpos : 0 < ∏ i : Fin d, ((α i).factorial : ℝ) := lt_of_lt_of_le zero_lt_one hfac
    change |multiPartial α f x / (∏ i : Fin d, ((α i).factorial : ℝ))| ≤ 1
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact (hpartial x).trans hfac
  have hrpos : 0 < (∑ i : Fin d, α i) := by rw [hα]; omega
  have hFactor := (taylor_dyadic_factorization_f02ce40f d J hd hJ α hrpos f
    (fun tau => hg (gridVertex (pow_pos (by decide : 0 < (2 : ℕ)) J) tau))).2 η lam
  have hU : ∀ x, |U x| ≤ ((2 : ℝ) ^ q)⁻¹ * h ^ r * dStar := by
    intro x
    simpa only [hα] using hFactor.1 x
  obtain ⟨hc, hc_le, hRescale⟩ :=
    taylor_coefficient_rescaling_9e9ad872 d J hd hJ s hs f hf r hr hr_le α hα η lam
  let A : ℝ := ((2 : ℝ) ^ q)⁻¹ * h ^ r * dStar / cLam
  have hh : 0 < h := by change 0 < ((2 : ℝ) ^ J)⁻¹; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hUscaled : ∀ x, |U x / cLam| ≤ A := by
    intro x
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (hU x) hc.le
  let Active := TaylorDyadic.Active α
  let Detail := ↥lam.1
  let Endp := {j : TaylorDyadic.Inactive α // j ∉ lam.1}
  let n := q + p
  let z := Fintype.card Endp
  let iA : Active ≃ Fin q := Fintype.equivFin _
  let iS : Detail ≃ Fin p := by
    simpa only [p, Detail, Fintype.card_coe] using (Fintype.equivFin (↥lam.1))
  let iZ : Endp ≃ Fin z := Fintype.equivFin _
  let iT : Active ⊕ Detail ≃ Fin n := (iA.sumCongr iS).trans finSumFinEquiv
  let iI : Detail ⊕ Endp ≃ TaylorDyadic.Inactive α := Equiv.sumCompl (· ∈ lam.1)
  let iInact : TaylorDyadic.Inactive α ≃ {i : Fin d // ¬0 < α i} :=
    { toFun := fun i => ⟨i.val, by rw [i.property]; omega⟩
      invFun := fun i => ⟨i.val, Nat.eq_zero_of_not_pos i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let iCube : Active ⊕ (Detail ⊕ Endp) ≃ Fin d :=
    (Equiv.sumCongr (Equiv.refl _) (iI.trans iInact)).trans (Equiv.sumCompl (fun i => 0 < α i))
  have hDim : n + z = d := by
    simpa [n, z, q, p, Active, Detail, Endp, add_assoc] using Fintype.card_congr iCube
  have hnd : n ≤ d := by omega
  have hqn : q ≤ n := by omega
  have hq : 1 ≤ q := by
    suffices Nonempty Active by exact Fintype.card_pos_iff.mpr this
    by_contra hN
    have hzero (i : Fin d) : α i = 0 := by
      by_contra hi
      exact hN ⟨⟨i, by omega⟩⟩
    simpa [hzero] using hrpos
  have hqr : q ≤ r := by
    have heq : (∑ i : Active, α i.val) = r := by
      rw [← hα, ← Fintype.sum_equiv iCube (fun i => α (iCube i)) α (fun _ => rfl)]
      rw [Fintype.sum_sum_type]
      change (∑ i : Active, α i.val) = (∑ i : Active, α i.val) + ∑ a, α (iI a).val
      have hz : (∑ a, α (iI a).val) = 0 := Finset.sum_eq_zero (fun a _ => (iI a).property)
      rw [hz, add_zero]
    rw [← heq]
    change Fintype.card Active ≤ _
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset Active))
      (f := fun _ => 1) (g := fun i : Active => α i.val) (fun i _ => i.property))
  have hK2 : 2 ≤ K := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show J ≠ 0 by omega)
    change 2 ≤ 2 ^ J
    rw [hj, pow_succ]
    have hp2 : 0 < (2 : ℕ) ^ j := by positivity
    omega
  have hCastK : (K : ℝ) = (2 : ℝ) ^ J := by simp [K]
  have hhK : h = (K : ℝ)⁻¹ := by rw [hCastK]; rfl
  have hh2 : h ≤ 1 / 2 := by
    rw [hhK]
    have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hKR)
  let scale : ℝ := ((2 : ℝ) ^ q)⁻¹ * h ^ r / cLam
  have hScale : 0 < scale := by dsimp only [scale]; positivity
  have hSup : sSup (Set.range (fun kb : TaylorDyadic.Cells lam => |e kb|)) = A := by
    have hsc : A = scale * dStar := by dsimp only [A, scale]; ring
    let coeff : TaylorDyadic.Cells lam → ℝ := fun kb => TaylorDyadic.groupCoefficient g η lam kb
    have hE (kb : TaylorDyadic.Cells lam) : |e kb| = scale * |coeff kb| := by
      change |scale * coeff kb| = _
      rw [abs_mul, abs_of_pos hScale]
    have hCd : dStar = sSup (Set.range (fun kb => |coeff kb|)) := rfl
    have hCB := (Set.finite_range (fun kb => |coeff kb|)).bddAbove
    have hEB := (Set.finite_range (fun kb : TaylorDyadic.Cells lam => |e kb|)).bddAbove
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨kb, rfl⟩
      change |e kb| ≤ A
      rw [hE, hsc, hCd]
      exact mul_le_mul_of_nonneg_left (le_csSup hCB ⟨kb, rfl⟩) hScale.le
    · rw [hsc, ← le_div_iff₀' hScale, hCd]
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨kb, rfl⟩
      change |coeff kb| ≤ _
      rw [le_div_iff₀' hScale, ← hE]
      exact le_csSup hEB ⟨kb, rfl⟩
  let H : Detail → ℝ := fun j => TaylorDyadic.mesh (lam.2.1 j).val
  let dim : Active ⊕ Detail → ℕ := Sum.elim (fun _ => K) (fun j => 2 ^ (lam.2.1 j).val)
  let grid : Fin n → ℕ := fun v => dim (iT.symm v)
  let t : Fin n → ℝ := fun v => (grid v : ℝ)⁻¹
  have hgrid : ∀ v, 0 < grid v := by
    intro v
    dsimp only [grid]
    cases iT.symm v <;> simp [dim, K, pow_pos]
  have hgridA (i : Active) : grid (iT (.inl i)) = K := by simp [grid, dim]
  have hgridS (j : Detail) : grid (iT (.inr j)) = 2 ^ (lam.2.1 j).val := by simp [grid, dim]
  have htA (i : Active) : t (iT (.inl i)) = h := by rw [show t _ = (grid (iT (.inl i)) : ℝ)⁻¹ by rfl, hgridA, ← hhK]
  have htS (j : Detail) : t (iT (.inr j)) = H j := by simp [t, hgridS, H, TaylorDyadic.mesh]
  have htEither (v : Fin n) : t v = h ∨ ∃ j : Detail, t v = H j := by
    obtain ⟨a | j, rfl⟩ := iT.surjective v
    · exact Or.inl (htA a)
    · exact Or.inr ⟨j, htS j⟩
  have htHead : t ⟨0, by omega⟩ = h := by
    let a := iA.symm ⟨0, hq⟩
    have ha : iT (.inl a) = ⟨0, by omega⟩ := by
      apply Fin.ext
      simp [iT, a]
      rw [finSumFinEquiv_apply_left]
      rfl
    rw [← ha, htA]
  let cellIso : ((v : Fin n) → Fin (grid v)) ≃ TaylorDyadic.Cells lam :=
    ((Equiv.piCongrLeft (fun a : Active ⊕ Detail => Fin (dim a)) iT.symm).trans
      (Equiv.sumPiEquivProdPi (fun a : Active ⊕ Detail => Fin (dim a))))
  let array : ((v : Fin n) → Fin (grid v)) → ℝ := fun kb => e (cellIso kb)
  have hArraySup : sSup (Set.range (fun kb => |array kb|)) = A := by
    rw [← hSup]
    congr 1
    ext a
    constructor
    · rintro ⟨kb, rfl⟩
      exact ⟨cellIso kb, rfl⟩
    · rintro ⟨kb, rfl⟩
      obtain ⟨k, rfl⟩ := cellIso.surjective kb
      exact ⟨k, rfl⟩
  have hCells : (∏ v : Fin n, grid v) = nLam := by
    rw [← Fintype.prod_equiv iT dim grid (fun a => by simp [grid])]
    rw [Fintype.prod_sum_type]
    change (∏ _ : Active, K) * (∏ j : Detail, (2 : ℕ) ^ (lam.2.1 j).val) = nLam
    rw [Finset.prod_const, Finset.univ_eq_attach lam.1]
    rfl
  have hRealCells : (nLam : ℝ) = (K : ℝ) ^ q * ∏ j : Detail, (H j)⁻¹ := by
    unfold nLam
    push_cast
    rw [Finset.univ_eq_attach lam.1]
    simp only [H, TaylorDyadic.mesh, inv_inv]
    congr 1
  have hQuadratic (v : Fin n) :
      ((∏ v : Fin n, grid v : ℕ) : ℝ) * (sSup (Set.range fun kb => |array kb|)) ^ 2 / (t v)^2 ≤
        (4 : ℝ) ^ (d-q) := by
    have hb := (hRescale (t v) (htEither v)).2.1
    change (K : ℝ) ^ q * (∏ j : Detail, (H j)⁻¹) *
      (sSup (Set.range fun kb => |e kb|)) ^ 2 / (t v)^2 ≤ (4 : ℝ) ^ (d-q) at hb
    rwa [hCells, hArraySup, hRealCells, ← hSup]
  have hLinear (v : Fin n) : A / Real.rpow (t v) (3/2) ≤ (2 : ℝ) ^ (d - q) := by
    have hb := (hRescale (t v) (htEither v)).2.2
    change sSup (Set.range fun kb => |e kb|) / Real.rpow (t v) (3/2) ≤ (2 : ℝ) ^ (d - q) at hb
    rwa [hSup] at hb
  obtain ⟨hScanBudget, Lscan, scan, hLscan, hLscan_le, hScanWidth, hScanNorm, hScanEval, hScanPad⟩ :=
    parity_array_scanner_f0d6893b d n q hq hqn hnd grid hgrid array
      (htHead.trans_le hh2) (hArraySup.symm ▸ hA) hQuadratic
  let iSpace : Active ⊕ Detail → Fin d := Sum.elim Subtype.val (fun j => j.val.val)
  let subX (x : UnitCube d) : UnitCube n := fun v => x (iSpace (iT.symm v))
  let tensor (x : UnitCube d) : ℝ := ∑ kb : (v : Fin n) → Fin (grid v), array kb *
    ∏ v : Fin n, (2 / t v) * TaylorDyadic.tent (t v) (kb v).val (subX x v : ℝ)
  let endWeight (x : UnitCube d) : ℝ := ∏ j : Endp,
    TaylorDyadic.endpoint (lam.2.2 j) (x j.val.val : ℝ)
  have hPower : scale * (2 / h) ^ q = h ^ (r - q) / cLam := by
    have hpow : h ^ r = h ^ (r - q) * h ^ q := by rw [← pow_add, Nat.sub_add_cancel hqr]
    dsimp only [scale]
    rw [hpow, div_pow]
    have h2q : (2 : ℝ)^q ≠ 0 := by positivity
    have hhq : h^q ≠ 0 := by positivity
    change ((2 : ℝ)^q)⁻¹ * (h ^ (r - q) * h ^ q) / cLam * ((2 : ℝ)^q / h ^ q) = _
    field_simp
  have hTensor (x : UnitCube d) : U x / cLam =
      (TaylorDyadic.theta J η (fun i => (x i.val : ℝ))) * endWeight x * tensor x := by
    have hv (kb : (v : Fin n) → Fin (grid v)) (a : Active ⊕ Detail) :
        ((Equiv.piCongrLeft (fun a : Active ⊕ Detail => Fin (dim a)) iT.symm) kb a).val = (kb (iT a)).val := by
      rw [Equiv.piCongrLeft_apply]
      simp only [Equiv.symm_symm]
      have castVal (b c : Active ⊕ Detail) (he : b = c) (v : Fin (dim b)) :
          (he ▸ v : Fin (dim c)).val = v.val := by cases he; rfl
      exact castVal _ _ _ _
    let geom (kb : TaylorDyadic.Cells lam) :=
      (∏ i : Active, TaylorDyadic.tent h (kb.1 i).val (x i.val : ℝ)) *
      (∏ j : Detail, (2 / H j) * TaylorDyadic.tent (H j) (kb.2 j).val (x j.val.val : ℝ))
    have htens : tensor x = (h ^ (r - q) / cLam) *
        ∑ kb : TaylorDyadic.Cells lam, TaylorDyadic.groupCoefficient g η lam kb * geom kb := by
      unfold tensor
      rw [Finset.mul_sum]
      apply Fintype.sum_equiv cellIso
      intro kb
      change e (cellIso kb) * _ = _
      have hreindex : (∏ v : Fin n, (2 / t v) * TaylorDyadic.tent (t v) (kb v).val (subX x v : ℝ)) =
          (2 / h) ^ q * geom (cellIso kb) := by
        let f₀ (v : Fin n) : ℝ := (2 / t v) * TaylorDyadic.tent (t v) (kb v).val (subX x v : ℝ)
        rw [← Fintype.prod_equiv iT (fun a => f₀ (iT a)) f₀ (fun _ => rfl)]
        rw [Fintype.prod_sum_type]
        have hfA (i : Active) : f₀ (iT (.inl i)) =
            (2 / h) * TaylorDyadic.tent h ((cellIso kb).1 i).val (x i.val : ℝ) := by
          unfold f₀
          rw [htA]
          have hx : subX x (iT (.inl i)) = x i.val := by simp [subX, iSpace]
          rw [hx]
          rw [show ((cellIso kb).1 i).val = (kb (iT (.inl i))).val from hv kb (.inl i)]
        have hfS (j : Detail) : f₀ (iT (.inr j)) =
            (2 / H j) * TaylorDyadic.tent (H j) ((cellIso kb).2 j).val (x j.val.val : ℝ) := by
          unfold f₀
          rw [htS]
          have hx : subX x (iT (.inr j)) = x j.val.val := by simp [subX, iSpace]
          rw [hx]
          rw [show ((cellIso kb).2 j).val = (kb (iT (.inr j))).val from hv kb (.inr j)]
        simp only [hfA, hfS, Finset.prod_mul_distrib, Finset.prod_const]
        unfold geom
        rw [Finset.prod_mul_distrib]
        change (2 / h) ^ q * _ * (_ * _) = (2 / h) ^ q * (_ * (_ * _))
        ring
      rw [hreindex]
      change (scale * _) * ((2 / h) ^ q * _) = _
      rw [← hPower]
      ring
    rw [htens]
    unfold U TaylorDyadic.component
    dsimp only
    rw [hα]
    change h ^ (r - q) * _ * endWeight x *
      (∑ kb : TaylorDyadic.Cells lam,
        TaylorDyadic.groupCoefficient g η lam kb *
          (∏ i : Active, TaylorDyadic.tent h (kb.1 i).val (x i.val : ℝ)) *
          (∏ j : Detail, (2 / H j) * TaylorDyadic.tent (H j) (kb.2 j).val (x j.val.val : ℝ))) / cLam = _
    have hsum : (∑ kb : TaylorDyadic.Cells lam, TaylorDyadic.groupCoefficient g η lam kb *
          (∏ i : Active, TaylorDyadic.tent h (kb.1 i).val (x i.val : ℝ)) *
          (∏ j : Detail, (2 / H j) * TaylorDyadic.tent (H j) (kb.2 j).val (x j.val.val : ℝ))) =
        ∑ kb : TaylorDyadic.Cells lam, TaylorDyadic.groupCoefficient g η lam kb * geom kb := by
      apply Finset.sum_congr rfl
      intro kb _
      unfold geom
      ring
    rw [hsum]
    ring
  let Outer := Fin (n - 1)
  let Xi := Outer → Fin 2
  let Pair := Xi × Fin 2
  let Bits := Active → Fin 2
  let Term := Pair × Bits
  let Repeat := Σ i : Active, Fin (α i.val - 1)
  let Slot := Unit ⊕ (Outer ⊕ (Active ⊕ (Repeat ⊕ (Endp ⊕ Fin (d-r)))))
  have hActiveSum : (∑ i : Active, α i.val) = r := by
    rw [← hα, ← Fintype.sum_equiv iCube (fun i => α (iCube i)) α (fun _ => rfl), Fintype.sum_sum_type]
    change (∑ i : Active, α i.val) = (∑ i : Active, α i.val) + ∑ a, α (iI a).val
    rw [Finset.sum_eq_zero (fun a _ => (iI a).property), add_zero]
  have hRepeat : Fintype.card Repeat = r - q := by
    rw [show Fintype.card Repeat = ∑ i : Active, Fintype.card (Fin (α i.val - 1)) by exact Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => show 1 ≤ α i.val from i.property), hActiveSum]
    simp [q, Active]
  have hSlots : Fintype.card Slot = 2*d := by
    have hh := hRepeat
    change Fintype.card (Unit ⊕ (Outer ⊕ (Active ⊕ (Repeat ⊕ (Endp ⊕ Fin (d-r)))))) = _
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Outer, hRepeat]
    change 1 + ((n-1) + (q + ((r-q) + (z + (d-r))))) = _
    have hrd := hr_le.trans (min_le_left _ _)
    omega
  let slotIso : Slot ≃ Fin (2*d) := (Fintype.equivFin Slot).trans (finCongr hSlots)
  let T := Fintype.card Term
  have hTerms : T = 2 ^ (n+q) := by
    change Fintype.card (Pair × Bits) = _
    simp only [Pair, Xi, Bits, Outer, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ]
    change (2 : ℕ) ^ (n-1) * 2 * 2 ^ q = _
    rw [← pow_succ, show n-1+1=n by omega, ← pow_add]
  let termIso := Fintype.equivFin Term
  let hats (x : UnitCube d) (i : Active) (b : Fin 2) := TaylorDyadic.nodalHat J b (x i.val : ℝ)
  let peaks (x : UnitCube d) (i : Active) := max (hats x i 0) (hats x i 1)
  let wt (i : Active) (b : Fin 2) : ℝ := if b = 1 then 1 else (-1 : ℝ) ^ (α i.val + (η.val i).val)
  let a : ℝ := A / (2 : ℝ)^q
  let termWeight (v : Term) : ℝ := a * ((-1 : ℝ) ^ v.1.2.val) * ∏ i : Active, wt i (v.2 i)
  have ha : 0 < a := by unfold a; positivity
  have hTermWeight (v : Term) : |termWeight v| = a := by
    unfold termWeight
    rw [abs_mul, abs_mul, abs_of_pos ha, abs_pow, abs_neg, abs_one, one_pow, mul_one, Finset.abs_prod]
    have he (i : Active) : |wt i (v.2 i)| = 1 := by unfold wt; split <;> simp [abs_pow]
    simp only [he, Finset.prod_const_one, mul_one]
  have hTheta (x : UnitCube d) : TaylorDyadic.theta J η (fun i => (x i.val : ℝ)) =
      (∏ i : Active, peaks x i) * ((2 : ℝ)^q)⁻¹ *
        ∑ b : Bits, (∏ i : Active, wt i (b i)) * ∏ b' : Repeat, hats x b'.1 (b b'.1) := by
    change (∏ i : Active, peaks x i * (hats x i 1 ^ (α i.val - 1) +
      (-1 : ℝ) ^ (α i.val + (η.val i).val) * hats x i 0 ^ (α i.val - 1)) / 2) = _
    have hsplit (i : Active) : peaks x i * (hats x i 1 ^ (α i.val - 1) +
        (-1 : ℝ) ^ (α i.val + (η.val i).val) * hats x i 0 ^ (α i.val - 1)) / 2 =
        (peaks x i * (2 : ℝ)⁻¹) * (∑ b : Fin 2, wt i b * hats x i b ^ (α i.val - 1)) := by
      rw [Fin.sum_univ_two]
      simp [wt]
      ring
    simp only [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow]
    rw [Finset.prod_univ_sum (fun _ : Active => (Finset.univ : Finset (Fin 2))), Fintype.piFinset_univ]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.prod_mul_distrib, show (∏ b' : Repeat, hats x b'.1 (b b'.1)) =
      ∏ i : Active, hats x i (b i) ^ (α i.val - 1) by
        change (∏ b' : Σ i : Active, Fin (α i.val - 1), hats x b'.1 (b b'.1)) = _
        simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  let ScanOut := Fin n ⊕ (Pair ⊕ (Outer × Fin 2))
  let cout := Fintype.card ScanOut
  let scanIso := Fintype.equivFin ScanOut
  let outX (v : Fin n) : Fin cout := scanIso (.inl v)
  let outC (v : Pair) : Fin cout := scanIso (.inr (.inl v))
  let outY (j : Outer) (b : Fin 2) : Fin cout := scanIso (.inr (.inr (j,b)))
  let outer (j : Outer) : Fin n := ⟨j.val+1, by have hj : j.val < n-1 := j.isLt; omega⟩
  let B (j : Outer) := Real.rpow (t (outer j)) (3/2) / 2
  have hB (j : Outer) : 0 < B j := by
    have ht : 0 < t (outer j) := inv_pos.mpr (by exact_mod_cast hgrid (outer j))
    exact div_pos (Real.rpow_pos_of_pos ht _) (by norm_num)
  let scanX (x : UnitCube d) := scan.eval (fun v => (subX x v : ℝ))
  let cv (x : UnitCube d) (a : Pair) := scanX x (outC a) / A
  let yv (x : UnitCube d) (j : Outer) (b : Fin 2) := scanX x (outY j b) / B j
  have hScanX (x : UnitCube d) (v : Fin n) : scanX x (outX v) = (subX x v : ℝ) :=
    (hScanEval (subX x)).1 v
  have hScanC (x : UnitCube d) (v : Pair) : scanX x (outC v) ∈ Set.Icc 0 A := by
    have he := (hScanEval (subX x)).2.1 v.1
    change scanX x (outC (v.1,0)) ∈ Set.Icc 0 (sSup (Set.range fun kb => |array kb|)) ∧
      scanX x (outC (v.1,1)) ∈ Set.Icc 0 (sSup (Set.range fun kb => |array kb|)) at he
    rw [hArraySup] at he
    obtain ⟨v,b⟩ := v
    fin_cases b
    · exact he.1
    · exact he.2
  have hScanY (x : UnitCube d) (j : Outer) (b : Fin 2) : scanX x (outY j b) ∈ Set.Icc 0 (B j) :=
    ((hScanEval (subX x)).2.2.1 j b).2
  have hScanTensor (x : UnitCube d) : tensor x = A *
      ∑ xi : Xi, (cv x (xi,0) - cv x (xi,1)) * ∏ j : Outer, yv x j (xi j) := by
    have he := (hScanEval (subX x)).2.2.2
    let a' := sSup (Set.range fun kb => |array kb|)
    change tensor x = a' * ∑ xi : Xi,
      (scanX x (outC (xi,0)) / a' - scanX x (outC (xi,1)) / a') * ∏ j : Outer, yv x j (xi j) at he
    dsimp only [a'] at he
    rw [hArraySup] at he
    exact he
  let factor (x : UnitCube d) (v : Term) : Slot → ℝ :=
    Sum.elim (fun _ => cv x v.1) <| Sum.elim (fun j => yv x j (v.1.1 j)) <|
    Sum.elim (peaks x) <| Sum.elim (fun j => hats x j.1 (v.2 j.1)) <|
    Sum.elim (fun j => TaylorDyadic.endpoint (lam.2.2 j) (x j.val.val : ℝ)) (fun _ => 1)
  have hTermsEval (x : UnitCube d) : U x / cLam =
      ∑ v : Term, termWeight v * ∏ j : Slot, factor x v j := by
    have hprod (v : Term) : (∏ j : Slot, factor x v j) =
        cv x v.1 * ((∏ j : Outer, yv x j (v.1.1 j)) *
          ((∏ i : Active, peaks x i) * ((∏ j : Repeat, hats x j.1 (v.2 j.1)) * endWeight x))) := by
      change (∏ j : Unit ⊕ (Outer ⊕ (Active ⊕ (Repeat ⊕ (Endp ⊕ Fin (d-r))))), factor x v j) = _
      simp only [Fintype.prod_sum_type, factor, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, mul_one]
      simp [endWeight]
    have hCsign : (∑ v : Pair, (-1 : ℝ)^v.2.val * cv x v * ∏ j : Outer, yv x j (v.1 j)) =
        ∑ xi : Xi, (cv x (xi,0) - cv x (xi,1)) * ∏ j : Outer, yv x j (xi j) := by
      change (∑ v : Xi × Fin 2, (-1 : ℝ)^v.2.val * cv x v * ∏ j : Outer, yv x j (v.1 j)) = _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro xi _
      rw [Fin.sum_univ_two]
      simp
      ring
    rw [hTensor, hTheta, hScanTensor, ← hCsign]
    change _ = ∑ v : Pair × Bits, termWeight v * ∏ j : Slot, factor x v j
    rw [Fintype.sum_prod_type (α₁ := Pair) (α₂ := Bits)]
    simp only [hprod, a, termWeight]
    have hmove (u E k S R : ℝ) : u * S * E * (k * R) = R * (S * (u * E * k)) := by ring
    rw [hmove]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have wUpper {i o l : ℕ} (N : VectorReLUNet i o l) (w : ℕ)
      (hw : ∀ k : Fin (l+2), N.p k.val ≤ w) : N.width ≤ w :=
    Finset.sup_le (fun k _ => hw k)
  have wLower {i o l : ℕ} (N : VectorReLUNet i o l) (k : Fin (l+2)) : N.p k.val ≤ N.width :=
    Finset.le_sup (f := fun j : Fin (l+2) => N.p j.val) (Finset.mem_univ k)
  have adExists {i o l : ℕ} (N : VectorReLUNet i o l) (k : ℕ) : ∃ I, N.admissible k I := by
    cases k with
    | zero => exact ⟨Finset.univ, rfl⟩
    | succ k =>
      by_cases hk : k < l
      · exact ⟨∅, by simp [VectorReLUNet.admissible, hk]⟩
      · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hk]⟩
  have layLower {i o l : ℕ} (N : VectorReLUNet i o l) (k : Fin (l+1))
      (I : Finset (Fin (N.p (k.val+1)))) (J' : Finset (Fin (N.p k.val)))
      (hi : N.admissible (k.val+1) I) (hj : N.admissible k.val J') : N.submatrixNorm k I J' ≤ N.layerSSNP k := by
    unfold VectorReLUNet.layerSSNP
    refine le_csSup ?_ ⟨I, J', hi, hj, rfl⟩
    apply Set.Finite.bddAbove
    apply (Set.finite_range (fun v : Finset (Fin (N.p (k.val+1))) × Finset (Fin (N.p k.val)) =>
      N.submatrixNorm k v.1 v.2)).subset
    rintro u ⟨I', J'', _, _, rfl⟩
    exact ⟨(I',J''), rfl⟩
  have layUpper {i o l : ℕ} (N : VectorReLUNet i o l) (k : Fin (l+1)) (C : ℝ)
      (hC : ∀ I J', N.admissible (k.val+1) I → N.admissible k.val J' → N.submatrixNorm k I J' ≤ C) :
      N.layerSSNP k ≤ C := by
    obtain ⟨I, hi⟩ := adExists N (k.val+1)
    obtain ⟨J', hj⟩ := adExists N k.val
    unfold VectorReLUNet.layerSSNP
    refine csSup_le ⟨_, I,J',hi,hj,rfl⟩ ?_
    rintro _ ⟨I', J'', hi', hj', rfl⟩
    exact hC I' J'' hi' hj'
  have layNonneg {i o l : ℕ} (N : VectorReLUNet i o l) (k : Fin (l+1)) : 0 ≤ N.layerSSNP k := by
    obtain ⟨I, hi⟩ := adExists N (k.val+1)
    obtain ⟨J', hj⟩ := adExists N k.val
    refine le_trans ?_ (layLower N k I J' hi hj)
    unfold VectorReLUNet.submatrixNorm
    split <;> positivity
  have normNonneg {i o l : ℕ} (N : VectorReLUNet i o l) : 0 ≤ N.ssnp :=
    Finset.prod_nonneg (fun k _ => layNonneg N k)
  have coordEval {I J' : Type} [DecidableEq J'] [Fintype J'] (s : I → J') (v : J' → ℝ) (i : I) :
      (∑ j : J', (if s i = j then (1 : ℝ) else 0) * v j) = v (s i) := by simp
  have coordLay {i o l : ℕ} (N : VectorReLUNet i o l) (k : Fin (l+1))
      (s : Fin (N.p (k.val+1)) ↪ Fin (N.p k.val))
      (hw : ∀ i j, N.weight k i j = if s i = j then 1 else 0) : N.layerSSNP k ≤ 1 := by
    apply layUpper N k 1
    intro I J' _ _
    unfold VectorReLUNet.submatrixNorm
    split
    · norm_num
    let M := (N.weight k).submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J'} => j.val)
    let op := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
    change ‖op‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let I₀ := (Finset.univ : Finset {i // i ∈ I}).filter (fun v => s v.val ∈ J')
    have hval (v : {i // i ∈ I}) : (op x).ofLp v = if hv : s v.val ∈ J' then x.ofLp ⟨s v.val,hv⟩ else 0 := by
      change (Matrix.toEuclideanLin M x).ofLp v = _
      rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
      change (∑ j : {j // j ∈ J'}, N.weight k v.val j.val * x.ofLp j) = _
      simp only [hw]
      split
      · rename_i hmem
        let j₀ : {j // j ∈ J'} := ⟨s v.val,hmem⟩
        have he (j : {j // j ∈ J'}) : (s v.val = j.val) ↔ j₀ = j := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        simp only [he]
        exact coordEval (fun _ : Unit => j₀) x.ofLp ()
      · rename_i hmem
        apply Finset.sum_eq_zero
        intro j _
        have he : s v.val ≠ j.val := fun hh => hmem (hh ▸ j.property)
        simp [he]
    let f : {i // i ∈ I₀} ↪ {j // j ∈ J'} :=
      ⟨fun v => ⟨s v.val.val, (Finset.mem_filter.mp v.property).2⟩,
        fun v w hv => Subtype.ext (Subtype.ext (s.injective (congrArg Subtype.val hv)))⟩
    have hrw : (∑ i : {i // i ∈ I}, ‖(op x).ofLp i‖^2) =
        ∑ v : {i // i ∈ I₀}, ‖x.ofLp (f v)‖^2 := by
      rw [Finset.univ_eq_attach I₀]
      have hleft : (∑ i ∈ I₀, ‖(op x).ofLp i‖^2) = ∑ i : {i // i ∈ I}, ‖(op x).ofLp i‖^2 := by
        apply Finset.sum_subset (fun _ _ => Finset.mem_univ _)
        intro v _ hv
        have hn : ¬ s v.val ∈ J' := by simpa [I₀] using hv
        simp [hval, hn]
      rw [← hleft, ← Finset.sum_attach I₀]
      apply Finset.sum_congr rfl
      intro v _
      rw [hval, dif_pos ((Finset.mem_filter.mp v.property).2)]
      rfl
    rw [hrw, ← Finset.sum_map Finset.univ f (fun j => ‖x.ofLp j‖^2)]
    apply Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_univ _)
    intro j _ _
    positivity
  have adMem {i o l : ℕ} (N : VectorReLUNet i o l) (k : ℕ) (a : Fin (N.p k)) :
      ∃ I, N.admissible k I ∧ a ∈ I := by
    cases k with
    | zero => exact ⟨Finset.univ, rfl, Finset.mem_univ _⟩
    | succ k =>
      by_cases hk : k < l
      · refine ⟨{a}, ?_, by simp⟩
        simp [VectorReLUNet.admissible, hk]
      · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hk], Finset.mem_univ _⟩
  have zeroWeight {i o l : ℕ} (N : VectorReLUNet i o l) (k : Fin (l+1))
      (hz : N.layerSSNP k = 0) (a₀ : Fin (N.p (k.val+1))) (b₀ : Fin (N.p k.val)) :
      N.weight k a₀ b₀ = 0 := by
    obtain ⟨I, hI, ha₀⟩ := adMem N (k.val+1) a₀
    obtain ⟨J', hJ', hb₀⟩ := adMem N k.val b₀
    have hn := layLower N k I J' hI hJ'
    rw [hz] at hn
    have hne : ¬(I = ∅ ∨ J' = ∅) := by
      rintro (he|he)
      · simpa [he] using ha₀
      · simpa [he] using hb₀
    rw [VectorReLUNet.submatrixNorm, if_neg hne] at hn
    let M := (N.weight k).submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J'} => j.val)
    let op := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
    have hOp : op = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    have hLin : Matrix.toEuclideanLin M = 0 := by
      apply LinearMap.ext
      intro x
      exact congrArg (fun f : EuclideanSpace ℝ {j // j ∈ J'} →L[ℝ] EuclideanSpace ℝ {i // i ∈ I} => f x) hOp
    have hM : M = 0 := (Matrix.toEuclideanLin.map_eq_zero_iff).mp hLin
    exact congrFun (congrFun hM ⟨a₀, ha₀⟩) ⟨b₀, hb₀⟩
  have positiveNet {i o l : ℕ} (N : VectorReLUNet i o l)
      (hNonconst : ∃ x y, N.eval x ≠ N.eval y) : 0 < N.ssnp := by
    obtain ⟨x,y, hxy⟩ := hNonconst
    apply Finset.prod_pos
    intro k _
    apply lt_of_le_of_ne (layNonneg N k)
    intro hz
    have haf (z₁ z₂ : Fin (N.p k.val) → ℝ) : N.affine k z₁ = N.affine k z₂ := by
      funext a₀
      simp [VectorReLUNet.affine, zeroWeight N k hz.symm]
    have hhidden (j : ℕ) (hj : j ≤ l) (hk : k.val < j) :
        N.hiddenEval x j hj = N.hiddenEval y j hj := by
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases he : k.val = j
        · funext u
          have hk' : (⟨j, by omega⟩ : Fin (l+1)) = k := Fin.ext he.symm
          simp only [VectorReLUNet.hiddenEval]
          have hf' (v w : Fin (N.p j) → ℝ) :
              N.affine ⟨j, by omega⟩ v = N.affine ⟨j, by omega⟩ w := by
            have hval : j = k.val := he.symm
            subst j
            exact haf v w
          rw [hf']
        · funext u
          simp only [VectorReLUNet.hiddenEval]
          rw [ih (by omega) (by omega)]
    apply hxy
    funext u
    by_cases he : k.val = l
    · have hk' : (⟨l, Nat.lt_succ_self l⟩ : Fin (l+1)) = k := Fin.ext he.symm
      unfold VectorReLUNet.eval
      have hAll (k' : Fin (l+1)) (he' : k' = k) (v w : Fin (N.p k'.val) → ℝ) :
          N.affine k' v = N.affine k' w := by
        subst k'
        exact haf v w
      have hf' := hAll _ hk'
      rw [hf']
    · unfold VectorReLUNet.eval
      rw [hhidden l le_rfl (by have := k.isLt; omega)]
  have hSP : 0 < scan.ssnp := by
    apply positiveNet
    let x₀ : UnitCube n := fun _ => ⟨0, le_rfl, zero_le_one⟩
    let x₁ : UnitCube n := fun _ => ⟨1, zero_le_one, le_rfl⟩
    refine ⟨fun i => (x₀ i : ℝ), fun i => (x₁ i : ℝ), ?_⟩
    intro he
    let v : Fin n := ⟨0, by omega⟩
    have h0 := (hScanEval x₀).1 v
    rw [he, (hScanEval x₁).1 v] at h0
    exact one_ne_zero h0
  obtain ⟨compose, par, _, balance⟩ := split_network_calculus_91b1ecb8
  let Sbound := Real.exp (((d : ℝ) + 1) * 4 ^ (d-1) + ((n : ℝ)-1)/2)
  have hSone : 1 ≤ Sbound := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hq.trans hqn
    unfold Sbound
    apply Real.one_le_exp
    have hn' := sub_nonneg.mpr hn
    positivity
  obtain ⟨sbal, hSbalEval, hSbalP, hSbalNorm⟩ :=
    balance n cout Lscan scan 1 hLscan hSP zero_lt_one
  have hSbalWidth : sbal.width ≤ scan.width :=
    wUpper sbal _ (fun k => (hSbalP k).trans_le (wLower scan k))
  let ident : VectorReLUNet 1 1 Lscan := {
    p := fun _ => 1
    inputWidth := rfl
    outputWidth := rfl
    positiveWidth := fun _ => Nat.one_pos
    weight := fun _ i j => if i = j then 1 else 0
    bias := fun _ _ => 0 }
  have hIdentWidth : ident.width ≤ 1 := wUpper ident _ (fun _ => le_rfl)
  have hIdentNorm (k : Fin (Lscan+1)) : ident.layerSSNP k ≤ 1 :=
    coordLay ident k (Function.Embedding.refl _) (fun _ _ => rfl)
  have hIdentEval (w : Fin 1 → ℝ) (hw : ∀ j, 0 ≤ w j) : ident.eval w = w := by
    have haf (k : Fin (Lscan+1)) (v : Fin 1 → ℝ) (i : Fin 1) : ident.affine k v i = v i := by
      change (∑ j : Fin 1, (if i = j then (1 : ℝ) else 0) * v j) + 0 = v i
      rw [add_zero]
      exact coordEval (fun j : Fin 1 => j) v i
    have hh' (l : ℕ) (hl : l ≤ Lscan) : ident.hiddenEval w l hl = w := by
      induction l with
      | zero => rfl
      | succ l ih =>
        funext i
        simp only [VectorReLUNet.hiddenEval, haf, ih (by omega), max_eq_left (hw i)]
    funext i
    unfold VectorReLUNet.eval
    rw [haf, hh']
    rfl
  let din : Fin (z+1) → ℕ := Fin.cases n (fun _ => 1)
  let dout : Fin (z+1) → ℕ := Fin.cases cout (fun _ => 1)
  let branch : (j : Fin (z+1)) → VectorReLUNet (din j) (dout j) Lscan :=
    Fin.cases (motive := fun j => VectorReLUNet (din j) (dout j) Lscan) sbal (fun _ => ident)
  obtain ⟨wide, hWideEval, hWideWidth, hWideNorm⟩ := par z Lscan din dout branch
  let I := ∑ j, din j
  let m := ∑ j, dout j
  have hDin : I = d := by
    unfold I
    rw [Fin.sum_univ_succ]
    simp [din, hDim]
  have hDout : m = cout+z := by
    unfold m
    rw [Fin.sum_univ_succ]
    simp [dout]
  have hWideWidth' : wide.width ≤ 10*n*2^n+z := by
    apply hWideWidth.trans
    rw [Fin.sum_univ_succ]
    change sbal.width + (∑ _ : Fin z, ident.width) ≤ _
    have hsum : (∑ _ : Fin z, ident.width) ≤ z := by
      calc
        _ ≤ ∑ _ : Fin z, (1 : ℕ) := Finset.sum_le_sum (fun _ _ => hIdentWidth)
        _ = z := by simp
    exact Nat.add_le_add (hSbalWidth.trans hScanWidth) hsum
  let lastIdx : Fin (Lscan+1) := ⟨Lscan, Nat.lt_succ_self _⟩
  have hWideNorm' : wide.ssnp ≤ Sbound := by
    let target : Fin (Lscan+1) → ℝ := fun k => if k = lastIdx then Sbound else 1
    have htmp : wide.ssnp ≤ ∏ k, target k := by
      apply Finset.prod_le_prod (fun k _ => layNonneg wide k)
      intro k _
      apply (hWideNorm k).trans
      refine Finset.sup'_le Finset.univ_nonempty (fun j => (branch j).layerSSNP k) ?_
      intro j _
      refine Fin.cases ?_ (fun j => ?_) j
      · change sbal.layerSSNP k ≤ target k
        rw [hSbalNorm]
        by_cases he : k = lastIdx
        · subst k
          have hn : Lscan ≠ 0 := by omega
          simpa [lastIdx, target, hn] using (show scan.ssnp ≤ Sbound from hScanNorm)
        · have hne : k.val ≠ Lscan := fun h' => he (Fin.ext h')
          simp [target, he, hne]
      · change ident.layerSSNP k ≤ target k
        apply (hIdentNorm k).trans
        unfold target
        split
        · exact hSone
        · exact le_rfl
    rw [Finset.prod_eq_single_of_mem lastIdx (Finset.mem_univ _) (fun j _ hj => if_neg hj)] at htmp
    simpa only [target, if_pos rfl] using htmp
  let iSpatial : Fin n ⊕ Fin z ≃ Fin d :=
    ((iT.symm.sumCongr iZ.symm).trans (Equiv.sumAssoc Active Detail Endp)).trans iCube
  let unpack (v : (j : Fin (z+1)) × Fin (din j)) : Fin n ⊕ Fin z :=
    Fin.cases (motive := fun j => Fin (din j) → Fin n ⊕ Fin z) Sum.inl (fun j _ => Sum.inr j) v.1 v.2
  let pack (v : Fin n ⊕ Fin z) : (j : Fin (z+1)) × Fin (din j) :=
    Sum.elim (fun i : Fin n => ⟨(0 : Fin (z+1)),i⟩) (fun j : Fin z => ⟨j.succ,(0 : Fin 1)⟩) v
  have hPack (v : (j : Fin (z+1)) × Fin (din j)) : pack (unpack v) = v := by
    obtain ⟨j,v⟩ := v
    refine Fin.cases (motive := fun j => ∀ v : Fin (din j), pack (unpack ⟨j,v⟩) = ⟨j,v⟩) ?_ ?_ j v
    · intro a₀; rfl
    · intro j a₀
      change (⟨j.succ,(0 : Fin 1)⟩ : (j : Fin (z+1)) × Fin (din j)) = ⟨j.succ,a₀⟩
      have ha₀ : a₀ = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance a₀ 0
      rw [ha₀]
  let coord : Fin I ↪ Fin d :=
    ⟨fun i => iSpatial (unpack ((finSigmaFinEquiv (n := din)).symm i)), fun a₀ b₀ he =>
      (finSigmaFinEquiv (n := din)).symm.injective <| by
        have hh' := congrArg pack (iSpatial.injective he)
        rwa [hPack, hPack] at hh'⟩
  let pre : VectorReLUNet d I 0 := {
    p := fun k => if k = 0 then d else I
    inputWidth := rfl
    outputWidth := rfl
    positiveWidth := by
      intro k
      change 0 < (if k.val = 0 then d else I)
      split <;> omega
    weight := fun k i j => if coord (Fin.cast (n := (if k.val + 1 = 0 then d else I)) (m := I)
        (if_neg (by omega)) i) =
      Fin.cast (n := (if k.val = 0 then d else I)) (m := d)
        (if_pos (by have hk := k.isLt; omega)) j then 1 else 0
    bias := fun _ _ => 0 }
  have hPreNorm : pre.ssnp ≤ 1 := by
    unfold VectorReLUNet.ssnp
    rw [Fin.prod_univ_one]
    exact coordLay pre 0 coord (fun _ _ => rfl)
  have hPreWidth : pre.width ≤ d := by
    apply wUpper
    intro k
    change (if k.val = 0 then d else I) ≤ d
    rw [hDin]
    simp
  have hPreEval (w : Fin d → ℝ) (i : Fin I) : pre.eval w i = w (coord i) := by
    change (∑ j : Fin d, (if coord i = j then (1 : ℝ) else 0) * w j) + 0 = _
    rw [add_zero]
    exact coordEval coord w i
  have hSpatialA (v : Fin n) : iSpatial (.inl v) = iSpace (iT.symm v) := by
    change iCube ((Equiv.sumAssoc Active Detail Endp) (.inl (iT.symm v))) = _
    cases iT.symm v <;> rfl
  have hSpatialE (j : Endp) : iSpatial (.inr (iZ j)) = j.val.val := by
    change iCube (.inr (.inr (iZ.symm (iZ j)))) = j.val.val
    rw [iZ.symm_apply_apply]
    rfl
  let raw (x : UnitCube d) := wide.eval (pre.eval (fun j => (x j : ℝ)))
  let baseScan (k : Fin cout) : Fin m := finSigmaFinEquiv (n := dout) ⟨0,k⟩
  let baseEnd (j : Endp) : Fin m := finSigmaFinEquiv (n := dout) ⟨(iZ j).succ,(0 : Fin 1)⟩
  have hRawS (x : UnitCube d) (k : Fin cout) : raw x (baseScan k) = scanX x k := by
    unfold raw baseScan
    rw [hWideEval]
    change sbal.eval _ k = _
    rw [hSbalEval]
    congr 2
    funext i
    rw [hPreEval]
    change (x (iSpatial (unpack ((finSigmaFinEquiv (n := din)).symm (finSigmaFinEquiv ⟨0,i⟩)))) : ℝ) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun j => (x j : ℝ)) (hSpatialA i)
  have hRawE (x : UnitCube d) (j : Endp) : raw x (baseEnd j) = (x j.val.val : ℝ) := by
    unfold raw baseEnd
    rw [hWideEval]
    change ident.eval (fun a₀ : Fin 1 => pre.eval _ (finSigmaFinEquiv (n := din) ⟨(iZ j).succ,a₀⟩)) 0 = _
    have he (a₀ : Fin 1) : pre.eval (fun i => (x i : ℝ))
        (finSigmaFinEquiv (n := din) ⟨(iZ j).succ,a₀⟩) = (x j.val.val : ℝ) := by
      rw [hPreEval]
      change (x (iSpatial (unpack ((finSigmaFinEquiv (n := din)).symm (finSigmaFinEquiv ⟨(iZ j).succ,a₀⟩)))) : ℝ) = _
      rw [Equiv.symm_apply_apply]
      exact congrArg (fun i => (x i : ℝ)) (hSpatialE j)
    simp only [he, hIdentEval _ (fun _ => (x j.val.val).property.1)]
  obtain ⟨scanFull, hFullEval, hFullWidth, hFullNorm⟩ := compose d I m 0 Lscan pre wide
  have hFull (x : UnitCube d) : scanFull.eval (fun i => (x i : ℝ)) = raw x := by rw [hFullEval]; rfl
  have hm : 0 < m := by
    have hp := scanFull.positiveWidth ⟨0 + Lscan + 1, by omega⟩
    rwa [scanFull.outputWidth] at hp
  have hScanPos (x : UnitCube d) (k : Fin cout) : 0 ≤ scanX x k := by
    obtain ⟨v, rfl⟩ := scanIso.surjective k
    rcases v with v | (v | ⟨j,b⟩)
    · change 0 ≤ scanX x (outX v)
      rw [hScanX]
      exact (subX x v).property.1
    · exact (hScanC x v).1
    · exact (hScanY x j b).1
  have hRawPos (x : UnitCube d) (k : Fin m) : 0 ≤ raw x k := by
    obtain ⟨⟨j,k⟩, rfl⟩ := (finSigmaFinEquiv (n := dout)).surjective k
    refine Fin.cases (motive := fun j => ∀ k : Fin (dout j), 0 ≤ raw x (finSigmaFinEquiv ⟨j,k⟩)) ?_ ?_ j k
    · intro k
      change 0 ≤ raw x (baseScan k)
      rw [hRawS]
      exact hScanPos x k
    · intro j k
      have hk : k = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance k 0
      subst k
      obtain ⟨a, rfl⟩ := iZ.surjective j
      change 0 ≤ raw x (baseEnd a)
      rw [hRawE]
      exact (x a.val.val).property.1
  let actSlot (i : Active) : Fin m := baseScan (outX (iT (.inl i)))
  have hActiveInput (x : UnitCube d) (i : Active) : raw x (actSlot i) = (x i.val : ℝ) := by
    unfold actSlot
    rw [hRawS, hScanX]
    simp only [subX, Equiv.symm_apply_apply]
    rfl
  let Ndepth := 2*q*(K+2)
  let M := m + 3*q
  obtain ⟨nodal, hNodalWidth, hNodalNorm, hNodalEval, hHats⟩ :=
    nodal_parity_scan_06c4c8b0 J m q hJ hq (fun j => actSlot (iA.symm j))
  let after (x : UnitCube d) : Fin M → ℝ := nodal.eval (raw x)
  let keep (k : Fin m) : Fin M := Fin.castAdd (3*q) k
  let hatSlot (i : Active) (b : Fin 2) : Fin M := ⟨m+3*(iA i).val+b.val, by
    have hi := (iA i).isLt; have hb := b.isLt; dsimp [M]; omega⟩
  let peakSlot (i : Active) : Fin M := ⟨m+3*(iA i).val+2, by
    have hi := (iA i).isLt; dsimp [M]; omega⟩
  let hscl := Real.rpow h (3/2)
  have hhscl : 0 < hscl := Real.rpow_pos_of_pos hh _
  have hRawOne (x : UnitCube d) (j : Fin q) : raw x (actSlot (iA.symm j)) ≤ 1 := by
    rw [hActiveInput]
    exact (x (iA.symm j).val).property.2
  have hKeep (x : UnitCube d) (k : Fin m) : after x (keep k) = raw x k :=
    (hNodalEval (raw x) (hRawPos x) (hRawOne x)).1 k
  have hHatSlot (x : UnitCube d) (i : Active) (b : Fin 2) :
      after x (hatSlot i b) = hscl * hats x i b := by
    have he := (hNodalEval (raw x) (hRawPos x) (hRawOne x)).2.1 (iA i) b
    change after x (hatSlot i b) = hscl * TaylorDyadic.nodalHat J b (raw x (actSlot (iA.symm (iA i)))) at he
    rwa [Equiv.symm_apply_apply, hActiveInput] at he
  have hPeakSlot (x : UnitCube d) (i : Active) : after x (peakSlot i) = hscl * peaks x i := by
    have he := (hNodalEval (raw x) (hRawPos x) (hRawOne x)).2.2 (iA i)
    change after x (peakSlot i) = hscl * max
      (TaylorDyadic.nodalHat J 0 (raw x (actSlot (iA.symm (iA i)))))
      (TaylorDyadic.nodalHat J 1 (raw x (actSlot (iA.symm (iA i))))) at he
    rwa [Equiv.symm_apply_apply, hActiveInput] at he
  let source (v : Term) : Slot → Fin M :=
    Sum.elim (fun _ => keep (baseScan (outC v.1))) <|
    Sum.elim (fun j => keep (baseScan (outY j (v.1.1 j)))) <|
    Sum.elim peakSlot <| Sum.elim (fun j => hatSlot j.1 (v.2 j.1)) <|
    Sum.elim (fun j => keep (baseEnd j)) (fun _ => ⟨0, by dsimp [M]; omega⟩)
  let endGain (j : Endp) : ℝ := if lam.2.2 j = 0 then -1 else 1
  let endBias (j : Endp) : ℝ := if lam.2.2 j = 0 then 1 else 0
  let gain : Slot → ℝ := Sum.elim (fun _ => A⁻¹) <| Sum.elim (fun j => (B j)⁻¹) <|
    Sum.elim (fun _ => hscl⁻¹) <| Sum.elim (fun _ => hscl⁻¹) <| Sum.elim endGain (fun _ => 0)
  let offset : Slot → ℝ := Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 0) <|
    Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 0) <| Sum.elim endBias (fun _ => 1)
  have hPrepared (x : UnitCube d) (v : Term) (j : Slot) :
      gain j * after x (source v j) + offset j = factor x v j := by
    rcases j with j | (j | (j | (j | (j | j))))
    · change A⁻¹ * after x (keep (baseScan (outC v.1))) + 0 = cv x v.1
      rw [hKeep, hRawS]
      rw [add_zero]
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
    · change (B j)⁻¹ * after x (keep (baseScan (outY j (v.1.1 j)))) + 0 = yv x j (v.1.1 j)
      rw [hKeep, hRawS]
      rw [add_zero]
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
    · change hscl⁻¹ * after x (peakSlot j) + 0 = peaks x j
      rw [hPeakSlot, add_zero, ← mul_assoc, inv_mul_cancel₀ hhscl.ne', one_mul]
    · change hscl⁻¹ * after x (hatSlot j.1 (v.2 j.1)) + 0 = hats x j.1 (v.2 j.1)
      rw [hHatSlot, add_zero, ← mul_assoc, inv_mul_cancel₀ hhscl.ne', one_mul]
    · change endGain j * after x (keep (baseEnd j)) + endBias j = TaylorDyadic.endpoint _ _
      rw [hKeep, hRawE]
      by_cases he : lam.2.2 j = 0
      · simp only [endGain, endBias, TaylorDyadic.endpoint, if_pos he, neg_one_mul, sub_eq_add_neg]
        exact add_comm _ _
      · simp only [endGain, endBias, TaylorDyadic.endpoint, if_neg he, one_mul, add_zero]
    · change (0 : ℝ) * _ + 1 = 1
      simp
  have hFactorsRange (x : UnitCube d) (v : Term) (j : Slot) : factor x v j ∈ Set.Icc 0 1 := by
    rcases j with j | (j | (j | (j | (j | j))))
    · change cv x v.1 ∈ Set.Icc 0 1
      exact ⟨div_nonneg (hScanC x v.1).1 hA.le, (div_le_one hA).mpr (hScanC x v.1).2⟩
    · change yv x j (v.1.1 j) ∈ Set.Icc 0 1
      have hv := hScanY x j (v.1.1 j)
      exact ⟨div_nonneg hv.1 (hB j).le, (div_le_one (hB j)).mpr hv.2⟩
    · change peaks x j ∈ Set.Icc 0 1
      have h0 := hHats _ (x j.val).property 0
      have h1 := hHats _ (x j.val).property 1
      exact ⟨h0.1.trans (le_max_left _ _), max_le h0.2 h1.2⟩
    · exact hHats _ (x j.1.val).property (v.2 j.1)
    · change TaylorDyadic.endpoint (lam.2.2 j) (x j.val.val : ℝ) ∈ Set.Icc 0 1
      unfold TaylorDyadic.endpoint
      split
      · exact ⟨sub_nonneg.mpr (x j.val.val).property.2, by linarith [(x j.val.val).property.1]⟩
      · exact (x j.val.val).property
    · exact ⟨zero_le_one, le_rfl⟩
  let C : ℝ := (2 : ℝ)^(d-q+1) / A
  have hCp : 0 < C := by unfold C; positivity
  have hTwo : (2 : ℝ)^(d-q) ≤ (2 : ℝ)^(d-q+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hLin0 : A / hscl ≤ (2 : ℝ)^(d-q) := by
    have hh' := hLinear ⟨0, by omega⟩
    rwa [htHead] at hh'
  have hAmax : A ≤ (2 : ℝ)^(d-q) := by
    have hsc : hscl ≤ 1 := Real.rpow_le_one hh.le (by linarith) (by norm_num)
    calc
      A ≤ A / hscl := (le_div_iff₀ hhscl).mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsc hA.le)
      _ ≤ _ := hLin0
  have hGain (j : Slot) : |gain j| ≤ C := by
    have rewriteDiv (u : ℝ) (hu : 0 < u) : |u⁻¹| ≤ C ↔ A/u ≤ (2 : ℝ)^(d-q+1) := by
      rw [abs_of_pos (inv_pos.mpr hu)]
      change u⁻¹ ≤ (2 : ℝ)^(d-q+1)/A ↔ _
      rw [le_div_iff₀ hA, div_eq_mul_inv, mul_comm A u⁻¹]
    rcases j with j | (j | (j | (j | (j | j))))
    · change |A⁻¹| ≤ C
      apply (rewriteDiv A hA).mpr
      rw [div_self hA.ne']
      exact one_le_pow₀ (by norm_num)
    · change |(B j)⁻¹| ≤ C
      apply (rewriteDiv (B j) (hB j)).mpr
      unfold B
      rw [div_div_eq_mul_div, mul_comm A (2 : ℝ), mul_div_assoc, pow_succ, mul_comm ((2 : ℝ)^(d-q)) 2]
      exact mul_le_mul_of_nonneg_left (hLinear (outer j)) (by norm_num)
    · exact (rewriteDiv hscl hhscl).mpr (hLin0.trans hTwo)
    · exact (rewriteDiv hscl hhscl).mpr (hLin0.trans hTwo)
    · change |endGain j| ≤ C
      have he : |endGain j| = 1 := by unfold endGain; split <;> norm_num
      rw [he]
      exact (le_div_iff₀ hA).mpr (by rw [one_mul]; exact hAmax.trans hTwo)
    · change |(0 : ℝ)| ≤ C
      rw [abs_zero]
      exact hCp.le
  have hTpositive : 0 < T := by rw [hTerms]; positivity
  let u (j : Fin T) := termWeight (termIso.symm j)
  let s₀ (ij : Fin T × Fin (2*d)) := source (termIso.symm ij.1) (slotIso.symm ij.2)
  let g₀ (_ : Fin T) (j : Fin (2*d)) := gain (slotIso.symm j)
  let b₀ (_ : Fin T) (j : Fin (2*d)) := offset (slotIso.symm j)
  obtain ⟨readout, hReadWidth, hReadNorm, hReadEval⟩ :=
    parallel_product_readout_cc3b4f03 M (2*d) T productDepth (20*d)
      (by dsimp [M]; omega) (by omega) hTpositive productNet hProdWidth
      s₀ g₀ b₀ u C a hCp.le ha.le (fun _ j => hGain (slotIso.symm j))
      (fun j => (hTermWeight (termIso.symm j)).le)
  let inputProd (x : UnitCube d) (v : Term) : UnitCube (2*d) := fun j =>
    ⟨factor x v (slotIso.symm j), hFactorsRange x v (slotIso.symm j)⟩
  have hReadSum (x : UnitCube d) : readout.eval (after x) 0 =
      ∑ v : Term, termWeight v * productNet.eval (fun j => (inputProd x v j : ℝ)) := by
    rw [hReadEval]
    symm
    apply Fintype.sum_equiv termIso
    intro v
    have hv := termIso.symm_apply_apply v
    have hh' : u (termIso v) = termWeight v := by unfold u; rw [hv]
    rw [hh']
    congr 2
    funext j
    change factor x v (slotIso.symm j) =
      gain (slotIso.symm j) * after x (source (termIso.symm (termIso v)) (slotIso.symm j)) + offset (slotIso.symm j)
    rw [hv, hPrepared]
  have hPowerT : (T : ℝ) * a = (2 : ℝ)^n * A := by
    have hh' : (T : ℝ) = (2 : ℝ)^(n+q) := by rw [hTerms]; norm_cast
    rw [hh', pow_add]
    unfold a
    have hp : (2 : ℝ)^q ≠ 0 := by positivity
    field_simp
  have hErrPos : 0 < err := by unfold err; positivity
  have hReadErr (x : UnitCube d) : |readout.eval (after x) 0 - U x / cLam| ≤ (2 : ℝ)^n * A * err := by
    rw [hReadSum, hTermsEval, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ v : Term, a * err := by
        apply Finset.sum_le_sum
        intro v _
        rw [← mul_sub, abs_mul, hTermWeight]
        apply mul_le_mul_of_nonneg_left _ ha.le
        have hprod : (∏ j : Slot, factor x v j) = ∏ j : Fin (2*d), (inputProd x v j : ℝ) := by
          apply Fintype.prod_equiv slotIso
          intro j
          change factor x v j = factor x v (slotIso.symm (slotIso j))
          rw [slotIso.symm_apply_apply]
        rw [hprod]
        exact hProdErr (inputProd x v)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hPowerT]
  have hqd : q ≤ d := hqn.trans hnd
  have hPowTwoFour : (2 : ℝ)^d * (2 : ℝ)^d = (4 : ℝ)^d := by rw [← mul_pow]; norm_num
  have hTA : (2 : ℝ)^n * A ≤ (4 : ℝ)^d := by
    rw [← hPowTwoFour]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hnd)
      (hAmax.trans (pow_le_pow_right₀ (by norm_num) (by omega))) hA.le (by positivity)
  have hReadRange (x : UnitCube d) : |readout.eval (after x) 0| ≤ (4 : ℝ)^d := by
    rw [hReadSum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Term, a := by
        apply Finset.sum_le_sum
        intro v _
        rw [abs_mul, hTermWeight]
        have hp := hProdRange (inputProd x v)
        rw [abs_of_nonneg hp.1]
        exact (mul_le_mul_of_nonneg_left hp.2 ha.le).trans_eq (mul_one a)
      _ = (2 : ℝ)^n * A := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hPowerT]
      _ ≤ _ := hTA
  have hErrScale : (2 : ℝ)^n * A * err = (2 : ℝ)^p * h^r * dStar * err / cLam := by
    have hp : (2 : ℝ)^q ≠ 0 := by positivity
    change (2 : ℝ)^(q+p) * (((2 : ℝ)^q)⁻¹ * h^r * dStar / cLam) * err = _
    rw [pow_add]
    field_simp
  have hKcells : K ≤ nLam := by
    have hPow : K ≤ K^q := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < K by omega) hq
    have hDet : 1 ≤ ∏ j : lam.1, (2 : ℕ) ^ (lam.2.1 j).val := by
      apply Finset.one_le_prod
      intro j
      exact Nat.one_le_pow _ _ (by decide)
    change K ≤ K^q * _
    exact hPow.trans (Nat.le_mul_of_pos_right _ hDet)
  have hScanD : Lscan ≤ (2*d+4)*nLam := by
    have hb := hLscan_le.trans hScanBudget
    rwa [hCells] at hb
  have hNodalD : Ndepth ≤ 4*d*nLam := by
    have hKadd : K + 2 ≤ 2*nLam := by omega
    unfold Ndepth
    calc
      2*q*(K+2) ≤ (2*d)*(2*nLam) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hqd) hKadd
      _ = _ := by ring
  have hTotalD : 0+Lscan+Ndepth+productDepth ≤ (6*d+4)*nLam+productDepth := by
    have hjoin : (2*d+4)*nLam + 4*d*nLam = (6*d+4)*nLam := by ring
    omega
  have hTmax : T ≤ 4^d := by
    rw [hTerms]
    calc
      (2 : ℕ)^(n+q) ≤ 2^(d+d) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add hnd hqd)
      _ = _ := by rw [pow_add, ← mul_pow]; norm_num
  have hNpow : (2 : ℕ)^n ≤ 4^d := by
    calc
      2^n ≤ 2^(n+q) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = T := hTerms.symm
      _ ≤ _ := hTmax
  have hcout : cout = n + 2^n + (n-1)*2 := by
    change Fintype.card (Fin n ⊕ (Pair ⊕ (Outer × Fin 2))) = _
    simp only [Pair, Xi, Outer, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ]
    rw [← pow_succ 2 (n-1), show n-1+1=n by omega]
    omega
  let Width := lowOrderW d - d - 1
  have hWidth : Width = 20*d*4^d + 7*d + 1 := by unfold Width lowOrderW; omega
  have hDWidth : d ≤ Width := by rw [hWidth]; omega
  have hSWide : 10*n*2^n+z ≤ Width := by
    have ha' : 10*n*2^n ≤ 20*d*4^d :=
      Nat.mul_le_mul (by omega) hNpow
    rw [hWidth]
    omega
  have hNWide : M+6 ≤ Width := by
    have hp : 1 ≤ (4 : ℕ)^d := Nat.one_le_pow _ _ (by decide)
    have hp' : 2 ≤ 20*d := by omega
    have hs' : 4^d+4^d ≤ 20*d*4^d := by simpa only [two_mul] using Nat.mul_le_mul_right (4^d) hp'
    rw [hWidth]
    dsimp only [M]
    rw [hDout, hcout]
    omega
  have hPWide : T*(20*d) ≤ Width := by
    rw [hWidth, mul_comm T (20*d)]
    have hh' := Nat.mul_le_mul_left (20*d) hTmax
    omega
  have hQNorm : readout.ssnp ≤ (4 : ℝ)^d * Real.sqrt (2 * (d : ℝ)) * gammaProd := by
    have hcoef : (T : ℝ) * C * a = (2 : ℝ)^n * (2 : ℝ)^(d-q+1) := by
      calc
        _ = ((T : ℝ)*a)*C := by ring
        _ = _ := by
          rw [hPowerT]
          unfold C
          field_simp
    have hCoeff : (T : ℝ) * C * a ≤ (4 : ℝ)^d := by
      rw [hcoef, ← hPowTwoFour]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hnd)
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    apply hReadNorm.trans
    push_cast
    calc
      _ = ((T : ℝ)*C*a) * Real.sqrt (2*(d : ℝ)) * productNet.ssnp := by ring
      _ ≤ _ := by
        have hprod : 0 ≤ productNet.ssnp := by
          by_contra! hn
          have hc' : 0 < (T : ℝ) * Real.sqrt ((2*d : ℕ) : ℝ) * C * a := by
            have ht' : (0 : ℝ) < T := by exact_mod_cast hTpositive
            have hb' : 0 < (2*d : ℕ) := by omega
            have hb'' : (0 : ℝ) < ((2*d : ℕ) : ℝ) := by exact_mod_cast hb'
            positivity
          exact (not_lt_of_ge ((normNonneg readout).trans hReadNorm)) (mul_neg_of_pos_of_neg hc' hn)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCoeff (Real.sqrt_nonneg _)) hProdSSNP hprod (by positivity)
  obtain ⟨stage, hStageEval, hStageWidth, hStageNorm⟩ := compose d m M (0+Lscan) Ndepth scanFull nodal
  let L := 0+Lscan+Ndepth+productDepth
  obtain ⟨V, hVEval, hVWidth, hVNorm⟩ := compose d M 1 (0+Lscan+Ndepth) productDepth stage readout
  have hVWidth' : V.width ≤ Width := by
    apply hVWidth.trans
    apply max_le
    · apply hStageWidth.trans
      apply max_le
      · exact hFullWidth.trans (max_le (hPreWidth.trans hDWidth) (hWideWidth'.trans hSWide))
      · exact hNodalWidth.trans hNWide
    · exact hReadWidth.trans (max_le (by omega) hPWide)
  let nodalBound := Real.rpow 2 ((q : ℝ)/2) * Real.exp (3*(q : ℝ)/4)
  have hFullBound : scanFull.ssnp ≤ Sbound := by
    apply hFullNorm.trans
    calc
      wide.ssnp * pre.ssnp ≤ wide.ssnp * 1 := mul_le_mul_of_nonneg_left hPreNorm (normNonneg wide)
      _ ≤ _ := by rw [mul_one]; exact hWideNorm'
  have hStageBound : stage.ssnp ≤ nodalBound * Sbound := by
    have hn : 0 ≤ nodalBound := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.exp_pos _).le
    exact hStageNorm.trans (mul_le_mul hNodalNorm hFullBound (normNonneg scanFull) hn)
  have hVNorm' : V.ssnp ≤ lowOrderGBase d := by
    apply hVNorm.trans
    have hrhs : 0 ≤ (4 : ℝ)^d * Real.sqrt (2*(d : ℝ)) * gammaProd := by
      unfold gammaProd
      positivity
    apply (mul_le_mul hQNorm hStageBound (normNonneg stage) hrhs).trans
    let E : ℝ := ((d : ℝ)+1) * (4 : ℝ)^(d-1)
    have hExp : E + ((n : ℝ)-1)/2 + 3*(q : ℝ)/4 ≤ E + (5*(d : ℝ)-2)/4 := by
      have hn : (n : ℝ) ≤ d := by exact_mod_cast hnd
      have hq' : (q : ℝ) ≤ d := by exact_mod_cast hqd
      linarith
    have hRp : Real.rpow 2 ((q : ℝ)/2) ≤ Real.rpow 2 ((d : ℝ)/2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact div_le_div_of_nonneg_right (by exact_mod_cast hqd) (by norm_num))
    have hExp' := Real.exp_le_exp.mpr hExp
    calc
      _ = Real.rpow 2 ((q : ℝ)/2) * (4 : ℝ)^d * Real.sqrt (2*(d : ℝ)) * gammaProd *
          Real.exp (E + ((n : ℝ)-1)/2 + 3*(q : ℝ)/4) := by
        have heq : Real.exp (E + ((n : ℝ)-1)/2 + 3*(q : ℝ)/4) = Sbound * Real.exp (3*(q : ℝ)/4) :=
          Real.exp_add _ _
        rw [heq]
        dsimp only [nodalBound]
        ring
      _ ≤ lowOrderGBase d := by
        change Real.rpow 2 ((q : ℝ)/2) * (4 : ℝ)^d * Real.sqrt (2*(d : ℝ)) * gammaProd *
            Real.exp (E + ((n : ℝ)-1)/2 + 3*(q : ℝ)/4) ≤
          Real.rpow 2 ((d : ℝ)/2) * (4 : ℝ)^d * Real.sqrt (2*(d : ℝ)) * gammaProd *
            Real.exp (E + (5*(d : ℝ)-2)/4)
        have hh' : 0 ≤ gammaProd := by unfold gammaProd; positivity
        have hFour : 0 ≤ (4 : ℝ)^d := by positivity
        have hSqrt := Real.sqrt_nonneg (2*(d : ℝ))
        have hLeft := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRp hFour) hSqrt) hh'
        have hRight := mul_nonneg (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((d : ℝ)/2)) hFour) hSqrt) hh'
        exact mul_le_mul hLeft hExp' (Real.exp_pos _).le hRight
  let N : ReLUNet d L := {
    p := V.p
    inputWidth := V.inputWidth
    outputWidth := V.outputWidth
    positiveWidth := V.positiveWidth
    weight := V.weight
    bias := V.bias }
  have hScalar (w : Fin d → ℝ) : N.eval w = V.eval w 0 := by
    have he (k : ℕ) (hk : k ≤ L) : N.hiddenEval w k hk = V.hiddenEval w k hk := by
      induction k with
      | zero => rfl
      | succ k ih =>
        funext i
        simp only [ReLUNet.hiddenEval, VectorReLUNet.hiddenEval, ih (by omega)]
        rfl
    unfold ReLUNet.eval VectorReLUNet.eval
    rw [he]
    rfl
  have hScalarNorm : N.ssnp = V.ssnp := by
    apply Finset.prod_congr rfl
    intro k _
    have had (j : ℕ) (S : Finset (Fin (V.p j))) : N.admissible j S = V.admissible j S := by
      cases j <;> rfl
    unfold ReLUNet.layerSSNP VectorReLUNet.layerSSNP
    simp only [had]
    rfl
  have hFinal (x : UnitCube d) : N.eval (fun i => (x i : ℝ)) = readout.eval (after x) 0 := by
    rw [hScalar, hVEval, Function.comp_apply, hStageEval, Function.comp_apply, hFull]
  refine ⟨L, N, by dsimp [L]; omega, hTotalD, fun k => (wLower V k).trans hVWidth', ?_, ?_, ?_⟩
  · rw [hScalarNorm]
    exact hVNorm'
  · intro x
    rw [hFinal]
    exact hReadRange x
  · intro x
    rw [hFinal, ← hErrScale]
    exact hReadErr x
  /- @proof-region region.target-node.session.8f1b25661a222712 end -/

end

end Statlib.Imported
