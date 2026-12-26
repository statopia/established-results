import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_1005139932_e50a22ad_6d0b0cd5
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_3784155998_c26002c2_68d13dd4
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
theorem taylor_dyadic_factorization_f02ce40f : ∀ (d J : ℕ) (hd : 2 ≤ d) (hJ : 1 ≤ J)
    (α : Fin d → ℕ) (hr : 0 < (∑ i : Fin d, α i))
    (f : UnitCube d → ℝ)
    (hg : ∀ tau : Fin d → Fin (2 ^ J + 1),
      |multiPartial α f (gridVertex (pow_pos (by decide : 0 < (2 : ℕ)) J) tau) /
        (∏ i : Fin d, ((α i).factorial : ℝ))| ≤ 1),
    let K : ℕ := 2 ^ J
    let hK : 0 < K := pow_pos (by decide : 0 < (2 : ℕ)) J
    let h : ℝ := TaylorDyadic.mesh J
    let r : ℕ := ∑ i : Fin d, α i
    let q : ℕ := Fintype.card (TaylorDyadic.Active α)
    let g : UnitCube d → ℝ := fun y =>
      multiPartial α f y / (∏ i : Fin d, ((α i).factorial : ℝ))
    (∀ x : UnitCube d, taylorMultiTerm hK α f x =
      ∑ η : TaylorDyadic.Parity α, ∑ lam : TaylorDyadic.Group α J,
        TaylorDyadic.component g η lam x) ∧
    (∀ (η : TaylorDyadic.Parity α) (lam : TaylorDyadic.Group α J),
      let p : ℕ := lam.1.card
      let dStar : ℝ := TaylorDyadic.groupMax g η lam
      (∀ x : UnitCube d, |TaylorDyadic.component g η lam x| ≤
        ((2 : ℝ) ^ q)⁻¹ * h ^ r * dStar) ∧
      dStar ≤ (2 : ℝ) ^ (q + p) ∧ (2 : ℝ) ^ (q + p) ≤ (2 : ℝ) ^ d) := by
  /- @proof-region region.target-node.session.f2f22b9f323bf753 begin -/
  classical
  intro d J hd hJ α hr f hg K hK h r q g
  have hq : q ≤ r := by
    let s := (Finset.univ : Finset (Fin d)).filter (fun i => 0 < α i)
    let e : TaylorDyadic.Active α → s := fun i => ⟨i.val, by
      simp [s, i.property]⟩
    have he : Function.Injective e := fun a b hab =>
      Subtype.ext (congrArg (fun i : s => i.val) hab)
    calc
      q ≤ Fintype.card s := Fintype.card_le_of_injective e he
      _ = s.card := Fintype.card_coe s
      _ = ∑ i : Fin d, if 0 < α i then 1 else 0 := Finset.card_filter _ _
      _ ≤ r := Finset.sum_le_sum (fun i _ => by split <;> omega)
  have hmesh (n : ℕ) : 0 < TaylorDyadic.mesh n := by
    unfold TaylorDyadic.mesh
    positivity
  have hcell (u : Set.Icc (0 : ℝ) 1) :
      ∃ b : Fin K, (b.val : ℝ) ≤ (u : ℝ) / h ∧ (u : ℝ) / h ≤ (b.val : ℝ) + 1 := by
    let w := (u : ℝ) / h
    have hw0 : 0 ≤ w := div_nonneg u.property.1 (hmesh J).le
    have hKm : (K : ℝ) * h = 1 := by
      simp [K, h, TaylorDyadic.mesh]
    have hwK : w ≤ (K : ℝ) := (div_le_iff₀ (hmesh J)).2 (hKm.symm ▸ u.property.2)
    by_cases he : w = (K : ℝ)
    · have hb : K - 1 < K := by omega
      have hcast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
        have ht : K - 1 + 1 = K := by omega
        exact_mod_cast ht
      exact ⟨⟨K - 1, hb⟩, by change ((K - 1 : ℕ) : ℝ) ≤ w; linarith,
        by change w ≤ ((K - 1 : ℕ) : ℝ) + 1; linarith⟩
    · exact ⟨⟨⌊w⌋₊, (Nat.floor_lt hw0).2 (lt_of_le_of_ne hwK he)⟩,
        Nat.floor_le hw0, (Nat.lt_floor_add_one w).le⟩
  have hncell (u : Set.Icc (0 : ℝ) 1) (b : Fin K)
      (hl : (b.val : ℝ) ≤ (u : ℝ) / h) (hu : (u : ℝ) / h ≤ (b.val : ℝ) + 1)
      (e : Fin 2) :
      TaylorDyadic.nodalHat J e u =
        (if b.val % 2 = e.val then 1 - ((u : ℝ) / h - (b.val : ℝ)) else 0) +
        (if (b.val + 1) % 2 = e.val then (u : ℝ) / h - (b.val : ℝ) else 0) := by
    let A (j : ℕ) := max (1 - |(u : ℝ) / h - (j : ℝ)|) 0
    have hA (j : ℕ) : max (1 - |(u : ℝ) - (j : ℝ) * h| / h) 0 = A j := by
      have hp : 0 < h := hmesh J
      have he : (u : ℝ) - (j : ℝ) * h = ((u : ℝ) / h - (j : ℝ)) * h := by
        field_simp [hp.ne'] <;> ring
      have hh : |h| = h := abs_of_nonneg hp.le
      rw [he, abs_mul, hh]
      dsimp [A]
      congr 2
      field_simp [hp.ne']
    have hA0 : A b.val = 1 - ((u : ℝ) / h - (b.val : ℝ)) := by
      dsimp [A]
      rw [abs_of_nonneg (by linarith : 0 ≤ (u : ℝ) / h - (b.val : ℝ))]
      exact max_eq_left_iff.mpr (by linarith)
    have hA1 : A (b.val + 1) = (u : ℝ) / h - (b.val : ℝ) := by
      dsimp [A]
      rw [Nat.cast_add, abs_of_nonpos (by push_cast; linarith : (u : ℝ) / h - ((b.val : ℝ) + ↑(1 : ℕ)) ≤ 0)]
      rw [max_eq_left_iff.mpr (by push_cast; linarith)]
      push_cast
      ring
    unfold TaylorDyadic.nodalHat
    change (∑ j ∈ (Finset.range (K + 1)).filter (fun j => j % 2 = e.val),
       max (1 - |(u : ℝ) - (j : ℝ) * h| / h) 0) = _
    simp only [hA, Finset.sum_filter]
    have hb : b.val + 1 < K + 1 := by have := b.isLt; omega
    have hsub : ({b.val, b.val + 1} : Finset ℕ) ⊆ Finset.range (K + 1) := by
      intro j hj
      simp only [Finset.mem_insert] at hj
      simp at hj
      rcases hj with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub, Finset.sum_pair (by omega : b.val ≠ b.val + 1), hA0, hA1]
    intro j _ hj
    have hjb : j ≠ b.val ∧ j ≠ b.val + 1 := by simpa using hj
    suffices hz : A j = 0 by simp [hz]
    apply max_eq_right_iff.mpr
    by_cases hjl : j + 1 ≤ b.val
    · have hjl' : (j : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hjl
      rw [abs_of_nonneg (by linarith : 0 ≤ (u : ℝ) / h - (j : ℝ))]
      linarith
    · have hjr : b.val + 2 ≤ j := by omega
      have hjr' : (b.val : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hjr
      rw [abs_of_nonpos (by linarith : (u : ℝ) / h - (j : ℝ) ≤ 0)]
      linarith
  have hhat (u : Set.Icc (0 : ℝ) 1) (e : Fin 2) :
      0 ≤ TaylorDyadic.nodalHat J e u ∧ TaylorDyadic.nodalHat J e u ≤ 1 := by
    obtain ⟨b, hl, hu⟩ := hcell u
    rw [hncell u b hl hu e]
    constructor <;> split <;> split <;> linarith
  have hcoeff (η : TaylorDyadic.Parity α) (lam : TaylorDyadic.Group α J) (kb : TaylorDyadic.Cells lam) :
      |TaylorDyadic.groupCoefficient g η lam kb| ≤ (2 : ℝ) ^ (q + lam.1.card) := by
      let P := Set.projIcc (0 : ℝ) 1 zero_le_one
      let z (v : lam.1 → Fin 3) (j : TaylorDyadic.Inactive α) : Set.Icc (0 : ℝ) 1 :=
        if hj : j ∈ lam.1 then
          let i : lam.1 := ⟨j, hj⟩
          P ((((kb.2 i).val : ℝ) + ((v i).val : ℝ) / 2) * TaylorDyadic.mesh (lam.2.1 i).val)
        else P ((lam.2.2 ⟨j, hj⟩).val : ℝ)
      have hgrid (tau : Fin d → Fin (2 ^ J + 1)) (i : Fin d) :
          P (((tau i).val : ℝ) * h) = gridVertex hK tau i := by
        have ha : (((tau i).val : ℝ) * h) = (gridVertex hK tau i : ℝ) := by
          simp [gridVertex, h, TaylorDyadic.mesh, K, div_eq_mul_inv]
        rw [ha]
        exact Set.projIcc_of_mem zero_le_one (gridVertex hK tau i).property
      have hz (v : lam.1 → Fin 3) (j : TaylorDyadic.Inactive α) :
          ∃ a : Fin (2 ^ J + 1), z v j = P ((a.val : ℝ) * h) := by
        have hs := dyadic_scalar_hat_refinement_c26002c2 J 0 (by simp) (fun _ => 0)
        by_cases hj : j ∈ lam.1
        · let i : lam.1 := ⟨j, hj⟩
          obtain ⟨hle, heq⟩ := hs.2.2.2.1 (lam.2.1 i) (kb.2 i) (v i)
          refine ⟨⟨_, Nat.lt_succ_of_le hle⟩, ?_⟩
          simp only [z, dif_pos hj]
          exact (congrArg P heq).symm
        · obtain ⟨hle, heq⟩ := hs.2.2.1 (lam.2.2 ⟨j, hj⟩)
          refine ⟨⟨_, Nat.lt_succ_of_le hle⟩, ?_⟩
          simp only [z, dif_neg hj]
          exact (congrArg P heq).symm
      have hactive (v : lam.1 → Fin 3) :
          |TaylorDyadic.activeCoefficient J g η kb.1 (z v)| ≤ (2 : ℝ) ^ q := by
        unfold TaylorDyadic.activeCoefficient
        rw [abs_mul, abs_pow]
        norm_num only [abs_neg, abs_one, one_pow, one_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _n : TaylorDyadic.Active α → Fin 2, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro n _
            rw [abs_mul, abs_pow]
            norm_num only [abs_neg, abs_one, one_pow, one_mul]
            let a (i : TaylorDyadic.Active α) : Fin (2 ^ J + 1) :=
              ⟨(kb.1 i).val + (n i).val, by
                have hk := (kb.1 i).isLt
                have hn := (n i).isLt
                omega⟩
            let tau (i : Fin d) : Fin (2 ^ J + 1) :=
              if hi : 0 < α i then a ⟨i, hi⟩
              else (hz v ⟨i, Nat.eq_zero_of_not_pos hi⟩).choose
            convert hg tau using 2
            apply congrArg g
            funext i
            change (if hi : 0 < α i then
              P ((((kb.1 ⟨i, hi⟩).val : ℝ) + ((n ⟨i, hi⟩).val : ℝ)) * h)
              else z v ⟨i, Nat.eq_zero_of_not_pos hi⟩) = gridVertex hK tau i
            by_cases hi : 0 < α i
            · simp only [dif_pos hi, tau]
              simpa only [tau, dif_pos hi, a, Nat.cast_add] using hgrid tau i
            · simp only [dif_neg hi, tau]
              exact ((hz v ⟨i, Nat.eq_zero_of_not_pos hi⟩).choose_spec).trans (by
                simpa only [tau, dif_neg hi] using hgrid tau i)
          _ = _ := by simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin, q]
      let c (v : Fin 3) : ℝ := if v = 1 then 1 else -1 / 2
      change |∑ v : lam.1 → Fin 3,
        (∏ j, c (v j)) * TaylorDyadic.activeCoefficient J g η kb.1 (z v)| ≤ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ v : lam.1 → Fin 3, (∏ j, |c (v j)|) * (2 : ℝ) ^ q := by
          apply Finset.sum_le_sum
          intro v _
          rw [abs_mul, Finset.abs_prod]
          exact mul_le_mul_of_nonneg_left (hactive v) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        _ = (2 : ℝ) ^ (q + lam.1.card) := by
          have hprod : (∑ v : lam.1 → Fin 3, ∏ j, |c (v j)|) =
              ∏ _j : lam.1, ∑ v : Fin 3, |c v| := by
            simpa only [Fintype.piFinset_univ] using
              (Finset.prod_univ_sum (fun _ : lam.1 => (Finset.univ : Finset (Fin 3)))
                (fun _ v => |c v|)).symm
          rw [← Finset.sum_mul, hprod]
          have hc : (∑ v : Fin 3, |c v|) = 2 := by
            rw [Fin.sum_univ_three]
            have h21 : (2 : Fin 3) ≠ 1 := by decide
            norm_num [c, h21]
          simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_coe, pow_add]
          ring
  constructor
  · intro x
    let P := Set.projIcc (0 : ℝ) 1 zero_le_one
    let A := TaylorDyadic.Active α
    let Z := TaylorDyadic.Inactive α
    let N := Fin (K + 1)
    let E (i : A) := {e : Fin 2 // α i.val = 1 → e = 1}
    let L (i : A) := E i × Fin K × Fin 2
    let M := Fin 2 ⊕ (Σ ell : Fin J, Fin (2 ^ ell.val) × Fin 3)
    let pt (v : N) := P ((v.val : ℝ) * h)
    let hats (i : Fin d) (v : N) := max (1 - |(x i : ℝ) - (v.val : ℝ) * h| / h) 0
    let W (i : Fin d) (v : N) := hats i v * ((x i : ℝ) - (v.val : ℝ) * h) ^ (α i)
    let B (i : A) (e : Fin 2) :=
      let H0 := TaylorDyadic.nodalHat J 0 (x i.val : ℝ)
      let H1 := TaylorDyadic.nodalHat J 1 (x i.val : ℝ)
      max H0 H1 * (H1 ^ (α i.val - 1) + (-1 : ℝ) ^ (α i.val + e.val) * H0 ^ (α i.val - 1)) / 2
    let WA (i : A) (t : L i) := h ^ (α i.val - 1) * B i t.1.val *
      TaylorDyadic.tent h t.2.1.val (x i.val : ℝ) * (-1 : ℝ) ^ ((α i.val + t.1.val.val) * t.2.1.val) *
      (-1 : ℝ) ^ (t.1.val.val * t.2.2.val)
    let PA (i : A) (t : L i) := P (((t.2.1.val : ℝ) + (t.2.2.val : ℝ)) * h)
    let c (v : Fin 3) : ℝ := if v = 1 then 1 else -1 / 2
    let T (u : ℝ) (ell : Fin J) (b : Fin (2 ^ ell.val)) :=
      (2 / TaylorDyadic.mesh ell.val) * TaylorDyadic.tent (TaylorDyadic.mesh ell.val) b.val u
    let PM (m : M) := match m with
      | .inl e => P (e.val : ℝ)
      | .inr ⟨ell, b, v⟩ => P (((b.val : ℝ) + (v.val : ℝ) / 2) * TaylorDyadic.mesh ell.val)
    let WM (j : Z) (m : M) := match m with
      | .inl e => TaylorDyadic.endpoint e (x j.val : ℝ)
      | .inr ⟨ell, b, v⟩ => T (x j.val : ℝ) ell b * c v
    have hA (i : A) (F : Set.Icc (0 : ℝ) 1 → ℝ) :
        (∑ v : N, W i.val v * F (pt v)) = ∑ t : L i, WA i t * F (PA i t) := by
      have hs := dyadic_active_scalar_transform_e50a22ad J (x i.val) (α i.val) i.property F
      rw [Fintype.sum_prod_type]
      change (∑ v : N, W i.val v * F (pt v)) = ∑ e : E i, _ at *
      exact (show (∑ v : N, W i.val v * F (pt v)) =
        ∑ e ∈ (Finset.univ : Finset (Fin 2)).filter (fun e => α i.val = 1 → e = 1),
          ∑ k : Fin K, ∑ v : Fin 2,
            h ^ (α i.val - 1) * B i e * TaylorDyadic.tent h k.val (x i.val : ℝ) *
              (-1 : ℝ) ^ ((α i.val + e.val) * k.val) * (-1 : ℝ) ^ (e.val * v.val) *
              F (P (((k.val : ℝ) + (v.val : ℝ)) * h)) from hs).trans (by
        rw [Finset.sum_subtype (p := fun e : Fin 2 => α i.val = 1 → e = 1) _ (by intro e; simp)]
        apply Finset.sum_congr rfl
        intro e _
        rw [Fintype.sum_prod_type])
    have hM (j : Z) (F : Set.Icc (0 : ℝ) 1 → ℝ) :
        (∑ v : N, W j.val v * F (pt v)) = ∑ t : M, WM j t * F (PM t) := by
      change (∑ v : N, hats j.val v * ((x j.val : ℝ) - (v.val : ℝ) * h) ^ α j.val * F (pt v)) = _
      simp only [j.property, pow_zero, mul_one]
      rw [Fintype.sum_sum_type]
      have hs := (dyadic_scalar_hat_refinement_c26002c2 J (x j.val : ℝ) (x j.val).property F).1
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, WM, PM, c, T] at *
      simpa only [Finset.mul_sum, mul_assoc] using hs
    have hpt (v : N) : ((pt v : Set.Icc (0 : ℝ) 1) : ℝ) = (v.val : ℝ) * h := by
      have hv : (v.val : ℝ) * h = (gridVertex hK (fun _ : Fin 1 => v) 0 : ℝ) := by
        simp [gridVertex, h, TaylorDyadic.mesh, K, div_eq_mul_inv]
      have hi : (v.val : ℝ) * h ∈ Set.Icc (0 : ℝ) 1 := hv ▸ (gridVertex hK (fun _ : Fin 1 => v) 0).property
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hi)
    have hjpt : Function.Injective pt := by
      intro a b he
      have hh : (a.val : ℝ) * h = (b.val : ℝ) * h := (hpt a).symm.trans ((congrArg Subtype.val he).trans (hpt b))
      apply Fin.ext
      have he' : (a.val : ℝ) = (b.val : ℝ) := by nlinarith [(hmesh J)]
      exact_mod_cast he'
    have hPA (i : A) (t : L i) : ∃ v : N, PA i t = pt v := by
      have h1 := t.2.1.isLt
      have h2 := t.2.2.isLt
      refine ⟨⟨t.2.1.val + t.2.2.val, by omega⟩, ?_⟩
      simp only [PA, pt, Nat.cast_add]
    have hPM (t : M) : ∃ v : N, PM t = pt v := by
      have hs := dyadic_scalar_hat_refinement_c26002c2 J 0 (by simp) (fun _ => 0)
      cases t with
      | inl e =>
        obtain ⟨hle, he⟩ := hs.2.2.1 e
        exact ⟨⟨_, Nat.lt_succ_of_le hle⟩, (congrArg P he).symm⟩
      | inr t =>
        rcases t with ⟨ell, b, v⟩
        obtain ⟨hle, he⟩ := hs.2.2.2.1 ell b v
        exact ⟨⟨_, Nat.lt_succ_of_le hle⟩, (congrArg P he).symm⟩
    have tensor (I : Type) [Fintype I] [DecidableEq I] (Y : I → Type) [∀ i, Fintype (Y i)]
        (w : I → N → ℝ) (w' : (i : I) → Y i → ℝ)
        (p' : (i : I) → Y i → Set.Icc (0 : ℝ) 1)
        (hp' : ∀ i y, ∃ v : N, p' i y = pt v)
        (he : ∀ (i : I) (F : Set.Icc (0 : ℝ) 1 → ℝ),
          (∑ v : N, w i v * F (pt v)) = ∑ y : Y i, w' i y * F (p' i y))
        (F : (I → Set.Icc (0 : ℝ) 1) → ℝ) :
        (∑ v : I → N, (∏ i, w i (v i)) * F (fun i => pt (v i))) =
          ∑ y : (i : I) → Y i, (∏ i, w' i (y i)) * F (fun i => p' i (y i)) := by
      let ix (i : I) (y : Y i) := (hp' i y).choose
      have hix (i : I) (y : Y i) : p' i y = pt (ix i y) := (hp' i y).choose_spec
      have hkernel (i : I) (v : N) : w i v = ∑ y : Y i, w' i y * (if ix i y = v then 1 else 0) := by
        have hh := he i (fun t => if t = pt v then 1 else 0)
        have hh0 : (∑ t : N, if t = v then w i t else 0) = w i v := by
          rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
          · simp
          · intro t _ hne
            simp [hne]
        simpa only [hjpt.eq_iff, mul_ite, mul_one, mul_zero, hh0, hix] using hh
      have hex (v : I → N) : (∏ i, w i (v i)) =
          ∑ y : (i : I) → Y i, (∏ i, w' i (y i)) * (if (fun i => ix i (y i)) = v then 1 else 0) := by
        simp only [hkernel]
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.prod_mul_distrib, Finset.prod_boole]
        simp only [Finset.mem_univ, true_implies]
        have he' : (∀ i, ix i (y i) = v i) ↔ (fun i => ix i (y i)) = v :=
          ⟨funext, fun h i => congrFun h i⟩
        by_cases hv : (fun i => ix i (y i)) = v
        · simp only [if_pos hv, if_pos (he'.2 hv)]
        · simp only [if_neg hv, if_neg (fun hh => hv (he'.1 hh))]
      simp only [hex, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single_of_mem (fun i => ix i (y i)) (Finset.mem_univ _)]
      · simp only [if_pos, mul_one, hix]
      · intro v _ hne
        simp [Ne.symm hne]
    let join {U : Type} (a : A → U) (z : Z → U) (i : Fin d) : U :=
      if hi : 0 < α i then a ⟨i, hi⟩ else z ⟨i, Nat.eq_zero_of_not_pos hi⟩
    let splitN : ((A → N) × (Z → N)) ≃ (Fin d → N) :=
      { toFun := fun az => join az.1 az.2
        invFun := fun t => (fun i => t i.val, fun j => t j.val)
        left_inv := by
          intro az
          apply Prod.ext
          · funext i
            simp only [join, dif_pos i.property]
            rfl
          · funext j
            have hj : ¬ 0 < α j.val := by rw [j.property]; omega
            simp only [join, dif_neg hj]
            rfl
        right_inv := by
          intro t
          funext i
          simp only [join]
          split <;> rfl }
    have hprodJoin {U : Type} (a : A → U) (z : Z → U) (F : Fin d → U → ℝ) :
        (∏ i : Fin d, F i (join a z i)) = (∏ i : A, F i.val (a i)) * ∏ j : Z, F j.val (z j) := by
      have hj (i : Fin d) : F i (join a z i) =
          if hi : 0 < α i then F i (a ⟨i, hi⟩) else F i (z ⟨i, Nat.eq_zero_of_not_pos hi⟩) := by
        by_cases hi : 0 < α i <;> simp [join, hi]
      simp only [hj, Fintype.prod_dite]
      congr 1
      let e : {i : Fin d // ¬ 0 < α i} ≃ Z :=
        { toFun := fun i => ⟨i.val, Nat.eq_zero_of_not_pos i.property⟩
          invFun := fun j => ⟨j.val, by rw [j.property]; omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.prod_equiv e _ _ (fun _ => rfl)
    have hvertex (tau : Fin d → N) : gridVertex hK tau = fun i => pt (tau i) := by
      funext i
      apply Subtype.ext
      rw [hpt]
      simp [gridVertex, h, TaylorDyadic.mesh, K, div_eq_mul_inv]
    have hhatW (i : Fin d) (v : N) : hats i v = max (1 - |(K : ℝ) * (x i : ℝ) - (v.val : ℝ)|) 0 := by
      have hs := (dyadic_scalar_hat_refinement_c26002c2 J (x i : ℝ) (x i).property (fun _ => 0)).2.1 v
      simpa only [hats, K, Nat.cast_pow, Nat.cast_ofNat] using hs
    have hgridTerm : taylorMultiTerm hK α f x =
        ∑ tau : Fin d → N, (∏ i, W i (tau i)) * g (fun i => pt (tau i)) := by
      unfold taylorMultiTerm
      apply Finset.sum_congr rfl
      intro tau _
      rw [hvertex]
      simp only [gridWeight, W, hhatW, hpt, Finset.prod_mul_distrib]
      change _ * g (fun i => pt (tau i)) * _ = _
      ring
    have hsplit : taylorMultiTerm hK α f x =
        ∑ a : A → N, ∑ z : Z → N,
          ((∏ i, W i.val (a i)) * (∏ j, W j.val (z j))) *
            g (join (fun i => pt (a i)) (fun j => pt (z j))) := by
      rw [hgridTerm, ← Fintype.sum_prod_type']
      apply Fintype.sum_equiv splitN.symm
      intro tau
      obtain ⟨az, rfl⟩ := splitN.surjective tau
      rw [splitN.symm_apply_apply]
      change (∏ i, W i (join az.1 az.2 i)) * g (fun i => pt (join az.1 az.2 i)) = _
      rw [hprodJoin]
      congr 1
      apply congrArg g
      funext i
      by_cases hi : 0 < α i <;> simp only [join, hi, dif_pos, dif_neg, not_false_eq_true]
    have hflat : taylorMultiTerm hK α f x =
        ∑ a : (i : A) → L i, ∑ z : Z → M,
          ((∏ i, WA i (a i)) * (∏ j, WM j (z j))) *
            g (join (fun i => PA i (a i)) (fun j => PM (z j))) := by
      rw [hsplit]
      calc
        _ = ∑ z : Z → N, ∑ a : (i : A) → L i,
              (∏ j, W j.val (z j)) * ((∏ i, WA i (a i)) *
                g (join (fun i => PA i (a i)) (fun j => pt (z j)))) := by
          rw [Finset.sum_comm (s := (Finset.univ : Finset (A → N)))]
          apply Finset.sum_congr rfl
          intro z _
          have ha := tensor A L (fun i => W i.val) WA PA hPA hA
            (fun y => g (join y (fun j => pt (z j))))
          rw [← Finset.mul_sum]
          refine Eq.trans ?_ (congrArg (fun s : ℝ => (∏ j, W j.val (z j)) * s) ha)
          change _ = (∏ j, W j.val (z j)) * (∑ a : A → N,
            (∏ i, W i.val (a i)) * g (join (fun i => pt (a i)) (fun j => pt (z j))))
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          have hb := tensor Z (fun _ => M) (fun j => W j.val) WM (fun _ => PM)
            (fun _ => hPM) hM (fun y => g (join (fun i => PA i (a i)) y))
          calc
            _ = (∏ i, WA i (a i)) * (∑ z : Z → N,
                (∏ j, W j.val (z j)) * g (join (fun i => PA i (a i)) (fun j => pt (z j)))) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro z _
              ring
            _ = _ := by
              refine (congrArg (fun s : ℝ => (∏ i, WA i (a i)) * s) hb).trans ?_
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro z _
              ring
    let G := TaylorDyadic.Group α J
    let Pack := Σ lam : G, ((j : lam.1) → Fin (2 ^ (lam.2.1 j).val)) × (lam.1 → Fin 3)
    let encode (u : Pack) (j : Z) : M :=
      if hj : j ∈ u.1.1 then
        Sum.inr ⟨u.1.2.1 ⟨j, hj⟩, u.2.1 ⟨j, hj⟩, u.2.2 ⟨j, hj⟩⟩
      else Sum.inl (u.1.2.2 ⟨j, hj⟩)
    let DType := Σ ell : Fin J, Fin (2 ^ ell.val) × Fin 3
    let isD (m : M) : Prop := match m with | .inl _ => False | .inr _ => True
    have hDenc (u : Pack) (j : Z) : isD (encode u j) ↔ j ∈ u.1.1 := by
      by_cases hj : j ∈ u.1.1 <;> simp [encode, isD, hj]
    have hencode : Function.Bijective encode := by
      constructor
      · rintro ⟨⟨s, l, e⟩, b, v⟩ ⟨⟨s', l', e'⟩, b', v'⟩ he
        have hs : s = s' := by
          apply Finset.ext
          intro j
          exact (hDenc _ j).symm.trans ((congrArg (fun f : Z → M => isD (f j)) he).to_iff.trans (hDenc _ j))
        subst s'
        have hd (j : s) : (⟨l j, b j, v j⟩ : DType) = ⟨l' j, b' j, v' j⟩ := by
          have hh := congrFun he j.val
          simp only [encode, dif_pos j.property] at hh
          injection hh
        have hl : l = l' := funext fun j => congrArg Sigma.fst (hd j)
        subst l'
        have hp (j : s) : (b j, v j) = (b' j, v' j) := by
          have hh := hd j
          injection hh
        have hb : b = b' := funext fun j => congrArg Prod.fst (hp j)
        have hv : v = v' := funext fun j => congrArg Prod.snd (hp j)
        have he' : e = e' := by
          funext j
          have hh := congrFun he j.val
          simp only [encode, dif_neg j.property] at hh
          injection hh
        subst b'
        subst v'
        subst e'
        rfl
      · intro z
        let s : Finset Z := Finset.univ.filter (fun j => isD (z j))
        have hj (j : Z) : j ∈ s ↔ isD (z j) := by simp [s]
        let getD (m : M) (hm : isD m) : DType := by
          cases m with
          | inl e => exact False.elim hm
          | inr w => exact w
        let getE (m : M) (hm : ¬ isD m) : Fin 2 := by
          cases m with
          | inl e => exact e
          | inr w => exact False.elim (hm trivial)
        let detail (j : s) := getD (z j.val) ((hj j.val).1 j.property)
        let edge (j : {j : Z // j ∉ s}) := getE (z j.val) (fun ht => j.property ((hj j.val).2 ht))
        refine ⟨⟨⟨s, (fun j => (detail j).1), edge⟩,
          (fun j => (detail j).2.1), fun j => (detail j).2.2⟩, ?_⟩
        funext j
        by_cases hm : j ∈ s
        · simp only [encode, dif_pos hm, detail]
          have hget (m : M) (hh : isD m) : Sum.inr (getD m hh) = m := by
            cases m with
            | inl e => exact False.elim hh
            | inr w => rfl
          exact hget (z j) ((hj j).1 hm)
        · simp only [encode, dif_neg hm, edge]
          have hget (m : M) (hh : ¬ isD m) : Sum.inl (getE m hh) = m := by
            cases m with
            | inl e => rfl
            | inr w => exact False.elim (hh trivial)
          exact hget (z j) (fun ht => hm ((hj j).2 ht))
    let eZ : Pack ≃ (Z → M) := Equiv.ofBijective encode hencode
    let eA : (TaylorDyadic.Parity α × ((A → Fin K) × (A → Fin 2))) ≃ ((i : A) → L i) :=
      { toFun := fun p i => (⟨p.1.val i, p.1.property i⟩, p.2.1 i, p.2.2 i)
        invFun := fun a => (⟨fun i => (a i).1.val, fun i => (a i).1.property⟩,
          fun i => (a i).2.1, fun i => (a i).2.2)
        left_inv := by intro p; rfl
        right_inv := by intro a; funext i; rfl }
    have hdegree : (∑ i : A, (α i.val - 1)) = r - q := by
      have hs : r = ∑ i : A, α i.val := by
        calc
          r = ∑ i : Fin d, if 0 < α i then α i else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : 0 < α i
            · simp [hi]
            · simp [hi, Nat.eq_zero_of_not_pos hi]
          _ = ∑ i ∈ (Finset.univ : Finset (Fin d)).filter (fun i => 0 < α i), α i :=
            (Finset.sum_filter _ _).symm
          _ = _ := Finset.sum_subtype _ (fun i => by simp) α
      have ht := Finset.sum_tsub_distrib (Finset.univ : Finset A)
        (f := fun i => α i.val) (g := fun _ => 1) (fun i _ => i.property)
      simpa only [← hs, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, q, A] using ht
    have hWA (η : TaylorDyadic.Parity α) (k : A → Fin K) (n : A → Fin 2) :
        (∏ i : A, WA i (eA (η, k, n) i)) =
          h ^ (r - q) * TaylorDyadic.theta J η (fun i => (x i.val : ℝ)) *
          (∏ i : A, TaylorDyadic.tent h (k i).val (x i.val : ℝ)) *
          (-1 : ℝ) ^ (∑ i : A, (α i.val + (η.val i).val) * (k i).val) *
          (-1 : ℝ) ^ (∑ i : A, (η.val i).val * (n i).val) := by
      change (∏ i : A, h ^ (α i.val - 1) * B i (η.val i) *
        TaylorDyadic.tent h (k i).val (x i.val : ℝ) *
        (-1 : ℝ) ^ ((α i.val + (η.val i).val) * (k i).val) *
        (-1 : ℝ) ^ ((η.val i).val * (n i).val)) = _
      simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegree]
      <;> rfl
    have hWM (lam : G) (b : (j : lam.1) → Fin (2 ^ (lam.2.1 j).val)) (v : lam.1 → Fin 3) :
        (∏ j : Z, WM j (encode ⟨lam, b, v⟩ j)) =
          (∏ j : lam.1, T (x j.val.val : ℝ) (lam.2.1 j) (b j)) *
          (∏ j : lam.1, c (v j)) *
          ∏ j : {j : Z // j ∉ lam.1}, TaylorDyadic.endpoint (lam.2.2 j) (x j.val.val : ℝ) := by
      have he (j : Z) : WM j (encode ⟨lam, b, v⟩ j) =
          if hj : j ∈ lam.1 then T (x j.val : ℝ) (lam.2.1 ⟨j, hj⟩) (b ⟨j, hj⟩) * c (v ⟨j, hj⟩)
          else TaylorDyadic.endpoint (lam.2.2 ⟨j, hj⟩) (x j.val : ℝ) := by
        by_cases hj : j ∈ lam.1
        · have hh : encode ⟨lam, b, v⟩ j = Sum.inr ⟨lam.2.1 ⟨j, hj⟩, b ⟨j, hj⟩, v ⟨j, hj⟩⟩ := by
            unfold encode
            split
            · rfl
            · contradiction
          rw [hh, dif_pos hj]
        · have hh : encode ⟨lam, b, v⟩ j = Sum.inl (lam.2.2 ⟨j, hj⟩) := by
            unfold encode
            split
            · contradiction
            · rfl
          rw [hh, dif_neg hj]
      let f₁ (j : TaylorDyadic.Inactive α) (hj : j ∈ lam.1) :=
        T (x j.val : ℝ) (lam.2.1 ⟨j, hj⟩) (b ⟨j, hj⟩) * c (v ⟨j, hj⟩)
      let f₀ (j : TaylorDyadic.Inactive α) (hj : j ∉ lam.1) :=
        TaylorDyadic.endpoint (lam.2.2 ⟨j, hj⟩) (x j.val : ℝ)
      calc
        _ = ∏ j : TaylorDyadic.Inactive α, if hj : j ∈ lam.1 then f₁ j hj else f₀ j hj := by
          exact Finset.prod_congr rfl (fun j _ => he j)
        _ = _ := by
          exact (Fintype.prod_dite f₁ f₀).trans (by
            have hU (f g : Fintype (↥lam.1)) : @Finset.univ _ f = @Finset.univ _ g := by
              ext j
              exact iff_of_true (@Finset.mem_univ _ f j) (@Finset.mem_univ _ g j)
            rw [hU (Subtype.fintype (fun j => j ∈ lam.1)) (inferInstance : Fintype (↥lam.1))]
            simp only [f₁, f₀, Finset.prod_mul_distrib]
            congr 1 <;> first | rfl | (apply Finset.prod_congr rfl; intro j _; rfl))
    have hPMenc (lam : G) (b : (j : lam.1) → Fin (2 ^ (lam.2.1 j).val)) (v : lam.1 → Fin 3) (j : Z) :
        PM (encode ⟨lam, b, v⟩ j) =
          if hj : j ∈ lam.1 then
            P ((((b ⟨j, hj⟩).val : ℝ) + ((v ⟨j, hj⟩).val : ℝ) / 2) *
              TaylorDyadic.mesh (lam.2.1 ⟨j, hj⟩).val)
          else P ((lam.2.2 ⟨j, hj⟩).val : ℝ) := by
      by_cases hj : j ∈ lam.1
      · have hh : encode ⟨lam, b, v⟩ j = Sum.inr ⟨lam.2.1 ⟨j, hj⟩, b ⟨j, hj⟩, v ⟨j, hj⟩⟩ := by
          unfold encode
          split
          · rfl
          · contradiction
        rw [hh, dif_pos hj]
      · have hh : encode ⟨lam, b, v⟩ j = Sum.inl (lam.2.2 ⟨j, hj⟩) := by
          unfold encode
          split
          · contradiction
          · rfl
        rw [hh, dif_neg hj]
    let FT (a : (i : A) → L i) (z : Z → M) :=
      ((∏ i, WA i (a i)) * (∏ j, WM j (z j))) * g (join (fun i => PA i (a i)) (fun j => PM (z j)))
    let term (η : TaylorDyadic.Parity α) (k : A → Fin K) (n : A → Fin 2)
        (lam : G) (b : (j : lam.1) → Fin (2 ^ (lam.2.1 j).val)) (v : lam.1 → Fin 3) :=
      FT (eA (η, k, n)) (encode ⟨lam, b, v⟩)
    have hregroup : taylorMultiTerm hK α f x =
        ∑ η : TaylorDyadic.Parity α, ∑ lam : G,
          ∑ k : A → Fin K, ∑ b : (j : lam.1) → Fin (2 ^ (lam.2.1 j).val),
            ∑ v : lam.1 → Fin 3, ∑ n : A → Fin 2, term η k n lam b v := by
      calc
        _ = ∑ a : (i : A) → L i, ∑ z : Z → M, FT a z := hflat
        _ = ∑ p : TaylorDyadic.Parity α × ((A → Fin K) × (A → Fin 2)),
              ∑ u : Pack, FT (eA p) (eZ u) := by
          symm
          refine Fintype.sum_equiv eA _ _ ?_
          intro p
          exact Fintype.sum_equiv eZ _ _ (fun _ => rfl)
        _ = ∑ η : TaylorDyadic.Parity α, ∑ k : A → Fin K, ∑ n : A → Fin 2,
              ∑ lam : G, ∑ b : (j : lam.1) → Fin (2 ^ (lam.2.1 j).val),
                ∑ v : lam.1 → Fin 3, term η k n lam b v := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro η _
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro n _
          rw [Fintype.sum_sigma]
          apply Finset.sum_congr rfl
          intro lam _
          rw [Fintype.sum_prod_type]
          rfl
        _ = _ := by
          apply Finset.sum_congr rfl
          intro η _
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (A → Fin 2))) (t := (Finset.univ : Finset G))]
          rw [Finset.sum_comm (s := (Finset.univ : Finset (A → Fin K))) (t := (Finset.univ : Finset G))]
          apply Finset.sum_congr rfl
          intro lam _
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_comm (s := (Finset.univ : Finset (A → Fin 2)))]
          apply Finset.sum_congr rfl
          intro b _
          exact Finset.sum_comm
    rw [hregroup]
    apply Finset.sum_congr rfl
    intro η _
    apply Finset.sum_congr rfl
    intro lam _
    unfold TaylorDyadic.component
    dsimp only
    rw [Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro b _
    unfold TaylorDyadic.groupCoefficient TaylorDyadic.activeCoefficient
    dsimp only
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro n _
    change FT (eA (η, k, n)) (encode ⟨lam, b, v⟩) = _
    unfold FT
    rw [hWA, hWM]
    have harg : join (fun i => PA i (eA (η, k, n) i)) (fun j => PM (encode ⟨lam, b, v⟩ j)) =
        (fun i : Fin d => if hi : 0 < α i then
          P ((((k ⟨i, hi⟩).val : ℝ) + ((n ⟨i, hi⟩).val : ℝ)) * h)
          else if hj : (⟨i, Nat.eq_zero_of_not_pos hi⟩ : Z) ∈ lam.1 then
            let j : lam.1 := ⟨⟨i, Nat.eq_zero_of_not_pos hi⟩, hj⟩
            P ((((b j).val : ℝ) + ((v j).val : ℝ) / 2) * TaylorDyadic.mesh (lam.2.1 j).val)
          else P ((lam.2.2 ⟨⟨i, Nat.eq_zero_of_not_pos hi⟩, hj⟩).val : ℝ)) := by
      funext i
      by_cases hi : 0 < α i
      · simp only [join, dif_pos hi]
        rfl
      · simp only [join, dif_neg hi]
        exact hPMenc lam b v ⟨i, Nat.eq_zero_of_not_pos hi⟩
    rw [harg]
    change _ = _
    simp only [T, c, P, h, q, r]
    ring
  · intro η lam
    dsimp only
    let k0 : TaylorDyadic.Cells lam :=
      (fun _ => ⟨0, hK⟩, fun j => ⟨0, pow_pos (by decide : 0 < (2 : ℕ)) _⟩)
    let D := TaylorDyadic.groupMax g η lam
    have hD (kb : TaylorDyadic.Cells lam) : |TaylorDyadic.groupCoefficient g η lam kb| ≤ D := by
      apply le_csSup
      · use (2 : ℝ) ^ (q + lam.1.card)
        rintro _ ⟨k, rfl⟩
        exact hcoeff η lam k
      · exact Set.mem_range_self kb
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD k0)
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have ht (t : ℝ) (b : ℕ) (u : ℝ) (ht : 0 ≤ t) :
          0 ≤ TaylorDyadic.tent t b u ∧ TaylorDyadic.tent t b u ≤ t / 2 := by
        unfold TaylorDyadic.tent
        rw [max_def]
        split <;> constructor <;> linarith [abs_nonneg (u - ((b : ℝ) + 1 / 2) * t)]
      have hsupport (t : ℝ) (b : ℕ) (u : ℝ) (hp : 0 < TaylorDyadic.tent t b u) :
          (b : ℝ) * t < u ∧ u < ((b : ℝ) + 1) * t := by
        unfold TaylorDyadic.tent at hp
        rw [max_def] at hp
        split at hp
        · linarith
        · by_cases hu : 0 ≤ u - ((b : ℝ) + 1 / 2) * t
          · rw [abs_of_nonneg hu] at hp
            constructor <;> nlinarith
          · rw [abs_of_nonpos (by linarith : u - ((b : ℝ) + 1 / 2) * t ≤ 0)] at hp
            constructor <;> nlinarith
      have hunique (t : ℝ) (ht : 0 < t) (b b' : ℕ) (u : ℝ)
          (hb : 0 < TaylorDyadic.tent t b u) (hb' : 0 < TaylorDyadic.tent t b' u) : b = b' := by
        have hl := hsupport t b u hb
        have hr := hsupport t b' u hb'
        rcases lt_trichotomy b b' with hlt | he | hgt
        · have hh : (b : ℝ) + 1 ≤ (b' : ℝ) := by exact_mod_cast (show b + 1 ≤ b' by omega)
          nlinarith [mul_le_mul_of_nonneg_right hh ht.le]
        · exact he
        · have hh : (b' : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show b' + 1 ≤ b by omega)
          nlinarith [mul_le_mul_of_nonneg_right hh ht.le]
      let A (kb : TaylorDyadic.Cells lam) := ∏ i : TaylorDyadic.Active α,
        TaylorDyadic.tent h (kb.1 i).val (x i.val : ℝ)
      let B (kb : TaylorDyadic.Cells lam) := ∏ j : lam.1,
        (2 / TaylorDyadic.mesh (lam.2.1 j).val) *
          TaylorDyadic.tent (TaylorDyadic.mesh (lam.2.1 j).val) (kb.2 j).val (x j.val.val : ℝ)
      let C := ∏ j : {j : TaylorDyadic.Inactive α // j ∉ lam.1},
        TaylorDyadic.endpoint (lam.2.2 j) (x j.val.val : ℝ)
      let T := TaylorDyadic.theta J η (fun i => (x i.val : ℝ))
      have hA (kb : TaylorDyadic.Cells lam) : 0 ≤ A kb ∧ A kb ≤ (h / 2) ^ q := by
        constructor
        · exact Finset.prod_nonneg fun i _ => (ht _ _ _ (hmesh J).le).1
        · dsimp only [A]
          rw [show (h / 2) ^ q = ∏ _ : TaylorDyadic.Active α, h / 2 by simp only [Finset.prod_const, Finset.card_univ, q]]
          exact Finset.prod_le_prod (fun i _ => (ht _ _ _ (hmesh J).le).1)
            (fun i _ => (ht _ _ _ (hmesh J).le).2)
      have hB (kb : TaylorDyadic.Cells lam) : 0 ≤ B kb ∧ B kb ≤ 1 := by
        have hh (j : lam.1) := hmesh (lam.2.1 j).val
        have h' (j : lam.1) : 0 ≤ (2 / TaylorDyadic.mesh (lam.2.1 j).val) *
            TaylorDyadic.tent (TaylorDyadic.mesh (lam.2.1 j).val) (kb.2 j).val (x j.val.val : ℝ) :=
          mul_nonneg (div_nonneg (by norm_num) (hh j).le) (ht _ _ _ (hh j).le).1
        refine ⟨Finset.prod_nonneg (fun j _ => h' j), Finset.prod_le_one (fun j _ => h' j) ?_⟩
        intro j _
        calc
          _ ≤ (2 / TaylorDyadic.mesh (lam.2.1 j).val) * (TaylorDyadic.mesh (lam.2.1 j).val / 2) :=
            mul_le_mul_of_nonneg_left (ht _ _ _ (hh j).le).2 (div_nonneg (by norm_num) (hh j).le)
          _ = _ := by field_simp [(hh j).ne']
      have hC : 0 ≤ C ∧ C ≤ 1 := by
        have hc (j : {j : TaylorDyadic.Inactive α // j ∉ lam.1}) :
            0 ≤ TaylorDyadic.endpoint (lam.2.2 j) (x j.val.val : ℝ) ∧
              TaylorDyadic.endpoint (lam.2.2 j) (x j.val.val : ℝ) ≤ 1 := by
          have hx := (x j.val.val).property
          unfold TaylorDyadic.endpoint
          split <;> constructor <;> linarith [hx.1, hx.2]
        exact ⟨Finset.prod_nonneg (fun j _ => (hc j).1),
          Finset.prod_le_one (fun j _ => (hc j).1) (fun j _ => (hc j).2)⟩
      have hT : |T| ≤ 1 := by
        dsimp only [T, TaylorDyadic.theta]
        rw [Finset.abs_prod]
        apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
        intro i _
        let H0 := TaylorDyadic.nodalHat J 0 (x i.val : ℝ)
        let H1 := TaylorDyadic.nodalHat J 1 (x i.val : ℝ)
        have h0 : 0 ≤ H0 ∧ H0 ≤ 1 := hhat (x i.val) 0
        have h1 : 0 ≤ H1 ∧ H1 ≤ 1 := hhat (x i.val) 1
        change |max H0 H1 * (H1 ^ (α i.val - 1) + (-1 : ℝ) ^ (α i.val + (η.val i).val) *
          H0 ^ (α i.val - 1)) / 2| ≤ 1
        have hm : 0 ≤ max H0 H1 ∧ max H0 H1 ≤ 1 := by
          rw [max_def]
          split
          · exact h1
          · exact h0
        rw [abs_div, abs_mul, abs_of_nonneg hm.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        have hp : |H1 ^ (α i.val - 1) + (-1 : ℝ) ^ (α i.val + (η.val i).val) * H0 ^ (α i.val - 1)| ≤ 2 := by
          refine (abs_add_le _ _).trans ?_
          simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg h0.1, abs_of_nonneg h1.1]
          linarith [pow_le_one₀ (n := α i.val - 1) h0.1 h0.2, pow_le_one₀ (n := α i.val - 1) h1.1 h1.2]
        simpa using mul_le_mul hm.2 hp (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      have hpos (kb kb' : TaylorDyadic.Cells lam) (h1 : 0 < A kb * B kb) (h2 : 0 < A kb' * B kb') : kb = kb' := by
        have hz (k : TaylorDyadic.Cells lam) (hk : 0 < A k * B k) :
            (∀ i : TaylorDyadic.Active α, 0 < TaylorDyadic.tent h (k.1 i).val (x i.val : ℝ)) ∧
            (∀ j : lam.1, 0 < TaylorDyadic.tent (TaylorDyadic.mesh (lam.2.1 j).val) (k.2 j).val (x j.val.val : ℝ)) := by
          constructor
          · intro i
            by_contra! hi
            have he := le_antisymm hi (ht h (k.1 i).val (x i.val : ℝ) (hmesh J).le).1
            have ha : A k = 0 := Finset.prod_eq_zero (Finset.mem_univ i) he
            rw [ha, zero_mul] at hk
            linarith
          · intro j
            by_contra! hj
            have he := le_antisymm hj (ht _ _ _ (hmesh (lam.2.1 j).val).le).1
            have hb : B k = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by rw [he, mul_zero])
            rw [hb, mul_zero] at hk
            linarith
        refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun j => Fin.ext ?_)
        · exact hunique _ (hmesh J) _ _ _ ((hz kb h1).1 i) ((hz kb' h2).1 i)
        · exact hunique _ (hmesh _) _ _ _ ((hz kb h1).2 j) ((hz kb' h2).2 j)
      let W (kb : TaylorDyadic.Cells lam) := TaylorDyadic.groupCoefficient g η lam kb * A kb * B kb
      have hh0 : 0 ≤ h := (hmesh J).le
      have hhq : 0 ≤ (h / 2) ^ q := pow_nonneg (div_nonneg hh0 (by norm_num)) _
      have hw0 : 0 ≤ D * (h / 2) ^ q := mul_nonneg hD0 hhq
      have hW : |∑ kb, W kb| ≤ D * (h / 2) ^ q := by
        by_cases hk : ∃ kb, 0 < A kb * B kb
        · obtain ⟨k, hk⟩ := hk
          rw [Finset.sum_eq_single k]
          · rw [show |W k| = |TaylorDyadic.groupCoefficient g η lam k| * A k * B k by
                simp [W, abs_mul, abs_of_nonneg (hA k).1, abs_of_nonneg (hB k).1]]
            calc
              _ ≤ (D * (h / 2) ^ q) * 1 :=
                mul_le_mul (mul_le_mul (hD k) (hA k).2 (hA k).1 hD0) (hB k).2 (hB k).1 hw0
              _ = _ := by ring
          · intro k' _ hne
            have hn : ¬ 0 < A k' * B k' := fun hp => hne (hpos k' k hp hk)
            have he : A k' * B k' = 0 := le_antisymm (by linarith) (mul_nonneg (hA k').1 (hB k').1)
            simp [W, mul_assoc, he]
          · simp
        · push_neg at hk
          have he (k : TaylorDyadic.Cells lam) : A k * B k = 0 :=
            le_antisymm (hk k) (mul_nonneg (hA k).1 (hB k).1)
          simpa only [W, mul_assoc, he, mul_zero, Finset.sum_const_zero, abs_zero] using hw0
      change |h ^ (r - q) * T * C * (∑ kb, W kb)| ≤ _
      have hhpow : 0 ≤ h ^ (r - q) := pow_nonneg hh0 _
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hhpow, abs_of_nonneg hC.1]
      calc
        _ ≤ (h ^ (r - q) * 1 * 1) * (D * (h / 2) ^ q) := by
          apply mul_le_mul _ hW (abs_nonneg _) (by simpa using hhpow)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hT hhpow) hC.2 hC.1 (by simpa using hhpow)
        _ = _ := by
          rw [div_pow, div_eq_mul_inv]
          calc
            _ = ((2 : ℝ) ^ q)⁻¹ * (h ^ (r - q) * h ^ q) * D := by ring
            _ = _ := by rw [← pow_add, Nat.sub_add_cancel hq]
    · exact csSup_le ⟨_, Set.mem_range_self k0⟩ (by
        rintro _ ⟨k, rfl⟩
        exact hcoeff η lam k)
    · apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      let e : TaylorDyadic.Active α ⊕ (↥lam.1) → Fin d :=
        Sum.elim Subtype.val (fun j => j.val.val)
      have he : Function.Injective e := by
        intro a b hab
        cases a with
        | inl i =>
          cases b with
          | inl j => exact congrArg Sum.inl (Subtype.ext hab)
          | inr j =>
            change i.val = j.val.val at hab
            have hp := i.property
            rw [hab, j.val.property] at hp
            omega
        | inr i =>
          cases b with
          | inl j =>
            change i.val.val = j.val at hab
            have hp := j.property
            rw [← hab, i.val.property] at hp
            omega
          | inr j => exact congrArg Sum.inr (Subtype.ext (Subtype.ext hab))
      simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, q] using
        Fintype.card_le_of_injective e he
  /- @proof-region region.target-node.session.f2f22b9f323bf753 end -/

end

end Statlib.Imported
