import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_116757916_09e7285c_437b9f8b
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_1582316309_8de858a7_28363092
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_2188029798_53678145_551200dc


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
theorem exact_interval_interpolant_122111f8 : ∀ (s : ℝ) (hs : (3 : ℝ) / 2 < s),
    ∃ Gs : ℝ, 1 ≤ Gs ∧
      ∀ (J : ℕ), 1 ≤ J →
        ∀ (f : UnitCube 1 → ℝ), f ∈ HolderClass 1 s 1 →
          let K : ℕ := 2 ^ J
          let L : ℕ := 2 * K - 2
          ∃ N : ReLUNet 1 L,
            (∀ k : Fin (L + 2), N.p k.val ≤ 10) ∧
            N.ssnp ≤ Gs ∧
            ∀ x : UnitCube 1,
              N.eval (fun j => (x j : ℝ)) = zerothInterpolant K f x := by
  /- @proof-region region.target-node.session.5f94f83d156e2ea1 begin -/
  intro s hs
  let θ : ℝ := min s 2
  let η : ℝ := (θ - 3 / 2) / 2
  have hθ : (3 : ℝ) / 2 < θ := lt_min hs (by norm_num)
  have hη : 0 < η := by dsimp [η]; linarith
  let C (x : Set.Icc (0 : ℝ) 1) : UnitCube 1 := fun _ => x
  have hC (x : UnitCube 1) : C (x 0) = x := by
    funext i
    fin_cases i
    rfl
  let I (j : ℕ) (f : UnitCube 1 → ℝ) (x : Set.Icc (0 : ℝ) 1) :=
    zerothInterpolant (2 ^ j) f (C x)
  let h (j : ℕ) : ℝ := 1 / ((2 ^ j : ℕ) : ℝ)
  let δ (j : ℕ) : ℝ := Real.rpow (h j) η
  have hh (j : ℕ) : 0 < h j := by dsimp [h]; positivity
  have hδ (j : ℕ) : 0 < δ j := Real.rpow_pos_of_pos (hh j) _
  let A (K : ℕ) (i : Fin (K + 1)) : Set.Icc (0 : ℝ) 1 :=
    gridVertex (d := 1) (fun _ => i) 0
  have hA (K : ℕ) (i : Fin (K + 1)) : (A K i : ℝ) = (i.val : ℝ) / (K : ℝ) := rfl
  let left (K : ℕ) (k : Fin K) : Fin (K + 1) := ⟨k.val, by omega⟩
  let right (K : ℕ) (k : Fin K) : Fin (K + 1) := ⟨k.val + 1, by omega⟩
  let mid (K : ℕ) (k : Fin K) : Fin (2 * K + 1) := ⟨2 * k.val + 1, by omega⟩
  let D (K : ℕ) (f : UnitCube 1 → ℝ) (k : Fin K) :=
    f (C (A (2 * K) (mid K k))) - (f (C (A K (left K k))) + f (C (A K (right K k)))) / 2
  have hpoints (K : ℕ) (hK : 0 < K) (k : Fin K) :
      (A K (left K k) : ℝ) ≤ (A (2 * K) (mid K k) : ℝ) ∧
      (A (2 * K) (mid K k) : ℝ) ≤ (A K (right K k) : ℝ) ∧
      2 * (A (2 * K) (mid K k) : ℝ) = (A K (left K k) : ℝ) + (A K (right K k) : ℝ) ∧
      (A K (right K k) : ℝ) - (A K (left K k) : ℝ) = 1 / (K : ℝ) := by
    have hp : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    simp only [hA, left, right, mid, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    have hm : ((2 : ℝ) * k.val + 1) / (2 * K) = ((k.val : ℝ) + 1 / 2) / K := by
      field_simp
      <;> ring
    rw [hm]
    refine ⟨(div_le_div_iff_of_pos_right hp).2 (by linarith),
      (div_le_div_iff_of_pos_right hp).2 (by linarith), ?_, ?_⟩ <;> ring
  have hD (f : UnitCube 1 → ℝ) (hf : f ∈ HolderClass 1 s 1) (j : ℕ) (k : Fin (2 ^ j)) :
      |D (2 ^ j) f k| ≤ Real.rpow (h j) θ := by
    obtain ⟨ha, hz, hm, hw⟩ := hpoints (2 ^ j) (by positivity) k
    have hd := holder_interval_midpoint_defect_09e7285c s hs f hf _ _ _ ha hz hm
    change |D (2 ^ j) f k| ≤ Real.rpow _ θ at hd
    rw [hw] at hd
    exact hd
  have hfbd (f : UnitCube 1 → ℝ) (hf : f ∈ HolderClass 1 s 1) (x : UnitCube 1) : |f x| ≤ 1 := by
    have H := hf.1 (fun _ => 0) (by simp)
    exact H.2 x
  have hsum (K : ℕ) (f : UnitCube 1 → ℝ) (x : Set.Icc (0 : ℝ) 1) :
      zerothInterpolant K f (C x) =
        ∑ i : Fin (K + 1), max 0 (1 - |(K : ℝ) * (x : ℝ) - (i.val : ℝ)|) * f (C (A K i)) := by
    let e : (Fin 1 → Fin (K + 1)) ≃ Fin (K + 1) :=
      ⟨fun t => t 0, fun i _ => i, fun t => by funext j; fin_cases j; rfl, fun _ => rfl⟩
    unfold zerothInterpolant
    apply Fintype.sum_equiv e
    intro t
    have hv : gridVertex t = C (A K (t 0)) := by
      funext i
      fin_cases i
      rfl
    rw [hv]
    simp [tensorHat, e, C, Fin.prod_univ_one]
  have hcell (K : ℕ) (hK : 0 < K) (x : Set.Icc (0 : ℝ) 1) :
      ∃ k : Fin K, (k.val : ℝ) ≤ (K : ℝ) * (x : ℝ) ∧
        (K : ℝ) * (x : ℝ) ≤ (k.val : ℝ) + 1 := by
    let y : ℝ := (K : ℝ) * (x : ℝ)
    have hy : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) x.2.1
    have hz : y ≤ (K : ℝ) := by dsimp [y]; nlinarith [x.2.2, Nat.cast_nonneg (α := ℝ) K]
    rcases hz.lt_or_eq with hlt | heq
    · exact ⟨⟨⌊y⌋₊, (Nat.floor_lt hy).2 hlt⟩, Nat.floor_le hy, (Nat.lt_floor_add_one y).le⟩
    · have he : K - 1 + 1 = K := by omega
      have he' : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast he
      exact ⟨⟨K - 1, by omega⟩, (by change ((K - 1 : ℕ) : ℝ) ≤ y; linarith),
        (by change y ≤ ((K - 1 : ℕ) : ℝ) + 1; linarith)⟩
  have hlocal (K : ℕ) (f : UnitCube 1 → ℝ) (x : Set.Icc (0 : ℝ) 1) (k : Fin K)
      (ha : (k.val : ℝ) ≤ (K : ℝ) * (x : ℝ)) (hz : (K : ℝ) * (x : ℝ) ≤ (k.val : ℝ) + 1) :
      zerothInterpolant K f (C x) =
        (1 - ((K : ℝ) * (x : ℝ) - k.val)) * f (C (A K (left K k))) +
          ((K : ℝ) * (x : ℝ) - k.val) * f (C (A K (right K k))) := by
    rw [hsum]
    let l := left K k
    let r := right K k
    let y : ℝ := (K : ℝ) * (x : ℝ)
    let w (i : Fin (K + 1)) := max 0 (1 - |y - (i.val : ℝ)|) * f (C (A K i))
    change ∑ i, w i = _
    have hlr : l ≠ r := by intro he; have := congrArg Fin.val he; dsimp [l, r, left, right] at this; omega
    have hlmem : l ∈ (Finset.univ : Finset (Fin (K + 1))).erase r := by simp [hlr]
    rw [← Finset.sum_erase_add Finset.univ w (Finset.mem_univ r)]
    rw [Finset.sum_eq_single l]
    · have hl : w l = (1 - (y - k.val)) * f (C (A K l)) := by
        dsimp [w, l, left]
        rw [abs_of_nonneg (sub_nonneg.mpr ha), max_eq_right (by linarith)]
      have hr : w r = (y - k.val) * f (C (A K r)) := by
        dsimp [w, r, right]
        push_cast
        rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
      rw [hl, hr]
    · intro i hi hne
      have hir : i ≠ r := (Finset.mem_erase.mp hi).1
      have hv₀ : i.val ≠ k.val := fun he => hne (Fin.ext he)
      have hv₁ : i.val ≠ k.val + 1 := fun he => hir (Fin.ext he)
      have hab : 1 ≤ |y - (i.val : ℝ)| := by
        by_cases hb : i.val < k.val
        · have hb' : (i.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast (show i.val + 1 ≤ k.val by omega)
          exact le_abs_self _ |>.trans' (by linarith)
        · have hb' : (k.val : ℝ) + 2 ≤ (i.val : ℝ) := by exact_mod_cast (show k.val + 2 ≤ i.val by omega)
          exact neg_le_abs _ |>.trans' (by linarith)
      simp [w, max_eq_left (sub_nonpos.mpr hab)]
    · exact fun hx => (hx hlmem).elim
  have hIbd (j : ℕ) (f : UnitCube 1 → ℝ) (hf : f ∈ HolderClass 1 s 1)
      (x : Set.Icc (0 : ℝ) 1) : |I j f x| ≤ 1 := by
    obtain ⟨k, hl, hr⟩ := hcell (2 ^ j) (by positivity) x
    dsimp [I]
    rw [hlocal _ _ _ k hl hr]
    let t : ℝ := ((2 ^ j : ℕ) : ℝ) * (x : ℝ) - k.val
    have ht : 0 ≤ t := sub_nonneg.mpr hl
    have ht' : 0 ≤ 1 - t := by dsimp [t]; linarith
    change |(1 - t) * _ + t * _| ≤ _
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ht', abs_of_nonneg ht]
    calc
      _ ≤ (1 - t) * 1 + t * 1 := add_le_add (mul_le_mul_of_nonneg_left (hfbd f hf _) ht')
        (mul_le_mul_of_nonneg_left (hfbd f hf _) ht)
      _ = 1 := by ring
  have hI0 (f : UnitCube 1 → ℝ) (x : Set.Icc (0 : ℝ) 1) :
      I 0 f x = f (C (A 1 0)) + (f (C (A 1 1)) - f (C (A 1 0))) * (x : ℝ) := by
    change zerothInterpolant 1 f (C x) = _
    rw [hlocal 1 f x 0 (by simpa using x.2.1) (by simpa using x.2.2)]
    dsimp [left, right]
    simp only [Fin.val_zero, Nat.cast_one, Nat.cast_zero, one_mul, sub_zero]
    ring
  let V (K : ℕ) (k : Fin K) (x : ℝ) : ℝ :=
    max 0 ((1 / (K : ℝ)) / 2 - |x - ((k.val : ℝ) + 1 / 2) * (1 / (K : ℝ))|)
  have hV (K : ℕ) (hK : 0 < K) (k : Fin K) (x : ℝ) :
      V K k x = (1 / (K : ℝ)) * max 0 (1 / 2 - |(K : ℝ) * x - (k.val : ℝ) - 1 / 2|) := by
    have hp : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have he : x - ((k.val : ℝ) + 1 / 2) * (1 / (K : ℝ)) =
        (1 / (K : ℝ)) * ((K : ℝ) * x - k.val - 1 / 2) := by field_simp; ring
    dsimp [V]
    rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / (K : ℝ)))]
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ (1 / (K : ℝ))), mul_zero, mul_sub]
    ring_nf
  have hrefine (K : ℕ) (hK : 0 < K) (f : UnitCube 1 → ℝ) (x : Set.Icc (0 : ℝ) 1) :
      zerothInterpolant (2 * K) f (C x) = zerothInterpolant K f (C x) +
        ∑ k : Fin K, (2 * D K f k / (1 / (K : ℝ))) * V K k (x : ℝ) := by
    obtain ⟨k, hk, hk'⟩ := hcell K hK x
    have hp : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    let y : ℝ := (K : ℝ) * (x : ℝ)
    let t : ℝ := y - k.val
    have ht : 0 ≤ t := sub_nonneg.mpr hk
    have ht' : t ≤ 1 := by dsimp [t, y]; linarith
    rw [Finset.sum_eq_single k]
    · let k₀ : Fin (2 * K) := ⟨2 * k.val, by omega⟩
      let k₁ : Fin (2 * K) := ⟨2 * k.val + 1, by omega⟩
      have ha : A (2 * K) (left (2 * K) k₀) = A K (left K k) := by
        apply Subtype.ext
        simp only [hA, k₀, left, Nat.cast_mul, Nat.cast_ofNat]
        field_simp
      have hz : A (2 * K) (right (2 * K) k₁) = A K (right K k) := by
        apply Subtype.ext
        simp only [hA, k₁, right, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        field_simp
        <;> ring
      have hm₀ : right (2 * K) k₀ = mid K k := rfl
      have hm₁ : left (2 * K) k₁ = mid K k := rfl
      have h₀ : ((2 * K : ℕ) : ℝ) * (x : ℝ) - (k₀.val : ℝ) = 2 * t := by
        dsimp [k₀, t, y]; push_cast; ring
      have h₁ : ((2 * K : ℕ) : ℝ) * (x : ℝ) - (k₁.val : ℝ) = 2 * t - 1 := by
        dsimp [k₁, t, y]; push_cast; ring
      rw [hlocal K f x k hk hk', hV K hK]
      change _ = (1 - t) * _ + t * _ +
        (2 * D K f k / (1 / (K : ℝ))) * ((1 / (K : ℝ)) * max 0 (1 / 2 - |t - 1 / 2|))
      have hcancel (u v : ℝ) : 2 * u / (1 / (K : ℝ)) * ((1 / (K : ℝ)) * v) = 2 * u * v := by
        field_simp
      rw [hcancel]
      rcases le_total t (1 / 2) with hle | hge
      · have hl : (k₀.val : ℝ) ≤ ((2 * K : ℕ) : ℝ) * (x : ℝ) := by linarith
        have hr : ((2 * K : ℕ) : ℝ) * (x : ℝ) ≤ (k₀.val : ℝ) + 1 := by linarith
        rw [hlocal _ _ _ k₀ hl hr, h₀, ha, hm₀, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        dsimp [D]
        ring
      · have hl : (k₁.val : ℝ) ≤ ((2 * K : ℕ) : ℝ) * (x : ℝ) := by linarith
        have hr : ((2 * K : ℕ) : ℝ) * (x : ℝ) ≤ (k₁.val : ℝ) + 1 := by linarith
        rw [hlocal _ _ _ k₁ hl hr, h₁, hz, hm₁, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
        dsimp [D]
        ring
    · intro i _ hik
      have hn : i.val ≠ k.val := fun he => hik (Fin.ext he)
      have hab : 1 / 2 ≤ |y - (i.val : ℝ) - 1 / 2| := by
        by_cases hb : i.val < k.val
        · have hb' : (i.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast (show i.val + 1 ≤ k.val by omega)
          exact (le_abs_self _).trans' (by change (k.val : ℝ) ≤ y at hk; linarith)
        · have hb' : (k.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (show k.val + 1 ≤ i.val by omega)
          exact (neg_le_abs _).trans' (by change y ≤ (k.val : ℝ) + 1 at hk'; linarith)
      rw [hV K hK, max_eq_left (sub_nonpos.mpr hab), mul_zero, mul_zero]
    · simp
  let b (j : ℕ) (f : UnitCube 1 → ℝ) (k : Fin (2 ^ j)) : ℝ :=
    2 * D (2 ^ j) f k / (h j * δ j)
  have hbp (j : ℕ) (f : UnitCube 1 → ℝ) (hf : f ∈ HolderClass 1 s 1) (k : Fin (2 ^ j)) :
      (b j f k) ^ 2 ≤ 4 * (δ j) ^ 2 * h j := by
    have hden : 0 < h j * δ j := mul_pos (hh j) (hδ j)
    have hbound : |b j f k| ≤ 2 * Real.rpow (h j) (1 / 2 + η) := by
      dsimp [b]
      rw [abs_div, abs_of_pos hden, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), div_le_iff₀ hden]
      have he : (h j) ^ ((1 / 2 : ℝ) + η) * (h j * δ j) = (h j) ^ θ := by
        calc
          _ = (h j) ^ ((1 / 2 : ℝ) + η) * ((h j) ^ (1 : ℝ) * (h j) ^ η) := by rw [Real.rpow_one]; rfl
          _ = _ := by
            rw [← Real.rpow_add (hh j), ← Real.rpow_add (hh j)]
            congr 1
            dsimp [η]
            ring
      calc
        _ ≤ 2 * Real.rpow (h j) θ := by linarith [hD f hf j k]
        _ = _ := by rw [mul_assoc, he]; rfl
    have hsq : (2 * Real.rpow (h j) (1 / 2 + η)) ^ 2 = 4 * (δ j) ^ 2 * h j := by
      rw [mul_pow]
      change (2 : ℝ) ^ 2 * ((h j) ^ ((1 / 2 : ℝ) + η)) ^ (2 : ℕ) =
        4 * ((h j) ^ η) ^ (2 : ℕ) * h j
      simp only [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul (hh j).le]
      rw [show ((1 / 2 : ℝ) + η) * 2 = η * 2 + 1 by ring,
        Real.rpow_add (hh j), Real.rpow_one]
      ring_nf
    calc
      (b j f k) ^ 2 = |b j f k| ^ 2 := by rw [sq_abs]
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hbound 2
      _ = _ := hsq
  have hupdate (j : ℕ) (f : UnitCube 1 → ℝ) (x : Set.Icc (0 : ℝ) 1) :
      I (j + 1) f x = I j f x + δ j *
        ((∑ k : Fin (2 ^ j), max 0 (b j f k) * V (2 ^ j) k (x : ℝ)) -
         (∑ k : Fin (2 ^ j), max 0 (-b j f k) * V (2 ^ j) k (x : ℝ))) := by
    have he : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, Nat.mul_comm]
    simp only [I, he]
    rw [hrefine _ (by positivity), ← Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hb (u : ℝ) : max 0 u - max 0 (-u) = u := by
      rcases le_total 0 u with hu | hu
      · rw [max_eq_right hu, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hu, max_eq_right (by linarith)]; ring
    rw [← sub_mul, hb]
    change (2 * D (2 ^ j) f k / h j) * V (2 ^ j) k (x : ℝ) = _
    dsimp [b]
    field_simp [(hh j).ne', (hδ j).ne']
    <;> ring
  let r : ℝ := Real.rpow (1 / 2) (2 * η)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hδpow (j : ℕ) : (δ j) ^ 2 = r ^ j := by
    change ((h j) ^ η) ^ (2 : ℕ) = _
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hh j).le]
    have hj : h j = (1 / 2 : ℝ) ^ j := by simp [h, one_div, inv_pow, Nat.cast_pow]
    rw [hj, ← Real.rpow_natCast _ j, ← Real.rpow_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    dsimp [r]
    rw [← Real.rpow_natCast _ j, ← Real.rpow_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    congr 1
    push_cast
    ring
  let B : ℝ := ∑' j : ℕ, r ^ j
  have hB (j : ℕ) : ∑ i ∈ Finset.range j, (δ i) ^ 2 ≤ B := by
    simp only [hδpow, B]
    exact (summable_geometric_of_lt_one hr hr').sum_le_tsum _ (fun _ _ => by positivity)
  have hsqrt (u t : ℝ) (ht : 0 ≤ t) (hu : u ≤ 2 * t) :
      Real.sqrt (1 + u) ≤ Real.exp t := by
    apply (Real.sqrt_le_left (Real.exp_pos t).le).2
    rw [← Real.exp_nat_mul]
    push_cast
    linarith [Real.add_one_le_exp (2 * t)]
  have hnn {d q n : ℕ} (R : VectorReLUNet d q n) (k : Fin (n + 1)) : 0 ≤ R.layerSSNP k := by
    apply Real.sSup_nonneg
    rintro a ⟨I', J', _, _, rfl⟩
    unfold VectorReLUNet.submatrixNorm
    split <;> positivity
  have hscan (j : ℕ) (f : UnitCube 1 → ℝ) (hf : f ∈ HolderClass 1 s 1) :
      ∃ R : VectorReLUNet 2 4 (2 * 2 ^ j), R.width ≤ 10 ∧
        R.ssnp ≤ Real.exp (4 * (δ j) ^ 2) ∧
        ∀ (S x : ℝ), 0 ≤ S → x ∈ Set.Icc (0 : ℝ) 1 →
          R.eval ![S, x] = ![S,
            ∑ k : Fin (2 ^ j), max 0 (b j f k) * V (2 ^ j) k x,
            ∑ k : Fin (2 ^ j), max 0 (-b j f k) * V (2 ^ j) k x, x] := by
    obtain ⟨R, hw, ⟨hl, hout⟩, he⟩ := (signed_tent_scan_53678145 (2 ^ j) (by positivity) (b j f)).1
    refine ⟨R, hw, ?_, he⟩
    let t : ℝ := 2 * (δ j) ^ 2 * h j
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hle (i : Fin (2 * 2 ^ j)) : R.layerSSNP i.castSucc ≤ Real.exp t := by
      let k : Fin (2 ^ j) := ⟨i.val / 2, by have hi := i.isLt; omega⟩
      rcases Nat.mod_lt i.val (by decide : 0 < 2) with hd
      have heq := Nat.mod_add_div i.val 2
      by_cases hh' : i.val % 2 = 0
      · have hi : i.castSucc = ⟨2 * k.val, by have := k.isLt; omega⟩ := by
          apply Fin.ext; dsimp [k]; omega
        rw [hi]
        exact (hl k).1.trans (hsqrt _ _ ht (by dsimp [t]; linarith [hbp j f hf k]))
      · have hi : i.castSucc = ⟨2 * k.val + 1, by have := k.isLt; omega⟩ := by
          apply Fin.ext; dsimp [k]; omega
        rw [hi]
        exact (hl k).2.trans (Real.one_le_exp ht)
    unfold VectorReLUNet.ssnp
    rw [Fin.prod_univ_castSucc]
    calc
      _ ≤ (∏ _ : Fin (2 * 2 ^ j), Real.exp t) * 1 :=
        mul_le_mul (Finset.prod_le_prod (fun i _ => hnn R i.castSucc) (fun i _ => hle i))
          hout (hnn R _) (by positivity)
      _ = _ := by
        rw [mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1
        dsimp [t, h]
        push_cast
        have hp : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        field_simp
        <;> ring
  have hAffine (d q : ℕ) (hd : 0 < d) (hq : 0 < q)
      (M : Matrix (Fin q) (Fin d) ℝ) (c : Fin q → ℝ) (T : ℝ) (hT : 0 ≤ T)
      (hop : ∀ z : Fin d → ℝ, (∑ i, (M.mulVec z i) ^ 2) ≤ T ^ 2 * ∑ j, (z j) ^ 2) :
      ∃ R : VectorReLUNet d q 0, R.width ≤ max d q ∧ R.ssnp ≤ T ∧
        ∀ z, R.eval z = fun i => M.mulVec z i + c i := by
    let p := fun n : ℕ => if n = 0 then d else q
    have hpin (k : Fin (0 + 1)) : p k.val = d := by rw [Fin.eq_zero k]; rfl
    have hpout (k : Fin (0 + 1)) : p (k.val + 1) = q := by rw [Fin.eq_zero k]; rfl
    let R : VectorReLUNet d q 0 :=
      { p := p
        inputWidth := rfl
        outputWidth := rfl
        positiveWidth := by intro k; dsimp [p]; split <;> assumption
        weight := fun k i j => M (Fin.cast (hpout k) i) (Fin.cast (hpin k) j)
        bias := fun k i => c (Fin.cast (hpout k) i) }
    refine ⟨R, ?_, ?_, ?_⟩
    · apply Finset.sup_le
      intro k _
      change p k.val ≤ max d q
      dsimp [p]
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    · have hfull : R.layerSSNP 0 ≤ T := by
        unfold VectorReLUNet.layerSSNP
        apply csSup_le
        · refine ⟨R.submatrixNorm 0 Finset.univ Finset.univ, Finset.univ, Finset.univ, ?_, ?_, rfl⟩ <;> rfl
        · rintro a ⟨U, W, hU, hW, rfl⟩
          change U = Finset.univ at hU
          change W = Finset.univ at hW
          subst U
          subst W
          unfold VectorReLUNet.submatrixNorm
          split
          · exact hT
          · rw [show R.weight (0 : Fin (0 + 1)) = M from rfl]
            apply ContinuousLinearMap.opNorm_le_bound _ hT
            intro v
            letI (n : ℕ) : Fintype {i : Fin n // i ∈ (Finset.univ : Finset (Fin n))} :=
              Finset.fintypeCoeSort Finset.univ
            let e (n : ℕ) : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n))} ≃ Fin n :=
              ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
            let z : Fin d → ℝ := fun j => v.ofLp ((e d).symm j)
            have hcol (i : {i : Fin q // i ∈ (Finset.univ : Finset (Fin q))}) :
                ((M.submatrix Subtype.val Subtype.val).mulVec v.ofLp) i = M.mulVec z i.val := by
              unfold Matrix.mulVec
              apply Fintype.sum_equiv (e d)
              intro j
              rfl
            have hrow : ∑ i : {i : Fin q // i ∈ (Finset.univ : Finset (Fin q))},
                ((M.submatrix Subtype.val Subtype.val).mulVec v.ofLp i) ^ 2 = ∑ i, (M.mulVec z i) ^ 2 := by
              apply Fintype.sum_equiv (e q)
              intro i
              rw [hcol]
              rfl
            have hin : ∑ j, (v.ofLp j) ^ 2 = ∑ j, (z j) ^ 2 := by
              apply Fintype.sum_equiv (e d)
              intro j
              rfl
            apply (mul_self_le_mul_self_iff (norm_nonneg _) (mul_nonneg hT (norm_nonneg v))).2
            simp only [← pow_two, mul_pow, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
            change (∑ i, (((Matrix.toEuclideanLin (M.submatrix Subtype.val Subtype.val)) v).ofLp i) ^ 2) ≤ _
            rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
            calc
              _ = ∑ i, (M.mulVec z i) ^ 2 := hrow
              _ ≤ T ^ 2 * ∑ j, (z j) ^ 2 := hop z
              _ = _ := congrArg (fun y : ℝ => T ^ 2 * y) hin.symm
      simpa [VectorReLUNet.ssnp] using hfull
    · intro z
      funext i
      rfl
  have hinit (f : UnitCube 1 → ℝ) (hf : f ∈ HolderClass 1 s 1) :
      ∃ R : VectorReLUNet 1 2 0, R.width ≤ 10 ∧ R.ssnp ≤ 3 ∧
        ∀ x : Set.Icc (0 : ℝ) 1, R.eval ![(x : ℝ)] = ![I 0 f x + 1, (x : ℝ)] := by
    let a := f (C (A 1 0))
    let β := f (C (A 1 1)) - a
    let M : Matrix (Fin 2) (Fin 1) ℝ := ![![β], ![1]]
    have hM (z : Fin 1 → ℝ) : M.mulVec z = ![β * z 0, z 0] := by
      funext i
      fin_cases i <;> simp [M, Matrix.mulVec, dotProduct]
    have hβ : β ^ 2 ≤ 4 := by
      obtain ⟨hl, hu⟩ := abs_le.mp (hfbd f hf (C (A 1 0)))
      obtain ⟨hl', hu'⟩ := abs_le.mp (hfbd f hf (C (A 1 1)))
      have hh' : |β| ≤ 2 := abs_le.mpr ⟨by dsimp [β, a]; linarith, by dsimp [β, a]; linarith⟩
      norm_num [sq_abs] at ⊢
      have hb := pow_le_pow_left₀ (abs_nonneg β) hh' 2
      norm_num [sq_abs] at hb
      exact hb
    obtain ⟨R, hw, hn, he⟩ := hAffine 1 2 (by decide) (by decide) M ![a + 1, 0] 3 (by norm_num) (by
      intro z
      rw [hM]
      simp [Fin.sum_univ_succ]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hβ) (sq_nonneg (z 0)), sq_nonneg (z 0)])
    refine ⟨R, hw.trans (by decide), hn, ?_⟩
    intro x
    rw [he, hM, hI0]
    funext i
    fin_cases i <;> simp [β, a] <;> ring
  have htrans (u : ℝ) :
      ∃ R : VectorReLUNet 4 2 0, R.width ≤ 10 ∧ R.ssnp ≤ Real.exp (u ^ 2) ∧
        ∀ S P Q x : ℝ, R.eval ![S, P, Q, x] = ![S + u * (P - Q), x] := by
    let M : Matrix (Fin 2) (Fin 4) ℝ := ![![1, u, -u, 0], ![0, 0, 0, 1]]
    have hM (z : Fin 4 → ℝ) : M.mulVec z = ![z 0 + u * (z 1 - z 2), z 3] := by
      funext i
      fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
    obtain ⟨R, hw, hn, he⟩ := hAffine 4 2 (by decide) (by decide) M 0 (Real.sqrt (1 + 2 * u ^ 2))
      (Real.sqrt_nonneg _) (by
        intro z
        rw [hM, Real.sq_sqrt (by positivity)]
        simp [Fin.sum_univ_succ]
        change (z 0 + u * (z 1 - z 2)) ^ 2 + (z 3) ^ 2 ≤
          (1 + 2 * u ^ 2) * ((z 0) ^ 2 + ((z 1) ^ 2 + ((z 2) ^ 2 + (z 3) ^ 2)))
        nlinarith only [sq_nonneg (u * z 0 - z 1), sq_nonneg (u * z 0 + z 2),
          sq_nonneg (u * (z 1 + z 2)), sq_nonneg (u * z 3)])
    refine ⟨R, hw.trans (by decide), hn.trans (hsqrt _ _ (sq_nonneg u) le_rfl), ?_⟩
    intro S P Q x
    rw [he, hM]
    funext i
    fin_cases i <;> simp
  have hread : ∃ R : VectorReLUNet 2 1 0, R.width ≤ 10 ∧ R.ssnp ≤ 1 ∧
      ∀ S x : ℝ, R.eval ![S, x] 0 = S - 1 := by
    let M : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 0]]
    have hM (z : Fin 2 → ℝ) : M.mulVec z 0 = z 0 := by
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    obtain ⟨R, hw, hn, he⟩ := hAffine 2 1 (by decide) (by decide) M ![-1] 1 (by norm_num) (by
      intro z
      simp [Fin.sum_univ_succ, hM, sq_nonneg])
    refine ⟨R, hw.trans (by decide), hn, ?_⟩
    intro S x
    rw [he]
    change M.mulVec ![S, x] 0 + (-1) = S - 1
    rw [hM]
    simp
    ring
  have hcomp {d m q n₁ n₂ : ℕ} (U : VectorReLUNet d m n₁) (W : VectorReLUNet m q n₂)
      {a c : ℝ} (ha : U.ssnp ≤ a) (hc : W.ssnp ≤ c) (hc' : 0 ≤ c)
      (hu : U.width ≤ 10) (hw : W.width ≤ 10) :
      ∃ R : VectorReLUNet d q (n₁ + n₂), R.width ≤ 10 ∧ R.ssnp ≤ c * a ∧
        R.eval = W.eval ∘ U.eval := by
    obtain ⟨R, he, hwidth, hnorm⟩ := split_representation_operations_8de858a7.1 d m q n₁ n₂ U W
    exact ⟨R, hwidth.trans (max_le hu hw), hnorm.trans (mul_le_mul hc ha
      (Finset.prod_nonneg (fun k _ => hnn U k)) hc'), he⟩
  have hB₀ : 0 ≤ B := by simpa using hB 0
  refine ⟨3 * Real.exp (5 * B), ?_, ?_⟩
  · have he := Real.one_le_exp (show 0 ≤ 5 * B by positivity)
    linarith
  intro J _ f hf
  dsimp only
  let n (j : ℕ) := 2 * 2 ^ j - 2
  let E (j : ℕ) := ∑ i ∈ Finset.range j, (δ i) ^ 2
  have hdepth (j : ℕ) : n j + 2 * 2 ^ j = n (j + 1) := by
    have hp : 0 < 2 ^ j := by positivity
    dsimp [n]
    rw [pow_succ]
    omega
  have hlevels (j : ℕ) :
      ∃ R : VectorReLUNet 1 2 (n j), R.width ≤ 10 ∧ R.ssnp ≤ 3 * Real.exp (5 * E j) ∧
        ∀ x : Set.Icc (0 : ℝ) 1, R.eval ![(x : ℝ)] = ![I j f x + 1, (x : ℝ)] := by
    induction j with
    | zero => simpa [n, E] using hinit f hf
    | succ j ih =>
      obtain ⟨U, hwU, hnU, heU⟩ := ih
      obtain ⟨W, hwW, hnW, heW⟩ := hscan j f hf
      obtain ⟨T, hwT, hnT, heT⟩ := htrans (δ j)
      obtain ⟨Z, hwZ, hnZ, heZ⟩ := hcomp U W hnU hnW (by positivity) hwU hwW
      obtain ⟨R, hwR, hnR, heR⟩ := hcomp Z T hnZ hnT (by positivity) hwZ hwT
      rw [← hdepth j]
      refine ⟨R, hwR, hnR.trans_eq ?_, ?_⟩
      · simp only [E, Finset.sum_range_succ]
        rw [show 5 * ((∑ i ∈ Finset.range j, δ i ^ 2) + δ j ^ 2) =
          δ j ^ 2 + (4 * δ j ^ 2 + 5 * E j) by dsimp [E]; ring, Real.exp_add, Real.exp_add]
        ring
      · intro x
        have hS : 0 ≤ I j f x + 1 := by linarith [(abs_le.mp (hIbd j f hf x)).1]
        rw [heR, Function.comp_apply, heZ, Function.comp_apply, heU, heW _ _ hS x.2, heT]
        rw [hupdate]
        congr 1
        ring
  obtain ⟨U, hwU, hnU, heU⟩ := hlevels J
  obtain ⟨T, hwT, hnT, heT⟩ := hread
  obtain ⟨P, hwP, hnP, heP⟩ := hcomp U T hnU hnT (by norm_num) hwU hwT
  let N : ReLUNet 1 (n J) :=
    { p := P.p
      inputWidth := P.inputWidth
      outputWidth := P.outputWidth
      positiveWidth := P.positiveWidth
      weight := P.weight
      bias := P.bias }
  have hadm (k : ℕ) (S : Finset (Fin (N.p k))) : N.admissible k S = P.admissible k S := by
    cases k <;> rfl
  have hssnp : N.ssnp = P.ssnp := by
    unfold ReLUNet.ssnp VectorReLUNet.ssnp
    apply Finset.prod_congr rfl
    intro k _
    unfold ReLUNet.layerSSNP VectorReLUNet.layerSSNP
    simp only [hadm]
    rfl
  have hhidden (x : Fin 1 → ℝ) (k : ℕ) (hk : k ≤ n J) :
      N.hiddenEval x k hk = P.hiddenEval x k hk := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [ReLUNet.hiddenEval, VectorReLUNet.hiddenEval, ih (by omega)]
      rfl
  have heval (z : Fin 1 → ℝ) : N.eval z = P.eval z 0 := by
    unfold ReLUNet.eval VectorReLUNet.eval
    rw [hhidden]
    rfl
  refine ⟨N, ?_, ?_, ?_⟩
  · intro k
    exact (Finset.le_sup (f := fun k : Fin (n J + 2) => P.p k.val) (Finset.mem_univ k)).trans hwP
  · rw [hssnp]
    exact hnP.trans (by rw [one_mul]; gcongr; exact hB J)
  · intro x
    have hx : (fun j => (x j : ℝ)) = ![((x 0 : Set.Icc (0 : ℝ) 1) : ℝ)] := by
      funext i
      fin_cases i
      rfl
    rw [hx, heval, heP, Function.comp_apply, heU, heT, add_sub_cancel_right]
    dsimp [I]
    rw [hC]
  /- @proof-region region.target-node.session.5f94f83d156e2ea1 end -/

end

end Statlib.Imported
