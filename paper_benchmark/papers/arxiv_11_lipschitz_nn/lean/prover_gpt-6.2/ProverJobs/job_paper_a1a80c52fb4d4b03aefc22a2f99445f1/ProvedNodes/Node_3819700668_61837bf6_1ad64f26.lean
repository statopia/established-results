import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_2341970834_d52db85e_6360cbfd
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_4165360448_11624db9_31b7cfe3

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
theorem dyadic_tensor_defect_data_61837bf6 : ∀ (d : ℕ) (hd : 2 ≤ d),
    ∃ Hd : ℝ, 1 ≤ Hd ∧
      ∀ (s : ℝ), (d : ℝ) / 2 + 1 < s →
        ∃ Hds : ℝ, 0 < Hds ∧
          ∀ (J : ℕ), 1 ≤ J → ∀ (f : UnitCube d → ℝ), f ∈ HolderClass d s 1 →
            let Detail := Sigma fun A : {A : Finset (Fin d) // A.Nonempty} =>
              Fin A.val.card → Fin J
            let r (lam : Detail) : ℕ := lam.1.val.card
            let active (lam : Detail) : Fin (r lam) ≃o ↥lam.1.val :=
              lam.1.val.orderIsoOfFin rfl
            let Inactive (lam : Detail) := {i : Fin d // i ∉ lam.1.val}
            let K (lam : Detail) (q : Fin (r lam)) : ℕ := 2 ^ (lam.2 q).val
            let h (lam : Detail) (q : Fin (r lam)) : ℝ := 1 / (K lam q : ℝ)
            let Q (lam : Detail) : ℕ := ∏ q : Fin (r lam), K lam q
            let Cell (lam : Detail) := (q : Fin (r lam)) → Fin (K lam q)
            let Boundary (lam : Detail) := Inactive lam → Fin 2
            let weight (j : Fin 3) : ℝ := if j = 1 then 1 else -(1 : ℝ) / 2
            
            let node (n : ℕ) (a : Fin n) (j : Fin 3) : Set.Icc (0 : ℝ) 1 :=
              ⟨((a.val : ℝ) + (j.val : ℝ) / 2) / (n : ℝ), by
                have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
                have ha : (a.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast a.isLt
                have hj : (j.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
                exact ⟨by positivity, (div_le_one₀ hn).2 (by linarith)⟩⟩
            let point (lam : Detail) (eps : Boundary lam) (a : Cell lam)
                (nu : Fin (r lam) → Fin 3) : UnitCube d := fun i =>
              if hi : i ∈ lam.1.val then
                let q := (active lam).symm ⟨i, hi⟩
                node (K lam q) (a q) (nu q)
              else
                ⟨((eps ⟨i, hi⟩).val : ℝ),
                  ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ (eps ⟨i, hi⟩).isLt⟩⟩
            let coeff (lam : Detail) (eps : Boundary lam) (a : Cell lam) : ℝ :=
              ∑ nu : Fin (r lam) → Fin 3,
                (∏ q : Fin (r lam), weight (nu q)) * f (point lam eps a nu)
            let dStar (lam : Detail) : ℝ :=
              ⨆ p : Boundary lam × Cell lam, |coeff lam p.1 p.2|
            let rho (j : Fin 2) (t : ℝ) : ℝ := if j = 0 then 1 - t else t
            let T (lam : Detail) (q : Fin (r lam)) (a : Fin (K lam q)) (t : ℝ) : ℝ :=
              (2 / h lam q) * max 0 (h lam q / 2 - |t - ((a.val : ℝ) + 1 / 2) * h lam q|)
            let U (lam : Detail) (x : UnitCube d) : ℝ :=
              ∑ eps : Boundary lam,
                (∏ i : Inactive lam, rho (eps i) (x i.val : ℝ)) *
                  (∑ a : Cell lam, coeff lam eps a *
                    (∏ q : Fin (r lam), T lam q (a q) (x (active lam q).val : ℝ)))
            let zeta : ℝ := (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ))
            let kappa : ℝ := zeta / 2
            let c (lam : Detail) : ℝ := ∏ q : Fin (r lam), Real.rpow (h lam q) kappa
            let E (lam : Detail) : ℝ := dStar lam / c lam
            let theta (lam : Detail) : ℝ :=
              ∏ q : Fin (r lam), Real.rpow (h lam q) (2 * (zeta - kappa))
            (∀ x : UnitCube d,
              zerothInterpolant (2 ^ J) f x = zerothInterpolant 1 f x + ∑ lam : Detail, U lam x) ∧
            (∀ (lam : Detail) (x : UnitCube d), |U lam x| ≤ dStar lam) ∧
            (∑ lam : Detail, (c lam + dStar lam)) ≤ Hds ∧
            (∀ lam : Detail,
              E lam ≤ Hd ∧
              (∀ q : Fin (r lam), (Q lam : ℝ) * E lam ^ (2 : ℕ) / (h lam q) ^ (2 : ℕ) ≤
                Hd * theta lam) ∧
              (2 ≤ r lam → ∀ q : Fin (r lam), 1 ≤ q.val →
                E lam / (Real.rpow (h lam q) (3 / 2 : ℝ) / 2) ≤ Hd)) := by
  /- @proof-region region.target-node.session.03e24e065f8933ca begin -/
  classical
  intro d hd
  have hHd : 1 ≤ (4 : ℝ) ^ d := by
    clear hd
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ]; linarith
  refine ⟨(4 : ℝ) ^ d, hHd, ?_⟩
  intro s hs
  let z : ℝ := (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ))
  let k : ℝ := z / 2
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdreal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs2 : 2 < s := by linarith
  have hzpos : 0 < z := by
    exact mul_pos (by norm_num) (lt_min (by norm_num) (div_pos (by linarith) hdpos))
  have hzle : z ≤ 1 / 4 := by
    dsimp [z]
    linarith [min_le_left (1 / 2 : ℝ) ((s - (d : ℝ) / 2 - 1) / d)]
  have hzm : (d : ℝ) * z ≤ (s - (d : ℝ) / 2 - 1) / 2 := by
    have hm := min_le_right (1 / 2 : ℝ) ((s - (d : ℝ) / 2 - 1) / d)
    have hm' := (le_div_iff₀ hdpos).1 hm
    dsimp [z]
    linarith only [hm']
  have hkpos : 0 < k := by dsimp [k]; positivity
  let b : ℝ := Real.rpow 2 (-k)
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hblt : b < 1 := by
    dsimp [b]
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  let M : ℝ := (1 - b)⁻¹
  have hM : 1 ≤ M := by
    change 1 ≤ (1 - b)⁻¹
    rw [← one_div]
    exact (le_div_iff₀ (by linarith : 0 < 1 - b)).2 (by linarith)
  refine ⟨(1 + (4 : ℝ)^d) * (2 : ℝ)^d * M^d, by positivity, ?_⟩
  intro J hJ f hf
  intro Detail r active Inactive K h Q Cell Boundary weight node point coeff dStar rho T U zeta kappa c E theta
  have hzeta : zeta = z := rfl
  have hkappa : kappa = k := rfl
  have hr : ∀ lam : Detail, 1 ≤ r lam ∧ r lam ≤ d := by
    intro lam
    constructor
    · change 0 < lam.1.val.card
      exact Finset.card_pos.mpr lam.1.property
    · change lam.1.val.card ≤ d
      simpa using Finset.card_le_univ lam.1.val
  have hK : ∀ (lam : Detail) (q : Fin (r lam)), 0 < K lam q := by
    intro lam q
    change 0 < 2 ^ (lam.2 q).val
    positivity
  have hh : ∀ (lam : Detail) (q : Fin (r lam)), 0 < h lam q ∧ h lam q ≤ 1 := by
    intro lam q
    have hp : (0 : ℝ) < (K lam q : ℝ) := by exact_mod_cast hK lam q
    have h1 : (1 : ℝ) ≤ (K lam q : ℝ) := by exact_mod_cast hK lam q
    change 0 < 1 / (K lam q : ℝ) ∧ 1 / (K lam q : ℝ) ≤ 1
    exact ⟨one_div_pos.mpr hp, (div_le_one₀ hp).2 h1⟩
  have hcell : ∀ lam : Detail, Nonempty (Cell lam) := by
    intro lam
    exact ⟨fun q => ⟨0, hK lam q⟩⟩
  have hcpos : ∀ lam : Detail, 0 < c lam := by
    intro lam
    exact Finset.prod_pos (fun q _ => Real.rpow_pos_of_pos (hh lam q).1 _)
  have hdecomp : ∀ x : UnitCube d,
      zerothInterpolant (2 ^ J) f x = zerothInterpolant 1 f x + ∑ lam : Detail, U lam x := by
    intro x
    have hw : ∀ j : Fin 3, (if j = 1 then (1 : ℝ) else -(1 / 2)) = weight j := by
      intro j
      dsimp [weight]
      split <;> norm_num
    have hex := dyadic_tensor_hat_decomposition_d52db85e d hd J hJ f x
    dsimp only at hex
    simpa only [hw, U, coeff, point, node, rho, T, h, K, active, r, Cell, Boundary, Inactive, Detail] using hex
  have hdStar_upper : ∀ (lam : Detail) (R : ℝ),
      (∀ eps a, |coeff lam eps a| ≤ R) → dStar lam ≤ R := by
    intro lam R hR
    letI : Nonempty (Cell lam) := hcell lam
    letI : Nonempty (Boundary lam) := ⟨fun _ => 0⟩
    exact ciSup_le (fun p : Boundary lam × Cell lam => hR p.1 p.2)
  have hdStar_coeff : ∀ (lam : Detail) (eps : Boundary lam) (a : Cell lam),
      |coeff lam eps a| ≤ dStar lam := by
    intro lam eps a
    exact Finite.le_ciSup (fun p : Boundary lam × Cell lam => |coeff lam p.1 p.2|) (eps, a)
  have hdStar_nonneg : ∀ lam : Detail, 0 ≤ dStar lam := by
    intro lam
    obtain ⟨a⟩ := hcell lam
    exact (abs_nonneg _).trans (hdStar_coeff lam (fun _ => 0) a)
  have hU : ∀ (lam : Detail) (x : UnitCube d), |U lam x| ≤ dStar lam := by
    intro lam x
    let t (q : Fin (r lam)) := (x (active lam q).val : ℝ)
    have ht : ∀ q a, 0 ≤ T lam q a (t q) ∧ T lam q a (t q) ≤ 1 := by
      intro q a
      have hp := (hh lam q).1
      change 0 ≤ (2 / h lam q) * max 0 _ ∧ (2 / h lam q) * max 0 _ ≤ 1
      constructor
      · positivity
      · have hm : max 0 (h lam q / 2 - |t q - ((a.val : ℝ) + 1 / 2) * h lam q|) ≤
            h lam q / 2 := max_le (by positivity) (by linarith [abs_nonneg (t q - ((a.val : ℝ) + 1 / 2) * h lam q)])
        calc
          _ ≤ (2 / h lam q) * (h lam q / 2) := mul_le_mul_of_nonneg_left hm (by positivity)
          _ = 1 := by field_simp
    have htloc : ∀ q a, T lam q a (t q) ≠ 0 →
        (a.val : ℝ) * h lam q < t q ∧ t q < ((a.val : ℝ) + 1) * h lam q := by
      intro q a ha
      have hp := (hh lam q).1
      have hm : 0 < h lam q / 2 - |t q - ((a.val : ℝ) + 1 / 2) * h lam q| := by
        by_contra! hn
        apply ha
        change (2 / h lam q) * max 0 _ = 0
        rw [max_eq_left hn, mul_zero]
      have hab := abs_lt.mp (show |t q - ((a.val : ℝ) + 1 / 2) * h lam q| < h lam q / 2 by linarith)
      constructor <;> linarith [hab.1, hab.2]
    let P (a : Cell lam) := ∏ q : Fin (r lam), T lam q (a q) (t q)
    have hP : ∀ a, 0 ≤ P a ∧ P a ≤ 1 := by
      intro a
      refine ⟨Finset.prod_nonneg (fun q _ => (ht q (a q)).1), ?_⟩
      calc
        P a ≤ ∏ _q : Fin (r lam), (1 : ℝ) :=
          Finset.prod_le_prod (fun q _ => (ht q (a q)).1) (fun q _ => (ht q (a q)).2)
        _ = 1 := by simp
    have hPuniq : ∀ a b, P a ≠ 0 → P b ≠ 0 → a = b := by
      intro a b ha hb
      funext q
      have hne : ∀ a : Cell lam, P a ≠ 0 → T lam q (a q) (t q) ≠ 0 := by
        intro a hna hzero
        apply hna
        exact Finset.prod_eq_zero (Finset.mem_univ q) hzero
      have hla := htloc q (a q) (hne a ha)
      have hlb := htloc q (b q) (hne b hb)
      apply Fin.ext
      by_contra hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hle : (a q).val + 1 ≤ (b q).val := by omega
        have hle' : ((a q).val : ℝ) + 1 ≤ ((b q).val : ℝ) := by exact_mod_cast hle
        have hm := mul_le_mul_of_nonneg_right hle' (hh lam q).1.le
        linarith [hla.2, hlb.1]
      · have hle : (b q).val + 1 ≤ (a q).val := by omega
        have hle' : ((b q).val : ℝ) + 1 ≤ ((a q).val : ℝ) := by exact_mod_cast hle
        have hm := mul_le_mul_of_nonneg_right hle' (hh lam q).1.le
        linarith [hlb.2, hla.1]
    have hinner : ∀ eps : Boundary lam, |∑ a : Cell lam, coeff lam eps a * P a| ≤ dStar lam := by
      intro eps
      by_cases hex : ∃ a, P a ≠ 0
      · obtain ⟨a, ha⟩ := hex
        rw [Finset.sum_eq_single a (fun b _ hba => by
          have hzero : P b = 0 := by by_contra hb; exact hba (hPuniq b a hb ha)
          simp [hzero]) (by simp)]
        rw [abs_mul, abs_of_nonneg (hP a).1]
        calc
          _ ≤ |coeff lam eps a| * 1 := mul_le_mul_of_nonneg_left (hP a).2 (abs_nonneg _)
          _ ≤ dStar lam := by simpa using hdStar_coeff lam eps a
      · have hall : ∀ a, P a = 0 := by simpa only [not_exists, not_not] using hex
        simpa only [hall, mul_zero, Finset.sum_const_zero, abs_zero] using hdStar_nonneg lam
    let W (eps : Boundary lam) := ∏ i : Inactive lam, rho (eps i) (x i.val : ℝ)
    have hW : ∀ eps, 0 ≤ W eps := by
      intro eps
      apply Finset.prod_nonneg
      intro i _
      change 0 ≤ if eps i = 0 then 1 - (x i.val : ℝ) else (x i.val : ℝ)
      split
      · exact sub_nonneg.mpr (x i.val).property.2
      · exact (x i.val).property.1
    have hWsum : ∑ eps : Boundary lam, W eps = 1 := by
      change ∑ eps : Inactive lam → Fin 2, ∏ i : Inactive lam, rho (eps i) (x i.val : ℝ) = 1
      have hhprod := Finset.prod_univ_sum (fun _ : Inactive lam => (Finset.univ : Finset (Fin 2)))
        (fun i j => rho j (x i.val : ℝ))
      rw [Fintype.piFinset_univ] at hhprod
      rw [← hhprod]
      have hp : ∀ i : Inactive lam, (∑ j : Fin 2, rho j (x i.val : ℝ)) = 1 := by
        intro i
        rw [Fin.sum_univ_two]
        dsimp [rho]
        ring
      simp only [hp, Finset.prod_const_one]
    change |∑ eps : Boundary lam, W eps * ∑ a : Cell lam, coeff lam eps a * P a| ≤ dStar lam
    calc
      _ ≤ ∑ eps : Boundary lam, |W eps * ∑ a : Cell lam, coeff lam eps a * P a| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ eps : Boundary lam, W eps * dStar lam := by
        apply Finset.sum_le_sum
        intro eps _
        rw [abs_mul, abs_of_nonneg (hW eps)]
        exact mul_le_mul_of_nonneg_left (hinner eps) (hW eps)
      _ = _ := by rw [← Finset.sum_mul, hWsum, one_mul]
  have hsum_c : (∑ lam : Detail, c lam) ≤ (2 : ℝ)^d * M^d := by
    have hgeo : (∑ j : Fin J, b ^ j.val) ≤ M := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => b ^ j), geom_sum_eq hblt.ne]
      have heq : (b ^ J - 1) / (b - 1) = (1 - b ^ J) / (1 - b) := by
        field_simp [ne_of_lt hblt, show 1 - b ≠ 0 by linarith, show b - 1 ≠ 0 by linarith]
        <;> ring
      rw [heq]
      change (1 - b ^ J) / (1 - b) ≤ (1 - b)⁻¹
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hbpos.le J]) (by linarith)
    have hcform : ∀ lam : Detail, c lam = ∏ q : Fin (r lam), b ^ (lam.2 q).val := by
      intro lam
      apply Finset.prod_congr rfl
      intro q _
      rw [hkappa]
      change Real.rpow (1 / ((2 ^ (lam.2 q).val : ℕ) : ℝ)) k = b ^ (lam.2 q).val
      push_cast
      let n : ℕ := (lam.2 q).val
      change Real.rpow (1 / (2 : ℝ)^n) k = b^n
      calc
        _ = Real.rpow ((2 : ℝ)^n) (-k) := by
          rw [one_div]
          have hnonneg : 0 ≤ (2 : ℝ)^n := by positivity
          exact (Real.inv_rpow hnonneg k).trans (Real.rpow_neg hnonneg k).symm
        _ = Real.rpow 2 ((n : ℝ) * (-k)) := (Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) n (-k)).symm
        _ = b^n := by
          rw [mul_comm]
          exact (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (-k) (n : ℝ)).trans (Real.rpow_natCast b n)
    let AType := {A : Finset (Fin d) // A.Nonempty}
    have hsub : ∀ A : AType, (∑ l : Fin A.val.card → Fin J, c ⟨A,l⟩) ≤ M ^ d := by
      intro A
      simp only [hcform]
      change (∑ l : Fin A.val.card → Fin J, ∏ q : Fin A.val.card, b ^ (l q).val) ≤ M ^ d
      have hhprod := Finset.prod_univ_sum (fun _ : Fin A.val.card => (Finset.univ : Finset (Fin J)))
        (fun _ j => b ^ j.val)
      rw [Fintype.piFinset_univ] at hhprod
      rw [← hhprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hnonneg : 0 ≤ ∑ j : Fin J, b ^ j.val := Finset.sum_nonneg (fun j _ => pow_nonneg hbpos.le _)
      have hcard : A.val.card ≤ d := by simpa using Finset.card_le_univ A.val
      calc
        _ ≤ M ^ A.val.card := pow_le_pow_left₀ hnonneg hgeo _
        _ ≤ M ^ d := pow_le_pow_right₀ hM hcard
    have hcardA : Fintype.card AType ≤ 2 ^ d := by
      simpa [AType, Fintype.card_finset, Fintype.card_fin] using
        (Fintype.card_subtype_le (fun A : Finset (Fin d) => A.Nonempty))
    change (∑ lam : Sigma (fun A : AType => Fin A.val.card → Fin J), c lam) ≤ _
    rw [Fintype.sum_sigma]
    calc
      _ ≤ ∑ _A : AType, M ^ d := Finset.sum_le_sum (fun A _ => hsub A)
      _ = (Fintype.card AType : ℝ) * M ^ d := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ)^d * M^d := mul_le_mul_of_nonneg_right (by exact_mod_cast hcardA) (by positivity)
  let beta (lam : Detail) (q i : Fin (r lam)) : ℝ :=
    (1 / 2 + zeta) + if i = q then 1 else 0
  have hbeta : ∀ (lam : Detail) (q i : Fin (r lam)), 0 ≤ beta lam q i ∧ beta lam q i ≤ 2 := by
    intro lam q i
    dsimp [beta]
    rw [hzeta]
    split <;> constructor <;> linarith
  have hbetasum : ∀ (lam : Detail) (q : Fin (r lam)), (∑ i, beta lam q i) < s := by
    intro lam q
    simp only [beta, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hzeta]
    have hrd : (r lam : ℝ) ≤ d := by exact_mod_cast (hr lam).2
    have hmono := mul_le_mul_of_nonneg_right hrd (show 0 ≤ (1 / 2 : ℝ) + z by positivity)
    nlinarith only [hmono, hzm, hs]
  have hstencil : ∀ (lam : Detail) (q : Fin (r lam)) (eps : Boundary lam) (a : Cell lam),
      |coeff lam eps a| ≤ (2 : ℝ)^(r lam) * ∏ i : Fin (r lam), (h lam i) ^ (beta lam q i) := by
    intro lam q eps a
    let m (i : Fin (r lam)) : ℝ := ((a i).val + 1 / 2 : ℝ) * h lam i
    have hm : ∀ i, h lam i / 2 ≤ m i ∧ m i ≤ 1 - h lam i / 2 := by
      intro i
      have hn : (0 : ℝ) < (K lam i : ℝ) := by exact_mod_cast hK lam i
      have hai : ((a i).val : ℝ) + 1 ≤ (K lam i : ℝ) := by exact_mod_cast (a i).isLt
      have h0 : (0 : ℝ) ≤ (a i).val := Nat.cast_nonneg _
      dsimp [m]
      change (1 / (K lam i : ℝ)) / 2 ≤ _ * (1 / (K lam i : ℝ)) ∧
        _ * (1 / (K lam i : ℝ)) ≤ 1 - (1 / (K lam i : ℝ)) / 2
      constructor <;> (field_simp <;> nlinarith)
    let lift (y : UnitCube (r lam)) : UnitCube d := fun i =>
      if hi : i ∈ lam.1.val then y ((active lam).symm ⟨i,hi⟩)
      else ⟨((eps ⟨i, hi⟩).val : ℝ),
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ (eps ⟨i, hi⟩).isLt⟩⟩
    let g : UnitCube (r lam) → ℝ := fun y => f (lift y)
    have hg : g ∈ HolderClass (r lam) s 1 := by
      let e : Fin (r lam) ↪ Fin d := ⟨fun j => (active lam j).val,
        fun i j hij => (active lam).injective (Subtype.ext hij)⟩
      have he (j : Fin (r lam)) : e j ∈ lam.1.val := (active lam j).property
      have hinv (i : Fin d) (hi : i ∈ lam.1.val) : e ((active lam).symm ⟨i,hi⟩) = i := by
        change ((active lam) ((active lam).symm ⟨i,hi⟩)).val = i
        simp
      have hself (y : UnitCube (r lam)) (j : Fin (r lam)) : lift y (e j) = y j := by
        simp only [lift, dif_pos (he j)]
        change y ((active lam).symm (active lam j)) = y j
        rw [OrderIso.symm_apply_apply]
      have hlift (y : UnitCube (r lam)) (j : Fin (r lam)) (t : Set.Icc (0 : ℝ) 1) :
          lift (Function.update y j t) = Function.update (lift y) (e j) t := by
        funext i
        by_cases hij : i = e j
        · subst i
          simp only [hself, Function.update_self]
        · rw [Function.update_of_ne hij]
          by_cases hi : i ∈ lam.1.val
          · simp only [lift, dif_pos hi]
            apply Function.update_of_ne
            intro hj
            apply hij
            rw [← hj, hinv i hi]
          · simp only [lift, dif_neg hi]
      have hslice (F : UnitCube d → ℝ) (y : UnitCube (r lam)) (j : Fin (r lam)) :
          coordSlice (fun y => F (lift y)) j y = coordSlice F (e j) (lift y) := by
        funext t
        unfold coordSlice
        split <;> simp only [hlift]
      have hpartial : ∀ L : List (Fin (r lam)),
          iteratedPartial L g = fun y => iteratedPartial (L.map e) f (lift y) := by
        intro L
        induction L with
        | nil => rfl
        | cons j L ih =>
          simp only [iteratedPartial, List.map_cons, ih]
          funext y
          unfold coordPartial
          rw [hslice, hself]
      have hexists : ∀ L : List (Fin (r lam)),
          iteratedPartialExists (L.map e) f → iteratedPartialExists L g := by
        intro L
        induction L with
        | nil => exact fun _ => trivial
        | cons j L ih =>
          intro hL
          simp only [List.map_cons, iteratedPartialExists] at hL ⊢
          refine ⟨ih hL.1, fun y => ?_⟩
          rw [hpartial, hslice, ← hself y j]
          exact hL.2 (lift y)
      let ext (w : Fin (r lam) → ℕ) (i : Fin d) : ℕ :=
        if hi : i ∈ lam.1.val then w ((active lam).symm ⟨i, hi⟩) else 0
      have hext (w : Fin (r lam) → ℕ) (j : Fin (r lam)) : ext w (e j) = w j := by
        simp only [ext, dif_pos (he j)]
        change w ((active lam).symm (active lam j)) = w j
        rw [OrderIso.symm_apply_apply]
      have hsum_extend (F : Fin d → ℕ) (hF : ∀ i, i ∉ lam.1.val → F i = 0) :
          (∑ i, F i) = ∑ j : Fin (r lam), F (e j) := by
        rw [← Finset.sum_map Finset.univ e F]
        symm
        apply Finset.sum_subset (fun i _ => Finset.mem_univ i)
        intro i _ hi
        apply hF i
        intro him
        exact hi (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hinv i him⟩)
      have hcount : ∀ (n : ℕ) (w : Fin n → ℕ) (i : Fin n),
          List.count i (partialIndices w) = w i := by
        intro n w i
        rw [partialIndices, List.count_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
        simp only [Function.comp_apply, List.count_replicate, beq_iff_eq, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      have hsort : ∀ (n : ℕ) (w : Fin n → ℕ), (partialIndices w).Pairwise (· ≤ ·) := by
        intro n w
        apply List.pairwise_flatMap.mpr
        refine ⟨fun i _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
        apply (List.pairwise_le_finRange n).imp
        intro i j hij x hx y hy
        rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
        exact hij
      have hindices (w : Fin (r lam) → ℕ) :
          (partialIndices w).map e = partialIndices (ext w) := by
        apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun i j _ _ hij hji => le_antisymm hij hji)
        · apply List.pairwise_map.mpr
          exact (hsort _ w).imp (fun hij => (active lam).monotone hij)
        · exact hsort _ _
        · apply List.perm_iff_count.mpr
          intro i
          rw [hcount]
          by_cases hi : i ∈ lam.1.val
          · obtain ⟨j, hj⟩ : ∃ j, e j = i := ⟨_, hinv i hi⟩
            rw [← hj, List.count_map_of_injective _ _ e.injective, hcount, hext]
          · rw [show ext w i = 0 from dif_neg hi]
            apply List.count_eq_zero.mpr
            intro hi'
            obtain ⟨j, _, hj⟩ := List.mem_map.mp hi'
            exact hi (hj ▸ he j)
      have hsum (w : Fin (r lam) → ℕ) : (∑ i, ext w i) = ∑ j, w j := by
        rw [hsum_extend (ext w) (fun i hi => dif_neg hi)]
        exact Finset.sum_congr rfl (fun j _ => hext w j)
      have hmulti (w : Fin (r lam) → ℕ) (y : UnitCube (r lam)) :
          multiPartial w g y = multiPartial (ext w) f (lift y) := by
        unfold multiPartial
        rw [hpartial, hindices]
      have hdist (x y : UnitCube (r lam)) : cubeDist (lift x) (lift y) = cubeDist x y := by
        unfold cubeDist
        congr 1
        let F (i : Fin d) : ℝ := ((lift x i : ℝ) - (lift y i : ℝ)) ^ (2 : ℕ)
        change (∑ i, F i) = _
        calc
          _ = ∑ i ∈ Finset.univ.map e, F i := by
            symm
            apply Finset.sum_subset (fun i _ => Finset.mem_univ i)
            intro i _ hi
            have hnot : i ∉ lam.1.val := fun hm => hi (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hinv i hm⟩)
            simp [F, lift, hnot]
          _ = _ := by rw [Finset.sum_map]; exact Finset.sum_congr rfl (fun j _ => by simp only [F, hself])
      have hinj : Function.Injective lift := by
        intro x y hxy
        funext j
        simpa only [hself] using congrFun hxy (e j)
      change (_ ∧ _) at hf ⊢
      constructor
      · intro w hw
        obtain ⟨hex, hnorm⟩ := hf.1 (ext w) (by rwa [hsum])
        refine ⟨hexists (partialIndices w) (by rwa [hindices]), fun y => ?_⟩
        rw [hmulti]
        exact hnorm (lift y)
      · intro w hw x y hxy
        rw [hmulti, hmulti, ← hdist]
        exact hf.2 (ext w) (by rwa [hsum]) (lift x) (lift y) (fun hxy' => hxy (hinj hxy'))
    have hb := mixed_midpoint_defect_11624db9 (r lam) (hr lam).1 s 1 (by linarith) (by norm_num)
      g hg (h lam) m (hh lam) hm (beta lam q) (hbeta lam q) (hbetasum lam q)
    dsimp only at hb
    simp only [mul_one] at hb
    convert hb using 2
    change (∑ nu : Fin (r lam) → Fin 3, (∏ i, weight (nu i)) * f (point lam eps a nu)) = _
    apply Finset.sum_congr rfl
    intro nu _
    congr 1
    dsimp only [g]
    congr 1
    funext i
    by_cases hi : i ∈ lam.1.val
    · simp only [point, lift, dif_pos hi]
      apply Subtype.ext
      dsimp [node, m, h]
      generalize hν : nu ((active lam).symm ⟨i, hi⟩) = j
      fin_cases j <;> norm_num <;> ring
    · simp only [point, lift, dif_neg hi]
  have hquant : ∀ lam : Detail,
      E lam ≤ (4 : ℝ)^d ∧
      (∀ q : Fin (r lam), (Q lam : ℝ) * E lam ^ (2 : ℕ) / (h lam q) ^ (2 : ℕ) ≤
        (4 : ℝ)^d * theta lam) ∧
      (2 ≤ r lam → ∀ q : Fin (r lam), 1 ≤ q.val →
        E lam / (Real.rpow (h lam q) (3 / 2 : ℝ) / 2) ≤ (4 : ℝ)^d) := by
    intro lam
    let α : ℝ := 1 / 2 + zeta - kappa
    have ha : (1 / 2 : ℝ) ≤ α := by change 1 / 2 ≤ 1 / 2 + zeta - kappa; rw [hzeta, hkappa]; dsimp [k]; linarith
    let P : ℝ := ∏ i : Fin (r lam), (h lam i) ^ α
    let C : ℝ := (2 : ℝ) ^ r lam
    have hC : 0 < C := by dsimp [C]; positivity
    have hC1 : 1 ≤ C := by
      change (2 : ℝ)^0 ≤ (2 : ℝ)^r lam
      exact pow_le_pow_right₀ (by norm_num) (Nat.zero_le _)
    have hC2 : C ^ 2 ≤ (4 : ℝ) ^ d := by
      have heq : C ^ 2 = (4 : ℝ)^r lam := by
        dsimp [C]
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      rw [heq]
      exact pow_le_pow_right₀ (by norm_num) (hr lam).2
    have hP : 0 < P := Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (hh lam i).1 _)
    have hPq : ∀ q : Fin (r lam), P ≤ (h lam q) ^ α := by
      intro q
      have hl : (∏ i ∈ Finset.univ.erase q, (h lam i) ^ α) ≤ 1 :=
        Finset.prod_le_one (fun i _ => Real.rpow_nonneg (hh lam i).1.le _)
          (fun i _ => Real.rpow_le_one (hh lam i).1.le (hh lam i).2 (by linarith))
      unfold P
      rw [← Finset.prod_erase_mul Finset.univ (fun i => (h lam i) ^ α) (Finset.mem_univ q)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg (hh lam q).1.le α)
    have hE0 : 0 ≤ E lam := div_nonneg (hdStar_nonneg lam) (hcpos lam).le
    have hE : ∀ q : Fin (r lam), E lam ≤ C * h lam q * P := by
      intro q
      apply (div_le_iff₀ (hcpos lam)).2
      apply hdStar_upper
      intro eps a
      calc
        _ ≤ C * ∏ i : Fin (r lam), (h lam i) ^ (beta lam q i) := hstencil lam q eps a
        _ = C * h lam q * P * c lam := by
          have hb : ∀ i : Fin (r lam), (h lam i) ^ (beta lam q i) =
              ((h lam i) ^ α * Real.rpow (h lam i) kappa) * (if i = q then h lam i else 1) := by
            intro i
            have hp := (hh lam i).1
            have hbase : (h lam i) ^ (1 / 2 + zeta) = (h lam i) ^ α * Real.rpow (h lam i) kappa := by
              have hα : 1 / 2 + zeta = α + kappa := by dsimp [α]; ring
              rw [hα]
              exact Real.rpow_add hp _ _
            change (h lam i) ^ ((1 / 2 + zeta) + if i = q then 1 else 0) = _
            split
            · calc
                _ = (h lam i) ^ (1 / 2 + zeta) * (h lam i) ^ (1 : ℝ) := Real.rpow_add hp _ _
                _ = _ := by rw [hbase, Real.rpow_one]
            · rw [add_zero, hbase, mul_one]
          simp only [hb, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
          change C * ((P * c lam) * h lam q) = _
          ring
    have hread : ∀ q : Fin (r lam), E lam ≤ C * Real.rpow (h lam q) (3 / 2 : ℝ) := by
      intro q
      have hp := hh lam q
      calc
        _ ≤ C * h lam q * P := hE q
        _ ≤ C * h lam q * (h lam q) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left ((hPq q).trans (Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2 ha)) (by positivity)
        _ = _ := by
          have he : (h lam q) * (h lam q) ^ (1 / 2 : ℝ) = Real.rpow (h lam q) (3 / 2 : ℝ) := by
            have he' := Real.rpow_add hp.1 1 (1 / 2)
            rw [Real.rpow_one] at he'
            convert he'.symm using 1 <;> norm_num
          rw [mul_assoc, he]
    have hQP : (Q lam : ℝ) * P ^ 2 = theta lam := by
      change ((∏ i : Fin (r lam), K lam i : ℕ) : ℝ) *
        (∏ i : Fin (r lam), (h lam i) ^ α) ^ 2 =
          ∏ i : Fin (r lam), Real.rpow (h lam i) (2 * (zeta - kappa))
      rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hp := (hh lam i).1
      have hpower : ((h lam i) ^ α) ^ (2 : ℕ) =
          h lam i * Real.rpow (h lam i) (2 * (zeta - kappa)) := by
        rw [← Real.rpow_mul_natCast hp.le]
        have he : α * (↑(2 : ℕ) : ℝ) = 1 + 2 * (zeta - kappa) := by dsimp [α]; push_cast; ring
        rw [he]
        have h' := Real.rpow_add hp 1 (2 * (zeta - kappa))
        rw [Real.rpow_one] at h'
        exact h'
      have hKh : (K lam i : ℝ) * h lam i = 1 := by
        have hn : (K lam i : ℝ) ≠ 0 := by exact_mod_cast (hK lam i).ne'
        change (K lam i : ℝ) * (1 / (K lam i : ℝ)) = 1
        field_simp
      rw [hpower, ← mul_assoc, hKh, one_mul]
    have hC_le : C ≤ (4 : ℝ)^d := by nlinarith [hC2, mul_nonneg hC.le (sub_nonneg.mpr hC1)]
    have h2C : 2 * C ≤ (4 : ℝ)^d := by
      have hr0 := (hr lam).1
      have h2 : 2 ≤ C := by
        simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr0)
      nlinarith [hC2, mul_nonneg hC.le (sub_nonneg.mpr h2)]
    let q0 : Fin (r lam) := ⟨0, (hr lam).1⟩
    refine ⟨(hread q0).trans ?_, ?_, ?_⟩
    · have hb0 : Real.rpow (h lam q0) (3 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one (hh lam q0).1.le (hh lam q0).2 (by norm_num)
      exact (mul_le_mul_of_nonneg_left hb0 hC.le).trans (by simpa only [mul_one] using hC_le)
    · intro q
      have hp := (hh lam q).1
      apply (div_le_iff₀ (sq_pos_of_pos hp)).2
      have hQ : 0 ≤ (Q lam : ℝ) := Nat.cast_nonneg _
      calc
        _ ≤ (Q lam : ℝ) * (C * h lam q * P)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE0 (hE q) 2) hQ
        _ = C ^ 2 * ((Q lam : ℝ) * P^2) * (h lam q)^2 := by ring
        _ = C ^ 2 * theta lam * (h lam q)^2 := by rw [hQP]
        _ ≤ _ := by
          have ht : 0 ≤ theta lam := by rw [← hQP]; positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 ht) (sq_nonneg _)
    · intro _ q _
      have hp := Real.rpow_pos_of_pos (hh lam q).1 (3 / 2 : ℝ)
      apply (div_le_iff₀ (div_pos hp (by norm_num))).2
      calc
        _ ≤ C * Real.rpow (h lam q) (3 / 2 : ℝ) := hread q
        _ = (2 * C) * (Real.rpow (h lam q) (3 / 2 : ℝ) / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2C (by positivity)
  refine ⟨hdecomp, hU, ?_, hquant⟩
  have hD : ∀ lam : Detail, dStar lam ≤ (4 : ℝ)^d * c lam := by
    intro lam
    exact (div_le_iff₀ (hcpos lam)).1 (hquant lam).1
  calc
    (∑ lam : Detail, (c lam + dStar lam)) ≤ ∑ lam : Detail, (1 + (4 : ℝ)^d) * c lam := by
      apply Finset.sum_le_sum
      intro lam _
      rw [add_mul, one_mul]
      exact add_le_add_right (hD lam) _
    _ = (1 + (4 : ℝ)^d) * (∑ lam : Detail, c lam) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_c (by positivity)
  /- @proof-region region.target-node.session.03e24e065f8933ca end -/

end

end Statlib.Imported
