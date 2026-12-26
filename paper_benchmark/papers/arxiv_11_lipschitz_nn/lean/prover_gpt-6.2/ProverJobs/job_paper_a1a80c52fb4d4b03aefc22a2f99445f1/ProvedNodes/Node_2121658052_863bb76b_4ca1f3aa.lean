import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base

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
theorem signed_tent_cell_863bb76b : ∀ (h m b : ℝ) (hh : 0 < h),
    ∃ T : VectorReLUNet 3 3 2,
      T.width ≤ 9 ∧
      T.layerSSNP (0 : Fin 3) ≤ Real.sqrt (1 + b ^ (2 : ℕ)) ∧
      T.layerSSNP (1 : Fin 3) ≤ 1 ∧
      T.layerSSNP (2 : Fin 3) ≤ 1 ∧
      (∀ (p n x : ℝ), 0 ≤ p → 0 ≤ n → 0 ≤ x →
        let cPos : ℝ := max 0 b
        let cNeg : ℝ := max 0 (-b)
        let t : ℝ := h / 2 - |x - m|
        T.eval ![p, n, x] = ![max p (cPos * t), max n (cNeg * t), x]) := by
  /- @proof-region region.target-node.session.4ec71b3ae75653da begin -/
  intro h m b hh
  classical
  let r := Real.sqrt (1 + b ^ 2)
  let d := r⁻¹
  let s := Real.sqrt 2
  let e := s⁻¹
  let cp := max 0 b
  let cn := max 0 (-b)
  have hr2 : r ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith [sq_nonneg b])
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < s := by dsimp [s]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hdr : d * r = 1 := by dsimp [d]; field_simp
  have hes : e * s = 1 := by dsimp [e]; field_simp
  have he2 : 2 * e ^ 2 = 1 := by
    calc
      2 * e ^ 2 = (e * s) ^ 2 := by rw [mul_pow, hs2]; ring
      _ = 1 := by rw [hes]; norm_num
  have hd2 : d ^ 2 * (1 + b ^ 2) = 1 := by
    calc
      d ^ 2 * (1 + b ^ 2) = (d * r) ^ 2 := by rw [mul_pow, hr2]
      _ = 1 := by rw [hdr]; norm_num
  have hdle : d ^ 2 ≤ 1 := by nlinarith [sq_nonneg (d * b)]
  have hc : cp ^ 2 + cn ^ 2 = b ^ 2 := by
    by_cases hb : 0 ≤ b
    · simp [cp, cn, max_eq_right hb, max_eq_left (by linarith : -b ≤ 0)]
    · have hb' : b ≤ 0 := le_of_not_ge hb
      simp [cp, cn, max_eq_left hb', max_eq_right (by linarith : 0 ≤ -b)]
  let P : ℕ → ℕ := fun k => match k with
    | 1 => 4
    | 2 => 9
    | _ => 3
  let W0 : Matrix (Fin 4) (Fin 3) ℝ :=
    ![![r,0,0], ![0,r,0], ![0,0,r], ![0,0,-r]]
  let B0 : Fin 4 → ℝ := ![0,0,-(r*m),r*m]
  let wp : Fin 4 → ℝ := ![e*d,0,-(e*d*cp),-(e*d*cp)]
  let zp : Fin 4 → ℝ := ![e*d,0,e*d*cp,e*d*cp]
  let wn : Fin 4 → ℝ := ![0,e*d,-(e*d*cn),-(e*d*cn)]
  let zn : Fin 4 → ℝ := ![0,e*d,e*d*cn,e*d*cn]
  let W1 : Matrix (Fin 9) (Fin 4) ℝ :=
    ![wp,-wp,zp,-zp,wn,-wn,zn,-zn,![0,0,d,-d]]
  let bp := e * cp * (h/2)
  let bn := e * cn * (h/2)
  let B1 : Fin 9 → ℝ := ![bp,-bp,-bp,bp,bn,-bn,-bn,bn,m]
  let W2 : Matrix (Fin 3) (Fin 9) ℝ :=
    ![![e,-e,e,e,0,0,0,0,0], ![0,0,0,0,e,-e,e,e,0], ![0,0,0,0,0,0,0,0,1]]
  let T : VectorReLUNet 3 3 2 := {
    p := P
    inputWidth := rfl
    outputWidth := rfl
    positiveWidth := by intro k; fin_cases k <;> decide
    weight := fun k => Fin.cases (motive := fun j : Fin 3 =>
      Matrix (Fin (P (j.val + 1))) (Fin (P j.val)) ℝ) W0
      (fun j => Fin.cases (motive := fun i : Fin 2 =>
        Matrix (Fin (P (i.succ.val + 1))) (Fin (P i.succ.val)) ℝ) W1
        (fun i => Fin.cases (motive := fun f : Fin 1 =>
          Matrix (Fin (P (f.succ.succ.val + 1))) (Fin (P f.succ.succ.val)) ℝ) W2
          (fun f => Fin.elim0 f) i) j) k
    bias := fun k => Fin.cases (motive := fun j : Fin 3 => Fin (P (j.val + 1)) → ℝ) B0
      (fun j => Fin.cases (motive := fun i : Fin 2 => Fin (P (i.succ.val + 1)) → ℝ) B1
        (fun i => Fin.cases (motive := fun f : Fin 1 => Fin (P (f.succ.succ.val + 1)) → ℝ)
          0 (fun f => Fin.elim0 f) i) j) k
  }
  let mask {α : Type} [DecidableEq α] (S : Finset α) (x : α → ℝ) (i : α) : ℝ :=
    if i ∈ S then x i else 0
  have sumSupp {α : Type} [Fintype α] (S : Finset α) (f : α → ℝ)
      (hf : ∀ i, i ∉ S → f i = 0) : (∑ i, f i) = ∑ i : {i // i ∈ S}, f i.val := by
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl)]
    exact (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hf i hi)).symm
  have layer (k : Fin 3) (R : ℝ) (hR : 0 ≤ R)
      (H : ∀ (I : Finset (Fin (T.p (k.val+1)))) (J : Finset (Fin (T.p k.val))),
        T.admissible (k.val+1) I → T.admissible k.val J →
        ∀ v : Fin (T.p k.val) → ℝ, (∀ j, j ∉ J → v j = 0) →
        (∑ i, (mask I ((T.weight k).mulVec v) i)^2) ≤ R^2 * ∑ j, (v j)^2) :
      T.layerSSNP k ≤ R := by
    unfold VectorReLUNet.layerSSNP
    apply csSup_le
    · have exSel (j : ℕ) : ∃ I, T.admissible j I := by
        cases j with
        | zero => exact ⟨Finset.univ, rfl⟩
        | succ j =>
          by_cases hj : j < 2
          · exact ⟨∅, by simp [VectorReLUNet.admissible, hj]⟩
          · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hj]⟩
      obtain ⟨I, hI⟩ := exSel (k.val+1)
      obtain ⟨J, hJ⟩ := exSel k.val
      exact ⟨_, I, J, hI, hJ, rfl⟩
    · rintro _ ⟨I,J,hI,hJ,rfl⟩
      unfold VectorReLUNet.submatrixNorm
      split
      · exact hR
      · apply ContinuousLinearMap.opNorm_le_bound _ hR
        intro x
        apply le_of_sq_le_sq _ (mul_nonneg hR (norm_nonneg _))
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        let v : Fin (T.p k.val) → ℝ := fun j => if hj : j ∈ J then x.ofLp ⟨j,hj⟩ else 0
        have hv (j) (hj : j ∉ J) : v j = 0 := by simp [v, hj]
        have vj (j : {j // j ∈ J}) : v j.val = x.ofLp j := by simp [v, j.property]
        have row (i : {i // i ∈ I}) : mask I ((T.weight k).mulVec v) i.val =
            ((T.weight k).submatrix (fun l : {l // l ∈ I} => l.val)
              (fun j : {j // j ∈ J} => j.val)).mulVec x.ofLp i := by
          simp only [mask, if_pos i.property]
          change (∑ j, T.weight k i.val j * v j) = ∑ j : {j // j ∈ J}, T.weight k i.val j.val * x.ofLp j
          rw [sumSupp J _ (fun j hj => by rw [hv j hj, mul_zero])]
          simp only [vj]
        have V := H I J hI hJ v hv
        rw [sumSupp I _ (fun i hi => by simp [mask, hi]),
          sumSupp J (fun j => (v j)^2) (fun j hj => by simp [hv j hj])] at V
        simpa only [row, vj] using V
  have noOpp (k : Fin 3) (hk : k.val < 2) (I : Finset (Fin (T.p (k.val+1))))
      (hI : T.admissible (k.val+1) I) (i j : Fin (T.p (k.val+1))) (hne : i ≠ j)
      (hopp : (T.weight k i, T.bias k i) = (-T.weight k j, -T.bias k j)) :
      ¬ (i ∈ I ∧ j ∈ I) := by
    simp only [VectorReLUNet.admissible, hk, dite_true] at hI
    exact fun hmem => hI i j hmem.1 hmem.2 hne hopp
  have no0 (I : Finset (Fin 4)) (hI : T.admissible 1 I) : ¬ (2 ∈ I ∧ 3 ∈ I) := by
    apply noOpp 0 (by decide) I hI 2 3 (show (2 : Fin 4) ≠ 3 by decide)
    change (W0 2, B0 2) = (-W0 3, -B0 3)
    apply Prod.ext
    · funext j
      fin_cases j <;> simp [W0]
    · rfl
  have no1 (I : Finset (Fin 9)) (hI : T.admissible 2 I) :
      (¬ (0 ∈ I ∧ 1 ∈ I)) ∧ (¬ (2 ∈ I ∧ 3 ∈ I)) ∧
        (¬ (4 ∈ I ∧ 5 ∈ I)) ∧ (¬ (6 ∈ I ∧ 7 ∈ I)) := by
    refine ⟨noOpp 1 (by decide) I hI 0 1 (show (0 : Fin 9) ≠ 1 by decide) ?_,
      noOpp 1 (by decide) I hI 2 3 (show (2 : Fin 9) ≠ 3 by decide) ?_,
      noOpp 1 (by decide) I hI 4 5 (show (4 : Fin 9) ≠ 5 by decide) ?_,
      noOpp 1 (by decide) I hI 6 7 (show (6 : Fin 9) ≠ 7 by decide) ?_⟩
    · change (wp, bp) = (-(-wp), -(-bp)); simp
    · change (zp, -bp) = (-(-zp), -bp); simp
    · change (wn, bn) = (-(-wn), -(-bn)); simp
    · change (zn, -bn) = (-(-zn), -bn); simp
  have oneSq {α : Type} [DecidableEq α] (I : Finset α) (f : α → ℝ) (i : α) :
      (mask I f i)^2 ≤ (f i)^2 := by
    by_cases hi : i ∈ I <;> simp [mask, hi, sq_nonneg]
  have pairSq {α : Type} [DecidableEq α] (I : Finset α) (f : α → ℝ) (i j : α)
      (hij : ¬ (i ∈ I ∧ j ∈ I)) (hf : f j = -f i) :
      (mask I f i)^2 + (mask I f j)^2 ≤ (f i)^2 := by
    by_cases hi : i ∈ I
    · have hj : j ∉ I := fun h => hij ⟨hi,h⟩
      simp [mask, hi, hj]
    · have hz : mask I f i = 0 := by simp [mask, hi]
      rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
      simpa only [hf, neg_sq] using oneSq I f j
  have zeroPair {α : Type} (J : Finset α) (v : α → ℝ) (i j : α)
      (hv : ∀ k, k ∉ J → v k = 0) (hij : ¬ (i ∈ J ∧ j ∈ J)) :
      v i = 0 ∨ v j = 0 := by
    by_cases hi : i ∈ J
    · exact Or.inr (hv j fun hj => hij ⟨hi,hj⟩)
    · exact Or.inl (hv i hi)
  have pairEnergy (a c : ℝ) (hz : a = 0 ∨ c = 0) :
      (a+c)^2 = a^2+c^2 ∧ (a-c)^2 = a^2+c^2 := by
    rcases hz with H | H <;> simp [H]
  refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.sup_le
    intro k _
    change P k.val ≤ 9
    fin_cases k <;> norm_num [P]
  · apply layer 0 r (by linarith)
    intro I J hI _ v _
    change (∑ i : Fin 4, (mask I (W0.mulVec v) i)^2) ≤ r^2 * ∑ j : Fin 3, (v j)^2
    let f : Fin 4 → ℝ := ![r*v 0,r*v 1,r*v 2,-(r*v 2)]
    have H : W0.mulVec v = f := by
      funext i
      change (∑ j : Fin 3, W0 i j * v j) = f i
      fin_cases i <;> simp [Fin.sum_univ_succ, W0, f]
    rw [H]
    have hpair := pairSq I f 2 3 (no0 I hI) (by rfl)
    have hleft := oneSq I f 0
    have hright := oneSq I f 1
    rw [Fin.sum_univ_four, Fin.sum_univ_three]
    calc
      _ ≤ (f 0)^2 + (f 1)^2 + (f 2)^2 := by linarith only [hpair, hleft, hright]
      _ = _ := by change (r*v 0)^2+(r*v 1)^2+(r*v 2)^2 = r^2*(v 0^2+v 1^2+v 2^2); ring
  · apply layer 1 1 (by norm_num)
    intro I J hI hJ v hv
    change (∑ i : Fin 9, (mask I (W1.mulVec v) i)^2) ≤ 1^2 * ∑ j : Fin 4, (v j)^2
    let A := d * v 0
    let E := d * v 1
    let U := v 2 + v 3
    let Q := d * cp * U
    let C := d * cn * U
    let X := d * (v 2 - v 3)
    let w := e*(A-Q)
    let z := e*(A+Q)
    let y := e*(E-C)
    let a := e*(E+C)
    let f : Fin 9 → ℝ := ![w,-w,z,-z,y,-y,a,-a,X]
    have H : W1.mulVec v = f := by
      funext i
      change (∑ j : Fin 4, W1 i j * v j) = f i
      fin_cases i <;> simp [Fin.sum_univ_succ, W1, wp, zp, wn, zn, f, w, z, y, a, X, A, E, Q, C, U] <;> ring
    rw [H]
    obtain ⟨h01,h23,h45,h67⟩ := no1 I hI
    have L0 := pairSq I f 0 1 h01 (by rfl)
    have L1 := pairSq I f 2 3 h23 (by rfl)
    have L2 := pairSq I f 4 5 h45 (by rfl)
    have L3 := pairSq I f 6 7 h67 (by rfl)
    have L4 := oneSq I f 8
    have Huv := pairEnergy (v 2) (v 3) (zeroPair J v 2 3 hv (no0 J hJ))
    have rot (α β : ℝ) : (e*(α-β))^2 + (e*(α+β))^2 = α^2+β^2 := by
      calc
        _ = (2*e^2)*(α^2+β^2) := by ring
        _ = _ := by rw [he2, one_mul]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, one_pow, one_mul]
    calc
      _ ≤ (f 0)^2 + (f 2)^2 + (f 4)^2 + (f 6)^2 + (f 8)^2 := by
        change mask I f 0 ^ 2 + (mask I f 1 ^ 2 + (mask I f 2 ^ 2 + (mask I f 3 ^ 2 +
          (mask I f 4 ^ 2 + (mask I f 5 ^ 2 + (mask I f 6 ^ 2 + (mask I f 7 ^ 2 + mask I f 8 ^ 2))))))) ≤ _
        linarith only [L0,L1,L2,L3,L4]
      _ = A^2+E^2+Q^2+C^2+X^2 := by
        change w^2+z^2+y^2+a^2+X^2 = _
        have H₁ : w^2+z^2 = A^2+Q^2 := rot A Q
        have H₂ : y^2+a^2 = E^2+C^2 := rot E C
        linarith only [H₁,H₂]
      _ = d^2*(v 0^2+v 1^2)+(v 2^2+v 3^2) := by
        calc
          _ = d^2*(v 0^2+v 1^2)+d^2*(cp^2+cn^2)*U^2+d^2*(v 2-v 3)^2 := by
            dsimp [A,E,Q,C,X]; ring
          _ = _ := by
            change d^2*(v 0^2+v 1^2)+d^2*(cp^2+cn^2)*(v 2+v 3)^2+d^2*(v 2-v 3)^2 = _
            rw [hc, Huv.1, Huv.2]
            calc
              _ = d^2*(v 0^2+v 1^2)+(d^2*(1+b^2))*(v 2^2+v 3^2) := by ring
              _ = _ := by rw [hd2, one_mul]
      _ ≤ _ := by
        change d^2*(v 0^2+v 1^2)+(v 2^2+v 3^2) ≤ v 0^2+(v 1^2+(v 2^2+v 3^2))
        have Hle := mul_le_mul_of_nonneg_right hdle (by positivity : 0 ≤ v 0^2+v 1^2)
        linarith only [Hle]
  · apply layer 2 1 (by norm_num)
    intro I J _ hJ v hv
    change (∑ i : Fin 3, (mask I (W2.mulVec v) i)^2) ≤ 1^2 * ∑ j : Fin 9, (v j)^2
    let f : Fin 3 → ℝ := ![e*((v 0-v 1)+(v 2+v 3)), e*((v 4-v 5)+(v 6+v 7)), v 8]
    have H : W2.mulVec v = f := by
      funext i
      change (∑ j : Fin 9, W2 i j * v j) = f i
      fin_cases i <;> simp [Fin.sum_univ_succ, W2, f] <;> ring
    rw [H]
    obtain ⟨h01,h23,h45,h67⟩ := no1 J hJ
    have H01 := (pairEnergy (v 0) (v 1) (zeroPair J v 0 1 hv h01)).2
    have H23 := (pairEnergy (v 2) (v 3) (zeroPair J v 2 3 hv h23)).1
    have H45 := (pairEnergy (v 4) (v 5) (zeroPair J v 4 5 hv h45)).2
    have H67 := (pairEnergy (v 6) (v 7) (zeroPair J v 6 7 hv h67)).1
    have Hct (a c : ℝ) : (e*(a+c))^2 ≤ a^2+c^2 := by
      calc
        _ ≤ (e*(a+c))^2 + (e*(a-c))^2 := by linarith only [sq_nonneg (e*(a-c))]
        _ = (2*e^2)*(a^2+c^2) := by ring
        _ = _ := by rw [he2, one_mul]
    have H₀ : (f 0)^2 ≤ (v 0)^2+(v 1)^2+((v 2)^2+(v 3)^2) := by
      change (e*((v 0-v 1)+(v 2+v 3)))^2 ≤ _
      simpa only [H01,H23] using Hct (v 0-v 1) (v 2+v 3)
    have H₁ : (f 1)^2 ≤ (v 4)^2+(v 5)^2+((v 6)^2+(v 7)^2) := by
      change (e*((v 4-v 5)+(v 6+v 7)))^2 ≤ _
      simpa only [H45,H67] using Hct (v 4-v 5) (v 6+v 7)
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, one_pow, one_mul]
    change mask I f 0 ^ 2 + mask I f 1 ^ 2 + mask I f 2 ^ 2 ≤
      v 0 ^ 2 + (v 1 ^ 2 + (v 2 ^ 2 + (v 3 ^ 2 + (v 4 ^ 2 + (v 5 ^ 2 + (v 6 ^ 2 + (v 7 ^ 2 + v 8 ^ 2)))))))
    have H₂ : (mask I f 2)^2 ≤ (v 8)^2 := oneSq I f 2
    linarith only [H₀, H₁, H₂, oneSq I f 0, oneSq I f 1]
  · intro p n x hp hn hx
    let u := max (x-m) 0
    let v := max (m-x) 0
    have huv : u+v = |x-m| ∧ u-v = x-m := by
      rcases le_total m x with H | H
      · simp [u, v, max_eq_left (sub_nonneg.mpr H), max_eq_right (sub_nonpos.mpr H), abs_of_nonneg (sub_nonneg.mpr H)]
      · simp only [u, v, max_eq_right (sub_nonpos.mpr H), max_eq_left (sub_nonneg.mpr H), abs_of_nonpos (sub_nonpos.mpr H)]
        constructor <;> ring
    let q := cp * (h/2 - |x-m|)
    let l := cn * (h/2 - |x-m|)
    let a := e*(p+q)
    let z := e*(p-q)
    let f := e*(n+l)
    let g := e*(n-l)
    have hfirst : T.hiddenEval ![p,n,x] 1 (by decide) = ![r*p,r*n,r*u,r*v] := by
      funext i
      change max ((∑ j : Fin 3, W0 i j * ![p,n,x] j) + B0 i) 0 = _
      have hm (y : ℝ) : max (r*y) 0 = r * max y 0 := by
        rcases le_total 0 y with H | H
        · rw [max_eq_left H, max_eq_left (mul_nonneg (by linarith) H)]
        · rw [max_eq_right H, max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by linarith) H), mul_zero]
      fin_cases i <;> simp [Fin.sum_univ_succ, W0, B0]
      · exact mul_nonneg (show 0 ≤ r by linarith) hp
      · exact mul_nonneg (show 0 ≤ r by linarith) hn
      · convert hm (x-m) using 2 <;> ring
      · convert hm (m-x) using 2 <;> ring
    have hsecond : T.hiddenEval ![p,n,x] 2 (by decide) =
        ![max a 0,max (-a) 0,max z 0,max (-z) 0,max f 0,max (-f) 0,max g 0,max (-g) 0,x] := by
      funext i
      change max ((∑ j : Fin 4, W1 i j * (T.hiddenEval ![p,n,x] 1 (by decide)) j) + B1 i) 0 = _
      rw [hfirst]
      have hq : q = cp * (h/2 - (u+v)) := by rw [huv.1]
      have hl : l = cn * (h/2 - (u+v)) := by rw [huv.1]
      have F1 (t : ℝ) : e*d * (r*t) = e*t := by rw [show e*d*(r*t) = e*(d*r)*t by ring, hdr, mul_one]
      have F2 (c t : ℝ) : e*d*c * (r*t) = e*c*t := by rw [show e*d*c*(r*t) = e*c*(d*r)*t by ring, hdr, mul_one]
      have F3 (t : ℝ) : d * (r*t) = t := by rw [← mul_assoc, hdr, one_mul]
      fin_cases i <;> simp [Fin.sum_univ_succ, W1, B1, wp, zp, wn, zn, bp, bn,
        neg_mul, F1, F2, F3, a, z, f, g, hq, hl]
      case h.«8» =>
        have H : u - v + m = x := by linarith only [huv.2]
        exact (congrArg (fun y : ℝ => max y 0) H).trans (max_eq_left hx)
      all_goals congr 1 <;> ring
    have hmax (y t : ℝ) : e * (max (e*(y+t)) 0 - max (-(e*(y+t))) 0 +
        max (e*(y-t)) 0 + max (-(e*(y-t))) 0) = max y t := by
      have hsigma (w : ℝ) : max w 0 - max (-w) 0 = w := by
        rcases le_total 0 w with H | H
        · simp [max_eq_left H, max_eq_right (by linarith : -w ≤ 0)]
        · simp [max_eq_right H, max_eq_left (by linarith : 0 ≤ -w)]
      rw [hsigma]
      rcases le_total t y with H | H
      · have H' : 0 ≤ e*(y-t) := mul_nonneg he (sub_nonneg.mpr H)
        rw [max_eq_left H', max_eq_right (by linarith : -(e*(y-t)) ≤ 0), max_eq_left H]
        calc
          _ = (2*e^2)*y := by ring
          _ = y := by rw [he2, one_mul]
      · have H' : e*(y-t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he (sub_nonpos.mpr H)
        rw [max_eq_right H', max_eq_left (by linarith : 0 ≤ -(e*(y-t))), max_eq_right H]
        calc
          _ = (2*e^2)*t := by ring
          _ = t := by rw [he2, one_mul]
    funext i
    change (∑ j : Fin 9, W2 i j * (T.hiddenEval ![p,n,x] 2 (by decide)) j) + (0 : ℝ) = ![max p q,max n l,x] i
    rw [hsecond]
    fin_cases i <;> simp [Fin.sum_univ_succ, W2]
    · convert hmax p q using 1 <;> dsimp [a,z] <;> ring
    · convert hmax n l using 1 <;> dsimp [f,g] <;> ring
  /- @proof-region region.target-node.session.4ec71b3ae75653da end -/

end

end Statlib.Imported
