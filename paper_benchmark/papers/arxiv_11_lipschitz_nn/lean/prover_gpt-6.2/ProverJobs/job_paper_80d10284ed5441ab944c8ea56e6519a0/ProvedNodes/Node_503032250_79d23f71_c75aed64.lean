import ProverJobs.job_paper_80d10284ed5441ab944c8ea56e6519a0.Vocabulary
import ProverJobs.job_paper_80d10284ed5441ab944c8ea56e6519a0.Base
import ProverJobs.job_paper_80d10284ed5441ab944c8ea56e6519a0.ProvedNodes.Node_977001524_8a1c7d28_2ffdab7c

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem square_relu_realization_79d23f71 : ∀ (D : ℕ) (hD : 1 ≤ D),
    let a : ℕ → ℝ := fun i => ((2 : ℝ) ^ i)⁻¹
    ∃ N : ReLUNet 1 D,
      (∀ k : ℕ, 1 ≤ k → k ≤ D → N.p k = 3) ∧
      N.ssnp < Real.sqrt (2 * Real.exp 1) ∧
      (∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        let r : ℝ := Int.fract (t / a D)
        N.eval ![t] = t ^ (2 : ℕ) + (a D) ^ (2 : ℕ) * r * (1 - r)) := by
  /- @proof-region region.target-node.session.b82e718c97dd3ac0 begin -/
  intro D hD a
  let p : ℕ → ℕ := fun k => if k = 0 ∨ D < k then 1 else 3
  have p0 : p 0 = 1 := by simp [p]
  have pOut : p (D + 1) = 1 := by simp [p]
  have pH (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ D) : p k = 3 := by
    simp [p, show k ≠ 0 by omega, show ¬ D < k by omega]
  let w : ℕ → ℕ → ℕ → ℝ := fun k i j =>
    if k = 0 then (if i = 1 then -1 else 1)
    else if k = D ∨ i = 2 then (if j = 2 then 1 else a k)
    else if j = 2 then 0 else if i = 0 then -1 else 1
  let b : ℕ → ℕ → ℝ := fun k i =>
    if k = 0 then (if i = 0 then -(1 : ℝ)/2 else if i = 1 then 1/2 else 0)
    else if k = D ∨ i = 2 then -(a k)^2
    else if i = 0 then a k / 2 else -(a k / 2)
  let N : ReLUNet 1 D := {
    p := p
    inputWidth := p0
    outputWidth := pOut
    positiveWidth := fun ⟨k, hk⟩ => by
      change 0 < (if k = 0 ∨ D < k then 1 else 3)
      split <;> decide
    weight := fun k i j => w k.val i.val j.val
    bias := fun k i => b k.val i.val }
  have aPos (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have aHalf (k : ℕ) : a (k + 1) = a k / 2 := by
    simp only [a, pow_succ, mul_inv_rev]
    ring
  have a1 : a 1 = 1 / 2 := by norm_num [a]
  refine ⟨N, pH, ?_, ?_⟩
  · classical
    have nzH (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ D)
        (I : Finset (Fin (N.p k))) (hI : N.admissible k I) :
        ¬ (Fin.cast (pH k hk hk').symm (0 : Fin 3) ∈ I ∧
          Fin.cast (pH k hk hk').symm (1 : Fin 3) ∈ I) := by
      obtain ⟨l, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
      have hl : l < D := by omega
      let i0 : Fin (N.p (l+1)) := Fin.cast (pH _ hk hk').symm (0 : Fin 3)
      let i1 : Fin (N.p (l+1)) := Fin.cast (pH _ hk hk').symm (1 : Fin 3)
      intro hBoth
      change i0 ∈ I ∧ i1 ∈ I at hBoth
      have hne : i0 ≠ i1 := by
        intro e
        have e' := congrArg Fin.val e
        change (0 : ℕ) = 1 at e'
        omega
      simp only [ReLUNet.admissible, dif_pos hl] at hI
      apply hI i0 i1 hBoth.1 hBoth.2 hne
      apply Prod.ext
      · funext j
        change w l 0 j.val = -w l 1 j.val
        by_cases h0 : l = 0
        · norm_num [w, h0]
        · by_cases hj : j.val = 2 <;>
            norm_num [w, h0, hj, show l ≠ D by omega]
      · change b l 0 = -b l 1
        by_cases h0 : l = 0 <;> norm_num [b, h0, show l ≠ D by omega]
    let pad {m : ℕ} (J : Finset (Fin m)) (x : {j : Fin m // j ∈ J} → ℝ)
        (j : Fin m) : ℝ := if hj : j ∈ J then x ⟨j, hj⟩ else 0
    have padSum {m : ℕ} (J : Finset (Fin m)) (x : {j : Fin m // j ∈ J} → ℝ)
        (g : Fin m → ℝ) :
        (∑ j : {j : Fin m // j ∈ J}, g j.val * x j) = ∑ j, g j * pad J x j := by
      symm
      calc
        (∑ j, g j * pad J x j) = ∑ j, if j ∈ J then g j * pad J x j else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ∈ J <;> simp [pad, hj]
        _ = ∑ j ∈ J, g j * pad J x j := Finset.sum_ite_mem_eq _ _
        _ = ∑ j : {j : Fin m // j ∈ J}, g j.val * pad J x j.val :=
          Finset.sum_subtype J (fun _ => Iff.rfl) _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          simp [pad, j.property]
    have padSq {m : ℕ} (J : Finset (Fin m)) (x : {j : Fin m // j ∈ J} → ℝ) :
        (∑ j : {j : Fin m // j ∈ J}, (x j)^2) = ∑ j, (pad J x j)^2 := by
      calc
        (∑ j : {j : Fin m // j ∈ J}, (x j)^2) =
            ∑ j : {j : Fin m // j ∈ J}, pad J x j.val * x j := by
          apply Finset.sum_congr rfl
          intro j _
          simp [pad, j.property, pow_two]
        _ = _ := by rw [padSum]; simp only [pow_two]
    have sum3 (m : ℕ) (hm : m = 3) (g : Fin m → ℝ) :
        (∑ j, g j) = g (Fin.cast hm.symm 0) + g (Fin.cast hm.symm 1) +
          g (Fin.cast hm.symm 2) := by
      subst m
      exact Fin.sum_univ_three g
    have sum1 (m : ℕ) (hm : m = 1) (g : Fin m → ℝ) :
        (∑ j, g j) = g (Fin.cast hm.symm 0) := by
      subst m
      exact Fin.sum_univ_one g
    have shear (c s t : ℝ) (hc : 0 ≤ c) :
        s^2 + (c*s+t)^2 ≤ (Real.exp (c/2))^2 * (s^2+t^2) := by
      let E := Real.exp (c/2)
      let d := E - E⁻¹
      have hE : 0 < E := Real.exp_pos _
      have h := Real.self_le_sinh_iff.mpr (show 0 ≤ c/2 by linarith)
      rw [Real.sinh, Complex.sinh, Complex.div_ofNat_re, Complex.sub_re,
        ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
        Complex.ofReal_re, Complex.ofReal_re, Real.exp_neg] at h
      have hcd : c ≤ d := by change c ≤ Real.exp (c/2) - (Real.exp (c/2))⁻¹; linarith
      have hd : 0 ≤ d := hc.trans hcd
      have hab : |c*s+t| ≤ d*|s|+|t| := by
        calc
          _ ≤ |c*s|+|t| := abs_add_le _ _
          _ ≤ _ := by
            rw [abs_mul, abs_of_nonneg hc]
            linarith [mul_le_mul_of_nonneg_right hcd (abs_nonneg s)]
      have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hab
      rw [sq_abs] at hsq
      have heq (u v : ℝ) : E^2 * (u^2+v^2) - (u^2+(d*u+v)^2) =
          (d/E)*(u-E*v)^2 := by
        dsimp [d]
        field_simp [ne_of_gt hE] <;> ring
      have hh : 0 ≤ E^2 * (|s|^2+|t|^2) - (|s|^2+(d*|s|+|t|)^2) := by
        rw [heq]
        positivity
      rw [sq_abs, sq_abs] at hh
      change s^2+(c*s+t)^2 ≤ E^2*(s^2+t^2)
      linarith
    have readout (c s t : ℝ) : (c*s+t)^2 ≤ (Real.exp (c^2/2))^2 * (s^2+t^2) := by
      have h := Real.add_one_le_exp (c^2)
      have he : Real.exp (c^2/2)^2 = Real.exp (c^2) := by
        rw [pow_two, ← Real.exp_add, show c^2/2 + c^2/2 = c^2 by ring]
      have h' : 1+c^2 ≤ Real.exp (c^2/2)^2 := by
        rw [he, add_comm]
        exact h
      calc
        (c*s+t)^2 ≤ (1+c^2)*(s^2+t^2) := by nlinarith [sq_nonneg (s-c*t)]
        _ ≤ _ := mul_le_mul_of_nonneg_right h' (by positivity)
    let B (k : ℕ) : ℝ := if k = 0 then Real.sqrt 2
      else if k = D then Real.exp (a D ^ 2 / 2) else Real.exp (a k / 2)
    have Bpos (k : ℕ) : 0 ≤ B k := by
      dsimp [B]
      split <;> positivity
    have padBound {m : ℕ} (I : Finset (Fin m)) (y : Fin m → ℝ) (i : Fin m) :
        (pad I (fun j => y j.val) i)^2 ≤ (y i)^2 := by
      by_cases hi : i ∈ I <;> simp [pad, hi, sq_nonneg]
    have out3 (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ D) (I : Finset (Fin (N.p k)))
        (hI : N.admissible k I) (y : Fin (N.p k) → ℝ) (r q : ℝ)
        (e0 : (y (Fin.cast (pH k hk hk').symm 0))^2 = r^2)
        (e1 : (y (Fin.cast (pH k hk hk').symm 1))^2 = r^2)
        (e2 : (y (Fin.cast (pH k hk hk').symm 2))^2 = q^2) :
        (∑ i, (pad I (fun j => y j.val) i)^2) ≤ r^2+q^2 := by
      rw [sum3 _ (pH k hk hk')]
      have h0 := padBound I y (Fin.cast (pH k hk hk').symm 0)
      have h1 := padBound I y (Fin.cast (pH k hk hk').symm 1)
      have h2 := padBound I y (Fin.cast (pH k hk hk').symm 2)
      rw [e0] at h0
      rw [e1] at h1
      rw [e2] at h2
      have he := nzH k hk hk' I hI
      by_cases hi : Fin.cast (pH k hk hk').symm (0 : Fin 3) ∈ I
      · have hi' : Fin.cast (pH k hk hk').symm (1 : Fin 3) ∉ I := fun h => he ⟨hi, h⟩
        simp only [pad, hi', dite_false, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
        exact add_le_add h0 h2
      · simp only [pad, hi, dite_false, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
        exact add_le_add h1 h2
    have subBound (k : Fin (D+1)) (I : Finset (Fin (N.p (k.val+1))))
        (J : Finset (Fin (N.p k.val))) (hI : N.admissible (k.val+1) I)
        (hJ : N.admissible k.val J) : N.submatrixNorm k I J ≤ B k.val := by
      classical
      unfold ReLUNet.submatrixNorm
      split
      · exact Bpos _
      · apply ContinuousLinearMap.opNorm_le_bound _ (Bpos _)
        intro x
        let M := (N.weight k).submatrix (fun i : {i // i ∈ I} => i.val)
          (fun j : {j // j ∈ J} => j.val)
        change ‖(Matrix.toEuclideanLin M) x‖ ≤ B k.val * ‖x‖
        apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Bpos _) (norm_nonneg _))).mp
        let U := pad J x.ofLp
        let y (i : Fin (N.p (k.val+1))) : ℝ := ∑ j, w k.val i.val j.val * U j
        have hy : ((Matrix.toEuclideanLin M) x).ofLp = fun i => y i.val := by
          rw [Matrix.ofLp_toEuclideanLin_apply]
          funext i
          exact padSum J x.ofLp (fun j => w k.val i.val.val j.val)
        have hex : (B k.val * ‖x‖)^2 = (B k.val)^2 * ‖x‖^2 := by ring
        rw [hex]
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, hy, padSq]
        change (∑ i, (pad I (fun j => y j.val) i)^2) ≤ (B k.val)^2 * ∑ j, (U j)^2
        by_cases hk0 : k.val = 0
        · have hcol : N.p k.val = 1 := hk0 ▸ p0
          let u := U (Fin.cast hcol.symm 0)
          have ey (i : Fin (N.p (k.val+1))) : (y i)^2 = u^2 := by
            unfold y
            rw [sum1 _ hcol]
            by_cases hi : i.val = 1 <;> simp [w, hk0, hi, u]
          have hle := out3 (k.val+1) (by omega) (by omega) I hI y u u (ey _) (ey _) (ey _)
          rw [sum1 _ hcol, show B k.val = Real.sqrt 2 by simp [B, hk0], Real.sq_sqrt (by norm_num)]
          change _ ≤ 2 * u^2
          linarith
        · have hkD : k.val ≤ D := by omega
          have hk1 : 1 ≤ k.val := by omega
          have hcol := pH k.val hk1 hkD
          let j0 := Fin.cast hcol.symm (0 : Fin 3)
          let j1 := Fin.cast hcol.symm (1 : Fin 3)
          let j2 := Fin.cast hcol.symm (2 : Fin 3)
          let s := U j0 + U j1
          let t := U j2
          have hm : U j0 = 0 ∨ U j1 = 0 := by
            have hh := nzH k.val hk1 hkD J hJ
            by_cases hj : j0 ∈ J
            · right
              have hj' : j1 ∉ J := fun h => hh ⟨hj, h⟩
              simp [U, pad, hj']
            · left
              simp [U, pad, hj]
          have hsq : (∑ j, (U j)^2) = s^2+t^2 := by
            rw [sum3 _ hcol]
            change (U j0)^2 + (U j1)^2 + (U j2)^2 = _
            rcases hm with he | he <;> simp [s, t, he]
          rw [hsq]
          have ey (i : Fin (N.p (k.val+1))) : y i =
              if k.val = D ∨ i.val = 2 then a k.val * s + t else
                if i.val = 0 then -s else s := by
            unfold y
            rw [sum3 _ hcol]
            change w k.val i.val 0 * U j0 + w k.val i.val 1 * U j1 +
              w k.val i.val 2 * U j2 = _
            by_cases he : k.val = D ∨ i.val = 2
            · rw [if_pos he]
              norm_num [w, hk0, he, s, t]
              ring
            · rw [if_neg he]
              have hd : k.val ≠ D := fun h => he (Or.inl h)
              have h2 : i.val ≠ 2 := fun h => he (Or.inr h)
              by_cases hi : i.val = 0 <;> norm_num [w, hk0, hd, h2, hi, s] <;> ring
          by_cases hk : k.val = D
          · have hout : N.p (k.val+1) = 1 := by simpa only [hk] using pOut
            have hz : D ≠ 0 := by omega
            rw [sum1 _ hout, show B k.val = Real.exp (a k.val ^ 2 / 2) by simp [B, hk, hz]]
            apply (padBound I y _).trans
            rw [ey, if_pos (Or.inl hk)]
            exact readout _ _ _
          · have hrow := pH (k.val+1) (by omega) (by omega)
            have e0 : (y (Fin.cast hrow.symm 0))^2 = s^2 := by
              rw [ey]
              change (if k.val = D ∨ (0 : ℕ) = 2 then a k.val * s+t else
                if (0 : ℕ) = 0 then -s else s)^2 = _
              norm_num [hk]
            have e1 : (y (Fin.cast hrow.symm 1))^2 = s^2 := by
              rw [ey]
              change (if k.val = D ∨ (1 : ℕ) = 2 then a k.val * s+t else
                if (1 : ℕ) = 0 then -s else s)^2 = _
              norm_num [hk]
            have e2 : (y (Fin.cast hrow.symm 2))^2 = (a k.val*s+t)^2 := by
              rw [ey]
              change (if k.val = D ∨ (2 : ℕ) = 2 then a k.val * s+t else
                if (2 : ℕ) = 0 then -s else s)^2 = _
              simp
            rw [show B k.val = Real.exp (a k.val / 2) by simp [B, hk0, hk]]
            exact (out3 _ (by omega) (by omega) I hI y s (a k.val*s+t) e0 e1 e2).trans
              (shear _ _ _ (aPos _).le)
    let E (k : Fin (D+1)) : Set ℝ := {z | ∃ I J, N.admissible (k.val+1) I ∧
      N.admissible k.val J ∧ z = N.submatrixNorm k I J}
    have upper (k : Fin (D+1)) : ∀ z ∈ E k, z ≤ B k.val := by
      rintro z ⟨I, J, hI, hJ, rfl⟩
      exact subBound k I J hI hJ
    have adm (k : ℕ) : ∃ I, N.admissible k I := by
      cases k with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ k =>
        by_cases hk : k < D
        · refine ⟨∅, ?_⟩
          simp [ReLUNet.admissible, hk]
        · exact ⟨Finset.univ, by simp [ReLUNet.admissible, hk]⟩
    have layer (k : Fin (D+1)) : 0 ≤ N.layerSSNP k ∧ N.layerSSNP k ≤ B k.val := by
      obtain ⟨I, hI⟩ := adm (k.val+1)
      obtain ⟨J, hJ⟩ := adm k.val
      have hm : N.submatrixNorm k I J ∈ E k := ⟨I, J, hI, hJ, rfl⟩
      have hnn : 0 ≤ N.submatrixNorm k I J := by
        unfold ReLUNet.submatrixNorm
        split <;> positivity
      change 0 ≤ sSup (E k) ∧ sSup (E k) ≤ B k.val
      exact ⟨hnn.trans (le_csSup ⟨B k.val, upper k⟩ hm), csSup_le ⟨_, hm⟩ (upper k)⟩
    have prodBound : N.ssnp ≤ ∏ k : Fin (D+1), B k.val := by
      unfold ReLUNet.ssnp
      exact Finset.prod_le_prod (fun k _ => (layer k).1) (fun k _ => (layer k).2)
    have prod_initial (n : ℕ) (hn : 1 ≤ n) (hnD : n ≤ D) :
        (∏ k ∈ Finset.range n, B k) = Real.sqrt 2 * Real.exp (1/2 - a n) := by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases h : n = 0
        · subst n
          rw [Finset.prod_range_one, a1]
          norm_num [B, Real.exp_zero]
        · have hpos : 1 ≤ n := by omega
          have hlt : n ≠ D := by omega
          rw [Finset.prod_range_succ, ih hpos (by omega), show B n = Real.exp (a n / 2) by simp [B, h, hlt],
            mul_assoc, ← Real.exp_add, aHalf]
          congr 2
          ring
    apply prodBound.trans_lt
    have hDz : D ≠ 0 := by omega
    rw [Fin.prod_univ_eq_prod_range, Finset.prod_range_succ, prod_initial D hD le_rfl,
      show B D = Real.exp (a D ^ 2 / 2) by simp [B, hDz], mul_assoc, ← Real.exp_add]
    have hsmall (n : ℕ) : a n ≤ 1 := by
      induction n with
      | zero => norm_num [a]
      | succ n ih => rw [aHalf]; linarith
    have ha : a D ^ 2 ≤ a D := by nlinarith [mul_nonneg (aPos D).le (sub_nonneg.mpr (hsmall D))]
    have hlt : 1/2 - a D + a D^2/2 < (1 : ℝ)/2 := by linarith [aPos D]
    apply (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    have hm (x : ℝ) : (Real.sqrt 2 * Real.exp x)^2 = 2 * Real.exp (x+x) := by
      calc
        _ = (Real.sqrt 2)^2 * (Real.exp x)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num), Real.exp_add, pow_two]
    rw [hm]
    have he := Real.exp_lt_exp.mpr (show
      (1/2 - a D + a D^2/2) + (1/2 - a D + a D^2/2) < 1 by linarith)
    linarith
  · intro t ht
    let f : ℕ → ℝ → ℝ := fun i t =>
      let r := Int.fract (t / a i)
      t ^ 2 + (a i) ^ 2 * r * (1 - r)
    let tent : ℕ → ℝ → ℝ := Nat.rec (motive := fun _ => ℝ → ℝ)
      (fun x => (1 : ℝ) / 2 - |x - (1 : ℝ) / 2|)
      (fun n prev x => a (n + 1) / 2 - |prev x - a (n + 1) / 2|)
    have href : (∀ i, 0 ≤ f i t) ∧ f 0 t = t ∧
        (∀ n, f (n+1) t = f n t - a (n+1) * tent n t) := by
      obtain ⟨_, hm, h0, hs⟩ := dyadic_square_refinement_8a1c7d28
      exact ⟨fun i => (hm i ht).1, h0 t ht, fun n => hs n t ht⟩
    change N.eval ![t] = f D t
    have sum3 (m : ℕ) (hm : m = 3) (g : Fin m → ℝ) :
        (∑ j, g j) = g (Fin.cast hm.symm 0) + g (Fin.cast hm.symm 1) +
          g (Fin.cast hm.symm 2) := by
      subst m
      exact Fin.sum_univ_three g
    have sum1 (m : ℕ) (hm : m = 1) (g : Fin m → ℝ) :
        (∑ j, g j) = g (Fin.cast hm.symm 0) := by
      subst m
      exact Fin.sum_univ_one g
    have maxabs (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
      rcases le_total 0 x with hx | hx
      · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx, add_zero]
      · rw [max_eq_right hx, max_eq_left (by linarith), abs_of_nonpos hx, zero_add]
    let H (n : ℕ) (hn : n + 1 ≤ D) (i : Fin 3) : ℝ :=
      N.hiddenEval ![t] (n + 1) hn (Fin.cast (pH (n+1) (by omega) hn).symm i)
    have H0 (i : Fin 3) : H 0 hD i = max (w 0 i.val 0 * t + b 0 i.val) 0 := by
      change max (N.affine ⟨0, by omega⟩ (N.hiddenEval ![t] 0 (by omega))
        (Fin.cast (pH 1 (by omega) hD).symm i)) 0 = _
      unfold ReLUNet.affine
      rw [sum1 _ p0]
      rfl
    have affineH (n : ℕ) (hn : n+1 ≤ D) (i : Fin (N.p (n+1+1))) :
        N.affine ⟨n+1, by omega⟩ (N.hiddenEval ![t] (n+1) hn) i =
          w (n+1) i.val 0 * H n hn 0 + w (n+1) i.val 1 * H n hn 1 +
          w (n+1) i.val 2 * H n hn 2 + b (n+1) i.val := by
      unfold ReLUNet.affine
      rw [sum3 _ (pH (n+1) (by omega) hn)]
      rfl
    have Hs (n : ℕ) (hn : n+2 ≤ D) (i : Fin 3) :
        H (n+1) hn i = max
          (w (n+1) i.val 0 * H n (by omega) 0 + w (n+1) i.val 1 * H n (by omega) 1 +
          w (n+1) i.val 2 * H n (by omega) 2 + b (n+1) i.val) 0 := by
      change max (N.affine ⟨n+1, by omega⟩ (N.hiddenEval ![t] (n+1) (by omega))
        (Fin.cast (pH (n+2) (by omega) hn).symm i)) 0 = _
      rw [affineH]
      rfl
    have hinv (n : ℕ) (hn : n + 1 ≤ D) :
        H n hn 0 + H n hn 1 = a (n+1) - tent n t ∧ H n hn 2 = f n t := by
      induction n with
      | zero =>
        rw [H0, H0, H0, href.2.1, a1]
        change max (1 * t + (-1)/2) 0 + max ((-1) * t + 1/2) 0 =
          1/2 - (1/2 - |t - 1/2|) ∧ max (1 * t + 0) 0 = t
        rw [show (1 : ℝ) * t + (-1)/2 = t - 1/2 by ring,
          show (-1 : ℝ) * t + 1/2 = -(t - 1/2) by ring, maxabs]
        exact ⟨by ring, by simpa using max_eq_left ht.1⟩
      | succ n ih =>
        obtain ⟨hs, hf⟩ := ih (by omega)
        have hk : n+1 ≠ D := by omega
        have u0 : H (n+1) hn 0 = max (tent n t - a (n+1)/2) 0 := by
          rw [Hs]
          congr 1
          norm_num [w, b, hk]
          linarith
        have u1 : H (n+1) hn 1 = max (-(tent n t - a (n+1)/2)) 0 := by
          rw [Hs]
          congr 1
          norm_num [w, b, hk]
          linarith
        refine ⟨?_, ?_⟩
        · rw [u0, u1, maxabs, aHalf (n+1)]
          change |tent n t - a (n+1)/2| =
            a (n+1)/2 - (a (n+1)/2 - |tent n t - a (n+1)/2|)
          ring
        · rw [Hs, ← max_eq_left (href.1 (n+1))]
          congr 1
          norm_num [w, b, hk, hf]
          rw [href.2.2 n]
          rw [← mul_add, hs]
          ring
    obtain ⟨n, rfln⟩ : ∃ n, D = n+1 := ⟨D-1, by omega⟩
    have hn : n+1 ≤ D := by omega
    obtain ⟨hs, hf⟩ := hinv n hn
    have e : ∀ (k : ℕ) (hk : k ≤ D) (he : k = n+1)
        (i : Fin (N.p (k+1))),
        N.affine ⟨k, by omega⟩ (N.hiddenEval ![t] k hk) i =
          w k i.val 0 * H n hn 0 + w k i.val 1 * H n hn 1 +
          w k i.val 2 * H n hn 2 + b k i.val := by
      intro k hk he i
      subst k
      exact affineH n hn i
    unfold ReLUNet.eval
    rw [e D le_rfl rfln]
    have hDz : D ≠ 0 := by omega
    norm_num [w, b, hDz, hf]
    rw [← mul_add, hs, rfln, href.2.2 n]
    ring
  /- @proof-region region.target-node.session.b82e718c97dd3ac0 end -/

end Statlib.Imported
