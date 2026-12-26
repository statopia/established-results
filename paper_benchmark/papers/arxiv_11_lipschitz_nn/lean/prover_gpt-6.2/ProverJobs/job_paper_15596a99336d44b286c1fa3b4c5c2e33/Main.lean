import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ExternalNodes.Node_c99e7e2873e2475ea060
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

lemma paper_15596a99336d44b286c1fa3b4c5c2e33 (d : ℕ) (hd : 0 < d) :
    ∃ A_d c_d : ℝ, 1 ≤ A_d ∧ 0 < c_d ∧
      ∀ (s : ℝ), (d : ℝ) / 2 + 1 < s →
        ∀ (J : ℕ), 0 < J →
          let K : ℕ := 2 ^ J
          let hK : 0 < K := pow_pos (by decide : 0 < (2 : ℕ)) J
          ∀ (f : UnitCube d → ℝ), f ∈ HolderClass d s 1 →
            ∀ (r : ℕ), 1 ≤ r → r ≤ min d (Nat.ceil s - 1) →
              ∀ (L : ℕ), A_d * (K : ℝ) ^ d ≤ (L : ℝ) →
                ∃ Phi : (Fin d → ℝ) → ℝ,
                  Phi ∈ SSNN d L (lowOrderW d) (lowOrderG d s) ∧
                    ∀ x : UnitCube d,
                      |Phi (fun j => (x j : ℝ)) - taylorCorrection hK r f x| ≤
                        (2 : ℝ) ^ (3 * d + 2) * (lowOrderN d : ℝ) *
                          Real.rpow (K : ℝ) (-(r : ℝ)) *
                          Real.rpow 2 (-c_d * (L : ℝ) / ((J : ℝ) + 2) ^ (d - 1))
:= by
  /- @proof-region region.root.60a3793782f7 begin -/
  have hG (s : ℝ) : 0 < lowOrderG d s := by
    unfold lowOrderG
    split <;> positivity
  have hJbound (J : ℕ) (hJ : 0 < J) : J + 2 ≤ 2 * 2 ^ J := by
    induction J with
    | zero => omega
    | succ J ih =>
      rw [pow_succ]
      by_cases h : J = 0
      · subst J
        decide
      · have hh := ih (by omega)
        omega
  let md := lowOrderM d
  let b := Nat.ceil (Real.logb 2 (90 * ((2.1 : ℝ) ^ md - 1)))
  have hProduct (D : ℕ) (hD : 1 ≤ D) :
      ∃ P : ReLUNet (2 * d) (md * (D + b) + 1),
        (∀ k : Fin (md * (D + b) + 1 + 2), P.p k.val ≤ 20 * d) ∧
        P.ssnp ≤ (6 * Real.sqrt (2 * Real.exp 1)) ^ md ∧
        (∀ z : UnitCube (2 * d), P.eval (fun j => (z j : ℝ)) ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ z : UnitCube (2 * d),
          |P.eval (fun j => (z j : ℝ)) - (∏ j : Fin (2 * d), (z j : ℝ))| ≤
            Real.rpow 2 (-(2 * (D : ℝ))) := by
    have hext := _root_.PaperProofTasks.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.Statlib.Imported.paper_5cbf54c33f7b48a6aa1cd03f24959f2d
      (2 * d) (by omega)
    obtain ⟨phi, hp, hprop⟩ := hext.2 (D + b) (by omega)
    obtain ⟨_, _, N, hW, hN, rfl⟩ := hp
    change ∀ z : UnitCube (2 * d), _ at hprop
    have hmd : Nat.ceil (Real.logb 2 ((2 * d : ℕ) : ℝ)) = md := by
      dsimp [md, lowOrderM]
      push_cast
      rfl
    let H := Nat.ceil (Real.logb 2 ((2 * d : ℕ) : ℝ)) * (D + b)
    let N' : ReLUNet (2 * d) H := ⟨N.p, N.inputWidth, N.outputWidth,
      N.positiveWidth, N.weight, N.bias⟩
    have hW' (k : Fin (H + 2)) : N'.p k.val ≤ 20 * d := by
      simpa only [← Nat.mul_assoc, show 10 * 2 = (20 : ℕ) by decide, N'] using hW k
    have hEval (z : Fin (2 * d) → ℝ) : N'.eval z = N.eval z := by
      have hh (k : ℕ) (hk : k ≤ H) : N'.hiddenEval z k hk = N.hiddenEval z k hk := by
        induction k with
        | zero => rfl
        | succ k ih =>
          funext i
          simp only [ReLUNet.hiddenEval]
          let k' : Fin (H + 1) := ⟨k, by omega⟩
          change max (N.affine k' (N'.hiddenEval z k (by omega)) i) 0 =
            max (N.affine k' (N.hiddenEval z k (by omega)) i) 0
          rw [ih]
      let k' : Fin (H + 1) := ⟨H, by omega⟩
      change N.affine k' (N'.hiddenEval z H le_rfl) (Fin.cast N.outputWidth.symm 0) = _
      rw [hh]
      rfl
    have hSplit : N'.ssnp = N.ssnp := by
      unfold ReLUNet.ssnp
      congr 1
      funext k
      unfold ReLUNet.layerSSNP
      congr 1
      ext a
      change (∃ I J, N'.admissible (k.val + 1) I ∧ N'.admissible k.val J ∧
        a = N'.submatrixNorm k I J) ↔
        (∃ I J, N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧ a = N.submatrixNorm k I J)
      have hadm (i : ℕ) (I : Finset (Fin (N.p i))) :
          N'.admissible i I ↔ N.admissible i I := by
        cases i <;> rfl
      have hsub (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))) :
          N'.submatrixNorm k I J = N.submatrixNorm k I J := by rfl
      constructor <;> rintro ⟨I, J, hi, hj, ha⟩
      · exact ⟨I, J, (hadm _ _).mp hi, (hadm _ _).mp hj, ha.trans (hsub I J)⟩
      · exact ⟨I, J, (hadm _ _).mpr hi, (hadm _ _).mpr hj, ha.trans (hsub I J).symm⟩
    obtain ⟨P, hPW, hPN, hPE⟩ := scalar_network_depth_padding_bf45c078 (2 * d) H (H + 1)
      (20 * d) (by omega) N' hW' 0 (fun z => by rw [hEval]; exact (hprop z).2.1.1)
    have hDepth : H + 1 = md * (D + b) + 1 := by dsimp [H]; rw [hmd]
    rw [← hDepth]
    rw [hSplit] at hPN
    refine ⟨P, hPW, hPN.trans ?_, ?_, ?_⟩
    · apply hN.trans
      rw [hmd]
      gcongr
      have hp : 0 ≤ Real.sqrt (2 * Real.exp 1) := by positivity
      linarith
    · intro z
      rw [hPE z, hEval]
      exact (hprop z).2.1
    · intro z
      rw [hPE z, hEval]
      refine (hprop z).1.trans ?_
      rw [hmd]
      have hm : 1 ≤ md := by
        have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
        have hh : (1 : ℝ) ≤ Real.logb 2 (2 * (d : ℝ)) := by
          apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2
          rw [Real.rpow_one]
          linarith
        exact Nat.succ_le_iff.mpr (Nat.ceil_pos.mpr (by linarith : 0 < Real.logb 2 (2 * (d : ℝ))))
      let y : ℝ := 90 * ((2.1 : ℝ) ^ md - 1)
      have hy1 : 1 ≤ y := by
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2.1) hm
        norm_num at hh
        dsimp [y]
        linarith
      have hyb : y ≤ (2 : ℝ) ^ (b : ℝ) :=
        (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < y)).1 (Nat.le_ceil _)
      have hcoeff : 6 * ((2 : ℝ) ^ md - 1) ≤ (2 : ℝ) ^ (2 * (b : ℝ)) := by
        have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 2.1) md
        have hyb' := hyb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (show (b : ℝ) ≤ 2 * (b : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) b]))
        apply le_trans _ hyb'
        dsimp [y]
        have hp : 1 ≤ (2.1 : ℝ) ^ md := one_le_pow₀ (by norm_num)
        linarith
      change 6 * ((2 : ℝ) ^ md - 1) * (2 : ℝ) ^ (-((2 : ℤ) * ((D + b : ℕ) : ℤ))) ≤
        (2 : ℝ) ^ (-(2 * (D : ℝ)))
      rw [← Real.rpow_intCast]
      push_cast
      rw [show -(2 * ((D : ℝ) + (b : ℝ))) = -(2 * (b : ℝ)) + -(2 * (D : ℝ)) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← mul_assoc,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ ((2 : ℝ) ^ (2 * (b : ℝ)) * ((2 : ℝ) ^ (2 * (b : ℝ)))⁻¹) *
              (2 : ℝ) ^ (-(2 * (D : ℝ))) := by gcongr
        _ = _ := by rw [mul_inv_cancel₀ (by positivity), one_mul]
  have hAux : ∃ B : ℕ, 1 ≤ B ∧
      ∀ (s : ℝ), (d : ℝ) / 2 + 1 < s →
      ∀ (J : ℕ), 0 < J →
      ∀ (f : UnitCube d → ℝ), f ∈ HolderClass d s 1 →
      ∀ (r : ℕ), 1 ≤ r → r ≤ min d (Nat.ceil s - 1) →
      ∀ (M : ℕ), 1 ≤ M →
      ∃ (H : ℕ) (N : ReLUNet d H),
        H ≤ B * (2 ^ J) ^ d + B * (J + 2) ^ (d - 1) * (M + 1) ∧
        (∀ k : Fin (H + 2), N.p k.val ≤ lowOrderW d) ∧
        N.ssnp ≤ lowOrderG d s ∧
        ∀ x : UnitCube d,
          |N.eval (fun j => (x j : ℝ)) -
            taylorCorrection (pow_pos (by decide : 0 < (2 : ℕ)) J) r f x| ≤
            (2 : ℝ) ^ (3 * d) * (lowOrderN d : ℝ) *
              (((2 ^ J : ℕ) : ℝ)⁻¹) ^ r * Real.rpow 2 (-(2 * (M : ℝ))) := by
    by_cases hd1 : d = 1
    · subst d
      refine ⟨12, by decide, ?_⟩
      intro s hs J hJ f hf r hr hrle M hM
      have he : r = 1 := by have := le_trans hrle (min_le_left _ _); omega
      subst r
      have hm : md = 1 := by
        change Nat.ceil (Real.logb 2 (2 * ((1 : ℕ) : ℝ))) = 1
        have hlog : Real.logb 2 2 = 1 := by
          calc
            _ = Real.logb 2 ((2 : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]
            _ = _ := Real.logb_rpow (by norm_num) (by norm_num)
        norm_num [hlog]
      have hb : b = 7 := by
        dsimp [b]
        rw [hm]
        norm_num only [pow_one, show 90 * ((2.1 : ℝ) - 1) = 99 by norm_num]
        apply le_antisymm
        · apply Nat.ceil_le.mpr
          apply (Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)).2
          rw [Real.rpow_natCast]
          norm_num
        · by_contra! h
          have hh : Nat.ceil (Real.logb 2 (99 : ℝ)) ≤ 6 := by omega
          have hh := (Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)).1 (Nat.ceil_le.mp hh)
          rw [Real.rpow_natCast] at hh
          norm_num at hh
      have hP := hProduct M hM
      rw [show md * (M + b) + 1 = M + 8 by rw [hm, hb]; omega] at hP
      rw [hm, pow_one] at hP
      obtain ⟨P, hPW, hPN, hPR, hPE⟩ := hP
      have hs' : (3 : ℝ) / 2 < s := by norm_num at hs; linarith
      obtain ⟨H, N, _, hH, hW, hN, hE⟩ :=
        one_dimensional_taylor_scan_4bab367a s hs' J M hJ hM f hf P hPW hPN hPR hPE
      refine ⟨H, N, ?_, fun k => (hW k).trans (by decide), ?_, ?_⟩
      · simp only [Nat.sub_self, pow_zero, pow_one, mul_one]
        omega
      · simpa [lowOrderG] using hN
      · intro x
        refine (hE x).trans ?_
        norm_num [lowOrderN]
        have hh : 0 ≤ (((2 : ℝ) ^ J)⁻¹) * (2 : ℝ) ^ (-(2 * (M : ℝ))) := by positivity
        change (((2 : ℝ) ^ J)⁻¹) * (2 : ℝ) ^ (-(2 * (M : ℝ))) ≤ _
        linarith
    · classical
      have hd2 : 2 ≤ d := by omega
      let T := 2 ^ d * lowOrderN d
      let B := 1 + T * ((6 * d + 4) * 2 ^ d + md * (d - 1) * 2 ^ d + md * (b + 1) + 2)
      refine ⟨B, by dsimp [B]; omega, ?_⟩
      intro s hs J hJ f hf r hr hrle M hM
      let K : ℕ := 2 ^ J
      let h := TaylorDyadic.mesh J
      let S := (J + 2) ^ (d - 1)
      let E := (d - 1) * (J + 1)
      let D := M + E
      let Pdepth := md * (D + b) + 1
      have hD : 1 ≤ D := by dsimp [D]; omega
      have hK : 0 < K := by dsimp [K]; positivity
      have hpos : 0 < h := by dsimp [h, TaylorDyadic.mesh]; positivity
      have hmesh : h = (K : ℝ)⁻¹ := by dsimp [h, K, TaylorDyadic.mesh]; norm_cast
      have hJsmall : J + 2 ≤ 2 ^ (J + 1) := by rw [pow_succ, mul_comm]; exact hJbound J hJ
      have hSpow : S ≤ 2 ^ E := by
        dsimp [S, E]
        rw [mul_comm (d - 1), pow_mul]
        gcongr
      let F : Finset (Fin d → Fin (r + 1)) := Finset.univ.filter (fun w => (∑ j, (w j).val) = r)
      let A := {w // w ∈ F}
      let α (w : A) : Fin d → ℕ := fun i => (w.val i).val
      have hα (w : A) : (∑ i, α w i) = r := (Finset.mem_filter.mp w.property).2
      let I := Σ w : A, TaylorDyadic.Parity (α w) × TaylorDyadic.Group (α w) J
      let g (w : A) (y : UnitCube d) := multiPartial (α w) f y / (∏ i : Fin d, ((α w i).factorial : ℝ))
      let U (j : I) (x : UnitCube d) := TaylorDyadic.component (g j.1) j.2.1 j.2.2 x
      let δ (j : I) := TaylorDyadic.groupMax (g j.1) j.2.1 j.2.2
      let a (j : I) := ∏ l : j.2.2.1,
        Real.rpow (TaylorDyadic.mesh (j.2.2.2.1 l).val) (lowOrderKappa d s)
      let cells (j : I) := K ^ Fintype.card (TaylorDyadic.Active (α j.1)) *
        (∏ l : j.2.2.1, (2 : ℕ) ^ (j.2.2.2.1 l).val)
      let I' := {j : I // 0 < δ j}
      have ha (j : I) : 0 < a j := by
        dsimp [a]
        apply Finset.prod_pos
        intro i hi
        apply Real.rpow_pos_of_pos _
        unfold TaylorDyadic.mesh
        positivity
      have hExact (x : UnitCube d) :
          taylorCorrection (pow_pos (by decide : 0 < (2 : ℕ)) J) r f x = ∑ j : I, U j x := by
        unfold taylorCorrection
        change (∑ w ∈ F, taylorMultiTerm _ (fun i => (w i).val) f x) = _
        rw [Finset.sum_subtype F (fun _ => Iff.rfl), Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro w hw
        change taylorMultiTerm _ (α w) f x = _
        rw [taylor_dyadic_factorization_8bd81ce9 d J hJ (α w) f x]
        symm
        exact Fintype.sum_prod_type (fun j : TaylorDyadic.Parity (α w) × TaylorDyadic.Group (α w) J => U ⟨w, j⟩ x)
      have hPartition (w : A) : Fintype.card (TaylorDyadic.Active (α w)) +
          Fintype.card (TaylorDyadic.Inactive (α w)) = d := by
        let e : TaylorDyadic.Inactive (α w) ≃ {i : Fin d // ¬ 0 < α w i} :=
          { toFun := fun i => ⟨i.val, by have := i.property; omega⟩
            invFun := fun i => ⟨i.val, Nat.eq_zero_of_not_pos i.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let e' := Equiv.sumCompl (fun i : Fin d => 0 < α w i)
        rw [Fintype.card_congr e, ← Fintype.card_sum]
        simpa only [Fintype.card_fin] using Fintype.card_congr e'
      have hInactive (w : A) : Fintype.card (TaylorDyadic.Inactive (α w)) ≤ d - 1 := by
        have hq : 0 < Fintype.card (TaylorDyadic.Active (α w)) := by
          have hsome : ∃ i : Fin d, 0 < α w i := by
            by_contra! hz
            have hz' (i : Fin d) : α w i = 0 := Nat.eq_zero_of_not_pos (fun hi => by have hh := hz i; omega)
            have hh := hα w
            simp only [hz', Finset.sum_const_zero] at hh
            omega
          obtain ⟨i, hi⟩ := hsome
          exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
        have := hPartition w
        omega
      have hg (w : A) (y : UnitCube d) : |g w y| ≤ 1 := by
        have hb := (hf.1 (α w) (by rw [hα]; exact hrle.trans (min_le_right _ _))).2 y
        have hfct : 1 ≤ ∏ i : Fin d, ((α w i).factorial : ℝ) := by
          calc
            1 = ∏ _i : Fin d, (1 : ℝ) := by simp
            _ ≤ _ := Finset.prod_le_prod (by intros; norm_num) (fun i _ => by
              exact_mod_cast (show 1 ≤ (α w i).factorial by have := Nat.factorial_pos (α w i); omega))
        dsimp [g]
        rw [abs_div, abs_of_pos (by linarith : 0 < ∏ i : Fin d, ((α w i).factorial : ℝ))]
        exact (div_le_one (by linarith)).2 (hb.trans hfct)
      have hδ (j : I) : δ j ≤ (2 : ℝ) ^ d := by
        let q := Fintype.card (TaylorDyadic.Active (α j.1))
        let p := j.2.2.1.card
        have hqp : q + p ≤ d := by
          have hp := Finset.card_le_univ j.2.2.1
          have hpart := hPartition j.1
          dsimp [q, p]
          omega
        have hact (k : TaylorDyadic.Active (α j.1) → Fin (2 ^ J))
            (z : TaylorDyadic.Inactive (α j.1) → Set.Icc (0 : ℝ) 1) :
            |TaylorDyadic.activeCoefficient J (g j.1) j.2.1 k z| ≤ (2 : ℝ) ^ q := by
          unfold TaylorDyadic.activeCoefficient
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc
            _ ≤ ∑ _nu : TaylorDyadic.Active (α j.1) → Fin 2, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro nu hnu
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              exact hg j.1 _
            _ = _ := by simp [q, Fintype.card_pi, Finset.prod_const]
        let v : Fin 3 → ℝ := fun t => if t = 1 then 1 else -1 / 2
        have hv : (∑ t : Fin 3, |v t|) = 2 := by
          rw [Fin.sum_univ_three]
          norm_num [v, show (2 : Fin 3) ≠ 1 by decide]
        dsimp [δ, TaylorDyadic.groupMax]
        haveI : Nonempty (TaylorDyadic.Cells j.2.2) := ⟨⟨fun _ => ⟨0, by positivity⟩,
          fun l => ⟨0, by positivity⟩⟩⟩
        apply csSup_le (by exact ⟨_, ⟨Classical.choice inferInstance, rfl⟩⟩)
        rintro _ ⟨kb, rfl⟩
        unfold TaylorDyadic.groupCoefficient
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ nu : j.2.2.1 → Fin 3, (∏ l : j.2.2.1, |v (nu l)|) * (2 : ℝ) ^ q := by
            apply Finset.sum_le_sum
            intro nu hnu
            rw [abs_mul, Finset.abs_prod]
            exact mul_le_mul_of_nonneg_left (hact _ _) (Finset.prod_nonneg (by intros; positivity))
          _ = (2 : ℝ) ^ p * (2 : ℝ) ^ q := by
            rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : j.2.2.1) (t : Fin 3) => |v t|)]
            simp only [hv, Finset.prod_const, Finset.card_univ, Fintype.card_coe, p]
          _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hZero (j : I) (hj : ¬ 0 < δ j) (x : UnitCube d) : U j x = 0 := by
        have hc (kb : TaylorDyadic.Cells j.2.2) : TaylorDyadic.groupCoefficient (g j.1) j.2.1 j.2.2 kb = 0 := by
          apply abs_eq_zero.mp
          refine le_antisymm (?_ : |TaylorDyadic.groupCoefficient (g j.1) j.2.1 j.2.2 kb| ≤ 0) (abs_nonneg _)
          apply le_trans _ (le_of_not_gt hj)
          dsimp [δ, TaylorDyadic.groupMax]
          exact le_csSup (Set.finite_range _).bddAbove ⟨kb, rfl⟩
        simp [U, TaylorDyadic.component, hc]
      have hp (j : I) : j.2.2.1.card ≤ d := by
        refine (Finset.card_le_univ _).trans ?_
        simpa only [Fintype.card_fin] using
          (Fintype.card_le_of_injective (fun i : TaylorDyadic.Inactive (α j.1) => i.val) Subtype.val_injective)
      have hParity (w : A) : Fintype.card (TaylorDyadic.Parity (α w)) ≤ 2 ^ d := by
        refine (Fintype.card_subtype_le _).trans ?_
        rw [Fintype.card_fun, Fintype.card_fin]
        apply pow_le_pow_right₀ (by decide)
        have hh := hPartition w
        omega
      have hA : Fintype.card A ≤ lowOrderN d := by
        let v (w : A) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (α w)
        let emb (w : A) : Sym (Fin d) r := Sym.mk (Finsupp.toMultiset (v w)) (by
          rw [Finsupp.card_toMultiset]
          exact (Finsupp.equivFunOnFinite_symm_sum (α w)).trans (hα w))
        have he : Function.Injective emb := by
          intro w w' hh
          have hh' := congrArg Sym.toMultiset hh
          change Finsupp.toMultiset (v w) = Finsupp.toMultiset (v w') at hh'
          have h := congrArg Multiset.toFinsupp hh'
          simp only [Finsupp.toMultiset_toFinsupp] at h
          have hfun : α w = α w' := Finsupp.equivFunOnFinite.symm.injective h
          apply Subtype.ext
          funext i
          exact Fin.ext (congrFun hfun i)
        have hrd := hrle.trans (min_le_left _ _)
        calc
          _ ≤ Fintype.card (Sym (Fin d) r) := Fintype.card_le_of_injective emb he
          _ = (d + r - 1).choose r := by rw [Sym.card_sym_fin_eq_multichoose, Nat.multichoose_eq]
          _ = (d + r - 1).choose (d - 1) := by
            rw [← Nat.choose_symm (show r ≤ d + r - 1 by omega), show d + r - 1 - r = d - 1 by omega]
          _ ≤ lowOrderN d := Nat.choose_le_choose _ (by omega)
      let groupE (w : A) : TaylorDyadic.Group (α w) J ≃
          (TaylorDyadic.Inactive (α w) → Fin J ⊕ Fin 2) :=
        { toFun := fun lam i => if hi : i ∈ lam.1 then Sum.inl (lam.2.1 ⟨i, hi⟩) else Sum.inr (lam.2.2 ⟨i, hi⟩)
          invFun := fun u =>
            let S' := Finset.univ.filter (fun i => (u i).isLeft)
            ⟨S', (fun i => Sum.elim id (fun _ => ⟨0, hJ⟩) (u i.val)),
              (fun i => Sum.elim (fun _ => 0) id (u i.val))⟩
          left_inv := by
            rintro ⟨S', lev, bit⟩
            have hS' : (Finset.univ.filter (fun i : TaylorDyadic.Inactive (α w) =>
                (if hi : i ∈ S' then Sum.inl (lev ⟨i, hi⟩) else Sum.inr (bit ⟨i, hi⟩) : Fin J ⊕ Fin 2).isLeft)) = S' := by
              ext i
              by_cases hi : i ∈ S' <;> simp [hi]
            let u : TaylorDyadic.Inactive (α w) → Fin J ⊕ Fin 2 := fun i =>
              if hi : i ∈ S' then Sum.inl (lev ⟨i, hi⟩) else Sum.inr (bit ⟨i, hi⟩)
            let F' (S'' : Finset (TaylorDyadic.Inactive (α w))) : TaylorDyadic.Group (α w) J :=
              ⟨S'', (fun i => Sum.elim id (fun _ => ⟨0, hJ⟩) (u i.val)),
                (fun i => Sum.elim (fun _ => 0) id (u i.val))⟩
            change F' (Finset.univ.filter (fun i => (u i).isLeft)) = _
            rw [show (Finset.univ.filter (fun i => (u i).isLeft)) = S' from hS']
            have hpair : (F' S').2 = (lev, bit) := by
              apply Prod.ext <;> funext i
              · simp [F', u, i.property]
              · simp [F', u, i.property]
            exact Sigma.ext (show (F' S').1 = S' from rfl) (heq_of_eq hpair)
          right_inv := by
            intro u
            funext i
            cases hui : u i <;> simp [hui] }
      have hGroup (w : A) : Fintype.card (TaylorDyadic.Group (α w) J) ≤ S := by
        rw [Fintype.card_congr (groupE w), Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        exact pow_le_pow_right₀ (by omega) (hInactive w)
      let R := (T : ℝ) * lowOrderQ d s ^ (d - 1)
      have hCard : Fintype.card I ≤ T * S := by
        dsimp [I]
        rw [Fintype.card_sigma]
        calc
          _ ≤ ∑ _w : A, 2 ^ d * S := by
            apply Finset.sum_le_sum
            intro w hw
            rw [Fintype.card_prod]
            exact Nat.mul_le_mul (hParity w) (hGroup w)
          _ = Fintype.card A * (2 ^ d * S) := by simp
          _ ≤ T * S := by
            dsimp [T]
            rw [show 2 ^ d * lowOrderN d * S = lowOrderN d * (2 ^ d * S) by ring]
            exact Nat.mul_le_mul_right _ hA
      have hPairSum {X : Type} [CommSemiring X] [PartialOrder X] [IsOrderedRing X] [CharZero X]
          (v : I → X) (C : X)
          (hv : ∀ (w : A) (η : TaylorDyadic.Parity (α w)),
            (∑ lam : TaylorDyadic.Group (α w) J, v ⟨w, η, lam⟩) ≤ C)
          (hC : 0 ≤ C) : (∑ j : I, v j) ≤ (T : X) * C := by
        change (∑ j : Σ w : A, TaylorDyadic.Parity (α w) × TaylorDyadic.Group (α w) J, v j) ≤ _
        rw [Fintype.sum_sigma]
        calc
          _ ≤ ∑ _w : A, (2 ^ d : ℕ) * C := by
            apply Finset.sum_le_sum
            intro w hw
            rw [Fintype.sum_prod_type]
            calc
              _ ≤ ∑ _η : TaylorDyadic.Parity (α w), C := Finset.sum_le_sum (fun η _ => hv w η)
              _ ≤ _ := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hParity w)) hC
          _ ≤ _ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hmul : Fintype.card A * 2 ^ d ≤ T := by
              dsimp [T]
              rw [mul_comm]
              exact Nat.mul_le_mul_left _ hA
            rw [← mul_assoc, ← Nat.cast_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmul) hC
      have hGroupSum {X : Type} [CommSemiring X] (w : A) (v : Fin J → X) :
          (∑ lam : TaylorDyadic.Group (α w) J, ∏ l : lam.1, v (lam.2.1 l)) =
            ((∑ l : Fin J, v l) + 2) ^ Fintype.card (TaylorDyadic.Inactive (α w)) := by
        let wgt : Fin J ⊕ Fin 2 → X := Sum.elim v (fun _ => 1)
        calc
          _ = ∑ u : TaylorDyadic.Inactive (α w) → Fin J ⊕ Fin 2, ∏ i, wgt (u i) := by
            apply Fintype.sum_equiv (groupE w)
            intro lam
            trans ∏ i ∈ lam.1, wgt (groupE w lam i)
            · rw [Finset.prod_subtype lam.1 (fun _ => Iff.rfl)]
              apply Finset.prod_congr rfl
              intro i _
              simp [groupE, wgt, i.property]
            · apply Finset.prod_subset (fun _ _ => Finset.mem_univ _)
              intro i _ hi
              simp [groupE, wgt, hi]
          _ = _ := by
            rw [← Fintype.prod_sum (fun (_ : TaylorDyadic.Inactive (α w)) i => wgt i)]
            simp [Fintype.sum_sum_type, wgt, Finset.prod_const]
      have hCells : (∑ j : I, cells j) ≤ T * 2 ^ d * K ^ d := by
        have hh := hPairSum cells (2 ^ d * K ^ d) (by
          intro w η
          change (∑ lam : TaylorDyadic.Group (α w) J,
            K ^ Fintype.card (TaylorDyadic.Active (α w)) * ∏ l : lam.1, 2 ^ (lam.2.1 l).val) ≤ _
          rw [← Finset.mul_sum, hGroupSum w (fun l => (2 : ℕ) ^ l.val)]
          rw [Fin.sum_univ_eq_sum_range (fun l => (2 : ℕ) ^ l), Nat.geomSum_eq (by decide : 2 ≤ 2)]
          change K ^ Fintype.card (TaylorDyadic.Active (α w)) *
            ((K - 1) / 1 + 2) ^ Fintype.card (TaylorDyadic.Inactive (α w)) ≤ _
          have hpart := hPartition w
          rw [Nat.div_one]
          calc
            _ ≤ K ^ Fintype.card (TaylorDyadic.Active (α w)) *
                (2 * K) ^ Fintype.card (TaylorDyadic.Inactive (α w)) := by gcongr <;> omega
            _ ≤ _ := by
              rw [mul_pow, ← mul_assoc, mul_comm (K ^ _), mul_assoc, ← pow_add, hpart]
              exact Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide) (by omega))) (Nat.zero_le _)
        simpa only [Nat.cast_id, mul_assoc] using hh
      have hScale : (∑ j : I, a j) ≤ R := by
        have hκ : 0 < lowOrderKappa d s := by
          unfold lowOrderKappa
          exact lt_min (by norm_num) (div_pos (by linarith) (by positivity))
        let t := (2 : ℝ) ^ (-lowOrderKappa d s)
        have ht0 : 0 < t := by dsimp [t]; positivity
        have ht1 : t < 1 := by
          dsimp [t]
          calc
            _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
            _ = _ := by simp
        have hQ : lowOrderQ d s = 2 + (1 - t)⁻¹ := rfl
        have hQ1 : 1 ≤ lowOrderQ d s := by
          rw [hQ]
          have := inv_nonneg.mpr (sub_nonneg.mpr ht1.le)
          linarith
        apply hPairSum a (lowOrderQ d s ^ (d - 1)) _ (by positivity)
        intro w η
        change (∑ lam : TaylorDyadic.Group (α w) J, ∏ l : lam.1,
          Real.rpow (TaylorDyadic.mesh (lam.2.1 l).val) (lowOrderKappa d s)) ≤ _
        rw [hGroupSum w (fun l => Real.rpow (TaylorDyadic.mesh l.val) (lowOrderKappa d s))]
        have he (l : Fin J) : Real.rpow (TaylorDyadic.mesh l.val) (lowOrderKappa d s) = t ^ l.val := by
          dsimp [t, TaylorDyadic.mesh]
          change (((2 : ℝ) ^ l.val)⁻¹) ^ lowOrderKappa d s = _
          rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-lowOrderKappa d s)), ← Real.rpow_mul (by norm_num)]
          congr 1
          ring
        simp only [he]
        have hg : (∑ l : Fin J, t ^ l.val) ≤ (1 - t)⁻¹ := by
          rw [Fin.sum_univ_eq_sum_range]
          rw [← one_div]
          apply (le_div_iff₀ (show 0 < 1 - t by linarith)).2
          rw [geom_sum_mul_neg]
          linarith [pow_nonneg ht0.le J]
        calc
          _ ≤ lowOrderQ d s ^ Fintype.card (TaylorDyadic.Inactive (α w)) := by
            rw [hQ]
            apply pow_le_pow_left₀
            · exact add_nonneg (Finset.sum_nonneg (fun _ _ => pow_nonneg ht0.le _)) (by norm_num)
            · linarith
          _ ≤ _ := pow_le_pow_right₀ hQ1 (hInactive w)
      obtain ⟨P, hPW, hPN, hPR, hPE⟩ := hProduct D hD
      have hPE' (z : UnitCube (2 * d)) :
          |P.eval (fun i => (z i : ℝ)) - (∏ i : Fin (2 * d), (z i : ℝ))| ≤ ((2 : ℝ) ^ (2 * D))⁻¹ := by
        refine (hPE z).trans_eq ?_
        change (2 : ℝ) ^ (-(2 * (D : ℝ))) = _
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        norm_cast
      have hBranches (j : I') := grouped_taylor_network_80cc1188 d J hd2 hJ s hs f hf r hr hrle
        (α j.val.1) (hα j.val.1) j.val.2.1 j.val.2.2 D hD j.property P hPW hPN hPR hPE'
      let n := Fintype.card I'
      let e := (Fintype.equivFin I').symm
      have hRestrict {X : Type} [AddCommMonoid X] [PartialOrder X] [AddLeftMono X]
          (v : I → X) (hv : ∀ j, 0 ≤ v j) : (∑ j : Fin n, v (e j).val) ≤ ∑ j : I, v j := by
        rw [Equiv.sum_comp e (fun j : I' => v j.val)]
        rw [← Finset.sum_subtype (Finset.univ.filter (fun j : I => 0 < δ j)) (by simp) v]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun j _ => Finset.mem_univ j) (fun j _ _ => hv j)
      have hn : n ≤ T * S := (Fintype.card_subtype_le _).trans hCard
      choose H N hH hDepth hW hSplit hBound hErr using hBranches
      let W := lowOrderW d - d - 1
      have hWidth : 2 * d + 1 ≤ lowOrderW d := by
        unfold lowOrderW
        omega
      have hR : 0 ≤ R := (Finset.sum_nonneg (fun j _ => (ha j).le)).trans hScale
      have hGBase : 0 < lowOrderGBase d := by
        have hd' : (0 : ℝ) < d := by exact_mod_cast hd
        unfold lowOrderGBase
        have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((d : ℝ) / 2)
        positivity
      obtain ⟨L, P', hL, hPW', hPS, hPE', _⟩ := scaled_serial_accumulation_ae628231 d W n
        (lowOrderGBase d) R ((4 : ℝ) ^ d) (by omega) (by dsimp [W]; omega) (by dsimp [W]; omega)
        hGBase hR (by positivity) (fun i => H (e i)) (fun i => N (e i)) (fun i => a (e i).val)
        (fun i => hH (e i)) (fun i => hW (e i)) (fun i => hSplit (e i))
        (fun i => (ha (e i).val).le) ((hRestrict a (fun j => (ha j).le)).trans hScale) (fun i => hBound (e i))
      refine ⟨L, P', ?_, ?_, ?_, ?_⟩
      · have hL' : L ≤ (6 * d + 4) * (T * 2 ^ d * K ^ d) + (T * S) * (Pdepth + 1) := by
          apply hL.trans
          calc
            _ ≤ ∑ j : Fin n, ((6 * d + 4) * cells (e j).val + (Pdepth + 1)) := by
              apply Finset.sum_le_sum
              intro j _
              exact Nat.add_le_add_right (hDepth (e j)) 1 |>.trans_eq (by ring)
            _ = (6 * d + 4) * (∑ j : Fin n, cells (e j).val) + n * (Pdepth + 1) := by
              simp [Finset.sum_add_distrib, Finset.mul_sum, n]
            _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ ((hRestrict cells (fun _ => Nat.zero_le _)).trans hCells))
              (Nat.mul_le_mul_right _ hn)
        have hSE : S * (J + 1) ≤ 2 ^ d * K ^ d := by
          calc
            _ ≤ (J + 2) ^ d := by
              have hp : d - 1 + 1 = d := by omega
              rw [← hp, pow_add, pow_one]
              exact Nat.mul_le_mul_left _ (by omega)
            _ ≤ _ := by rw [← mul_pow]; gcongr; exact hJbound J hJ
        have hP : Pdepth + 1 ≤ (md * (b + 1) + 2) * (M + 1) + md * (d - 1) * (J + 1) := by
          dsimp [Pdepth, D, E]
          calc
            _ = md * (M + b) + 2 + md * (d - 1) * (J + 1) := by ring
            _ ≤ _ := by
              apply Nat.add_le_add_right
              calc
                _ ≤ md * ((b + 1) * (M + 1)) + 2 * (M + 1) := by
                  apply Nat.add_le_add
                  · apply Nat.mul_le_mul_left
                    rw [add_mul, mul_add, one_mul, mul_one]
                    omega
                  · omega
                _ = _ := by ring
        apply hL'.trans
        calc
          _ ≤ (6 * d + 4) * (T * 2 ^ d * K ^ d) + (T * S) *
              ((md * (b + 1) + 2) * (M + 1) + md * (d - 1) * (J + 1)) := by gcongr
          _ = (6 * d + 4) * (T * 2 ^ d * K ^ d) + T * md * (d - 1) * (S * (J + 1)) +
              T * (md * (b + 1) + 2) * S * (M + 1) := by ring
          _ ≤ (6 * d + 4) * (T * 2 ^ d * K ^ d) + T * md * (d - 1) * (2 ^ d * K ^ d) +
              T * (md * (b + 1) + 2) * S * (M + 1) := by gcongr
          _ ≤ B * K ^ d + B * S * (M + 1) := by
            dsimp [B]
            nlinarith only [Nat.zero_le (K ^ d), Nat.zero_le (S * (M + 1)),
              Nat.zero_le (T * (md * (b + 1) + 2) * K ^ d),
              Nat.zero_le (T * ((6 * d + 4) * 2 ^ d + md * (d - 1) * 2 ^ d) * S * (M + 1))]
      · intro k
        exact (hPW' k).trans (by dsimp [W]; omega)
      · refine hPS.trans_eq ?_
        simp only [lowOrderG, if_neg hd1, R, T]
        push_cast
        congr 1
        ring
      · intro x
        have hSumU : (∑ j : Fin n, U (e j).val x) = ∑ j : I, U j x := by
          rw [Equiv.sum_comp e (fun j : I' => U j.val x)]
          rw [← Finset.sum_subtype (Finset.univ.filter (fun j : I => 0 < δ j)) (by simp) (fun j => U j x),
            Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : 0 < δ j
          · rw [if_pos hj]
          · rw [if_neg hj, hZero j hj x]
        let ε := ((2 : ℝ) ^ (2 * D))⁻¹
        let C := (2 : ℝ) ^ d * h ^ r * (2 : ℝ) ^ d * ε
        have hBranchErr (j : Fin n) :
            |a (e j).val * (N (e j)).eval (fun i => (x i : ℝ)) - U (e j).val x| ≤ C := by
          let u := (e j).val
          have hnz := ne_of_gt (ha u)
          have heq : a u * ((N (e j)).eval (fun i => (x i : ℝ)) - U u x / a u) =
              a u * (N (e j)).eval (fun i => (x i : ℝ)) - U u x := by
            rw [mul_sub, mul_div_cancel₀ _ hnz]
          change |a u * (N (e j)).eval (fun i => (x i : ℝ)) - U u x| ≤ C
          rw [← heq, abs_mul, abs_of_pos (ha u)]
          have hh := mul_le_mul_of_nonneg_left (hErr (e j) x) (ha u).le
          change a u * |(N (e j)).eval (fun i => (x i : ℝ)) - U u x / a u| ≤
            a u * ((2 : ℝ) ^ u.2.2.1.card * h ^ r * δ u * ε / a u) at hh
          rw [mul_div_cancel₀ _ hnz] at hh
          apply hh.trans
          dsimp [C]
          have hpp : (2 : ℝ) ^ u.2.2.1.card ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (hp u)
          have hδ0 : 0 ≤ δ u := (e j).property.le
          gcongr
          exact hδ u
        have hSC : (S : ℝ) * ε ≤ Real.rpow 2 (-(2 * (M : ℝ))) := by
          have hSreal : (S : ℝ) ≤ (2 : ℝ) ^ (2 * E) := by
            exact_mod_cast hSpow.trans (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (show E ≤ 2 * E by omega))
          have he : Real.rpow 2 (-(2 * (M : ℝ))) = ((2 : ℝ) ^ (2 * M))⁻¹ := by
            change (2 : ℝ) ^ (-(2 * (M : ℝ))) = _
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            norm_cast
          rw [he]
          dsimp [ε, D]
          rw [Nat.mul_add, pow_add, mul_inv]
          calc
            _ = ((S : ℝ) * ((2 : ℝ) ^ (2 * E))⁻¹) * ((2 : ℝ) ^ (2 * M))⁻¹ := by ring
            _ ≤ 1 * ((2 : ℝ) ^ (2 * M))⁻¹ := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [← div_eq_mul_inv]
              exact (div_le_one (by positivity)).2 hSreal
            _ = _ := one_mul _
        rw [hPE' x, hExact x, ← hSumU, ← Finset.sum_sub_distrib]
        calc
          _ ≤ ∑ j : Fin n, |a (e j).val * (N (e j)).eval (fun i => (x i : ℝ)) - U (e j).val x| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, C := Finset.sum_le_sum (fun j _ => hBranchErr j)
          _ = (n : ℝ) * C := by simp
          _ ≤ (T : ℝ) * (S : ℝ) * C := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
            dsimp [C, ε]
            positivity
          _ = (2 : ℝ) ^ (3 * d) * (lowOrderN d : ℝ) * h ^ r * ((S : ℝ) * ε) := by
            dsimp [C, T]
            push_cast
            rw [show 3 * d = d + d + d by omega, pow_add, pow_add]
            ring
          _ ≤ _ := by
            change (2 : ℝ) ^ (3 * d) * (lowOrderN d : ℝ) * h ^ r * ((S : ℝ) * ε) ≤
              (2 : ℝ) ^ (3 * d) * (lowOrderN d : ℝ) * ((K : ℝ)⁻¹) ^ r * Real.rpow 2 (-(2 * (M : ℝ)))
            rw [← hmesh]
            exact mul_le_mul_of_nonneg_left hSC (by positivity)
  obtain ⟨B, hB, hAux⟩ := hAux
  refine ⟨2 * (B : ℝ) * (1 + (2 : ℝ) ^ (d - 1)), (B : ℝ)⁻¹, ?_, by positivity, ?_⟩
  · have hb : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hp : 0 ≤ (2 : ℝ) ^ (d - 1) := by positivity
    nlinarith
  intro s hs J hJ K hK f hf r hr hrle L hL
  let S : ℝ := ((J : ℝ) + 2) ^ (d - 1)
  have hS : 0 < S := by dsimp [S]; positivity
  have hBr : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hKone : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hJS : (J : ℝ) + 2 ≤ 2 * (K : ℝ) := by
    exact_mod_cast hJbound J hJ
  have hSK : S ≤ (2 : ℝ) ^ (d - 1) * (K : ℝ) ^ d := by
    calc
      S ≤ (2 * (K : ℝ)) ^ (d - 1) := by
        dsimp [S]
        gcongr
      _ ≤ (2 : ℝ) ^ (d - 1) * (K : ℝ) ^ d := by
        rw [mul_pow]
        gcongr <;> omega
  have hBudget : 2 * ((B : ℝ) * (K : ℝ) ^ d + (B : ℝ) * S) ≤ (L : ℝ) := by
    calc
      _ ≤ 2 * ((B : ℝ) * (K : ℝ) ^ d + (B : ℝ) * ((2 : ℝ) ^ (d - 1) * (K : ℝ) ^ d)) := by gcongr
      _ = (2 * (B : ℝ) * (1 + (2 : ℝ) ^ (d - 1))) * (K : ℝ) ^ d := by ring
      _ ≤ _ := hL
  have hDen : 0 < 2 * (B : ℝ) * S := by positivity
  have hLpos : (0 : ℝ) < L := by nlinarith [mul_pos hBr hS, mul_pos hBr (pow_pos hKr d)]
  let u := (L : ℝ) / (2 * (B : ℝ) * S)
  have hu : 1 ≤ u := by
    dsimp [u]
    apply (le_div_iff₀ hDen).2
    nlinarith [mul_pos hBr (pow_pos hKr d)]
  let M := Nat.floor u
  have hM : 1 ≤ M := Nat.le_floor (by simpa using hu)
  have hMu : (M : ℝ) ≤ u := Nat.floor_le (by linarith)
  have huM : u < (M : ℝ) + 1 := Nat.lt_floor_add_one u
  obtain ⟨H, N, hH, hW, hN, hErr⟩ := hAux s hs J hJ f hf r hr hrle M hM
  have hHr : (H : ℝ) ≤ (B : ℝ) * (K : ℝ) ^ d + (B : ℝ) * S * ((M : ℝ) + 1) := by
    dsimp [S, K]
    exact_mod_cast hH
  have hProd : 2 * (B : ℝ) * S * (M : ℝ) ≤ (L : ℝ) := by
    have := (le_div_iff₀ hDen).1 hMu
    calc
      _ = (M : ℝ) * (2 * (B : ℝ) * S) := by ring
      _ ≤ _ := this
  have hHL : H ≤ L := by
    exact_mod_cast (show (H : ℝ) ≤ (L : ℝ) by linarith [hHr, hProd, hBudget])
  have hLower : ∃ a : ℝ, ∀ x : UnitCube d, a ≤ N.eval (fun j => (x j : ℝ)) := by
    have hc : ∀ (k : ℕ) (hk : k ≤ H) (i : Fin (N.p k)),
        Continuous (fun x : UnitCube d => N.hiddenEval (fun j => (x j : ℝ)) k hk i) := by
      intro k
      induction k with
      | zero =>
        intro hk i
        change Continuous (fun x : UnitCube d => (x (Fin.cast N.inputWidth i) : ℝ))
        exact continuous_subtype_val.comp (by fun_prop)
      | succ k ih =>
        intro hk i
        rw [show (fun x : UnitCube d => N.hiddenEval (fun j => (x j : ℝ)) (k + 1) hk i) =
            (fun x : UnitCube d => max (N.affine ⟨k, by omega⟩
              (N.hiddenEval (fun j => (x j : ℝ)) k (by omega)) i) 0) by rfl]
        unfold ReLUNet.affine
        apply Continuous.max _ continuous_const
        have hh (j : Fin (N.p k)) : Continuous (fun x : UnitCube d =>
            N.hiddenEval (fun l => (x l : ℝ)) k (by omega) j) := ih (by omega) j
        have hh' (j : Fin (N.p k)) : Continuous (fun x : UnitCube d =>
            N.weight (⟨k, by omega⟩ : Fin (H + 1)) i j *
              N.hiddenEval (fun l => (x l : ℝ)) k (by omega) j) :=
          continuous_const.mul (hh j)
        fun_prop
    have hcont : Continuous (fun x : UnitCube d => N.eval (fun j => (x j : ℝ))) := by
      unfold ReLUNet.eval ReLUNet.affine
      have hh := hc H le_rfl
      fun_prop
    have hcompact := isCompact_univ.image hcont
    rw [Set.image_univ] at hcompact
    obtain ⟨a, ha⟩ := hcompact.bddBelow
    exact ⟨a, fun x => ha ⟨x, rfl⟩⟩
  obtain ⟨a, ha⟩ := hLower
  obtain ⟨P, hPW, hPN, hPE⟩ := scalar_network_depth_padding_bf45c078 d H L (lowOrderW d) hHL N hW a ha
  refine ⟨P.eval, ⟨by exact_mod_cast hLpos, hG s, P, hPW, hPN.trans hN, rfl⟩, ?_⟩
  intro x
  rw [hPE x]
  have hMesh : Real.rpow (K : ℝ) (-(r : ℝ)) = ((K : ℝ)⁻¹) ^ r := by
    change (K : ℝ) ^ (-(r : ℝ)) = _
    rw [Real.rpow_neg hKr.le, Real.rpow_natCast, inv_pow]
  have hExponent : -(2 * (M : ℝ)) ≤ 2 + (-(B : ℝ)⁻¹ * (L : ℝ) / S) := by
    have he : -(B : ℝ)⁻¹ * (L : ℝ) / S = -2 * u := by
      dsimp [u]
      field_simp [ne_of_gt hBr, ne_of_gt hS]
      <;> ring
    rw [he]
    linarith
  have hExp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hExponent
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hExp
  have hFour : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    calc
      _ = (2 : ℝ) ^ ((2 : ℕ) : ℝ) := by norm_num
      _ = (2 : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ _
      _ = _ := by norm_num
  rw [hFour] at hExp
  rw [hMesh, pow_add]
  calc
    _ ≤ (2 : ℝ) ^ (3 * d) * (lowOrderN d : ℝ) * ((K : ℝ)⁻¹) ^ r *
        Real.rpow 2 (-(2 * (M : ℝ))) := hErr x
    _ ≤ (2 : ℝ) ^ (3 * d) * (lowOrderN d : ℝ) * ((K : ℝ)⁻¹) ^ r *
        (4 * Real.rpow 2 (-(B : ℝ)⁻¹ * (L : ℝ) / S)) := by
      gcongr
      exact hExp
    _ = _ := by dsimp [S]; ring
  /- @proof-region region.root.60a3793782f7 end -/

end

end Statlib.Imported
