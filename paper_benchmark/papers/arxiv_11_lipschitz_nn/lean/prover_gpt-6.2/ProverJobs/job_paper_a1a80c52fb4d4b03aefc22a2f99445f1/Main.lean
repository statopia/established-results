import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

lemma paper_a1a80c52fb4d4b03aefc22a2f99445f1 (d : ℕ) (hd : 0 < d) :
    ∃ (A c : ℝ), 1 ≤ A ∧ 0 < c ∧
      ∀ (s : ℝ), (d : ℝ) / 2 + 1 < s →
        ∃ (C G0 : ℝ), 0 < C ∧ 1 ≤ G0 ∧
          ∀ (J : ℕ), 0 < J →
            let K : ℕ := 2 ^ J
            ∀ (f : UnitCube d → ℝ), f ∈ HolderClass d s 1 →
              ∀ (L : ℕ), A * (K : ℝ) ^ d ≤ (L : ℝ) →
                ∃ Phi : (Fin d → ℝ) → ℝ,
                  Phi ∈ SSNN d L (12 * d * 2 ^ d) G0 ∧
                    ∀ x : UnitCube d,
                      |Phi (fun j => (x j : ℝ)) - zerothInterpolant K f x| ≤
                        C * Real.rpow 2 (-c * (L : ℝ) / ((J : ℝ) + 1) ^ d)
:= by
  /- @proof-region region.root.37623e2450ee begin -/
  let toVec : ∀ {n D}, HolderApprox.ReLUNet n D → VectorReLUNet n 1 D :=
    fun N => ⟨N.p, N.inputWidth, N.outputWidth, N.positiveWidth, N.weight, N.bias⟩
  let toScalar : ∀ {n D}, VectorReLUNet n 1 D → HolderApprox.ReLUNet n D :=
    fun N => ⟨N.p, N.inputWidth, N.outputWidth, N.positiveWidth, N.weight, N.bias⟩
  have evalVec {n D} (N : HolderApprox.ReLUNet n D) (x : Fin n → ℝ) :
      (toVec N).eval x 0 = N.eval x := by
    have h : ∀ k (hk : k ≤ D), (toVec N).hiddenEval x k hk = N.hiddenEval x k hk := by
      intro k
      induction k with
      | zero => intro hk; rfl
      | succ k ih =>
        intro hk
        rw [VectorReLUNet.hiddenEval, HolderApprox.ReLUNet.hiddenEval]
        simp only [ih]
        rfl
    unfold VectorReLUNet.eval HolderApprox.ReLUNet.eval
    rw [h]
    rfl
  have evalScalar {n D} (N : VectorReLUNet n 1 D) (x : Fin n → ℝ) :
      (toScalar N).eval x = N.eval x 0 := (evalVec (toScalar N) x).symm
  have ssnpVec {n D} (N : HolderApprox.ReLUNet n D) : (toVec N).ssnp = N.ssnp := by
    unfold VectorReLUNet.ssnp HolderApprox.ReLUNet.ssnp
    congr 1
    funext k
    unfold VectorReLUNet.layerSSNP HolderApprox.ReLUNet.layerSSNP
    congr 1
    ext a
    change (∃ I J, (toVec N).admissible (k.val + 1) I ∧ (toVec N).admissible k.val J ∧
      a = (toVec N).submatrixNorm k I J) ↔
      (∃ I J, N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧
      a = N.submatrixNorm k I J)
    have ha (l : ℕ) (I : Finset (Fin (N.p l))) : (toVec N).admissible l I ↔ N.admissible l I := by
      cases l <;> rfl
    simp only [ha, VectorReLUNet.submatrixNorm, HolderApprox.ReLUNet.submatrixNorm, toVec]
  have pad : ∀ {n D W} (N : VectorReLUNet n 1 D), N.width ≤ W →
      (∃ b : ℝ, ∀ x : UnitCube n, b ≤ N.eval (fun i => (x i : ℝ)) 0) →
      ∀ q : ℕ, ∃ P : VectorReLUNet n 1 (D + q),
        P.width ≤ W ∧ P.ssnp ≤ N.ssnp ∧
        ∀ x : UnitCube n, P.eval (fun i => (x i : ℝ)) 0 = N.eval (fun i => (x i : ℝ)) 0 := by
    intro n D W N hW hb q
    obtain ⟨b, hb⟩ := hb
    exact vector_accumulator_network_operations_63615159.2.2.1 n D W N b hW hb q
  have mem_net {n D W} {G : ℝ} (N : VectorReLUNet n 1 D)
      (hD : 0 < D) (hG : 0 < G) (hW : N.width ≤ W) (hN : N.ssnp ≤ G) :
      (toScalar N).eval ∈ SSNN n D W G := by
    refine ⟨hD, hG, toScalar N, ?_, ?_, rfl⟩
    swap
    · rw [← ssnpVec]; exact hN
    intro k
    exact (Finset.le_sup (f := fun k : Fin (D + 2) => N.p k.val) (Finset.mem_univ k)).trans hW
  have holder_bound {n : ℕ} {s : ℝ} {f : UnitCube n → ℝ} (hf : f ∈ HolderClass n s 1) :
      ∀ x : UnitCube n, |f x| ≤ 1 := by
    have h := hf.1 (fun _ => 0) (by simp)
    have hn (l : List (Fin n)) : l.flatMap (fun _ => ([] : List (Fin n))) = [] := by
      induction l <;> simp_all
    simpa [multiPartial, partialIndices, iteratedPartial, hn] using h.2
  by_cases hdim : d = 1
  · subst d
    refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
    intro s hs
    have hs' : (3 : ℝ) / 2 < s := by norm_num at hs; linarith
    obtain ⟨G, hG, existsNet⟩ := exact_interval_interpolant_122111f8 s hs'
    refine ⟨1, G, by norm_num, hG, ?_⟩
    intro J hJ K f hf L hL
    obtain ⟨N, hW, hN, hEval⟩ := existsNet J hJ f hf
    change HolderApprox.ReLUNet 1 (2 * K - 2) at N
    have hdepth : 2 * K - 2 ≤ L := by
      have h : 2 * K ≤ L := by
        have : (2 : ℝ) * (K : ℝ) ≤ L := by simpa only [pow_one] using hL
        exact_mod_cast this
      omega
    have hLpos : 0 < L := by
      have hK : 0 < K := by dsimp [K]; positivity
      have hL' : (2 : ℝ) * (K : ℝ) ≤ L := by simpa only [pow_one] using hL
      exact_mod_cast ((by positivity : (0 : ℝ) < 2 * (K : ℝ)).trans_le hL')
    have hlower : ∃ b : ℝ, ∀ x : UnitCube 1, b ≤ (toVec N).eval (fun i => (x i : ℝ)) 0 := by
      refine ⟨- (K + 1 : ℝ), ?_⟩
      intro x
      rw [evalVec, hEval]
      change - (K + 1 : ℝ) ≤ ∑ tau : Fin 1 → Fin (K + 1), tensorHat tau x * f (gridVertex tau)
      have hh (tau : Fin 1 → Fin (K + 1)) : 0 ≤ tensorHat tau x ∧ tensorHat tau x ≤ 1 := by
        simp only [tensorHat, Fin.prod_univ_one]
        exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith [abs_nonneg ((K : ℝ) * (x 0 : ℝ) - (tau 0).val)])⟩
      calc
        - (K + 1 : ℝ) = ∑ _tau : Fin 1 → Fin (K + 1), (-1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun tau _ => by
          calc
            -1 ≤ -(tensorHat tau x) := neg_le_neg (hh tau).2
            _ = tensorHat tau x * (-1) := by ring
            _ ≤ tensorHat tau x * f (gridVertex tau) :=
              mul_le_mul_of_nonneg_left (neg_le_of_abs_le (holder_bound hf _)) (hh tau).1)
    obtain ⟨P, hPW, hPN, hPE⟩ := pad (toVec N) (W := 10)
      (Finset.sup_le (fun k _ => hW k)) hlower (L - (2 * K - 2))
    have heq : 2 * K - 2 + (L - (2 * K - 2)) = L := by omega
    let Q : VectorReLUNet 1 1 L := heq ▸ P
    have hQ : Q.width ≤ 10 ∧ Q.ssnp ≤ (toVec N).ssnp ∧
        ∀ x : UnitCube 1, Q.eval (fun i => (x i : ℝ)) 0 = (toVec N).eval (fun i => (x i : ℝ)) 0 := by
      dsimp [Q]
      generalize 2 * K - 2 + (L - (2 * K - 2)) = v at P hPW hPN hPE heq
      subst L
      exact ⟨hPW, hPN, hPE⟩
    refine ⟨(toScalar Q).eval, mem_net Q hLpos (by linarith) (hQ.1.trans (by norm_num))
      (hQ.2.1.trans ((ssnpVec N).trans_le hN)), ?_⟩
    intro x
    rw [evalScalar, hQ.2.2, evalVec, hEval, sub_self, abs_zero, one_mul]
    exact Real.rpow_nonneg (by norm_num) _
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨B, hB, branch⟩ := interpolation_product_branches_e694362d d hd2
    obtain ⟨H, hH, tensorData⟩ := dyadic_tensor_defect_data_61837bf6 d hd2
    let T : ℝ := 2 * (B + 1)
    have hT : 1 ≤ T := by dsimp [T]; linarith
    have hTp : 0 < T := by linarith
    refine ⟨4 * T, 1 / T, by linarith, by positivity, ?_⟩
    intro s hs
    obtain ⟨V, hV, data⟩ := tensorData s hs
    obtain ⟨G, hG, branches⟩ := branch H hH
    let W : ℕ := 12 * d * 2 ^ d
    let Gamma : ℝ := (1 + G) * Real.exp (G * V)
    have hGamma : 1 ≤ Gamma := by
      dsimp [Gamma]
      have hh := Real.add_one_le_exp (G * V)
      have hp : 0 ≤ G * V := mul_nonneg (by linarith) hV.le
      nlinarith [mul_nonneg (show 0 ≤ G by linarith) (Real.exp_pos (G * V)).le]
    let C0 : ℝ := B * (1 + V)
    have hC0 : 0 < C0 := mul_pos (by linarith) (by linarith)
    refine ⟨4 * C0, Gamma, by positivity, hGamma, ?_⟩
    intro J hJ K f hf L hL
    let N : ℕ := (J + 1) ^ d
    have hNpos : 0 < N := by dsimp [N]; positivity
    have hKpos : 0 < K := by dsimp [K]; positivity
    have powBound (j : ℕ) : j + 1 ≤ (2 : ℕ) ^ j := by
      induction j with
      | zero => norm_num
      | succ j ih =>
        have hp : 0 < (2 : ℕ) ^ j := by positivity
        rw [pow_succ]
        omega
    have hNK : N ≤ K ^ d := Nat.pow_le_pow_left (powBound J) _
    have hNK' : (N : ℝ) ≤ (K : ℝ) ^ d := by exact_mod_cast hNK
    have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hKreal : (0 : ℝ) < (K : ℝ) ^ d := by positivity
    have hRpos : (0 : ℝ) < 2 * T * N := by positivity
    let z : ℝ := (L : ℝ) / (2 * T * N)
    have hz : 1 ≤ z := by
      apply (le_div_iff₀ hRpos).2
      nlinarith [mul_le_mul_of_nonneg_left hNK' hTp.le]
    let M := ⌊z⌋₊
    have hM : 1 ≤ M := Nat.le_floor (by simpa using hz)
    have hMz : (M : ℝ) ≤ z := Nat.floor_le (by linarith)
    have hzM : z < (M : ℝ) + 1 := Nat.lt_floor_add_one z
    let rate : ℝ := Real.rpow 2 (-(2 * (M : ℝ)))
    have hrate₀ : 0 ≤ rate := Real.rpow_nonneg (by norm_num) _
    have hrate₁ : rate ≤ 1 := by
      calc
        rate ≤ Real.rpow 2 (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr (by positivity))
        _ = 1 := by simp
    have hBudget : T * ((K : ℝ) ^ d + (N : ℝ) * ((M : ℝ) + 1)) ≤ L := by
      have hm := (le_div_iff₀ hRpos).1 hMz
      nlinarith [mul_le_mul_of_nonneg_left hNK' hTp.le]
    have hBuild : ∃ (D : ℕ) (P : VectorReLUNet d 1 D),
        (D : ℝ) ≤ T * ((K : ℝ) ^ d + (N : ℝ) * ((M : ℝ) + 1)) ∧
        P.width ≤ W ∧ P.ssnp ≤ Gamma ∧
        (∃ b : ℝ, ∀ x : UnitCube d, b ≤ P.eval (fun i => (x i : ℝ)) 0) ∧
        ∀ x : UnitCube d,
          |P.eval (fun i => (x i : ℝ)) 0 - zerothInterpolant K f x| ≤ C0 * rate := by
      classical
      have dat := data J hJ f hf
      extract_lets Detail r active Inactive k h qCount Cell Boundary weight node point coeff dStar rho tent U zeta kappa c E theta at dat
      obtain ⟨hDecomp, hU, hSum, hEst⟩ := dat
      have hCorner (e : Fin 2) (t : Set.Icc (0 : ℝ) 1) :
          max 0 (1 - |(1 : ℝ) * (t : ℝ) - (e.val : ℝ)|) = rho e (t : ℝ) := by
        fin_cases e
        · simp only [rho, Fin.isValue, Nat.cast_zero]
          change max 0 (1 - |1 * (t : ℝ) - 0|) = 1 - (t : ℝ)
          rw [one_mul, sub_zero, abs_of_nonneg t.property.1, max_eq_right (sub_nonneg.mpr t.property.2)]
        · have hne : (1 : Fin 2) ≠ 0 := by decide
          change max 0 (1 - |1 * (t : ℝ) - ((1 : ℕ) : ℝ)|) = rho 1 (t : ℝ)
          simp only [rho, if_neg hne, Nat.cast_one]
          rw [one_mul, abs_of_nonpos (sub_nonpos.mpr t.property.2), show 1 - -((t : ℝ) - 1) = t by ring,
            max_eq_right t.property.1]
      let F0 := zerothInterpolant 1 f
      have hF0 (x : UnitCube d) : F0 x =
          ∑ eps : Fin d → Fin 2, f (gridVertex (K := 1) eps) * ∏ i : Fin d, rho (eps i) (x i : ℝ) := by
        unfold F0 zerothInterpolant tensorHat
        norm_cast
        apply Finset.sum_congr rfl
        intro eps _
        rw [mul_comm]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        exact hCorner (eps i) (x i)
      have hrho₀ (e : Fin 2) (t : Set.Icc (0 : ℝ) 1) : 0 ≤ rho e (t : ℝ) := by
        change 0 ≤ if e = 0 then 1 - (t : ℝ) else (t : ℝ)
        split
        · exact sub_nonneg.mpr t.property.2
        · exact t.property.1
      have hF0b (x : UnitCube d) : |F0 x| ≤ 1 := by
        rw [hF0]
        calc
          _ ≤ ∑ eps : Fin d → Fin 2, |f (gridVertex (K := 1) eps) * ∏ i : Fin d, rho (eps i) (x i : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ eps : Fin d → Fin 2, ∏ i : Fin d, rho (eps i) (x i : ℝ) := by
            apply Finset.sum_le_sum
            intro eps heps
            have hp := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hrho₀ (eps i) (x i))
            rw [abs_mul, abs_of_nonneg hp]
            simpa using mul_le_mul_of_nonneg_right (holder_bound hf (gridVertex (K := 1) eps)) hp
          _ = 1 := by
            have hp := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (Fin 2)))
              (fun i e => rho e (x i : ℝ))
            rw [Fintype.piFinset_univ] at hp
            rw [← hp]
            apply Finset.prod_eq_one
            intro i hi
            simp [Fin.sum_univ_two, rho]
      have hApprox0 : ∃ (D0 : ℕ) (phi0 : (Fin d → ℝ) → ℝ),
          (D0 : ℝ) ≤ B * ((M : ℝ) + 1) ∧ phi0 ∈ SSNN d D0 (11 * d * 2 ^ d) G ∧
          ∀ x : UnitCube d, |phi0 (fun i => (x i : ℝ)) - F0 x| ≤ B * rate := by
        obtain ⟨D0, phi0, hD0, hmem, he⟩ := (branches M hM).1
          (fun e => f (gridVertex (K := 1) e)) (fun e => holder_bound hf _)
        exact ⟨D0, phi0, hD0, hmem, fun x => by rw [hF0]; exact he x⟩
      have hk (lam : Detail) (q : Fin (r lam)) : 0 < k lam q := by dsimp [k]; positivity
      have hh (lam : Detail) (q : Fin (r lam)) : 0 < h lam q := by
        change 0 < 1 / (k lam q : ℝ)
        exact div_pos (by norm_num) (by exact_mod_cast hk lam q)
      have hc (lam : Detail) : 0 < c lam := by
        change 0 < ∏ q : Fin (r lam), (h lam q).rpow kappa
        exact Finset.prod_pos (fun q _ => Real.rpow_pos_of_pos (hh lam q) _)
      have htheta (lam : Detail) : theta lam ≤ 1 := by
        have hzeta : 0 ≤ zeta := by
          dsimp only [zeta]
          exact mul_nonneg (by norm_num) (le_min (by norm_num) (div_nonneg (by linarith) (by positivity)))
        change (∏ q : Fin (r lam), (h lam q).rpow (2 * (zeta - kappa))) ≤ 1
        apply Finset.prod_le_one
        · exact fun q _ => Real.rpow_nonneg (hh lam q).le _
        · intro q _
          apply Real.rpow_le_one (hh lam q).le
          · change 1 / (k lam q : ℝ) ≤ 1
            exact (div_le_one₀ (by exact_mod_cast hk lam q)).2 (by exact_mod_cast hk lam q)
          · dsimp only [kappa]; linarith
      have hStar (lam : Detail) : 0 ≤ dStar lam := (abs_nonneg _).trans (hU lam (fun _ => ⟨0, by simp⟩))
      let W0 := 11 * d * 2 ^ d
      let a (lam : Detail) := if 0 < dStar lam then c lam else 0
      have ha (lam : Detail) : 0 ≤ a lam := by dsimp only [a]; split <;> linarith [hc lam]
      have hac (lam : Detail) : a lam ≤ c lam := by dsimp only [a]; split <;> linarith [hc lam]
      have hDetail : ∀ lam : Detail, ∃ (D : ℕ) (phi : (Fin d → ℝ) → ℝ),
          (D : ℝ) ≤ B * ((qCount lam : ℝ) + ((M : ℝ) + 1)) ∧
          (0 < dStar lam → phi ∈ SSNN d D W0 G) ∧
          (¬ 0 < dStar lam → D = 0) ∧
          ∀ x : UnitCube d, |a lam * phi (fun i => (x i : ℝ)) - U lam x| ≤ B * dStar lam * rate := by
        intro lam
        by_cases hp : 0 < dStar lam
        · let b (eps : Boundary lam) (v : Cell lam) := coeff lam eps v / c lam
          have hb (eps : Boundary lam) (v : Cell lam) : |b eps v| ≤ E lam := by
            change |coeff lam eps v / c lam| ≤ dStar lam / c lam
            rw [abs_div, abs_of_pos (hc lam)]
            apply div_le_div_of_nonneg_right _ (hc lam).le
            exact le_ciSup (Finite.bddAbove_range (fun p : Boundary lam × Cell lam => |coeff lam p.1 p.2|)) (eps, v)
          have hEp : 0 < E lam := div_pos hp (hc lam)
          have hab := hEst lam
          have hsq (q : Fin (r lam)) : (qCount lam : ℝ) * E lam ^ (2 : ℕ) / h lam q ^ (2 : ℕ) ≤ H :=
            (hab.2.1 q).trans (by simpa using mul_le_mul_of_nonneg_left (htheta lam) (show 0 ≤ H by linarith))
          have hgeom (q : Fin (r lam)) (hq : 1 ≤ q.val) :
              E lam / (Real.rpow (h lam q) (3 / 2 : ℝ) / 2) ≤ H := hab.2.2 (by omega) q hq
          obtain ⟨D, phi, hD, hm, he⟩ := (branches M hM).2 lam.1.val lam.1.property
            (k lam) (hk lam) (E lam) b hEp hb hab.1 hsq hgeom
          refine ⟨D, phi, hD, fun _ => hm, fun hbad => (hbad hp).elim, ?_⟩
          intro x
          have unfoldU : c lam * (∑ eps : Boundary lam,
              (∏ i : Inactive lam, rho (eps i) (x i.val : ℝ)) *
                ∑ v : Cell lam, b eps v * ∏ q : Fin (r lam),
                  tent lam q (v q) (x (active lam q).val : ℝ)) = U lam x := by
            dsimp only [U]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro eps _
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro v _
            rw [← mul_assoc]
            congr 1
            dsimp only [b]
            field_simp [(hc lam).ne']
          have he' : |phi (fun i => (x i : ℝ)) - (∑ eps : Boundary lam,
              (∏ i : Inactive lam, rho (eps i) (x i.val : ℝ)) *
                ∑ v : Cell lam, b eps v * ∏ q : Fin (r lam),
                  tent lam q (v q) (x (active lam q).val : ℝ))| ≤ B * E lam * rate := he x
          have hscale : c lam * (B * E lam * rate) = B * dStar lam * rate := by
            change c lam * (B * (dStar lam / c lam) * rate) = _
            field_simp [(hc lam).ne']
          have hr := mul_le_mul_of_nonneg_left he' (hc lam).le
          rw [← abs_of_pos (hc lam), ← abs_mul, mul_sub, unfoldU] at hr
          rw [abs_of_pos (hc lam), hscale] at hr
          simpa only [a, if_pos hp] using hr
        · refine ⟨0, fun _ => 0, ?_, fun hbad => (hp hbad).elim, fun _ => rfl, ?_⟩
          · exact_mod_cast (show (0 : ℝ) ≤ B * ((qCount lam : ℝ) + ((M : ℝ) + 1)) from
              mul_nonneg (by linarith only [hB]) (by positivity))
          · intro x
            have hs0 : dStar lam = 0 := le_antisymm (le_of_not_gt hp) (hStar lam)
            have hu0 : U lam x = 0 := abs_eq_zero.mp (le_antisymm ((hU lam x).trans_eq hs0) (abs_nonneg _))
            simp [hu0, hs0]
      have supportCount (α : Type) [Fintype α] :
          Fintype.card (Σ A : {A : Finset (Fin d) // A.Nonempty}, Fin A.val.card → α) ≤
            (Fintype.card α + 1) ^ d := by
        let encode : (Σ A : {A : Finset (Fin d) // A.Nonempty}, Fin A.val.card → α) → Fin d → Option α :=
          fun p i => if hi : i ∈ p.1.val then
            some (p.2 ((p.1.val.orderIsoOfFin rfl).symm ⟨i, hi⟩)) else none
        have hinj : Function.Injective encode := by
          rintro ⟨A, u⟩ ⟨A', v⟩ heq
          have hA : A = A' := by
            apply Subtype.ext
            ext i
            have hi := congrFun heq i
            change (if h : i ∈ A.val then some (u ((A.val.orderIsoOfFin rfl).symm ⟨i, h⟩)) else none) =
              (if h : i ∈ A'.val then some (v ((A'.val.orderIsoOfFin rfl).symm ⟨i, h⟩)) else none) at hi
            by_cases ha : i ∈ A.val <;> by_cases hb : i ∈ A'.val
            · exact iff_of_true ha hb
            · rw [dif_pos ha, dif_neg hb] at hi
              cases hi
            · rw [dif_neg ha, dif_pos hb] at hi
              cases hi
            · exact iff_of_false ha hb
          subst A'
          congr 1
          funext j
          let i := (A.val.orderIsoOfFin rfl) j
          have hi := congrFun heq i.val
          change (if h : i.val ∈ A.val then some (u ((A.val.orderIsoOfFin rfl).symm ⟨i.val, h⟩)) else none) =
            (if h : i.val ∈ A.val then some (v ((A.val.orderIsoOfFin rfl).symm ⟨i.val, h⟩)) else none) at hi
          rw [dif_pos i.property, dif_pos i.property] at hi
          have hi' : (A.val.orderIsoOfFin rfl).symm ⟨i.val, i.property⟩ = j :=
            OrderIso.symm_apply_apply _ _
          simpa only [hi', Option.some.injEq] using hi
        simpa only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin] using
          Fintype.card_le_of_injective encode hinj
      have hCard : Fintype.card Detail ≤ N := by
        simpa only [Fintype.card_fin] using supportCount (Fin J)
      let Grid := Σ j : Fin J, Fin (2 ^ j.val)
      have hgeomSum (n : ℕ) : (∑ j : Fin n, (2 : ℕ) ^ j.val) + 1 = 2 ^ n := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Fin.sum_univ_castSucc, pow_succ]
          change (∑ j : Fin n, (2 : ℕ) ^ j.val) + 2 ^ n + 1 = 2 ^ n * 2
          omega
      have hGrid : Fintype.card Grid + 1 = K := by
        dsimp only [Grid]
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin]
        exact hgeomSum J
      have hCount : (∑ lam : Detail, qCount lam) ≤ K ^ d := by
        let encode : (Σ lam : Detail, Cell lam) →
            (Σ A : {A : Finset (Fin d) // A.Nonempty}, Fin A.val.card → Grid) :=
          fun p => ⟨p.1.1, fun j => ⟨p.1.2 j, p.2 j⟩⟩
        have hi : Function.Injective encode := by
          rintro ⟨⟨A, u⟩, p⟩ ⟨⟨A', v⟩, q⟩ he
          have hA : A = A' := congrArg Sigma.fst he
          subst A'
          have huv : (fun j => (⟨u j, p j⟩ : Grid)) = fun j => ⟨v j, q j⟩ :=
            eq_of_heq (Sigma.mk.inj_iff.mp he).2
          have hu : u = v := funext (fun j => congrArg Sigma.fst (congrFun huv j))
          subst v
          have hp : p = q := funext (fun j => eq_of_heq (Sigma.mk.inj_iff.mp (congrFun huv j)).2)
          subst q
          rfl
        have hz := (Fintype.card_le_of_injective encode hi).trans (supportCount Grid)
        rw [hGrid, Fintype.card_sigma] at hz
        exact (show (∑ lam : Detail, qCount lam) = ∑ lam : Detail, Fintype.card (Cell lam) from by
          apply Finset.sum_congr rfl
          intro lam _
          simp only [Cell, qCount, Fintype.card_pi, Fintype.card_fin]).le.trans hz
      obtain ⟨D0, phi0, hD0, hmem0, hErr0⟩ := hApprox0
      choose Dphi phi hDphi hMemPhi hZeroPhi hErr using hDetail
      let xval (x : UnitCube d) : Fin d → ℝ := fun i => (x i : ℝ)
      let term (lam : Detail) (x : UnitCube d) := a lam * phi lam (xval x)
      let partialSum (S : Finset Detail) (x : UnitCube d) := phi0 (xval x) + ∑ lam ∈ S, term lam x
      let shift : ℝ := (1 + B) * (1 + V)
      have hSums (S : Finset Detail) : (∑ lam ∈ S, dStar lam) ≤ V ∧ (∑ lam ∈ S, a lam) ≤ V := by
        have hAS : (∑ lam ∈ S, (c lam + dStar lam)) ≤ V :=
          (Finset.sum_le_sum_of_subset_of_nonneg (show S ⊆ Finset.univ by simp)
            (fun lam _ _ => add_nonneg (hc lam).le (hStar lam))).trans hSum
        exact ⟨(Finset.sum_le_sum (fun lam _ => le_add_of_nonneg_left (hc lam).le)).trans hAS,
          (Finset.sum_le_sum (fun lam _ => (hac lam).trans (le_add_of_nonneg_right (hStar lam)))).trans hAS⟩
      have hSize0 (x : UnitCube d) : |phi0 (xval x)| ≤ 1 + B := by
        calc
          _ = |(phi0 (xval x) - F0 x) + F0 x| := by rw [sub_add_cancel]
          _ ≤ _ := abs_add_le _ _
          _ ≤ B * rate + 1 := add_le_add (hErr0 x) (hF0b x)
          _ ≤ 1 + B := by nlinarith only [mul_le_mul_of_nonneg_left hrate₁ (show 0 ≤ B by linarith only [hB])]
      have hSize (lam : Detail) (x : UnitCube d) : |term lam x| ≤ (1 + B) * dStar lam := by
        calc
          _ = |(term lam x - U lam x) + U lam x| := by rw [sub_add_cancel]
          _ ≤ _ := abs_add_le _ _
          _ ≤ B * dStar lam * rate + dStar lam := add_le_add (hErr lam x) (hU lam x)
          _ ≤ (1 + B) * dStar lam := by
            have hp := mul_le_mul_of_nonneg_left hrate₁ (mul_nonneg (show 0 ≤ B by linarith only [hB]) (hStar lam))
            nlinarith only [hp]
      have hPartial (S : Finset Detail) (x : UnitCube d) : |partialSum S x| ≤ shift := by
        calc
          _ ≤ |phi0 (xval x)| + |∑ lam ∈ S, term lam x| := abs_add_le _ _
          _ ≤ (1 + B) + ∑ lam ∈ S, (1 + B) * dStar lam :=
            add_le_add (hSize0 x) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun lam _ => hSize lam x)))
          _ = (1 + B) * (1 + ∑ lam ∈ S, dStar lam) := by rw [mul_add, mul_one, Finset.mul_sum]
          _ ≤ shift := mul_le_mul_of_nonneg_left (add_le_add_right (hSums S).1 1) (by linarith only [hB])
      have hState (S : Finset Detail) (x : UnitCube d) : 0 ≤ shift + partialSum S x := by
        linarith only [(abs_le.mp (hPartial S x)).1]
      have hWidth : W0 + d + 1 ≤ W := by
        have hp : 2 ≤ (2 : ℕ) ^ d := by have := powBound d; omega
        have hn : d + 1 ≤ d * (2 : ℕ) ^ d := by nlinarith only [Nat.mul_le_mul_left d hp, hd]
        dsimp only [W0, W]
        nlinarith only [hn]
      have hWidthIO : d + 1 ≤ W := by omega
      have hd' : 0 < d + 1 := by omega
      obtain ⟨I, O, hIW, hOW, hIG, hOG, hIE, hOE⟩ :=
        vector_accumulator_network_operations_63615159.2.2.2 d hd shift
      have factor (D : ℕ) (F : (Fin d → ℝ) → ℝ) (hmem : F ∈ SSNN d D W0 G)
          (w : ℝ) (hw : 0 ≤ w) :
          ∃ (E : ℕ) (P : VectorReLUNet (d + 1) (d + 1) E),
            E ≤ D + 1 ∧ P.width ≤ W ∧ P.ssnp ≤ 1 + w * G ∧
            ∀ (S : ℝ) (x : UnitCube d), 0 ≤ S → 0 ≤ S + w * F (xval x) →
              P.eval (Fin.cons S (xval x)) = Fin.cons (S + w * F (xval x)) (xval x) := by
        obtain ⟨hDpos, _, Knet, hKW, hKG, rfl⟩ := hmem
        obtain ⟨E, P, hE, hPW, hPG, hPE⟩ := balanced_detail_insertion_e24333bb d D W0 hd hDpos
          Knet.eval (toVec Knet) (evalVec Knet) (Finset.sup_le (fun j _ => hKW j)) G hG
          ((ssnpVec Knet).trans_le hKG) w hw
        exact ⟨E, P, hE, hPW.trans hWidth, hPG, fun S x => hPE S (xval x) (fun i => (x i).property)⟩
      let cost (lam : Detail) : ℝ := (B + 1) * ((qCount lam : ℝ) + ((M : ℝ) + 1))
      let initialCost : ℝ := (B + 1) * ((M : ℝ) + 1)
      have cost_nonneg (lam : Detail) : 0 ≤ cost lam :=
        mul_nonneg (by linarith only [hB]) (by positivity)
      have growth (S : Finset Detail) : 0 ≤ (1 + G) * Real.exp (G * ∑ lam ∈ S, a lam) := by positivity
      have hSerial (S : Finset Detail) : ∃ (D : ℕ) (P : VectorReLUNet d (d + 1) D),
          (D : ℝ) ≤ initialCost + ∑ lam ∈ S, cost lam ∧
          P.width ≤ W ∧ P.ssnp ≤ (1 + G) * Real.exp (G * ∑ lam ∈ S, a lam) ∧
          ∀ x : UnitCube d, P.eval (xval x) = Fin.cons (shift + partialSum S x) (xval x) := by
        induction S using Finset.induction_on with
        | empty =>
          obtain ⟨E, P, hE, hPW, hPG, hPE⟩ := factor D0 phi0 hmem0 1 (by norm_num)
          obtain ⟨R, hRW, hRE, hRG⟩ := vector_accumulator_network_operations_63615159.2.1
            d (d + 1) (d + 1) 0 E W hd hd' hd' I P (hIW.trans hWidthIO) hPW
          refine ⟨0 + E, R, ?_, hRW, ?_, ?_⟩
          · have he : (E : ℝ) ≤ (D0 : ℝ) + 1 := by exact_mod_cast hE
            have hm : (0 : ℝ) ≤ (M : ℝ) := by positivity
            simp only [Finset.sum_empty, add_zero, zero_add, initialCost]
            nlinarith only [he, hD0, hm]
          · have hp := vector_accumulator_network_operations_63615159.1 (d + 1) (d + 1) E hd' hd' P
            calc
              _ ≤ P.ssnp * I.ssnp := hRG
              _ ≤ P.ssnp * 1 := mul_le_mul_of_nonneg_left hIG hp
              _ ≤ _ := by simpa using hPG
          · intro x
            rw [hRE, Function.comp_apply, hIE]
            have hpos : 0 ≤ shift + 1 * phi0 (xval x) := by simpa only [partialSum, Finset.sum_empty, add_zero, one_mul] using hState ∅ x
            simpa only [partialSum, Finset.sum_empty, add_zero, one_mul] using hPE shift x (by positivity) hpos
        | @insert lam S hNot ih =>
          obtain ⟨D, R, hD, hRW, hRG, hRE⟩ := ih
          by_cases hp : 0 < dStar lam
          · obtain ⟨E, P, hE, hPW, hPG, hPE⟩ := factor (Dphi lam) (phi lam) (hMemPhi lam hp) (a lam) (ha lam)
            obtain ⟨Q, hQW, hQE, hQG⟩ := vector_accumulator_network_operations_63615159.2.1
              d (d + 1) (d + 1) D E W hd hd' hd' R P hRW hPW
            refine ⟨D + E, Q, ?_, hQW, ?_, ?_⟩
            · have he : (E : ℝ) ≤ (Dphi lam : ℝ) + 1 := by exact_mod_cast hE
              have hmc : (0 : ℝ) ≤ (qCount lam : ℝ) + M := by positivity
              rw [Nat.cast_add, Finset.sum_insert hNot]
              dsimp only [cost] at *
              nlinarith only [hD, he, hDphi lam, hmc]
            · have hn := vector_accumulator_network_operations_63615159.1 d (d + 1) D hd hd' R
              have hExp := Real.add_one_le_exp (G * a lam)
              calc
                _ ≤ P.ssnp * R.ssnp := hQG
                _ ≤ (1 + a lam * G) * ((1 + G) * Real.exp (G * ∑ j ∈ S, a j)) :=
                  mul_le_mul hPG hRG hn (by linarith only [mul_nonneg (ha lam) (show 0 ≤ G by linarith only [hG])])
                _ ≤ Real.exp (G * a lam) * ((1 + G) * Real.exp (G * ∑ j ∈ S, a j)) :=
                  mul_le_mul_of_nonneg_right (by linarith only [hExp]) (growth S)
                _ = _ := by rw [Finset.sum_insert hNot, mul_add, Real.exp_add]; ring
            · intro x
              have hw : shift + partialSum (insert lam S) x = shift + partialSum S x + a lam * phi lam (xval x) := by
                dsimp only [partialSum, term]; rw [Finset.sum_insert hNot]; ring
              rw [hQE, Function.comp_apply, hRE, hw]
              exact hPE (shift + partialSum S x) x (hState S x) (hw ▸ hState (insert lam S) x)
          · have ha0 : a lam = 0 := if_neg hp
            refine ⟨D, R, ?_, hRW, ?_, ?_⟩
            · rw [Finset.sum_insert hNot]; linarith only [hD, cost_nonneg lam]
            · simpa only [Finset.sum_insert hNot, ha0, zero_add] using hRG
            · intro x
              simpa only [partialSum, Finset.sum_insert hNot, term, ha0, zero_mul, zero_add] using hRE x
      obtain ⟨D, R, hD, hRW, hRG, hRE⟩ := hSerial Finset.univ
      obtain ⟨P, hPW, hPE, hPG⟩ := vector_accumulator_network_operations_63615159.2.1
        d (d + 1) 1 D 0 W hd hd' (by norm_num) R O hRW (hOW.trans hWidthIO)
      have hOutput (x : UnitCube d) : P.eval (xval x) 0 = partialSum Finset.univ x := by
        rw [hPE, Function.comp_apply, hRE, hOE, Fin.cons_zero]
        ring
      refine ⟨D + 0, P, ?_, hPW, ?_, ⟨-shift, fun x => ?_⟩, ?_⟩
      · have hQ : (∑ lam : Detail, (qCount lam : ℝ)) ≤ (K : ℝ) ^ d := by exact_mod_cast hCount
        have hCard' : (Fintype.card Detail : ℝ) ≤ (N : ℝ) := by exact_mod_cast hCard
        have hcost : (∑ lam : Detail, cost lam) =
            (B + 1) * ((∑ lam : Detail, (qCount lam : ℝ)) + (Fintype.card Detail : ℝ) * ((M : ℝ) + 1)) := by
          dsimp only [cost]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
          simp only [nsmul_eq_mul]
        have hMb : 0 ≤ (M : ℝ) + 1 := by positivity
        have hB' : 0 ≤ B + 1 := by linarith only [hB]
        have hs : (∑ lam : Detail, cost lam) ≤ (B + 1) * ((K : ℝ) ^ d + (N : ℝ) * ((M : ℝ) + 1)) := by
          rw [hcost]
          exact mul_le_mul_of_nonneg_left (add_le_add hQ (mul_le_mul_of_nonneg_right hCard' hMb)) hB'
        have hi : initialCost ≤ (B + 1) * ((K : ℝ) ^ d + (N : ℝ) * ((M : ℝ) + 1)) := by
          have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
          have ht := mul_le_mul_of_nonneg_right hN' hMb
          apply mul_le_mul_of_nonneg_left _ hB'
          linarith only [ht, hKreal]
        simpa only [add_zero, T, mul_assoc] using (hD.trans (add_le_add hi hs)).trans_eq (by ring)
      · have hn := vector_accumulator_network_operations_63615159.1 d (d + 1) D hd hd' R
        calc
          _ ≤ O.ssnp * R.ssnp := hPG
          _ ≤ 1 * R.ssnp := mul_le_mul_of_nonneg_right hOG hn
          _ = R.ssnp := one_mul _
          _ ≤ _ := hRG.trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hSums Finset.univ).2 (by linarith only [hG])))
            (by linarith only [hG]))
      · rw [hOutput x]
        exact (abs_le.mp (hPartial Finset.univ x)).1
      · intro x
        rw [hOutput x]
        change |partialSum Finset.univ x - zerothInterpolant (2 ^ J) f x| ≤ C0 * rate
        rw [hDecomp x]
        have heq : partialSum Finset.univ x - (F0 x + ∑ lam : Detail, U lam x) =
            (phi0 (xval x) - F0 x) + ∑ lam : Detail, (term lam x - U lam x) := by
          dsimp only [partialSum]
          rw [Finset.sum_sub_distrib]
          ring
        change |partialSum Finset.univ x - (F0 x + ∑ lam : Detail, U lam x)| ≤ C0 * rate
        rw [heq]
        have hErrSum : |∑ lam : Detail, (term lam x - U lam x)| ≤ B * V * rate := by
          calc
            _ ≤ ∑ lam : Detail, |term lam x - U lam x| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ lam : Detail, B * dStar lam * rate := Finset.sum_le_sum (fun lam _ => hErr lam x)
            _ = (B * rate) * ∑ lam : Detail, dStar lam := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro lam _
              ring
            _ ≤ (B * rate) * V := mul_le_mul_of_nonneg_left (hSums Finset.univ).1
              (mul_nonneg (by linarith only [hB]) hrate₀)
            _ = _ := by ring
        calc
          _ ≤ |phi0 (xval x) - F0 x| + |∑ lam : Detail, (term lam x - U lam x)| := abs_add_le _ _
          _ ≤ B * rate + B * V * rate := add_le_add (hErr0 x) hErrSum
          _ = C0 * rate := by dsimp only [C0]; ring
    obtain ⟨D, P, hD, hPW, hPG, hPlower, hPE⟩ := hBuild
    have hDL : D ≤ L := by exact_mod_cast hD.trans hBudget
    have hLp : 0 < L := by
      have hp := (mul_pos (show 0 < 4 * T by positivity) hKreal).trans_le hL
      exact_mod_cast hp
    obtain ⟨Q, hQW, hQG, hQE⟩ := pad P hPW hPlower (L - D)
    have heq : D + (L - D) = L := by omega
    let R : VectorReLUNet d 1 L := heq ▸ Q
    have hR : R.width ≤ W ∧ R.ssnp ≤ P.ssnp ∧
        ∀ x : UnitCube d, R.eval (fun i => (x i : ℝ)) 0 = P.eval (fun i => (x i : ℝ)) 0 := by
      dsimp [R]
      generalize D + (L - D) = v at Q hQW hQG hQE heq
      subst L
      exact ⟨hQW, hQG, hQE⟩
    refine ⟨(toScalar R).eval, mem_net R hLp (by linarith) hR.1 (hR.2.1.trans hPG), ?_⟩
    intro x
    rw [evalScalar, hR.2.2]
    have hr : -2 * (M : ℝ) ≤ 2 + (-(1 / T) * L / ((J : ℝ) + 1) ^ d) := by
      have hn : (N : ℝ) = ((J : ℝ) + 1) ^ d := by simp [N]
      rw [← hn]
      have hz' : -(1 / T) * (L : ℝ) / (N : ℝ) = -2 * z := by
        dsimp [z]
        field_simp
      rw [hz']
      linarith
    calc
      _ ≤ C0 * rate := hPE x
      _ ≤ C0 * Real.rpow 2 (2 + (-(1 / T) * L / ((J : ℝ) + 1) ^ d)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by convert hr using 1 <;> ring)) hC0.le
      _ = _ := by
        let u : ℝ := -(1 / T) * L / ((J : ℝ) + 1) ^ d
        change C0 * (2 : ℝ) ^ ((2 : ℝ) + u) = 4 * C0 * (2 : ℝ) ^ u
        have htwo : (2 : ℝ) ^ (2 : ℝ) = 4 := by
          simpa using (Real.rpow_natCast (2 : ℝ) 2).trans (by norm_num)
        rw [Real.rpow_add (by norm_num), htwo]
        ring
  /- @proof-region region.root.37623e2450ee end -/

end

end Statlib.Imported
