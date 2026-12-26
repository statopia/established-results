import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Vocabulary
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem positive_ssnp_balance_50ce69fe : ∀ (d H : ℕ) (hd : 0 < d) (hH : 0 < H)
    (N : ReLUNet d H) (hρ : 0 < N.ssnp),
    ∃ M : ReLUNet d H,
      (∀ k : Fin (H + 2), M.p k.val = N.p k.val) ∧
      (∀ x : Fin d → ℝ, M.eval x = N.eval x) ∧
      M.layerSSNP (0 : Fin (H + 1)) = Real.sqrt N.ssnp ∧
      M.layerSSNP (Fin.last H) = Real.sqrt N.ssnp ∧
      (∀ k : Fin (H + 1), 0 < k.val → k.val < H → M.layerSSNP k = 1) := by
  /- @proof-region region.target-node.session.e6b4c8f78801e36b begin -/
  classical
  intro d H hd hH N hρ
  have hex : ∀ n : ℕ, ∃ I : Finset (Fin (N.p n)), N.admissible n I := by
    intro n
    cases n with
    | zero => exact ⟨Finset.univ, rfl⟩
    | succ n =>
      by_cases hn : n < H
      · have hw := N.positiveWidth ⟨n + 1, by omega⟩
        let i : Fin (N.p (n + 1)) := ⟨0, hw⟩
        refine ⟨{i}, ?_⟩
        simp only [ReLUNet.admissible, dif_pos hn, Finset.mem_singleton]
        intro j k hj hk hjk
        exact (hjk (hj.trans hk.symm)).elim
      · exact ⟨Finset.univ, by simp [ReLUNet.admissible, hn]⟩
  let A (T : ReLUNet d H) (k : Fin (H + 1)) :=
    {r : ℝ | ∃ (I : Finset (Fin (T.p (k.val + 1)))) (J : Finset (Fin (T.p k.val))),
      T.admissible (k.val + 1) I ∧ T.admissible k.val J ∧ r = T.submatrixNorm k I J}
  have hbd (T : ReLUNet d H) (k : Fin (H + 1)) : BddAbove (A T k) := by
    apply Set.Finite.bddAbove
    refine (Set.finite_range (fun IJ : Finset (Fin (T.p (k.val + 1))) ×
      Finset (Fin (T.p k.val)) => T.submatrixNorm k IJ.1 IJ.2)).subset ?_
    rintro r ⟨I, J, _, _, rfl⟩
    exact ⟨(I, J), rfl⟩
  have hnon (k : Fin (H + 1)) : 0 ≤ N.layerSSNP k := by
    obtain ⟨I, hI⟩ := hex (k.val + 1)
    obtain ⟨J, hJ⟩ := hex k.val
    have hle : N.submatrixNorm k I J ≤ sSup (A N k) :=
      le_csSup (hbd N k) ⟨I, J, hI, hJ, rfl⟩
    refine le_trans ?_ hle
    unfold ReLUNet.submatrixNorm
    split <;> positivity
  have hpos (k : Fin (H + 1)) : 0 < N.layerSSNP k := by
    refine lt_of_le_of_ne (hnon k) ?_
    intro hz
    have hprod : N.ssnp = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hz.symm
    exact (ne_of_gt hρ) hprod
  let a (k : ℕ) : ℝ := if hk : k < H + 1 then N.layerSSNP ⟨k, hk⟩ else 1
  have ha (k : Fin (H + 1)) : a k.val = N.layerSSNP k := by
    simp only [a, dif_pos k.isLt]
  have hap (k : ℕ) : 0 < a k := by
    unfold a
    split
    next hk => exact hpos ⟨k, hk⟩
    next => norm_num
  let P (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, a j
  have hP0 : P 0 = 1 := by simp [P]
  have hPs (k : ℕ) : P (k + 1) = P k * a k := Finset.prod_range_succ a k
  have hPp (k : ℕ) : 0 < P k := Finset.prod_pos (fun j _ => hap j)
  have hPfull : P (H + 1) = N.ssnp := by
    unfold P ReLUNet.ssnp
    rw [← Fin.prod_univ_eq_prod_range]
    simp only [ha]
  let r := Real.sqrt N.ssnp
  have hr : 0 < r := by positivity
  have hrr : r ^ 2 = N.ssnp := by exact Real.sq_sqrt hρ.le
  let s (k : ℕ) : ℝ := if k = 0 ∨ H < k then 1 else r / P k
  have hs0 : s 0 = 1 := by simp [s]
  have hsEnd : s (H + 1) = 1 := by simp [s]
  have hsMid (k : ℕ) (hk : 0 < k) (hk' : k ≤ H) : s k = r / P k := by
    simp [s, Nat.ne_of_gt hk, not_lt.mpr hk']
  have hsp (k : ℕ) : 0 < s k := by
    unfold s
    split
    · norm_num
    · exact div_pos hr (hPp k)
  let c (k : ℕ) : ℝ := s (k + 1) / s k
  have hcp (k : ℕ) : 0 < c k := div_pos (hsp _) (hsp _)
  let M : ReLUNet d H := {
    p := N.p
    inputWidth := N.inputWidth
    outputWidth := N.outputWidth
    positiveWidth := N.positiveWidth
    weight := fun k => c k.val • N.weight k
    bias := fun k i => s (k.val + 1) * N.bias k i }
  have hcs (k : ℕ) : c k * s k = s (k + 1) := by
    change (s (k + 1) / s k) * s k = s (k + 1)
    rw [mul_comm, mul_div_cancel₀ _ (ne_of_gt (hsp k))]
  have hw (k : Fin (H + 1)) (i : Fin (N.p (k.val + 1))) (j : Fin (N.p k.val)) :
      M.weight k i j = c k.val * N.weight k i j := rfl
  have hb (k : Fin (H + 1)) (i : Fin (N.p (k.val + 1))) :
      M.bias k i = s (k.val + 1) * N.bias k i := rfl
  have haf (k : Fin (H + 1)) (z : Fin (N.p k.val) → ℝ)
      (i : Fin (N.p (k.val + 1))) :
      M.affine k (fun j => s k.val * z j) i = s (k.val + 1) * N.affine k z i := by
    simp only [ReLUNet.affine, hw, hb, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    calc
      (c k.val * N.weight k i j) * (s k.val * z j) =
          (c k.val * s k.val) * (N.weight k i j * z j) := by ring
      _ = _ := by rw [hcs]
  have hEval (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ H) :
      ∀ i : Fin (N.p k), M.hiddenEval x k hk i = s k * N.hiddenEval x k hk i := by
    induction k with
    | zero =>
      intro i
      simp [ReLUNet.hiddenEval, hs0, M]
    | succ k ih =>
      intro i
      simp only [ReLUNet.hiddenEval]
      have he : M.hiddenEval x k (by omega) =
          (fun j => s k * N.hiddenEval x k (by omega) j) := funext (ih (by omega))
      rw [he, haf, mul_max_of_nonneg _ _ (hsp (k + 1)).le, mul_zero]
  have heval (x : Fin d → ℝ) : M.eval x = N.eval x := by
    unfold ReLUNet.eval
    have he : M.hiddenEval x H le_rfl = (fun j => s H * N.hiddenEval x H le_rfl j) :=
      funext (hEval x H le_rfl)
    rw [he, haf, hsEnd, one_mul]
  have hop (k : Fin (H + 1)) (i j : Fin (N.p (k.val + 1))) :
      (M.weight k i, M.bias k i) = (-M.weight k j, -M.bias k j) ↔
      (N.weight k i, N.bias k i) = (-N.weight k j, -N.bias k j) := by
    constructor <;> intro he
    · have hw' (l : Fin (N.p k.val)) : N.weight k i l = -(N.weight k j l) := by
        apply mul_left_cancel₀ (ne_of_gt (hcp k.val))
        have h := congrArg (fun v => v.1 l) he
        change M.weight k i l = -(M.weight k j l) at h
        simpa only [hw, mul_neg] using h
      have hb' : N.bias k i = -(N.bias k j) := by
        apply mul_left_cancel₀ (ne_of_gt (hsp (k.val + 1)))
        have h := congrArg (fun v => v.2) he
        simpa only [hb, mul_neg] using h
      exact congrArg₂ Prod.mk (funext hw') hb'
    · have hw' : M.weight k i = -M.weight k j := by
        funext l
        change M.weight k i l = -(M.weight k j l)
        have h := congrArg (fun v => v.1 l) he
        change N.weight k i l = -(N.weight k j l) at h
        rw [hw, hw, ← mul_neg, h]
      have hb' : M.bias k i = -(M.bias k j) := by
        have h : N.bias k i = -(N.bias k j) := congrArg (fun v => v.2) he
        rw [hb, hb, ← mul_neg, h]
      exact congrArg₂ Prod.mk hw' hb'
  have had (n : ℕ) (I : Finset (Fin (N.p n))) : M.admissible n I ↔ N.admissible n I := by
    cases n with
    | zero => rfl
    | succ n =>
      by_cases hn : n < H
      · simp only [ReLUNet.admissible, dif_pos hn]
        let k : Fin (H + 1) := ⟨n, by omega⟩
        constructor
        · intro h i j hi hj hij he
          exact h i j hi hj hij ((hop k i j).mpr he)
        · intro h i j hi hj hij he
          exact h i j hi hj hij ((hop k i j).mp he)
      · simp [ReLUNet.admissible, hn]
  have hnorm (k : Fin (H + 1)) (I : Finset (Fin (N.p (k.val + 1))))
      (J : Finset (Fin (N.p k.val))) :
      M.submatrixNorm k I J = c k.val * N.submatrixNorm k I J := by
    let B := (N.weight k).submatrix (fun i : {i // i ∈ I} => i.val)
      (fun j : {j // j ∈ J} => j.val)
    change (if I = ∅ ∨ J = ∅ then 0 else
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (c k.val • B))‖) =
      c k.val * (if I = ∅ ∨ J = ∅ then 0 else
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)‖)
    split_ifs
    · rw [mul_zero]
    · rw [LinearEquiv.map_smul]
      have hlin : LinearMap.toContinuousLinearMap (c k.val • Matrix.toEuclideanLin B) =
          c k.val • LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B) := by
        apply ContinuousLinearMap.ext
        intro x
        rfl
      rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_pos (hcp k.val)]
  have hlayer (k : Fin (H + 1)) : M.layerSSNP k = c k.val * N.layerSSNP k := by
    change sSup (A M k) = c k.val * sSup (A N k)
    obtain ⟨I₀, hI₀⟩ := hex (k.val + 1)
    obtain ⟨J₀, hJ₀⟩ := hex k.val
    apply le_antisymm
    · have hne : (A M k).Nonempty := ⟨M.submatrixNorm k I₀ J₀, I₀, J₀,
        (had _ _).mpr hI₀, (had _ _).mpr hJ₀, rfl⟩
      apply csSup_le hne
      rintro y ⟨I, J, hI, hJ, rfl⟩
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (hbd N k) ⟨I, J, (had _ _).mp hI, (had _ _).mp hJ, rfl⟩) (hcp _).le
    · have hsup : sSup (A N k) ≤ sSup (A M k) / c k.val := by
        have hne : (A N k).Nonempty := ⟨N.submatrixNorm k I₀ J₀, I₀, J₀, hI₀, hJ₀, rfl⟩
        apply csSup_le hne
        rintro y ⟨I, J, hI, hJ, rfl⟩
        apply (le_div_iff₀ (hcp k.val)).mpr
        rw [mul_comm, ← hnorm]
        exact le_csSup (hbd M k) ⟨I, J, (had _ _).mpr hI, (had _ _).mpr hJ, rfl⟩
      rw [mul_comm]
      exact (le_div_iff₀ (hcp k.val)).mp hsup
  have hfirst : c 0 * a 0 = r := by
    change (s (0 + 1) / s 0) * a 0 = r
    rw [hs0, div_one, hsMid (0 + 1) (by omega) (by omega), hPs, hP0, one_mul]
    exact div_mul_cancel₀ _ (ne_of_gt (hap 0))
  have hlast : c H * a H = r := by
    have hprod : P H * a H = r ^ 2 := (hPs H).symm.trans (hPfull.trans hrr.symm)
    change (s (H + 1) / s H) * a H = r
    rw [hsEnd, hsMid H hH le_rfl, one_div_div]
    field_simp [ne_of_gt hr]
    nlinarith only [hprod]
  have hmiddle (k : ℕ) (hk : 0 < k) (hk' : k < H) : c k * a k = 1 := by
    change (s (k + 1) / s k) * a k = 1
    rw [hsMid (k + 1) (by omega) (by omega), hsMid k hk hk'.le, hPs]
    field_simp [ne_of_gt hr, ne_of_gt (hPp k), ne_of_gt (hap k)]
  refine ⟨M, fun _ => rfl, heval, ?_, ?_, ?_⟩
  · simpa only [hlayer, ← ha, Fin.val_zero] using hfirst
  · simpa only [hlayer, ← ha, Fin.val_last] using hlast
  · intro k hk hk'
    rw [hlayer, ← ha]
    exact hmiddle k.val hk hk'
  /- @proof-region region.target-node.session.e6b4c8f78801e36b end -/

end Statlib.Imported
