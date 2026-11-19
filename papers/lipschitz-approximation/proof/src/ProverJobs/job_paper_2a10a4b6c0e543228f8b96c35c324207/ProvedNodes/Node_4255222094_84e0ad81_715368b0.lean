import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported
set_option maxHeartbeats 400000

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_4255222094_84e0ad81 : ∀ (d m L : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (N : Fin m → LNN.FNNRep d (L+1)) (a : Fin m → ℝ),
    ∃ M : LNN.FNNRep d (L+1),
      (∀ x ∈ LNN.cube d, M.toFun x = ∑ j : Fin m, a j * (N j).toFun x) ∧
      M.width ≤ (∑ j : Fin m, (N j).width) + m ∧
      (∀ l ∈ Finset.range (L + 2),
        M.ssnpLayer l ≤
          (∑ j : Fin m, max 1 |a j|) * (⨆ j : Fin m, (N j).ssnpLayer l)) ∧
      M.rho ≤
        (∑ j : Fin m, max 1 |a j|) *
          ∏ l ∈ Finset.range (L + 2), (⨆ j : Fin m, (N j).ssnpLayer l) := by
  /- @proof-region region.target-node.session.35d5ca0e7ab48d06 begin -/
  classical
  have parallel_profile_product (L:ℕ) (c:ℝ) (hc:1≤c) (r S:ℕ→ℝ)
      (hr:∀l,0≤r l) (hS:∀l,0≤S l)
      (hbound:∀l∈Finset.range (L+1), r l ≤
        (if L=0 then c else if l=0 ∨ l=L then Real.sqrt c else 1)*S l) :
      (∀l∈Finset.range (L+1),r l≤c*S l) ∧
      (∏l∈Finset.range (L+1),r l)≤c*(∏l∈Finset.range (L+1),S l) := by
    classical
    let qf : ℕ→ℝ := fun l => if L=0 then c else if l=0∨l=L then Real.sqrt c else 1
    have hcn : 0≤c:=le_trans zero_le_one hc
    have hroot : Real.sqrt c≤c:= by nlinarith [Real.sq_sqrt hcn,Real.sqrt_nonneg c]
    have hqc : ∀l,qf l≤c:=by
      intro l
      dsimp only[qf]
      split_ifs <;> first | exact le_rfl | exact hroot | exact hc
    constructor
    · intro l hl
      exact le_trans (hbound l hl) (mul_le_mul_of_nonneg_right (hqc l) (hS l))
    · have hprod : (∏l∈Finset.range (L+1),qf l)≤c:=by
        by_cases hL0:L=0
        · subst hL0
          simp[qf]
        · rw [Finset.prod_eq_mul_of_mem 0 L (by simp) (by simp) (by omega) (by
            intro b hb hne
            rcases hne with ⟨hb0,hbL⟩
            simp[qf,hL0,hb0,hbL])]
          simpa [qf,hL0] using le_of_eq (Real.mul_self_sqrt hcn)
      calc
        _≤∏l∈Finset.range (L+1),qf l*S l:= Finset.prod_le_prod (fun l _=>hr l) (fun l hl=>hbound l hl)
        _=(∏l∈Finset.range (L+1),qf l)*(∏l∈Finset.range (L+1),S l):=Finset.prod_mul_distrib
        _≤c*(∏l∈Finset.range (L+1),S l):=mul_le_mul_of_nonneg_right hprod (Finset.prod_nonneg (fun l _=>hS l))
  intro d m k hd hm Nf a
  let L := k+1
  have subOpNorm_nonneg : ∀ {mr pr : ℕ} (W : Matrix (Fin mr) (Fin pr) ℝ) (I : Finset (Fin mr))
      (J : Finset (Fin pr)), 0 ≤ subOpNorm W I J := by
    intro mr pr W I J
    refine Real.sSup_nonneg ?_
    rintro c ⟨x, hx, rfl⟩
    exact Real.sqrt_nonneg _
  have subOpNorm_bdd : ∀ {mr pr : ℕ} (W : Matrix (Fin mr) (Fin pr) ℝ) (I : Finset (Fin mr))
      (J : Finset (Fin pr)), BddAbove ((fun x : Fin pr → ℝ =>
        Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2)) ''
        {x : Fin pr → ℝ | (∑ j ∈ J, (x j) ^ 2) ≤ 1 ∧ ∀ j, j ∉ J → x j = 0}) := by
    intro mr pr W I J
    refine ⟨Real.sqrt (∑ i ∈ I, (∑ j, |W i j|) ^ 2), ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have key : ∀ i ∈ I, (Matrix.mulVec W x i) ^ 2 ≤ (∑ j, |W i j|) ^ 2 := by
      intro i _
      have hi : |Matrix.mulVec W x i| ≤ ∑ j, |W i j| := by
        have hstep : Matrix.mulVec W x i = ∑ j, W i j * x j := by
          simp [Matrix.mulVec, dotProduct]
        rw [hstep]
        refine le_trans (Finset.abs_sum_le_sum_abs (fun j => W i j * x j) Finset.univ) ?_
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hxj : |x j| ≤ 1 := by
          by_cases hj : j ∈ J
          · have hle : (x j) ^ 2 ≤ ∑ j' ∈ J, (x j') ^ 2 :=
              Finset.single_le_sum (f := fun j' => (x j') ^ 2) (fun j' _ => by positivity) hj
            nlinarith [sq_abs (x j), abs_nonneg (x j), hx.1]
          · rw [hx.2 j hj]
            simp
        rw [abs_mul]
        nlinarith [abs_nonneg (W i j)]
      have hnn : (0 : ℝ) ≤ ∑ j, |W i j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
      nlinarith [sq_abs (Matrix.mulVec W x i), abs_nonneg (Matrix.mulVec W x i)]
    have hsum : (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2) ≤ ∑ i ∈ I, (∑ j, |W i j|) ^ 2 :=
      Finset.sum_le_sum key
    exact Real.sqrt_le_sqrt hsum

  have subOpNorm_mem_le : ∀ {mr pr : ℕ} (W : Matrix (Fin mr) (Fin pr) ℝ) (I : Finset (Fin mr))
      (J : Finset (Fin pr)) {y : ℝ},
      y ∈ ((fun x : Fin pr → ℝ => Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2)) ''
        {x : Fin pr → ℝ | (∑ j ∈ J, (x j) ^ 2) ≤ 1 ∧ ∀ j, j ∉ J → x j = 0}) →
      y ≤ subOpNorm W I J := by
    intro mr pr W I J y hy
    have hne : ((fun x : Fin pr → ℝ => Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2)) ''
        {x : Fin pr → ℝ | (∑ j ∈ J, (x j) ^ 2) ≤ 1 ∧ ∀ j, j ∉ J → x j = 0}).Nonempty :=
      ⟨_, ⟨0, ⟨by simp, by simp⟩, rfl⟩⟩
    exact (Real.isLUB_sSup hne (subOpNorm_bdd W I J)).1 hy

  have subOpNorm_le : ∀ {mr pr : ℕ} (W : Matrix (Fin mr) (Fin pr) ℝ) (I : Finset (Fin mr))
      (J : Finset (Fin pr)) {b : ℝ},
      (∀ x : Fin pr → ℝ, (∑ j ∈ J, (x j) ^ 2) ≤ 1 → (∀ j, j ∉ J → x j = 0) →
        Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2) ≤ b) → 0 ≤ b →
      subOpNorm W I J ≤ b := by
    intro mr pr W I J b h hb
    refine Real.sSup_le ?_ hb
    rintro y ⟨x, hx, rfl⟩
    exact h x hx.1 hx.2
  have ssnp_bdd : ∀ (K : FNNRep d L) (l : ℕ), BddAbove {c : ℝ |
      ∃ I ∈ K.rowFamAbove l, ∃ J ∈ K.rowFam l, c = subOpNorm (K.W l) I J} := by
    intro K l
    have hsub : {c : ℝ | ∃ I ∈ K.rowFamAbove l, ∃ J ∈ K.rowFam l, c = subOpNorm (K.W l) I J}
        ⊆ (fun p : Finset (Fin (K.p (l + 1))) × Finset (Fin (K.p l)) =>
            subOpNorm (K.W l) p.1 p.2) '' ↑((K.rowFamAbove l).product (K.rowFam l)) := by
      rintro c ⟨I, hI, J, hJ, rfl⟩
      exact ⟨(I, J), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hI, hJ⟩), rfl⟩
    have hfin : ((fun p : Finset (Fin (K.p (l + 1))) × Finset (Fin (K.p l)) =>
            subOpNorm (K.W l) p.1 p.2) '' ↑((K.rowFamAbove l).product (K.rowFam l))).Finite :=
      (Finset.finite_toSet ((K.rowFamAbove l).product (K.rowFam l))).image
        (fun p : Finset (Fin (K.p (l + 1))) × Finset (Fin (K.p l)) => subOpNorm (K.W l) p.1 p.2)
    exact hfin.subset hsub |>.bddAbove

  have ssnp_mem_le : ∀ (K : FNNRep d L) (l : ℕ) {I : Finset (Fin (K.p (l + 1)))}
      {J : Finset (Fin (K.p l))}, I ∈ K.rowFamAbove l → J ∈ K.rowFam l →
      subOpNorm (K.W l) I J ≤ K.ssnpLayer l := by
    intro K l I J hI hJ
    have hne : {c : ℝ | ∃ I ∈ K.rowFamAbove l, ∃ J ∈ K.rowFam l,
        c = subOpNorm (K.W l) I J}.Nonempty := ⟨_, ⟨I, hI, J, hJ, rfl⟩⟩
    exact (Real.isLUB_sSup hne (ssnp_bdd K l)).1 ⟨I, hI, J, hJ, rfl⟩

  have ssnp_nonneg : ∀ (K : FNNRep d L) (l : ℕ), 0 ≤ K.ssnpLayer l := by
    intro K l
    refine Real.sSup_nonneg ?_
    rintro c ⟨I, hI, J, hJ, rfl⟩
    exact subOpNorm_nonneg (K.W l) I J

  haveI hne_m : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have ssnp_le_iSup : ∀ (l : ℕ) (j : Fin m),
      (Nf j).ssnpLayer l ≤ ⨆ j : Fin m, (Nf j).ssnpLayer l := by
    intro l j
    exact le_ciSup (f := fun j : Fin m => (Nf j).ssnpLayer l)
      (Set.finite_range _ |>.bddAbove) j

  have mem_eqrec : ∀ (f : ℕ → ℕ) (n : ℕ) (e : n = n) (A : Finset (Finset (Fin (f n))))
      (J : Finset (Fin (f n))), (J ∈ (e ▸ A)) ↔ (J ∈ A) := by
    intro f n e A J
    rw [show e = (rfl : n = n) from Subsingleton.elim _ _]

  have sum_fin_cast : ∀ {n m : ℕ} (h : n = m) (g : Fin m → ℝ),
      (∑ i : Fin n, g (Fin.cast h i)) = ∑ i : Fin m, g i := by
    intro n m h g
    subst h
    rfl

  let P : ℕ → ℕ :=
    fun l => if l = 0 then d else if l = L + 1 then 1 else ∑ j : Fin m, (Nf j).p l
  have hP0 : P 0 = d := by simp [P]
  have hPlast : P (L + 1) = 1 := by
    have h0 : ¬ ((L + 1) = 0) := by omega
    simp [P, h0]
  have hPpos : ∀ l, l ≤ L + 1 → 1 ≤ P l := by
    intro l hl
    by_cases h0 : l = 0
    · rw [h0, hP0]
      omega
    · by_cases hlast : l = L + 1
      · rw [hlast, hPlast]
      · have hsum : P l = ∑ j : Fin m, (Nf j).p l := by simp [P, h0, hlast]
        rw [hsum]
        have hle : (∑ j : Fin m, (1 : ℕ)) ≤ ∑ j : Fin m, (Nf j).p l :=
          Finset.sum_le_sum (fun j _ => (Nf j).hp_pos l hl)
        have hm1 : (∑ j : Fin m, (1 : ℕ)) = m := by simp
        omega
  have hPsum : ∀ l : ℕ, l ≠ 0 → l ≠ L + 1 → P l = ∑ j : Fin m, (Nf j).p l := by
    intro l h0 hl
    simp [P, h0, hl]
  have hcard : ∀ l : ℕ, l ≠ 0 → l ≠ L + 1 →
      Fintype.card (Σ j : Fin m, Fin ((Nf j).p l)) = P l := by
    intro l h0 hl
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (hPsum l h0 hl).symm
  let dcd : (l : ℕ) → l ≠ 0 → l ≠ L + 1 →
      Fin (P l) ≃ (Σ j : Fin m, Fin ((Nf j).p l)) :=
    fun l h0 hl => (Fintype.equivFinOfCardEq (hcard l h0 hl)).symm
  have sum_equiv : ∀ {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ),
      (∑ b : β, f b) = ∑ a : α, f (e a) := by
    intro α β _ _ e f
    rw [← Finset.map_univ_equiv e]
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun a _ => rfl)
  have sum_sigma_split : ∀ (p : Fin m → ℕ) (G : (Σ j' : Fin m, Fin (p j')) → ℝ),
      (∑ x : (Σ j' : Fin m, Fin (p j')), G x) = ∑ j', ∑ i', G ⟨j', i'⟩ := by
    intro p G
    rw [← Finset.sum_sigma]
    rfl
  have dcd_apply_symm : ∀ (l : ℕ) (h0 : l ≠ 0) (hl : l ≠ L + 1) (h0' : l ≠ 0)
      (hl' : l ≠ L + 1) (x : (Σ j' : Fin m, Fin ((Nf j').p l))),
      (dcd l h0 hl) ((dcd l h0' hl').symm x) = x := by
    intro l h0 hl h0' hl' x
    exact Equiv.apply_symm_apply _ _

  have hposrow : ∀ (l : ℕ), l ≤ L → ∀ j : Fin m, 1 ≤ (Nf j).p (l + 1) :=
    fun l hl j => (Nf j).hp_pos (l + 1) (by omega)
  let dj : Fin m → ℝ := fun j => if h : a j = 0 then 1 else Real.sqrt |a j|
  have hdj_pos : ∀ j : Fin m, 0 < dj j := by
    intro j
    by_cases h : a j = 0
    · dsimp only [dj]
      rw [dif_pos h]
      norm_num
    · dsimp only [dj]
      rw [dif_neg h]
      exact Real.sqrt_pos.mpr (abs_pos.mpr h)
  have hdj_sq : ∀ j : Fin m, (dj j) ^ 2 = if h : a j = 0 then 1 else |a j| := by
    intro j
    by_cases h : a j = 0
    · dsimp only [dj]
      rw [dif_pos h, dif_pos h]
      norm_num
    · dsimp only [dj]
      rw [dif_neg h, dif_neg h]
      exact Real.sq_sqrt (abs_nonneg _)
  have hdj_le : ∀ j : Fin m, (dj j) ^ 2 ≤ max 1 |a j| := by
    intro j
    rw [hdj_sq j]
    by_cases h : a j = 0
    · rw [dif_pos h]
      exact le_max_left _ _
    · rw [dif_neg h]
      exact le_max_right _ _
  have hdj_div : ∀ j : Fin m, dj j * (a j / dj j) = a j := by
    intro j
    rw [div_eq_mul_inv, mul_comm (dj j) (a j * (dj j)⁻¹), mul_assoc,
      inv_mul_cancel₀ (ne_of_gt (hdj_pos j)), mul_one]
  have hread_le : ∀ j : Fin m, (a j / dj j) ^ 2 ≤ max 1 |a j| := by
    intro j
    by_cases h : a j = 0
    · rw [h, zero_div]
      simp
    · have hdjv : dj j = Real.sqrt |a j| := by
        dsimp only [dj]
        rw [dif_neg h]
      have habs : 0 < |a j| := abs_pos.mpr h
      have hsq : (Real.sqrt |a j|) ^ 2 = |a j| := Real.sq_sqrt (le_of_lt habs)
      have hsq2 : a j ^ 2 = |a j| ^ 2 := by rw [sq_abs]
      have hval : (a j / Real.sqrt |a j|) ^ 2 = |a j| := by
        rw [div_pow, hsq, hsq2, sq]
        field_simp
      rw [hdjv, hval]
      exact le_max_right _ _

  let W : ∀ l : ℕ, Matrix (Fin (P (l + 1))) (Fin (P l)) ℝ := fun l =>
    if hl : l = L then
      Matrix.of (fun (_ : Fin (P (l + 1))) (q : Fin (P l)) =>
        if hL0 : L = 0 then
          ∑ j : Fin m, a j * ((Nf j).W 0 ⟨0, hposrow 0 (by omega) j⟩
            (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 (Fin.cast (by rw [hl, hL0]) q))))
        else
          let z := dcd l (by omega) (by omega) q
          (a z.1 / dj z.1) * ((Nf z.1).W l ⟨0, hposrow l (by omega) z.1⟩ z.2))
    else if h0 : l = 0 then
      Matrix.of (fun (i : Fin (P (l + 1))) (q : Fin (P l)) =>
        let y := dcd (l + 1) (by omega) (by omega) i
        dj y.1 * ((Nf y.1).W 0 (Fin.cast (congrArg (fun k => (Nf y.1).p (k + 1)) h0) y.2)
          (Fin.cast ((Nf y.1).hp_zero).symm (Fin.cast hP0 (Fin.cast (congrArg P h0) q)))))
    else if hlast : l = L + 1 then 0
    else
      Matrix.of (fun (i : Fin (P (l + 1))) (q : Fin (P l)) =>
        let y := dcd (l + 1) (by omega) (by omega) i
        let z := dcd l (by omega) (by omega) q
        if h : y.1 = z.1 then
          (Nf y.1).W l y.2 (h.symm ▸ z.2)
        else 0)
  let b : ∀ l : ℕ, Fin (P (l + 1)) → ℝ := fun l i =>
    if hl : l = L then
      ∑ j : Fin m, a j * ((Nf j).b L ⟨0, hposrow L le_rfl j⟩)
    else
      let y := dcd (l + 1) (by omega) (by omega) i
      dj y.1 * ((Nf y.1).b l y.2)
  have fin_cast_symm_cast : ∀ {n m : ℕ} (h : n = m) (x : Fin n),
      Fin.cast h.symm (Fin.cast h x) = x := by
    intro n m h x
    cases h
    rfl
  have fin_cast_cast_symm : ∀ {n m : ℕ} (h : n = m) (x : Fin m),
      Fin.cast h (Fin.cast h.symm x) = x := by
    intro n m h x
    cases h
    rfl
  have reindex_d : ∀ (G : Fin (P 0) → ℝ),
      (∑ q : Fin (P 0), G q) = ∑ k : Fin d, G (Fin.cast hP0.symm k) :=
    fun G => (sum_fin_cast hP0.symm G).symm
  have e0j : ∀ j : Fin m, Fin ((Nf j).p 0) ≃ Fin (P 0) := fun j =>
    { toFun := fun i => Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) i)
      invFun := fun q => Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q)
      left_inv := fun i => rfl
      right_inv := fun q => rfl }
  have reindex_two : ∀ (G : Fin (P 0) → ℝ) (j : Fin m),
      (∑ q : Fin (P 0), G q) = ∑ i' : Fin ((Nf j).p 0),
        G (Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) i')) := by
    intro G j
    rw [reindex_d G]
    exact (sum_fin_cast ((Nf j).hp_zero) (fun k : Fin d => G (Fin.cast hP0.symm k))).symm
  have mulVec_stack : ∀ (hL : 1 ≤ L) (v : Fin (P 0) → ℝ) (j : Fin m)
      (i : Fin ((Nf j).p (0 + 1))),
      Matrix.mulVec (W 0) v ((dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i⟩) =
        dj j * Matrix.mulVec ((Nf j).W 0)
          (fun i' => v (Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) i'))) i := by
    intro hL v j i
    have hrow_gen : ∀ (i' : Fin (P (0 + 1))) (q' : Fin (P 0)),
        (W 0) i' q' =
          dj ((dcd (0 + 1) (by omega) (by omega)) i').fst *
            (Nf ((dcd (0 + 1) (by omega) (by omega)) i').fst).W 0
              ((dcd (0 + 1) (by omega) (by omega)) i').snd
              (Fin.cast ((Nf ((dcd (0 + 1) (by omega) (by omega)) i').fst).hp_zero).symm
                (Fin.cast hP0 q')) := by
      intro i' q'
      have hne : ¬((0 : ℕ) = L) := by omega
      dsimp only [W]
      rw [dif_neg hne, dif_pos (show ((0 : ℕ) = 0) from rfl)]
      rfl
    have hrow : (W 0) ((dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i⟩) =
        fun q : Fin (P 0) =>
          dj j * ((Nf j).W 0 i (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q))) := by
      funext q
      have happ : (dcd (0 + 1) (by omega) (by omega))
          ((dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i⟩) = ⟨j, i⟩ :=
        Equiv.apply_symm_apply _ _
      rw [hrow_gen, happ]
    have step1 : Matrix.mulVec (W 0) v ((dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i⟩)
        = ∑ q : Fin (P 0),
            (dj j * ((Nf j).W 0 i (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q)))) * v q := by
      rw [show Matrix.mulVec (W 0) v ((dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i⟩)
          = ∑ q : Fin (P 0),
              (W 0) ((dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i⟩) q * v q from by
        simp only [Matrix.mulVec, dotProduct]]
      exact Finset.sum_congr rfl (fun q _ => by rw [hrow])
    have step2 : Matrix.mulVec ((Nf j).W 0)
        (fun i' => v (Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) i'))) i
        = ∑ i' : Fin ((Nf j).p 0),
            ((Nf j).W 0 i i') * v (Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) i')) := by
      simp only [Matrix.mulVec, dotProduct]
    rw [step1, step2]
    rw [show (∑ q : Fin (P 0),
          (dj j * ((Nf j).W 0 i (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q)))) * v q)
        = dj j * ∑ q : Fin (P 0),
            ((Nf j).W 0 i (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q))) * v q from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun q _ => by ring)]
    congr 1
    rw [reindex_two (fun q : Fin (P 0) =>
      ((Nf j).W 0 i (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q))) * v q) j]
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    simp only [fin_cast_cast_symm, fin_cast_symm_cast]
  have mulVec_block : ∀ (l : ℕ) (h1 : 1 ≤ l) (h2 : l < L) (v : Fin (P l) → ℝ) (j : Fin m)
      (i : Fin ((Nf j).p (l + 1))),
      Matrix.mulVec (W l) v ((dcd (l + 1) (by omega) (by omega)).symm ⟨j, i⟩) =
        Matrix.mulVec ((Nf j).W l) (fun q => v ((dcd l (by omega) (by omega)).symm ⟨j, q⟩)) i := by
    intro l h1 h2 v j i
    have hrow_gen : ∀ (i' : Fin (P (l + 1))) (q' : Fin (P l)),
        (W l) i' q' =
          (if h : ((dcd (l + 1) (by omega) (by omega)) i').1 =
              ((dcd l (by omega) (by omega)) q').1
            then (Nf ((dcd (l + 1) (by omega) (by omega)) i').1).W l
              ((dcd (l + 1) (by omega) (by omega)) i').2
              (h.symm ▸ ((dcd l (by omega) (by omega)) q').2)
            else 0) := by
      intro i' q'
      have hneL : ¬(l = L) := by omega
      have hne0 : ¬(l = 0) := by omega
      have hneLast : ¬(l = L + 1) := by omega
      dsimp only [W]
      rw [dif_neg hneL, dif_neg hne0, dif_neg hneLast]
      rfl
    have sec : Matrix.mulVec (W l) v ((dcd (l + 1) (by omega) (by omega)).symm ⟨j, i⟩)
        = ∑ q : Fin (P l),
            (W l) ((dcd (l + 1) (by omega) (by omega)).symm ⟨j, i⟩) q * v q := by
      simp only [Matrix.mulVec, dotProduct]
    have step2 : Matrix.mulVec ((Nf j).W l)
        (fun q => v ((dcd l (by omega) (by omega)).symm ⟨j, q⟩)) i
        = ∑ i' : Fin ((Nf j).p l),
            (Nf j).W l i i' * v ((dcd l (by omega) (by omega)).symm ⟨j, i'⟩) := by
      simp only [Matrix.mulVec, dotProduct]
    have hpair : ∀ a : (Σ j' : Fin m, Fin ((Nf j').p l)),
        (W l) ((dcd (l + 1) (by omega) (by omega)).symm ⟨j, i⟩)
            ((dcd l (by omega) (by omega)).symm a) =
          (if h : j = a.1 then (Nf j).W l i (h.symm ▸ a.2) else 0) := by
      intro a
      have happ : (dcd (l + 1) (by omega) (by omega))
          ((dcd (l + 1) (by omega) (by omega)).symm ⟨j, i⟩) = ⟨j, i⟩ :=
        Equiv.apply_symm_apply _ _
      rw [hrow_gen, happ,
        dcd_apply_symm l (by omega) (by omega) (by omega) (by omega)]
    rw [sec, step2]
    rw [sum_equiv (e := (dcd l (by omega) (by omega)).symm)
      (f := fun q : Fin (P l) =>
        (W l) ((dcd (l + 1) (by omega) (by omega)).symm ⟨j, i⟩) q * v q)]
    rw [show (∑ a : (Σ j' : Fin m, Fin ((Nf j').p l)),
          (W l) ((dcd (l + 1) (by omega) (by omega)).symm ⟨j, i⟩)
            ((dcd l (by omega) (by omega)).symm a) *
            v ((dcd l (by omega) (by omega)).symm a))
        = ∑ a : (Σ j' : Fin m, Fin ((Nf j').p l)),
            (if h : j = a.1 then (Nf j).W l i (h.symm ▸ a.2) else 0) *
            v ((dcd l (by omega) (by omega)).symm a) from
      Finset.sum_congr rfl (fun a _ => by rw [hpair a])]
    rw [sum_sigma_split]
    have hinner : ∀ j' : Fin m,
        (∑ i' : Fin ((Nf j').p l),
            (if h : j = j' then (Nf j).W l i (h.symm ▸ i') else 0) *
              v ((dcd l (by omega) (by omega)).symm ⟨j', i'⟩)) =
          (if j = j' then (1 : ℝ) else 0) *
            (∑ i' : Fin ((Nf j).p l),
              (Nf j).W l i i' * v ((dcd l (by omega) (by omega)).symm ⟨j, i'⟩)) := by
      intro j'
      by_cases hjj : j = j'
      · subst hjj
        rw [if_pos rfl, one_mul]
        refine Finset.sum_congr rfl (fun i' _ => ?_)
        rw [dif_pos rfl]
      · rw [if_neg hjj, zero_mul]
        rw [show (∑ i' : Fin ((Nf j').p l),
              (if h : j = j' then (Nf j).W l i (h.symm ▸ i') else 0) *
                v ((dcd l (by omega) (by omega)).symm ⟨j', i'⟩))
            = ∑ _i' : Fin ((Nf j').p l), (0 : ℝ) from
          Finset.sum_congr rfl (fun i' _ => by rw [dif_neg hjj, zero_mul])]
        simp
    rw [show (∑ j' : Fin m, ∑ i' : Fin ((Nf j').p l),
          (if h : j = j' then (Nf j).W l i (h.symm ▸ i') else 0) *
            v ((dcd l (by omega) (by omega)).symm ⟨j', i'⟩))
        = ∑ j' : Fin m, (if j = j' then (1 : ℝ) else 0) *
            (∑ i' : Fin ((Nf j).p l),
              (Nf j).W l i i' * v ((dcd l (by omega) (by omega)).symm ⟨j, i'⟩)) from
      Finset.sum_congr rfl (fun j' _ => hinner j')]
    rw [Finset.sum_boole_mul]
    simp

  let N : FNNRep d L :=
    { p := P
      hp_pos := hPpos
      hp_zero := hP0
      hp_last := hPlast
      W := W
      b := b }
  refine ⟨N, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hL0 : L = 0
    · have hf : False := by dsimp [L] at hL0; omega
      exact hf.elim
    · let xf : Fin (N.p 0) → ℝ := fun q => x (Fin.cast hP0 q)
      have bmax : ∀ (c A : ℝ), 0 < c → max (c * A) 0 = c * max A 0 := by
        intro c A hc
        by_cases h : 0 ≤ A
        · rw [max_eq_left h, max_eq_left (mul_nonneg (le_of_lt hc) h)]
        · have hA : A ≤ 0 := le_of_lt (not_le.mp h)
          rw [max_eq_right hA,
            max_eq_right (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hA), mul_zero]
      have bias_eq : ∀ (k : ℕ) (hk : k < L) (j : Fin m) (i : Fin ((Nf j).p (k + 1))),
          b k ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i⟩) = dj j * (Nf j).b k i := by
        intro k hk j i
        have hne : ¬(k = L) := by omega
        have h1 : ¬((k + 1) = 0) := by omega
        have h2 : ¬((k + 1) = L + 1) := by omega
        dsimp only [b]
        rw [dif_neg hne, dcd_apply_symm (k + 1) h1 h2 h1 h2]
      have hxf : ∀ (j : Fin m) (i : Fin ((Nf j).p 0)),
          xf (Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) i)) =
            x (Fin.cast ((Nf j).hp_zero) i) := by
        intro j i
        dsimp only [xf]
        rw [fin_cast_cast_symm]
      have hpt : ∀ (k : ℕ) (h0 : k ≠ 0) (hl : k ≠ L + 1) (h1 : 1 ≤ k) (hk : k ≤ L)
          (j : Fin m) (i : Fin ((Nf j).p k)),
          N.evalAux k xf ((dcd k h0 hl).symm ⟨j, i⟩) =
            dj j * (Nf j).evalAux k (fun j' => x (Fin.cast ((Nf j).hp_zero) j')) i := by
        intro k
        induction k with
        | zero => intro h0 hl h1; exact absurd h1 (by omega)
        | succ k ih =>
          intro h0 hl h1 hk j i
          have hkl : k < L := by omega
          have hmv : Matrix.mulVec (W k) (N.evalAux k xf) ((dcd (k + 1) h0 hl).symm ⟨j, i⟩) =
              dj j * Matrix.mulVec ((Nf j).W k)
                ((Nf j).evalAux k (fun j' => x (Fin.cast ((Nf j).hp_zero) j'))) i := by
            by_cases hk0 : k = 0
            · subst hk0
              have hvec : (fun i' : Fin ((Nf j).p 0) =>
                  xf (Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) i'))) =
                  (fun j' : Fin ((Nf j).p 0) => x (Fin.cast ((Nf j).hp_zero) j')) := by
                funext i'
                exact hxf j i'
              rw [show N.evalAux 0 xf = xf from rfl,
                mulVec_stack (by omega) xf j i, hvec]
              rfl
            · have h1' : 1 ≤ k := by omega
              rw [mulVec_block k h1' hkl (N.evalAux k xf) j i]
              have hmid : ((Nf j).W k).mulVec (fun q : Fin ((Nf j).p k) =>
                    N.evalAux k xf ((dcd k (by omega) (by omega)).symm ⟨j, q⟩)) i
                  = dj j * ((Nf j).W k).mulVec
                    ((Nf j).evalAux k (fun j' => x (Fin.cast ((Nf j).hp_zero) j'))) i := by
                rw [show ((Nf j).W k).mulVec (fun q : Fin ((Nf j).p k) =>
                      N.evalAux k xf ((dcd k (by omega) (by omega)).symm ⟨j, q⟩)) i
                    = ∑ q, ((Nf j).W k) i q *
                      N.evalAux k xf ((dcd k (by omega) (by omega)).symm ⟨j, q⟩) from by
                  simp only [Matrix.mulVec, dotProduct]]
                rw [show ((Nf j).W k).mulVec
                      ((Nf j).evalAux k (fun j' => x (Fin.cast ((Nf j).hp_zero) j'))) i
                    = ∑ q, ((Nf j).W k) i q *
                      (Nf j).evalAux k (fun j' => x (Fin.cast ((Nf j).hp_zero) j')) q from by
                  simp only [Matrix.mulVec, dotProduct]]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun q _ => ?_)
                rw [ih hk0 (by omega) h1' (by omega) j q]
                ring
              exact hmid
          show max (Matrix.mulVec (W k) (N.evalAux k xf) ((dcd (k + 1) h0 hl).symm ⟨j, i⟩) +
              b k ((dcd (k + 1) h0 hl).symm ⟨j, i⟩)) 0 =
            dj j * max (Matrix.mulVec ((Nf j).W k)
              ((Nf j).evalAux k (fun j' => x (Fin.cast ((Nf j).hp_zero) j'))) i + (Nf j).b k i) 0
          rw [hmv, bias_eq k hkl j i, ← mul_add]
          exact bmax (dj j) _ (hdj_pos j)
      have hLHS : N.toFun x =
          (∑ q : Fin (P L), (W L) ⟨0, hPpos (L + 1) le_rfl⟩ q * (N.evalAux L xf) q) +
            b L ⟨0, hPpos (L + 1) le_rfl⟩ := by
        rw [show N.toFun x = Matrix.mulVec (W L) (N.evalAux L xf)
              ⟨0, hPpos (L + 1) le_rfl⟩ + b L ⟨0, hPpos (L + 1) le_rfl⟩ from rfl]
        rw [show Matrix.mulVec (W L) (N.evalAux L xf) ⟨0, hPpos (L + 1) le_rfl⟩ =
            ∑ q : Fin (P L), (W L) ⟨0, hPpos (L + 1) le_rfl⟩ q * (N.evalAux L xf) q from by
          simp only [Matrix.mulVec, dotProduct]]
      have hWread : ∀ q : Fin (P L),
          (W L) ⟨0, hPpos (L + 1) le_rfl⟩ q =
            (a ((dcd L hL0 (by omega)) q).1 / dj ((dcd L hL0 (by omega)) q).1) *
              ((Nf ((dcd L hL0 (by omega)) q).1).W L
                ⟨0, hposrow L (by omega) ((dcd L hL0 (by omega)) q).1⟩
                ((dcd L hL0 (by omega)) q).2) := by
        intro q
        dsimp only [W]
        rw [dif_pos (show L = L from rfl)]
        split_ifs
        rfl
      have hbias : b L ⟨0, hPpos (L + 1) le_rfl⟩ =
          ∑ j : Fin m, a j * ((Nf j).b L ⟨0, hposrow L le_rfl j⟩) := by
        dsimp only [b]
        rw [dif_pos (show L = L from rfl)]
      have hmain : (∑ q : Fin (P L), (W L) ⟨0, hPpos (L + 1) le_rfl⟩ q *
            (N.evalAux L xf) q) =
          ∑ j : Fin m, ∑ i' : Fin ((Nf j).p L),
            (a j * ((Nf j).W L ⟨0, hposrow L (by omega) j⟩ i')) *
              ((Nf j).evalAux L (fun j' => x (Fin.cast ((Nf j).hp_zero) j')) i') := by
        rw [show (∑ q : Fin (P L), (W L) ⟨0, hPpos (L + 1) le_rfl⟩ q *
              (N.evalAux L xf) q)
            = ∑ q : Fin (P L),
              ((a ((dcd L hL0 (by omega)) q).1 / dj ((dcd L hL0 (by omega)) q).1) *
                ((Nf ((dcd L hL0 (by omega)) q).1).W L
                  ⟨0, hposrow L (by omega) ((dcd L hL0 (by omega)) q).1⟩
                  ((dcd L hL0 (by omega)) q).2)) * (N.evalAux L xf) q from
          Finset.sum_congr rfl (fun q _ => by rw [hWread q])]
        rw [sum_equiv (e := (dcd L hL0 (by omega)).symm)
          (f := fun q : Fin (P L) =>
              ((a ((dcd L hL0 (by omega)) q).1 / dj ((dcd L hL0 (by omega)) q).1) *
                ((Nf ((dcd L hL0 (by omega)) q).1).W L
                  ⟨0, hposrow L (by omega) ((dcd L hL0 (by omega)) q).1⟩
                  ((dcd L hL0 (by omega)) q).2)) * (N.evalAux L xf) q)]
        rw [show (∑ x' : (Σ j' : Fin m, Fin ((Nf j').p L)),
              ((a ((dcd L hL0 (by omega)) ((dcd L hL0 (by omega)).symm x')).1 /
                  dj ((dcd L hL0 (by omega)) ((dcd L hL0 (by omega)).symm x')).1) *
                ((Nf ((dcd L hL0 (by omega))
                    ((dcd L hL0 (by omega)).symm x')).1).W L
                  ⟨0, hposrow L (by omega) ((dcd L hL0 (by omega))
                    ((dcd L hL0 (by omega)).symm x')).1⟩
                  ((dcd L hL0 (by omega)) ((dcd L hL0 (by omega)).symm x')).2)) *
                (N.evalAux L xf) ((dcd L hL0 (by omega)).symm x'))
            = ∑ x' : (Σ j' : Fin m, Fin ((Nf j').p L)),
              ((a x'.1 / dj x'.1) * ((Nf x'.1).W L ⟨0, hposrow L (by omega) x'.1⟩ x'.2)) *
                (N.evalAux L xf) ((dcd L hL0 (by omega)).symm x') from
          Finset.sum_congr rfl (fun x' _ => by
            rw [dcd_apply_symm L hL0 (by omega) hL0 (by omega)])]
        rw [sum_sigma_split]
        rw [show (∑ j' : Fin m, ∑ i' : Fin ((Nf j').p L),
              ((a j' / dj j') * ((Nf j').W L ⟨0, hposrow L (by omega) j'⟩ i')) *
                (N.evalAux L xf) ((dcd L hL0 (by omega)).symm ⟨j', i'⟩))
            = ∑ j' : Fin m, ∑ i' : Fin ((Nf j').p L),
              ((a j' / dj j') * ((Nf j').W L ⟨0, hposrow L (by omega) j'⟩ i')) *
                (dj j' * ((Nf j').evalAux L
                  (fun j'' => x (Fin.cast ((Nf j').hp_zero) j'')) i')) from
          Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl (fun i' _ => by
            rw [hpt L hL0 (by omega) (by omega) (by omega) j' i']))]
        refine Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl (fun i' _ => ?_))
        have h1 : (a j' / dj j') * dj j' = a j' := by
          rw [mul_comm]
          exact hdj_div j'
        calc ((a j' / dj j') * ((Nf j').W L ⟨0, hposrow L (by omega) j'⟩ i')) *
              (dj j' * ((Nf j').evalAux L
                (fun j'' => x (Fin.cast ((Nf j').hp_zero) j'')) i'))
            = ((a j' / dj j') * dj j') *
                (((Nf j').W L ⟨0, hposrow L (by omega) j'⟩ i') *
                  ((Nf j').evalAux L
                    (fun j'' => x (Fin.cast ((Nf j').hp_zero) j'')) i')) := by
              ring
          _ = a j' * (((Nf j').W L ⟨0, hposrow L (by omega) j'⟩ i') *
                  ((Nf j').evalAux L
                    (fun j'' => x (Fin.cast ((Nf j').hp_zero) j'')) i')) := by
              rw [h1]
          _ = (a j' * ((Nf j').W L ⟨0, hposrow L (by omega) j'⟩ i')) *
                  ((Nf j').evalAux L
                    (fun j'' => x (Fin.cast ((Nf j').hp_zero) j'')) i') := by
              ring
      rw [hLHS, hmain, hbias, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [show (∑ i' : Fin ((Nf j).p L),
            (a j * ((Nf j).W L ⟨0, hposrow L (by omega) j⟩ i')) *
              ((Nf j).evalAux L (fun j' => x (Fin.cast ((Nf j).hp_zero) j')) i'))
          = a j * (∑ i' : Fin ((Nf j).p L),
              ((Nf j).W L ⟨0, hposrow L (by omega) j⟩ i') *
                ((Nf j).evalAux L (fun j' => x (Fin.cast ((Nf j).hp_zero) j')) i')) from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i' _ => by ring)]
      rw [← mul_add]
      congr 1
  · have key : ∀ l ∈ Finset.range (L + 2), P l ≤ (∑ j : Fin m, (Nf j).width) + m := by
      intro l hl
      have hl2 : l ≤ L + 1 := by
        simp only [Finset.mem_range] at hl
        omega
      by_cases h0 : l = 0
      · rw [h0, hP0]
        have hdw : ∀ j : Fin m, d ≤ (Nf j).width := by
          intro j
          have hle : (Nf j).p 0 ≤ (Nf j).width :=
            Finset.le_sup (f := fun l => (Nf j).p l) (Finset.mem_range.mpr (by omega))
          have hz := (Nf j).hp_zero
          omega
        have hsum2 : (∑ j : Fin m, d) ≤ ∑ j : Fin m, (Nf j).width :=
          Finset.sum_le_sum (fun j _ => hdw j)
        have hconst : (∑ j : Fin m, d) = m * d := by
          simp [Finset.sum_const, Finset.card_univ]
        have hmul : d ≤ m * d := by
          have h := Nat.mul_le_mul_right d hm
          simpa using h
        omega
      · by_cases hlast : l = L + 1
        · rw [hlast, hPlast]
          omega
        · have hsum : P l = ∑ j : Fin m, (Nf j).p l := by simp [P, h0, hlast]
          rw [hsum]
          have hle : (∑ j : Fin m, (Nf j).p l) ≤ ∑ j : Fin m, (Nf j).width :=
            Finset.sum_le_sum (fun j _ =>
              Finset.le_sup (f := fun l => (Nf j).p l) (Finset.mem_range.mpr (by omega)))
          omega
    have hNwidth : N.width = (Finset.range (L + 2)).sup (fun l => P l) := rfl
    rw [hNwidth]
    exact Finset.sup_le key
  · let c : ℝ := ∑ j : Fin m, max 1 |a j|
    let qf : ℕ → ℝ := fun l => if L=0 then c else if l=0 ∨ l=L then Real.sqrt c else 1
    have hsharp : ∀ l ∈ Finset.range (L+1), N.ssnpLayer l ≤ qf l * (⨆ j : Fin m, (Nf j).ssnpLayer l) := by
      intro l hl
      have hc1 : (1 : ℝ) ≤ ∑ j : Fin m, max 1 |a j| := by
        have h1 : ∀ j : Fin m, (1 : ℝ) ≤ max 1 |a j| := fun j => le_max_left _ _
        have h2 : (∑ j : Fin m, (1 : ℝ)) ≤ ∑ j : Fin m, max 1 |a j| :=
          Finset.sum_le_sum (fun j _ => h1 j)
        have h3 : (∑ j : Fin m, (1 : ℝ)) = (m : ℝ) := by simp
        have h4 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hsupnn : 0 ≤ ⨆ j : Fin m, (Nf j).ssnpLayer l := by
        have h := ssnp_le_iSup l ⟨0, hm⟩
        have h2 := ssnp_nonneg (Nf ⟨0, hm⟩) l
        linarith
      have wrow_gen : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkL : k < L) (hA : k + 1 ≠ 0)
          (hB : k + 1 ≠ L + 1) (hC : k ≠ 0) (hD : k ≠ L + 1)
          (i : Fin (P (k + 1))) (q : Fin (P k)),
          (W k) i q =
            (if h : ((dcd (k + 1) hA hB) i).1 = ((dcd k hC hD) q).1
              then (Nf ((dcd (k + 1) hA hB) i).1).W k ((dcd (k + 1) hA hB) i).2
                (h.symm ▸ ((dcd k hC hD) q).2)
              else 0) := by
        intro k hk1 hkL hA hB hC hD i q
        have h1 : ¬(k = L) := by omega
        dsimp only [W]
        rw [dif_neg h1, dif_neg hC, dif_neg hD]
        rfl
      have wentry : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkL : k < L) (j : Fin m)
          (i' : Fin ((Nf j).p (k + 1))) (q' : Fin ((Nf j).p k)),
          (W k) ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i'⟩)
              ((dcd k (by omega) (by omega)).symm ⟨j, q'⟩) = (Nf j).W k i' q' := by
        intro k hk1 hkL j i' q'
        have hA : k + 1 ≠ 0 := by omega
        have hB : k + 1 ≠ L + 1 := by omega
        have hC : k ≠ 0 := by omega
        have hD : k ≠ L + 1 := by omega
        have happ1 : (dcd (k + 1) (by omega) (by omega))
            ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i'⟩) = ⟨j, i'⟩ :=
          Equiv.apply_symm_apply _ _
        have happ2 : (dcd k (by omega) (by omega))
            ((dcd k (by omega) (by omega)).symm ⟨j, q'⟩) = ⟨j, q'⟩ :=
          Equiv.apply_symm_apply _ _
        rw [wrow_gen k hk1 hkL hA hB hC hD
          ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i'⟩)
          ((dcd k (by omega) (by omega)).symm ⟨j, q'⟩), happ1, happ2]
        rw [dif_pos rfl]
      have benter : ∀ (k : ℕ) (hk : k < L) (j : Fin m) (i : Fin ((Nf j).p (k + 1))),
          b k ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i⟩) = dj j * (Nf j).b k i := by
        intro k hk j i
        have hne : ¬(k = L) := by omega
        have h1 : ¬((k + 1) = 0) := by omega
        have h2 : ¬((k + 1) = L + 1) := by omega
        dsimp only [b]
        rw [dif_neg hne, dcd_apply_symm (k + 1) h1 h2 h1 h2]
  
      have wentry0 : ∀ (hL : 1 ≤ L) (j : Fin m) (i' : Fin ((Nf j).p (0 + 1)))
          (q : Fin (P 0)),
          (W 0) ((dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i'⟩) q =
            dj j * (Nf j).W 0 i' (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q)) := by
        intro hL j i' q
        have hrow_gen : ∀ (i₂ : Fin (P (0 + 1))) (q₂ : Fin (P 0)),
            (W 0) i₂ q₂ =
              dj ((dcd (0 + 1) (by omega) (by omega)) i₂).fst *
                (Nf ((dcd (0 + 1) (by omega) (by omega)) i₂).fst).W 0
                  ((dcd (0 + 1) (by omega) (by omega)) i₂).snd
                  (Fin.cast ((Nf ((dcd (0 + 1) (by omega) (by omega)) i₂).fst).hp_zero).symm
                    (Fin.cast hP0 q₂)) := by
          intro i₂ q₂
          have hne : ¬((0 : ℕ) = L) := by omega
          dsimp only [W]
          rw [dif_neg hne, dif_pos (show ((0 : ℕ) = 0) from rfl)]
          rfl
        have happ : (dcd (0 + 1) (by omega) (by omega))
            ((dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i'⟩) = ⟨j, i'⟩ :=
          Equiv.apply_symm_apply _ _
        rw [hrow_gen, happ]
      have wrow_fn : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkL : k < L) (j : Fin m)
          (i' : Fin ((Nf j).p (k + 1))),
          (W k) ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i'⟩) =
            fun q : Fin (P k) =>
              (if h : j = ((dcd k (by omega) (by omega)) q).1
                then (Nf j).W k i' (h.symm ▸ ((dcd k (by omega) (by omega)) q).2)
                else 0) := by
        intro k hk1 hkL j i'
        funext q
        have happ : (dcd (k + 1) (by omega) (by omega))
            ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i'⟩) = ⟨j, i'⟩ :=
          Equiv.apply_symm_apply _ _
        rw [wrow_gen k hk1 hkL (by omega) (by omega) (by omega) (by omega)
          ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i'⟩) q, happ]
        try rfl
      have negN : ∀ (k : ℕ) (hk : k < L) (j : Fin m)
          (i1 i2 : Fin ((Nf j).p (k + 1))),
          ((Nf j).W k i1, (Nf j).b k i1) = -((Nf j).W k i2, (Nf j).b k i2) →
          ((W k) ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i1⟩),
              b k ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i1⟩)) =
            -((W k) ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i2⟩),
              b k ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i2⟩)) := by
        intro k hk j i1 i2 hpair
        have hW' : (Nf j).W k i1 = -((Nf j).W k i2) := congrArg Prod.fst hpair
        have hb' : (Nf j).b k i1 = -((Nf j).b k i2) := congrArg Prod.snd hpair
        have hW : (W k) ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i1⟩) =
            -((W k) ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i2⟩)) := by
          by_cases hk0 : k = 0
          · subst hk0
            funext q
            show (W 0) ((dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i1⟩) q =
              -((W 0) ((dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i2⟩) q)
            rw [wentry0 (by omega) j i1 q, wentry0 (by omega) j i2 q]
            rw [congrFun hW' (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q))]
            simp only [Pi.neg_apply,mul_neg]
          · have hk1 : 1 ≤ k := by omega
            funext q
            show (W k) ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i1⟩) q =
              -((W k) ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i2⟩) q)
            have e1 : (W k) ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i1⟩) q =
                (if h : j = ((dcd k (by omega) (by omega)) q).1
                  then (Nf j).W k i1 (h.symm ▸ ((dcd k (by omega) (by omega)) q).2)
                  else 0) := congrFun (wrow_fn k hk1 hk j i1) q
            have e2 : (W k) ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i2⟩) q =
                (if h : j = ((dcd k (by omega) (by omega)) q).1
                  then (Nf j).W k i2 (h.symm ▸ ((dcd k (by omega) (by omega)) q).2)
                  else 0) := congrFun (wrow_fn k hk1 hk j i2) q
            rw [e1, e2]
            by_cases hq : j = ((dcd k (by omega) (by omega)) q).1
            · rw [dif_pos hq, dif_pos hq]
              exact congrFun hW' (hq.symm ▸ ((dcd k (by omega) (by omega)) q).2)
            · rw [dif_neg hq, dif_neg hq, neg_zero]
        have hb : b k ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i1⟩) =
            -(b k ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, i2⟩)) := by
          rw [benter k hk j i1, benter k hk j i2]
          rw [hb',mul_neg]
        exact Prod.ext hW hb
      have admT : ∀ (k : ℕ) (hk : k < L) (I : Finset (Fin (P (k + 1)))) (j : Fin m),
          I ∈ admissibleRows (W k) (b k) →
          (Finset.univ.filter (fun i' : Fin ((Nf j).p (k + 1)) =>
            (dcd (k + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I)) ∈
            admissibleRows ((Nf j).W k) ((Nf j).b k) := by
        intro k hk I j hI
        have hcond := (Finset.mem_filter.mp hI).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simp), ?_⟩
        intro i1 hi1 i2 hi2 hne
        have h1 : (dcd (k + 1) (by omega) (by omega)).symm ⟨j, i1⟩ ∈ I :=
          (Finset.mem_filter.mp hi1).2
        have h2 : (dcd (k + 1) (by omega) (by omega)).symm ⟨j, i2⟩ ∈ I :=
          (Finset.mem_filter.mp hi2).2
        have hne' : (dcd (k + 1) (by omega) (by omega)).symm ⟨j, i1⟩ ≠
            (dcd (k + 1) (by omega) (by omega)).symm ⟨j, i2⟩ := by
          intro h
          have h3 : (⟨j, i1⟩ : (Σ j' : Fin m, Fin ((Nf j').p (k + 1)))) = ⟨j, i2⟩ := by
            have hh := congrArg (dcd (k + 1) (by omega) (by omega)) h
            simpa using hh
          have h4 : i1 = i2 := by
            cases h3
            try rfl
          exact hne h4
        intro heq
        exact hcond _ h1 _ h2 hne' (negN k hk j i1 i2 heq)
      have sum_ind : ∀ {n : ℕ} (I : Finset (Fin n)) (f : Fin n → ℝ),
          (∑ i : Fin n, (if i ∈ I then (1 : ℝ) else 0) * f i) = ∑ i ∈ I, f i := by
        intro n I f
        refine Finset.induction_on I ?_ ?_
        · simp
        · intro a s ha ih
          rw [Finset.sum_insert ha, ← ih]
          have hs : (∑ i : Fin n, (if i = a then (1 : ℝ) else 0) * f i) = f a := by
            rw [show (∑ i : Fin n, (if i = a then (1 : ℝ) else 0) * f i)
                = ∑ i : Fin n, (if a = i then (1 : ℝ) else 0) * f i from
              Finset.sum_congr rfl (fun i _ => by
                by_cases h : i = a
                · rw [if_pos h, if_pos h.symm]
                · rw [if_neg h, if_neg (fun hc => h hc.symm)])]
            rw [Finset.sum_boole_mul]
            simp
          rw [← hs, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases h1 : i = a
          · have hmem : i ∈ insert a s := by
              rw [h1]
              exact Finset.mem_insert_self a s
            have hns : ¬(i ∈ s) := fun hc => ha (h1 ▸ hc)
            rw [if_pos hmem, if_pos h1, if_neg hns]
            ring
          · by_cases h2 : i ∈ s
            · rw [if_pos (Finset.mem_insert_of_mem h2), if_neg h1, if_pos h2]
              ring
            · have hins : ¬(i ∈ insert a s) := fun hc => (Finset.mem_insert.mp hc).elim h1 h2
              rw [if_neg hins, if_neg h1, if_neg h2]
              ring
      have rowsplit : ∀ (l : ℕ) (h1 : 1 ≤ l) (hlL : l < L)
          (I : Finset (Fin (P (l + 1)))) (x : Fin (P l) → ℝ),
          (∑ i ∈ I, (Matrix.mulVec (W l) x i) ^ 2) =
            ∑ j : Fin m, ∑ i' ∈ (Finset.univ.filter (fun i' : Fin ((Nf j).p (l + 1)) =>
                (dcd (l + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I)),
              (Matrix.mulVec ((Nf j).W l)
                (fun q' => x ((dcd l (by omega) (by omega)).symm ⟨j, q'⟩)) i') ^ 2 := by
        intro l h1 hlL I x
        rw [← sum_ind I (fun i => (Matrix.mulVec (W l) x i) ^ 2)]
        rw [sum_equiv (e := (dcd (l + 1) (by omega) (by omega)).symm)
          (f := fun i : Fin (P (l + 1)) =>
            (if i ∈ I then (1 : ℝ) else 0) * (Matrix.mulVec (W l) x i) ^ 2)]
        rw [sum_sigma_split]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← sum_ind (Finset.univ.filter (fun i' : Fin ((Nf j).p (l + 1)) =>
            (dcd (l + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I))
          (fun i' => (Matrix.mulVec ((Nf j).W l)
            (fun q' => x ((dcd l (by omega) (by omega)).symm ⟨j, q'⟩)) i') ^ 2)]
        refine Finset.sum_congr rfl (fun i' _ => ?_)
        have hiff : ((dcd (l + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I) ↔
            (i' ∈ Finset.univ.filter (fun i' : Fin ((Nf j).p (l + 1)) =>
              (dcd (l + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I)) := by
          rw [Finset.mem_filter]
          exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
        by_cases hq : (dcd (l + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I
        · rw [if_pos hq, if_pos (hiff.mp hq), mulVec_block l h1 hlL x j i']
        · rw [if_neg hq, if_neg (fun hc => hq (hiff.mpr hc))]
          simp
      have colsplit : ∀ (l : ℕ) (h0 : l ≠ 0) (hL : l ≠ L + 1) (J : Finset (Fin (P l)))
          (x : Fin (P l) → ℝ),
          (∑ q ∈ J, (x q) ^ 2) =
            ∑ j : Fin m, ∑ q' ∈ (Finset.univ.filter (fun q' : Fin ((Nf j).p l) =>
                (dcd l (by omega) (by omega)).symm ⟨j, q'⟩ ∈ J)),
              (x ((dcd l (by omega) (by omega)).symm ⟨j, q'⟩)) ^ 2 := by
        intro l h0 hL J x
        rw [← sum_ind J (fun q => (x q) ^ 2)]
        rw [sum_equiv (e := (dcd l (by omega) (by omega)).symm)
          (f := fun q : Fin (P l) => (if q ∈ J then (1 : ℝ) else 0) * (x q) ^ 2)]
        rw [sum_sigma_split]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← sum_ind (Finset.univ.filter (fun q' : Fin ((Nf j).p l) =>
            (dcd l (by omega) (by omega)).symm ⟨j, q'⟩ ∈ J))
          (fun q' => (x ((dcd l (by omega) (by omega)).symm ⟨j, q'⟩)) ^ 2)]
        refine Finset.sum_congr rfl (fun q' _ => ?_)
        have hiff : ((dcd l (by omega) (by omega)).symm ⟨j, q'⟩ ∈ J) ↔
            (q' ∈ Finset.univ.filter (fun q' : Fin ((Nf j).p l) =>
              (dcd l (by omega) (by omega)).symm ⟨j, q'⟩ ∈ J)) := by
          rw [Finset.mem_filter]
          exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
        by_cases hq : (dcd l (by omega) (by omega)).symm ⟨j, q'⟩ ∈ J
        · rw [if_pos hq, if_pos (hiff.mp hq)]
        · rw [if_neg hq, if_neg (fun hc => hq (hiff.mpr hc))]
      have homog : ∀ {mr pr : ℕ} (W : Matrix (Fin mr) (Fin pr) ℝ) (I : Finset (Fin mr))
          (J : Finset (Fin pr)) (y : Fin pr → ℝ), (∀ q, q ∉ J → y q = 0) →
          Real.sqrt (∑ i ∈ I, (Matrix.mulVec W y i) ^ 2) ≤
            subOpNorm W I J * Real.sqrt (∑ q ∈ J, (y q) ^ 2) := by
        intro mr pr W I J y hy
        by_cases ht : (∑ q ∈ J, (y q) ^ 2) = 0
        · have hyall : ∀ q, y q = 0 := by
            intro q
            by_cases hq : q ∈ J
            · have hle : (y q) ^ 2 ≤ ∑ q' ∈ J, (y q') ^ 2 :=
                Finset.single_le_sum (f := fun q' => (y q') ^ 2) (fun q' _ => by positivity) hq
              have h2 : (y q) ^ 2 = 0 := le_antisymm (by rw [ht] at hle; exact hle) (by positivity)
              have h3 : |y q| = 0 := by nlinarith [sq_abs (y q), h2, abs_nonneg (y q)]
              exact abs_eq_zero.mp h3
            · exact hy q hq
          have hy0 : y = fun _ => (0 : ℝ) := funext hyall
          rw [hy0]
          simp [Matrix.mulVec, dotProduct]
        · have htpos : 0 < ∑ q ∈ J, (y q) ^ 2 :=
            lt_of_le_of_ne (Finset.sum_nonneg (fun q _ => by positivity)) (Ne.symm ht)
          let s : ℝ := Real.sqrt (∑ q ∈ J, (y q) ^ 2)
          have hspos : 0 < s := by
            dsimp only [s]
            exact Real.sqrt_pos.mpr htpos
          have hs2 : s ^ 2 = ∑ q ∈ J, (y q) ^ 2 := by
            dsimp only [s]
            exact Real.sq_sqrt (le_of_lt htpos)
          show Real.sqrt (∑ i ∈ I, (Matrix.mulVec W y i) ^ 2) ≤ subOpNorm W I J * s
          have hzs : (∑ q ∈ J, (s⁻¹ * y q) ^ 2) ≤ 1 := by
            have hval : (∑ q ∈ J, (s⁻¹ * y q) ^ 2) = s⁻¹ ^ 2 * ∑ q ∈ J, (y q) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun q _ => by ring)
            refine le_of_eq ?_
            rw [hval, ← hs2, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hspos), one_pow]
          have hzmem : Real.sqrt (∑ i ∈ I, (Matrix.mulVec W (fun q => s⁻¹ * y q) i) ^ 2)
              ≤ subOpNorm W I J :=
            subOpNorm_mem_le W I J ⟨_, ⟨hzs, fun q hq => by rw [hy q hq, mul_zero]⟩, rfl⟩
          have hmv : ∀ i, Matrix.mulVec W (fun q => s⁻¹ * y q) i = s⁻¹ * Matrix.mulVec W y i := by
            intro i
            rw [show Matrix.mulVec W (fun q => s⁻¹ * y q) i = ∑ q, W i q * (s⁻¹ * y q) from by
              simp [Matrix.mulVec, dotProduct]]
            rw [show Matrix.mulVec W y i = ∑ q, W i q * y q from by
              simp [Matrix.mulVec, dotProduct]]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun q _ => by ring)
          have hsq : Real.sqrt (∑ i ∈ I, (Matrix.mulVec W (fun q => s⁻¹ * y q) i) ^ 2)
              = s⁻¹ * Real.sqrt (∑ i ∈ I, (Matrix.mulVec W y i) ^ 2) := by
            rw [show (∑ i ∈ I, (Matrix.mulVec W (fun q => s⁻¹ * y q) i) ^ 2)
                = s⁻¹ ^ 2 * ∑ i ∈ I, (Matrix.mulVec W y i) ^ 2 from by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun i _ => by rw [hmv i]; ring)]
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          have key : s⁻¹ * Real.sqrt (∑ i ∈ I, (Matrix.mulVec W y i) ^ 2) ≤ subOpNorm W I J := by
            rw [← hsq]
            exact hzmem
          have h1 : s * (s⁻¹ * Real.sqrt (∑ i ∈ I, (Matrix.mulVec W y i) ^ 2))
              = Real.sqrt (∑ i ∈ I, (Matrix.mulVec W y i) ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hspos), one_mul]
          rw [← h1]
          exact le_trans (mul_le_mul_of_nonneg_left key (le_of_lt hspos)) (le_of_eq (mul_comm _ _))
      have cast_mem_iff : ∀ {a b : ℕ} (f : ℕ → ℕ) (e : a = b)
          (A : Finset (Finset (Fin (f a)))) (J : Finset (Fin (f b))),
          (J ∈ (e ▸ A)) ↔ ((e.symm ▸ J : Finset (Fin (f a))) ∈ A) := by
        intro a b f e A J
        cases e
        exact Iff.rfl
      have famAbove_of_adm : ∀ (K : FNNRep d L) (l : ℕ) (h : ¬(l = L))
          {I : Finset (Fin (K.p (l + 1)))},
          I ∈ admissibleRows (K.W l) (K.b l) → I ∈ K.rowFamAbove l := by
        intro K l h I hI
        simpa [rowFamAbove, h] using hI
      have fam_of_adm : ∀ (K : FNNRep d L) (l : ℕ) (h0 : l ≠ 0)
          {J : Finset (Fin (K.p l))},
          ((Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm ▸ J :
              Finset (Fin (K.p (l - 1 + 1)))) ∈ admissibleRows (K.W (l - 1)) (K.b (l - 1)) →
          J ∈ K.rowFam l := by
        intro K l h0 J hJ
        have hg : K.rowFam l = ((Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)) ▸
            (admissibleRows (K.W (l - 1)) (K.b (l - 1)) :
              Finset (Finset (Fin (K.p (l - 1 + 1)))))) := by
          simp only [rowFam]
          first
            | exact dif_neg h0
            | exact if_neg h0
        rw [hg]
        exact (cast_mem_iff (fun k => K.p k) (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
          (admissibleRows (K.W (l - 1)) (K.b (l - 1))) J).mpr hJ
      have blockbound : ∀ (j : Fin m) (l : ℕ) (h1 : 1 ≤ l) (hlL : l < L)
          (I' : Finset (Fin ((Nf j).p (l + 1)))) (J' : Finset (Fin ((Nf j).p l)))
          (y : Fin ((Nf j).p l) → ℝ), (∀ q, q ∉ J' → y q = 0) →
          I' ∈ (Nf j).rowFamAbove l → J' ∈ (Nf j).rowFam l →
          Real.sqrt (∑ i' ∈ I', (Matrix.mulVec ((Nf j).W l) y i') ^ 2) ≤
            (⨆ j' : Fin m, (Nf j').ssnpLayer l) * Real.sqrt (∑ q' ∈ J', (y q') ^ 2) := by
        intro j l h1 hlL I' J' y hy hI' hJ'
        have hb := homog ((Nf j).W l) I' J' y hy
        have hle : subOpNorm ((Nf j).W l) I' J' ≤ ⨆ j' : Fin m, (Nf j').ssnpLayer l :=
          le_trans (ssnp_mem_le (Nf j) l hI' hJ') (ssnp_le_iSup l j)
        exact le_trans hb (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
      have rowsplit0 : ∀ (hL : 1 ≤ L) (I : Finset (Fin (P (0 + 1))))
          (x : Fin (P 0) → ℝ),
          (∑ i ∈ I, (Matrix.mulVec (W 0) x i) ^ 2) =
            ∑ j : Fin m, ∑ i' ∈ (Finset.univ.filter (fun i' : Fin ((Nf j).p (0 + 1)) =>
                (dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I)),
              (dj j * Matrix.mulVec ((Nf j).W 0)
                (fun q' => x (Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) q'))) i') ^ 2 := by
        intro hL I x
        rw [← sum_ind I (fun i => (Matrix.mulVec (W 0) x i) ^ 2)]
        rw [sum_equiv (e := (dcd (0 + 1) (by omega) (by omega)).symm)
          (f := fun i : Fin (P (0 + 1)) =>
            (if i ∈ I then (1 : ℝ) else 0) * (Matrix.mulVec (W 0) x i) ^ 2)]
        rw [sum_sigma_split]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← sum_ind (Finset.univ.filter (fun i' : Fin ((Nf j).p (0 + 1)) =>
            (dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I))
          (fun i' => (dj j * Matrix.mulVec ((Nf j).W 0)
            (fun q' => x (Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) q'))) i') ^ 2)]
        refine Finset.sum_congr rfl (fun i' _ => ?_)
        have hiff : ((dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I) ↔
            (i' ∈ Finset.univ.filter (fun i' : Fin ((Nf j).p (0 + 1)) =>
              (dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I)) := by
          rw [Finset.mem_filter]
          exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
        by_cases hq : (dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I
        · rw [if_pos hq, if_pos (hiff.mp hq), mulVec_stack hL x j i']
        · rw [if_neg hq, if_neg (fun hc => hq (hiff.mpr hc))]
          simp
  
      have sharpM : ∀ (l : ℕ) (h1 : 1 ≤ l) (hlL : l < L),
          N.ssnpLayer l ≤ ⨆ j : Fin m, (Nf j).ssnpLayer l := by
        intro l h1 hlL
        rcases l with _ | k
        · exact absurd h1 (by omega)
        have h0 : (k + 1) ≠ 0 := by omega
        have hSnn : 0 ≤ ⨆ j : Fin m, (Nf j).ssnpLayer (k + 1) := by
          have h := ssnp_le_iSup (k + 1) ⟨0, hm⟩
          have h2 := ssnp_nonneg (Nf ⟨0, hm⟩) (k + 1)
          linarith
        refine Real.sSup_le ?_ hSnn
        rintro c ⟨I, hI, J, hJ, rfl⟩
        have hIadm : I ∈ admissibleRows (W (k + 1)) (b (k + 1)) := by
          have hh : ¬(k + 1 = L) := by omega
          simpa [rowFamAbove, hh] using hI
        have hJadm : J ∈ admissibleRows (W k) (b k) := by
          have hh : ¬(k + 1 = 0) := h0
          simp only [rowFam] at hJ
          first
            | rw [dif_neg hh] at hJ
            | rw [if_neg hh] at hJ
          exact (mem_eqrec (fun l => P l) (k + 1)
            (Nat.sub_add_cancel (Nat.pos_of_ne_zero hh)) (admissibleRows (W k) (b k)) J).mp hJ
        have hJj : ∀ j : Fin m,
            (Finset.univ.filter (fun q' : Fin ((Nf j).p (k + 1)) =>
              (dcd (k + 1) (by omega) (by omega)).symm ⟨j, q'⟩ ∈ J)) ∈ (Nf j).rowFam (k + 1) := by
          intro j
          have hadm : (Finset.univ.filter (fun q' : Fin ((Nf j).p (k + 1)) =>
              (dcd (k + 1) (by omega) (by omega)).symm ⟨j, q'⟩ ∈ J)) ∈
              admissibleRows ((Nf j).W ((k + 1) - 1)) ((Nf j).b ((k + 1) - 1)) :=
            admT ((k + 1) - 1) (by omega) J j hJadm
          exact fam_of_adm (Nf j) (k + 1) h0 hadm
        refine subOpNorm_le (W (k + 1)) I J ?_ hSnn
        intro x hxnorm hxsupp
        have hmain : (∑ i ∈ I, (Matrix.mulVec (W (k + 1)) x i) ^ 2) ≤
            (⨆ j : Fin m, (Nf j).ssnpLayer (k + 1)) ^ 2 := by
          rw [rowsplit (k + 1) h1 hlL I x]
          have hper : ∀ j : Fin m,
              (∑ i' ∈ (Finset.univ.filter (fun i' : Fin ((Nf j).p ((k + 1) + 1)) =>
                  (dcd ((k + 1) + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I)),
                (Matrix.mulVec ((Nf j).W (k + 1))
                  (fun q' => x ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, q'⟩)) i') ^ 2)
              ≤ (⨆ j' : Fin m, (Nf j').ssnpLayer (k + 1)) ^ 2 *
                (∑ q' ∈ (Finset.univ.filter (fun q' : Fin ((Nf j).p (k + 1)) =>
                  (dcd (k + 1) (by omega) (by omega)).symm ⟨j, q'⟩ ∈ J)),
                (x ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, q'⟩)) ^ 2) := by
            intro j
            let I' : Finset (Fin ((Nf j).p ((k + 1) + 1))) :=
              Finset.univ.filter (fun i' =>
                (dcd ((k + 1) + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I)
            let J' : Finset (Fin ((Nf j).p (k + 1))) :=
              Finset.univ.filter (fun q' =>
                (dcd (k + 1) (by omega) (by omega)).symm ⟨j, q'⟩ ∈ J)
            let yj : Fin ((Nf j).p (k + 1)) → ℝ :=
              fun q' => x ((dcd (k + 1) (by omega) (by omega)).symm ⟨j, q'⟩)
            show (∑ i' ∈ I', (Matrix.mulVec ((Nf j).W (k + 1)) yj i') ^ 2) ≤
              (⨆ j' : Fin m, (Nf j').ssnpLayer (k + 1)) ^ 2 * (∑ q' ∈ J', (yj q') ^ 2)
            have hI' : I' ∈ (Nf j).rowFamAbove (k + 1) :=
              famAbove_of_adm (Nf j) (k + 1) (by omega)
                (admT (k + 1) (by omega) I j hIadm)
            have hJ' : J' ∈ (Nf j).rowFam (k + 1) := hJj j
            have hb := blockbound j (k + 1) h1 hlL I' J' yj
              (fun q' hq => by
                have hq' : ¬((dcd (k + 1) (by omega) (by omega)).symm ⟨j, q'⟩ ∈ J) := by
                  intro hmem
                  exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
                exact hxsupp _ hq')
              hI' hJ'
            have hBnn : (0 : ℝ) ≤ ∑ i' ∈ I', (Matrix.mulVec ((Nf j).W (k + 1)) yj i') ^ 2 :=
              Finset.sum_nonneg (fun i' _ => sq_nonneg _)
            have hTnn : (0 : ℝ) ≤ ∑ q' ∈ J', (yj q') ^ 2 :=
              Finset.sum_nonneg (fun q' _ => sq_nonneg _)
            have hA : (∑ i' ∈ I', (Matrix.mulVec ((Nf j).W (k + 1)) yj i') ^ 2)
                = (Real.sqrt (∑ i' ∈ I', (Matrix.mulVec ((Nf j).W (k + 1)) yj i') ^ 2)) ^ 2 :=
              (Real.sq_sqrt hBnn).symm
            have hC : ((⨆ j' : Fin m, (Nf j').ssnpLayer (k + 1)) *
                  Real.sqrt (∑ q' ∈ J', (yj q') ^ 2)) ^ 2
                = (⨆ j' : Fin m, (Nf j').ssnpLayer (k + 1)) ^ 2 * (∑ q' ∈ J', (yj q') ^ 2) := by
              rw [mul_pow, Real.sq_sqrt hTnn]
            rw [hA, ← hC]
            nlinarith [hb,
              Real.sqrt_nonneg (∑ i' ∈ I', (Matrix.mulVec ((Nf j).W (k + 1)) yj i') ^ 2),
              mul_nonneg hSnn (Real.sqrt_nonneg (∑ q' ∈ J', (yj q') ^ 2))]
          refine le_trans (Finset.sum_le_sum (fun j _ => hper j)) ?_
          rw [← Finset.mul_sum]
          have hcol := colsplit (k + 1) h0 (by omega) J x
          rw [← hcol]
          calc (⨆ j' : Fin m, (Nf j').ssnpLayer (k + 1)) ^ 2 * (∑ q ∈ J, (x q) ^ 2)
              ≤ (⨆ j' : Fin m, (Nf j').ssnpLayer (k + 1)) ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left hxnorm (sq_nonneg _)
            _ = (⨆ j' : Fin m, (Nf j').ssnpLayer (k + 1)) ^ 2 := by ring
        refine le_trans (Real.sqrt_le_sqrt hmain) ?_
        exact le_of_eq (Real.sqrt_sq hSnn)
      have sharp0 : ∀ (hL : 1 ≤ L), N.ssnpLayer 0 ≤
          Real.sqrt (∑ j : Fin m, max 1 |a j|) * (⨆ j : Fin m, (Nf j).ssnpLayer 0) := by
        intro hL
        have hSnn : 0 ≤ ⨆ j : Fin m, (Nf j).ssnpLayer 0 := by
          have h := ssnp_le_iSup 0 ⟨0, hm⟩
          have h2 := ssnp_nonneg (Nf ⟨0, hm⟩) 0
          linarith
        have hcnn : 0 ≤ ∑ j : Fin m, max 1 |a j| :=
          Finset.sum_nonneg (fun j _ => le_trans zero_le_one (le_max_left _ _))
        refine Real.sSup_le ?_ (mul_nonneg (Real.sqrt_nonneg _) hSnn)
        rintro c ⟨I, hI, J, hJ, rfl⟩
        have hIadm : I ∈ admissibleRows (W 0) (b 0) := by
          have hh : ¬((L : ℕ) = 0) := by omega
          simpa [rowFamAbove, hh] using hI
        have hJuniv : J = Finset.univ := by
          have hg : N.rowFam 0 = {Finset.univ} := by
            simp [rowFam]
          rw [hg] at hJ
          simpa using hJ
        subst hJuniv
        refine subOpNorm_le (W 0) I Finset.univ ?_ (mul_nonneg (Real.sqrt_nonneg _) hSnn)
        intro x hxnorm _
        have hSsq : ∀ j : Fin m,
            (∑ i' ∈ (Finset.univ.filter (fun i' : Fin ((Nf j).p (0 + 1)) =>
                (dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I)),
              (Matrix.mulVec ((Nf j).W 0)
                (fun q' => x (Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) q'))) i') ^ 2)
            ≤ (⨆ j' : Fin m, (Nf j').ssnpLayer 0) ^ 2 := by
          intro j
          let I' : Finset (Fin ((Nf j).p (0 + 1))) :=
            Finset.univ.filter (fun i' => (dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I)
          let yj : Fin ((Nf j).p 0) → ℝ :=
            fun q' => x (Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) q'))
          show (∑ i' ∈ I', (Matrix.mulVec ((Nf j).W 0) yj i') ^ 2) ≤
            (⨆ j' : Fin m, (Nf j').ssnpLayer 0) ^ 2
          have hI' : I' ∈ (Nf j).rowFamAbove 0 :=
            famAbove_of_adm (Nf j) 0 (by omega) (admT 0 (by omega) I j hIadm)
          have hJu : (Finset.univ : Finset (Fin ((Nf j).p 0))) ∈ (Nf j).rowFam 0 := by
            simp [rowFam]
          have hb := homog ((Nf j).W 0) I' Finset.univ yj
            (fun q hq => absurd (Finset.mem_univ q) hq)
          have hle : subOpNorm ((Nf j).W 0) I' Finset.univ ≤
              ⨆ j' : Fin m, (Nf j').ssnpLayer 0 :=
            le_trans (ssnp_mem_le (Nf j) 0 hI' hJu) (ssnp_le_iSup 0 j)
          have hb2 : Real.sqrt (∑ i' ∈ I', (Matrix.mulVec ((Nf j).W 0) yj i') ^ 2) ≤
              (⨆ j' : Fin m, (Nf j').ssnpLayer 0) *
                Real.sqrt (∑ q' ∈ (Finset.univ : Finset (Fin ((Nf j).p 0))), (yj q') ^ 2) :=
            le_trans hb (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
          have hnorm : (∑ q' ∈ (Finset.univ : Finset (Fin ((Nf j).p 0))), (yj q') ^ 2)
              = ∑ q : Fin (P 0), (x q) ^ 2 := by
            show (∑ q' : Fin ((Nf j).p 0),
                (x (Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) q'))) ^ 2)
              = ∑ q : Fin (P 0), (x q) ^ 2
            rw [reindex_two (fun q : Fin (P 0) => (x q) ^ 2) j]
          have hT : (∑ q' ∈ (Finset.univ : Finset (Fin ((Nf j).p 0))), (yj q') ^ 2) ≤ 1 := by
            rw [hnorm]
            exact hxnorm
          have hT1 : Real.sqrt (∑ q' ∈ (Finset.univ : Finset (Fin ((Nf j).p 0))),
              (yj q') ^ 2) ≤ 1 := by
            refine le_trans (Real.sqrt_le_sqrt hT) ?_
            rw [Real.sqrt_one]
          have hstep : Real.sqrt (∑ i' ∈ I', (Matrix.mulVec ((Nf j).W 0) yj i') ^ 2)
              ≤ ⨆ j' : Fin m, (Nf j').ssnpLayer 0 := by
            refine le_trans hb2 ?_
            calc (⨆ j' : Fin m, (Nf j').ssnpLayer 0) *
                  Real.sqrt (∑ q' ∈ (Finset.univ : Finset (Fin ((Nf j).p 0))), (yj q') ^ 2)
                ≤ (⨆ j' : Fin m, (Nf j').ssnpLayer 0) * 1 :=
                  mul_le_mul_of_nonneg_left hT1 hSnn
              _ = ⨆ j' : Fin m, (Nf j').ssnpLayer 0 := by ring
          have hBnn : (0 : ℝ) ≤ ∑ i' ∈ I', (Matrix.mulVec ((Nf j).W 0) yj i') ^ 2 :=
            Finset.sum_nonneg (fun i' _ => sq_nonneg _)
          rw [show (∑ i' ∈ I', (Matrix.mulVec ((Nf j).W 0) yj i') ^ 2)
              = (Real.sqrt (∑ i' ∈ I', (Matrix.mulVec ((Nf j).W 0) yj i') ^ 2)) ^ 2 from
            (Real.sq_sqrt hBnn).symm]
          nlinarith [hstep,
            Real.sqrt_nonneg (∑ i' ∈ I', (Matrix.mulVec ((Nf j).W 0) yj i') ^ 2), hSnn]
        rw [rowsplit0 hL I x]
        have hsum_le : (∑ j : Fin m, ∑ i' ∈ (Finset.univ.filter (fun i' : Fin ((Nf j).p (0 + 1)) =>
              (dcd (0 + 1) (by omega) (by omega)).symm ⟨j, i'⟩ ∈ I)),
            (dj j * Matrix.mulVec ((Nf j).W 0)
              (fun q' => x (Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) q'))) i') ^ 2)
            ≤ (∑ j : Fin m, max 1 |a j|) * (⨆ j' : Fin m, (Nf j').ssnpLayer 0) ^ 2 := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro j _
          simp_rw [mul_pow]
          rw [← Finset.mul_sum]
          exact le_trans (mul_le_mul_of_nonneg_left (hSsq j) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (hdj_le j) (sq_nonneg _))
        refine le_trans (Real.sqrt_le_sqrt hsum_le) ?_
        exact le_of_eq (by rw [Real.sqrt_mul hcnn,Real.sqrt_sq hSnn])
  
      have sum_row_one : ∀ (F : Fin (P (L + 1)) → ℝ) (k : Fin (P (L + 1))),
          (∑ i : Fin (P (L + 1)), F i) = F k := by
        intro F k
        have huniv : (Finset.univ : Finset (Fin (P (L + 1)))) = {k} := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_singleton]
          constructor
          · intro _
            apply Fin.ext
            have hi : (i : ℕ) < P (L + 1) := i.isLt
            have hk : (k : ℕ) < P (L + 1) := k.isLt
            omega
          · intro _; trivial
        rw [huniv]
        simp
      have sum_row_sq : ∀ (F : Fin (P (L + 1)) → ℝ) (k : Fin (P (L + 1))),
          (∑ i : Fin (P (L + 1)), (F i) ^ 2) = (F k) ^ 2 := by
        intro F k
        rw [sum_row_one (fun i => (F i) ^ 2) k]
      have sum_fin_one_gen : ∀ {n : ℕ} (h : n = 1) (F : Fin n → ℝ) (k : Fin n),
          (∑ i : Fin n, F i) = F k := by
        intro n h F k
        subst h
        have huniv : (Finset.univ : Finset (Fin 1)) = {k} := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_singleton]
          constructor
          · intro _
            apply Fin.ext
            have hi : (i : ℕ) < 1 := i.isLt
            have hk : (k : ℕ) < 1 := k.isLt
            omega
          · intro _; trivial
        rw [huniv]
        simp
      have readblock : ∀ (j : Fin m) (J' : Finset (Fin ((Nf j).p L)))
          (y : Fin ((Nf j).p L) → ℝ), (∀ q, q ∉ J' → y q = 0) →
          J' ∈ (Nf j).rowFam L →
          Real.sqrt (∑ i' ∈ (Finset.univ : Finset (Fin ((Nf j).p (L + 1)))),
              (Matrix.mulVec ((Nf j).W L) y i') ^ 2) ≤
            (⨆ j' : Fin m, (Nf j').ssnpLayer L) *
              Real.sqrt (∑ q' ∈ J', (y q') ^ 2) := by
        intro j J' y hy hJ'
        have hU : (Finset.univ : Finset (Fin ((Nf j).p (L + 1)))) ∈ (Nf j).rowFamAbove L := by
          simp [rowFamAbove,L]
        have hle : subOpNorm ((Nf j).W L) Finset.univ J' ≤
            ⨆ j' : Fin m, (Nf j').ssnpLayer L :=
          le_trans (ssnp_mem_le (Nf j) L hU hJ') (ssnp_le_iSup L j)
        exact le_trans (homog ((Nf j).W L) Finset.univ J' y hy)
          (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
  
  
  
      have sharpL : ∀ (hL : 1 ≤ L), N.ssnpLayer L ≤
          Real.sqrt c * (⨆ j : Fin m, (Nf j).ssnpLayer L) := by
        intro hL
        have hL0 : L ≠ 0 := by omega
        have hS : 0 ≤ ⨆ j : Fin m, (Nf j).ssnpLayer L :=
          le_trans (ssnp_nonneg (Nf ⟨0,hm⟩) L) (ssnp_le_iSup L ⟨0,hm⟩)
        apply Real.sSup_le _ (mul_nonneg (Real.sqrt_nonneg _) hS)
        rintro val ⟨I,hI,J,hJ,rfl⟩
        have hIuniv : I=Finset.univ := by simpa [rowFamAbove] using hI
        subst hIuniv
        have hJadm : J ∈ admissibleRows (W (L-1)) (b (L-1)) := by
          simp only [rowFam] at hJ
          rw [dif_neg hL0] at hJ
          exact (mem_eqrec P L (Nat.sub_add_cancel (Nat.pos_of_ne_zero hL0))
            (admissibleRows (W (L-1)) (b (L-1))) J).mp hJ
        let out : Fin (P (L+1)) := ⟨0,hPpos (L+1) le_rfl⟩
        let JJ : (j:Fin m) → Finset (Fin ((Nf j).p L)) := fun j =>
          Finset.univ.filter (fun q => (dcd L (by omega) (by omega)).symm ⟨j,q⟩ ∈ J)
        have hJJ : ∀ j, JJ j ∈ (Nf j).rowFam L := by
          intro j
          apply fam_of_adm (Nf j) L hL0
          exact admT (L-1) (by omega) J j hJadm
        apply subOpNorm_le (W L) Finset.univ J _ (mul_nonneg (Real.sqrt_nonneg _) hS)
        intro x hx hsupp
        let yy : (j:Fin m) → Fin ((Nf j).p L) → ℝ := fun j q =>
          x ((dcd L (by omega) (by omega)).symm ⟨j,q⟩)
        let rr : Fin m → ℝ := fun j => Real.sqrt (∑ q ∈ JJ j, (yy j q)^2)
        let vv : Fin m → ℝ := fun j => Matrix.mulVec ((Nf j).W L) (yy j)
          ⟨0,hposrow L le_rfl j⟩
        have hvv : ∀ j, |vv j| ≤ (⨆ j : Fin m, (Nf j).ssnpLayer L) * rr j := by
          intro j
          have hb := readblock j (JJ j) (yy j) (by
            intro q hq
            apply hsupp
            intro hh
            exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)) (hJJ j)
          rw [sum_fin_one_gen ((Nf j).hp_last) _ ⟨0,hposrow L le_rfl j⟩,Real.sqrt_sq_eq_abs] at hb
          exact hb
        have hr : ∑ j, (rr j)^2 ≤ 1 := by
          simp only [rr,Real.sq_sqrt (Finset.sum_nonneg (fun q _ => sq_nonneg _))]
          exact le_trans (le_of_eq (colsplit L hL0 (by omega) J x).symm) hx
        have ha : ∑ j:Fin m, |a j / dj j|^2 ≤ c := by
          simp only [sq_abs]
          exact Finset.sum_le_sum (fun j _ => hread_le j)
        have hread : Matrix.mulVec (W L) x out = ∑ j:Fin m, (a j / dj j) * vv j := by
          change (∑ q:Fin (P L), W L out q * x q)=_
          rw [sum_equiv (dcd L hL0 (by omega)).symm, sum_sigma_split]
          apply Finset.sum_congr rfl
          intro j _
          dsimp only [vv,yy]
          simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          have hentry : W L out ((dcd L hL0 (by omega)).symm ⟨j,q⟩) =
              (a j / dj j) * (Nf j).W L ⟨0,hposrow L le_rfl j⟩ q := by
            dsimp only [W]
            rw [dif_pos rfl]
            simp only [Matrix.of_apply,dif_neg hL0]
            rw [dcd_apply_symm L hL0 (by omega) hL0 (by omega) ⟨j,q⟩]
          rw [hentry]
          ring
        have habs : |Matrix.mulVec (W L) x out| ≤ Real.sqrt c * (⨆ j:Fin m,(Nf j).ssnpLayer L) := by
          rw [hread]
          calc
            _ ≤ ∑ j:Fin m, |(a j / dj j) * vv j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j:Fin m, |a j / dj j| * |vv j| := by simp only [abs_mul]
            _ ≤ ∑ j:Fin m, |a j / dj j| * ((⨆ j:Fin m,(Nf j).ssnpLayer L) * rr j) :=
              Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hvv j) (abs_nonneg _))
            _ = (⨆ j:Fin m,(Nf j).ssnpLayer L) * ∑ j:Fin m, |a j / dj j| * rr j := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
            _ ≤ (⨆ j:Fin m,(Nf j).ssnpLayer L) *
                (Real.sqrt (∑ j:Fin m, |a j/dj j|^2) * Real.sqrt (∑ j:Fin m,(rr j)^2)) :=
              mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hS
            _ ≤ (⨆ j:Fin m,(Nf j).ssnpLayer L) * (Real.sqrt c * 1) := by
              apply mul_le_mul_of_nonneg_left _ hS
              exact mul_le_mul (Real.sqrt_le_sqrt ha) (by simpa using Real.sqrt_le_sqrt hr)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = _ := by ring
        rw [sum_row_sq _ out,Real.sqrt_sq_eq_abs]
        exact habs
      by_cases hL0 : L=0
      · have hf : False := by dsimp [L] at hL0; omega
        exact hf.elim
      by_cases hl0 : l=0
      · subst hl0
        simpa [qf,hL0,c] using sharp0 (by omega)
      by_cases hll : l=L
      · subst hll
        simpa [qf,hL0,c] using sharpL (by omega)
      have hlt : l<L := by have hh:=Finset.mem_range.mp hl; omega
      simpa [qf,hL0,hl0,hll] using sharpM l (by omega) hlt
    have hc1 : (1:ℝ) ≤ c := by
      have hh : (m:ℝ) ≤ c := by
        have hh := Finset.sum_le_sum (s:=Finset.univ) (f:=fun _:Fin m => (1:ℝ)) (g:=fun j=>max 1 |a j|) (fun j _=>le_max_left _ _)
        simpa [c] using hh
      exact le_trans (by exact_mod_cast hm) hh
    exact parallel_profile_product L c hc1 N.ssnpLayer (fun l => ⨆j:Fin m,(Nf j).ssnpLayer l)
      (fun l => ssnp_nonneg N l)
      (fun l => le_trans (ssnp_nonneg (Nf ⟨0,hm⟩) l) (ssnp_le_iSup l ⟨0,hm⟩)) hsharp
  /- @proof-region region.target-node.session.35d5ca0e7ab48d06 end -/

end

end Statlib.Imported

