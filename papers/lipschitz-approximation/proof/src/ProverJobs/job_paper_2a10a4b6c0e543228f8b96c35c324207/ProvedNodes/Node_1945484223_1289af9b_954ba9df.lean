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
set_option maxHeartbeats 200000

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
theorem statopia_math_node_1945484223_1289af9b : ∀ (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (N : Fin m → LNN.FNNRep d 0) (a : Fin m → ℝ),
    ∃ M : LNN.FNNRep d 0,
      (∀ x ∈ LNN.cube d, M.toFun x = ∑ j : Fin m, a j * (N j).toFun x) ∧
      M.width ≤ (∑ j : Fin m, (N j).width) + m ∧
      (∀ l ∈ Finset.range 1,
        M.ssnpLayer l ≤
          (∑ j : Fin m, max 1 |a j|) * (⨆ j : Fin m, (N j).ssnpLayer l)) ∧
      M.rho ≤
        (∑ j : Fin m, max 1 |a j|) *
          ∏ l ∈ Finset.range 1, (⨆ j : Fin m, (N j).ssnpLayer l) := by
  /- @proof-region region.target-node.session.9bbdd2a6bd1a8f8e begin -/
  classical
  intro d m hd hm Nf a
  let L := 0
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
    have hL0 : L=0 := rfl
    have e0j : ∀ j : Fin m, Fin ((Nf j).p 0) ≃ Fin (P 0) := fun j =>
      { toFun := fun i => Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) i)
        invFun := fun q => Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q)
        left_inv := fun i => rfl
        right_inv := fun q => rfl }
    have hb : N.b 0 ⟨0, hPpos 1 le_rfl⟩ =
        ∑ j : Fin m, a j * ((Nf j).b 0 ⟨0, hposrow 0 (by omega) j⟩) := by
      simp [N, b, L]
    have hWq : ∀ q : Fin (P 0), (N.W 0) ⟨0, hPpos 1 le_rfl⟩ q =
        ∑ j : Fin m, a j * ((Nf j).W 0 ⟨0, hposrow 0 (by omega) j⟩
          (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q))) := by
      intro q
      simp [N, W, L]
    have hLHS : N.toFun x =
        (∑ q : Fin (P 0), (N.W 0) ⟨0, hPpos 1 le_rfl⟩ q * (x (Fin.cast hP0 q))) +
          N.b 0 ⟨0, hPpos 1 le_rfl⟩ := rfl
    have hrhs : ∀ j : Fin m, (Nf j).toFun x =
        (∑ i : Fin ((Nf j).p 0), (Nf j).W 0 ⟨0, hposrow 0 (by omega) j⟩ i *
          (x (Fin.cast ((Nf j).hp_zero) i))) +
          (Nf j).b 0 ⟨0, hposrow 0 (by omega) j⟩ := fun j => rfl
    have sum_cast : ∀ {n m : ℕ} (h : n = m) (g : Fin m → ℝ),
        (∑ i : Fin n, g (Fin.cast h i)) = ∑ i : Fin m, g i := by
      intro n m h g
      subst h
      rfl
    have hone : (∑ q : Fin (P 0), (N.W 0) ⟨0, hPpos 1 le_rfl⟩ q * (x (Fin.cast hP0 q))) =
        ∑ j : Fin m, a j * (∑ i : Fin ((Nf j).p 0),
          (Nf j).W 0 ⟨0, hposrow 0 (by omega) j⟩ i * (x (Fin.cast ((Nf j).hp_zero) i))) := by
      rw [show (∑ q : Fin (P 0), (N.W 0) ⟨0, hPpos 1 le_rfl⟩ q * (x (Fin.cast hP0 q)))
          = ∑ q : Fin (P 0), ∑ j : Fin m, a j * (((Nf j).W 0 ⟨0, hposrow 0 (by omega) j⟩
              (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q))) * (x (Fin.cast hP0 q))) from by
            refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [hWq q, Finset.sum_mul]
            exact Finset.sum_congr rfl (fun j _ => by ring)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.mul_sum]
      congr 1
      rw [← sum_cast ((Nf j).hp_zero.trans hP0.symm) (fun q : Fin (P 0) =>
        ((Nf j).W 0 ⟨0, hposrow 0 (by omega) j⟩
          (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q))) * (x (Fin.cast hP0 q)))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rfl
    have hsum : (∑ j : Fin m, a j * (Nf j).toFun x) =
        (∑ j : Fin m, a j * (∑ i : Fin ((Nf j).p 0),
          (Nf j).W 0 ⟨0, hposrow 0 (by omega) j⟩ i * (x (Fin.cast ((Nf j).hp_zero) i)))) +
        (∑ j : Fin m, a j * ((Nf j).b 0 ⟨0, hposrow 0 (by omega) j⟩)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hrhs j, mul_add]
    rw [hLHS, hb, hsum, hone]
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
  · let c : ℝ := ∑ j:Fin m,max 1 |a j|
    have hc1 : 1≤c := by
      have hh := Finset.sum_le_sum (s:=Finset.univ) (f:=fun _:Fin m=>(1:ℝ)) (g:=fun j=>max 1 |a j|) (fun j _=>le_max_left _ _)
      have hmn : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      dsimp [c]
      simpa using le_trans hmn (by simpa using hh)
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
    have hss : N.ssnpLayer 0 ≤ c*(⨆j:Fin m,(Nf j).ssnpLayer 0) := by
      have hS : 0 ≤ ⨆ j:Fin m,(Nf j).ssnpLayer 0 :=
        le_trans (ssnp_nonneg (Nf ⟨0,hm⟩) 0) (ssnp_le_iSup 0 ⟨0,hm⟩)
      have hc : 0 ≤ c := le_trans zero_le_one hc1
      apply Real.sSup_le _ (mul_nonneg hc hS)
      rintro val ⟨I,hI,J,hJ,rfl⟩
      have hIu : I=Finset.univ := by simpa [rowFamAbove,L] using hI
      have hJu : J=Finset.univ := by simpa [rowFam] using hJ
      subst hIu
      subst hJu
      apply subOpNorm_le (W 0) Finset.univ Finset.univ _ (mul_nonneg hc hS)
      intro x hx _
      let out : Fin (P (0+1)) := ⟨0,hPpos 1 le_rfl⟩
      let yy : (j:Fin m) → Fin ((Nf j).p 0) → ℝ := fun j q =>
        x (Fin.cast hP0.symm (Fin.cast ((Nf j).hp_zero) q))
      let vv : Fin m → ℝ := fun j => Matrix.mulVec ((Nf j).W 0) (yy j)
        ⟨0,hposrow 0 le_rfl j⟩
      have hvv : ∀ j, |vv j| ≤ ⨆ j:Fin m,(Nf j).ssnpLayer 0 := by
        intro j
        have hI' : (Finset.univ:Finset (Fin ((Nf j).p (0+1)))) ∈ (Nf j).rowFamAbove 0 := by simp [rowFamAbove,L]
        have hJ' : (Finset.univ:Finset (Fin ((Nf j).p 0))) ∈ (Nf j).rowFam 0 := by simp [rowFam]
        have hh := homog ((Nf j).W 0) Finset.univ Finset.univ (yy j)
          (fun q hq => absurd (Finset.mem_univ _) hq)
        rw [sum_fin_one_gen ((Nf j).hp_last) _ ⟨0,hposrow 0 le_rfl j⟩,Real.sqrt_sq_eq_abs] at hh
        have he : ∑ q:Fin ((Nf j).p 0),(yy j q)^2 = ∑ q:Fin (P 0),(x q)^2 := by
          exact (reindex_two (fun q=> (x q)^2) j).symm
        have hunit : Real.sqrt (∑ q:Fin ((Nf j).p 0),(yy j q)^2) ≤ 1 := by
          rw [he]
          simpa using Real.sqrt_le_sqrt hx
        exact le_trans hh (le_trans
          (mul_le_mul_of_nonneg_right (le_trans (ssnp_mem_le (Nf j) 0 hI' hJ') (ssnp_le_iSup 0 j)) (Real.sqrt_nonneg _))
          (by simpa using mul_le_mul_of_nonneg_left hunit hS))
      have hread : Matrix.mulVec (W 0) x out = ∑ j:Fin m,a j * vv j := by
        change (∑ q:Fin (P 0), W 0 out q * x q)=_
        have hentry : ∀q, W 0 out q = ∑ j:Fin m,a j * (Nf j).W 0
            ⟨0,hposrow 0 le_rfl j⟩ (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q)) := by
          intro q
          simp [W,out,L]
        simp_rw [hentry,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [vv,yy]
        change (∑q:Fin (P 0), a j*(Nf j).W 0 _ (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q))*x q)=_
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        congr 1
        change (∑q:Fin (P 0),(Nf j).W 0 _ (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q))*x q)=_
        rw [reindex_two (fun q:Fin (P 0)=> (Nf j).W 0 _ (Fin.cast ((Nf j).hp_zero).symm (Fin.cast hP0 q))*x q) j]
        rfl
      rw [sum_row_sq _ out,Real.sqrt_sq_eq_abs,hread]
      calc
        _ ≤ ∑j:Fin m, |a j * vv j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑j:Fin m,max 1 |a j| * (⨆j:Fin m,(Nf j).ssnpLayer 0) := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul (le_max_right _ _) (hvv j) (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
        _ = c*(⨆j:Fin m,(Nf j).ssnpLayer 0) := by rw [Finset.sum_mul]
    constructor
    · intro l hl
      have hzero : l=0 := by simpa using Finset.mem_range.mp hl
      subst hzero
      exact hss
    · simpa [LNN.FNNRep.rho,L] using hss
  /- @proof-region region.target-node.session.9bbdd2a6bd1a8f8e end -/

end

end Statlib.Imported

