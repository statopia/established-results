import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1717964727_026fd8d7_83600763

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
theorem statopia_math_node_552894280_30580f58 : ∀ (d L1 L2 : ℕ) (hd : 1 ≤ d)
    (N1 : LNN.FNNRep d L1) (N2 : LNN.FNNRep 1 L2),
    ∃ N : LNN.FNNRep d (L1 + L2 + 1),
      (∀ x ∈ LNN.cube d, N.toFun x = N2.toFun (fun _ : Fin 1 => N1.toFun x)) ∧
        N.width ≤ max N1.width N2.width ∧
          N.rho ≤ N2.rho * N1.rho := by
  /- @proof-region region.target-node.session.87427bab6b860c9a begin -/
  intro d L1 L2 hd N1 N2
  classical
  have habsmax : ∀ y : ℝ, |max y 0| ≤ |y| := by
    intro y
    rcases le_total y 0 with h | h
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg y
    · rw [max_eq_left h]
  let B : ∀ k : ℕ, Fin (N1.p k) → ℝ := fun k =>
    Nat.rec (motive := fun k => Fin (N1.p k) → ℝ) (fun _ => 1)
      (fun k ih i => (∑ j, |N1.W k i j| * ih j) + |N1.b k i|) k
  have hstep : ∀ (k : ℕ) (v : Fin (N1.p k) → ℝ), (∀ j, |v j| ≤ B k j) →
      ∀ i : Fin (N1.p (k + 1)), |(Matrix.mulVec (N1.W k) v) i + N1.b k i| ≤ B (k + 1) i := by
    intro k v hv i
    have h1 : |(Matrix.mulVec (N1.W k) v) i| ≤ ∑ j, |N1.W k i j| * B k j := by
      refine le_trans (Finset.abs_sum_le_sum_abs (fun j => N1.W k i j * v j) Finset.univ) ?_
      refine Finset.sum_le_sum ?_
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    show |(Matrix.mulVec (N1.W k) v) i + N1.b k i|
      ≤ (∑ j, |N1.W k i j| * B k j) + |N1.b k i|
    have h2 : |(Matrix.mulVec (N1.W k) v) i + N1.b k i|
        ≤ |(Matrix.mulVec (N1.W k) v) i| + |N1.b k i| := abs_add_le _ _
    linarith
  have hBmain : ∀ k : ℕ, ∀ x : Fin d → ℝ, (∀ j, |x j| ≤ 1) →
      ∀ i : Fin (N1.p k), |N1.evalAux k (fun j => x (Fin.cast N1.hp_zero j)) i| ≤ B k i := by
    intro k
    induction k with
    | zero =>
        intro x hx i
        exact hx (Fin.cast N1.hp_zero i)
    | succ k ih =>
        intro x hx i
        have h1 : |max ((Matrix.mulVec (N1.W k)
            (N1.evalAux k (fun j => x (Fin.cast N1.hp_zero j)))) i + N1.b k i) 0| ≤ B (k + 1) i :=
          le_trans (habsmax _) (hstep k _ (fun j => ih x hx j) i)
        exact h1
  have hBnonneg : ∀ (k : ℕ) (i : Fin (N1.p k)), 0 ≤ B k i := by
    intro k
    induction k with
    | zero => intro i; exact zero_le_one
    | succ k ih =>
        intro i
        exact add_nonneg (Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (ih j)))
          (abs_nonneg _)
  let i0 : Fin (N1.p (L1 + 1)) :=
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (N1.hp_pos (L1 + 1) le_rfl)⟩
  have hcube_abs : ∀ x ∈ cube d, ∀ j, |x j| ≤ 1 := by
    intro x hx j
    have hx1 : x j ∈ Set.Icc (0 : ℝ) 1 := by
      have h := hx
      simp only [cube] at h
      exact h j (Set.mem_univ j)
    obtain ⟨h0, h1⟩ := hx1
    rw [abs_of_nonneg h0]; exact h1
  obtain ⟨C, hC0, hCb⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ cube d, -(N1.toFun x) ≤ C := by
    refine ⟨B (L1 + 1) i0, hBnonneg (L1 + 1) i0, ?_⟩
    intro x hx
    have habs : |N1.toFun x| ≤ B (L1 + 1) i0 := by
      have h1 := hstep L1 (N1.evalAux L1 (fun j => x (Fin.cast N1.hp_zero j)))
        (fun j => hBmain L1 x (hcube_abs x hx) j) i0
      calc |N1.toFun x|
          = |(Matrix.mulVec (N1.W L1)
              (N1.evalAux L1 (fun j => x (Fin.cast N1.hp_zero j))) i0 + N1.b L1 i0)| := rfl
        _ ≤ B (L1 + 1) i0 := h1
    have h2 := (abs_le.mp habs).1
    linarith
  set pN : ℕ → ℕ := fun l => if l ≤ L1 + 1 then N1.p l else N2.p (l - L1 - 1) with hpN
  have hA : ∀ l : ℕ, l ≤ L1 + 1 → pN l = N1.p l := by
    intro l hl
    rw [hpN]; simp [hl]
  have hB : ∀ l : ℕ, L1 + 1 < l → pN l = N2.p (l - L1 - 1) := by
    intro l hl
    rw [hpN]; simp [Nat.not_le.mpr hl]
  have hP0 : pN 0 = d := by
    rw [hA 0 (Nat.zero_le _), N1.hp_zero]
  have hPL : pN (L1 + L2 + 2) = 1 := by
    rw [hB (L1 + L2 + 2) (by omega),
      show L1 + L2 + 2 - L1 - 1 = L2 + 1 by omega, N2.hp_last]
  have hPpos : ∀ l : ℕ, l ≤ (L1 + L2 + 1) + 1 → 1 ≤ pN l := by
    intro l hl
    by_cases h : l ≤ L1 + 1
    · rw [hA l h]; exact N1.hp_pos l (by omega)
    · rw [hB l (by omega)]; exact N2.hp_pos (l - L1 - 1) (by omega)
  let WN : ∀ l : ℕ, Matrix (Fin (pN (l + 1))) (Fin (pN l)) ℝ := fun l =>
    if hl : l ≤ L1 then
      fun (i : Fin (pN (l + 1))) (j : Fin (pN l)) =>
        N1.W l (Fin.cast (by rw [hA (l + 1) (by omega)]) i)
          (Fin.cast (by rw [hA l (by omega)]) j)
    else if hl2 : l = L1 + 1 then
      fun (i : Fin (pN (l + 1))) (j : Fin (pN l)) =>
        N2.W 0 (Fin.cast (by rw [hl2, hB (L1 + 1 + 1) (by omega)]; congr 1; omega) i)
          (Fin.cast (by rw [hl2, hA (L1 + 1) (by omega), N1.hp_last, N2.hp_zero]) j)
    else
      fun (i : Fin (pN (l + 1))) (j : Fin (pN l)) =>
        N2.W (l - L1 - 1) (Fin.cast (by rw [hB (l + 1) (by omega)]; congr 1; omega) i)
          (Fin.cast (by rw [hB l (by omega)]) j)
  let bN : ∀ l : ℕ, Fin (pN (l + 1)) → ℝ := fun l =>
    if hl : l ≤ L1 then
      fun i => N1.b l (Fin.cast (by rw [hA (l + 1) (by omega)]) i) + (if l = L1 then C else 0)
    else if hl2 : l = L1 + 1 then
      fun i =>
        N2.b 0 (Fin.cast (by rw [hl2, hB (L1 + 1 + 1) (by omega)]; congr 1; omega) i) -
          C * N2.W 0 (Fin.cast (by rw [hl2, hB (L1 + 1 + 1) (by omega)]; congr 1; omega) i)
            ⟨0, by have := N2.hp_pos 0 (by omega); omega⟩
    else
      fun i => N2.b (l - L1 - 1) (Fin.cast (by rw [hB (l + 1) (by omega)]; congr 1; omega) i)
  let N : FNNRep d (L1 + L2 + 1) := ⟨pN, hPpos, hP0, hPL, WN, bN⟩
  refine ⟨N, ?_, ?_, ?_⟩
  · intro x hx
    set x' : Fin (pN 0) → ℝ := fun j => x (Fin.cast hP0 j) with hx'def
    set x1 : Fin (N1.p 0) → ℝ := fun j => x (Fin.cast N1.hp_zero j) with hx1def
    have hmv : ∀ (m m' p p' : ℕ) (em : m' = m) (ep : p' = p)
        (W : Matrix (Fin m) (Fin p) ℝ) (v : Fin p → ℝ) (v' : Fin p' → ℝ),
        (∀ j, v' j = v (Fin.cast ep j)) → ∀ i : Fin m',
        Matrix.mulVec (fun (a : Fin m') (b : Fin p') => W (Fin.cast em a) (Fin.cast ep b)) v' i
          = Matrix.mulVec W v (Fin.cast em i) := by
      intro m m' p p' em ep W v v' hv i
      subst em
      subst ep
      have hv' : v' = v := funext hv
      subst hv'
      rfl
    have hseg1 : ∀ (k : ℕ) (hk : k ≤ L1) (i : Fin (pN k)),
        N.evalAux k x' i =
          N1.evalAux k x1 (Fin.cast (hA k (Nat.le_trans hk (Nat.le_add_right L1 1))) i) := by
      intro k
      induction k with
      | zero =>
          intro hk i
          show x' i = x1 (Fin.cast (hA 0 (Nat.le_trans hk (Nat.le_add_right L1 1))) i)
          rw [hx'def, hx1def]
          congr 1
      | succ k ih =>
          intro hk i
          have hkL : k ≤ L1 := Nat.le_of_succ_le hk
          have eW : WN k = fun (a : Fin (pN (k + 1))) (b : Fin (pN k)) =>
              N1.W k (Fin.cast (hA (k + 1) (Nat.le_trans hk (Nat.le_add_right L1 1))) a)
                (Fin.cast (hA k (Nat.le_trans hkL (Nat.le_add_right L1 1))) b) := by
            simp only [WN, dif_pos hkL]
          have eb : ∀ (a : Fin (pN (k + 1))), bN k a =
              N1.b k (Fin.cast (hA (k + 1) (Nat.le_trans hk (Nat.le_add_right L1 1))) a) := by
            intro a
            simp only [bN, dif_pos hkL]
            rw [if_neg (show ¬ (k = L1) by omega)]
            simp
          rw [show N.evalAux (k + 1) x' i =
              max ((Matrix.mulVec (WN k) (N.evalAux k x')) i + bN k i) 0 from rfl,
            show N1.evalAux (k + 1) x1
                (Fin.cast (hA (k + 1) (Nat.le_trans hk (Nat.le_add_right L1 1))) i) =
              max ((Matrix.mulVec (N1.W k) (N1.evalAux k x1))
                  (Fin.cast (hA (k + 1) (Nat.le_trans hk (Nat.le_add_right L1 1))) i) +
                N1.b k (Fin.cast (hA (k + 1) (Nat.le_trans hk (Nat.le_add_right L1 1))) i)) 0
              from rfl,
            eW, eb]
          rw [hmv (N1.p (k + 1)) (pN (k + 1)) (N1.p k) (pN k)
            (hA (k + 1) (Nat.le_trans hk (Nat.le_add_right L1 1)))
            (hA k (Nat.le_trans hkL (Nat.le_add_right L1 1)))
            (N1.W k) (N1.evalAux k x1) (N.evalAux k x') (fun j => ih hkL j) i]
    have hk0 : ∀ (k : Fin (N1.p (L1 + 1))), k = i0 := by
      intro k
      have ha := k.isLt
      have hb := i0.isLt
      have h1 := N1.hp_last
      apply Fin.ext
      omega
    have hfun : ∀ (k : Fin (N1.p (L1 + 1))),
        (Matrix.mulVec (N1.W L1) (N1.evalAux L1 x1)) k + N1.b L1 k = N1.toFun x := by
      intro k
      rw [hk0 k]
      rfl
    have hz : ∀ (i : Fin (pN (L1 + 1))), N.evalAux (L1 + 1) x' i = N1.toFun x + C := by
      intro i
      have hW : WN L1 = fun (a : Fin (pN (L1 + 1))) (b : Fin (pN L1)) =>
          N1.W L1 (Fin.cast (hA (L1 + 1) (Nat.le_refl (L1 + 1))) a)
            (Fin.cast (hA L1 (Nat.le_add_right L1 1)) b) := by
        simp only [WN, dif_pos (Nat.le_refl L1)]
      have hb : bN L1 i = N1.b L1 (Fin.cast (hA (L1 + 1) (Nat.le_refl (L1 + 1))) i) + C := by
        simp only [bN, dif_pos (Nat.le_refl L1)]
        simp
      rw [show N.evalAux (L1 + 1) x' i =
          max ((Matrix.mulVec (WN L1) (N.evalAux L1 x')) i + bN L1 i) 0 from rfl, hW, hb]
      rw [hmv (N1.p (L1 + 1)) (pN (L1 + 1)) (N1.p L1) (pN L1)
        (hA (L1 + 1) (Nat.le_refl (L1 + 1)))
        (hA L1 (Nat.le_add_right L1 1))
        (N1.W L1) (N1.evalAux L1 x1) (N.evalAux L1 x')
        (fun j => hseg1 L1 (Nat.le_refl L1) j) i]
      rw [← add_assoc, hfun (Fin.cast (hA (L1 + 1) (Nat.le_refl (L1 + 1))) i)]
      rw [max_eq_left (by linarith [hCb x hx] : (0 : ℝ) ≤ N1.toFun x + C)]
    have hsum_subs : ∀ {α : Type} [Fintype α] [DecidableEq α] (a0 : α),
        (∀ a b : α, a = b) → ∀ (f : α → ℝ), (∑ t, f t) = f a0 := by
      intro α _ _ a0 huniq f
      have h1 : (Finset.univ : Finset α) = {a0} := by
        ext t
        simp [huniq t a0]
      rw [h1]
      simp
    have hsub2 : ∀ a b : Fin (N2.p 0), a = b := by
      intro a b
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      have h := N2.hp_zero
      omega
    have hsubj : ∀ a b : Fin (pN (L1 + 1)), a = b := by
      intro a b
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      have h1 := hA (L1 + 1) (Nat.le_refl (L1 + 1))
      have h2 := N1.hp_last
      omega
    let j0 : Fin (pN (L1 + 1)) := ⟨0, by have := hPpos (L1 + 1) (by omega); omega⟩
    let t0 : Fin (N2.p 0) := ⟨0, by have := N2.hp_pos 0 (by omega); omega⟩
    have hbase : ∀ (eC : pN (L1 + 2) = N2.p 1) (i : Fin (pN (L1 + 2))),
        N.evalAux (L1 + 2) x' i = N2.evalAux 1 (fun _ => N1.toFun x) (Fin.cast eC i) := by
      intro eC i
      have hI : pN (L1 + 1 + 1) = N2.p (0 + 1) := by
        rw [hB (L1 + 1 + 1) (by omega)]; congr 1; omega
      have hJ : pN (L1 + 1) = N2.p 0 := by
        rw [hA (L1 + 1) (Nat.le_refl (L1 + 1)), N1.hp_last, N2.hp_zero]
      have hv : N.evalAux (L1 + 1) x' = fun _ => N1.toFun x + C := funext hz
      have hWi : WN (L1 + 1) = fun (a : Fin (pN (L1 + 1 + 1))) (b : Fin (pN (L1 + 1))) =>
          N2.W 0 (Fin.cast hI a) (Fin.cast hJ b) := by
        simp only [WN, dif_neg (show ¬ (L1 + 1 ≤ L1) by omega)]
        simp
      have hbi : bN (L1 + 1) i =
          N2.b 0 (Fin.cast hI i) - C * N2.W 0 (Fin.cast hI i) t0 := by
        simp only [bN, dif_neg (show ¬ (L1 + 1 ≤ L1) by omega)]
        split_ifs with h
        · rfl
        · exact absurd trivial h
      rw [show N.evalAux (L1 + 2) x' i =
          max ((Matrix.mulVec (WN (L1 + 1)) (N.evalAux (L1 + 1) x')) i + bN (L1 + 1) i) 0
          from rfl,
        hv, hWi, hbi]
      rw [show N2.evalAux 1 (fun _ => N1.toFun x) (Fin.cast eC i) =
          max ((Matrix.mulVec (N2.W 0) (fun _ => N1.toFun x)) (Fin.cast eC i) +
            N2.b 0 (Fin.cast eC i)) 0 from rfl]
      have hA1 : Matrix.mulVec (fun (a : Fin (pN (L1 + 1 + 1))) (b : Fin (pN (L1 + 1))) =>
            N2.W 0 (Fin.cast hI a) (Fin.cast hJ b))
            (fun _ => N1.toFun x + C) i
          = N2.W 0 (Fin.cast hI i) (Fin.cast hJ j0) * (N1.toFun x + C) :=
        hsum_subs j0 hsubj _
      have hA2 : (Matrix.mulVec (N2.W 0) (fun _ => N1.toFun x)) (Fin.cast eC i)
          = N2.W 0 (Fin.cast eC i) t0 * N1.toFun x :=
        hsum_subs t0 hsub2 _
      rw [hA1, hA2]
      have hb2 : N2.b 0 (Fin.cast eC i) = N2.b 0 (Fin.cast hI i) := rfl
      have ha2 : N2.W 0 (Fin.cast eC i) t0 = N2.W 0 (Fin.cast hI i) (Fin.cast hJ j0) := rfl
      rw [hb2, ha2]
      have hr : N2.W 0 (Fin.cast hI i) (Fin.cast hJ j0) * (N1.toFun x + C) +
          (N2.b 0 (Fin.cast hI i) - C * N2.W 0 (Fin.cast hI i) (Fin.cast hJ j0)) =
          N2.W 0 (Fin.cast hI i) (Fin.cast hJ j0) * N1.toFun x + N2.b 0 (Fin.cast hI i) := by
        ring
      rw [hr]
    have hWelse : ∀ (l : ℕ) (hl : L1 + 1 < l),
        WN l = fun (a : Fin (pN (l + 1))) (b : Fin (pN l)) =>
          N2.W (l - L1 - 1)
            (Fin.cast (by rw [hB (l + 1) (by omega)]; congr 1; omega) a)
            (Fin.cast (by rw [hB l (by omega)]) b) := by
      intro l hl
      simp only [WN]
      rw [dif_neg (show ¬ (l ≤ L1) by omega)]
      rw [dif_neg (show ¬ (l = L1 + 1) by omega)]
    have hBelse : ∀ (l : ℕ) (hl : L1 + 1 < l),
        bN l = fun (i : Fin (pN (l + 1))) =>
          N2.b (l - L1 - 1) (Fin.cast (by rw [hB (l + 1) (by omega)]; congr 1; omega) i) := by
      intro l hl
      simp only [bN]
      rw [dif_neg (show ¬ (l ≤ L1) by omega)]
      rw [dif_neg (show ¬ (l = L1 + 1) by omega)]
    have hseg2 : ∀ (j : ℕ) (hj : 1 ≤ j) (m : ℕ) (hm : m = L1 + 1 + j - L1 - 1)
        (e : pN (L1 + 1 + j) = N2.p m) (i : Fin (pN (L1 + 1 + j))),
        N.evalAux (L1 + 1 + j) x' i = N2.evalAux m (fun _ => N1.toFun x) (Fin.cast e i) := by
      intro j
      induction j with
      | zero => intro hj; exact absurd hj (by omega)
      | succ k ih =>
          intro hj m hm e i
          rcases Nat.eq_zero_or_pos k with hk | hk
          · have hm1 : m = 1 := by omega
            subst hm1
            subst hk
            exact hbase e i
          · have hl : L1 + 1 < L1 + 1 + k := by omega
            have hm1 : m = (L1 + 1 + k - L1 - 1) + 1 := by omega
            subst hm1
            have ihk := ih hk (L1 + 1 + k - L1 - 1) rfl
            rw [show N.evalAux (L1 + 1 + (k + 1)) x' i =
                max ((Matrix.mulVec (WN (L1 + 1 + k)) (N.evalAux (L1 + 1 + k) x')) i +
                  bN (L1 + 1 + k) i) 0 from rfl,
              show N2.evalAux ((L1 + 1 + k - L1 - 1) + 1) (fun _ => N1.toFun x) (Fin.cast e i) =
                max ((Matrix.mulVec (N2.W (L1 + 1 + k - L1 - 1))
                    (N2.evalAux (L1 + 1 + k - L1 - 1) (fun _ => N1.toFun x)))
                    (Fin.cast e i) +
                  N2.b (L1 + 1 + k - L1 - 1) (Fin.cast e i)) 0 from rfl,
              hWelse (L1 + 1 + k) hl, hBelse (L1 + 1 + k) hl]
            rw [hmv (N2.p (L1 + 1 + k - L1 - 1 + 1)) (pN (L1 + 1 + k + 1))
              (N2.p (L1 + 1 + k - L1 - 1)) (pN (L1 + 1 + k))
              (by rw [hB (L1 + 1 + k + 1) (by omega)]; congr 1; omega)
              (by rw [hB (L1 + 1 + k) (by omega)])
              (N2.W (L1 + 1 + k - L1 - 1))
              (N2.evalAux (L1 + 1 + k - L1 - 1) (fun _ => N1.toFun x))
              (N.evalAux (L1 + 1 + k) x') (fun j => ihk _ j) i]
    let iN : Fin (pN (L1 + L2 + 1 + 1)) :=
      ⟨0, by have := hPpos (L1 + L2 + 1 + 1) (by omega); omega⟩
    let i2 : Fin (N2.p (L2 + 1)) :=
      ⟨0, by have := N2.hp_pos (L2 + 1) (by omega); omega⟩
    show (Matrix.mulVec (WN (L1 + L2 + 1)) (N.evalAux (L1 + L2 + 1) x')) iN +
        bN (L1 + L2 + 1) iN
      = (Matrix.mulVec (N2.W L2) (N2.evalAux L2 (fun _ => N1.toFun x))) i2 + N2.b L2 i2
    rcases Nat.eq_zero_or_pos L2 with hL0 | hLp
    · subst hL0
      have hI : pN (L1 + 1 + 1) = N2.p (0 + 1) := by
        rw [hB (L1 + 1 + 1) (by omega)]
        congr 1
        omega
      have hJ : pN (L1 + 1) = N2.p 0 := by
        rw [hA (L1 + 1) (Nat.le_refl (L1 + 1)), N1.hp_last, N2.hp_zero]
      show (Matrix.mulVec (WN (L1 + 1)) (N.evalAux (L1 + 1) x')) iN + bN (L1 + 1) iN
        = (Matrix.mulVec (N2.W 0) (fun _ => N1.toFun x)) i2 + N2.b 0 i2
      have hv : N.evalAux (L1 + 1) x' = fun _ => N1.toFun x + C := funext hz
      have hWi : WN (L1 + 1) = fun (a : Fin (pN (L1 + 1 + 1))) (b : Fin (pN (L1 + 1))) =>
          N2.W 0 (Fin.cast hI a) (Fin.cast hJ b) := by
        simp only [WN, dif_neg (show ¬ (L1 + 1 ≤ L1) by omega)]
        simp
      have hbi : bN (L1 + 1) iN =
          N2.b 0 (Fin.cast hI iN) - C * N2.W 0 (Fin.cast hI iN) t0 := by
        simp only [bN, dif_neg (show ¬ (L1 + 1 ≤ L1) by omega)]
        split_ifs with h
        · rfl
        · exact absurd trivial h
      rw [hv, hWi, hbi]
      have hA1 : Matrix.mulVec (fun (a : Fin (pN (L1 + 1 + 1))) (b : Fin (pN (L1 + 1))) =>
            N2.W 0 (Fin.cast hI a) (Fin.cast hJ b)) (fun _ => N1.toFun x + C) iN
          = N2.W 0 (Fin.cast hI iN) (Fin.cast hJ j0) * (N1.toFun x + C) :=
        hsum_subs j0 hsubj _
      have hA2 : (Matrix.mulVec (N2.W 0) (fun _ => N1.toFun x)) i2
          = N2.W 0 i2 t0 * N1.toFun x :=
        hsum_subs t0 hsub2 _
      rw [hA1, hA2]
      have hrow : Fin.cast hI iN = i2 := by
        apply Fin.ext
        have ha := (Fin.cast hI iN).isLt
        have hb := i2.isLt
        have h1 := N2.hp_last
        omega
      have hcol : Fin.cast hJ j0 = t0 := hsub2 _ _
      rw [hrow, hcol]
      ring
    · have hLpos : 1 ≤ L2 := hLp
      have hq : (L1 + L2 + 1) - L1 - 1 = L2 := by omega
      have e1 : pN (L1 + L2 + 1 + 1) = N2.p (L2 + 1) := by
        rw [hB (L1 + L2 + 1 + 1) (by omega)]
        congr 1
        omega
      have e2 : pN (L1 + L2 + 1) = N2.p L2 := by
        rw [hB (L1 + L2 + 1) (by omega),
          show (L1 + L2 + 1) - L1 - 1 = L2 by omega]
      have hWgen : ∀ (u v : ℕ) (e : u = v) (a : Fin (N2.p (u + 1))) (b : Fin (N2.p u)),
          N2.W u a b =
            N2.W v (Fin.cast (congrArg (fun m => N2.p (m + 1)) e) a)
              (Fin.cast (congrArg N2.p e) b) := by
        intro u v e a b
        subst e
        rfl
      have hbgen : ∀ (u v : ℕ) (e : u = v) (a : Fin (N2.p (u + 1))),
          N2.b u a = N2.b v (Fin.cast (congrArg (fun m => N2.p (m + 1)) e) a) := by
        intro u v e a
        subst e
        rfl
      have hshift : ∀ (k k' : ℕ) (h : k = k') (v : Fin (pN 0) → ℝ) (i : Fin (pN k)),
          N.evalAux k v i = N.evalAux k' v (Fin.cast (congrArg pN h) i) := by
        intro k k' h v i
        subst h
        rfl
      have e2' : pN (L1 + 1 + L2) = N2.p L2 := by
        rw [hB (L1 + 1 + L2) (by omega)]
        congr 1
        omega
      have hval : ∀ (i : Fin (pN (L1 + L2 + 1))),
          N.evalAux (L1 + L2 + 1) x' i =
            N2.evalAux L2 (fun _ => N1.toFun x) (Fin.cast e2 i) := by
        intro i
        have h1 : L1 + L2 + 1 = L1 + 1 + L2 := by omega
        have hseg := hseg2 L2 hLpos L2 (by omega) e2' (Fin.cast (congrArg pN h1) i)
        rw [← hshift (L1 + L2 + 1) (L1 + 1 + L2) h1 x' i] at hseg
        exact hseg
      have hmat : WN (L1 + L2 + 1) =
          fun (a : Fin (pN (L1 + L2 + 1 + 1))) (b : Fin (pN (L1 + L2 + 1))) =>
            N2.W L2 (Fin.cast e1 a) (Fin.cast e2 b) := by
        rw [hWelse (L1 + L2 + 1) (by omega)]
        funext a b
        exact hWgen (L1 + L2 + 1 - L1 - 1) L2 hq _ _
      have hbias : ∀ (i : Fin (pN (L1 + L2 + 1 + 1))),
          bN (L1 + L2 + 1) i = N2.b L2 (Fin.cast e1 i) := by
        intro i
        rw [hBelse (L1 + L2 + 1) (by omega)]
        exact hbgen (L1 + L2 + 1 - L1 - 1) L2 hq _
      rw [hmat, hbias iN]
      rw [hmv (N2.p (L2 + 1)) (pN (L1 + L2 + 1 + 1)) (N2.p L2) (pN (L1 + L2 + 1))
        e1 e2 (N2.W L2) (N2.evalAux L2 (fun _ => N1.toFun x)) (N.evalAux (L1 + L2 + 1) x')
        (fun j => hval j) iN]
      have hidx : Fin.cast e1 iN = i2 := by
        apply Fin.ext
        have ha := (Fin.cast e1 iN).isLt
        have hb := i2.isLt
        have h1 := N2.hp_last
        omega
      rw [hidx]
  · show (Finset.range (L1 + L2 + 1 + 2)).sup (fun l => pN l) ≤ max N1.width N2.width
    have hw1 : N1.width = (Finset.range (L1 + 2)).sup (fun j => N1.p j) := rfl
    have hw2 : N2.width = (Finset.range (L2 + 2)).sup (fun j => N2.p j) := rfl
    rw [hw1, hw2]
    apply Finset.sup_le
    intro l hl
    rw [Finset.mem_range] at hl
    by_cases h : l ≤ L1 + 1
    · rw [hA l h]
      calc N1.p l ≤ (Finset.range (L1 + 2)).sup (fun j => N1.p j) :=
            Finset.le_sup (f := fun j => N1.p j) (by rw [Finset.mem_range]; omega)
        _ ≤ max ((Finset.range (L1 + 2)).sup (fun j => N1.p j))
            ((Finset.range (L2 + 2)).sup (fun j => N2.p j)) := le_max_left _ _
    · rw [hB l (by omega)]
      calc N2.p (l - L1 - 1) ≤ (Finset.range (L2 + 2)).sup (fun j => N2.p j) :=
            Finset.le_sup (f := fun j => N2.p j) (by rw [Finset.mem_range]; omega)
        _ ≤ max ((Finset.range (L1 + 2)).sup (fun j => N1.p j))
            ((Finset.range (L2 + 2)).sup (fun j => N2.p j)) := le_max_right _ _
  · have hidimg : ∀ {n : ℕ} (s : Finset (Fin n)), s.image (Fin.cast (rfl : n = n)) = s := by
      intro n s
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, h⟩
        exact h ▸ ha
      · intro hx
        exact ⟨x, hx, rfl⟩
    have himgimg : ∀ {n1 n2 n3 : ℕ} (s : Finset (Fin n1)) (f : Fin n1 → Fin n2)
        (g : Fin n2 → Fin n3), (s.image f).image g = s.image (fun x => g (f x)) := by
      intro n1 n2 n3 s f g
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨f z, ⟨z, hz, rfl⟩, rfl⟩
    have hsubOp_congr : ∀ (m p m' p' : ℕ) (em : m' = m) (ep : p' = p)
        (W : Matrix (Fin m) (Fin p) ℝ) (W' : Matrix (Fin m') (Fin p') ℝ),
        (∀ (i : Fin m') (j : Fin p'), W' i j = W (Fin.cast em i) (Fin.cast ep j)) →
        ∀ (I' : Finset (Fin m')) (J' : Finset (Fin p')),
          subOpNorm W' I' J' = subOpNorm W (I'.image (Fin.cast em)) (J'.image (Fin.cast ep)) := by
      intro m p m' p' em ep W W' hW I' J'
      subst em
      subst ep
      have hWW : W' = W := funext fun i => funext fun j => hW i j
      subst hWW
      rw [hidimg I', hidimg J']
    have hadm_congr : ∀ (m p m' p' : ℕ) (em : m' = m) (ep : p' = p)
        (W : Matrix (Fin m) (Fin p) ℝ) (b : Fin m → ℝ)
        (W' : Matrix (Fin m') (Fin p') ℝ) (b' : Fin m' → ℝ),
        (∀ (i : Fin m') (j : Fin p'), W' i j = W (Fin.cast em i) (Fin.cast ep j)) →
        (∀ i : Fin m', b' i = b (Fin.cast em i)) →
        ∀ I' : Finset (Fin m'),
          (I' ∈ admissibleRows W' b' ↔ I'.image (Fin.cast em) ∈ admissibleRows W b) := by
      intro m p m' p' em ep W b W' b' hW hb I'
      subst em
      subst ep
      have hWW : W' = W := funext fun i => funext fun j => hW i j
      have hbb : b' = b := funext hb
      subst hWW
      subst hbb
      rw [hidimg I']
    have hfam_congr : ∀ (m p m' p' : ℕ) (em : m' = m) (ep : p' = p)
        (W : Matrix (Fin m) (Fin p) ℝ) (b : Fin m → ℝ)
        (W' : Matrix (Fin m') (Fin p') ℝ) (b' : Fin m' → ℝ),
        (∀ (i : Fin m') (j : Fin p'), W' i j = W (Fin.cast em i) (Fin.cast ep j)) →
        (∀ i : Fin m', b' i = b (Fin.cast em i)) →
        ∀ (Fam : Finset (Finset (Fin p))) (Fam' : Finset (Finset (Fin p'))),
        (∀ J' : Finset (Fin p'), J' ∈ Fam' ↔ J'.image (Fin.cast ep) ∈ Fam) →
        sSup {c : ℝ | ∃ I ∈ admissibleRows W' b', ∃ J ∈ Fam', c = subOpNorm W' I J}
          = sSup {c : ℝ | ∃ I ∈ admissibleRows W b, ∃ J ∈ Fam, c = subOpNorm W I J} := by
      intro m p m' p' em ep W b W' b' hW hb Fam Fam' hFam
      have hsub := hsubOp_congr m p m' p' em ep W W' hW
      have hadm := hadm_congr m p m' p' em ep W b W' b' hW hb
      have hset : {c : ℝ | ∃ I ∈ admissibleRows W' b', ∃ J ∈ Fam', c = subOpNorm W' I J}
          = {c : ℝ | ∃ I ∈ admissibleRows W b, ∃ J ∈ Fam, c = subOpNorm W I J} := by
        ext c
        constructor
        · rintro ⟨I', hI', J', hJ', rfl⟩
          exact ⟨I'.image (Fin.cast em), (hadm I').1 hI', J'.image (Fin.cast ep),
            (hFam J').1 hJ', hsub I' J'⟩
        · rintro ⟨I, hI, J, hJ, rfl⟩
          have hidm : (fun x : Fin m => Fin.cast em (Fin.cast em.symm x)) = id := by
            funext x
            exact Fin.ext rfl
          have hidp : (fun x : Fin p => Fin.cast ep (Fin.cast ep.symm x)) = id := by
            funext x
            exact Fin.ext rfl
          have hI' : I.image (Fin.cast em.symm) ∈ admissibleRows W' b' := by
            rw [hadm (I.image (Fin.cast em.symm)),
              himgimg I (Fin.cast em.symm) (Fin.cast em), hidm, Finset.image_id]
            exact hI
          have hJ' : J.image (Fin.cast ep.symm) ∈ Fam' := by
            rw [hFam (J.image (Fin.cast ep.symm)),
              himgimg J (Fin.cast ep.symm) (Fin.cast ep), hidp, Finset.image_id]
            exact hJ
          refine ⟨I.image (Fin.cast em.symm), hI', J.image (Fin.cast ep.symm), hJ', ?_⟩
          rw [hsub (I.image (Fin.cast em.symm)) (J.image (Fin.cast ep.symm)),
            himgimg I (Fin.cast em.symm) (Fin.cast em),
            himgimg J (Fin.cast ep.symm) (Fin.cast ep), hidm, hidp,
            Finset.image_id, Finset.image_id]
      rw [hset]
    have himg_eq : ∀ {n : ℕ} (p : n = n) (s : Finset (Fin n)), s.image (Fin.cast p) = s := by
      intro n p s
      exact hidimg s
    have hmem_cast : ∀ {n n' : ℕ} (h : n = n') (f : ℕ → ℕ)
        (s : Finset (Finset (Fin (f n)))) (J : Finset (Fin (f n'))),
        (J ∈ (h ▸ s) ↔ J.image (Fin.cast (congrArg f h).symm) ∈ s) := by
      intro n n' h f s J
      subst h
      rw [himg_eq]
    have hfam_congr2 : ∀ (m p m' p' : ℕ) (em : m' = m) (ep : p' = p)
        (W : Matrix (Fin m) (Fin p) ℝ) (W' : Matrix (Fin m') (Fin p') ℝ)
        (FamA : Finset (Finset (Fin m'))) (FamA' : Finset (Finset (Fin m)))
        (FamB : Finset (Finset (Fin p'))) (FamB' : Finset (Finset (Fin p))),
        (∀ (i : Fin m') (j : Fin p'), W' i j = W (Fin.cast em i) (Fin.cast ep j)) →
        (∀ I' : Finset (Fin m'), I' ∈ FamA ↔ I'.image (Fin.cast em) ∈ FamA') →
        (∀ J' : Finset (Fin p'), J' ∈ FamB ↔ J'.image (Fin.cast ep) ∈ FamB') →
        sSup {c : ℝ | ∃ I ∈ FamA, ∃ J ∈ FamB, c = subOpNorm W' I J}
          = sSup {c : ℝ | ∃ I ∈ FamA', ∃ J ∈ FamB', c = subOpNorm W I J} := by
      intro m p m' p' em ep W W' FamA FamA' FamB FamB' hW hA hB
      have hsub := hsubOp_congr m p m' p' em ep W W' hW
      have hset : {c : ℝ | ∃ I ∈ FamA, ∃ J ∈ FamB, c = subOpNorm W' I J}
          = {c : ℝ | ∃ I ∈ FamA', ∃ J ∈ FamB', c = subOpNorm W I J} := by
        ext c
        constructor
        · rintro ⟨I', hI', J', hJ', rfl⟩
          exact ⟨I'.image (Fin.cast em), (hA I').1 hI', J'.image (Fin.cast ep),
            (hB J').1 hJ', hsub I' J'⟩
        · rintro ⟨I, hI, J, hJ, rfl⟩
          have hidm : (fun x : Fin m => Fin.cast em (Fin.cast em.symm x)) = id := by
            funext x
            exact Fin.ext rfl
          have hidp : (fun x : Fin p => Fin.cast ep (Fin.cast ep.symm x)) = id := by
            funext x
            exact Fin.ext rfl
          have hI' : I.image (Fin.cast em.symm) ∈ FamA := by
            rw [hA (I.image (Fin.cast em.symm)),
              himgimg I (Fin.cast em.symm) (Fin.cast em), hidm, Finset.image_id]
            exact hI
          have hJ' : J.image (Fin.cast ep.symm) ∈ FamB := by
            rw [hB (J.image (Fin.cast ep.symm)),
              himgimg J (Fin.cast ep.symm) (Fin.cast ep), hidp, Finset.image_id]
            exact hJ
          refine ⟨I.image (Fin.cast em.symm), hI', J.image (Fin.cast ep.symm), hJ', ?_⟩
          rw [hsub (I.image (Fin.cast em.symm)) (J.image (Fin.cast ep.symm)),
            himgimg I (Fin.cast em.symm) (Fin.cast em),
            himgimg J (Fin.cast ep.symm) (Fin.cast ep), hidm, hidp,
            Finset.image_id, Finset.image_id]
      rw [hset]
    have hcast_inj : ∀ {n n' : ℕ} (p : n = n') (a b : Fin n),
        Fin.cast p a = Fin.cast p b → a = b := by
      intro n n' p a b h
      subst p
      exact h
    have huniv_image : ∀ {n n' : ℕ} (p : n = n'),
        (Finset.univ : Finset (Fin n)).image (Fin.cast p) = Finset.univ := by
      intro n n' p
      subst p
      exact hidimg Finset.univ
    have hWle : ∀ (l : ℕ) (hl : l ≤ L1),
        WN l = fun (a : Fin (pN (l + 1))) (b : Fin (pN l)) =>
          N1.W l (Fin.cast (hA (l + 1) (by omega)) a)
            (Fin.cast (hA l (by omega)) b) := by
      intro l hl
      simp only [WN, dif_pos hl]
    have hble : ∀ (l : ℕ) (hl : l ≤ L1) (hl' : l ≠ L1),
        bN l = fun (i : Fin (pN (l + 1))) =>
          N1.b l (Fin.cast (hA (l + 1) (by omega)) i) := by
      intro l hl hl'
      funext i
      simp only [bN, dif_pos hl]
      rw [if_neg hl']
      simp
    have hWgt : ∀ (l : ℕ) (hl : L1 + 1 < l),
        WN l = fun (a : Fin (pN (l + 1))) (b : Fin (pN l)) =>
          N2.W (l - L1 - 1)
            (Fin.cast (by rw [hB (l + 1) (by omega)]; congr 1; omega) a)
            (Fin.cast (by rw [hB l (by omega)]) b) := by
      intro l hl
      simp only [WN]
      rw [dif_neg (show ¬ (l ≤ L1) by omega)]
      rw [dif_neg (show ¬ (l = L1 + 1) by omega)]
    have hbgt : ∀ (l : ℕ) (hl : L1 + 1 < l),
        bN l = fun (i : Fin (pN (l + 1))) =>
          N2.b (l - L1 - 1)
            (Fin.cast (by rw [hB (l + 1) (by omega)]; congr 1; omega) i) := by
      intro l hl
      simp only [bN]
      rw [dif_neg (show ¬ (l ≤ L1) by omega)]
      rw [dif_neg (show ¬ (l = L1 + 1) by omega)]
    have hfaN : ∀ (l : ℕ), l ≤ L1 → N.rowFamAbove l = admissibleRows (WN l) (bN l) := by
      intro l hl
      simp only [rowFamAbove]
      rw [if_neg (show ¬ (l + 1 = (L1 + L2 + 1) + 1) by omega)]
    have hfaN1 : ∀ (l : ℕ), l < L1 → N1.rowFamAbove l = admissibleRows (N1.W l) (N1.b l) := by
      intro l hl
      simp only [rowFamAbove]
      rw [if_neg (show ¬ (l + 1 = L1 + 1) by omega)]
    have hfazN1 : N1.rowFamAbove L1 = {Finset.univ} := by
      simp only [rowFamAbove]
      simp
    have hrowFam0 : ∀ J' : Finset (Fin (pN 0)),
        J' ∈ N.rowFam 0 ↔ J'.image (Fin.cast (hA 0 (by omega))) ∈ N1.rowFam 0 := by
      intro J'
      have hN0 : N.rowFam 0 = ({Finset.univ} : Finset (Finset (Fin (pN 0)))) := rfl
      have h10 : N1.rowFam 0 = ({Finset.univ} : Finset (Finset (Fin (N1.p 0)))) := rfl
      rw [hN0, h10]
      simp only [Finset.mem_singleton]
      constructor
      · intro h
        rw [h]
        exact huniv_image (hA 0 (by omega))
      · intro h
        ext x
        refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
        have hx : Fin.cast (hA 0 (by omega)) x ∈
            J'.image (Fin.cast (hA 0 (by omega))) := by
          rw [h]
          exact Finset.mem_univ _
        obtain ⟨a, ha, hfa⟩ := Finset.mem_image.1 hx
        have hax : a = x := hcast_inj (hA 0 (by omega)) a x hfa
        rw [hax] at ha
        exact ha
    have hrowFam1 : ∀ (l : ℕ) (hlL : l ≤ L1) (hl1 : 1 ≤ l) (J' : Finset (Fin (pN l))),
        J' ∈ N.rowFam l ↔ J'.image (Fin.cast (hA l (by omega))) ∈ N1.rowFam l := by
      intro l hlL hl1 J'
      have h0 : l - 1 + 1 = l := Nat.sub_add_cancel hl1
      have hNR : N.rowFam l = h0 ▸ (admissibleRows (WN (l - 1)) (bN (l - 1))) := by
        simp only [rowFam, dif_neg (show ¬ (l = 0) by omega)]
        rfl
      have h1R : N1.rowFam l = h0 ▸ (admissibleRows (N1.W (l - 1)) (N1.b (l - 1))) := by
        simp only [rowFam, dif_neg (show ¬ (l = 0) by omega)]
      rw [hNR, h1R,
        hmem_cast h0 pN (admissibleRows (WN (l - 1)) (bN (l - 1))) J',
        hmem_cast h0 N1.p (admissibleRows (N1.W (l - 1)) (N1.b (l - 1)))
          (J'.image (Fin.cast (hA l (by omega))))]
      have hstep := hadm_congr (N1.p (l - 1 + 1)) (N1.p (l - 1)) (pN (l - 1 + 1))
        (pN (l - 1)) (hA (l - 1 + 1) (by omega)) (hA (l - 1) (by omega))
        (N1.W (l - 1)) (N1.b (l - 1)) (WN (l - 1)) (bN (l - 1))
        (by intro i j; rw [hWle (l - 1) (by omega)])
        (by intro i; rw [hble (l - 1) (by omega) (by omega)])
        (J'.image (Fin.cast (congrArg pN h0).symm))
      rw [hstep]
      have himg : (J'.image (Fin.cast (congrArg pN h0).symm)).image
            (Fin.cast (hA (l - 1 + 1) (by omega)))
          = (J'.image (Fin.cast (hA l (by omega)))).image
            (Fin.cast (congrArg N1.p h0).symm) := by
        rw [himgimg, himgimg]
        rw [show (fun x : Fin (pN l) =>
              Fin.cast (hA (l - 1 + 1) (by omega))
                (Fin.cast (congrArg pN h0).symm x))
            = (fun x : Fin (pN l) =>
              Fin.cast (congrArg N1.p h0).symm (Fin.cast (hA l (by omega)) x)) from
          funext (fun x => Fin.ext rfl)]
      rw [himg]
    have hsup_zero : sSup ({0} : Set ℝ) = 0 := by
      refine le_antisymm (Real.sSup_le ?_ le_rfl) (Real.sSup_nonneg ?_)
      · intro a ha
        rw [Set.mem_singleton_iff] at ha
        rw [ha]
      · intro a ha
        rw [Set.mem_singleton_iff] at ha
        rw [ha]
    have hsubOp_nonneg : ∀ (m p : ℕ) (W : Matrix (Fin m) (Fin p) ℝ)
        (I : Finset (Fin m)) (J : Finset (Fin p)), 0 ≤ subOpNorm W I J := by
      intro m p W I J
      exact Real.sSup_nonneg (by
        rintro c ⟨x, hx, rfl⟩
        exact Real.sqrt_nonneg _)
    have hsubOp_zeroL : ∀ (m p : ℕ) (W : Matrix (Fin m) (Fin p) ℝ) (J : Finset (Fin p)),
        subOpNorm W ∅ J = 0 := by
      intro m p W J
      have hset : ((fun x : Fin p → ℝ =>
            Real.sqrt (∑ i ∈ (∅ : Finset (Fin m)), (Matrix.mulVec W x i) ^ 2)) ''
          {x : Fin p → ℝ | (∑ j ∈ J, (x j) ^ 2) ≤ 1 ∧ ∀ j, j ∉ J → x j = 0}) = {0} := by
        ext c
        constructor
        · rintro ⟨x, hx, rfl⟩
          simp
        · rintro rfl
          exact ⟨0, ⟨by simp, by intro j hj; rfl⟩, by simp⟩
      show sSup _ = 0
      rw [hset]
      exact hsup_zero
    have hsubOp_zeroR : ∀ (m p : ℕ) (W : Matrix (Fin m) (Fin p) ℝ) (I : Finset (Fin m)),
        subOpNorm W I ∅ = 0 := by
      intro m p W I
      have hset : ((fun x : Fin p → ℝ => Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2)) ''
          {x : Fin p → ℝ | (∑ j ∈ (∅ : Finset (Fin p)), (x j) ^ 2) ≤ 1 ∧
            ∀ j, j ∉ (∅ : Finset (Fin p)) → x j = 0}) = {0} := by
        ext c
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx0 : x = 0 := by
            funext j
            exact hx.2 j (by simp)
          subst hx0
          simp
        · rintro rfl
          exact ⟨0, ⟨by simp, by intro j hj; rfl⟩, by simp⟩
      show sSup _ = 0
      rw [hset]
      exact hsup_zero




    have hgenW : ∀ (d' L' : ℕ) (N' : FNNRep d' L') (u v : ℕ) (e : u = v)
        (a : Fin (N'.p (u + 1))) (b : Fin (N'.p u)),
        N'.W u a b =
          N'.W v (Fin.cast (congrArg (fun m => N'.p (m + 1)) e) a)
            (Fin.cast (congrArg N'.p e) b) := by
      intro d' L' N' u v e a b
      subst e
      rfl
    have hgenb : ∀ (d' L' : ℕ) (N' : FNNRep d' L') (u v : ℕ) (e : u = v)
        (a : Fin (N'.p (u + 1))),
        N'.b u a = N'.b v (Fin.cast (congrArg (fun m => N'.p (m + 1)) e) a) := by
      intro d' L' N' u v e a
      subst e
      rfl
    have hgenAdm : ∀ (d' L' : ℕ) (N' : FNNRep d' L') (u v : ℕ) (e : u = v)
        (I : Finset (Fin (N'.p (u + 1)))),
        (I ∈ admissibleRows (N'.W u) (N'.b u) ↔
          I.image (Fin.cast (congrArg (fun m => N'.p (m + 1)) e)) ∈
            admissibleRows (N'.W v) (N'.b v)) := by
      intro d' L' N' u v e I
      subst e
      rw [himg_eq]
    have hssnp_shift : ∀ (d' L' : ℕ) (N' : FNNRep d' L') (u v : ℕ) (h : u = v),
        N'.ssnpLayer u = N'.ssnpLayer v := by
      intro d' L' N' u v h
      subst h
      rfl
    have hadm_pow : ∀ (m p : ℕ) (hs : ∀ a b : Fin m, a = b)
        (W : Matrix (Fin m) (Fin p) ℝ) (b : Fin m → ℝ),
        admissibleRows W b = Finset.univ.powerset := by
      intro m p hs W b
      simp only [admissibleRows]
      exact Finset.filter_true_of_mem (fun I _ i hi j hj hij => absurd (hs i j) hij)
    have huniv_of_ne : ∀ (m : ℕ) (hs : ∀ a b : Fin m, a = b) (S : Finset (Fin m)),
        S ≠ ∅ → S = Finset.univ := by
      intro m hs S hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
      ext y
      refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
      rw [show y = x from hs y x]
      exact hx
    have hsup_insert : ∀ (V : Set ℝ), BddAbove V → V.Nonempty → (∀ a ∈ V, 0 ≤ a) →
        sSup (insert (0 : ℝ) V) = sSup V := by
      intro V hb hne hV
      have hb' : BddAbove (insert (0 : ℝ) V) := by
        obtain ⟨M, hM⟩ := hb
        exact ⟨max 0 M, by
          intro a ha
          rcases Set.mem_insert_iff.1 ha with rfl | haV
          · exact le_max_left _ _
          · exact le_trans (hM haV) (le_max_right _ _)⟩
      have hne' : (insert (0 : ℝ) V).Nonempty := ⟨0, Set.mem_insert 0 V⟩
      have hnonneg : 0 ≤ sSup V := Real.sSup_nonneg hV
      have hnonneg' : 0 ≤ sSup (insert (0 : ℝ) V) := by
        refine Real.sSup_nonneg ?_
        intro a ha
        rcases Set.mem_insert_iff.1 ha with rfl | haV
        · exact le_rfl
        · exact hV a haV
      refine le_antisymm ?_ ?_
      · refine Real.sSup_le ?_ hnonneg
        intro a ha
        rcases Set.mem_insert_iff.1 ha with rfl | haV
        · exact hnonneg
        · exact (csSup_le_iff hb hne).1 le_rfl a haV
      · refine Real.sSup_le ?_ hnonneg'
        intro a haV
        exact (csSup_le_iff hb' hne').1 le_rfl a (Set.mem_insert_iff.2 (Or.inr haV))


    have hL1 : ∀ l : ℕ, l ≤ L1 → N.ssnpLayer l = N1.ssnpLayer l := by
      intro l hl
      rcases eq_or_lt_of_le hl with hL | hlt
      · rw [hL]
        have hsubN1 : ∀ a b : Fin (N1.p (L1 + 1)), a = b := by
          intro a b
          apply Fin.ext
          have ha := a.isLt
          have hb := b.isLt
          have h2 := N1.hp_last
          omega
        have hsubN : ∀ a b : Fin (pN (L1 + 1)), a = b := by
          intro a b
          apply Fin.ext
          have ha := a.isLt
          have hb := b.isLt
          have h1 := hA (L1 + 1) (by omega)
          have h2 := N1.hp_last
          omega
        have hpowN : N.rowFamAbove L1 =
            (Finset.univ : Finset (Fin (pN (L1 + 1)))).powerset := by
          rw [hfaN L1 (by omega)]
          exact hadm_pow (pN (L1 + 1)) (pN L1) hsubN (WN L1) (bN L1)
        have hJcorr : ∀ J : Finset (Fin (pN L1)),
            J ∈ N.rowFam L1 ↔ J.image (Fin.cast (hA L1 (by omega))) ∈ N1.rowFam L1 := by
          rcases Nat.eq_zero_or_pos L1 with h0 | hpos
          · subst h0
            exact hrowFam0
          · exact hrowFam1 L1 (by omega) hpos
        have hPowImg : ∀ I' : Finset (Fin (pN (L1 + 1))),
            (I' ∈ (Finset.univ : Finset (Fin (pN (L1 + 1)))).powerset ↔
              I'.image (Fin.cast (hA (L1 + 1) (by omega))) ∈
                (Finset.univ : Finset (Fin (N1.p (L1 + 1)))).powerset) := by
          intro I'
          simp
        have hstep := hfam_congr2 (N1.p (L1 + 1)) (N1.p L1) (pN (L1 + 1)) (pN L1)
          (hA (L1 + 1) (by omega)) (hA L1 (by omega)) (N1.W L1) (WN L1)
          ((Finset.univ : Finset (Fin (pN (L1 + 1)))).powerset)
          ((Finset.univ : Finset (Fin (N1.p (L1 + 1)))).powerset)
          (N.rowFam L1) (N1.rowFam L1)
          (by intro i j; rw [hWle L1 (by omega)]) hPowImg hJcorr
        have hleft : N.ssnpLayer L1 = sSup {c : ℝ |
            ∃ I ∈ (Finset.univ : Finset (Fin (pN (L1 + 1)))).powerset,
              ∃ J ∈ N.rowFam L1, c = subOpNorm (WN L1) I J} := by
          show sSup {c : ℝ | ∃ I ∈ N.rowFamAbove L1, ∃ J ∈ N.rowFam L1,
              c = subOpNorm (WN L1) I J}
            = sSup {c : ℝ | ∃ I ∈ (Finset.univ : Finset (Fin (pN (L1 + 1)))).powerset,
              ∃ J ∈ N.rowFam L1, c = subOpNorm (WN L1) I J}
          rw [hpowN]
        have hright : N1.ssnpLayer L1 = sSup {c : ℝ | ∃ J ∈ N1.rowFam L1,
            c = subOpNorm (N1.W L1) Finset.univ J} := by
          show sSup {c : ℝ | ∃ I ∈ N1.rowFamAbove L1, ∃ J ∈ N1.rowFam L1,
              c = subOpNorm (N1.W L1) I J}
            = sSup {c : ℝ | ∃ J ∈ N1.rowFam L1,
              c = subOpNorm (N1.W L1) Finset.univ J}
          rw [hfazN1]
          congr 1
          ext c
          constructor
          · rintro ⟨I, hI, J, hJ, hc⟩
            rw [Finset.mem_singleton] at hI
            subst hI
            exact ⟨J, hJ, hc⟩
          · rintro ⟨J, hJ, hc⟩
            exact ⟨Finset.univ, by simp, J, hJ, hc⟩
        have hUT : sSup {c : ℝ |
              ∃ I ∈ (Finset.univ : Finset (Fin (N1.p (L1 + 1)))).powerset,
              ∃ J ∈ N1.rowFam L1, c = subOpNorm (N1.W L1) I J}
            = sSup {c : ℝ | ∃ J ∈ N1.rowFam L1,
              c = subOpNorm (N1.W L1) Finset.univ J} := by
          by_cases hfam : N1.rowFam L1 = ∅
          · have hT : {c : ℝ | ∃ J ∈ N1.rowFam L1,
                c = subOpNorm (N1.W L1) Finset.univ J} = ∅ := by
              ext c
              constructor
              · rintro ⟨J, hJ, -⟩
                rw [hfam] at hJ
                exact absurd hJ (by simp)
              · intro h
                exact absurd h (by simp)
            have hU : {c : ℝ | ∃ I ∈ (Finset.univ : Finset (Fin (N1.p (L1 + 1)))).powerset,
                ∃ J ∈ N1.rowFam L1, c = subOpNorm (N1.W L1) I J} = ∅ := by
              ext c
              constructor
              · rintro ⟨I, -, J, hJ, -⟩
                rw [hfam] at hJ
                exact absurd hJ (by simp)
              · intro h
                exact absurd h (by simp)
            rw [hU, hT]
          · obtain ⟨J0, hJ0⟩ := Finset.nonempty_iff_ne_empty.2 hfam
            have hbddT : BddAbove {c : ℝ | ∃ J ∈ N1.rowFam L1,
                c = subOpNorm (N1.W L1) Finset.univ J} := by
              have hset : {c : ℝ | ∃ J ∈ N1.rowFam L1,
                    c = subOpNorm (N1.W L1) Finset.univ J}
                  = ↑((N1.rowFam L1).image (fun J => subOpNorm (N1.W L1) Finset.univ J)) := by
                ext c
                simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
                constructor
                · rintro ⟨J, hJ, rfl⟩
                  exact ⟨J, hJ, rfl⟩
                · rintro ⟨J, hJ, rfl⟩
                  exact ⟨J, hJ, rfl⟩
              rw [hset]
              exact Finset.bddAbove _
            have hneT : {c : ℝ | ∃ J ∈ N1.rowFam L1,
                c = subOpNorm (N1.W L1) Finset.univ J}.Nonempty :=
              ⟨_, ⟨J0, hJ0, rfl⟩⟩
            have hnonnegT : ∀ a ∈ {c : ℝ | ∃ J ∈ N1.rowFam L1,
                c = subOpNorm (N1.W L1) Finset.univ J}, 0 ≤ a := by
              rintro a ⟨J, hJ, rfl⟩
              exact hsubOp_nonneg _ _ _ _ _
            have hU : {c : ℝ | ∃ I ∈ (Finset.univ : Finset (Fin (N1.p (L1 + 1)))).powerset,
                ∃ J ∈ N1.rowFam L1, c = subOpNorm (N1.W L1) I J}
                = insert 0 {c : ℝ | ∃ J ∈ N1.rowFam L1,
                    c = subOpNorm (N1.W L1) Finset.univ J} := by
              ext c
              constructor
              · rintro ⟨I, -, J, hJ, hc⟩
                by_cases hI0 : I = ∅
                · refine Set.mem_insert_iff.2 (Or.inl ?_)
                  rw [hI0] at hc
                  rw [hc, hsubOp_zeroL (N1.p (L1 + 1)) (N1.p L1) (N1.W L1) J]
                · have hIu : I = Finset.univ := huniv_of_ne (N1.p (L1 + 1)) hsubN1 I hI0
                  refine Set.mem_insert_iff.2 (Or.inr ?_)
                  exact ⟨J, hJ, by rw [hIu] at hc; exact hc⟩
              · intro hc
                rcases Set.mem_insert_iff.1 hc with hc0 | hcT
                · refine ⟨∅, ?_, J0, hJ0, ?_⟩
                  · rw [Finset.mem_powerset]
                    exact Finset.empty_subset _
                  · rw [hc0]
                    exact (hsubOp_zeroL (N1.p (L1 + 1)) (N1.p L1) (N1.W L1) J0).symm
                · obtain ⟨J, hJ, hc'⟩ := hcT
                  exact ⟨Finset.univ, Finset.mem_powerset.2 (Finset.subset_univ _), J, hJ, hc'⟩
            rw [hU, hsup_insert _ hbddT hneT hnonnegT]
        rw [hleft, hright, hstep, hUT]
      · rcases Nat.eq_zero_or_pos l with hl0 | hlpos
        · subst hl0
          have hsub := hfam_congr2 (N1.p (0 + 1)) (N1.p 0) (pN (0 + 1)) (pN 0)
            (hA (0 + 1) (by omega)) (hA 0 (by omega)) (N1.W 0) (WN 0)
            (admissibleRows (WN 0) (bN 0)) (admissibleRows (N1.W 0) (N1.b 0))
            (N.rowFam 0) (N1.rowFam 0)
            (by intro i j; rw [hWle 0 (by omega)])
            (fun I' => hadm_congr (N1.p (0 + 1)) (N1.p 0) (pN (0 + 1)) (pN 0)
              (hA (0 + 1) (by omega)) (hA 0 (by omega)) (N1.W 0) (N1.b 0) (WN 0) (bN 0)
              (by intro i j; rw [hWle 0 (by omega)])
              (by intro i; rw [hble 0 (by omega) (by omega)]) I')
            hrowFam0
          show sSup {c : ℝ | ∃ I ∈ N.rowFamAbove 0, ∃ J ∈ N.rowFam 0,
              c = subOpNorm (N.W 0) I J}
            = sSup {c : ℝ | ∃ I ∈ N1.rowFamAbove 0, ∃ J ∈ N1.rowFam 0,
              c = subOpNorm (N1.W 0) I J}
          rw [hfaN 0 (by omega), hfaN1 0 (by omega)]
          exact hsub
        · have hsub := hfam_congr2 (N1.p (l + 1)) (N1.p l) (pN (l + 1)) (pN l)
            (hA (l + 1) (by omega)) (hA l (by omega)) (N1.W l) (WN l)
            (admissibleRows (WN l) (bN l)) (admissibleRows (N1.W l) (N1.b l))
            (N.rowFam l) (N1.rowFam l)
            (by intro i j; rw [hWle l (by omega)])
            (fun I' => hadm_congr (N1.p (l + 1)) (N1.p l) (pN (l + 1)) (pN l)
              (hA (l + 1) (by omega)) (hA l (by omega)) (N1.W l) (N1.b l) (WN l) (bN l)
              (by intro i j; rw [hWle l (by omega)])
              (by intro i; rw [hble l (by omega) (by omega)]) I')
            (hrowFam1 l (by omega) hlpos)
          show sSup {c : ℝ | ∃ I ∈ N.rowFamAbove l, ∃ J ∈ N.rowFam l,
              c = subOpNorm (N.W l) I J}
            = sSup {c : ℝ | ∃ I ∈ N1.rowFamAbove l, ∃ J ∈ N1.rowFam l,
              c = subOpNorm (N1.W l) I J}
          rw [hfaN l (by omega), hfaN1 l (by omega)]
          exact hsub
    have hsimg : ∀ {n n' : ℕ} (p : n = n') (J' : Finset (Fin n)),
        (J' ∈ ({Finset.univ} : Finset (Finset (Fin n))) ↔
          J'.image (Fin.cast p) ∈ ({Finset.univ} : Finset (Finset (Fin n')))) := by
      intro n n' p J'
      simp only [Finset.mem_singleton]
      constructor
      · intro h
        rw [h]
        exact huniv_image p
      · intro h
        ext x
        refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
        have hx : Fin.cast p x ∈ J'.image (Fin.cast p) := by
          rw [h]
          exact Finset.mem_univ _
        obtain ⟨a, ha, hfa⟩ := Finset.mem_image.1 hx
        have hax : a = x := hcast_inj p a x hfa
        rw [hax] at ha
        exact ha
    have hsubjJ : ∀ a b : Fin (pN (L1 + 1)), a = b := by
      intro a b
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      have h1 := hA (L1 + 1) (Nat.le_refl (L1 + 1))
      have h2 := N1.hp_last
      omega
    have eC : pN (L1 + 1 + 1) = N2.p (0 + 1) := by
      rw [hB (L1 + 1 + 1) (by omega)]
      congr 1
      omega
    have hJc : pN (L1 + 1) = N2.p 0 := by
      rw [hA (L1 + 1) (Nat.le_refl (L1 + 1)), N1.hp_last, N2.hp_zero]
    have hWc : WN (L1 + 1) = fun (a : Fin (pN (L1 + 1 + 1))) (b : Fin (pN (L1 + 1))) =>
        N2.W 0 (Fin.cast eC a) (Fin.cast hJc b) := by
      simp only [WN, dif_neg (show ¬ (L1 + 1 ≤ L1) by omega)]
      simp
    have hbc : ∀ i : Fin (pN (L1 + 1 + 1)),
        bN (L1 + 1) i = N2.b 0 (Fin.cast eC i) -
          C * N2.W 0 (Fin.cast eC i) ⟨0, by have := N2.hp_pos 0 (by omega); omega⟩ := by
      intro i
      simp only [bN, dif_neg (show ¬ (L1 + 1 ≤ L1) by omega)]
      split_ifs with h
      · rfl
      · exact absurd trivial h
    have hshiftAdm : ∀ (m p : ℕ) (W : Matrix (Fin m) (Fin p) ℝ) (β a : Fin m → ℝ)
        (C' : ℝ), (∀ i j, W i = -(W j) → a i = -a j) → ∀ I : Finset (Fin m),
        (I ∈ admissibleRows W (fun i => β i - C' * a i) ↔ I ∈ admissibleRows W β) := by
      intro m p W β a C' ha I
      simp only [admissibleRows, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and]
      have hpt : ∀ i j : Fin m, ((W i, β i - C' * a i) = -(W j, β j - C' * a j) ↔
          (W i, β i) = -(W j, β j)) := by
        intro i j
        have hneg : ∀ (u : Fin p → ℝ) (v : ℝ), -(u, v) = (-u, -v) := fun u v => rfl
        simp only [hneg, Prod.mk.injEq]
        constructor
        · rintro ⟨hW, hb⟩
          have hai := ha i j hW
          have hCa : C' * a i = -(C' * a j) := by rw [hai, mul_neg]
          exact ⟨hW, by linarith⟩
        · rintro ⟨hW, hb⟩
          have hai := ha i j hW
          have hCa : C' * a i = -(C' * a j) := by rw [hai, mul_neg]
          exact ⟨hW, by linarith⟩
      constructor
      · intro h i hi j hj hij hc
        exact h i hi j hj hij ((hpt i j).2 hc)
      · intro h i hi j hj hij hc
        exact h i hi j hj hij ((hpt i j).1 hc)
    have hJunc : ∀ I : Finset (Fin (pN (L1 + 1 + 1))),
        (I ∈ admissibleRows (WN (L1 + 1)) (bN (L1 + 1)) ↔
          I.image (Fin.cast eC) ∈ admissibleRows (N2.W 0) (N2.b 0)) := by
      intro I
      have hAdmC : admissibleRows (WN (L1 + 1)) (bN (L1 + 1)) =
          admissibleRows (fun (a : Fin (pN (L1 + 1 + 1))) (b : Fin (pN (L1 + 1))) =>
            N2.W 0 (Fin.cast eC a) (Fin.cast hJc b)) (fun i => N2.b 0 (Fin.cast eC i)) := by
        rw [hWc, funext hbc]
        ext J
        exact hshiftAdm (pN (L1 + 1 + 1)) (pN (L1 + 1))
          (fun (a : Fin (pN (L1 + 1 + 1))) (b : Fin (pN (L1 + 1))) =>
            N2.W 0 (Fin.cast eC a) (Fin.cast hJc b))
          (fun i => N2.b 0 (Fin.cast eC i))
          (fun i => N2.W 0 (Fin.cast eC i) ⟨0, by have := N2.hp_pos 0 (by omega); omega⟩) C
          (fun i j hW => by
            have h := congrFun hW ⟨0, by have := N2.hp_pos 0 (by omega); omega⟩
            simpa using h) J
      rw [hAdmC]
      exact hadm_congr (N2.p (0 + 1)) (N2.p 0) (pN (L1 + 1 + 1)) (pN (L1 + 1)) eC hJc
        (N2.W 0) (N2.b 0) _ _ (by intro i j; rfl) (by intro i; rfl) I

    have hL2 : ∀ k : ℕ, N.ssnpLayer (L1 + 1 + k) = N2.ssnpLayer k := by
      intro k
      rcases Nat.lt_or_ge k 2 with hk | hk
      · have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · show N.ssnpLayer (L1 + 1) = N2.ssnpLayer 0
          have h0 : (L1 + 1) - 1 + 1 = L1 + 1 := Nat.sub_add_cancel (by omega)
          have hsubM : ∀ a b : Fin (pN (((L1 + 1) - 1) + 1)), a = b := by
            intro a b
            apply Fin.ext
            have ha := a.isLt
            have hb := b.isLt
            have h1 : pN (((L1 + 1) - 1) + 1) = 1 := by
              rw [h0, hA (L1 + 1) (by omega), N1.hp_last]
            omega
          have hpowJ : admissibleRows (WN ((L1 + 1) - 1)) (bN ((L1 + 1) - 1)) =
              (Finset.univ : Finset (Fin (pN (((L1 + 1) - 1) + 1)))).powerset :=
            hadm_pow _ _ hsubM _ _
          have hNR : N.rowFam (L1 + 1) =
              h0 ▸ (admissibleRows (WN ((L1 + 1) - 1)) (bN ((L1 + 1) - 1))) := by
            simp only [rowFam, dif_neg (show ¬ (L1 + 1 = 0) by omega)]
            rfl
          have hemptyJ : (∅ : Finset (Fin (pN (L1 + 1)))) ∈ N.rowFam (L1 + 1) := by
            rw [hNR, hmem_cast h0 pN (admissibleRows (WN ((L1 + 1) - 1))
              (bN ((L1 + 1) - 1))) ∅]
            rw [Finset.image_empty, hpowJ]
            simp
          have hunivJ : (Finset.univ : Finset (Fin (pN (L1 + 1)))) ∈ N.rowFam (L1 + 1) := by
            rw [hNR, hmem_cast h0 pN (admissibleRows (WN ((L1 + 1) - 1))
              (bN ((L1 + 1) - 1))) Finset.univ]
            rw [huniv_image (congrArg pN h0).symm, hpowJ]
            simp
          have hEmptyAdm : ∀ (m p : ℕ) (W : Matrix (Fin m) (Fin p) ℝ) (b : Fin m → ℝ),
              (∅ : Finset (Fin m)) ∈ admissibleRows W b := by
            intro m p W b
            simp only [admissibleRows, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.empty_subset _, ?_⟩
            intro i hi
            simp at hi
          have hfA : ∀ I : Finset (Fin (pN (L1 + 1 + 1))),
              (I ∈ N.rowFamAbove (L1 + 1) ↔ I.image (Fin.cast eC) ∈ N2.rowFamAbove 0) := by
            intro I
            by_cases hL2 : L2 = 0
            · have h1 : N.rowFamAbove (L1 + 1) =
                  ({Finset.univ} : Finset (Finset (Fin (pN (L1 + 1 + 1))))) := by
                simp only [rowFamAbove]
                rw [if_pos (show L1 + 1 + 1 = (L1 + L2 + 1) + 1 by omega)]
              have h2 : N2.rowFamAbove 0 =
                  ({Finset.univ} : Finset (Finset (Fin (N2.p (0 + 1))))) := by
                simp only [rowFamAbove]
                rw [if_pos (show 0 + 1 = L2 + 1 by omega)]
              rw [h1, h2]
              exact hsimg eC I
            · have h1 : N.rowFamAbove (L1 + 1) = admissibleRows (WN (L1 + 1)) (bN (L1 + 1)) := by
                simp only [rowFamAbove]
                rw [if_neg (show ¬ (L1 + 1 + 1 = (L1 + L2 + 1) + 1) by omega)]
              have h2 : N2.rowFamAbove 0 = admissibleRows (N2.W 0) (N2.b 0) := by
                simp only [rowFamAbove]
                rw [if_neg (show ¬ (0 + 1 = L2 + 1) by omega)]
              rw [h1, h2]
              exact hJunc I
          have hneA : ∃ I, I ∈ N.rowFamAbove (L1 + 1) := by
            by_cases hL2 : L2 = 0
            · refine ⟨Finset.univ, ?_⟩
              have h1 : N.rowFamAbove (L1 + 1) =
                  ({Finset.univ} : Finset (Finset (Fin (pN (L1 + 1 + 1))))) := by
                simp only [rowFamAbove]
                rw [if_pos (show L1 + 1 + 1 = (L1 + L2 + 1) + 1 by omega)]
              rw [h1]
              exact Finset.mem_singleton.2 rfl
            · refine ⟨∅, ?_⟩
              have h1 : N.rowFamAbove (L1 + 1) = admissibleRows (WN (L1 + 1)) (bN (L1 + 1)) := by
                simp only [rowFamAbove]
                rw [if_neg (show ¬ (L1 + 1 + 1 = (L1 + L2 + 1) + 1) by omega)]
              rw [h1]
              exact hEmptyAdm _ _ _ _
          have hset1 : {c : ℝ | ∃ I ∈ N.rowFamAbove (L1 + 1), ∃ J ∈ N.rowFam (L1 + 1),
              c = subOpNorm (WN (L1 + 1)) I J}
              = insert 0 {c : ℝ | ∃ I ∈ N.rowFamAbove (L1 + 1),
                c = subOpNorm (WN (L1 + 1)) I Finset.univ} := by
            ext c
            constructor
            · rintro ⟨I, hI, J, hJ, rfl⟩
              by_cases hJ0 : J = ∅
              · refine Set.mem_insert_iff.2 (Or.inl (by rw [hJ0, hsubOp_zeroR]))
              · have hJu : J = Finset.univ := huniv_of_ne (pN (L1 + 1)) hsubjJ J hJ0
                exact Set.mem_insert_iff.2 (Or.inr ⟨I, hI, by rw [hJu]⟩)
            · intro hc
              rcases Set.mem_insert_iff.1 hc with hc0 | ⟨I, hI, hc'⟩
              · obtain ⟨I0, hI0⟩ := hneA
                exact ⟨I0, hI0, ∅, hemptyJ, by rw [hc0, hsubOp_zeroR]⟩
              · exact ⟨I, hI, Finset.univ, hunivJ, hc'⟩
          have hbdT : BddAbove {c : ℝ | ∃ I ∈ N.rowFamAbove (L1 + 1),
              c = subOpNorm (WN (L1 + 1)) I Finset.univ} := by
            have hEq : {c : ℝ | ∃ I ∈ N.rowFamAbove (L1 + 1),
                c = subOpNorm (WN (L1 + 1)) I Finset.univ}
                = ↑((N.rowFamAbove (L1 + 1)).image
                  (fun I => subOpNorm (WN (L1 + 1)) I Finset.univ)) := by
              ext c
              simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
              constructor
              · rintro ⟨I, hI, rfl⟩
                exact ⟨I, hI, rfl⟩
              · rintro ⟨I, hI, rfl⟩
                exact ⟨I, hI, rfl⟩
            rw [hEq]
            exact Finset.bddAbove _
          have hneT : {c : ℝ | ∃ I ∈ N.rowFamAbove (L1 + 1),
              c = subOpNorm (WN (L1 + 1)) I Finset.univ}.Nonempty := by
            obtain ⟨I0, hI0⟩ := hneA
            exact ⟨_, I0, hI0, rfl⟩
          have hnonnegT : ∀ a ∈ {c : ℝ | ∃ I ∈ N.rowFamAbove (L1 + 1),
              c = subOpNorm (WN (L1 + 1)) I Finset.univ}, 0 ≤ a := by
            rintro a ⟨I, hI, rfl⟩
            exact hsubOp_nonneg _ _ _ _ _
          have hstep2 := hfam_congr2 (N2.p (0 + 1)) (N2.p 0) (pN (L1 + 1 + 1))
            (pN (L1 + 1)) eC hJc (N2.W 0) (WN (L1 + 1))
            (N.rowFamAbove (L1 + 1)) (N2.rowFamAbove 0)
            ({Finset.univ} : Finset (Finset (Fin (pN (L1 + 1)))))
            ({Finset.univ} : Finset (Finset (Fin (N2.p 0))))
            (by intro i j; rw [hWc]) hfA (fun J' => hsimg hJc J')
          have hL : sSup {c : ℝ | ∃ I ∈ N.rowFamAbove (L1 + 1),
                c = subOpNorm (WN (L1 + 1)) I Finset.univ}
              = sSup {c : ℝ | ∃ I ∈ N.rowFamAbove (L1 + 1),
                ∃ J ∈ ({Finset.univ} : Finset (Finset (Fin (pN (L1 + 1))))),
                c = subOpNorm (WN (L1 + 1)) I J} := by
            congr 1
            ext c
            constructor
            · rintro ⟨I, hI, hc⟩
              exact ⟨I, hI, Finset.univ, Finset.mem_singleton.2 rfl, hc⟩
            · rintro ⟨I, hI, J, hJ, hc⟩
              rw [Finset.mem_singleton] at hJ
              exact ⟨I, hI, by rw [hc, hJ]⟩
          have hR : N2.ssnpLayer 0 = sSup {c : ℝ | ∃ I ∈ N2.rowFamAbove 0,
                ∃ J ∈ ({Finset.univ} : Finset (Finset (Fin (N2.p 0)))),
                c = subOpNorm (N2.W 0) I J} := rfl
          rw [show N.ssnpLayer (L1 + 1) = sSup {c : ℝ | ∃ I ∈ N.rowFamAbove (L1 + 1),
                ∃ J ∈ N.rowFam (L1 + 1), c = subOpNorm (WN (L1 + 1)) I J} from rfl,
            hset1,
            hsup_insert {c : ℝ | ∃ I ∈ N.rowFamAbove (L1 + 1),
              c = subOpNorm (WN (L1 + 1)) I Finset.univ} hbdT hneT hnonnegT,
            hL, hstep2, ← hR]
        · have hBm : pN (L1 + 1 + 1) = N2.p 1 := by
            rw [hB (L1 + 1 + 1) (by omega)]
            congr 1
            omega
          have emTop : pN ((L1 + 1 + 1) + 1) = N2.p (1 + 1) := by
            rw [hB ((L1 + 1 + 1) + 1) (by omega)]
            congr 1
            omega
          have hWm : ∀ (i : Fin (pN ((L1 + 1 + 1) + 1))) (j : Fin (pN (L1 + 1 + 1))),
              WN (L1 + 1 + 1) i j = N2.W 1 (Fin.cast emTop i) (Fin.cast hBm j) := by
            intro i j
            rw [hWgt (L1 + 1 + 1) (by omega)]
            dsimp only
            rw [hgenW 1 L2 N2 ((L1 + 1 + 1) - L1 - 1) 1 (by omega)]
            rfl
          have hbm : ∀ (i : Fin (pN ((L1 + 1 + 1) + 1))),
              bN (L1 + 1 + 1) i = N2.b 1 (Fin.cast emTop i) := by
            intro i
            rw [hbgt (L1 + 1 + 1) (by omega)]
            dsimp only
            rw [hgenb 1 L2 N2 ((L1 + 1 + 1) - L1 - 1) 1 (by omega)]
            rfl
          have hrwN2 : ∀ (l : ℕ) (h0 : l - 1 + 1 = l) (J' : Finset (Fin (N2.p l))),
              (J' ∈ N2.rowFam l ↔
                J'.image (Fin.cast (congrArg N2.p h0).symm) ∈
                  admissibleRows (N2.W (l - 1)) (N2.b (l - 1))) := by
            intro l h0 J'
            have hNR : N2.rowFam l =
                h0 ▸ (admissibleRows (N2.W (l - 1)) (N2.b (l - 1))) := by
              by_cases hl0 : l = 0
              · subst hl0
                simp at h0
              · simp only [rowFam, dif_neg hl0]
            rw [hNR, hmem_cast h0 N2.p (admissibleRows (N2.W (l - 1)) (N2.b (l - 1))) J']
          have hJcorr : ∀ J : Finset (Fin (pN (L1 + 1 + 1))),
              J ∈ N.rowFam (L1 + 1 + 1) ↔ J.image (Fin.cast hBm) ∈ N2.rowFam 1 := by
            intro J
            have h0N : (L1 + 1 + 1) - 1 + 1 = L1 + 1 + 1 := Nat.sub_add_cancel (by omega)
            have hsub1 : (L1 + 1 + 1) - 1 = L1 + 1 := by omega
            have h02 : (1 : ℕ) - 1 + 1 = 1 := Nat.sub_add_cancel (by omega)
            have hNR : N.rowFam (L1 + 1 + 1) =
                h0N ▸ (admissibleRows (WN ((L1 + 1 + 1) - 1)) (bN ((L1 + 1 + 1) - 1))) := by
              simp only [rowFam, dif_neg (show ¬ (L1 + 1 + 1 = 0) by omega)]
              rfl
            rw [hNR, hmem_cast h0N pN (admissibleRows (WN ((L1 + 1 + 1) - 1))
                (bN ((L1 + 1 + 1) - 1))) J,
              hrwN2 1 h02 (J.image (Fin.cast hBm))]
            have hstep1 : ((J.image (Fin.cast (congrArg pN h0N).symm)) ∈
                admissibleRows (WN ((L1 + 1 + 1) - 1)) (bN ((L1 + 1 + 1) - 1)) ↔
                ((J.image (Fin.cast (congrArg pN h0N).symm)).image
                  (Fin.cast (congrArg (fun m => pN (m + 1)) hsub1))) ∈
                  admissibleRows (WN (L1 + 1)) (bN (L1 + 1))) :=
              hgenAdm d (L1 + L2 + 1) N ((L1 + 1 + 1) - 1) (L1 + 1) hsub1 _
            rw [hstep1, hJunc ((J.image (Fin.cast (congrArg pN h0N).symm)).image
              (Fin.cast (congrArg (fun m => pN (m + 1)) hsub1)))]
            have himg : ((J.image (Fin.cast (congrArg pN h0N).symm)).image
                  (Fin.cast (congrArg (fun m => pN (m + 1)) hsub1))).image (Fin.cast eC)
                = (J.image (Fin.cast hBm)).image (Fin.cast (congrArg N2.p h02).symm) := by
              rw [himgimg, himgimg, himgimg]
              rw [show (fun x : Fin (pN (L1 + 1 + 1)) =>
                    Fin.cast eC (Fin.cast (congrArg (fun m => pN (m + 1)) hsub1)
                      (Fin.cast (congrArg pN h0N).symm x)))
                  = (fun x : Fin (pN (L1 + 1 + 1)) =>
                    Fin.cast (congrArg N2.p h02).symm (Fin.cast hBm x)) from
                funext (fun x => Fin.ext rfl)]
            rw [himg]
          have hAcorr : ∀ I' : Finset (Fin (pN ((L1 + 1 + 1) + 1))),
              I' ∈ N.rowFamAbove (L1 + 1 + 1) ↔
                I'.image (Fin.cast emTop) ∈ N2.rowFamAbove 1 := by
            intro I'
            by_cases hL2 : L2 = 1
            · have h1 : N.rowFamAbove (L1 + 1 + 1) =
                  ({Finset.univ} : Finset (Finset (Fin (pN ((L1 + 1 + 1) + 1))))) := by
                simp only [rowFamAbove]
                rw [if_pos (show (L1 + 1 + 1) + 1 = (L1 + L2 + 1) + 1 by omega)]
              have h2 : N2.rowFamAbove 1 =
                  ({Finset.univ} : Finset (Finset (Fin (N2.p (1 + 1))))) := by
                simp only [rowFamAbove]
                rw [if_pos (show 1 + 1 = L2 + 1 by omega)]
              rw [h1, h2]
              exact hsimg emTop I'
            · have h1 : N.rowFamAbove (L1 + 1 + 1) =
                  admissibleRows (WN (L1 + 1 + 1)) (bN (L1 + 1 + 1)) := by
                simp only [rowFamAbove]
                rw [if_neg (show ¬ ((L1 + 1 + 1) + 1 = (L1 + L2 + 1) + 1) by omega)]
              have h2 : N2.rowFamAbove 1 = admissibleRows (N2.W 1) (N2.b 1) := by
                simp only [rowFamAbove]
                rw [if_neg (show ¬ (1 + 1 = L2 + 1) by omega)]
              rw [h1, h2]
              exact hadm_congr (N2.p (1 + 1)) (N2.p 1) (pN ((L1 + 1 + 1) + 1))
                (pN (L1 + 1 + 1)) emTop hBm (N2.W 1) (N2.b 1)
                (WN (L1 + 1 + 1)) (bN (L1 + 1 + 1)) hWm hbm I'
          show N.ssnpLayer (L1 + 1 + 1) = N2.ssnpLayer 1
          exact hfam_congr2 (N2.p (1 + 1)) (N2.p 1) (pN ((L1 + 1 + 1) + 1))
            (pN (L1 + 1 + 1)) emTop hBm (N2.W 1) (WN (L1 + 1 + 1))
            (N.rowFamAbove (L1 + 1 + 1)) (N2.rowFamAbove 1)
            (N.rowFam (L1 + 1 + 1)) (N2.rowFam 1) hWm hAcorr hJcorr
      · have hBm : pN (L1 + 1 + k) = N2.p ((L1 + 1 + k) - L1 - 1) :=
          hB (L1 + 1 + k) (by omega)
        have emTop : pN ((L1 + 1 + k) + 1) = N2.p (((L1 + 1 + k) - L1 - 1) + 1) := by
          rw [hB ((L1 + 1 + k) + 1) (by omega)]
          congr 1
          omega
        have hWm : ∀ (i : Fin (pN ((L1 + 1 + k) + 1))) (j : Fin (pN (L1 + 1 + k))),
            WN (L1 + 1 + k) i j =
              N2.W ((L1 + 1 + k) - L1 - 1) (Fin.cast emTop i) (Fin.cast hBm j) := by
          intro i j
          rw [hWgt (L1 + 1 + k) (by omega)]
        have hbm : ∀ (i : Fin (pN ((L1 + 1 + k) + 1))),
            bN (L1 + 1 + k) i =
              N2.b ((L1 + 1 + k) - L1 - 1) (Fin.cast emTop i) := by
          intro i
          rw [hbgt (L1 + 1 + k) (by omega)]
        have hJcorr : ∀ J : Finset (Fin (pN (L1 + 1 + k))),
            J ∈ N.rowFam (L1 + 1 + k) ↔
              J.image (Fin.cast hBm) ∈ N2.rowFam ((L1 + 1 + k) - L1 - 1) := by
          intro J
          have h0N : (L1 + 1 + k) - 1 + 1 = L1 + 1 + k := Nat.sub_add_cancel (by omega)
          have h02 : ((L1 + 1 + k) - L1 - 1) - 1 + 1 = (L1 + 1 + k) - L1 - 1 :=
            Nat.sub_add_cancel (by omega)
          have hNR : N.rowFam (L1 + 1 + k) =
              h0N ▸ (admissibleRows (WN ((L1 + 1 + k) - 1)) (bN ((L1 + 1 + k) - 1))) := by
            simp only [rowFam, dif_neg (show ¬ (L1 + 1 + k = 0) by omega)]
            rfl
          have h1R : N2.rowFam ((L1 + 1 + k) - L1 - 1) =
              h02 ▸ (admissibleRows (N2.W (((L1 + 1 + k) - L1 - 1) - 1))
                (N2.b (((L1 + 1 + k) - L1 - 1) - 1))) := by
            simp only [rowFam, dif_neg (show ¬ ((L1 + 1 + k) - L1 - 1 = 0) by omega)]
          rw [hNR, h1R,
            hmem_cast h0N pN (admissibleRows (WN ((L1 + 1 + k) - 1)) (bN ((L1 + 1 + k) - 1))) J,
            hmem_cast h02 N2.p (admissibleRows (N2.W (((L1 + 1 + k) - L1 - 1) - 1))
              (N2.b (((L1 + 1 + k) - L1 - 1) - 1))) (J.image (Fin.cast hBm))]
          have emMid : pN (((L1 + 1 + k) - 1) + 1) =
              N2.p ((((L1 + 1 + k) - L1 - 1) - 1) + 1) := by
            rw [hB (((L1 + 1 + k) - 1) + 1) (by omega)]
            congr 1
            omega
          have epMid : pN ((L1 + 1 + k) - 1) =
              N2.p (((L1 + 1 + k) - L1 - 1) - 1) := by
            rw [hB ((L1 + 1 + k) - 1) (by omega)]
            congr 1
            omega
          have hWfin : ∀ (i : Fin (pN (((L1 + 1 + k) - 1) + 1)))
              (j : Fin (pN ((L1 + 1 + k) - 1))),
              WN ((L1 + 1 + k) - 1) i j =
                N2.W (((L1 + 1 + k) - L1 - 1) - 1) (Fin.cast emMid i)
                  (Fin.cast epMid j) := by
            intro i j
            rw [hWgt ((L1 + 1 + k) - 1) (by omega)]
            dsimp only
            rw [hgenW 1 L2 N2 (((L1 + 1 + k) - 1) - L1 - 1)
              (((L1 + 1 + k) - L1 - 1) - 1) (by omega)]
            rfl
          have hbfin : ∀ (i : Fin (pN (((L1 + 1 + k) - 1) + 1))),
              bN ((L1 + 1 + k) - 1) i =
                N2.b (((L1 + 1 + k) - L1 - 1) - 1) (Fin.cast emMid i) := by
            intro i
            rw [hbgt ((L1 + 1 + k) - 1) (by omega)]
            dsimp only
            rw [hgenb 1 L2 N2 (((L1 + 1 + k) - 1) - L1 - 1)
              (((L1 + 1 + k) - L1 - 1) - 1) (by omega)]
            rfl
          rw [hadm_congr (N2.p ((((L1 + 1 + k) - L1 - 1) - 1) + 1))
            (N2.p (((L1 + 1 + k) - L1 - 1) - 1)) (pN (((L1 + 1 + k) - 1) + 1))
            (pN ((L1 + 1 + k) - 1)) emMid epMid
            (N2.W (((L1 + 1 + k) - L1 - 1) - 1)) (N2.b (((L1 + 1 + k) - L1 - 1) - 1))
            (WN ((L1 + 1 + k) - 1)) (bN ((L1 + 1 + k) - 1)) hWfin hbfin
            (J.image (Fin.cast (congrArg pN h0N).symm))]
          have himg : (J.image (Fin.cast (congrArg pN h0N).symm)).image (Fin.cast emMid)
              = (J.image (Fin.cast hBm)).image (Fin.cast (congrArg N2.p h02).symm) := by
            rw [himgimg, himgimg]
            rw [show (fun x : Fin (pN (L1 + 1 + k)) =>
                  Fin.cast emMid (Fin.cast (congrArg pN h0N).symm x))
                = (fun x : Fin (pN (L1 + 1 + k)) =>
                  Fin.cast (congrArg N2.p h02).symm (Fin.cast hBm x)) from
              funext (fun x => Fin.ext rfl)]
          rw [himg]
        have hAcorr : ∀ I' : Finset (Fin (pN ((L1 + 1 + k) + 1))),
            I' ∈ N.rowFamAbove (L1 + 1 + k) ↔
              I'.image (Fin.cast emTop) ∈ N2.rowFamAbove ((L1 + 1 + k) - L1 - 1) := by
          intro I'
          by_cases hkL : k = L2
          · have h1 : N.rowFamAbove (L1 + 1 + k) =
                ({Finset.univ} : Finset (Finset (Fin (pN ((L1 + 1 + k) + 1))))) := by
              simp only [rowFamAbove]
              rw [if_pos (show (L1 + 1 + k) + 1 = (L1 + L2 + 1) + 1 by omega)]
            have h2 : N2.rowFamAbove ((L1 + 1 + k) - L1 - 1) =
                ({Finset.univ} :
                  Finset (Finset (Fin (N2.p (((L1 + 1 + k) - L1 - 1) + 1))))) := by
              simp only [rowFamAbove]
              rw [if_pos (show ((L1 + 1 + k) - L1 - 1) + 1 = L2 + 1 by omega)]
            rw [h1, h2]
            exact hsimg emTop I'
          · have h1 : N.rowFamAbove (L1 + 1 + k) =
                admissibleRows (WN (L1 + 1 + k)) (bN (L1 + 1 + k)) := by
              simp only [rowFamAbove]
              rw [if_neg (show ¬ ((L1 + 1 + k) + 1 = (L1 + L2 + 1) + 1) by omega)]
            have h2 : N2.rowFamAbove ((L1 + 1 + k) - L1 - 1) =
                admissibleRows (N2.W ((L1 + 1 + k) - L1 - 1))
                  (N2.b ((L1 + 1 + k) - L1 - 1)) := by
              simp only [rowFamAbove]
              rw [if_neg (show ¬ (((L1 + 1 + k) - L1 - 1) + 1 = L2 + 1) by omega)]
            rw [h1, h2]
            exact hadm_congr (N2.p (((L1 + 1 + k) - L1 - 1) + 1))
              (N2.p ((L1 + 1 + k) - L1 - 1)) (pN ((L1 + 1 + k) + 1))
              (pN (L1 + 1 + k)) emTop hBm (N2.W ((L1 + 1 + k) - L1 - 1))
              (N2.b ((L1 + 1 + k) - L1 - 1)) (WN (L1 + 1 + k)) (bN (L1 + 1 + k))
              hWm hbm I'
        have key : N.ssnpLayer (L1 + 1 + k) =
            N2.ssnpLayer ((L1 + 1 + k) - L1 - 1) := by
          show sSup {c : ℝ | ∃ I ∈ N.rowFamAbove (L1 + 1 + k),
              ∃ J ∈ N.rowFam (L1 + 1 + k), c = subOpNorm (N.W (L1 + 1 + k)) I J}
            = sSup {c : ℝ | ∃ I ∈ N2.rowFamAbove ((L1 + 1 + k) - L1 - 1),
              ∃ J ∈ N2.rowFam ((L1 + 1 + k) - L1 - 1),
              c = subOpNorm (N2.W ((L1 + 1 + k) - L1 - 1)) I J}
          exact hfam_congr2 (N2.p (((L1 + 1 + k) - L1 - 1) + 1))
            (N2.p ((L1 + 1 + k) - L1 - 1)) (pN ((L1 + 1 + k) + 1)) (pN (L1 + 1 + k))
            emTop hBm (N2.W ((L1 + 1 + k) - L1 - 1)) (WN (L1 + 1 + k))
            (N.rowFamAbove (L1 + 1 + k)) (N2.rowFamAbove ((L1 + 1 + k) - L1 - 1))
            (N.rowFam (L1 + 1 + k)) (N2.rowFam ((L1 + 1 + k) - L1 - 1))
            hWm hAcorr hJcorr
        rw [key, hssnp_shift 1 L2 N2 ((L1 + 1 + k) - L1 - 1) k (by omega)]
    have hrho : N.rho = N1.rho * N2.rho := by
      show (∏ l ∈ Finset.range ((L1 + L2 + 1) + 1), N.ssnpLayer l)
        = (∏ l ∈ Finset.range (L1 + 1), N1.ssnpLayer l) *
          (∏ l ∈ Finset.range (L2 + 1), N2.ssnpLayer l)
      rw [show (L1 + L2 + 1) + 1 = (L1 + 1) + (L2 + 1) from by omega,
        Finset.prod_range_add]
      rw [Finset.prod_congr rfl (fun l hl => hL1 l (by rw [Finset.mem_range] at hl; omega)),
        Finset.prod_congr rfl (fun k _ => hL2 k)]
    rw [hrho, mul_comm]
  /- @proof-region region.target-node.session.87427bab6b860c9a end -/

end

end Statlib.Imported

