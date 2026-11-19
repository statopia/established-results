import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1750918084_db3dbc4f_c052b1fa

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
theorem statopia_math_node_376297136_5b5861d9 : ∀ (d : ℕ) (hd : 2 ≤ d)
    (Dp : ℕ) (bp : ℕ → ℝ) (Tp : LNN.FNNRep d Dp) (Gp : ℝ)
    (hwidth : Tp.width ≤ 10 * d)
    (hbp_nonneg : ∀ l ∈ Finset.range (Dp + 1), 0 ≤ bp l)
    (hbp_ssnp : ∀ l ∈ Finset.range (Dp + 1), Tp.ssnpLayer l ≤ bp l)
    (hbp_prod : (∏ l ∈ Finset.range (Dp + 1), bp l) ≤ Gp),
    ∃ b : ℕ → ℝ,
      (∀ l ∈ Finset.range (Dp + 2), 0 ≤ b l) ∧
      (∏ l ∈ Finset.range (Dp + 2), b l) ≤ Gp ∧
      ∀ eps : Fin d → Fin 2, ∃ T : LNN.FNNRep d (Dp + 1),
        T.width ≤ 11 * d ∧
        (∀ l ∈ Finset.range (Dp + 2), T.ssnpLayer l ≤ b l) ∧
        LNN.supNormOn (LNN.cube d)
            (fun x => T.toFun x - ∏ j : Fin d, max 0 (1 - |x j - Statlib.Imported.epsVal eps j|)) ≤
          LNN.supNormOn (LNN.cube d)
            (fun z => Tp.toFun z - ∏ j : Fin d, z j) := by
  /- @proof-region region.target-node.session.40f89b3b8c0a72ed begin -/
  intro d hd Dp bp Tp Gp hwidth hbp_nonneg hbp_ssnp hbp_prod
  refine ⟨fun l => if l = 0 then 1 else bp (l - 1), ?_, ?_, ?_⟩
  · intro l hl
    cases l with
    | zero => simp
    | succ k =>
      have hl' : k ∈ Finset.range (Dp + 1) := by
        simp only [Finset.mem_range] at hl ⊢
        omega
      simpa using hbp_nonneg k hl'
  · have hf : ∀ k : ℕ, (if k + 1 = 0 then (1:ℝ) else bp (k + 1 - 1)) = bp k := by
      intro k
      simp
    have hstep : (∏ k ∈ Finset.range (Dp + 1), (if k + 1 = 0 then (1:ℝ) else bp (k + 1 - 1)))
        = ∏ k ∈ Finset.range (Dp + 1), bp k :=
      Finset.prod_congr rfl (fun k _ => hf k)
    have hmain := Finset.prod_range_succ'
      (fun l : ℕ => if l = 0 then (1:ℝ) else bp (l - 1)) (Dp + 1)
    rw [show Finset.range (Dp + 2) = Finset.range (Dp + 1 + 1) from rfl, hmain, hstep]
    simpa using hbp_prod
  · intro eps
    classical
    let Np : ℕ → ℕ := fun l => if l = 0 then d else Tp.p (l - 1)
    let c : Fin (Tp.p 0) → Fin d := Fin.cast Tp.hp_zero
    let NW : ∀ l : ℕ, Matrix (Fin (Np (l + 1))) (Fin (Np l)) ℝ := fun l =>
      match l with
      | 0 => fun i j =>
          if c i = j then (if eps (c i) = 1 then (1:ℝ) else -1) else 0
      | (k + 1) => Tp.W k
    let Nb : ∀ l : ℕ, Fin (Np (l + 1)) → ℝ := fun l =>
      match l with
      | 0 => fun i => if eps (c i) = 1 then 0 else 1
      | (k + 1) => Tp.b k
    let N : LNN.FNNRep d (Dp + 1) :=
      { p := Np
        hp_pos := by
          intro l hl
          cases l with
          | zero => show (1:ℕ) ≤ d; omega
          | succ k => exact Tp.hp_pos k (by omega)
        hp_zero := rfl
        hp_last := by
          show (if (Dp + 1) + 1 = 0 then d else Tp.p ((Dp + 1) + 1 - 1)) = 1
          rw [if_neg (by omega)]
          exact Tp.hp_last
        W := NW
        b := Nb }
    have hW0 : ∀ (i : Fin (Tp.p 0)) (j : Fin d),
        N.W 0 i j = if c i = j then (if eps (c i) = 1 then (1:ℝ) else -1) else 0 :=
      fun i j => rfl
    have hb0 : ∀ i : Fin (Tp.p 0), N.b 0 i = if eps (c i) = 1 then 0 else 1 := fun i => rfl
    have hmul : ∀ (x : Fin d → ℝ) (i : Fin (Tp.p 0)),
        Matrix.mulVec (N.W 0) x i
          = (if eps (c i) = 1 then (1:ℝ) else -1) * x (c i) := by
      intro x i
      have hs : Matrix.mulVec (N.W 0) x i
          = ∑ j, (if c i = j then (if eps (c i) = 1 then (1:ℝ) else -1) else 0) * x j := rfl
      rw [hs]
      simp
    have hval : ∀ i : Fin (Tp.p 0),
        epsVal eps (c i) = (if eps (c i) = 1 then (1:ℝ) else 0) := by
      intro i
      show ((eps (c i) : ℕ) : ℝ) = (if eps (c i) = 1 then (1:ℝ) else 0)
      by_cases h : eps (c i) = 1
      · rw [if_pos h, h]
        norm_num
      · have hlt : ((eps (c i) : ℕ)) < 2 := (eps (c i)).isLt
        have hv : ((eps (c i) : ℕ)) ≠ 1 := by
          intro hh
          exact h (Fin.ext (by simpa using hh))
        have hz : ((eps (c i) : ℕ)) = 0 := by omega
        rw [if_neg h, hz]
        norm_num
    have htent : ∀ (x : Fin d → ℝ) (i : Fin (Tp.p 0)), 0 ≤ x (c i) → x (c i) ≤ 1 →
        max (Matrix.mulVec (N.W 0) x i + N.b 0 i) 0
          = max 0 (1 - |x (c i) - epsVal eps (c i)|) := by
      intro x i h0 h1
      rw [hmul x i, hb0 i, hval i]
      by_cases h : eps (c i) = 1
      · rw [if_pos h, if_pos h, if_pos h, one_mul, add_zero]
        have habs : |x (c i) - 1| = 1 - x (c i) := by
          rw [abs_of_nonpos (by linarith : x (c i) - 1 ≤ 0)]
          ring
        rw [habs]
        have hh : (1:ℝ) - (1 - x (c i)) = x (c i) := by ring
        rw [hh]
        exact max_comm _ _
      · rw [if_neg h, if_neg h, if_neg h, sub_zero, abs_of_nonneg h0]
        have hL : (-1:ℝ) * x (c i) + 1 = 1 - x (c i) := by ring
        rw [hL, max_eq_left (by linarith), max_eq_right (by linarith)]
    have hcast : ∀ a : Fin d, c (Fin.cast Tp.hp_zero.symm a) = a := fun a => Fin.ext rfl
    have hztent : ∀ (x : Fin d → ℝ) (a : Fin d), 0 ≤ x a → x a ≤ 1 →
        (N.evalAux 1 x) (Fin.cast Tp.hp_zero.symm a)
          = max 0 (1 - |x a - epsVal eps a|) := by
      intro x a h0 h1
      have hx : x (c (Fin.cast Tp.hp_zero.symm a)) = x a := by rw [hcast a]
      have he : epsVal eps (c (Fin.cast Tp.hp_zero.symm a)) = epsVal eps a := by rw [hcast a]
      have hgoal := htent x (Fin.cast Tp.hp_zero.symm a) (by rwa [hx]) (by rwa [hx])
      rw [hx, he] at hgoal
      show max (Matrix.mulVec (N.W 0) x (Fin.cast Tp.hp_zero.symm a)
          + N.b 0 (Fin.cast Tp.hp_zero.symm a)) 0 = max 0 (1 - |x a - epsVal eps a|)
      exact hgoal
    have hcube : ∀ x : Fin d → ℝ, x ∈ LNN.cube d →
        (fun a => (N.evalAux 1 x) (Fin.cast Tp.hp_zero.symm a)) ∈ LNN.cube d := by
      intro x hx
      have hxI : ∀ a : Fin d, 0 ≤ x a ∧ x a ≤ 1 := by
        intro a
        have h := hx
        simp only [LNN.cube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc] at h
        exact h a
      simp only [LNN.cube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
      intro a
      rw [hztent x a (hxI a).1 (hxI a).2]
      exact ⟨le_max_left 0 _, max_le zero_le_one (by linarith [abs_nonneg (x a - epsVal eps a)])⟩
    refine ⟨N, ?_, ?_, ?_⟩
    · have hle : ∀ l ∈ Finset.range ((Dp + 1) + 2), N.p l ≤ 11 * d := by
        intro l hl
        cases l with
        | zero => show d ≤ 11 * d; omega
        | succ k =>
          have hk : k ∈ Finset.range (Dp + 2) := by
            simp only [Finset.mem_range] at hl ⊢
            omega
          have h1 : Tp.p k ≤ Tp.width := Finset.le_sup (f := fun l => Tp.p l) hk
          show Tp.p k ≤ 11 * d
          omega
      exact Finset.sup_le hle
    · intro l hl
      have htentb : ∀ I : Finset (Fin (N.p 1)),
          subOpNorm (N.W 0) I Finset.univ ≤ 1 := by
        intro I
        show sSup ((fun x : Fin d → ℝ =>
            Real.sqrt (∑ i ∈ I, (Matrix.mulVec (N.W 0) x i) ^ 2)) ''
          {x : Fin d → ℝ | (∑ j ∈ Finset.univ, (x j) ^ 2) ≤ 1 ∧
            ∀ j, j ∉ Finset.univ → x j = 0}) ≤ 1
        refine Real.sSup_le ?_ (by norm_num)
        rintro e ⟨x, hx, rfl⟩
        have hx1 : (∑ j ∈ Finset.univ, (x j) ^ 2) ≤ 1 := hx.1
        have hsq : (∑ i ∈ I, (Matrix.mulVec (N.W 0) x i) ^ 2) = ∑ i ∈ I, (x (c i)) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hmul x i, mul_pow]
          have hs : (if eps (c i) = 1 then (1:ℝ) else -1) ^ 2 = 1 := by
            by_cases h : eps (c i) = 1
            · rw [if_pos h]
              norm_num
            · rw [if_neg h]
              norm_num
          rw [hs, one_mul]
        show Real.sqrt (∑ i ∈ I, (Matrix.mulVec (N.W 0) x i) ^ 2) ≤ 1
        rw [hsq]
        have hbound : (∑ i ∈ I, (x (c i)) ^ 2) ≤ 1 := by
          have hinj : ∀ i ∈ I, ∀ i' ∈ I, c i = c i' → i = i' := by
            intro i _ i' _ h
            exact Fin.ext (by simpa using congrArg Fin.val h)
          have hstep : (∑ j ∈ I.image c, (x j) ^ 2) = ∑ i ∈ I, (x (c i)) ^ 2 := by
            refine Finset.sum_image ?_
            intro i hi i' hi' h
            exact hinj i hi i' hi' h
          rw [← hstep]
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ (I.image c)) ?_) hx1
          intro j _ _
          exact sq_nonneg (x j)
        calc Real.sqrt (∑ i ∈ I, (x (c i)) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hbound
          _ = 1 := Real.sqrt_one
      cases l with
      | zero =>
        show sSup {cc : ℝ | ∃ I ∈ N.rowFamAbove 0, ∃ J ∈ N.rowFam 0,
          cc = subOpNorm (N.W 0) I J} ≤ (if (0:ℕ) = 0 then 1 else bp (0 - 1))
        rw [if_pos rfl]
        refine Real.sSup_le ?_ (by norm_num)
        rintro e ⟨I, hI, J, hJ, rfl⟩
        have hJ' : J = Finset.univ := by simpa [rowFam] using hJ
        rw [hJ']
        exact htentb I
      | succ k =>
        have hrowFam_succ : ∀ (dd LL : ℕ) (M : LNN.FNNRep dd LL) (j : ℕ),
            M.rowFam (j + 1) =
              (admissibleRows (M.W j) (M.b j) : Finset (Finset (Fin (M.p (j + 1))))) := by
          intro dd LL M j
          rw [rowFam, dif_neg (Nat.succ_ne_zero j)]
          have key : ∀ (e : (j + 1) - 1 + 1 = j + 1),
              (e ▸ (admissibleRows (M.W ((j + 1) - 1)) (M.b ((j + 1) - 1))) :
                Finset (Finset (Fin (M.p (j + 1))))) =
              (admissibleRows (M.W j) (M.b j) : Finset (Finset (Fin (M.p (j + 1))))) := by
            intro e
            cases e
            rfl
          exact key (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Nat.succ_ne_zero j)))
        have hmem : ∀ (m p : ℕ) (W : Matrix (Fin m) (Fin p) ℝ) (I : Finset (Fin m))
            (J : Finset (Fin p)) (x : Fin p → ℝ), (∑ j ∈ J, (x j) ^ 2) ≤ 1 →
            (∀ j, j ∉ J → x j = 0) →
            Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2) ≤
              Real.sqrt (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, (W i j) ^ 2) := by
          intro m p W I J x hx1 hx2
          have hxU : (∑ j ∈ Finset.univ, (x j) ^ 2) ≤ 1 := by
            rw [← Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => by rw [hx2 j hj]; ring)]
            exact hx1
          have hrow : ∀ i, ((Matrix.mulVec W x) i) ^ 2 ≤ ∑ j ∈ Finset.univ, (W i j) ^ 2 := by
            intro i
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
              (fun j => W i j) (fun j => x j)
            have hmv : (Matrix.mulVec W x) i = ∑ j, W i j * x j := rfl
            rw [hmv]
            calc (∑ j, W i j * x j) ^ 2
                ≤ (∑ j, (W i j) ^ 2) * (∑ j, (x j) ^ 2) := hcs
              _ ≤ (∑ j, (W i j) ^ 2) * 1 :=
                  mul_le_mul_of_nonneg_left hxU (Finset.sum_nonneg (fun j _ => sq_nonneg (W i j)))
              _ = ∑ j, (W i j) ^ 2 := mul_one _
          have h1 : (∑ i ∈ I, ((Matrix.mulVec W x) i) ^ 2) ≤
              ∑ i ∈ Finset.univ, ((Matrix.mulVec W x) i) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ => sq_nonneg _)
          have h2 : (∑ i ∈ Finset.univ, ((Matrix.mulVec W x) i) ^ 2) ≤
              ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, (W i j) ^ 2 :=
            Finset.sum_le_sum (fun i _ => hrow i)
          exact Real.sqrt_le_sqrt (le_trans h1 h2)
        have hBdd : ∀ (m p : ℕ) (W : Matrix (Fin m) (Fin p) ℝ) (I : Finset (Fin m))
            (J : Finset (Fin p)),
            BddAbove ((fun x : Fin p → ℝ => Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2)) ''
              {x : Fin p → ℝ | (∑ j ∈ J, (x j) ^ 2) ≤ 1 ∧ ∀ j, j ∉ J → x j = 0}) := by
          intro m p W I J
          refine ⟨Real.sqrt (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, (W i j) ^ 2), ?_⟩
          rintro e ⟨x, hx, rfl⟩
          exact hmem m p W I J x hx.1 hx.2
        have hmono : ∀ (m p : ℕ) (W : Matrix (Fin m) (Fin p) ℝ) (I : Finset (Fin m))
            (J : Finset (Fin p)), subOpNorm W I J ≤ subOpNorm W I Finset.univ := by
          intro m p W I J
          refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
          · rintro e ⟨x, hx, rfl⟩
            have hxU : (∑ j ∈ Finset.univ, (x j) ^ 2) ≤ 1 := by
              rw [← Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => by rw [hx.2 j hj]; ring)]
              exact hx.1
            exact le_csSup (hBdd m p W I Finset.univ)
              ⟨x, ⟨hxU, fun j hj => absurd (Finset.mem_univ j) hj⟩, rfl⟩
          · rintro e ⟨x, hx, rfl⟩
            exact Real.sqrt_nonneg _
        have hboundC : ∀ (m p : ℕ) (W : Matrix (Fin m) (Fin p) ℝ) (I : Finset (Fin m))
            (J : Finset (Fin p)),
            subOpNorm W I J ≤ Real.sqrt (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, (W i j) ^ 2) := by
          intro m p W I J
          refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
          rintro e ⟨x, hx, rfl⟩
          exact hmem m p W I J x hx.1 hx.2
        have hBddS : ∀ (j : ℕ), BddAbove {cc : ℝ | ∃ I ∈ Tp.rowFamAbove j, ∃ J ∈ Tp.rowFam j,
            cc = subOpNorm (Tp.W j) I J} := by
          intro j
          refine ⟨Real.sqrt (∑ i ∈ Finset.univ, ∑ l ∈ Finset.univ, (Tp.W j i l) ^ 2), ?_⟩
          rintro cc ⟨I, _, J, _, rfl⟩
          exact hboundC (Tp.p (j + 1)) (Tp.p j) (Tp.W j) I J
        have hrowFamAbove_eq : ∀ (j : ℕ),
            (N.rowFamAbove (j + 1) : Finset (Finset (Fin (Tp.p (j + 1))))) = Tp.rowFamAbove j := by
          intro j
          by_cases hc : j + 1 = Dp + 1
          · have hc' : (j + 1) + 1 = (Dp + 1) + 1 := by rw [hc]
            show (if (j + 1) + 1 = (Dp + 1) + 1 then {Finset.univ}
                else admissibleRows (N.W (j + 1)) (N.b (j + 1)))
              = (if j + 1 = Dp + 1 then {Finset.univ} else admissibleRows (Tp.W j) (Tp.b j))
            rw [if_pos hc, if_pos hc']
          · have hc' : ¬ ((j + 1) + 1 = (Dp + 1) + 1) := by omega
            show (if (j + 1) + 1 = (Dp + 1) + 1 then {Finset.univ}
                else admissibleRows (N.W (j + 1)) (N.b (j + 1)))
              = (if j + 1 = Dp + 1 then {Finset.univ} else admissibleRows (Tp.W j) (Tp.b j))
            rw [if_neg hc, if_neg hc']
        have hl' : k + 1 < Dp + 2 := by simpa using hl
        show N.ssnpLayer (k + 1) ≤ (if k + 1 = 0 then (1:ℝ) else bp (k + 1 - 1))
        rw [if_neg (Nat.succ_ne_zero k)]
        show N.ssnpLayer (k + 1) ≤ bp k
        show sSup {cc : ℝ | ∃ I ∈ N.rowFamAbove (k + 1), ∃ J ∈ N.rowFam (k + 1),
          cc = subOpNorm (N.W (k + 1)) I J} ≤ bp k
        refine Real.sSup_le ?_ ?_
        · rintro e ⟨I, hI, J, hJ, rfl⟩
          show subOpNorm (Tp.W k) I J ≤ bp k
          cases k with
          | zero =>
            have hI' : I ∈ Tp.rowFamAbove 0 := by
              rw [← hrowFamAbove_eq 0]
              exact hI
            have huniv : Finset.univ ∈ Tp.rowFam 0 := by simp [rowFam]
            have step2 : subOpNorm (Tp.W 0) I Finset.univ ≤ Tp.ssnpLayer 0 :=
              le_csSup (hBddS 0) ⟨I, hI', Finset.univ, huniv, rfl⟩
            refine le_trans (hmono (Tp.p 1) (Tp.p 0) (Tp.W 0) I J) (le_trans step2 ?_)
            exact hbp_ssnp 0 (by simp only [Finset.mem_range]; omega)
          | succ j =>
            have hI' : I ∈ Tp.rowFamAbove (j + 1) := by
              rw [← hrowFamAbove_eq (j + 1)]
              exact hI
            have hJ'' : J ∈ N.rowFam ((j + 1) + 1) := hJ
            have hJ' : J ∈ Tp.rowFam (j + 1) := by
              rw [hrowFam_succ d Dp Tp j]
              rw [hrowFam_succ d (Dp + 1) N (j + 1)] at hJ''
              exact hJ''
            refine le_trans (le_csSup (hBddS (j + 1)) ⟨I, hI', J, hJ', rfl⟩) ?_
            exact hbp_ssnp (j + 1) (by simp only [Finset.mem_range]; omega)
        · exact hbp_nonneg k (by simp only [Finset.mem_range]; omega)
    · have hcomp : ∀ (k : ℕ) (x : Fin d → ℝ),
          N.evalAux (k + 1) x = Tp.evalAux k (N.evalAux 1 x) := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x
          funext i
          show max (Matrix.mulVec (N.W (k + 1)) (N.evalAux (k + 1) x) i + N.b (k + 1) i) 0
            = max (Matrix.mulVec (Tp.W k) (Tp.evalAux k (N.evalAux 1 x)) i + Tp.b k i) 0
          rw [ih x]
      have htofun : ∀ x : Fin d → ℝ,
          N.toFun x = Tp.toFun (fun a => (N.evalAux 1 x) (Fin.cast Tp.hp_zero.symm a)) := by
        intro x
        have hxe : (fun j : Fin (N.p 0) => x (Fin.cast N.hp_zero j)) = x := rfl
        have hfac : (fun j : Fin (Tp.p 0) =>
            (N.evalAux 1 x) (Fin.cast Tp.hp_zero.symm (Fin.cast Tp.hp_zero j))) = N.evalAux 1 x := by
          funext j
          rw [show Fin.cast Tp.hp_zero.symm (Fin.cast Tp.hp_zero j) = j from Fin.ext rfl]
        have hidx : (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (N.hp_pos ((Dp + 1) + 1) le_rfl)⟩ :
              Fin (N.p ((Dp + 1) + 1)))
            = (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Tp.hp_pos (Dp + 1) le_rfl)⟩ :
              Fin (Tp.p (Dp + 1))) := Fin.ext rfl
        simp only [toFun]
        rw [hxe, hcomp Dp x, hfac, hidx]
      have hprod : ∀ x : Fin d → ℝ, x ∈ LNN.cube d →
          (∏ j : Fin d, (fun a => (N.evalAux 1 x) (Fin.cast Tp.hp_zero.symm a)) j)
            = ∏ j : Fin d, max 0 (1 - |x j - epsVal eps j|) := by
        intro x hx
        have hxI : ∀ a : Fin d, 0 ≤ x a ∧ x a ≤ 1 := by
          intro a
          have h := hx
          simp only [LNN.cube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc] at h
          exact h a
        refine Finset.prod_congr rfl ?_
        intro j _
        exact hztent x j (hxI j).1 (hxI j).2
      show sSup ((fun x : Fin d → ℝ =>
          |N.toFun x - ∏ j : Fin d, max 0 (1 - |x j - epsVal eps j|)|) '' LNN.cube d)
          ≤ sSup ((fun z : Fin d → ℝ => |Tp.toFun z - ∏ j : Fin d, z j|) '' LNN.cube d)
      refine Real.sSup_le ?_ ?_
      · rintro y ⟨x, hx, rfl⟩
        have hzc : (fun a => (N.evalAux 1 x) (Fin.cast Tp.hp_zero.symm a)) ∈ LNN.cube d := hcube x hx
        show |N.toFun x - ∏ j : Fin d, max 0 (1 - |x j - epsVal eps j|)|
            ≤ sSup ((fun z : Fin d → ℝ => |Tp.toFun z - ∏ j : Fin d, z j|) '' LNN.cube d)
        rw [htofun x, ← hprod x hx]
        exact le_csSup (statopia_math_node_1750918084_db3dbc4f d Dp Tp) ⟨_, hzc, rfl⟩
      · refine Real.sSup_nonneg ?_
        rintro y ⟨z, hz, rfl⟩
        exact abs_nonneg _
  /- @proof-region region.target-node.session.40f89b3b8c0a72ed end -/

end

end Statlib.Imported

