import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1473930285_81eec7d7_94e9f955
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_536651873_64565cb9_a7674424

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_3957089184_849d6482 : ∀ (ns d D : ℕ) (N : Net d D) (E : ℕ) (cont : Net ns E)
    (P mu : ℝ) (I0 : Finset (Finset (Fin d)))
    (hmu : 0 < mu) (hP : 0 ≤ P) (hNr : 0 < Net.rhoAux N I0)
    (hcont : ∀ I : Finset (Finset (Fin ns)), Net.rhoAux cont I ≤ P),
    ∃ A : Net (ns + d) (E + D + 1),
      Net.width A ≤ max (Net.width cont) (ns + Net.width N) ∧
      (∀ J : Finset (Finset (Fin (ns + d))),
        (∀ K ∈ J,
            (K.filter (fun c : Fin (ns + d) => ns ≤ (c : ℕ))).attach.image
              (fun c =>
                (⟨(c.1 : ℕ) - ns,
                  by have h1 := c.1.isLt; have h2 := (Finset.mem_filter.mp c.2).2; omega⟩ : Fin d))
              ∈ I0) →
          Net.rhoAux A J ≤ Real.sqrt (1 + (Net.rhoAux N I0 / mu) ^ 2) * P) ∧
      (∀ (hns : 0 < ns) (y : Fin (ns + d) → ℝ) (v : ℝ),
        (∀ k : Fin ns, 0 ≤ y (Fin.castAdd d k)) →
        0 ≤ y (Fin.castAdd d (⟨0, hns⟩ : Fin ns)) + v →
        Net.eval N (fun j : Fin d => y (Fin.natAdd ns j) / mu) = v →
        Net.eval A y =
          Net.eval cont (fun k : Fin ns =>
            if k = (⟨0, hns⟩ : Fin ns) then y (Fin.castAdd d (⟨0, hns⟩ : Fin ns)) + v
            else y (Fin.castAdd d k))) := by
  /- @proof-region region.target-node.session.3bac73ea81fef0d3 begin -/
  classical
  have hOpNN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (W : Matrix ι κ ℝ),
      0 ≤ opNormSpectral W := by
    intro ι κ _ _ W
    refine Real.sSup_nonneg ?_
    rintro c ⟨x, hx, rfl⟩
    exact Real.sqrt_nonneg _
  have hSsNN : ∀ {nrows ncols : ℕ} (Irows : Finset (Finset (Fin nrows)))
      (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
      0 ≤ ssnpNorm Irows Jcols W := by
    intro nrows ncols Irows Jcols W
    refine Real.sSup_nonneg ?_
    rintro c ⟨I, hI, J, hJ, rfl⟩
    exact hOpNN (W := W.submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J => (j : Fin ncols)))
  have hRhoNN : ∀ {d D : ℕ} (N : Net d D) (I0 : Finset (Finset (Fin d))), 0 ≤ N.rhoAux I0 := by
    intro d D N
    induction N with
    | base d W b =>
      intro I0
      exact hSsNN _ _ _
    | step m W b rest ih =>
      intro I0
      exact mul_nonneg (hSsNN _ _ _) (ih _)
  have hz : Real.sqrt 0 = 0 := by
    have h : Real.sqrt 0 = Real.sqrt ((0 : ℝ) ^ 2) := by
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num]
    rw [h, Real.sqrt_sq_eq_abs]
    simp
  have hSwap : ∀ {ncols : ℕ} (W : Matrix (Fin 1) (Fin ncols) ℝ) (b : Fin 1 → ℝ)
      (Jcols : Finset (Finset (Fin ncols))),
      ssnpNorm (admissibleIdx W b) Jcols W
        ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} Jcols W := by
    intro ncols W b Jcols
    have hAdm : admissibleIdx W b = (Finset.univ : Finset (Fin 1)).powerset := by
      simp only [admissibleIdx]
      exact Finset.filter_true_of_mem
        (fun I hI i hi j hj hij => absurd (Subsingleton.elim i j) hij)
    let T : Set ℝ := {c : ℝ | ∃ I ∈ ({Finset.univ} : Finset (Finset (Fin 1))),
      ∃ J ∈ Jcols, c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin 1))
        (fun j : ↥J => (j : Fin ncols)))}
    let S : Set ℝ := {c : ℝ | ∃ I ∈ (Finset.univ : Finset (Fin 1)).powerset,
      ∃ J ∈ Jcols, c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin 1))
        (fun j : ↥J => (j : Fin ncols)))}
    have hmain : sSup S ≤ sSup T := by
      by_cases hbdd : BddAbove T
      · have hnn : 0 ≤ sSup T := Real.sSup_nonneg (by
          rintro c ⟨I, hI, J, hJ, rfl⟩
          exact hOpNN _)
        refine Real.sSup_le ?_ hnn
        rintro c ⟨I, hI, J, hJ, rfl⟩
        by_cases hI0 : I = ∅
        · subst hI0
          haveI : IsEmpty ↥(∅ : Finset (Fin 1)) := ⟨fun i => absurd i.2 (Finset.notMem_empty _)⟩
          have hzero : opNormSpectral (W.submatrix (fun i : ↥(∅ : Finset (Fin 1)) => (i : Fin 1))
              (fun j : ↥J => (j : Fin ncols))) ≤ 0 := by
            refine Real.sSup_le ?_ (le_refl 0)
            rintro c' ⟨x, hx, rfl⟩
            have hsum0 : (∑ i : ↥(∅ : Finset (Fin 1)), (∑ j : ↥J,
                W.submatrix (fun i : ↥(∅ : Finset (Fin 1)) => (i : Fin 1))
                  (fun j : ↥J => (j : Fin ncols)) i j * x j) ^ 2) = 0 := by
              refine Finset.sum_eq_zero (fun i _ => ?_)
              exact absurd i.2 (Finset.notMem_empty _)
            simp [hsum0, hz]
          linarith
        · have hIu : I = Finset.univ := by
            refine Finset.eq_univ_of_forall (fun y => ?_)
            obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hI0
            have hyx : y = x := Subsingleton.elim y x
            rw [hyx]
            exact hx
          rw [hIu]
          exact le_csSup hbdd ⟨Finset.univ, Finset.mem_singleton_self _, J, hJ, rfl⟩
      · have hnotbig : ¬ BddAbove S := by
          intro hbig
          refine hbdd (hbig.mono ?_)
          rintro c ⟨I, hI, J, hJ, hc⟩
          exact ⟨I, Finset.mem_powerset.mpr (fun x _ => Finset.mem_univ x), J, hJ, hc⟩
        rw [Real.sSup_of_not_bddAbove hnotbig, Real.sSup_of_not_bddAbove hbdd]
    rw [hAdm]
    exact hmain
  intro ns d D N
  induction N with
  | base d W b =>
    intro E cont P mu I0 hmu hP hN hcont
    have hR : (Net.base d W b).rhoAux I0
        = ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W := rfl
    rw [hR] at hN ⊢
    let Rw : Matrix (Fin ns) (Fin (ns + d)) ℝ :=
      Matrix.of fun (r : Fin ns) (c : Fin (ns + d)) =>
        if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
        else if (r : ℕ) = 0 then (1 / mu) * W 0 ⟨(c : ℕ) - ns, by
          have hc := c.isLt
          omega⟩
        else 0
    let bw : Fin ns → ℝ := fun (r : Fin ns) => if (r : ℕ) = 0 then b 0 else 0
    refine ⟨Net.step ns Rw bw cont, ?_, ?_, ?_⟩
    · show max (ns + d) cont.width ≤ max cont.width (ns + max d 1)
      refine max_le ?_ ?_
      · have h1 : d ≤ max d 1 := le_max_left d 1
        exact le_trans (by omega : ns + d ≤ ns + max d 1) (le_max_right _ _)
      · exact le_max_left _ _
    · intro J hJ
      have hcl : ssnpNorm (admissibleIdx Rw bw) J Rw
          ≤ Real.sqrt (1 + (ssnpNorm
              (admissibleIdx (Matrix.of fun (r : Fin 1) (s : Fin d) => (1 / mu) * W r s) b) I0
              (Matrix.of fun (r : Fin 1) (s : Fin d) => (1 / mu) * W r s)) ^ 2) :=
        (statopia_math_node_1473930285_81eec7d7 ns).2.2.2 d
          (Matrix.of fun (r : Fin 1) (s : Fin d) => (1 / mu) * W r s) b J I0 hJ
      have hB : ssnpNorm {(Finset.univ : Finset (Fin 1))} I0
            (Matrix.of fun (r : Fin 1) (s : Fin d) => (1 / mu) * W r s)
          = (1 / mu) * ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W :=
        (statopia_math_node_536651873_64565cb9 1 d W (1 / mu)
          (le_of_lt (div_pos zero_lt_one hmu))).2
          {(Finset.univ : Finset (Fin 1))} I0
      have hineq : ssnpNorm
            (admissibleIdx (Matrix.of fun (r : Fin 1) (s : Fin d) => (1 / mu) * W r s) b) I0
            (Matrix.of fun (r : Fin 1) (s : Fin d) => (1 / mu) * W r s)
          ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W / mu := by
        refine le_trans (hSwap (Matrix.of fun (r : Fin 1) (s : Fin d) => (1 / mu) * W r s) b I0) ?_
        rw [hB]
        exact le_of_eq (by rw [div_eq_mul_inv, one_mul, mul_comm, div_eq_mul_inv])
      have hfac : ssnpNorm (admissibleIdx Rw bw) J Rw
          ≤ Real.sqrt (1 + (ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W / mu) ^ 2) := by
        refine le_trans hcl (Real.sqrt_le_sqrt ?_)
        have h2 : (0 : ℝ) ≤ ssnpNorm
            (admissibleIdx (Matrix.of fun (r : Fin 1) (s : Fin d) => (1 / mu) * W r s) b) I0
            (Matrix.of fun (r : Fin 1) (s : Fin d) => (1 / mu) * W r s) := hSsNN _ _ _
        have hpm : (0 : ℝ) ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W / mu :=
          le_of_lt (div_pos hN hmu)
        nlinarith [hineq, h2, hpm]
      calc (Net.step ns Rw bw cont).rhoAux J
          = ssnpNorm (admissibleIdx Rw bw) J Rw * cont.rhoAux (admissibleIdx Rw bw) := rfl
        _ ≤ Real.sqrt (1 + (ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W / mu) ^ 2) * P :=
            mul_le_mul hfac (hcont _) (hRhoNN cont _) (Real.sqrt_nonneg _)
    · intro hns y v hy h0v hev
      have hRwval : ∀ (r : Fin ns) (c : Fin (ns + d)),
          Rw r c = if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
            else if (r : ℕ) = 0 then (1 / mu) * W 0 ⟨(c : ℕ) - ns, by
              have hc := c.isLt
              omega⟩
            else 0 := fun r c => rfl
      have hsum : (∑ c : Fin (ns + d), Rw ⟨0, hns⟩ c * y c)
          = y (Fin.castAdd d ⟨0, hns⟩) + (1 / mu) * (∑ j : Fin d, W 0 j * y (Fin.natAdd ns j)) := by
        have hditeT : ∀ (p : Prop) [Decidable p] (α : Type) (t : p → α) (e : ¬p → α) (h : p),
            dite p t e = t h := by
          intro p dp α t e h
          cases dp with
          | isTrue h' => exact congrArg t (Subsingleton.elim h' h)
          | isFalse h' => exact absurd h h'
        have hditeF : ∀ (p : Prop) [Decidable p] (α : Type) (t : p → α) (e : ¬p → α) (h : ¬p),
            dite p t e = e h := by
          intro p dp α t e h
          cases dp with
          | isTrue h' => exact absurd h' h
          | isFalse h' => exact congrArg e (Subsingleton.elim h' h)
        have hRwT : ∀ (r : Fin ns) (c : Fin (ns + d)), (c : ℕ) < ns →
            Rw r c = (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0) := by
          intro r c hc
          rw [hRwval]
          exact hditeT _ _ _ _ hc
        have hRwF : ∀ (r : Fin ns) (c : Fin (ns + d)), (h : ¬((c : ℕ) < ns)) →
            Rw r c = (if (r : ℕ) = 0 then (1 / mu) * W 0 ⟨(c : ℕ) - ns, by
              have hc := c.isLt
              omega⟩ else 0) := by
          intro r c hc
          rw [hRwval]
          exact hditeF _ _ _ _ hc
        have hsplit := Fin.sum_univ_add (fun c : Fin (ns + d) => Rw ⟨0, hns⟩ c * y c)
        rw [hsplit]
        have hA : (∑ i : Fin ns, Rw ⟨0, hns⟩ (Fin.castAdd d i) * y (Fin.castAdd d i))
            = y (Fin.castAdd d ⟨0, hns⟩) := by
          have hpt : ∀ i : Fin ns, Rw ⟨0, hns⟩ (Fin.castAdd d i) * y (Fin.castAdd d i)
              = (if (⟨0, hns⟩ : Fin ns) = i then (1 : ℝ) else 0) * y (Fin.castAdd d i) := by
            intro i
            have hvali : ((Fin.castAdd d i : Fin (ns + d)) : ℕ) = (i : ℕ) := rfl
            have hpi : ((Fin.castAdd d i : Fin (ns + d)) : ℕ) < ns := i.isLt
            rw [hRwT ⟨0, hns⟩ (Fin.castAdd d i) hpi]
            by_cases hi : (⟨0, hns⟩ : Fin ns) = i
            · rw [if_pos hi, if_pos (by rw [hvali]; exact congrArg Fin.val hi)]
            · rw [if_neg hi, if_neg (show ¬(((⟨0, hns⟩ : Fin ns) : ℕ) = ((Fin.castAdd d i : Fin (ns + d)) : ℕ)) from fun hh => hi (Fin.ext hh))]
          have hcongr : (∑ i : Fin ns, Rw ⟨0, hns⟩ (Fin.castAdd d i) * y (Fin.castAdd d i))
              = ∑ i : Fin ns,
                  (if (⟨0, hns⟩ : Fin ns) = i then (1 : ℝ) else 0) * y (Fin.castAdd d i) :=
            Finset.sum_congr rfl (fun i _ => hpt i)
          rw [hcongr, Finset.sum_boole_mul]
          rw [if_pos (by simp : (⟨0, hns⟩ : Fin ns) ∈ Finset.univ)]
        have hB : (∑ j : Fin d, Rw ⟨0, hns⟩ (Fin.natAdd ns j) * y (Fin.natAdd ns j))
            = (1 / mu) * (∑ j : Fin d, W 0 j * y (Fin.natAdd ns j)) := by
          have hpt : ∀ j : Fin d, Rw ⟨0, hns⟩ (Fin.natAdd ns j) * y (Fin.natAdd ns j)
              = (1 / mu) * (W 0 j * y (Fin.natAdd ns j)) := by
            intro j
            have hnj : ((Fin.natAdd ns j : Fin (ns + d)) : ℕ) = ns + (j : ℕ) := rfl
            have hpj : ¬(((Fin.natAdd ns j : Fin (ns + d)) : ℕ) < ns) := by rw [hnj]; omega
            rw [hRwF ⟨0, hns⟩ (Fin.natAdd ns j) hpj]
            rw [if_pos (by rfl : ((⟨0, hns⟩ : Fin ns) : ℕ) = 0)]
            have hidx : (⟨((Fin.natAdd ns j : Fin (ns + d)) : ℕ) - ns, by
                have hc := (Fin.natAdd ns j).isLt
                omega⟩ : Fin d) = j := by
              apply Fin.ext
              show ((Fin.natAdd ns j : Fin (ns + d)) : ℕ) - ns = (j : ℕ)
              rw [hnj]
              omega
            rw [hidx]
            rw [mul_assoc]
          have hcongr : (∑ j : Fin d, Rw ⟨0, hns⟩ (Fin.natAdd ns j) * y (Fin.natAdd ns j))
              = ∑ j : Fin d, (1 / mu) * (W 0 j * y (Fin.natAdd ns j)) :=
            Finset.sum_congr rfl (fun j _ => hpt j)
          rw [hcongr, Finset.mul_sum]
        rw [hA, hB]
      have hS : (1 / mu) * (∑ j : Fin d, W 0 j * y (Fin.natAdd ns j))
          = ∑ j : Fin d, W 0 j * (y (Fin.natAdd ns j) / mu) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [div_eq_mul_inv]
        ring
      have hev' : v = (∑ j : Fin d, W 0 j * (y (Fin.natAdd ns j) / mu)) + b 0 := hev.symm
      show cont.eval (fun k : Fin ns => max ((∑ c : Fin (ns + d), Rw k c * y c) + bw k) 0)
        = cont.eval (fun k : Fin ns =>
            if k = ⟨0, hns⟩ then y (Fin.castAdd d ⟨0, hns⟩) + v else y (Fin.castAdd d k))
      refine congrArg cont.eval ?_
      funext k
      by_cases hk : k = ⟨0, hns⟩
      · subst hk
        rw [hev', ← hS] at h0v
        have hbw0 : bw ⟨0, hns⟩ = b 0 := by
          show (if ((⟨0, hns⟩ : Fin ns) : ℕ) = 0 then b 0 else 0) = b 0
          rw [if_pos rfl]
        rw [if_pos rfl, hev', ← hS, hsum, hbw0]
        have hring : (y (Fin.castAdd d ⟨0, hns⟩)
              + (1 / mu) * (∑ j : Fin d, W 0 j * y (Fin.natAdd ns j))) + b 0
            = y (Fin.castAdd d ⟨0, hns⟩)
              + ((1 / mu) * (∑ j : Fin d, W 0 j * y (Fin.natAdd ns j)) + b 0) := by ring
        rw [hring]
        exact le_antisymm (max_le (le_refl _) h0v) (le_max_left _ _)
      · have hknz : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
        have hbwk : bw k = 0 := by
          show (if (k : ℕ) = 0 then b 0 else 0) = 0
          rw [if_neg hknz]
        have hpt : ∀ c : Fin (ns + d), Rw k c * y c
            = (if Fin.castAdd d k = c then (1 : ℝ) else 0) * y c := by
          intro c
          have hval : ((Fin.castAdd d k : Fin (ns + d)) : ℕ) = (k : ℕ) := rfl
          rw [hRwval]
          by_cases hkc : (k : ℕ) = (c : ℕ)
          · have hce : Fin.castAdd d k = c := Fin.ext (by rw [hval]; exact hkc)
            rw [if_pos hce]
            split_ifs with hc
            · rfl
            · exact absurd hkc (fun h => hc (by rw [← h]; exact k.isLt))
          · have hce : ¬(Fin.castAdd d k = c) :=
              fun h => hkc (by rw [← hval]; exact congrArg Fin.val h)
            rw [if_neg hce]
            split_ifs with hc
            · rfl
            · rfl
        have hcongr : (∑ c : Fin (ns + d), Rw k c * y c)
            = ∑ c : Fin (ns + d), (if Fin.castAdd d k = c then (1 : ℝ) else 0) * y c :=
          Finset.sum_congr rfl (fun c _ => hpt c)
        rw [if_neg hk, hcongr, Finset.sum_boole_mul]
        rw [if_pos (by simp : Fin.castAdd d k ∈ Finset.univ), hbwk, add_zero]
        exact le_antisymm (max_le (le_refl _) (hy k)) (le_max_left _ _)
  | step m W b rest ih =>
    rename_i d D
    intro E cont P mu I0 hmu hP hN hcont
    have hs : 0 < ssnpNorm (admissibleIdx W b) I0 W := by
      refine pos_of_mul_pos_left (a := ssnpNorm (admissibleIdx W b) I0 W)
        (b := Net.rhoAux rest (admissibleIdx W b)) ?_ (hRhoNN rest _)
      exact hN
    have hρpos : 0 < Net.rhoAux rest (admissibleIdx W b) := by
      refine pos_of_mul_pos_left (a := Net.rhoAux rest (admissibleIdx W b))
        (b := ssnpNorm (admissibleIdx W b) I0 W) ?_ (hSsNN _ _ _)
      rw [mul_comm]
      exact hN
    let Wg : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun (r : Fin m) (c : Fin d) =>
      (1 / ssnpNorm (admissibleIdx W b) I0 W) * W r c
    let bg : Fin m → ℝ := fun (r : Fin m) => (mu / ssnpNorm (admissibleIdx W b) I0 W) * b r
    have hAdm : admissibleIdx Wg bg = admissibleIdx W b := by
      have hSne : ssnpNorm (admissibleIdx W b) I0 W ≠ 0 := by
        intro h0
        have hlt := hs
        rw [h0] at hlt
        linarith
      have hk1 : (1 / ssnpNorm (admissibleIdx W b) I0 W) ≠ 0 := by
        intro h0
        have hm : (1 / ssnpNorm (admissibleIdx W b) I0 W)
            * ssnpNorm (admissibleIdx W b) I0 W = 1 := by field_simp
        rw [h0] at hm
        linarith
      have hk2 : (mu / ssnpNorm (admissibleIdx W b) I0 W) ≠ 0 := by
        intro h0
        have hm : (mu / ssnpNorm (admissibleIdx W b) I0 W)
            * ssnpNorm (admissibleIdx W b) I0 W = mu := by field_simp
        rw [h0] at hm
        linarith
      have hcancel : ∀ (k u v : ℝ), k ≠ 0 → k * u = -(k * v) → u = -v := by
        intro k u v hk huv
        have h2 : u = (k * u) / k := by field_simp
        rw [h2, huv]
        field_simp
      have hpair : ∀ I : Finset (Fin m),
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (Wg i, bg i) ≠ -(Wg j, bg j))
            ↔ (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (W i, b i) ≠ -(W j, b j)) := by
        intro I
        constructor
        · intro h i hi j hj hij hc
          apply h i hi j hj hij
          have h1 : ∀ c : Fin d, W i c = -W j c := fun c =>
            congrArg (fun f : Fin d → ℝ => f c) (congrArg Prod.fst hc)
          have h2 : b i = -b j := congrArg Prod.snd hc
          refine Prod.ext ?_ ?_
          · funext c
            show (1 / ssnpNorm (admissibleIdx W b) I0 W) * W i c
              = -((1 / ssnpNorm (admissibleIdx W b) I0 W) * W j c)
            rw [h1 c]
            ring
          · show (mu / ssnpNorm (admissibleIdx W b) I0 W) * b i
              = -((mu / ssnpNorm (admissibleIdx W b) I0 W) * b j)
            rw [h2]
            ring
        · intro h i hi j hj hij hc
          apply h i hi j hj hij
          have h1 : ∀ c : Fin d, W i c = -W j c := fun c =>
            hcancel (1 / ssnpNorm (admissibleIdx W b) I0 W) (W i c) (W j c) hk1
              (congrArg (fun f : Fin d → ℝ => f c) (congrArg Prod.fst hc))
          have h2 : b i = -b j :=
            hcancel (mu / ssnpNorm (admissibleIdx W b) I0 W) (b i) (b j) hk2
              (congrArg Prod.snd hc)
          refine Prod.ext ?_ ?_
          · funext c
            show W i c = -(W j c)
            rw [h1 c]
          · show b i = -b j
            rw [h2]
      simp only [admissibleIdx]
      exact Finset.filter_congr (fun I _ => hpair I)
    let Wp : Matrix (Fin (ns + m)) (Fin (ns + d)) ℝ :=
      Matrix.of fun (r : Fin (ns + m)) (c : Fin (ns + d)) =>
        if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
        else if h2 : ns ≤ (r : ℕ) then
          Wg ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩
            ⟨(c : ℕ) - ns, by have := c.isLt; omega⟩
        else 0
    let bp : Fin (ns + m) → ℝ := fun (r : Fin (ns + m)) =>
      if h2 : ns ≤ (r : ℕ) then bg ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩ else 0
    obtain ⟨At, hwAt, hrAt, heAt⟩ := ih E cont P (mu / ssnpNorm (admissibleIdx W b) I0 W)
      (admissibleIdx Wg bg) (div_pos hmu hs) hP (by rw [hAdm]; exact hρpos) hcont
    refine ⟨Net.step (ns + m) Wp bp At, ?_, ?_, ?_⟩
    · show max (ns + d) (Net.width At) ≤ max (Net.width cont) (ns + max d (Net.width rest))
      refine max_le ?_ ?_
      · have h1 : d ≤ max d (Net.width rest) := le_max_left d (Net.width rest)
        exact le_trans (by omega : ns + d ≤ ns + max d (Net.width rest)) (le_max_right _ _)
      · refine le_trans hwAt (max_le (le_max_left _ _) ?_)
        have h2 : Net.width rest ≤ max d (Net.width rest) := le_max_right d (Net.width rest)
        exact le_trans (by omega : ns + Net.width rest ≤ ns + max d (Net.width rest)) (le_max_right _ _)
    · intro J hJ
      have hSne : ssnpNorm (admissibleIdx W b) I0 W ≠ 0 := fun h0 => by
        have hlt := hs
        rw [h0] at hlt
        linarith
      have hfac : ssnpNorm (admissibleIdx Wp bp) J Wp
          ≤ max 1 (ssnpNorm (admissibleIdx Wg bg) I0 Wg) :=
        (statopia_math_node_1473930285_81eec7d7 ns).2.2.1 m d Wg bg J I0 hJ
      have hone : ssnpNorm (admissibleIdx Wg bg) I0 Wg = 1 := by
        have hhom : ssnpNorm (admissibleIdx Wg bg) I0 Wg
            = (1 / ssnpNorm (admissibleIdx W b) I0 W)
              * ssnpNorm (admissibleIdx W b) I0 W := by
          rw [hAdm]
          exact (statopia_math_node_536651873_64565cb9 m d W
            (1 / ssnpNorm (admissibleIdx W b) I0 W)
            (le_of_lt (div_pos zero_lt_one hs))).2 (admissibleIdx W b) I0
        rw [hhom]
        field_simp
      have hfac1 : ssnpNorm (admissibleIdx Wp bp) J Wp ≤ 1 := by
        rw [hone] at hfac
        simpa using hfac
      have hhid : ∀ K ∈ admissibleIdx Wp bp,
          (K.filter (fun c : Fin (ns + m) => ns ≤ (c : ℕ))).attach.image
            (fun c => (⟨(c.1 : ℕ) - ns,
              by have h1 := c.1.isLt; have h2 := (Finset.mem_filter.mp c.2).2; omega⟩ : Fin m))
          ∈ admissibleIdx Wg bg :=
        fun K hK => (statopia_math_node_1473930285_81eec7d7 ns).1 m d Wg bg K hK
      have htail := hrAt (admissibleIdx Wp bp) hhid
      have hRe : Net.rhoAux rest (admissibleIdx Wg bg)
          = Net.rhoAux rest (admissibleIdx W b) := by rw [hAdm]
      rw [hRe] at htail
      have hconv : Net.rhoAux rest (admissibleIdx W b)
            / (mu / ssnpNorm (admissibleIdx W b) I0 W)
          = (ssnpNorm (admissibleIdx W b) I0 W
              * Net.rhoAux rest (admissibleIdx W b)) / mu := by
        have hmune : mu ≠ 0 := fun h0 => by
          have hlt := hmu
          rw [h0] at hlt
          linarith
        field_simp
      rw [hconv] at htail
      show ssnpNorm (admissibleIdx Wp bp) J Wp * At.rhoAux (admissibleIdx Wp bp)
        ≤ Real.sqrt (1 + ((ssnpNorm (admissibleIdx W b) I0 W
            * Net.rhoAux rest (admissibleIdx W b)) / mu) ^ 2) * P
      calc ssnpNorm (admissibleIdx Wp bp) J Wp * At.rhoAux (admissibleIdx Wp bp)
          ≤ 1 * At.rhoAux (admissibleIdx Wp bp) :=
            mul_le_mul hfac1 (le_refl _) (hRhoNN At _) (by norm_num)
        _ = At.rhoAux (admissibleIdx Wp bp) := by rw [one_mul]
        _ ≤ Real.sqrt (1 + ((ssnpNorm (admissibleIdx W b) I0 W
              * Net.rhoAux rest (admissibleIdx W b)) / mu) ^ 2) * P := htail
    · intro hns y v hy h0v hev
      have hSne' : ssnpNorm (admissibleIdx W b) I0 W ≠ 0 := fun h0 => by
        have hlt := hs
        rw [h0] at hlt
        linarith
      have hmune' : mu ≠ 0 := fun h0 => by
        have hlt := hmu
        rw [h0] at hlt
        linarith
      have hk2e : (mu / ssnpNorm (admissibleIdx W b) I0 W) ≠ 0 := by
        intro h0
        have hm : (mu / ssnpNorm (admissibleIdx W b) I0 W)
            * ssnpNorm (admissibleIdx W b) I0 W = mu := by field_simp
        rw [h0] at hm
        linarith
      have hmax : ∀ (a : ℝ), 0 ≤ a → max a 0 = a := fun a ha =>
        le_antisymm (max_le (le_refl _) ha) (le_max_left _ _)
      have hmax0 : ∀ (a : ℝ), a ≤ 0 → max a 0 = 0 := fun a ha =>
        le_antisymm (max_le ha (le_refl (0 : ℝ))) (le_max_right _ _)
      have hrelu : ∀ (c B : ℝ), 0 < c → max (c * B) 0 = c * max B 0 := by
        intro c B hc
        by_cases hB : 0 ≤ B
        · rw [hmax B hB, hmax (c * B) (mul_nonneg (le_of_lt hc) hB)]
        · have hB' : B ≤ 0 := by linarith
          have hcB : c * B ≤ 0 := by nlinarith
          rw [hmax0 B hB', hmax0 (c * B) hcB, mul_zero]
      have hWpval : ∀ (r : Fin (ns + m)) (c : Fin (ns + d)),
          Wp r c = if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
            else if h2 : ns ≤ (r : ℕ) then
              Wg ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩
                ⟨(c : ℕ) - ns, by have := c.isLt; omega⟩
            else 0 := fun r c => rfl
      have hditeT : ∀ (p : Prop) [Decidable p] (α : Type) (t : p → α) (e : ¬p → α) (h : p),
          dite p t e = t h := by
        intro p dp α t e h
        cases dp with
        | isTrue h' => exact congrArg t (Subsingleton.elim h' h)
        | isFalse h' => exact absurd h h'
      have hditeF : ∀ (p : Prop) [Decidable p] (α : Type) (t : p → α) (e : ¬p → α) (h : ¬p),
          dite p t e = e h := by
        intro p dp α t e h
        cases dp with
        | isTrue h' => exact absurd h' h
        | isFalse h' => exact congrArg e (Subsingleton.elim h' h)
      have hWpT : ∀ (r : Fin (ns + m)) (c : Fin (ns + d)), (c : ℕ) < ns →
          Wp r c = (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0) := by
        intro r c hc
        rw [hWpval]
        exact hditeT _ _ _ _ hc
      have hWpF : ∀ (r : Fin (ns + m)) (c : Fin (ns + d)), (h : ¬((c : ℕ) < ns)) →
          Wp r c = (if h2 : ns ≤ (r : ℕ) then
            Wg ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩
              ⟨(c : ℕ) - ns, by have := c.isLt; omega⟩
            else 0) := by
        intro r c hc
        rw [hWpval]
        exact hditeF _ _ _ _ hc
      have hbpT : ∀ r : Fin (ns + m), ¬(ns ≤ (r : ℕ)) → bp r = 0 := by
        intro r hr
        show dite (ns ≤ (r : ℕ))
          (fun h2 => bg ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩) (fun _ => 0) = 0
        rw [hditeF _ _ _ _ hr]
      let y' : Fin (ns + m) → ℝ := fun r => max ((∑ c : Fin (ns + d), Wp r c * y c) + bp r) 0
      have hSrow : ∀ k : Fin ns, y' (Fin.castAdd m k) = y (Fin.castAdd d k) := by
        intro k
        have hbp0 : bp (Fin.castAdd m k) = 0 := by
          refine hbpT (Fin.castAdd m k) ?_
          show ¬ (ns ≤ (k : ℕ))
          omega
        have hA : (∑ i : Fin ns, Wp (Fin.castAdd m k) (Fin.castAdd d i) * y (Fin.castAdd d i))
            = y (Fin.castAdd d k) := by
          have hpt : ∀ i : Fin ns,
              Wp (Fin.castAdd m k) (Fin.castAdd d i) * y (Fin.castAdd d i)
                = (if k = i then (1 : ℝ) else 0) * y (Fin.castAdd d i) := by
            intro i
            have hvali : ((Fin.castAdd d i : Fin (ns + d)) : ℕ) = (i : ℕ) := rfl
            have hpi : ((Fin.castAdd d i : Fin (ns + d)) : ℕ) < ns := i.isLt
            have hrv : ((Fin.castAdd m k : Fin (ns + m)) : ℕ) = (k : ℕ) := rfl
            rw [hWpT (Fin.castAdd m k) (Fin.castAdd d i) hpi]
            by_cases hi : k = i
            · rw [if_pos hi, if_pos (by rw [hrv, hvali]; exact congrArg Fin.val hi)]
            · rw [if_neg hi, if_neg (show ¬(((Fin.castAdd m k : Fin (ns + m)) : ℕ)
                  = ((Fin.castAdd d i : Fin (ns + d)) : ℕ)) from
                fun hh => hi (Fin.ext (by rw [hrv, hvali] at hh; exact hh)))]
          have hcongr : (∑ i : Fin ns,
                Wp (Fin.castAdd m k) (Fin.castAdd d i) * y (Fin.castAdd d i))
              = ∑ i : Fin ns, (if k = i then (1 : ℝ) else 0) * y (Fin.castAdd d i) :=
            Finset.sum_congr rfl (fun i _ => hpt i)
          rw [hcongr, Finset.sum_boole_mul]
          rw [if_pos (by simp : k ∈ Finset.univ)]
        have hB : (∑ i : Fin d,
            Wp (Fin.castAdd m k) (Fin.natAdd ns i) * y (Fin.natAdd ns i)) = 0 := by
          refine Finset.sum_eq_zero (fun i _ => ?_)
          have hnj : ((Fin.natAdd ns i : Fin (ns + d)) : ℕ) = ns + (i : ℕ) := rfl
          have hpj : ¬(((Fin.natAdd ns i : Fin (ns + d)) : ℕ) < ns) := by rw [hnj]; omega
          have hz : Wp (Fin.castAdd m k) (Fin.natAdd ns i) = 0 := by
            rw [hWpF (Fin.castAdd m k) (Fin.natAdd ns i) hpj]
            exact hditeF _ _ _ _ (by show ¬ (ns ≤ (k : ℕ)); omega)
          rw [hz, zero_mul]
        have hsplit := Fin.sum_univ_add (fun c : Fin (ns + d) => Wp (Fin.castAdd m k) c * y c)
        show max ((∑ c : Fin (ns + d), Wp (Fin.castAdd m k) c * y c)
            + bp (Fin.castAdd m k)) 0 = y (Fin.castAdd d k)
        rw [hsplit, hA, hB, add_zero, hbp0, add_zero]
        exact hmax _ (hy k)
      have hHrow : ∀ j : Fin m, y' (Fin.natAdd ns j)
          = (mu / ssnpNorm (admissibleIdx W b) I0 W)
            * max ((∑ i : Fin d, W j i * (y (Fin.natAdd ns i) / mu)) + b j) 0 := by
        intro j
        have hT : (∑ i : Fin d, W j i * (y (Fin.natAdd ns i) / mu))
            = (1 / mu) * (∑ i : Fin d, W j i * y (Fin.natAdd ns i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [div_eq_mul_inv]
          ring
        have hbn : (1 / ssnpNorm (admissibleIdx W b) I0 W)
              * (∑ i : Fin d, W j i * y (Fin.natAdd ns i))
              + (mu / ssnpNorm (admissibleIdx W b) I0 W) * b j
            = (mu / ssnpNorm (admissibleIdx W b) I0 W)
              * ((1 / mu) * (∑ i : Fin d, W j i * y (Fin.natAdd ns i)) + b j) := by
          field_simp
        have hbpj : bp (Fin.natAdd ns j)
            = (mu / ssnpNorm (admissibleIdx W b) I0 W) * b j := by
          have hle : ns ≤ ((Fin.natAdd ns j : Fin (ns + m)) : ℕ) := by
            show ns ≤ ns + (j : ℕ)
            omega
          show dite (ns ≤ ((Fin.natAdd ns j : Fin (ns + m)) : ℕ))
            (fun h2 => bg ⟨((Fin.natAdd ns j : Fin (ns + m)) : ℕ) - ns, by
              have := (Fin.natAdd ns j).isLt; omega⟩) (fun _ => 0)
            = (mu / ssnpNorm (admissibleIdx W b) I0 W) * b j
          rw [hditeT _ _ _ _ hle]
          have hidxj : (⟨((Fin.natAdd ns j : Fin (ns + m)) : ℕ) - ns, by
              have := (Fin.natAdd ns j).isLt; omega⟩ : Fin m) = j := by
            apply Fin.ext
            show ((Fin.natAdd ns j : Fin (ns + m)) : ℕ) - ns = (j : ℕ)
            rw [show ((Fin.natAdd ns j : Fin (ns + m)) : ℕ) = ns + (j : ℕ) from rfl]
            omega
          rw [hidxj]
        have hsum : (∑ c : Fin (ns + d), Wp (Fin.natAdd ns j) c * y c)
            = (1 / ssnpNorm (admissibleIdx W b) I0 W)
              * (∑ i : Fin d, W j i * y (Fin.natAdd ns i)) := by
          have hZ : (∑ i : Fin ns,
              Wp (Fin.natAdd ns j) (Fin.castAdd d i) * y (Fin.castAdd d i)) = 0 := by
            refine Finset.sum_eq_zero (fun i _ => ?_)
            have hpi : ((Fin.castAdd d i : Fin (ns + d)) : ℕ) < ns := i.isLt
            have hz : Wp (Fin.natAdd ns j) (Fin.castAdd d i) = 0 := by
              rw [hWpT (Fin.natAdd ns j) (Fin.castAdd d i) hpi]
              rw [if_neg (show ¬(((Fin.natAdd ns j : Fin (ns + m)) : ℕ)
                    = ((Fin.castAdd d i : Fin (ns + d)) : ℕ)) from by
                show ¬ (ns + (j : ℕ) = (i : ℕ))
                have hj := j.isLt
                have hi := i.isLt
                omega)]
            rw [hz, zero_mul]
          have hB : (∑ i : Fin d,
                Wp (Fin.natAdd ns j) (Fin.natAdd ns i) * y (Fin.natAdd ns i))
              = (1 / ssnpNorm (admissibleIdx W b) I0 W)
                * (∑ i : Fin d, W j i * y (Fin.natAdd ns i)) := by
            have hpt : ∀ i : Fin d,
                Wp (Fin.natAdd ns j) (Fin.natAdd ns i) * y (Fin.natAdd ns i)
                  = (1 / ssnpNorm (admissibleIdx W b) I0 W)
                    * (W j i * y (Fin.natAdd ns i)) := by
              intro i
              have hnj : ((Fin.natAdd ns i : Fin (ns + d)) : ℕ) = ns + (i : ℕ) := rfl
              have hpj : ¬(((Fin.natAdd ns i : Fin (ns + d)) : ℕ) < ns) := by
                rw [hnj]; omega
              have hle : ns ≤ ((Fin.natAdd ns j : Fin (ns + m)) : ℕ) := by
                show ns ≤ ns + (j : ℕ)
                omega
              rw [hWpF (Fin.natAdd ns j) (Fin.natAdd ns i) hpj]
              rw [hditeT _ _ _ _ hle]
              have hidxj : (⟨((Fin.natAdd ns j : Fin (ns + m)) : ℕ) - ns, by
                  have := (Fin.natAdd ns j).isLt; omega⟩ : Fin m) = j := by
                apply Fin.ext
                show ((Fin.natAdd ns j : Fin (ns + m)) : ℕ) - ns = (j : ℕ)
                rw [show ((Fin.natAdd ns j : Fin (ns + m)) : ℕ) = ns + (j : ℕ) from rfl]
                omega
              have hidxi : (⟨((Fin.natAdd ns i : Fin (ns + d)) : ℕ) - ns, by
                  have := (Fin.natAdd ns i).isLt; omega⟩ : Fin d) = i := by
                apply Fin.ext
                show ((Fin.natAdd ns i : Fin (ns + d)) : ℕ) - ns = (i : ℕ)
                rw [hnj]
                omega
              rw [hidxj, hidxi]
              show (1 / ssnpNorm (admissibleIdx W b) I0 W) * W j i * y (Fin.natAdd ns i)
                = (1 / ssnpNorm (admissibleIdx W b) I0 W)
                  * (W j i * y (Fin.natAdd ns i))
              ring
            have hcongr : (∑ i : Fin d,
                  Wp (Fin.natAdd ns j) (Fin.natAdd ns i) * y (Fin.natAdd ns i))
                = ∑ i : Fin d, (1 / ssnpNorm (admissibleIdx W b) I0 W)
                  * (W j i * y (Fin.natAdd ns i)) :=
              Finset.sum_congr rfl (fun i _ => hpt i)
            rw [hcongr, Finset.mul_sum]
          have hsplit := Fin.sum_univ_add (fun c : Fin (ns + d) => Wp (Fin.natAdd ns j) c * y c)
          rw [hsplit, hZ, hB, zero_add]
        show max ((∑ c : Fin (ns + d), Wp (Fin.natAdd ns j) c * y c)
            + bp (Fin.natAdd ns j)) 0
          = (mu / ssnpNorm (admissibleIdx W b) I0 W)
            * max ((∑ i : Fin d, W j i * (y (Fin.natAdd ns i) / mu)) + b j) 0
        rw [hsum, hbpj, hT, hbn]
        rw [hrelu (mu / ssnpNorm (admissibleIdx W b) I0 W) _ (div_pos hmu hs)]
      have h1 : ∀ k : Fin ns, 0 ≤ y' (Fin.castAdd m k) := fun k => by
        rw [hSrow k]
        exact hy k
      have h2 : 0 ≤ y' (Fin.castAdd m ⟨0, hns⟩) + v := by
        rw [hSrow ⟨0, hns⟩]
        exact h0v
      have h3 : Net.eval rest (fun j : Fin m =>
          y' (Fin.natAdd ns j) / (mu / ssnpNorm (admissibleIdx W b) I0 W)) = v := by
        have hfun : (fun j : Fin m =>
              y' (Fin.natAdd ns j) / (mu / ssnpNorm (admissibleIdx W b) I0 W))
            = (fun j : Fin m =>
              max ((∑ i : Fin d, W j i * (y (Fin.natAdd ns i) / mu)) + b j) 0) := by
          funext j
          rw [hHrow j]
          field_simp
        rw [hfun]
        exact hev
      calc (Net.step (ns + m) Wp bp At).eval y = At.eval y' := rfl
        _ = cont.eval (fun k : Fin ns => if k = ⟨0, hns⟩ then
              y' (Fin.castAdd m ⟨0, hns⟩) + v else y' (Fin.castAdd m k)) :=
            heAt hns y' v h1 h2 h3
        _ = cont.eval (fun k : Fin ns => if k = ⟨0, hns⟩ then
              y (Fin.castAdd d ⟨0, hns⟩) + v else y (Fin.castAdd d k)) := by
            refine congrArg cont.eval ?_
            funext k
            by_cases hk : k = ⟨0, hns⟩
            · simp only [if_pos hk, hSrow ⟨0, hns⟩]
            · simp only [if_neg hk, hSrow k]
  /- @proof-region region.target-node.session.3bac73ea81fef0d3 end -/

end Statlib.Imported

