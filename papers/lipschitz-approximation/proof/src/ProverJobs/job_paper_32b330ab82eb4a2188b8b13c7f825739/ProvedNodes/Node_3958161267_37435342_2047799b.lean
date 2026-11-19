import Lean
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Vocabulary
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Base
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.ProvedNodes.Node_3453196409_3a794463_469770b5

namespace PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739
open scoped BigOperators
open Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported.Net

open scoped BigOperators
open Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3958161267_37435342 : ∀ (Theta1 Theta2 : Net)
    (hcompat : Theta1.p (Theta1.D + 1) = Theta2.p 0),
    ∃ (Theta : Net) (hD : Theta.D = Theta1.D + Theta2.D)
      (hp0 : Theta.p 0 = Theta1.p 0)
      (hpD : Theta.p (Theta.D + 1) = Theta2.p (Theta2.D + 1)),
      Theta.width ≤ max Theta1.width Theta2.width ∧
        rho Theta ≤ rho Theta2 * rho Theta1 ∧
        (∀ x : Fin (Theta.p 0) → ℝ,
          (fun j : Fin (Theta2.p (Theta2.D + 1)) => Theta.eval x (Fin.cast hpD.symm j)) =
            Theta2.eval (fun i : Fin (Theta2.p 0) =>
              Theta1.eval (fun k : Fin (Theta1.p 0) => x (Fin.cast hp0.symm k))
                (Fin.cast hcompat.symm i))) := by
  /- @proof-region region.target-node.session.090183dee209689c begin -/
  intro Theta1 Theta2 hcompat
  classical
  let p : ℕ → ℕ := fun k => if k ≤ Theta1.D then Theta1.p k else Theta2.p (k - Theta1.D)
  have hp0 : p 0 = Theta1.p 0 := by
    show (if 0 ≤ Theta1.D then Theta1.p 0 else Theta2.p (0 - Theta1.D)) = Theta1.p 0
    rw [if_pos (Nat.zero_le _)]
  have hpD : p (Theta1.D + Theta2.D + 1) = Theta2.p (Theta2.D + 1) := by
    show (if Theta1.D + Theta2.D + 1 ≤ Theta1.D then Theta1.p (Theta1.D + Theta2.D + 1)
      else Theta2.p (Theta1.D + Theta2.D + 1 - Theta1.D)) = Theta2.p (Theta2.D + 1)
    rw [if_neg (by omega), show Theta1.D + Theta2.D + 1 - Theta1.D = Theta2.D + 1 by omega]
  have hp_le : ∀ k, k ≤ Theta1.D → p k = Theta1.p k := by
    intro k hk
    show (if k ≤ Theta1.D then Theta1.p k else Theta2.p (k - Theta1.D)) = Theta1.p k
    rw [if_pos hk]
  have hp_gt : ∀ k, Theta1.D < k → p k = Theta2.p (k - Theta1.D) := by
    intro k hk
    show (if k ≤ Theta1.D then Theta1.p k else Theta2.p (k - Theta1.D)) = Theta2.p (k - Theta1.D)
    rw [if_neg (by omega)]
  have hJr : p (Theta1.D + 1) = Theta2.p 1 := by
    rw [hp_gt (Theta1.D + 1) (by omega)]
    congr 1
    omega
  have hJc : p Theta1.D = Theta1.p Theta1.D := hp_le Theta1.D le_rfl
  let Amat : Matrix (Fin (Theta2.p 1)) (Fin (Theta2.p 0)) ℝ := Theta2.W 0
  let Bmat : Matrix (Fin (Theta2.p 0)) (Fin (Theta1.p Theta1.D)) ℝ :=
    (Theta1.W Theta1.D).submatrix (finCongr hcompat.symm) id
  let Jmat : Matrix (Fin (p (Theta1.D + 1))) (Fin (p Theta1.D)) ℝ :=
    (Amat * Bmat).submatrix (finCongr hJr) (finCongr hJc)
  let Jbias : Fin (p (Theta1.D + 1)) → ℝ := fun i =>
    (Amat *ᵥ (fun m => Theta1.b Theta1.D (finCongr hcompat.symm m)) + Theta2.b 0)
      (finCongr hJr i)
  let W : (ℓ : ℕ) → Matrix (Fin (p (ℓ + 1))) (Fin (p ℓ)) ℝ := fun ℓ =>
    fun i j =>
      if h1 : ℓ < Theta1.D then
        Theta1.W ℓ (finCongr (hp_le (ℓ + 1) (by omega)) i) (finCongr (hp_le ℓ (by omega)) j)
      else if h2 : ℓ = Theta1.D then
        Jmat (finCongr (show p (ℓ + 1) = p (Theta1.D + 1) by rw [h2]) i)
          (finCongr (show p ℓ = p Theta1.D by rw [h2]) j)
      else
        Theta2.W (ℓ - Theta1.D)
          (finCongr (show p (ℓ + 1) = Theta2.p ((ℓ - Theta1.D) + 1) by
            rw [hp_gt (ℓ + 1) (by omega)]; congr 1; omega) i)
          (finCongr (show p ℓ = Theta2.p (ℓ - Theta1.D) by rw [hp_gt ℓ (by omega)]) j)
  let bb : (ℓ : ℕ) → Fin (p (ℓ + 1)) → ℝ := fun ℓ =>
    fun i =>
      if h1 : ℓ < Theta1.D then
        Theta1.b ℓ (finCongr (hp_le (ℓ + 1) (by omega)) i)
      else if h2 : ℓ = Theta1.D then
        Jbias (finCongr (show p (ℓ + 1) = p (Theta1.D + 1) by rw [h2]) i)
      else
        Theta2.b (ℓ - Theta1.D)
          (finCongr (show p (ℓ + 1) = Theta2.p ((ℓ - Theta1.D) + 1) by
            rw [hp_gt (ℓ + 1) (by omega)]; congr 1; omega) i)
  have fc1 : ∀ {a b : ℕ} (e1 e2 : a = b) (i : Fin a), finCongr e1 i = finCongr e2 i :=
    fun e1 e2 i => Fin.ext (by simp [finCongr_apply_coe])
  have fc2 : ∀ {a b : ℕ} (e1 e2 : a = b) (i : Fin b), finCongr e1.symm i = finCongr e2.symm i :=
    fun e1 e2 i => Fin.ext (by simp [finCongr_symm_apply_coe])
  have fc0 : ∀ {a : ℕ} (e : a = a) (i : Fin a), finCongr e i = i :=
    fun e i => by simp [finCongr_refl]
  have hW₁ : ∀ (ℓ : ℕ) (h : ℓ < Theta1.D),
      W ℓ = (Theta1.W ℓ).submatrix (finCongr (hp_le (ℓ + 1) (by omega)))
        (finCongr (hp_le ℓ (by omega))) := by
    intro ℓ h
    funext i j
    dsimp only [W]
    rw [dif_pos h, Matrix.submatrix_apply]
  have hb₁ : ∀ (ℓ : ℕ) (h : ℓ < Theta1.D),
      bb ℓ = fun i => Theta1.b ℓ (finCongr (hp_le (ℓ + 1) (by omega)) i) := by
    intro ℓ h
    funext i
    dsimp only [bb]
    rw [dif_pos h]
  have hW₂ : W Theta1.D = Jmat := by
    funext i j
    dsimp only [W]
    rw [dif_neg (by omega), dif_pos rfl]
    exact congrArg₂ Jmat (fc0 _ i) (fc0 _ j)
  have hb₂ : bb Theta1.D = Jbias := by
    funext i
    dsimp only [bb]
    rw [dif_neg (by omega), dif_pos rfl]
    exact congrArg Jbias (fc0 _ i)
  have hW₃ : ∀ (ℓ : ℕ) (h : Theta1.D < ℓ),
      W ℓ = (Theta2.W (ℓ - Theta1.D)).submatrix
        (finCongr (show p (ℓ + 1) = Theta2.p ((ℓ - Theta1.D) + 1) by
          rw [hp_gt (ℓ + 1) (by omega)]; congr 1; omega))
        (finCongr (show p ℓ = Theta2.p (ℓ - Theta1.D) by rw [hp_gt ℓ (by omega)])) := by
    intro ℓ h
    funext i j
    dsimp only [W]
    rw [dif_neg (by omega), dif_neg (by omega), Matrix.submatrix_apply]
  have hb₃ : ∀ (ℓ : ℕ) (h : Theta1.D < ℓ),
      bb ℓ = fun i => Theta2.b (ℓ - Theta1.D)
        (finCongr (show p (ℓ + 1) = Theta2.p ((ℓ - Theta1.D) + 1) by
          rw [hp_gt (ℓ + 1) (by omega)]; congr 1; omega) i) := by
    intro ℓ h
    funext i
    dsimp only [bb]
    rw [dif_neg (by omega), dif_neg (by omega)]
  have fccomp : ∀ {a b c : ℕ} (e1 : a = b) (e2 : b = c) (e3 : a = c) (i : Fin a),
      finCongr e2 (finCongr e1 i) = finCongr e3 i :=
    fun e1 e2 e3 i => Fin.ext (by simp [finCongr_apply_coe])
  have Went : ∀ {a b : ℕ} (h : a = b) (i : Fin (Theta2.p (a + 1))) (j : Fin (Theta2.p a)),
      Theta2.W a i j
        = Theta2.W b (finCongr (congrArg (fun n => Theta2.p (n + 1)) h) i)
            (finCongr (congrArg Theta2.p h) j) := by
    intro a b h i j
    cases h
    rw [fc0 _ i, fc0 _ j]
  have bent : ∀ {a b : ℕ} (h : a = b) (i : Fin (Theta2.p (a + 1))),
      Theta2.b a i = Theta2.b b (finCongr (congrArg (fun n => Theta2.p (n + 1)) h) i) := by
    intro a b h i
    cases h
    rw [fc0 _ i]
  have hW₃' : ∀ (k : ℕ) (hk : 1 ≤ k)
      (e1 : p ((Theta1.D + k) + 1) = Theta2.p (k + 1))
      (e2 : p (Theta1.D + k) = Theta2.p k),
      W (Theta1.D + k) = (Theta2.W k).submatrix (finCongr e1) (finCongr e2) := by
    intro k hk e1 e2
    have hs : Theta1.D + k - Theta1.D = k := by omega
    rw [hW₃ (Theta1.D + k) (by omega)]
    funext i j
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Went hs]
    exact congrArg₂ (fun x y => Theta2.W k x y) (fccomp _ _ e1 i) (fccomp _ _ e2 j)
  have hb₃' : ∀ (k : ℕ) (hk : 1 ≤ k) (e1 : p ((Theta1.D + k) + 1) = Theta2.p (k + 1)),
      bb (Theta1.D + k) = fun i => Theta2.b k (finCongr e1 i) := by
    intro k hk e1
    have hs : Theta1.D + k - Theta1.D = k := by omega
    simp only [hb₃ (Theta1.D + k) (by omega)]
    funext i
    rw [bent hs]
    exact congrArg (fun x => Theta2.b k x) (fccomp _ _ e1 i)
  refine ⟨⟨Theta1.D + Theta2.D, p, W, bb⟩, rfl, hp0, hpD, ?_, ?_, ?_⟩
  · show (Finset.range (Theta1.D + Theta2.D + 2)).sup p ≤ max Theta1.width Theta2.width
    refine Finset.sup_le (fun k hk => ?_)
    have hk' : k < Theta1.D + Theta2.D + 2 := Finset.mem_range.mp hk
    by_cases h : k ≤ Theta1.D
    · rw [hp_le k h]
      have hm : k ∈ Finset.range (Theta1.D + 2) := Finset.mem_range.mpr (by omega)
      exact le_trans (Finset.le_sup (f := Theta1.p) hm) (le_max_left _ _)
    · rw [hp_gt k (by omega)]
      have hm : k - Theta1.D ∈ Finset.range (Theta2.D + 2) :=
        Finset.mem_range.mpr (by omega)
      exact le_trans (Finset.le_sup (f := Theta2.p) hm) (le_max_right _ _)
  · exact statopia_math_node_3453196409_3a794463 ⟨Theta1.D + Theta2.D, p, W, bb⟩ Theta1 Theta2 rfl
      hcompat hp_le
      (fun j hj1 hj2 => by
        show p (Theta1.D + j) = Theta2.p j
        rw [hp_gt (Theta1.D + j) (by omega)]
        congr 1
        omega)
      (fun k hk e1 e2 => by
        show W k = (Theta1.W k).submatrix (finCongr e1) (finCongr e2)
        rw [hW₁ k hk])
      (fun k hk e => by
        show bb k = fun i => Theta1.b k (finCongr e i)
        rw [hb₁ k hk])
      (fun e1 e2 => by
        show W Theta1.D = (Theta2.W 0 * (Theta1.W Theta1.D).submatrix
          (finCongr hcompat.symm) id).submatrix (finCongr e1) (finCongr e2)
        rw [hW₂])
      (fun e => by
        show bb Theta1.D = fun i =>
          (Theta2.W 0 *ᵥ (fun m => Theta1.b Theta1.D (finCongr hcompat.symm m)) + Theta2.b 0)
            (finCongr e i)
        rw [hb₂])
      (fun j hj1 hj2 e1 e2 => hW₃' j hj1 e1 e2)
      (fun j hj1 hj2 e => hb₃' j hj1 e)
  · intro x
    funext j
    have fcs : ∀ {a b : ℕ} (e1 e2 : a = b) (i : Fin b),
        (finCongr e1).symm i = (finCongr e2).symm i :=
      fun e1 e2 i => Fin.ext (by rw [finCongr_symm_apply_coe])
    have fca : ∀ {a b : ℕ} (e1 e2 : a = b) (i : Fin b),
        finCongr e1 ((finCongr e2).symm i) = i :=
      fun e1 e2 i => Fin.ext (by rw [finCongr_apply_coe, finCongr_symm_apply_coe])
    have fcb : ∀ {a b : ℕ} (e1 e2 : a = b) (i : Fin a),
        (finCongr e1).symm (finCongr e2 i) = i :=
      fun e1 e2 i => Fin.ext (by rw [finCongr_symm_apply_coe, finCongr_apply_coe])
    have fcc : ∀ {a b : ℕ} (e : a = b) (i : Fin b), Fin.cast e.symm i = (finCongr e).symm i := by
      intro a b e i
      cases e
      simp [finCongr_refl]
    have fcd : ∀ {a b : ℕ} (e : a = b) (i : Fin a), Fin.cast e i = (finCongr e) i := by
      intro a b e i
      cases e
      simp [finCongr_refl]
    have hS_le : ∀ (k : ℕ) (hk : k ≤ Theta1.D) (y : Fin (p 0) → ℝ) (i : Fin (p k)),
        (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState k y i
          = Theta1.hiddenState k (fun a => y ((finCongr hp0).symm a)) (finCongr (hp_le k hk) i) := by
      intro k
      induction k with
      | zero =>
        intro hk y i
        show y i = y ((finCongr hp0).symm (finCongr (hp_le 0 hk) i))
        rw [fcb hp0 (hp_le 0 hk) i]
      | succ k ih =>
        intro hk y i
        have hk' : k ≤ Theta1.D := by omega
        have hkd : k < Theta1.D := by omega
        have key : ∀ (e : p k = Theta1.p k),
            ((⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState k y) ∘ ⇑(finCongr e).symm
              = Theta1.hiddenState k (fun a => y ((finCongr hp0).symm a)) := by
          intro e
          funext i'
          simp only [Function.comp_apply]
          rw [ih hk' y ((finCongr e).symm i'), fca (hp_le k hk') e i']
        show reluVec (W k *ᵥ (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState k y + bb k) i
          = reluVec (Theta1.W k *ᵥ Theta1.hiddenState k (fun a => y ((finCongr hp0).symm a))
              + Theta1.b k) (finCongr (hp_le (k + 1) hk) i)
        simp only [reluVec, Pi.add_apply]
        have lhs1 : (W k *ᵥ (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState k y) i
            = (Theta1.W k *ᵥ Theta1.hiddenState k (fun a => y ((finCongr hp0).symm a)))
                (finCongr (hp_le (k + 1) hk) i) := by
          rw [hW₁ k hkd, Matrix.submatrix_mulVec_equiv]
          simp only [Function.comp_apply]
          rw [fc1 _ (hp_le (k + 1) hk) i, key _]
        have lhs2 : bb k i = Theta1.b k (finCongr (hp_le (k + 1) hk) i) := by
          simp only [hb₁ k hkd]
        rw [lhs1, lhs2]
    have hS : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ Theta2.D) (y : Fin (p 0) → ℝ)
        (i : Fin (p (Theta1.D + k))),
        (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState (Theta1.D + k) y i
          = Theta2.hiddenState k
              (fun m => Theta1.eval (fun a => y ((finCongr hp0).symm a)) (Fin.cast hcompat.symm m))
              (finCongr (show p (Theta1.D + k) = Theta2.p k by
                rw [hp_gt (Theta1.D + k) (by omega)]
                congr 1
                omega) i) := by
      intro k
      induction k with
      | zero =>
        intro hk1
        exact absurd hk1 (by omega)
      | succ k ih =>
        cases k with
        | zero =>
          intro hk1 hk2 y i
          have hbase : ∀ (e : p (Theta1.D + 1) = Theta2.p 1) (i' : Fin (p (Theta1.D + 1))),
              (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState (Theta1.D + 1) y i'
                = Theta2.hiddenState 1
                    (fun m => Theta1.eval (fun a => y ((finCongr hp0).symm a)) (Fin.cast hcompat.symm m))
                    (finCongr e i') := by
            intro e i'
            have harg : ((⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState Theta1.D y) ∘
                  ⇑(finCongr hJc).symm
                = Theta1.hiddenState Theta1.D (fun a => y ((finCongr hp0).symm a)) := by
              funext j'
              simp only [Function.comp_apply]
              rw [hS_le Theta1.D le_rfl y ((finCongr hJc).symm j')]
              rw [fc1 (hp_le Theta1.D le_rfl) hJc ((finCongr hJc).symm j'), fca hJc hJc j']
            have hB : Bmat.mulVec (Theta1.hiddenState Theta1.D (fun a => y ((finCongr hp0).symm a)))
                = (Theta1.W Theta1.D *ᵥ Theta1.hiddenState Theta1.D (fun a => y ((finCongr hp0).symm a)))
                    ∘ ⇑(finCongr hcompat.symm) := rfl
            have hbias : bb Theta1.D i'
                = (Amat.mulVec (fun m => Theta1.b Theta1.D (finCongr hcompat.symm m))) (finCongr hJr i')
                  + Theta2.b 0 (finCongr hJr i') := by
              rw [hb₂]
              show ((Amat *ᵥ (fun m => Theta1.b Theta1.D (finCongr hcompat.symm m)) + Theta2.b 0)
                (finCongr hJr i')) = _
              rw [Pi.add_apply]
            have hw : ((Theta1.W Theta1.D *ᵥ
                  Theta1.hiddenState Theta1.D (fun a => y ((finCongr hp0).symm a)))
                  ∘ ⇑(finCongr hcompat.symm)
                  + (fun m => Theta1.b Theta1.D (finCongr hcompat.symm m)))
                = (fun m => Theta1.eval (fun a => y ((finCongr hp0).symm a))
                    (Fin.cast hcompat.symm m)) := by
              funext m
              show (Theta1.W Theta1.D *ᵥ
                    Theta1.hiddenState Theta1.D (fun a => y ((finCongr hp0).symm a)))
                    (finCongr hcompat.symm m) + Theta1.b Theta1.D (finCongr hcompat.symm m)
                  = (Theta1.W Theta1.D *ᵥ
                      Theta1.hiddenState Theta1.D (fun a => y ((finCongr hp0).symm a))
                      + Theta1.b Theta1.D) (Fin.cast hcompat.symm m)
              rw [Pi.add_apply, fcd hcompat.symm m]
            have hA : (W Theta1.D *ᵥ (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState Theta1.D y) i'
                = ((Amat * Bmat).mulVec
                    (Theta1.hiddenState Theta1.D (fun a => y ((finCongr hp0).symm a))))
                    (finCongr hJr i') := by
              simp only [hW₂, Jmat, Matrix.submatrix_mulVec_equiv, Function.comp_apply]
              rw [fc1 _ hJr i', harg]
            have hmain : (W Theta1.D *ᵥ (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState Theta1.D y) i'
                  + bb Theta1.D i'
                = (Theta2.W 0 *ᵥ (fun m => Theta1.eval (fun a => y ((finCongr hp0).symm a))
                    (Fin.cast hcompat.symm m))) (finCongr hJr i') + Theta2.b 0 (finCongr hJr i') := by
              rw [hA, hbias, ← Matrix.mulVec_mulVec, hB, ← add_assoc, ← Pi.add_apply,
                ← Matrix.mulVec_add, hw]
            rw [show (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState (Theta1.D + 1) y
                = reluVec (W Theta1.D *ᵥ
                    (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState Theta1.D y + bb Theta1.D)
                from rfl]
            rw [show Theta2.hiddenState 1
                (fun m => Theta1.eval (fun a => y ((finCongr hp0).symm a)) (Fin.cast hcompat.symm m))
                = reluVec (Theta2.W 0 *ᵥ (fun m => Theta1.eval (fun a => y ((finCongr hp0).symm a))
                    (Fin.cast hcompat.symm m)) + Theta2.b 0) from rfl]
            simp only [reluVec, Pi.add_apply]
            rw [hmain, fc1 hJr e i']
          exact hbase _ i
        | succ j =>
          intro hk1 hk2 y i
          have hE1 : p ((Theta1.D + (j + 1)) + 1) = Theta2.p ((j + 1) + 1) := by
            rw [hp_gt ((Theta1.D + (j + 1)) + 1) (by omega)]
            congr 1
            omega
          have hE2 : p (Theta1.D + (j + 1)) = Theta2.p (j + 1) := by
            rw [hp_gt (Theta1.D + (j + 1)) (by omega)]
            congr 1
            omega
          have key : ∀ (e : p (Theta1.D + (j + 1)) = Theta2.p (j + 1)),
              ((⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState (Theta1.D + (j + 1)) y) ∘
                  ⇑(finCongr e).symm
                = Theta2.hiddenState (j + 1)
                    (fun m => Theta1.eval (fun a => y ((finCongr hp0).symm a))
                      (Fin.cast hcompat.symm m)) := by
            intro e
            funext i'
            simp only [Function.comp_apply]
            rw [ih (by omega) (by omega) y ((finCongr e).symm i'), fca _ e i']
          have hstep : ∀ (e : p (Theta1.D + ((j + 1) + 1)) = Theta2.p ((j + 1) + 1))
              (i' : Fin (p (Theta1.D + ((j + 1) + 1)))),
              (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState (Theta1.D + ((j + 1) + 1)) y i'
                = Theta2.hiddenState ((j + 1) + 1)
                    (fun m => Theta1.eval (fun a => y ((finCongr hp0).symm a))
                      (Fin.cast hcompat.symm m))
                    (finCongr e i') := by
            intro e i'
            rw [show (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState (Theta1.D + ((j + 1) + 1)) y
                = reluVec (W (Theta1.D + (j + 1)) *ᵥ
                    (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState (Theta1.D + (j + 1)) y
                    + bb (Theta1.D + (j + 1))) from rfl]
            rw [show Theta2.hiddenState ((j + 1) + 1)
                (fun m => Theta1.eval (fun a => y ((finCongr hp0).symm a))
                  (Fin.cast hcompat.symm m))
                = reluVec (Theta2.W (j + 1) *ᵥ Theta2.hiddenState (j + 1)
                    (fun m => Theta1.eval (fun a => y ((finCongr hp0).symm a))
                      (Fin.cast hcompat.symm m))
                    + Theta2.b (j + 1)) from rfl]
            simp only [reluVec, Pi.add_apply]
            have lhs1 : (W (Theta1.D + (j + 1)) *ᵥ
                  (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState (Theta1.D + (j + 1)) y) i'
                = (Theta2.W (j + 1) *ᵥ Theta2.hiddenState (j + 1)
                    (fun m => Theta1.eval (fun a => y ((finCongr hp0).symm a))
                      (Fin.cast hcompat.symm m)))
                    (finCongr e i') := by
              rw [hW₃' (j + 1) (by omega) hE1 hE2, Matrix.submatrix_mulVec_equiv]
              simp only [Function.comp_apply]
              rw [fc1 hE1 e i', key hE2]
              rfl
            have lhs2 : bb (Theta1.D + (j + 1)) i' = Theta2.b (j + 1) (finCongr e i') := by
              simp only [hb₃' (j + 1) (by omega) hE1]
              rw [fc1 hE1 e i']
              rfl
            rw [lhs1, lhs2]
          exact hstep _ i
    have hx2 : (fun k : Fin (Theta1.p 0) => x (Fin.cast hp0.symm k))
        = fun a => x ((finCongr hp0).symm a) := by
      funext k
      rw [fcc hp0 k]
    rw [show (fun i : Fin (Theta2.p 0) =>
          Theta1.eval (fun k : Fin (Theta1.p 0) => x (Fin.cast hp0.symm k)) (Fin.cast hcompat.symm i))
        = fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
            (Fin.cast hcompat.symm m) from by rw [hx2]]
    rw [show (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).eval x
        = W (Theta1.D + Theta2.D) *ᵥ
            (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState (Theta1.D + Theta2.D) x
            + bb (Theta1.D + Theta2.D) from rfl]
    rw [show Theta2.eval (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
          (Fin.cast hcompat.symm m))
        = Theta2.W Theta2.D *ᵥ Theta2.hiddenState Theta2.D
            (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a)) (Fin.cast hcompat.symm m))
            + Theta2.b Theta2.D from rfl]
    simp only [Pi.add_apply]
    rcases Nat.eq_zero_or_pos Theta2.D with h0 | hpos
    · have hlev : Theta1.D + Theta2.D = Theta1.D := by omega
      have cW : ∀ (k k' : ℕ) (h : k = k') (i : Fin (p (k + 1))) (j : Fin (p k)),
          W k i j = W k' (finCongr (congrArg (fun n => p (n + 1)) h) i)
            (finCongr (congrArg p h) j) := by
        intro k k' h i j
        cases h
        rw [fc0 _ i, fc0 _ j]
      have cB : ∀ (k k' : ℕ) (h : k = k') (i : Fin (p (k + 1))),
          bb k i = bb k' (finCongr (congrArg (fun n => p (n + 1)) h) i) := by
        intro k k' h i
        cases h
        rw [fc0 _ i]
      have cH : ∀ (k k' : ℕ) (h : k = k') (y : Fin (p 0) → ℝ) (i : Fin (p k)),
          (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState k y i
            = (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState k' y
                (finCongr (congrArg p h) i) := by
        intro k k' h y i
        cases h
        rw [fc0 _ i]
      have cH2 : ∀ (k k' : ℕ) (h : k = k') (y : Fin (Theta2.p 0) → ℝ)
          (i : Fin (Theta2.p k)),
          Theta2.hiddenState k y i
            = Theta2.hiddenState k' y (finCongr (congrArg Theta2.p h) i) := by
        intro k k' h y i
        cases h
        rw [fc0 _ i]
      have hWL : W (Theta1.D + Theta2.D)
          = (W Theta1.D).submatrix (finCongr (congrArg (fun n => p (n + 1)) hlev))
              (finCongr (congrArg p hlev)) := by
        funext i j'
        rw [Matrix.submatrix_apply]
        exact cW (Theta1.D + Theta2.D) Theta1.D hlev i j'
      have hcomp : ((⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState
            (Theta1.D + Theta2.D) x) ∘ ⇑(finCongr (congrArg p hlev)).symm
          = (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState Theta1.D x := by
        funext i'
        simp only [Function.comp_apply]
        rw [cH (Theta1.D + Theta2.D) Theta1.D hlev x
          ((finCongr (congrArg p hlev)).symm i')]
        exact congrArg (fun v => (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState
          Theta1.D x v) (fca (congrArg p hlev) (congrArg p hlev) i')
      have hargL : ((⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState Theta1.D x)
            ∘ ⇑(finCongr hJc).symm
          = Theta1.hiddenState Theta1.D (fun a => x ((finCongr hp0).symm a)) := by
        funext j'
        simp only [Function.comp_apply]
        rw [hS_le Theta1.D le_rfl x ((finCongr hJc).symm j')]
        rw [fc1 (hp_le Theta1.D le_rfl) hJc ((finCongr hJc).symm j'), fca hJc hJc j']
      have hBx : Bmat.mulVec (Theta1.hiddenState Theta1.D (fun a => x ((finCongr hp0).symm a)))
          = (Theta1.W Theta1.D *ᵥ
              Theta1.hiddenState Theta1.D (fun a => x ((finCongr hp0).symm a)))
              ∘ ⇑(finCongr hcompat.symm) := rfl
      have hwx : ((Theta1.W Theta1.D *ᵥ
            Theta1.hiddenState Theta1.D (fun a => x ((finCongr hp0).symm a)))
            ∘ ⇑(finCongr hcompat.symm)
            + (fun m => Theta1.b Theta1.D (finCongr hcompat.symm m)))
          = (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
              (Fin.cast hcompat.symm m)) := by
        funext m
        show (Theta1.W Theta1.D *ᵥ
              Theta1.hiddenState Theta1.D (fun a => x ((finCongr hp0).symm a)))
              (finCongr hcompat.symm m) + Theta1.b Theta1.D (finCongr hcompat.symm m)
            = (Theta1.W Theta1.D *ᵥ
                Theta1.hiddenState Theta1.D (fun a => x ((finCongr hp0).symm a))
                + Theta1.b Theta1.D) (Fin.cast hcompat.symm m)
        rw [Pi.add_apply, fcd hcompat.symm m]
      have hrow0 : finCongr hJr (finCongr (congrArg (fun n => p (n + 1)) hlev)
            (Fin.cast hpD.symm j))
          = finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j := by
        rw [fcc hpD j]
        exact Fin.ext (by simp [finCongr_apply_coe, finCongr_symm_apply_coe])
      have lhsall : (W (Theta1.D + Theta2.D) *ᵥ
            (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState (Theta1.D + Theta2.D) x)
            (Fin.cast hpD.symm j) + bb (Theta1.D + Theta2.D) (Fin.cast hpD.symm j)
          = (Amat *ᵥ (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
              (Fin.cast hcompat.symm m)))
              (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j)
            + Theta2.b 0 (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j) := by
        have hm : (W (Theta1.D + Theta2.D) *ᵥ
              (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState (Theta1.D + Theta2.D) x)
              (Fin.cast hpD.symm j)
            = ((Amat * Bmat).mulVec
                (Theta1.hiddenState Theta1.D (fun a => x ((finCongr hp0).symm a))))
                (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j) := by
          rw [hWL, Matrix.submatrix_mulVec_equiv]
          simp only [Function.comp_apply]
          rw [hcomp]
          simp only [hW₂, Jmat, Matrix.submatrix_mulVec_equiv, Function.comp_apply]
          rw [hrow0, hargL]
        have hbias : bb (Theta1.D + Theta2.D) (Fin.cast hpD.symm j)
            = (Amat.mulVec (fun m => Theta1.b Theta1.D (finCongr hcompat.symm m)))
                (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j)
              + Theta2.b 0 (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j) := by
          rw [cB (Theta1.D + Theta2.D) Theta1.D hlev (Fin.cast hpD.symm j), hb₂]
          show ((Amat *ᵥ (fun m => Theta1.b Theta1.D (finCongr hcompat.symm m)) + Theta2.b 0)
            (finCongr hJr (finCongr (congrArg (fun n => p (n + 1)) hlev)
              (Fin.cast hpD.symm j)))) = _
          rw [Pi.add_apply, hrow0]
        have hcomb : ((Amat * Bmat).mulVec
              (Theta1.hiddenState Theta1.D (fun a => x ((finCongr hp0).symm a))))
              (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j)
            + ((Amat.mulVec (fun m => Theta1.b Theta1.D (finCongr hcompat.symm m)))
                (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j)
              + Theta2.b 0 (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j))
            = (Amat *ᵥ (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
                (Fin.cast hcompat.symm m)))
                (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j)
              + Theta2.b 0 (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j) := by
          rw [← Matrix.mulVec_mulVec, ← add_assoc, ← Pi.add_apply, ← Matrix.mulVec_add,
            show Bmat.mulVec
                (Theta1.hiddenState Theta1.D (fun a => x ((finCongr hp0).symm a)))
                + (fun m => Theta1.b Theta1.D (finCongr hcompat.symm m))
              = (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
                  (Fin.cast hcompat.symm m)) from by rw [hBx, hwx]]
        rw [hm, hbias, hcomb]
      have rhsval : (Theta2.W Theta2.D *ᵥ Theta2.hiddenState Theta2.D
            (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
              (Fin.cast hcompat.symm m))) j + Theta2.b Theta2.D j
          = (Theta2.W 0 *ᵥ (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
              (Fin.cast hcompat.symm m)))
              (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j)
            + Theta2.b 0 (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j) := by
        have hW0 : Theta2.W Theta2.D = (Theta2.W 0).submatrix
            (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0))
            (finCongr (congrArg Theta2.p h0)) := by
          funext i j'
          rw [Matrix.submatrix_apply]
          exact Went h0 i j'
        have hb0 : Theta2.b Theta2.D = fun i =>
            Theta2.b 0 (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) i) := by
          funext i
          exact bent h0 i
        have hkey0 : (Theta2.hiddenState Theta2.D
              (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
                (Fin.cast hcompat.symm m)))
            ∘ ⇑(finCongr (congrArg Theta2.p h0)).symm
            = (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
                (Fin.cast hcompat.symm m)) := by
          funext i
          simp only [Function.comp_apply]
          show Theta2.hiddenState Theta2.D
              (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
                (Fin.cast hcompat.symm m)) ((finCongr (congrArg Theta2.p h0)).symm i)
            = (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
                (Fin.cast hcompat.symm m)) i
          rw [cH2 Theta2.D 0 h0 _ ((finCongr (congrArg Theta2.p h0)).symm i), fca _ _ i]
          rfl
        rw [hW0, hb0, Matrix.submatrix_mulVec_equiv, hkey0] <;> rfl
      have hAmat : ((Amat *ᵥ (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
            (Fin.cast hcompat.symm m)))
              (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j))
          = ((Theta2.W 0 *ᵥ (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
              (Fin.cast hcompat.symm m)))
              (finCongr (congrArg (fun n => Theta2.p (n + 1)) h0) j)) := rfl
      rw [lhsall, rhsval, hAmat]
    · have hD2 : 1 ≤ Theta2.D := hpos
      have e1 : p ((Theta1.D + Theta2.D) + 1) = Theta2.p (Theta2.D + 1) := by
        rw [hp_gt ((Theta1.D + Theta2.D) + 1) (by omega)]
        congr 1
        omega
      have e2 : p (Theta1.D + Theta2.D) = Theta2.p Theta2.D := by
        rw [hp_gt (Theta1.D + Theta2.D) (by omega)]
        congr 1
        omega
      have key : ((⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState (Theta1.D + Theta2.D) x) ∘
            ⇑(finCongr e2).symm
          = Theta2.hiddenState Theta2.D
              (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
                (Fin.cast hcompat.symm m)) := by
        funext i'
        simp only [Function.comp_apply]
        rw [hS Theta2.D hD2 le_rfl x ((finCongr e2).symm i')]
        exact congrArg (fun v => Theta2.hiddenState Theta2.D
          (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
            (Fin.cast hcompat.symm m)) v) (fca _ e2 i')
      have hrow : finCongr e1 (Fin.cast hpD.symm j) = j := by
        rw [fcc hpD j]
        exact fca e1 hpD j
      have key2 : (W (Theta1.D + Theta2.D) *ᵥ
            (⟨Theta1.D + Theta2.D, p, W, bb⟩ : Net).hiddenState (Theta1.D + Theta2.D) x)
            (Fin.cast hpD.symm j)
          = (Theta2.W Theta2.D *ᵥ Theta2.hiddenState Theta2.D
              (fun m => Theta1.eval (fun a => x ((finCongr hp0).symm a))
                (Fin.cast hcompat.symm m))) j := by
        rw [hW₃' Theta2.D hD2 e1 e2, Matrix.submatrix_mulVec_equiv]
        simp only [Function.comp_apply]
        rw [hrow, key]
      have key2b : bb (Theta1.D + Theta2.D) (Fin.cast hpD.symm j)
          = Theta2.b Theta2.D j := by
        rw [hb₃' Theta2.D hD2 e1]
        simp only []
        rw [hrow]
      rw [key2, key2b]
  /- @proof-region region.target-node.session.090183dee209689c end -/

end Statlib.Imported

