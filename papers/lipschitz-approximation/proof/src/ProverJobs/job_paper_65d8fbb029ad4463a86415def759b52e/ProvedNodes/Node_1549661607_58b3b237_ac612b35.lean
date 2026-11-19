import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3531471528_723971ca_885ca61f

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1549661607_58b3b237 : ∀ (d W D0 L : ℕ) (N : ReLUNet W D0)
    (hd : 1 ≤ d) (hW : 1 ≤ W) (hD0 : 1 ≤ D0) (hD0L : D0 ≤ L),
    ∃ M : ReLUNet W L,
      (∀ x ∈ unitCube d, netFun M x = netFun N x) ∧ M.rho d ≤ N.rho d := by
  /- @proof-region region.target-node.session.38788c54194943fb begin -/
  intro d W D0 L N hd hW hD0 hD0L
  rcases eq_or_lt_of_le hD0L with rfl | hlt
  · refine ⟨N, fun x _ => rfl, le_refl _⟩
  · -- case D0 < L
    have hpad : Continuous (fun x : Fin d → ℝ => fun i : Fin W =>
        if h : (i : ℕ) < d then x ⟨i, h⟩ else 0) := by
      apply continuous_pi
      intro i
      by_cases hi : (i : ℕ) < d
      · have he : (fun x : Fin d → ℝ => (if h : (i:ℕ) < d then x ⟨i, h⟩ else 0))
            = (fun x => x ⟨i, hi⟩) := by
          funext x; rw [dif_pos hi]
        rw [he]
        exact continuous_apply (⟨(i : ℕ), hi⟩ : Fin d)
      · have he : (fun x : Fin d → ℝ => (if h : (i:ℕ) < d then x ⟨i, h⟩ else 0))
            = (fun _ => (0:ℝ)) := by
          funext x; rw [dif_neg hi]
        rw [he]
        exact continuous_const
    have haff : ∀ (M : Matrix (Fin W) (Fin W) ℝ) (β : Fin W → ℝ),
        Continuous (fun y : Fin W → ℝ => affineMap M β y) := by
      intro M β
      unfold affineMap
      apply continuous_pi
      intro i
      have hsum : Continuous (fun y : Fin W → ℝ => ∑ j, M i j * y j) :=
        continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j))
      have he : (fun y : Fin W → ℝ => (M.mulVec y) i + β i)
          = (fun y => (∑ j, M i j * y j) + β i) := by
        funext y; rfl
      rw [he]
      exact hsum.add continuous_const
    have hrelu : Continuous (fun y : Fin W → ℝ => reluVec y) := by
      apply continuous_pi
      intro i
      have he : (fun y : Fin W → ℝ => reluVec y i) = (fun y => max (y i) 0) := by
        funext y; simp [reluVec, relu]
      rw [he]
      exact (continuous_apply i).max continuous_const
    have hRL : ∀ (Ls : List (Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ))),
        Continuous (fun y : Fin W → ℝ => runLayers y Ls) := by
      intro Ls
      induction Ls with
      | nil => simpa [runLayers] using (continuous_id : Continuous (fun (y : Fin W → ℝ) => y))
      | cons p rest ih =>
        cases rest with
        | nil => simpa [runLayers] using haff p.1 p.2
        | cons q rest2 =>
          have hcomp : Continuous (fun y : Fin W → ℝ =>
              runLayers (reluVec (affineMap p.1 p.2 y)) (q :: rest2)) :=
            ih.comp (hrelu.comp (haff p.1 p.2))
          simpa [runLayers] using hcomp
    have hout : Continuous (fun y : Fin W → ℝ => outCoord y) := by
      by_cases hW0 : 0 < W
      · have he : (fun y : Fin W → ℝ => outCoord y) = (fun y => y ⟨0, hW0⟩) := by
          funext y; unfold outCoord; rw [dif_pos hW0]
        rw [he]
        exact continuous_apply (⟨0, hW0⟩ : Fin W)
      · have he : (fun y : Fin W → ℝ => outCoord y) = (fun _ => (0:ℝ)) := by
          funext y; unfold outCoord; rw [dif_neg hW0]
        rw [he]
        exact continuous_const
    have hcont : Continuous (netFun (d := d) N) := by
      unfold netFun
      exact hout.comp ((hRL N.layers).comp hpad)
    have hcpt : IsCompact (unitCube d) := by
      rw [unitCube]
      exact isCompact_Icc
    obtain ⟨m, hm⟩ := hcpt.bddBelow_image (f := netFun (d := d) N) hcont.continuousOn
    have hm' : ∀ b ∈ netFun (d := d) N '' (unitCube d), m ≤ b := hm
    set c : ℝ := (∑ i : Fin W, |N.bias ⟨D0, Nat.lt_succ_self D0⟩ i|) + |m| + 1 with hc
    have hsumpos : (0:ℝ) ≤ ∑ i : Fin W, |N.bias ⟨D0, Nat.lt_succ_self D0⟩ i| :=
      Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have hc0 : (0:ℝ) ≤ c := by rw [hc]; have := abs_nonneg m; linarith
    have hcb : ∀ i : Fin W, -(N.bias ⟨D0, Nat.lt_succ_self D0⟩ i) ≤ c := by
      intro i
      have hle : |N.bias ⟨D0, Nat.lt_succ_self D0⟩ i| ≤
          ∑ j : Fin W, |N.bias ⟨D0, Nat.lt_succ_self D0⟩ j| :=
        Finset.single_le_sum (f := fun j => |N.bias ⟨D0, Nat.lt_succ_self D0⟩ j|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have hneg : -(N.bias ⟨D0, Nat.lt_succ_self D0⟩ i) ≤
          |N.bias ⟨D0, Nat.lt_succ_self D0⟩ i| := by
        have := neg_abs_le (N.bias ⟨D0, Nat.lt_succ_self D0⟩ i); linarith
      rw [hc]; have := abs_nonneg m; linarith
    have hcmin : ∀ x ∈ unitCube d, -(netFun (d := d) N x) ≤ c := by
      intro x hx
      have hle : m ≤ netFun (d := d) N x := hm' _ ⟨x, hx, rfl⟩
      rw [hc]
      have h2 := neg_abs_le m
      have h3 := abs_nonneg m
      linarith
    let Wt : Fin (L + 1) → Matrix (Fin W) (Fin W) ℝ := fun ℓ =>
      if h : (ℓ : ℕ) < D0 then N.weight ⟨(ℓ:ℕ), Nat.lt_succ_of_lt h⟩
      else if _h2 : (ℓ : ℕ) = D0 then
        (fun i j => if (i : ℕ) = 0 then N.weight ⟨D0, Nat.lt_succ_self D0⟩ i j else 0)
      else 1
    let Bs : Fin (L + 1) → (Fin W → ℝ) := fun ℓ =>
      if h : (ℓ : ℕ) < D0 then N.bias ⟨(ℓ:ℕ), Nat.lt_succ_of_lt h⟩
      else if _h2 : (ℓ : ℕ) = D0 then
        (fun i => if (i : ℕ) = 0 then N.bias ⟨D0, Nat.lt_succ_self D0⟩ i + c else c)
      else if _h3 : (ℓ : ℕ) = L then (fun i => if (i : ℕ) = 0 then -c else 0)
      else 0
    refine ⟨⟨Wt, Bs⟩, ?_, ?_⟩
    · intro x hx
      have hW0 : 0 < W := lt_of_lt_of_le Nat.zero_lt_one hW
      have hrelu_id : ∀ v : Fin W → ℝ, (∀ i, 0 ≤ v i) → reluVec v = v := by
        intro v hv
        funext i
        rw [reluVec, relu]
        exact max_eq_left (hv i)
      have happ : ∀ (Ls : List (Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ))) (y : Fin W → ℝ)
          (p : Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ)),
          runLayers y (Ls ++ [p]) =
            affineMap p.1 p.2 (Ls.foldl (fun v q => reluVec (affineMap q.1 q.2 v)) y) := by
        intro Ls
        induction Ls with
        | nil =>
          intro y p
          simp only [List.nil_append, runLayers, List.foldl_nil]
        | cons q qs ih =>
          intro y p
          cases qs with
          | nil =>
            simp only [List.cons_append, List.nil_append, runLayers, List.foldl_cons,
              List.foldl_nil]
          | cons r qs' =>
            simp only [List.cons_append, runLayers, List.foldl_cons]
            exact ih (reluVec (affineMap q.1 q.2 y)) p
      have hNsplit : N.layers =
          List.ofFn (fun i : Fin D0 => (N.weight i.castSucc, N.bias i.castSucc)) ++
            [(N.weight ⟨D0, Nat.lt_succ_self D0⟩, N.bias ⟨D0, Nat.lt_succ_self D0⟩)] := by
        rw [ReLUNet.layers, List.ofFn_succ', List.concat_eq_append]
        rfl
      have hMsplit : (⟨Wt, Bs⟩ : ReLUNet W L).layers =
          List.ofFn (fun i : Fin L => (Wt i.castSucc, Bs i.castSucc)) ++
            [((1 : Matrix (Fin W) (Fin W) ℝ), (fun i : Fin W => if (i : ℕ) = 0 then -c else 0))] := by
        rw [ReLUNet.layers, List.ofFn_succ', List.concat_eq_append]
        dsimp only
        have hvl : ((Fin.last L : Fin (L+1)) : ℕ) = L := rfl
        suffices h : (Wt (Fin.last L), Bs (Fin.last L)) =
            ((1 : Matrix (Fin W) (Fin W) ℝ), (fun i : Fin W => if (i : ℕ) = 0 then -c else 0)) by
          rw [h]
        rw [Prod.mk.injEq]
        constructor
        · simp only [Wt]
          rw [dif_neg (by rw [hvl]; omega : ¬ ((Fin.last L : Fin (L+1)) : ℕ) < D0),
              dif_neg (by rw [hvl]; omega : ¬ ((Fin.last L : Fin (L+1)) : ℕ) = D0)]
        · simp only [Bs]
          rw [dif_neg (by rw [hvl]; omega : ¬ ((Fin.last L : Fin (L+1)) : ℕ) < D0),
              dif_neg (by rw [hvl]; omega : ¬ ((Fin.last L : Fin (L+1)) : ℕ) = D0),
              dif_pos hvl]
      have hfirst : List.take D0 (List.ofFn (fun i : Fin L => (Wt i.castSucc, Bs i.castSucc))) =
          List.ofFn (fun i : Fin D0 => (N.weight i.castSucc, N.bias i.castSucc)) := by
        rw [← Fin.ofFn_take_eq_take_ofFn (Nat.le_of_lt hlt)]
        congr 1
        funext i
        simp only [Fin.take]
        apply Prod.ext
        · simp only [Wt]
          rw [dif_pos (show ((Fin.castLE (Nat.le_of_lt hlt) i).castSucc : ℕ) < D0 from i.isLt)]
          rfl
        · simp only [Bs]
          rw [dif_pos (show ((Fin.castLE (Nat.le_of_lt hlt) i).castSucc : ℕ) < D0 from i.isLt)]
          rfl
      let pad : Fin W → ℝ := fun i => if h : (i : ℕ) < d then x ⟨i, h⟩ else 0
      have hNcoord : netFun (d := d) N x = (runLayers pad N.layers) ⟨0, hW0⟩ := by
        change outCoord (runLayers pad N.layers) = (runLayers pad N.layers) ⟨0, hW0⟩
        unfold outCoord
        rw [dif_pos hW0]
      have hMcoord : netFun (d := d) (⟨Wt, Bs⟩ : ReLUNet W L) x =
          (runLayers pad (⟨Wt, Bs⟩ : ReLUNet W L).layers) ⟨0, hW0⟩ := by
        change outCoord (runLayers pad (⟨Wt, Bs⟩ : ReLUNet W L).layers) =
          (runLayers pad (⟨Wt, Bs⟩ : ReLUNet W L).layers) ⟨0, hW0⟩
        unfold outCoord
        rw [dif_pos hW0]
      rw [hMcoord, hNcoord]
      have hrest : List.drop D0 (List.ofFn (fun i : Fin L => (Wt i.castSucc, Bs i.castSucc))) =
          ((fun (i j : Fin W) => if (i : ℕ) = 0 then N.weight ⟨D0, Nat.lt_succ_self D0⟩ i j else 0),
            (fun (i : Fin W) => if (i : ℕ) = 0 then N.bias ⟨D0, Nat.lt_succ_self D0⟩ i + c else c))
          :: List.replicate (L - 1 - D0)
              ((1 : Matrix (Fin W) (Fin W) ℝ), (0 : Fin W → ℝ)) := by
        apply List.ext_getElem
        · simp [List.length_drop, List.length_ofFn, List.length_replicate]
          omega
        · intro n h1 h2
          rw [List.getElem_drop, List.getElem_ofFn]
          rcases n with _ | k
          · simp only [List.getElem_cons_zero]
            apply Prod.ext
            · simp only [Wt]
              have hvl : (↑((⟨D0 + 0, by omega⟩ : Fin L).castSucc) : ℕ) = D0 + 0 := rfl
              rw [hvl, Nat.add_zero, dif_neg (by omega), dif_pos (by omega)]
            · simp only [Bs]
              have hvl : (↑((⟨D0 + 0, by omega⟩ : Fin L).castSucc) : ℕ) = D0 + 0 := rfl
              rw [hvl, Nat.add_zero, dif_neg (by omega), dif_pos (by omega)]
          · simp only [List.length_drop, List.length_ofFn] at h1
            have hPa : D0 + (k + 1) < L := by omega
            simp only [List.getElem_cons_succ, List.getElem_replicate]
            apply Prod.ext
            · simp only [Wt]
              have hvl : (↑((⟨D0 + (k + 1), hPa⟩ : Fin L).castSucc) : ℕ) = D0 + (k + 1) := rfl
              rw [hvl, dif_neg (by omega), dif_neg (by omega)]
            · simp only [Bs]
              have hvl : (↑((⟨D0 + (k + 1), hPa⟩ : Fin L).castSucc) : ℕ) = D0 + (k + 1) := rfl
              rw [hvl, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      set step : (Fin W → ℝ) → (Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ)) → (Fin W → ℝ) :=
        fun v q => reluVec (affineMap q.1 q.2 v) with hstep
      set s : Fin W → ℝ :=
        (List.ofFn (fun i : Fin D0 => (N.weight i.castSucc, N.bias i.castSucc))).foldl step pad with hs
      set Af : Matrix (Fin W) (Fin W) ℝ :=
        fun i j => if (i : ℕ) = 0 then N.weight ⟨D0, Nat.lt_succ_self D0⟩ i j else 0 with hAf
      set Bf : Fin W → ℝ :=
        fun i => if (i : ℕ) = 0 then N.bias ⟨D0, Nat.lt_succ_self D0⟩ i + c else c with hBf
      set w0 : Fin W → ℝ := affineMap Af Bf s with hw0
      have hfold_rep : ∀ (k : ℕ) (v : Fin W → ℝ), (∀ i, 0 ≤ v i) →
          (List.replicate k ((1 : Matrix (Fin W) (Fin W) ℝ), (0 : Fin W → ℝ))).foldl step v = v := by
        intro k
        induction k with
        | zero => intro v _; rfl
        | succ k ih =>
          intro v hv
          rw [List.replicate_succ, List.foldl_cons]
          have hid : step v ((1 : Matrix (Fin W) (Fin W) ℝ), (0 : Fin W → ℝ)) = v := by
            have h1 : affineMap (1 : Matrix (Fin W) (Fin W) ℝ) (0 : Fin W → ℝ) v = v := by
              funext i; simp [affineMap, Matrix.one_mulVec]
            rw [hstep]
            change reluVec (affineMap (1 : Matrix (Fin W) (Fin W) ℝ) (0 : Fin W → ℝ) v) = v
            rw [h1, hrelu_id v hv]
          rw [hid]
          exact ih v hv
      have hNrun : runLayers pad N.layers =
          affineMap (N.weight ⟨D0, Nat.lt_succ_self D0⟩) (N.bias ⟨D0, Nat.lt_succ_self D0⟩) s := by
        rw [hNsplit]
        exact happ (List.ofFn (fun i : Fin D0 => (N.weight i.castSucc, N.bias i.castSucc))) pad
          (N.weight ⟨D0, Nat.lt_succ_self D0⟩, N.bias ⟨D0, Nat.lt_succ_self D0⟩)
      have hMrun : runLayers pad (⟨Wt, Bs⟩ : ReLUNet W L).layers =
          affineMap (1 : Matrix (Fin W) (Fin W) ℝ) (fun i : Fin W => if (i : ℕ) = 0 then -c else 0)
            ((List.ofFn (fun i : Fin L => (Wt i.castSucc, Bs i.castSucc))).foldl step pad) := by
        rw [hMsplit]
        exact happ (List.ofFn (fun i : Fin L => (Wt i.castSucc, Bs i.castSucc))) pad
          ((1 : Matrix (Fin W) (Fin W) ℝ), (fun i : Fin W => if (i : ℕ) = 0 then -c else 0))
      have hMfold : (List.ofFn (fun i : Fin L => (Wt i.castSucc, Bs i.castSucc))).foldl step pad =
          reluVec w0 := by
        rw [← List.take_append_drop D0 (List.ofFn (fun i : Fin L => (Wt i.castSucc, Bs i.castSucc))),
          List.foldl_append, hfirst, ← hs, hrest, List.foldl_cons]
        rw [show step s (Af, Bf) = reluVec w0 from rfl]
        exact hfold_rep _ _ (fun i => le_max_right (w0 i) 0)
      rw [hMrun, hMfold, hNrun]
      have hA0 : ∀ j, Af ⟨0, hW0⟩ j = N.weight ⟨D0, Nat.lt_succ_self D0⟩ ⟨0, hW0⟩ j := by
        intro j; rw [hAf]; simp
      have hmul0 : (Af.mulVec s) ⟨0, hW0⟩ =
          ((N.weight ⟨D0, Nat.lt_succ_self D0⟩).mulVec s) ⟨0, hW0⟩ := by
        rw [show (Af.mulVec s) ⟨0, hW0⟩ = ∑ j, Af ⟨0, hW0⟩ j * s j from rfl,
            show ((N.weight ⟨D0, Nat.lt_succ_self D0⟩).mulVec s) ⟨0, hW0⟩ =
              ∑ j, N.weight ⟨D0, Nat.lt_succ_self D0⟩ ⟨0, hW0⟩ j * s j from rfl]
        exact Finset.sum_congr rfl (fun j _ => by rw [hA0 j])
      have hw0coord : w0 ⟨0, hW0⟩ =
          (affineMap (N.weight ⟨D0, Nat.lt_succ_self D0⟩) (N.bias ⟨D0, Nat.lt_succ_self D0⟩) s)
            ⟨0, hW0⟩ + c := by
        simp only [hw0, affineMap]
        rw [hmul0]
        have hB0 : Bf ⟨0, hW0⟩ = N.bias ⟨D0, Nat.lt_succ_self D0⟩ ⟨0, hW0⟩ + c := by
          rw [hBf]; simp
        rw [hB0]
        ring
      have hnonneg : 0 ≤ w0 ⟨0, hW0⟩ := by
        rw [hw0coord]
        have hNbas : (affineMap (N.weight ⟨D0, Nat.lt_succ_self D0⟩) (N.bias ⟨D0, Nat.lt_succ_self D0⟩) s)
            ⟨0, hW0⟩ = netFun (d := d) N x := by
          rw [← hNrun, ← hNcoord]
        rw [hNbas]
        have hcm := hcmin x hx
        linarith
      have hLHS : (affineMap (1 : Matrix (Fin W) (Fin W) ℝ) (fun i : Fin W => if (i : ℕ) = 0 then -c else 0)
            (reluVec w0)) ⟨0, hW0⟩ = w0 ⟨0, hW0⟩ - c := by
        simp only [affineMap]
        rw [Matrix.one_mulVec]
        simp only [if_pos trivial, reluVec, relu, max_eq_left hnonneg]
        ring
      rw [hLHS, hw0coord]
      ring
    · exact statopia_math_node_3531471528_723971ca d W D0 L N c hW hD0 hlt
  /- @proof-region region.target-node.session.38788c54194943fb end -/

end Statlib.Imported
end

