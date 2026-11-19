import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_154337137_0d6ae6e6_db7eaefe
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4042412331_12f7e441_b72eaba4

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
set_option maxHeartbeats 1000000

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
theorem statopia_math_node_2413601690_d3070dfa : ∀ (S W : ℕ) (hSW : S ≤ W) (Adm : (Fin S → ℝ) → Prop) (L : List SSNN)
    (hdepth : ∀ (Th : SSNN) (hTh : Th ∈ L), Th.depth = 2)
    (hin : ∀ (Th : SSNN) (hTh : Th ∈ L), Th.dim 0 = S)
    (hout : ∀ (Th : SSNN) (hTh : Th ∈ L), Th.dim (Th.depth + 1) = S)
    (hwidth : ∀ (Th : SSNN) (hTh : Th ∈ L), ∀ j : ℕ, j ≤ 3 → Th.dim j ≤ W)
    (hnonneg : ∀ (Th : SSNN) (hTh : Th ∈ L), ∀ u : Fin S → ℝ, Adm u → ∀ i : Fin S,
      0 ≤ Th.eval (fun k => u (Fin.cast (hin Th hTh) k)) (Fin.cast (hout Th hTh).symm i))
    (hAdm : ∀ (Th : SSNN) (hTh : Th ∈ L), ∀ u : Fin S → ℝ, Adm u →
      Adm (fun i : Fin S =>
        Th.eval (fun k => u (Fin.cast (hin Th hTh) k)) (Fin.cast (hout Th hTh).symm i))),
    ∃ Th : SSNN, ∃ hdin : Th.dim 0 = S, ∃ hdout : Th.dim (Th.depth + 1) = S,
      Th.depth = 2 * L.length ∧
      (∀ j : ℕ, j ≤ Th.depth + 1 → Th.dim j ≤ W) ∧
      splitNormProduct Th ≤ (L.map splitNormProduct).prod ∧
      ∀ u : Fin S → ℝ, Adm u → ∀ i : Fin S,
        Th.eval (fun k => u (Fin.cast hdin k)) (Fin.cast hdout.symm i) =
          L.foldl
            (fun v (Th0 : SSNN) =>
              if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then
                (fun iF : Fin S =>
                  Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
              else v) u i := by
  /- @proof-region region.target-node.session.9fba51aa669de51b begin -/
  intro S W hSW Adm L hdepth hin hout hwidth hnonneg hAdm
  revert hdepth hin hout hwidth hnonneg hAdm
  induction L with
  | nil =>
    intro hdepth hin hout hwidth hnonneg hAdm
    refine ⟨⟨0, (fun _ => S), (fun _ => 1), (fun _ => 0)⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp
    · intro j hj
      simpa using hSW
    · simp only [List.map_nil, List.prod_nil]
      simp only [splitNormProduct, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      change ssnpFactor (⟨0, (fun _ => S), (fun _ => 1), (fun _ => 0)⟩ : SSNN) 0 ≤ 1
      unfold ssnpFactor
      refine Real.sSup_le (fun c hc => ?_) (by norm_num)
      obtain ⟨I, J, _, _, rfl⟩ := hc
      apply statopia_math_node_154337137_0d6ae6e6 S S (1 : Matrix (Fin S) (Fin S) ℝ)
      · intro i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      · intro i j k hj hk
        have hj' : i = j := by simpa [Matrix.one_apply] using hj
        have hk' : i = k := by simpa [Matrix.one_apply] using hk
        exact hj'.symm.trans hk'
      · intro j i k hi hk
        have hi' : i = j := by simpa [Matrix.one_apply] using hi
        have hk' : k = j := by simpa [Matrix.one_apply] using hk
        exact hi'.trans hk'.symm
    · intro u hu i
      have key : (⟨0, (fun _ => S), (fun _ => 1), (fun _ => 0)⟩ : SSNN).eval = (fun x => x) := by
        funext x ii
        simp [eval, evalAux]
        show Matrix.mulVec (1 : Matrix (Fin S) (Fin S) ℝ) x ii = x ii
        rw [Matrix.one_mulVec]
      rw [key]
      simp
  | cons B L' ih =>
    intro hdepth hin hout hwidth hnonneg hAdm
    obtain ⟨Θ', hdin', hdout', hdep', hwid', hnorm', hev'⟩ :=
      ih (fun Th hTh => hdepth Th (List.mem_cons_of_mem B hTh))
         (fun Th hTh => hin Th (List.mem_cons_of_mem B hTh))
         (fun Th hTh => hout Th (List.mem_cons_of_mem B hTh))
         (fun Th hTh => hwidth Th (List.mem_cons_of_mem B hTh))
         (fun Th hTh => hnonneg Th (List.mem_cons_of_mem B hTh))
         (fun Th hTh => hAdm Th (List.mem_cons_of_mem B hTh))
    have hBmem : B ∈ B :: L' := by simp
    have hBd : B.depth = 2 := hdepth B hBmem
    have hB0 : B.dim 0 = S := hin B hBmem
    have hBout : B.dim (B.depth + 1) = S := hout B hBmem
    have hBw : ∀ j, j ≤ 3 → B.dim j ≤ W := hwidth B hBmem
    have hBws : ∀ j, j ≤ B.depth + 1 → B.dim j ≤ W := by
      intro j hj
      exact hBw j (by omega)
    have h12 : B.dim (B.depth + 1) = Θ'.dim 0 := hBout.trans hdin'.symm
    obtain ⟨Θ, hΘdep, hΘin, _, hΘout, _, _, hΘw, hΘnorm, hΘev⟩ :=
      statopia_math_node_4042412331_12f7e441.1 B Θ' h12
    refine ⟨Θ, hΘin.trans hB0, hΘout.trans hdout', ?_, ?_, ?_, ?_⟩
    · rw [hΘdep, hBd, hdep']
      simp only [List.length_cons]
      ring
    · intro j hj
      exact (hΘw j hj).trans (max_le
        (Finset.sup_le (fun t ht => hBws t (by have := Finset.mem_range.mp ht; omega)))
        (Finset.sup_le (fun t ht => hwid' t (by have := Finset.mem_range.mp ht; omega))))
    · rw [List.map_cons, List.prod_cons]
      exact hΘnorm.trans (mul_le_mul_of_nonneg_left hnorm' (by
        unfold splitNormProduct
        refine Finset.prod_nonneg (fun j _ => ?_)
        unfold ssnpFactor
        apply Real.sSup_nonneg
        rintro c ⟨I,J,_,_,rfl⟩
        unfold submatrixNorm
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl))
    · intro u hu i
      set g : Fin S → ℝ := (fun iF => B.eval (fun k => u (Fin.cast hB0 k)) (Fin.cast hBout.symm iF)) with hgdef
      have hAdmg : Adm g := by
        rw [hgdef]
        exact hAdm B hBmem u hu
      have hfB : (fun v (Th0 : SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) u B = g := by
        rw [hgdef]
        show (if h : B.dim 0 = S ∧ B.dim (B.depth + 1) = S then (fun iF : Fin S => B.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else u) = (fun iF => B.eval (fun k => u (Fin.cast hB0 k)) (Fin.cast hBout.symm iF))
        rw [dif_pos (show B.dim 0 = S ∧ B.dim (B.depth + 1) = S from ⟨hB0, hBout⟩)]
      have hfold : (B :: L').foldl (fun v (Th0 : SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) u = L'.foldl (fun v (Th0 : SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) g := by
        rw [show (B :: L').foldl (fun v (Th0 : SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) u = L'.foldl (fun v (Th0 : SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) ((fun v (Th0 : SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) u B) from rfl]
        rw [hfB]
      have hcast1 : Fin.cast (hΘout.trans hdout').symm i = Fin.cast hΘout.symm (Fin.cast hdout'.symm i) := by
        apply Fin.ext
        rfl
      have hinner : (fun q : Fin (Θ'.dim 0) => B.eval (fun j => u (Fin.cast hB0 j)) (Fin.cast (hdin'.trans (((congrArg (fun t => B.dim (t + 1)) rfl).trans hBout).symm)) q)) = (fun k : Fin (Θ'.dim 0) => g (Fin.cast hdin' k)) := by
        funext q
        rw [hgdef]
        congr 1
      have heq : (fun j : Fin (Θ.dim 0) => u (Fin.cast (hΘin.trans hB0) j)) =
          (fun j => (fun q : Fin (B.dim 0) => u (Fin.cast hB0 q)) (Fin.cast hΘin j)) := by funext j; rfl
      rw [heq, hcast1, hΘev (fun q => u (Fin.cast hB0 q)) (Fin.cast hdout'.symm i), hinner,
        hev' g hAdmg i, ← hfold]

  /- @proof-region region.target-node.session.9fba51aa669de51b end -/

end
end Statlib.Imported

