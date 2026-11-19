import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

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
theorem statopia_math_node_1227332901_74fcc283 : ∀ (S : ℕ) (Theta0 : SSNN)
    (hpos : 0 < Theta0.dim 0) (hle : Theta0.dim 0 ≤ S) (hdepth : Theta0.depth = 2)
    (hdim : Theta0.dim 0 = Theta0.dim (Theta0.depth + 1))
    (g : Fin S ≃ Fin (Theta0.dim 0) ⊕ Fin (S - Theta0.dim 0)),
    ∃ (Theta : SSNN) (depth_eq : Theta.depth = 2) (dim0_eq : Theta.dim 0 = S)
      (dim1_eq : Theta.dim 1 = Theta0.dim 1 + (S - Theta0.dim 0))
      (dim2_eq : Theta.dim 2 = Theta0.dim 2 + (S - Theta0.dim 0))
      (dim3_eq : Theta.dim 3 = S),
      (∀ (u : Fin S → ℝ), (∀ r : Fin (S - Theta0.dim 0), 0 ≤ u (g.symm (Sum.inr r))) →
        (∀ j : Fin (Theta0.dim 0),
          Theta.eval (fun k : Fin (Theta.dim 0) => u (Fin.cast dim0_eq k))
              (Fin.cast (by rw [depth_eq]; exact dim3_eq.symm) (g.symm (Sum.inl j)))
            = Theta0.eval (fun k : Fin (Theta0.dim 0) => u (g.symm (Sum.inl k)))
                (Fin.cast hdim j)) ∧
        (∀ r : Fin (S - Theta0.dim 0),
          Theta.eval (fun k : Fin (Theta.dim 0) => u (Fin.cast dim0_eq k))
              (Fin.cast (by rw [depth_eq]; exact dim3_eq.symm) (g.symm (Sum.inr r)))
            = u (g.symm (Sum.inr r)))) := by
  /- @proof-region region.target-node.session.642c47a3dd084038 begin -/
  intro S Θ0 hpos hle hdepth hdim g
  classical
  obtain ⟨d, dm, wt, bs⟩ := Θ0
  subst hdepth
  let dimfn : ℕ → ℕ := fun j =>
    match j with
    | 0 => S
    | 1 => dm 1 + (S - dm 0)
    | 2 => dm 2 + (S - dm 0)
    | 3 => S
    | _ => 0
  let wfn : (j : ℕ) → Matrix (Fin (dimfn (j + 1))) (Fin (dimfn j)) ℝ :=
    fun j =>
      match j with
      | 0 => fun (i : Fin (dimfn (0 + 1))) (q : Fin (dimfn 0)) =>
          Fin.addCases
            (fun p => match g q with
              | Sum.inl j' => wt 0 p j'
              | Sum.inr _ => 0)
            (fun s => if g q = Sum.inr s then (1 : ℝ) else 0) i
      | 1 => fun (i : Fin (dimfn (1 + 1))) (q : Fin (dimfn 1)) =>
          Fin.addCases
            (fun p => Fin.addCases (fun p' => wt 1 p p') (fun _ => (0 : ℝ)) q)
            (fun s => Fin.addCases (fun _ => (0 : ℝ))
              (fun s' => if s' = s then (1 : ℝ) else 0) q) i
      | 2 => fun (i : Fin (dimfn (2 + 1))) (q : Fin (dimfn 2)) =>
          match g i with
          | Sum.inl j' =>
              Fin.addCases
                (fun p => wt 2 (Fin.cast hdim j') p)
                (fun _ => (0 : ℝ)) q
          | Sum.inr s =>
              Fin.addCases
                (fun _ => (0 : ℝ))
                (fun s' => if s' = s then (1 : ℝ) else 0) q
      | _ => fun _ _ => (0 : ℝ)
  let bfn : (j : ℕ) → Fin (dimfn (j + 1)) → ℝ :=
    fun j =>
      match j with
      | 0 => fun (i : Fin (dimfn (0 + 1))) =>
          Fin.addCases (fun p => bs 0 p) (fun _ => (0 : ℝ)) i
      | 1 => fun (i : Fin (dimfn (1 + 1))) =>
          Fin.addCases (fun p => bs 1 p) (fun _ => (0 : ℝ)) i
      | 2 => fun (i : Fin (dimfn (2 + 1))) =>
          match g i with
          | Sum.inl j' => bs 2 (Fin.cast hdim j')
          | Sum.inr _ => 0
      | _ => fun _ => (0 : ℝ)
  let Θ : SSNN := ⟨2, dimfn, wfn, bfn⟩
  refine ⟨Θ, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro u hu
  have L1 : ∀ (i : Fin (dimfn 1)),
      evalAux Θ 1 u i = max ((∑ q : Fin S, wfn 0 i q * u q) + bfn 0 i) 0 := by
    intro i
    rfl
  have H1p : ∀ s : Fin (S - dm 0), evalAux Θ 1 u (Fin.natAdd (dm 1) s) = u (g.symm (Sum.inr s)) := by
    intro s
    rw [L1 (Fin.natAdd (dm 1) s)]
    have hw : ∀ q : Fin S, wfn 0 (Fin.natAdd (dm 1) s) q = (if g q = Sum.inr s then (1 : ℝ) else 0) := by
      intro q
      show Fin.addCases (fun p => match g q with | Sum.inl j' => wt 0 p j' | Sum.inr _ => 0)
        (fun s' => if g q = Sum.inr s' then (1 : ℝ) else 0) (Fin.natAdd (dm 1) s) =
          (if g q = Sum.inr s then (1 : ℝ) else 0)
      rw [Fin.addCases_right]
    have hb : bfn 0 (Fin.natAdd (dm 1) s) = 0 := by
      show Fin.addCases (fun p => bs 0 p) (fun _ => (0 : ℝ)) (Fin.natAdd (dm 1) s) = (0 : ℝ)
      rw [Fin.addCases_right]
    rw [hb, add_zero]
    simp only [hw]
    have h1 : ∀ b ∈ (Finset.univ : Finset (Fin S)), b ≠ g.symm (Sum.inr s) →
        (if g b = Sum.inr s then (1 : ℝ) else 0) * u b = 0 := by
      intro b _ hb2
      have hg : g b ≠ Sum.inr s := by
        intro hc
        exact hb2 (by rw [← Equiv.symm_apply_apply g b, hc])
      rw [if_neg hg, zero_mul]
    have hsum : (∑ q : Fin S, (if g q = Sum.inr s then (1 : ℝ) else 0) * u q) = u (g.symm (Sum.inr s)) := by
      rw [Finset.sum_eq_single (s := Finset.univ) (a := g.symm (Sum.inr s)) h1
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Equiv.apply_symm_apply, if_pos rfl, one_mul]
    rw [hsum]
    exact le_antisymm (max_le le_rfl (hu s)) (le_max_left _ _)
  have H1c : ∀ p : Fin (dm 1), evalAux Θ 1 u (Fin.castAdd (S - dm 0) p) =
      evalAux ⟨2, dm, wt, bs⟩ 1 (fun k => u (g.symm (Sum.inl k))) p := by
    intro p
    rw [L1 (Fin.castAdd (S - dm 0) p)]
    have LP1 : evalAux (⟨2, dm, wt, bs⟩ : SSNN) 1 (fun k => u (g.symm (Sum.inl k))) p =
        max ((∑ q : Fin (dm 0), wt 0 p q * u (g.symm (Sum.inl q))) + bs 0 p) 0 := by
      rfl
    rw [LP1]
    have hw : ∀ q : Fin S, wfn 0 (Fin.castAdd (S - dm 0) p) q =
        (match g q with | Sum.inl j' => wt 0 p j' | Sum.inr _ => 0) := by
      intro q
      show Fin.addCases (fun p => match g q with | Sum.inl j' => wt 0 p j' | Sum.inr _ => 0)
        (fun s' => if g q = Sum.inr s' then (1 : ℝ) else 0) (Fin.castAdd (S - dm 0) p) =
          (match g q with | Sum.inl j' => wt 0 p j' | Sum.inr _ => 0)
      rw [Fin.addCases_left]
    have hb : bfn 0 (Fin.castAdd (S - dm 0) p) = bs 0 p := by
      show Fin.addCases (fun p => bs 0 p) (fun _ => (0 : ℝ)) (Fin.castAdd (S - dm 0) p) = bs 0 p
      rw [Fin.addCases_left]
    rw [hb]
    simp only [hw]
    have hreindex : (∑ q : Fin S, (match g q with | Sum.inl j' => wt 0 p j' | Sum.inr _ => 0) * u q)
        = ∑ q : Fin (dm 0), wt 0 p q * u (g.symm (Sum.inl q)) := by
      have e1 : (∑ q : Fin S, (match g q with | Sum.inl j' => wt 0 p j' | Sum.inr _ => 0) * u q)
          = ∑ a : Fin (dm 0) ⊕ Fin (S - dm 0),
              (match g (g.symm a) with | Sum.inl j' => wt 0 p j' | Sum.inr _ => 0) * u (g.symm a) :=
        (Equiv.sum_comp g.symm
          (fun q : Fin S => (match g q with | Sum.inl j' => wt 0 p j' | Sum.inr _ => 0) * u q)).symm
      have e2 : (∑ a : Fin (dm 0) ⊕ Fin (S - dm 0),
              (match g (g.symm a) with | Sum.inl j' => wt 0 p j' | Sum.inr _ => 0) * u (g.symm a))
          = (∑ j : Fin (dm 0), (match g (g.symm (Sum.inl j)) with | Sum.inl j' => wt 0 p j' | Sum.inr _ => 0) * u (g.symm (Sum.inl j)))
            + ∑ s : Fin (S - dm 0), (match g (g.symm (Sum.inr s)) with | Sum.inl j' => wt 0 p j' | Sum.inr _ => 0) * u (g.symm (Sum.inr s)) :=
        Fintype.sum_sum_type (fun a : Fin (dm 0) ⊕ Fin (S - dm 0) =>
          (match g (g.symm a) with | Sum.inl j' => wt 0 p j' | Sum.inr _ => 0) * u (g.symm a))
      have hl : (∑ j : Fin (dm 0), (match g (g.symm (Sum.inl j)) with | Sum.inl j' => wt 0 p j' | Sum.inr _ => 0) * u (g.symm (Sum.inl j)))
          = ∑ j : Fin (dm 0), wt 0 p j * u (g.symm (Sum.inl j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Equiv.apply_symm_apply]
      have hr : (∑ s : Fin (S - dm 0), (match g (g.symm (Sum.inr s)) with | Sum.inl j' => wt 0 p j' | Sum.inr _ => 0) * u (g.symm (Sum.inr s))) = 0 := by
        apply Finset.sum_eq_zero
        intro s _
        rw [Equiv.apply_symm_apply]
        simp
      rw [e1, e2, hl, hr, add_zero]
    rw [hreindex]
  have sum_split : ∀ {a b : ℕ} (v : Fin (a + b) → ℝ),
      (∑ q : Fin (a + b), v q) = (∑ i : Fin a, v (Fin.castAdd b i)) + ∑ i : Fin b, v (Fin.natAdd a i) := by
    intro a b v
    have h1 : ∀ i : Fin a, finSumFinEquiv (Sum.inl i) = Fin.castAdd b i := by
      intro i
      rw [← finSumFinEquiv_symm_apply_castAdd (m := a) (n := b) i]
      exact Equiv.apply_symm_apply _ _
    have h2 : ∀ i : Fin b, finSumFinEquiv (Sum.inr i) = Fin.natAdd a i := by
      intro i
      rw [← finSumFinEquiv_symm_apply_natAdd (m := a) (n := b) i]
      exact Equiv.apply_symm_apply _ _
    have e1 : (∑ q : Fin (a + b), v q) = ∑ x : Fin a ⊕ Fin b, v (finSumFinEquiv x) :=
      (Equiv.sum_comp finSumFinEquiv v).symm
    have e2 : (∑ x : Fin a ⊕ Fin b, v (finSumFinEquiv x))
        = (∑ i : Fin a, v (finSumFinEquiv (Sum.inl i))) + ∑ i : Fin b, v (finSumFinEquiv (Sum.inr i)) :=
      Fintype.sum_sum_type (fun x : Fin a ⊕ Fin b => v (finSumFinEquiv x))
    rw [e1, e2]
    simp only [h1, h2]
  have L2 : ∀ (i : Fin (dimfn 2)),
      evalAux Θ 2 u i = max ((∑ q : Fin (dimfn 1), wfn 1 i q * evalAux Θ 1 u q) + bfn 1 i) 0 := by
    intro i
    rfl
  have H2p : ∀ s : Fin (S - dm 0), evalAux Θ 2 u (Fin.natAdd (dm 2) s) = u (g.symm (Sum.inr s)) := by
    intro s
    rw [L2 (Fin.natAdd (dm 2) s)]
    have hb : bfn 1 (Fin.natAdd (dm 2) s) = 0 := by
      show Fin.addCases (fun p => bs 1 p) (fun _ => (0 : ℝ)) (Fin.natAdd (dm 2) s) = (0 : ℝ)
      rw [Fin.addCases_right]
    rw [hb, add_zero]
    rw [sum_split (a := dm 1) (b := S - dm 0)
      (v := fun q => wfn 1 (Fin.natAdd (dm 2) s) q * evalAux Θ 1 u q)]
    have hcar : ∀ i : Fin (dm 1), wfn 1 (Fin.natAdd (dm 2) s) (Fin.castAdd (S - dm 0) i) = 0 := by
      intro i
      show Fin.addCases (fun p => Fin.addCases (fun p' => wt 1 p p') (fun _ => (0 : ℝ)) (Fin.castAdd (S - dm 0) i))
        (fun s'' => Fin.addCases (fun _ => (0 : ℝ)) (fun s' => if s' = s'' then (1 : ℝ) else 0) (Fin.castAdd (S - dm 0) i))
          (Fin.natAdd (dm 2) s) = (0 : ℝ)
      simp only [Fin.addCases_right, Fin.addCases_left]
    have hpas : ∀ i : Fin (S - dm 0), wfn 1 (Fin.natAdd (dm 2) s) (Fin.natAdd (dm 1) i) = (if i = s then (1 : ℝ) else 0) := by
      intro i
      show Fin.addCases (fun p => Fin.addCases (fun p' => wt 1 p p') (fun _ => (0 : ℝ)) (Fin.natAdd (dm 1) i))
        (fun s'' => Fin.addCases (fun _ => (0 : ℝ)) (fun s' => if s' = s'' then (1 : ℝ) else 0) (Fin.natAdd (dm 1) i))
          (Fin.natAdd (dm 2) s) = (if i = s then (1 : ℝ) else 0)
      simp only [Fin.addCases_right]
    simp only [hcar, hpas, H1p, zero_mul]
    have hzero : (∑ i : Fin (dm 1), (0 : ℝ)) = 0 := by simp
    rw [hzero, zero_add]
    have hsum : (∑ i : Fin (S - dm 0), (if i = s then (1 : ℝ) else 0) * u (g.symm (Sum.inr i))) = u (g.symm (Sum.inr s)) := by
      rw [Finset.sum_eq_single (s := Finset.univ) (a := s)
        (fun b _ hb2 => by rw [if_neg hb2, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [if_pos rfl, one_mul]
    rw [hsum]
    exact le_antisymm (max_le le_rfl (hu s)) (le_max_left _ _)
  have H2c : ∀ p : Fin (dm 2), evalAux Θ 2 u (Fin.castAdd (S - dm 0) p) =
      evalAux ⟨2, dm, wt, bs⟩ 2 (fun k => u (g.symm (Sum.inl k))) p := by
    intro p
    rw [L2 (Fin.castAdd (S - dm 0) p)]
    have LP2 : evalAux (⟨2, dm, wt, bs⟩ : SSNN) 2 (fun k => u (g.symm (Sum.inl k))) p =
        max ((∑ q : Fin (dm 1), wt 1 p q * evalAux (⟨2, dm, wt, bs⟩ : SSNN) 1 (fun k => u (g.symm (Sum.inl k))) q) + bs 1 p) 0 := by
      rfl
    rw [LP2]
    have hb : bfn 1 (Fin.castAdd (S - dm 0) p) = bs 1 p := by
      show Fin.addCases (fun p => bs 1 p) (fun _ => (0 : ℝ)) (Fin.castAdd (S - dm 0) p) = bs 1 p
      rw [Fin.addCases_left]
    rw [hb]
    rw [sum_split (a := dm 1) (b := S - dm 0)
      (v := fun q => wfn 1 (Fin.castAdd (S - dm 0) p) q * evalAux Θ 1 u q)]
    have hcar : ∀ i : Fin (dm 1), wfn 1 (Fin.castAdd (S - dm 0) p) (Fin.castAdd (S - dm 0) i) = wt 1 p i := by
      intro i
      show Fin.addCases (fun p'' => Fin.addCases (fun p' => wt 1 p'' p') (fun _ => (0 : ℝ)) (Fin.castAdd (S - dm 0) i))
        (fun s'' => Fin.addCases (fun _ => (0 : ℝ)) (fun s' => if s' = s'' then (1 : ℝ) else 0) (Fin.castAdd (S - dm 0) i))
          (Fin.castAdd (S - dm 0) p) = wt 1 p i
      simp only [Fin.addCases_left]
    have hpas : ∀ i : Fin (S - dm 0), wfn 1 (Fin.castAdd (S - dm 0) p) (Fin.natAdd (dm 1) i) = 0 := by
      intro i
      show Fin.addCases (fun p'' => Fin.addCases (fun p' => wt 1 p'' p') (fun _ => (0 : ℝ)) (Fin.natAdd (dm 1) i))
        (fun s'' => Fin.addCases (fun _ => (0 : ℝ)) (fun s' => if s' = s'' then (1 : ℝ) else 0) (Fin.natAdd (dm 1) i))
          (Fin.castAdd (S - dm 0) p) = (0 : ℝ)
      simp only [Fin.addCases_left, Fin.addCases_right]
    simp only [hcar, hpas, H1c, zero_mul]
    have hzero : (∑ i : Fin (S - dm 0), (0 : ℝ)) = 0 := by simp
    rw [hzero, add_zero]
  have L3 : ∀ (i : Fin (dimfn 3)),
      evalAux Θ 3 u i = (∑ q : Fin (dimfn 2), wfn 2 i q * evalAux Θ 2 u q) + bfn 2 i := by
    intro i
    rfl
  have H3p : ∀ s : Fin (S - dm 0), evalAux Θ 3 u (g.symm (Sum.inr s)) = u (g.symm (Sum.inr s)) := by
    intro s
    rw [L3 (g.symm (Sum.inr s))]
    have hb : bfn 2 (g.symm (Sum.inr s)) = 0 := by
      show (match g (g.symm (Sum.inr s)) with | Sum.inl j' => bs 2 (Fin.cast hdim j') | Sum.inr s' => (0 : ℝ)) = (0 : ℝ)
      simp only [Equiv.apply_symm_apply]
    rw [hb, add_zero]
    rw [sum_split (a := dm 2) (b := S - dm 0)
      (v := fun q => wfn 2 (g.symm (Sum.inr s)) q * evalAux Θ 2 u q)]
    have hcar : ∀ i : Fin (dm 2), wfn 2 (g.symm (Sum.inr s)) (Fin.castAdd (S - dm 0) i) = 0 := by
      intro i
      show (match g (g.symm (Sum.inr s)) with | Sum.inl j' => Fin.addCases (fun p => wt 2 (Fin.cast hdim j') p) (fun _ => (0 : ℝ)) (Fin.castAdd (S - dm 0) i) | Sum.inr s' => Fin.addCases (fun _ => (0 : ℝ)) (fun s'' => if s'' = s' then (1 : ℝ) else 0) (Fin.castAdd (S - dm 0) i)) = (0 : ℝ)
      simp only [Equiv.apply_symm_apply, Fin.addCases_left]
    have hpas : ∀ i : Fin (S - dm 0), wfn 2 (g.symm (Sum.inr s)) (Fin.natAdd (dm 2) i) = (if i = s then (1 : ℝ) else 0) := by
      intro i
      show (match g (g.symm (Sum.inr s)) with | Sum.inl j' => Fin.addCases (fun p => wt 2 (Fin.cast hdim j') p) (fun _ => (0 : ℝ)) (Fin.natAdd (dm 2) i) | Sum.inr s' => Fin.addCases (fun _ => (0 : ℝ)) (fun s'' => if s'' = s' then (1 : ℝ) else 0) (Fin.natAdd (dm 2) i)) = (if i = s then (1 : ℝ) else 0)
      simp only [Equiv.apply_symm_apply, Fin.addCases_right]
    simp only [hcar, hpas, H2p, zero_mul]
    have hzero : (∑ i : Fin (dm 2), (0 : ℝ)) = 0 := by simp
    rw [hzero, zero_add]
    have hsum : (∑ i : Fin (S - dm 0), (if i = s then (1 : ℝ) else 0) * u (g.symm (Sum.inr i))) = u (g.symm (Sum.inr s)) := by
      rw [Finset.sum_eq_single (s := Finset.univ) (a := s)
        (fun b _ hb2 => by rw [if_neg hb2, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [if_pos rfl, one_mul]
    rw [hsum]
  have H3c : ∀ j : Fin (dm 0), evalAux Θ 3 u (g.symm (Sum.inl j)) =
      evalAux ⟨2, dm, wt, bs⟩ 3 (fun k => u (g.symm (Sum.inl k))) (Fin.cast hdim j) := by
    intro j
    rw [L3 (g.symm (Sum.inl j))]
    have LP3 : evalAux (⟨2, dm, wt, bs⟩ : SSNN) 3 (fun k => u (g.symm (Sum.inl k))) (Fin.cast hdim j) =
        (∑ q : Fin (dm 2), wt 2 (Fin.cast hdim j) q * evalAux (⟨2, dm, wt, bs⟩ : SSNN) 2 (fun k => u (g.symm (Sum.inl k))) q) + bs 2 (Fin.cast hdim j) := by
      rfl
    rw [LP3]
    have hb : bfn 2 (g.symm (Sum.inl j)) = bs 2 (Fin.cast hdim j) := by
      show (match g (g.symm (Sum.inl j)) with | Sum.inl j' => bs 2 (Fin.cast hdim j') | Sum.inr s' => (0 : ℝ)) = bs 2 (Fin.cast hdim j)
      simp only [Equiv.apply_symm_apply]
    rw [hb]
    rw [sum_split (a := dm 2) (b := S - dm 0)
      (v := fun q => wfn 2 (g.symm (Sum.inl j)) q * evalAux Θ 2 u q)]
    have hcar : ∀ i : Fin (dm 2), wfn 2 (g.symm (Sum.inl j)) (Fin.castAdd (S - dm 0) i) = wt 2 (Fin.cast hdim j) i := by
      intro i
      show (match g (g.symm (Sum.inl j)) with | Sum.inl j' => Fin.addCases (fun p => wt 2 (Fin.cast hdim j') p) (fun _ => (0 : ℝ)) (Fin.castAdd (S - dm 0) i) | Sum.inr s' => Fin.addCases (fun _ => (0 : ℝ)) (fun s'' => if s'' = s' then (1 : ℝ) else 0) (Fin.castAdd (S - dm 0) i)) = wt 2 (Fin.cast hdim j) i
      simp only [Equiv.apply_symm_apply, Fin.addCases_left]
    have hpas : ∀ i : Fin (S - dm 0), wfn 2 (g.symm (Sum.inl j)) (Fin.natAdd (dm 2) i) = 0 := by
      intro i
      show (match g (g.symm (Sum.inl j)) with | Sum.inl j' => Fin.addCases (fun p => wt 2 (Fin.cast hdim j') p) (fun _ => (0 : ℝ)) (Fin.natAdd (dm 2) i) | Sum.inr s' => Fin.addCases (fun _ => (0 : ℝ)) (fun s'' => if s'' = s' then (1 : ℝ) else 0) (Fin.natAdd (dm 2) i)) = (0 : ℝ)
      simp only [Equiv.apply_symm_apply, Fin.addCases_right]
    simp only [hcar, hpas, H2c, zero_mul]
    have hzero : (∑ i : Fin (S - dm 0), (0 : ℝ)) = 0 := by simp
    rw [hzero, add_zero]
  have cast_self : ∀ {n : ℕ} (h : n = n) (i : Fin n), Fin.cast h i = i := fun h i => Fin.ext rfl
  constructor
  · intro j
    simp only [cast_self]
    show evalAux Θ 3 u (g.symm (Sum.inl j)) =
      evalAux ⟨2, dm, wt, bs⟩ 3 (fun k => u (g.symm (Sum.inl k))) (Fin.cast hdim j)
    exact H3c j
  · intro r
    simp only [cast_self]
    show evalAux Θ 3 u (g.symm (Sum.inr r)) = u (g.symm (Sum.inr r))
    exact H3p r
  /- @proof-region region.target-node.session.642c47a3dd084038 end -/

end
end Statlib.Imported

