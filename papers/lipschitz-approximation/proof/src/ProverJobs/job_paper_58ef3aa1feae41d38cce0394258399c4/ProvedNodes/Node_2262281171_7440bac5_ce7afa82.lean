import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_789728597_dd5d54ff_71542928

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
theorem statopia_math_node_2262281171_7440bac5 : ∀ (d : ℕ) (hd : 1 ≤ d) (n : ℕ)
    (f : (Fin d → ℝ) → ℝ)
    (hD : ∀ u : Fin d → ℕ, (∑ i : Fin d, u i) < n →
      DifferentiableOn ℝ (partialDeriv u f) (unitCube d))
    (hB : ∀ u : Fin d → ℕ, (∑ i : Fin d, u i) ≤ n →
      cubeSup d (partialDeriv u f) ≤ 1)
    (w : Fin d → ℕ) (k : Fin d) (hw : (∑ i : Fin d, w i) + 2 ≤ n)
    (x : Fin d → ℝ) (hx : x ∈ unitCube d),
    DifferentiableWithinAt ℝ (coordDerivWithin k (partialDeriv w f)) (unitCube d) x ∧
      |fderivWithin ℝ (coordDerivWithin k (partialDeriv w f)) (unitCube d) x
        (Pi.single k (1 : ℝ))| ≤ 1 := by
  /- @proof-region region.target-node.session.923f491e603caccb begin -/
  intro d hd n f hD hB w k hw x hx
  have CONG : ∀ (m : Fin d) (h₁ h₂ : (Fin d → ℝ) → ℝ),
      (∀ y ∈ unitCube d, h₁ y = h₂ y) →
      ∀ y ∈ unitCube d, coordDerivWithin m h₁ y = coordDerivWithin m h₂ y := by
    intro m h₁ h₂ heq y hy
    have h := fderivWithin_congr' (𝕜 := ℝ) (f := h₂) (f₁ := h₁) (s := unitCube d) (x := y)
      (fun z hz => heq z hz) hy
    exact congrArg (fun L => L (Pi.single m 1)) h
  have hupd1 : ∀ (u : Fin d → ℕ) (k : Fin d),
      (∑ i, Function.update u k (u k + 1) i) = (∑ i, u i) + 1 := by
    intro u k
    have hsp : ∀ i : Fin d, Function.update u k (u k + 1) i = u i + (if i = k then 1 else 0) := by
      intro i
      by_cases hi : i = k
      · subst hi; simp
      · simp [Function.update, hi]
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hsp i),
      Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hupd2 : ∀ (u : Fin d → ℕ) (k : Fin d),
      (∑ i, Function.update u k (u k + 2) i) = (∑ i, u i) + 2 := by
    intro u k
    have hsp : ∀ i : Fin d, Function.update u k (u k + 2) i = u i + (if i = k then 2 else 0) := by
      intro i
      by_cases hi : i = k
      · subst hi; simp
      · simp [Function.update, hi]
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hsp i),
      Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hfin_sum : ∀ (m : ℕ) (g : Fin m → ℕ), ((List.finRange m).map g).sum = ∑ i, g i := by
    intro m
    induction m with
    | zero => intro g; simp
    | succ m ih =>
      intro g
      rw [List.finRange_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
        Fin.sum_univ_succ, ih]
      simp
  have hcount_dir : ∀ (u : Fin d → ℕ) (i : Fin d), (dirList u).count i = u i := by
    intro u i
    have hfl : ∀ (L : List (List (Fin d))),
        (L.flatten).count i = (L.map (fun l => l.count i)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons l L ih => simp [List.flatten_cons, List.count_append, ih]
    have hrep : ∀ (n : ℕ) (a : Fin d), (List.replicate n a).count i = if a = i then n else 0 := by
      intro n a
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, List.count_cons, ih]
        by_cases h : a = i <;> simp [h]
    have hc1 : (dirList u).count i
        = ((List.finRange d).map (fun k => (List.replicate (u k) k).count i)).sum := by
      rw [show dirList u
          = List.flatten (List.map (fun k => List.replicate (u k) k) (List.finRange d)) from rfl,
        hfl, List.map_map]
      rfl
    rw [hc1]
    simp only [hrep]
    rw [hfin_sum, Finset.sum_ite_eq']
    simp
  have hlen_dir : ∀ (u : Fin d → ℕ), (dirList u).length = ∑ i, u i := by
    intro u
    have hfl : ∀ (L : List (List (Fin d))), L.flatten.length = (L.map List.length).sum := by
      intro L
      induction L with
      | nil => simp
      | cons l L ih => simp [List.flatten_cons, ih]
    have hl1 : (dirList u).length
        = ((List.finRange d).map (fun k => (List.replicate (u k) k).length)).sum := by
      rw [show dirList u
          = List.flatten (List.map (fun k => List.replicate (u k) k) (List.finRange d)) from rfl,
        hfl, List.map_map]
      rfl
    rw [hl1]
    simp only [List.length_replicate]
    rw [hfin_sum]
  have hcount_sum : ∀ (L : List (Fin d)), (∑ i, L.count i) = L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      have hsp : ∀ i : Fin d, (a :: L).count i = L.count i + (if i = a then 1 else 0) := by
        intro i
        by_cases h : i = a
        · subst h; simp
        · simp [List.count_cons, h, Ne.symm h]
      calc (∑ i, (a :: L).count i)
          = ∑ i, (L.count i + (if i = a then 1 else 0)) :=
            Finset.sum_congr rfl (fun i _ => hsp i)
        _ = (∑ i, L.count i) + ∑ i, (if i = a then (1 : ℕ) else 0) := Finset.sum_add_distrib
        _ = L.length + 1 := by rw [ih, Finset.sum_ite_eq']; simp
        _ = (a :: L).length := by simp
  have FRONT : ∀ (M : ℕ)
      (Dh : ∀ (L : List (Fin d)), L.length ≤ M →
        DifferentiableOn ℝ (List.foldr (fun k g => coordDerivWithin k g) f L) (unitCube d))
      (P Q : List (Fin d)) (a : Fin d), P.length + Q.length ≤ M →
      ∀ y ∈ unitCube d,
        List.foldr (fun k g => coordDerivWithin k g) f (P ++ a :: Q) y
          = List.foldr (fun k g => coordDerivWithin k g) f (a :: (P ++ Q)) y := by
    intro M Dh P
    induction P with
    | nil =>
      intro Q a _ y _
      simp
    | cons b P ih =>
      intro Q a hPQ y hy
      have hPQ2 : P.length + Q.length + 1 ≤ M := by
        have h := hPQ
        simp only [List.length_cons] at h
        omega
      have hPQ' : P.length + Q.length ≤ M := by omega
      have hih := ih Q a hPQ'
      have hcong := CONG b (List.foldr (fun k g => coordDerivWithin k g) f (P ++ a :: Q))
        (List.foldr (fun k g => coordDerivWithin k g) f (a :: (P ++ Q))) hih y hy
      have hla : (P ++ Q).length = P.length + Q.length := List.length_append
      have hlen1 : (P ++ Q).length ≤ M := by rw [hla]; omega
      have hlen2 : (P ++ Q).length + 1 ≤ M := by rw [hla]; omega
      have hDg : DifferentiableOn ℝ
          (List.foldr (fun k g => coordDerivWithin k g) f (P ++ Q)) (unitCube d) :=
        Dh (P ++ Q) hlen1
      have hDg' : ∀ i : Fin d, DifferentiableOn ℝ
          (coordDerivWithin i (List.foldr (fun k g => coordDerivWithin k g) f (P ++ Q)))
          (unitCube d) := by
        intro i
        exact Dh (i :: (P ++ Q)) hlen2
      have hswap := statopia_math_node_789728597_dd5d54ff d hd
        (List.foldr (fun k g => coordDerivWithin k g) f (P ++ Q)) hDg hDg' a b y hy
      show coordDerivWithin b
          (List.foldr (fun k g => coordDerivWithin k g) f (P ++ a :: Q)) y
        = coordDerivWithin a
          (List.foldr (fun k g => coordDerivWithin k g) f (b :: (P ++ Q))) y
      rw [hcong]
      exact hswap.symm
  have hcount_cons : ∀ (a : Fin d) (L : List (Fin d)) (i : Fin d),
      (a :: L).count i = L.count i + (if i = a then 1 else 0) := by
    intro a L i
    by_cases h : i = a
    · subst h; simp
    · simp [List.count_cons, h, Ne.symm h]
  have hsplit : ∀ (a : Fin d) (L : List (Fin d)), 0 < L.count a →
      ∃ P Q : List (Fin d), L = P ++ a :: Q := by
    intro a L
    induction L with
    | nil =>
      intro h
      simp at h
    | cons b L ih =>
      intro h
      by_cases hb : b = a
      · subst hb
        exact ⟨[], L, rfl⟩
      · have h' : 0 < L.count a := by
          rw [hcount_cons b L a] at h
          have hif : (if a = b then (1 : ℕ) else 0) = 0 := by
            simp [show ¬ (a = b) from fun hh => hb hh.symm]
          omega
        obtain ⟨P, Q, hPQ⟩ := ih h'
        exact ⟨b :: P, Q, by rw [hPQ]; rfl⟩
  have main : ∀ (m : ℕ), m ≤ n →
      ((∀ (L₁ L₂ : List (Fin d)), L₁.length = m → L₂.length = m →
          (∀ i : Fin d, L₁.count i = L₂.count i) →
          ∀ y ∈ unitCube d,
            List.foldr (fun k g => coordDerivWithin k g) f L₁ y
              = List.foldr (fun k g => coordDerivWithin k g) f L₂ y) ∧
        (∀ (L : List (Fin d)), L.length ≤ m → m < n →
          DifferentiableOn ℝ (List.foldr (fun k g => coordDerivWithin k g) f L)
            (unitCube d))) := by
    intro m
    induction m with
    | zero =>
      intro _
      constructor
      · intro L₁ L₂ h1 h2 _ y hy
        cases L₁ with
        | nil =>
          cases L₂ with
          | nil => rfl
          | cons b L₂ => simp at h2
        | cons a L₁ => simp at h1
      · intro L hL hlt y hy
        cases L with
        | nil =>
          have h0 : (∑ i : Fin d, (fun _ : Fin d => (0 : ℕ)) i) < n := by
            have hz : (∑ i : Fin d, (fun _ : Fin d => (0 : ℕ)) i) = 0 := by simp
            omega
          have hD0 := hD (fun _ : Fin d => (0 : ℕ)) h0
          have hdl : dirList (fun _ : Fin d => (0 : ℕ)) = [] := by
            cases hh : dirList (fun _ : Fin d => (0 : ℕ)) with
            | nil => rfl
            | cons x xs =>
              have hl := hlen_dir (fun _ : Fin d => (0 : ℕ))
              rw [hh] at hl
              simp only [List.length_cons] at hl
              have hz : (∑ i : Fin d, (fun _ : Fin d => (0 : ℕ)) i) = 0 := by simp
              rw [hz] at hl
              exact absurd hl (Nat.succ_ne_zero xs.length)
          have hpd : partialDeriv (fun _ : Fin d => (0 : ℕ)) f = f := by
            show List.foldr (fun k g => coordDerivWithin k g) f
              (dirList (fun _ : Fin d => (0 : ℕ))) = f
            rw [hdl]
            rfl
          rw [← hpd]
          exact hD0 y hy
        | cons a L => simp at hL
    | succ m ih =>
      intro hmn
      have hmle : m ≤ n := by omega
      have hmn' : m < n := by omega
      obtain ⟨ihP, ihD⟩ := ih hmle
      have permStep : ∀ (L₁ L₂ : List (Fin d)), L₁.length = m + 1 → L₂.length = m + 1 →
          (∀ i : Fin d, L₁.count i = L₂.count i) →
          ∀ y ∈ unitCube d,
            List.foldr (fun k g => coordDerivWithin k g) f L₁ y
              = List.foldr (fun k g => coordDerivWithin k g) f L₂ y := by
        intro L₁ L₂ hL1 hL2 hcounts
        cases L₁ with
        | nil => simp at hL1
        | cons a L₁ =>
          have hL1' : L₁.length = m := by
            simp only [List.length_cons] at hL1
            omega
          have hca : 0 < L₂.count a := by
            have hcon := hcounts a
            rw [hcount_cons a L₁ a] at hcon
            simp at hcon
            omega
          obtain ⟨P, Q, hPQ⟩ := hsplit a L₂ hca
          have hL2a : P.length + Q.length + 1 = m + 1 := by
            rw [hPQ] at hL2
            simp only [List.length_append, List.length_cons] at hL2
            omega
          have hPQm : P.length + Q.length ≤ m := by omega
          have hDh : ∀ (L : List (Fin d)), L.length ≤ m → DifferentiableOn ℝ
              (List.foldr (fun k g => coordDerivWithin k g) f L) (unitCube d) :=
            fun L hL => ihD L hL hmn'
          have hf1 := FRONT m hDh P Q a hPQm
          have hcounts' : ∀ i : Fin d, L₁.count i = (P ++ Q).count i := by
            intro i
            have h1 := hcounts i
            rw [hcount_cons a L₁ i] at h1
            have h2 : (P ++ a :: Q).count i
                = (P ++ Q).count i + (if i = a then 1 else 0) := by
              rw [List.count_append, List.count_append, hcount_cons a Q i]
              omega
            rw [hPQ, h2] at h1
            omega
          have hlenPQ : (P ++ Q).length = m := by
            have h : (P ++ Q).length = P.length + Q.length := List.length_append
            omega
          have hIH := ihP L₁ (P ++ Q) hL1' hlenPQ hcounts'
          intro y hy
          have e1 : List.foldr (fun k g => coordDerivWithin k g) f L₂ y
              = List.foldr (fun k g => coordDerivWithin k g) f (a :: (P ++ Q)) y := by
            rw [hPQ]
            exact hf1 y hy
          have e2 : List.foldr (fun k g => coordDerivWithin k g) f (a :: L₁) y
              = List.foldr (fun k g => coordDerivWithin k g) f (a :: (P ++ Q)) y :=
            CONG a (List.foldr (fun k g => coordDerivWithin k g) f L₁)
              (List.foldr (fun k g => coordDerivWithin k g) f (P ++ Q)) hIH y hy
          rw [e2, e1]
      constructor
      · exact permStep
      · intro L hL hlt y hy
        by_cases hcase : L.length ≤ m
        · exact ihD L hcase hmn' y hy
        · have hLeq : L.length = m + 1 := by omega
          have hulen : (∑ i : Fin d, L.count i) = m + 1 := by
            rw [hcount_sum]
            exact hLeq
          have hdiru : (dirList (fun i : Fin d => L.count i)).length = m + 1 := by
            rw [hlen_dir]
            simpa using hulen
          have hcu : ∀ i : Fin d,
              L.count i = (dirList (fun j : Fin d => L.count j)).count i := by
            intro i
            rw [hcount_dir]
          have hPERM := permStep L (dirList (fun i : Fin d => L.count i)) hLeq hdiru hcu
          have hDu : DifferentiableOn ℝ
              (partialDeriv (fun i : Fin d => L.count i) f) (unitCube d) :=
            hD (fun i : Fin d => L.count i) (by rw [hulen]; omega)
          exact (hDu y hy).congr (fun z hz => hPERM z hz) (hPERM y hy)
  have KEY : ∀ (u : Fin d → ℕ) (k : Fin d), (∑ i, u i) + 1 ≤ n → ∀ y ∈ unitCube d,
      coordDerivWithin k (partialDeriv u f) y
        = partialDeriv (Function.update u k (u k + 1)) f y := by
    intro u k h y hy
    obtain ⟨hP, _⟩ := main ((∑ i, u i) + 1) h
    have hL1 : (k :: dirList u).length = (∑ i, u i) + 1 := by
      rw [List.length_cons, hlen_dir]
    have hL2 : (dirList (Function.update u k (u k + 1))).length = (∑ i, u i) + 1 := by
      rw [hlen_dir, hupd1 u k]
    have hc : ∀ i : Fin d, (k :: dirList u).count i
        = (dirList (Function.update u k (u k + 1))).count i := by
      intro i
      rw [hcount_cons k (dirList u) i, hcount_dir u i,
        hcount_dir (Function.update u k (u k + 1)) i]
      by_cases hi : i = k
      · subst hi; simp
      · simp [Function.update, hi]
    exact hP (k :: dirList u) (dirList (Function.update u k (u k + 1))) hL1 hL2 hc y hy
  have KEY2 : ∀ (u : Fin d → ℕ) (k : Fin d), (∑ i, u i) + 2 ≤ n → ∀ y ∈ unitCube d,
      coordDerivWithin k (coordDerivWithin k (partialDeriv u f)) y
        = partialDeriv (Function.update u k (u k + 2)) f y := by
    intro u k h y hy
    have h1 : (∑ i, Function.update u k (u k + 1) i) + 1 ≤ n := by rw [hupd1 u k]; omega
    have hstep : coordDerivWithin k (coordDerivWithin k (partialDeriv u f)) y
        = coordDerivWithin k (partialDeriv (Function.update u k (u k + 1)) f) y :=
      CONG k (coordDerivWithin k (partialDeriv u f))
        (partialDeriv (Function.update u k (u k + 1)) f)
        (fun z hz => KEY u k (by omega) z hz) y hy
    have hupd_eq : Function.update (Function.update u k (u k + 1)) k
        ((Function.update u k (u k + 1)) k + 1) = Function.update u k (u k + 2) := by
      funext i
      by_cases hi : i = k
      · subst hi; simp
      · simp [Function.update, hi]
    rw [hstep, KEY (Function.update u k (u k + 1)) k h1 y hy, hupd_eq]
  constructor
  · have h1 : (∑ i, Function.update w k (w k + 1) i) < n := by rw [hupd1 w k]; omega
    have h1' : (∑ i, w i) + 1 ≤ n := by omega
    have hD1 := hD (Function.update w k (w k + 1)) h1
    exact DifferentiableWithinAt.congr (hD1 x hx)
      (fun y hy => KEY w k h1' y hy) (KEY w k h1' x hx)
  · show |coordDerivWithin k (coordDerivWithin k (partialDeriv w f)) x| ≤ 1
    have h2 : (∑ i, Function.update w k (w k + 2) i) ≤ n := by rw [hupd2 w k]; omega
    have hbd : cubeSup d (partialDeriv (Function.update w k (w k + 2)) f) ≤ 1 := hB _ h2
    have hpt : ENNReal.ofReal |partialDeriv (Function.update w k (w k + 2)) f x| ≤ 1 :=
      le_trans (le_iSup (fun y : ↥(unitCube d) =>
        ENNReal.ofReal |partialDeriv (Function.update w k (w k + 2)) f ↑y|) ⟨x, hx⟩) hbd
    have hreal : |partialDeriv (Function.update w k (w k + 2)) f x| ≤ 1 :=
      ENNReal.ofReal_le_one.mp hpt
    rw [KEY2 w k hw x hx]
    exact hreal
  /- @proof-region region.target-node.session.923f491e603caccb end -/

end
end Statlib.Imported

