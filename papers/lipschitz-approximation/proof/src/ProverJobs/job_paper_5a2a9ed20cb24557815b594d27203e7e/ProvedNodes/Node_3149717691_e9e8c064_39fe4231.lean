import Lean
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Vocabulary
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Base

namespace PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN

noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_3149717691_e9e8c064 : ∀ (D : ℕ) (hD : 1 ≤ D) (Θ : FNN)
    (hH : Θ.H = D)
    (hp0 : Θ.p 0 = 1)
    (hpi : ∀ i : ℕ, 1 ≤ i → i ≤ D → Θ.p i = 3)
    (hW0 : ∀ (i : Fin (Θ.p 1)) (j : Fin (Θ.p 0)),
      Θ.W 0 i j =
        (if (i : ℕ) = 0 then (1 : ℝ) else if (i : ℕ) = 1 then (-1 : ℝ) else 1))
    (hb0 : ∀ (i : Fin (Θ.p 1)),
      Θ.b 0 i =
        (if (i : ℕ) = 0 then (-1 / 2 : ℝ) else if (i : ℕ) = 1 then (1 / 2 : ℝ) else 0))
    (hWl : ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ D - 1 →
      ∀ (i : Fin (Θ.p (ℓ + 1))) (j : Fin (Θ.p ℓ)),
      Θ.W ℓ i j =
        (if (i : ℕ) = 0 then
          (if (j : ℕ) = 0 then (-1 : ℝ) else if (j : ℕ) = 1 then (-1 : ℝ) else 0)
        else if (i : ℕ) = 1 then
          (if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) = 1 then (1 : ℝ) else 0)
        else
          (if (j : ℕ) = 0 then (2 : ℝ) ^ (-(ℓ : ℤ))
           else if (j : ℕ) = 1 then (2 : ℝ) ^ (-(ℓ : ℤ)) else 1)))
    (hbl : ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ D - 1 → ∀ (i : Fin (Θ.p (ℓ + 1))),
      Θ.b ℓ i =
        (if (i : ℕ) = 0 then (2 : ℝ) ^ (-(ℓ : ℤ)) / 2
         else if (i : ℕ) = 1 then -((2 : ℝ) ^ (-(ℓ : ℤ)) / 2)
         else -((2 : ℝ) ^ (-(ℓ : ℤ))) ^ 2)),
    ∀ i : ℕ, i ≤ D - 1 →
      (∀ I ∈ Θ.Ical (i + 1),
        I ⊆ Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) => (k : ℕ) = 0 ∨ (k : ℕ) = 2) ∨
        I ⊆ Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) => (k : ℕ) = 1 ∨ (k : ℕ) = 2)) ∧
      (Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) =>
          (k : ℕ) = 0 ∨ (k : ℕ) = 2)) ∈ Θ.Ical (i + 1) ∧
      (Finset.univ.filter (fun k : Fin (Θ.p (i + 1)) =>
          (k : ℕ) = 1 ∨ (k : ℕ) = 2)) ∈ Θ.Ical (i + 1) := by
  /- @proof-region region.target-node.session.0a74c216897da6ac begin -/
  intro D hD Θ hH hp0 hpi hW0 hb0 hWl hbl i hi
  have hp1 : Θ.p (i + 1) = 3 := hpi (i + 1) (by omega) (by omega)
  have hIcal : Θ.Ical (i + 1) = admissibleSets (Θ.W i) (Θ.b i) := by
    rw [show Θ.Ical (i + 1) = (if i < Θ.H then admissibleSets (Θ.W i) (Θ.b i)
        else outIdx (Θ.p (i + 1))) from rfl]
    rw [if_pos (by omega : i < Θ.H)]
  rw [hIcal]
  let e0 : Fin (Θ.p (i + 1)) := ⟨0, by omega⟩
  let e1 : Fin (Θ.p (i + 1)) := ⟨1, by omega⟩
  let e2 : Fin (Θ.p (i + 1)) := ⟨2, by omega⟩
  have he0 : (e0 : ℕ) = 0 := rfl
  have he1 : (e1 : ℕ) = 1 := rfl
  have he2 : (e2 : ℕ) = 2 := rfl
  have key : (augRow (Θ.W i) (Θ.b i) e1 = -augRow (Θ.W i) (Θ.b i) e0) ∧
      (augRow (Θ.W i) (Θ.b i) e0 ≠ -augRow (Θ.W i) (Θ.b i) e2) ∧
      (augRow (Θ.W i) (Θ.b i) e2 ≠ -augRow (Θ.W i) (Θ.b i) e0) ∧
      (augRow (Θ.W i) (Θ.b i) e1 ≠ -augRow (Θ.W i) (Θ.b i) e2) ∧
      (augRow (Θ.W i) (Θ.b i) e2 ≠ -augRow (Θ.W i) (Θ.b i) e1) := by
    rcases i with _ | k
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine Prod.ext ?_ ?_
        · funext j
          show Θ.W 0 e1 j = -(Θ.W 0 e0 j)
          rw [hW0 e1 j, hW0 e0 j]
          simp [he0, he1]
        · show Θ.b 0 e1 = -(Θ.b 0 e0)
          rw [hb0 e1, hb0 e0]
          simp [he0, he1]
          norm_num
      · intro h
        have hh : Θ.b 0 e0 = -(Θ.b 0 e2) := congrArg Prod.snd h
        rw [hb0 e0, hb0 e2] at hh
        simp [he0, he2] at hh
      · intro h
        have hh : Θ.b 0 e2 = -(Θ.b 0 e0) := congrArg Prod.snd h
        rw [hb0 e2, hb0 e0] at hh
        simp [he0, he2] at hh
      · intro h
        have hh : Θ.b 0 e1 = -(Θ.b 0 e2) := congrArg Prod.snd h
        rw [hb0 e1, hb0 e2] at hh
        simp [he1, he2] at hh
      · intro h
        have hh : Θ.b 0 e2 = -(Θ.b 0 e1) := congrArg Prod.snd h
        rw [hb0 e2, hb0 e1] at hh
        simp [he1, he2] at hh
    · have h1k : 1 ≤ k + 1 := by omega
      have hpk : Θ.p (k + 1) = 3 := hpi (k + 1) (by omega) (by omega)
      let j2 : Fin (Θ.p (k + 1)) := ⟨2, by omega⟩
      have hj2 : (j2 : ℕ) = 2 := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine Prod.ext ?_ ?_
        · funext j
          show Θ.W (k + 1) e1 j = -(Θ.W (k + 1) e0 j)
          rw [hWl (k + 1) h1k hi e1 j, hWl (k + 1) h1k hi e0 j]
          have hk3 : (j : ℕ) < 3 := by have := j.isLt; omega
          have hj : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by omega
          rcases hj with h|h|h <;> simp [h, he0, he1]
        · show Θ.b (k + 1) e1 = -(Θ.b (k + 1) e0)
          rw [hbl (k + 1) h1k hi e1, hbl (k + 1) h1k hi e0]
          simp [he0, he1]
      · intro h
        have hh : Θ.W (k + 1) e0 j2 = -(Θ.W (k + 1) e2 j2) := congrFun (congrArg Prod.fst h) j2
        rw [hWl (k + 1) h1k hi e0 j2, hWl (k + 1) h1k hi e2 j2] at hh
        simp [he0, he2, hj2] at hh
      · intro h
        have hh : Θ.W (k + 1) e2 j2 = -(Θ.W (k + 1) e0 j2) := congrFun (congrArg Prod.fst h) j2
        rw [hWl (k + 1) h1k hi e2 j2, hWl (k + 1) h1k hi e0 j2] at hh
        simp [he0, he2, hj2] at hh
      · intro h
        have hh : Θ.W (k + 1) e1 j2 = -(Θ.W (k + 1) e2 j2) := congrFun (congrArg Prod.fst h) j2
        rw [hWl (k + 1) h1k hi e1 j2, hWl (k + 1) h1k hi e2 j2] at hh
        simp [he1, he2, hj2] at hh
      · intro h
        have hh : Θ.W (k + 1) e2 j2 = -(Θ.W (k + 1) e1 j2) := congrFun (congrArg Prod.fst h) j2
        rw [hWl (k + 1) h1k hi e2 j2, hWl (k + 1) h1k hi e1 j2] at hh
        simp [he1, he2, hj2] at hh
  obtain ⟨hP1, hP2, hP2', hP3, hP3'⟩ := key
  refine ⟨?_, ?_, ?_⟩
  · intro I hI
    unfold admissibleSets at hI
    rw [Finset.mem_filter] at hI
    obtain ⟨-, hpair⟩ := hI
    have hne01 : e0 ≠ e1 := by
      intro h
      have hh : (e0 : ℕ) = (e1 : ℕ) := congrArg (fun x : Fin (Θ.p (i + 1)) => (x : ℕ)) h
      rw [he0, he1] at hh
      exact absurd hh (by norm_num)
    by_cases h0 : e0 ∈ I
    · left
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hk3 : k.val < 3 := by have := k.isLt; omega
      have hkne1 : k ≠ e1 := by
        intro hh
        exact hpair e0 h0 e1 (hh ▸ hk) hne01 (by rw [hP1, neg_neg])
      have hkv1 : k.val ≠ 1 := by
        intro hh
        exact hkne1 (Fin.ext hh)
      have h3 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
      rcases h3 with h | h | h
      · left; exact h
      · exact absurd h hkv1
      · right; exact h
    · right
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hk3 : k.val < 3 := by have := k.isLt; omega
      have hkne0 : k ≠ e0 := by
        intro hh
        exact h0 (hh ▸ hk)
      have hkv0 : k.val ≠ 0 := by
        intro hh
        exact hkne0 (Fin.ext hh)
      have h3 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
      rcases h3 with h | h | h
      · exact absurd h hkv0
      · left; exact h
      · right; exact h
  · unfold admissibleSets
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    intro a ha c hc hac
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hc
    have ha' : a = e0 ∨ a = e2 := by
      rcases ha with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hc' : c = e0 ∨ c = e2 := by
      rcases hc with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl
    · intro _; exact absurd rfl hac
    · exact hP2
    · exact hP2'
    · intro _; exact absurd rfl hac
  · unfold admissibleSets
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    intro a ha c hc hac
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hc
    have ha' : a = e1 ∨ a = e2 := by
      rcases ha with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hc' : c = e1 ∨ c = e2 := by
      rcases hc with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl
    · intro _; exact absurd rfl hac
    · exact hP3
    · exact hP3'
    · intro _; exact absurd rfl hac
  /- @proof-region region.target-node.session.0a74c216897da6ac end -/

end Statlib.Imported
end

