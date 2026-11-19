import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3353083403_2932e544_476602db
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3454764986_9452f4ec_6f3187c1

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e


open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_3032003639_d84ac981 : ∀ (d : ℕ) (hd : 1 ≤ d) (h : Fin d → ℝ),
    
    (∀ (S : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) (x0 : Fin d → ℝ),
        Statlib.Imported.IntermediateMixed.iterHolderDelta h S.toList f x0
          = ∑ ν : ↥S → Fin 3,
              (∏ j : ↥S, Statlib.Imported.IntermediateMixed.holderOmega (ν j)) *
                f (x0 + ∑ j : ↥S,
                      (Statlib.Imported.IntermediateMixed.holderEps (ν j) * h (j : Fin d) / 2) •
                        (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))) ∧
    
    (∀ (l : List (Fin d)) (f : (Fin d → ℝ) → ℝ) (x0 : Fin d → ℝ), l.Nodup →
        Statlib.Imported.IntermediateMixed.iterHolderDelta h l f x0 = Statlib.Imported.IntermediateMixed.iterHolderDelta h l.toFinset.toList f x0) ∧
    
    (∀ (f : (Fin d → ℝ) → ℝ) (x0 : Fin d → ℝ),
        Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0
          = ∑ ν : Fin d → Fin 3, Statlib.Imported.IntermediateMixed.holderWprod ν * f (Statlib.Imported.IntermediateMixed.holderXshift h x0 ν)) ∧
    
    (∀ (x0 : Fin d → ℝ) (ν : Fin d → Fin 3) (k : Fin d),
        Statlib.Imported.IntermediateMixed.holderXshift h x0 ν k = x0 k + Statlib.Imported.IntermediateMixed.holderEps (ν k) * h k / 2) ∧
    
    (∀ (x0 : Fin d → ℝ) (ν : Fin d → Fin 3),
        Statlib.Imported.IntermediateMixed.holderXshift h x0 ν
          = x0 + ∑ k : Fin d,
              (Statlib.Imported.IntermediateMixed.holderEps (ν k) * (h k / 2)) • (Pi.single k (1 : ℝ) : Fin d → ℝ)) ∧
    
    (∀ (l : List (Fin d)), l.Nodup → (∀ k : Fin d, k ∈ l) →
        ∀ (f : (Fin d → ℝ) → ℝ) (x0 : Fin d → ℝ),
          Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0 = Statlib.Imported.IntermediateMixed.iterHolderDelta h l f x0) ∧
    
    (∀ (j : Fin d) (a b : ℝ) (g u : (Fin d → ℝ) → ℝ),
        Statlib.Imported.IntermediateMixed.holderDelta h j (fun x => a * g x + b * u x)
          = fun x => a * Statlib.Imported.IntermediateMixed.holderDelta h j g x + b * Statlib.Imported.IntermediateMixed.holderDelta h j u x) ∧
    
    (∀ (j k : Fin d) (g : (Fin d → ℝ) → ℝ),
        Statlib.Imported.IntermediateMixed.holderDelta h j (Statlib.Imported.IntermediateMixed.holderDelta h k g) = Statlib.Imported.IntermediateMixed.holderDelta h k (Statlib.Imported.IntermediateMixed.holderDelta h j g)) ∧
    
    (∀ (g : (Fin d → ℝ) → ℝ) (R : Set (Fin d → ℝ)) (M : ℝ) (k : Fin d),
        (∀ x ∈ R, |g x| ≤ M) →
        (∀ x ∈ R,
          x - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ) ∈ R ∧
            x + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ) ∈ R) →
        ∀ x ∈ R, |Statlib.Imported.IntermediateMixed.holderDelta h k g x| ≤ (2 : ℝ) * M) ∧
    
    (∀ (g : (Fin d → ℝ) → ℝ) (R : Set (Fin d → ℝ)) (M : ℝ) (S : Finset (Fin d)),
        (∀ x ∈ R, |g x| ≤ M) →
        (∀ j ∈ S, ∀ x ∈ R,
          x - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ) ∈ R ∧
            x + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ) ∈ R) →
        ∀ x ∈ R, |Statlib.Imported.IntermediateMixed.iterHolderDelta h S.toList g x| ≤ (2 : ℝ) ^ S.card * M) := by
  /- @proof-region region.target-node.session.2380409a8d9a04b3 begin -/
  intro d hd h
  have hLin : ∀ (j : Fin d) (a b : ℝ) (g u : (Fin d → ℝ) → ℝ),
      Statlib.Imported.IntermediateMixed.holderDelta h j (fun x => a * g x + b * u x)
        = fun x => a * Statlib.Imported.IntermediateMixed.holderDelta h j g x + b * Statlib.Imported.IntermediateMixed.holderDelta h j u x := by
    intro j a b g u
    funext x
    simp only [Statlib.Imported.IntermediateMixed.holderDelta]
    ring
  have hComm : ∀ (j k : Fin d) (g : (Fin d → ℝ) → ℝ),
      Statlib.Imported.IntermediateMixed.holderDelta h j (Statlib.Imported.IntermediateMixed.holderDelta h k g) = Statlib.Imported.IntermediateMixed.holderDelta h k (Statlib.Imported.IntermediateMixed.holderDelta h j g) := by
    intro j k g
    funext x
    have e1 : x - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)
          - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
        = x - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
          - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by abel
    have e2 : x - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)
          + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
        = x + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
          - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by abel
    have e3 : x + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)
          - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
        = x - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
          + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by abel
    have e4 : x + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)
          + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
        = x + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
          + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by abel
    simp only [Statlib.Imported.IntermediateMixed.holderDelta]
    rw [e1, e2, e3, e4]
    ring
  have hSingle : ∀ (g : (Fin d → ℝ) → ℝ) (R : Set (Fin d → ℝ)) (M : ℝ) (k : Fin d),
      (∀ x ∈ R, |g x| ≤ M) →
      (∀ x ∈ R,
        x - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ) ∈ R ∧
          x + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ) ∈ R) →
      ∀ x ∈ R, |Statlib.Imported.IntermediateMixed.holderDelta h k g x| ≤ (2 : ℝ) * M := by
    intro g R M k hbound hshift x hx
    obtain ⟨h1a, h1b⟩ := abs_le.mp (hbound x hx)
    obtain ⟨h2a, h2b⟩ := abs_le.mp (hbound _ (hshift x hx).1)
    obtain ⟨h3a, h3b⟩ := abs_le.mp (hbound _ (hshift x hx).2)
    simp only [Statlib.Imported.IntermediateMixed.holderDelta]
    rw [abs_le]
    constructor <;> nlinarith
  have key : ∀ (T : Finset (Fin d)) (l : List (Fin d)), l.Nodup → l.toFinset = T →
      ∀ (f : (Fin d → ℝ) → ℝ) (x0 : Fin d → ℝ),
      Statlib.Imported.IntermediateMixed.iterHolderDelta h l f x0
        = ∑ ν : ↥T → Fin 3, (∏ j : ↥T, Statlib.Imported.IntermediateMixed.holderOmega (ν j)) *
            f (x0 + ∑ j : ↥T, (Statlib.Imported.IntermediateMixed.holderEps (ν j) * h (j : Fin d) / 2) •
              (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ)) := by
    intro T l hl hT f x0
    subst hT
    exact statopia_math_node_3454764986_9452f4ec d h l hl f x0
  have hsingle : ∀ (c : Fin d → ℝ),
      (∑ k : Fin d, c k • (Pi.single k (1 : ℝ) : Fin d → ℝ)) = fun k => c k := by
    intro c
    funext k
    rw [Finset.sum_apply]
    have hterm : ∀ b ∈ (Finset.univ : Finset (Fin d)), b ≠ k →
        (c b • (Pi.single b (1 : ℝ) : Fin d → ℝ)) k = 0 := by
      intro b _ hbk
      simp [Pi.single_eq_of_ne, hbk]
    rw [Finset.sum_eq_single k hterm (fun hk => absurd (Finset.mem_univ k) hk)]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hLin, hComm, hSingle, ?_⟩
  · intro S f x0
    have hnd : S.toList.Nodup := Finset.nodup_toList S
    have hts : S.toList.toFinset = S := by simp
    exact key S S.toList hnd hts f x0
  · intro l f x0 hl
    have hnd2 : l.toFinset.toList.Nodup := Finset.nodup_toList l.toFinset
    have hts : l.toFinset.toList.toFinset = l.toFinset := by simp
    have h1 := key l.toFinset l hl rfl f x0
    have h2 := key l.toFinset l.toFinset.toList hnd2 hts f x0
    exact h1.trans h2.symm
  · intro f x0
    rfl
  · intro x0 ν k
    rfl
  · intro x0 ν
    rw [hsingle (fun k : Fin d => Statlib.Imported.IntermediateMixed.holderEps (ν k) * (h k / 2))]
    funext k
    simp only [Statlib.Imported.IntermediateMixed.holderXshift, Pi.add_apply]
    ring
  · intro l hl hmem f x0
    have hT : l.toFinset = Finset.univ :=
      Finset.eq_univ_of_forall (fun k => by simpa using hmem k)
    have h1 := key Finset.univ l hl hT f x0
    have hmc : Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0
        = ∑ ν : Fin d → Fin 3, Statlib.Imported.IntermediateMixed.holderWprod ν * f (Statlib.Imported.IntermediateMixed.holderXshift h x0 ν) := rfl
    let eu : ↥(Finset.univ : Finset (Fin d)) ≃ Fin d :=
      { toFun := fun j => j.1
        invFun := fun k => ⟨k, Finset.mem_univ k⟩
        left_inv := fun j => Subtype.ext rfl
        right_inv := fun k => rfl }
    let E : (↥(Finset.univ : Finset (Fin d)) → Fin 3) ≃ (Fin d → Fin 3) :=
      { toFun := fun ν k => ν ⟨k, Finset.mem_univ k⟩
        invFun := fun μ j => μ j.1
        left_inv := fun ν => by funext j; exact congrArg ν (Subtype.ext rfl)
        right_inv := fun μ => rfl }
    have hprod : ∀ (i : ↥(Finset.univ : Finset (Fin d)) → Fin 3),
        (∏ j : ↥(Finset.univ : Finset (Fin d)), Statlib.Imported.IntermediateMixed.holderOmega (i j)) = Statlib.Imported.IntermediateMixed.holderWprod (E i) := by
      intro i
      have hp := Equiv.prod_comp eu.symm
        (fun j : ↥(Finset.univ : Finset (Fin d)) => Statlib.Imported.IntermediateMixed.holderOmega (i j))
      exact hp.symm
    have hsum1 : ∀ (γ : ↥(Finset.univ : Finset (Fin d)) → ℝ),
        (∑ j : ↥(Finset.univ : Finset (Fin d)),
            γ j • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))
          = ∑ k : Fin d, γ ⟨k, Finset.mem_univ k⟩ •
              (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
      intro γ
      exact Equiv.sum_comp eu
        (fun k : Fin d => γ ⟨k, Finset.mem_univ k⟩ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
    have hpt : ∀ (i : ↥(Finset.univ : Finset (Fin d)) → Fin 3),
        (x0 + ∑ j : ↥(Finset.univ : Finset (Fin d)),
            (Statlib.Imported.IntermediateMixed.holderEps (i j) * h (j : Fin d) / 2) •
              (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))
          = Statlib.Imported.IntermediateMixed.holderXshift h x0 (E i) := by
      intro i
      have hA := hsum1 (fun j : ↥(Finset.univ : Finset (Fin d)) =>
        Statlib.Imported.IntermediateMixed.holderEps (i j) * h (j : Fin d) / 2)
      have hB := hsingle (fun k : Fin d => Statlib.Imported.IntermediateMixed.holderEps (i ⟨k, Finset.mem_univ k⟩) * h k / 2)
      rw [hA, hB]
      rfl
    have hsummand : ∀ (i : ↥(Finset.univ : Finset (Fin d)) → Fin 3),
        (∏ j : ↥(Finset.univ : Finset (Fin d)), Statlib.Imported.IntermediateMixed.holderOmega (i j)) *
            f (x0 + ∑ j : ↥(Finset.univ : Finset (Fin d)),
                  (Statlib.Imported.IntermediateMixed.holderEps (i j) * h (j : Fin d) / 2) •
                    (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))
          = Statlib.Imported.IntermediateMixed.holderWprod (E i) * f (Statlib.Imported.IntermediateMixed.holderXshift h x0 (E i)) := by
      intro i
      rw [hprod i, hpt i]
    have h2 : (∑ ν : ↥(Finset.univ : Finset (Fin d)) → Fin 3,
          (∏ j : ↥(Finset.univ : Finset (Fin d)), Statlib.Imported.IntermediateMixed.holderOmega (ν j)) *
            f (x0 + ∑ j : ↥(Finset.univ : Finset (Fin d)),
                  (Statlib.Imported.IntermediateMixed.holderEps (ν j) * h (j : Fin d) / 2) •
                    (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ)))
        = Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0 := by
      rw [hmc]
      have hcast : (∑ i : ↥(Finset.univ : Finset (Fin d)) → Fin 3,
            (∏ j : ↥(Finset.univ : Finset (Fin d)), Statlib.Imported.IntermediateMixed.holderOmega (i j)) *
              f (x0 + ∑ j : ↥(Finset.univ : Finset (Fin d)),
                    (Statlib.Imported.IntermediateMixed.holderEps (i j) * h (j : Fin d) / 2) •
                      (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ)))
          = ∑ i : ↥(Finset.univ : Finset (Fin d)) → Fin 3,
              (fun ν : Fin d → Fin 3 => Statlib.Imported.IntermediateMixed.holderWprod ν * f (Statlib.Imported.IntermediateMixed.holderXshift h x0 ν)) (E i) := by
        exact Finset.sum_congr rfl (fun i _ => hsummand i)
      exact hcast.trans (Equiv.sum_comp E
        (fun ν : Fin d → Fin 3 => Statlib.Imported.IntermediateMixed.holderWprod ν * f (Statlib.Imported.IntermediateMixed.holderXshift h x0 ν)))
    exact h2.symm.trans h1.symm
  · intro g R M S hbound hshift x hx
    have hlist : ∀ (l : List (Fin d)),
        (∀ j ∈ l, ∀ y ∈ R,
          y - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ) ∈ R ∧
            y + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ) ∈ R) →
        ∀ y ∈ R, |Statlib.Imported.IntermediateMixed.iterHolderDelta h l g y| ≤ (2 : ℝ) ^ l.length * M := by
      intro l
      induction l with
      | nil =>
          intro hcl y hy
          have h1 : Statlib.Imported.IntermediateMixed.iterHolderDelta h [] g = g := rfl
          rw [h1]
          have h2 : (2 : ℝ) ^ ([] : List (Fin d)).length * M = M := by
            rw [List.length_nil, pow_zero]
            ring
          rw [h2]
          exact hbound y hy
      | cons a t ih =>
          intro hcl y hy
          have hmem : a ∈ a :: t := by simp
          have hstep := hSingle (Statlib.Imported.IntermediateMixed.iterHolderDelta h t g) R ((2 : ℝ) ^ t.length * M) a
            (fun z hz => ih (fun j hj w hw => hcl j (by simp [hj]) w hw) z hz)
            (fun z hz => ⟨(hcl a hmem z hz).1, (hcl a hmem z hz).2⟩) y hy
          have h1 : Statlib.Imported.IntermediateMixed.iterHolderDelta h (a :: t) g = Statlib.Imported.IntermediateMixed.holderDelta h a (Statlib.Imported.IntermediateMixed.iterHolderDelta h t g) := rfl
          rw [h1]
          have h2 : (2 : ℝ) ^ (a :: t).length * M = 2 * ((2 : ℝ) ^ t.length * M) := by
            rw [List.length_cons, pow_succ]
            ring
          rw [h2]
          exact hstep
    have hres := hlist S.toList (fun j hj z hz => hshift j (by simpa using hj) z hz) x hx
    simpa using hres
  /- @proof-region region.target-node.session.2380409a8d9a04b3 end -/

end Statlib.Imported
end

