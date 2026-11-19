import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3159296965_44c93ab5_3f1a219b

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
theorem statopia_math_node_2025627779_54d66fcb : ∀ (d : ℕ) (hd : 1 ≤ d) (h : Fin d → ℝ) (l : List (Fin d)) (k : Fin d)
    (Phi : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ)
    (hPhi : ContDiffOn ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) Phi (Statlib.Imported.IntermediateMixed.unitCube d))
    (hl : l.Nodup) (hk : k ∉ l) (hz0 : 0 < z k) (hz1 : z k < 1)
    (hstencil : ∀ (v : Fin d → ℝ),
      (∀ j ∈ l, |v j| ≤ |h j| / 2) →
      (∀ j : Fin d, j ∉ l → v j = 0) →
      z + v ∈ Statlib.Imported.IntermediateMixed.unitCube d),
    HasDerivAt
      (fun σ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l Phi (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
      (Statlib.Imported.IntermediateMixed.iterHolderDelta h l
        (fun y : Fin d → ℝ => (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) y) (Pi.single k (1 : ℝ))) z)
      0 ∧
    HasDerivAt
      (fun σ : ℝ =>
        Statlib.Imported.IntermediateMixed.iterHolderDelta h l
          (fun y : Fin d → ℝ => (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) y) (Pi.single k (1 : ℝ)))
          (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
      (Statlib.Imported.IntermediateMixed.iterHolderDelta h l
        (fun y : Fin d → ℝ =>
          (iteratedFDerivWithin ℝ 2 Phi (Statlib.Imported.IntermediateMixed.unitCube d) y) (fun _ : Fin 2 => Pi.single k (1 : ℝ)))
        z)
      0 := by
  /- @proof-region region.target-node.session.258c0c3ffc3b773d begin -/
  intro d hd h l k Phi z hPhi hl hk hzpos hzlt hstencil
  have freeDeriv1 : ∀ p : Fin d → ℝ, p ∈ Statlib.Imported.IntermediateMixed.unitCube d → 0 < p k → p k < 1 →
      HasDerivAt (fun τ : ℝ => Phi (p + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
        ((fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) p) (Pi.single k (1 : ℝ))) 0 := by
    intro p hp hpk0 hpk1
    have hcw : ContDiffWithinAt ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) Phi (Statlib.Imported.IntermediateMixed.unitCube d) p :=
      hPhi.contDiffWithinAt hp
    have hd : DifferentiableWithinAt ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) p :=
      hcw.differentiableWithinAt (by norm_num)
    have hfd : HasFDerivWithinAt Phi (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) p) (Statlib.Imported.IntermediateMixed.unitCube d) p :=
      hd.hasFDerivWithinAt
    have hline : HasDerivAt
        (fun τ : ℝ => p + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
        (Pi.single k (1 : ℝ) : Fin d → ℝ) 0 := by
      have h0 : HasDerivAt (fun τ : ℝ => τ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
          (Pi.single k (1 : ℝ) : Fin d → ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ) : Fin d → ℝ)
      exact (hasDerivAt_const_add_iff (p)).mpr h0
    have hev : ∀ᶠ τ : ℝ in nhds 0,
        p + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ) ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
      refine Filter.mem_of_superset
        (IsOpen.mem_nhds isOpen_Ioo (show (0 : ℝ) ∈ Set.Ioo (-(p k)) (1 - (p k)) from
          ⟨by linarith, by linarith⟩)) ?_
      intro τ hτ
      obtain ⟨hτ1, hτ2⟩ := hτ
      simp only [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc, Pi.le_def]
      constructor
      · intro i
        by_cases hi : i = k
        · subst hi
          simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
            mul_one]
          linarith
        · show (0 : ℝ) ≤ (p + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) i
          have hE : (Pi.single k (1 : ℝ) : Fin d → ℝ) i = 0 := by simp [hi]
          simp only [Pi.add_apply, Pi.smul_apply, hE, smul_zero, add_zero]
          simpa using (Set.mem_Icc.mp hp).1 i
      · intro i
        by_cases hi : i = k
        · subst hi
          simp only [Pi.one_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
            mul_one]
          linarith
        · show (p + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) i ≤ (1 : ℝ)
          have hE : (Pi.single k (1 : ℝ) : Fin d → ℝ) i = 0 := by simp [hi]
          simp only [Pi.add_apply, Pi.smul_apply, hE, smul_zero, add_zero]
          simpa using (Set.mem_Icc.mp hp).2 i
    have hcomp := hfd.comp_hasDerivAt_of_eq (0 : ℝ) hline hev (by simp)
    simpa [Function.comp] using hcomp
  have affineDeriv : ∀ (g : (Fin d → ℝ) → ℝ) (p : Fin d → ℝ), p ∈ Statlib.Imported.IntermediateMixed.unitCube d → 0 < p k → p k < 1 →
      DifferentiableWithinAt ℝ g (Statlib.Imported.IntermediateMixed.unitCube d) p →
      HasDerivAt (fun τ : ℝ => g (p + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
        ((fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d) p) (Pi.single k (1 : ℝ))) 0 := by
    intro g p hp hpk0 hpk1 hd
    have hfd : HasFDerivWithinAt g (fderivWithin ℝ g (Statlib.Imported.IntermediateMixed.unitCube d) p) (Statlib.Imported.IntermediateMixed.unitCube d) p :=
      hd.hasFDerivWithinAt
    have hline : HasDerivAt
        (fun τ : ℝ => p + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
        (Pi.single k (1 : ℝ) : Fin d → ℝ) 0 := by
      have h0 : HasDerivAt (fun τ : ℝ => τ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
          (Pi.single k (1 : ℝ) : Fin d → ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ) : Fin d → ℝ)
      exact (hasDerivAt_const_add_iff (p)).mpr h0
    have hev : ∀ᶠ τ : ℝ in nhds 0,
        p + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ) ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
      refine Filter.mem_of_superset
        (IsOpen.mem_nhds isOpen_Ioo (show (0 : ℝ) ∈ Set.Ioo (-(p k)) (1 - (p k)) from
          ⟨by linarith, by linarith⟩)) ?_
      intro τ hτ
      obtain ⟨hτ1, hτ2⟩ := hτ
      simp only [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc, Pi.le_def]
      constructor
      · intro i
        by_cases hi : i = k
        · subst hi
          simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          linarith
        · show (0 : ℝ) ≤ (p + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) i
          have hE : (Pi.single k (1 : ℝ) : Fin d → ℝ) i = 0 := by simp [hi]
          simp only [Pi.add_apply, Pi.smul_apply, hE, smul_zero, add_zero]
          simpa using (Set.mem_Icc.mp hp).1 i
      · intro i
        by_cases hi : i = k
        · subst hi
          simp only [Pi.one_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          linarith
        · show (p + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) i ≤ (1 : ℝ)
          have hE : (Pi.single k (1 : ℝ) : Fin d → ℝ) i = 0 := by simp [hi]
          simp only [Pi.add_apply, Pi.smul_apply, hE, smul_zero, add_zero]
          simpa using (Set.mem_Icc.mp hp).2 i
    have hcomp := hfd.comp_hasDerivAt_of_eq (0 : ℝ) hline hev (by simp)
    simpa [Function.comp] using hcomp
  have freeD : ∀ p : Fin d → ℝ, p ∈ Statlib.Imported.IntermediateMixed.unitCube d → 0 < p k → p k < 1 →
      HasDerivAt (fun τ : ℝ => Phi (p + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
        ((fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) p) (Pi.single k (1 : ℝ))) 0 := by
    intro p hp hpk0 hpk1
    exact affineDeriv Phi p hp hpk0 hpk1
      ((hPhi.contDiffWithinAt hp).differentiableWithinAt (by norm_num))
  have key : ∀ (l : List (Fin d)) (g g' : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ),
      l.Nodup → k ∉ l →
      (∀ v : Fin d → ℝ, (∀ j ∈ l, |v j| ≤ |h j| / 2) → (∀ j : Fin d, j ∉ l → v j = 0) → z + v ∈ Statlib.Imported.IntermediateMixed.unitCube d) →
      0 < z k → z k < 1 →
      (∀ p : Fin d → ℝ, p ∈ Statlib.Imported.IntermediateMixed.unitCube d → 0 < p k → p k < 1 →
        HasDerivAt (fun τ : ℝ => g (p + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
          (g' p) 0) →
      HasDerivAt (fun σ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l g (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
        (Statlib.Imported.IntermediateMixed.iterHolderDelta h l g' z) 0 := by
    intro l
    induction l with
    | nil =>
      intro g g' z hl hkl hst z0 z1 hgd
      have hzc : z ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
        have h := hst 0 (by simp) (by simp)
        simpa using h
      simpa [Statlib.Imported.IntermediateMixed.iterHolderDelta, Function.comp] using hgd z hzc z0 z1
    | cons j l' ih =>
      intro g g' z hl hkl hst z0 z1 hgd
      obtain ⟨hjl', hl'⟩ := List.nodup_cons.mp hl
      simp only [List.mem_cons, not_or] at hkl
      obtain ⟨hkj, hkl'⟩ := hkl
      set w : Fin d → ℝ := (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ) with hw_def
      have hw_supp : ∀ i, i ≠ j → w i = 0 := by
        intro i hi
        rw [hw_def]
        have hEi : (Pi.single j (1 : ℝ) : Fin d → ℝ) i = 0 := by simp [hi]
        simp only [Pi.smul_apply, hEi, smul_zero]
      have hw_j : |w j| ≤ |h j| / 2 := by
        rw [hw_def]
        have hEj : (Pi.single j (1 : ℝ) : Fin d → ℝ) j = 1 := by simp
        rw [Pi.smul_apply, hEj, smul_eq_mul, mul_one, abs_div]
        rw [show |(2 : ℝ)| = 2 from by norm_num]
      have ih_at : ∀ (a : Fin d → ℝ), (∀ i, i ≠ j → a i = 0) → |a j| ≤ |h j| / 2 →
          HasDerivAt (fun σ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l' g ((z + a) + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
            (Statlib.Imported.IntermediateMixed.iterHolderDelta h l' g' (z + a)) 0 := by
        intro a ha_supp ha_j
        have hmem : ∀ v : Fin d → ℝ, (∀ i ∈ l', |v i| ≤ |h i| / 2) → (∀ i : Fin d, i ∉ l' → v i = 0) → (z + a) + v ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
          intro v hv1 hv2
          have hv1' : ∀ i ∈ j :: l', |(a + v) i| ≤ |h i| / 2 := by
            intro i hi
            rcases List.mem_cons.mp hi with hij | hil'
            · rw [hij]
              have hva : v j = 0 := hv2 j hjl'
              rw [Pi.add_apply, hva, add_zero]
              exact ha_j
            · rw [Pi.add_apply]
              have hai : a i = 0 := ha_supp i (by intro h; subst h; exact absurd hil' hjl')
              rw [hai, zero_add]
              exact hv1 i hil'
          have hv2' : ∀ i : Fin d, i ∉ j :: l' → (a + v) i = 0 := by
            intro i hi
            have hij : i ≠ j := fun h => hi (List.mem_cons.mpr (Or.inl h))
            have hil' : i ∉ l' := fun h => hi (List.mem_cons.mpr (Or.inr h))
            rw [Pi.add_apply, ha_supp i hij, hv2 i hil', add_zero]
          have h := hst (a + v) hv1' hv2'
          simpa [add_assoc] using h
        have hak : (z + a) k = z k := by
          rw [Pi.add_apply, ha_supp k hkj, add_zero]
        exact ih g g' (z + a) hl' hkl' hmem (by rw [hak]; exact z0) (by rw [hak]; exact z1) hgd
      have h0 := ih_at 0 (fun _ _ => rfl) (by simp only [Pi.zero_apply, abs_zero]; positivity)
      have hm := ih_at (-w) (fun i hi => by simp only [Pi.neg_apply, hw_supp i hi, neg_zero])
        (by rw [Pi.neg_apply, abs_neg]; exact hw_j)
      have hp := ih_at w hw_supp hw_j
      have hcomb := (h0.sub (hm.const_smul (1 / 2 : ℝ))).sub (hp.const_smul (1 / 2 : ℝ))
      have hfun : (fun σ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h (j :: l') g (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
          = (fun σ : ℝ =>
              Statlib.Imported.IntermediateMixed.iterHolderDelta h l' g ((z + 0) + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
              - (1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l' g ((z + -w) + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
              - (1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l' g ((z + w) + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))) := by
        funext σ
        simp only [Statlib.Imported.IntermediateMixed.iterHolderDelta, List.foldr_cons, Statlib.Imported.IntermediateMixed.holderDelta]
        rw [hw_def]
        have e1 : (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
            = (z + 0) + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by abel
        have e2 : (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) - ((h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ))
            = (z + -((h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ))) + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by abel
        have e3 : (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + ((h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ))
            = (z + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by abel
        rw [e2, e3, e1]
      have hval : Statlib.Imported.IntermediateMixed.iterHolderDelta h (j :: l') g' z
          = Statlib.Imported.IntermediateMixed.iterHolderDelta h l' g' (z + 0)
            - (1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l' g' (z + -w)
            - (1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l' g' (z + w) := by
        simp only [Statlib.Imported.IntermediateMixed.iterHolderDelta, List.foldr_cons, Statlib.Imported.IntermediateMixed.holderDelta]
        rw [hw_def]
        have g1 : z + 0 = z := by abel
        have g2 : z + -((h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ))
            = z - ((h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) := by abel
        rw [g1, g2]
      rw [hfun, hval]
      convert hcomb using 1
  refine ⟨?_, ?_⟩
  · exact key l Phi (fun y : Fin d → ℝ => (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) y) (Pi.single k (1 : ℝ))) z hl hk hstencil hzpos hzlt freeD
  · exact key l (fun y : Fin d → ℝ => (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) y) (Pi.single k (1 : ℝ)))
      (fun y : Fin d → ℝ => (iteratedFDerivWithin ℝ 2 Phi (Statlib.Imported.IntermediateMixed.unitCube d) y) (fun _ : Fin 2 => Pi.single k (1 : ℝ)))
      z hl hk hstencil hzpos hzlt (statopia_math_node_3159296965_44c93ab5 d k Phi hPhi)
  /- @proof-region region.target-node.session.258c0c3ffc3b773d end -/

end Statlib.Imported
end

