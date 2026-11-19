import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_1517503582_c9f86add_0f61a6f2
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2025627779_54d66fcb_7cf62a66
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2195096446_239db68a_9fd21713
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3032003639_d84ac981_252a0dd1
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3353083403_2932e544_476602db
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_4015228840_6d15677d_e920928e
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_629219306_35d63943_0467ae0c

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
theorem statopia_math_node_3157769449_9f10c8f4 : ∀ (d : ℕ) (hd : 1 ≤ d) (h : Fin d → ℝ)
    (R : Set (Fin d → ℝ)) (S J : Finset (Fin d)) (hSJ : Disjoint S J) (M : ℝ) (hM : 0 ≤ M)
    (N : ℕ) (hN : 2 * S.card ≤ N) (f : (Fin d → ℝ) → ℝ)
    (hf : ContDiffOn ℝ (((N : ℕ) : ℕ∞) : WithTop ℕ∞) f (Statlib.Imported.IntermediateMixed.unitCube d))
    (hg1 : ∀ x ∈ R, ∀ y : Fin d → ℝ,
      (∀ k : Fin d, k ∈ S ∪ J → |y k - x k| ≤ |h k| / 2) →
        (∀ k : Fin d, k ∉ S ∪ J → y k = x k) → y ∈ Statlib.Imported.IntermediateMixed.unitCube d)
    (hg2 : ∀ x ∈ R, ∀ y : Fin d → ℝ,
      (∀ k : Fin d, k ∈ S → |y k - x k| ≤ |h k| / 2) →
        (∀ k : Fin d, k ∉ S → y k = x k) →
          |Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList
            (fun z : Fin d → ℝ =>
              Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0) f z) y| ≤ M),
    ∀ x ∈ R,
      |Statlib.Imported.IntermediateMixed.iterHolderDelta h S.toList (Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList f) x| ≤
        ((∏ k ∈ S, (h k) ^ 2) / (8 : ℝ) ^ S.card) * M := by
  /- @proof-region region.target-node.session.46dcfd7f1324d51b begin -/
  intro d hd h R S J hSJ M hM N hN f hf hg1 hg2 x hx
  by_cases hS : S = ∅
  · subst hS
    have hni : ∀ L : List (Fin d), L.flatMap (fun k => List.replicate (0 : ℕ) k) = [] := by
      intro L
      induction L with
      | nil => rfl
      | cons a l ih => simp [List.flatMap, ih]
    have hmi : (fun k : Fin d => if k ∈ (∅ : Finset (Fin d)) then (2 : ℕ) else 0)
        = fun k : Fin d => (0 : ℕ) := by
      funext k
      simp
    have hli : Statlib.Imported.IntermediateMixed.multiIndexList (fun k : Fin d => if k ∈ (∅ : Finset (Fin d)) then (2 : ℕ) else 0)
        = [] := by
      rw [hmi]
      exact hni (List.finRange d)
    have hzero : (fun z : Fin d → ℝ =>
        Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun k : Fin d => if k ∈ (∅ : Finset (Fin d)) then (2 : ℕ) else 0) f z)
        = f := by
      funext z
      unfold Statlib.Imported.IntermediateMixed.mixedPartialWithin
      rw [hli]
      simp [iteratedFDerivWithin_zero_apply]
    rw [hzero] at hg2
    simpa [Statlib.Imported.IntermediateMixed.iterHolderDelta] using
      hg2 x hx x (fun k hk => by simp at hk) (fun k _ => rfl)
  · by_cases hz : ∃ k ∈ S, h k = 0
    · obtain ⟨k, hkS, hk0⟩ := hz
      have hΔ0pt : ∀ (j : Fin d), h j = 0 → ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
          Statlib.Imported.IntermediateMixed.holderDelta h j g y = 0 := by
        intro j hj g y
        simp only [Statlib.Imported.IntermediateMixed.holderDelta, hj, zero_div, zero_smul, sub_zero, add_zero]
        ring
      have hΔ0 : ∀ (j : Fin d), h j = 0 → ∀ g : (Fin d → ℝ) → ℝ, Statlib.Imported.IntermediateMixed.holderDelta h j g = 0 := by
        intro j hj g
        funext y
        exact hΔ0pt j hj g y
      have hΔz : ∀ j : Fin d, Statlib.Imported.IntermediateMixed.holderDelta h j (fun _ => (0 : ℝ)) = 0 := by
        intro j
        funext y
        simp [Statlib.Imported.IntermediateMixed.holderDelta]
      have hiter0 : ∀ (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
          (∃ j ∈ l, h j = 0) → Statlib.Imported.IntermediateMixed.iterHolderDelta h l g = 0 := by
        intro l
        induction l with
        | nil =>
          intro g hmem
          obtain ⟨j, hj, _⟩ := hmem
          simp at hj
        | cons a l ih =>
          intro g hmem
          show Statlib.Imported.IntermediateMixed.holderDelta h a (Statlib.Imported.IntermediateMixed.iterHolderDelta h l g) = 0
          obtain ⟨j, hj, hj0⟩ := hmem
          rcases List.mem_cons.1 hj with rfl | hjl
          · exact hΔ0 j hj0 _
          · rw [ih g ⟨j, hjl, hj0⟩]
            exact hΔz a
      have hzero : Statlib.Imported.IntermediateMixed.iterHolderDelta h S.toList (Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList f) = 0 :=
        hiter0 S.toList _ ⟨k, Finset.mem_toList.2 hkS, hk0⟩
      have hprod0 : (∏ j ∈ S, (h j) ^ 2) = 0 :=
        Finset.prod_eq_zero hkS (by simp [hk0])
      rw [hzero]
      simp [hprod0]
    · have hcomm : ∀ (j k : Fin d) (g : (Fin d → ℝ) → ℝ),
          Statlib.Imported.IntermediateMixed.holderDelta h j (Statlib.Imported.IntermediateMixed.holderDelta h k g) = Statlib.Imported.IntermediateMixed.holderDelta h k (Statlib.Imported.IntermediateMixed.holderDelta h j g) := by
        obtain ⟨-, -, -, -, -, -, -, hck, -, -⟩ :=
          statopia_math_node_3032003639_d84ac981 d hd h
        exact hck
      have hswap : ∀ (j : Fin d) (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
          Statlib.Imported.IntermediateMixed.holderDelta h j (Statlib.Imported.IntermediateMixed.iterHolderDelta h l g) = Statlib.Imported.IntermediateMixed.iterHolderDelta h l (Statlib.Imported.IntermediateMixed.holderDelta h j g) := by
        intro j l
        induction l with
        | nil => intro g; rfl
        | cons a l ih =>
            intro g
            exact Eq.trans (hcomm j a (Statlib.Imported.IntermediateMixed.iterHolderDelta h l g)) (congrArg (Statlib.Imported.IntermediateMixed.holderDelta h a) (ih g))
      have hsnoc : ∀ (l : List (Fin d)) (a : Fin d) (g : (Fin d → ℝ) → ℝ),
          Statlib.Imported.IntermediateMixed.iterHolderDelta h (l ++ [a]) g = Statlib.Imported.IntermediateMixed.iterHolderDelta h l (Statlib.Imported.IntermediateMixed.holderDelta h a g) := by
        intro l
        induction l with
        | nil => intro a g; rfl
        | cons b l ih => intro a g; exact congrArg (Statlib.Imported.IntermediateMixed.holderDelta h b) (ih a g)
      have hrev : ∀ (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
          Statlib.Imported.IntermediateMixed.iterHolderDelta h l g = Statlib.Imported.IntermediateMixed.iterHolderDelta h l.reverse g := by
        intro l
        induction l with
        | nil => intro g; rfl
        | cons a l ih =>
            intro g
            rw [List.reverse_cons, hsnoc l.reverse a g, ← hswap a l.reverse g]
            exact congrArg (Statlib.Imported.IntermediateMixed.holderDelta h a) (ih g)
      have hbox : ∀ (w : Fin d → ℝ), (∀ k ∈ S, |w k| ≤ |h k| / 2) →
          (∀ k : Fin d, k ∉ S → w k = 0) → x + w ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
        intro w hw hws
        refine hg1 x hx (x + w) ?_ ?_
        · intro k hk
          have h1 : (x + w) k - x k = w k := by simp
          rw [h1]
          by_cases hkS : k ∈ S
          · exact hw k hkS
          · rw [hws k hkS, abs_zero]
            positivity
        · intro k hk
          have hkS : k ∉ S := fun h => hk (by simp [h])
          have h1 : (x + w) k = x k + w k := by simp
          rw [h1, hws k hkS]
          ring
      have hMspec : ∀ (w : Fin d → ℝ), (∀ k ∈ S, |w k| ≤ |h k| / 2) →
          (∀ k : Fin d, k ∉ S → w k = 0) →
          |Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList
            (fun z : Fin d → ℝ =>
              Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0) f z)
            (x + w)| ≤ M := by
        intro w hw hws
        refine hg2 x hx (x + w) ?_ ?_
        · intro k hk
          have h1 : (x + w) k - x k = w k := by simp
          rw [h1]
          exact hw k hk
        · intro k hk
          have h1 : (x + w) k = x k + w k := by simp
          rw [h1, hws k hk]
          ring
      have hprod : (∏ k ∈ S, ((h k) ^ 2 / 8)) =
          ((∏ k ∈ S, (h k) ^ 2) / (8 : ℝ) ^ S.card) := by
        rw [Finset.prod_div_distrib, Finset.prod_const]
      have hxcube : x ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
        refine hg1 x hx x ?_ ?_
        · intro k hk
          rw [sub_self, abs_zero]
          positivity
        · intro k hk
          rfl
      have happ : ∀ (l₁ l₂ : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
          Statlib.Imported.IntermediateMixed.iterHolderDelta h (l₁ ++ l₂) g = Statlib.Imported.IntermediateMixed.iterHolderDelta h l₁ (Statlib.Imported.IntermediateMixed.iterHolderDelta h l₂ g) := by
        intro l₁
        induction l₁ with
        | nil => intro l₂ g; rfl
        | cons a l ih => intro l₂ g; exact congrArg (Statlib.Imported.IntermediateMixed.holderDelta h a) (ih l₂ g)
      have hJG : Statlib.Imported.IntermediateMixed.iterHolderDelta h (S.toList ++ J.toList) f =
          Statlib.Imported.IntermediateMixed.iterHolderDelta h S.toList (Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList f) :=
        happ S.toList J.toList f
      have hM0 : |Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList
          (fun z : Fin d → ℝ =>
            Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0) f z)
          x| ≤ M := by
        refine hg2 x hx x ?_ ?_
        · intro k hk
          rw [sub_self, abs_zero]
          positivity
        · intro k hk
          rfl
      have hSpos : 0 < S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS)
      have hN2 : 2 ≤ N := by
        have h1 := hN
        omega
      have hconst : ∀ k : Fin d, ((|h k| / 2) ^ 2 / 2) = (h k) ^ 2 / 8 := by
        intro k
        by_cases hk : 0 ≤ h k
        · rw [abs_of_nonneg hk]
          ring
        · rw [abs_of_neg (not_le.1 hk)]
          ring
      have hboxJ : ∀ (w : Fin d → ℝ), (∀ k ∈ S ∪ J, |w k| ≤ |h k| / 2) →
          (∀ k : Fin d, k ∉ S ∪ J → w k = 0) → x + w ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
        intro w hw hws
        refine hg1 x hx (x + w) ?_ ?_
        · intro k hk
          have h1 : (x + w) k - x k = w k := by simp
          rw [h1]
          exact hw k hk
        · intro k hk
          have h1 : (x + w) k = x k + w k := by simp
          rw [h1, hws k hk]
          ring
      have hf2 : ContDiffOn ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) f (Statlib.Imported.IntermediateMixed.unitCube d) := by
        refine hf.of_le ?_
        exact_mod_cast hN2
      have hshift : ∀ (F : ℝ → ℝ) (F' a : ℝ),
          HasDerivAt (fun s : ℝ => F (s + a)) F' 0 → HasDerivAt F F' a := by
        intro F F' a h
        have h2 : HasDerivAt (fun s : ℝ => F (s + a)) F' (a + -a) := by
          simpa using h
        have h3 : HasDerivAt (fun x : ℝ => F ((x + -a) + a)) F' a :=
          HasDerivAt.comp_add_const a (-a) h2
        have h4 : (fun x : ℝ => F ((x + -a) + a)) = F := by
          funext x
          show F ((x + -a) + a) = F x
          congr 1
          ring
        rwa [h4] at h3
      have hdelta_of_phi : ∀ (u : (Fin d → ℝ) → ℝ) (k : Fin d) (z : Fin d → ℝ) (C : ℝ)
          (φ φ' φ'' : ℝ → ℝ),
          (∀ σ : ℝ, φ σ = u (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))) →
          (∀ σ ∈ Set.Ioo (-(|h k| / 2)) (|h k| / 2), HasDerivAt φ (φ' σ) σ) →
          (∀ σ ∈ Set.Ioo (-(|h k| / 2)) (|h k| / 2), HasDerivAt φ' (φ'' σ) σ) →
          (∀ σ ∈ Set.Ioo (-(|h k| / 2)) (|h k| / 2), |φ'' σ| ≤ C) →
          ContinuousOn φ (Set.Icc (-(|h k| / 2)) (|h k| / 2)) →
          |Statlib.Imported.IntermediateMixed.holderDelta h k u z| ≤ ((h k) ^ 2 / 8) * C := by
        intro u k z C φ φ' φ'' hφ h1 h2 h3 hcont
        have hkey := statopia_math_node_2195096446_239db68a (|h k| / 2) C φ φ' φ''
          (by positivity : (0 : ℝ) ≤ |h k| / 2) h1 h2 h3 hcont
        have hval : |(φ (|h k| / 2) + φ (-(|h k| / 2))) / 2 - φ 0| = |Statlib.Imported.IntermediateMixed.holderDelta h k u z| := by
          have hsum : φ (|h k| / 2) + φ (-(|h k| / 2)) = φ (h k / 2) + φ (-(h k / 2)) := by
            by_cases hk : 0 ≤ h k
            · rw [abs_of_nonneg hk]
            · rw [abs_of_neg (not_le.1 hk)]
              have h1' : -h k / 2 = -(h k / 2) := by ring
              have h2' : -(-(h k / 2)) = h k / 2 := by ring
              rw [h1', h2']
              ring
          have hP : (φ (h k / 2) + φ (-(h k / 2))) / 2 - φ 0 = -(Statlib.Imported.IntermediateMixed.holderDelta h k u z) := by
            rw [hφ (h k / 2), hφ (-(h k / 2)), hφ 0, Statlib.Imported.IntermediateMixed.holderDelta]
            have hv : z + (-(h k / 2)) • (Pi.single k (1 : ℝ) : Fin d → ℝ)
                = z - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
              rw [neg_smul, sub_eq_add_neg]
            rw [zero_smul, add_zero, hv]
            ring
          rw [hsum, hP, abs_neg]
        calc |Statlib.Imported.IntermediateMixed.holderDelta h k u z| = |(φ (|h k| / 2) + φ (-(|h k| / 2))) / 2 - φ 0| := hval.symm
          _ ≤ ((|h k| / 2) ^ 2 / 2) * C := hkey
          _ = ((h k) ^ 2 / 8) * C := by rw [hconst k]
      have hderivStage : ∀ (l : List (Fin d)) (k : Fin d) (Φ : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ),
          ContDiffOn ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ (Statlib.Imported.IntermediateMixed.unitCube d) →
          l.Nodup →
          k ∉ l →
          (∀ (σ : ℝ) (v : Fin d → ℝ),
              (∀ j ∈ l, |v j| ≤ |h j| / 2) →
              (∀ j : Fin d, j ∉ l → v j = 0) →
              z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) + v ∈ Statlib.Imported.IntermediateMixed.unitCube d) →
          ∀ (σ : ℝ), 0 < (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k →
              (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k < 1 →
            HasDerivAt
              (fun τ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l Φ (z + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
              (Statlib.Imported.IntermediateMixed.iterHolderDelta h l
                (fun y : Fin d → ℝ => (fderivWithin ℝ Φ (Statlib.Imported.IntermediateMixed.unitCube d) y) (Pi.single k (1 : ℝ)))
                (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))) σ ∧
            HasDerivAt
              (fun τ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l
                (fun y : Fin d → ℝ => (fderivWithin ℝ Φ (Statlib.Imported.IntermediateMixed.unitCube d) y) (Pi.single k (1 : ℝ)))
                (z + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
              (Statlib.Imported.IntermediateMixed.iterHolderDelta h l
                (fun y : Fin d → ℝ =>
                  (iteratedFDerivWithin ℝ 2 Φ (Statlib.Imported.IntermediateMixed.unitCube d) y) (fun _ : Fin 2 => Pi.single k (1 : ℝ)))
                (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))) σ := by
        intro l k Φ z hΦ hl hk hst σ hσ1 hσ2
        have hbr := statopia_math_node_2025627779_54d66fcb d hd h l k Φ
          (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) hΦ hl hk hσ1 hσ2 (hst σ)
        have hf1 : (fun s : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l Φ
              ((z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
            = (fun s : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l Φ
              (z + (s + σ) • (Pi.single k (1 : ℝ) : Fin d → ℝ))) := by
          funext s
          have harg : (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
              + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)
              = z + (s + σ) • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
            rw [add_smul]
            abel
          rw [harg]
        have hf2 : (fun s : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l
              (fun y : Fin d → ℝ => (fderivWithin ℝ Φ (Statlib.Imported.IntermediateMixed.unitCube d) y) (Pi.single k (1 : ℝ)))
              ((z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
            = (fun s : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l
              (fun y : Fin d → ℝ => (fderivWithin ℝ Φ (Statlib.Imported.IntermediateMixed.unitCube d) y) (Pi.single k (1 : ℝ)))
              (z + (s + σ) • (Pi.single k (1 : ℝ) : Fin d → ℝ))) := by
          funext s
          have harg : (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))
              + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)
              = z + (s + σ) • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
            rw [add_smul]
            abel
          rw [harg]
        refine ⟨?_, ?_⟩
        · exact hshift (fun τ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l Φ (z + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
            _ σ (hf1 ▸ hbr.1)
        · exact hshift (fun τ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l
              (fun y : Fin d → ℝ => (fderivWithin ℝ Φ (Statlib.Imported.IntermediateMixed.unitCube d) y) (Pi.single k (1 : ℝ)))
              (z + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ))) _ σ (hf2 ▸ hbr.2)
      have hstage : ∀ (l : List (Fin d)) (k : Fin d) (Φ : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) (C : ℝ),
          ContDiffOn ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ (Statlib.Imported.IntermediateMixed.unitCube d) →
          l.Nodup →
          k ∉ l →
          (∀ (σ : ℝ) (v : Fin d → ℝ),
              (∀ j ∈ l, |v j| ≤ |h j| / 2) →
              (∀ j : Fin d, j ∉ l → v j = 0) →
              z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ) + v ∈ Statlib.Imported.IntermediateMixed.unitCube d) →
          (∀ σ ∈ Set.Ioo (-(|h k| / 2)) (|h k| / 2),
              0 < (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k ∧
              (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k < 1) →
          (∀ σ ∈ Set.Ioo (-(|h k| / 2)) (|h k| / 2),
              |Statlib.Imported.IntermediateMixed.iterHolderDelta h l
                (fun y : Fin d → ℝ =>
                  (iteratedFDerivWithin ℝ 2 Φ (Statlib.Imported.IntermediateMixed.unitCube d) y) (fun _ : Fin 2 => Pi.single k (1 : ℝ)))
                (z + σ • (Pi.single k (1 : ℝ) : Fin d → ℝ))| ≤ C) →
          ContinuousOn
            (fun τ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l Φ (z + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
            (Set.Icc (-(|h k| / 2)) (|h k| / 2)) →
          |Statlib.Imported.IntermediateMixed.holderDelta h k (Statlib.Imported.IntermediateMixed.iterHolderDelta h l Φ) z| ≤ ((h k) ^ 2 / 8) * C := by
        intro l k Φ z C hΦ hl hk hst hint hbnd hcont
        refine hdelta_of_phi (Statlib.Imported.IntermediateMixed.iterHolderDelta h l Φ) k z C
          (fun τ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l Φ (z + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
          (fun τ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l
            (fun y : Fin d → ℝ => (fderivWithin ℝ Φ (Statlib.Imported.IntermediateMixed.unitCube d) y) (Pi.single k (1 : ℝ)))
            (z + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
          (fun τ : ℝ => Statlib.Imported.IntermediateMixed.iterHolderDelta h l
            (fun y : Fin d → ℝ =>
              (iteratedFDerivWithin ℝ 2 Φ (Statlib.Imported.IntermediateMixed.unitCube d) y) (fun _ : Fin 2 => Pi.single k (1 : ℝ)))
            (z + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
          ?_ ?_ ?_ ?_ hcont
        · intro σ
          rfl
        · intro σ hσ
          exact (hderivStage l k Φ z hΦ hl hk hst σ (hint σ hσ).1 (hint σ hσ).2).1
        · intro σ hσ
          exact (hderivStage l k Φ z hΦ hl hk hst σ (hint σ hσ).1 (hint σ hσ).2).2
        · intro σ hσ
          exact hbnd σ hσ

      have hsingle : ∀ (a j : Fin d) (c : ℝ),
          (c • (Pi.single a (1 : ℝ) : Fin d → ℝ)) j = if j = a then c else 0 := by
        intro a j c
        show c * (Pi.single a (1 : ℝ) : Fin d → ℝ) j = if j = a then c else 0
        have h2 : (Pi.single a (1 : ℝ) : Fin d → ℝ) j = if j = a then (1 : ℝ) else 0 := by
          show Function.update (0 : Fin d → ℝ) a (1 : ℝ) j = if j = a then (1 : ℝ) else 0
          rw [Function.update_apply]
          by_cases h : j = a
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h]
            simp
        rw [h2]
        by_cases hj : j = a
        · rw [if_pos hj, if_pos hj]
          ring
        · rw [if_neg hj, if_neg hj]
          ring
      have hne : ∀ k : Fin d, k ∈ S → h k ≠ 0 := by
        intro k hk hk0
        exact hz ⟨k, hk, hk0⟩
      have hΔ0fun : ∀ j : Fin d, Statlib.Imported.IntermediateMixed.holderDelta h j (fun _ : Fin d → ℝ => (0 : ℝ)) = 0 := by
        intro j
        funext y
        simp [Statlib.Imported.IntermediateMixed.holderDelta]
      have hΔzero : ∀ (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ), (∀ y, g y = 0) →
          Statlib.Imported.IntermediateMixed.iterHolderDelta h l g = 0 := by
        intro l
        induction l with
        | nil =>
          intro g hg
          funext y
          exact hg y
        | cons a l ih =>
          intro g hg
          show Statlib.Imported.IntermediateMixed.holderDelta h a (Statlib.Imported.IntermediateMixed.iterHolderDelta h l g) = 0
          rw [ih g hg]
          exact hΔ0fun a
      have hkill : ∀ (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ), (∃ j ∈ l, h j = 0) →
          Statlib.Imported.IntermediateMixed.iterHolderDelta h l g = 0 := by
        intro l
        induction l with
        | nil =>
          intro g hmem
          obtain ⟨j, hj, _⟩ := hmem
          simp at hj
        | cons a l ih =>
          intro g hmem
          show Statlib.Imported.IntermediateMixed.holderDelta h a (Statlib.Imported.IntermediateMixed.iterHolderDelta h l g) = 0
          obtain ⟨j, hj, hj0⟩ := hmem
          rcases List.mem_cons.1 hj with rfl | hjl
          · have hpt : ∀ y : Fin d → ℝ, Statlib.Imported.IntermediateMixed.holderDelta h j (Statlib.Imported.IntermediateMixed.iterHolderDelta h l g) y = 0 := by
              intro y
              simp only [Statlib.Imported.IntermediateMixed.holderDelta, hj0, zero_div, zero_smul, sub_zero, add_zero]
              ring
            funext y
            rw [hpt y]
            show (0 : ℝ) = 0
            rfl
          · rw [ih g ⟨j, hjl, hj0⟩]
            exact hΔ0fun a
      have hkey : |Statlib.Imported.IntermediateMixed.iterHolderDelta h S.toList (Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList f) x| ≤
          (∏ k ∈ S, ((h k) ^ 2 / 8)) * M := by
        by_cases hzJ : ∃ j ∈ J, h j = 0
        · obtain ⟨j, hjJ, hj0⟩ := hzJ
          have hJ0 : Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList f = 0 :=
            hkill J.toList f ⟨j, Finset.mem_toList.2 hjJ, hj0⟩
          have hL : Statlib.Imported.IntermediateMixed.iterHolderDelta h S.toList (Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList f) x = 0 := by
            have h3 : ∀ y : Fin d → ℝ, Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList f y = 0 := by
              intro y
              have h4 := congrFun hJ0 y
              simpa using h4
            rw [hΔzero S.toList (Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList f) h3]
            simp
          rw [hL, abs_zero]
          have h1 : (0 : ℝ) ≤ ∏ k ∈ S, ((h k) ^ 2 / 8) :=
            Finset.prod_nonneg (fun k _ => by positivity)
          have h2 : (0 : ℝ) ≤ (∏ k ∈ S, ((h k) ^ 2 / 8)) * M := mul_nonneg h1 hM
          linarith
        · refine statopia_math_node_629219306_35d63943 d hd h S J hSJ x f M ?_ ?_ hboxJ ?_
          · intro k hk
            rcases Finset.mem_union.1 hk with hkS | hkJ
            · exact hne k hkS
            · intro hk0
              exact hzJ ⟨k, hkJ, hk0⟩
          · exact hf.of_le (by exact_mod_cast hN)
          · intro y hy hyout
            have h1 : x + (y - x) = y := by abel
            rw [← h1]
            refine hMspec (y - x) ?_ ?_
            · intro k hk
              have h2 : (y - x) k = y k - x k := by simp
              rw [h2]
              exact hy k hk
            · intro k hk
              have h2 : (y - x) k = y k - x k := by simp
              rw [h2, hyout k hk, sub_self]
      rw [← hprod]
      exact hkey
  /- @proof-region region.target-node.session.46dcfd7f1324d51b end -/

end Statlib.Imported
end

