import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_17601390_fc1ad531_8aedc280
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_223618666_151d41a5_b8f943a8
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2905769055_ea093fda_1a5305b6
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3804847231_0b518c81_1fba11a0
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4105825865_994503f7_73ea95b6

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
theorem statopia_math_node_1522233673_4e9219de : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ) (i0 : Fin d) (hi0 : (i0 : ℕ) = 0)
    (ein : Fin (2 ^ d + 3 * d - 2) ≃
      (({k : Fin d // k ≠ i0} → Fin 2) × Fin 2) ⊕
        (({k : Fin d // k ≠ i0} × Fin 2) ⊕ Fin d)),
    ∃ (Θ : SSNN)
      (hdepth : Θ.depth = 2 * (∑ k : {k : Fin d // k ≠ i0}, levK ℓ k.val))
      (hin : Θ.dim 0 = 2 ^ d + 3 * d - 2)
      (hout : Θ.dim (Θ.depth + 1) = 2 ^ d + 3 * d - 2),
      (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
      (∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ (u : Fin (2 ^ d + 3 * d - 2) → ℝ),
        (∀ k : Fin d, u (ein.symm (Sum.inr (Sum.inr k))) = x k) →
        (∀ (xi : {k : Fin d // k ≠ i0} → Fin 2) (sig : Fin 2),
          0 ≤ u (ein.symm (Sum.inl (xi, sig)))) →
        ((∀ k : Fin d,
            Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast hin j))
              (Fin.cast hout.symm (ein.symm (Sum.inr (Sum.inr k)))) = x k) ∧
          (∀ (xi : {k : Fin d // k ≠ i0} → Fin 2) (sig : Fin 2),
            Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast hin j))
              (Fin.cast hout.symm (ein.symm (Sum.inl (xi, sig)))) =
                u (ein.symm (Sum.inl (xi, sig)))) ∧
          (∀ (k : {k : Fin d // k ≠ i0}) (gam : Fin 2),
            Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast hin j))
              (Fin.cast hout.symm (ein.symm (Sum.inr (Sum.inl (k, gam))))) =
                Real.rpow (mesh ℓ k.val) (1 / 2) *
                  (∑ b : Fin (levK ℓ k.val),
                    if (b : ℕ) % 2 = (gam : ℕ) then tent ℓ k.val b (x k.val) else 0)))) := by
  /- @proof-region region.target-node.session.090e843228dc5813 begin -/
  intro d hd ℓ i0 hi0 ein
  classical
  let Yf : {k : Fin d // k ≠ i0} → Fin 2 → ℕ → ℝ → ℝ :=
    fun k γ => Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 0)
      (fun n ih x =>
        if hn : n < levK ℓ k.val then
          (if n % 2 = (γ : ℕ) then
            max (ih x) (Real.rpow (mesh ℓ k.val) (1 / 2) *
              (mesh ℓ k.val / 2
                - max (x - nodeCoord ℓ k.val ⟨n, hn⟩ DiffSign.zero) 0
                - max (nodeCoord ℓ k.val ⟨n, hn⟩ DiffSign.zero - x) 0))
          else ih x)
        else ih x)
  have hY0 : ∀ (k : {k : Fin d // k ≠ i0}) (γ : Fin 2) (x : ℝ), Yf k γ 0 x = 0 := by
    intro k γ x
    rfl
  have hYstep : ∀ (k : {k : Fin d // k ≠ i0}) (n : Fin (levK ℓ k.val)) (γ : Fin 2) (x : ℝ),
      Yf k γ ((n : ℕ) + 1) x =
        if (n : ℕ) % 2 = (γ : ℕ) then
          max (Yf k γ (n : ℕ) x)
            (Real.rpow (mesh ℓ k.val) (1 / 2) *
              (mesh ℓ k.val / 2
                - max (x - nodeCoord ℓ k.val n DiffSign.zero) 0
                - max (nodeCoord ℓ k.val n DiffSign.zero - x) 0))
        else Yf k γ (n : ℕ) x := by
    intro k n γ x
    dsimp only [Yf]
    rw [dif_pos n.isLt]
  have hval : ∀ (k : {k : Fin d // k ≠ i0}) (γ : Fin 2) (x : ℝ),
      Yf k γ (levK ℓ k.val) x =
        Real.rpow (mesh ℓ k.val) (1 / 2) *
          (∑ b : Fin (levK ℓ k.val),
            if (b : ℕ) % 2 = (γ : ℕ) then tent ℓ k.val b x else 0) := by
    intro k γ x
    have hpos : 0 < levK ℓ k.val := by unfold levK; positivity
    have hlast : levK ℓ k.val - 1 < levK ℓ k.val := by omega
    have key := (statopia_math_node_223618666_151d41a5 d hd ℓ k.val (Yf k)
      (fun γ x => hY0 k γ x) (fun n γ x => hYstep k n γ x)).1
      (⟨levK ℓ k.val - 1, hlast⟩ : Fin (levK ℓ k.val)) γ x
    simp only [Fin.val_mk, Nat.sub_add_cancel (show 1 ≤ levK ℓ k.val by omega)] at key
    rw [key]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro b _
    have hbnd : (b : ℕ) ≤ levK ℓ k.val - 1 := by have := b.isLt; omega
    simp only [hbnd, true_and]
  have hblk : ∀ k : {k : Fin d // k ≠ i0},
      ∃ (Θb : SSNN) (_ : Θb.depth = 2 * levK ℓ k.val) (_ : Θb.dim 0 = 2)
        (hout : Θb.dim (Θb.depth + 1) = 2),
        (∀ j, j ≤ Θb.depth + 1 → Θb.dim j ≤ 5) ∧
        (∀ (xv : ℝ), xv ∈ Set.Icc (0 : ℝ) 1 → ∀ i : Fin 2,
          Θb.eval (fun j : Fin (Θb.dim 0) => if (j : ℕ) = 0 then Yf k 0 0 xv else xv)
            (Fin.cast hout.symm i) = Yf k i (levK ℓ k.val) xv) := by
    intro k
    exact statopia_math_node_2905769055_ea093fda d hd ℓ k.val (Yf k)
      (fun γ x => hY0 k γ x) (fun n γ x => hYstep k n γ x)
  choose Θb hdΘb hinb houtb hrest using hblk
  let a : {k : Fin d // k ≠ i0} → Fin 2 → Fin (2 ^ d + 3 * d - 2) :=
    fun k γ => ein.symm (Sum.inr (Sum.inl (k, γ)))
  let cd : {k : Fin d // k ≠ i0} → Fin (2 ^ d + 3 * d - 2) :=
    fun k => ein.symm (Sum.inr (Sum.inr k.val))
  have hpowd : 2 ≤ 2 ^ d := by
    cases d with
    | zero => omega
    | succ n =>
      rw [pow_succ]
      have h : 0 < 2 ^ n := by positivity
      omega
  have hN : 2 ≤ 2 ^ d + 3 * d - 2 := by omega
  obtain ⟨Θ, hin, hout, hdepth, hwidth, hvalc⟩ :=
    statopia_math_node_3804847231_0b518c81 (2 ^ d + 3 * d - 2) hN
      {k : Fin d // k ≠ i0} a cd Θb
      (fun k => by
        rw [hdΘb k]
        have hpos : 0 < levK ℓ k.val := by unfold levK; positivity
        omega)
      hinb houtb
      (fun k j hj => (hrest k).1 j hj)
      (fun i h => absurd (ein.symm.injective h) (by simp))
      (fun i j γ h => absurd (ein.symm.injective h) (by simp))
      (fun i j hij γ γ' h => by
        have h1 := ein.symm.injective h
        injection h1 with h2
        injection h2 with h3
        injection h3 with h4 _
        exact hij h4)
  refine ⟨Θ, ?_, hin, hout, ?_, ?_⟩
  · rw [hdepth]
    have h2 : ∀ i : {k : Fin d // k ≠ i0}, (Θb i).depth = 2 * levK ℓ i.val := hdΘb
    simp only [h2]
    rw [← Finset.mul_sum]
  · intro j hj
    have h1 : Θ.dim j ≤ 2 ^ d + 3 * d - 2 + 3 := hwidth j hj
    omega
  · intro x hx u hxu hxinn
    have hznn : ∀ q : Fin (2 ^ d + 3 * d - 2),
        (∀ (k : {k : Fin d // k ≠ i0}) (γ : Fin 2), q ≠ a k γ) → 0 ≤ u q := by
      intro q hq
      obtain ⟨c, hc⟩ : ∃ c, ein.symm c = q := ⟨ein q, ein.symm_apply_apply q⟩
      subst hc
      rcases c with p | p
      · exact hxinn p.1 p.2
      · rcases p with ⟨k, γ⟩ | k
        · exact absurd rfl (hq k γ)
        · rw [hxu k]
          exact (hx k).1
    have hblkval : ∀ (k : {k : Fin d // k ≠ i0}) (γ : Fin 2),
        (Θb k).eval (fun j : Fin ((Θb k).dim 0) => if (j : ℕ) = 0 then 0 else u (cd k))
          (Fin.cast (houtb k).symm γ) = Yf k γ (levK ℓ k.val) (x k.val) := by
      intro k γ
      have hin_eq : (fun j : Fin ((Θb k).dim 0) =>
            if (j : ℕ) = 0 then Yf k 0 0 (x k.val) else x k.val)
          = fun j : Fin ((Θb k).dim 0) => if (j : ℕ) = 0 then (0 : ℝ) else u (cd k) := by
        funext j
        rw [hY0 k 0 (x k.val), hxu k.val]
      rw [← hin_eq]
      exact (hrest k).2 (x k.val) (hx k.val) γ
    have hbn : ∀ (k : {k : Fin d // k ≠ i0}) (γ : Fin 2),
        0 ≤ (Θb k).eval (fun j : Fin ((Θb k).dim 0) => if (j : ℕ) = 0 then 0 else u (cd k))
          (Fin.cast (houtb k).symm γ) := by
      intro k γ
      rw [hblkval k γ]
      have hlast : levK ℓ k.val - 1 < levK ℓ k.val := by
        have hpos : 0 < levK ℓ k.val := by unfold levK; positivity
        omega
      have hkey := ((statopia_math_node_223618666_151d41a5 d hd ℓ k.val (Yf k)
        (fun γ x => hY0 k γ x) (fun n γ x => hYstep k n γ x)).2.1
        (⟨levK ℓ k.val - 1, hlast⟩ : Fin (levK ℓ k.val)) γ (x k.val)).1
      simpa only [Fin.val_mk, Nat.sub_add_cancel (show 1 ≤ levK ℓ k.val by omega)] using hkey
    have hmain := hvalc u hznn hbn
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have hq : ∀ (i : {k : Fin d // k ≠ i0}) (γ : Fin 2),
          ein.symm (Sum.inr (Sum.inr k)) ≠ a i γ := by
        intro i γ h
        exact absurd (ein.symm.injective h) (by simp)
      rw [hmain.1 _ hq, hxu k]
    · intro xi sig
      have hq : ∀ (i : {k : Fin d // k ≠ i0}) (γ : Fin 2),
          ein.symm (Sum.inl (xi, sig)) ≠ a i γ := by
        intro i γ h
        exact absurd (ein.symm.injective h) (by simp)
      rw [hmain.1 _ hq]
    · intro k gam
      rw [hmain.2 k gam, hblkval k gam, hval k gam (x k.val)]
  /- @proof-region region.target-node.session.090e843228dc5813 end -/

end
end Statlib.Imported

