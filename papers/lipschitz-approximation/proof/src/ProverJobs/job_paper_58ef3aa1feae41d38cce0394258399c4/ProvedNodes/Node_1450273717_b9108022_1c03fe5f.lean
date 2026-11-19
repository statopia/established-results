import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1371033756_c9dc6cca_b3e6ab0f
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1654039515_890a311e_b97d8c4b
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_17601390_fc1ad531_8aedc280
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2227831066_4665857d_15cfdf6e
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2294048655_a752c6ce_abc009c3
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4042412331_12f7e441_b72eaba4
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_408083038_222cbc2d_da258cec
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_686620753_29e3d6fb_4b096d7a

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
set_option maxRecDepth 10000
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
theorem statopia_math_node_1450273717_b9108022 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let Nblk : ℕ := ∏ k : TI, levK ℓ k.1
    let pre : TI → ℕ := fun k =>
      ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % levK ℓ k.1, Nat.mod_lt _ (by simp only [levK]; positivity)⟩
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let cell : Fin Kp → TB → (k : Fin d) → Fin (levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x =>
      ∑ k : TI, (A / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      ∑ k : TI, (|cs ab b| / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      (2 * |cs ab b| / mesh ℓ i0) *
        max 0 (mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * mesh ℓ i0|)
    let St := (Fin d → ℝ) → Eta → ℝ
    let reset : St → TB → St := fun P ab x eta =>
      if eta = chi ab then min (P x eta) (Rfun ab x) else P x eta
    let insP : St → TB → Fin Kp → St := fun P ab b x eta =>
      if eta = chi ab then
        (if 0 ≤ cs ab b then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
      else P x eta
    let insN : St → TB → Fin Kp → St := fun N ab b x eta =>
      if eta = chi ab then
        (if cs ab b < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta)
      else N x eta
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let blockStep : St × St → ℕ → St × St := fun st i =>
      ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)),
       (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
    let Pterm : St := ((List.range Nblk).foldl blockStep init).1
    let Nterm : St := ((List.range Nblk).foldl blockStep init).2
    ∃ (Θ : SSNN) (hin : Θ.dim 0 = d)
      (hout : Θ.dim (Θ.depth + 1) = 2 ^ d + 3 * d - 2)
      (e : Fin (2 ^ d + 3 * d - 2) ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)),
      Θ.depth = 2 * (∏ k : Fin d, levK ℓ k) +
          4 * ((∏ k : TI, levK ℓ k.1) - (∏ k : TI, min 2 (levK ℓ k.1))) ∧
      (∀ j : ℕ, j ≤ Θ.depth + 1 → Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
      (∀ x : Fin d → ℝ, x ∈ unitCube d → ∀ (xi : Eta) (sigma : Fin 2),
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inl (xi, sigma)))) =
          (if (sigma : ℕ) = 0 then Pterm x xi else Nterm x xi)) ∧
      (∀ x : Fin d → ℝ, x ∈ unitCube d → ∀ k : Fin d,
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
      (∀ x : Fin d → ℝ, x ∈ unitCube d → ∀ (k : TI) (gam : Fin 2),
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (k, gam))))) = 0) ∧
      splitNormProduct Θ ≤
        (∏ a : ((k : Fin d) → Fin (levK ℓ k)),
            Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
              ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2)) *
          (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2) ^ (∏ k ∈ coordTail d, levK ℓ k) := by
  /- @proof-region region.target-node.session.8984668b99ae2d81 begin -/
  intro d hd ℓ c A hA hc
  have hcomp := statopia_math_node_4042412331_12f7e441
  have hemp := statopia_math_node_2227831066_4665857d
  have hblk0 := statopia_math_node_17601390_fc1ad531
  have hblk := statopia_math_node_686620753_29e3d6fb
  have hval := statopia_math_node_408083038_222cbc2d
  have hcomb := statopia_math_node_2294048655_a752c6ce
  have hfuse := statopia_math_node_1654039515_890a311e
  have hlev1 : ∀ k : Fin d, 1 ≤ levK ℓ k := fun k => by
    have h : 0 < levK ℓ k := by
      simp only [levK]
      exact pow_pos (by norm_num) _
    omega
  have hlevpos : ∀ k : Fin d, 0 < levK ℓ k :=
    fun k => lt_of_lt_of_le Nat.zero_lt_one (hlev1 k)
  have hmeshpos : ∀ k : Fin d, 0 < mesh ℓ k := fun k => by
    have h : (0 : ℝ) < (levK ℓ k : ℝ) := by
      have hk : (0 : ℕ) < levK ℓ k := hlevpos k
      exact_mod_cast hk
    simp only [mesh]
    exact inv_pos.mpr h
  have hmeshne : ∀ k : Fin d, mesh ℓ k ≠ 0 := fun k => ne_of_gt (hmeshpos k)
  let i0 : Fin d := ⟨0, by omega⟩
  let TI := {k : Fin d // k ≠ i0}
  let Eta := (k : TI) → Fin 2
  have hTIcard : Fintype.card TI = d - 1 := by
    have h := Fintype.card_subtype_compl (α := Fin d) (p := fun k : Fin d => k = i0)
    rw [Fintype.card_fin] at h
    have hsingle : Fintype.card {k : Fin d // k = i0} = 1 := by
      rw [← Finset.card_univ]
      rw [show (Finset.univ : Finset {k : Fin d // k = i0}) = {⟨i0, rfl⟩} from
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_univ _, fun b _ => Subtype.ext b.2⟩]
      exact Finset.card_singleton _
    show Fintype.card {k : Fin d // ¬ (k = i0)} = d - 1
    omega
  have hEtacard : Fintype.card Eta = 2 ^ (d - 1) := by
    have h : Fintype.card Eta = ∏ _k : TI, 2 := by
      simp only [Eta, Fintype.card_pi, Fintype.card_fin]
    rw [h]
    simp [hTIcard]
  have hpow : 2 ^ (d - 1) * 2 = 2 ^ d := by
    have hd1 : d - 1 + 1 = d := by omega
    calc 2 ^ (d - 1) * 2 = 2 ^ (d - 1 + 1) := by rw [pow_succ]
      _ = 2 ^ d := by rw [hd1]
  have hcardeq : Fintype.card (Fin (2 ^ d + 3 * d - 2)) =
      Fintype.card ((Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)) := by
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, hEtacard, hTIcard, hpow]
    omega
  have he : Fin (2 ^ d + 3 * d - 2) ≃ ((Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)) :=
    Fintype.equivOfCardEq hcardeq
  let Kp : ℕ := levK ℓ i0
  let Nblk : ℕ := ∏ k : TI, levK ℓ k.1
  have hWd : d ≤ 2 ^ d + 3 * d - 2 := by
    have h2 : 0 < 2 ^ d := pow_pos (by norm_num) d
    omega
  have hKppos : 0 < Kp := hlevpos i0
  have hNblkpos : 0 < Nblk := Finset.prod_pos (fun k _ => hlevpos k.1)
  have hpblkle : (∏ k : TI, min 2 (levK ℓ k.1)) ≤ Nblk :=
    Finset.prod_le_prod (fun k _ => Nat.zero_le _) (fun k _ => min_le_right _ _)
  have hcoordmem : ∀ k : Fin d, k ∈ coordTail d ↔ k ≠ i0 := by
    intro k
    simp only [coordTail, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h hk
      have h0 : (k : ℕ) = 0 := by rw [hk]
      omega
    · intro hk
      apply Nat.pos_of_ne_zero
      intro h'
      exact hk (Fin.ext (by rw [h']))
  have hNblkTail : (∏ k ∈ coordTail d, levK ℓ k) = Nblk := by
    show (∏ k ∈ coordTail d, levK ℓ k) = ∏ k : TI, levK ℓ k.1
    refine Finset.prod_bij
      (fun (k : Fin d) (hk : k ∈ coordTail d) => (⟨k, (hcoordmem k).1 hk⟩ : TI))
      (fun k hk => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab
      exact congrArg Subtype.val hab
    · intro b _
      exact ⟨b.1, (hcoordmem b.1).2 b.2, Subtype.ext rfl⟩
    · intro k hk
      rfl
  have hcoordTailSum : ∀ F : Fin d → ℝ, (∑ k ∈ coordTail d, F k) = ∑ k : TI, F k.1 := by
    intro F
    refine Finset.sum_bij
      (fun (k : Fin d) (hk : k ∈ coordTail d) => (⟨k, (hcoordmem k).1 hk⟩ : TI))
      (fun k hk => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab
      exact congrArg Subtype.val hab
    · intro b _
      exact ⟨b.1, (hcoordmem b.1).2 b.2, Subtype.ext rfl⟩
    · intro k hk
      rfl
  have hEraseProd : (∏ k ∈ (Finset.univ.erase i0 : Finset (Fin d)), levK ℓ k) =
      ∏ k : TI, levK ℓ k.1 := by
    refine Finset.prod_bij
      (fun (k : Fin d) (hk : k ∈ Finset.univ.erase i0) =>
        (⟨k, (Finset.mem_erase.mp hk).1⟩ : TI))
      (fun k hk => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab
      exact congrArg Subtype.val hab
    · intro b _
      exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
    · intro k hk
      rfl
  have hmulprod : levK ℓ i0 * (∏ k ∈ (Finset.univ.erase i0 : Finset (Fin d)), levK ℓ k)
      = ∏ k : Fin d, levK ℓ k := by
    rw [← Finset.prod_insert (show i0 ∉ Finset.univ.erase i0 by simp),
      Finset.insert_erase (Finset.mem_univ i0)]
  have hprod : (∏ k : Fin d, levK ℓ k) = Kp * Nblk := by
    rw [← hmulprod, hEraseProd]
  let TB := (k : TI) → Fin (levK ℓ k.1)
  let cell : Fin Kp → TB → (k : Fin d) → Fin (levK ℓ k) := fun b ab k =>
    if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
  have hcell_inj : Function.Injective (fun p : TB × Fin Kp => cell p.2 p.1) := by
    intro p q hpq
    have hv : ∀ k : Fin d, cell p.2 p.1 k = cell q.2 q.1 k := fun k => congrFun hpq k
    have hb : p.2 = q.2 := by
      have h := hv i0
      simpa only [cell, dif_pos rfl] using h
    have hab : p.1 = q.1 := by
      funext k
      have h := hv k.1
      simpa only [cell, dif_neg k.2] using h
    exact Prod.ext hab hb
  have hcell_surj : Function.Surjective (fun p : TB × Fin Kp => cell p.2 p.1) := by
    intro a
    refine ⟨((fun k : TI => a k.1), a i0), ?_⟩
    funext k
    by_cases hk : k = i0
    · rw [hk]
      simp only [cell, dif_pos rfl]
    · simp only [cell, dif_neg hk]
  have hcellprod : ∀ F : ((k : Fin d) → Fin (levK ℓ k)) → ℝ,
      (∏ a, F a) = ∏ p : TB × Fin Kp, F (cell p.2 p.1) := by
    intro F
    refine Finset.prod_bij
      (fun (a : (k : Fin d) → Fin (levK ℓ k)) _ => ((fun k : TI => a k.1), a i0))
      (fun a _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab
      have h1 : (fun k : TI => a k.1) = (fun k : TI => b k.1) := congrArg Prod.fst hab
      have h2 : a i0 = b i0 := congrArg Prod.snd hab
      funext k
      by_cases hk : k = i0
      · rw [hk]; exact h2
      · exact congrFun h1 ⟨k, hk⟩
    · intro p _
      refine ⟨cell p.2 p.1, Finset.mem_univ _, ?_⟩
      refine Prod.ext ?_ ?_
      · funext k
        simp only [cell, dif_neg k.2]
        congr 1
      · simp only [cell, dif_pos rfl]
    · intro a _
      have hcell : cell (a i0) (fun k : TI => a k.1) = a := by
        funext k
        by_cases hk : k = i0
        · rw [hk]
          simp only [cell, dif_pos rfl]
        · simp only [cell, dif_neg hk]
      rw [hcell]
  let pre : TI → ℕ := fun k =>
    ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), levK ℓ k'.1
  let dec : ℕ → TB := fun i k =>
    ⟨(i / pre k) % levK ℓ k.1, Nat.mod_lt _ (by simp only [levK]; positivity)⟩
  have hprepos : ∀ k : TI, 0 < pre k := (hcomb d hd ℓ).1
  have hTBcard : Fintype.card TB = Nblk := by
    have h : Fintype.card TB = ∏ k : TI, levK ℓ k.1 := by
      simp only [TB, Fintype.card_pi, Fintype.card_fin]
    rw [h]
  have hdecinj : Function.Injective (fun i : Fin Nblk => dec (i : ℕ)) :=
    (hcomb d hd ℓ).2.2.1
  have hdecbij : Function.Bijective (fun i : Fin Nblk => dec (i : ℕ)) := by
    refine ⟨hdecinj, ?_⟩
    have heq : Fintype.card (Fin Nblk) = Fintype.card TB := by
      rw [Fintype.card_fin, hTBcard]
    exact (Finite.injective_iff_surjective_of_equiv (α := Fin Nblk) (β := TB)
      (Fintype.equivOfCardEq heq)).mp hdecinj
  have hdecreindex : ∀ G : TB → ℝ, (∏ i : Fin Nblk, G (dec (i : ℕ))) = ∏ ab : TB, G ab := by
    intro G
    refine Finset.prod_bij (fun (i : Fin Nblk) (_ : i ∈ Finset.univ) => dec (i : ℕ))
      (fun i _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab
      exact hdecbij.1 hab
    · intro ab _
      obtain ⟨a, ha⟩ := hdecbij.2 ab
      exact ⟨a, Finset.mem_univ _, ha⟩
    · intro i _
      rfl
  let S : ℕ := 2 ^ d + 3 * d - 2
  have hWd' : d ≤ S := hWd
  have hScard : Fintype.card (Fin S) = Fintype.card (Fin d ⊕ Fin (S - d)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let eemb : Fin S ≃ Fin d ⊕ Fin (S - d) := Fintype.equivOfCardEq hScard
  obtain ⟨Θemb, hdemb, h0emb, h1emb, houtemb, hnormemb, hvalemb⟩ := (hemp d S hWd' eemb).1
  have hembW : ∀ j : ℕ, j ≤ Θemb.depth + 1 → Θemb.dim j ≤ S := by
    intro j hj
    have hj1 : j ≤ 1 := by omega
    interval_cases j
    · rw [h0emb]; exact hWd'
    · rw [h1emb]
  have hnormRHS :
      (∏ a : ((k : Fin d) → Fin (levK ℓ k)),
          Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
            ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2)) =
        ∏ p : TB × Fin Kp,
          Real.sqrt (1 + 4 * (c (cell p.2 p.1)) ^ 2 / (mesh ℓ i0) ^ 2 +
            ∑ k ∈ coordTail d, (c (cell p.2 p.1)) ^ 2 / (mesh ℓ k) ^ 2) :=
    hcellprod (fun a => Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
      ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2))
  have hsum_nonneg : (0 : ℝ) ≤ ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2 :=
    Finset.sum_nonneg (fun k _ => by positivity)
  have hrho2 : (Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2)) ^ 2 =
      1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2 :=
    Real.sq_sqrt (by linarith)
  let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
  let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
  let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x =>
    ∑ k : TI, (A / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
  let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
    ∑ k : TI, (|cs ab b| / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
  let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
    (2 * |cs ab b| / mesh ℓ i0) *
      max 0 (mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * mesh ℓ i0|)
  let St := (Fin d → ℝ) → Eta → ℝ
  let reset : St → TB → St := fun P ab x eta =>
    if eta = chi ab then min (P x eta) (Rfun ab x) else P x eta
  let insP : St → TB → Fin Kp → St := fun P ab b x eta =>
    if eta = chi ab then
      (if 0 ≤ cs ab b then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
    else P x eta
  let insN : St → TB → Fin Kp → St := fun N ab b x eta =>
    if eta = chi ab then
      (if cs ab b < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta)
    else N x eta
  let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
  let blockStep : St × St → ℕ → St × St := fun st i =>
    ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)),
     (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
  let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St := fun st p =>
    match p.2 with
    | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
    | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b)
  let gop : ℕ → List (ℕ × Option (Fin Kp)) := fun i =>
    (i, none) :: (List.finRange Kp).map (fun b => (i, some b))
  let ops : List (ℕ × Option (Fin Kp)) := (List.range Nblk).flatMap gop
  have hfoldAppend : ∀ (l₁ l₂ : List (ℕ × Option (Fin Kp))) (a : St × St),
      (l₁ ++ l₂).foldl oneStep a = l₂.foldl oneStep (l₁.foldl oneStep a) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ a; rfl
    | cons x xs ih => intro l₂ a; exact ih l₂ (oneStep a x)
  have hfoldMap : ∀ (i : ℕ) (L : List (Fin Kp)) (s : St × St),
      (L.map (fun b => (i, some b))).foldl oneStep s
        = L.foldl (fun s b => oneStep s (i, some b)) s := by
    intro i L
    induction L with
    | nil => intro s; rfl
    | cons b bs ih => intro s; exact ih (oneStep s (i, some b))
  have hfoldPair : ∀ (i : ℕ) (L : List (Fin Kp)) (s : St × St),
      (L.foldl (fun s b => oneStep s (i, some b)) s).1
          = L.foldl (fun P b => insP P (dec i) b) s.1 ∧
        (L.foldl (fun s b => oneStep s (i, some b)) s).2
          = L.foldl (fun N b => insN N (dec i) b) s.2 := by
    intro i L
    induction L with
    | nil => intro s; exact ⟨rfl, rfl⟩
    | cons b bs ih =>
        intro s
        obtain ⟨h1, h2⟩ := ih (oneStep s (i, some b))
        exact ⟨h1, h2⟩
  have hgi : ∀ (i : ℕ) (s : St × St),
      (gop i).foldl oneStep s = blockStep s i := by
    intro i s
    show ((List.finRange Kp).map (fun b => (i, some b))).foldl oneStep (oneStep s (i, none))
        = blockStep s i
    rw [hfoldMap i (List.finRange Kp) (oneStep s (i, none))]
    obtain ⟨h1, h2⟩ := hfoldPair i (List.finRange Kp) (oneStep s (i, none))
    exact Prod.ext h1 h2
  have hflatCons : ∀ (i : ℕ) (L : List ℕ), (i :: L).flatMap gop = gop i ++ L.flatMap gop := by
    intro i L
    rfl
  have hops : ∀ (L : List ℕ) (s : St × St),
      (L.flatMap gop).foldl oneStep s = L.foldl blockStep s := by
    intro L
    induction L with
    | nil => intro s; rfl
    | cons i L ih =>
        intro s
        rw [hflatCons i L, hfoldAppend (gop i) (L.flatMap gop) s, hgi i s]
        exact ih (blockStep s i)
  have hfoldEq : (ops.foldl oneStep init) = (List.range Nblk).foldl blockStep init :=
    hops (List.range Nblk) init
  have hPT_range : ∀ (eta : Eta) (x : Fin d → ℝ), x ∈ unitCube d →
      0 ≤ ((List.range Nblk).foldl blockStep init).1 x eta ∧
        ((List.range Nblk).foldl blockStep init).1 x eta ≤ A ∧
        0 ≤ ((List.range Nblk).foldl blockStep init).2 x eta ∧
        ((List.range Nblk).foldl blockStep init).2 x eta ≤ A := by
    intro eta x hx
    obtain ⟨-, -, hterm, -, -⟩ := hval d hd ℓ c A hA hc
    have h := hterm eta x hx
    simpa only [← hfoldEq] using h
  let eTI : Fin (d - 1) ≃ TI :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact hTIcard.symm)
  have hsumTI : ∀ f : TI → ℝ, (∑ k : Fin (d - 1), f (eTI k)) = ∑ k : TI, f k := by
    intro f
    refine Finset.sum_bij (fun (k : Fin (d - 1)) (_ : k ∈ Finset.univ) => eTI k)
      (fun k _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab
      exact eTI.injective hab
    · intro b _
      exact ⟨eTI.symm b, Finset.mem_univ _, eTI.apply_symm_apply b⟩
    · intro k _
      rfl
  have hprodTI : ∀ f : TI → ℝ, (∏ k : Fin (d - 1), f (eTI k)) = ∏ k : TI, f k := by
    intro f
    refine Finset.prod_bij (fun (k : Fin (d - 1)) (_ : k ∈ Finset.univ) => eTI k)
      (fun k _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab
      exact eTI.injective hab
    · intro b _
      exact ⟨eTI.symm b, Finset.mem_univ _, eTI.apply_symm_apply b⟩
    · intro k _
      rfl
  let alphaT : TB → Fin (d - 1) → ℝ := fun ab k =>
    (ab (eTI k) : ℝ) * mesh ℓ (eTI k).1 - mesh ℓ (eTI k).1
  let betaT : TB → Fin (d - 1) → ℝ := fun ab k =>
    (ab (eTI k) : ℝ) * mesh ℓ (eTI k).1
  have hltT : ∀ (ab : TB) (k : Fin (d - 1)), alphaT ab k < betaT ab k := by
    intro ab k
    have h := hmeshpos (eTI k).1
    simp only [alphaT, betaT]
    linarith
  have hbeta_alpha : ∀ (ab : TB) (k : Fin (d - 1)),
      betaT ab k - alphaT ab k = mesh ℓ (eTI k).1 := by
    intro ab k
    simp only [alphaT, betaT]
    ring
  have hreset_blk : ∀ ab : TB,
      ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = d - 1 + 1)
        (h3 : Θ.dim 3 = d - 1 + 1) (hout : Θ.dim (Θ.depth + 1) = d - 1 + 1),
        (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * (d - 1) + 2) ∧
          (∀ (H : ℝ) (z : Fin (d - 1) → ℝ), 0 ≤ H → H ≤ A →
              (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
            (fun i : Fin (d - 1 + 1) =>
                Θ.eval
                  (fun j : Fin (Θ.dim 0) =>
                    @Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ) H z (Fin.cast h0 j))
                  (Fin.cast hout.symm i)) =
              @Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ)
                (min H (∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) *
                  max (betaT ab k - z k) 0)) z) ∧
          splitNormProduct Θ ≤
            Real.sqrt (1 + ∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) ^ 2) :=
    fun ab => (hblk.2.1) (d - 1) A (alphaT ab) (betaT ab) hA (hltT ab)
  have hreset_norm : ∀ ab : TB,
      Real.sqrt (1 + ∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) ^ 2) =
        Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2) := by
    intro ab
    have h : (∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) ^ 2) =
        ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2 := by
      rw [Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => by
        rw [hbeta_alpha ab k, div_pow])]
      exact hsumTI (fun k : TI => A ^ 2 / (mesh ℓ k.1) ^ 2)
    rw [h]
  have hcle : ∀ (ab : TB) (b : Fin Kp), (0 : ℝ) ≤ 2 * |cs ab b| / mesh ℓ i0 := by
    intro ab b
    apply div_nonneg
    · positivity
    · exact le_of_lt (hmeshpos i0)
  have hMle : ∀ (ab : TB) (b : Fin Kp) (k : Fin (d - 1)),
      (0 : ℝ) ≤ |cs ab b| / mesh ℓ (eTI k).1 := by
    intro ab b k
    apply div_nonneg
    · positivity
    · exact le_of_lt (hmeshpos (eTI k).1)
  have hsumTI_R : ∀ (ab : TB) (x : Fin d → ℝ),
      (∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) * max (betaT ab k - x (eTI k).1) 0)
        = Rfun ab x := by
    intro ab x
    have h1 : (∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) *
          max (betaT ab k - x (eTI k).1) 0) =
        ∑ k : Fin (d - 1), (A / mesh ℓ (eTI k).1) *
          max ((ab (eTI k) : ℝ) * mesh ℓ (eTI k).1 - x (eTI k).1) 0 := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hbeta_alpha ab k]
    have h2 : (∑ k : Fin (d - 1), (A / mesh ℓ (eTI k).1) *
          max ((ab (eTI k) : ℝ) * mesh ℓ (eTI k).1 - x (eTI k).1) 0) =
        ∑ k : TI, (A / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0 :=
      hsumTI (fun k : TI => (A / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0)
    rw [h1, h2]
  have hsumTI_m : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ),
      (∑ k : Fin (d - 1), (|cs ab b| / mesh ℓ (eTI k).1) * max (betaT ab k - x (eTI k).1) 0)
        = mfun ab b x := by
    intro ab b x
    have h1 : (∑ k : Fin (d - 1), (|cs ab b| / mesh ℓ (eTI k).1) *
          max (betaT ab k - x (eTI k).1) 0) =
        ∑ k : Fin (d - 1), (|cs ab b| / mesh ℓ (eTI k).1) *
          max ((ab (eTI k) : ℝ) * mesh ℓ (eTI k).1 - x (eTI k).1) 0 := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [betaT]
    have h2 : (∑ k : Fin (d - 1), (|cs ab b| / mesh ℓ (eTI k).1) *
          max ((ab (eTI k) : ℝ) * mesh ℓ (eTI k).1 - x (eTI k).1) 0) =
        ∑ k : TI, (|cs ab b| / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0 :=
      hsumTI (fun k : TI => (|cs ab b| / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0)
    rw [h1, h2]
  have hqfun_eq : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ),
      (2 * |cs ab b| / mesh ℓ i0) *
          max 0 (mesh ℓ i0 / 2 - |x i0 - nodeCoord ℓ i0 b DiffSign.zero|) = qfun ab b x := by
    intro ab b x
    simp only [qfun, nodeCoord]
  have hins_blk := fun (ab : TB) (b : Fin Kp) =>
    (hblk.2.2) (d - 1) (2 * |cs ab b| / mesh ℓ i0) (nodeCoord ℓ i0 b DiffSign.zero)
      (mesh ℓ i0) (fun k => |cs ab b| / mesh ℓ (eTI k).1) (alphaT ab) (betaT ab)
      (hcle ab b) (hmeshpos i0) (hltT ab) (hMle ab b)
  have hRfun_nonneg : ∀ (ab : TB) (x : Fin d → ℝ), 0 ≤ Rfun ab x := by
    intro ab x
    refine Finset.sum_nonneg (fun k _ => ?_)
    have h1 : (0 : ℝ) ≤ A / mesh ℓ k.1 := div_nonneg hA (le_of_lt (hmeshpos k.1))
    exact mul_nonneg h1 (le_max_right _ _)
  have hmin_zero : ∀ (ab : TB) (x : Fin d → ℝ), min 0 (Rfun ab x) = 0 :=
    fun ab x => min_eq_left (hRfun_nonneg ab x)
  have hmfun_nonneg : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), 0 ≤ mfun ab b x := by
    intro ab b x
    refine Finset.sum_nonneg (fun k _ => ?_)
    have h1 : (0 : ℝ) ≤ |cs ab b| / mesh ℓ k.1 :=
      div_nonneg (abs_nonneg _) (le_of_lt (hmeshpos k.1))
    exact mul_nonneg h1 (le_max_right _ _)
  have hzero_case : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (H : ℝ), 0 ≤ H →
      max H (0 - mfun ab b x) = H := by
    intro ab b x H hH
    exact max_eq_left (by linarith [hmfun_nonneg ab b x])
  have hwidtharith : S + (d + 1) = 2 ^ d + 4 * d - 1 := by
    simp only [S]
    omega
  have hdeptharith :
      2 * (Nblk * Kp) + 4 * (Nblk - (∏ k : TI, min 2 (levK ℓ k.1))) =
        2 * (∏ k : Fin d, levK ℓ k) + 4 * (Nblk - (∏ k : TI, min 2 (levK ℓ k.1))) := by
    rw [Nat.mul_comm Nblk Kp, ← hprod]
  let zof : (Fin d → ℝ) → Fin (d - 1) → ℝ := fun x k => x (eTI k).1
  have hzIcc : ∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ k, zof x k ∈ Set.Icc (0 : ℝ) 1 :=
    fun x hx k => hx (eTI k).1
  have hresetsum : ∀ (ab : TB) (x : Fin d → ℝ),
      (∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) * max (betaT ab k - zof x k) 0)
        = Rfun ab x :=
    fun ab x => hsumTI_R ab x
  have hreset_val : ∀ (ab : TB) (x : Fin d → ℝ) (H : ℝ),
      @Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ)
          (min H (∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) *
            max (betaT ab k - zof x k) 0)) (zof x)
        = @Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ) (min H (Rfun ab x)) (zof x) := by
    intro ab x H
    rw [hresetsum ab x]
  have hins_val : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (H : ℝ),
      max H ((2 * |cs ab b| / mesh ℓ i0) *
          max 0 (mesh ℓ i0 / 2 - |x i0 - nodeCoord ℓ i0 b DiffSign.zero|) -
        ∑ k : Fin (d - 1), (|cs ab b| / mesh ℓ (eTI k).1) * max (betaT ab k - zof x k) 0)
        = max H (qfun ab b x - mfun ab b x) := by
    intro ab b x H
    rw [hqfun_eq ab b x, hsumTI_m ab b x]
  have hreset_other : ∀ (P : St) (ab : TB) (x : Fin d → ℝ) (eta : Eta), eta ≠ chi ab →
      reset P ab x eta = P x eta := by
    intro P ab x eta h
    simp only [reset, if_neg h]
  have hinsP_other : ∀ (P : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (eta : Eta),
      eta ≠ chi ab → insP P ab b x eta = P x eta := by
    intro P ab b x eta h
    simp only [insP, if_neg h]
  have hinsN_other : ∀ (N : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (eta : Eta),
      eta ≠ chi ab → insN N ab b x eta = N x eta := by
    intro N ab b x eta h
    simp only [insN, if_neg h]
  have hinsP_neg : ∀ (P : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (eta : Eta),
      cs ab b < 0 → insP P ab b x eta = P x eta := by
    intro P ab b x eta h
    have h0 : ¬ (0 ≤ cs ab b) := not_le.mpr h
    by_cases hη : eta = chi ab
    · simp only [insP, if_pos hη, if_neg h0]
    · simp only [insP, if_neg hη]
  have hinsN_nonneg : ∀ (N : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (eta : Eta),
      ¬ (cs ab b < 0) → insN N ab b x eta = N x eta := by
    intro N ab b x eta h
    by_cases hη : eta = chi ab
    · simp only [insN, if_pos hη, if_neg h]
    · simp only [insN, if_neg hη]
  have hone_le_sqrt : ∀ t : ℝ, 0 ≤ t → 1 ≤ Real.sqrt (1 + t) := by
    intro t ht
    have h : Real.sqrt 1 ≤ Real.sqrt (1 + t) := Real.sqrt_le_sqrt (by linarith)
    simpa using h
  have hmax_one : ∀ f : ℝ, 1 ≤ f → max 1 f = f := fun f h => max_eq_right h
  have hins_factor : ∀ (ab : TB) (b : Fin Kp),
      Real.sqrt (1 + (2 * |cs ab b| / mesh ℓ i0) ^ 2 +
          ∑ k : Fin (d - 1), (|cs ab b| / mesh ℓ (eTI k).1) ^ 2) =
        Real.sqrt (1 + 4 * (cs ab b) ^ 2 / (mesh ℓ i0) ^ 2 +
          ∑ k : TI, (cs ab b) ^ 2 / (mesh ℓ k.1) ^ 2) := by
    intro ab b
    have hsum : (∑ k : Fin (d - 1), (|cs ab b| / mesh ℓ (eTI k).1) ^ 2) =
        ∑ k : TI, (cs ab b) ^ 2 / (mesh ℓ k.1) ^ 2 := by
      rw [show (∑ k : Fin (d - 1), (|cs ab b| / mesh ℓ (eTI k).1) ^ 2) =
          ∑ k : Fin (d - 1), (cs ab b) ^ 2 / (mesh ℓ (eTI k).1) ^ 2 from
        Finset.sum_congr rfl (fun k _ => by rw [div_pow, sq_abs])]
      exact hsumTI (fun k : TI => (cs ab b) ^ 2 / (mesh ℓ k.1) ^ 2)
    have hsq : (2 * |cs ab b| / mesh ℓ i0) ^ 2 = 4 * (cs ab b) ^ 2 / (mesh ℓ i0) ^ 2 := by
      rw [div_pow, mul_pow, sq_abs]
      norm_num
    rw [hsq, hsum]
  have hvi_factor : ∀ a : (k : Fin d) → Fin (levK ℓ k),
      Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
          ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2) =
        Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
          ∑ k : TI, (c a) ^ 2 / (mesh ℓ k.1) ^ 2) := by
    intro a
    rw [hcoordTailSum (fun k => (c a) ^ 2 / (mesh ℓ k) ^ 2)]
  have hreset_self : ∀ (P : St) (ab : TB) (x : Fin d → ℝ),
      reset P ab x (chi ab) = min (P x (chi ab)) (Rfun ab x) := by
    intro P ab x
    simp only [reset, if_pos rfl]
  have hinsP_self : ∀ (P : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ),
      insP P ab b x (chi ab) =
        (if 0 ≤ cs ab b then max (P x (chi ab)) (qfun ab b x - mfun ab b x)
          else P x (chi ab)) := by
    intro P ab b x
    simp only [insP, if_pos rfl]
  have hinsN_self : ∀ (N : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ),
      insN N ab b x (chi ab) =
        (if cs ab b < 0 then max (N x (chi ab)) (qfun ab b x - mfun ab b x)
          else N x (chi ab)) := by
    intro N ab b x
    simp only [insN, if_pos rfl]
  have hreset_zero_state : ∀ (P : St) (ab : TB) (x : Fin d → ℝ), P x (chi ab) = 0 →
      reset P ab x (chi ab) = 0 := by
    intro P ab x h
    rw [hreset_self P ab x, h, hmin_zero ab x]
  have hreset_step : ∀ ab : TB,
      ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = d - 1 + 1)
        (hout : Θ.dim (Θ.depth + 1) = d - 1 + 1),
        (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ 2 * (d - 1) + 2) ∧
          (∀ (x : Fin d → ℝ) (H : ℝ), x ∈ unitCube d → 0 ≤ H → H ≤ A →
            (fun i : Fin (d - 1 + 1) =>
                Θ.eval
                  (fun j : Fin (Θ.dim 0) =>
                    @Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ) H (zof x)
                      (Fin.cast h0 j))
                  (Fin.cast hout.symm i)) =
              @Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ) (min H (Rfun ab x))
                (zof x)) ∧
          splitNormProduct Θ ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2) := by
    intro ab
    obtain ⟨Θ, hdepth, h0, h3, hout, hwidth, hvalr, hnorm⟩ := hreset_blk ab
    refine ⟨Θ, hdepth, h0, hout, ?_, ?_, ?_⟩
    · intro j hj
      exact hwidth j (by omega)
    · intro x H hx hH0 hHA
      have hz := hzIcc x hx
      have h := hvalr H (zof x) hH0 hHA hz
      rw [h, hreset_val ab x H]
    · rw [hreset_norm ab] at hnorm
      exact hnorm
  have hins_step : ∀ (ab : TB) (b : Fin Kp),
      ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = d - 1 + 2)
        (hout : Θ.dim (Θ.depth + 1) = d - 1 + 2),
        (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ 2 * (d - 1) + 4) ∧
          (∀ (x : Fin d → ℝ) (H : ℝ), x ∈ unitCube d → 0 ≤ H →
            (fun i : Fin (d - 1 + 2) =>
                Θ.eval
                  (fun j : Fin (Θ.dim 0) =>
                    @Fin.cons (d - 1 + 1) (fun _ : Fin ((d - 1 + 1) + 1) => ℝ) H
                      (@Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ) (x i0) (zof x))
                      (Fin.cast h0 j))
                  (Fin.cast hout.symm i)) =
              @Fin.cons (d - 1 + 1) (fun _ : Fin ((d - 1 + 1) + 1) => ℝ)
                (max H (qfun ab b x - mfun ab b x))
                (@Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ) (x i0) (zof x))) ∧
          splitNormProduct Θ ≤ Real.sqrt (1 + 4 * (cs ab b) ^ 2 / (mesh ℓ i0) ^ 2 +
            ∑ k : TI, (cs ab b) ^ 2 / (mesh ℓ k.1) ^ 2) := by
    intro ab b
    obtain ⟨Θ, hdepth, h0, h3, hout, hwidth, hvali, hnorm⟩ := hins_blk ab b
    refine ⟨Θ, hdepth, h0, hout, ?_, ?_, ?_⟩
    · intro j hj
      exact hwidth j (by omega)
    · intro x H hx hH0
      have hz := hzIcc x hx
      have hy : x i0 ∈ Set.Icc (0 : ℝ) 1 := hx i0
      have h := hvali H (x i0) (zof x) hH0 hy hz
      rw [h, hins_val ab b x H]
    · rw [hins_factor ab b] at hnorm
      exact hnorm
  have hdim1 : d - 1 + 1 = d := by omega
  have hdim2 : d - 1 + 2 = d + 1 := by omega
  have hblockW_ins : S + (2 * (d - 1) + 4 - (d - 1 + 2)) = 2 ^ d + 4 * d - 1 := by
    have h1 : 2 * (d - 1) + 4 - (d - 1 + 2) = d + 1 := by omega
    rw [h1, hwidtharith]
  have hblockW_reset : S + (2 * (d - 1) + 2 - (d - 1 + 1)) ≤ 2 ^ d + 4 * d - 1 := by
    have h1 : 2 * (d - 1) + 2 - (d - 1 + 1) = d := by omega
    rw [h1]
    omega
  have hembW' : ∀ j : ℕ, j ≤ Θemb.depth + 1 → Θemb.dim j ≤ 2 ^ d + 4 * d - 1 := by
    intro j hj
    have h := hembW j hj
    simp only [S] at h
    omega
  have hreset_factor_ge : 1 ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2) :=
    hone_le_sqrt _ hsum_nonneg
  have hins_factor_ge : ∀ (ab : TB) (b : Fin Kp),
      1 ≤ Real.sqrt (1 + 4 * (cs ab b) ^ 2 / (mesh ℓ i0) ^ 2 +
        ∑ k : TI, (cs ab b) ^ 2 / (mesh ℓ k.1) ^ 2) := by
    intro ab b
    have h4 : (0 : ℝ) ≤ 4 * (cs ab b) ^ 2 / (mesh ℓ i0) ^ 2 :=
      div_nonneg (by positivity) (by positivity)
    have hsum0 : (0 : ℝ) ≤ ∑ k : TI, (cs ab b) ^ 2 / (mesh ℓ k.1) ^ 2 :=
      Finset.sum_nonneg (fun k _ => div_nonneg (by positivity) (by positivity))
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 4 * (cs ab b) ^ 2 / (mesh ℓ i0) ^ 2 +
        ∑ k : TI, (cs ab b) ^ 2 / (mesh ℓ k.1) ^ 2 by linarith)
    simpa using h
  have hinsP_zero : ∀ (P : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ),
      cs ab b = 0 → 0 ≤ P x (chi ab) → insP P ab b x (chi ab) = P x (chi ab) := by
    intro P ab b x h0 hH
    have hq : qfun ab b x = 0 := by
      simp [qfun, h0]
    rw [hinsP_self P ab b x, if_pos (le_of_eq h0.symm), hq]
    exact hzero_case ab b x (P x (chi ab)) hH
  have hinsN_zero : ∀ (N : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (eta : Eta),
      cs ab b = 0 → insN N ab b x eta = N x eta := by
    intro N ab b x eta h0
    exact hinsN_nonneg N ab b x eta (by rw [h0]; norm_num)
  let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
  have hfirst_iff : ∀ i : Fin Nblk, first i ↔
      ∀ j : ℕ, j < (i : ℕ) → chi (dec j) ≠ chi (dec (i : ℕ)) :=
    (hcomb d hd ℓ).2.2.2.1
  have hcard_nonfirst : Fintype.card {i : Fin Nblk // ¬ first i} =
      Nblk - (∏ k : TI, min 2 (levK ℓ k.1)) := (hcomb d hd ℓ).2.2.2.2.2.1
  have hnonfirstEquiv : Nonempty ({i : Fin Nblk // ¬ first i} ≃
      Fin (Nblk - (∏ k : TI, min 2 (levK ℓ k.1)))) := (hcomb d hd ℓ).2.2.2.2.2.2
  have hdepth_final :
      2 * (Nblk * Kp) + 4 * (Fintype.card {i : Fin Nblk // ¬ first i}) =
        2 * (∏ k : Fin d, levK ℓ k) + 4 * (Nblk - (∏ k : TI, min 2 (levK ℓ k.1))) := by
    rw [hcard_nonfirst]
    exact hdeptharith
  have hpsubadd : Nblk - (∏ k : TI, min 2 (levK ℓ k.1)) +
      (∏ k : TI, min 2 (levK ℓ k.1)) = Nblk := Nat.sub_add_cancel hpblkle
  have hbase_pos : (0 : ℝ) < 1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2 := by linarith
  have hrho_nonneg : 0 ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2) :=
    Real.sqrt_nonneg _
  have hins_factor_nonneg : ∀ (ab : TB) (b : Fin Kp),
      0 ≤ Real.sqrt (1 + 4 * (cs ab b) ^ 2 / (mesh ℓ i0) ^ 2 +
        ∑ k : TI, (cs ab b) ^ 2 / (mesh ℓ k.1) ^ 2) :=
    fun ab b => Real.sqrt_nonneg _
  have hvi_target :
      (∏ a : ((k : Fin d) → Fin (levK ℓ k)),
          Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
            ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2)) *
        (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2) ^ (∏ k ∈ coordTail d, levK ℓ k) =
      (∏ a : ((k : Fin d) → Fin (levK ℓ k)),
          Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
            ∑ k : TI, (c a) ^ 2 / (mesh ℓ k.1) ^ 2)) *
        (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2) ^ Nblk := by
    rw [hNblkTail, hcoordTailSum (fun k => A ^ 2 / (mesh ℓ k) ^ 2)]
    congr 1
    exact Finset.prod_congr rfl (fun a _ => hvi_factor a)
  have hbase_one : (1 : ℝ) ≤ 1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2 := by linarith
  have hpowmono :
      (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2) ^
          (Nblk - (∏ k : TI, min 2 (levK ℓ k.1))) ≤
        (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2) ^ Nblk :=
    pow_le_pow_right₀ hbase_one (Nat.sub_le _ _)
  have hrho2pow : ∀ k : ℕ,
      (Real.sqrt (1 + ∑ k' : TI, A ^ 2 / (mesh ℓ k'.1) ^ 2)) ^ (2 * k) =
        (1 + ∑ k' : TI, A ^ 2 / (mesh ℓ k'.1) ^ 2) ^ k := by
    intro k
    rw [pow_mul, hrho2]
  have hcs_le : ∀ (ab : TB) (b : Fin Kp), |cs ab b| ≤ A :=
    fun ab b => hc (cell b ab)
  let stage : ℕ → St × St := fun m => (ops.take m).foldl oneStep init
  have hstage_cont : ∀ (m : ℕ), m ≤ ops.length → ∀ eta : Eta,
      Continuous (fun x : Fin d → ℝ => (stage m).1 x eta) ∧
        Continuous (fun x : Fin d → ℝ => (stage m).2 x eta) := by
    intro m hm eta
    obtain ⟨hcont, -, -, -, -⟩ := hval d hd ℓ c A hA hc
    exact hcont m hm eta
  have hstage_range : ∀ (m : ℕ), m ≤ ops.length → ∀ (eta : Eta) (x : Fin d → ℝ),
      x ∈ unitCube d →
      0 ≤ (stage m).1 x eta ∧ (stage m).1 x eta ≤ A ∧
        0 ≤ (stage m).2 x eta ∧ (stage m).2 x eta ≤ A := by
    intro m hm eta x hx
    obtain ⟨-, hstage, -, -, -⟩ := hval d hd ℓ c A hA hc
    exact hstage m hm eta x hx
  have hrestcard : Fintype.card (Fin (S - d)) =
      Fintype.card ((Eta × Fin 2) ⊕ (TI × Fin 2)) := by
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, hEtacard, hTIcard, S, hpow]
    omega
  let erest : Fin (S - d) ≃ (Eta × Fin 2) ⊕ (TI × Fin 2) := Fintype.equivOfCardEq hrestcard
  let emb : (Eta × Fin 2) ⊕ (TI × Fin 2) → (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d) := fun p =>
    match p with
    | Sum.inl q => Sum.inl q
    | Sum.inr r => Sum.inr (Sum.inl r)
  have emb_inj : Function.Injective emb := by
    intro p q h
    cases p with
    | inl a =>
        cases q with
        | inl b =>
            have h' : a = b := by simpa only [emb, Sum.inl.injEq] using h
            rw [h']
        | inr b =>
            simp only [emb] at h
            exact absurd h (by simp)
    | inr a =>
        cases q with
        | inl b =>
            simp only [emb] at h
            exact absurd h (by simp)
        | inr b =>
            have h' : a = b := by simpa only [emb, Sum.inr.injEq, Sum.inl.injEq] using h
            rw [h']
  let sfun : Fin d ⊕ Fin (S - d) → (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d) := fun p =>
    match p with
    | Sum.inl i => Sum.inr (Sum.inr i)
    | Sum.inr t => emb (erest t)
  have sfun_bij : Function.Bijective sfun := by
    constructor
    · intro p q h
      cases p with
      | inl i =>
          cases q with
          | inl j =>
              have h' : i = j := by simpa only [sfun, Sum.inr.injEq, Sum.inl.injEq] using h
              rw [h']
          | inr t =>
              simp only [sfun] at h
              cases ht : erest t with
              | inl a =>
                  simp only [emb, ht] at h
                  exact absurd h (by simp)
              | inr b =>
                  simp only [emb, ht] at h
                  exact absurd h (by simp)
      | inr t =>
          cases q with
          | inl i =>
              simp only [sfun] at h
              cases ht : erest t with
              | inl a =>
                  simp only [emb, ht] at h
                  exact absurd h (by simp)
              | inr b =>
                  simp only [emb, ht] at h
                  exact absurd h (by simp)
          | inr u =>
              simp only [sfun] at h
              rw [erest.injective (emb_inj h)]
    · intro y
      cases y with
      | inl a =>
          exact ⟨Sum.inr (erest.symm (Sum.inl a)), by
            simp only [sfun, erest.apply_symm_apply, emb]⟩
      | inr z =>
          cases z with
          | inl b =>
              exact ⟨Sum.inr (erest.symm (Sum.inr b)), by
                simp only [sfun, erest.apply_symm_apply, emb]⟩
          | inr i => exact ⟨Sum.inl i, rfl⟩
  let efun : Fin S → (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d) := fun s =>
    match eemb s with
    | Sum.inl i => Sum.inr (Sum.inr i)
    | Sum.inr t => emb (erest t)
  have efun_bij : Function.Bijective efun := by
    have h := sfun_bij.comp eemb.bijective
    simpa only [Function.comp, efun] using h
  let e : Fin S ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d) := Equiv.ofBijective efun efun_bij
  have he_coord : ∀ i : Fin d, e (eemb.symm (Sum.inl i)) = Sum.inr (Sum.inr i) := by
    intro i
    have h1 : eemb (eemb.symm (Sum.inl i)) = Sum.inl i := eemb.apply_symm_apply _
    show efun (eemb.symm (Sum.inl i)) = Sum.inr (Sum.inr i)
    simp only [efun, h1]
  have he_rest : ∀ t : Fin (S - d), e (eemb.symm (Sum.inr t)) = emb (erest t) := by
    intro t
    have h1 : eemb (eemb.symm (Sum.inr t)) = Sum.inr t := eemb.apply_symm_apply _
    show efun (eemb.symm (Sum.inr t)) = emb (erest t)
    simp only [efun, h1]
  have hemb_coord : ∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ k : Fin d,
      Θemb.eval (fun j : Fin (Θemb.dim 0) => x (Fin.cast h0emb j))
        (Fin.cast houtemb.symm (eemb.symm (Sum.inl k))) = x k := by
    intro x hx k
    have h := congrFun (hvalemb x hx) (eemb.symm (Sum.inl k))
    rw [show eemb (eemb.symm (Sum.inl k)) = Sum.inl k from eemb.apply_symm_apply _] at h
    exact h
  have hemb_rest : ∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ t : Fin (S - d),
      Θemb.eval (fun j : Fin (Θemb.dim 0) => x (Fin.cast h0emb j))
        (Fin.cast houtemb.symm (eemb.symm (Sum.inr t))) = 0 := by
    intro x hx t
    have h := congrFun (hvalemb x hx) (eemb.symm (Sum.inr t))
    rw [show eemb (eemb.symm (Sum.inr t)) = Sum.inr t from eemb.apply_symm_apply _] at h
    exact h
  have hcard_first : Fintype.card {i : Fin Nblk // first i} =
      ∏ k : TI, min 2 (levK ℓ k.1) := (hcomb d hd ℓ).2.2.2.2.1
  let eNF : {i : Fin Nblk // ¬ first i} ≃ Fin (Nblk - (∏ k : TI, min 2 (levK ℓ k.1))) :=
    Classical.choice hnonfirstEquiv
  have hstage_zero : stage 0 = init := rfl
  have hreset_first : ∀ (P : St) (ab : TB) (x : Fin d → ℝ), P x (chi ab) = 0 →
      reset P ab x = P x := by
    intro P ab x h
    funext eta
    by_cases hη : eta = chi ab
    · rw [hη, hreset_zero_state P ab x h]
      exact h.symm
    · exact hreset_other P ab x eta hη
  have hreset_norm_bound :
      (Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2)) ^
          (2 * (Nblk - (∏ k : TI, min 2 (levK ℓ k.1)))) ≤
        (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2) ^ Nblk := by
    rw [hrho2pow]
    exact hpowmono
  have hrho_pow_nonneg : ∀ n : ℕ,
      0 ≤ (Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2)) ^ n :=
    fun n => pow_nonneg hrho_nonneg n
  have hins_prod_reindex : ∀ F : TB → Fin Kp → ℝ,
      (∏ i : Fin Nblk, ∏ b : Fin Kp, F (dec (i : ℕ)) b) = ∏ ab : TB, ∏ b : Fin Kp, F ab b :=
    fun F => hdecreindex (fun ab => ∏ b : Fin Kp, F ab b)
  have hfoldP_other : ∀ (L : List (Fin Kp)) (P : St) (ab : TB) (x : Fin d → ℝ) (eta : Eta),
      eta ≠ chi ab → (L.foldl (fun P b => insP P ab b) P) x eta = P x eta := by
    intro L
    induction L with
    | nil => intro P ab x eta h; rfl
    | cons b bs ih =>
        intro P ab x eta h
        exact (ih (insP P ab b) ab x eta h).trans (hinsP_other P ab b x eta h)
  have hfoldN_other : ∀ (L : List (Fin Kp)) (N : St) (ab : TB) (x : Fin d → ℝ) (eta : Eta),
      eta ≠ chi ab → (L.foldl (fun N b => insN N ab b) N) x eta = N x eta := by
    intro L
    induction L with
    | nil => intro N ab x eta h; rfl
    | cons b bs ih =>
        intro N ab x eta h
        exact (ih (insN N ab b) ab x eta h).trans (hinsN_other N ab b x eta h)
  have hblockStep_otherP : ∀ (st : St × St) (i : ℕ) (x : Fin d → ℝ) (eta : Eta),
      eta ≠ chi (dec i) → (blockStep st i).1 x eta = st.1 x eta := by
    intro st i x eta h
    show ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i))) x eta
      = st.1 x eta
    rw [hfoldP_other (List.finRange Kp) (reset st.1 (dec i)) (dec i) x eta h,
      hreset_other st.1 (dec i) x eta h]
  have hblockStep_otherN : ∀ (st : St × St) (i : ℕ) (x : Fin d → ℝ) (eta : Eta),
      eta ≠ chi (dec i) → (blockStep st i).2 x eta = st.2 x eta := by
    intro st i x eta h
    show ((List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i))) x eta
      = st.2 x eta
    rw [hfoldN_other (List.finRange Kp) (reset st.2 (dec i)) (dec i) x eta h,
      hreset_other st.2 (dec i) x eta h]
  have hinsP_case : ∀ (P : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), 0 ≤ cs ab b →
      insP P ab b x (chi ab) = max (P x (chi ab)) (qfun ab b x - mfun ab b x) := by
    intro P ab b x h
    rw [hinsP_self P ab b x, if_pos h]
  have hinsN_case : ∀ (N : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), cs ab b < 0 →
      insN N ab b x (chi ab) = max (N x (chi ab)) (qfun ab b x - mfun ab b x) := by
    intro N ab b x h
    rw [hinsN_self N ab b x, if_pos h]
  have hinsP_ge : ∀ (P : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), 0 ≤ cs ab b →
      P x (chi ab) ≤ insP P ab b x (chi ab) := by
    intro P ab b x h
    rw [hinsP_case P ab b x h]
    exact le_max_left _ _
  have hinsN_ge : ∀ (N : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), cs ab b < 0 →
      N x (chi ab) ≤ insN N ab b x (chi ab) := by
    intro N ab b x h
    rw [hinsN_case N ab b x h]
    exact le_max_left _ _
  have hsup_le : ∀ (f : ℕ → ℕ) (n M : ℕ), (∀ j, j ≤ n → f j ≤ M) →
      (Finset.range (n + 1)).sup f ≤ M := by
    intro f n M h
    refine Finset.sup_le (fun i hi => ?_)
    have hi' : i < n + 1 := Finset.mem_range.mp hi
    exact h i (by omega)
  have hsupemb : (Finset.range (Θemb.depth + 2)).sup Θemb.dim ≤ 2 ^ d + 4 * d - 1 := by
    refine Finset.sup_le (fun i hi => ?_)
    have hi' : i < Θemb.depth + 2 := Finset.mem_range.mp hi
    exact hembW' i (by omega)
  have hmax_le : ∀ (a b M : ℕ), a ≤ M → b ≤ M → max a b ≤ M :=
    fun a b M ha hb => max_le ha hb
  have hcast_irrel : ∀ (m n : ℕ) (h1 h2 : m = n) (a : Fin m),
      Fin.cast h1 a = Fin.cast h2 a :=
    fun m n h1 h2 a => Fin.ext rfl
  have hcast_val : ∀ (m m' n : ℕ) (h1 : m = n) (h2 : m' = n) (a : Fin m) (b : Fin m'),
      (a : ℕ) = (b : ℕ) → Fin.cast h1 a = Fin.cast h2 b := by
    intro m m' n h1 h2 a b hab
    exact Fin.ext hab
  have hrho_max_one : max 1 (Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2)) =
      Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2) :=
    hmax_one _ hreset_factor_ge
  have hins_max_one : ∀ (ab : TB) (b : Fin Kp),
      max 1 (Real.sqrt (1 + 4 * (cs ab b) ^ 2 / (mesh ℓ i0) ^ 2 +
        ∑ k : TI, (cs ab b) ^ 2 / (mesh ℓ k.1) ^ 2)) =
        Real.sqrt (1 + 4 * (cs ab b) ^ 2 / (mesh ℓ i0) ^ 2 +
          ∑ k : TI, (cs ab b) ^ 2 / (mesh ℓ k.1) ^ 2) :=
    fun ab b => hmax_one _ (hins_factor_ge ab b)
  have hfoldP_ge : ∀ (L : List (Fin Kp)) (P : St) (ab : TB) (x : Fin d → ℝ),
      P x (chi ab) ≤ (L.foldl (fun P b => insP P ab b) P) x (chi ab) := by
    intro L
    induction L with
    | nil => intro P ab x; exact le_refl _
    | cons b bs ih =>
        intro P ab x
        refine le_trans ?_ (ih (insP P ab b) ab x)
        by_cases h : 0 ≤ cs ab b
        · exact hinsP_ge P ab b x h
        · rw [← hinsP_neg P ab b x (chi ab) (not_le.mp h)]
  have hfoldN_ge : ∀ (L : List (Fin Kp)) (N : St) (ab : TB) (x : Fin d → ℝ),
      N x (chi ab) ≤ (L.foldl (fun N b => insN N ab b) N) x (chi ab) := by
    intro L
    induction L with
    | nil => intro N ab x; exact le_refl _
    | cons b bs ih =>
        intro N ab x
        refine le_trans ?_ (ih (insN N ab b) ab x)
        by_cases h : cs ab b < 0
        · exact hinsN_ge N ab b x h
        · rw [← hinsN_nonneg N ab b x (chi ab) h]
  have hins_factor_vi : ∀ (ab : TB) (b : Fin Kp),
      Real.sqrt (1 + 4 * (cs ab b) ^ 2 / (mesh ℓ i0) ^ 2 +
          ∑ k : TI, (cs ab b) ^ 2 / (mesh ℓ k.1) ^ 2) =
        Real.sqrt (1 + 4 * (c (cell b ab)) ^ 2 / (mesh ℓ i0) ^ 2 +
          ∑ k ∈ coordTail d, (c (cell b ab)) ^ 2 / (mesh ℓ k) ^ 2) := by
    intro ab b
    rw [hvi_factor (cell b ab)]
  have hreset_factor_vi : Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2) =
      Real.sqrt (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2) := by
    rw [hcoordTailSum (fun k => A ^ 2 / (mesh ℓ k) ^ 2)]
  have hreset_pow_vi :
      (Real.sqrt (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2)) ^
          (∏ k ∈ coordTail d, levK ℓ k) =
        (Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2)) ^ Nblk := by
    rw [hNblkTail, ← hreset_factor_vi]
  have hemb_nonneg : ∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ u : Fin S,
      0 ≤ Θemb.eval (fun j : Fin (Θemb.dim 0) => x (Fin.cast h0emb j))
        (Fin.cast houtemb.symm u) := by
    intro x hx u
    have h := congrFun (hvalemb x hx) u
    cases hu : eemb u with
    | inl i =>
        rw [h, hu]
        exact (hx i).1
    | inr t =>
        rw [h, hu]
  have hS_pos : 0 < S := by
    have h2 : 0 < 2 ^ d := pow_pos (by norm_num) d
    simp only [S]
    omega
  have hreset_factor_ge_vi : 1 ≤ Real.sqrt (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2) := by
    rw [← hreset_factor_vi]
    exact hreset_factor_ge
  have hins_factor_ge_vi : ∀ (ab : TB) (b : Fin Kp),
      1 ≤ Real.sqrt (1 + 4 * (c (cell b ab)) ^ 2 / (mesh ℓ i0) ^ 2 +
        ∑ k ∈ coordTail d, (c (cell b ab)) ^ 2 / (mesh ℓ k) ^ 2) := by
    intro ab b
    rw [← hins_factor_vi ab b]
    exact hins_factor_ge ab b
  have hins_max_one_vi : ∀ (ab : TB) (b : Fin Kp),
      max 1 (Real.sqrt (1 + 4 * (c (cell b ab)) ^ 2 / (mesh ℓ i0) ^ 2 +
        ∑ k ∈ coordTail d, (c (cell b ab)) ^ 2 / (mesh ℓ k) ^ 2)) =
        Real.sqrt (1 + 4 * (c (cell b ab)) ^ 2 / (mesh ℓ i0) ^ 2 +
          ∑ k ∈ coordTail d, (c (cell b ab)) ^ 2 / (mesh ℓ k) ^ 2) :=
    fun ab b => hmax_one _ (hins_factor_ge_vi ab b)
  have hmixed : ∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k) :=
    (hcomb d hd ℓ).2.1
  have hreset_norm_bound_vi :
      (Real.sqrt (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2)) ^
          (2 * (Nblk - (∏ k : TI, min 2 (levK ℓ k.1)))) ≤
        (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2) ^ (∏ k ∈ coordTail d, levK ℓ k) := by
    rw [← hreset_factor_vi, hcoordTailSum (fun k => A ^ 2 / (mesh ℓ k) ^ 2), hNblkTail]
    exact hreset_norm_bound
  have hvi_close : ∀ ρp : ℝ,
      ρp ≤ (∏ p : TB × Fin Kp,
          Real.sqrt (1 + 4 * (c (cell p.2 p.1)) ^ 2 / (mesh ℓ i0) ^ 2 +
            ∑ k ∈ coordTail d, (c (cell p.2 p.1)) ^ 2 / (mesh ℓ k) ^ 2)) *
        (Real.sqrt (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2)) ^
          (2 * (Nblk - (∏ k : TI, min 2 (levK ℓ k.1)))) →
      ρp ≤ (∏ a : ((k : Fin d) → Fin (levK ℓ k)),
          Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
            ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2)) *
        (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2) ^ (∏ k ∈ coordTail d, levK ℓ k) := by
    intro ρp hρ
    have h1 : ρp ≤ (∏ a : ((k : Fin d) → Fin (levK ℓ k)),
        Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
          ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2)) *
        (Real.sqrt (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2)) ^
          (2 * (Nblk - (∏ k : TI, min 2 (levK ℓ k.1)))) := by
      rw [hnormRHS]
      exact hρ
    have h3 : (0 : ℝ) ≤ ∏ a : ((k : Fin d) → Fin (levK ℓ k)),
        Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
          ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2) :=
      Finset.prod_nonneg (fun a _ => Real.sqrt_nonneg _)
    exact le_trans h1 (mul_le_mul_of_nonneg_left hreset_norm_bound_vi h3)
  have hresetcount : 2 * (Fintype.card {i : Fin Nblk // ¬ first i}) =
      2 * ((∏ k : TI, levK ℓ k.1) - (∏ k : TI, min 2 (levK ℓ k.1))) := by
    rw [hcard_nonfirst]
  have hdepth_goal :
      2 * (Nblk * Kp) + 4 * (Fintype.card {i : Fin Nblk // ¬ first i}) =
        2 * (∏ k : Fin d, levK ℓ k) +
          4 * ((∏ k : TI, levK ℓ k.1) - (∏ k : TI, min 2 (levK ℓ k.1))) := by
    rw [hdepth_final]
  have hblockStep_geP : ∀ (st : St × St) (i : ℕ) (x : Fin d → ℝ),
      reset st.1 (dec i) x (chi (dec i)) ≤ (blockStep st i).1 x (chi (dec i)) := by
    intro st i x
    show reset st.1 (dec i) x (chi (dec i)) ≤
      ((List.finRange Kp).foldl (fun P b => insP P (dec i) b)
        (reset st.1 (dec i))) x (chi (dec i))
    exact hfoldP_ge (List.finRange Kp) (reset st.1 (dec i)) (dec i) x
  have hblockStep_geN : ∀ (st : St × St) (i : ℕ) (x : Fin d → ℝ),
      reset st.2 (dec i) x (chi (dec i)) ≤ (blockStep st i).2 x (chi (dec i)) := by
    intro st i x
    show reset st.2 (dec i) x (chi (dec i)) ≤
      ((List.finRange Kp).foldl (fun N b => insN N (dec i) b)
        (reset st.2 (dec i))) x (chi (dec i))
    exact hfoldN_ge (List.finRange Kp) (reset st.2 (dec i)) (dec i) x
  have hfoldOtherP : ∀ (L : List ℕ) (st : St × St) (eta : Eta),
      (∀ i ∈ L, eta ≠ chi (dec i)) → ∀ (x : Fin d → ℝ),
      (L.foldl blockStep st).1 x eta = st.1 x eta := by
    intro L
    induction L with
    | nil => intro st eta _ x; rfl
    | cons i L ih =>
        intro st eta h x
        have hi : eta ≠ chi (dec i) := h i (by simp)
        have htail : ∀ j ∈ L, eta ≠ chi (dec j) := fun j hj => h j (by simp [hj])
        rw [show (i :: L).foldl blockStep st = L.foldl blockStep (blockStep st i) from rfl,
          ih (blockStep st i) eta htail x, hblockStep_otherP st i x eta hi]
  have hfoldOtherN : ∀ (L : List ℕ) (st : St × St) (eta : Eta),
      (∀ i ∈ L, eta ≠ chi (dec i)) → ∀ (x : Fin d → ℝ),
      (L.foldl blockStep st).2 x eta = st.2 x eta := by
    intro L
    induction L with
    | nil => intro st eta _ x; rfl
    | cons i L ih =>
        intro st eta h x
        have hi : eta ≠ chi (dec i) := h i (by simp)
        have htail : ∀ j ∈ L, eta ≠ chi (dec j) := fun j hj => h j (by simp [hj])
        rw [show (i :: L).foldl blockStep st = L.foldl blockStep (blockStep st i) from rfl,
          ih (blockStep st i) eta htail x, hblockStep_otherN st i x eta hi]
  have hslots : ∀ (m : ℕ) (g : Fin m → Fin S), Function.Injective g →
      ∃ e : Fin S ≃ Fin m ⊕ Fin (S - m), ∀ i : Fin m, e (g i) = Sum.inl i := by
    intro m g hg
    have hrange : Fintype.card (Set.range g) = Fintype.card (Fin m) :=
      (Fintype.card_congr (Equiv.ofInjective g hg)).symm
    have hCcard : Fintype.card {s : Fin S // s ∉ Set.range g} = S - m := by
      have h := Fintype.card_subtype_compl (α := Fin S)
        (p := fun s : Fin S => s ∈ Set.range g)
      rw [Fintype.card_fin] at h
      have h2 : Fintype.card {s : Fin S // s ∈ Set.range g} = m :=
        hrange.trans (Fintype.card_fin m)
      rw [h, h2]
    let erest : {s : Fin S // s ∉ Set.range g} ≃ Fin (S - m) :=
      Fintype.equivOfCardEq (by rw [hCcard, Fintype.card_fin])
    let w : Fin m ⊕ {s : Fin S // s ∉ Set.range g} → Fin S := fun p =>
      match p with
      | Sum.inl i => g i
      | Sum.inr t => t.1
    have hw : Function.Bijective w := by
      constructor
      · intro p q hpq
        cases p with
        | inl i =>
            cases q with
            | inl j => exact congrArg Sum.inl (hg hpq)
            | inr t => exact absurd (show t.1 ∈ Set.range g from ⟨i, hpq⟩) t.2
        | inr s =>
            cases q with
            | inl j => exact absurd (show s.1 ∈ Set.range g from ⟨j, hpq.symm⟩) s.2
            | inr t => exact congrArg Sum.inr (Subtype.ext hpq)
      · intro y
        by_cases hy : y ∈ Set.range g
        · obtain ⟨i, hi⟩ := hy
          exact ⟨Sum.inl i, hi⟩
        · exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩
    refine ⟨(Equiv.ofBijective w hw).symm.trans
      (Equiv.sumCongr (Equiv.refl (Fin m)) erest), ?_⟩
    intro i
    show Equiv.sumCongr (Equiv.refl (Fin m)) erest
      ((Equiv.ofBijective w hw).symm (g i)) = Sum.inl i
    have h1 : (Equiv.ofBijective w hw) (Sum.inl i) = g i := rfl
    rw [← h1, Equiv.symm_apply_apply]
    rfl
  let yvec : St × St → (Fin d → ℝ) → Fin S → ℝ := fun st x u =>
    match e u with
    | Sum.inl (η, σ') => if (σ' : ℕ) = 0 then st.1 x η else st.2 x η
    | Sum.inr (Sum.inr k) => x k
    | Sum.inr (Sum.inl _) => 0
  have hyvec_state : ∀ (st : St × St) (x : Fin d → ℝ) (η : Eta) (σ' : Fin 2),
      yvec st x (e.symm (Sum.inl (η, σ'))) = (if (σ' : ℕ) = 0 then st.1 x η else st.2 x η) := by
    intro st x η σ'
    simp only [yvec, Equiv.apply_symm_apply]
  have hyvec_coord : ∀ (st : St × St) (x : Fin d → ℝ) (k : Fin d),
      yvec st x (e.symm (Sum.inr (Sum.inr k))) = x k := by
    intro st x k
    simp only [yvec, Equiv.apply_symm_apply]
  have hyvec_rest : ∀ (st : St × St) (x : Fin d → ℝ) (k : TI) (gam : Fin 2),
      yvec st x (e.symm (Sum.inr (Sum.inl (k, gam)))) = 0 := by
    intro st x k gam
    simp only [yvec, Equiv.apply_symm_apply]
  have hyvec_nonneg : ∀ (st : St × St) (x : Fin d → ℝ), x ∈ unitCube d →
      (∀ η : Eta, 0 ≤ st.1 x η ∧ st.1 x η ≤ A ∧ 0 ≤ st.2 x η ∧ st.2 x η ≤ A) →
      ∀ u : Fin S, 0 ≤ yvec st x u := by
    intro st x hx hr u
    cases hu : e u with
    | inl p =>
        obtain ⟨η, σ'⟩ := p
        simp only [yvec, hu]
        by_cases hσ : (σ' : ℕ) = 0
        · simp only [if_pos hσ]; exact (hr η).1
        · simp only [if_neg hσ]; exact (hr η).2.2.1
    | inr t =>
        cases t with
        | inr k =>
            simp only [yvec, hu]
            exact (hx k).1
        | inl q =>
            obtain ⟨k, gam⟩ := q
            simp only [yvec, hu]
            exact le_refl 0
  obtain ⟨Θc, hc0, hcout, hcd, hcw, hcv, hcn⟩ := statopia_math_node_1371033756_c9dc6cca d hd ℓ c A hA hc e
  have h12 : Θemb.dim (Θemb.depth + 1) = Θc.dim 0 := houtemb.trans hc0.symm
  obtain ⟨Θ, hdep, hdin, hmid, hdout, hda, hdb, hw, hn, hev⟩ := hcomp.1 Θemb Θc h12
  let hin : Θ.dim 0 = d := hdin.trans h0emb
  let hout : Θ.dim (Θ.depth + 1) = S := hdout.trans hcout
  have heval : ∀ (x : Fin d → ℝ) (i : Fin S),
      Θ.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
      Θc.eval (fun j => Θemb.eval (fun q => x (Fin.cast h0emb q))
        (Fin.cast houtemb.symm (Fin.cast hc0 j))) (Fin.cast hcout.symm i) := by
    intro x i
    convert hev (fun q => x (Fin.cast h0emb q)) (Fin.cast hcout.symm i) using 1
  have hyshape : ∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ i : Fin S,
      Θemb.eval (fun q => x (Fin.cast h0emb q)) (Fin.cast houtemb.symm i) =
      match e i with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr k) => x k := by
    intro x hx i
    obtain ⟨p,rfl⟩ := eemb.symm.surjective i
    cases p with
    | inl k => rw [hemb_coord x hx k, he_coord]
    | inr t => rw [hemb_rest x hx t, he_rest]; cases erest t <;> rfl
  have hstageval : ∀ (x : Fin d → ℝ), x ∈ unitCube d →
      let y : Fin S → ℝ := fun i => Θemb.eval (fun q => x (Fin.cast h0emb q)) (Fin.cast houtemb.symm i)
      (∀ η σ, Θc.eval (fun j => y (Fin.cast hc0 j)) (Fin.cast hcout.symm (e.symm (Sum.inl (η,σ)))) =
        if (σ:ℕ)=0 then ((List.range Nblk).foldl blockStep init).1 x η else ((List.range Nblk).foldl blockStep init).2 x η) ∧
      (∀ k, Θc.eval (fun j => y (Fin.cast hc0 j)) (Fin.cast hcout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
      (∀ k gam, Θc.eval (fun j => y (Fin.cast hc0 j)) (Fin.cast hcout.symm (e.symm (Sum.inr (Sum.inl (k,gam))))) = 0) := by
    intro x hx
    apply hcv x hx _ (hemb_nonneg x hx)
    · intro k; rw [hyshape x hx, e.apply_symm_apply]
    · intro η σ; rw [hyshape x hx, e.apply_symm_apply]
    · intro k gam; rw [hyshape x hx, e.apply_symm_apply]
  refine ⟨Θ, hin, hout, e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdep, hdemb, zero_add, hcd]
  · intro j hj
    apply (hw j hj).trans
    apply max_le hsupemb
    exact Finset.sup_le (fun t ht => hcw t (by have := Finset.mem_range.mp ht; omega))
  · intro x hx η σ
    rw [heval]
    exact (hstageval x hx).1 η σ
  · intro x hx k
    rw [heval]
    exact (hstageval x hx).2.1 k
  · intro x hx k gam
    rw [heval]
    exact (hstageval x hx).2.2 k gam
  · apply hvi_close
    have hcnn : 0 ≤ splitNormProduct Θc := by
      unfold splitNormProduct
      refine Finset.prod_nonneg (fun j _ => ?_)
      unfold ssnpFactor
      apply Real.sSup_nonneg
      rintro r ⟨I,J,_,_,rfl⟩
      unfold submatrixNorm
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    exact hn.trans ((mul_le_mul_of_nonneg_right hnormemb hcnn).trans (by simpa only [one_mul] using hcn))
  /- @proof-region region.target-node.session.8984668b99ae2d81 end -/

end
end Statlib.Imported

