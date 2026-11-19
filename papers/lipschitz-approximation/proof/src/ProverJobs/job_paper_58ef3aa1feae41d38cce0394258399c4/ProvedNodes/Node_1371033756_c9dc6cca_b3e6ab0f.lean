import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1793012228_cde4affc_26d5665f
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2294048655_a752c6ce_abc009c3
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3290740256_41ef7fab_8d491c62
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
theorem statopia_math_node_1371033756_c9dc6cca : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let Nblk : ℕ := ∏ k : TI, levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), levK ℓ k'.1
    let dec : ℕ → TB := fun i k => ⟨(i / pre k) % levK ℓ k.1, Nat.mod_lt _ (by simp only [levK]; positivity)⟩
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let cell : Fin Kp → TB → (k : Fin d) → Fin (levK ℓ k) := fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x => ∑ k : TI, (A / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x => ∑ k : TI, (|cs ab b| / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x => (2 * |cs ab b| / mesh ℓ i0) * max 0 (mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * mesh ℓ i0|)
    let St := (Fin d → ℝ) → Eta → ℝ
    let reset : St → TB → St := fun P ab x eta => if eta = chi ab then min (P x eta) (Rfun ab x) else P x eta
    let insP : St → TB → Fin Kp → St := fun P ab b x eta => if eta = chi ab then (if 0 ≤ cs ab b then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta) else P x eta
    let insN : St → TB → Fin Kp → St := fun N ab b x eta => if eta = chi ab then (if cs ab b < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta) else N x eta
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let blockStep : St × St → ℕ → St × St := fun st i => ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)), (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
    let Pterm : St := ((List.range Nblk).foldl blockStep init).1
    let Nterm : St := ((List.range Nblk).foldl blockStep init).2
    (e : Fin (2 ^ d + 3 * d - 2) ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)) →
    ∃ (Θ : SSNN) (hin : Θ.dim 0 = 2 ^ d + 3 * d - 2)
      (hout : Θ.dim (Θ.depth + 1) = 2 ^ d + 3 * d - 2),
      Θ.depth = 2 * (∏ k : Fin d, levK ℓ k) + 4 * ((∏ k : TI, levK ℓ k.1) - (∏ k : TI, min 2 (levK ℓ k.1))) ∧
      (∀ j : ℕ, j ≤ Θ.depth + 1 → Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
      (∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ (y : Fin (2 ^ d + 3 * d - 2) → ℝ),
        (∀ u : Fin (2 ^ d + 3 * d - 2), 0 ≤ y u) →
        (∀ k : Fin d, y (e.symm (Sum.inr (Sum.inr k))) = x k) →
        (∀ (η : Eta) (σ : Fin 2), y (e.symm (Sum.inl (η, σ))) = 0) →
        (∀ (k : TI) (gam : Fin 2), y (e.symm (Sum.inr (Sum.inl (k, gam)))) = 0) →
        (∀ (η : Eta) (σ : Fin 2),
          Θ.eval (fun j : Fin (Θ.dim 0) => y (Fin.cast hin j)) (Fin.cast hout.symm (e.symm (Sum.inl (η, σ)))) =
            (if (σ : ℕ) = 0 then Pterm x η else Nterm x η)) ∧
        (∀ k : Fin d,
          Θ.eval (fun j : Fin (Θ.dim 0) => y (Fin.cast hin j)) (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
        (∀ (k : TI) (gam : Fin 2),
          Θ.eval (fun j : Fin (Θ.dim 0) => y (Fin.cast hin j)) (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (k, gam))))) = 0)) ∧
      splitNormProduct Θ ≤
        (∏ p : TB × Fin Kp, Real.sqrt (1 + 4 * (c (cell p.2 p.1)) ^ 2 / (mesh ℓ i0) ^ 2 +
            ∑ k ∈ coordTail d, (c (cell p.2 p.1)) ^ 2 / (mesh ℓ k) ^ 2)) *
          (Real.sqrt (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2)) ^ (2 * (Nblk - (∏ k : TI, min 2 (levK ℓ k.1)))) := by
  /- @proof-region region.target-node.session.3df0af90ce6c4b2a begin -/
  intro d hd ℓ c A hA hc
  have cross_prod_flatMap {N : ℕ} (L : List (Fin N)) (f : Fin N → List SSNN) (g : SSNN → ℝ) :
    ((L.flatMap f).map g).prod = (L.map (fun a => ((f a).map g).prod)).prod := by
    induction L with
    | nil => simp
    | cons a L ih => simp [List.flatMap_cons, ih]
  have cross_block_aggregate (N K : ℕ) (first : Fin N → Prop)
      [DecidablePred first] (r : Fin N → Fin 2 → SSNN) (ins : Fin N → Fin K → SSNN)
      (norm : SSNN → ℝ) (ρ : ℝ) (F : Fin N → Fin K → ℝ)
      (hn : ∀ a, 0 ≤ norm a) (hρ : 0 ≤ ρ)
      (hr : ∀ i s, norm (r i s) ≤ ρ) (hi : ∀ i b, norm (ins i b) ≤ F i b) :
      let L := (List.finRange N).flatMap (fun i =>
        (if ¬ first i then [r i 0, r i 1] else []) ++ (List.finRange K).map (ins i))
      L.length = N*K + 2 * Fintype.card {i : Fin N // ¬ first i} ∧
      (L.map norm).prod ≤ (∏ i, ∏ b, F i b) * ρ ^ (2 * Fintype.card {i : Fin N // ¬ first i}) := by
    classical
    dsimp only
    have hcard : (Finset.univ.filter fun i : Fin N => ¬ first i).card = Fintype.card {i : Fin N // ¬ first i} := by
      exact (Fintype.card_subtype _).symm
    constructor
    · rw [List.length_flatMap, ← Fin.sum_univ_def]
      simp only [List.length_append, List.length_map, List.length_finRange]
      have hs : ∀ i : Fin N, (if ¬first i then [r i 0, r i 1] else []).length =
        2 * (if ¬first i then 1 else 0) := by intro i; split_ifs <;> simp
      simp_rw [hs]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, hcard]
      simp; omega
    · rw [cross_prod_flatMap, ← Fin.prod_univ_def]
      have hstep : ∀ i : Fin N,
        (((if ¬first i then [r i 0,r i 1] else []) ++ (List.finRange K).map (ins i)).map norm).prod ≤
        (∏ b, F i b) * (if ¬first i then ρ^2 else 1) := by
        intro i
        rw [List.map_append, List.prod_append]
        have hi' : (((List.finRange K).map (ins i)).map norm).prod ≤ ∏ b, F i b := by
          rw [List.map_map, ← Fin.prod_univ_def]
          exact Finset.prod_le_prod (fun b _ => hn _) (fun b _ => hi i b)
        by_cases hf : ¬ first i
        · simp only [if_pos hf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          have hr' : norm (r i 0) * norm (r i 1) ≤ ρ^2 := by
            simpa only [pow_two] using mul_le_mul (hr i 0) (hr i 1) (hn _) hρ
          exact (mul_le_mul hr' hi' (List.prod_nonneg (by intro a ha; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha; exact hn _)) (by positivity)).trans_eq (mul_comm _ _)
        · simp only [if_neg hf, List.map_nil, List.prod_nil, one_mul, mul_one]
          exact hi'
      calc
        _ ≤ ∏ i : Fin N, ((∏ b, F i b) * (if ¬first i then ρ^2 else 1)) :=
          Finset.prod_le_prod (fun i _ => List.prod_nonneg (by intro a ha; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha; exact hn _)) (fun i _ => hstep i)
        _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite]
          simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
          rw [hcard, ← pow_mul]
  classical
  dsimp only
  intro e
  let i0 : Fin d := ⟨0, by omega⟩
  let Kp : ℕ := levK ℓ i0
  let TI := {k : Fin d // k ≠ i0}
  let TB := (k : TI) → Fin (levK ℓ k.1)
  let Eta := (k : TI) → Fin 2
  let Nblk : ℕ := ∏ k : TI, levK ℓ k.1
  let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), levK ℓ k'.1
  let dec : ℕ → TB := fun i k => ⟨(i / pre k) % levK ℓ k.1, Nat.mod_lt _ (by simp only [levK]; positivity)⟩
  let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
  let cell : Fin Kp → TB → (k : Fin d) → Fin (levK ℓ k) := fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
  let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
  let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x => ∑ k : TI, (A / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
  let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x => ∑ k : TI, (|cs ab b| / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
  let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x => (2 * |cs ab b| / mesh ℓ i0) * max 0 (mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * mesh ℓ i0|)
  let St := (Fin d → ℝ) → Eta → ℝ
  let reset : St → TB → St := fun P ab x eta => if eta = chi ab then min (P x eta) (Rfun ab x) else P x eta
  let insP : St → TB → Fin Kp → St := fun P ab b x eta => if eta = chi ab then (if 0 ≤ cs ab b then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta) else P x eta
  let insN : St → TB → Fin Kp → St := fun N ab b x eta => if eta = chi ab then (if cs ab b < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta) else N x eta
  let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
  let blockStep : St × St → ℕ → St × St := fun st i => ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)), (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
  let Pterm : St := ((List.range Nblk).foldl blockStep init).1
  let Nterm : St := ((List.range Nblk).foldl blockStep init).2
  let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
  let S := 2 ^ d + 3 * d - 2
  obtain ⟨blkR, blkI, e', Θ, hin, hout, hb⟩ :=
    statopia_math_node_1793012228_cde4affc d hd ℓ c A hA hc i0 rfl e
  dsimp only at hb
  obtain ⟨hR, hI, hRv, hIv, hdepth, hdin, hdout, hwidth, hcoef, hcoord, hgeo, hprefix,
    hnormR, hnormI, hnorm, he⟩ := hb
  subst e'
  let L : List SSNN := (List.finRange Nblk).flatMap (fun i =>
    (if ¬ first i then [blkR i 0, blkR i 1] else []) ++ (List.finRange Kp).map (blkI i))
  let ρ := Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ℓ k.1) ^ 2)
  let F : Fin Nblk → Fin Kp → ℝ := fun i b =>
    Real.sqrt (1 + 4 * (c (cell b (dec i))) ^ 2 / (mesh ℓ i0) ^ 2 +
      ∑ k : TI, (c (cell b (dec i))) ^ 2 / (mesh ℓ k.1) ^ 2)
  have hn : ∀ T : SSNN, 0 ≤ splitNormProduct T := by
    intro T
    unfold splitNormProduct
    apply Finset.prod_nonneg
    intro j hj
    unfold ssnpFactor
    apply Real.sSup_nonneg
    rintro r ⟨I,J,_,_,rfl⟩
    unfold submatrixNorm
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  obtain ⟨hlen, hprodNorm⟩ := cross_block_aggregate Nblk Kp first blkR blkI splitNormProduct ρ F
    hn (Real.sqrt_nonneg _) hnormR hnormI
  have hnfirst : Fintype.card {i : Fin Nblk // ¬ first i} =
    Nblk - ∏ k : TI, min 2 (levK ℓ k.1) :=
    (statopia_math_node_2294048655_a752c6ce d hd ℓ).2.2.2.2.2.1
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
  have hTBcard : Fintype.card TB = Nblk := by
    have h : Fintype.card TB = ∏ k : TI, levK ℓ k.1 := by
      simp only [TB, Fintype.card_pi, Fintype.card_fin]
    rw [h]
  have hdecinj : Function.Injective (fun i : Fin Nblk => dec (i : ℕ)) :=
    (statopia_math_node_2294048655_a752c6ce d hd ℓ).2.2.1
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
  have hprod_reindex : (∏ i : Fin Nblk, ∏ b : Fin Kp, F i b) =
      ∏ p : TB × Fin Kp, Real.sqrt (1 + 4 * (c (cell p.2 p.1)) ^ 2 / (mesh ℓ i0) ^ 2 +
        ∑ k : TI, (c (cell p.2 p.1)) ^ 2 / (mesh ℓ k.1) ^ 2) := by
    rw [Fintype.prod_prod_type]
    exact hdecreindex (fun ab => ∏ b : Fin Kp, Real.sqrt (1 + 4 * (c (cell b ab)) ^ 2 / (mesh ℓ i0) ^ 2 + ∑ k : TI, (c (cell b ab)) ^ 2 / (mesh ℓ k.1) ^ 2))
  refine ⟨Θ, hin, hout, ?_, ?_, ?_, ?_⟩
  · change Θ.depth = _
    change Θ.depth = 2 * L.length at hdepth
    rw [hprod]
    change Θ.depth = 2 * (Kp * Nblk) + 4 * (Nblk - ∏ k : TI, min 2 (levK ℓ k.1))
    rw [hdepth, hlen, hnfirst]
    ring
  · intro j hj
    have hh := hwidth j hj
    have hp : 0 < 2 ^ d := Nat.two_pow_pos d
    have hweq : 2 ^ d + 3 * d - 2 + d + 1 = 2 ^ d + 4 * d - 1 := by omega
    simpa only [hweq] using hh
  · intro x hx y hy hycoord hycoef hygeo
    have hembed : y = fun i : Fin S => match e i with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr k) => x k := by
      funext i
      obtain ⟨p,rfl⟩ := e.symm.surjective i
      cases p with
      | inl p => simpa only [Equiv.apply_symm_apply] using hycoef p.1 p.2
      | inr q => cases q with
        | inl p => simpa only [Equiv.apply_symm_apply] using hygeo p.1 p.2
        | inr k => simpa only [Equiv.apply_symm_apply] using hycoord k
    subst y
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · intro k
      convert hcoord x hx k using 1
      apply congrArg₂ Θ.eval
      · funext j
        cases hq : e (Fin.cast hin j) with
        | inl p => simp only [hq]
        | inr q => cases q <;> simp only [hq]
      · exact Fin.ext rfl
    · intro k gam
      convert hgeo x hx k gam using 1
      apply congrArg₂ Θ.eval
      · funext j
        cases hq : e (Fin.cast hin j) with
        | inl p => simp only [hq]
        | inr q => cases q <;> simp only [hq]
      · exact Fin.ext rfl
    intro eta sigma
    have hh := hcoef x hx eta sigma
    have ht := (statopia_math_node_3290740256_41ef7fab d hd ℓ c A hA hc).1 eta x hx
    simp only [dite_eq_ite, ← funext_iff] at hh
    dsimp only at ht
    simp only [dite_eq_ite, ← funext_iff] at ht
    by_cases hs : (sigma : ℕ) = 0
    · simp only [if_pos hs] at hh ⊢
      apply Eq.trans ?_ ht.1
      convert hh using 1
      · apply congrArg₂ Θ.eval
        · funext j
          cases hq : e (Fin.cast hin j) with
          | inl p => simp only [hq]
          | inr q => cases q <;> simp only [hq]
        · exact Fin.ext rfl
    · simp only [if_neg hs] at hh ⊢
      apply Eq.trans ?_ ht.2
      convert hh using 1
      · apply congrArg₂ Θ.eval
        · funext j
          cases hq : e (Fin.cast hin j) with
          | inl p => simp only [hq]
          | inr q => cases q <;> simp only [hq]
        · exact Fin.ext rfl
  · have hn' := hnorm.trans hprodNorm
    rw [hnfirst, hprod_reindex] at hn'
    change Θ.splitNormProduct ≤
      (∏ p : TB × Fin Kp, Real.sqrt (1 + 4 * (c (cell p.2 p.1)) ^ 2 / (mesh ℓ i0) ^ 2 +
        ∑ k ∈ coordTail d, (c (cell p.2 p.1)) ^ 2 / (mesh ℓ k) ^ 2)) *
        (Real.sqrt (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2)) ^ (2 * (Nblk - ∏ k : TI, min 2 (levK ℓ k.1)))
    simp_rw [hcoordTailSum]
    exact hn' 


  /- @proof-region region.target-node.session.3df0af90ce6c4b2a end -/

end
end Statlib.Imported

