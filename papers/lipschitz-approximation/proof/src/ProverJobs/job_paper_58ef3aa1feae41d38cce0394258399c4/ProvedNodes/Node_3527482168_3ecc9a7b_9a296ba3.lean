import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1318490083_25ca0857_47223828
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
theorem statopia_math_node_3527482168_3ecc9a7b : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let cell : Fin Kp → TB → (k : Fin d) → Fin (levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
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
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % levK ℓ k.1, Nat.mod_lt _ (by simp only [levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, levK ℓ k.1
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let ops : List (ℕ × Option (Fin Kp)) :=
      (List.range Nblk).flatMap (fun i =>
        (i, none) :: (List.finRange Kp).map (fun b => (i, some b)))
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St := fun st p =>
      match p.2 with
      | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
      | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b)
    let stage : ℕ → St × St := fun m => (ops.take m).foldl oneStep init
    let Pterm : St := (ops.foldl oneStep init).1
    let Nterm : St := (ops.foldl oneStep init).2
    let Pprof : TB → ℝ → ℝ := fun ab y =>
      ∑ b : Fin Kp, max (2 * cs ab b / mesh ℓ i0) 0 * tent ℓ i0 b y
    let Nprof : TB → ℝ → ℝ := fun ab y =>
      ∑ b : Fin Kp, max (-(2 * cs ab b / mesh ℓ i0)) 0 * tent ℓ i0 b y
    (∀ (ab : TB) (x : Fin d → ℝ), x i0 ∈ Set.Icc (0 : ℝ) 1 →
      (∀ k : TI,
          x k.1 ∈ Set.Icc ((ab k : ℝ) * mesh ℓ k.1) (((ab k : ℝ) + 1) * mesh ℓ k.1)) →
        Pterm x (chi ab) = Pprof ab (x i0) ∧ Nterm x (chi ab) = Nprof ab (x i0)) := by
  /- @proof-region region.target-node.session.8327e782b24b2f53 begin -/
  intro d hd ℓ c A hA hc
  let i0 : Fin d := ⟨0, by omega⟩
  let Kp : ℕ := levK ℓ i0
  let TI := {k : Fin d // k ≠ i0}
  let TB := (k : TI) → Fin (levK ℓ k.1)
  let Eta := (k : TI) → Fin 2
  let cell : Fin Kp → TB → (k : Fin d) → Fin (levK ℓ k) :=
    fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
  let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
  let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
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
  let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), levK ℓ k'.1
  let dec : ℕ → TB := fun i k =>
    ⟨(i / pre k) % levK ℓ k.1, Nat.mod_lt _ (by simp only [levK]; positivity)⟩
  let Nblk : ℕ := ∏ k : TI, levK ℓ k.1
  let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
  let ops : List (ℕ × Option (Fin Kp)) :=
    (List.range Nblk).flatMap (fun i =>
      (i, none) :: (List.finRange Kp).map (fun b => (i, some b)))
  let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St := fun st p =>
    match p.2 with
    | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
    | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b)
  let stage : ℕ → St × St := fun m => (ops.take m).foldl oneStep init
  let Pterm : St := (ops.foldl oneStep init).1
  let Nterm : St := (ops.foldl oneStep init).2
  let Pprof : TB → ℝ → ℝ := fun ab y =>
    ∑ b : Fin Kp, max (2 * cs ab b / mesh ℓ i0) 0 * tent ℓ i0 b y
  let Nprof : TB → ℝ → ℝ := fun ab y =>
    ∑ b : Fin Kp, max (-(2 * cs ab b / mesh ℓ i0)) 0 * tent ℓ i0 b y
  change ∀ (ab : TB) (x : Fin d → ℝ), x i0 ∈ Set.Icc (0 : ℝ) 1 →
      (∀ k : TI,
          x k.1 ∈ Set.Icc ((ab k : ℝ) * mesh ℓ k.1) (((ab k : ℝ) + 1) * mesh ℓ k.1)) →
        Pterm x (chi ab) = Pprof ab (x i0) ∧ Nterm x (chi ab) = Nprof ab (x i0)
  intro ab x hx1 hx2
  have hKpos : ∀ k : Fin d, 0 < levK ℓ k := by
    intro k
    simp only [levK]
    positivity
  have hmesh_pos : ∀ k : Fin d, 0 < mesh ℓ k := by
    intro k
    simp only [mesh]
    exact inv_pos.mpr (Nat.cast_pos.mpr (hKpos k))
  have hR_nonneg : ∀ (ab : TB) (x : Fin d → ℝ), 0 ≤ Rfun ab x := by
    intro ab x
    show 0 ≤ ∑ k : TI, (A / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
    exact Finset.sum_nonneg (fun k _ =>
      mul_nonneg (div_nonneg hA (le_of_lt (hmesh_pos k.1))) (le_max_right _ _))
  have hmf_nonneg : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), 0 ≤ mfun ab b x := by
    intro ab b x
    show 0 ≤ ∑ k : TI, (|cs ab b| / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
    exact Finset.sum_nonneg (fun k _ =>
      mul_nonneg (div_nonneg (abs_nonneg _) (le_of_lt (hmesh_pos k.1))) (le_max_right _ _))
  have hq_le : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), qfun ab b x ≤ |cs ab b| := by
    intro ab b x
    have hm : (0 : ℝ) < mesh ℓ i0 := hmesh_pos i0
    have h1 : max 0 (mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * mesh ℓ i0|)
        ≤ mesh ℓ i0 / 2 := by
      apply max_le
      · linarith
      · have := abs_nonneg (x i0 - ((b : ℝ) + 1 / 2) * mesh ℓ i0)
        linarith
    have h2 : (0 : ℝ) ≤ 2 * |cs ab b| / mesh ℓ i0 :=
      div_nonneg (by positivity) (le_of_lt hm)
    have h3 : (2 * |cs ab b| / mesh ℓ i0) * (mesh ℓ i0 / 2) = |cs ab b| := by
      calc (2 * |cs ab b| / mesh ℓ i0) * (mesh ℓ i0 / 2)
          = (2 * |cs ab b| / mesh ℓ i0) * mesh ℓ i0 / 2 := (mul_div_assoc _ _ _).symm
        _ = (2 * |cs ab b|) / 2 := by rw [div_mul_cancel₀ _ (ne_of_gt hm)]
        _ = |cs ab b| := by ring
    calc qfun ab b x
        = (2 * |cs ab b| / mesh ℓ i0) *
            max 0 (mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * mesh ℓ i0|) := rfl
      _ ≤ (2 * |cs ab b| / mesh ℓ i0) * (mesh ℓ i0 / 2) :=
            mul_le_mul_of_nonneg_left h1 h2
      _ = |cs ab b| := h3
  have hcand_le : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ),
      qfun ab b x - mfun ab b x ≤ A := by
    intro ab b x
    have h1 : qfun ab b x ≤ |cs ab b| := hq_le ab b x
    have h2 : |cs ab b| ≤ A := hc (cell b ab)
    have h3 : 0 ≤ mfun ab b x := hmf_nonneg ab b x
    linarith
  have hR_cell : ∀ (ab : TB) (x : Fin d → ℝ),
      (∀ k : TI, ((ab k : ℝ) * mesh ℓ k.1) ≤ x k.1) → Rfun ab x = 0 := by
    intro ab x hx
    show (∑ k : TI, (A / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0) = 0
    exact Finset.sum_eq_zero (fun k _ => by
      rw [max_eq_right (by linarith [hx k]), mul_zero])
  have hmf_cell : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ),
      (∀ k : TI, ((ab k : ℝ) * mesh ℓ k.1) ≤ x k.1) → mfun ab b x = 0 := by
    intro ab b x hx
    show (∑ k : TI, (|cs ab b| / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0) = 0
    exact Finset.sum_eq_zero (fun k _ => by
      rw [max_eq_right (by linarith [hx k]), mul_zero])
  have hxlo : ∀ k : TI, ((ab k : ℝ) * mesh ℓ k.1) ≤ x k.1 := fun k => (hx2 k).1
  have hxhi : ∀ k : TI, x k.1 ≤ ((ab k : ℝ) + 1) * mesh ℓ k.1 := fun k => (hx2 k).2
  have hR_here : Rfun ab x = 0 := hR_cell ab x hxlo
  have hmf_here : ∀ b : Fin Kp, mfun ab b x = 0 := fun b => hmf_cell ab b x hxlo
  have hstep : ∀ (ab' : TB) (r : TI), (ab r : ℕ) + 2 ≤ (ab' r : ℕ) →
      x r.1 ≤ ((ab' r : ℝ) - 1) * mesh ℓ r.1 := by
    intro ab' r hr
    have hm : (0 : ℝ) < mesh ℓ r.1 := hmesh_pos r.1
    have hcast : ((ab r : ℕ) : ℝ) + 2 ≤ ((ab' r : ℕ) : ℝ) := by exact_mod_cast hr
    have h2 : ((ab r : ℝ) + 1) ≤ ((ab' r : ℝ) - 1) := by linarith [hcast]
    calc x r.1 ≤ ((ab r : ℝ) + 1) * mesh ℓ r.1 := hxhi r
      _ ≤ ((ab' r : ℝ) - 1) * mesh ℓ r.1 := mul_le_mul_of_nonneg_right h2 (le_of_lt hm)
  have hterm_kill : ∀ (ab' : TB) (r : TI), (ab r : ℕ) + 2 ≤ (ab' r : ℕ) →
      mesh ℓ r.1 ≤ max ((ab' r : ℝ) * mesh ℓ r.1 - x r.1) 0 := by
    intro ab' r hr
    have h := hstep ab' r hr
    have hval : ((ab' r : ℝ) - 1) * mesh ℓ r.1
        = (ab' r : ℝ) * mesh ℓ r.1 - mesh ℓ r.1 := by ring
    have hgoal : mesh ℓ r.1 ≤ (ab' r : ℝ) * mesh ℓ r.1 - x r.1 := by linarith [h, hval]
    exact le_trans hgoal (le_max_left _ _)
  have hR_kill : ∀ (ab' : TB) (r : TI), (ab r : ℕ) + 2 ≤ (ab' r : ℕ) → A ≤ Rfun ab' x := by
    intro ab' r hr
    have hm : (0 : ℝ) < mesh ℓ r.1 := hmesh_pos r.1
    have hc1 : (0 : ℝ) ≤ A / mesh ℓ r.1 := div_nonneg hA (le_of_lt hm)
    have key : (A / mesh ℓ r.1) * mesh ℓ r.1 ≤
        (A / mesh ℓ r.1) * max ((ab' r : ℝ) * mesh ℓ r.1 - x r.1) 0 :=
      mul_le_mul_of_nonneg_left (hterm_kill ab' r hr) hc1
    have hAeq : (A / mesh ℓ r.1) * mesh ℓ r.1 = A := div_mul_cancel₀ A (ne_of_gt hm)
    have hle : (A / mesh ℓ r.1) * max ((ab' r : ℝ) * mesh ℓ r.1 - x r.1) 0 ≤ Rfun ab' x := by
      show _ ≤ ∑ k : TI,
        (A / mesh ℓ k.1) * max ((ab' k : ℝ) * mesh ℓ k.1 - x k.1) 0
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun k : TI => (A / mesh ℓ k.1) * max ((ab' k : ℝ) * mesh ℓ k.1 - x k.1) 0)
        (fun i _ => mul_nonneg (div_nonneg hA (le_of_lt (hmesh_pos i.1))) (le_max_right _ _))
        (Finset.mem_univ r)
    rw [← hAeq]
    exact le_trans key hle
  have hmf_kill : ∀ (ab' : TB) (b : Fin Kp) (r : TI),
      (ab r : ℕ) + 2 ≤ (ab' r : ℕ) → |cs ab' b| ≤ mfun ab' b x := by
    intro ab' b r hr
    have hm : (0 : ℝ) < mesh ℓ r.1 := hmesh_pos r.1
    have hc1 : (0 : ℝ) ≤ |cs ab' b| / mesh ℓ r.1 := div_nonneg (abs_nonneg _) (le_of_lt hm)
    have key := mul_le_mul_of_nonneg_left (hterm_kill ab' r hr) hc1
    have hAeq : (|cs ab' b| / mesh ℓ r.1) * mesh ℓ r.1 = |cs ab' b| :=
      div_mul_cancel₀ _ (ne_of_gt hm)
    have hle : (|cs ab' b| / mesh ℓ r.1) * max ((ab' r : ℝ) * mesh ℓ r.1 - x r.1) 0
        ≤ mfun ab' b x := by
      show _ ≤ ∑ k : TI,
        (|cs ab' b| / mesh ℓ k.1) * max ((ab' k : ℝ) * mesh ℓ k.1 - x k.1) 0
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun k : TI =>
          (|cs ab' b| / mesh ℓ k.1) * max ((ab' k : ℝ) * mesh ℓ k.1 - x k.1) 0)
        (fun i _ => mul_nonneg (div_nonneg (abs_nonneg _) (le_of_lt (hmesh_pos i.1)))
          (le_max_right _ _))
        (Finset.mem_univ r)
    rw [← hAeq]
    exact le_trans key hle
  have hcand_zero : ∀ (ab' : TB) (b : Fin Kp) (r : TI),
      (ab r : ℕ) + 2 ≤ (ab' r : ℕ) → qfun ab' b x - mfun ab' b x ≤ 0 := by
    intro ab' b r hr
    have h1 : qfun ab' b x ≤ |cs ab' b| := hq_le ab' b x
    have h2 : |cs ab' b| ≤ mfun ab' b x := hmf_kill ab' b r hr
    linarith
  let stepList : ℕ → List (ℕ × Option (Fin Kp)) := fun i =>
    (i, none) :: (List.finRange Kp).map (fun b => (i, some b))
  let blk : St × St → ℕ → St × St := fun st m => (stepList m).foldl oneStep st
  let G : ℕ → St × St := fun m => (List.range m).foldl blk init
  have honeStep_none : ∀ (m : ℕ) (st : St × St),
      oneStep st (m, none) = (reset st.1 (dec m), reset st.2 (dec m)) := fun m st => rfl
  have hblk_unfold : ∀ (m : ℕ) (st : St × St),
      blk st m = (List.finRange Kp).foldl (fun st b => oneStep st (m, some b))
        (reset st.1 (dec m), reset st.2 (dec m)) := by
    intro m st
    simp only [blk, stepList, List.foldl_cons, List.foldl_map, honeStep_none]
  have foldl_flatMap : ∀ (l : List ℕ) (a : St × St),
      (l.flatMap stepList).foldl oneStep a = l.foldl blk a := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons i l ih =>
      intro a
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, blk]
      exact ih _
  have hG_succ : ∀ m : ℕ, G (m+1) = blk (G m) m := by
    intro m
    show (List.range (m+1)).foldl blk init = blk ((List.range m).foldl blk init) m
    rw [List.range_succ, List.foldl_append]
    rfl
  have hPterm : Pterm = (G Nblk).1 := by
    show (((List.range Nblk).flatMap stepList).foldl oneStep init).1
      = ((List.range Nblk).foldl blk init).1
    exact congrArg Prod.fst (foldl_flatMap (List.range Nblk) init)
  have hNterm : Nterm = (G Nblk).2 := by
    show (((List.range Nblk).flatMap stepList).foldl oneStep init).2
      = ((List.range Nblk).foldl blk init).2
    exact congrArg Prod.snd (foldl_flatMap (List.range Nblk) init)
  have hcardT : Fintype.card TB = Nblk := by
    show Fintype.card ((k : TI) → Fin (levK ℓ k.1)) = ∏ k : TI, levK ℓ k.1
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl (fun k _ => Fintype.card_fin (levK ℓ k.1))
  have hmono : ∀ i j : ℕ, i < Nblk → j < Nblk → i < j →
      ∃ r : TI, (dec i r : ℕ) < (dec j r : ℕ) :=
    statopia_math_node_1318490083_25ca0857 d hd ℓ
  have hinj : ∀ i j : ℕ, i < Nblk → j < Nblk → dec i = dec j → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨r, hr⟩ := hmono i j hi hj hlt
      rw [heq] at hr
      exact absurd hr (lt_irrefl _)
    · obtain ⟨r, hr⟩ := hmono j i hj hi hlt
      rw [heq] at hr
      exact absurd hr (lt_irrefl _)
  have hsurj : ∀ ab : TB, ∃ i : Fin Nblk, dec i.1 = ab := by
    intro ab
    have hbij : Function.Bijective (fun i : Fin Nblk => dec i.1) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · intro i j hij
        exact Fin.ext (hinj i.1 j.1 i.2 j.2 hij)
      · show Fintype.card (Fin Nblk) = Fintype.card TB
        rw [Fintype.card_fin, hcardT]
    exact hbij.2 ab
  let idx : TB → ℕ := fun ab => (Classical.choose (hsurj ab)).1
  have hidx_lt : ∀ ab : TB, idx ab < Nblk := fun ab => (Classical.choose (hsurj ab)).2
  have hidx_dec : ∀ ab : TB, dec (idx ab) = ab := fun ab => Classical.choose_spec (hsurj ab)
  have hidx_unique : ∀ (ab : TB) (j : ℕ), j < Nblk → dec j = ab → j = idx ab := by
    intro ab j hj hdec
    exact hinj j (idx ab) hj (hidx_lt ab) (by rw [hdec, hidx_dec])
  have hlater : ∀ (ab ab' : TB) (m : ℕ), m < Nblk → idx ab < m → chi ab = chi ab' →
      dec m = ab' → ∃ r : TI, (ab r : ℕ) + 2 ≤ (ab' r : ℕ) := by
    intro ab ab' m hm hlt hchi hdec
    obtain ⟨r, hr⟩ := hmono (idx ab) m (hidx_lt ab) hm hlt
    rw [hidx_dec ab, hdec] at hr
    refine ⟨r, ?_⟩
    have hpar : (ab r : ℕ) % 2 = (ab' r : ℕ) % 2 := by
      have h2 := congrArg (fun (e : Eta) => (e r : ℕ)) hchi
      simpa [chi] using h2
    omega
  have htentG := fun (a : Fin Kp) =>
    statopia_math_node_4105825865_994503f7 d (by omega) ℓ i0 a
  have hcoord : ∀ (a : Fin Kp), nodeCoord ℓ i0 a DiffSign.zero = ((a : ℝ) + 1 / 2) * mesh ℓ i0 :=
    fun a => rfl
  have htent_id : ∀ (a : Fin Kp) (y : ℝ),
      tent ℓ i0 a y = max 0 (mesh ℓ i0 / 2 - |y - ((a : ℝ) + 1 / 2) * mesh ℓ i0|) := by
    intro a y
    rw [(htentG a).2.1 y, hcoord a]
  have htent_nonneg : ∀ (a : Fin Kp) (y : ℝ), 0 ≤ tent ℓ i0 a y :=
    fun a => (htentG a).2.2.2.2.2.1
  have htent_le : ∀ (a : Fin Kp) (y : ℝ), tent ℓ i0 a y ≤ mesh ℓ i0 / 2 := by
    intro a y
    rw [htent_id a y]
    exact max_le (by linarith [hmesh_pos i0])
      (by linarith [abs_nonneg (y - ((a : ℝ) + 1 / 2) * mesh ℓ i0)])
  have htent_unique : ∀ (y : ℝ) (b b' : Fin Kp),
      0 < tent ℓ i0 b y → 0 < tent ℓ i0 b' y → b = b' := by
    intro y b b' hb hb'
    exact (htentG ⟨0, hKpos i0⟩).2.2.2.2.2.2.2.2.2.1 y b b' hb hb'
  have hh2 : (0 : ℝ) < mesh ℓ i0 := hmesh_pos i0
  have hcoef : (2 * A / mesh ℓ i0) * (mesh ℓ i0 / 2) = A := by
    calc (2 * A / mesh ℓ i0) * (mesh ℓ i0 / 2)
        = (2 * A / mesh ℓ i0) * mesh ℓ i0 / 2 := (mul_div_assoc _ _ _).symm
      _ = (2 * A) / 2 := by rw [div_mul_cancel₀ _ (ne_of_gt hh2)]
      _ = A := by ring
  have hcoef0 : (0 : ℝ) ≤ 2 * A / mesh ℓ i0 := div_nonneg (by linarith) (le_of_lt hh2)
  have hsum_le_A : ∀ (lam : Fin Kp → ℝ), (∀ b, 0 ≤ lam b) →
      (∀ b, lam b ≤ 2 * A / mesh ℓ i0) → ∀ y : ℝ,
      (∑ b : Fin Kp, lam b * tent ℓ i0 b y) ≤ A := by
    intro lam hlam0 hlamA y
    by_cases hex : ∃ b : Fin Kp, 0 < tent ℓ i0 b y
    · obtain ⟨b₀, hb₀⟩ := hex
      have hsingle : ∀ b ∈ (Finset.univ : Finset (Fin Kp)), b ≠ b₀ →
          lam b * tent ℓ i0 b y = 0 := by
        intro b _ hb
        have hle0 : tent ℓ i0 b y ≤ 0 := by
          by_contra hpos
          exact hb (htent_unique y b b₀ (lt_of_not_ge hpos) hb₀)
        rw [le_antisymm hle0 (htent_nonneg b y), mul_zero]
      rw [Finset.sum_eq_single (f := fun b : Fin Kp => lam b * tent ℓ i0 b y) (a := b₀)
        hsingle (fun h => absurd (Finset.mem_univ b₀) h)]
      calc lam b₀ * tent ℓ i0 b₀ y
          ≤ (2 * A / mesh ℓ i0) * (mesh ℓ i0 / 2) :=
            mul_le_mul (hlamA b₀) (htent_le b₀ y) (htent_nonneg b₀ y) hcoef0
        _ = A := hcoef
    · push_neg at hex
      have hzero : ∀ b : Fin Kp, lam b * tent ℓ i0 b y = 0 := by
        intro b
        rw [le_antisymm (hex b) (htent_nonneg b y), mul_zero]
      rw [Finset.sum_eq_zero (f := fun b : Fin Kp => lam b * tent ℓ i0 b y)
        (fun b _ => hzero b)]
      linarith
  have hlam_le : ∀ (ab' : TB) (b : Fin Kp),
      max (2 * cs ab' b / mesh ℓ i0) 0 ≤ 2 * A / mesh ℓ i0 := by
    intro ab' b
    refine max_le ?_ hcoef0
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hh2)
    linarith [hc (cell b ab'), le_abs_self (cs ab' b)]
  have hlamN_le : ∀ (ab' : TB) (b : Fin Kp),
      max (-(2 * cs ab' b / mesh ℓ i0)) 0 ≤ 2 * A / mesh ℓ i0 := by
    intro ab' b
    refine max_le ?_ hcoef0
    have h3 : -(2 * cs ab' b / mesh ℓ i0) = 2 * (-(cs ab' b)) / mesh ℓ i0 := by ring
    rw [h3]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hh2)
    linarith [hc (cell b ab'), neg_abs_le (cs ab' b)]
  have hPprof_le : ∀ (ab' : TB) (y : ℝ), Pprof ab' y ≤ A := by
    intro ab' y
    exact hsum_le_A (fun b => max (2 * cs ab' b / mesh ℓ i0) 0)
      (fun b => le_max_right _ _) (hlam_le ab') y
  have hNprof_le : ∀ (ab' : TB) (y : ℝ), Nprof ab' y ≤ A := by
    intro ab' y
    exact hsum_le_A (fun b => max (-(2 * cs ab' b / mesh ℓ i0)) 0)
      (fun b => le_max_right _ _) (hlamN_le ab') y
  have hfold_up : ∀ (G : Fin Kp → ℝ) (l : List (Fin Kp)) (a v : ℝ), a ≤ v →
      (∀ b ∈ l, G b ≤ v) → l.foldl (fun a b => max a (G b)) a ≤ v := by
    intro G l
    induction l with
    | nil => intro a v hav _; exact hav
    | cons b l ih =>
      intro a v hav hb
      rw [List.foldl_cons]
      exact ih (max a (G b)) v (max_le hav (hb b (by simp))) (fun x hx => hb x (by simp [hx]))
  have hfold_low : ∀ (G : Fin Kp → ℝ) (l : List (Fin Kp)) (a : ℝ),
      a ≤ l.foldl (fun a b => max a (G b)) a := by
    intro G l
    induction l with
    | nil => intro a; exact le_refl a
    | cons b l ih =>
      intro a
      rw [List.foldl_cons]
      exact le_trans (le_max_left _ _) (ih (max a (G b)))
  have hfold_mem : ∀ (G : Fin Kp → ℝ) (l : List (Fin Kp)) (a v : ℝ),
      (∃ b ∈ l, v ≤ G b) → v ≤ l.foldl (fun a b => max a (G b)) a := by
    intro G l
    induction l with
    | nil => intro a v h; obtain ⟨b, hb, _⟩ := h; simp at hb
    | cons c l ih =>
      intro a v h
      obtain ⟨b, hb, hvb⟩ := h
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact le_trans hvb (le_trans (le_max_right _ _) (hfold_low G l (max a (G b))))
      · exact ih (max a (G c)) v ⟨b, hb', hvb⟩
  have hinsP_step : ∀ (P : St) (b : Fin Kp), 0 ≤ P x (chi ab) →
      insP P ab b x (chi ab) = max (P x (chi ab))
        (max (2 * cs ab b / mesh ℓ i0) 0 * tent ℓ i0 b (x i0)) := by
    intro P b hP
    by_cases hcs : 0 ≤ cs ab b
    · have hcs2 : (0 : ℝ) ≤ 2 * cs ab b / mesh ℓ i0 := div_nonneg (by linarith) (le_of_lt hh2)
      have hq : qfun ab b x = (2 * cs ab b / mesh ℓ i0) * tent ℓ i0 b (x i0) := by
        simp only [qfun]
        rw [abs_of_nonneg hcs, ← htent_id b (x i0)]
      have hcand : qfun ab b x - mfun ab b x
          = (2 * cs ab b / mesh ℓ i0) * tent ℓ i0 b (x i0) := by
        rw [hq, hmf_here b, sub_zero]
      have hone : insP P ab b x (chi ab)
          = max (P x (chi ab)) (qfun ab b x - mfun ab b x) := by
        simp only [insP]
        rw [if_pos hcs]
        simp
      rw [hone, hcand, max_eq_left hcs2]
    · have hone : insP P ab b x (chi ab) = P x (chi ab) := by
        simp only [insP]
        rw [if_neg hcs]
        simp

      rw [hone]
      have hneg : 2 * cs ab b / mesh ℓ i0 ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hh2)
      have hz : max (2 * cs ab b / mesh ℓ i0) 0 = 0 := max_eq_right hneg
      rw [hz, zero_mul, max_eq_left hP]
  have hfold_state_P : ∀ (l : List (Fin Kp)) (P : St) (Q : ℝ), 0 ≤ Q → P x (chi ab) = Q →
      ((l.foldl (fun P b => insP P ab b) P) x (chi ab))
        = l.foldl
            (fun a b => max a (max (2 * cs ab b / mesh ℓ i0) 0 * tent ℓ i0 b (x i0))) Q := by
    intro l
    induction l with
    | nil => intro P Q _ hPQ; exact hPQ
    | cons b l ih =>
      intro P Q hQ hPQ
      rw [List.foldl_cons, List.foldl_cons]
      have hQ0 : 0 ≤ P x (chi ab) := by rw [hPQ]; exact hQ
      have hstep : (insP P ab b) x (chi ab)
          = max (P x (chi ab))
              (max (2 * cs ab b / mesh ℓ i0) 0 * tent ℓ i0 b (x i0)) :=
        hinsP_step P b hQ0
      rw [ih (insP P ab b)
        (max (P x (chi ab)) (max (2 * cs ab b / mesh ℓ i0) 0 * tent ℓ i0 b (x i0)))
        (le_trans hQ0 (le_max_left _ _)) hstep, ← hPQ]
  have hfold_fst : ∀ (m : ℕ) (l : List (Fin Kp)) (s : St × St),
      (l.foldl (fun st b => oneStep st (m, some b)) s).1
        = l.foldl (fun P b => insP P (dec m) b) s.1 := by
    intro m l
    induction l with
    | nil => intro s; rfl
    | cons b l ih =>
      intro s
      rw [List.foldl_cons, List.foldl_cons]
      exact ih _
  have hfold_snd : ∀ (m : ℕ) (l : List (Fin Kp)) (s : St × St),
      (l.foldl (fun st b => oneStep st (m, some b)) s).2
        = l.foldl (fun N b => insN N (dec m) b) s.2 := by
    intro m l
    induction l with
    | nil => intro s; rfl
    | cons b l ih =>
      intro s
      rw [List.foldl_cons, List.foldl_cons]
      exact ih _
  have hfold_eq_sum : ∀ (G : Fin Kp → ℝ), (∀ b, 0 ≤ G b) →
      (∀ b b' : Fin Kp, 0 < G b → 0 < G b' → b = b') →
      (List.finRange Kp).foldl (fun a b => max a (G b)) 0 = ∑ b : Fin Kp, G b := by
    intro G hG0 huniq
    by_cases hex : ∃ b : Fin Kp, 0 < G b
    · obtain ⟨b₀, hb₀⟩ := hex
      have hother : ∀ b : Fin Kp, b ≠ b₀ → G b = 0 := by
        intro b hb
        by_contra hne
        have hpos : 0 < G b := lt_of_le_of_ne (hG0 b) (Ne.symm hne)
        exact hb (huniq b b₀ hpos hb₀)
      have hS : (∑ b : Fin Kp, G b) = G b₀ :=
        Finset.sum_eq_single (f := G) (a := b₀) (fun b _ hb => hother b hb)
          (fun h => absurd (Finset.mem_univ b₀) h)
      rw [hS]
      refine le_antisymm ?_ ?_
      · refine hfold_up G (List.finRange Kp) 0 (G b₀) (hG0 b₀) ?_
        intro b _
        rcases eq_or_ne b b₀ with rfl | hb
        · exact le_refl _
        · rw [hother b hb]; exact hG0 b₀
      · refine hfold_mem G (List.finRange Kp) 0 (G b₀) ⟨b₀, ?_, le_refl _⟩
        simp
    · push_neg at hex
      have hzero : ∀ b : Fin Kp, G b = 0 := fun b => le_antisymm (hex b) (hG0 b)
      have hS : (∑ b : Fin Kp, G b) = 0 := Finset.sum_eq_zero (f := G) (fun b _ => hzero b)
      rw [hS]
      refine le_antisymm ?_ ?_
      · refine hfold_up G (List.finRange Kp) 0 0 (le_refl 0) ?_
        intro b _; rw [hzero b]
      · exact hfold_low G (List.finRange Kp) 0
  have hreset_self : ∀ (P : St) (Q : TB), reset P Q x (chi Q) = min (P x (chi Q)) (Rfun Q x) := by
    intro P Q
    dsimp only [reset]
    exact if_pos rfl
  have hblk_self_P : ∀ (st : St × St), 0 ≤ st.1 x (chi ab) →
      (blk st (idx ab)).1 x (chi ab) = Pprof ab (x i0) := by
    intro st hst
    have h1 : (blk st (idx ab)).1
        = (List.finRange Kp).foldl (fun P b => insP P (dec (idx ab)) b)
            (reset st.1 (dec (idx ab))) := by
      rw [hblk_unfold]
      exact hfold_fst (idx ab) (List.finRange Kp)
        (reset st.1 (dec (idx ab)), reset st.2 (dec (idx ab)))
    rw [h1, hidx_dec]
    have h2 : (reset st.1 ab) x (chi ab) = 0 := by
      rw [hreset_self, hR_here]
      exact min_eq_right hst
    have h3 := hfold_state_P (List.finRange Kp) (reset st.1 ab) 0 (le_refl 0) h2
    rw [h3]
    refine hfold_eq_sum (fun b => max (2 * cs ab b / mesh ℓ i0) 0 * tent ℓ i0 b (x i0)) ?_ ?_
    · intro b
      exact mul_nonneg (le_max_right _ _) (htent_nonneg b (x i0))
    · intro b b' hb hb'
      change 0 < max (2 * cs ab b / mesh ℓ i0) 0 * tent ℓ i0 b (x i0) at hb
      change 0 < max (2 * cs ab b' / mesh ℓ i0) 0 * tent ℓ i0 b' (x i0) at hb'
      refine htent_unique (x i0) b b' ?_ ?_
      · by_contra hle
        have hz : tent ℓ i0 b (x i0) = 0 :=
          le_antisymm (le_of_not_gt hle) (htent_nonneg b (x i0))
        rw [hz, mul_zero] at hb
        exact absurd hb (lt_irrefl 0)
      · by_contra hle
        have hz : tent ℓ i0 b' (x i0) = 0 :=
          le_antisymm (le_of_not_gt hle) (htent_nonneg b' (x i0))
        rw [hz, mul_zero] at hb'
        exact absurd hb' (lt_irrefl 0)
  have hinsN_step : ∀ (P : St) (b : Fin Kp), 0 ≤ P x (chi ab) →
      insN P ab b x (chi ab) = max (P x (chi ab))
        (max (-(2 * cs ab b / mesh ℓ i0)) 0 * tent ℓ i0 b (x i0)) := by
    intro P b hP
    by_cases hcs : cs ab b < 0
    · have hcs2 : (0 : ℝ) ≤ -(2 * cs ab b / mesh ℓ i0) := by
        have h3 : -(2 * cs ab b / mesh ℓ i0) = 2 * (-(cs ab b)) / mesh ℓ i0 := by ring
        rw [h3]
        exact div_nonneg (by linarith) (le_of_lt hh2)
      have hq : qfun ab b x = (-(2 * cs ab b / mesh ℓ i0)) * tent ℓ i0 b (x i0) := by
        simp only [qfun]
        rw [abs_of_neg hcs]
        rw [show 2 * -cs ab b / mesh ℓ i0 = -(2 * cs ab b / mesh ℓ i0) by ring]
        rw [← htent_id b (x i0)]
      have hcand : qfun ab b x - mfun ab b x
          = (-(2 * cs ab b / mesh ℓ i0)) * tent ℓ i0 b (x i0) := by
        rw [hq, hmf_here b, sub_zero]
      have hone : insN P ab b x (chi ab)
          = max (P x (chi ab)) (qfun ab b x - mfun ab b x) := by
        simp only [insN]
        rw [if_pos hcs]
        simp
      rw [hone, hcand, max_eq_left hcs2]
    · have hone : insN P ab b x (chi ab) = P x (chi ab) := by
        simp only [insN]
        rw [if_neg hcs]
        simp
      rw [hone]
      have hneg : -(2 * cs ab b / mesh ℓ i0) ≤ 0 := by
        have h3 : -(2 * cs ab b / mesh ℓ i0) = 2 * (-(cs ab b)) / mesh ℓ i0 := by ring
        rw [h3]
        refine div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hh2)
      have hz : max (-(2 * cs ab b / mesh ℓ i0)) 0 = 0 := max_eq_right hneg
      rw [hz, zero_mul, max_eq_left hP]
  have hfold_state_N : ∀ (l : List (Fin Kp)) (P : St) (Q : ℝ), 0 ≤ Q → P x (chi ab) = Q →
      ((l.foldl (fun P b => insN P ab b) P) x (chi ab))
        = l.foldl
            (fun a b => max a (max (-(2 * cs ab b / mesh ℓ i0)) 0 * tent ℓ i0 b (x i0))) Q := by
    intro l
    induction l with
    | nil => intro P Q _ hPQ; exact hPQ
    | cons b l ih =>
      intro P Q hQ hPQ
      rw [List.foldl_cons, List.foldl_cons]
      have hQ0 : 0 ≤ P x (chi ab) := by rw [hPQ]; exact hQ
      have hstep : (insN P ab b) x (chi ab)
          = max (P x (chi ab))
              (max (-(2 * cs ab b / mesh ℓ i0)) 0 * tent ℓ i0 b (x i0)) :=
        hinsN_step P b hQ0
      rw [ih (insN P ab b)
        (max (P x (chi ab)) (max (-(2 * cs ab b / mesh ℓ i0)) 0 * tent ℓ i0 b (x i0)))
        (le_trans hQ0 (le_max_left _ _)) hstep, ← hPQ]
  have hblk_self_N : ∀ (st : St × St), 0 ≤ st.2 x (chi ab) →
      (blk st (idx ab)).2 x (chi ab) = Nprof ab (x i0) := by
    intro st hst
    have h1 : (blk st (idx ab)).2
        = (List.finRange Kp).foldl (fun N b => insN N (dec (idx ab)) b)
            (reset st.2 (dec (idx ab))) := by
      rw [hblk_unfold]
      exact hfold_snd (idx ab) (List.finRange Kp)
        (reset st.1 (dec (idx ab)), reset st.2 (dec (idx ab)))
    rw [h1, hidx_dec]
    have h2 : (reset st.2 ab) x (chi ab) = 0 := by
      rw [hreset_self, hR_here]
      exact min_eq_right hst
    have h3 := hfold_state_N (List.finRange Kp) (reset st.2 ab) 0 (le_refl 0) h2
    rw [h3]
    refine hfold_eq_sum (fun b => max (-(2 * cs ab b / mesh ℓ i0)) 0 * tent ℓ i0 b (x i0)) ?_ ?_
    · intro b
      exact mul_nonneg (le_max_right _ _) (htent_nonneg b (x i0))
    · intro b b' hb hb'
      change 0 < max (-(2 * cs ab b / mesh ℓ i0)) 0 * tent ℓ i0 b (x i0) at hb
      change 0 < max (-(2 * cs ab b' / mesh ℓ i0)) 0 * tent ℓ i0 b' (x i0) at hb'
      refine htent_unique (x i0) b b' ?_ ?_
      · by_contra hle
        have hz : tent ℓ i0 b (x i0) = 0 :=
          le_antisymm (le_of_not_gt hle) (htent_nonneg b (x i0))
        rw [hz, mul_zero] at hb
        exact absurd hb (lt_irrefl 0)
      · by_contra hle
        have hz : tent ℓ i0 b' (x i0) = 0 :=
          le_antisymm (le_of_not_gt hle) (htent_nonneg b' (x i0))
        rw [hz, mul_zero] at hb'
        exact absurd hb' (lt_irrefl 0)
  have hprofP_nonneg : ∀ (ab' : TB) (y : ℝ), 0 ≤ Pprof ab' y := by
    intro ab' y
    show 0 ≤ ∑ b : Fin Kp, max (2 * cs ab' b / mesh ℓ i0) 0 * tent ℓ i0 b y
    exact Finset.sum_nonneg (fun b _ => mul_nonneg (le_max_right _ _) (htent_nonneg b y))
  have hprofN_nonneg : ∀ (ab' : TB) (y : ℝ), 0 ≤ Nprof ab' y := by
    intro ab' y
    show 0 ≤ ∑ b : Fin Kp, max (-(2 * cs ab' b / mesh ℓ i0)) 0 * tent ℓ i0 b y
    exact Finset.sum_nonneg (fun b _ => mul_nonneg (le_max_right _ _) (htent_nonneg b y))
  have hreset_bnd : ∀ (P : St) (Q : TB), 0 ≤ P x (chi ab) → P x (chi ab) ≤ A →
      0 ≤ reset P Q x (chi ab) ∧ reset P Q x (chi ab) ≤ A := by
    intro P Q h0 h1
    by_cases hq : chi ab = chi Q
    · have hv : reset P Q x (chi ab) = min (P x (chi ab)) (Rfun Q x) := by
        dsimp only [reset]
        exact if_pos hq
      rw [hv]
      exact ⟨le_min h0 (hR_nonneg Q x), le_trans (min_le_left _ _) h1⟩
    · have hv : reset P Q x (chi ab) = P x (chi ab) := by
        dsimp only [reset]
        exact if_neg hq
      rw [hv]
      exact ⟨h0, h1⟩
  have hinsP_bnd : ∀ (P : St) (Q : TB) (b : Fin Kp), 0 ≤ P x (chi ab) → P x (chi ab) ≤ A →
      0 ≤ insP P Q b x (chi ab) ∧ insP P Q b x (chi ab) ≤ A := by
    intro P Q b h0 h1
    by_cases hq : chi ab = chi Q
    · by_cases hc : 0 ≤ cs Q b
      · have hv : insP P Q b x (chi ab) = max (P x (chi ab)) (qfun Q b x - mfun Q b x) := by
          simp only [insP]
          rw [if_pos hq, if_pos hc]
        rw [hv]
        exact ⟨le_trans h0 (le_max_left _ _), max_le h1 (hcand_le Q b x)⟩
      · have hv : insP P Q b x (chi ab) = P x (chi ab) := by
          simp only [insP]
          rw [if_pos hq, if_neg hc]
        rw [hv]
        exact ⟨h0, h1⟩
    · have hv : insP P Q b x (chi ab) = P x (chi ab) := by
        simp only [insP]
        rw [if_neg hq]
      rw [hv]
      exact ⟨h0, h1⟩
  have hinsN_bnd : ∀ (P : St) (Q : TB) (b : Fin Kp), 0 ≤ P x (chi ab) → P x (chi ab) ≤ A →
      0 ≤ insN P Q b x (chi ab) ∧ insN P Q b x (chi ab) ≤ A := by
    intro P Q b h0 h1
    by_cases hq : chi ab = chi Q
    · by_cases hc : cs Q b < 0
      · have hv : insN P Q b x (chi ab) = max (P x (chi ab)) (qfun Q b x - mfun Q b x) := by
          simp only [insN]
          rw [if_pos hq, if_pos hc]
        rw [hv]
        exact ⟨le_trans h0 (le_max_left _ _), max_le h1 (hcand_le Q b x)⟩
      · have hv : insN P Q b x (chi ab) = P x (chi ab) := by
          simp only [insN]
          rw [if_pos hq, if_neg hc]
        rw [hv]
        exact ⟨h0, h1⟩
    · have hv : insN P Q b x (chi ab) = P x (chi ab) := by
        simp only [insN]
        rw [if_neg hq]
      rw [hv]
      exact ⟨h0, h1⟩
  have hfoldP_bnd : ∀ (m : ℕ) (l : List (Fin Kp)) (P : St),
      0 ≤ P x (chi ab) → P x (chi ab) ≤ A →
      0 ≤ (l.foldl (fun P b => insP P (dec m) b) P) x (chi ab) ∧
        (l.foldl (fun P b => insP P (dec m) b) P) x (chi ab) ≤ A := by
    intro m l
    induction l with
    | nil => intro P h0 h1; exact ⟨h0, h1⟩
    | cons b l ih =>
      intro P h0 h1
      rw [List.foldl_cons]
      exact ih (insP P (dec m) b) (hinsP_bnd P (dec m) b h0 h1).1
        (hinsP_bnd P (dec m) b h0 h1).2
  have hfoldN_bnd : ∀ (m : ℕ) (l : List (Fin Kp)) (P : St),
      0 ≤ P x (chi ab) → P x (chi ab) ≤ A →
      0 ≤ (l.foldl (fun P b => insN P (dec m) b) P) x (chi ab) ∧
        (l.foldl (fun P b => insN P (dec m) b) P) x (chi ab) ≤ A := by
    intro m l
    induction l with
    | nil => intro P h0 h1; exact ⟨h0, h1⟩
    | cons b l ih =>
      intro P h0 h1
      rw [List.foldl_cons]
      exact ih (insN P (dec m) b) (hinsN_bnd P (dec m) b h0 h1).1
        (hinsN_bnd P (dec m) b h0 h1).2
  have hblk_bnd : ∀ (m : ℕ) (st : St × St), 0 ≤ st.1 x (chi ab) → st.1 x (chi ab) ≤ A →
      0 ≤ st.2 x (chi ab) → st.2 x (chi ab) ≤ A →
      0 ≤ (blk st m).1 x (chi ab) ∧ (blk st m).1 x (chi ab) ≤ A ∧
        0 ≤ (blk st m).2 x (chi ab) ∧ (blk st m).2 x (chi ab) ≤ A := by
    intro m st h0 h1 h2 h3
    have hp : (blk st m).1 x (chi ab)
        = ((List.finRange Kp).foldl (fun P b => insP P (dec m) b) (reset st.1 (dec m)))
            x (chi ab) := by
      rw [hblk_unfold]
      exact congrArg (fun P : St => P x (chi ab))
        (hfold_fst m (List.finRange Kp) (reset st.1 (dec m), reset st.2 (dec m)))
    have hn : (blk st m).2 x (chi ab)
        = ((List.finRange Kp).foldl (fun P b => insN P (dec m) b) (reset st.2 (dec m)))
            x (chi ab) := by
      rw [hblk_unfold]
      exact congrArg (fun P : St => P x (chi ab))
        (hfold_snd m (List.finRange Kp) (reset st.1 (dec m), reset st.2 (dec m)))
    have hr1 := hreset_bnd st.1 (dec m) h0 h1
    have hr2 := hreset_bnd st.2 (dec m) h2 h3
    have hp0 := hfoldP_bnd m (List.finRange Kp) (reset st.1 (dec m)) hr1.1 hr1.2
    have hn0 := hfoldN_bnd m (List.finRange Kp) (reset st.2 (dec m)) hr2.1 hr2.2
    rw [hp, hn]
    exact ⟨hp0.1, hp0.2, hn0.1, hn0.2⟩
  have hreset_other : ∀ (P : St) (Q : TB), chi ab ≠ chi Q → reset P Q x (chi ab) = P x (chi ab) := by
    intro P Q hq
    dsimp only [reset]
    exact if_neg hq
  have hinsP_other : ∀ (P : St) (Q : TB) (b : Fin Kp), chi ab ≠ chi Q →
      insP P Q b x (chi ab) = P x (chi ab) := by
    intro P Q b hq
    simp only [insP]
    rw [if_neg hq]
  have hinsN_other : ∀ (P : St) (Q : TB) (b : Fin Kp), chi ab ≠ chi Q →
      insN P Q b x (chi ab) = P x (chi ab) := by
    intro P Q b hq
    simp only [insN]
    rw [if_neg hq]
  have hfold_other_P : ∀ (m : ℕ) (l : List (Fin Kp)) (P : St), chi ab ≠ chi (dec m) →
      ((l.foldl (fun P b => insP P (dec m) b) P) x (chi ab)) = P x (chi ab) := by
    intro m l
    induction l with
    | nil => intro P _; rfl
    | cons b l ih =>
      intro P hq
      rw [List.foldl_cons, ih (insP P (dec m) b) hq, hinsP_other P (dec m) b hq]
  have hfold_other_N : ∀ (m : ℕ) (l : List (Fin Kp)) (P : St), chi ab ≠ chi (dec m) →
      ((l.foldl (fun P b => insN P (dec m) b) P) x (chi ab)) = P x (chi ab) := by
    intro m l
    induction l with
    | nil => intro P _; rfl
    | cons b l ih =>
      intro P hq
      rw [List.foldl_cons, ih (insN P (dec m) b) hq, hinsN_other P (dec m) b hq]
  have hblk_other_P : ∀ (m : ℕ) (st : St × St), chi ab ≠ chi (dec m) →
      (blk st m).1 x (chi ab) = st.1 x (chi ab) := by
    intro m st hq
    have hp : (blk st m).1 x (chi ab)
        = ((List.finRange Kp).foldl (fun P b => insP P (dec m) b) (reset st.1 (dec m)))
            x (chi ab) := by
      rw [hblk_unfold]
      exact congrArg (fun P : St => P x (chi ab))
        (hfold_fst m (List.finRange Kp) (reset st.1 (dec m), reset st.2 (dec m)))
    rw [hp, hfold_other_P m (List.finRange Kp) (reset st.1 (dec m)) hq,
      hreset_other st.1 (dec m) hq]
  have hblk_other_N : ∀ (m : ℕ) (st : St × St), chi ab ≠ chi (dec m) →
      (blk st m).2 x (chi ab) = st.2 x (chi ab) := by
    intro m st hq
    have hp : (blk st m).2 x (chi ab)
        = ((List.finRange Kp).foldl (fun P b => insN P (dec m) b) (reset st.2 (dec m)))
            x (chi ab) := by
      rw [hblk_unfold]
      exact congrArg (fun P : St => P x (chi ab))
        (hfold_snd m (List.finRange Kp) (reset st.1 (dec m), reset st.2 (dec m)))
    rw [hp, hfold_other_N m (List.finRange Kp) (reset st.2 (dec m)) hq,
      hreset_other st.2 (dec m) hq]
  have hreset_id : ∀ (P : St) (Q : TB), chi ab = chi Q → P x (chi ab) ≤ A → A ≤ Rfun Q x →
      reset P Q x (chi ab) = P x (chi ab) := by
    intro P Q hq h1 h2
    have hv : reset P Q x (chi ab) = min (P x (chi ab)) (Rfun Q x) := by
      dsimp only [reset]
      exact if_pos hq
    rw [hv]
    exact min_eq_left (le_trans h1 h2)
  have hinsP_id : ∀ (P : St) (Q : TB) (b : Fin Kp), chi ab = chi Q → 0 ≤ P x (chi ab) →
      qfun Q b x - mfun Q b x ≤ 0 → insP P Q b x (chi ab) = P x (chi ab) := by
    intro P Q b hq h0 hc
    by_cases hcs : 0 ≤ cs Q b
    · have hv : insP P Q b x (chi ab) = max (P x (chi ab)) (qfun Q b x - mfun Q b x) := by
        simp only [insP]
        rw [if_pos hq, if_pos hcs]
      rw [hv]
      exact max_eq_left (le_trans hc h0)
    · exact (show insP P Q b x (chi ab) = P x (chi ab) from by
        simp only [insP]
        rw [if_pos hq, if_neg hcs])
  have hinsN_id : ∀ (P : St) (Q : TB) (b : Fin Kp), chi ab = chi Q → 0 ≤ P x (chi ab) →
      qfun Q b x - mfun Q b x ≤ 0 → insN P Q b x (chi ab) = P x (chi ab) := by
    intro P Q b hq h0 hc
    by_cases hcs : cs Q b < 0
    · have hv : insN P Q b x (chi ab) = max (P x (chi ab)) (qfun Q b x - mfun Q b x) := by
        simp only [insN]
        rw [if_pos hq, if_pos hcs]
      rw [hv]
      exact max_eq_left (le_trans hc h0)
    · exact (show insN P Q b x (chi ab) = P x (chi ab) from by
        simp only [insN]
        rw [if_pos hq, if_neg hcs])
  have hfold_id_P : ∀ (m : ℕ) (l : List (Fin Kp)) (P : St), chi ab = chi (dec m) →
      0 ≤ P x (chi ab) → (∀ b : Fin Kp, qfun (dec m) b x - mfun (dec m) b x ≤ 0) →
      ((l.foldl (fun P b => insP P (dec m) b) P) x (chi ab)) = P x (chi ab) := by
    intro m l
    induction l with
    | nil => intro P _ _ _; rfl
    | cons b l ih =>
      intro P hq h0 hc
      rw [List.foldl_cons]
      have hstp := hinsP_id P (dec m) b hq h0 (hc b)
      rw [ih (insP P (dec m) b) hq (by rw [hstp]; exact h0) hc]
      exact hstp
  have hfold_id_N : ∀ (m : ℕ) (l : List (Fin Kp)) (P : St), chi ab = chi (dec m) →
      0 ≤ P x (chi ab) → (∀ b : Fin Kp, qfun (dec m) b x - mfun (dec m) b x ≤ 0) →
      ((l.foldl (fun P b => insN P (dec m) b) P) x (chi ab)) = P x (chi ab) := by
    intro m l
    induction l with
    | nil => intro P _ _ _; rfl
    | cons b l ih =>
      intro P hq h0 hc
      rw [List.foldl_cons]
      have hstp := hinsN_id P (dec m) b hq h0 (hc b)
      rw [ih (insN P (dec m) b) hq (by rw [hstp]; exact h0) hc]
      exact hstp
  have hblk_id_P : ∀ (m : ℕ) (st : St × St), m < Nblk → chi ab = chi (dec m) → idx ab < m →
      0 ≤ st.1 x (chi ab) → st.1 x (chi ab) ≤ A →
      (blk st m).1 x (chi ab) = st.1 x (chi ab) := by
    intro m st hm hq hidx h0 h1
    obtain ⟨r, hr⟩ := hlater ab (dec m) m hm hidx hq rfl
    have hR := hR_kill (dec m) r hr
    have hcz : ∀ b : Fin Kp, qfun (dec m) b x - mfun (dec m) b x ≤ 0 :=
      fun b => hcand_zero (dec m) b r hr
    have hr0 := hreset_bnd st.1 (dec m) h0 h1
    have hp : (blk st m).1 x (chi ab)
        = ((List.finRange Kp).foldl (fun P b => insP P (dec m) b) (reset st.1 (dec m)))
            x (chi ab) := by
      rw [hblk_unfold]
      exact congrArg (fun P : St => P x (chi ab))
        (hfold_fst m (List.finRange Kp) (reset st.1 (dec m), reset st.2 (dec m)))
    rw [hp, hfold_id_P m (List.finRange Kp) (reset st.1 (dec m)) hq hr0.1 hcz,
      hreset_id st.1 (dec m) hq h1 hR]
  have hblk_id_N : ∀ (m : ℕ) (st : St × St), m < Nblk → chi ab = chi (dec m) → idx ab < m →
      0 ≤ st.2 x (chi ab) → st.2 x (chi ab) ≤ A →
      (blk st m).2 x (chi ab) = st.2 x (chi ab) := by
    intro m st hm hq hidx h0 h1
    obtain ⟨r, hr⟩ := hlater ab (dec m) m hm hidx hq rfl
    have hR := hR_kill (dec m) r hr
    have hcz : ∀ b : Fin Kp, qfun (dec m) b x - mfun (dec m) b x ≤ 0 :=
      fun b => hcand_zero (dec m) b r hr
    have hr0 := hreset_bnd st.2 (dec m) h0 h1
    have hp : (blk st m).2 x (chi ab)
        = ((List.finRange Kp).foldl (fun P b => insN P (dec m) b) (reset st.2 (dec m)))
            x (chi ab) := by
      rw [hblk_unfold]
      exact congrArg (fun P : St => P x (chi ab))
        (hfold_snd m (List.finRange Kp) (reset st.1 (dec m), reset st.2 (dec m)))
    rw [hp, hfold_id_N m (List.finRange Kp) (reset st.2 (dec m)) hq hr0.1 hcz,
      hreset_id st.2 (dec m) hq h1 hR]
  have hmain : ∀ m : ℕ, m ≤ Nblk →
      0 ≤ (G m).1 x (chi ab) ∧ (G m).1 x (chi ab) ≤ A ∧
        0 ≤ (G m).2 x (chi ab) ∧ (G m).2 x (chi ab) ≤ A ∧
        (idx ab < m → (G m).1 x (chi ab) = Pprof ab (x i0)) ∧
        (idx ab < m → (G m).2 x (chi ab) = Nprof ab (x i0)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hG0 : G 0 = init := rfl
      rw [hG0]
      exact ⟨le_refl 0, hA, le_refl 0, hA, fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    | succ m ih =>
      intro hm1
      have hm : m < Nblk := by omega
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := ih (by omega)
      rw [hG_succ m]
      have hbnd := hblk_bnd m (G m) b0 b1 b2 b3
      refine ⟨hbnd.1, hbnd.2.1, hbnd.2.2.1, hbnd.2.2.2, ?_, ?_⟩
      · intro hidx
        by_cases hchi : chi ab = chi (dec m)
        · by_cases hlt : idx ab < m
          · rw [hblk_id_P m (G m) hm hchi hlt b0 b1]
            exact b4 hlt
          · have heq : idx ab = m := by omega
            exact heq ▸ hblk_self_P (G m) b0
        · have hlt : idx ab < m := by
            rcases Nat.lt_or_ge (idx ab) m with h | h
            · exact h
            · exfalso
              have heq : idx ab = m := by omega
              have hdec : dec m = ab := by rw [← heq]; exact hidx_dec ab
              exact hchi (by rw [hdec])
          rw [hblk_other_P m (G m) hchi]
          exact b4 hlt
      · intro hidx
        by_cases hchi : chi ab = chi (dec m)
        · by_cases hlt : idx ab < m
          · rw [hblk_id_N m (G m) hm hchi hlt b2 b3]
            exact b5 hlt
          · have heq : idx ab = m := by omega
            exact heq ▸ hblk_self_N (G m) b2
        · have hlt : idx ab < m := by
            rcases Nat.lt_or_ge (idx ab) m with h | h
            · exact h
            · exfalso
              have heq : idx ab = m := by omega
              have hdec : dec m = ab := by rw [← heq]; exact hidx_dec ab
              exact hchi (by rw [hdec])
          rw [hblk_other_N m (G m) hchi]
          exact b5 hlt
  obtain ⟨-, -, -, -, hfinP, hfinN⟩ := hmain Nblk (le_refl Nblk)
  refine ⟨?_, ?_⟩
  · rw [hPterm]
    exact hfinP (hidx_lt ab)
  · rw [hNterm]
    exact hfinN (hidx_lt ab)
  /- @proof-region region.target-node.session.8327e782b24b2f53 end -/

end
end Statlib.Imported

