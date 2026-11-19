import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_223618666_151d41a5_b8f943a8
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_408083038_222cbc2d_da258cec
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
theorem statopia_math_node_3041829729_77390682 : ∀ (d : ℕ) (hd : 2 ≤ d)
    (f : (Fin d → ℝ) → ℝ) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let wk : Fin d → ℝ := fun k => Real.rpow (mesh ℓ k) (1 / 2)
    let Bk : Fin d → ℝ := fun k => wk k * mesh ℓ k / 2
    let cell : Fin Kp → TB → (k : Fin d) → Fin (levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => dCoeff f ℓ (cell b ab)
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x =>
      ∑ k : TI, (dStar f ℓ / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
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
    let Pterm : St := (ops.foldl oneStep init).1
    let Nterm : St := (ops.foldl oneStep init).2
    ∀ (Y : TI → Fin 2 → ℕ → ℝ → ℝ),
      (∀ (k : TI) (gamma : Fin 2) (x : ℝ), Y k gamma 0 x = 0) →
      (∀ (k : TI) (n : Fin (levK ℓ k.1)) (gamma : Fin 2) (x : ℝ),
        Y k gamma ((n : ℕ) + 1) x =
          if (n : ℕ) % 2 = (gamma : ℕ) then
            max (Y k gamma (n : ℕ) x)
              (Real.rpow (mesh ℓ k.1) (1 / 2) *
                (mesh ℓ k.1 / 2 - max (x - nodeCoord ℓ k.1 n DiffSign.zero) 0
                  - max (nodeCoord ℓ k.1 n DiffSign.zero - x) 0))
          else Y k gamma (n : ℕ) x) →
        ((∀ x : Fin d → ℝ, x ∈ unitCube d →
            Delta f ℓ x =
              ((2 : ℝ) ^ (d - 1) / (∏ k : TI, (wk k.1 * mesh ℓ k.1))) *
                ∑ xi : Eta, (Pterm x xi - Nterm x xi) *
                  (∏ k : TI, Y k (xi k) (levK ℓ k.1) (x k.1))) ∧
          (dStar f ℓ > 0 →
            (∀ x : Fin d → ℝ, x ∈ unitCube d →
              Delta f ℓ x = dStar f ℓ * ∑ xi : Eta,
                ((Pterm x xi / dStar f ℓ) *
                    (∏ k : TI, (Y k (xi k) (levK ℓ k.1) (x k.1) / Bk k.1)) -
                  (Nterm x xi / dStar f ℓ) *
                    (∏ k : TI, (Y k (xi k) (levK ℓ k.1) (x k.1) / Bk k.1)))) ∧
            (∀ (xi : Eta) (x : Fin d → ℝ), x ∈ unitCube d →
              0 ≤ Pterm x xi / dStar f ℓ ∧ Pterm x xi / dStar f ℓ ≤ 1 ∧
                0 ≤ Nterm x xi / dStar f ℓ ∧ Nterm x xi / dStar f ℓ ≤ 1) ∧
            (∀ (k : TI) (gamma : Fin 2) (x : Fin d → ℝ), x ∈ unitCube d →
              0 ≤ Y k gamma (levK ℓ k.1) (x k.1) / Bk k.1 ∧
                Y k gamma (levK ℓ k.1) (x k.1) / Bk k.1 ≤ 1)) ∧
          (dStar f ℓ = 0 →
            (∀ a : (k : Fin d) → Fin (levK ℓ k), dCoeff f ℓ a = 0) ∧
              ∀ x : Fin d → ℝ, Delta f ℓ x = 0)) := by
  /- @proof-region region.target-node.session.97a80b03f5fd0d2f begin -/
  intro d hd f ℓ i0 Kp TI TB Eta wk Bk cell cs chi Rfun mfun qfun St reset insP insN pre dec Nblk init ops oneStep Pterm Nterm Y hY0 hYstep
  have hmeshpos : ∀ k : Fin d, 0 < mesh ℓ k := by
    intro k
    have h2 : (0 : ℕ) < levK ℓ k := by
      simp only [levK]
      exact pow_pos (by norm_num) (ℓ k)
    have hK : (0 : ℝ) < ((levK ℓ k : ℕ) : ℝ) := by exact_mod_cast h2
    simp only [mesh]
    exact inv_pos.mpr hK
  have hwkpos : ∀ k : Fin d, 0 < wk k := by
    intro k
    show (0 : ℝ) < Real.rpow (mesh ℓ k) (1 / 2)
    exact Real.rpow_pos_of_pos (hmeshpos k) _
  have hBkpos : ∀ k : Fin d, 0 < Bk k := by
    intro k
    show (0 : ℝ) < wk k * mesh ℓ k / 2
    exact div_pos (mul_pos (hwkpos k) (hmeshpos k)) two_pos
  have hbdd : BddAbove (Set.range (fun a : ((k : Fin d) → Fin (levK ℓ k)) => |dCoeff f ℓ a|)) :=
    Set.finite_range (fun a : ((k : Fin d) → Fin (levK ℓ k)) => |dCoeff f ℓ a|) |>.bddAbove
  have hAbound : ∀ a : ((k : Fin d) → Fin (levK ℓ k)), |dCoeff f ℓ a| ≤ dStar f ℓ :=
    fun a => le_ciSup hbdd a
  have hAnonneg : 0 ≤ dStar f ℓ := by
    have h0 : (0 : ℝ) ≤
        |dCoeff f ℓ (fun k => ⟨0, by simp only [levK]; exact pow_pos (by norm_num) (ℓ k)⟩)| :=
      abs_nonneg _
    exact le_trans h0 (hAbound _)
  have hsplit : ∀ g : Fin d → ℝ, (∏ k : Fin d, g k) = g i0 * ∏ k : TI, g k.1 := by
    intro g
    have h1 : (∏ x ∈ Finset.univ.erase i0, g x) = ∏ k : TI, g k.1 :=
      Finset.prod_subtype (p := fun k : Fin d => k ≠ i0) (Finset.univ.erase i0)
        (by intro x; simp) g
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i0), h1]
  have h2fin : (∏ k : Fin d, (2 : ℝ)) = (2 : ℝ) ^ d := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2TI : (∏ k : TI, (2 : ℝ)) = (2 : ℝ) ^ (d - 1) := by
    have h1 : (2 : ℝ) ^ d = 2 * ∏ k : TI, (2 : ℝ) := by
      rw [← h2fin]
      exact hsplit (fun _ => (2 : ℝ))
    have hpow : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) * 2 := by
      rw [← pow_succ, show (d - 1) + 1 = d from by omega]
    have hc : (2 : ℝ) ^ (d - 1) * 2 = (∏ k : TI, (2 : ℝ)) * 2 := by
      rw [mul_comm (∏ k : TI, (2 : ℝ)) 2, ← h1, hpow]
    exact (mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hc).symm
  have hWH : (∏ k : TI, (wk k.1 * mesh ℓ k.1)) = (2 : ℝ) ^ (d - 1) * ∏ k : TI, Bk k.1 := by
    have hpoint : ∀ k : TI, wk k.1 * mesh ℓ k.1 = 2 * Bk k.1 := by
      intro k
      show wk k.1 * mesh ℓ k.1 = 2 * (wk k.1 * mesh ℓ k.1 / 2)
      ring
    rw [Finset.prod_congr rfl (fun k _ => hpoint k), Finset.prod_mul_distrib, h2TI]
  have keyA : ∀ x : Fin d → ℝ, x ∈ unitCube d →
      Delta f ℓ x = ((2 : ℝ) ^ (d - 1) / (∏ k : TI, (wk k.1 * mesh ℓ k.1))) *
        ∑ xi : Eta, (Pterm x xi - Nterm x xi) *
          (∏ k : TI, Y k (xi k) (levK ℓ k.1) (x k.1)) := by
    intro x hx
    have hT := fun (k : Fin d) (a : Fin (levK ℓ k)) =>
      statopia_math_node_4105825865_994503f7 d (by omega) ℓ k a
    have htent_nonneg : ∀ (k : Fin d) (a : Fin (levK ℓ k)) (y : ℝ), 0 ≤ tent ℓ k a y :=
      fun k a y => (hT k a).2.2.2.2.2.1 y
    have htent_pos : ∀ (k : Fin d) (a : Fin (levK ℓ k)),
        {y : ℝ | tent ℓ k a y > 0} =
          Set.Ioo (nodeCoord ℓ k a DiffSign.neg) (nodeCoord ℓ k a DiffSign.pos) :=
      fun k a => (hT k a).2.2.2.2.2.2.2.1
    have htent_zero_off : ∀ (k : Fin d) (a : Fin (levK ℓ k)) (y : ℝ),
        y ∉ Set.Ioo (nodeCoord ℓ k a DiffSign.neg) (nodeCoord ℓ k a DiffSign.pos) →
          tent ℓ k a y = 0 := by
      intro k a y hy
      have hle : ¬ (0 < tent ℓ k a y) := by
        intro hpos
        have hmem : y ∈ {z : ℝ | tent ℓ k a z > 0} := hpos
        rw [htent_pos k a] at hmem
        exact hy hmem
      exact le_antisymm (not_lt.mp hle) (htent_nonneg k a y)
    have hgrid_tent : ∀ (k : Fin d) (a : Fin (levK ℓ k)) (b : ℕ),
        tent ℓ k a ((b : ℝ) * mesh ℓ k) = 0 := by
      intro k a b
      refine htent_zero_off k a _ ?_
      intro hmem
      have hn1 : nodeCoord ℓ k a DiffSign.neg = ((a : ℕ) : ℝ) * mesh ℓ k := rfl
      have hn2 : nodeCoord ℓ k a DiffSign.pos = (((a : ℕ) : ℝ) + 1) * mesh ℓ k := rfl
      rw [hn1, hn2] at hmem
      obtain ⟨h1, h2⟩ := hmem
      have hh := hmeshpos k
      have h1' : (a : ℝ) < (b : ℝ) := by
        by_contra hcon
        push_neg at hcon
        have hle : (b : ℝ) * mesh ℓ k ≤ (a : ℝ) * mesh ℓ k :=
          mul_le_mul_of_nonneg_right hcon (le_of_lt hh)
        linarith
      have h2' : (b : ℝ) < (a : ℝ) + 1 := by
        by_contra hcon
        push_neg at hcon
        have hle : ((a : ℝ) + 1) * mesh ℓ k ≤ (b : ℝ) * mesh ℓ k :=
          mul_le_mul_of_nonneg_right hcon (le_of_lt hh)
        linarith
      have h1'' : (a : ℕ) < b := by exact_mod_cast h1'
      have h2'' : b < (a : ℕ) + 1 := by exact_mod_cast h2'
      omega
    have hcell_i0 : ∀ (b : Fin Kp) (ab : TB), cell b ab i0 = b := by
      intro b ab
      exact dif_pos rfl
    have hcell_tail : ∀ (b : Fin Kp) (ab : TB) (k : TI), cell b ab k.1 = ab k := by
      intro b ab k
      exact dif_neg k.2
    have hcell_eq : ∀ (a : (k : Fin d) → Fin (levK ℓ k)),
        cell (a i0) (fun k : TI => a k.1) = a := by
      intro a
      funext k
      by_cases hk : k = i0
      · subst hk
        exact dif_pos rfl
      · exact dif_neg hk
    have hlt_cast : ∀ (k : Fin d) (p : ℕ) (r : ℝ),
        (p : ℝ) * mesh ℓ k < r * mesh ℓ k → (p : ℝ) < r := by
      intro k p r hpq
      have hh := hmeshpos k
      by_contra hcon
      push_neg at hcon
      have hle : r * mesh ℓ k ≤ (p : ℝ) * mesh ℓ k :=
        mul_le_mul_of_nonneg_right hcon (le_of_lt hh)
      linarith
    have hioo_disj : ∀ (k : Fin d) (a a' : Fin (levK ℓ k)) (y : ℝ), a ≠ a' →
        y ∈ Set.Ioo (nodeCoord ℓ k a' DiffSign.neg) (nodeCoord ℓ k a' DiffSign.pos) →
          tent ℓ k a y = 0 := by
      intro k a a' y hne hy
      refine htent_zero_off k a y ?_
      intro hcon
      have hn1 : nodeCoord ℓ k a DiffSign.neg = ((a : ℕ) : ℝ) * mesh ℓ k := rfl
      have hn2 : nodeCoord ℓ k a DiffSign.pos = (((a : ℕ) : ℝ) + 1) * mesh ℓ k := rfl
      have hn1' : nodeCoord ℓ k a' DiffSign.neg = ((a' : ℕ) : ℝ) * mesh ℓ k := rfl
      have hn2' : nodeCoord ℓ k a' DiffSign.pos = (((a' : ℕ) : ℝ) + 1) * mesh ℓ k := rfl
      rw [hn1, hn2] at hcon
      rw [hn1', hn2'] at hy
      obtain ⟨h1, h2⟩ := hcon
      obtain ⟨h1', h2'⟩ := hy
      have hA : (a : ℕ) < (a' : ℕ) + 1 := by
        have h : (a : ℝ) < (a' : ℝ) + 1 := hlt_cast k a ((a' : ℝ) + 1) (by linarith)
        exact_mod_cast h
      have hB : (a' : ℕ) < (a : ℕ) + 1 := by
        have h : (a' : ℝ) < (a : ℝ) + 1 := hlt_cast k a' ((a : ℝ) + 1) (by linarith)
        exact_mod_cast h
      have hEq : (a : ℕ) = (a' : ℕ) := by omega
      exact hne (Fin.ext hEq)
    have hYiii : ∀ (k : TI) (a : Fin (levK ℓ k.1)) (gamma : Fin 2) (y : ℝ),
        (a : ℕ) * mesh ℓ k.1 < y → y < ((a : ℕ) + 1) * mesh ℓ k.1 →
          Y k gamma (levK ℓ k.1) y =
            if (a : ℕ) % 2 = (gamma : ℕ) then
              Real.rpow (mesh ℓ k.1) (1 / 2) * tent ℓ k.1 a y else 0 :=
      fun k => (statopia_math_node_223618666_151d41a5 d hd ℓ k.1 (Y k)
        (fun gamma y => hY0 k gamma y) (fun n gamma y => hYstep k n gamma y)).2.2.1
    have hYiv : ∀ (k : TI) (gamma : Fin 2) (b : ℕ), b ≤ levK ℓ k.1 →
        Y k gamma (levK ℓ k.1) ((b : ℝ) * mesh ℓ k.1) = 0 :=
      fun k => (statopia_math_node_223618666_151d41a5 d hd ℓ k.1 (Y k)
        (fun gamma y => hY0 k gamma y) (fun n gamma y => hYstep k n gamma y)).2.2.2
    have hprof : ∀ (ab : TB) (xx : Fin d → ℝ), xx i0 ∈ Set.Icc (0 : ℝ) 1 →
        (∀ k : TI,
            xx k.1 ∈ Set.Icc ((ab k : ℝ) * mesh ℓ k.1) (((ab k : ℝ) + 1) * mesh ℓ k.1)) →
          Pterm xx (chi ab) =
              ∑ b : Fin Kp, max (2 * cs ab b / mesh ℓ i0) 0 * tent ℓ i0 b (xx i0) ∧
            Nterm xx (chi ab) =
              ∑ b : Fin Kp, max (-(2 * cs ab b / mesh ℓ i0)) 0 * tent ℓ i0 b (xx i0) :=
      (statopia_math_node_408083038_222cbc2d d hd ℓ (dCoeff f ℓ) (dStar f ℓ) hAnonneg hAbound).2.2.2.1
    by_cases hG : ∃ k : TI, ∃ b : ℕ, x k.1 = (b : ℝ) * mesh ℓ k.1
    · obtain ⟨k₀, b₀, hk₀⟩ := hG
      have hK : (0 : ℝ) < ((levK ℓ k₀.1 : ℕ) : ℝ) := by
        have h2 : (0 : ℕ) < levK ℓ k₀.1 := by
          simp only [levK]
          exact pow_pos (by norm_num) (ℓ k₀.1)
        exact_mod_cast h2
      have hb₀le : b₀ ≤ levK ℓ k₀.1 := by
        have hle : (b₀ : ℝ) * mesh ℓ k₀.1 ≤ 1 := by
          rw [← hk₀]
          exact (hx k₀.1).2
        have hmul : (b₀ : ℝ) * mesh ℓ k₀.1 * ((levK ℓ k₀.1 : ℕ) : ℝ) ≤
            1 * ((levK ℓ k₀.1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hle (le_of_lt hK)
        have hmesh : mesh ℓ k₀.1 * ((levK ℓ k₀.1 : ℕ) : ℝ) = 1 := by
          simp only [mesh]
          exact inv_mul_cancel₀ (ne_of_gt hK)
        rw [mul_assoc, hmesh, mul_one, one_mul] at hmul
        exact_mod_cast hmul
      have hzero_prod : ∀ a : (k : Fin d) → Fin (levK ℓ k),
          (∏ k : Fin d, tent ℓ k (a k) (x k)) = 0 := by
        intro a
        rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin d => tent ℓ k (a k) (x k))
          (Finset.mem_univ k₀.1)]
        rw [hk₀, hgrid_tent k₀.1 (a k₀.1) b₀, zero_mul]
      have hzero_Y : ∀ xi : Eta, (∏ k : TI, Y k (xi k) (levK ℓ k.1) (x k.1)) = 0 := by
        intro xi
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k : TI => Y k (xi k) (levK ℓ k.1) (x k.1)) (Finset.mem_univ k₀)]
        rw [hk₀, hYiv k₀ (xi k₀) b₀ hb₀le, zero_mul]
      have hDelta0 : Delta f ℓ x = 0 := by
        show ∑ a : (k : Fin d) → Fin (levK ℓ k),
          (((2 : ℝ) ^ d / ∏ k, mesh ℓ k) * dCoeff f ℓ a) * ∏ k, tent ℓ k (a k) (x k) = 0
        exact Finset.sum_eq_zero (fun a _ => by rw [hzero_prod a, mul_zero])
      have hSum0 : (∑ xi : Eta, (Pterm x xi - Nterm x xi) *
          (∏ k : TI, Y k (xi k) (levK ℓ k.1) (x k.1))) = 0 :=
        Finset.sum_eq_zero (fun xi _ => by rw [hzero_Y xi, mul_zero])
      rw [hDelta0, hSum0, mul_zero]
    · push_neg at hG
      have hex : ∀ k : TI, ∃ a : Fin (levK ℓ k.1),
          (a : ℝ) * mesh ℓ k.1 < x k.1 ∧ x k.1 < ((a : ℝ) + 1) * mesh ℓ k.1 := by
        intro k
        have hK : (0 : ℝ) < ((levK ℓ k.1 : ℕ) : ℝ) := by
          have h2 : (0 : ℕ) < levK ℓ k.1 := by
            simp only [levK]
            exact pow_pos (by norm_num) (ℓ k.1)
          exact_mod_cast h2
        have hKne : ((levK ℓ k.1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hK
        have hKmesh : ((levK ℓ k.1 : ℕ) : ℝ) * mesh ℓ k.1 = 1 := by
          simp only [mesh]
          exact mul_inv_cancel₀ hKne
        have hmeshK : mesh ℓ k.1 * ((levK ℓ k.1 : ℕ) : ℝ) = 1 := by
          rw [mul_comm]
          exact hKmesh
        have hx0 : (0 : ℝ) ≤ x k.1 := (hx k.1).1
        have hx1 : x k.1 ≤ 1 := (hx k.1).2
        have hfl : (⌊x k.1 * ((levK ℓ k.1 : ℕ) : ℝ)⌋₊ : ℝ) ≤ x k.1 * ((levK ℓ k.1 : ℕ) : ℝ) :=
          Nat.floor_le (mul_nonneg hx0 (le_of_lt hK))
        have hfr : x k.1 * ((levK ℓ k.1 : ℕ) : ℝ) <
            (⌊x k.1 * ((levK ℓ k.1 : ℕ) : ℝ)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hlow : (⌊x k.1 * ((levK ℓ k.1 : ℕ) : ℝ)⌋₊ : ℝ) * mesh ℓ k.1 ≤ x k.1 := by
          have h1 : (⌊x k.1 * ((levK ℓ k.1 : ℕ) : ℝ)⌋₊ : ℝ) * mesh ℓ k.1 ≤
              (x k.1 * ((levK ℓ k.1 : ℕ) : ℝ)) * mesh ℓ k.1 :=
            mul_le_mul_of_nonneg_right hfl (le_of_lt (hmeshpos k.1))
          have h2 : (x k.1 * ((levK ℓ k.1 : ℕ) : ℝ)) * mesh ℓ k.1 = x k.1 := by
            rw [mul_assoc, hKmesh, mul_one]
          linarith
        have hlow_lt : (⌊x k.1 * ((levK ℓ k.1 : ℕ) : ℝ)⌋₊ : ℝ) * mesh ℓ k.1 < x k.1 :=
          lt_of_le_of_ne hlow (fun heq => hG k ⌊x k.1 * ((levK ℓ k.1 : ℕ) : ℝ)⌋₊ heq.symm)
        have hup : x k.1 < ((⌊x k.1 * ((levK ℓ k.1 : ℕ) : ℝ)⌋₊ : ℝ) + 1) * mesh ℓ k.1 := by
          by_contra hcon
          push_neg at hcon
          have h1 : ((⌊x k.1 * ((levK ℓ k.1 : ℕ) : ℝ)⌋₊ : ℝ) + 1) * mesh ℓ k.1 *
              ((levK ℓ k.1 : ℕ) : ℝ) ≤ x k.1 * ((levK ℓ k.1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hcon (le_of_lt hK)
          rw [mul_assoc, hmeshK, mul_one] at h1
          linarith
        have hlt : ⌊x k.1 * ((levK ℓ k.1 : ℕ) : ℝ)⌋₊ < levK ℓ k.1 := by
          by_contra hcon
          push_neg at hcon
          have hcast : ((levK ℓ k.1 : ℕ) : ℝ) ≤ (⌊x k.1 * ((levK ℓ k.1 : ℕ) : ℝ)⌋₊ : ℝ) := by
            exact_mod_cast hcon
          have h1 : ((levK ℓ k.1 : ℕ) : ℝ) ≤ x k.1 * ((levK ℓ k.1 : ℕ) : ℝ) := le_trans hcast hfl
          have h2 : (1 : ℝ) ≤ x k.1 := by
            have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt (hmeshpos k.1))
            rw [hKmesh, mul_assoc, hKmesh, mul_one] at h3
            exact h3
          have hx1eq : x k.1 = 1 := le_antisymm hx1 h2
          have h3 : x k.1 = ((levK ℓ k.1 : ℕ) : ℝ) * mesh ℓ k.1 := by
            rw [hx1eq, ← hKmesh]
          exact hG k (levK ℓ k.1) h3
        exact ⟨⟨⌊x k.1 * ((levK ℓ k.1 : ℕ) : ℝ)⌋₊, hlt⟩, hlow_lt, hup⟩
      let ab : TB := fun k => (hex k).choose
      have hab : ∀ k : TI, (ab k : ℝ) * mesh ℓ k.1 < x k.1 ∧ x k.1 < ((ab k : ℝ) + 1) * mesh ℓ k.1 :=
        fun k => (hex k).choose_spec
      have hmemIoo : ∀ k : TI,
          x k.1 ∈ Set.Ioo (nodeCoord ℓ k.1 (ab k) DiffSign.neg)
            (nodeCoord ℓ k.1 (ab k) DiffSign.pos) := by
        intro k
        have h1 : nodeCoord ℓ k.1 (ab k) DiffSign.neg = ((ab k : ℕ) : ℝ) * mesh ℓ k.1 := rfl
        have h2 : nodeCoord ℓ k.1 (ab k) DiffSign.pos = (((ab k : ℕ) : ℝ) + 1) * mesh ℓ k.1 := rfl
        rw [h1, h2]
        exact ⟨(hab k).1, (hab k).2⟩
      have hioo : ∀ (k : TI) (a : Fin (levK ℓ k.1)), a ≠ ab k →
          tent ℓ k.1 a (x k.1) = 0 :=
        fun k a hne => hioo_disj k.1 a (ab k) (x k.1) hne (hmemIoo k)
      have hFzero : ∀ a : ((k : Fin d) → Fin (levK ℓ k)),
          ¬ (∀ k : TI, a k.1 = ab k) →
            (((2 : ℝ) ^ d / ∏ k, mesh ℓ k) * dCoeff f ℓ a) *
              (∏ k : Fin d, tent ℓ k (a k) (x k)) = 0 := by
        intro a hnot
        obtain ⟨k₀, hk₀⟩ := not_forall.mp hnot
        have hz : tent ℓ k₀.1 (a k₀.1) (x k₀.1) = 0 := hioo k₀ (a k₀.1) hk₀
        have hprod : (∏ k : TI, tent ℓ k.1 (a k.1) (x k.1)) = 0 := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun k : TI => tent ℓ k.1 (a k.1) (x k.1)) (Finset.mem_univ k₀)]
          rw [hz, zero_mul]
        rw [hsplit (fun k => tent ℓ k (a k) (x k)), hprod, mul_zero, mul_zero]
      have hLHS : Delta f ℓ x =
          ∑ b : Fin Kp, ((2 : ℝ) ^ d / ∏ k, mesh ℓ k) * cs ab b *
            (tent ℓ i0 b (x i0) * (∏ k : TI, tent ℓ k.1 (ab k) (x k.1))) := by
        have h1 : Delta f ℓ x = ∑ a : (k : Fin d) → Fin (levK ℓ k),
            (((2 : ℝ) ^ d / ∏ k, mesh ℓ k) * dCoeff f ℓ a) *
              (∏ k : Fin d, tent ℓ k (a k) (x k)) := rfl
        rw [h1]
        have h2 : (∑ a : (k : Fin d) → Fin (levK ℓ k),
            (((2 : ℝ) ^ d / ∏ k, mesh ℓ k) * dCoeff f ℓ a) *
              (∏ k : Fin d, tent ℓ k (a k) (x k)))
            = ∑ a ∈ (Finset.univ.filter
                (fun a : (k : Fin d) → Fin (levK ℓ k) => ∀ k : TI, a k.1 = ab k)),
              (((2 : ℝ) ^ d / ∏ k, mesh ℓ k) * dCoeff f ℓ a) *
                (∏ k : Fin d, tent ℓ k (a k) (x k)) := by
          have h3 : (∑ a : (k : Fin d) → Fin (levK ℓ k),
              (((2 : ℝ) ^ d / ∏ k, mesh ℓ k) * dCoeff f ℓ a) *
                (∏ k : Fin d, tent ℓ k (a k) (x k)))
              = ∑ a : (k : Fin d) → Fin (levK ℓ k),
                (if (∀ k : TI, a k.1 = ab k) then
                  (((2 : ℝ) ^ d / ∏ k, mesh ℓ k) * dCoeff f ℓ a) *
                    (∏ k : Fin d, tent ℓ k (a k) (x k)) else 0) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            by_cases hp : (∀ k : TI, a k.1 = ab k)
            · rw [if_pos hp]
            · rw [if_neg hp, hFzero a hp]
          rw [h3, ← Finset.sum_filter]
        rw [h2]
        refine Finset.sum_bij
          (fun (a : (k : Fin d) → Fin (levK ℓ k)) (_ : a ∈ Finset.univ.filter
            (fun a : (k : Fin d) → Fin (levK ℓ k) => ∀ k : TI, a k.1 = ab k)) => a i0)
          ?_ ?_ ?_ ?_
        · intro a _
          exact Finset.mem_univ _
        · intro a₁ ha₁ a₂ ha₂ heq
          have hp₁ : ∀ k : TI, a₁ k.1 = ab k := (Finset.mem_filter.mp ha₁).2
          have hp₂ : ∀ k : TI, a₂ k.1 = ab k := (Finset.mem_filter.mp ha₂).2
          have hc₁ : a₁ = cell (a₁ i0) ab := by
            calc a₁ = cell (a₁ i0) (fun k : TI => a₁ k.1) := (hcell_eq a₁).symm
              _ = cell (a₁ i0) ab := by rw [funext hp₁]
          have hc₂ : a₂ = cell (a₂ i0) ab := by
            calc a₂ = cell (a₂ i0) (fun k : TI => a₂ k.1) := (hcell_eq a₂).symm
              _ = cell (a₂ i0) ab := by rw [funext hp₂]
          have heq' : a₁ i0 = a₂ i0 := heq
          rw [hc₁, hc₂, heq']
        · intro b _
          refine ⟨cell b ab, ?_, hcell_i0 b ab⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun k => hcell_tail b ab k⟩
        · intro a ha
          have hp : ∀ k : TI, a k.1 = ab k := (Finset.mem_filter.mp ha).2
          have hfun : (fun k : TI => a k.1) = ab := funext hp
          have hcell : a = cell (a i0) ab := by
            calc a = cell (a i0) (fun k : TI => a k.1) := (hcell_eq a).symm
              _ = cell (a i0) ab := by rw [hfun]
          have hprod : (∏ k : Fin d, tent ℓ k (a k) (x k)) =
              tent ℓ i0 (a i0) (x i0) * (∏ k : TI, tent ℓ k.1 (ab k) (x k.1)) := by
            rw [hsplit (fun k => tent ℓ k (a k) (x k))]
            congr 1
            refine Finset.prod_congr rfl (fun k _ => ?_)
            rw [hp k]
          have hcs : cs ab (a i0) = dCoeff f ℓ a := by
            show dCoeff f ℓ (cell (a i0) ab) = dCoeff f ℓ a
            exact (congrArg (fun t => dCoeff f ℓ t) hcell).symm
          show (((2 : ℝ) ^ d / ∏ k, mesh ℓ k) * dCoeff f ℓ a) *
              (∏ k : Fin d, tent ℓ k (a k) (x k))
            = (((2 : ℝ) ^ d / ∏ k, mesh ℓ k) * cs ab (a i0)) *
              (tent ℓ i0 (a i0) (x i0) * (∏ k : TI, tent ℓ k.1 (ab k) (x k.1)))
          rw [hprod, hcs]
      rw [hLHS]
      have hmaxid : ∀ y : ℝ, max y 0 - max (-y) 0 = y := by
        intro y
        by_cases h : (0 : ℝ) ≤ y
        · have e1 : max y 0 = y := le_antisymm (max_le le_rfl h) (le_max_left _ _)
          have e2 : max (-y) 0 = 0 :=
            le_antisymm (max_le (by linarith) le_rfl) (le_max_right _ _)
          rw [e1, e2]
          ring
        · have hy : y < 0 := not_le.mp h
          have e1 : max y 0 = 0 :=
            le_antisymm (max_le (le_of_lt hy) le_rfl) (le_max_right _ _)
          have e2 : max (-y) 0 = -y :=
            le_antisymm (max_le le_rfl (by linarith)) (le_max_left _ _)
          rw [e1, e2]
          ring
      have hYchi : ∀ k : TI, Y k (chi ab k) (levK ℓ k.1) (x k.1) =
          wk k.1 * tent ℓ k.1 (ab k) (x k.1) := by
        intro k
        have hw : Real.rpow (mesh ℓ k.1) (1 / 2) = wk k.1 := rfl
        rw [hYiii k (ab k) (chi ab k) (x k.1) (hab k).1 (hab k).2,
          if_pos (show (ab k : ℕ) % 2 = (chi ab k : ℕ) from rfl), hw]
      have hYzero : ∀ xi : Eta, xi ≠ chi ab →
          (∏ k : TI, Y k (xi k) (levK ℓ k.1) (x k.1)) = 0 := by
        intro xi hne
        have hne' : ¬ (∀ k : TI, xi k = chi ab k) := fun hall => hne (funext hall)
        obtain ⟨k₀, hk₀⟩ := not_forall.mp hne'
        have hz : Y k₀ (xi k₀) (levK ℓ k₀.1) (x k₀.1) = 0 := by
          have hpar : ¬ ((ab k₀ : ℕ) % 2 = (xi k₀ : ℕ)) := by
            intro hc
            exact hk₀ (Fin.ext hc.symm)
          rw [hYiii k₀ (ab k₀) (xi k₀) (x k₀.1) (hab k₀).1 (hab k₀).2, if_neg hpar]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k : TI => Y k (xi k) (levK ℓ k.1) (x k.1)) (Finset.mem_univ k₀), hz, zero_mul]
      have hSumR : (∑ xi : Eta, (Pterm x xi - Nterm x xi) *
          (∏ k : TI, Y k (xi k) (levK ℓ k.1) (x k.1)))
          = (Pterm x (chi ab) - Nterm x (chi ab)) *
            (∏ k : TI, (wk k.1 * tent ℓ k.1 (ab k) (x k.1))) := by
        rw [Finset.sum_eq_single (chi ab)
          (fun xi _ hne => by rw [hYzero xi hne, mul_zero])
          (fun hnot => absurd (Finset.mem_univ _) hnot)]
        congr 1
        exact Finset.prod_congr rfl (fun k _ => hYchi k)
      obtain ⟨hPprof, hNprof⟩ :=
        hprof ab x (hx i0) (fun k => ⟨le_of_lt (hab k).1, le_of_lt (hab k).2⟩)
      have hPN : Pterm x (chi ab) - Nterm x (chi ab) =
          ∑ b : Fin Kp, (2 * cs ab b / mesh ℓ i0) * tent ℓ i0 b (x i0) := by
        rw [hPprof, hNprof, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [← sub_mul, hmaxid]
      have hHine : mesh ℓ i0 ≠ 0 := ne_of_gt (hmeshpos i0)
      have hHtne : (∏ k : TI, mesh ℓ k.1) ≠ 0 :=
        ne_of_gt (Finset.prod_pos (fun k _ => hmeshpos k.1))
      have hWtne : (∏ k : TI, wk k.1) ≠ 0 :=
        ne_of_gt (Finset.prod_pos (fun k _ => hwkpos k.1))
      rw [hSumR, hPN, hsplit (fun k => mesh ℓ k), Finset.prod_mul_distrib,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      have hpow : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) * 2 := by
        rw [← pow_succ, show (d - 1) + 1 = d from by omega]
      rw [hpow]
      field_simp
      rw [Finset.prod_mul_distrib]
      ring
  have keyB : dStar f ℓ > 0 →
      (∀ x : Fin d → ℝ, x ∈ unitCube d →
        Delta f ℓ x = dStar f ℓ * ∑ xi : Eta,
          ((Pterm x xi / dStar f ℓ) *
              (∏ k : TI, (Y k (xi k) (levK ℓ k.1) (x k.1) / Bk k.1)) -
            (Nterm x xi / dStar f ℓ) *
              (∏ k : TI, (Y k (xi k) (levK ℓ k.1) (x k.1) / Bk k.1)))) ∧
      (∀ (xi : Eta) (x : Fin d → ℝ), x ∈ unitCube d →
        0 ≤ Pterm x xi / dStar f ℓ ∧ Pterm x xi / dStar f ℓ ≤ 1 ∧
          0 ≤ Nterm x xi / dStar f ℓ ∧ Nterm x xi / dStar f ℓ ≤ 1) ∧
      (∀ (k : TI) (gamma : Fin 2) (x : Fin d → ℝ), x ∈ unitCube d →
        0 ≤ Y k gamma (levK ℓ k.1) (x k.1) / Bk k.1 ∧
          Y k gamma (levK ℓ k.1) (x k.1) / Bk k.1 ≤ 1) := by
    intro hA
    have hAne : dStar f ℓ ≠ 0 := ne_of_gt hA
    have hcpos : (0 : ℝ) < ∏ k : TI, Bk k.1 := Finset.prod_pos (fun k _ => hBkpos k.1)
    have hcne : (∏ k : TI, Bk k.1) ≠ 0 := ne_of_gt hcpos
    have h2ne : (2 : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hlex := statopia_math_node_408083038_222cbc2d d hd ℓ (dCoeff f ℓ) (dStar f ℓ)
      hAnonneg hAbound
    have hPbound : ∀ (eta : Eta) (x : Fin d → ℝ), x ∈ unitCube d →
        0 ≤ Pterm x eta ∧ Pterm x eta ≤ dStar f ℓ ∧
          0 ≤ Nterm x eta ∧ Nterm x eta ≤ dStar f ℓ :=
      hlex.2.2.1
    have hpar : ∀ k : TI, ∀ (n : Fin (levK ℓ k.1)) (gamma : Fin 2) (x : ℝ),
        0 ≤ Y k gamma ((n : ℕ) + 1) x ∧
          Y k gamma ((n : ℕ) + 1) x ≤ Real.rpow (mesh ℓ k.1) (1 / 2) * mesh ℓ k.1 / 2 := by
      intro k
      exact (statopia_math_node_223618666_151d41a5 d hd ℓ k.1 (Y k)
        (fun gamma x => hY0 k gamma x) (fun n gamma x => hYstep k n gamma x)).2.1
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [keyA x hx, hWH]
      have hstep : ∀ xi ∈ (Finset.univ : Finset Eta),
          (Pterm x xi / dStar f ℓ) *
              (∏ k : TI, (Y k (xi k) (levK ℓ k.1) (x k.1) / Bk k.1)) -
            (Nterm x xi / dStar f ℓ) *
              (∏ k : TI, (Y k (xi k) (levK ℓ k.1) (x k.1) / Bk k.1)) =
          ((Pterm x xi - Nterm x xi) *
              (∏ k : TI, Y k (xi k) (levK ℓ k.1) (x k.1))) /
            (dStar f ℓ * ∏ k : TI, Bk k.1) := by
        intro xi _
        rw [Finset.prod_div_distrib]
        field_simp
      have hD : (2 : ℝ) ^ (d - 1) * ∏ k : TI, Bk k.1 ≠ 0 := mul_ne_zero h2ne hcne
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_div]
      field_simp
      try ring
    · intro xi x hx
      obtain ⟨h1, h2, h3, h4⟩ := hPbound xi x hx
      exact ⟨div_nonneg h1 (le_of_lt hA), (div_le_one hA).mpr h2,
        div_nonneg h3 (le_of_lt hA), (div_le_one hA).mpr h4⟩
    · intro k gamma x hx
      have hKpos : (0 : ℕ) < levK ℓ k.1 := by
        simp only [levK]
        exact pow_pos (by norm_num) (ℓ k.1)
      set n : Fin (levK ℓ k.1) := ⟨levK ℓ k.1 - 1, by omega⟩ with hn_def
      obtain ⟨hb1, hb2⟩ := hpar k n gamma (x k.1)
      have hn : ((n : ℕ) + 1) = levK ℓ k.1 := by
        rw [hn_def]
        simp only [Fin.val_mk]
        omega
      rw [hn] at hb1 hb2
      exact ⟨div_nonneg hb1 (le_of_lt (hBkpos k.1)), (div_le_one (hBkpos k.1)).mpr hb2⟩
  have keyC : dStar f ℓ = 0 →
      (∀ a : (k : Fin d) → Fin (levK ℓ k), dCoeff f ℓ a = 0) ∧
        ∀ x : Fin d → ℝ, Delta f ℓ x = 0 := by
    intro h0
    have hzero : ∀ a : (k : Fin d) → Fin (levK ℓ k), dCoeff f ℓ a = 0 := by
      intro a
      have h1 : |dCoeff f ℓ a| ≤ 0 := by
        rw [← h0]
        exact hAbound a
      exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
    refine ⟨hzero, ?_⟩
    intro x
    show ∑ a : (k : Fin d) → Fin (levK ℓ k),
      (((2 : ℝ) ^ d / ∏ k, mesh ℓ k) * dCoeff f ℓ a) * ∏ k, tent ℓ k (a k) (x k) = 0
    exact Finset.sum_eq_zero (fun a _ => by rw [hzero a, mul_zero, zero_mul])
  exact ⟨keyA, keyB, keyC⟩
  /- @proof-region region.target-node.session.97a80b03f5fd0d2f end -/

end
end Statlib.Imported

