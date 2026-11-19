import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_223618666_151d41a5_b8f943a8
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3527482168_3ecc9a7b_9a296ba3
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
theorem statopia_math_node_408083038_222cbc2d : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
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
    ((∀ (m : ℕ), m ≤ ops.length → ∀ eta : Eta,
        Continuous (fun x : Fin d → ℝ => (stage m).1 x eta) ∧
          Continuous (fun x : Fin d → ℝ => (stage m).2 x eta)) ∧
      (∀ (m : ℕ), m ≤ ops.length → ∀ eta : Eta, ∀ x : Fin d → ℝ, x ∈ unitCube d →
        0 ≤ (stage m).1 x eta ∧ (stage m).1 x eta ≤ A ∧
          0 ≤ (stage m).2 x eta ∧ (stage m).2 x eta ≤ A) ∧
      (∀ eta : Eta, ∀ x : Fin d → ℝ, x ∈ unitCube d →
        0 ≤ Pterm x eta ∧ Pterm x eta ≤ A ∧ 0 ≤ Nterm x eta ∧ Nterm x eta ≤ A) ∧
      (∀ (ab : TB) (x : Fin d → ℝ), x i0 ∈ Set.Icc (0 : ℝ) 1 →
        (∀ k : TI,
            x k.1 ∈ Set.Icc ((ab k : ℝ) * mesh ℓ k.1) (((ab k : ℝ) + 1) * mesh ℓ k.1)) →
          Pterm x (chi ab) = Pprof ab (x i0) ∧ Nterm x (chi ab) = Nprof ab (x i0)) ∧
      (∀ (ab : TB) (y : ℝ), y ∈ Set.Icc (0 : ℝ) 1 →
        0 ≤ Pprof ab y ∧ Pprof ab y ≤ A ∧ 0 ≤ Nprof ab y ∧ Nprof ab y ≤ A)) := by
  /- @proof-region region.target-node.session.16a2b9656213c939 begin -/
  intro d hd ℓ c A hA hc
  simp only []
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
  have hKpos : (0 : ℝ) < ((levK ℓ i0 : ℕ) : ℝ) := by
    have h : (0 : ℕ) < levK ℓ i0 := by
      simp only [levK]
      positivity
    exact_mod_cast h
  have hmesh_pos : 0 < mesh ℓ i0 := by
    simp only [mesh]
    exact inv_pos.mpr hKpos
  have hmesh_ne : mesh ℓ i0 ≠ 0 := ne_of_gt hmesh_pos
  let Inv : St × St → Prop := fun st =>
    (∀ eta, Continuous (fun x : Fin d → ℝ => st.1 x eta)) ∧
      (∀ eta, Continuous (fun x : Fin d → ℝ => st.2 x eta)) ∧
        (∀ eta x, x ∈ unitCube d →
          0 ≤ st.1 x eta ∧ st.1 x eta ≤ A ∧ 0 ≤ st.2 x eta ∧ st.2 x eta ≤ A)
  have hmesh_all : ∀ k : Fin d, 0 < mesh ℓ k := by
    intro k
    have h : (0 : ℝ) < ((levK ℓ k : ℕ) : ℝ) := by
      have h2 : (0 : ℕ) < levK ℓ k := by
        simp only [levK]
        positivity
      exact_mod_cast h2
    simp only [mesh]
    exact inv_pos.mpr h
  have hreset_eq : ∀ (P : St) (ab : TB) (x : Fin d → ℝ) (eta : Eta),
      reset P ab x eta = if eta = chi ab then min (P x eta) (Rfun ab x) else P x eta :=
    fun _ _ _ _ => rfl
  have hinsP_eq : ∀ (P : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (eta : Eta),
      insP P ab b x eta =
        (if eta = chi ab then
          (if 0 ≤ cs ab b then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
        else P x eta) := fun _ _ _ _ _ => rfl
  have hinsN_eq : ∀ (N : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (eta : Eta),
      insN N ab b x eta =
        (if eta = chi ab then
          (if cs ab b < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta)
        else N x eta) := fun _ _ _ _ _ => rfl
  have hRcont : ∀ ab : TB, Continuous (fun x : Fin d → ℝ => Rfun ab x) := by
    intro ab
    fun_prop
  have hmcont : ∀ (ab : TB) (b : Fin Kp), Continuous (fun x : Fin d → ℝ => mfun ab b x) := by
    intro ab b
    fun_prop
  have hqcont : ∀ (ab : TB) (b : Fin Kp), Continuous (fun x : Fin d → ℝ => qfun ab b x) := by
    intro ab b
    fun_prop
  have hRnn : ∀ (ab : TB) (x : Fin d → ℝ), 0 ≤ Rfun ab x := by
    intro ab x
    exact Finset.sum_nonneg (fun k _ =>
      mul_nonneg (div_nonneg hA (le_of_lt (hmesh_all k.1))) (le_max_right _ 0))
  have hmnn : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), 0 ≤ mfun ab b x := by
    intro ab b x
    exact Finset.sum_nonneg (fun k _ =>
      mul_nonneg (div_nonneg (abs_nonneg _) (le_of_lt (hmesh_all k.1))) (le_max_right _ 0))
  have hqle : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), qfun ab b x ≤ |cs ab b| := by
    intro ab b x
    have hle : max 0 (mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * mesh ℓ i0|)
        ≤ mesh ℓ i0 / 2 :=
      max_le (by linarith) (by linarith [abs_nonneg (x i0 - ((b : ℝ) + 1 / 2) * mesh ℓ i0)])
    calc qfun ab b x
        = (2 * |cs ab b| / mesh ℓ i0) *
            max 0 (mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * mesh ℓ i0|) := rfl
      _ ≤ (2 * |cs ab b| / mesh ℓ i0) * (mesh ℓ i0 / 2) :=
          mul_le_mul_of_nonneg_left hle (div_nonneg (by positivity) (le_of_lt hmesh_pos))
      _ = |cs ab b| := by field_simp
  have hstep : ∀ (st : St × St) (p : ℕ × Option (Fin Kp)), Inv st → Inv (oneStep st p) := by
    intro st p hst
    obtain ⟨hPc, hNc, hPb⟩ := hst
    obtain ⟨i, p2⟩ := p
    cases p2 with
    | none =>
      refine ⟨?_, ?_, ?_⟩
      · intro eta
        by_cases he : eta = chi (dec i)
        · have hfun : (fun x : Fin d → ℝ => reset st.1 (dec i) x eta)
              = fun x => min (st.1 x eta) (Rfun (dec i) x) := by
            funext x
            rw [hreset_eq, if_pos he]
          rw [hfun]
          exact (hPc eta).min (hRcont (dec i))
        · have hfun : (fun x : Fin d → ℝ => reset st.1 (dec i) x eta) = fun x => st.1 x eta := by
            funext x
            rw [hreset_eq, if_neg he]
          rw [hfun]
          exact hPc eta
      · intro eta
        by_cases he : eta = chi (dec i)
        · have hfun : (fun x : Fin d → ℝ => reset st.2 (dec i) x eta)
              = fun x => min (st.2 x eta) (Rfun (dec i) x) := by
            funext x
            rw [hreset_eq, if_pos he]
          rw [hfun]
          exact (hNc eta).min (hRcont (dec i))
        · have hfun : (fun x : Fin d → ℝ => reset st.2 (dec i) x eta) = fun x => st.2 x eta := by
            funext x
            rw [hreset_eq, if_neg he]
          rw [hfun]
          exact hNc eta
      · intro eta x hx
        show 0 ≤ reset st.1 (dec i) x eta ∧ reset st.1 (dec i) x eta ≤ A ∧
          0 ≤ reset st.2 (dec i) x eta ∧ reset st.2 (dec i) x eta ≤ A
        by_cases he : eta = chi (dec i)
        · have h1 : reset st.1 (dec i) x eta = min (st.1 x eta) (Rfun (dec i) x) := by
            rw [hreset_eq, if_pos he]
          have h2 : reset st.2 (dec i) x eta = min (st.2 x eta) (Rfun (dec i) x) := by
            rw [hreset_eq, if_pos he]
          rw [h1, h2]
          have hb := hPb eta x hx
          exact ⟨le_min hb.1 (hRnn (dec i) x), le_trans (min_le_left _ _) hb.2.1,
            le_min hb.2.2.1 (hRnn (dec i) x), le_trans (min_le_left _ _) hb.2.2.2⟩
        · have h1 : reset st.1 (dec i) x eta = st.1 x eta := by rw [hreset_eq, if_neg he]
          have h2 : reset st.2 (dec i) x eta = st.2 x eta := by rw [hreset_eq, if_neg he]
          rw [h1, h2]
          exact hPb eta x hx
    | some b =>
      refine ⟨?_, ?_, ?_⟩
      · intro eta
        by_cases he : eta = chi (dec i)
        · by_cases hc0 : 0 ≤ cs (dec i) b
          · have hfun : (fun x : Fin d → ℝ => insP st.1 (dec i) b x eta)
                = fun x => max (st.1 x eta) (qfun (dec i) b x - mfun (dec i) b x) := by
              funext x
              rw [hinsP_eq, if_pos he, if_pos hc0]
            rw [hfun]
            exact (hPc eta).max ((hqcont (dec i) b).sub (hmcont (dec i) b))
          · have hfun : (fun x : Fin d → ℝ => insP st.1 (dec i) b x eta) = fun x => st.1 x eta := by
              funext x
              rw [hinsP_eq, if_pos he, if_neg hc0]
            rw [hfun]
            exact hPc eta
        · have hfun : (fun x : Fin d → ℝ => insP st.1 (dec i) b x eta) = fun x => st.1 x eta := by
            funext x
            rw [hinsP_eq, if_neg he]
          rw [hfun]
          exact hPc eta
      · intro eta
        by_cases he : eta = chi (dec i)
        · by_cases hc0 : cs (dec i) b < 0
          · have hfun : (fun x : Fin d → ℝ => insN st.2 (dec i) b x eta)
                = fun x => max (st.2 x eta) (qfun (dec i) b x - mfun (dec i) b x) := by
              funext x
              rw [hinsN_eq, if_pos he, if_pos hc0]
            rw [hfun]
            exact (hNc eta).max ((hqcont (dec i) b).sub (hmcont (dec i) b))
          · have hfun : (fun x : Fin d → ℝ => insN st.2 (dec i) b x eta) = fun x => st.2 x eta := by
              funext x
              rw [hinsN_eq, if_pos he, if_neg hc0]
            rw [hfun]
            exact hNc eta
        · have hfun : (fun x : Fin d → ℝ => insN st.2 (dec i) b x eta) = fun x => st.2 x eta := by
            funext x
            rw [hinsN_eq, if_neg he]
          rw [hfun]
          exact hNc eta
      · intro eta x hx
        show 0 ≤ insP st.1 (dec i) b x eta ∧ insP st.1 (dec i) b x eta ≤ A ∧
          0 ≤ insN st.2 (dec i) b x eta ∧ insN st.2 (dec i) b x eta ≤ A
        have hqA : qfun (dec i) b x - mfun (dec i) b x ≤ A := by
          have h1 := hqle (dec i) b x
          have h2 := hmnn (dec i) b x
          have h3 : |cs (dec i) b| ≤ A := hc (cell b (dec i))
          linarith
        by_cases he : eta = chi (dec i)
        · by_cases hc0 : 0 ≤ cs (dec i) b
          · have h1 : insP st.1 (dec i) b x eta
                = max (st.1 x eta) (qfun (dec i) b x - mfun (dec i) b x) := by
              rw [hinsP_eq, if_pos he, if_pos hc0]
            have h2 : insN st.2 (dec i) b x eta = st.2 x eta := by
              rw [hinsN_eq, if_pos he, if_neg (not_lt.mpr hc0)]
            rw [h1, h2]
            have hb := hPb eta x hx
            exact ⟨le_trans hb.1 (le_max_left _ _), max_le hb.2.1 hqA, hb.2.2.1, hb.2.2.2⟩
          · have hsn : cs (dec i) b < 0 := not_le.mp hc0
            have h1 : insP st.1 (dec i) b x eta = st.1 x eta := by
              rw [hinsP_eq, if_pos he, if_neg hc0]
            have h2 : insN st.2 (dec i) b x eta
                = max (st.2 x eta) (qfun (dec i) b x - mfun (dec i) b x) := by
              rw [hinsN_eq, if_pos he, if_pos hsn]
            rw [h1, h2]
            have hb := hPb eta x hx
            exact ⟨hb.1, hb.2.1, le_trans hb.2.2.1 (le_max_left _ _), max_le hb.2.2.2 hqA⟩
        · have h1 : insP st.1 (dec i) b x eta = st.1 x eta := by rw [hinsP_eq, if_neg he]
          have h2 : insN st.2 (dec i) b x eta = st.2 x eta := by rw [hinsN_eq, if_neg he]
          rw [h1, h2]
          exact hPb eta x hx
  have hinit : Inv init := by
    refine ⟨fun eta => continuous_const, fun eta => continuous_const, ?_⟩
    intro eta x hx
    exact ⟨le_refl 0, hA, le_refl 0, hA⟩
  have hfold : ∀ (l : List (ℕ × Option (Fin Kp))) (st : St × St),
      Inv st → Inv (l.foldl oneStep st) := by
    intro l
    induction l with
    | nil => intro st hst; exact hst
    | cons a l ih => intro st hst; exact ih (oneStep st a) (hstep st a hst)
  have hinv : ∀ m : ℕ, Inv (stage m) := fun m => hfold (ops.take m) init hinit
  have hterm : Inv (ops.foldl oneStep init) := hfold ops init hinit
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m hm eta
    exact ⟨(hinv m).1 eta, (hinv m).2.1 eta⟩
  · intro m hm eta x hx
    exact (hinv m).2.2 eta x hx
  · intro eta x hx
    exact hterm.2.2 eta x hx
  · intro ab x h1 h2
    exact statopia_math_node_3527482168_3ecc9a7b d hd ℓ c A hA hc ab x h1 h2
  · intro ab y hy
    have htent0 : ∀ b : Fin Kp, 0 ≤ tent ℓ i0 b y := fun b =>
      (statopia_math_node_4105825865_994503f7 d (by omega) ℓ i0 b).2.2.2.2.2.1 y
    have htent_le : ∀ b : Fin Kp, tent ℓ i0 b y ≤ mesh ℓ i0 / 2 := by
      intro b
      have hEq : tent ℓ i0 b y =
          max 0 (mesh ℓ i0 / 2 - |y - nodeCoord ℓ i0 b DiffSign.zero|) :=
        (statopia_math_node_4105825865_994503f7 d (by omega) ℓ i0 b).2.1 y
      rw [hEq]
      exact max_le (by linarith) (by linarith [abs_nonneg (y - nodeCoord ℓ i0 b DiffSign.zero)])
    have hcsle : ∀ b : Fin Kp, cs ab b ≤ A := fun b => (abs_le.mp (hc (cell b ab))).2
    have hcsge : ∀ b : Fin Kp, -A ≤ cs ab b := fun b => (abs_le.mp (hc (cell b ab))).1
    have hcoef0 : (0 : ℝ) ≤ 2 * A / mesh ℓ i0 := div_nonneg (by linarith) (le_of_lt hmesh_pos)
    have hinvnn : (0 : ℝ) ≤ (mesh ℓ i0)⁻¹ := inv_nonneg.mpr (le_of_lt hmesh_pos)
    have hkey : (2 * A / mesh ℓ i0) * (mesh ℓ i0 / 2) = A := by
      field_simp
    have sumbound : ∀ f : Fin Kp → ℝ, (∀ b, 0 ≤ f b) → (∀ b, f b ≤ A) →
        (∀ b b', f b ≠ 0 → f b' ≠ 0 → b = b') → ∑ b : Fin Kp, f b ≤ A := by
      intro f h0 hle hu
      by_cases hex : ∃ b, f b ≠ 0
      · obtain ⟨b0, hb0⟩ := hex
        have hz : ∀ b, b ≠ b0 → f b = 0 := by
          intro b hb
          by_contra h
          exact hb (hu b b0 h hb0)
        rw [Finset.sum_eq_single b0 (fun b _ hb => hz b hb)
          (fun h => absurd (Finset.mem_univ b0) h)]
        exact hle b0
      · push_neg at hex
        rw [Finset.sum_eq_zero (fun b _ => hex b)]
        linarith
    let g : Fin Kp → ℝ := fun b => max (2 * cs ab b / mesh ℓ i0) 0 * tent ℓ i0 b y
    let gn : Fin Kp → ℝ := fun b => max (-(2 * cs ab b / mesh ℓ i0)) 0 * tent ℓ i0 b y
    have hPp : Pprof ab y = ∑ b : Fin Kp, g b := rfl
    have hNp : Nprof ab y = ∑ b : Fin Kp, gn b := rfl
    have hg0 : ∀ b, 0 ≤ g b := fun b => mul_nonneg (le_max_right _ 0) (htent0 b)
    have hgn0 : ∀ b, 0 ≤ gn b := fun b => mul_nonneg (le_max_right _ 0) (htent0 b)
    have hgA : ∀ b, g b ≤ A := by
      intro b
      have hc1 : max (2 * cs ab b / mesh ℓ i0) 0 ≤ 2 * A / mesh ℓ i0 := by
        refine max_le ?_ hcoef0
        calc 2 * cs ab b / mesh ℓ i0 = 2 * cs ab b * (mesh ℓ i0)⁻¹ := by rw [div_eq_mul_inv]
          _ ≤ 2 * A * (mesh ℓ i0)⁻¹ := mul_le_mul_of_nonneg_right (by linarith [hcsle b]) hinvnn
          _ = 2 * A / mesh ℓ i0 := by rw [div_eq_mul_inv]
      calc g b = max (2 * cs ab b / mesh ℓ i0) 0 * tent ℓ i0 b y := rfl
        _ ≤ (2 * A / mesh ℓ i0) * (mesh ℓ i0 / 2) :=
            mul_le_mul hc1 (htent_le b) (htent0 b) hcoef0
        _ = A := hkey
    have hgnA : ∀ b, gn b ≤ A := by
      intro b
      have hc1 : max (-(2 * cs ab b / mesh ℓ i0)) 0 ≤ 2 * A / mesh ℓ i0 := by
        refine max_le ?_ hcoef0
        calc -(2 * cs ab b / mesh ℓ i0) = -(2 * cs ab b) * (mesh ℓ i0)⁻¹ := by
              rw [div_eq_mul_inv]; ring
          _ ≤ 2 * A * (mesh ℓ i0)⁻¹ := mul_le_mul_of_nonneg_right (by linarith [hcsge b]) hinvnn
          _ = 2 * A / mesh ℓ i0 := by rw [div_eq_mul_inv]
      calc gn b = max (-(2 * cs ab b / mesh ℓ i0)) 0 * tent ℓ i0 b y := rfl
        _ ≤ (2 * A / mesh ℓ i0) * (mesh ℓ i0 / 2) :=
            mul_le_mul hc1 (htent_le b) (htent0 b) hcoef0
        _ = A := hkey
    have huniqg : ∀ b b' : Fin Kp, g b ≠ 0 → g b' ≠ 0 → b = b' := by
      intro b b' hb hb'
      have h1 : 0 < tent ℓ i0 b y := by
        rcases lt_or_eq_of_le (htent0 b) with h | h
        · exact h
        · exfalso
          apply hb
          show max (2 * cs ab b / mesh ℓ i0) 0 * tent ℓ i0 b y = 0
          rw [h.symm]; ring
      have h2 : 0 < tent ℓ i0 b' y := by
        rcases lt_or_eq_of_le (htent0 b') with h | h
        · exact h
        · exfalso
          apply hb'
          show max (2 * cs ab b' / mesh ℓ i0) 0 * tent ℓ i0 b' y = 0
          rw [h.symm]; ring
      exact (statopia_math_node_4105825865_994503f7 d (by omega) ℓ i0 b).2.2.2.2.2.2.2.2.2.1 y
        b b' h1 h2
    have huniqn : ∀ b b' : Fin Kp, gn b ≠ 0 → gn b' ≠ 0 → b = b' := by
      intro b b' hb hb'
      have h1 : 0 < tent ℓ i0 b y := by
        rcases lt_or_eq_of_le (htent0 b) with h | h
        · exact h
        · exfalso
          apply hb
          show max (-(2 * cs ab b / mesh ℓ i0)) 0 * tent ℓ i0 b y = 0
          rw [h.symm]; ring
      have h2 : 0 < tent ℓ i0 b' y := by
        rcases lt_or_eq_of_le (htent0 b') with h | h
        · exact h
        · exfalso
          apply hb'
          show max (-(2 * cs ab b' / mesh ℓ i0)) 0 * tent ℓ i0 b' y = 0
          rw [h.symm]; ring
      exact (statopia_math_node_4105825865_994503f7 d (by omega) ℓ i0 b).2.2.2.2.2.2.2.2.2.1 y
        b b' h1 h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Finset.sum_nonneg (fun b _ => hg0 b)
    · exact sumbound g hg0 hgA huniqg
    · exact Finset.sum_nonneg (fun b _ => hgn0 b)
    · exact sumbound gn hgn0 hgnA huniqn
  /- @proof-region region.target-node.session.16a2b9656213c939 end -/

end
end Statlib.Imported

