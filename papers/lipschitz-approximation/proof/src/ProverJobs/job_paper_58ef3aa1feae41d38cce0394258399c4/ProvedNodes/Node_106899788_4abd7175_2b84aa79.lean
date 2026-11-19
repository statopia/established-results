import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1025086930_67bc3f64_f1af668c
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1434586624_ae0f7c4c_620ad53e
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1522233673_4e9219de_9c0d2ecc
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1654039515_890a311e_b97d8c4b
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_17601390_fc1ad531_8aedc280
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2227831066_4665857d_15cfdf6e
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_223618666_151d41a5_b8f943a8
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2294048655_a752c6ce_abc009c3
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2905769055_ea093fda_1a5305b6
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3290740256_41ef7fab_8d491c62
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3651682766_b1d1e171_56f341d9
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4042412331_12f7e441_b72eaba4
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_408083038_222cbc2d_da258cec
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4105825865_994503f7_73ea95b6
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_686620753_29e3d6fb_4b096d7a
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ExternalNodes.Node_abc8fbdb877f4aa7ba16
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ExternalNodes.Node_c59c67608b4d4d8f9a2b
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ExternalNodes.Node_abe2b50339614a34993f
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ExternalNodes.Node_28ee7468e430447982ef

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
theorem statopia_math_node_106899788_4abd7175 : ∀ (d : ℕ) (hd : 2 ≤ d) (ell : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (levK ell k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (levK ell k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := levK ell i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (levK ell k.1)
    let Eta := (k : TI) → Fin 2
    let cell : Fin Kp → TB → (k : Fin d) → Fin (levK ell k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x =>
      ∑ k : TI, (A / mesh ell k.1) * max ((ab k : ℝ) * mesh ell k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      ∑ k : TI, (|cs ab b| / mesh ell k.1) * max ((ab k : ℝ) * mesh ell k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      (2 * |cs ab b| / mesh ell i0) *
        max 0 (mesh ell i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * mesh ell i0|)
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
    let pre : TI → ℕ := fun k =>
      ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), levK ell k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % levK ell k.1, Nat.mod_lt _ (by simp only [levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, levK ell k.1
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let ops : List (ℕ × Option (Fin Kp)) :=
      (List.range Nblk).flatMap
        (fun i => (i, (none : Option (Fin Kp))) :: (List.finRange Kp).map (fun b => (i, some b)))
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St := fun st p =>
      match p.2 with
      | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
      | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b)
    let Pterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).1
    let Nterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).2
    ∃ (Theta : SSNN) (hdepth : Theta.depth = Dscan d ell)
      (hin : Theta.dim 0 = d) (hout : Theta.dim (Theta.depth + 1) = 2 ^ d + 3 * d - 2),
      (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ 2 ^ d + 4 * d - 1) ∧
        (∃ e : Fin (2 ^ d + 3 * d - 2) ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d),
          (∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ (xi : Eta) (sigma : Fin 2),
            Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                (Fin.cast hout.symm (e.symm (Sum.inl (xi, sigma)))) =
              (if (sigma : ℕ) = 0 then Pterm x xi else Nterm x xi)) ∧
          (∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ (k : TI) (gam : Fin 2),
            Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (k, gam))))) =
              Real.rpow (mesh ell k.val) (1 / 2) *
                (∑ b : Fin (levK ell k.val),
                  if (b : ℕ) % 2 = (gam : ℕ) then tent ell k.val b (x k.val) else 0)) ∧
          (∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ k : Fin d,
            Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k)) ∧
        (splitNormProduct Theta ≤
          (∏ k ∈ coordTail d, (Real.sqrt (1 + mesh ell k)) ^ (levK ell k)) *
            (∏ a : ((k : Fin d) → Fin (levK ell k)),
              Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ell i0) ^ 2 +
                ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ell k) ^ 2)) *
            (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ell k) ^ 2) ^
              (∏ k ∈ coordTail d, levK ell k)) := by
  /- @proof-region region.target-node.session.fdc3dbc86f6bb54f begin -/
  intro d hd ℓ c A hA hc
  dsimp only
  have hmem : ∀ x : Fin d, (x ∈ coordTail d) ↔ x ≠ (⟨0, by omega⟩ : Fin d) := by
    intro x
    rw [coordTail, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
    show 0 < (x : ℕ) ↔ ¬ (x : ℕ) = 0
    omega
  have hd1 : 1 ≤ d := by omega



  have hbaseVal : ∀ (W : ℕ), d ≤ W → ∀ (ein : Fin W ≃ Fin d ⊕ Fin (W - d)),
      ∃ (Θ : SSNN) (h0 : Θ.dim 0 = d) (hout : Θ.dim (Θ.depth + 1) = W),
        Θ.depth = 0 ∧ (∀ j ≤ Θ.depth + 1, Θ.dim j ≤ W) ∧ splitNormProduct Θ ≤ 1 ∧
        ∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ j : Fin W,
          Θ.eval (fun k : Fin (Θ.dim 0) => x (Fin.cast h0 k)) (Fin.cast hout.symm j) =
            (match ein j with
              | Sum.inl i => x i
              | Sum.inr _ => 0) := by
    intro W hW ein
    obtain ⟨Θ, hdep, h0, h1, hout, hsplit, hev⟩ :=
      (statopia_math_node_2227831066_4665857d d W hW ein).1
    refine ⟨Θ, h0, hout, hdep, ?_, hsplit, ?_⟩
    · intro j hj
      rw [hdep] at hj
      rcases (by omega : j = 0 ∨ j = 1) with h | h
      · rw [h, h0]
        exact hW
      · rw [h, h1]
    · intro x hx j
      exact congrFun (hev x hx) j
  have hgeoStep : ∀ (k : Fin d) (a : Fin (levK ℓ k)), 0 < mesh ℓ k →
      ∃ (Θ : SSNN) (hd : Θ.depth = 2) (h0 : Θ.dim 0 = 2)
        (hout : Θ.dim (Θ.depth + 1) = 2),
        (∀ j : ℕ, j ≤ 3 → Θ.dim j ≤ 5) ∧
          splitNormProduct Θ ≤ Real.sqrt (1 + (Real.rpow (mesh ℓ k) (1 / 2)) ^ 2) ∧
          ∀ (H z : ℝ), 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
            (fun i : Fin 2 =>
                Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then H else z)
                  (Fin.cast hout.symm i)) =
              fun i : Fin 2 =>
                if (i : ℕ) = 0
                then max H (Real.rpow (mesh ℓ k) (1 / 2) * tent ℓ k a z) else z := by
    intro k a hmesh
    obtain ⟨Θ, hd, h0, _, hout, hw, hev, hfac⟩ :=
      (statopia_math_node_686620753_29e3d6fb).1 (Real.rpow (mesh ℓ k) (1 / 2))
        (nodeCoord ℓ k a DiffSign.zero) (mesh ℓ k)
        (Real.rpow_nonneg (le_of_lt hmesh) _) hmesh
    refine ⟨Θ, hd, h0, hout, hw, hfac, ?_⟩
    intro H z hH hz
    have htent : tent ℓ k a z =
        max 0 (mesh ℓ k / 2 - |z - nodeCoord ℓ k a DiffSign.zero|) :=
      (statopia_math_node_4105825865_994503f7 d (by omega) ℓ k a).2.1 z
    rw [hev H z hH hz]
    funext i
    by_cases hi : (i : ℕ) = 0
    · simp [hi, ← htent]
    · simp [hi]

  have hKpos : ∀ k : Fin d, (0 : ℝ) < (levK ℓ k : ℝ) := by
    intro k
    simp only [levK]
    positivity
  have hmeshpos : ∀ k : Fin d, 0 < mesh ℓ k := by
    intro k
    have hk : (0 : ℝ) < (levK ℓ k : ℝ) := hKpos k
    simp only [mesh]
    exact inv_pos.mpr hk
  have hmeshne : ∀ k : Fin d, mesh ℓ k ≠ 0 := fun k => ne_of_gt (hmeshpos k)
  have htailEquiv : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} ≃ Fin (d - 1) :=
    { toFun := fun j =>
        ⟨(j.1 : ℕ) - 1, by
          have h1 : (j.1 : ℕ) < d := j.1.isLt
          have h2 : (j.1 : ℕ) ≠ 0 := fun h => j.2 (Fin.ext h)
          omega⟩
      invFun := fun i =>
        ⟨⟨(i : ℕ) + 1, by have h := i.isLt; omega⟩, by
          intro hh
          have h1 := congrArg Fin.val hh
          simp only [Fin.val_mk] at h1
          have h2 := i.isLt
          omega⟩
      left_inv := fun j => by
        apply Subtype.ext
        apply Fin.ext
        simp only [Fin.val_mk]
        have h2 : (j.1 : ℕ) ≠ 0 := fun h => j.2 (Fin.ext h)
        omega
      right_inv := fun i => by
        apply Fin.ext
        simp only [Fin.val_mk]
        have h := i.isLt
        omega }


  have hssnpNonneg : ∀ (Θ : SSNN) (j : ℕ), 0 ≤ ssnpFactor Θ j := by
    intro Θ j
    rw [ssnpFactor]
    refine Real.sSup_nonneg (fun c hcS => ?_)
    obtain ⟨I, J, _, _, hval⟩ := hcS
    rw [hval, submatrixNorm]
    split_ifs
    · rw [matOpNorm]
      exact norm_nonneg _
    · exact le_refl 0
  have hsplitNonneg : ∀ Θ : SSNN, 0 ≤ splitNormProduct Θ := by
    intro Θ
    rw [splitNormProduct]
    exact Finset.prod_nonneg (fun j _ => hssnpNonneg Θ j)





  have hlevKpos : ∀ k : Fin d, 1 ≤ levK ℓ k := by
    intro k
    have h0 : levK ℓ k ≠ 0 := by
      simp only [levK]
      positivity
    omega



  have hsqrpow : ∀ k : Fin d, (Real.rpow (mesh ℓ k) (1 / 2)) ^ 2 = mesh ℓ k := by
    intro k
    have h1 : Real.rpow (mesh ℓ k) (1 / 2) = Real.sqrt (mesh ℓ k) :=
      (Real.sqrt_eq_rpow (mesh ℓ k)).symm
    rw [h1, Real.sq_sqrt (le_of_lt (hmeshpos k))]
  have hgeoFac : ∀ k : Fin d,
      Real.sqrt (1 + (Real.rpow (mesh ℓ k) (1 / 2)) ^ 2) = Real.sqrt (1 + mesh ℓ k) := by
    intro k
    rw [hsqrpow k]
  have hsqrt1 : ∀ x : ℝ, 0 ≤ x → 1 ≤ Real.sqrt (1 + x) := by
    intro x hx
    have h0 : (0 : ℝ) ≤ 1 + x := by linarith
    have hsq : (Real.sqrt (1 + x)) ^ 2 = 1 + x := Real.sq_sqrt h0
    have hnn : 0 ≤ Real.sqrt (1 + x) := Real.sqrt_nonneg (1 + x)
    rcases le_total 1 (Real.sqrt (1 + x)) with h | h
    · exact h
    · nlinarith [hsq, hnn, hx, h]


  have hpadDim : ∀ (m W : ℕ) (hW : m ≤ W) (Θ0 : SSNN) (h0 : Θ0.dim 0 = m)
      (hout0 : Θ0.dim (Θ0.depth + 1) = m) (hw0 : ∀ j : ℕ, j ≤ Θ0.depth + 1 → Θ0.dim j ≤ W)
      (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
      ∃ (Θ : SSNN) (hin : Θ.dim 0 = W) (hout : Θ.dim (Θ.depth + 1) = W),
        Θ.depth = Θ0.depth ∧
          (∀ j : ℕ, j ≤ Θ0.depth + 1 → Θ.dim j = Θ0.dim j + (W - m)) ∧
          (∀ j : ℕ, Θ.dim j ≤ W + ((Finset.range (Θ0.depth + 2)).sup Θ0.dim - m)) ∧
          splitNormProduct Θ ≤ max 1 (splitNormProduct Θ0) := by
    intro m W hW Θ0 h0 hout0 hw0 e
    obtain ⟨Θ, hdd, hin, hout, hdim, hwdim, _, hsplit, _⟩ :=
      (statopia_math_node_4042412331_12f7e441).2 m W hW Θ0 h0 hout0 hw0 e
    exact ⟨Θ, hin, hout, hdd, hdim, hwdim, hsplit⟩
  have hpadAll : ∀ (m W : ℕ) (hW : m ≤ W) (Θ0 : SSNN) (h0 : Θ0.dim 0 = m)
      (hout0 : Θ0.dim (Θ0.depth + 1) = m) (hw0 : ∀ j : ℕ, j ≤ Θ0.depth + 1 → Θ0.dim j ≤ W)
      (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
      ∃ (Θ : SSNN) (hin : Θ.dim 0 = W) (hout : Θ.dim (Θ.depth + 1) = W),
        Θ.depth = Θ0.depth ∧
          (∀ j : ℕ, j ≤ Θ0.depth + 1 → Θ.dim j = Θ0.dim j + (W - m)) ∧
          (∀ j : ℕ, Θ.dim j ≤ W + ((Finset.range (Θ0.depth + 2)).sup Θ0.dim - m)) ∧
          splitNormProduct Θ ≤ max 1 (splitNormProduct Θ0) ∧
          ∀ (x : Fin W → ℝ), (∀ t : Fin (W - m), 0 ≤ x (e.symm (Sum.inr t))) → ∀ i : Fin W,
            Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
                (Fin.cast hout.symm i) =
              (match e i with
                | Sum.inl a =>
                  Θ0.eval
                    (fun i' : Fin (Θ0.dim 0) => x (e.symm (Sum.inl (Fin.cast h0 i'))))
                    (Fin.cast hout0.symm a)
                | Sum.inr t => x (e.symm (Sum.inr t))) := by
    intro m W hW Θ0 h0 hout0 hw0 e
    obtain ⟨Θ, hdd, hin, hout, hdim, hwdim, _, hsplit, hev⟩ :=
      (statopia_math_node_4042412331_12f7e441).2 m W hW Θ0 h0 hout0 hw0 e
    exact ⟨Θ, hin, hout, hdd, hdim, hwdim, hsplit, hev⟩



  have hgeoStepAtW : ∀ (W : ℕ), 5 ≤ W → W + 3 ≤ 2 ^ d + 4 * d - 1 →
      ∀ (k : Fin d) (a : Fin (levK ℓ k)) (e : Fin W ≃ Fin 2 ⊕ Fin (W - 2)),
      ∃ Θ, Θ.depth = 2 ∧ Θ.dim 0 = W ∧ Θ.dim (Θ.depth + 1) = W ∧
        (∀ j ≤ Θ.depth + 1, Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
        splitNormProduct Θ ≤ Real.sqrt (1 + mesh ℓ k) := by
    intro W hW hbud k a e
    obtain ⟨Θ0, hd0, h00, hout0, hw0, hfac0, _⟩ := hgeoStep k a (hmeshpos k)
    obtain ⟨Θ, hin, hout, hdd, hdim, _, hsplit⟩ :=
      hpadDim 2 W (by omega) Θ0 h00 hout0
        (fun j hj => le_trans (hw0 j (by omega)) hW) e
    refine ⟨Θ, hdd.trans hd0, hin, hout, ?_, ?_⟩
    · intro j hj
      have hj' : j ≤ Θ0.depth + 1 := by omega
      rw [hdim j hj']
      have h3 : Θ0.dim j ≤ 5 := hw0 j (by omega)
      omega
    · exact hsplit.trans (max_le (hsqrt1 _ (le_of_lt (hmeshpos k)))
        (hfac0.trans (le_of_eq (hgeoFac k))))







  have hsupLe : ∀ (Θ : SSNN) (M : ℕ), (∀ j ≤ Θ.depth + 1, Θ.dim j ≤ M) →
      (Finset.range (Θ.depth + 2)).sup Θ.dim ≤ M := by
    intro Θ M hM
    refine Finset.sup_le (fun j hj => ?_)
    exact hM j (by have := Finset.mem_range.mp hj; omega)

  have hcompW : ∀ (Θ1 Θ2 : SSNN), Θ2.dim 0 = Θ1.dim (Θ1.depth + 1) →
      ∀ (M : ℕ), (∀ j ≤ Θ1.depth + 1, Θ1.dim j ≤ M) →
        (∀ j ≤ Θ2.depth + 1, Θ2.dim j ≤ M) →
      ∃ Θ, Θ.depth = Θ1.depth + Θ2.depth ∧ Θ.dim 0 = Θ1.dim 0 ∧
        Θ.dim (Θ.depth + 1) = Θ2.dim (Θ2.depth + 1) ∧
        (∀ j ≤ Θ.depth + 1, Θ.dim j ≤ M) ∧
        splitNormProduct Θ ≤ splitNormProduct Θ1 * splitNormProduct Θ2 := by
    intro Θ1 Θ2 h12 M hM1 hM2
    obtain ⟨Θ, hdepth, hin, _, hout, _, _, hwidth, hsplit, _⟩ :=
      (statopia_math_node_4042412331_12f7e441).1 Θ1 Θ2 h12.symm
    exact ⟨Θ, hdepth, hin, hout,
      fun j hj => (hwidth j hj).trans (max_le (hsupLe Θ1 M hM1) (hsupLe Θ2 M hM2)), hsplit⟩
  have hcompValW : ∀ (Θ1 Θ2 : SSNN) (h12 : Θ1.dim (Θ1.depth + 1) = Θ2.dim 0),
      ∀ (M : ℕ), (∀ j ≤ Θ1.depth + 1, Θ1.dim j ≤ M) →
        (∀ j ≤ Θ2.depth + 1, Θ2.dim j ≤ M) →
      ∃ (Θ : SSNN) (hin : Θ.dim 0 = Θ1.dim 0)
        (hout : Θ.dim (Θ.depth + 1) = Θ2.dim (Θ2.depth + 1)),
        Θ.depth = Θ1.depth + Θ2.depth ∧
          (∀ j ≤ Θ.depth + 1, Θ.dim j ≤ M) ∧
          splitNormProduct Θ ≤ splitNormProduct Θ1 * splitNormProduct Θ2 ∧
          ∀ (x : Fin (Θ1.dim 0) → ℝ) (i : Fin (Θ2.dim (Θ2.depth + 1))),
            Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
                (Fin.cast hout.symm i) =
              Θ2.eval (fun q : Fin (Θ2.dim 0) =>
                Θ1.eval x (Fin.cast h12.symm q)) i := by
    intro Θ1 Θ2 h12 M hM1 hM2
    obtain ⟨Θ, hdepth, hin, _, hout, _, _, hwidth, hsplit, heval⟩ :=
      (statopia_math_node_4042412331_12f7e441).1 Θ1 Θ2 h12
    exact ⟨Θ, hin, hout, hdepth,
      fun j hj => (hwidth j hj).trans (max_le (hsupLe Θ1 M hM1) (hsupLe Θ2 M hM2)),
      hsplit, heval⟩

  have hcompChainW : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (W M : ℕ) (Θ0 : SSNN)
      (step : ι → SSNN) (g : ι → ℝ),
      Θ0.dim (Θ0.depth + 1) = W →
      (∀ j ≤ Θ0.depth + 1, Θ0.dim j ≤ M) →
      (∀ i ∈ s, (step i).dim 0 = W) →
      (∀ i ∈ s, (step i).dim ((step i).depth + 1) = W) →
      (∀ i ∈ s, ∀ j ≤ (step i).depth + 1, (step i).dim j ≤ M) →
      (∀ i ∈ s, 0 ≤ splitNormProduct (step i)) →
      (∀ i ∈ s, splitNormProduct (step i) ≤ g i) →
      (∀ i ∈ s, 0 ≤ g i) →
      ∃ Θ, Θ.depth = Θ0.depth + ∑ i ∈ s, (step i).depth ∧ Θ.dim 0 = Θ0.dim 0 ∧
        Θ.dim (Θ.depth + 1) = W ∧ (∀ j ≤ Θ.depth + 1, Θ.dim j ≤ M) ∧
        splitNormProduct Θ ≤ splitNormProduct Θ0 * ∏ i ∈ s, g i := by
    intro ι _ s
    induction s using Finset.induction_on with
    | empty =>
      intro W M Θ0 step g hout hw0 _ _ _ _ _ _
      exact ⟨Θ0, by simp, rfl, hout, hw0, by simp⟩
    | insert a s ha ih =>
      intro W M Θ0 step g hout hw0 hsin hsout hsw hspos hsfac hg0
      obtain ⟨Θ1, hd1, hin1, hout1, hw1, hsplit1⟩ :=
        ih W M Θ0 step g hout hw0
          (fun i hi => hsin i (Finset.mem_insert_of_mem hi))
          (fun i hi => hsout i (Finset.mem_insert_of_mem hi))
          (fun i hi => hsw i (Finset.mem_insert_of_mem hi))
          (fun i hi => hspos i (Finset.mem_insert_of_mem hi))
          (fun i hi => hsfac i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
      obtain ⟨Θ2, hd2, hin2, hout2, hw2, hsplit2⟩ :=
        hcompW Θ1 (step a) ((hsin a (Finset.mem_insert_self a s)).trans hout1.symm) M hw1
          (hsw a (Finset.mem_insert_self a s))
      refine ⟨Θ2, ?_, ?_, ?_, hw2, ?_⟩
      · rw [hd2, hd1, Finset.sum_insert ha]
        omega
      · rw [hin2, hin1]
      · rw [hout2, hsout a (Finset.mem_insert_self a s)]
      · refine hsplit2.trans ?_
        have hgpos : 0 ≤ ∏ i ∈ s, g i :=
          Finset.prod_nonneg (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
        have hstep_le : splitNormProduct (step a) ≤ g a :=
          hsfac a (Finset.mem_insert_self a s)
        have hnn : 0 ≤ splitNormProduct Θ0 * ∏ i ∈ s, g i :=
          mul_nonneg (hsplitNonneg Θ0) hgpos
        calc splitNormProduct Θ1 * splitNormProduct (step a)
            ≤ (splitNormProduct Θ0 * ∏ i ∈ s, g i) * g a :=
              mul_le_mul hsplit1 hstep_le (hspos a (Finset.mem_insert_self a s)) hnn
          _ = splitNormProduct Θ0 * ∏ i ∈ insert a s, g i := by
              rw [Finset.prod_insert ha]
              ring
  have hcompChainValW : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (W M : ℕ) (Θ0 : SSNN)
      (step : ι → SSNN) (g : ι → ℝ) (Fs : ι → (Fin W → ℝ) → (Fin W → ℝ))
      (F0 : (Fin W → ℝ) → (Fin W → ℝ)) (hin0 : Θ0.dim 0 = W)
      (hout0 : Θ0.dim (Θ0.depth + 1) = W),
      (∀ j ≤ Θ0.depth + 1, Θ0.dim j ≤ M) →
      (∀ x : Fin W → ℝ,
        (fun q : Fin W => Θ0.eval (fun j : Fin (Θ0.dim 0) => x (Fin.cast hin0 j))
          (Fin.cast hout0.symm q)) = F0 x) →
      (hin : ∀ i ∈ s, (step i).dim 0 = W) →
      (hout : ∀ i ∈ s, (step i).dim ((step i).depth + 1) = W) →
      (∀ i ∈ s, ∀ j ≤ (step i).depth + 1, (step i).dim j ≤ M) →
      (∀ i ∈ s, 0 ≤ g i) →
      (∀ i ∈ s, splitNormProduct (step i) ≤ g i) →
      (∀ (i : ι) (hi : i ∈ s) (y : Fin W → ℝ),
        (fun q : Fin W => (step i).eval
            (fun j : Fin ((step i).dim 0) => y (Fin.cast (hin i hi) j))
          (Fin.cast (hout i hi).symm q)) = Fs i y) →
      ∃ (Θ : SSNN) (Val : (Fin W → ℝ) → (Fin W → ℝ)) (hin : Θ.dim 0 = W)
        (hout : Θ.dim (Θ.depth + 1) = W),
        Θ.depth = Θ0.depth + ∑ i ∈ s, (step i).depth ∧
        (∀ j ≤ Θ.depth + 1, Θ.dim j ≤ M) ∧
        splitNormProduct Θ ≤ splitNormProduct Θ0 * ∏ i ∈ s, g i ∧
        (∀ x : Fin W → ℝ,
          (fun q : Fin W => Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm q)) = Val x) := by
    intro ι _ s
    induction s using Finset.induction_on with
    | empty =>
      intro W M Θ0 step g Fs F0 hin0 hout0 hw0 hval0 _ _ _ _ _ _
      exact ⟨Θ0, F0, hin0, hout0, by simp, hw0, by simp, hval0⟩
    | insert a s ha ih =>
      intro W M Θ0 step g Fs F0 hin0 hout0 hw0 hval0 hsin hsout hsw hg0 hsfac hsval
      obtain ⟨Θ1, Val1, hin1, hout1, hd1, hw1, hsplit1, hval1⟩ :=
        ih W M Θ0 step g Fs F0 hin0 hout0 hw0 hval0
          (fun i hi => hsin i (Finset.mem_insert_of_mem hi))
          (fun i hi => hsout i (Finset.mem_insert_of_mem hi))
          (fun i hi => hsw i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hsfac i (Finset.mem_insert_of_mem hi))
          (fun i hi y => hsval i (Finset.mem_insert_of_mem hi) y)
      obtain ⟨Θ2, hin2, hout2, hd2, hw2, hsplit2, heval2⟩ :=
        hcompValW Θ1 (step a) (hout1.trans (hsin a (Finset.mem_insert_self a s)).symm) M hw1
          (hsw a (Finset.mem_insert_self a s))
      refine ⟨Θ2, fun x => Fs a (Val1 x), hin2.trans hin1,
        hout2.trans (hsout a (Finset.mem_insert_self a s)), ?_, hw2, ?_, ?_⟩
      · rw [hd2, hd1, Finset.sum_insert ha]
        omega
      · refine hsplit2.trans ?_
        have hgnn : 0 ≤ ∏ i ∈ s, g i :=
          Finset.prod_nonneg (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
        calc splitNormProduct Θ1 * splitNormProduct (step a)
            ≤ (splitNormProduct Θ0 * ∏ i ∈ s, g i) * g a :=
              mul_le_mul hsplit1 (hsfac a (Finset.mem_insert_self a s))
                (hsplitNonneg (step a)) (mul_nonneg (hsplitNonneg Θ0) hgnn)
          _ = splitNormProduct Θ0 * ∏ i ∈ insert a s, g i := by
              rw [Finset.prod_insert ha]
              ring
      · intro x
        have hv := hsval a (Finset.mem_insert_self a s)
        funext q
        refine (heval2 (fun j : Fin (Θ1.dim 0) => x (Fin.cast hin1 j))
          (Fin.cast (hsout a (Finset.mem_insert_self a s)).symm q)).trans ?_
        have happ := congrFun (hv (fun q3 : Fin W =>
          Θ1.eval (fun j : Fin (Θ1.dim 0) => x (Fin.cast hin1 j))
            (Fin.cast hout1.symm q3))) q
        exact happ.trans (by rw [hval1 x])





  have hgeoCleanW : ∀ (W : ℕ), 5 ≤ W → W + 3 ≤ 2 ^ d + 4 * d - 1 →
      ∀ (k : Fin d) (E : Fin (levK ℓ k) → (Fin W ≃ Fin 2 ⊕ Fin (W - 2))) (Θ0 : SSNN),
      Θ0.dim (Θ0.depth + 1) = W →
      (∀ j ≤ Θ0.depth + 1, Θ0.dim j ≤ 2 ^ d + 4 * d - 1) →
      ∃ Θ, Θ.depth = Θ0.depth + 2 * levK ℓ k ∧ Θ.dim 0 = Θ0.dim 0 ∧
        Θ.dim (Θ.depth + 1) = W ∧ (∀ j ≤ Θ.depth + 1, Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
        splitNormProduct Θ ≤ splitNormProduct Θ0 * (Real.sqrt (1 + mesh ℓ k)) ^ (levK ℓ k) := by
    intro W hW hbud k E Θ0 hout hw0
    have hstepAll : ∀ b : Fin (levK ℓ k), ∃ Θ : SSNN, Θ.depth = 2 ∧ Θ.dim 0 = W ∧
        Θ.dim (Θ.depth + 1) = W ∧ (∀ j ≤ Θ.depth + 1, Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
        splitNormProduct Θ ≤ Real.sqrt (1 + mesh ℓ k) :=
      fun b => hgeoStepAtW W hW hbud k b (E b)
    choose step hstep using hstepAll
    obtain ⟨Θ, hd, hin, hout', hw, hsplit⟩ :=
      hcompChainW (Finset.univ : Finset (Fin (levK ℓ k))) W (2 ^ d + 4 * d - 1) Θ0 step
        (fun _ => Real.sqrt (1 + mesh ℓ k)) hout hw0
        (fun b _ => (hstep b).2.1)
        (fun b _ => (hstep b).2.2.1)
        (fun b _ => (hstep b).2.2.2.1)
        (fun b _ => hsplitNonneg (step b))
        (fun b _ => (hstep b).2.2.2.2)
        (fun b _ => Real.sqrt_nonneg _)
    refine ⟨Θ, ?_, hin, hout', hw, ?_⟩
    · rw [hd]
      have hsum : (∑ b ∈ Finset.univ, (step b).depth) = ∑ _b : Fin (levK ℓ k), 2 :=
        Finset.sum_congr rfl (fun b _ => (hstep b).1)
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    · refine hsplit.trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hgeoOverTailW : ∀ (W : ℕ), 5 ≤ W → W + 3 ≤ 2 ^ d + 4 * d - 1 →
      ∀ (G : (k : Fin d) → Fin (levK ℓ k) → (Fin W ≃ Fin 2 ⊕ Fin (W - 2))) (Θ0 : SSNN),
      Θ0.dim (Θ0.depth + 1) = W →
      (∀ j ≤ Θ0.depth + 1, Θ0.dim j ≤ 2 ^ d + 4 * d - 1) →
      ∃ Θ, Θ.depth = Θ0.depth + 2 * ∑ k ∈ coordTail d, levK ℓ k ∧
        Θ.dim 0 = Θ0.dim 0 ∧ Θ.dim (Θ.depth + 1) = W ∧
        (∀ j ≤ Θ.depth + 1, Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
        splitNormProduct Θ ≤ splitNormProduct Θ0 *
          ∏ k ∈ coordTail d, (Real.sqrt (1 + mesh ℓ k)) ^ (levK ℓ k) := by
    intro W hW hbud G Θ0 hout hw0
    have key : ∀ (s : Finset (Fin d)), s ⊆ coordTail d → ∀ (Θ1 : SSNN),
        Θ1.dim (Θ1.depth + 1) = W →
        (∀ j ≤ Θ1.depth + 1, Θ1.dim j ≤ 2 ^ d + 4 * d - 1) →
        ∃ Θ, Θ.depth = Θ1.depth + 2 * ∑ k ∈ s, levK ℓ k ∧
          Θ.dim 0 = Θ1.dim 0 ∧ Θ.dim (Θ.depth + 1) = W ∧
          (∀ j ≤ Θ.depth + 1, Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
          splitNormProduct Θ ≤ splitNormProduct Θ1 *
            ∏ k ∈ s, (Real.sqrt (1 + mesh ℓ k)) ^ (levK ℓ k) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ Θ1 h1out h1w
        exact ⟨Θ1, by simp, rfl, h1out, h1w, by simp⟩
      | insert a s ha ih =>
        intro hsub Θ1 h1out h1w
        obtain ⟨Θ2, hd2, hin2, hout2, hw2, hsplit2⟩ :=
          ih (fun k hk => hsub (Finset.mem_insert_of_mem hk)) Θ1 h1out h1w
        obtain ⟨Θ3, hd3, hin3, hout3, hw3, hsplit3⟩ :=
          hgeoCleanW W hW hbud a (G a) Θ2 hout2 hw2
        refine ⟨Θ3, ?_, ?_, hout3, hw3, ?_⟩
        · rw [hd3, hd2, Finset.sum_insert ha, Nat.mul_add]
          omega
        · rw [hin3, hin2]
        · refine hsplit3.trans ?_
          have hg : (0 : ℝ) ≤ (Real.sqrt (1 + mesh ℓ a)) ^ (levK ℓ a) :=
            pow_nonneg (Real.sqrt_nonneg _) _
          refine (mul_le_mul_of_nonneg_right hsplit2 hg).trans (le_of_eq ?_)
          rw [Finset.prod_insert ha]
          ring
    exact key (coordTail d) (fun _ hk => hk) Θ0 hout hw0

































  have hslots : ∀ (m W : ℕ) (p : Fin m → Fin W), Function.Injective p →
      ∃ e : Fin W ≃ Fin m ⊕ Fin (W - m), ∀ i : Fin m, e.symm (Sum.inl i) = p i := by
    intro m W p hp
    classical
    set q : Fin W → Prop := fun x => x ∈ Set.range p with hq
    set eA : {x : Fin W // q x} ≃ Fin m :=
      { toFun := fun x => Classical.choose x.2
        invFun := fun i => ⟨p i, ⟨i, rfl⟩⟩
        left_inv := fun x => Subtype.ext (Classical.choose_spec x.2)
        right_inv := fun i =>
          hp (Classical.choose_spec (show q (p i) from ⟨i, rfl⟩)) } with heA
    have hA : Fintype.card {x : Fin W // q x} = m := by
      rw [Fintype.card_congr eA, Fintype.card_fin]
    have hB : Fintype.card {x : Fin W // ¬ q x} = W - m := by
      rw [Fintype.card_subtype_compl q, hA, Fintype.card_fin]
    set eB : {x : Fin W // ¬ q x} ≃ Fin (W - m) :=
      (Fintype.equivFin _).trans (finCongr hB) with heB
    refine ⟨(Equiv.sumCompl q).symm.trans (Equiv.sumCongr eA eB), ?_⟩
    intro i
    show (Equiv.sumCompl q) ((Equiv.sumCongr eA eB).symm (Sum.inl i)) = p i
    have hc : q (p i) := ⟨i, rfl⟩
    have hp1 : (Equiv.sumCompl q) (Sum.inl (⟨p i, hc⟩ : {x : Fin W // q x})) = p i := by
      rw [← Equiv.sumCompl_symm_apply_of_pos (p := q) hc]
      exact Equiv.apply_symm_apply _ _
    rw [show (Equiv.sumCongr eA eB).symm (Sum.inl i) = Sum.inl (eA.symm i) from rfl]
    rw [show eA.symm i = (⟨p i, hc⟩ : {x : Fin W // q x}) from rfl]
    exact hp1
  have hcardTI : Fintype.card {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} = d - 1 := by
    rw [Fintype.card_congr htailEquiv, Fintype.card_fin]
  have hcardEta : Fintype.card ((k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2)
      = 2 ^ (d - 1) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Finset.prod_const, Finset.card_univ, hcardTI]
  have hcardA : Fintype.card
      (((k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2) = 2 ^ d := by
    rw [Fintype.card_prod, hcardEta, Fintype.card_fin]
    have h1 : 1 ≤ d := hd1
    rw [← pow_succ, Nat.sub_add_cancel h1]
  have hcardB : Fintype.card
      ({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} × Fin 2) = 2 * (d - 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, hcardTI]
    ring
  have hcardBC : Fintype.card
      (({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} × Fin 2) ⊕ Fin d)
      = 2 * (d - 1) + d := by
    rw [Fintype.card_sum, hcardB, Fintype.card_fin]
  have hcardChan : Fintype.card
      ((((k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2) ⊕
        (({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} × Fin 2) ⊕ Fin d))
      = 2 ^ d + 3 * d - 2 := by
    rw [Fintype.card_sum, hcardA, hcardBC]
    omega
  let Achan := ((k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2
  let Bchan := ({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} × Fin 2)
  let e0 : Fin (2 ^ d + 3 * d - 2) ≃ Achan ⊕ (Bchan ⊕ Fin d) :=
    (finCongr hcardChan.symm).trans (Fintype.equivFin _).symm
  obtain ⟨ein, hein⟩ := hslots d (2 ^ d + 3 * d - 2)
    (fun k : Fin d => e0.symm (Sum.inr (Sum.inr k)))
    (fun k k' h => by
      have h1 : Sum.inr (Sum.inr k) = Sum.inr (Sum.inr k') := e0.symm.injective h
      simpa using h1)
  have hwire : ∀ (m : ℕ) (cc : Fin m → Achan ⊕ (Bchan ⊕ Fin d)), Function.Injective cc →
      ∃ E : Fin (2 ^ d + 3 * d - 2) ≃ Fin m ⊕ Fin (2 ^ d + 3 * d - 2 - m),
        ∀ j : Fin m, E.symm (Sum.inl j) = e0.symm (cc j) := by
    intro m cc hcc
    obtain ⟨E, hE⟩ := hslots m (2 ^ d + 3 * d - 2) (fun j => e0.symm (cc j))
      (fun j j' h => hcc (e0.symm.injective h))
    exact ⟨E, hE⟩
  let gchan : (k : Fin d) → Fin (levK ℓ k) → Fin 2 → Achan ⊕ (Bchan ⊕ Fin d) := fun k b j =>
    if (j : ℕ) = 0
    then Sum.inr (Sum.inl ((if h : k = (⟨0, by omega⟩ : Fin d) then
        htailEquiv.symm ⟨0, by omega⟩ else ⟨k, h⟩),
      (⟨(b : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)))
    else Sum.inr (Sum.inr k)
  have hgchan : ∀ (k : Fin d) (b : Fin (levK ℓ k)), Function.Injective (gchan k b) := by
    intro k b j j' h
    have h2 : (if (j : ℕ) = 0
        then Sum.inr (Sum.inl ((if h : k = (⟨0, by omega⟩ : Fin d) then
            htailEquiv.symm ⟨0, by omega⟩ else ⟨k, h⟩),
          (⟨(b : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)))
        else Sum.inr (Sum.inr k))
      = (if (j' : ℕ) = 0
        then Sum.inr (Sum.inl ((if h : k = (⟨0, by omega⟩ : Fin d) then
            htailEquiv.symm ⟨0, by omega⟩ else ⟨k, h⟩),
          (⟨(b : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)))
        else Sum.inr (Sum.inr k)) := h
    have key : ∀ j : Fin 2, (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by
      intro j
      have := j.isLt
      omega
    rcases key j with hj | hj <;> rcases key j' with hj' | hj'
    · exact Fin.ext (by rw [hj, hj'])
    · exfalso
      rw [if_pos hj, if_neg (by omega : ¬ ((j' : ℕ) = 0))] at h2
      injection h2 with h3
      cases h3
    · exfalso
      rw [if_neg (by omega : ¬ ((j : ℕ) = 0)), if_pos hj'] at h2
      injection h2 with h3
      cases h3
    · exact Fin.ext (by rw [hj, hj'])
  let Gwire : (k : Fin d) → Fin (levK ℓ k) →
      (Fin (2 ^ d + 3 * d - 2) ≃ Fin 2 ⊕ Fin (2 ^ d + 3 * d - 2 - 2)) :=
    fun k b => Classical.choose (hwire 2 (gchan k b) (hgchan k b))
  let ichan : ((k : Fin d) → Fin (levK ℓ k)) → Fin ((d - 1) + 2) → Achan ⊕ (Bchan ⊕ Fin d) :=
    fun a j =>
      if (j : ℕ) = 0 then
        Sum.inl ((fun k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} =>
            (⟨(a k.1 : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)),
          (if 0 ≤ c a then (⟨0, by omega⟩ : Fin 2) else ⟨1, by omega⟩))
      else Sum.inr (Sum.inr (⟨(j : ℕ) - 1, by omega⟩ : Fin d))
  have hichan : ∀ a : (k : Fin d) → Fin (levK ℓ k), Function.Injective (ichan a) := by
    intro a j j' h
    have h2 : (if (j : ℕ) = 0 then
        Sum.inl ((fun k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} =>
            (⟨(a k.1 : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)),
          (if 0 ≤ c a then (⟨0, by omega⟩ : Fin 2) else ⟨1, by omega⟩))
        else Sum.inr (Sum.inr (⟨(j : ℕ) - 1, by omega⟩ : Fin d)))
      = (if (j' : ℕ) = 0 then
        Sum.inl ((fun k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} =>
            (⟨(a k.1 : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)),
          (if 0 ≤ c a then (⟨0, by omega⟩ : Fin 2) else ⟨1, by omega⟩))
        else Sum.inr (Sum.inr (⟨(j' : ℕ) - 1, by omega⟩ : Fin d))) := h
    by_cases hj : (j : ℕ) = 0 <;> by_cases hj' : (j' : ℕ) = 0
    · exact Fin.ext (by rw [hj, hj'])
    · exfalso
      rw [if_pos hj, if_neg hj'] at h2
      cases h2
    · exfalso
      rw [if_neg hj, if_pos hj'] at h2
      cases h2
    · rw [if_neg hj, if_neg hj'] at h2
      injection h2 with h3
      injection h3 with h4
      have h5 : (j : ℕ) - 1 = (j' : ℕ) - 1 := congrArg Fin.val h4
      have hlt : (j : ℕ) < (d - 1) + 2 := j.isLt
      have hlt' : (j' : ℕ) < (d - 1) + 2 := j'.isLt
      exact Fin.ext (by omega)
  let Ewire : ((k : Fin d) → Fin (levK ℓ k)) →
      (Fin (2 ^ d + 3 * d - 2) ≃ Fin ((d - 1) + 2) ⊕
        Fin (2 ^ d + 3 * d - 2 - ((d - 1) + 2))) :=
    fun a => Classical.choose (hwire ((d - 1) + 2) (ichan a) (hichan a))
  let rchan : Fin (2 * ((∏ k ∈ coordTail d, levK ℓ k) - (∏ k ∈ coordTail d, min 2 (levK ℓ k)))) →
      Fin ((d - 1) + 1) → Achan ⊕ (Bchan ⊕ Fin d) :=
    fun i j =>
      if (j : ℕ) = 0 then
        Sum.inl ((fun k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} =>
            (⟨0, by norm_num⟩ : Fin 2)),
          (if (i : ℕ) % 2 = 0 then (⟨0, by omega⟩ : Fin 2) else ⟨1, by omega⟩))
      else Sum.inr (Sum.inr (⟨(j : ℕ), by omega⟩ : Fin d))
  have hrchan : ∀ i : Fin (2 * ((∏ k ∈ coordTail d, levK ℓ k) -
      (∏ k ∈ coordTail d, min 2 (levK ℓ k)))), Function.Injective (rchan i) := by
    intro i j j' h
    have h2 : (if (j : ℕ) = 0 then
        Sum.inl ((fun k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} =>
            (⟨0, by norm_num⟩ : Fin 2)),
          (if (i : ℕ) % 2 = 0 then (⟨0, by omega⟩ : Fin 2) else ⟨1, by omega⟩))
        else Sum.inr (Sum.inr (⟨(j : ℕ), by omega⟩ : Fin d)))
      = (if (j' : ℕ) = 0 then
        Sum.inl ((fun k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} =>
            (⟨0, by norm_num⟩ : Fin 2)),
          (if (i : ℕ) % 2 = 0 then (⟨0, by omega⟩ : Fin 2) else ⟨1, by omega⟩))
        else Sum.inr (Sum.inr (⟨(j' : ℕ), by omega⟩ : Fin d))) := h
    by_cases hj : (j : ℕ) = 0 <;> by_cases hj' : (j' : ℕ) = 0
    · exact Fin.ext (by rw [hj, hj'])
    · exfalso
      rw [if_pos hj, if_neg hj'] at h2
      cases h2
    · exfalso
      rw [if_neg hj, if_pos hj'] at h2
      cases h2
    · rw [if_neg hj, if_neg hj'] at h2
      injection h2 with h3
      injection h3 with h4
      have h5 : ((⟨(j : ℕ), by omega⟩ : Fin d) : ℕ) = ((⟨(j' : ℕ), by omega⟩ : Fin d) : ℕ) :=
        congrArg Fin.val h4
      exact Fin.ext (by simpa using h5)
  let ABwire : Fin (2 * ((∏ k ∈ coordTail d, levK ℓ k) - (∏ k ∈ coordTail d, min 2 (levK ℓ k)))) →
      (k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin (levK ℓ k.1) :=
    fun _ k => ⟨0, by have := hlevKpos k.1; omega⟩
  let Fwire : Fin (2 * ((∏ k ∈ coordTail d, levK ℓ k) - (∏ k ∈ coordTail d, min 2 (levK ℓ k)))) →
      (Fin (2 ^ d + 3 * d - 2) ≃ Fin ((d - 1) + 1) ⊕
        Fin (2 ^ d + 3 * d - 2 - ((d - 1) + 1))) :=
    fun i => Classical.choose (hwire ((d - 1) + 1) (rchan i) (hrchan i))
  have hminZero : ∀ R : ℝ, 0 ≤ R → min 0 R = 0 := fun R hR => min_eq_left hR
  have hmaxZero : ∀ q : ℝ, q ≤ 0 → max 0 q = 0 := fun q hq => max_eq_left hq
  have hzeroIns : ∀ (H m : ℝ), 0 ≤ H → 0 ≤ m → max H (0 - m) = H := by
    intro H m hH hm
    rw [max_eq_left]
    linarith
  have hzeroCell : ∀ (H N m : ℝ), 0 ≤ H → 0 ≤ N → 0 ≤ m →
      max H (0 - m) = H ∧ max N (0 - m) = N := by
    intro H N m hH hN hm
    exact ⟨by rw [max_eq_left]; linarith, by rw [max_eq_left]; linarith⟩




  have hprodNblk : (∏ k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}, levK ℓ k.1)
      = ∏ k ∈ coordTail d, levK ℓ k :=
    (Finset.prod_subtype (coordTail d) hmem (fun k => levK ℓ k)).symm
  have hprodPblk : (∏ k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}, min 2 (levK ℓ k.1))
      = ∏ k ∈ coordTail d, min 2 (levK ℓ k) :=
    (Finset.prod_subtype (coordTail d) hmem (fun k => min 2 (levK ℓ k))).symm
  have hsumTail : (∑ k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}, levK ℓ k.1)
      = ∑ k ∈ coordTail d, levK ℓ k :=
    (Finset.sum_subtype (coordTail d) hmem (fun k => levK ℓ k)).symm
  have hdigLt : ∀ (i : ℕ)
      (pre : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} → ℕ)
      (k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}),
      (i / pre k) % levK ℓ k.1 < levK ℓ k.1 := by
    intro i pre k
    exact Nat.mod_lt _ (by have := hlevKpos k.1; omega)
  have hresetCount :
      2 * ((∏ k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}, levK ℓ k.1) -
            (∏ k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}, min 2 (levK ℓ k.1)))
        = 2 * ((∏ k ∈ coordTail d, levK ℓ k) - (∏ k ∈ coordTail d, min 2 (levK ℓ k))) := by
    rw [hprodNblk, hprodPblk]
  have hDscanShape : Dscan d ℓ
      = 2 * (∑ k ∈ coordTail d, levK ℓ k) + 2 * (∏ k : Fin d, levK ℓ k) +
        4 * ((∏ k ∈ coordTail d, levK ℓ k) - (∏ k ∈ coordTail d, min 2 (levK ℓ k))) := rfl






  obtain ⟨ΘC, hiC, hoC, eC, hdC, hwC, hPNC, hxC, hzC, hsC⟩ :=
    statopia_math_node_1434586624_ae0f7c4c d hd ℓ c A hA hc
  have hW5 : 5 ≤ 2 ^ d + 3 * d - 2 := by
    have h4 : 4 ≤ 2 ^ d := by
      have h : 2 ^ 2 ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hd
      have h2 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rwa [h2] at h
    omega
  have hbudW : 2 ^ d + 3 * d - 2 + 3 ≤ 2 ^ d + 4 * d - 1 := by
    have h4 : 0 < 2 ^ d := by positivity
    omega
  have hprodT : (∏ k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)},
      (Real.sqrt (1 + mesh ℓ k.1)) ^ (levK ℓ k.1))
      = ∏ k ∈ coordTail d, (Real.sqrt (1 + mesh ℓ k)) ^ (levK ℓ k) :=
    (Finset.prod_subtype (coordTail d) hmem
      (fun k => (Real.sqrt (1 + mesh ℓ k)) ^ (levK ℓ k))).symm
  have hbridge := (statopia_math_node_3290740256_41ef7fab d hd ℓ c A hA hc).1
  obtain ⟨Θ, hinG, houtG, hexp, hwid, hnorm, hval⟩ :=
    statopia_math_node_1025086930_67bc3f64 d hd ℓ (⟨0, by omega⟩ : Fin d) rfl
      (2 ^ d + 3 * d - 2) (2 ^ d + 4 * d - 1) hW5 hbudW eC ΘC hoC hwC
  have hfun : ∀ (x : Fin d → ℝ),
      (fun j : Fin (Θ.dim 0) => x (Fin.cast hiC (Fin.cast hinG j)))
        = fun j : Fin (Θ.dim 0) => x (Fin.cast (hinG.trans hiC) j) := by
    intro x
    funext j
    congr 1
  have g1 : ∀ (x : Fin d → ℝ), x ∈ unitCube d →
      ∀ (xi : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} → Fin 2) (sigma : Fin 2),
        0 ≤ ΘC.eval (fun j : Fin (ΘC.dim 0) => x (Fin.cast hiC j))
          (Fin.cast hoC.symm (eC.symm (Sum.inl (xi, sigma)))) := by
    intro x hx xi sigma
    have hp := hPNC x hx xi sigma
    have hb := (statopia_math_node_408083038_222cbc2d d hd ℓ c A hA hc).2.2.1 xi x hx
    rw [hp]
    obtain ⟨ha1, _, ha3, _⟩ := hb
    split_ifs with hs
    · rw [← (hbridge xi x hx).1]
      exact ha1
    · rw [← (hbridge xi x hx).2]
      exact ha3
  have g2 : ∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ k : Fin d,
      ΘC.eval (fun j : Fin (ΘC.dim 0) => x (Fin.cast hiC j))
        (Fin.cast hoC.symm (eC.symm (Sum.inr (Sum.inr k)))) ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx k
    rw [hxC x hx k]
    exact hx k
  have g3 : ∀ (x : Fin d → ℝ), x ∈ unitCube d →
      ∀ (k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) (gam : Fin 2),
        ΘC.eval (fun j : Fin (ΘC.dim 0) => x (Fin.cast hiC j))
          (Fin.cast hoC.symm (eC.symm (Sum.inr (Sum.inl (k, gam))))) = 0 := by
    intro x hx k gam
    exact hzC x hx k gam
  refine ⟨Θ, ?_, hinG.trans hiC, houtG, hwid, ⟨eC, ?_, ?_, ?_⟩, ?_⟩
  · rw [hexp, hdC, hDscanShape, hsumTail, hprodNblk, hprodPblk]
    omega
  · intro x hx xi sigma
    have h := hval (fun j : Fin (ΘC.dim 0) => x (Fin.cast hiC j))
      (g1 x hx) (g2 x hx) (g3 x hx) (eC.symm (Sum.inl (xi, sigma)))
    dsimp only at h
    rw [hfun x] at h
    rw [Equiv.apply_symm_apply] at h
    refine h.trans ?_
    refine (hPNC x hx xi sigma).trans ?_
    by_cases hs : (sigma : ℕ) = 0
    · rw [if_pos hs, if_pos hs]
      exact (hbridge xi x hx).1.symm
    · rw [if_neg hs, if_neg hs]
      exact (hbridge xi x hx).2.symm
  · intro x hx k gam
    have h := hval (fun j : Fin (ΘC.dim 0) => x (Fin.cast hiC j))
      (g1 x hx) (g2 x hx) (g3 x hx) (eC.symm (Sum.inr (Sum.inl (k, gam))))
    dsimp only at h
    rw [hfun x] at h
    rw [Equiv.apply_symm_apply] at h
    refine h.trans ?_
    simp only [hxC x hx k.val]
  · intro x hx k
    have h := hval (fun j : Fin (ΘC.dim 0) => x (Fin.cast hiC j))
      (g1 x hx) (g2 x hx) (g3 x hx) (eC.symm (Sum.inr (Sum.inr k)))
    dsimp only at h
    rw [hfun x] at h
    rw [Equiv.apply_symm_apply] at h
    refine h.trans ?_
    exact hxC x hx k
  · rw [hprodT] at hnorm
    have hT : (0 : ℝ) ≤ ∏ k ∈ coordTail d, (Real.sqrt (1 + mesh ℓ k)) ^ (levK ℓ k) :=
      Finset.prod_nonneg (fun k _ => pow_nonneg (Real.sqrt_nonneg _) _)
    refine hnorm.trans ?_
    refine (mul_le_mul_of_nonneg_right hsC hT).trans (le_of_eq ?_)
    ring
  /- @proof-region region.target-node.session.fdc3dbc86f6bb54f end -/

end
end Statlib.Imported

