import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_387de9b3c1e94973a7f5
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
namespace Statlib.Imported.SharpSerialManual
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SharpSerialManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SharpSerialManual))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem sharp_statopia_math_node_4244355757_f09de38c : ∀ (d D : ℕ) (w : ℕ → ℕ) (Θ : PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet d D w)
    (hw : w (D + 1) = 1)
    (a mu nu c : ℝ) (wa : ℕ → ℕ)
    (Θa : PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet (w 0 + 1) (D + 1) wa)
    (hD : 1 ≤ D) (hmu : 0 < mu) (hnu : nu * mu = a) (hc : 0 < c)
    (hwa0 : wa 0 = w 0 + 1) (hwaout : wa (D + 1) = w 0 + 1)
    (hwamid : ∀ k : ℕ, 1 ≤ k → k ≤ D → wa k = w k + (w 0 + 1))
    (L0 : Fin (wa 0) ≃ (Fin 1 ⊕ Fin (w 0)))
    (Lk : (k : ℕ) → 1 ≤ k → k ≤ D →
      Fin (wa k) ≃ ((Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w k)))
    (LE : Fin (wa (D + 1)) ≃ (Fin 1 ⊕ Fin (w 0)))
    (hW0 :
      ∀ (r : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w 1)) (cc : Fin 1 ⊕ Fin (w 0)),
        Θa.W ⟨0, Nat.succ_pos (D + 1)⟩ ((Lk 1 le_rfl hD).symm r) (L0.symm cc)
          = Sum.elim
              (fun r' : Fin 1 ⊕ Fin (w 0) => if r' = cc then (1 : ℝ) else 0)
              (fun t : Fin (w 1) =>
                Sum.elim (fun _ : Fin 1 => (0 : ℝ))
                  (fun s : Fin (w 0) => mu * Θ.W ⟨0, Nat.succ_pos D⟩ t s) cc) r)
    (hb0 :
      ∀ r : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w 1),
        Θa.b ⟨0, Nat.succ_pos (D + 1)⟩ ((Lk 1 le_rfl hD).symm r)
          = Sum.elim (fun _ : Fin 1 ⊕ Fin (w 0) => (0 : ℝ))
              (fun t : Fin (w 1) => mu * Θ.b ⟨0, Nat.succ_pos D⟩ t) r)
    (hWk :
      ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkD : k + 1 ≤ D)
        (r : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w (k + 1)))
        (cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w k)),
        Θa.W ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_succ_le hkD) (Nat.le_succ D))⟩
            ((Lk (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD).symm r)
            ((Lk k hk1 (Nat.le_of_succ_le hkD)).symm cc)
          = Sum.elim
              (fun r' : Fin 1 ⊕ Fin (w 0) =>
                Sum.elim (fun c' : Fin 1 ⊕ Fin (w 0) => if r' = c' then (1 : ℝ) else 0)
                  (fun _ : Fin (w k) => (0 : ℝ)) cc)
              (fun t : Fin (w (k + 1)) =>
                Sum.elim (fun _ : Fin 1 ⊕ Fin (w 0) => (0 : ℝ))
                  (fun s : Fin (w k) =>
                    Θ.W ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hkD)⟩ t s) cc) r)
    (hbk :
      ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkD : k + 1 ≤ D)
        (r : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w (k + 1))),
        Θa.b ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_succ_le hkD) (Nat.le_succ D))⟩
            ((Lk (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD).symm r)
          = Sum.elim (fun _ : Fin 1 ⊕ Fin (w 0) => (0 : ℝ))
              (fun t : Fin (w (k + 1)) =>
                mu * Θ.b ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hkD)⟩ t) r)
    (hWD :
      ∀ (j : Fin 1 ⊕ Fin (w 0)) (cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w D)),
        Θa.W ⟨D, Nat.lt_succ_of_le (Nat.le_succ D)⟩ (LE.symm j)
            ((Lk D hD le_rfl).symm cc)
          = Sum.elim
              (fun _ : Fin 1 =>
                Sum.elim
                  (fun c' : Fin 1 ⊕ Fin (w 0) =>
                    Sum.elim (fun _ : Fin 1 => c) (fun _ : Fin (w 0) => (0 : ℝ)) c')
                  (fun t : Fin (w D) =>
                    c * nu * Θ.W ⟨D, Nat.lt_succ_self D⟩ ⟨0, hw.symm ▸ Nat.one_pos⟩ t) cc)
              (fun r : Fin (w 0) =>
                Sum.elim
                  (fun c' : Fin 1 ⊕ Fin (w 0) =>
                    Sum.elim (fun _ : Fin 1 => (0 : ℝ))
                      (fun s : Fin (w 0) => if r = s then (1 : ℝ) else 0) c')
                  (fun _ : Fin (w D) => (0 : ℝ)) cc) j)
    (hbD :
      ∀ j : Fin 1 ⊕ Fin (w 0),
        Θa.b ⟨D, Nat.lt_succ_of_le (Nat.le_succ D)⟩ (LE.symm j)
          = Sum.elim
              (fun _ : Fin 1 =>
                c * a * Θ.b ⟨D, Nat.lt_succ_self D⟩ ⟨0, hw.symm ▸ Nat.one_pos⟩)
              (fun _ : Fin (w 0) => (0 : ℝ)) j)
    (v : Fin (w 0 + 1) → ℝ) (hv : ∀ k : Fin (w 0 + 1), 0 ≤ v k)
    (hSx : 0 ≤ v ⟨0, Nat.succ_pos (w 0)⟩
      + a * PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet.eval Θ hw (fun i : Fin (w 0) => v (Fin.succ i)))
    (j : Fin 1 ⊕ Fin (w 0)),
    (PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet.hidVec Θa (D + 1)
        (fun i : Fin (wa 0) =>
          Sum.elim (fun _ : Fin 1 => v ⟨0, Nat.succ_pos (w 0)⟩)
            (fun i' : Fin (w 0) => v (Fin.succ i')) (L0 i))
        (LE.symm j) : ℝ)
      = Sum.elim
          (fun _ : Fin 1 =>
            c * (v ⟨0, Nat.succ_pos (w 0)⟩
              + a * PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet.eval Θ hw (fun i : Fin (w 0) => v (Fin.succ i))))
          (fun i : Fin (w 0) => v (Fin.succ i)) j := by
  /- @proof-region region.native.F367_Node_4244355757_f09de38c_88dd1600 begin -/
  intro d D w Θ hw a mu nu c wa Θa hD hmu hnu hc hwa0 hwaout hwamid L0 Lk LE hW0 hb0 hWk hbk hWD hbD v hv hSx j
  classical
  set S : ℝ := v ⟨0, Nat.succ_pos (w 0)⟩ with hSdef
  set x : Fin (w 0) → ℝ := fun i => v (Fin.succ i) with hxdef
  have hSnn : 0 ≤ S := by rw [hSdef]; exact hv _
  have hxnn : ∀ i : Fin (w 0), 0 ≤ x i := by intro i; rw [hxdef]; exact hv (Fin.succ i)
  have hrelu_nonneg : ∀ z : ℝ, 0 ≤ z → PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.relu z = z := by
    intro z hz
    show max z 0 = z
    exact le_antisymm (max_le le_rfl hz) (le_max_left z 0)
  have hrelu_nonpos : ∀ z : ℝ, z ≤ 0 → PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.relu z = 0 := by
    intro z hz
    show max z 0 = 0
    exact le_antisymm (max_le hz le_rfl) (le_max_right z 0)
  have hrelu_mul : ∀ r : ℝ, PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.relu (mu * r) = mu * PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.relu r := by
    intro r
    by_cases h : 0 ≤ r
    · rw [hrelu_nonneg r h, hrelu_nonneg (mu * r) (by nlinarith)]
    · have hr : r ≤ 0 := le_of_lt (lt_of_not_ge h)
      have h2 : mu * r ≤ 0 := by nlinarith
      rw [hrelu_nonpos r hr, hrelu_nonpos (mu * r) h2, mul_zero]
  have hSx' : 0 ≤ S + a * PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet.eval Θ hw x := by
    rw [hSdef, hxdef]
    exact hSx
  set u : Fin (wa 0) → ℝ := fun i => Sum.elim (fun _ : Fin 1 => v ⟨0, Nat.succ_pos (w 0)⟩) (fun i' : Fin (w 0) => v (Fin.succ i')) (L0 i) with hudef
  set Pe : (Fin 1 ⊕ Fin (w 0)) → ℝ := fun z => Sum.elim (fun _ : Fin 1 => S) (fun i' : Fin (w 0) => x i') z with hPe
  have hPe_inl : ∀ a : Fin 1, Pe (Sum.inl a) = S := fun a => rfl
  have hPe_inr : ∀ i : Fin (w 0), Pe (Sum.inr i) = x i := fun i => rfl
  have hu : ∀ cc : Fin 1 ⊕ Fin (w 0), u (L0.symm cc) = Pe cc := by
    intro cc
    show Sum.elim (fun _ : Fin 1 => v ⟨0, Nat.succ_pos (w 0)⟩) (fun i' : Fin (w 0) => v (Fin.succ i')) (L0 (L0.symm cc))
      = Sum.elim (fun _ : Fin 1 => S) (fun i' : Fin (w 0) => x i') cc
    rw [Equiv.apply_symm_apply]
  have hstepA : ∀ (k : ℕ) (hk : k < D + 1) (i : Fin (wa (k + 1))),
      hidVec Θa (k + 1) u i
        = PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.relu ((∑ j : Fin (wa k), Θa.W ⟨k, Nat.lt_succ_of_lt hk⟩ i j * hidVec Θa k u j)
          + Θa.b ⟨k, Nat.lt_succ_of_lt hk⟩ i) := by
    intro k hk i
    simp [hidVec, hk]
  have hstepB : ∀ (k : ℕ) (hk : k < D) (t : Fin (w (k + 1))),
      hidVec Θ (k + 1) x t
        = PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.relu ((∑ j : Fin (w k), Θ.W ⟨k, Nat.lt_succ_of_lt hk⟩ t j * hidVec Θ k x j)
          + Θ.b ⟨k, Nat.lt_succ_of_lt hk⟩ t) := by
    intro k hk t
    simp [hidVec, hk]
  have key : ∀ (n : ℕ) (hn : 1 ≤ n) (hnD : n ≤ D),
      (∀ z : Fin 1 ⊕ Fin (w 0), hidVec Θa n u ((Lk n hn hnD).symm (Sum.inl z)) = Pe z) ∧
      (∀ t : Fin (w n), hidVec Θa n u ((Lk n hn hnD).symm (Sum.inr t)) = mu * hidVec Θ n x t) := by
    intro n hn1
    refine Nat.le_induction (m := 1) (P := fun n hn' => ∀ hnD : n ≤ D,
      (∀ z : Fin 1 ⊕ Fin (w 0), hidVec Θa n u ((Lk n hn' hnD).symm (Sum.inl z)) = Pe z) ∧
      (∀ t : Fin (w n), hidVec Θa n u ((Lk n hn' hnD).symm (Sum.inr t)) = mu * hidVec Θ n x t)) ?_ ?_ n hn1
    · intro hnD
      have hD1 : 0 < D + 1 := by omega
      constructor
      · intro z
        set i : Fin (wa 1) := (Lk 1 le_rfl hnD).symm (Sum.inl z) with hidef
        have hunf : hidVec Θa 1 u i
            = PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.relu ((∑ j : Fin (wa 0), Θa.W ⟨0, Nat.lt_succ_of_lt hD1⟩ i j * hidVec Θa 0 u j)
              + Θa.b ⟨0, Nat.lt_succ_of_lt hD1⟩ i) := hstepA 0 hD1 i
        have hpt : ∀ cc : Fin 1 ⊕ Fin (w 0),
            Θa.W ⟨0, Nat.lt_succ_of_lt hD1⟩ i (L0.symm cc) * hidVec Θa 0 u (L0.symm cc)
              = (if z = cc then (1:ℝ) else 0) * Pe cc := by
          intro cc
          have h0 : hidVec Θa 0 u (L0.symm cc) = u (L0.symm cc) := rfl
          rw [hW0 (Sum.inl z) cc, h0, hu cc]
          simp
        have hsum : (∑ j : Fin (wa 0), Θa.W ⟨0, Nat.lt_succ_of_lt hD1⟩ i j * hidVec Θa 0 u j) = Pe z := by
          rw [← Equiv.sum_comp L0.symm]
          have hA : (∑ cc : Fin 1 ⊕ Fin (w 0), Θa.W ⟨0, Nat.lt_succ_of_lt hD1⟩ i (L0.symm cc) * hidVec Θa 0 u (L0.symm cc))
              = ∑ cc : Fin 1 ⊕ Fin (w 0), (if z = cc then (1:ℝ) else 0) * Pe cc :=
            Finset.sum_congr rfl (fun cc _ => hpt cc)
          rw [hA]
          simpa using Finset.sum_boole_mul (Finset.univ : Finset (Fin 1 ⊕ Fin (w 0))) Pe z
        have hbias : Θa.b ⟨0, Nat.lt_succ_of_lt hD1⟩ i = 0 := by
          rw [hb0 (Sum.inl z)]
          simp
        rw [hunf, hsum, hbias]
        rcases z with a' | i'
        · rw [hPe_inl a', add_zero]
          exact hrelu_nonneg S hSnn
        · rw [hPe_inr i', add_zero]
          exact hrelu_nonneg (x i') (hxnn i')
      · intro t
        set i : Fin (wa 1) := (Lk 1 le_rfl hnD).symm (Sum.inr t) with hidef
        have hunf : hidVec Θa 1 u i
            = PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.relu ((∑ j : Fin (wa 0), Θa.W ⟨0, Nat.lt_succ_of_lt hD1⟩ i j * hidVec Θa 0 u j)
              + Θa.b ⟨0, Nat.lt_succ_of_lt hD1⟩ i) := hstepA 0 hD1 i
        have hpt : ∀ cc : Fin 1 ⊕ Fin (w 0),
            Θa.W ⟨0, Nat.lt_succ_of_lt hD1⟩ i (L0.symm cc) * hidVec Θa 0 u (L0.symm cc)
              = (Sum.elim (fun _ : Fin 1 => (0:ℝ)) (fun s : Fin (w 0) => mu * Θ.W ⟨0, Nat.lt_succ_of_lt hD⟩ t s) cc) * Pe cc := by
          intro cc
          have h0 : hidVec Θa 0 u (L0.symm cc) = u (L0.symm cc) := rfl
          rw [hW0 (Sum.inr t) cc, h0, hu cc]
          simp
        have hsum : (∑ j : Fin (wa 0), Θa.W ⟨0, Nat.lt_succ_of_lt hD1⟩ i j * hidVec Θa 0 u j)
            = mu * ∑ s : Fin (w 0), Θ.W ⟨0, Nat.lt_succ_of_lt hD⟩ t s * x s := by
          rw [← Equiv.sum_comp L0.symm]
          have hA : (∑ cc : Fin 1 ⊕ Fin (w 0), Θa.W ⟨0, Nat.lt_succ_of_lt hD1⟩ i (L0.symm cc) * hidVec Θa 0 u (L0.symm cc))
              = ∑ cc : Fin 1 ⊕ Fin (w 0), (Sum.elim (fun _ : Fin 1 => (0:ℝ)) (fun s : Fin (w 0) => mu * Θ.W ⟨0, Nat.lt_succ_of_lt hD⟩ t s) cc) * Pe cc :=
            Finset.sum_congr rfl (fun cc _ => hpt cc)
          rw [hA]
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, hPe_inr]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring
        have hbias : Θa.b ⟨0, Nat.lt_succ_of_lt hD1⟩ i = mu * Θ.b ⟨0, Nat.lt_succ_of_lt hD⟩ t := by
          rw [hb0 (Sum.inr t)]
          simp
        have hstep1 : hidVec Θ 1 x t
            = PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.relu ((∑ j : Fin (w 0), Θ.W ⟨0, Nat.lt_succ_of_lt hD⟩ t j * x j) + Θ.b ⟨0, Nat.lt_succ_of_lt hD⟩ t) :=
          hstepB 0 hD t
        rw [hunf, hsum, hbias, ← mul_add, hrelu_mul, hstep1]
    · intro k hk ih hnD
      have hkD : k ≤ D := Nat.le_of_succ_le hnD
      have hk1 : k < D + 1 := by omega
      have hk1' : 1 ≤ k + 1 := Nat.le_succ_of_le hk
      have ihk := ih hkD
      constructor
      · intro z
        set i : Fin (wa (k + 1)) := (Lk (k + 1) hk1' hnD).symm (Sum.inl z) with hidef
        have hunf : hidVec Θa (k + 1) u i
            = PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.relu ((∑ j : Fin (wa k), Θa.W ⟨k, Nat.lt_succ_of_lt hk1⟩ i j * hidVec Θa k u j)
              + Θa.b ⟨k, Nat.lt_succ_of_lt hk1⟩ i) := hstepA k hk1 i
        have hpt : ∀ cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w k),
            Θa.W ⟨k, Nat.lt_succ_of_lt hk1⟩ i ((Lk k hk hkD).symm cc) * hidVec Θa k u ((Lk k hk hkD).symm cc)
              = (if Sum.inl z = cc then (1:ℝ) else 0) * (Sum.elim Pe (fun t' : Fin (w k) => mu * hidVec Θ k x t') cc) := by
          intro cc
          rw [hWk k hk hnD (Sum.inl z) cc]
          rcases cc with c' | t'
          · rcases c' with a' | i'
            · simp [ihk.1 (Sum.inl a')]
            · simp [ihk.1 (Sum.inr i')]
          · simp [ihk.2 t']
        have hsum : (∑ j : Fin (wa k), Θa.W ⟨k, Nat.lt_succ_of_lt hk1⟩ i j * hidVec Θa k u j) = Pe z := by
          rw [← Equiv.sum_comp (Lk k hk hkD).symm]
          have hA : (∑ cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w k), Θa.W ⟨k, Nat.lt_succ_of_lt hk1⟩ i ((Lk k hk hkD).symm cc) * hidVec Θa k u ((Lk k hk hkD).symm cc))
              = ∑ cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w k), (if Sum.inl z = cc then (1:ℝ) else 0) * (Sum.elim Pe (fun t' : Fin (w k) => mu * hidVec Θ k x t') cc) :=
            Finset.sum_congr rfl (fun cc _ => hpt cc)
          rw [hA]
          simpa using Finset.sum_boole_mul (Finset.univ : Finset ((Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w k))) (Sum.elim Pe (fun t' : Fin (w k) => mu * hidVec Θ k x t')) (Sum.inl z)
        have hbias : Θa.b ⟨k, Nat.lt_succ_of_lt hk1⟩ i = 0 := by
          rw [hbk k hk hnD (Sum.inl z)]
          simp
        rw [hunf, hsum, hbias]
        rcases z with a' | i'
        · rw [hPe_inl a', add_zero]
          exact hrelu_nonneg S hSnn
        · rw [hPe_inr i', add_zero]
          exact hrelu_nonneg (x i') (hxnn i')
      · intro t
        set i : Fin (wa (k + 1)) := (Lk (k + 1) hk1' hnD).symm (Sum.inr t) with hidef
        have hunf : hidVec Θa (k + 1) u i
            = PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.relu ((∑ j : Fin (wa k), Θa.W ⟨k, Nat.lt_succ_of_lt hk1⟩ i j * hidVec Θa k u j)
              + Θa.b ⟨k, Nat.lt_succ_of_lt hk1⟩ i) := hstepA k hk1 i
        have hpt : ∀ cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w k),
            Θa.W ⟨k, Nat.lt_succ_of_lt hk1⟩ i ((Lk k hk hkD).symm cc) * hidVec Θa k u ((Lk k hk hkD).symm cc)
              = (Sum.elim (fun _ : Fin 1 ⊕ Fin (w 0) => (0:ℝ)) (fun s : Fin (w k) => Θ.W ⟨k, Nat.lt_succ_of_le hkD⟩ t s) cc) * (Sum.elim Pe (fun u' : Fin (w k) => mu * hidVec Θ k x u') cc) := by
          intro cc
          rw [hWk k hk hnD (Sum.inr t) cc]
          rcases cc with c' | t'
          · rcases c' with a' | i'
            · simp [ihk.1 (Sum.inl a')]
            · simp [ihk.1 (Sum.inr i')]
          · simp [ihk.2 t']
        have hsum : (∑ j : Fin (wa k), Θa.W ⟨k, Nat.lt_succ_of_lt hk1⟩ i j * hidVec Θa k u j)
            = mu * ∑ s : Fin (w k), Θ.W ⟨k, Nat.lt_succ_of_le hkD⟩ t s * hidVec Θ k x s := by
          rw [← Equiv.sum_comp (Lk k hk hkD).symm]
          have hA : (∑ cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w k), Θa.W ⟨k, Nat.lt_succ_of_lt hk1⟩ i ((Lk k hk hkD).symm cc) * hidVec Θa k u ((Lk k hk hkD).symm cc))
              = ∑ cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w k), (Sum.elim (fun _ : Fin 1 ⊕ Fin (w 0) => (0:ℝ)) (fun s : Fin (w k) => Θ.W ⟨k, Nat.lt_succ_of_le hkD⟩ t s) cc) * (Sum.elim Pe (fun u' : Fin (w k) => mu * hidVec Θ k x u') cc) :=
            Finset.sum_congr rfl (fun cc _ => hpt cc)
          rw [hA]
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring
        have hbias : Θa.b ⟨k, Nat.lt_succ_of_lt hk1⟩ i = mu * Θ.b ⟨k, Nat.lt_succ_of_le hkD⟩ t := by
          rw [hbk k hk hnD (Sum.inr t)]
          simp
        rw [hunf, hsum, hbias, ← mul_add, hrelu_mul, hstepB k (by omega)]
  have hkeyD := key D hD le_rfl
  rcases j with a' | r
  · have hD1 : D < D + 1 := Nat.lt_succ_self D
    set Zm : ℝ := ∑ t : Fin (w D), Θ.W ⟨D, Nat.lt_succ_self D⟩ ⟨0, hw.symm ▸ Nat.one_pos⟩ t * hidVec Θ D x t with hZm
    set Bm : ℝ := Θ.b ⟨D, Nat.lt_succ_self D⟩ ⟨0, hw.symm ▸ Nat.one_pos⟩ with hBm
    have hev : PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet.eval Θ hw x = Zm + Bm := by
      rw [hZm, hBm]
      rfl
    have hSx'' : 0 ≤ S + a * (Zm + Bm) := by
      rw [← hev]
      exact hSx'
    have hunf : hidVec Θa (D + 1) u (LE.symm (Sum.inl a'))
        = PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.relu ((∑ j' : Fin (wa D), Θa.W ⟨D, Nat.lt_succ_of_lt hD1⟩ (LE.symm (Sum.inl a')) j' * hidVec Θa D u j')
          + Θa.b ⟨D, Nat.lt_succ_of_lt hD1⟩ (LE.symm (Sum.inl a'))) := hstepA D hD1 _
    have hpt : ∀ cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w D),
        Θa.W ⟨D, Nat.lt_succ_of_lt hD1⟩ (LE.symm (Sum.inl a')) ((Lk D hD le_rfl).symm cc) * hidVec Θa D u ((Lk D hD le_rfl).symm cc)
          = (Sum.elim (fun c' : Fin 1 ⊕ Fin (w 0) => Sum.elim (fun _ : Fin 1 => c) (fun _ : Fin (w 0) => (0:ℝ)) c')
              (fun t : Fin (w D) => c * nu * Θ.W ⟨D, Nat.lt_succ_self D⟩ ⟨0, hw.symm ▸ Nat.one_pos⟩ t) cc)
            * (Sum.elim Pe (fun t : Fin (w D) => mu * hidVec Θ D x t) cc) := by
      intro cc
      rw [hWD (Sum.inl a') cc]
      rcases cc with c' | t'
      · rcases c' with b | i
        · rw [hkeyD.1 (Sum.inl b)]
          simp
        · simp
      · rw [hkeyD.2 t']
        simp
    have hstate : (∑ c' : Fin 1 ⊕ Fin (w 0), (Sum.elim (fun _ : Fin 1 => c) (fun _ : Fin (w 0) => (0:ℝ)) c') * Pe c') = c * S := by
      rw [Fintype.sum_sum_type]
      rw [show (∑ i : Fin (w 0), (Sum.elim (fun _ : Fin 1 => c) (fun _ : Fin (w 0) => (0:ℝ)) (Sum.inr i)) * Pe (Sum.inr i)) = 0 from by simp]
      rw [show (∑ b : Fin 1, (Sum.elim (fun _ : Fin 1 => c) (fun _ : Fin (w 0) => (0:ℝ)) (Sum.inl b)) * Pe (Sum.inl b)) = c * S from by
        simp [hPe_inl, Fin.sum_univ_one]]
      rw [add_zero]
    have hnet : (∑ t : Fin (w D), (c * nu * Θ.W ⟨D, Nat.lt_succ_self D⟩ ⟨0, hw.symm ▸ Nat.one_pos⟩ t) * (mu * hidVec Θ D x t)) = c * a * Zm := by
      rw [hZm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [← hnu]
      ring
    have hsum : (∑ j' : Fin (wa D), Θa.W ⟨D, Nat.lt_succ_of_lt hD1⟩ (LE.symm (Sum.inl a')) j' * hidVec Θa D u j')
        = c * S + c * a * Zm := by
      rw [← Equiv.sum_comp (Lk D hD le_rfl).symm]
      rw [show (∑ cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w D), Θa.W ⟨D, Nat.lt_succ_of_lt hD1⟩ (LE.symm (Sum.inl a')) ((Lk D hD le_rfl).symm cc) * hidVec Θa D u ((Lk D hD le_rfl).symm cc))
          = ∑ cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w D), (Sum.elim (fun c' : Fin 1 ⊕ Fin (w 0) => Sum.elim (fun _ : Fin 1 => c) (fun _ : Fin (w 0) => (0:ℝ)) c') (fun t : Fin (w D) => c * nu * Θ.W ⟨D, Nat.lt_succ_self D⟩ ⟨0, hw.symm ▸ Nat.one_pos⟩ t) cc) * (Sum.elim Pe (fun t : Fin (w D) => mu * hidVec Θ D x t) cc)
        from Finset.sum_congr rfl (fun cc _ => hpt cc)]
      rw [Fintype.sum_sum_type]
      rw [show (∑ x' : Fin 1 ⊕ Fin (w 0), (Sum.elim (fun c' : Fin 1 ⊕ Fin (w 0) => Sum.elim (fun _ : Fin 1 => c) (fun _ : Fin (w 0) => (0:ℝ)) c') (fun t : Fin (w D) => c * nu * Θ.W ⟨D, Nat.lt_succ_self D⟩ ⟨0, hw.symm ▸ Nat.one_pos⟩ t) (Sum.inl x')) * (Sum.elim Pe (fun t : Fin (w D) => mu * hidVec Θ D x t) (Sum.inl x')))
          = ∑ c' : Fin 1 ⊕ Fin (w 0), (Sum.elim (fun _ : Fin 1 => c) (fun _ : Fin (w 0) => (0:ℝ)) c') * Pe c'
        from rfl]
      rw [show (∑ t : Fin (w D), (Sum.elim (fun c' : Fin 1 ⊕ Fin (w 0) => Sum.elim (fun _ : Fin 1 => c) (fun _ : Fin (w 0) => (0:ℝ)) c') (fun t : Fin (w D) => c * nu * Θ.W ⟨D, Nat.lt_succ_self D⟩ ⟨0, hw.symm ▸ Nat.one_pos⟩ t) (Sum.inr t)) * (Sum.elim Pe (fun t : Fin (w D) => mu * hidVec Θ D x t) (Sum.inr t)))
          = ∑ t : Fin (w D), (c * nu * Θ.W ⟨D, Nat.lt_succ_self D⟩ ⟨0, hw.symm ▸ Nat.one_pos⟩ t) * (mu * hidVec Θ D x t)
        from rfl]
      rw [hstate, hnet]
    have hbias : Θa.b ⟨D, Nat.lt_succ_of_lt hD1⟩ (LE.symm (Sum.inl a')) = c * a * Bm := by
      rw [hbD (Sum.inl a'), hBm]
      simp
    rw [hunf, hsum, hbias]
    simp only [Sum.elim_inl, ← hSdef, ← hxdef]
    rw [hev]
    have hz : c * S + c * a * Zm + c * a * Bm = c * (S + a * (Zm + Bm)) := by ring
    rw [hz]
    exact hrelu_nonneg _ (mul_nonneg hc.le hSx'')
  · have hD1 : D < D + 1 := Nat.lt_succ_self D
    have hunf : hidVec Θa (D + 1) u (LE.symm (Sum.inr r))
        = PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.relu ((∑ j' : Fin (wa D), Θa.W ⟨D, Nat.lt_succ_of_lt hD1⟩ (LE.symm (Sum.inr r)) j' * hidVec Θa D u j')
          + Θa.b ⟨D, Nat.lt_succ_of_lt hD1⟩ (LE.symm (Sum.inr r))) := hstepA D hD1 _
    have hpt : ∀ cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w D),
        Θa.W ⟨D, Nat.lt_succ_of_lt hD1⟩ (LE.symm (Sum.inr r)) ((Lk D hD le_rfl).symm cc) * hidVec Θa D u ((Lk D hD le_rfl).symm cc)
          = (Sum.elim (fun c' : Fin 1 ⊕ Fin (w 0) => Sum.elim (fun _ : Fin 1 => (0:ℝ)) (fun s : Fin (w 0) => if r = s then (1:ℝ) else 0) c')
              (fun _ : Fin (w D) => (0:ℝ)) cc)
            * (Sum.elim Pe (fun t : Fin (w D) => mu * hidVec Θ D x t) cc) := by
      intro cc
      rw [hWD (Sum.inr r) cc]
      rcases cc with c' | t'
      · rcases c' with b | i
        · simp
        · rw [hkeyD.1 (Sum.inr i)]
          simp
      · simp
    have hstate : (∑ c' : Fin 1 ⊕ Fin (w 0), (Sum.elim (fun _ : Fin 1 => (0:ℝ)) (fun s : Fin (w 0) => if r = s then (1:ℝ) else 0) c') * Pe c') = x r := by
      rw [Fintype.sum_sum_type]
      rw [show (∑ b : Fin 1, (Sum.elim (fun _ : Fin 1 => (0:ℝ)) (fun s : Fin (w 0) => if r = s then (1:ℝ) else 0) (Sum.inl b)) * Pe (Sum.inl b)) = 0 from by simp]
      rw [show (∑ i : Fin (w 0), (Sum.elim (fun _ : Fin 1 => (0:ℝ)) (fun s : Fin (w 0) => if r = s then (1:ℝ) else 0) (Sum.inr i)) * Pe (Sum.inr i))
          = (∑ i : Fin (w 0), (if r = i then (1:ℝ) else 0) * x i) from rfl]
      rw [zero_add]
      simpa using Finset.sum_boole_mul (Finset.univ : Finset (Fin (w 0))) x r
    have hbias : Θa.b ⟨D, Nat.lt_succ_of_lt hD1⟩ (LE.symm (Sum.inr r)) = 0 := by
      rw [hbD (Sum.inr r)]
      simp
    have hsum : (∑ j' : Fin (wa D), Θa.W ⟨D, Nat.lt_succ_of_lt hD1⟩ (LE.symm (Sum.inr r)) j' * hidVec Θa D u j') = x r := by
      rw [← Equiv.sum_comp (Lk D hD le_rfl).symm]
      rw [show (∑ cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w D), Θa.W ⟨D, Nat.lt_succ_of_lt hD1⟩ (LE.symm (Sum.inr r)) ((Lk D hD le_rfl).symm cc) * hidVec Θa D u ((Lk D hD le_rfl).symm cc))
          = ∑ cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w D), (Sum.elim (fun c' : Fin 1 ⊕ Fin (w 0) => Sum.elim (fun _ : Fin 1 => (0:ℝ)) (fun s : Fin (w 0) => if r = s then (1:ℝ) else 0) c') (fun _ : Fin (w D) => (0:ℝ)) cc) * (Sum.elim Pe (fun t : Fin (w D) => mu * hidVec Θ D x t) cc)
        from Finset.sum_congr rfl (fun cc _ => hpt cc)]
      rw [Fintype.sum_sum_type]
      rw [show (∑ x' : Fin 1 ⊕ Fin (w 0), (Sum.elim (fun c' : Fin 1 ⊕ Fin (w 0) => Sum.elim (fun _ : Fin 1 => (0:ℝ)) (fun s : Fin (w 0) => if r = s then (1:ℝ) else 0) c') (fun _ : Fin (w D) => (0:ℝ)) (Sum.inl x')) * (Sum.elim Pe (fun t : Fin (w D) => mu * hidVec Θ D x t) (Sum.inl x')))
          = ∑ c' : Fin 1 ⊕ Fin (w 0), (Sum.elim (fun _ : Fin 1 => (0:ℝ)) (fun s : Fin (w 0) => if r = s then (1:ℝ) else 0) c') * Pe c'
        from rfl]
      rw [show (∑ t : Fin (w D), (Sum.elim (fun c' : Fin 1 ⊕ Fin (w 0) => Sum.elim (fun _ : Fin 1 => (0:ℝ)) (fun s : Fin (w 0) => if r = s then (1:ℝ) else 0) c') (fun _ : Fin (w D) => (0:ℝ)) (Sum.inr t)) * (Sum.elim Pe (fun t : Fin (w D) => mu * hidVec Θ D x t) (Sum.inr t))) = 0 from by simp]
      rw [hstate, add_zero]
    rw [hunf, hsum, hbias]
    simp only [Sum.elim_inr, add_zero]
    exact hrelu_nonneg (x r) (hxnn r)
  /- @proof-region region.native.F367_Node_4244355757_f09de38c_88dd1600 end -/

#print axioms sharp_statopia_math_node_4244355757_f09de38c
end
end Statlib.Imported.SharpSerialManual

