import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_17601390_fc1ad531_8aedc280
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_223618666_151d41a5_b8f943a8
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
theorem statopia_math_node_2905769055_ea093fda : ∀ (d : ℕ) (hd : 2 ≤ d)
    (ℓ : Fin d → ℕ) (k : Fin d)
    (Y : Fin 2 → ℕ → ℝ → ℝ)
    (hY0 : ∀ (γ : Fin 2) (x : ℝ), Y γ 0 x = 0)
    (hYstep : ∀ (n : Fin (levK ℓ k)) (γ : Fin 2) (x : ℝ),
      Y γ ((n : ℕ) + 1) x =
        if (n : ℕ) % 2 = (γ : ℕ) then
          max (Y γ (n : ℕ) x)
            (Real.rpow (mesh ℓ k) (1 / 2) *
              (mesh ℓ k / 2 - max (x - nodeCoord ℓ k n DiffSign.zero) 0
                - max (nodeCoord ℓ k n DiffSign.zero - x) 0))
        else Y γ (n : ℕ) x),
    ∃ (Θ : SSNN) (hdepth : Θ.depth = 2 * levK ℓ k) (hin : Θ.dim 0 = 2)
      (hout : Θ.dim (Θ.depth + 1) = 2),
      (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ 5) ∧
        ∀ (xv : ℝ), xv ∈ Set.Icc (0 : ℝ) 1 → ∀ i : Fin 2,
          Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then Y 0 0 xv else xv)
            (Fin.cast hout.symm i) = Y i (levK ℓ k) xv := by
  /- @proof-region region.target-node.session.f9bac51bb2428251 begin -/
  intro d hd ℓ k Y hY0 hYstep
  have hKpos : 0 < levK ℓ k := by
    simp only [levK]
    exact pow_pos (by norm_num) _
  let K : ℕ := levK ℓ k
  have hK : 0 < K := hKpos
  let hh : ℝ := mesh ℓ k
  let w : ℝ := Real.rpow hh (1 / 2)
  let tf : ℕ → ℝ := fun a => ((a : ℝ) + 1 / 2) * hh
  let pf : ℕ → Fin 2 := fun a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩
  let Dim : ℕ → ℕ := fun j => if j = 0 then 2 else if j = 2 * K + 1 then 2 else 5
  let cw : ℕ → ℕ → ℕ → ℝ := fun j i q =>
    if j = 0 then
      (if i = 0 then (if q = 0 then 1 else 0)
       else if i = 1 then 0
       else if i = 2 then (if q = 1 then 1 else 0)
       else if i = 3 then (if q = 1 then 1 else 0)
       else (if q = 1 then -1 else 0))
    else if j % 2 = 1 then
      (if i = 0 then (if q = 0 then 1 else 0)
       else if i = 1 then (if q = 1 then 1 else 0)
       else if i = 2 then (if q = 2 then 1 else 0)
       else if i = 3 then
         (if q = 3 then -w else if q = 4 then -w else if q = (j / 2) % 2 then -1 else 0)
       else 0)
    else
      (if i = 0 then (if q = 0 then 1 else if q = 3 ∧ (j / 2 - 1) % 2 = 0 then 1 else 0)
       else if i = 1 then (if q = 1 then 1 else if q = 3 ∧ (j / 2 - 1) % 2 = 1 then 1 else 0)
       else if i = 2 then (if q = 2 then 1 else 0)
       else if i = 3 then (if q = 2 then 1 else 0)
       else (if q = 2 then -1 else 0))
  let cb : ℕ → ℕ → ℝ := fun j i =>
    if j = 0 then (if i = 3 then -(tf 0) else if i = 4 then tf 0 else 0)
    else if j % 2 = 1 then (if i = 3 then w * hh / 2 else 0)
    else (if i = 3 then -(tf (j / 2)) else if i = 4 then tf (j / 2) else 0)
  let Θ : SSNN :=
    { depth := 2 * K
      dim := Dim
      weight := fun j => Matrix.of (fun i q => cw j (i : ℕ) (q : ℕ))
      bias := fun j i => cb j (i : ℕ) }
  have hdepth : Θ.depth = 2 * levK ℓ k := by
    show 2 * K = 2 * levK ℓ k
    simp only [K]
  have hin : Θ.dim 0 = 2 := by
    show Dim 0 = 2
    simp [Dim]
  have hout : Θ.dim (Θ.depth + 1) = 2 := by
    show Dim (2 * K + 1) = 2
    simp [Dim]
  have hwidth : ∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ 5 := by
    intro j _
    show Dim j ≤ 5
    simp only [Dim]
    split_ifs <;> norm_num
  have hDodd : ∀ a : ℕ, a < K → Dim (2 * a + 1) = 5 := by
    intro a ha
    have h1 : ¬ (2 * a + 1 = 0) := by omega
    have h2 : ¬ (2 * a + 1 = 2 * K + 1) := by omega
    show (if 2 * a + 1 = 0 then 2 else if 2 * a + 1 = 2 * K + 1 then 2 else 5) = 5
    rw [if_neg h1, if_neg h2]
  have hDeven : ∀ a : ℕ, a < K → Dim (2 * a + 2) = 5 := by
    intro a ha
    have h1 : ¬ (2 * a + 2 = 0) := by omega
    have h2 : ¬ (2 * a + 2 = 2 * K + 1) := by omega
    show (if 2 * a + 2 = 0 then 2 else if 2 * a + 2 = 2 * K + 1 then 2 else 5) = 5
    rw [if_neg h1, if_neg h2]
  have hsum5 : ∀ (m : ℕ) (f : ℕ → ℝ), m = 5 →
      (∑ q : Fin m, f (q : ℕ)) = f 0 + f 1 + f 2 + f 3 + f 4 := by
    intro m f hm
    cases hm
    norm_num [Fin.sum_univ_succ]
    ring
  have hmain : ∀ (xv : ℝ), xv ∈ Set.Icc (0 : ℝ) 1 → ∀ i : Fin 2,
      Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then Y 0 0 xv else xv)
        (Fin.cast hout.symm i) = Y i (levK ℓ k) xv := by
    intro xv hxv i
    obtain ⟨hxv0, hxv1⟩ := hxv
    set u : Fin (Θ.dim 0) → ℝ := fun j => if (j : ℕ) = 0 then Y 0 0 xv else xv with hu
    set S : ℕ → ℕ → ℝ := fun j n =>
      if h : n < Dim j then evalAux Θ j u ⟨n, h⟩ else 0 with hS
    have hu0 : u ⟨0, by simp [hin]⟩ = Y 0 0 xv := by simp [hu]
    have hu1 : u ⟨1, by simp [hin]⟩ = xv := by simp [hu]
    have hSu : ∀ (j : ℕ) (q : Fin (Dim j)), evalAux Θ j u q = S j (q : ℕ) := by
      intro j q
      have h1 : S j (q : ℕ) = evalAux Θ j u ⟨(q : ℕ), q.isLt⟩ := by simp [hS, q.isLt]
      rw [h1]
    have hlayer : ∀ (j m : ℕ) (hj : j < 2 * K) (hm : m < Dim (j + 1)),
        evalAux Θ (j + 1) u ⟨m, hm⟩
          = max ((∑ q : Fin (Dim j), (fun n : ℕ => cw j m n * S j n) (q : ℕ)) + cb j m) 0 := by
      intro j m hj hm
      have hd1 : j < Θ.depth := by
        show j < 2 * K
        exact hj
      show (if j < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          ((∑ q : Fin (Θ.dim j), Θ.weight j ⟨m, hm⟩ q * evalAux Θ j u q)
            + Θ.bias j ⟨m, hm⟩)
          = max ((∑ q : Fin (Dim j), (fun n : ℕ => cw j m n * S j n) (q : ℕ)) + cb j m) 0
      rw [if_pos hd1]
      simp only [hSu]
      rfl
    have hD1 : Dim 1 = 5 := by
      show (if 1 = 0 then 2 else if 1 = 2 * K + 1 then 2 else 5) = 5
      rw [if_neg (by norm_num), if_neg (by omega)]
    have hD2 : Dim 2 = 5 := by
      show (if 2 = 0 then 2 else if 2 = 2 * K + 1 then 2 else 5) = 5
      rw [if_neg (by norm_num), if_neg (by omega)]
    have hD0 : Dim 0 = 2 := by
      show (if 0 = 0 then 2 else if 0 = 2 * K + 1 then 2 else 5) = 2
      rw [if_pos rfl]
    have hsum2 : ∀ (m : ℕ) (f : ℕ → ℝ), m = 2 →
        (∑ q : Fin m, f (q : ℕ)) = f 0 + f 1 := by
      intro m f hm
      cases hm
      simp [Fin.sum_univ_two]
    have hmax : ∀ u v : ℝ, u + max (v - u) 0 = max u v := by
      intro u v
      rcases le_total u v with hle | hle
      · rw [max_eq_right hle, max_eq_left (by linarith : (0:ℝ) ≤ v - u)]
        ring
      · rw [max_eq_left hle, max_eq_right (by linarith : v - u ≤ (0:ℝ))]
        ring
    set Dv : ℕ → ℝ := fun a =>
      max (w * hh / 2 - w * max (xv - tf a) 0 - w * max (tf a - xv) 0 - Y (pf a) a xv) 0
      with hDv
    have hS0 : ∀ (n : ℕ) (hn : n < Dim 0), S 0 n = u ⟨n, hn⟩ := by
      intro n hn
      show (if h : n < Dim 0 then evalAux Θ 0 u ⟨n, h⟩ else 0) = u ⟨n, hn⟩
      rw [dif_pos hn]
      rfl
    have h00 : (0 : ℕ) < Dim 0 := by rw [hD0]; norm_num
    have h01 : (1 : ℕ) < Dim 0 := by rw [hD0]; norm_num
    have hy00 : Y 0 0 xv = 0 := hY0 0 xv
    have hS00 : S 0 0 = Y 0 0 xv := by
      rw [hS0 0 h00]
      simp [hu]
    have hS01 : S 0 1 = xv := by
      rw [hS0 1 h01]
      simp [hu]
    have hB0 : S 1 0 = Y 0 0 xv := by
      have hm : (0:ℕ) < Dim (0 + 1) := by rw [hD1]; norm_num
      rw [show S 1 0 = evalAux Θ (0 + 1) u ⟨0, hm⟩ from by simp [hS, hm]]
      rw [hlayer 0 0 (by omega) hm, hsum2 (Dim 0) (fun n => cw 0 0 n * S 0 n) hD0]
      simp [cw, cb, hS00, hy00]
    have hB1 : S 1 1 = Y 1 0 xv := by
      have hm : (1:ℕ) < Dim (0 + 1) := by rw [hD1]; norm_num
      rw [show S 1 1 = evalAux Θ (0 + 1) u ⟨1, hm⟩ from by simp [hS, hm]]
      rw [hlayer 0 1 (by omega) hm, hsum2 (Dim 0) (fun n => cw 0 1 n * S 0 n) hD0]
      simp [cw, cb, hY0]
    have hB2 : S 1 2 = xv := by
      have hm : (2:ℕ) < Dim (0 + 1) := by rw [hD1]; norm_num
      rw [show S 1 2 = evalAux Θ (0 + 1) u ⟨2, hm⟩ from by simp [hS, hm]]
      rw [hlayer 0 2 (by omega) hm, hsum2 (Dim 0) (fun n => cw 0 2 n * S 0 n) hD0]
      simp [cw, cb, hS00, hS01, hxv0, max_eq_left hxv0]
    have hB3 : S 1 3 = max (xv - tf 0) 0 := by
      have hm : (3:ℕ) < Dim (0 + 1) := by rw [hD1]; norm_num
      rw [show S 1 3 = evalAux Θ (0 + 1) u ⟨3, hm⟩ from by simp [hS, hm]]
      rw [hlayer 0 3 (by omega) hm, hsum2 (Dim 0) (fun n => cw 0 3 n * S 0 n) hD0]
      have hsub : xv + -tf 0 = xv - tf 0 := by ring
      simp [cw, cb, hS00, hS01, hsub]
    have hB4 : S 1 4 = max (tf 0 - xv) 0 := by
      have hm : (4:ℕ) < Dim (0 + 1) := by rw [hD1]; norm_num
      rw [show S 1 4 = evalAux Θ (0 + 1) u ⟨4, hm⟩ from by simp [hS, hm]]
      rw [hlayer 0 4 (by omega) hm, hsum2 (Dim 0) (fun n => cw 0 4 n * S 0 n) hD0]
      have hsub : -xv + tf 0 = tf 0 - xv := by ring
      simp [cw, cb, hS00, hS01, hsub]
    have hpar1 : (1 / 2) % 2 = 0 := by norm_num
    have hdiv1 : 1 / 2 = 0 := by norm_num
    have hmod1 : 1 % 2 = 1 := by norm_num
    have hC0 : S 2 0 = Y 0 0 xv := by
      have hm : (0:ℕ) < Dim (1 + 1) := by rw [hD2]; norm_num
      rw [show S 2 0 = evalAux Θ (1 + 1) u ⟨0, hm⟩ from by simp [hS, hm]]
      rw [hlayer 1 0 (by omega) hm, hsum5 (Dim 1) (fun n => cw 1 0 n * S 1 n) hD1]
      simp [cw, cb, hmod1, hB0, hy00]
    have hC1 : S 2 1 = Y 1 0 xv := by
      have hm : (1:ℕ) < Dim (1 + 1) := by rw [hD2]; norm_num
      rw [show S 2 1 = evalAux Θ (1 + 1) u ⟨1, hm⟩ from by simp [hS, hm]]
      rw [hlayer 1 1 (by omega) hm, hsum5 (Dim 1) (fun n => cw 1 1 n * S 1 n) hD1]
      simp [cw, cb, hmod1, hB1, hY0]
    have hC2 : S 2 2 = xv := by
      have hm : (2:ℕ) < Dim (1 + 1) := by rw [hD2]; norm_num
      rw [show S 2 2 = evalAux Θ (1 + 1) u ⟨2, hm⟩ from by simp [hS, hm]]
      rw [hlayer 1 2 (by omega) hm, hsum5 (Dim 1) (fun n => cw 1 2 n * S 1 n) hD1]
      simp [cw, cb, hmod1, hB2, hxv0, max_eq_left hxv0]
    have hC3 : S 2 3 = Dv 0 := by
      have hm : (3:ℕ) < Dim (1 + 1) := by rw [hD2]; norm_num
      rw [show S 2 3 = evalAux Θ (1 + 1) u ⟨3, hm⟩ from by simp [hS, hm]]
      rw [hlayer 1 3 (by omega) hm, hsum5 (Dim 1) (fun n => cw 1 3 n * S 1 n) hD1]
      have key : (fun n : ℕ => cw 1 3 n * S 1 n) 0 + (fun n : ℕ => cw 1 3 n * S 1 n) 1
            + (fun n : ℕ => cw 1 3 n * S 1 n) 2 + (fun n : ℕ => cw 1 3 n * S 1 n) 3
            + (fun n : ℕ => cw 1 3 n * S 1 n) 4 + cb 1 3
          = w * hh / 2 - w * max (xv - tf 0) 0 - w * max (tf 0 - xv) 0 - Y 0 0 xv := by
        simp [cw, cb, hmod1, hpar1, hdiv1, hB0, hB3, hB4]
        ring
      rw [key]
      simp [hDv, hY0]
    have hC4 : S 2 4 = 0 := by
      have hm : (4:ℕ) < Dim (1 + 1) := by rw [hD2]; norm_num
      rw [show S 2 4 = evalAux Θ (1 + 1) u ⟨4, hm⟩ from by simp [hS, hm]]
      rw [hlayer 1 4 (by omega) hm, hsum5 (Dim 1) (fun n => cw 1 4 n * S 1 n) hD1]
      simp [cw, cb, hmod1]
    have hbase : (∀ n, n ≤ 4 → S 1 n = (if n = 0 then Y 0 0 xv else if n = 1 then Y 1 0 xv
        else if n = 2 then xv else if n = 3 then max (xv - tf 0) 0 else max (tf 0 - xv) 0)) ∧
      (∀ n, n ≤ 4 → S 2 n = (if n = 0 then Y 0 0 xv else if n = 1 then Y 1 0 xv
        else if n = 2 then xv else if n = 3 then Dv 0 else 0)) := by
      constructor
      · intro n hn
        interval_cases n
        · simpa using hB0
        · simpa using hB1
        · simpa using hB2
        · simpa using hB3
        · simpa using hB4
      · intro n hn
        interval_cases n
        · simpa using hC0
        · simpa using hC1
        · simpa using hC2
        · simpa using hC3
        · simpa using hC4
    have hYnn : ∀ (n : ℕ), n ≤ K → ∀ γ : Fin 2, 0 ≤ Y γ n xv := by
      intro n
      induction n with
      | zero =>
        intro _ γ
        rw [hY0]
      | succ m ih =>
        intro hn γ
        have hmK : m < K := by omega
        rw [hYstep ⟨m, hmK⟩ γ xv]
        split_ifs with h
        · exact le_trans (ih (by omega) γ) (le_max_left _ _)
        · exact ih (by omega) γ
    have hmod2 : ∀ x : ℕ, x % 2 = 0 ∨ x % 2 = 1 := by
      intro x
      have h := Nat.mod_lt x (by norm_num : 0 < 2)
      omega
    let V1 : ℕ → ℕ → ℝ := fun a n =>
      if n = 0 then Y 0 a xv else if n = 1 then Y 1 a xv else if n = 2 then xv
      else if n = 3 then max (xv - tf a) 0 else max (tf a - xv) 0
    let V2 : ℕ → ℕ → ℝ := fun a n =>
      if n = 0 then Y 0 a xv else if n = 1 then Y 1 a xv else if n = 2 then xv
      else if n = 3 then Dv a else 0
    have hbase1 : ∀ n, n ≤ 4 → S 1 n = V1 0 n := fun n hn => hbase.1 n hn
    have hbase2 : ∀ n, n ≤ 4 → S 2 n = V2 0 n := fun n hn => hbase.2 n hn
    have key : ∀ a : ℕ, a < K →
        (∀ n, n ≤ 4 → S (2 * a + 1) n = V1 a n) ∧
          (∀ n, n ≤ 4 → S (2 * a + 2) n = V2 a n) := by
      intro a
      induction a with
      | zero =>
        intro _
        exact ⟨hbase1, hbase2⟩
      | succ m ih =>
        intro hm1
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        have hmK : m < K := by omega
        have hFoldJ : 2 * m + 2 < 2 * K := by omega
        have hFoldDim : Dim (2 * m + 2) = 5 := hDeven m hmK
        have hFoldDim' : Dim (2 * m + 2 + 1) = 5 := hDodd (m + 1) hm1
        have hidx0 : ¬ (2 * m + 2 = 0) := by omega
        have hmod0 : (2 * m + 2) % 2 = 0 := by omega
        have hdiv0 : (2 * m + 2) / 2 = m + 1 := by omega
        have e0 : S (2 * m + 2) 0 = Y 0 m xv := ih2 0 (by norm_num)
        have e1 : S (2 * m + 2) 1 = Y 1 m xv := ih2 1 (by norm_num)
        have e2 : S (2 * m + 2) 2 = xv := ih2 2 (by norm_num)
        have e3 : S (2 * m + 2) 3 = Dv m := ih2 3 (by norm_num)
        have e4 : S (2 * m + 2) 4 = 0 := ih2 4 (by norm_num)
        have hA0 : (0 : ℝ) ≤ Y 0 m xv := hYnn m (by omega) 0
        have hA1 : (0 : ℝ) ≤ Y 1 m xv := hYnn m (by omega) 1
        have f2 : S (2 * m + 2 + 1) 2 = xv := by
          have hm : (2 : ℕ) < Dim (2 * m + 2 + 1) := by rw [hFoldDim']; norm_num
          rw [show S (2 * m + 2 + 1) 2 = evalAux Θ (2 * m + 2 + 1) u ⟨2, hm⟩ from by
            simp [hS, hm]]
          rw [hlayer (2 * m + 2) 2 hFoldJ hm,
            hsum5 (Dim (2 * m + 2)) (fun n => cw (2 * m + 2) 2 n * S (2 * m + 2) n) hFoldDim]
          simp [cw, cb, hidx0, hmod0, e2, hxv0, max_eq_left hxv0]
        have f3 : S (2 * m + 2 + 1) 3 = max (xv - tf (m + 1)) 0 := by
          have hm : (3 : ℕ) < Dim (2 * m + 2 + 1) := by rw [hFoldDim']; norm_num
          rw [show S (2 * m + 2 + 1) 3 = evalAux Θ (2 * m + 2 + 1) u ⟨3, hm⟩ from by
            simp [hS, hm]]
          rw [hlayer (2 * m + 2) 3 hFoldJ hm,
            hsum5 (Dim (2 * m + 2)) (fun n => cw (2 * m + 2) 3 n * S (2 * m + 2) n) hFoldDim]
          have hsub : xv + -tf (m + 1) = xv - tf (m + 1) := by ring
          simp [cw, cb, hidx0, hmod0, hdiv0, e2, hsub]
        have f4 : S (2 * m + 2 + 1) 4 = max (tf (m + 1) - xv) 0 := by
          have hm : (4 : ℕ) < Dim (2 * m + 2 + 1) := by rw [hFoldDim']; norm_num
          rw [show S (2 * m + 2 + 1) 4 = evalAux Θ (2 * m + 2 + 1) u ⟨4, hm⟩ from by
            simp [hS, hm]]
          rw [hlayer (2 * m + 2) 4 hFoldJ hm,
            hsum5 (Dim (2 * m + 2)) (fun n => cw (2 * m + 2) 4 n * S (2 * m + 2) n) hFoldDim]
          have hsub : -xv + tf (m + 1) = tf (m + 1) - xv := by ring
          simp [cw, cb, hidx0, hmod0, hdiv0, e2, hsub]
        have f0 : S (2 * m + 2 + 1) 0 = Y 0 (m + 1) xv := by
          have hm : (0 : ℕ) < Dim (2 * m + 2 + 1) := by rw [hFoldDim']; norm_num
          rw [show S (2 * m + 2 + 1) 0 = evalAux Θ (2 * m + 2 + 1) u ⟨0, hm⟩ from by
            simp [hS, hm]]
          rw [hlayer (2 * m + 2) 0 hFoldJ hm,
            hsum5 (Dim (2 * m + 2)) (fun n => cw (2 * m + 2) 0 n * S (2 * m + 2) n) hFoldDim]
          rcases hmod2 m with hp | hp
          · have hs : Y 0 (m + 1) xv = max (Y 0 m xv)
                (w * hh / 2 - w * max (xv - tf m) 0 - w * max (tf m - xv) 0) := by
              have h := hYstep ⟨m, hmK⟩ 0 xv
              rw [if_pos (by simpa using hp)] at h
              have hnc : nodeCoord ℓ k ⟨m, hmK⟩ DiffSign.zero = tf m := rfl
              rw [hnc] at h
              rw [h]
              have harg : Real.rpow (mesh ℓ k) (1 / 2) *
                    (mesh ℓ k / 2 - max (xv - tf m) 0 - max (tf m - xv) 0)
                  = w * hh / 2 - w * max (xv - tf m) 0 - w * max (tf m - xv) 0 := by
                simp only [w, hh, tf]
                ring
              rw [harg]
            rw [hs]
            have hpf : pf m = 0 := by ext; simpa [pf] using hp
            have hkey : (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 0
                  + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 1
                  + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 2
                  + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 3
                  + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 4
                  + cb (2 * m + 2) 0 = Y 0 m xv + Dv m := by
              simp [cw, cb, hidx0, hmod0, hdiv0, hp, e0, e3]
            rw [hkey]
            simp only [hDv, hpf]
            rw [hmax (Y 0 m xv)
              (w * hh / 2 - w * max (xv - tf m) 0 - w * max (tf m - xv) 0)]
            rw [max_eq_left (le_trans hA0 (le_max_left _ _))]
          · have hs : Y 0 (m + 1) xv = Y 0 m xv := by
              have h := hYstep ⟨m, hmK⟩ 0 xv
              rw [if_neg (by simp [hp])] at h
              rw [h]
            have hkey : (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 0
                  + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 1
                  + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 2
                  + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 3
                  + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 4
                  + cb (2 * m + 2) 0 = Y 0 m xv := by
              simp [cw, cb, hidx0, hmod0, hdiv0, hp, e0, e3]
            rw [hkey, hs]
            exact max_eq_left hA0
        have f1 : S (2 * m + 2 + 1) 1 = Y 1 (m + 1) xv := by
          have hm : (1 : ℕ) < Dim (2 * m + 2 + 1) := by rw [hFoldDim']; norm_num
          rw [show S (2 * m + 2 + 1) 1 = evalAux Θ (2 * m + 2 + 1) u ⟨1, hm⟩ from by
            simp [hS, hm]]
          rw [hlayer (2 * m + 2) 1 hFoldJ hm,
            hsum5 (Dim (2 * m + 2)) (fun n => cw (2 * m + 2) 1 n * S (2 * m + 2) n) hFoldDim]
          rcases hmod2 m with hp | hp
          · have hs : Y 1 (m + 1) xv = Y 1 m xv := by
              have h := hYstep ⟨m, hmK⟩ 1 xv
              rw [if_neg (by simp [hp])] at h
              rw [h]
            have hkey : (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 0
                  + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 1
                  + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 2
                  + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 3
                  + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 4
                  + cb (2 * m + 2) 1 = Y 1 m xv := by
              simp [cw, cb, hidx0, hmod0, hdiv0, hp, e1, e3]
            rw [hkey, hs]
            exact max_eq_left hA1
          · have hs : Y 1 (m + 1) xv = max (Y 1 m xv)
                (w * hh / 2 - w * max (xv - tf m) 0 - w * max (tf m - xv) 0) := by
              have h := hYstep ⟨m, hmK⟩ 1 xv
              rw [if_pos (by simpa using hp)] at h
              have hnc : nodeCoord ℓ k ⟨m, hmK⟩ DiffSign.zero = tf m := rfl
              rw [hnc] at h
              rw [h]
              have harg : Real.rpow (mesh ℓ k) (1 / 2) *
                    (mesh ℓ k / 2 - max (xv - tf m) 0 - max (tf m - xv) 0)
                  = w * hh / 2 - w * max (xv - tf m) 0 - w * max (tf m - xv) 0 := by
                simp only [w, hh, tf]
                ring
              rw [harg]
            rw [hs]
            have hpf : pf m = 1 := by ext; simpa [pf] using hp
            have hkey : (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 0
                  + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 1
                  + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 2
                  + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 3
                  + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 4
                  + cb (2 * m + 2) 1 = Y 1 m xv + Dv m := by
              simp [cw, cb, hidx0, hmod0, hdiv0, hp, e1, e3]
            rw [hkey]
            simp only [hDv, hpf]
            rw [hmax (Y 1 m xv)
              (w * hh / 2 - w * max (xv - tf m) 0 - w * max (tf m - xv) 0)]
            rw [max_eq_left (le_trans hA1 (le_max_left _ _))]
        refine ⟨?_, ?_⟩
        · intro n hn
          interval_cases n
          · simpa using f0
          · simpa using f1
          · simpa using f2
          · simpa using f3
          · simpa using f4
        · have hIncJ : 2 * m + 2 + 1 < 2 * K := by omega
          have hIncDim' : Dim (2 * m + 2 + 1 + 1) = 5 := hDeven (m + 1) hm1
          have hidx1 : ¬ (2 * m + 2 + 1 = 0) := by omega
          have hmod1' : (2 * m + 2 + 1) % 2 = 1 := by omega
          have hdiv1' : (2 * m + 2 + 1) / 2 = m + 1 := by omega
          have g0 : S (2 * m + 2 + 1 + 1) 0 = Y 0 (m + 1) xv := by
            have hm : (0 : ℕ) < Dim (2 * m + 2 + 1 + 1) := by rw [hIncDim']; norm_num
            rw [show S (2 * m + 2 + 1 + 1) 0 = evalAux Θ (2 * m + 2 + 1 + 1) u ⟨0, hm⟩ from by
              simp [hS, hm]]
            rw [hlayer (2 * m + 2 + 1) 0 hIncJ hm,
              hsum5 (Dim (2 * m + 2 + 1)) (fun n => cw (2 * m + 2 + 1) 0 n * S (2 * m + 2 + 1) n)
                hFoldDim']
            have hB : (0 : ℝ) ≤ Y 0 (m + 1) xv := hYnn (m + 1) (by omega) 0
            simp [cw, cb, hidx1, hmod1', f0, hB, max_eq_left hB]
          have g1 : S (2 * m + 2 + 1 + 1) 1 = Y 1 (m + 1) xv := by
            have hm : (1 : ℕ) < Dim (2 * m + 2 + 1 + 1) := by rw [hIncDim']; norm_num
            rw [show S (2 * m + 2 + 1 + 1) 1 = evalAux Θ (2 * m + 2 + 1 + 1) u ⟨1, hm⟩ from by
              simp [hS, hm]]
            rw [hlayer (2 * m + 2 + 1) 1 hIncJ hm,
              hsum5 (Dim (2 * m + 2 + 1)) (fun n => cw (2 * m + 2 + 1) 1 n * S (2 * m + 2 + 1) n)
                hFoldDim']
            have hB : (0 : ℝ) ≤ Y 1 (m + 1) xv := hYnn (m + 1) (by omega) 1
            simp [cw, cb, hidx1, hmod1', f1, hB, max_eq_left hB]
          have g2 : S (2 * m + 2 + 1 + 1) 2 = xv := by
            have hm : (2 : ℕ) < Dim (2 * m + 2 + 1 + 1) := by rw [hIncDim']; norm_num
            rw [show S (2 * m + 2 + 1 + 1) 2 = evalAux Θ (2 * m + 2 + 1 + 1) u ⟨2, hm⟩ from by
              simp [hS, hm]]
            rw [hlayer (2 * m + 2 + 1) 2 hIncJ hm,
              hsum5 (Dim (2 * m + 2 + 1)) (fun n => cw (2 * m + 2 + 1) 2 n * S (2 * m + 2 + 1) n)
                hFoldDim']
            simp [cw, cb, hidx1, hmod1', f2, hxv0, max_eq_left hxv0]
          have g3 : S (2 * m + 2 + 1 + 1) 3 = Dv (m + 1) := by
            rcases hmod2 (m + 1) with hp | hp
            · have hm : (3 : ℕ) < Dim (2 * m + 2 + 1 + 1) := by rw [hIncDim']; norm_num
              rw [show S (2 * m + 2 + 1 + 1) 3 = evalAux Θ (2 * m + 2 + 1 + 1) u ⟨3, hm⟩ from by
                simp [hS, hm]]
              rw [hlayer (2 * m + 2 + 1) 3 hIncJ hm,
                hsum5 (Dim (2 * m + 2 + 1))
                  (fun n => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) hFoldDim']
              have hkey : (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 0
                    + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 1
                    + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 2
                    + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 3
                    + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 4
                    + cb (2 * m + 2 + 1) 3
                  = w * hh / 2 - w * max (xv - tf (m + 1)) 0 - w * max (tf (m + 1) - xv) 0
                    - Y 0 (m + 1) xv := by
                simp [cw, cb, hidx1, hmod1', hdiv1', hp, f0, f3, f4]
                ring
              rw [hkey]
              have hpf : pf (m + 1) = 0 := by ext; simpa [pf] using hp
              simp only [hDv, hpf]
            · have hm : (3 : ℕ) < Dim (2 * m + 2 + 1 + 1) := by rw [hIncDim']; norm_num
              rw [show S (2 * m + 2 + 1 + 1) 3 = evalAux Θ (2 * m + 2 + 1 + 1) u ⟨3, hm⟩ from by
                simp [hS, hm]]
              rw [hlayer (2 * m + 2 + 1) 3 hIncJ hm,
                hsum5 (Dim (2 * m + 2 + 1))
                  (fun n => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) hFoldDim']
              have hkey : (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 0
                    + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 1
                    + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 2
                    + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 3
                    + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 4
                    + cb (2 * m + 2 + 1) 3
                  = w * hh / 2 - w * max (xv - tf (m + 1)) 0 - w * max (tf (m + 1) - xv) 0
                    - Y 1 (m + 1) xv := by
                simp [cw, cb, hidx1, hmod1', hdiv1', hp, f1, f3, f4]
                ring
              rw [hkey]
              have hpf : pf (m + 1) = 1 := by ext; simpa [pf] using hp
              simp only [hDv, hpf]
          have g4 : S (2 * m + 2 + 1 + 1) 4 = 0 := by
            have hm : (4 : ℕ) < Dim (2 * m + 2 + 1 + 1) := by rw [hIncDim']; norm_num
            rw [show S (2 * m + 2 + 1 + 1) 4 = evalAux Θ (2 * m + 2 + 1 + 1) u ⟨4, hm⟩ from by
              simp [hS, hm]]
            rw [hlayer (2 * m + 2 + 1) 4 hIncJ hm,
              hsum5 (Dim (2 * m + 2 + 1)) (fun n => cw (2 * m + 2 + 1) 4 n * S (2 * m + 2 + 1) n)
                hFoldDim']
            simp [cw, cb, hidx1, hmod1']
          intro n hn
          interval_cases n
          · simpa using g0
          · simpa using g1
          · simpa using g2
          · simpa using g3
          · simpa using g4
    have hKsub : K - 1 < K := by omega
    obtain ⟨-, hPK⟩ := key (K - 1) hKsub
    have hidxK : 2 * (K - 1) + 2 = 2 * K := by omega
    have q0 : S (2 * K) 0 = Y 0 (K - 1) xv := by
      rw [← hidxK]
      exact hPK 0 (by norm_num)
    have q1 : S (2 * K) 1 = Y 1 (K - 1) xv := by
      rw [← hidxK]
      exact hPK 1 (by norm_num)
    have q3 : S (2 * K) 3 = Dv (K - 1) := by
      rw [← hidxK]
      exact hPK 3 (by norm_num)
    have hDimK : Dim (2 * K) = 5 := by
      have h1 : ¬ (2 * K = 0) := by omega
      have h2 : ¬ (2 * K = 2 * K + 1) := by omega
      show (if 2 * K = 0 then 2 else if 2 * K = 2 * K + 1 then 2 else 5) = 5
      rw [if_neg h1, if_neg h2]
    have hK0 : ¬ (2 * K = 0) := by omega
    have hKmod : (2 * K) % 2 = 0 := by omega
    have hKdiv : (2 * K) / 2 = K := by omega
    have hfm0 : (0 : ℕ) < Dim (2 * K + 1) := by
      have h2 : Dim (2 * K + 1) = 2 := hout
      rw [h2]
      norm_num
    have hfm1 : (1 : ℕ) < Dim (2 * K + 1) := by
      have h2 : Dim (2 * K + 1) = 2 := hout
      rw [h2]
      norm_num
    have hfin : ∀ (m : ℕ) (hm : m < Dim (2 * K + 1)),
        evalAux Θ (2 * K + 1) u ⟨m, hm⟩
          = (∑ q : Fin (Dim (2 * K)), (fun n : ℕ => cw (2 * K) m n * S (2 * K) n) (q : ℕ))
            + cb (2 * K) m := by
      intro m hm
      show (if 2 * K < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          ((∑ q : Fin (Θ.dim (2 * K)), Θ.weight (2 * K) ⟨m, hm⟩ q * evalAux Θ (2 * K) u q)
            + Θ.bias (2 * K) ⟨m, hm⟩)
          = (∑ q : Fin (Dim (2 * K)), (fun n : ℕ => cw (2 * K) m n * S (2 * K) n) (q : ℕ))
            + cb (2 * K) m
      rw [if_neg (show ¬ (2 * K < Θ.depth) from by
        show ¬ (2 * K < 2 * K)
        omega)]
      simp only [hSu]
      rfl
    have r0 : S (2 * K + 1) 0 = Y 0 K xv := by
      rw [show S (2 * K + 1) 0 = evalAux Θ (2 * K + 1) u ⟨0, hfm0⟩ from
        (hSu (2 * K + 1) ⟨0, hfm0⟩).symm]
      rw [hfin 0 hfm0, hsum5 (Dim (2 * K)) (fun n => cw (2 * K) 0 n * S (2 * K) n) hDimK]
      rcases hmod2 (K - 1) with hp | hp
      · have hs : Y 0 K xv = max (Y 0 (K - 1) xv)
            (w * hh / 2 - w * max (xv - tf (K - 1)) 0 - w * max (tf (K - 1) - xv) 0) := by
          have h := hYstep ⟨K - 1, by omega⟩ 0 xv
          rw [if_pos (by simpa using hp)] at h
          rw [show (K - 1) + 1 = K by omega] at h
          have hnc : nodeCoord ℓ k ⟨K - 1, by omega⟩ DiffSign.zero = tf (K - 1) := rfl
          rw [hnc] at h
          rw [h]
          have harg : Real.rpow (mesh ℓ k) (1 / 2) *
                (mesh ℓ k / 2 - max (xv - tf (K - 1)) 0 - max (tf (K - 1) - xv) 0)
              = w * hh / 2 - w * max (xv - tf (K - 1)) 0 - w * max (tf (K - 1) - xv) 0 := by
            simp only [w, hh, tf]
            ring
          rw [harg]
        rw [hs]
        have hpf : pf (K - 1) = 0 := by ext; simpa [pf] using hp
        have hkey : (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 0
              + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 1
              + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 2
              + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 3
              + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 4
              + cb (2 * K) 0 = Y 0 (K - 1) xv + Dv (K - 1) := by
          simp [cw, cb, hK0, hKmod, hKdiv, hp, q0, q1, q3]
        rw [hkey]
        simp only [hDv, hpf]
        rw [hmax (Y 0 (K - 1) xv)
          (w * hh / 2 - w * max (xv - tf (K - 1)) 0 - w * max (tf (K - 1) - xv) 0)]
      · have hs : Y 0 K xv = Y 0 (K - 1) xv := by
          have h := hYstep ⟨K - 1, by omega⟩ 0 xv
          rw [if_neg (by simp [hp])] at h
          rw [show (K - 1) + 1 = K by omega] at h
          rw [h]
        have hkey : (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 0
              + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 1
              + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 2
              + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 3
              + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 4
              + cb (2 * K) 0 = Y 0 (K - 1) xv := by
          simp [cw, cb, hK0, hKmod, hKdiv, hp, q0, q1, q3]
        rw [hkey, hs]
    have r1 : S (2 * K + 1) 1 = Y 1 K xv := by
      rw [show S (2 * K + 1) 1 = evalAux Θ (2 * K + 1) u ⟨1, hfm1⟩ from
        (hSu (2 * K + 1) ⟨1, hfm1⟩).symm]
      rw [hfin 1 hfm1, hsum5 (Dim (2 * K)) (fun n => cw (2 * K) 1 n * S (2 * K) n) hDimK]
      rcases hmod2 (K - 1) with hp | hp
      · have hs : Y 1 K xv = Y 1 (K - 1) xv := by
          have h := hYstep ⟨K - 1, by omega⟩ 1 xv
          rw [if_neg (by simp [hp])] at h
          rw [show (K - 1) + 1 = K by omega] at h
          rw [h]
        have hkey : (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 0
              + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 1
              + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 2
              + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 3
              + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 4
              + cb (2 * K) 1 = Y 1 (K - 1) xv := by
          simp [cw, cb, hK0, hKmod, hKdiv, hp, q0, q1, q3]
        rw [hkey, hs]
      · have hs : Y 1 K xv = max (Y 1 (K - 1) xv)
            (w * hh / 2 - w * max (xv - tf (K - 1)) 0 - w * max (tf (K - 1) - xv) 0) := by
          have h := hYstep ⟨K - 1, by omega⟩ 1 xv
          rw [if_pos (by simpa using hp)] at h
          rw [show (K - 1) + 1 = K by omega] at h
          have hnc : nodeCoord ℓ k ⟨K - 1, by omega⟩ DiffSign.zero = tf (K - 1) := rfl
          rw [hnc] at h
          rw [h]
          have harg : Real.rpow (mesh ℓ k) (1 / 2) *
                (mesh ℓ k / 2 - max (xv - tf (K - 1)) 0 - max (tf (K - 1) - xv) 0)
              = w * hh / 2 - w * max (xv - tf (K - 1)) 0 - w * max (tf (K - 1) - xv) 0 := by
            simp only [w, hh, tf]
            ring
          rw [harg]
        rw [hs]
        have hpf : pf (K - 1) = 1 := by ext; simpa [pf] using hp
        have hkey : (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 0
              + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 1
              + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 2
              + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 3
              + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 4
              + cb (2 * K) 1 = Y 1 (K - 1) xv + Dv (K - 1) := by
          simp [cw, cb, hK0, hKmod, hKdiv, hp, q0, q1, q3]
        rw [hkey]
        simp only [hDv, hpf]
        rw [hmax (Y 1 (K - 1) xv)
          (w * hh / 2 - w * max (xv - tf (K - 1)) 0 - w * max (tf (K - 1) - xv) 0)]
    have hi : (i : ℕ) < Dim (2 * K + 1) := by
      have h2 : Dim (2 * K + 1) = 2 := hout
      rw [h2]
      exact i.isLt
    have hcast : Fin.cast hout.symm i = (⟨(i : ℕ), hi⟩ : Fin (Dim (2 * K + 1))) :=
      Fin.ext (by simp)
    have hval : Θ.eval u (Fin.cast hout.symm i) = S (2 * K + 1) (i : ℕ) := by
      show evalAux Θ (2 * K + 1) u (Fin.cast hout.symm i) = S (2 * K + 1) (i : ℕ)
      rw [hcast]
      exact hSu (2 * K + 1) ⟨(i : ℕ), hi⟩
    rw [hval]
    fin_cases i
    · simpa using r0
    · simpa using r1
  exact ⟨Θ, hdepth, hin, hout, hwidth, hmain⟩
  /- @proof-region region.target-node.session.f9bac51bb2428251 end -/

end
end Statlib.Imported

