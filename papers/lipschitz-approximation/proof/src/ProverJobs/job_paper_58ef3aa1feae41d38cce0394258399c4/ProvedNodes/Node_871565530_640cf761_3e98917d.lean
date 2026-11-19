import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_106899788_4abd7175_2b84aa79
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3035123352_0e5b214c_fece38a5
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3138200936_2e5f59b2_e6f39a01
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3270605029_1e5f7fee_b540e645
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4216339630_c544ce9f_1dd90f91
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
theorem statopia_math_node_871565530_640cf761 : ∀ (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s) (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f)
    (ell : Fin d → ℕ) (hA : 0 < dStar f ell),
    let C0 : ℝ := (2 : ℝ) ^ d
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := levK ell i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (levK ell k.1)
    let Eta := (k : TI) → Fin 2
    let c : ((k : Fin d) → Fin (levK ell k)) → ℝ := dCoeff f ell
    let A : ℝ := dStar f ell
    let B : Fin d → ℝ := fun k => (mesh ell k) ^ ((3 : ℝ) / 2) / 2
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
    let Gscan : ℝ :=
      Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C0) *
        Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C0 ^ 2 / 2)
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
                  (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
            SSNN.splitNormProduct Theta ≤
              (∏ k ∈ coordTail d, (Real.sqrt (1 + mesh ell k)) ^ (levK ell k)) *
                (∏ a : ((k : Fin d) → Fin (levK ell k)),
                  Real.sqrt (1 + 4 * (dCoeff f ell a) ^ 2 / (mesh ell i0) ^ 2 +
                    ∑ k ∈ coordTail d, (dCoeff f ell a) ^ 2 / (mesh ell k) ^ 2)) *
                (1 + ∑ k ∈ coordTail d, (dStar f ell) ^ 2 / (mesh ell k) ^ 2) ^
                  (∏ k ∈ coordTail d, levK ell k) ∧
            SSNN.splitNormProduct Theta ≤
              Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C0 ^ 2 / 2) ∧
            (∀ k : TI, A / B k.1 ≤ 2 * C0) ∧
            0 < Gscan ∧
            (∀ (idx : Fin (2 ^ d) ≃ (Eta × Fin 2)),
              let Nmat : Matrix (Fin (2 ^ d * d)) (Fin (2 ^ d + 3 * d - 2)) ℝ :=
                fun r c1 =>
                  let p : Fin (2 ^ d) × Fin d := finProdFinEquiv.symm r
                  let cop : Fin (2 ^ d) := p.1
                  let slot : Fin d := p.2
                  if h0 : (slot : ℕ) = 0 then
                    (if c1 = e.symm (Sum.inl (idx cop)) then A⁻¹ else 0)
                  else
                    (if c1 = e.symm (Sum.inr (Sum.inl
                        (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
                         (idx cop).1 ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
                     then (B slot)⁻¹ else 0)
              let Rmat : Matrix (Fin 1) (Fin (2 ^ d)) ℝ :=
                fun _ cop => A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)
              SSNN.matOpNorm Nmat ≤
                max A⁻¹ (Real.rpow 2 (((d : ℝ) - 1) / 2) *
                  (⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹)) ∧
              SSNN.matOpNorm Rmat = A * Real.rpow 2 ((d : ℝ) / 2) ∧
              SSNN.matOpNorm Nmat * SSNN.matOpNorm Rmat ≤
                Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C0) ∧
              SSNN.splitNormProduct Theta * SSNN.matOpNorm Nmat * SSNN.matOpNorm Rmat ≤
                Gscan)) := by
  /- @proof-region region.target-node.session.093492be0df8c68a begin -/
  intro d hd s hs f hf ℓ hA C0 i0 Kp TI TB Eta c A B cell cs chi Rfun mfun qfun St reset
    insP insN pre dec Nblk init ops oneStep Pterm Nterm Gscan
  let Sd : ℕ := 2 ^ d + 3 * d - 2
  let zeta : ℝ := (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ))
  have hA0 : (0 : ℝ) ≤ A := le_of_lt hA
  have hc : ∀ a : (k : Fin d) → Fin (levK ℓ k), |c a| ≤ A :=
    fun a => le_ciSup
      (Finite.bddAbove_range (fun a : (k : Fin d) → Fin (levK ℓ k) => |dCoeff f ℓ a|)) a
  obtain ⟨htheta, hcoeff, hsum, hdstar, hreset⟩ :=
    statopia_math_node_3138200936_2e5f59b2 d hd s hs f hf ℓ
  have hζpos : 0 < zeta := by
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h1 : (0 : ℝ) < (s - (d : ℝ) / 2 - 1) / (d : ℝ) := div_pos (by linarith) hd0
    have h2 : (0 : ℝ) < min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) :=
      lt_min (by norm_num) h1
    simp only [zeta]
    linarith
  have hmeshpos : ∀ r : Fin d, (0 : ℝ) < mesh ℓ r := fun r => by
    have hK : (0 : ℝ) < ((levK ℓ r : ℕ) : ℝ) := by
      have h2 : (0 : ℕ) < levK ℓ r := by
        simp only [levK]
        exact pow_pos (by norm_num) _
      exact_mod_cast h2
    simp only [mesh]
    exact inv_pos.mpr hK
  have hmeshle : ∀ r : Fin d, mesh ℓ r ≤ 1 := fun r => by
    have hK : (1 : ℝ) ≤ ((levK ℓ r : ℕ) : ℝ) := by
      have h2 : (1 : ℕ) ≤ levK ℓ r := by
        simp only [levK]
        exact one_le_pow₀ (by norm_num)
      exact_mod_cast h2
    simp only [mesh]
    exact inv_le_one_of_one_le₀ hK
  obtain ⟨Θ, hdepth, hin, hout, hwidth, embBlk, hsplit⟩ :=
    statopia_math_node_106899788_4abd7175 d hd ℓ (dCoeff f ℓ) (dStar f ℓ) hA0 hc
  obtain ⟨emb, hcoordP, hcoordG, hcoordX⟩ := embBlk
  have hcardTail : (coordTail d).card = d - 1 := by
    have hd0 : 0 < d := by omega
    have hsub : coordTail d = (Finset.univ : Finset (Fin d)).erase ⟨0, hd0⟩ := by
      ext k
      simp only [coordTail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true]
      exact ⟨fun h hk => by rw [hk] at h; exact absurd h (by simp),
        fun h => Nat.pos_of_ne_zero fun hc => h (Fin.ext hc)⟩
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hcardTI : Fintype.card TI = d - 1 := by
    have h1 : Fintype.card TI = (Finset.univ.filter (fun k : Fin d => k ≠ i0)).card :=
      Fintype.card_subtype (fun k : Fin d => k ≠ i0)
    rw [h1]
    have h2 : (Finset.univ.filter (fun k : Fin d => k ≠ i0)) = coordTail d := by
      ext k
      simp only [coordTail, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk
        rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
        · exact absurd (Fin.ext (by simpa using h)) hk
        · exact h
      · intro hk h
        rw [h] at hk
        exact absurd hk (by simp [i0])
    rw [h2, hcardTail]
  have hcardEta : Fintype.card Eta = 2 ^ (d - 1) := by
    have h1 : Fintype.card Eta = Fintype.card ((k : TI) → Fin 2) := rfl
    rw [h1, Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Finset.prod_const, Finset.card_univ, hcardTI]
  have hcardProd : Fintype.card (Eta × Fin 2) = 2 ^ d := by
    rw [Fintype.card_prod, hcardEta, Fintype.card_fin]
    have hd1 : 1 ≤ d := by omega
    calc 2 ^ (d - 1) * 2 = 2 ^ (d - 1 + 1) := by rw [pow_succ]
      _ = 2 ^ d := by rw [Nat.sub_add_cancel hd1]
  let idx : Fin (2 ^ d) ≃ (Eta × Fin 2) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardProd])
  let Nmat : Matrix (Fin (2 ^ d * d)) (Fin Sd) ℝ := fun r c1 =>
    let p : Fin (2 ^ d) × Fin d := finProdFinEquiv.symm r
    let cop : Fin (2 ^ d) := p.1
    let slot : Fin d := p.2
    if h0 : (slot : ℕ) = 0 then
      (if c1 = emb.symm (Sum.inl (idx cop)) then A⁻¹ else 0)
    else
      let kmem : slot ≠ i0 := fun hh => h0 (by simpa using congrArg Fin.val hh)
      (if c1 = emb.symm (Sum.inr (Sum.inl (⟨slot, kmem⟩, (idx cop).1 ⟨slot, kmem⟩)))
        then (B slot)⁻¹ else 0)
  let Rmat : Matrix (Fin 1) (Fin (2 ^ d)) ℝ :=
    fun _ cop => A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)
  have hsplitExp : SSNN.splitNormProduct Θ ≤
      Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C0 ^ 2 / 2) := by
    have hcard : (coordTail d).card = d - 1 := by
      have hd0 : 0 < d := by omega
      have hsub : coordTail d = (Finset.univ : Finset (Fin d)).erase ⟨0, hd0⟩ := by
        ext k
        simp only [coordTail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true]
        exact ⟨fun h hk => by rw [hk] at h; exact absurd h (by simp),
          fun h => Nat.pos_of_ne_zero fun hc => h (Fin.ext hc)⟩
      rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    have hT1 : (∏ k ∈ coordTail d, Real.sqrt (1 + mesh ℓ k) ^ levK ℓ k) ≤
        Real.exp (((d : ℝ) - 1) / 2) := by
      have hfac : ∀ k ∈ coordTail d,
          Real.sqrt (1 + mesh ℓ k) ^ levK ℓ k ≤ Real.exp (1 / 2) := by
        intro k hk
        have hKne : ((levK ℓ k : ℕ) : ℝ) ≠ 0 := by
          have h2 : (0 : ℝ) < ((levK ℓ k : ℕ) : ℝ) := by
            have h3 : (0 : ℕ) < levK ℓ k := by
              simp only [levK]
              exact pow_pos (by norm_num) _
            exact_mod_cast h3
          exact ne_of_gt h2
        have hKh : ((levK ℓ k : ℕ) : ℝ) * mesh ℓ k = 1 := by
          simp only [mesh]
          exact mul_inv_cancel₀ hKne
        have hs1 : Real.sqrt (1 + mesh ℓ k) ≤ 1 + mesh ℓ k / 2 := by
          rw [Real.sqrt_le_iff]
          have hkpos : (0 : ℝ) < mesh ℓ k := hmeshpos k
          refine ⟨by linarith, ?_⟩
          nlinarith [sq_nonneg (mesh ℓ k)]
        have hs2 : 1 + mesh ℓ k / 2 ≤ Real.exp (mesh ℓ k / 2) := by
          have h := Real.add_one_le_exp (mesh ℓ k / 2)
          linarith
        have hs : Real.sqrt (1 + mesh ℓ k) ≤ Real.exp (mesh ℓ k / 2) := le_trans hs1 hs2
        calc Real.sqrt (1 + mesh ℓ k) ^ levK ℓ k
            ≤ Real.exp (mesh ℓ k / 2) ^ levK ℓ k :=
              pow_le_pow_left₀ (Real.sqrt_nonneg (1 + mesh ℓ k)) hs (levK ℓ k)
          _ = Real.exp (((levK ℓ k : ℕ) : ℝ) * (mesh ℓ k / 2)) := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp (1 / 2) := by
              congr 1
              have h2 : ((levK ℓ k : ℕ) : ℝ) * (mesh ℓ k / 2) =
                  (((levK ℓ k : ℕ) : ℝ) * mesh ℓ k) / 2 := by ring
              rw [h2, hKh]
      calc ∏ k ∈ coordTail d, Real.sqrt (1 + mesh ℓ k) ^ levK ℓ k
          ≤ ∏ k ∈ coordTail d, Real.exp (1 / 2) :=
            Finset.prod_le_prod (fun k _ => pow_nonneg (Real.sqrt_nonneg _) _) hfac
        _ = Real.exp ((coordTail d).card * (1 / 2)) := by
            rw [← Real.exp_sum]
            congr 1
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = Real.exp (((d : ℝ) - 1) / 2) := by
            rw [hcard]
            congr 1
            have hd1 : (1 : ℕ) ≤ d := by omega
            rw [Nat.cast_sub hd1]
            ring
    have hT2 : (∏ a : (k : Fin d) → Fin (levK ℓ k),
          Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
            ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2)) ≤
        Real.exp (((d : ℝ) + 3) / 2 * C0 ^ 2) := by
      have hfac2 : ∀ a : (k : Fin d) → Fin (levK ℓ k),
          Real.sqrt (1 + (4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
            ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2)) ≤
          Real.exp ((4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
            ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2) / 2) := by
        intro a
        have ht0 : (0 : ℝ) ≤ 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
            ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2 :=
          add_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
            (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
        have h1 : Real.sqrt (1 + (4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
              ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2)) ≤
            1 + (4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
              ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2) / 2 := by
          rw [Real.sqrt_le_iff]
          exact ⟨by linarith, by nlinarith⟩
        have h2 : 1 + (4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
              ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2) / 2 ≤
            Real.exp ((4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
              ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2) / 2) := by
          have h := Real.add_one_le_exp ((4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
            ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2) / 2)
          linarith
        exact le_trans h1 h2
      have hA4 : (∑ a : (k : Fin d) → Fin (levK ℓ k),
            4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2) ≤ 4 * C0 ^ 2 := by
        have h2 : (∑ a : (k : Fin d) → Fin (levK ℓ k),
            (c a) ^ 2 / (mesh ℓ i0) ^ 2) ≤ C0 ^ 2 := le_trans (hsum i0).1 (hsum i0).2
        have h4 : (∑ a : (k : Fin d) → Fin (levK ℓ k),
            4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2) =
            4 * (∑ a : (k : Fin d) → Fin (levK ℓ k), (c a) ^ 2 / (mesh ℓ i0) ^ 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [h4]
        linarith
      have hB4 : (∑ a : (k : Fin d) → Fin (levK ℓ k),
            ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2) ≤
            ((d : ℝ) - 1) * C0 ^ 2 := by
        rw [Finset.sum_comm]
        have h2 : ∀ k ∈ coordTail d,
            (∑ a : (k' : Fin d) → Fin (levK ℓ k'), (c a) ^ 2 / (mesh ℓ k) ^ 2) ≤
              C0 ^ 2 :=
          fun k _ => le_trans (hsum k).1 (hsum k).2
        calc (∑ k ∈ coordTail d, ∑ a : (k' : Fin d) → Fin (levK ℓ k'),
              (c a) ^ 2 / (mesh ℓ k) ^ 2)
            ≤ ∑ k ∈ coordTail d, C0 ^ 2 := Finset.sum_le_sum h2
          _ = ((coordTail d).card : ℝ) * C0 ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((d : ℝ) - 1) * C0 ^ 2 := by
              rw [hcard]
              have hd1 : (1 : ℕ) ≤ d := by omega
              rw [Nat.cast_sub hd1]
              ring
      have hsum_t : (∑ a : (k : Fin d) → Fin (levK ℓ k),
            (4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
              ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2)) ≤
            ((d : ℝ) + 3) * C0 ^ 2 := by
        rw [Finset.sum_add_distrib]
        linarith
      calc ∏ a : (k : Fin d) → Fin (levK ℓ k),
            Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
              ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2)
          = ∏ a : (k : Fin d) → Fin (levK ℓ k),
            Real.sqrt (1 + (4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
              ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2)) := by
            simp only [add_assoc]
        _ ≤ ∏ a : (k : Fin d) → Fin (levK ℓ k),
            Real.exp ((4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
              ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2) / 2) :=
            Finset.prod_le_prod (fun a _ => Real.sqrt_nonneg _) (fun a _ => hfac2 a)
        _ = Real.exp (∑ a : (k : Fin d) → Fin (levK ℓ k),
              (4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
                ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2) / 2) := by
            rw [Real.exp_sum]
        _ = Real.exp ((∑ a : (k : Fin d) → Fin (levK ℓ k),
              (4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
                ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2)) / 2) := by
            congr 1
            rw [← Finset.sum_div]
        _ ≤ Real.exp (((d : ℝ) + 3) / 2 * C0 ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            linarith
    have hT3 : (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2) ^
          (∏ k ∈ coordTail d, levK ℓ k) ≤ Real.exp (((d : ℝ) - 1) * C0 ^ 2) := by
      have hSnn : (0 : ℝ) ≤ ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2 :=
        Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg A) (sq_nonneg (mesh ℓ k))
      have hbase : 1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2 ≤
          Real.exp (∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2) := by
        have h := Real.add_one_le_exp (∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2)
        linarith
      have hNS : ((∏ k ∈ coordTail d, levK ℓ k : ℕ) : ℝ) *
            (∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2) ≤ ((d : ℝ) - 1) * C0 ^ 2 := by
        have hNcast : ((∏ k ∈ coordTail d, levK ℓ k : ℕ) : ℝ) =
            ∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ) := by push_cast; rfl
        rw [hNcast]
        calc (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ)) *
              (∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2)
            = ∑ k ∈ coordTail d, (∏ k' ∈ coordTail d, ((levK ℓ k' : ℕ) : ℝ)) *
                (A ^ 2 / (mesh ℓ k) ^ 2) := by rw [Finset.mul_sum]
          _ ≤ ∑ k ∈ coordTail d, C0 ^ 2 := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkpos : 0 < (k : ℕ) := by
                have h := hk
                simp only [coordTail, Finset.mem_filter, Finset.mem_univ, true_and] at h
                exact h
              have h1 := (hreset k hkpos).1
              have h2 := (hreset k hkpos).2
              have h3 : (∏ k' ∈ coordTail d, ((levK ℓ k' : ℕ) : ℝ)) *
                    (A ^ 2 / (mesh ℓ k) ^ 2) =
                  (∏ k' ∈ coordTail d, ((levK ℓ k' : ℕ) : ℝ)) *
                    (dStar f ℓ) ^ 2 / (mesh ℓ k) ^ 2 := by
                rw [mul_div_assoc]
              rw [h3]
              exact le_trans h1 h2
          _ = ((coordTail d).card : ℝ) * C0 ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((d : ℝ) - 1) * C0 ^ 2 := by
              rw [hcard]
              have hd1 : (1 : ℕ) ≤ d := by omega
              rw [Nat.cast_sub hd1]
              ring
      have h1 : (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2) ^
            (∏ k ∈ coordTail d, levK ℓ k) ≤
          Real.exp (∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2) ^
            (∏ k ∈ coordTail d, levK ℓ k) :=
        pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2)
          hbase (∏ k ∈ coordTail d, levK ℓ k)
      have h2 : Real.exp (∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2) ^
            (∏ k ∈ coordTail d, levK ℓ k) =
          Real.exp (((∏ k ∈ coordTail d, levK ℓ k : ℕ) : ℝ) *
            (∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2)) := by
        rw [Real.exp_nat_mul]
      have h3 : Real.exp (((∏ k ∈ coordTail d, levK ℓ k : ℕ) : ℝ) *
            (∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2)) ≤
          Real.exp (((d : ℝ) - 1) * C0 ^ 2) := Real.exp_le_exp.mpr hNS
      exact le_trans h1 (le_trans (le_of_eq h2) h3)
    have hT2nn : (0 : ℝ) ≤ ∏ a : (k : Fin d) → Fin (levK ℓ k),
          Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
            ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2) :=
      Finset.prod_nonneg fun a _ => Real.sqrt_nonneg _
    have hT3nn : (0 : ℝ) ≤ (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2) ^
          (∏ k ∈ coordTail d, levK ℓ k) :=
      pow_nonneg (by
        have h1 : (0 : ℝ) ≤ ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2 :=
          Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg A) (sq_nonneg (mesh ℓ k))
        linarith) _
    have hep1 : (0 : ℝ) ≤ Real.exp (((d : ℝ) - 1) / 2) := (Real.exp_pos _).le
    have hep2 : (0 : ℝ) ≤ Real.exp (((d : ℝ) + 3) / 2 * C0 ^ 2) := (Real.exp_pos _).le
    have hstep1 : SSNN.splitNormProduct Θ ≤ Real.exp (((d : ℝ) - 1) / 2) *
        Real.exp (((d : ℝ) + 3) / 2 * C0 ^ 2) * Real.exp (((d : ℝ) - 1) * C0 ^ 2) := by
      refine le_trans hsplit ?_
      have h1 := mul_le_mul hT1 hT2 hT2nn hep1
      exact mul_le_mul h1 hT3 hT3nn (mul_nonneg hep1 hep2)
    refine le_trans hstep1 (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hratio : ∀ k ∈ coordTail d, A / B k ≤ 2 * C0 := by
    intro k hk
    have hC0nn : (0 : ℝ) ≤ C0 := by
      simp only [C0]
      positivity
    have hhp : (0 : ℝ) < mesh ℓ k := hmeshpos k
    have h3pos : (0 : ℝ) < (mesh ℓ k) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hhp (3 / 2)
    have h3nn : (0 : ℝ) ≤ (mesh ℓ k) ^ (3 / 2 : ℝ) := le_of_lt h3pos
    have hζle : (mesh ℓ k) ^ zeta ≤ 1 :=
      Real.rpow_le_one (le_of_lt hhp) (hmeshle k) (le_of_lt hζpos)
    have hPle : (∏ r ∈ Finset.univ.erase k, (mesh ℓ r) ^ (1 / 2 + zeta)) ≤ 1 :=
      Finset.prod_le_one (fun r _ => Real.rpow_nonneg (le_of_lt (hmeshpos r)) _)
        (fun r _ => Real.rpow_le_one (le_of_lt (hmeshpos r)) (hmeshle r) (by linarith))
    have hPnn : (0 : ℝ) ≤ ∏ r ∈ Finset.univ.erase k, (mesh ℓ r) ^ (1 / 2 + zeta) :=
      Finset.prod_nonneg (fun r _ => Real.rpow_nonneg (le_of_lt (hmeshpos r)) _)
    have hsup : A ≤ C0 * (mesh ℓ k) ^ (3 / 2 + zeta) *
        ∏ r ∈ Finset.univ.erase k, (mesh ℓ r) ^ (1 / 2 + zeta) := by
      haveI : Nonempty ((j : Fin d) → Fin (levK ℓ j)) :=
        ⟨fun j => ⟨0, by simp only [levK]; positivity⟩⟩
      exact ciSup_le fun a => hcoeff a k
    rw [Real.rpow_add hhp (3 / 2) zeta] at hsup
    have hZP : (mesh ℓ k) ^ zeta *
        (∏ r ∈ Finset.univ.erase k, (mesh ℓ r) ^ (1 / 2 + zeta)) ≤ 1 := by
      have h := mul_le_mul hζle hPle hPnn (by norm_num : (0 : ℝ) ≤ 1)
      simpa using h
    have hC0h3 : (0 : ℝ) ≤ C0 * (mesh ℓ k) ^ (3 / 2 : ℝ) := mul_nonneg hC0nn h3nn
    have hstep : C0 * ((mesh ℓ k) ^ (3 / 2 : ℝ) * (mesh ℓ k) ^ zeta) *
          (∏ r ∈ Finset.univ.erase k, (mesh ℓ r) ^ (1 / 2 + zeta)) ≤
        C0 * (mesh ℓ k) ^ (3 / 2 : ℝ) := by
      calc C0 * ((mesh ℓ k) ^ (3 / 2 : ℝ) * (mesh ℓ k) ^ zeta) *
            (∏ r ∈ Finset.univ.erase k, (mesh ℓ r) ^ (1 / 2 + zeta))
          = C0 * (mesh ℓ k) ^ (3 / 2 : ℝ) * ((mesh ℓ k) ^ zeta *
              ∏ r ∈ Finset.univ.erase k, (mesh ℓ r) ^ (1 / 2 + zeta)) := by ring
        _ ≤ C0 * (mesh ℓ k) ^ (3 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hZP hC0h3
        _ = C0 * (mesh ℓ k) ^ (3 / 2 : ℝ) := by ring
    have hAle : A ≤ C0 * (mesh ℓ k) ^ (3 / 2 : ℝ) := le_trans hsup hstep
    have hAle : A ≤ C0 * (mesh ℓ k) ^ (3 / 2 : ℝ) := le_trans hsup hstep
    have hBk : B k = (mesh ℓ k) ^ (3 / 2 : ℝ) / 2 := rfl
    rw [hBk, div_le_iff₀ (div_pos h3pos (by norm_num : (0 : ℝ) < 2))]
    nlinarith [hAle]
  have hratioTI : ∀ k : TI, A / B k.1 ≤ 2 * C0 := by
    intro k
    refine hratio k.1 ?_
    simp only [coordTail, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.pos_of_ne_zero fun h0 => k.2 (Fin.ext (by simp [i0, h0]))
  have hGpos : 0 < Gscan := by
    have h1 : (0 : ℝ) < Real.rpow 2 ((d : ℝ) - 1 / 2) :=
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
    have h2 : (0 : ℝ) < max 1 (2 * C0) :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left 1 (2 * C0))
    have h3 : (0 : ℝ) <
        Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C0 ^ 2 / 2) :=
      Real.exp_pos _
    simp only [Gscan]
    exact mul_pos (mul_pos h1 h2) h3
  refine ⟨Θ, hdepth, hin, hout, hwidth, emb, hcoordP, hcoordG, hcoordX, hsplit, hsplitExp,
    hratioTI, hGpos, ?_⟩
  intro idx Nmat Rmat
  have hNmat : SSNN.matOpNorm Nmat ≤ max (A⁻¹)
      (Real.rpow 2 (((d : ℝ) - 1) / 2) *
        (⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹)) :=
    statopia_math_node_3270605029_1e5f7fee d hd A hA B
      (fun k => by
        simp only [B]
        exact div_pos (Real.rpow_pos_of_pos (hmeshpos k) (3 / 2)) two_pos)
      emb idx Nmat (fun r c1 => rfl)
  have hRmat : SSNN.matOpNorm Rmat = A * Real.rpow 2 ((d : ℝ) / 2) :=
    statopia_math_node_3035123352_0e5b214c d hd A hA0 Rmat (by
      intro j
      by_cases h : ((idx j).2 : ℕ) = 0
      · left
        simp only [Rmat]
        rw [if_pos h]
        ring
      · right
        simp only [Rmat]
        rw [if_neg h]
        ring)
  have hprod : SSNN.matOpNorm Nmat * SSNN.matOpNorm Rmat ≤
      Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C0) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hppnn : (0 : ℝ) ≤ Real.rpow 2 ((d : ℝ) - 1 / 2) := (Real.rpow_pos_of_pos h2pos _).le
    have hsnn : (0 : ℝ) ≤ Real.rpow 2 ((d : ℝ) / 2) := (Real.rpow_pos_of_pos h2pos _).le
    have hAsnn : (0 : ℝ) ≤ A * Real.rpow 2 ((d : ℝ) / 2) := mul_nonneg hA0 hsnn
    have hsle : Real.rpow 2 ((d : ℝ) / 2) ≤ Real.rpow 2 ((d : ℝ) - 1 / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hsq : Real.rpow 2 (((d : ℝ) - 1) / 2) * Real.rpow 2 ((d : ℝ) / 2) =
        Real.rpow 2 ((d : ℝ) - 1 / 2) := by
      have h : (2 : ℝ) ^ (((d : ℝ) - 1) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) =
          (2 : ℝ) ^ ((d : ℝ) - 1 / 2) := by
        rw [← Real.rpow_add h2pos]
        have hexp : ((d : ℝ) - 1) / 2 + (d : ℝ) / 2 = (d : ℝ) - 1 / 2 := by ring
        rw [hexp]
      exact h
    have hsupB : (⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹) ≤ 2 * C0 / A := by
      haveI hNE : Nonempty {k : Fin d // k ∈ coordTail d} :=
        ⟨⟨⟨1, by omega⟩, by simp [coordTail]⟩⟩
      refine ciSup_le fun k => ?_
      have hBpos : (0 : ℝ) < B k.1 := by
        have h1 : (0 : ℝ) < mesh ℓ k.1 := hmeshpos k.1
        simp only [B]
        exact div_pos (Real.rpow_pos_of_pos h1 (3 / 2)) two_pos
      rw [le_div_iff₀ hA, mul_comm (B k.1)⁻¹ A]
      exact hratio k.1 k.2
    have hAsup : (⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹) * A ≤ 2 * C0 := by
      have h := mul_le_mul_of_nonneg_right hsupB hA0
      have h2 : (2 * C0 / A) * A = 2 * C0 := by
        have hAne : A ≠ 0 := ne_of_gt hA
        field_simp
      rwa [h2] at h
    have hcaseA : A⁻¹ * (A * Real.rpow 2 ((d : ℝ) / 2)) ≤
        Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C0) := by
      have hAinv : A⁻¹ * (A * Real.rpow 2 ((d : ℝ) / 2)) = Real.rpow 2 ((d : ℝ) / 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hA), one_mul]
      rw [hAinv]
      calc Real.rpow 2 ((d : ℝ) / 2)
          ≤ Real.rpow 2 ((d : ℝ) - 1 / 2) := hsle
        _ = Real.rpow 2 ((d : ℝ) - 1 / 2) * 1 := by ring
        _ ≤ Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C0) :=
            mul_le_mul_of_nonneg_left (le_max_left 1 (2 * C0)) hppnn
    have hcaseB : (Real.rpow 2 (((d : ℝ) - 1) / 2) *
          (⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹)) *
          (A * Real.rpow 2 ((d : ℝ) / 2)) ≤
        Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C0) := by
      have hre : (Real.rpow 2 (((d : ℝ) - 1) / 2) *
            (⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹)) *
            (A * Real.rpow 2 ((d : ℝ) / 2))
          = Real.rpow 2 ((d : ℝ) - 1 / 2) *
            ((⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹) * A) := by
        rw [← hsq]
        ring
      rw [hre]
      calc Real.rpow 2 ((d : ℝ) - 1 / 2) *
            ((⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹) * A)
          ≤ Real.rpow 2 ((d : ℝ) - 1 / 2) * (2 * C0) :=
            mul_le_mul_of_nonneg_left hAsup hppnn
        _ ≤ Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C0) :=
            mul_le_mul_of_nonneg_left (le_max_right 1 (2 * C0)) hppnn
    have hstep : SSNN.matOpNorm Nmat * SSNN.matOpNorm Rmat ≤
        max (A⁻¹) (Real.rpow 2 (((d : ℝ) - 1) / 2) *
          (⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹)) *
          (A * Real.rpow 2 ((d : ℝ) / 2)) := by
      rw [hRmat]
      exact mul_le_mul_of_nonneg_right hNmat hAsnn
    refine le_trans hstep ?_
    calc max (A⁻¹) (Real.rpow 2 (((d : ℝ) - 1) / 2) *
          (⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹)) *
          (A * Real.rpow 2 ((d : ℝ) / 2))
        = max (A⁻¹ * (A * Real.rpow 2 ((d : ℝ) / 2)))
            ((Real.rpow 2 (((d : ℝ) - 1) / 2) *
              (⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹)) *
              (A * Real.rpow 2 ((d : ℝ) / 2))) := by
          rcases le_total A⁻¹ (Real.rpow 2 (((d : ℝ) - 1) / 2) *
            (⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹)) with h | h
          · rw [max_eq_right h,
              max_eq_right (mul_le_mul_of_nonneg_right h hAsnn)]
          · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h hAsnn)]
      _ ≤ Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C0) := max_le hcaseA hcaseB
  have hfinal : SSNN.splitNormProduct Θ * SSNN.matOpNorm Nmat * SSNN.matOpNorm Rmat ≤
      Gscan := by
    have hMnn : (0 : ℝ) ≤ SSNN.matOpNorm Nmat := by
      simp only [SSNN.matOpNorm]
      exact norm_nonneg _
    have hRnn : (0 : ℝ) ≤ SSNN.matOpNorm Rmat := by
      simp only [SSNN.matOpNorm]
      exact norm_nonneg _
    have hexp : (0 : ℝ) ≤
        Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C0 ^ 2 / 2) :=
      (Real.exp_pos _).le
    have hstep := mul_le_mul hsplitExp hprod (mul_nonneg hMnn hRnn) hexp
    calc SSNN.splitNormProduct Θ * SSNN.matOpNorm Nmat * SSNN.matOpNorm Rmat
        = SSNN.splitNormProduct Θ * (SSNN.matOpNorm Nmat * SSNN.matOpNorm Rmat) :=
          mul_assoc _ _ _
      _ ≤ Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C0 ^ 2 / 2) *
            (Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C0)) := hstep
      _ = Gscan := by
          simp only [Gscan]
          exact mul_comm _ _
  exact ⟨hNmat, hRmat, hprod, hfinal⟩
  /- @proof-region region.target-node.session.093492be0df8c68a end -/

end
end Statlib.Imported

