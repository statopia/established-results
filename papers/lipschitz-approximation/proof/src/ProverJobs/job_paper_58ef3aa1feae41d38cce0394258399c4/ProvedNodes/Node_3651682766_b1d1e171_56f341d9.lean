import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1056192267_d2a07409_74646732
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1693199562_36753cf3_339483b2
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_17601390_fc1ad531_8aedc280
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2360123223_7a379083_5b1603a4
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2394067041_3efa24df_c7ced878
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3290740256_41ef7fab_8d491c62
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_332710723_f828dc28_88a70008
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_408083038_222cbc2d_da258cec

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
theorem statopia_math_node_3651682766_b1d1e171 : ∀ (d : ℕ) (hd : 2 ≤ d) (ell : Fin d → ℕ)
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
    ∃ (Theta : SSNN)
      (hdepth : Theta.depth = 2 * (∏ k : Fin d, levK ell k) +
        4 * ((∏ k : TI, levK ell k.1) - (∏ k : TI, min 2 (levK ell k.1))))
      (hin : Theta.dim 0 = d) (hout : Theta.dim (Theta.depth + 1) = 2 ^ d + 3 * d - 2),
      (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ 2 ^ d + 4 * d - 1) ∧
        ∃ e : Fin (2 ^ d + 3 * d - 2) ≃ (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d,
          (∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ (xi : Eta) (sigma : Fin 2),
            Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                (Fin.cast hout.symm (e.symm (Sum.inl (xi, sigma)))) =
              (if (sigma : ℕ) = 0 then Pterm x xi else Nterm x xi)) ∧
          (∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ k : Fin d,
            Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) := by
  /- @proof-region region.target-node.session.ce6c7814bda5073b begin -/
  intro d hd ℓ c A hA hc
  classical
  have hTI : Fintype.card {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} = d - 1 := by
    rw [Fintype.card_subtype]
    have h1 : (Finset.univ.filter (fun k : Fin d => k ≠ (⟨0, by omega⟩ : Fin d)))
        = Finset.univ.erase (⟨0, by omega⟩ : Fin d) := by
      ext k
      simp [Finset.mem_erase, eq_comm]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hEta : Fintype.card ((k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2)
      = 2 ^ (d - 1) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Finset.prod_const, Finset.card_univ, hTI]
  have hcard : Fintype.card ((({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2 ⊕
      ((({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) × Fin 2) ⊕ Fin d))
      = 2 ^ d + 3 * d - 2 := by
    have hpow : 2 ^ (d - 1) * 2 = 2 ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hEta, hTI]
    rw [hpow]
    omega
  let e : Fin (2 ^ d + 3 * d - 2) ≃
      ((({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2 ⊕
        ((({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) × Fin 2) ⊕ Fin d)) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let Sd : ℕ := 2 ^ d + 3 * d - 2
  let Wv : ℕ := 2 ^ d + 4 * d - 1
  let e2 : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)} ≃ Fin (d - 1) :=
    Fintype.equivFinOfCardEq hTI

  have hpow2 : 2 ^ (d - 1) * 2 = 2 ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hEta2 :
      Fintype.card (((k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2)
        = 2 ^ d := by
    rw [Fintype.card_prod, hEta, Fintype.card_fin, hpow2]
  let eA : ((k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2 ≃ Fin (2 ^ d) :=
    Fintype.equivFinOfCardEq hEta2
  let Mp : ℕ := 2 ^ d + 2 * d + 2
  have hMpW : Mp ≤ Wv := by
    simp only [Mp, Wv]
    omega
  let coordPos : Fin d → ℕ :=
    fun k => if h : k = (⟨0, by omega⟩ : Fin d) then 0 else 1 + (e2 ⟨k, h⟩ : ℕ)
  have hcoordPos : ∀ k : Fin d, coordPos k ≤ d - 1 := by
    intro k
    by_cases h : k = (⟨0, by omega⟩ : Fin d)
    · simp only [coordPos, dif_pos h]
      exact Nat.zero_le _
    · simp only [coordPos, dif_neg h]
      have := (e2 ⟨k, h⟩).isLt
      rw [Nat.add_comm]
      exact Nat.succ_le_of_lt this
  have hcoordRow : ∀ k : Fin d, 1 + coordPos k < Mp := by
    intro k
    have := hcoordPos k
    simp only [Mp]
    omega
  let coordRow : Fin d → Fin Mp := fun k => ⟨1 + coordPos k, hcoordRow k⟩
  have hcoefRow :
      ∀ ξσ : ((k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2,
        2 * d + 2 + (eA ξσ : ℕ) < Mp := by
    intro ξσ
    have := (eA ξσ).isLt
    simp only [Mp]
    omega
  let coefRow : ((k : {k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2 → Fin Mp :=
    fun ξσ => ⟨2 * d + 2 + (eA ξσ : ℕ), hcoefRow ξσ⟩


  let i0c : Fin d := ⟨0, by omega⟩
  let Kpc : ℕ := levK ℓ i0c
  let TIc := {k : Fin d // k ≠ i0c}
  let TBc := (k : TIc) → Fin (levK ℓ k.1)
  let Etac := TIc → Fin 2
  let csc : TBc → Fin Kpc → ℝ := fun ab b =>
    c (fun k => if h : k = i0c then h.symm ▸ b else ab ⟨k, h⟩)
  let chic : TBc → Etac := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
  let Rfunc : TBc → (Fin d → ℝ) → ℝ := fun ab x =>
    ∑ k : TIc, (A / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
  let mfunc : TBc → Fin Kpc → (Fin d → ℝ) → ℝ := fun ab b x =>
    ∑ k : TIc, (|csc ab b| / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
  let qfunc : TBc → Fin Kpc → (Fin d → ℝ) → ℝ := fun ab b x =>
    (2 * |csc ab b| / mesh ℓ i0c) *
      max 0 (mesh ℓ i0c / 2 - |x i0c - ((b : ℝ) + 1 / 2) * mesh ℓ i0c|)
  let Stc := (Fin d → ℝ) → Etac → ℝ
  let resetc : Stc → TBc → Stc := fun P ab x eta =>
    if eta = chic ab then min (P x eta) (Rfunc ab x) else P x eta
  let insPc : Stc → TBc → Fin Kpc → Stc := fun P ab b x eta =>
    if eta = chic ab then
      (if 0 ≤ csc ab b then max (P x eta) (qfunc ab b x - mfunc ab b x) else P x eta)
    else P x eta
  let insNc : Stc → TBc → Fin Kpc → Stc := fun N ab b x eta =>
    if eta = chic ab then
      (if csc ab b < 0 then max (N x eta) (qfunc ab b x - mfunc ab b x) else N x eta)
    else N x eta
  let prec : TIc → ℕ :=
    fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TIc => k'.1 < k.1), levK ℓ k'.1
  let decc : ℕ → TBc := fun i k =>
    ⟨(i / prec k) % levK ℓ k.1, Nat.mod_lt _ (by simp only [levK]; positivity)⟩
  let Nblkc : ℕ := ∏ k : TIc, levK ℓ k.1
  let initc : Stc × Stc := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
  let opsc : List (ℕ × Option (Fin Kpc)) :=
    (List.range Nblkc).flatMap (fun i =>
      (i, none) :: (List.finRange Kpc).map (fun b => (i, some b)))
  let oneStepc : Stc × Stc → (ℕ × Option (Fin Kpc)) → Stc × Stc := fun st p =>
    match p.2 with
    | none => (resetc st.1 (decc p.1), resetc st.2 (decc p.1))
    | some b => (insPc st.1 (decc p.1) b, insNc st.2 (decc p.1) b)
  let Ptermc : Stc := (opsc.foldl oneStepc initc).1
  let Ntermc : Stc := (opsc.foldl oneStepc initc).2
  let nBit : ℕ := ∏ k : TIc, min 2 (levK ℓ k.1)
  let Nbc : ℕ := Nblkc * Kpc + 2 * (Nblkc - nBit)
  let depthc : ℕ := 2 * Nbc
  let dimF : ℕ → ℕ := fun j => if j = 0 then d else if j = depthc + 1 then Sd else Mp
  have hdimF0 : dimF 0 = d := by
    simp only [dimF]
    simp
  have hdimFtop : dimF (depthc + 1) = Sd := by
    simp only [dimF]
    simp
  have hdimFmid : ∀ j, 1 ≤ j → j ≤ depthc → dimF j = Mp := by
    intro j h1 h2
    simp only [dimF]
    rw [if_neg (Nat.pos_iff_ne_zero.mp h1),
      if_neg (Nat.ne_of_lt (Nat.lt_succ_iff.mpr h2))]
  have hwidth : ∀ j, j ≤ depthc + 1 → dimF j ≤ 2 ^ d + 4 * d - 1 := by
    intro j hj
    have hp : (0 : ℕ) < 2 ^ d := Nat.two_pow_pos d
    by_cases h0 : j = 0
    · rw [h0, hdimF0]
      omega
    · by_cases htop : j = depthc + 1
      · rw [htop, hdimFtop]
        simp only [Sd]
        omega
      · rw [hdimFmid j (Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0))
          (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hj htop))]
        have h2 := hMpW
        simp only [Wv] at h2
        exact h2
  have hlevKpos : ∀ k : Fin d, 0 < levK ℓ k := by
    intro k
    exact Nat.two_pow_pos (ℓ k)
  have hmeshpos : ∀ k : Fin d, 0 < mesh ℓ k := by
    intro k
    have := hlevKpos k
    simp only [mesh]
    positivity

  obtain ⟨blkRd, blkId, ed, ThetaF, hFd0x, hFdoutx, hFbody⟩ :=
    statopia_math_node_2360123223_7a379083 d hd ℓ c A hA hc i0c rfl
  obtain ⟨hbR, hbI, hRv, hIv, hFdepth, hFd0, hFdout, hFwidth, hFcoef, hFcoord, hFgeo, hFpre⟩ := hFbody
  let embF : (Fin d → ℝ) → Fin (2 ^ d + 3 * d - 2) → ℝ := fun x i =>
    match ed i with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr k) => x k
  let embIn : (Fin d → ℝ) → Fin (ThetaF.dim 0) → ℝ := fun x q =>
    match ed (Fin.cast hFd0x q) with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr k) => x k
  let coefIdxf : Etac → Fin 2 → Fin (2 ^ d + 3 * d - 2) := fun η σ => ed.symm (Sum.inl (η, σ))
  let geoIdxf : TIc → Fin 2 → Fin (2 ^ d + 3 * d - 2) := fun k γ =>
    ed.symm (Sum.inr (Sum.inl (k, γ)))
  let coordIdxf : Fin d → Fin (2 ^ d + 3 * d - 2) := fun k => ed.symm (Sum.inr (Sum.inr k))
  let Admb : (Fin (2 ^ d + 3 * d - 2) → ℝ) → Prop := fun u =>
    (∀ (η : Etac) (σ : Fin 2), 0 ≤ u (coefIdxf η σ)) ∧
      (∀ k : Fin d, 0 ≤ u (coordIdxf k) ∧ u (coordIdxf k) ≤ 1) ∧
        (∀ (k : TIc) (γ : Fin 2), u (geoIdxf k γ) = 0)
  let blkL : List SSNN := (List.finRange Nblkc).flatMap (fun (i : Fin Nblkc) =>
    (if h : ¬ ∀ k : TIc, (decc (i : ℕ) k : ℕ) < 2 then [blkRd i 0, blkRd i 1] else [])
      ++ (List.finRange Kpc).map (fun (b : Fin Kpc) => blkId i b))
  have hRvTest : ∀ (i : Fin Nblkc) (σ : Fin 2)
      (h0 : (blkRd i σ).dim 0 = 2 ^ d + 3 * d - 2)
      (hout : (blkRd i σ).dim ((blkRd i σ).depth + 1) = 2 ^ d + 3 * d - 2)
      (x : Fin d → ℝ) (u : Fin (2 ^ d + 3 * d - 2) → ℝ), x ∈ unitCube d →
      (∀ (η : Etac) (σ' : Fin 2), 0 ≤ u (ed.symm (Sum.inl (η, σ')))) →
      (∀ k : Fin d, u (ed.symm (Sum.inr (Sum.inr k))) = x k) →
      (∀ (k : TIc) (γ : Fin 2), u (ed.symm (Sum.inr (Sum.inl (k, γ)))) = 0) →
      ∀ k : Fin d,
        (blkRd i σ).eval (fun j => u (Fin.cast h0 j))
          (Fin.cast hout.symm (ed.symm (Sum.inr (Sum.inr k)))) = x k := by
    intro i σ h0 hout x u hx h1 h2 h3 k
    exact (hRv i σ h0 hout x u hx h1 h2 h3).2.1 k
  have hembF_coef : ∀ (x : Fin d → ℝ) (η : Etac) (σ : Fin 2), embF x (coefIdxf η σ) = 0 := by
    intro x η σ
    simp only [embF, coefIdxf, Equiv.apply_symm_apply]
  have hembF_coord : ∀ (x : Fin d → ℝ) (k : Fin d), embF x (coordIdxf k) = x k := by
    intro x k
    simp only [embF, coordIdxf, Equiv.apply_symm_apply]
  have hembF_geo : ∀ (x : Fin d → ℝ) (k : TIc) (γ : Fin 2), embF x (geoIdxf k γ) = 0 := by
    intro x k γ
    simp only [embF, geoIdxf, Equiv.apply_symm_apply]
  have hAdmEmbF : ∀ (x : Fin d → ℝ), x ∈ unitCube d → Admb (embF x) := by
    intro x hx
    show (∀ (η : Etac) (σ : Fin 2), 0 ≤ embF x (coefIdxf η σ)) ∧
      (∀ k : Fin d, 0 ≤ embF x (coordIdxf k) ∧ embF x (coordIdxf k) ≤ 1) ∧
      (∀ (k : TIc) (γ : Fin 2), embF x (geoIdxf k γ) = 0)
    refine ⟨?_, ?_, ?_⟩
    · intro η σ
      rw [hembF_coef x η σ]
    · intro k
      rw [hembF_coord x k]
      exact hx k
    · intro k γ
      rw [hembF_geo x k γ]
  let selM : Matrix (Fin (ThetaF.dim 1)) (Fin d) ℝ := fun i k =>
    ∑ q : Fin (ThetaF.dim 0), ThetaF.weight 0 i q *
      (if ed (Fin.cast hFd0 q) = Sum.inr (Sum.inr k) then 1 else 0)
  let dimG : ℕ → ℕ := fun j => Nat.rec d (fun k _ => ThetaF.dim (k + 1)) j
  let wG : (j : ℕ) → Matrix (Fin (dimG (j + 1))) (Fin (dimG j)) ℝ := fun j =>
    Nat.casesOn (motive := fun j => Matrix (Fin (dimG (j + 1))) (Fin (dimG j)) ℝ) j
      (fun (i : Fin (ThetaF.dim 1)) (k : Fin d) => selM i k)
      (fun k => ThetaF.weight (k + 1))
  let Θ' : SSNN := ⟨ThetaF.depth, dimG, wG, fun j => ThetaF.bias j⟩
  have hdimG0 : dimG 0 = d := rfl
  have hdimGs : ∀ k : ℕ, dimG (k + 1) = ThetaF.dim (k + 1) := fun k => rfl
  have hΘ'dim0 : Θ'.dim 0 = d := hdimG0
  have hΘ'depth : Θ'.depth = ThetaF.depth := rfl
  have hΘ'out : Θ'.dim (Θ'.depth + 1) = 2 ^ d + 3 * d - 2 := by
    show dimG (ThetaF.depth + 1) = 2 ^ d + 3 * d - 2
    exact hFdout
  have hΘ'width : ∀ j : ℕ, j ≤ Θ'.depth + 1 → Θ'.dim j ≤ 2 ^ d + 4 * d - 1 := by
    intro j hj
    have hp : (0 : ℕ) < 2 ^ d := Nat.two_pow_pos d
    rcases j with _ | k
    · rw [show Θ'.dim 0 = d from hdimG0]
      omega
    · rw [show Θ'.dim (k + 1) = ThetaF.dim (k + 1) from hdimGs k]
      have h1 := hFwidth (k + 1) (by rw [hΘ'depth] at hj; exact hj)
      have h2 : Sd + d + 1 = 2 ^ d + 4 * d - 1 := by
        simp only [Sd]
        omega
      omega
  have hswapFin : ∀ (n m : ℕ) (F : Fin n → Fin m → ℝ),
      (∑ a, ∑ b, F a b) = ∑ b, ∑ a, F a b := by
    intro n
    induction n with
    | zero => intro m F; simp
    | succ k ih =>
      intro m F
      rw [Fin.sum_univ_succ]
      rw [ih m (fun a b => F a.succ b)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Fin.sum_univ_succ]
  have hsum_inr : ∀ (k a : Fin d),
      ((Sum.inr (Sum.inr k) : (Etac × Fin 2) ⊕ ((TIc × Fin 2) ⊕ Fin d)) = Sum.inr (Sum.inr a))
        ↔ a = k := by
    intro k a
    constructor
    · intro hh
      have h2 : (k : ℕ) + 1 = (a : ℕ) + 1 := congrArg (fun z => match z with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inr t) => (t : ℕ) + 1) hh
      have h3 : (a : ℕ) = (k : ℕ) := by omega
      exact Fin.ext h3
    · intro h
      rw [h]
  have hzero_l : ∀ (η : Etac) (σ : Fin 2) (a : Fin d),
      (if (Sum.inl (η, σ) : (Etac × Fin 2) ⊕ ((TIc × Fin 2) ⊕ Fin d)) = Sum.inr (Sum.inr a)
        then (1 : ℝ) else 0) = 0 := by
    intro η σ a
    rw [if_neg]
    intro hh
    have h2 : (0 : ℕ) = (a : ℕ) + 1 := congrArg (fun z => match z with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr t) => (t : ℕ) + 1) hh
    omega
  have hzero_m : ∀ (k : TIc) (γ : Fin 2) (a : Fin d),
      (if (Sum.inr (Sum.inl (k, γ)) : (Etac × Fin 2) ⊕ ((TIc × Fin 2) ⊕ Fin d)) = Sum.inr (Sum.inr a)
        then (1 : ℝ) else 0) = 0 := by
    intro k γ a
    rw [if_neg]
    intro hh
    have h2 : (0 : ℕ) = (a : ℕ) + 1 := congrArg (fun z => match z with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr t) => (t : ℕ) + 1) hh
    omega
  have hSel : ∀ (q : Fin (ThetaF.dim 0)) (x : Fin d → ℝ),
      (∑ a : Fin d, (if ed (Fin.cast hFd0 q) = Sum.inr (Sum.inr a) then (1 : ℝ) else 0) * x a)
        = embF x (Fin.cast hFd0 q) := by
    intro q x
    rcases hc : ed (Fin.cast hFd0 q) with p | p
    · rcases p with ⟨η, σ⟩
      rw [Finset.sum_congr rfl (fun a _ => by rw [hzero_l η σ a, zero_mul])]
      simp only [embF, hc]
      simp
    · rcases p with p | k
      · rcases p with ⟨k, γ⟩
        rw [Finset.sum_congr rfl (fun a _ => by rw [hzero_m k γ a, zero_mul])]
        simp only [embF, hc]
        simp
      · have hz : ∀ a : Fin d,
            (if (Sum.inr (Sum.inr k) : (Etac × Fin 2) ⊕ ((TIc × Fin 2) ⊕ Fin d))
                = Sum.inr (Sum.inr a) then (1 : ℝ) else 0) * x a = (if a = k then x a else 0) := by
          intro a
          by_cases ha : a = k
          · rw [if_pos ((hsum_inr k a).mpr ha), if_pos ha, one_mul]
          · rw [if_neg (fun hh => ha ((hsum_inr k a).mp hh)), if_neg ha, zero_mul]
        rw [Finset.sum_congr rfl (fun a _ => hz a), Finset.sum_ite_eq']
        simp only [embF, hc]
        simp
  have hBase : ∀ (i : Fin (ThetaF.dim 1)) (x : Fin d → ℝ),
      (∑ q : Fin d, selM i q * x q)
        = ∑ q : Fin (ThetaF.dim 0), ThetaF.weight 0 i q * embF x (Fin.cast hFd0 q) := by
    intro i x
    have hstep : ∀ q : Fin d, selM i q * x q
        = ∑ q' : Fin (ThetaF.dim 0),
            (ThetaF.weight 0 i q' *
              (if ed (Fin.cast hFd0 q') = Sum.inr (Sum.inr q) then (1 : ℝ) else 0)) * x q := by
      intro q
      show (∑ q' : Fin (ThetaF.dim 0), ThetaF.weight 0 i q' *
          (if ed (Fin.cast hFd0 q') = Sum.inr (Sum.inr q) then (1 : ℝ) else 0)) * x q
        = ∑ q' : Fin (ThetaF.dim 0), (ThetaF.weight 0 i q' *
            (if ed (Fin.cast hFd0 q') = Sum.inr (Sum.inr q) then (1 : ℝ) else 0)) * x q
      exact Finset.sum_mul _ _ _
    rw [Finset.sum_congr rfl (fun q _ => hstep q)]
    rw [hswapFin d (ThetaF.dim 0) (fun a b => (ThetaF.weight 0 i b *
      (if ed (Fin.cast hFd0 b) = Sum.inr (Sum.inr a) then (1 : ℝ) else 0)) * x a)]
    refine Finset.sum_congr rfl (fun q' _ => ?_)
    rw [show (∑ a : Fin d, (ThetaF.weight 0 i q' *
          (if ed (Fin.cast hFd0 q') = Sum.inr (Sum.inr a) then (1 : ℝ) else 0)) * x a)
        = ∑ a : Fin d, ThetaF.weight 0 i q' *
            ((if ed (Fin.cast hFd0 q') = Sum.inr (Sum.inr a) then (1 : ℝ) else 0) * x a) from
      Finset.sum_congr rfl (fun a _ => by ring)]
    rw [← Finset.mul_sum, hSel q' x]
  have hSplice : ∀ (x : Fin d → ℝ) (m : ℕ) (i : Fin (ThetaF.dim (m + 1))),
      Θ'.evalAux (m + 1) (fun k : Fin (dimG 0) => x (Fin.cast hdimG0 k)) i
        = ThetaF.evalAux (m + 1) (embIn x) i := by
    intro x m
    induction m with
    | zero =>
      intro i
      have hSumEq : (∑ q : Fin d, wG 0 i q * x q)
          = ∑ q : Fin (ThetaF.dim 0), ThetaF.weight 0 i q * embIn x q := by
        show (∑ q : Fin d, selM i q * x q)
          = ∑ q : Fin (ThetaF.dim 0), ThetaF.weight 0 i q * embF x (Fin.cast hFd0 q)
        exact hBase i x
      show (if (0 : ℕ) < Θ'.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          ((∑ q : Fin d, wG 0 i q * x q) + Θ'.bias 0 i)
        = (if (0 : ℕ) < ThetaF.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          ((∑ q : Fin (ThetaF.dim 0), ThetaF.weight 0 i q * embIn x q) + ThetaF.bias 0 i)
      rw [hΘ'depth, show Θ'.bias 0 i = ThetaF.bias 0 i from rfl, hSumEq]
    | succ n ih =>
      intro i
      have hSum : (∑ q : Fin (ThetaF.dim (n + 1)), ThetaF.weight (n + 1) i q *
            Θ'.evalAux (n + 1) (fun k : Fin (dimG 0) => x (Fin.cast hdimG0 k)) q)
          = ∑ q : Fin (ThetaF.dim (n + 1)),
              ThetaF.weight (n + 1) i q * ThetaF.evalAux (n + 1) (embIn x) q :=
        Finset.sum_congr rfl (fun q _ => by rw [ih q])
      show (if ((n + 1) : ℕ) < Θ'.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          ((∑ q : Fin (ThetaF.dim (n + 1)), ThetaF.weight (n + 1) i q *
              Θ'.evalAux (n + 1) (fun k : Fin (dimG 0) => x (Fin.cast hdimG0 k)) q)
            + Θ'.bias (n + 1) i)
        = (if ((n + 1) : ℕ) < ThetaF.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          ((∑ q : Fin (ThetaF.dim (n + 1)),
              ThetaF.weight (n + 1) i q * ThetaF.evalAux (n + 1) (embIn x) q)
            + ThetaF.bias (n + 1) i)
      rw [hΘ'depth, show Θ'.bias (n + 1) i = ThetaF.bias (n + 1) i from rfl, hSum]
  have hEvalΘ' : ∀ (x : Fin d → ℝ) (i : Fin (ThetaF.dim (ThetaF.depth + 1))),
      Θ'.eval (fun k : Fin (Θ'.dim 0) => x (Fin.cast hΘ'dim0 k)) i
        = ThetaF.eval (embIn x) i := by
    intro x i
    exact hSplice x ThetaF.depth i
  have hEvalT : ∀ (x : Fin d → ℝ) (j : Fin Sd),
      Θ'.eval (fun k : Fin (Θ'.dim 0) => x (Fin.cast hΘ'dim0 k)) (Fin.cast hΘ'out.symm j)
        = ThetaF.eval (embIn x) (Fin.cast hFdout.symm j) := by
    intro x j
    exact (hEvalΘ' x (Fin.cast hΘ'out.symm j)).trans rfl
  let resetD : Stc → TBc → Stc := fun P ab x eta =>
    if h : ∀ k : TIc, eta k = chic ab k then min (P x eta) (Rfunc ab x) else P x eta
  let insPD : Stc → TBc → Fin Kpc → Stc := fun P ab b x eta =>
    if h : ∀ k : TIc, eta k = chic ab k then
      (if 0 ≤ csc ab b then max (P x eta) (qfunc ab b x - mfunc ab b x) else P x eta)
    else P x eta
  let insND : Stc → TBc → Fin Kpc → Stc := fun N ab b x eta =>
    if h : ∀ k : TIc, eta k = chic ab k then
      (if csc ab b < 0 then max (N x eta) (qfunc ab b x - mfunc ab b x) else N x eta)
    else N x eta
  let oneStepD : Stc × Stc → (ℕ × Option (Fin Kpc)) → Stc × Stc := fun st p =>
    match p.2 with
    | none => (resetD st.1 (decc p.1), resetD st.2 (decc p.1))
    | some b => (insPD st.1 (decc p.1) b, insND st.2 (decc p.1) b)
  have hresetD : ∀ (P : Stc) (ab : TBc) (x : Fin d → ℝ) (eta : Etac),
      resetD P ab x eta = resetc P ab x eta := by
    intro P ab x eta
    by_cases h : eta = chic ab
    · have h2 : ∀ k : TIc, eta k = chic ab k := fun k => by rw [h]
      simp only [resetD, resetc, dif_pos h2, if_pos h]
    · have h2 : ¬ ∀ k : TIc, eta k = chic ab k := fun hh => h (funext hh)
      simp only [resetD, resetc, dif_neg h2, if_neg h]
  have hinsPD : ∀ (P : Stc) (ab : TBc) (b : Fin Kpc) (x : Fin d → ℝ) (eta : Etac),
      insPD P ab b x eta = insPc P ab b x eta := by
    intro P ab b x eta
    by_cases h : eta = chic ab
    · have h2 : ∀ k : TIc, eta k = chic ab k := fun k => by rw [h]
      simp only [insPD, insPc, dif_pos h2, if_pos h]
    · have h2 : ¬ ∀ k : TIc, eta k = chic ab k := fun hh => h (funext hh)
      simp only [insPD, insPc, dif_neg h2, if_neg h]
  have hinsND : ∀ (N : Stc) (ab : TBc) (b : Fin Kpc) (x : Fin d → ℝ) (eta : Etac),
      insND N ab b x eta = insNc N ab b x eta := by
    intro N ab b x eta
    by_cases h : eta = chic ab
    · have h2 : ∀ k : TIc, eta k = chic ab k := fun k => by rw [h]
      simp only [insND, insNc, dif_pos h2, if_pos h]
    · have h2 : ¬ ∀ k : TIc, eta k = chic ab k := fun hh => h (funext hh)
      simp only [insND, insNc, dif_neg h2, if_neg h]
  have honeStepD : oneStepD = oneStepc := by
    funext st p
    rcases p with ⟨i, b | b⟩
    · simp only [oneStepD, oneStepc]
      refine Prod.ext ?_ ?_
      · exact funext fun x => funext fun eta => hresetD st.1 (decc i) x eta
      · exact funext fun x => funext fun eta => hresetD st.2 (decc i) x eta
    · simp only [oneStepD, oneStepc]
      refine Prod.ext ?_ ?_
      · exact funext fun x => funext fun eta => hinsPD st.1 (decc i) b x eta
      · exact funext fun x => funext fun eta => hinsND st.2 (decc i) b x eta
  have hfoldD : ∀ (l : List (ℕ × Option (Fin Kpc))) (st : Stc × Stc),
      l.foldl oneStepD st = l.foldl oneStepc st := by
    intro l
    induction l with
    | nil => intro st; rfl
    | cons a l ih =>
      intro st
      show l.foldl oneStepD (oneStepD st a) = l.foldl oneStepc (oneStepc st a)
      have hX : oneStepD st a = oneStepc st a := by rw [honeStepD]
      rw [hX]
      exact ih _
  have hPtermEq : ∀ (x : Fin d → ℝ) (η : Etac),
      ((opsc.foldl oneStepD initc).1) x η = ((opsc.foldl oneStepc initc).1) x η := by
    intro x η
    exact congrFun (congrFun
      (congrArg (fun s : Stc × Stc => s.1) (hfoldD opsc initc)) x) η
  have hNtermEq : ∀ (x : Fin d → ℝ) (η : Etac),
      ((opsc.foldl oneStepD initc).2) x η = ((opsc.foldl oneStepc initc).2) x η := by
    intro x η
    exact congrFun (congrFun
      (congrArg (fun s : Stc × Stc => s.2) (hfoldD opsc initc)) x) η
  have hEvalD : ∀ (x : Fin d → ℝ) (j : Fin Sd),
      Θ'.eval (fun k : Fin (Θ'.dim 0) => x (Fin.cast hΘ'dim0 k)) (Fin.cast hΘ'out.symm j)
        = ThetaF.eval (embIn x) (Fin.cast hFdoutx.symm j) := by
    intro x j
    exact (hEvalΘ' x (Fin.cast hΘ'out.symm j)).trans rfl
  have hProbeF : ∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ (η : Etac) (σ : Fin 2),
      ThetaF.eval (embIn x) (Fin.cast hFdoutx.symm (ed.symm (Sum.inl (η, σ))))
        = (fun u i => ThetaF.eval (fun j => u (Fin.cast hFd0x j)) (Fin.cast hFdoutx.symm i))
            ((fun x i => match ed i with
              | Sum.inl val => 0
              | Sum.inr (Sum.inl val) => 0
              | Sum.inr (Sum.inr k) => x k) x)
            ((fun eta sigma => ed.symm (Sum.inl (eta, sigma))) η σ) := by
    intro x hx η σ
    rfl
  have hProbeC : ∀ (x : Fin d → ℝ) (k : Fin d),
      ThetaF.eval (embIn x) (Fin.cast hFdoutx.symm (ed.symm (Sum.inr (Sum.inr k))))
        = (fun u i => ThetaF.eval (fun j => u (Fin.cast hFd0x j)) (Fin.cast hFdoutx.symm i))
            ((fun x i => match ed i with
              | Sum.inl val => 0
              | Sum.inr (Sum.inl val) => 0
              | Sum.inr (Sum.inr k) => x k) x)
            ((fun k => ed.symm (Sum.inr (Sum.inr k))) k) := by
    intro x k
    rfl
  have hProbeCrev : ∀ (x : Fin d → ℝ) (k : Fin d),
      (fun u i => ThetaF.eval (fun j => u (Fin.cast hFd0x j)) (Fin.cast hFdoutx.symm i))
          ((fun x i => match ed i with
            | Sum.inl val => 0
            | Sum.inr (Sum.inl val) => 0
            | Sum.inr (Sum.inr k) => x k) x)
          ((fun k => ed.symm (Sum.inr (Sum.inr k))) k)
        = ThetaF.eval (embIn x) (Fin.cast hFdoutx.symm (ed.symm (Sum.inr (Sum.inr k)))) := by
    intro x k
    rfl
  have hpt : ∀ (x : Fin d → ℝ) (q : Fin (ThetaF.dim 0)),
      embIn x q = (fun x i => match ed i with
        | Sum.inl val => 0
        | Sum.inr (Sum.inl val) => 0
        | Sum.inr (Sum.inr k) => x k) x (Fin.cast hFd0x q) := by
    intro x q
    rcases hh : ed (Fin.cast hFd0x q) with p | p
    · simp only [embIn, hh]
    · rcases p with p | j
      · simp only [embIn, hh]
      · simp only [embIn, hh]
  have hFcoordD : ∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ k : Fin d,
      ThetaF.eval (embIn x) (Fin.cast hFdoutx.symm (ed.symm (Sum.inr (Sum.inr k)))) = x k := by
    intro x hx k
    convert hFcoord x hx k using 3
    · first | intro q | rename_i q
      rcases hh : ed (Fin.cast hFd0x q) with p | p
      · simp only [embIn, hh]
      · rcases p with p | j
        · simp only [embIn, hh]
        · simp only [embIn, hh]
  have hFcoefD : ∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ (η : Etac) (σ : Fin 2),
      ThetaF.eval (embIn x) (Fin.cast hFdoutx.symm (ed.symm (Sum.inl (η, σ))))
        = (if (σ : ℕ) = 0 then ((opsc.foldl oneStepD initc).1) x η
            else ((opsc.foldl oneStepD initc).2) x η) := by
    intro x hx η σ
    convert hFcoef x hx η σ using 3
    · first | intro q | rename_i q
      rcases hh : ed (Fin.cast hFd0x q) with p | p
      · simp only [embIn, hh]
      · rcases p with p | j
        · simp only [embIn, hh]
        · simp only [embIn, hh]








  refine ⟨Θ', ?_, hΘ'dim0, hΘ'out, hΘ'width, ed, ?_, ?_⟩
  · rw [hΘ'depth, hFdepth]
    exact statopia_math_node_1693199562_36753cf3 d hd ℓ i0c rfl Kpc rfl blkRd blkId
  · intro x hx ξ σ
    refine (hEvalD x (ed.symm (Sum.inl (ξ, σ)))).trans ?_
    refine (hFcoefD x hx ξ σ).trans ?_
    by_cases hs : (σ : ℕ) = 0
    · rw [if_pos hs, if_pos hs]
      exact hPtermEq x ξ
    · rw [if_neg hs, if_neg hs]
      exact hNtermEq x ξ
  · intro x hx k
    exact (hEvalD x (ed.symm (Sum.inr (Sum.inr k)))).trans (hFcoordD x hx k)


  /- @proof-region region.target-node.session.ce6c7814bda5073b end -/

end
end Statlib.Imported

