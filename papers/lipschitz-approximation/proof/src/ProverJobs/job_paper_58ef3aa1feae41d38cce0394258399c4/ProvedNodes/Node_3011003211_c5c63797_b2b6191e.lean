import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_106899788_4abd7175_2b84aa79
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_223618666_151d41a5_b8f943a8
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3035123352_0e5b214c_fece38a5
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3041829729_77390682_6f28469e
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3138200936_2e5f59b2_e6f39a01
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3270605029_1e5f7fee_b540e645
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3979807693_850df9a5_7cc32f16
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_408083038_222cbc2d_da258cec
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4105825865_994503f7_73ea95b6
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
theorem statopia_math_node_3011003211_c5c63797 : ∀ (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f) (ℓ : Fin d → ℕ)
    (Y : Fin d → Fin 2 → (Fin d → ℝ) → ℝ)
    
    (hy1 : ∀ (k : Fin d), k ∈ coordTail d → ∀ (gamma : Fin 2) (x : Fin d → ℝ),
      x ∈ unitCube d → 0 ≤ Y k gamma x ∧ Y k gamma x ≤ Real.rpow (mesh ℓ k) (3 / 2) / 2)
    
    (hy2 : ∀ (k : Fin d), k ∈ coordTail d → ∀ (a : Fin (levK ℓ k)) (x : Fin d → ℝ),
      (a : ℝ) * mesh ℓ k < x k →
        x k < ((a : ℝ) + 1) * mesh ℓ k →
          Y k ⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ x =
              Real.rpow (mesh ℓ k) (1 / 2) * tent ℓ k a (x k) ∧
            Y k ⟨1 - (a : ℕ) % 2,
              (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ x = 0)
    
    (hy3 : ∀ (k : Fin d), k ∈ coordTail d → ∀ (gamma : Fin 2) (b : ℕ), b ≤ levK ℓ k →
      ∀ x : Fin d → ℝ, x k = (b : ℝ) * mesh ℓ k → Y k gamma x = 0)
    (hA : 0 < dStar f ℓ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let Eta := (k : TI) → Fin 2
    let B : Fin d → ℝ := fun k => Real.rpow (mesh ℓ k) (3 / 2) / 2
    let A : ℝ := dStar f ℓ
    let C0 : ℝ := (2 : ℝ) ^ d
    let Sd : ℕ := 2 ^ d + 3 * d - 2
    let Gnet : ℝ := Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C0 ^ 2 / 2)
    let Gscan : ℝ := Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C0) * Gnet
    ∃ (P N : (Fin d → ℝ) → Eta → ℝ) (Theta : SSNN)
      (hdepth : Theta.depth = Dscan d ℓ) (hin : Theta.dim 0 = d)
      (hout : Theta.dim (Theta.depth + 1) = Sd)
      (e : Fin Sd ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)),
      
      (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ 2 ^ d + 4 * d - 1) ∧
      
      splitNormProduct Theta ≤ Gnet ∧
      
      (∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ (xi : Eta) (sigma : Fin 2),
        Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm (e.symm (Sum.inl (xi, sigma)))) =
          (if (sigma : ℕ) = 0 then P x xi else N x xi)) ∧
      
      (∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ (k : TI) (gam : Fin 2),
        Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (k, gam))))) =
          Y k.1 gam x) ∧
      
      (∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ k : Fin d,
        Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
      
      (∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ xi : Eta,
        0 ≤ P x xi ∧ P x xi ≤ A ∧ 0 ≤ N x xi ∧ N x xi ≤ A) ∧
      
      (∀ k : TI, A / B k.1 ≤ 2 * C0) ∧
      
      (∃ (idx : Fin (2 ^ d) ≃ (Eta × Fin 2))
          (Nmat : Matrix (Fin (2 ^ d * d)) (Fin Sd) ℝ),
        (∀ (r : Fin (2 ^ d * d)) (c1 : Fin Sd),
          let p : Fin (2 ^ d) × Fin d := finProdFinEquiv.symm r
          let cop : Fin (2 ^ d) := p.1
          let slot : Fin d := p.2
          Nmat r c1 =
            (if h0 : (slot : ℕ) = 0 then
              (if c1 = e.symm (Sum.inl (idx cop)) then A⁻¹ else 0)
            else
              (if c1 = e.symm (Sum.inr (Sum.inl
                  (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
                    (idx cop).1
                      ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
                then (B slot)⁻¹ else 0))) ∧
        matOpNorm Nmat *
            matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
              A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) ≤
          Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C0) ∧
        splitNormProduct Theta * matOpNorm Nmat *
            matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
              A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) ≤ Gscan) ∧
      
      (∀ (x : Fin d → ℝ), x ∈ unitCube d →
        Delta f ℓ x =
          A * (∑ xi : Eta,
            ((P x xi / A) * (∏ k : TI, (Y k.1 (xi k) x / B k.1)) -
              (N x xi / A) * (∏ k : TI, (Y k.1 (xi k) x / B k.1))))) := by
  /- @proof-region region.target-node.session.067d24483327574c begin -/
  intro d hd s hs f hf ℓ Y hy1 hy2 hy3 hA
  dsimp only
  have hd0 : 0 < d := by omega
  have hbdd : BddAbove (Set.range fun a : ((k : Fin d) → Fin (levK ℓ k)) => |dCoeff f ℓ a|) := by
    refine ⟨∑ a : ((k : Fin d) → Fin (levK ℓ k)), |dCoeff f ℓ a|, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact Finset.single_le_sum (f := fun a => |dCoeff f ℓ a|) (fun i _ => abs_nonneg _) (Finset.mem_univ a)
  have hc : ∀ a : (k : Fin d) → Fin (levK ℓ k), |dCoeff f ℓ a| ≤ dStar f ℓ :=
    fun a => le_ciSup hbdd a
  let i0 : Fin d := ⟨0, hd0⟩
  let Kp : ℕ := levK ℓ i0
  let TI := {k : Fin d // k ≠ i0}
  let TB := (k : TI) → Fin (levK ℓ k.1)
  let Eta := (k : TI) → Fin 2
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
  let pre : TI → ℕ := fun k =>
    ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), levK ℓ k'.1
  let dec : ℕ → TB := fun i k =>
    ⟨(i / pre k) % levK ℓ k.1, Nat.mod_lt _ (by simp only [levK]; positivity)⟩
  let Nblk : ℕ := ∏ k : TI, levK ℓ k.1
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
  obtain ⟨Theta, hdepth, hin, hout, hwidth, rest⟩ :=
    statopia_math_node_106899788_4abd7175 d hd ℓ (dCoeff f ℓ) (dStar f ℓ) (le_of_lt hA) hc
  obtain ⟨e, hcoordP, hcoordG, hcoordX⟩ := rest.1
  have hsplit := rest.2
  obtain ⟨hcont, hstage, hterm, hprof, hprofR⟩ :=
    statopia_math_node_408083038_222cbc2d d hd ℓ (dCoeff f ℓ) (dStar f ℓ) (le_of_lt hA) hc
  have hmeshpos0 : ∀ k : Fin d, 0 < mesh ℓ k := fun k => by
    have hpos : (0 : ℝ) < (levK ℓ k : ℝ) := by
      have h := Nat.two_pow_pos (ℓ k)
      exact_mod_cast h
    simp only [mesh]
    exact inv_pos.mpr hpos
  have hKh : ∀ k : Fin d, (levK ℓ k : ℝ) * mesh ℓ k = 1 := fun k => by
    have hpos : (0 : ℝ) < (levK ℓ k : ℝ) := by
      have h := Nat.two_pow_pos (ℓ k)
      exact_mod_cast h
    simp only [mesh]
    exact mul_inv_cancel₀ (ne_of_gt hpos)
  have hcell : ∀ (k : Fin d) (y : ℝ), y ∈ Set.Icc (0 : ℝ) 1 →
      (∃ b : ℕ, b ≤ levK ℓ k ∧ y = (b : ℝ) * mesh ℓ k) ∨
        ∃ a : Fin (levK ℓ k), (a : ℝ) * mesh ℓ k < y ∧ y < ((a : ℝ) + 1) * mesh ℓ k := by
    intro k y hy
    obtain ⟨hy0, hy1⟩ := hy
    have hh : (0 : ℝ) < mesh ℓ k := hmeshpos0 k
    have hex : ∃ b : ℕ, y < ((b : ℝ) + 1) * mesh ℓ k := by
      refine ⟨levK ℓ k, ?_⟩
      have hk := hKh k
      nlinarith [hy1, hh, hk]
    set b0 : ℕ := Nat.find hex with hb0def
    have hspec : y < ((b0 : ℝ) + 1) * mesh ℓ k := by
      rw [hb0def]
      exact Nat.find_spec hex
    have hmin : ∀ m : ℕ, m < b0 → y ≥ ((m : ℝ) + 1) * mesh ℓ k := by
      intro m hm
      rw [hb0def] at hm
      exact not_lt.mp (Nat.find_min hex hm)
    have hble : (b0 : ℝ) * mesh ℓ k ≤ y := by
      rcases Nat.eq_zero_or_pos b0 with h | h
      · rw [h]
        simp only [Nat.cast_zero, zero_mul]
        linarith
      · have hprev := hmin (b0 - 1) (by omega)
        have hcast : ((b0 - 1 : ℕ) : ℝ) + 1 = (b0 : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ b0)]
          norm_num
        rw [← hcast]
        exact hprev
    have hbK : b0 ≤ levK ℓ k := by
      have h1 : (b0 : ℝ) * mesh ℓ k ≤ (levK ℓ k : ℝ) * mesh ℓ k := by
        rw [hKh k]
        linarith
      have h2 : (b0 : ℝ) ≤ (levK ℓ k : ℝ) := by nlinarith [h1, hh]
      exact_mod_cast h2
    rcases eq_or_ne y ((b0 : ℝ) * mesh ℓ k) with heq | hne
    · exact Or.inl ⟨b0, hbK, heq⟩
    · have hlt : b0 < levK ℓ k := by
        rcases lt_or_eq_of_le hbK with h | h
        · exact h
        · exfalso
          have hKm := hKh k
          rw [← h] at hKm
          rw [hKm] at hble
          have hyeq : y = 1 := le_antisymm hy1 hble
          exact hne (by rw [hyeq]; exact hKm.symm)
      exact Or.inr ⟨⟨b0, hlt⟩, lt_of_le_of_ne hble (Ne.symm hne), hspec⟩
  have htent0 : ∀ (k : Fin d) (b : Fin (levK ℓ k)) (z : ℝ),
      z ∉ Set.Ioo ((b : ℝ) * mesh ℓ k) (((b : ℝ) + 1) * mesh ℓ k) →
        tent ℓ k b z = 0 := by
    intro k b z hz
    obtain ⟨-, -, -, -, -, hnonneg, -, hposset, -, -, -⟩ :=
      statopia_math_node_4105825865_994503f7 d (by omega) ℓ k b
    refine le_antisymm ?_ (hnonneg z)
    by_contra hcon
    apply hz
    have hmem : z ∈ {w : ℝ | tent ℓ k b w > 0} := lt_of_not_ge hcon
    rw [hposset] at hmem
    simpa [nodeCoord] using hmem
  have htentz : ∀ (k : Fin d) (b b' : Fin (levK ℓ k)) (z : ℝ),
      tent ℓ k b' z > 0 → b ≠ b' → tent ℓ k b z = 0 := by
    intro k b b' z hb' hne
    obtain ⟨-, -, -, -, -, hnonneg, -, -, -, huniq, -⟩ :=
      statopia_math_node_4105825865_994503f7 d (by omega) ℓ k b
    refine le_antisymm ?_ (hnonneg z)
    by_contra hcon
    exact hne (huniq z b b' (lt_of_not_ge hcon) hb')
  have hYsum : ∀ (k : TI) (gam : Fin 2) (x : Fin d → ℝ), x ∈ unitCube d →
      Y k.1 gam x = Real.rpow (mesh ℓ k.1) (1 / 2) *
        (∑ b : Fin (levK ℓ k.1),
          if (b : ℕ) % 2 = (gam : ℕ) then tent ℓ k.1 b (x k.1) else 0) := by
    intro k gam x hx
    have hk : k.1 ∈ coordTail d := by
      simp only [coordTail, Finset.mem_filter, Finset.mem_univ, true_and]
      have hne : (k.1 : ℕ) ≠ 0 := by
        intro h0
        exact k.2 (Fin.ext h0)
      omega
    rcases hcell k.1 (x k.1) (hx k.1) with ⟨b, hbK, hbeq⟩ | ⟨a, ha1, ha2⟩
    · have hYz : Y k.1 gam x = 0 := hy3 k.1 hk gam b hbK x hbeq
      have hsum0 : (∑ b' : Fin (levK ℓ k.1),
          if (b' : ℕ) % 2 = (gam : ℕ) then tent ℓ k.1 b' (x k.1) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro b' _
        by_cases hc : (b' : ℕ) % 2 = (gam : ℕ)
        · simp only [hc, if_true]
          apply htent0 k.1 b' (x k.1)
          intro hmem
          rw [hbeq] at hmem
          obtain ⟨h1, h2⟩ := hmem
          have hb1 : (b' : ℝ) < (b : ℝ) := by nlinarith [h1, hmeshpos0 k.1]
          have hb2 : (b : ℝ) < (b' : ℝ) + 1 := by nlinarith [h2, hmeshpos0 k.1]
          have hb1' : b' < b := by exact_mod_cast hb1
          have hb2' : b < b' + 1 := by exact_mod_cast hb2
          omega
        · simp only [hc, if_false]
      rw [hYz, hsum0, mul_zero]
    · have hYp := (hy2 k.1 hk a x ha1 ha2).1
      have hYn := (hy2 k.1 hk a x ha1 ha2).2
      have hpos : tent ℓ k.1 a (x k.1) > 0 := by
        obtain ⟨-, -, -, -, -, -, -, hposset, -, -, -⟩ :=
          statopia_math_node_4105825865_994503f7 d (by omega) ℓ k.1 a
        have hmem : x k.1 ∈ {w : ℝ | tent ℓ k.1 a w > 0} := by
          rw [hposset]
          simpa [nodeCoord] using
            (show x k.1 ∈ Set.Ioo ((a : ℝ) * mesh ℓ k.1) (((a : ℝ) + 1) * mesh ℓ k.1)
              from ⟨ha1, ha2⟩)
        exact hmem
      have hsum_eq : (∑ b' : Fin (levK ℓ k.1),
          if (b' : ℕ) % 2 = (gam : ℕ) then tent ℓ k.1 b' (x k.1) else 0)
          = (if (a : ℕ) % 2 = (gam : ℕ) then tent ℓ k.1 a (x k.1) else 0) := by
        refine Finset.sum_eq_single a ?_ ?_
        · intro b' _ hba
          by_cases hc : (b' : ℕ) % 2 = (gam : ℕ)
          · simp only [hc, if_true]
            exact htentz k.1 b' a (x k.1) hpos hba
          · simp only [hc, if_false]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      rw [hsum_eq]
      by_cases hc : (a : ℕ) % 2 = (gam : ℕ)
      · simp only [hc, if_true]
        have hfin2 : gam =
            ⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ :=
          Fin.ext (by simp only; exact hc.symm)
        rw [hfin2]
        exact hYp
      · simp only [hc, if_false, mul_zero]
        have hfin3 : gam = ⟨1 - (a : ℕ) % 2,
            (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ := by
          apply Fin.ext
          simp only
          have h2 := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)
          have hg := gam.isLt
          omega
        rw [hfin3]
        exact hYn
  have hratio : ∀ k : TI, dStar f ℓ / ((mesh ℓ k.1) ^ (3 / 2 : ℝ) / 2) ≤ 2 * (2 : ℝ) ^ d := by
    intro k
    obtain ⟨-, hCb, -, hCstar, -⟩ :=
      statopia_math_node_3138200936_2e5f59b2 d hd s hs f hf ℓ
    have hmeshpos : ∀ r : Fin d, 0 < mesh ℓ r := fun r => by
      simp only [mesh, levK]; positivity
    have hmeshle : ∀ r : Fin d, mesh ℓ r ≤ 1 := fun r => by
      have hK1 : (1 : ℝ) ≤ (levK ℓ r : ℝ) := by
        have h := Nat.one_le_two_pow (n := ℓ r)
        exact_mod_cast h
      have h1 : mesh ℓ r = 1 / (levK ℓ r : ℝ) := by simp [mesh, one_div]
      rw [h1]
      calc (1 : ℝ) / (levK ℓ r : ℝ) ≤ 1 / 1 := one_div_le_one_div_of_le (by norm_num) hK1
        _ = 1 := by norm_num
    have hzeta : 0 < (1 / 2 : ℝ) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) := by
      have hdpos : (0 : ℝ) < (d : ℝ) := by
        have h : 0 < d := by omega
        exact_mod_cast h
      have hnum : 0 < (s - (d : ℝ) / 2 - 1) / (d : ℝ) :=
        div_pos (by linarith) hdpos
      have hmin : 0 < min (1 / 2 : ℝ) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) :=
        lt_min (by norm_num) hnum
      positivity
    have hzeta' : (0 : ℝ) < 1 / 2 + (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) := by
      linarith [hzeta]
    have hP0 : 0 ≤ ∏ r ∈ Finset.univ.erase k.1,
        (mesh ℓ r) ^ (1 / 2 + (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ))) :=
      Finset.prod_nonneg (fun r _ => le_of_lt (Real.rpow_pos_of_pos (hmeshpos r)
        (1 / 2 + (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)))))
    have hprod1 : (∏ r ∈ Finset.univ.erase k.1,
        (mesh ℓ r) ^ (1 / 2 + (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)))) ≤ 1 := by
      calc (∏ r ∈ Finset.univ.erase k.1,
            (mesh ℓ r) ^ (1 / 2 + (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ))))
          ≤ ∏ r ∈ Finset.univ.erase k.1, (1 : ℝ) :=
            Finset.prod_le_prod (fun r _ => le_of_lt (Real.rpow_pos_of_pos (hmeshpos r)
                (1 / 2 + (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)))))
              (fun r _ => Real.rpow_le_one (le_of_lt (hmeshpos r)) (hmeshle r) (le_of_lt hzeta'))
        _ = 1 := by simp
    have hHpos : 0 < (mesh ℓ k.1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (hmeshpos k.1) (3 / 2)
    have hpow : (mesh ℓ k.1) ^ (3 / 2 + (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)))
        = (mesh ℓ k.1) ^ (3 / 2 : ℝ) *
          (mesh ℓ k.1) ^ ((1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ))) := by
      rw [Real.rpow_add (hmeshpos k.1)]
    have hle1 : (mesh ℓ k.1) ^ ((1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ))) ≤ 1 :=
      Real.rpow_le_one (le_of_lt (hmeshpos k.1)) (hmeshle k.1) (le_of_lt hzeta)
    have hcell : ∀ a : (r : Fin d) → Fin (levK ℓ r),
        |dCoeff f ℓ a| ≤ (2 : ℝ) ^ d * (mesh ℓ k.1) ^ (3 / 2 : ℝ) := by
      intro a
      have hA0 : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
      have hh0 : (0 : ℝ) ≤ (mesh ℓ k.1) ^ (3 / 2 : ℝ) := le_of_lt hHpos
      have hinner : (2 : ℝ) ^ d *
            ((mesh ℓ k.1) ^ (3 / 2 : ℝ) *
              (mesh ℓ k.1) ^ ((1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)))) ≤
          (2 : ℝ) ^ d * ((mesh ℓ k.1) ^ (3 / 2 : ℝ) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 hh0) hA0
      have hb0 : (0 : ℝ) ≤ (2 : ℝ) ^ d * ((mesh ℓ k.1) ^ (3 / 2 : ℝ) * 1) :=
        mul_nonneg hA0 (mul_nonneg hh0 zero_le_one)
      calc |dCoeff f ℓ a| ≤ (2 : ℝ) ^ d * (mesh ℓ k.1) ^
              (3 / 2 + (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ))) *
              (∏ r ∈ Finset.univ.erase k.1,
                (mesh ℓ r) ^ (1 / 2 + (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)))) :=
            hCb a k.1
        _ = (2 : ℝ) ^ d * ((mesh ℓ k.1) ^ (3 / 2 : ℝ) * (mesh ℓ k.1) ^
              ((1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)))) *
              (∏ r ∈ Finset.univ.erase k.1,
                (mesh ℓ r) ^ (1 / 2 + (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)))) := by
            rw [hpow]
        _ ≤ (2 : ℝ) ^ d * ((mesh ℓ k.1) ^ (3 / 2 : ℝ) * 1) * 1 :=
            mul_le_mul hinner hprod1 hP0 hb0
        _ = (2 : ℝ) ^ d * (mesh ℓ k.1) ^ (3 / 2 : ℝ) := by ring
    haveI : Nonempty ((r : Fin d) → Fin (levK ℓ r)) :=
      ⟨fun r => ⟨0, by have h := Nat.two_pow_pos (ℓ r); simpa [levK] using h⟩⟩
    have hsup : dStar f ℓ ≤ (2 : ℝ) ^ d * (mesh ℓ k.1) ^ (3 / 2 : ℝ) := ciSup_le hcell
    have hdiv : dStar f ℓ / (mesh ℓ k.1) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ d := by
      rw [div_le_iff₀ hHpos]
      exact hsup
    calc dStar f ℓ / ((mesh ℓ k.1) ^ (3 / 2 : ℝ) / 2)
        = 2 * (dStar f ℓ / (mesh ℓ k.1) ^ (3 / 2 : ℝ)) := by
          rw [div_div_eq_mul_div]; ring
      _ ≤ 2 * (2 : ℝ) ^ d := by linarith
  have hGnet : Theta.splitNormProduct ≤
      Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2 / 2) :=
    le_trans hsplit (statopia_math_node_3979807693_850df9a5 d hd s hs f hf ℓ)
  refine ⟨fun x xi => Pterm x xi, fun x xi => Nterm x xi, Theta, hdepth, hin, hout, e,
    hwidth, ?_, hcoordP, ?_, hcoordX, ?_, ?_, ?_, ?_⟩
  · exact hGnet
  · intro x hx k gam
    rw [hcoordG x hx k gam, hYsum k gam x hx]
  · exact fun x hx xi => hterm xi x hx
  · exact hratio
  · have hcard : Fintype.card (Eta × Fin 2) = 2 ^ d := by
      have e1 : (Eta × Fin 2) ≃ (Fin d → Fin 2) :=
        { toFun := fun p k => if h : k = i0 then p.2 else p.1 ⟨k, h⟩
          invFun := fun g => (fun k => g k.1, g i0)
          left_inv := by
            intro p
            refine Prod.ext ?_ ?_
            · funext k
              exact dif_neg k.2
            · simp
          right_inv := by
            intro g
            funext k
            by_cases h : k = i0
            · simp [h]
            · simp [h] }
      calc Fintype.card (Eta × Fin 2) = Fintype.card (Fin d → Fin 2) := Fintype.card_congr e1
        _ = 2 ^ d := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    let idx : Fin (2 ^ d) ≃ (Eta × Fin 2) :=
      (finCongr hcard).symm.trans (Fintype.equivFin (Eta × Fin 2)).symm
    let Nmat : Matrix (Fin (2 ^ d * d)) (Fin (2 ^ d + 3 * d - 2)) ℝ := fun r c1 =>
      (let p : Fin (2 ^ d) × Fin d := finProdFinEquiv.symm r
       let cop : Fin (2 ^ d) := p.1
       let slot : Fin d := p.2
       if h0 : (slot : ℕ) = 0 then
         (if c1 = e.symm (Sum.inl (idx cop)) then (dStar f ℓ)⁻¹ else 0)
       else
         (if c1 = e.symm (Sum.inr (Sum.inl
             (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
               (idx cop).1 ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
           then (Real.rpow (mesh ℓ slot) (3 / 2) / 2)⁻¹ else 0))
    have hentry : ∀ (r : Fin (2 ^ d * d)) (c1 : Fin (2 ^ d + 3 * d - 2)),
        Nmat r c1 =
          (let p : Fin (2 ^ d) × Fin d := finProdFinEquiv.symm r
           let cop : Fin (2 ^ d) := p.1
           let slot : Fin d := p.2
           if h0 : (slot : ℕ) = 0 then
             (if c1 = e.symm (Sum.inl (idx cop)) then (dStar f ℓ)⁻¹ else 0)
           else
             (if c1 = e.symm (Sum.inr (Sum.inl
                 (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
                   (idx cop).1 ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
               then (Real.rpow (mesh ℓ slot) (3 / 2) / 2)⁻¹ else 0)) := by
      intro r c1
      rfl
    let Rmat : Matrix (Fin 1) (Fin (2 ^ d)) ℝ :=
      fun _ cop => dStar f ℓ * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)
    have hNmat : matOpNorm Nmat ≤
        max (dStar f ℓ)⁻¹ (Real.rpow 2 (((d : ℝ) - 1) / 2) *
          (⨆ k : {k : Fin d // k ∈ coordTail d},
            ((Real.rpow (mesh ℓ k.1) (3 / 2) / 2))⁻¹)) :=
      statopia_math_node_3270605029_1e5f7fee d hd (dStar f ℓ) hA
        (fun k => Real.rpow (mesh ℓ k) (3 / 2) / 2)
        (fun k => div_pos (Real.rpow_pos_of_pos (hmeshpos0 k) (3 / 2)) two_pos)
        e idx Nmat (by
          intro r c1
          exact hentry r c1)
    have hRmat : matOpNorm Rmat = dStar f ℓ * Real.rpow 2 ((d : ℝ) / 2) :=
      statopia_math_node_3035123352_0e5b214c d hd (dStar f ℓ) (le_of_lt hA) Rmat
        (fun j => by
          simp only [Rmat]
          by_cases h : ((idx j).2 : ℕ) = 0
          · exact Or.inl (by rw [if_pos h, mul_one])
          · exact Or.inr (by rw [if_neg h]; ring))
    have hAn : (⨆ k : {k : Fin d // k ∈ coordTail d},
        ((Real.rpow (mesh ℓ k.1) (3 / 2) / 2))⁻¹) ≤ 2 * (2 : ℝ) ^ d * (dStar f ℓ)⁻¹ := by
      haveI : Nonempty {k : Fin d // k ∈ coordTail d} :=
        ⟨⟨⟨1, by omega⟩, by simp [coordTail]⟩⟩
      apply ciSup_le
      intro k
      have hkne : k.1 ≠ i0 := by
        intro h
        have hpos : 0 < (k.1 : ℕ) := (Finset.mem_filter.mp k.2).2
        rw [h] at hpos
        have hzero : (i0 : ℕ) = 0 := rfl
        rw [hzero] at hpos
        omega
      have hfin : ((Real.rpow (mesh ℓ k.1) (3 / 2) / 2))⁻¹ * dStar f ℓ ≤ 2 * (2 : ℝ) ^ d := by
        conv_lhs => rw [mul_comm]
        exact hratio ⟨k.1, hkne⟩
      calc ((Real.rpow (mesh ℓ k.1) (3 / 2) / 2))⁻¹
          = ((Real.rpow (mesh ℓ k.1) (3 / 2) / 2))⁻¹ * dStar f ℓ * (dStar f ℓ)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hA), mul_one]
        _ ≤ (2 * (2 : ℝ) ^ d) * (dStar f ℓ)⁻¹ :=
              mul_le_mul_of_nonneg_right hfin (le_of_lt (inv_pos.mpr hA))
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
      have h2 := Nat.one_le_two_pow (n := d)
      have h3 : (1 : ℝ) ≤ ((2 : ℕ) ^ d : ℝ) := by exact_mod_cast h2
      simpa using h3
    have hC1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ d := by nlinarith
    have hC2 : (2 : ℝ) ≤ 2 * (2 : ℝ) ^ d := by nlinarith
    have hRpos : (0 : ℝ) < Real.rpow 2 (((d : ℝ) - 1) / 2) :=
      Real.rpow_pos_of_pos (by norm_num) (((d : ℝ) - 1) / 2)
    have hQpos : (0 : ℝ) < Real.rpow 2 ((d : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by norm_num) ((d : ℝ) / 2)
    have hQle : Real.rpow 2 ((d : ℝ) / 2) ≤
        Real.rpow 2 ((d : ℝ) - 1 / 2) * (2 * (2 : ℝ) ^ d) := by
      have hmono : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) - 1 / 2 + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
      have hsplit : (2 : ℝ) ^ ((d : ℝ) - 1 / 2 + 1) = (2 : ℝ) ^ ((d : ℝ) - 1 / 2) * 2 := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      rw [hsplit] at hmono
      have hRpos2 : (0 : ℝ) < Real.rpow 2 ((d : ℝ) - 1 / 2) :=
        Real.rpow_pos_of_pos (by norm_num) ((d : ℝ) - 1 / 2)
      exact le_trans hmono (mul_le_mul_of_nonneg_left hC2 (le_of_lt hRpos2))
    have hPQ : Real.rpow 2 (((d : ℝ) - 1) / 2) * Real.rpow 2 ((d : ℝ) / 2)
        = Real.rpow 2 ((d : ℝ) - 1 / 2) := by
      have h := Real.rpow_add (show (0 : ℝ) < 2 by norm_num)
        (((d : ℝ) - 1) / 2) ((d : ℝ) / 2)
      have h2 : ((d : ℝ) - 1) / 2 + (d : ℝ) / 2 = (d : ℝ) - 1 / 2 := by ring
      rw [h2] at h
      exact h.symm
    have hN0 : (0 : ℝ) ≤ matOpNorm Nmat := by
      simp only [matOpNorm]
      exact norm_nonneg _
    have hR0 : (0 : ℝ) ≤ matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
        dStar f ℓ * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) := by
      simp only [matOpNorm]
      exact norm_nonneg _
    have hprod : matOpNorm Nmat * matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
        dStar f ℓ * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) ≤
        Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) := by
      have hRmat' : matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
          dStar f ℓ * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) =
          dStar f ℓ * Real.rpow 2 ((d : ℝ) / 2) := hRmat
      rw [hRmat']
      have hAQ : (0 : ℝ) ≤ dStar f ℓ * Real.rpow 2 ((d : ℝ) / 2) :=
        mul_nonneg (le_of_lt hA) (le_of_lt hQpos)
      have hmaxC : max 1 (2 * (2 : ℝ) ^ d) = 2 * (2 : ℝ) ^ d := max_eq_right hC1
      have hb1 : (dStar f ℓ)⁻¹ * (dStar f ℓ * Real.rpow 2 ((d : ℝ) / 2)) ≤
          Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) := by
        have heq : (dStar f ℓ)⁻¹ * (dStar f ℓ * Real.rpow 2 ((d : ℝ) / 2)) =
            Real.rpow 2 ((d : ℝ) / 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hA), one_mul]
        rw [heq, hmaxC]
        exact hQle
      have hb2 : (Real.rpow 2 (((d : ℝ) - 1) / 2) *
            (⨆ k : {k : Fin d // k ∈ coordTail d},
              ((Real.rpow (mesh ℓ k.1) (3 / 2) / 2))⁻¹)) *
            (dStar f ℓ * Real.rpow 2 ((d : ℝ) / 2)) ≤
          Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) := by
        rw [hmaxC]
        have hstep : (Real.rpow 2 (((d : ℝ) - 1) / 2) *
              (⨆ k : {k : Fin d // k ∈ coordTail d},
                ((Real.rpow (mesh ℓ k.1) (3 / 2) / 2))⁻¹)) *
              (dStar f ℓ * Real.rpow 2 ((d : ℝ) / 2))
            ≤ (Real.rpow 2 (((d : ℝ) - 1) / 2) * (2 * (2 : ℝ) ^ d * (dStar f ℓ)⁻¹)) *
                (dStar f ℓ * Real.rpow 2 ((d : ℝ) / 2)) := by
          apply mul_le_mul_of_nonneg_right _ hAQ
          exact mul_le_mul_of_nonneg_left hAn (le_of_lt hRpos)
        refine le_trans hstep ?_
        have hAlg : (Real.rpow 2 (((d : ℝ) - 1) / 2) * (2 * (2 : ℝ) ^ d * (dStar f ℓ)⁻¹)) *
              (dStar f ℓ * Real.rpow 2 ((d : ℝ) / 2))
            = Real.rpow 2 (((d : ℝ) - 1) / 2) * Real.rpow 2 ((d : ℝ) / 2) * (2 * (2 : ℝ) ^ d) := by
          calc (Real.rpow 2 (((d : ℝ) - 1) / 2) * (2 * (2 : ℝ) ^ d * (dStar f ℓ)⁻¹)) *
                (dStar f ℓ * Real.rpow 2 ((d : ℝ) / 2))
              = (Real.rpow 2 (((d : ℝ) - 1) / 2) * (2 * (2 : ℝ) ^ d)) *
                  ((dStar f ℓ)⁻¹ * (dStar f ℓ * Real.rpow 2 ((d : ℝ) / 2))) := by ring
            _ = (Real.rpow 2 (((d : ℝ) - 1) / 2) * (2 * (2 : ℝ) ^ d)) * Real.rpow 2 ((d : ℝ) / 2) := by
                rw [show (dStar f ℓ)⁻¹ * (dStar f ℓ * Real.rpow 2 ((d : ℝ) / 2))
                      = Real.rpow 2 ((d : ℝ) / 2) from by
                  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hA), one_mul]]
            _ = Real.rpow 2 (((d : ℝ) - 1) / 2) * Real.rpow 2 ((d : ℝ) / 2) * (2 * (2 : ℝ) ^ d) := by ring
        rw [hAlg]
        exact le_of_eq (by rw [hPQ])
      have hmaxstep : max (dStar f ℓ)⁻¹ (Real.rpow 2 (((d : ℝ) - 1) / 2) *
            (⨆ k : {k : Fin d // k ∈ coordTail d},
              ((Real.rpow (mesh ℓ k.1) (3 / 2) / 2))⁻¹)) *
            (dStar f ℓ * Real.rpow 2 ((d : ℝ) / 2)) ≤
          Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) := by
        rcases le_total (dStar f ℓ)⁻¹ (Real.rpow 2 (((d : ℝ) - 1) / 2) *
            (⨆ k : {k : Fin d // k ∈ coordTail d},
              ((Real.rpow (mesh ℓ k.1) (3 / 2) / 2))⁻¹)) with hle | hle
        · rw [max_eq_right hle]
          exact hb2
        · rw [max_eq_left hle]
          exact hb1
      exact le_trans (mul_le_mul_of_nonneg_right hNmat hAQ) hmaxstep
    have hGscan : Theta.splitNormProduct * matOpNorm Nmat *
        matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
          dStar f ℓ * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) ≤
        Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) *
          Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2 / 2) := by
      have h1 : Theta.splitNormProduct * matOpNorm Nmat *
          matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
            dStar f ℓ * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) =
          Theta.splitNormProduct * (matOpNorm Nmat *
            matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
              dStar f ℓ * (if ((idx cop).2 : ℕ) = 0 then 1 else -1))) := by ring
      rw [h1]
      calc Theta.splitNormProduct * (matOpNorm Nmat *
            matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
              dStar f ℓ * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)))
          ≤ Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2 / 2) *
              (Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d)) :=
            mul_le_mul hGnet hprod (mul_nonneg hN0 hR0) (le_of_lt (Real.exp_pos _))
        _ = Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) *
              Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2 / 2) :=
            by ring
    refine ⟨idx, Nmat, ?_, ?_, ?_⟩
    · intro r c1
      exact hentry r c1
    · exact hprod
    · exact hGscan
  · intro x hx
    let Yst : TI → Fin 2 → ℕ → ℝ → ℝ := fun k gamma =>
      Nat.rec (fun (_ : ℝ) => (0 : ℝ))
        (fun (m : ℕ) (rec : ℝ → ℝ) (y : ℝ) =>
          if (m : ℕ) % 2 = (gamma : ℕ) then
            max (rec y) (Real.rpow (mesh ℓ k.1) (1 / 2) *
              (mesh ℓ k.1 / 2 -
                max (y - (if h : m < levK ℓ k.1 then nodeCoord ℓ k.1 ⟨m, h⟩ DiffSign.zero
                  else 0)) 0 -
                max ((if h : m < levK ℓ k.1 then nodeCoord ℓ k.1 ⟨m, h⟩ DiffSign.zero
                  else 0) - y) 0))
          else rec y)
    have hYst0 : ∀ (k : TI) (gamma : Fin 2) (y : ℝ), Yst k gamma 0 y = 0 := by
      intro k gamma y
      simp only [Yst]
      rfl
    have hYststep : ∀ (k : TI) (n : Fin (levK ℓ k.1)) (gamma : Fin 2) (y : ℝ),
        Yst k gamma ((n : ℕ) + 1) y =
          if (n : ℕ) % 2 = (gamma : ℕ) then
            max (Yst k gamma (n : ℕ) y)
              (Real.rpow (mesh ℓ k.1) (1 / 2) *
                (mesh ℓ k.1 / 2 - max (y - nodeCoord ℓ k.1 n DiffSign.zero) 0
                  - max (nodeCoord ℓ k.1 n DiffSign.zero - y) 0))
          else Yst k gamma (n : ℕ) y := by
      intro k n gamma y
      simp only [Yst]
      rw [dif_pos n.isLt]
    have hterm : ∀ (k : TI) (gamma : Fin 2) (y : ℝ),
        Yst k gamma (levK ℓ k.1) y =
          Real.rpow (mesh ℓ k.1) (1 / 2) *
            (∑ b : Fin (levK ℓ k.1),
              if (b : ℕ) % 2 = (gamma : ℕ) then tent ℓ k.1 b y else 0) := by
      intro k gamma y
      obtain ⟨h151, -, -, -⟩ :=
        statopia_math_node_223618666_151d41a5 d hd ℓ k.1 (Yst k) (hYst0 k) (hYststep k)
      have hK1 : 0 < levK ℓ k.1 := Nat.two_pow_pos (ℓ k.1)
      have h151' := h151 ⟨levK ℓ k.1 - 1, by omega⟩ gamma y
      have hval : (⟨levK ℓ k.1 - 1, by omega⟩ : Fin (levK ℓ k.1)).val = levK ℓ k.1 - 1 := rfl
      rw [hval, Nat.sub_add_cancel (by omega : 1 ≤ levK ℓ k.1)] at h151'
      rw [h151']
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      have hb : (b : ℕ) ≤ levK ℓ k.1 - 1 := by have := b.isLt; omega
      simp only [hb, true_and]
    have hbridge : ∀ (k : TI) (gamma : Fin 2) (z : Fin d → ℝ), z ∈ unitCube d →
        Yst k gamma (levK ℓ k.1) (z k.1) = Y k.1 gamma z := by
      intro k gamma z hz
      rw [hterm k gamma (z k.1), hYsum k gamma z hz]
    have hBk : ∀ k : Fin d,
        Real.rpow (mesh ℓ k) (1 / 2) * mesh ℓ k = Real.rpow (mesh ℓ k) (3 / 2) := by
      intro k
      have h1 : (mesh ℓ k) ^ (1 / 2 + 1 : ℝ) =
          (mesh ℓ k) ^ (1 / 2 : ℝ) * (mesh ℓ k) ^ (1 : ℝ) :=
        Real.rpow_add (hmeshpos0 k) (1 / 2) 1
      rw [Real.rpow_one] at h1
      have h2 : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
      rw [h2] at h1
      exact h1.symm
    obtain ⟨-, hDn, -⟩ := statopia_math_node_3041829729_77390682 d hd f ℓ Yst hYst0 hYststep
    obtain ⟨hDelta, -, -⟩ := hDn hA
    have hbr : ∀ (k : TI) (gamma : Fin 2),
        Yst k gamma (levK ℓ k.1) (x k.1) = Y k.1 gamma x :=
      fun k gamma => hbridge k gamma x hx
    rw [hDelta x hx]
    simp only [hbr, hBk]
    rfl
  /- @proof-region region.target-node.session.067d24483327574c end -/

end
end Statlib.Imported

