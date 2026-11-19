import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1793130427_6f2913ac_b12446b1
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2413601690_d3070dfa_0472f085
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_273458687_bf76cead_c16d0021
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3282265903_5bbbd0b6_ad0cf4e1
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
theorem statopia_math_node_1793012228_cde4affc : ∀ (d : ℕ) (hd : 2 ≤ d) (ell : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (levK ell k)) → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hc : ∀ a : (k : Fin d) → Fin (levK ell k), |c a| ≤ A)
    (i0 : Fin d) (hi0 : (i0 : ℕ) = 0)
    (ein : Fin (2 ^ d + 3 * d - 2) ≃ (({k : Fin d // k ≠ i0} → Fin 2) × Fin 2) ⊕ (({k : Fin d // k ≠ i0} × Fin 2) ⊕ Fin d)),
    let TI := {k : Fin d // k ≠ i0};
    let Eta := TI → Fin 2;
    let Kp : ℕ := levK ell i0;
    let pre : TI → ℕ := fun k => ∏ k' ∈ (Finset.univ.filter (fun k' : TI => k'.1 < k.1)), levK ell k'.1;
    let dec : ℕ → (k : TI) → Fin (levK ell k.1) :=
      fun i k => ⟨(i / pre k) % levK ell k.1, Nat.mod_lt _ (Nat.two_pow_pos (ell k.1))⟩;
    let Nblk : ℕ := ∏ k : TI, levK ell k.1;
    let cell : (b : Fin Kp) → ((k : TI) → Fin (levK ell k.1)) → ((k : Fin d) → Fin (levK ell k)) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩;
    let Rfun : ((k : TI) → Fin (levK ell k.1)) → (Fin d → ℝ) → ℝ :=
      fun ab x => ∑ k : TI, (A / mesh ell k.1) * max (((ab k : ℕ) : ℝ) * mesh ell k.1 - x k.1) 0;
    let mfun : ((k : TI) → Fin (levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x =>
        ∑ k : TI, (|c (cell b ab)| / mesh ell k.1) *
          max (((ab k : ℕ) : ℝ) * mesh ell k.1 - x k.1) 0;
    let qfun : ((k : TI) → Fin (levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x =>
        (2 * |c (cell b ab)| / mesh ell i0) *
          max 0 (mesh ell i0 / 2 - |x i0 - (((b : ℕ) : ℝ) + 1 / 2) * mesh ell i0|);
    let chi : ((k : TI) → Fin (levK ell k.1)) → Eta :=
      fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩;
    let St := (Fin d → ℝ) → Eta → ℝ;
    let reset : St → ((k : TI) → Fin (levK ell k.1)) → St :=
      fun P ab x eta =>
        if h : ∀ k : TI, eta k = chi ab k then min (P x eta) (Rfun ab x) else P x eta;
    let insP : St → ((k : TI) → Fin (levK ell k.1)) → Fin Kp → St :=
      fun P ab b x eta =>
        if h : ∀ k : TI, eta k = chi ab k then
          (if 0 ≤ c (cell b ab) then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
        else P x eta;
    
    
    
    
    
    
    
    
    let insN : St → ((k : TI) → Fin (levK ell k.1)) → Fin Kp → St :=
      fun N ab b x eta =>
        if h : ∀ k : TI, eta k = chi ab k then
          (if c (cell b ab) < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta)
        else N x eta;


    let init : St × St := (fun _ _ => 0, fun _ _ => 0);
    let ops : List (ℕ × Option (Fin Kp)) :=
      (List.range Nblk).flatMap
        (fun i => (i, (none : Option (Fin Kp))) :: (List.finRange Kp).map (fun b => (i, some b)));
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St :=
      fun st p =>
        (match p.2 with
          | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
          | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b));
    let Pterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).1;
    let Nterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).2;
    let Sd : ℕ := 2 ^ d + 3 * d - 2;
    ∃ (blkR : (i : Fin Nblk) → Fin 2 → SSNN)
      (blkI : (i : Fin Nblk) → Fin Kp → SSNN)
      (e : Fin Sd ≃ (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d)
      (Theta : SSNN) (hdim0 : Theta.dim 0 = Sd) (hdimout : Theta.dim (Theta.depth + 1) = Sd),
      let embed : (Fin d → ℝ) → Fin Sd → ℝ :=
        fun x i =>
          (match e i with
            | Sum.inl _ => 0
            | Sum.inr (Sum.inl _) => 0
            | Sum.inr (Sum.inr k) => x k);
      let coefIdx : Eta → Fin 2 → Fin Sd := fun eta sigma => e.symm (Sum.inl (eta, sigma));
      let geoIdx : TI → Fin 2 → Fin Sd := fun k gamma => e.symm (Sum.inr (Sum.inl (k, gamma)));
      let coordIdx : Fin d → Fin Sd := fun k => e.symm (Sum.inr (Sum.inr k));
      let L : List SSNN :=
        (List.finRange Nblk).flatMap (fun (i : Fin Nblk) =>
          (if h : ¬ ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2 then [blkR i 0, blkR i 1] else [])
            ++ (List.finRange Kp).map (fun (b : Fin Kp) => blkI i b));

      let evalT : (Fin Sd → ℝ) → Fin Sd → ℝ :=
        fun u i => Theta.eval (fun j => u (Fin.cast hdim0 j)) (Fin.cast hdimout.symm i);
      (∀ (i : Fin Nblk) (sigma : Fin 2),
          (blkR i sigma).depth = 2 ∧ (blkR i sigma).dim 0 = Sd ∧
            (blkR i sigma).dim ((blkR i sigma).depth + 1) = Sd ∧
            ∀ j : ℕ, j ≤ 3 → (blkR i sigma).dim j ≤ Sd + d + 1) ∧
      (∀ (i : Fin Nblk) (b : Fin Kp),
          (blkI i b).depth = 2 ∧ (blkI i b).dim 0 = Sd ∧
            (blkI i b).dim ((blkI i b).depth + 1) = Sd ∧
            ∀ j : ℕ, j ≤ 3 → (blkI i b).dim j ≤ Sd + d + 1) ∧
      (∀ (i : Fin Nblk) (sigma : Fin 2) (h0 : (blkR i sigma).dim 0 = Sd)
          (hout : (blkR i sigma).dim ((blkR i sigma).depth + 1) = Sd)
          (x : Fin d → ℝ) (u : Fin Sd → ℝ),
          x ∈ unitCube d →
          (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
          (∀ k : Fin d, u (coordIdx k) = x k) →
          (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
          let eR : Fin Sd → ℝ :=
            fun i' => (blkR i sigma).eval (fun j => u (Fin.cast h0 j)) (Fin.cast hout.symm i');
          (∀ (eta : Eta) (sigma' : Fin 2),
              (eta = chi (dec i) ∧ sigma' = sigma →
                  eR (coefIdx eta sigma') = min (u (coefIdx eta sigma')) (Rfun (dec i) x)) ∧
                (¬ (eta = chi (dec i) ∧ sigma' = sigma) →
                  eR (coefIdx eta sigma') = u (coefIdx eta sigma'))) ∧
            (∀ k : Fin d, eR (coordIdx k) = x k) ∧
              (∀ (k : TI) (gamma : Fin 2), eR (geoIdx k gamma) = 0)) ∧
      (∀ (i : Fin Nblk) (b : Fin Kp) (h0 : (blkI i b).dim 0 = Sd)
          (hout : (blkI i b).dim ((blkI i b).depth + 1) = Sd)
          (x : Fin d → ℝ) (u : Fin Sd → ℝ),
          x ∈ unitCube d →
          (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
          (∀ k : Fin d, u (coordIdx k) = x k) →
          (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
          let eI : Fin Sd → ℝ :=
            fun i' => (blkI i b).eval (fun j => u (Fin.cast h0 j)) (Fin.cast hout.symm i');
          (∀ (eta : Eta) (sigma' : Fin 2),
              (((eta = chi (dec i) ∧ 0 ≤ c (cell b (dec i)) ∧ sigma' = (0 : Fin 2)) ∨
                  (eta = chi (dec i) ∧ c (cell b (dec i)) < 0 ∧ sigma' = (1 : Fin 2))) →
                  eI (coefIdx eta sigma') =
                    max (u (coefIdx eta sigma')) (qfun (dec i) b x - mfun (dec i) b x)) ∧
                (¬ ((eta = chi (dec i) ∧ 0 ≤ c (cell b (dec i)) ∧ sigma' = (0 : Fin 2)) ∨
                    (eta = chi (dec i) ∧ c (cell b (dec i)) < 0 ∧ sigma' = (1 : Fin 2))) →
                  eI (coefIdx eta sigma') = u (coefIdx eta sigma'))) ∧
            (∀ k : Fin d, eI (coordIdx k) = x k) ∧
              (∀ (k : TI) (gamma : Fin 2), eI (geoIdx k gamma) = 0)) ∧
      Theta.depth = 2 * L.length ∧
      Theta.dim 0 = Sd ∧
      Theta.dim (Theta.depth + 1) = Sd ∧
      (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ Sd + d + 1) ∧
      (∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ (eta : Eta) (sigma : Fin 2),
          evalT (embed x) (coefIdx eta sigma) =
            (if (sigma : ℕ) = 0 then Pterm x eta else Nterm x eta)) ∧
      (∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ k : Fin d, evalT (embed x) (coordIdx k) = x k) ∧
      (∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ (k : TI) (gamma : Fin 2),
          evalT (embed x) (geoIdx k gamma) = 0) ∧
      (∀ (L' : List SSNN), L' <+: L → ∀ (x : Fin d → ℝ), x ∈ unitCube d →
          let u' : Fin Sd → ℝ :=
            L'.foldl
              (fun (u : Fin Sd → ℝ) (Th : SSNN) =>
                (if h : Th.dim 0 = Sd ∧ Th.dim (Th.depth + 1) = Sd then
                  (fun iF : Fin Sd =>
                    Th.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
                else u))
              (embed x);
          (∀ (eta : Eta) (sigma : Fin 2), 0 ≤ u' (coefIdx eta sigma)) ∧
            (∀ k : Fin d, u' (coordIdx k) = x k) ∧
              (∀ (k : TI) (gamma : Fin 2), u' (geoIdx k gamma) = 0)) ∧
      (∀ i sigma, splitNormProduct (blkR i sigma) ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ell k.1) ^ 2)) ∧
      (∀ i b, splitNormProduct (blkI i b) ≤ Real.sqrt (1 + 4 * (c (cell b (dec i))) ^ 2 / (mesh ell i0) ^ 2 + ∑ k : TI, (c (cell b (dec i))) ^ 2 / (mesh ell k.1) ^ 2)) ∧
      splitNormProduct Theta ≤ (L.map splitNormProduct).prod ∧ e = ein := by
  /- @proof-region region.target-node.session.c37da75bd5b815c0 begin -/
  intro d hd ell c A hA hc i0 hi0 ein
  classical
  dsimp only
  let TI : Type := {k : Fin d // k ≠ i0}
  have hTI : TI = {k : Fin d // k ≠ i0} := rfl
  let Eta : Type := TI → Fin 2
  have hEta : Eta = (TI → Fin 2) := rfl
  let Kp : ℕ := levK ell i0
  have hKp : Kp = levK ell i0 := rfl
  let pre : TI → ℕ :=
    fun k => ∏ k' ∈ (Finset.univ.filter (fun k' : TI => k'.1 < k.1)), levK ell k'.1
  have hpre : pre = fun k => ∏ k' ∈ (Finset.univ.filter (fun k' : TI => k'.1 < k.1)), levK ell k'.1 := rfl
  let dec : ℕ → (k : TI) → Fin (levK ell k.1) :=
    fun i k => ⟨(i / pre k) % levK ell k.1, Nat.mod_lt _ (Nat.two_pow_pos (ell k.1))⟩
  have hdec : dec = fun i k => ⟨(i / pre k) % levK ell k.1, Nat.mod_lt _ (Nat.two_pow_pos (ell k.1))⟩ := rfl
  let Nblk : ℕ := ∏ k : TI, levK ell k.1
  have hNblk : Nblk = ∏ k : TI, levK ell k.1 := rfl
  let Sd : ℕ := 2 ^ d + 3 * d - 2
  have hSd : Sd = 2 ^ d + 3 * d - 2 := rfl
  let cell : (b : Fin Kp) → ((k : TI) → Fin (levK ell k.1)) → ((k : Fin d) → Fin (levK ell k)) :=
    fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
  let Rfun : ((k : TI) → Fin (levK ell k.1)) → (Fin d → ℝ) → ℝ :=
    fun ab x => ∑ k : TI, (A / mesh ell k.1) * max (((ab k : ℕ) : ℝ) * mesh ell k.1 - x k.1) 0
  let mfun : ((k : TI) → Fin (levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
    fun ab b x =>
      ∑ k : TI, (|c (cell b ab)| / mesh ell k.1) *
        max (((ab k : ℕ) : ℝ) * mesh ell k.1 - x k.1) 0
  let qfun : ((k : TI) → Fin (levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
    fun ab b x =>
      (2 * |c (cell b ab)| / mesh ell i0) *
        max 0 (mesh ell i0 / 2 - |x i0 - (((b : ℕ) : ℝ) + 1 / 2) * mesh ell i0|)
  let chi : ((k : TI) → Fin (levK ell k.1)) → Eta :=
    fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
  have hcardTI : Fintype.card TI = d - 1 := by
    have hsub : ({k : Fin d | k ≠ i0} : Finset (Fin d)).card = d - 1 := by
      rw [Finset.filter_ne']
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0)]
      rw [Finset.card_univ, Fintype.card_fin]
    have h2 : Fintype.card {k : Fin d // k ≠ i0} = d - 1 := by
      rw [Fintype.card_subtype (fun k : Fin d => k ≠ i0)]
      exact hsub
    exact h2
  have hpow : 2 ^ (d - 1) * 2 = 2 ^ d := by
    have h1 : d - 1 + 1 = d := by omega
    rw [← pow_succ, h1]
  have hcardEta : Fintype.card Eta = 2 ^ (d - 1) := by
    have hfun : Fintype.card Eta = Fintype.card (Fin 2) ^ Fintype.card TI := Fintype.card_fun
    rw [hfun, Fintype.card_fin, hcardTI]
  have hkey : ∀ (P : ℕ), P + ((d - 1) * 2 + d) = P + 3 * d - 2 := by
    intro P
    omega
  have hcard : Fintype.card ((Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d) = Sd := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, hcardEta, hcardTI, hSd, hpow]
    exact hkey (2 ^ d)
  let e : Fin Sd ≃ (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d :=
    ein
  have hP2 : 0 < 2 ^ d := Nat.two_pow_pos d
  have hSdpos : 0 < Sd := by
    rw [hSd]
    omega
  have hdSd : d ≤ Sd := by
    rw [hSd]
    omega
  have hd1Sd : d + 1 ≤ Sd := by
    rw [hSd]
    omega
  have hSdsub : Sd - d + d = Sd := Nat.sub_add_cancel hdSd
  have hmeshpos : ∀ k : Fin d, 0 < mesh ell k := by
    intro k
    have hpos : (0 : ℝ) < ((levK ell k : ℕ) : ℝ) := by
      exact_mod_cast Nat.two_pow_pos (ell k)
    show (0 : ℝ) < (((levK ell k : ℕ)) : ℝ)⁻¹
    exact inv_pos.mpr hpos
  have hKp_pos : 0 < Kp := by
    rw [hKp]
    exact Nat.two_pow_pos (ell i0)
  let coefIdx : Eta → Fin 2 → Fin Sd := fun eta sigma => e.symm (Sum.inl (eta, sigma))
  let geoIdx : TI → Fin 2 → Fin Sd := fun k gamma => e.symm (Sum.inr (Sum.inl (k, gamma)))
  let coordIdx : Fin d → Fin Sd := fun k => e.symm (Sum.inr (Sum.inr k))
  let embed : (Fin d → ℝ) → Fin Sd → ℝ :=
    fun x i =>
      (match e i with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inr k) => x k)
  let Adm : (Fin Sd → ℝ) → Prop :=
    fun u =>
      (∀ (eta : Eta) (sigma : Fin 2), 0 ≤ u (coefIdx eta sigma)) ∧
        (∃ x : Fin d → ℝ, x ∈ unitCube d ∧ ∀ k : Fin d, u (coordIdx k) = x k) ∧
          (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0)
  have hRfun_nonneg : ∀ (ab : (k : TI) → Fin (levK ell k.1)) (x : Fin d → ℝ),
      0 ≤ ∑ k : TI, (A / mesh ell k.1) * max (((ab k : ℕ) : ℝ) * mesh ell k.1 - x k.1) 0 := by
    intro ab x
    exact Finset.sum_nonneg (fun k _ =>
      mul_nonneg (div_nonneg hA (le_of_lt (hmeshpos k.1))) (le_max_right _ _))
  have hembed_coef : ∀ (x : Fin d → ℝ) (eta : Eta) (sigma : Fin 2),
      embed x (coefIdx eta sigma) = 0 := by
    intro x eta sigma
    show (match e (e.symm (Sum.inl (eta, sigma))) with
      | Sum.inl _ => (0 : ℝ)
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr k) => x k) = 0
    rw [Equiv.apply_symm_apply]
  have hembed_geo : ∀ (x : Fin d → ℝ) (k : TI) (gamma : Fin 2),
      embed x (geoIdx k gamma) = 0 := by
    intro x k gamma
    show (match e (e.symm (Sum.inr (Sum.inl (k, gamma)))) with
      | Sum.inl _ => (0 : ℝ)
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr k) => x k) = 0
    rw [Equiv.apply_symm_apply]
  have hembed_coord : ∀ (x : Fin d → ℝ) (k : Fin d), embed x (coordIdx k) = x k := by
    intro x k
    show (match e (e.symm (Sum.inr (Sum.inr k))) with
      | Sum.inl _ => (0 : ℝ)
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr k) => x k) = x k
    rw [Equiv.apply_symm_apply]
  have hAdm_embed : ∀ (x : Fin d → ℝ), x ∈ unitCube d → Adm (embed x) := by
    intro x hx
    refine ⟨?_, ⟨x, hx, ?_⟩, ?_⟩
    · intro eta sigma
      rw [hembed_coef x eta sigma]
    · intro k
      exact hembed_coord x k
    · intro k gamma
      exact hembed_geo x k gamma
  let Lof : ((i : Fin Nblk) → Fin 2 → SSNN) → ((i : Fin Nblk) → Fin Kp → SSNN) → List SSNN :=
    fun blkR blkI =>
      (List.finRange Nblk).flatMap (fun (i : Fin Nblk) =>
        (if h : ¬ ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2 then [blkR i 0, blkR i 1] else [])
          ++ (List.finRange Kp).map (fun (b : Fin Kp) => blkI i b))
  let stepF : (Fin Sd → ℝ) → SSNN → (Fin Sd → ℝ) :=
    fun u Th =>
      if h : Th.dim 0 = Sd ∧ Th.dim (Th.depth + 1) = Sd then
        (fun iF : Fin Sd => Th.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
      else u
  have hunit : ∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx k
    exact hx k
  have hunit_nonneg : ∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ k : Fin d, 0 ≤ x k := by
    intro x hx k
    exact (hunit x hx k).1
  have hunit_le : ∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ k : Fin d, x k ≤ 1 := by
    intro x hx k
    exact (hunit x hx k).2
  have adm_coef : ∀ {u : Fin Sd → ℝ}, Adm u → ∀ (eta : Eta) (sigma : Fin 2),
      0 ≤ u (coefIdx eta sigma) := fun h => h.1
  have adm_coord : ∀ {u : Fin Sd → ℝ}, Adm u →
      ∃ x : Fin d → ℝ, x ∈ unitCube d ∧ ∀ k : Fin d, u (coordIdx k) = x k := fun h => h.2.1
  have adm_geo : ∀ {u : Fin Sd → ℝ}, Adm u → ∀ (k : TI) (gamma : Fin 2),
      u (geoIdx k gamma) = 0 := fun h => h.2.2
  have index_cases : ∀ i' : Fin Sd,
      (∃ (eta : Eta) (sigma : Fin 2), i' = coefIdx eta sigma) ∨
        (∃ (k : TI) (gamma : Fin 2), i' = geoIdx k gamma) ∨
          (∃ k : Fin d, i' = coordIdx k) := by
    intro i'
    cases h : e i' with
    | inl p =>
      obtain ⟨eta, sigma⟩ := p
      exact Or.inl ⟨eta, sigma, by rw [← Equiv.symm_apply_apply e i', h]⟩
    | inr q =>
      cases q with
      | inl r =>
        obtain ⟨k, gamma⟩ := r
        exact Or.inr (Or.inl ⟨k, gamma, by rw [← Equiv.symm_apply_apply e i', h]⟩)
      | inr k =>
        exact Or.inr (Or.inr ⟨k, by rw [← Equiv.symm_apply_apply e i', h]⟩)
  have hAdm_nonneg : ∀ (u : Fin Sd → ℝ), Adm u → ∀ i' : Fin Sd, 0 ≤ u i' := by
    intro u hu i'
    obtain ⟨x, hx, hcoord⟩ := adm_coord hu
    rcases index_cases i' with ⟨eta, sigma, rfl⟩ | ⟨k, gamma, rfl⟩ | ⟨k, rfl⟩
    · exact adm_coef hu eta sigma
    · rw [adm_geo hu k gamma]
    · rw [hcoord k]
      exact (hx k).1
  have stepF_eq : ∀ (u : Fin Sd → ℝ) (Th : SSNN) (h0 : Th.dim 0 = Sd)
      (hout : Th.dim (Th.depth + 1) = Sd),
      stepF u Th =
        (fun iF : Fin Sd => Th.eval (fun k => u (Fin.cast h0 k)) (Fin.cast hout.symm iF)) := by
    intro u Th h0 hout
    show (if h : Th.dim 0 = Sd ∧ Th.dim (Th.depth + 1) = Sd then
        (fun iF : Fin Sd => Th.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
      else u) =
      (fun iF : Fin Sd => Th.eval (fun k => u (Fin.cast h0 k)) (Fin.cast hout.symm iF))
    rw [dif_pos ⟨h0, hout⟩]
  have hW0 : Sd ≤ Sd + d + 1 := by omega
  have hWd1 : Sd + d - 1 ≤ Sd + d + 1 := by omega
  have hWd2 : Sd + 1 ≤ Sd + d + 1 := by omega
  have hsub_d1 : Sd - (d + 1) + (d + 1) = Sd := Nat.sub_add_cancel hd1Sd
  have hAdm_nil : ∀ (x : Fin d → ℝ), x ∈ unitCube d →
      (∀ (eta : Eta) (sigma : Fin 2),
        0 ≤ (List.nil.foldl stepF (embed x)) (coefIdx eta sigma)) ∧
        (∀ k : Fin d, (List.nil.foldl stepF (embed x)) (coordIdx k) = x k) ∧
          (∀ (k : TI) (gamma : Fin 2), (List.nil.foldl stepF (embed x)) (geoIdx k gamma) = 0) := by
    intro x hx
    have h1 : List.nil.foldl stepF (embed x) = embed x := rfl
    rw [h1]
    refine ⟨?_, ?_, ?_⟩
    · intro eta sigma
      rw [hembed_coef x eta sigma]
    · intro k
      exact hembed_coord x k
    · intro k gamma
      exact hembed_geo x k gamma
  have extend_inj : ∀ (k S : ℕ) (hk : k ≤ S) (f : Fin k → Fin S), Function.Injective f →
      ∃ g : Fin S ≃ Fin k ⊕ Fin (S - k), ∀ j : Fin k, g (f j) = Sum.inl j := by
    intro k S hk f hf
    let κ : Fin k ≃ {x : Fin S // x ∈ Set.range f} :=
      { toFun := fun j => ⟨f j, ⟨j, rfl⟩⟩
        invFun := fun x => Classical.choose x.2
        left_inv := by
          intro j
          exact hf (Classical.choose_spec (show ∃ j' : Fin k, f j' = f j from ⟨j, rfl⟩))
        right_inv := by
          intro x
          exact Subtype.ext (Classical.choose_spec x.2) }
    have hcard_range : Fintype.card {x : Fin S // x ∈ Set.range f} = k :=
      (Fintype.card_congr κ).symm.trans (Fintype.card_fin k)
    have hcard_compl : Fintype.card {x : Fin S // ¬ x ∈ Set.range f} = S - k := by
      rw [Fintype.card_subtype_compl (fun x : Fin S => x ∈ Set.range f), Fintype.card_fin,
        hcard_range]
    let ψ : {x : Fin S // ¬ x ∈ Set.range f} ≃ Fin (S - k) :=
      Fintype.equivFinOfCardEq hcard_compl
    let split : Fin S ≃ {x : Fin S // x ∈ Set.range f} ⊕ {x : Fin S // ¬ x ∈ Set.range f} :=
      { toFun := fun x => if h : x ∈ Set.range f then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, h⟩
        invFun := fun s => match s with
          | Sum.inl a => a.1
          | Sum.inr b => b.1
        left_inv := by
          intro x
          by_cases h : x ∈ Set.range f
          · simp only [dif_pos h]
          · simp only [dif_neg h]
        right_inv := by
          intro s
          rcases s with a | b
          · simp only [dif_pos a.2]
          · simp only [dif_neg b.2] }
    refine ⟨split.trans (Equiv.sumCongr κ.symm ψ), ?_⟩
    intro j
    have hsplit : split.toFun (f j) = Sum.inl (κ.toFun j) := by
      simp only [split, κ, dif_pos (show f j ∈ Set.range f from ⟨j, rfl⟩)]
    have h2 : (Equiv.sumCongr κ.symm ψ) (Sum.inl (κ.toFun j))
        = Sum.inl (κ.symm (κ.toFun j)) := rfl
    have h3 : (Sum.inl (κ.symm (κ.toFun j)) : Fin k ⊕ Fin (S - k)) = Sum.inl j :=
      congrArg Sum.inl (Equiv.symm_apply_apply κ j)
    calc (split.trans (Equiv.sumCongr κ.symm ψ)) (f j)
        = (Equiv.sumCongr κ.symm ψ) (split.toFun (f j)) := rfl
      _ = (Equiv.sumCongr κ.symm ψ) (Sum.inl (κ.toFun j)) := by rw [hsplit]
      _ = Sum.inl (κ.symm (κ.toFun j)) := h2
      _ = Sum.inl j := h3
  let φ : Fin (d - 1) ≃ TI := (Fintype.equivFinOfCardEq hcardTI).symm
  have hW_R1 : 2 * d - 1 + (Sd - d) ≤ Sd + d + 1 := by omega
  have hW_R2 : d + 1 + (Sd - d) ≤ Sd + d + 1 := by omega
  have hW_I1 : 2 * d + 2 + (Sd - (d + 1)) ≤ Sd + d + 1 := by omega
  have hW_I2 : d + 2 + (Sd - (d + 1)) ≤ Sd + d + 1 := by omega
  have hTIsum : ∀ (F : TI → ℝ), (∑ j : Fin (d - 1), F (φ j)) = ∑ k : TI, F k := by
    intro F
    exact Equiv.sum_comp φ F
  have hcoef_inj : Function.Injective (fun p : Eta × Fin 2 => coefIdx p.1 p.2) := by
    intro p q hpq
    have h2 : (Sum.inl p : (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d) = Sum.inl q := by
      have h3 := congrArg e hpq
      simpa only [coefIdx, Equiv.apply_symm_apply] using h3
    cases h2
    rfl
  have hcoord_inj : Function.Injective coordIdx := by
    intro k k' h
    have h2 : (Sum.inr (Sum.inr k) : (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d)
        = Sum.inr (Sum.inr k') := by
      have h3 := congrArg e h
      simpa only [coordIdx, Equiv.apply_symm_apply] using h3
    cases h2
    rfl
  have hgeo_inj : Function.Injective (fun p : TI × Fin 2 => geoIdx p.1 p.2) := by
    intro p q hpq
    have h2 : (Sum.inr (Sum.inl p) : (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d)
        = Sum.inr (Sum.inl q) := by
      have h3 := congrArg e hpq
      simpa only [geoIdx, Equiv.apply_symm_apply] using h3
    cases h2
    rfl
  have hdisj_coef_geo : ∀ (p : Eta × Fin 2) (q : TI × Fin 2),
      coefIdx p.1 p.2 ≠ geoIdx q.1 q.2 := by
    intro p q h
    have h2 : (Sum.inl p : (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d) = Sum.inr (Sum.inl q) := by
      have h3 := congrArg e h
      simpa only [coefIdx, geoIdx, Equiv.apply_symm_apply] using h3
    cases h2
  have hdisj_coef_coord : ∀ (p : Eta × Fin 2) (k : Fin d),
      coefIdx p.1 p.2 ≠ coordIdx k := by
    intro p k h
    have h2 : (Sum.inl p : (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d) = Sum.inr (Sum.inr k) := by
      have h3 := congrArg e h
      simpa only [coefIdx, coordIdx, Equiv.apply_symm_apply] using h3
    cases h2
  have hdisj_geo_coord : ∀ (q : TI × Fin 2) (k : Fin d),
      geoIdx q.1 q.2 ≠ coordIdx k := by
    intro q k h
    have h2 : (Sum.inr (Sum.inl q) : (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d)
        = Sum.inr (Sum.inr k) := by
      have h3 := congrArg e h
      simpa only [geoIdx, coordIdx, Equiv.apply_symm_apply] using h3
    cases h2
  have hcons_inj : ∀ (eta : Eta) (sigma : Fin 2),
      Function.Injective
        (Fin.cons (coefIdx eta sigma) (fun k : Fin (d - 1) => coordIdx (φ k))) := by
    intro eta sigma i1 i2 h
    obtain ⟨n1, hn1⟩ := i1
    obtain ⟨n2, hn2⟩ := i2
    rcases n1 with _ | k1
    · rcases n2 with _ | k2
      · rfl
      · exfalso
        exact hdisj_coef_coord (eta, sigma) (φ ⟨k2, Nat.lt_of_succ_lt_succ hn2⟩) h
    · rcases n2 with _ | k2
      · exfalso
        exact hdisj_coef_coord (eta, sigma) (φ ⟨k1, Nat.lt_of_succ_lt_succ hn1⟩) h.symm
      · have hφ : φ ⟨k1, Nat.lt_of_succ_lt_succ hn1⟩ = φ ⟨k2, Nat.lt_of_succ_lt_succ hn2⟩ :=
          Subtype.ext (hcoord_inj h)
        have hk : (⟨k1, Nat.lt_of_succ_lt_succ hn1⟩ : Fin (d - 1))
            = ⟨k2, Nat.lt_of_succ_lt_succ hn2⟩ := φ.injective hφ
        have hv : k1 = k2 := congrArg Fin.val hk
        subst hv
        rfl
  have hreset_narrow : ∀ (ab : (k : TI) → Fin (levK ell k.1)),
      ∃ (Θ0 : SSNN) (hdepth : Θ0.depth = 2) (h0 : Θ0.dim 0 = (d - 1) + 1)
        (h3 : Θ0.dim 3 = (d - 1) + 1) (hout : Θ0.dim (Θ0.depth + 1) = (d - 1) + 1),
        (∀ j : ℕ, j ≤ 3 → Θ0.dim j ≤ 2 * (d - 1) + 2) ∧
          (∀ (H : ℝ) (z : Fin (d - 1) → ℝ), 0 ≤ H → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
            (fun i : Fin ((d - 1) + 1) =>
                Θ0.eval (fun j : Fin (Θ0.dim 0) =>
                    @Fin.cons (d - 1) (fun _ : Fin ((d - 1) + 1) => ℝ) H z (Fin.cast h0 j))
                  (Fin.cast hout.symm i)) =
              @Fin.cons (d - 1) (fun _ : Fin ((d - 1) + 1) => ℝ)
                (min H (∑ j : Fin (d - 1),
                  (A / ((((ab (φ j) : ℕ) : ℝ) * mesh ell (φ j).1) -
                      (((ab (φ j) : ℕ) : ℝ) * mesh ell (φ j).1 - mesh ell (φ j).1))) *
                    max ((((ab (φ j) : ℕ) : ℝ) * mesh ell (φ j).1) - z j) 0)) z) ∧
          splitNormProduct Θ0 ≤ Real.sqrt (1 + ∑ j : Fin (d - 1), (A / ((((ab (φ j) : ℕ) : ℝ) * mesh ell (φ j).1) - (((ab (φ j) : ℕ) : ℝ) * mesh ell (φ j).1 - mesh ell (φ j).1))) ^ 2) := by
    intro ab
    exact statopia_math_node_273458687_bf76cead (d - 1) A
      (fun j => ((ab (φ j) : ℕ) : ℝ) * mesh ell (φ j).1 - mesh ell (φ j).1)
      (fun j => ((ab (φ j) : ℕ) : ℝ) * mesh ell (φ j).1) hA
      (fun j => sub_lt_self _ (hmeshpos (φ j).1))
  have hreset_blk : ∀ (i : Fin Nblk) (sigma : Fin 2),
      ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (hdim0 : Θ.dim 0 = Sd)
        (hdim3 : Θ.dim (Θ.depth + 1) = Sd),
        (∀ j : ℕ, j ≤ 3 → Θ.dim j ≤ Sd + d + 1) ∧
          splitNormProduct Θ ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ell k.1) ^ 2) ∧
          ∀ (x : Fin d → ℝ) (u : Fin Sd → ℝ), x ∈ unitCube d →
            (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
            (∀ k : Fin d, u (coordIdx k) = x k) →
            (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
            (∀ (eta : Eta) (sigma' : Fin 2),
                (eta = chi (dec i) ∧ sigma' = sigma →
                    Θ.eval (fun j => u (Fin.cast hdim0 j))
                        (Fin.cast hdim3.symm (coefIdx eta sigma')) =
                      min (u (coefIdx eta sigma')) (Rfun (dec i) x)) ∧
                  (¬ (eta = chi (dec i) ∧ sigma' = sigma) →
                    Θ.eval (fun j => u (Fin.cast hdim0 j))
                        (Fin.cast hdim3.symm (coefIdx eta sigma')) =
                      u (coefIdx eta sigma'))) ∧
              (∀ k : Fin d,
                  Θ.eval (fun j => u (Fin.cast hdim0 j))
                      (Fin.cast hdim3.symm (coordIdx k)) = x k) ∧
                (∀ (k : TI) (gamma : Fin 2),
                  Θ.eval (fun j => u (Fin.cast hdim0 j))
                      (Fin.cast hdim3.symm (geoIdx k gamma)) = 0) := by
    intro i sigma
    obtain ⟨Θ0, hdepth0, h0n, h3n, houtn, hwide0, hlaw, hnorm0⟩ := hreset_narrow (dec i)
    have hpos : 0 < Θ0.dim 0 := by rw [h0n]; omega
    have hle : Θ0.dim 0 ≤ Sd := by rw [h0n]; omega
    have hdim : Θ0.dim 0 = Θ0.dim (Θ0.depth + 1) := by rw [h0n, hdepth0, h3n]
    have hcast_inj : Function.Injective (Fin.cast h0n) :=
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
    let fN : Fin ((d - 1) + 1) → Fin Sd :=
      Fin.cons (coefIdx (chi (dec i)) sigma) (fun k : Fin (d - 1) => coordIdx (φ k))
    have hfN_inj : Function.Injective fN := hcons_inj (chi (dec i)) sigma
    have hf_inj : Function.Injective (fun x : Fin (Θ0.dim 0) => fN (Fin.cast h0n x)) := by
      intro a b h
      exact hcast_inj (hfN_inj h)
    obtain ⟨g, hg⟩ := extend_inj (Θ0.dim 0) Sd hle
      (fun x : Fin (Θ0.dim 0) => fN (Fin.cast h0n x)) hf_inj
    have hwideAmbient : ∀ j, j ≤ 3 → Θ0.dim j ≤ Sd := by
      intro j hj; exact (hwide0 j hj).trans (by dsimp [Sd]; have := Nat.two_pow_pos d; omega)
    obtain ⟨Θ, depth_eq, dim0_eq, dim1_eq, dim2_eq, dim3_eq, hlaw2, hnormΘ⟩ :=
      statopia_math_node_1793130427_6f2913ac Sd Θ0 hle hdepth0 hdim hwideAmbient g
    refine ⟨Θ, depth_eq, dim0_eq, by rw [depth_eq]; exact dim3_eq, ?_, ?_, ?_⟩
    · intro j hj
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj' with rfl | rfl | rfl | rfl
      · rw [dim0_eq]; omega
      · rw [dim1_eq]; have hh := hwide0 1 (by omega); rw [h0n]; omega
      · rw [dim2_eq]; have hh := hwide0 2 (by omega); rw [h0n]; omega
      · rw [dim3_eq]; omega
    · have hratio : (∑ j : Fin (d - 1),
          (A / ((((dec i (φ j) : ℕ) : ℝ) * mesh ell (φ j).1) -
              (((dec i (φ j) : ℕ) : ℝ) * mesh ell (φ j).1 - mesh ell (φ j).1))) ^ 2) =
            ∑ k : TI, A ^ 2 / (mesh ell k.1) ^ 2 := by
        simp only [sub_sub_cancel, div_pow]
        exact hTIsum (fun k => A ^ 2 / (mesh ell k.1) ^ 2)
      have hn : splitNormProduct Θ0 ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ell k.1) ^ 2) := by
        simpa only [hratio] using hnorm0
      apply hnormΘ.trans
      refine max_le ?_ hn
      have hs : (0:ℝ) ≤ ∑ k : TI, A ^ 2 / (mesh ell k.1) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1 + ∑ k : TI, A ^ 2 / (mesh ell k.1) ^ 2 from le_add_of_nonneg_right hs)
    · intro x u hx hnneg hcoord hgeo
      have hAdm_u : Adm u := ⟨hnneg, ⟨x, hx, hcoord⟩, hgeo⟩
      have hnn : ∀ r : Fin (Sd - Θ0.dim 0), 0 ≤ u (g.symm (Sum.inr r)) :=
        fun r => hAdm_nonneg u hAdm_u (g.symm (Sum.inr r))
      have hcast : Sd = Θ.dim (Θ.depth + 1) := by rw [depth_eq]; exact dim3_eq.symm
      have hg_inv : ∀ j : Fin (Θ0.dim 0), g.symm (Sum.inl j) = fN (Fin.cast h0n j) := by
        intro j
        rw [← hg j, Equiv.symm_apply_apply]
      let H0 : ℝ := u (coefIdx (chi (dec i)) sigma)
      let z0 : Fin (d - 1) → ℝ := fun k => u (coordIdx (φ k))
      let Ssum : ℝ := ∑ j : Fin (d - 1),
        (A / ((((dec i (φ j) : ℕ) : ℝ) * mesh ell (φ j).1) -
            (((dec i (φ j) : ℕ) : ℝ) * mesh ell (φ j).1 - mesh ell (φ j).1))) *
          max ((((dec i (φ j) : ℕ) : ℝ) * mesh ell (φ j).1) - z0 j) 0
      have hsubeq : ∀ j : Fin (d - 1),
          ((((dec i (φ j) : ℕ) : ℝ) * mesh ell (φ j).1) -
              (((dec i (φ j) : ℕ) : ℝ) * mesh ell (φ j).1 - mesh ell (φ j).1))
            = mesh ell (φ j).1 := fun j => by ring
      have hzx : ∀ j : Fin (d - 1), z0 j = x (φ j) := fun j => hcoord (φ j)
      have hz0 : ∀ k : Fin (d - 1), z0 k ∈ Set.Icc (0 : ℝ) 1 := by
        intro k
        rw [hzx k]
        exact hx (φ k)
      have hH0 : 0 ≤ H0 := hnneg (chi (dec i)) sigma
      have hsum : Ssum = Rfun (dec i) x := by
        have h1 : Ssum = ∑ j : Fin (d - 1),
            (A / mesh ell (φ j).1) *
              max ((((dec i (φ j) : ℕ) : ℝ) * mesh ell (φ j).1) - x (φ j)) 0 := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [hsubeq j, hzx j]
        have h2 : (∑ j : Fin (d - 1), (A / mesh ell (φ j).1) *
              max ((((dec i (φ j) : ℕ) : ℝ) * mesh ell (φ j).1) - x (φ j)) 0)
            = ∑ k : TI, (A / mesh ell k.1) *
              max ((((dec i k : ℕ) : ℝ) * mesh ell k.1) - x k.1) 0 :=
          hTIsum (fun k : TI => (A / mesh ell k.1) *
            max ((((dec i k : ℕ) : ℝ) * mesh ell k.1) - x k.1) 0)
        exact h1.trans (h2.trans rfl)
      let cns : ℝ → (Fin (d - 1) → ℝ) → Fin ((d - 1) + 1) → ℝ :=
        fun H z => @Fin.cons (d - 1) (fun _ : Fin ((d - 1) + 1) => ℝ) H z
      have hcons_u : ∀ m : Fin ((d - 1) + 1),
          u (fN m) = cns H0 z0 m := by
        intro m
        obtain ⟨n, hn⟩ := m
        rcases n with _ | k
        · rfl
        · rfl
      have hW_eq : (fun k : Fin (Θ0.dim 0) => u (g.symm (Sum.inl k))) =
          (fun j : Fin (Θ0.dim 0) => cns H0 z0 (Fin.cast h0n j)) := by
        funext j
        rw [hg_inv j, hcons_u (Fin.cast h0n j)]
      have hlawH : ∀ i : Fin ((d - 1) + 1),
          Θ0.eval (fun k : Fin (Θ0.dim 0) => u (g.symm (Sum.inl k))) (Fin.cast houtn.symm i) =
            cns (min H0 Ssum) z0 i := by
        intro i
        rw [hW_eq]
        exact congrFun (hlaw H0 z0 hH0 hz0) i
      have hlawG : ∀ j : Fin (Θ0.dim 0),
          Θ0.eval (fun k : Fin (Θ0.dim 0) => u (g.symm (Sum.inl k))) (Fin.cast hdim j) =
            cns (min H0 Ssum) z0 (Fin.cast h0n j) :=
        fun j => hlawH (Fin.cast h0n j)
      have hval_inl : ∀ j : Fin (Θ0.dim 0),
          Θ.eval (fun k : Fin (Θ.dim 0) => u (Fin.cast dim0_eq k))
              (Fin.cast hcast (g.symm (Sum.inl j))) =
            cns (min H0 Ssum) z0 (Fin.cast h0n j) :=
        fun j => ((hlaw2 u hnn).1 j).trans (hlawG j)
      have hcoef_inl : ∀ (eta : Eta) (sigma' : Fin 2) (j : Fin (Θ0.dim 0)),
          coefIdx eta sigma' = fN (Fin.cast h0n j) → eta = chi (dec i) ∧ sigma' = sigma := by
        intro eta sigma' j h
        obtain ⟨n, hn⟩ := j
        rcases n with _ | k
        · have hf0 : fN (Fin.cast h0n (⟨0, hn⟩ : Fin (Θ0.dim 0)))
              = coefIdx (chi (dec i)) sigma := rfl
          have he : (eta, sigma') = (chi (dec i), sigma) := hcoef_inj (h.trans hf0)
          exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
        · exfalso
          have hn' : k + 1 < (d - 1) + 1 := by rw [← h0n]; exact hn
          have hklt : k < d - 1 := Nat.lt_of_succ_lt_succ hn'
          have hfk : fN (Fin.cast h0n (⟨k + 1, hn⟩ : Fin (Θ0.dim 0))) =
              coordIdx (φ ⟨k, hklt⟩) := rfl
          exact hdisj_coef_coord (eta, sigma') (φ ⟨k, hklt⟩) (h.trans hfk)
      have hclause : ∀ (eta : Eta) (sigma' : Fin 2),
          (eta = chi (dec i) ∧ sigma' = sigma →
              Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast dim0_eq j))
                  (Fin.cast hcast (coefIdx eta sigma')) =
                min (u (coefIdx eta sigma')) (Rfun (dec i) x)) ∧
            (¬ (eta = chi (dec i) ∧ sigma' = sigma) →
              Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast dim0_eq j))
                  (Fin.cast hcast (coefIdx eta sigma')) =
                u (coefIdx eta sigma')) := by
        intro eta sigma'
        refine ⟨?_, ?_⟩
        · intro hc
          have h0' : coefIdx eta sigma' = coefIdx (chi (dec i)) sigma := by rw [hc.1, hc.2]
          have hlt0 : fN (Fin.cast h0n (⟨0, hpos⟩ : Fin (Θ0.dim 0)))
              = coefIdx (chi (dec i)) sigma := rfl
          have hsym : g.symm (Sum.inl (⟨0, hpos⟩ : Fin (Θ0.dim 0))) = coefIdx eta sigma' := by
            rw [hg_inv ⟨0, hpos⟩]
            rw [hlt0, ← h0']
          have h1 := hval_inl (⟨0, hpos⟩ : Fin (Θ0.dim 0))
          rw [hsym] at h1
          rw [h1]
          have h3 : cns (min H0 Ssum) z0
              (Fin.cast h0n (⟨0, hpos⟩ : Fin (Θ0.dim 0))) = min H0 Ssum := rfl
          rw [h3, hsum, h0']
        · intro hne
          cases hq : g (coefIdx eta sigma') with
          | inl j =>
            exfalso
            exact hne (hcoef_inl eta sigma' j (by rw [← hg_inv j, ← hq, Equiv.symm_apply_apply]))
          | inr r =>
            have h1 := (hlaw2 u hnn).2 r
            have hsym : g.symm (Sum.inr r) = coefIdx eta sigma' := by
              rw [← hq, Equiv.symm_apply_apply]
            rw [hsym] at h1
            exact h1
      have hcoord_clause : ∀ k : Fin d,
          Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast dim0_eq j))
              (Fin.cast hcast (coordIdx k)) = x k := by
        intro k
        cases hq : g (coordIdx k) with
        | inr r =>
          have h1 := (hlaw2 u hnn).2 r
          have hsym : g.symm (Sum.inr r) = coordIdx k := by rw [← hq, Equiv.symm_apply_apply]
          rw [hsym] at h1
          rw [h1, hcoord k]
        | inl j =>
          obtain ⟨n, hn⟩ := j
          have h1 : coordIdx k = fN (Fin.cast h0n (⟨n, hn⟩ : Fin (Θ0.dim 0))) := by
            rw [← hg_inv ⟨n, hn⟩, ← hq, Equiv.symm_apply_apply]
          rcases n with _ | j'
          · exfalso
            have hf0 : fN (Fin.cast h0n (⟨0, hn⟩ : Fin (Θ0.dim 0)))
                = coefIdx (chi (dec i)) sigma := rfl
            exact hdisj_coef_coord (chi (dec i), sigma) k (hf0.symm.trans h1.symm)
          · have hn' : j' + 1 < (d - 1) + 1 := by rw [← h0n]; exact hn
            have hklt : j' < d - 1 := Nat.lt_of_succ_lt_succ hn'
            have hsym : g.symm (Sum.inl (⟨j' + 1, hn⟩ : Fin (Θ0.dim 0))) = coordIdx k := by
              rw [hg_inv ⟨j' + 1, hn⟩]
              exact h1.symm
            have h2 := hval_inl (⟨j' + 1, hn⟩ : Fin (Θ0.dim 0))
            rw [hsym] at h2
            rw [h2]
            have h3 : cns (min H0 Ssum) z0
                (Fin.cast h0n (⟨j' + 1, hn⟩ : Fin (Θ0.dim 0))) = z0 ⟨j', hklt⟩ := rfl
            rw [h3]
            have hk : k = φ ⟨j', hklt⟩ :=
              hcoord_inj (h1.trans (rfl :
                fN (Fin.cast h0n (⟨j' + 1, hn⟩ : Fin (Θ0.dim 0))) =
                  coordIdx (φ ⟨j', hklt⟩)))
            rw [hzx ⟨j', hklt⟩, hk]
      have hgeo_clause : ∀ (k : TI) (gamma : Fin 2),
          Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast dim0_eq j))
              (Fin.cast hcast (geoIdx k gamma)) = 0 := by
        intro k gamma
        cases hq : g (geoIdx k gamma) with
        | inr r =>
          have h1 := (hlaw2 u hnn).2 r
          have hsym : g.symm (Sum.inr r) = geoIdx k gamma := by rw [← hq, Equiv.symm_apply_apply]
          rw [hsym] at h1
          rw [h1, hgeo k gamma]
        | inl j =>
          obtain ⟨n, hn⟩ := j
          have h1 : geoIdx k gamma = fN (Fin.cast h0n (⟨n, hn⟩ : Fin (Θ0.dim 0))) := by
            rw [← hg_inv ⟨n, hn⟩, ← hq, Equiv.symm_apply_apply]
          rcases n with _ | j'
          · exfalso
            have hf0 : fN (Fin.cast h0n (⟨0, hn⟩ : Fin (Θ0.dim 0)))
                = coefIdx (chi (dec i)) sigma := rfl
            exact hdisj_coef_geo (chi (dec i), sigma) (k, gamma) (hf0.symm.trans h1.symm)
          · exfalso
            have hn' : j' + 1 < (d - 1) + 1 := by rw [← h0n]; exact hn
            have hklt : j' < d - 1 := Nat.lt_of_succ_lt_succ hn'
            have hfk : fN (Fin.cast h0n (⟨j' + 1, hn⟩ : Fin (Θ0.dim 0))) =
                coordIdx (φ ⟨j', hklt⟩) := rfl
            exact hdisj_geo_coord (k, gamma) (φ ⟨j', hklt⟩) (h1.trans hfk)
      exact ⟨hclause, hcoord_clause, hgeo_clause⟩
  have hins_blk : ∀ (i : Fin Nblk) (b : Fin Kp),
      ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (hdim0 : Θ.dim 0 = Sd)
        (hdim3 : Θ.dim (Θ.depth + 1) = Sd),
        (∀ j : ℕ, j ≤ 3 → Θ.dim j ≤ Sd + d + 1) ∧
          splitNormProduct Θ ≤ Real.sqrt (1 + 4 * (c (cell b (dec i))) ^ 2 / (mesh ell i0) ^ 2 + ∑ k : TI, (c (cell b (dec i))) ^ 2 / (mesh ell k.1) ^ 2) ∧
          ∀ (x : Fin d → ℝ) (u : Fin Sd → ℝ), x ∈ unitCube d →
            (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
            (∀ k : Fin d, u (coordIdx k) = x k) →
            (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
            (∀ (eta : Eta) (sigma' : Fin 2),
                (((eta = chi (dec i) ∧ 0 ≤ c (cell b (dec i)) ∧ sigma' = (0 : Fin 2)) ∨
                    (eta = chi (dec i) ∧ c (cell b (dec i)) < 0 ∧ sigma' = (1 : Fin 2))) →
                    Θ.eval (fun j => u (Fin.cast hdim0 j))
                        (Fin.cast hdim3.symm (coefIdx eta sigma')) =
                      max (u (coefIdx eta sigma')) (qfun (dec i) b x - mfun (dec i) b x)) ∧
                  (¬ ((eta = chi (dec i) ∧ 0 ≤ c (cell b (dec i)) ∧ sigma' = (0 : Fin 2)) ∨
                      (eta = chi (dec i) ∧ c (cell b (dec i)) < 0 ∧ sigma' = (1 : Fin 2))) →
                    Θ.eval (fun j => u (Fin.cast hdim0 j))
                        (Fin.cast hdim3.symm (coefIdx eta sigma')) =
                      u (coefIdx eta sigma'))) ∧
              (∀ k : Fin d,
                  Θ.eval (fun j => u (Fin.cast hdim0 j))
                      (Fin.cast hdim3.symm (coordIdx k)) = x k) ∧
                (∀ (k : TI) (gamma : Fin 2),
                  Θ.eval (fun j => u (Fin.cast hdim0 j))
                      (Fin.cast hdim3.symm (geoIdx k gamma)) = 0) := by
    intro i b
    obtain ⟨Θ0, hdepth0, h0n, h3n, houtn, hwide0, hlaw, hnorm0⟩ :=
      (statopia_math_node_686620753_29e3d6fb).2.2 (d - 1)
        (2 * |c (cell b (dec i))| / mesh ell i0)
        ((((b : ℕ) : ℝ) + 1 / 2) * mesh ell i0) (mesh ell i0)
        (fun k => |c (cell b (dec i))| / mesh ell (φ k).1)
        (fun k => ((dec i (φ k) : ℕ) : ℝ) * mesh ell (φ k).1 - mesh ell (φ k).1)
        (fun k => ((dec i (φ k) : ℕ) : ℝ) * mesh ell (φ k).1)
        (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (le_of_lt (hmeshpos i0)))
        (hmeshpos i0)
        (fun k => sub_lt_self _ (hmeshpos (φ k).1))
        (fun k => div_nonneg (abs_nonneg _) (le_of_lt (hmeshpos (φ k).1)))
    have hpos : 0 < Θ0.dim 0 := by rw [h0n]; omega
    have hle : Θ0.dim 0 ≤ Sd := by rw [h0n]; omega
    have hdim : Θ0.dim 0 = Θ0.dim (Θ0.depth + 1) := by rw [h0n, hdepth0, h3n]
    have hcast_inj : Function.Injective (Fin.cast h0n) :=
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
    let σstar : Fin 2 := if 0 ≤ c (cell b (dec i)) then 0 else 1
    let vI : Fin ((d - 1) + 1) → Fin Sd := fun x =>
      coordIdx (@Fin.cons (d - 1) (fun _ : Fin ((d - 1) + 1) => Fin d)
        i0 (fun k : Fin (d - 1) => (φ k : Fin d)) x)
    have hvI : Function.Injective vI := by
      intro a b' h
      have h2 : (@Fin.cons (d - 1) (fun _ : Fin ((d - 1) + 1) => Fin d)
          i0 (fun k : Fin (d - 1) => (φ k : Fin d)) a) =
          (@Fin.cons (d - 1) (fun _ : Fin ((d - 1) + 1) => Fin d)
          i0 (fun k : Fin (d - 1) => (φ k : Fin d)) b') := hcoord_inj h
      obtain ⟨n1, hn1⟩ := a
      obtain ⟨n2, hn2⟩ := b'
      rcases n1 with _ | k1
      · rcases n2 with _ | k2
        · rfl
        · exfalso
          exact (φ ⟨k2, Nat.lt_of_succ_lt_succ hn2⟩).2 h2.symm
      · rcases n2 with _ | k2
        · exfalso
          exact (φ ⟨k1, Nat.lt_of_succ_lt_succ hn1⟩).2 h2
        · have h3 : (⟨k1, Nat.lt_of_succ_lt_succ hn1⟩ : Fin (d - 1))
              = ⟨k2, Nat.lt_of_succ_lt_succ hn2⟩ := φ.injective (Subtype.ext h2)
          have hv : k1 = k2 := congrArg Fin.val h3
          subst hv
          rfl
    let fI : Fin ((d - 1) + 2) → Fin Sd := fun x =>
      @Fin.cons ((d - 1) + 1) (fun _ : Fin (((d - 1) + 1) + 1) => Fin Sd)
        (coefIdx (chi (dec i)) σstar) vI x
    have hfI : Function.Injective fI := by
      intro a b' h
      obtain ⟨n1, hn1⟩ := a
      obtain ⟨n2, hn2⟩ := b'
      rcases n1 with _ | k1
      · rcases n2 with _ | k2
        · rfl
        · exfalso
          exact hdisj_coef_coord (chi (dec i), σstar)
            (@Fin.cons (d - 1) (fun _ : Fin ((d - 1) + 1) => Fin d)
              i0 (fun k : Fin (d - 1) => (φ k : Fin d))
              ⟨k2, Nat.lt_of_succ_lt_succ hn2⟩) h
      · rcases n2 with _ | k2
        · exfalso
          exact hdisj_coef_coord (chi (dec i), σstar)
            (@Fin.cons (d - 1) (fun _ : Fin ((d - 1) + 1) => Fin d)
              i0 (fun k : Fin (d - 1) => (φ k : Fin d))
              ⟨k1, Nat.lt_of_succ_lt_succ hn1⟩) h.symm
        · have h2 : (⟨k1, Nat.lt_of_succ_lt_succ hn1⟩ : Fin ((d - 1) + 1))
              = ⟨k2, Nat.lt_of_succ_lt_succ hn2⟩ := hvI h
          have hv : k1 = k2 := congrArg Fin.val h2
          subst hv
          rfl
    have hf_inj : Function.Injective (fun x : Fin (Θ0.dim 0) => fI (Fin.cast h0n x)) := by
      intro a b' h
      exact hcast_inj (hfI h)
    obtain ⟨g, hg⟩ := extend_inj (Θ0.dim 0) Sd hle
      (fun x : Fin (Θ0.dim 0) => fI (Fin.cast h0n x)) hf_inj
    have hwideAmbient : ∀ j, j ≤ 3 → Θ0.dim j ≤ Sd := by
      intro j hj; exact (hwide0 j hj).trans (by dsimp [Sd]; have := Nat.two_pow_pos d; omega)
    obtain ⟨Θ, depth_eq, dim0_eq, dim1_eq, dim2_eq, dim3_eq, hlaw2, hnormΘ⟩ :=
      statopia_math_node_1793130427_6f2913ac Sd Θ0 hle hdepth0 hdim hwideAmbient g
    refine ⟨Θ, depth_eq, dim0_eq, by rw [depth_eq]; exact dim3_eq, ?_, ?_, ?_⟩
    · intro j hj
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj' with rfl | rfl | rfl | rfl
      · rw [dim0_eq]; omega
      · rw [dim1_eq]; have hh := hwide0 1 (by omega); rw [h0n]; omega
      · rw [dim2_eq]; have hh := hwide0 2 (by omega); rw [h0n]; omega
      · rw [dim3_eq]; omega
    · have hratio : (∑ j : Fin (d - 1),
          (|c (cell b (dec i))| / mesh ell (φ j).1) ^ 2) =
            ∑ k : TI, (c (cell b (dec i))) ^ 2 / (mesh ell k.1) ^ 2 := by
        simp only [div_pow, sq_abs]
        exact hTIsum (fun k => (c (cell b (dec i))) ^ 2 / (mesh ell k.1) ^ 2)
      have hn : splitNormProduct Θ0 ≤ Real.sqrt (1 + 4 * (c (cell b (dec i))) ^ 2 / (mesh ell i0) ^ 2 +
          ∑ k : TI, (c (cell b (dec i))) ^ 2 / (mesh ell k.1) ^ 2) := by
        have hn := hnorm0
        simp only [div_pow, mul_pow, sq_abs, show (2:ℝ)^2 = 4 from by norm_num] at hn
        rw [hTIsum (fun k => (c (cell b (dec i))) ^ 2 / (mesh ell k.1) ^ 2)] at hn
        exact hn
      apply hnormΘ.trans
      refine max_le ?_ hn
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      have hsum : (0:ℝ) ≤ ∑ k : TI, (c (cell b (dec i))) ^ 2 / (mesh ell k.1) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
      have hdv : (0:ℝ) ≤ 4 * (c (cell b (dec i))) ^ 2 / (mesh ell i0) ^ 2 := by positivity
      linarith
    · intro x u hx hnneg hcoord hgeo
      have hAdm_u : Adm u := ⟨hnneg, ⟨x, hx, hcoord⟩, hgeo⟩
      have hnn : ∀ r : Fin (Sd - Θ0.dim 0), 0 ≤ u (g.symm (Sum.inr r)) :=
        fun r => hAdm_nonneg u hAdm_u (g.symm (Sum.inr r))
      have hcast : Sd = Θ.dim (Θ.depth + 1) := by rw [depth_eq]; exact dim3_eq.symm
      have hg_inv : ∀ j : Fin (Θ0.dim 0), g.symm (Sum.inl j) = fI (Fin.cast h0n j) := by
        intro j
        rw [← hg j, Equiv.symm_apply_apply]
      let H0 : ℝ := u (coefIdx (chi (dec i)) σstar)
      let y0 : ℝ := u (coordIdx i0)
      let z0 : Fin (d - 1) → ℝ := fun k => u (coordIdx (φ k))
      have hy0 : y0 = x i0 := hcoord i0
      have hzx : ∀ j : Fin (d - 1), z0 j = x (φ j) := fun j => hcoord (φ j)
      have hH0 : 0 ≤ H0 := hnneg (chi (dec i)) σstar
      have hz0Icc : ∀ k : Fin (d - 1), z0 k ∈ Set.Icc (0 : ℝ) 1 := by
        intro k
        rw [hzx k]
        exact hx (φ k)
      have hσstar_def : σstar = (if 0 ≤ c (cell b (dec i)) then (0 : Fin 2) else 1) := rfl
      have hσstar0 : 0 ≤ c (cell b (dec i)) → σstar = (0 : Fin 2) := by
        intro hle
        rw [hσstar_def, if_pos hle]
      have hσstar1 : c (cell b (dec i)) < 0 → σstar = (1 : Fin 2) := by
        intro hlt
        rw [hσstar_def, if_neg (not_le.mpr hlt)]
      let cns2 : ℝ → ℝ → (Fin (d - 1) → ℝ) → Fin ((d - 1) + 2) → ℝ :=
        fun H y z => @Fin.cons ((d - 1) + 1) (fun _ : Fin (((d - 1) + 1) + 1) => ℝ) H
          (@Fin.cons (d - 1) (fun _ : Fin ((d - 1) + 1) => ℝ) y z)
      let T0 : ℝ := (2 * |c (cell b (dec i))| / mesh ell i0) *
            max 0 (mesh ell i0 / 2 - |y0 - (((b : ℕ) : ℝ) + 1 / 2) * mesh ell i0|) -
          ∑ k : Fin (d - 1), (|c (cell b (dec i))| / mesh ell (φ k).1) *
            max ((((dec i (φ k) : ℕ) : ℝ) * mesh ell (φ k).1) - z0 k) 0
      have hcons_u : ∀ m : Fin ((d - 1) + 2), u (fI m) = cns2 H0 y0 z0 m := by
        intro m
        obtain ⟨n, hn⟩ := m
        rcases n with _ | n1
        · rfl
        · rcases n1 with _ | k
          · rfl
          · rfl
      have hq : qfun (dec i) b x = (2 * |c (cell b (dec i))| / mesh ell i0) *
          max 0 (mesh ell i0 / 2 - |y0 - (((b : ℕ) : ℝ) + 1 / 2) * mesh ell i0|) := by
        rw [hy0]
      have hm : mfun (dec i) b x =
          ∑ k : Fin (d - 1), (|c (cell b (dec i))| / mesh ell (φ k).1) *
            max ((((dec i (φ k) : ℕ) : ℝ) * mesh ell (φ k).1) - z0 k) 0 := by
        have h1 : (∑ k : Fin (d - 1), (|c (cell b (dec i))| / mesh ell (φ k).1) *
            max ((((dec i (φ k) : ℕ) : ℝ) * mesh ell (φ k).1) - x (φ k)) 0)
            = ∑ k : TI, (|c (cell b (dec i))| / mesh ell k.1) *
              max ((((dec i k : ℕ) : ℝ) * mesh ell k.1) - x k.1) 0 :=
          hTIsum (fun k : TI => (|c (cell b (dec i))| / mesh ell k.1) *
            max ((((dec i k : ℕ) : ℝ) * mesh ell k.1) - x k.1) 0)
        have h2 : (∑ k : Fin (d - 1), (|c (cell b (dec i))| / mesh ell (φ k).1) *
            max ((((dec i (φ k) : ℕ) : ℝ) * mesh ell (φ k).1) - z0 k) 0)
            = ∑ k : Fin (d - 1), (|c (cell b (dec i))| / mesh ell (φ k).1) *
              max ((((dec i (φ k) : ℕ) : ℝ) * mesh ell (φ k).1) - x (φ k)) 0 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hzx j]
        exact ((h2.trans h1).trans rfl).symm
      have hmax : ∀ (eta : Eta) (sigma' : Fin 2), eta = chi (dec i) → sigma' = σstar →
          max H0 T0 =
            max (u (coefIdx eta sigma')) (qfun (dec i) b x - mfun (dec i) b x) := by
        intro eta sigma' he hs
        rw [hq, hm, show H0 = u (coefIdx eta sigma') from by rw [he, hs]]
      have hW_eq : (fun k : Fin (Θ0.dim 0) => u (g.symm (Sum.inl k))) =
          (fun j : Fin (Θ0.dim 0) => cns2 H0 y0 z0 (Fin.cast h0n j)) := by
        funext j
        rw [hg_inv j, hcons_u (Fin.cast h0n j)]
      have hlawH : ∀ idx : Fin ((d - 1) + 2),
          Θ0.eval (fun k : Fin (Θ0.dim 0) => u (g.symm (Sum.inl k)))
              (Fin.cast houtn.symm idx) = cns2 (max H0 T0) y0 z0 idx := by
        intro idx
        rw [hW_eq]
        exact congrFun (hlaw H0 y0 z0 hH0 (by change u (coordIdx i0) ∈ Set.Icc (0:ℝ) 1; rw [hcoord]; exact hx i0) hz0Icc) idx
      have hlawG : ∀ j : Fin (Θ0.dim 0),
          Θ0.eval (fun k : Fin (Θ0.dim 0) => u (g.symm (Sum.inl k))) (Fin.cast hdim j) =
            cns2 (max H0 T0) y0 z0 (Fin.cast h0n j) :=
        fun j => hlawH (Fin.cast h0n j)
      have hval_inl : ∀ j : Fin (Θ0.dim 0),
          Θ.eval (fun k : Fin (Θ.dim 0) => u (Fin.cast dim0_eq k))
              (Fin.cast hcast (g.symm (Sum.inl j))) =
            cns2 (max H0 T0) y0 z0 (Fin.cast h0n j) :=
        fun j => ((hlaw2 u hnn).1 j).trans (hlawG j)
      have hcoef_inl2 : ∀ (eta : Eta) (sigma' : Fin 2) (j : Fin (Θ0.dim 0)),
          coefIdx eta sigma' = fI (Fin.cast h0n j) →
            ((eta = chi (dec i) ∧ 0 ≤ c (cell b (dec i)) ∧ sigma' = (0 : Fin 2)) ∨
              (eta = chi (dec i) ∧ c (cell b (dec i)) < 0 ∧ sigma' = (1 : Fin 2))) := by
        intro eta sigma' j h
        obtain ⟨n, hn⟩ := j
        rcases n with _ | n1
        · have hf0 : fI (Fin.cast h0n (⟨0, hn⟩ : Fin (Θ0.dim 0))) =
              coefIdx (chi (dec i)) σstar := rfl
          have he : (eta, sigma') = (chi (dec i), σstar) := hcoef_inj (h.trans hf0)
          have heta : eta = chi (dec i) := congrArg Prod.fst he
          have hsig : sigma' = σstar := congrArg Prod.snd he
          by_cases hle : 0 ≤ c (cell b (dec i))
          · exact Or.inl ⟨heta, hle, by rw [hsig, hσstar0 hle]⟩
          · exact Or.inr ⟨heta, lt_of_not_ge hle, by rw [hsig, hσstar1 (lt_of_not_ge hle)]⟩
        · rcases n1 with _ | k
          · exfalso
            have hf1 : fI (Fin.cast h0n (⟨1, hn⟩ : Fin (Θ0.dim 0))) = coordIdx i0 := rfl
            exact hdisj_coef_coord (eta, sigma') i0 (h.trans hf1)
          · exfalso
            have hn' : k + 2 < (d - 1) + 2 := by rw [← h0n]; exact hn
            have hklt : k < d - 1 := by omega
            have hfk : fI (Fin.cast h0n (⟨k + 2, hn⟩ : Fin (Θ0.dim 0))) =
                coordIdx (φ ⟨k, hklt⟩) := rfl
            exact hdisj_coef_coord (eta, sigma') (φ ⟨k, hklt⟩) (h.trans hfk)
      have hclause : ∀ (eta : Eta) (sigma' : Fin 2),
          (((eta = chi (dec i) ∧ 0 ≤ c (cell b (dec i)) ∧ sigma' = (0 : Fin 2)) ∨
              (eta = chi (dec i) ∧ c (cell b (dec i)) < 0 ∧ sigma' = (1 : Fin 2))) →
              Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast dim0_eq j))
                  (Fin.cast hcast (coefIdx eta sigma')) =
                max (u (coefIdx eta sigma')) (qfun (dec i) b x - mfun (dec i) b x)) ∧
            (¬ ((eta = chi (dec i) ∧ 0 ≤ c (cell b (dec i)) ∧ sigma' = (0 : Fin 2)) ∨
                (eta = chi (dec i) ∧ c (cell b (dec i)) < 0 ∧ sigma' = (1 : Fin 2))) →
              Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast dim0_eq j))
                  (Fin.cast hcast (coefIdx eta sigma')) =
                u (coefIdx eta sigma')) := by
        intro eta sigma'
        refine ⟨?_, ?_⟩
        · intro hact
          have hstar : eta = chi (dec i) ∧ sigma' = σstar := by
            rcases hact with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact ⟨h1, by rw [h3, hσstar0 h2]⟩
            · exact ⟨h1, by rw [h3, hσstar1 h2]⟩
          obtain ⟨he, hs⟩ := hstar
          have hsym : g.symm (Sum.inl (⟨0, hpos⟩ : Fin (Θ0.dim 0))) = coefIdx eta sigma' := by
            rw [hg_inv ⟨0, hpos⟩]
            have hlt0 : fI (Fin.cast h0n (⟨0, hpos⟩ : Fin (Θ0.dim 0))) =
                coefIdx (chi (dec i)) σstar := rfl
            rw [hlt0, show coefIdx (chi (dec i)) σstar = coefIdx eta sigma' from by rw [he, hs]]
          have h1 := hval_inl (⟨0, hpos⟩ : Fin (Θ0.dim 0))
          rw [hsym] at h1
          rw [h1]
          have h3 : cns2 (max H0 T0) y0 z0
              (Fin.cast h0n (⟨0, hpos⟩ : Fin (Θ0.dim 0))) = max H0 T0 := rfl
          rw [h3, hmax eta sigma' he hs]
        · intro hnact
          cases hq2 : g (coefIdx eta sigma') with
          | inl j =>
            exfalso
            exact hnact (hcoef_inl2 eta sigma' j (by
              rw [← hg_inv j, ← hq2, Equiv.symm_apply_apply]))
          | inr r =>
            have h1 := (hlaw2 u hnn).2 r
            have hsym : g.symm (Sum.inr r) = coefIdx eta sigma' := by
              rw [← hq2, Equiv.symm_apply_apply]
            rw [hsym] at h1
            exact h1
      have hcoord_clause : ∀ k : Fin d,
          Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast dim0_eq j))
              (Fin.cast hcast (coordIdx k)) = x k := by
        intro k
        cases hq2 : g (coordIdx k) with
        | inr r =>
          have h1 := (hlaw2 u hnn).2 r
          have hsym : g.symm (Sum.inr r) = coordIdx k := by rw [← hq2, Equiv.symm_apply_apply]
          rw [hsym] at h1
          rw [h1, hcoord k]
        | inl j =>
          obtain ⟨n, hn⟩ := j
          have h1 : coordIdx k = fI (Fin.cast h0n (⟨n, hn⟩ : Fin (Θ0.dim 0))) := by
            rw [← hg_inv ⟨n, hn⟩, ← hq2, Equiv.symm_apply_apply]
          rcases n with _ | n1
          · exfalso
            have hf0 : fI (Fin.cast h0n (⟨0, hn⟩ : Fin (Θ0.dim 0))) =
                coefIdx (chi (dec i)) σstar := rfl
            exact hdisj_coef_coord (chi (dec i), σstar) k (hf0.symm.trans h1.symm)
          · rcases n1 with _ | j'
            · have hf1 : fI (Fin.cast h0n (⟨1, hn⟩ : Fin (Θ0.dim 0))) = coordIdx i0 := rfl
              have hk : k = i0 := hcoord_inj (h1.trans hf1)
              have hsym : g.symm (Sum.inl (⟨1, hn⟩ : Fin (Θ0.dim 0))) = coordIdx k := by
                rw [hg_inv ⟨1, hn⟩]
                exact h1.symm
              have h2 := hval_inl (⟨1, hn⟩ : Fin (Θ0.dim 0))
              rw [hsym] at h2
              rw [h2]
              have h3 : cns2 (max H0 T0) y0 z0
                  (Fin.cast h0n (⟨1, hn⟩ : Fin (Θ0.dim 0))) = y0 := rfl
              rw [h3, hy0, hk]
            · have hn' : j' + 2 < (d - 1) + 2 := by rw [← h0n]; exact hn
              have hklt : j' < d - 1 := by omega
              have hfk : fI (Fin.cast h0n (⟨j' + 2, hn⟩ : Fin (Θ0.dim 0))) =
                  coordIdx (φ ⟨j', hklt⟩) := rfl
              have hsym : g.symm (Sum.inl (⟨j' + 2, hn⟩ : Fin (Θ0.dim 0))) = coordIdx k := by
                rw [hg_inv ⟨j' + 2, hn⟩]
                exact h1.symm
              have h2 := hval_inl (⟨j' + 2, hn⟩ : Fin (Θ0.dim 0))
              rw [hsym] at h2
              rw [h2]
              have h3 : cns2 (max H0 T0) y0 z0
                  (Fin.cast h0n (⟨j' + 2, hn⟩ : Fin (Θ0.dim 0))) = z0 ⟨j', hklt⟩ := rfl
              rw [h3]
              have hk : k = φ ⟨j', hklt⟩ := hcoord_inj (h1.trans hfk)
              rw [hzx ⟨j', hklt⟩, hk]
      have hgeo_clause : ∀ (k : TI) (gamma : Fin 2),
          Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast dim0_eq j))
              (Fin.cast hcast (geoIdx k gamma)) = 0 := by
        intro k gamma
        cases hq2 : g (geoIdx k gamma) with
        | inr r =>
          have h1 := (hlaw2 u hnn).2 r
          have hsym : g.symm (Sum.inr r) = geoIdx k gamma := by rw [← hq2, Equiv.symm_apply_apply]
          rw [hsym] at h1
          rw [h1, hgeo k gamma]
        | inl j =>
          obtain ⟨n, hn⟩ := j
          have h1 : geoIdx k gamma = fI (Fin.cast h0n (⟨n, hn⟩ : Fin (Θ0.dim 0))) := by
            rw [← hg_inv ⟨n, hn⟩, ← hq2, Equiv.symm_apply_apply]
          rcases n with _ | n1
          · exfalso
            have hf0 : fI (Fin.cast h0n (⟨0, hn⟩ : Fin (Θ0.dim 0))) =
                coefIdx (chi (dec i)) σstar := rfl
            exact hdisj_coef_geo (chi (dec i), σstar) (k, gamma) (hf0.symm.trans h1.symm)
          · rcases n1 with _ | j'
            · exfalso
              have hf1 : fI (Fin.cast h0n (⟨1, hn⟩ : Fin (Θ0.dim 0))) = coordIdx i0 := rfl
              exact hdisj_geo_coord (k, gamma) i0 (h1.trans hf1)
            · exfalso
              have hn' : j' + 2 < (d - 1) + 2 := by rw [← h0n]; exact hn
              have hklt : j' < d - 1 := by omega
              have hfk : fI (Fin.cast h0n (⟨j' + 2, hn⟩ : Fin (Θ0.dim 0))) =
                  coordIdx (φ ⟨j', hklt⟩) := rfl
              exact hdisj_geo_coord (k, gamma) (φ ⟨j', hklt⟩) (h1.trans hfk)
      exact ⟨hclause, hcoord_clause, hgeo_clause⟩

  have hblocks :
      ∃ (blkR : (i : Fin Nblk) → Fin 2 → SSNN) (blkI : (i : Fin Nblk) → Fin Kp → SSNN),
        (∀ (i : Fin Nblk) (sigma : Fin 2),
            (blkR i sigma).depth = 2 ∧ (blkR i sigma).dim 0 = Sd ∧
              (blkR i sigma).dim ((blkR i sigma).depth + 1) = Sd ∧
              ∀ j : ℕ, j ≤ 3 → (blkR i sigma).dim j ≤ Sd + d + 1) ∧
        (∀ (i : Fin Nblk) (b : Fin Kp),
            (blkI i b).depth = 2 ∧ (blkI i b).dim 0 = Sd ∧
              (blkI i b).dim ((blkI i b).depth + 1) = Sd ∧
              ∀ j : ℕ, j ≤ 3 → (blkI i b).dim j ≤ Sd + d + 1) ∧
        (∀ (i : Fin Nblk) (sigma : Fin 2) (h0 : (blkR i sigma).dim 0 = Sd)
            (hout : (blkR i sigma).dim ((blkR i sigma).depth + 1) = Sd)
            (x : Fin d → ℝ) (u : Fin Sd → ℝ),
            x ∈ unitCube d →
            (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
            (∀ k : Fin d, u (coordIdx k) = x k) →
            (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
            (∀ (eta : Eta) (sigma' : Fin 2),
                (eta = chi (dec i) ∧ sigma' = sigma →
                    (blkR i sigma).eval (fun j => u (Fin.cast h0 j))
                        (Fin.cast hout.symm (coefIdx eta sigma')) =
                      min (u (coefIdx eta sigma')) (Rfun (dec i) x)) ∧
                  (¬ (eta = chi (dec i) ∧ sigma' = sigma) →
                    (blkR i sigma).eval (fun j => u (Fin.cast h0 j))
                        (Fin.cast hout.symm (coefIdx eta sigma')) =
                      u (coefIdx eta sigma'))) ∧
              (∀ k : Fin d,
                  (blkR i sigma).eval (fun j => u (Fin.cast h0 j))
                      (Fin.cast hout.symm (coordIdx k)) = x k) ∧
                (∀ (k : TI) (gamma : Fin 2),
                  (blkR i sigma).eval (fun j => u (Fin.cast h0 j))
                      (Fin.cast hout.symm (geoIdx k gamma)) = 0)) ∧
        (∀ (i : Fin Nblk) (b : Fin Kp) (h0 : (blkI i b).dim 0 = Sd)
            (hout : (blkI i b).dim ((blkI i b).depth + 1) = Sd)
            (x : Fin d → ℝ) (u : Fin Sd → ℝ),
            x ∈ unitCube d →
            (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
            (∀ k : Fin d, u (coordIdx k) = x k) →
            (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
            (∀ (eta : Eta) (sigma' : Fin 2),
                (((eta = chi (dec i) ∧ 0 ≤ c (cell b (dec i)) ∧ sigma' = (0 : Fin 2)) ∨
                    (eta = chi (dec i) ∧ c (cell b (dec i)) < 0 ∧ sigma' = (1 : Fin 2))) →
                    (blkI i b).eval (fun j => u (Fin.cast h0 j))
                        (Fin.cast hout.symm (coefIdx eta sigma')) =
                      max (u (coefIdx eta sigma')) (qfun (dec i) b x - mfun (dec i) b x)) ∧
                  (¬ ((eta = chi (dec i) ∧ 0 ≤ c (cell b (dec i)) ∧ sigma' = (0 : Fin 2)) ∨
                      (eta = chi (dec i) ∧ c (cell b (dec i)) < 0 ∧ sigma' = (1 : Fin 2))) →
                    (blkI i b).eval (fun j => u (Fin.cast h0 j))
                        (Fin.cast hout.symm (coefIdx eta sigma')) =
                      u (coefIdx eta sigma'))) ∧
              (∀ k : Fin d,
                  (blkI i b).eval (fun j => u (Fin.cast h0 j))
                      (Fin.cast hout.symm (coordIdx k)) = x k) ∧
                (∀ (k : TI) (gamma : Fin 2),
                  (blkI i b).eval (fun j => u (Fin.cast h0 j))
                      (Fin.cast hout.symm (geoIdx k gamma)) = 0)) ∧
        (∀ i sigma, splitNormProduct (blkR i sigma) ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (mesh ell k.1) ^ 2)) ∧
        (∀ i b, splitNormProduct (blkI i b) ≤ Real.sqrt (1 + 4 * (c (cell b (dec i))) ^ 2 / (mesh ell i0) ^ 2 + ∑ k : TI, (c (cell b (dec i))) ^ 2 / (mesh ell k.1) ^ 2)) := by
    let blkR : (i : Fin Nblk) → Fin 2 → SSNN :=
      fun i sigma => Classical.choose (hreset_blk i sigma)
    let blkI : (i : Fin Nblk) → Fin Kp → SSNN :=
      fun i b => Classical.choose (hins_blk i b)
    refine ⟨blkR, blkI, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i sigma
      obtain ⟨hd, h0, h3, hw, -, -⟩ := Classical.choose_spec (hreset_blk i sigma)
      exact ⟨hd, h0, h3, hw⟩
    · intro i b
      obtain ⟨hd, h0, h3, hw, -, -⟩ := Classical.choose_spec (hins_blk i b)
      exact ⟨hd, h0, h3, hw⟩
    · intro i sigma h0 hout x u hx hn hc hg
      exact (Classical.choose_spec (hreset_blk i sigma)).2.2.2.2.2 x u hx hn hc hg
    · intro i b h0 hout x u hx hn hc hg
      exact (Classical.choose_spec (hins_blk i b)).2.2.2.2.2 x u hx hn hc hg
    · intro i sigma; exact (Classical.choose_spec (hreset_blk i sigma)).2.2.2.2.1
    · intro i b; exact (Classical.choose_spec (hins_blk i b)).2.2.2.2.1
  obtain ⟨blkR, blkI, hbdR, hbdI, hbsR, hbsI, hnormR, hnormI⟩ := hblocks
  have hLof_mem : ∀ (Th : SSNN), Th ∈ Lof blkR blkI →
      (∃ (i : Fin Nblk) (sigma : Fin 2), Th = blkR i sigma) ∨
        (∃ (i : Fin Nblk) (b : Fin Kp), Th = blkI i b) := by
    intro Th hTh
    simp only [Lof] at hTh
    rw [List.mem_flatMap] at hTh
    obtain ⟨i, -, hi⟩ := hTh
    rw [List.mem_append] at hi
    rcases hi with hi | hi
    · by_cases h : ¬ ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
      · rw [dif_pos h, List.mem_cons] at hi
        rcases hi with h0 | h0
        · exact Or.inl ⟨i, 0, h0⟩
        · rw [List.mem_cons] at h0
          rcases h0 with h0 | h0
          · exact Or.inl ⟨i, 1, h0⟩
          · cases h0
      · rw [dif_neg h] at hi
        cases hi
    · rw [List.mem_map] at hi
      obtain ⟨b, -, hb⟩ := hi
      exact Or.inr ⟨i, b, hb.symm⟩
  have hLd : ∀ (Th : SSNN), Th ∈ Lof blkR blkI → Th.depth = 2 := by
    intro Th hTh
    rcases hLof_mem Th hTh with ⟨i, sigma, rfl⟩ | ⟨i, b, rfl⟩
    · exact (hbdR i sigma).1
    · exact (hbdI i b).1
  have hLin : ∀ (Th : SSNN), Th ∈ Lof blkR blkI → Th.dim 0 = Sd := by
    intro Th hTh
    rcases hLof_mem Th hTh with ⟨i, sigma, rfl⟩ | ⟨i, b, rfl⟩
    · exact (hbdR i sigma).2.1
    · exact (hbdI i b).2.1
  have hLout : ∀ (Th : SSNN), Th ∈ Lof blkR blkI → Th.dim (Th.depth + 1) = Sd := by
    intro Th hTh
    rcases hLof_mem Th hTh with ⟨i, sigma, rfl⟩ | ⟨i, b, rfl⟩
    · exact (hbdR i sigma).2.2.1
    · exact (hbdI i b).2.2.1
  have hLw : ∀ (Th : SSNN), Th ∈ Lof blkR blkI → ∀ j : ℕ, j ≤ 3 → Th.dim j ≤ Sd + d + 1 := by
    intro Th hTh
    rcases hLof_mem Th hTh with ⟨i, sigma, rfl⟩ | ⟨i, b, rfl⟩
    · exact (hbdR i sigma).2.2.2
    · exact (hbdI i b).2.2.2
  have hnonneg : ∀ (Th : SSNN) (hTh : Th ∈ Lof blkR blkI), ∀ u : Fin Sd → ℝ, Adm u →
      ∀ i : Fin Sd, 0 ≤ Th.eval (fun k => u (Fin.cast (hLin Th hTh) k))
        (Fin.cast (hLout Th hTh).symm i) := by
    intro Th hTh u hu i
    obtain ⟨x, hx, hcoord⟩ := adm_coord hu
    rcases hLof_mem Th hTh with ⟨i', sigma', rfl⟩ | ⟨i', b', rfl⟩
    · obtain ⟨hclause, hcoordc, hgeoc⟩ :=
        hbsR i' sigma' (hLin (blkR i' sigma') hTh) (hLout (blkR i' sigma') hTh) x u hx
          (adm_coef hu) hcoord (adm_geo hu)
      rcases index_cases i with ⟨eta, sigma, rfl⟩ | ⟨k, gamma, rfl⟩ | ⟨k, rfl⟩
      · by_cases hc : (eta = chi (dec i') ∧ sigma = sigma')
        · rw [(hclause eta sigma).1 hc]
          exact le_min (adm_coef hu eta sigma) (hRfun_nonneg (dec i') x)
        · rw [(hclause eta sigma).2 hc]
          exact adm_coef hu eta sigma
      · rw [hgeoc k gamma]
      · rw [hcoordc k]
        exact (hx k).1
    · obtain ⟨hclause, hcoordc, hgeoc⟩ :=
        hbsI i' b' (hLin (blkI i' b') hTh) (hLout (blkI i' b') hTh) x u hx
          (adm_coef hu) hcoord (adm_geo hu)
      rcases index_cases i with ⟨eta, sigma, rfl⟩ | ⟨k, gamma, rfl⟩ | ⟨k, rfl⟩
      · by_cases hc : ((eta = chi (dec i') ∧ 0 ≤ c (cell b' (dec i')) ∧
            sigma = (0 : Fin 2)) ∨
            (eta = chi (dec i') ∧ c (cell b' (dec i')) < 0 ∧ sigma = (1 : Fin 2)))
        · rw [(hclause eta sigma).1 hc]
          exact le_trans (adm_coef hu eta sigma)
            (le_max_left (u (coefIdx eta sigma))
              (qfun (dec i') b' x - mfun (dec i') b' x))
        · rw [(hclause eta sigma).2 hc]
          exact adm_coef hu eta sigma
      · rw [hgeoc k gamma]
      · rw [hcoordc k]
        exact (hx k).1
  have hAdm_step : ∀ (Th : SSNN) (hTh : Th ∈ Lof blkR blkI), ∀ u : Fin Sd → ℝ, Adm u →
      Adm (fun i : Fin Sd => Th.eval (fun k => u (Fin.cast (hLin Th hTh) k))
        (Fin.cast (hLout Th hTh).symm i)) := by
    intro Th hTh u hu
    obtain ⟨x, hx, hcoord⟩ := adm_coord hu
    rcases hLof_mem Th hTh with ⟨i', sigma', rfl⟩ | ⟨i', b', rfl⟩
    · obtain ⟨hclause, hcoordc, hgeoc⟩ :=
        hbsR i' sigma' (hLin (blkR i' sigma') hTh) (hLout (blkR i' sigma') hTh) x u hx
          (adm_coef hu) hcoord (adm_geo hu)
      exact ⟨fun eta sigma => hnonneg (blkR i' sigma') hTh u hu (coefIdx eta sigma),
        ⟨x, hx, fun k => hcoordc k⟩, fun k gamma => hgeoc k gamma⟩
    · obtain ⟨hclause, hcoordc, hgeoc⟩ :=
        hbsI i' b' (hLin (blkI i' b') hTh) (hLout (blkI i' b') hTh) x u hx
          (adm_coef hu) hcoord (adm_geo hu)
      exact ⟨fun eta sigma => hnonneg (blkI i' b') hTh u hu (coefIdx eta sigma),
        ⟨x, hx, fun k => hcoordc k⟩, fun k gamma => hgeoc k gamma⟩
  obtain ⟨Theta, hdim0, hdimout, hdepth, hwidth, hnormTheta, hfold⟩ :=
    statopia_math_node_2413601690_d3070dfa Sd (Sd + d + 1) hW0 Adm (Lof blkR blkI)
      hLd hLin hLout hLw hnonneg hAdm_step
  have hcoord_step : ∀ (Th : SSNN) (hTh : Th ∈ Lof blkR blkI), ∀ (u : Fin Sd → ℝ)
      (x : Fin d → ℝ), x ∈ unitCube d → (∀ k : Fin d, u (coordIdx k) = x k) → Adm u →
      (∀ k : Fin d, stepF u Th (coordIdx k) = x k) ∧
        (∀ (k : TI) (gamma : Fin 2), stepF u Th (geoIdx k gamma) = 0) := by
    intro Th hTh u x hx hcoord hu
    rcases hLof_mem Th hTh with ⟨i', sigma', rfl⟩ | ⟨i', b', rfl⟩
    · rw [stepF_eq u (blkR i' sigma') (hLin _ hTh) (hLout _ hTh)]
      obtain ⟨hclause, hcoordc, hgeoc⟩ :=
        hbsR i' sigma' (hLin (blkR i' sigma') hTh) (hLout (blkR i' sigma') hTh) x u hx
          (adm_coef hu) hcoord (adm_geo hu)
      exact ⟨hcoordc, hgeoc⟩
    · rw [stepF_eq u (blkI i' b') (hLin _ hTh) (hLout _ hTh)]
      obtain ⟨hclause, hcoordc, hgeoc⟩ :=
        hbsI i' b' (hLin (blkI i' b') hTh) (hLout (blkI i' b') hTh) x u hx
          (adm_coef hu) hcoord (adm_geo hu)
      exact ⟨hcoordc, hgeoc⟩
  have hfold_inv : ∀ (l : List SSNN), (∀ Th ∈ l, Th ∈ Lof blkR blkI) →
      ∀ (v : Fin Sd → ℝ) (x : Fin d → ℝ), x ∈ unitCube d →
      (∀ k : Fin d, v (coordIdx k) = x k) → Adm v →
      (∀ (eta : Eta) (sigma : Fin 2), 0 ≤ (l.foldl stepF v) (coefIdx eta sigma)) ∧
        (∀ k : Fin d, (l.foldl stepF v) (coordIdx k) = x k) ∧
          (∀ (k : TI) (gamma : Fin 2), (l.foldl stepF v) (geoIdx k gamma) = 0) := by
    intro l
    induction l with
    | nil =>
      intro hl v x hx hcoord hv
      exact ⟨fun eta sigma => adm_coef hv eta sigma, hcoord, fun k gamma => adm_geo hv k gamma⟩
    | cons Th l ih =>
      intro hl v x hx hcoord hv
      have hTh : Th ∈ Lof blkR blkI := hl Th (by simp)
      have hl' : ∀ Th' ∈ l, Th' ∈ Lof blkR blkI :=
        fun Th' h' => hl Th' (by simp only [List.mem_cons]; exact Or.inr h')
      obtain ⟨hc1, hc2⟩ := hcoord_step Th hTh v x hx hcoord hv
      have hadm : Adm (stepF v Th) := by
        rw [stepF_eq v Th (hLin Th hTh) (hLout Th hTh)]
        exact hAdm_step Th hTh v hv
      exact ih hl' (stepF v Th) x hx hc1 hadm
  refine ⟨blkR, blkI, e, Theta, hdim0, hdimout, ?_⟩
  dsimp only
  refine ⟨hbdR, hbdI, hbsR, hbsI, hdepth, hdim0, hdimout, hwidth, ?_, ?_, ?_, ?_, hnormR, hnormI, hnormTheta, rfl⟩
  · intro x hx eta sigma
    rw [hfold (embed x) (hAdm_embed x hx) (coefIdx eta sigma)]
    exact statopia_math_node_3282265903_5bbbd0b6 d hd ell c A hA hc i0 hi0 blkR blkI e
      hbdR hbdI hbsR hbsI x hx eta sigma
  · intro x hx k
    rw [hfold (embed x) (hAdm_embed x hx) (coordIdx k)]
    exact (hfold_inv (Lof blkR blkI) (fun Th h => h) (embed x) x hx
      (fun k => hembed_coord x k) (hAdm_embed x hx)).2.1 k
  · intro x hx k gamma
    rw [hfold (embed x) (hAdm_embed x hx) (geoIdx k gamma)]
    exact (hfold_inv (Lof blkR blkI) (fun Th h => h) (embed x) x hx
      (fun k => hembed_coord x k) (hAdm_embed x hx)).2.2 k gamma
  · intro L' hpre x hx
    have hsub : ∀ Th ∈ L', Th ∈ Lof blkR blkI := by
      intro Th hTh
      obtain ⟨t, ht⟩ := hpre
      have h1 : Th ∈ L' ++ t := by
        simp only [List.mem_append]
        exact Or.inl hTh
      rwa [ht] at h1
    exact hfold_inv L' hsub (embed x) x hx (fun k => hembed_coord x k) (hAdm_embed x hx)

  /- @proof-region region.target-node.session.c37da75bd5b815c0 end -/

end
end Statlib.Imported

