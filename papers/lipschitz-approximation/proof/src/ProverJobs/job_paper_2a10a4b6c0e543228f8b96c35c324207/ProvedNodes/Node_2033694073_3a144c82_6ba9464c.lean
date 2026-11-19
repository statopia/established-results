import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1697526779_66a5f775_786fe9ac
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1820379602_feaff62a_cb191ebd
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2905793275_99f0cb11_0b4a5837
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_92df20b4f917458da66b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_973268f8a33841f6bb4e

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207






open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
set_option maxRecDepth 10000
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
theorem statopia_math_node_2033694073_3a144c82 : (∀ (d : ℕ) (hd : 2 ≤ d) (ell : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k), |c a| ≤ A)
    (i0 : Fin d) (hi0 : (i0 : ℕ) = 0),
    let TI := {k : Fin d // k ≠ i0};
    let Eta := TI → Fin 2;
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i0;
    let pre : TI → ℕ :=
      fun k => ∏ k' ∈ (Finset.univ.filter (fun k' : TI => k'.1 < k.1)), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k'.1;
    let dec : ℕ → (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1) :=
      fun i k => ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1, Nat.mod_lt _ (Nat.two_pow_pos (ell k.1))⟩;
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1;
    let cell : (b : Fin Kp) → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) →
        ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩;
    let Rfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → (Fin d → ℝ) → ℝ :=
      fun ab x => ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) * max (((ab k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0;
    let mfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x => ∑ k : TI,
        (|c (cell b ab)| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) * max (((ab k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0;
    let qfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x => (2 * |c (cell b ab)| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) *
        max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0 / 2 - |x i0 - (((b : ℕ) : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0|);
    let chi : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Eta :=
      fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩;
    let St := (Fin d → ℝ) → Eta → ℝ;
    let reset : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → St :=
      fun P ab x eta =>
        if h : ∀ k : TI, eta k = chi ab k then min (P x eta) (Rfun ab x) else P x eta;
    let insP : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → St :=
      fun P ab b x eta =>
        if h : ∀ k : TI, eta k = chi ab k then
          (if 0 ≤ c (cell b ab) then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
        else P x eta;
    let insN : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → St :=
      fun N ab b x eta =>
        if h : ∀ k : TI, eta k = chi ab k then
          (if c (cell b ab) < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta)
        else N x eta;
    let init : St × St := (fun _ _ => 0, fun _ _ => 0);
    let ops : List (ℕ × Option (Fin Kp)) :=
      (List.range Nblk).flatMap (fun i =>
        (i, (none : Option (Fin Kp))) :: (List.finRange Kp).map (fun b => (i, some b)));
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St :=
      fun st p => (match p.2 with
        | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
        | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b));
    let Pterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).1;
    let Nterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).2;
    let Sd : ℕ := 2 ^ d + 3 * d - 2;
    ∀ (blkR : (i : Fin Nblk) → Fin 2 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (blkI : (i : Fin Nblk) → Fin Kp → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
      (e : Fin Sd ≃ (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d),
      let embed : (Fin d → ℝ) → Fin Sd → ℝ :=
        fun x i => (match e i with
          | Sum.inl _ => 0
          | Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr k) => x k);
      let coefIdx : Eta → Fin 2 → Fin Sd := fun eta sigma => e.symm (Sum.inl (eta, sigma));
      let geoIdx : TI → Fin 2 → Fin Sd := fun k gamma => e.symm (Sum.inr (Sum.inl (k, gamma)));
      let coordIdx : Fin d → Fin Sd := fun k => e.symm (Sum.inr (Sum.inr k));
      let L : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN := (List.finRange Nblk).flatMap (fun (i : Fin Nblk) =>
        (if h : ¬ ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2 then [blkR i 0, blkR i 1] else []) ++
          (List.finRange Kp).map (fun (b : Fin Kp) => blkI i b));
      (∀ (i : Fin Nblk) (sigma : Fin 2),
          (blkR i sigma).depth = 2 ∧ (blkR i sigma).dim 0 = Sd ∧
            (blkR i sigma).dim ((blkR i sigma).depth + 1) = Sd ∧
            ∀ j : ℕ, j ≤ 3 → (blkR i sigma).dim j ≤ Sd + d + 1) →
      (∀ (i : Fin Nblk) (b : Fin Kp),
          (blkI i b).depth = 2 ∧ (blkI i b).dim 0 = Sd ∧
            (blkI i b).dim ((blkI i b).depth + 1) = Sd ∧
            ∀ j : ℕ, j ≤ 3 → (blkI i b).dim j ≤ Sd + d + 1) →
      (∀ (i : Fin Nblk) (sigma : Fin 2) (h0 : (blkR i sigma).dim 0 = Sd)
          (hout : (blkR i sigma).dim ((blkR i sigma).depth + 1) = Sd)
          (x : Fin d → ℝ) (u : Fin Sd → ℝ),
          x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
          (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
          (∀ k : Fin d, u (coordIdx k) = x k) →
          (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
          (∀ (eta : Eta) (sigma' : Fin 2),
            (eta = chi (dec (i : ℕ)) ∧ sigma' = sigma →
              (blkR i sigma).eval (fun j => u (Fin.cast h0 j))
                  (Fin.cast hout.symm (coefIdx eta sigma')) =
                min (u (coefIdx eta sigma')) (Rfun (dec (i : ℕ)) x)) ∧
            (¬ (eta = chi (dec (i : ℕ)) ∧ sigma' = sigma) →
              (blkR i sigma).eval (fun j => u (Fin.cast h0 j))
                  (Fin.cast hout.symm (coefIdx eta sigma')) =
                u (coefIdx eta sigma'))) ∧
          (∀ k : Fin d,
            (blkR i sigma).eval (fun j => u (Fin.cast h0 j))
                (Fin.cast hout.symm (coordIdx k)) = x k) ∧
          (∀ (k : TI) (gamma : Fin 2),
            (blkR i sigma).eval (fun j => u (Fin.cast h0 j))
                (Fin.cast hout.symm (geoIdx k gamma)) = 0)) →
      (∀ (i : Fin Nblk) (b : Fin Kp) (h0 : (blkI i b).dim 0 = Sd)
          (hout : (blkI i b).dim ((blkI i b).depth + 1) = Sd)
          (x : Fin d → ℝ) (u : Fin Sd → ℝ),
          x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
          (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
          (∀ k : Fin d, u (coordIdx k) = x k) →
          (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
          (∀ (eta : Eta) (sigma' : Fin 2),
            (((eta = chi (dec (i : ℕ)) ∧ 0 ≤ c (cell b (dec (i : ℕ))) ∧
                sigma' = (0 : Fin 2)) ∨
              (eta = chi (dec (i : ℕ)) ∧ c (cell b (dec (i : ℕ))) < 0 ∧
                sigma' = (1 : Fin 2))) →
              (blkI i b).eval (fun j => u (Fin.cast h0 j))
                  (Fin.cast hout.symm (coefIdx eta sigma')) =
                max (u (coefIdx eta sigma'))
                  (qfun (dec (i : ℕ)) b x - mfun (dec (i : ℕ)) b x)) ∧
            (¬ ((eta = chi (dec (i : ℕ)) ∧ 0 ≤ c (cell b (dec (i : ℕ))) ∧
                  sigma' = (0 : Fin 2)) ∨
                (eta = chi (dec (i : ℕ)) ∧ c (cell b (dec (i : ℕ))) < 0 ∧
                  sigma' = (1 : Fin 2))) →
              (blkI i b).eval (fun j => u (Fin.cast h0 j))
                  (Fin.cast hout.symm (coefIdx eta sigma')) =
                u (coefIdx eta sigma'))) ∧
          (∀ k : Fin d,
            (blkI i b).eval (fun j => u (Fin.cast h0 j))
                (Fin.cast hout.symm (coordIdx k)) = x k) ∧
          (∀ (k : TI) (gamma : Fin 2),
            (blkI i b).eval (fun j => u (Fin.cast h0 j))
                (Fin.cast hout.symm (geoIdx k gamma)) = 0)) →
      ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (eta : Eta) (sigma : Fin 2),
        List.foldl (fun (u : Fin Sd → ℝ) (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) =>
            (if h : Th.dim 0 = Sd ∧ Th.dim (Th.depth + 1) = Sd then
              (fun iF : Fin Sd => Th.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
            else u)) (embed x) L (coefIdx eta sigma) =
          (if (sigma : ℕ) = 0 then Pterm x eta else Nterm x eta)) ∧
(∀ (d : ℕ) (hd : 2 ≤ d) (ell : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k), |c a| ≤ A)
    (i0 : Fin d) (hi0 : (i0 : ℕ) = 0)
    (ein : Fin (2 ^ d + 3 * d - 2) ≃ (({k : Fin d // k ≠ i0} → Fin 2) × Fin 2) ⊕ (({k : Fin d // k ≠ i0} × Fin 2) ⊕ Fin d)),
    let TI := {k : Fin d // k ≠ i0};
    let Eta := TI → Fin 2;
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i0;
    let pre : TI → ℕ := fun k => ∏ k' ∈ (Finset.univ.filter (fun k' : TI => k'.1 < k.1)), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k'.1;
    let dec : ℕ → (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1) :=
      fun i k => ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1, Nat.mod_lt _ (Nat.two_pow_pos (ell k.1))⟩;
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1;
    let cell : (b : Fin Kp) → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩;
    let Rfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → (Fin d → ℝ) → ℝ :=
      fun ab x => ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) * max (((ab k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0;
    let mfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x =>
        ∑ k : TI, (|c (cell b ab)| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) *
          max (((ab k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0;
    let qfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x =>
        (2 * |c (cell b ab)| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) *
          max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0 / 2 - |x i0 - (((b : ℕ) : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0|);
    let chi : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Eta :=
      fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩;
    let St := (Fin d → ℝ) → Eta → ℝ;
    let reset : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → St :=
      fun P ab x eta =>
        if h : ∀ k : TI, eta k = chi ab k then min (P x eta) (Rfun ab x) else P x eta;
    let insP : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → St :=
      fun P ab b x eta =>
        if h : ∀ k : TI, eta k = chi ab k then
          (if 0 ≤ c (cell b ab) then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
        else P x eta;
    
    
    
    
    
    
    
    
    let insN : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → St :=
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
    ∃ (blkR : (i : Fin Nblk) → Fin 2 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
      (blkI : (i : Fin Nblk) → Fin Kp → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
      (e : Fin Sd ≃ (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d)
      (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdim0 : Theta.dim 0 = Sd) (hdimout : Theta.dim (Theta.depth + 1) = Sd),
      let embed : (Fin d → ℝ) → Fin Sd → ℝ :=
        fun x i =>
          (match e i with
            | Sum.inl _ => 0
            | Sum.inr (Sum.inl _) => 0
            | Sum.inr (Sum.inr k) => x k);
      let coefIdx : Eta → Fin 2 → Fin Sd := fun eta sigma => e.symm (Sum.inl (eta, sigma));
      let geoIdx : TI → Fin 2 → Fin Sd := fun k gamma => e.symm (Sum.inr (Sum.inl (k, gamma)));
      let coordIdx : Fin d → Fin Sd := fun k => e.symm (Sum.inr (Sum.inr k));
      let L : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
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
          x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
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
          x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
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
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (eta : Eta) (sigma : Fin 2),
          evalT (embed x) (coefIdx eta sigma) =
            (if (sigma : ℕ) = 0 then Pterm x eta else Nterm x eta)) ∧
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k : Fin d, evalT (embed x) (coordIdx k) = x k) ∧
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (k : TI) (gamma : Fin 2),
          evalT (embed x) (geoIdx k gamma) = 0) ∧
      (∀ (L' : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN), L' <+: L → ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
          let u' : Fin Sd → ℝ :=
            L'.foldl
              (fun (u : Fin Sd → ℝ) (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) =>
                (if h : Th.dim 0 = Sd ∧ Th.dim (Th.depth + 1) = Sd then
                  (fun iF : Fin Sd =>
                    Th.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
                else u))
              (embed x);
          (∀ (eta : Eta) (sigma : Fin 2), 0 ≤ u' (coefIdx eta sigma)) ∧
            (∀ k : Fin d, u' (coordIdx k) = x k) ∧
              (∀ (k : TI) (gamma : Fin 2), u' (geoIdx k gamma) = 0)) ∧
      (∀ i sigma, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct (blkR i sigma) ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2)) ∧
      (∀ i b, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct (blkI i b) ≤ Real.sqrt (1 + 4 * (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) ^ 2 + ∑ k : TI, (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ (L.map PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct).prod ∧ e = ein) ∧
(∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ (k : Fin d)
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d) < (k : Fin d)), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    ∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((((i : ℕ) / pre k) % K k) * pre k)) ∧
(∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    let TB := (k : TI) → Fin (K k)
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % K k,
        Nat.mod_lt _ (by show (0 : ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1; dsimp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let chi : TB → (k : TI) → Fin 2 := fun ab k =>
      ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num : (0 : ℕ) < 2)⟩
    let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
    (∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k)) →
      ∀ i : Fin Nblk, first i ↔ ∀ (j : ℕ), j < (i : ℕ) → chi (dec j) ≠ chi (dec (i : ℕ))) := by
  /- @proof-region region.target-node.session.40a7708cd005e896 begin -/
  have native_cross_statopia_math_node_1318490083_25ca0857 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    (∀ i i' : ℕ, i < Nblk → i' < Nblk → i < i' →
      ∃ r : TI, (dec i r : ℕ) < (dec i' r : ℕ)) := statopia_math_node_1697526779_66a5f775.2.2.2.2.2.2.1
  have native_cross_statopia_math_node_686620753_29e3d6fb : (∀ (c t h : ℝ), 0 ≤ c → 0 < h →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = 2) (h3 : Θ.dim 3 = 2)
          (hout : Θ.dim (Θ.depth + 1) = 2),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 5) ∧
            (∀ (H z : ℝ), 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
              (fun i : Fin 2 =>
                  Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then H else z)
                    (Fin.cast hout.symm i)) =
                fun i : Fin 2 =>
                  if (i : ℕ) = 0 then max H (c * max 0 (h / 2 - |z - t|)) else z) ∧
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + c ^ 2)) ∧
      (∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ), 0 ≤ B → (∀ k, α k < β k) →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1) (h3 : Θ.dim 3 = n + 1)
          (hout : Θ.dim (Θ.depth + 1) = n + 1),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 2) ∧
            (∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H → H ≤ B →
                (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin (n + 1) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
                  (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤
                Real.sqrt (1 + ∑ k : Fin n, (B / (β k - α k)) ^ 2)) ∧
      (∀ (n : ℕ) (c t h : ℝ) (M α β : Fin n → ℝ), 0 ≤ c → 0 < h → (∀ k, α k < β k) →
        (∀ k, 0 ≤ M k) →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 2) (h3 : Θ.dim 3 = n + 2)
          (hout : Θ.dim (Θ.depth + 1) = n + 2),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 4) ∧
            (∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → y ∈ Set.Icc (0 : ℝ) 1 →
                (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin (n + 2) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                        (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
                  (max H
                    (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0))
                  (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) ∧
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤
                Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2)) := statopia_math_node_1820379602_feaff62a.2.2.2
  have native_cross_statopia_math_node_1793130427_6f2913ac : ∀ (S : ℕ) (Θ0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hle : Θ0.dim 0 ≤ S) (hd : Θ0.depth = 2)
    (hdim : Θ0.dim 0 = Θ0.dim (Θ0.depth + 1))
    (hw : ∀ j, j ≤ 3 → Θ0.dim j ≤ S)
    (g : Fin S ≃ Fin (Θ0.dim 0) ⊕ Fin (S - Θ0.dim 0)),
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (depth_eq : Θ.depth = 2) (dim0_eq : Θ.dim 0 = S)
      (dim1_eq : Θ.dim 1 = Θ0.dim 1 + (S - Θ0.dim 0))
      (dim2_eq : Θ.dim 2 = Θ0.dim 2 + (S - Θ0.dim 0))
      (dim3_eq : Θ.dim 3 = S),
      (∀ (u : Fin S → ℝ), (∀ r : Fin (S - Θ0.dim 0), 0 ≤ u (g.symm (Sum.inr r))) →
        (∀ j : Fin (Θ0.dim 0),
          Θ.eval (fun k => u (Fin.cast dim0_eq k))
              (Fin.cast (by rw [depth_eq]; exact dim3_eq.symm) (g.symm (Sum.inl j)))
            = Θ0.eval (fun k => u (g.symm (Sum.inl k))) (Fin.cast hdim j)) ∧
        (∀ r : Fin (S - Θ0.dim 0),
          Θ.eval (fun k => u (Fin.cast dim0_eq k))
              (Fin.cast (by rw [depth_eq]; exact dim3_eq.symm) (g.symm (Sum.inr r)))
            = u (g.symm (Sum.inr r)))) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ0) := statopia_math_node_2905793275_99f0cb11.2.1
  have native_cross_statopia_math_node_2413601690_d3070dfa : ∀ (S W : ℕ) (hSW : S ≤ W) (Adm : (Fin S → ℝ) → Prop) (L : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), Th.depth = 2)
    (hin : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), Th.dim 0 = S)
    (hout : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), Th.dim (Th.depth + 1) = S)
    (hwidth : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), ∀ j : ℕ, j ≤ 3 → Th.dim j ≤ W)
    (hnonneg : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), ∀ u : Fin S → ℝ, Adm u → ∀ i : Fin S,
      0 ≤ Th.eval (fun k => u (Fin.cast (hin Th hTh) k)) (Fin.cast (hout Th hTh).symm i))
    (hAdm : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), ∀ u : Fin S → ℝ, Adm u →
      Adm (fun i : Fin S =>
        Th.eval (fun k => u (Fin.cast (hin Th hTh) k)) (Fin.cast (hout Th hTh).symm i))),
    ∃ Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN, ∃ hdin : Th.dim 0 = S, ∃ hdout : Th.dim (Th.depth + 1) = S,
      Th.depth = 2 * L.length ∧
      (∀ j : ℕ, j ≤ Th.depth + 1 → Th.dim j ≤ W) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Th ≤ (L.map PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct).prod ∧
      ∀ u : Fin S → ℝ, Adm u → ∀ i : Fin S,
        Th.eval (fun k => u (Fin.cast hdin k)) (Fin.cast hdout.symm i) =
          L.foldl
            (fun v (Th0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) =>
              if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then
                (fun iF : Fin S =>
                  Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
              else v) u i := statopia_math_node_2905793275_99f0cb11.2.2.1
  have native_cross_statopia_math_node_273458687_bf76cead : ∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
    (hB : 0 ≤ B) (hαβ : ∀ k, α k < β k),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1)
      (h3 : Θ.dim 3 = n + 1) (hout : Θ.dim (Θ.depth + 1) = n + 1),
      (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 2) ∧
      (∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H →
        (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
        (fun i : Fin (n + 1) =>
          Θ.eval (fun j : Fin (Θ.dim 0) =>
              @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
            (Fin.cast hout.symm i)) =
          @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
            (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + ∑ k : Fin n, (B / (β k - α k)) ^ 2) := statopia_math_node_2905793275_99f0cb11.2.2.2
  have native_cross_statopia_math_node_3282265903_5bbbd0b6 : ∀ (d : ℕ) (hd : 2 ≤ d) (ell : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k), |c a| ≤ A)
    (i0 : Fin d) (hi0 : (i0 : ℕ) = 0),
    let TI := {k : Fin d // k ≠ i0};
    let Eta := TI → Fin 2;
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i0;
    let pre : TI → ℕ :=
      fun k => ∏ k' ∈ (Finset.univ.filter (fun k' : TI => k'.1 < k.1)), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k'.1;
    let dec : ℕ → (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1) :=
      fun i k => ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1, Nat.mod_lt _ (Nat.two_pow_pos (ell k.1))⟩;
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1;
    let cell : (b : Fin Kp) → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) →
        ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩;
    let Rfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → (Fin d → ℝ) → ℝ :=
      fun ab x => ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) * max (((ab k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0;
    let mfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x => ∑ k : TI,
        (|c (cell b ab)| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) * max (((ab k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0;
    let qfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x => (2 * |c (cell b ab)| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) *
        max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0 / 2 - |x i0 - (((b : ℕ) : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0|);
    let chi : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Eta :=
      fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩;
    let St := (Fin d → ℝ) → Eta → ℝ;
    let reset : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → St :=
      fun P ab x eta =>
        if h : ∀ k : TI, eta k = chi ab k then min (P x eta) (Rfun ab x) else P x eta;
    let insP : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → St :=
      fun P ab b x eta =>
        if h : ∀ k : TI, eta k = chi ab k then
          (if 0 ≤ c (cell b ab) then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
        else P x eta;
    let insN : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → St :=
      fun N ab b x eta =>
        if h : ∀ k : TI, eta k = chi ab k then
          (if c (cell b ab) < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta)
        else N x eta;
    let init : St × St := (fun _ _ => 0, fun _ _ => 0);
    let ops : List (ℕ × Option (Fin Kp)) :=
      (List.range Nblk).flatMap (fun i =>
        (i, (none : Option (Fin Kp))) :: (List.finRange Kp).map (fun b => (i, some b)));
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St :=
      fun st p => (match p.2 with
        | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
        | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b));
    let Pterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).1;
    let Nterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).2;
    let Sd : ℕ := 2 ^ d + 3 * d - 2;
    ∀ (blkR : (i : Fin Nblk) → Fin 2 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (blkI : (i : Fin Nblk) → Fin Kp → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
      (e : Fin Sd ≃ (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d),
      let embed : (Fin d → ℝ) → Fin Sd → ℝ :=
        fun x i => (match e i with
          | Sum.inl _ => 0
          | Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr k) => x k);
      let coefIdx : Eta → Fin 2 → Fin Sd := fun eta sigma => e.symm (Sum.inl (eta, sigma));
      let geoIdx : TI → Fin 2 → Fin Sd := fun k gamma => e.symm (Sum.inr (Sum.inl (k, gamma)));
      let coordIdx : Fin d → Fin Sd := fun k => e.symm (Sum.inr (Sum.inr k));
      let L : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN := (List.finRange Nblk).flatMap (fun (i : Fin Nblk) =>
        (if h : ¬ ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2 then [blkR i 0, blkR i 1] else []) ++
          (List.finRange Kp).map (fun (b : Fin Kp) => blkI i b));
      (∀ (i : Fin Nblk) (sigma : Fin 2),
          (blkR i sigma).depth = 2 ∧ (blkR i sigma).dim 0 = Sd ∧
            (blkR i sigma).dim ((blkR i sigma).depth + 1) = Sd ∧
            ∀ j : ℕ, j ≤ 3 → (blkR i sigma).dim j ≤ Sd + d + 1) →
      (∀ (i : Fin Nblk) (b : Fin Kp),
          (blkI i b).depth = 2 ∧ (blkI i b).dim 0 = Sd ∧
            (blkI i b).dim ((blkI i b).depth + 1) = Sd ∧
            ∀ j : ℕ, j ≤ 3 → (blkI i b).dim j ≤ Sd + d + 1) →
      (∀ (i : Fin Nblk) (sigma : Fin 2) (h0 : (blkR i sigma).dim 0 = Sd)
          (hout : (blkR i sigma).dim ((blkR i sigma).depth + 1) = Sd)
          (x : Fin d → ℝ) (u : Fin Sd → ℝ),
          x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
          (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
          (∀ k : Fin d, u (coordIdx k) = x k) →
          (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
          (∀ (eta : Eta) (sigma' : Fin 2),
            (eta = chi (dec (i : ℕ)) ∧ sigma' = sigma →
              (blkR i sigma).eval (fun j => u (Fin.cast h0 j))
                  (Fin.cast hout.symm (coefIdx eta sigma')) =
                min (u (coefIdx eta sigma')) (Rfun (dec (i : ℕ)) x)) ∧
            (¬ (eta = chi (dec (i : ℕ)) ∧ sigma' = sigma) →
              (blkR i sigma).eval (fun j => u (Fin.cast h0 j))
                  (Fin.cast hout.symm (coefIdx eta sigma')) =
                u (coefIdx eta sigma'))) ∧
          (∀ k : Fin d,
            (blkR i sigma).eval (fun j => u (Fin.cast h0 j))
                (Fin.cast hout.symm (coordIdx k)) = x k) ∧
          (∀ (k : TI) (gamma : Fin 2),
            (blkR i sigma).eval (fun j => u (Fin.cast h0 j))
                (Fin.cast hout.symm (geoIdx k gamma)) = 0)) →
      (∀ (i : Fin Nblk) (b : Fin Kp) (h0 : (blkI i b).dim 0 = Sd)
          (hout : (blkI i b).dim ((blkI i b).depth + 1) = Sd)
          (x : Fin d → ℝ) (u : Fin Sd → ℝ),
          x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
          (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
          (∀ k : Fin d, u (coordIdx k) = x k) →
          (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
          (∀ (eta : Eta) (sigma' : Fin 2),
            (((eta = chi (dec (i : ℕ)) ∧ 0 ≤ c (cell b (dec (i : ℕ))) ∧
                sigma' = (0 : Fin 2)) ∨
              (eta = chi (dec (i : ℕ)) ∧ c (cell b (dec (i : ℕ))) < 0 ∧
                sigma' = (1 : Fin 2))) →
              (blkI i b).eval (fun j => u (Fin.cast h0 j))
                  (Fin.cast hout.symm (coefIdx eta sigma')) =
                max (u (coefIdx eta sigma'))
                  (qfun (dec (i : ℕ)) b x - mfun (dec (i : ℕ)) b x)) ∧
            (¬ ((eta = chi (dec (i : ℕ)) ∧ 0 ≤ c (cell b (dec (i : ℕ))) ∧
                  sigma' = (0 : Fin 2)) ∨
                (eta = chi (dec (i : ℕ)) ∧ c (cell b (dec (i : ℕ))) < 0 ∧
                  sigma' = (1 : Fin 2))) →
              (blkI i b).eval (fun j => u (Fin.cast h0 j))
                  (Fin.cast hout.symm (coefIdx eta sigma')) =
                u (coefIdx eta sigma'))) ∧
          (∀ k : Fin d,
            (blkI i b).eval (fun j => u (Fin.cast h0 j))
                (Fin.cast hout.symm (coordIdx k)) = x k) ∧
          (∀ (k : TI) (gamma : Fin 2),
            (blkI i b).eval (fun j => u (Fin.cast h0 j))
                (Fin.cast hout.symm (geoIdx k gamma)) = 0)) →
      ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (eta : Eta) (sigma : Fin 2),
        List.foldl (fun (u : Fin Sd → ℝ) (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) =>
            (if h : Th.dim 0 = Sd ∧ Th.dim (Th.depth + 1) = Sd then
              (fun iF : Fin Sd => Th.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
            else u)) (embed x) L (coefIdx eta sigma) =
          (if (sigma : ℕ) = 0 then Pterm x eta else Nterm x eta) := by
    intro d hd ell c A hA hc i0 hi0
    have hc0 : i0 = (⟨0, by omega⟩ : Fin d) := by
      apply Fin.ext
      simpa using hi0
    rw [hc0]
    intro TI Eta Kp pre dec Nblk cell Rfun mfun qfun chi St reset insP insN init ops oneStep Pterm Nterm Sd
    intro blkR blkI e
    intro embed coefIdx geoIdx coordIdx L
    intro hbdR hbdI hbsR hbsI
    intro x hx eta sigma
    let F : (Fin Sd → ℝ) → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN → (Fin Sd → ℝ) := fun u Th =>
      if h : Th.dim 0 = Sd ∧ Th.dim (Th.depth + 1) = Sd then
        (fun iF : Fin Sd => Th.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
      else u
    have foldl_append : ∀ (l₁ l₂ : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (b : Fin Sd → ℝ),
        (l₁ ++ l₂).foldl F b = l₂.foldl F (l₁.foldl F b) := by
      intro l₁ l₂ b
      induction l₁ generalizing b with
      | nil => rfl
      | cons a t ih => exact ih (F b a)
    have foldl_map' : ∀ (l : List (Fin Nblk)) (g : Fin Nblk → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (b : Fin Sd → ℝ),
        (l.map g).foldl F b = l.foldl (fun b a => F b (g a)) b := by
      intro l g b
      induction l generalizing b with
      | nil => rfl
      | cons a t ih => exact ih (F b (g a))
    have flatMap_cons' : ∀ (a : Fin Nblk) (t : List (Fin Nblk)) (g : Fin Nblk → List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN),
        (a :: t).flatMap g = g a ++ t.flatMap g := fun a t g => rfl
    have foldl_flatMap' : ∀ (l : List (Fin Nblk)) (g : Fin Nblk → List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (b : Fin Sd → ℝ),
        (l.flatMap g).foldl F b = l.foldl (fun b a => (g a).foldl F b) b := by
      intro l g b
      induction l generalizing b with
      | nil => rfl
      | cons a t ih =>
          rw [flatMap_cons' a t g, foldl_append]
          exact ih _
    have F_eval : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (u : Fin Sd → ℝ)
        (h0 : Th.dim 0 = Sd) (hout : Th.dim (Th.depth + 1) = Sd),
        F u Th = fun iF => Th.eval (fun k => u (Fin.cast h0 k)) (Fin.cast hout.symm iF) := by
      intro Th u h0 hout
      simp only [F]
      rw [dif_pos (show Th.dim 0 = Sd ∧ Th.dim (Th.depth + 1) = Sd from ⟨h0, hout⟩)]
    have hR_apply : ∀ (i : Fin Nblk) (sigma : Fin 2) (x : Fin d → ℝ) (u : Fin Sd → ℝ),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
        (∀ (eta : Eta) (sigma' : Fin 2),
          (F u (blkR i sigma)) (coefIdx eta sigma') =
            (if (eta = chi (dec (i : ℕ)) ∧ sigma' = sigma) then
              min (u (coefIdx eta sigma')) (Rfun (dec (i : ℕ)) x)
            else u (coefIdx eta sigma'))) ∧
        (∀ k : Fin d, (F u (blkR i sigma)) (coordIdx k) = x k) ∧
        (∀ (k : TI) (gamma : Fin 2), (F u (blkR i sigma)) (geoIdx k gamma) = 0) := by
      intro i sigma x u hx hnn hcoord hgeo
      have hh0 : (blkR i sigma).dim 0 = Sd := (hbdR i sigma).2.1
      have hhout : (blkR i sigma).dim ((blkR i sigma).depth + 1) = Sd := (hbdR i sigma).2.2.1
      have hspec := hbsR i sigma hh0 hhout x u hx hnn hcoord hgeo
      refine ⟨?_, ?_, ?_⟩
      · intro eta sigma'
        rw [F_eval (blkR i sigma) u hh0 hhout]
        by_cases hc : (eta = chi (dec (i : ℕ)) ∧ sigma' = sigma)
        · rw [if_pos hc]; exact (hspec.1 eta sigma').1 hc
        · rw [if_neg hc]; exact (hspec.1 eta sigma').2 hc
      · intro k
        rw [F_eval (blkR i sigma) u hh0 hhout]
        exact hspec.2.1 k
      · intro k gamma
        rw [F_eval (blkR i sigma) u hh0 hhout]
        exact hspec.2.2 k gamma
    have hI_apply : ∀ (i : Fin Nblk) (b : Fin Kp) (x : Fin d → ℝ) (u : Fin Sd → ℝ),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
        (∀ (eta : Eta) (sigma' : Fin 2),
          (F u (blkI i b)) (coefIdx eta sigma') =
            (if ((eta = chi (dec (i : ℕ)) ∧ 0 ≤ c (cell b (dec (i : ℕ))) ∧ sigma' = (0 : Fin 2)) ∨
                 (eta = chi (dec (i : ℕ)) ∧ c (cell b (dec (i : ℕ))) < 0 ∧ sigma' = (1 : Fin 2))) then
              max (u (coefIdx eta sigma')) (qfun (dec (i : ℕ)) b x - mfun (dec (i : ℕ)) b x)
            else u (coefIdx eta sigma'))) ∧
        (∀ k : Fin d, (F u (blkI i b)) (coordIdx k) = x k) ∧
        (∀ (k : TI) (gamma : Fin 2), (F u (blkI i b)) (geoIdx k gamma) = 0) := by
      intro i b x u hx hnn hcoord hgeo
      have hh0 : (blkI i b).dim 0 = Sd := (hbdI i b).2.1
      have hhout : (blkI i b).dim ((blkI i b).depth + 1) = Sd := (hbdI i b).2.2.1
      have hspec := hbsI i b hh0 hhout x u hx hnn hcoord hgeo
      refine ⟨?_, ?_, ?_⟩
      · intro eta sigma'
        rw [F_eval (blkI i b) u hh0 hhout]
        by_cases hc : ((eta = chi (dec (i : ℕ)) ∧ 0 ≤ c (cell b (dec (i : ℕ))) ∧ sigma' = (0 : Fin 2)) ∨
                 (eta = chi (dec (i : ℕ)) ∧ c (cell b (dec (i : ℕ))) < 0 ∧ sigma' = (1 : Fin 2)))
        · rw [if_pos hc]; exact (hspec.1 eta sigma').1 hc
        · rw [if_neg hc]; exact (hspec.1 eta sigma').2 hc
      · intro k
        rw [F_eval (blkI i b) u hh0 hhout]
        exact hspec.2.1 k
      · intro k gamma
        rw [F_eval (blkI i b) u hh0 hhout]
        exact hspec.2.2 k gamma
    have mesh_pos : ∀ (k : Fin d), (0 : ℝ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k := by
      intro k
      have hk : (0 : ℝ) < ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k : ℕ) : ℝ) := by
        show (0 : ℝ) < ((2 ^ ell k : ℕ) : ℝ)
        exact_mod_cast Nat.two_pow_pos (ell k)
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh]
      exact inv_pos.mpr hk
    have Rfun_nonneg : ∀ (ab : (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) (y : Fin d → ℝ), 0 ≤ Rfun ab y := by
      intro ab y
      simp only [Rfun]
      apply Finset.sum_nonneg
      intro k _
      exact mul_nonneg (div_nonneg hA (le_of_lt (mesh_pos k.1))) (le_max_right _ _)
    have foldl_congr' : ∀ (l : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (b : Fin Sd → ℝ) (g : (Fin Sd → ℝ) → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN → (Fin Sd → ℝ)),
        (∀ (b : Fin Sd → ℝ) (a : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN), g b a = F b a) → l.foldl g b = l.foldl F b := by
      intro l b g hg
      induction l generalizing b with
      | nil => rfl
      | cons a t ih =>
        show t.foldl g (g b a) = t.foldl F (F b a)
        rw [hg b a]
        exact ih (F b a)
    have foldl_append_op : ∀ (l₁ l₂ : List (ℕ × Option (Fin Kp))) (b : St × St),
        (l₁ ++ l₂).foldl oneStep b = l₂.foldl oneStep (l₁.foldl oneStep b) := by
      intro l₁ l₂ b
      induction l₁ generalizing b with
      | nil => rfl
      | cons a t ih => exact ih (oneStep b a)
    have foldl_flatMap_op : ∀ (l : List ℕ) (g : ℕ → List (ℕ × Option (Fin Kp))) (b : St × St),
        (l.flatMap g).foldl oneStep b = l.foldl (fun b a => (g a).foldl oneStep b) b := by
      intro l g b
      induction l generalizing b with
      | nil => rfl
      | cons a t ih =>
          rw [show (a :: t).flatMap g = g a ++ t.flatMap g from rfl, foldl_append_op]
          exact ih _
    have skip_parity : ∀ (i : ℕ), i < Nblk → (∀ k : TI, (dec i k : ℕ) < 2) →
        ∀ (i' : ℕ), i' < i → chi (dec i') ≠ chi (dec i) := by
      intro i hiN hskip i' hi'i hcontra
      have hi'N : i' < Nblk := lt_trans hi'i hiN
      have hsep := (native_cross_statopia_math_node_1318490083_25ca0857 d hd ell) i' i hi'N hiN hi'i
      obtain ⟨r, hr⟩ := hsep
      have hr' : (dec i' r : ℕ) < (dec i r : ℕ) := hr
      have hri : (dec i r : ℕ) < 2 := hskip r
      have hle : (dec i r : ℕ) ≤ 1 := Nat.lt_succ_iff.mp hri
      have hbne : (dec i r : ℕ) ≠ 0 := fun hc => Nat.not_lt_zero _ (hc ▸ hr')
      have h1 : (dec i r : ℕ) = 1 := le_antisymm hle (show (1:ℕ) ≤ (dec i r : ℕ) from Nat.pos_of_ne_zero hbne)
      have h0 : (dec i' r : ℕ) = 0 := Nat.lt_one_iff.mp (h1 ▸ hr')
      have hv : ((dec i' r : ℕ)) % 2 = ((dec i r : ℕ)) % 2 := congrArg Fin.val (congrFun hcontra r)
      rw [h0, h1] at hv
      exact absurd hv (by norm_num)
    let gL : Fin Nblk → List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN := fun i =>
      (if h : ¬ ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2 then [blkR i 0, blkR i 1] else []) ++
        (List.finRange Kp).map (fun b => blkI i b)
    have hL : L = (List.finRange Nblk).flatMap gL := rfl
    let gO : ℕ → List (ℕ × Option (Fin Kp)) := fun i =>
      (i, (none : Option (Fin Kp))) :: (List.finRange Kp).map (fun b => (i, some b))
    have hops : ops = (List.range Nblk).flatMap gO := rfl
    have foldl_congr_op : ∀ (l : List (ℕ × Option (Fin Kp))) (b : St × St)
        (g : St × St → (ℕ × Option (Fin Kp)) → St × St),
        (∀ (b : St × St) (a : ℕ × Option (Fin Kp)), g b a = oneStep b a) →
        l.foldl g b = l.foldl oneStep b := by
      intro l b g hg
      induction l generalizing b with
      | nil => rfl
      | cons a t ih =>
        show t.foldl g (g b a) = t.foldl oneStep (oneStep b a)
        rw [hg b a]
        exact ih (oneStep b a)
    have reset_noop : ∀ (P : St) (ab : (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) (y : Fin d → ℝ),
        P y (chi ab) = 0 → reset P ab y = P y := by
      intro P ab y hP
      funext eta
      simp only [reset]
      split_ifs with h
      · have heta : eta = chi ab := funext h
        rw [heta, hP]
        exact min_eq_left (Rfun_nonneg ab y)
      · rfl
    have hR_nonneg : ∀ (i : Fin Nblk) (sigma : Fin 2) (x : Fin d → ℝ) (u : Fin Sd → ℝ),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
        ∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ (F u (blkR i sigma)) (coefIdx eta sigma') := by
      intro i sigma x u hx hnn hcoord hgeo eta sigma'
      have h := (hR_apply i sigma x u hx hnn hcoord hgeo).1 eta sigma'
      rw [h]
      by_cases hc : (eta = chi (dec (i : ℕ)) ∧ sigma' = sigma)
      · rw [if_pos hc]
        exact le_min (hnn eta sigma') (Rfun_nonneg (dec (i : ℕ)) x)
      · rw [if_neg hc]
        exact hnn eta sigma'
    have hI_nonneg : ∀ (i : Fin Nblk) (b : Fin Kp) (x : Fin d → ℝ) (u : Fin Sd → ℝ),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
        ∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ (F u (blkI i b)) (coefIdx eta sigma') := by
      intro i b x u hx hnn hcoord hgeo eta sigma'
      have h := (hI_apply i b x u hx hnn hcoord hgeo).1 eta sigma'
      rw [h]
      by_cases hc : ((eta = chi (dec (i : ℕ)) ∧ 0 ≤ c (cell b (dec (i : ℕ))) ∧ sigma' = (0 : Fin 2)) ∨
               (eta = chi (dec (i : ℕ)) ∧ c (cell b (dec (i : ℕ))) < 0 ∧ sigma' = (1 : Fin 2)))
      · rw [if_pos hc]
        exact le_trans (hnn eta sigma') (le_max_left _ _)
      · rw [if_neg hc]
        exact hnn eta sigma'
    have reset_untouched : ∀ (P : St) (ab : (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) (y : Fin d → ℝ)
        (eta : Eta), ¬ (∀ k : TI, eta k = chi ab k) → reset P ab y eta = P y eta := by
      intro P ab y eta h
      simp only [reset]
      rw [dif_neg h]
    have insP_untouched : ∀ (P : St) (ab : (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) (b : Fin Kp)
        (y : Fin d → ℝ) (eta : Eta), ¬ (∀ k : TI, eta k = chi ab k) →
        insP P ab b y eta = P y eta := by
      intro P ab b y eta h
      simp only [insP]
      rw [dif_neg h]
    have insN_untouched : ∀ (N : St) (ab : (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) (b : Fin Kp)
        (y : Fin d → ℝ) (eta : Eta), ¬ (∀ k : TI, eta k = chi ab k) →
        insN N ab b y eta = N y eta := by
      intro N ab b y eta h
      simp only [insN]
      rw [dif_neg h]
    have gO_fold : ∀ (i : ℕ) (st : St × St),
        (gO i).foldl oneStep st =
          ((List.finRange Kp).map (fun b => (i, some b))).foldl oneStep (oneStep st (i, none)) := by
      intro i st
      show ((i, none) :: (List.finRange Kp).map (fun b => (i, some b))).foldl oneStep st =
        ((List.finRange Kp).map (fun b => (i, some b))).foldl oneStep (oneStep st (i, none))
      rfl
    have gL_fold : ∀ (i : Fin Nblk) (u : Fin Sd → ℝ),
        (gL i).foldl F u =
          ((List.finRange Kp).map (fun b => blkI i b)).foldl F
            ((if h : ¬ ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2 then [blkR i 0, blkR i 1] else []).foldl F u) := by
      intro i u
      show ((if h : ¬ ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2 then [blkR i 0, blkR i 1] else []) ++
          (List.finRange Kp).map (fun b => blkI i b)).foldl F u =
        ((List.finRange Kp).map (fun b => blkI i b)).foldl F
          ((if h : ¬ ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2 then [blkR i 0, blkR i 1] else []).foldl F u)
      rw [foldl_append]
    have hLfold : L.foldl F (embed x) =
        (List.finRange Nblk).foldl (fun b i => (gL i).foldl F b) (embed x) := by
      rw [hL]
      rw [foldl_flatMap']
    have hopsfold : ops.foldl oneStep init =
        (List.range Nblk).foldl (fun st i => (gO i).foldl oneStep st) init := by
      rw [hops]
      rw [foldl_flatMap_op]
    have reset_chi : ∀ (P : St) (ab : (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) (y : Fin d → ℝ),
        reset P ab y (chi ab) = min (P y (chi ab)) (Rfun ab y) := by
      intro P ab y
      simp only [reset]
      rw [dif_pos (fun _ => True.intro)]
    have insP_chi : ∀ (P : St) (ab : (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) (b : Fin Kp) (y : Fin d → ℝ),
        insP P ab b y (chi ab) =
          (if 0 ≤ c (cell b ab) then max (P y (chi ab)) (qfun ab b y - mfun ab b y) else P y (chi ab)) := by
      intro P ab b y
      simp only [insP]
      rw [dif_pos (fun _ => True.intro)]
    have insN_chi : ∀ (N : St) (ab : (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) (b : Fin Kp) (y : Fin d → ℝ),
        insN N ab b y (chi ab) =
          (if c (cell b ab) < 0 then max (N y (chi ab)) (qfun ab b y - mfun ab b y) else N y (chi ab)) := by
      intro N ab b y
      simp only [insN]
      rw [dif_pos (fun _ => True.intro)]
    have embed_coef : ∀ (eta : Eta) (sigma : Fin 2), (embed x) (coefIdx eta sigma) = 0 := by
      intro eta sigma
      simp only [embed, coefIdx, Equiv.apply_symm_apply]
    have embed_coord : ∀ (k : Fin d), (embed x) (coordIdx k) = x k := by
      intro k
      simp only [embed, coordIdx, Equiv.apply_symm_apply]
    have embed_geo : ∀ (k : TI) (gamma : Fin 2), (embed x) (geoIdx k gamma) = 0 := by
      intro k gamma
      simp only [embed, geoIdx, Equiv.apply_symm_apply]
    have init_match : ∀ (eta : Eta) (sigma : Fin 2),
        (embed x) (coefIdx eta sigma) = (if (sigma : ℕ) = 0 then init.1 x eta else init.2 x eta) := by
      intro eta sigma
      rw [embed_coef]
      have h1 : init.1 x eta = 0 := by simp only [init]
      have h2 : init.2 x eta = 0 := by simp only [init]
      rw [h1, h2]
      split_ifs <;> rfl
    have blkR_pair_adm : ∀ (i : Fin Nblk) (x : Fin d → ℝ) (u : Fin Sd → ℝ),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ (e : Eta) (s : Fin 2), 0 ≤ u (coefIdx e s)) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (g : Fin 2), u (geoIdx k g) = 0) →
        (∀ (e : Eta) (s : Fin 2), 0 ≤ (F (F u (blkR i 0)) (blkR i 1)) (coefIdx e s)) ∧
        (∀ k : Fin d, (F (F u (blkR i 0)) (blkR i 1)) (coordIdx k) = x k) ∧
        (∀ (k : TI) (g : Fin 2), (F (F u (blkR i 0)) (blkR i 1)) (geoIdx k g) = 0) := by
      intro i x u hx hnn hcoord hgeo
      have hR0 := hR_apply i 0 x u hx hnn hcoord hgeo
      have hnn0 : ∀ (e : Eta) (s : Fin 2), 0 ≤ (F u (blkR i 0)) (coefIdx e s) :=
        hR_nonneg i 0 x u hx hnn hcoord hgeo
      have hR1 := hR_apply i 1 x (F u (blkR i 0)) hx hnn0 hR0.2.1 hR0.2.2
      have hnn1 : ∀ (e : Eta) (s : Fin 2), 0 ≤ (F (F u (blkR i 0)) (blkR i 1)) (coefIdx e s) :=
        hR_nonneg i 1 x (F u (blkR i 0)) hx hnn0 hR0.2.1 hR0.2.2
      exact ⟨hnn1, hR1.2.1, hR1.2.2⟩
    have blkR_pair_match : ∀ (i : Fin Nblk) (x : Fin d → ℝ) (u : Fin Sd → ℝ) (P N : St),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ (eta0 : Eta) (s : Fin 2), 0 ≤ u (coefIdx eta0 s)) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (g : Fin 2), u (geoIdx k g) = 0) →
        (∀ eta0, u (coefIdx eta0 0) = P x eta0) →
        (∀ eta0, u (coefIdx eta0 1) = N x eta0) →
        (∀ eta0, (F (F u (blkR i 0)) (blkR i 1)) (coefIdx eta0 0) = reset P (dec (i : ℕ)) x eta0) ∧
        (∀ eta0, (F (F u (blkR i 0)) (blkR i 1)) (coefIdx eta0 1) = reset N (dec (i : ℕ)) x eta0) := by
      intro i x u P N hx hnn hcoord hgeo hP hN
      have hR0 := hR_apply i 0 x u hx hnn hcoord hgeo
      have hnn0 : ∀ (eta0 : Eta) (s : Fin 2), 0 ≤ (F u (blkR i 0)) (coefIdx eta0 s) :=
        hR_nonneg i 0 x u hx hnn hcoord hgeo
      have hR1 := hR_apply i 1 x (F u (blkR i 0)) hx hnn0 hR0.2.1 hR0.2.2
      refine ⟨?_, ?_⟩
      · intro eta0
        rw [hR1.1 eta0 0]
        rw [if_neg (by rintro ⟨_, h⟩; exact absurd h (by decide))]
        rw [hR0.1 eta0 0]
        by_cases hc : eta0 = chi (dec (i : ℕ))
        · rw [if_pos (show (eta0 = chi (dec (i : ℕ)) ∧ (0 : Fin 2) = (0 : Fin 2)) from ⟨hc, rfl⟩)]
          rw [hP eta0, hc, reset_chi]
        · rw [if_neg (by rintro ⟨h, _⟩; exact hc h)]
          rw [hP eta0, reset_untouched P (dec (i : ℕ)) x eta0 (fun h => hc (funext h))]
      · intro eta0
        rw [hR1.1 eta0 1]
        by_cases hc : eta0 = chi (dec (i : ℕ))
        · rw [if_pos (show (eta0 = chi (dec (i : ℕ)) ∧ (1 : Fin 2) = (1 : Fin 2)) from ⟨hc, rfl⟩)]
          rw [hR0.1 eta0 1]
          rw [if_neg (by rintro ⟨_, h⟩; exact absurd h (by decide))]
          rw [hN eta0, hc, reset_chi]
        · rw [if_neg (by rintro ⟨h, _⟩; exact hc h)]
          rw [hR0.1 eta0 1]
          rw [if_neg (by rintro ⟨_, h⟩; exact absurd h (by decide))]
          rw [hN eta0, reset_untouched N (dec (i : ℕ)) x eta0 (fun h => hc (funext h))]
    have blkI_match_zero : ∀ (i : Fin Nblk) (b : Fin Kp) (x : Fin d → ℝ) (u : Fin Sd → ℝ) (P N : St),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ (eta0 : Eta) (s : Fin 2), 0 ≤ u (coefIdx eta0 s)) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (g : Fin 2), u (geoIdx k g) = 0) →
        (∀ eta0, u (coefIdx eta0 0) = P x eta0) →
        (∀ eta0, u (coefIdx eta0 1) = N x eta0) →
        ∀ eta0, (F u (blkI i b)) (coefIdx eta0 0) = (insP P (dec (i : ℕ)) b) x eta0 := by
      intro i b x u P N hx hnn hcoord hgeo hP hN eta0
      have h := (hI_apply i b x u hx hnn hcoord hgeo).1 eta0 0
      rw [h]
      by_cases hc : eta0 = chi (dec (i : ℕ))
      · by_cases hs : 0 ≤ c (cell b (dec (i : ℕ)))
        · rw [if_pos (Or.inl ⟨hc, hs, rfl⟩)]
          rw [hP eta0, hc, insP_chi, if_pos hs]
        · rw [if_neg (by
            rintro (⟨_, h, _⟩ | ⟨_, _, h⟩)
            · exact hs h
            · exact absurd h (by decide))]
          rw [hP eta0, hc, insP_chi, if_neg hs]
      · rw [if_neg (by
          rintro (⟨h, _, _⟩ | ⟨h, _, _⟩)
          · exact hc h
          · exact hc h)]
        rw [hP eta0]
        rw [insP_untouched P (dec (i : ℕ)) b x eta0 (fun h => hc (funext h))]
    have blkI_match_one : ∀ (i : Fin Nblk) (b : Fin Kp) (x : Fin d → ℝ) (u : Fin Sd → ℝ) (P N : St),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ (eta0 : Eta) (s : Fin 2), 0 ≤ u (coefIdx eta0 s)) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (g : Fin 2), u (geoIdx k g) = 0) →
        (∀ eta0, u (coefIdx eta0 0) = P x eta0) →
        (∀ eta0, u (coefIdx eta0 1) = N x eta0) →
        ∀ eta0, (F u (blkI i b)) (coefIdx eta0 1) = (insN N (dec (i : ℕ)) b) x eta0 := by
      intro i b x u P N hx hnn hcoord hgeo hP hN eta0
      have h := (hI_apply i b x u hx hnn hcoord hgeo).1 eta0 1
      rw [h]
      by_cases hc : eta0 = chi (dec (i : ℕ))
      · by_cases hs : c (cell b (dec (i : ℕ))) < 0
        · rw [if_pos (Or.inr ⟨hc, hs, rfl⟩)]
          rw [hN eta0, hc, insN_chi, if_pos hs]
        · rw [if_neg (by
            rintro (⟨_, _, h⟩ | ⟨_, h, _⟩)
            · exact absurd h (by decide)
            · exact hs h)]
          rw [hN eta0, hc, insN_chi, if_neg hs]
      · rw [if_neg (by
          rintro (⟨h, _, _⟩ | ⟨h, _, _⟩)
          · exact hc h
          · exact hc h)]
        rw [hN eta0]
        rw [insN_untouched N (dec (i : ℕ)) b x eta0 (fun h => hc (funext h))]
    have insert_fold_match : ∀ (i : Fin Nblk) (x : Fin d → ℝ) (bs : List (Fin Kp))
        (u : Fin Sd → ℝ) (P N : St),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ (e : Eta) (s : Fin 2), 0 ≤ u (coefIdx e s)) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (g : Fin 2), u (geoIdx k g) = 0) →
        (∀ e, u (coefIdx e 0) = P x e) →
        (∀ e, u (coefIdx e 1) = N x e) →
        (∀ e, (bs.map (fun b => blkI i b)).foldl F u (coefIdx e 0) =
            (bs.foldl (fun P b => insP P (dec (i : ℕ)) b) P) x e) ∧
        (∀ e, (bs.map (fun b => blkI i b)).foldl F u (coefIdx e 1) =
            (bs.foldl (fun N b => insN N (dec (i : ℕ)) b) N) x e) := by
      intro i x bs
      induction bs with
      | nil =>
        intro u P N hx hnn hcoord hgeo hP hN
        exact ⟨hP, hN⟩
      | cons b bs ih =>
        intro u P N hx hnn hcoord hgeo hP hN
        have hP1 : ∀ e, (F u (blkI i b)) (coefIdx e 0) = (insP P (dec (i : ℕ)) b) x e :=
          blkI_match_zero i b x u P N hx hnn hcoord hgeo hP hN
        have hN1 : ∀ e, (F u (blkI i b)) (coefIdx e 1) = (insN N (dec (i : ℕ)) b) x e :=
          blkI_match_one i b x u P N hx hnn hcoord hgeo hP hN
        have hnn1 : ∀ (e : Eta) (s : Fin 2), 0 ≤ (F u (blkI i b)) (coefIdx e s) :=
          hI_nonneg i b x u hx hnn hcoord hgeo
        have hc1 : ∀ k : Fin d, (F u (blkI i b)) (coordIdx k) = x k :=
          (hI_apply i b x u hx hnn hcoord hgeo).2.1
        have hg1 : ∀ (k : TI) (g : Fin 2), (F u (blkI i b)) (geoIdx k g) = 0 :=
          (hI_apply i b x u hx hnn hcoord hgeo).2.2
        exact ih (F u (blkI i b)) (insP P (dec (i : ℕ)) b) (insN N (dec (i : ℕ)) b)
          hx hnn1 hc1 hg1 hP1 hN1
    have range_ofFn : ∀ (n : ℕ), List.ofFn (fun i : Fin n => (i : ℕ)) = List.range n := by
      intro n
      apply List.ext_getElem
      · simp
      · intro m h1 h2
        rw [List.getElem_ofFn]
        simp
    have op_fold_P : ∀ (i : ℕ) (bs : List (Fin Kp)) (st : St × St),
        (((bs.map (fun b => (i, some b))).foldl oneStep st).1) =
          bs.foldl (fun P b => insP P (dec i) b) st.1 := by
      intro i bs st
      induction bs generalizing st with
      | nil => rfl
      | cons b bs ih =>
        show (((bs.map (fun b' => (i, some b'))).foldl oneStep
            (oneStep st (i, some b))).1) =
          bs.foldl (fun P b' => insP P (dec i) b') (insP st.1 (dec i) b)
        rw [ih (oneStep st (i, some b))]
    have op_fold_N : ∀ (i : ℕ) (bs : List (Fin Kp)) (st : St × St),
        (((bs.map (fun b => (i, some b))).foldl oneStep st).2) =
          bs.foldl (fun N b => insN N (dec i) b) st.2 := by
      intro i bs st
      induction bs generalizing st with
      | nil => rfl
      | cons b bs ih =>
        show (((bs.map (fun b' => (i, some b'))).foldl oneStep
            (oneStep st (i, some b))).2) =
          bs.foldl (fun N b' => insN N (dec i) b') (insN st.2 (dec i) b)
        rw [ih (oneStep st (i, some b))]
    have insert_ops_match : ∀ (i : Fin Nblk) (x : Fin d → ℝ) (u : Fin Sd → ℝ) (st : St × St),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ (e : Eta) (s : Fin 2), 0 ≤ u (coefIdx e s)) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (g : Fin 2), u (geoIdx k g) = 0) →
        (∀ e, u (coefIdx e 0) = st.1 x e) →
        (∀ e, u (coefIdx e 1) = st.2 x e) →
        (∀ e, ((List.finRange Kp).map (fun b => blkI i b)).foldl F u (coefIdx e 0) =
            (((List.finRange Kp).map (fun b => ((i : ℕ), some b))).foldl oneStep st).1 x e) ∧
        (∀ e, ((List.finRange Kp).map (fun b => blkI i b)).foldl F u (coefIdx e 1) =
            (((List.finRange Kp).map (fun b => ((i : ℕ), some b))).foldl oneStep st).2 x e) := by
      intro i x u st hx hnn hcoord hgeo hP hN
      have hIF := insert_fold_match i x (List.finRange Kp) u st.1 st.2 hx hnn hcoord hgeo hP hN
      have hOP := op_fold_P (i : ℕ) (List.finRange Kp) st
      have hON := op_fold_N (i : ℕ) (List.finRange Kp) st
      refine ⟨?_, ?_⟩
      · intro e
        rw [hIF.1 e, hOP]
      · intro e
        rw [hIF.2 e, hON]
    have per_index_noskip : ∀ (i : Fin Nblk) (x : Fin d → ℝ) (u : Fin Sd → ℝ) (st : St × St),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ (e : Eta) (s : Fin 2), 0 ≤ u (coefIdx e s)) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (g : Fin 2), u (geoIdx k g) = 0) →
        (∀ e, u (coefIdx e 0) = st.1 x e) →
        (∀ e, u (coefIdx e 1) = st.2 x e) →
        ¬ (∀ k : TI, (dec (i : ℕ) k : ℕ) < 2) →
        (∀ e, (gL i).foldl F u (coefIdx e 0) = ((gO (i : ℕ)).foldl oneStep st).1 x e) ∧
        (∀ e, (gL i).foldl F u (coefIdx e 1) = ((gO (i : ℕ)).foldl oneStep st).2 x e) := by
      intro i x u st hx hnn hcoord hgeo hP hN hns
      have hadm := blkR_pair_adm i x u hx hnn hcoord hgeo
      have hmatch := blkR_pair_match i x u st.1 st.2 hx hnn hcoord hgeo hP hN
      have hm0 : ∀ e, (F (F u (blkR i 0)) (blkR i 1)) (coefIdx e 0) =
          (oneStep st ((i : ℕ), none)).1 x e := by
        intro e
        rw [hmatch.1 e]
      have hm1 : ∀ e, (F (F u (blkR i 0)) (blkR i 1)) (coefIdx e 1) =
          (oneStep st ((i : ℕ), none)).2 x e := by
        intro e
        rw [hmatch.2 e]
      have hins := insert_ops_match i x (F (F u (blkR i 0)) (blkR i 1)) (oneStep st ((i : ℕ), none))
        hx hadm.1 hadm.2.1 hadm.2.2 hm0 hm1
      refine ⟨?_, ?_⟩
      · intro e
        rw [gL_fold i u, dif_pos hns,
          show ([blkR i 0, blkR i 1] : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN).foldl F u = F (F u (blkR i 0)) (blkR i 1) from rfl]
        rw [hins.1 e, gO_fold]
      · intro e
        rw [gL_fold i u, dif_pos hns,
          show ([blkR i 0, blkR i 1] : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN).foldl F u = F (F u (blkR i 0)) (blkR i 1) from rfl]
        rw [hins.2 e, gO_fold]
    have per_index_skip : ∀ (i : Fin Nblk) (x : Fin d → ℝ) (u : Fin Sd → ℝ) (st : St × St),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ (e : Eta) (s : Fin 2), 0 ≤ u (coefIdx e s)) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (g : Fin 2), u (geoIdx k g) = 0) →
        (∀ e, u (coefIdx e 0) = st.1 x e) →
        (∀ e, u (coefIdx e 1) = st.2 x e) →
        (∀ k : TI, (dec (i : ℕ) k : ℕ) < 2) →
        st.1 x (chi (dec (i : ℕ))) = 0 →
        st.2 x (chi (dec (i : ℕ))) = 0 →
        (∀ e, (gL i).foldl F u (coefIdx e 0) = ((gO (i : ℕ)).foldl oneStep st).1 x e) ∧
        (∀ e, (gL i).foldl F u (coefIdx e 1) = ((gO (i : ℕ)).foldl oneStep st).2 x e) := by
      intro i x u st hx hnn hcoord hgeo hP hN hskip hP0 hN0
      have hP0' : ∀ e, u (coefIdx e 0) = (oneStep st ((i : ℕ), none)).1 x e := by
        intro e
        show u (coefIdx e 0) = reset st.1 (dec (i : ℕ)) x e
        rw [reset_noop st.1 (dec (i : ℕ)) x hP0]
        exact hP e
      have hN0' : ∀ e, u (coefIdx e 1) = (oneStep st ((i : ℕ), none)).2 x e := by
        intro e
        show u (coefIdx e 1) = reset st.2 (dec (i : ℕ)) x e
        rw [reset_noop st.2 (dec (i : ℕ)) x hN0]
        exact hN e
      have hins := insert_ops_match i x u (oneStep st ((i : ℕ), none)) hx hnn hcoord hgeo hP0' hN0'
      refine ⟨?_, ?_⟩
      · intro e
        rw [gL_fold i u, dif_neg (fun h => h hskip), gO_fold]
        exact hins.1 e
      · intro e
        rw [gL_fold i u, dif_neg (fun h => h hskip), gO_fold]
        exact hins.2 e
    have finRange_map_val : ∀ (n : ℕ), List.map (fun i : Fin n => (i : ℕ)) (List.finRange n) = List.range n := by
      intro n
      rw [← List.ofFn_eq_map (f := fun i : Fin n => (i : ℕ))]
      exact range_ofFn n
    have foldl_map_fin : ∀ (β : Type) (l : List (Fin Nblk)) (f : Fin Nblk → ℕ)
        (H : β → ℕ → β) (b : β),
        (l.map f).foldl H b = l.foldl (fun b i => H b (f i)) b := by
      intro β l f H b
      induction l generalizing b with
      | nil => rfl
      | cons a t ih => exact ih (H b (f a))
    have foldl_congr_fin : ∀ (β : Type) (l : List (Fin Nblk)) (b : β)
        (G G' : β → Fin Nblk → β),
        (∀ (b : β) (i : Fin Nblk), G b i = G' b i) →
        l.foldl G b = l.foldl G' b := by
      intro β l b G G' h
      induction l generalizing b with
      | nil => rfl
      | cons a t ih =>
        show t.foldl G (G b a) = t.foldl G' (G' b a)
        rw [h b a]
        exact ih (G' b a)
    have foldl_finRange_eq_range : ∀ (β : Type) (G : β → Fin Nblk → β)
        (H : β → ℕ → β) (b : β),
        (∀ (b : β) (i : Fin Nblk), G b i = H b (i : ℕ)) →
        (List.finRange Nblk).foldl G b = (List.range Nblk).foldl H b := by
      intro β G H b hGH
      rw [show List.range Nblk = List.map (fun i : Fin Nblk => (i : ℕ)) (List.finRange Nblk) from
        (finRange_map_val Nblk).symm]
      rw [foldl_map_fin β (List.finRange Nblk) (fun i : Fin Nblk => (i : ℕ)) H b]
      exact foldl_congr_fin β (List.finRange Nblk) b G (fun b i => H b (i : ℕ)) hGH
    have ops_fold_finRange : ops.foldl oneStep init =
        List.foldl (fun (st : St × St) (i : Fin Nblk) => (gO (i : ℕ)).foldl oneStep st) init
          (List.finRange Nblk) := by
      rw [hopsfold]
      exact (foldl_finRange_eq_range (St × St)
        (fun (st : St × St) (i : Fin Nblk) => (gO (i : ℕ)).foldl oneStep st)
        (fun st i => (gO i).foldl oneStep st) init (fun st i => rfl)).symm
    have insP_fold_frame : ∀ (ab : (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) (bs : List (Fin Kp))
        (P : St) (y : Fin d → ℝ) (eta : Eta),
        (¬ ∀ k : TI, eta k = chi ab k) →
        (bs.foldl (fun P b => insP P ab b) P) y eta = P y eta := by
      intro ab bs
      induction bs with
      | nil => intro P y eta h; rfl
      | cons b bs ih =>
        intro P y eta h
        show (bs.foldl (fun P b' => insP P ab b') (insP P ab b)) y eta = P y eta
        rw [ih (insP P ab b) y eta h]
        exact insP_untouched P ab b y eta h
    have insN_fold_frame : ∀ (ab : (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) (bs : List (Fin Kp))
        (N : St) (y : Fin d → ℝ) (eta : Eta),
        (¬ ∀ k : TI, eta k = chi ab k) →
        (bs.foldl (fun N b => insN N ab b) N) y eta = N y eta := by
      intro ab bs
      induction bs with
      | nil => intro N y eta h; rfl
      | cons b bs ih =>
        intro N y eta h
        show (bs.foldl (fun N b' => insN N ab b') (insN N ab b)) y eta = N y eta
        rw [ih (insN N ab b) y eta h]
        exact insN_untouched N ab b y eta h
    have ops_step_frame : ∀ (k : ℕ) (st : St × St) (y : Fin d → ℝ) (eta : Eta),
        chi (dec k) ≠ eta →
        ((gO k).foldl oneStep st).1 y eta = st.1 y eta ∧
        ((gO k).foldl oneStep st).2 y eta = st.2 y eta := by
      intro k st y eta hne
      have hnt : ¬ ∀ j : TI, eta j = chi (dec k) j :=
        fun hcontra => hne (funext hcontra).symm
      have hstep : (oneStep st (k, none)).1 = reset st.1 (dec k) := rfl
      have hstep2 : (oneStep st (k, none)).2 = reset st.2 (dec k) := rfl
      refine ⟨?_, ?_⟩
      · rw [gO_fold k st, op_fold_P k (List.finRange Kp) (oneStep st (k, none)), hstep,
          insP_fold_frame (dec k) (List.finRange Kp) (reset st.1 (dec k)) y eta hnt]
        exact reset_untouched st.1 (dec k) y eta hnt
      · rw [gO_fold k st, op_fold_N k (List.finRange Kp) (oneStep st (k, none)), hstep2,
          insN_fold_frame (dec k) (List.finRange Kp) (reset st.2 (dec k)) y eta hnt]
        exact reset_untouched st.2 (dec k) y eta hnt
    have insert_fold_adm : ∀ (i : Fin Nblk) (x : Fin d → ℝ) (bs : List (Fin Kp)) (u : Fin Sd → ℝ),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ (e : Eta) (s : Fin 2), 0 ≤ u (coefIdx e s)) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (g : Fin 2), u (geoIdx k g) = 0) →
        (∀ (e : Eta) (s : Fin 2), 0 ≤ (bs.map (fun b => blkI i b)).foldl F u (coefIdx e s)) ∧
        (∀ k : Fin d, (bs.map (fun b => blkI i b)).foldl F u (coordIdx k) = x k) ∧
        (∀ (k : TI) (g : Fin 2), (bs.map (fun b => blkI i b)).foldl F u (geoIdx k g) = 0) := by
      intro i x bs
      induction bs with
      | nil => intro u hx hnn hcoord hgeo; exact ⟨hnn, hcoord, hgeo⟩
      | cons b bs ih =>
        intro u hx hnn hcoord hgeo
        have hnn1 : ∀ (e : Eta) (s : Fin 2), 0 ≤ (F u (blkI i b)) (coefIdx e s) :=
          hI_nonneg i b x u hx hnn hcoord hgeo
        have hc1 : ∀ k : Fin d, (F u (blkI i b)) (coordIdx k) = x k :=
          (hI_apply i b x u hx hnn hcoord hgeo).2.1
        have hg1 : ∀ (k : TI) (g : Fin 2), (F u (blkI i b)) (geoIdx k g) = 0 :=
          (hI_apply i b x u hx hnn hcoord hgeo).2.2
        exact ih (F u (blkI i b)) hx hnn1 hc1 hg1
    have gL_fold_adm : ∀ (i : Fin Nblk) (x : Fin d → ℝ) (u : Fin Sd → ℝ),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ (e : Eta) (s : Fin 2), 0 ≤ u (coefIdx e s)) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (g : Fin 2), u (geoIdx k g) = 0) →
        (∀ (e : Eta) (s : Fin 2), 0 ≤ (gL i).foldl F u (coefIdx e s)) ∧
        (∀ k : Fin d, (gL i).foldl F u (coordIdx k) = x k) ∧
        (∀ (k : TI) (g : Fin 2), (gL i).foldl F u (geoIdx k g) = 0) := by
      intro i x u hx hnn hcoord hgeo
      have hstep : ∀ (u' : Fin Sd → ℝ),
          (∀ (e : Eta) (s : Fin 2), 0 ≤ u' (coefIdx e s)) →
          (∀ k : Fin d, u' (coordIdx k) = x k) →
          (∀ (k : TI) (g : Fin 2), u' (geoIdx k g) = 0) →
          (∀ (e : Eta) (s : Fin 2), 0 ≤ ((List.finRange Kp).map (fun b => blkI i b)).foldl F u' (coefIdx e s)) ∧
          (∀ k : Fin d, ((List.finRange Kp).map (fun b => blkI i b)).foldl F u' (coordIdx k) = x k) ∧
          (∀ (k : TI) (g : Fin 2), ((List.finRange Kp).map (fun b => blkI i b)).foldl F u' (geoIdx k g) = 0) :=
        fun u' hnn' hc' hg' => insert_fold_adm i x (List.finRange Kp) u' hx hnn' hc' hg'
      rw [gL_fold i u]
      by_cases hns : ¬ ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
      · rw [dif_pos hns,
          show ([blkR i 0, blkR i 1] : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN).foldl F u = F (F u (blkR i 0)) (blkR i 1) from rfl]
        exact hstep (F (F u (blkR i 0)) (blkR i 1))
          (blkR_pair_adm i x u hx hnn hcoord hgeo).1
          (blkR_pair_adm i x u hx hnn hcoord hgeo).2.1
          (blkR_pair_adm i x u hx hnn hcoord hgeo).2.2
      · rw [dif_neg hns,
          show ([] : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN).foldl F u = u from rfl]
        exact hstep u hnn hcoord hgeo
    have embed_adm : (∀ (e : Eta) (s : Fin 2), 0 ≤ (embed x) (coefIdx e s)) ∧
        (∀ k : Fin d, (embed x) (coordIdx k) = x k) ∧
        (∀ (k : TI) (g : Fin 2), (embed x) (geoIdx k g) = 0) := by
      exact ⟨fun e s => le_of_eq (embed_coef e s).symm, embed_coord, embed_geo⟩
    have init_P0 : ∀ e, (embed x) (coefIdx e 0) = init.1 x e := by
      intro e
      rw [init_match e 0]
      simp
    have init_P1 : ∀ e, (embed x) (coefIdx e 1) = init.2 x e := by
      intro e
      rw [init_match e 1]
      simp
    have init_zero : ∀ (i : Fin Nblk), (∀ k : TI, (dec (i : ℕ) k : ℕ) < 2) →
        init.1 x (chi (dec (i : ℕ))) = 0 ∧ init.2 x (chi (dec (i : ℕ))) = 0 := by
      intro i _
      exact ⟨by simp only [init], by simp only [init]⟩
    have ops_fold_frame : ∀ (l : List (Fin Nblk)) (st : St × St) (y : Fin d → ℝ) (eta : Eta),
        (∀ j ∈ l, chi (dec (j : ℕ)) ≠ eta) →
        (List.foldl (fun st i => (gO (i : ℕ)).foldl oneStep st) st l).1 y eta = st.1 y eta ∧
        (List.foldl (fun st i => (gO (i : ℕ)).foldl oneStep st) st l).2 y eta = st.2 y eta := by
      intro l
      induction l with
      | nil => intro st y eta _; exact ⟨rfl, rfl⟩
      | cons a t ih =>
        intro st y eta h
        have h_tail : ∀ j ∈ t, chi (dec (j : ℕ)) ≠ eta := fun j hj => h j (by simp [hj])
        have ha : chi (dec (a : ℕ)) ≠ eta := h a (by simp)
        have ih' := ih ((gO (a : ℕ)).foldl oneStep st) y eta h_tail
        have hst := ops_step_frame (a : ℕ) st y eta ha
        exact ⟨ih'.1.trans hst.1, ih'.2.trans hst.2⟩
    have main : ∀ (l : List (Fin Nblk)) (u : Fin Sd → ℝ) (st : St × St),
        l.Pairwise (fun a b : Fin Nblk => (a : ℕ) < (b : ℕ)) →
        (∀ (e : Eta) (s : Fin 2), 0 ≤ u (coefIdx e s)) →
        (∀ k : Fin d, u (coordIdx k) = x k) →
        (∀ (k : TI) (g : Fin 2), u (geoIdx k g) = 0) →
        (∀ e, u (coefIdx e 0) = st.1 x e) →
        (∀ e, u (coefIdx e 1) = st.2 x e) →
        (∀ i ∈ l, (∀ k : TI, (dec (i : ℕ) k : ℕ) < 2) →
          st.1 x (chi (dec (i : ℕ))) = 0 ∧ st.2 x (chi (dec (i : ℕ))) = 0) →
        (∀ e, List.foldl (fun b i => (gL i).foldl F b) u l (coefIdx e 0) =
            (List.foldl (fun (st : St × St) (i : Fin Nblk) => (gO (i : ℕ)).foldl oneStep st) st l).1 x e) ∧
        (∀ e, List.foldl (fun b i => (gL i).foldl F b) u l (coefIdx e 1) =
            (List.foldl (fun (st : St × St) (i : Fin Nblk) => (gO (i : ℕ)).foldl oneStep st) st l).2 x e) := by
      intro l
      induction l with
      | nil =>
        intro u st hsorted hnn hcoord hgeo hP hN hzero
        exact ⟨hP, hN⟩
      | cons a t ih =>
        intro u st hsorted hnn hcoord hgeo hP hN hzero
        cases hsorted with
        | cons halt htail =>
          have hadm := gL_fold_adm a x u hx hnn hcoord hgeo
          by_cases hskip : ∀ k : TI, (dec (a : ℕ) k : ℕ) < 2
          · have hA0 : st.1 x (chi (dec (a : ℕ))) = 0 := (hzero a (by simp) hskip).1
            have hB0 : st.2 x (chi (dec (a : ℕ))) = 0 := (hzero a (by simp) hskip).2
            have hmatch := per_index_skip a x u st hx hnn hcoord hgeo hP hN hskip hA0 hB0
            exact ih ((gL a).foldl F u) ((gO (a : ℕ)).foldl oneStep st) htail
              hadm.1 hadm.2.1 hadm.2.2 hmatch.1 hmatch.2 (by
                intro i hi hskipi
                have hne : chi (dec (a : ℕ)) ≠ chi (dec (i : ℕ)) :=
                  skip_parity (i : ℕ) i.isLt hskipi (a : ℕ) (halt i hi)
                have hfr := ops_step_frame (a : ℕ) st x (chi (dec (i : ℕ))) hne
                exact ⟨by rw [hfr.1]; exact (hzero i (by simp [hi]) hskipi).1,
                       by rw [hfr.2]; exact (hzero i (by simp [hi]) hskipi).2⟩)
          · have hmatch := per_index_noskip a x u st hx hnn hcoord hgeo hP hN hskip
            exact ih ((gL a).foldl F u) ((gO (a : ℕ)).foldl oneStep st) htail
              hadm.1 hadm.2.1 hadm.2.2 hmatch.1 hmatch.2 (by
                intro i hi hskipi
                have hne : chi (dec (a : ℕ)) ≠ chi (dec (i : ℕ)) :=
                  skip_parity (i : ℕ) i.isLt hskipi (a : ℕ) (halt i hi)
                have hfr := ops_step_frame (a : ℕ) st x (chi (dec (i : ℕ))) hne
                exact ⟨by rw [hfr.1]; exact (hzero i (by simp [hi]) hskipi).1,
                       by rw [hfr.2]; exact (hzero i (by simp [hi]) hskipi).2⟩)
  
  
  
  
  
  
  
  
    have inv_final :
        List.foldl (fun b i => (gL i).foldl F b) (embed x) (List.finRange Nblk) (coefIdx eta 0) =
          (List.foldl (fun (st : St × St) (i : Fin Nblk) => (gO (i : ℕ)).foldl oneStep st) init (List.finRange Nblk)).1 x eta ∧
        List.foldl (fun b i => (gL i).foldl F b) (embed x) (List.finRange Nblk) (coefIdx eta 1) =
          (List.foldl (fun (st : St × St) (i : Fin Nblk) => (gO (i : ℕ)).foldl oneStep st) init (List.finRange Nblk)).2 x eta := by
      have hsorted : (List.finRange Nblk).Pairwise (fun a b : Fin Nblk => (a : ℕ) < (b : ℕ)) := by
        have key : ∀ (l : List (Fin Nblk)),
            (∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
              i < j → (l[i]'hi : ℕ) < (l[j]'hj : ℕ)) →
            l.Pairwise (fun a b : Fin Nblk => (a : ℕ) < (b : ℕ)) := by
          intro l
          induction l with
          | nil => intro _; exact List.Pairwise.nil
          | cons a t ih =>
            intro h
            refine List.Pairwise.cons ?_ (ih ?_)
            · intro b hb
              obtain ⟨k, hk, hbk⟩ := List.getElem_of_mem hb
              have hc := h 0 (k+1) (by rw [List.length_cons]; omega)
                (by rw [List.length_cons]; omega) (by omega)
              rwa [List.getElem_cons_zero, List.getElem_cons_succ, hbk] at hc
            · intro i j hi hj hij
              have hc := h (i+1) (j+1) (by rw [List.length_cons]; omega)
                (by rw [List.length_cons]; omega) (by omega)
              rwa [List.getElem_cons_succ, List.getElem_cons_succ] at hc
        apply key
        intro i j hi hj hij
        have hfn : List.finRange Nblk = List.ofFn (fun x : Fin Nblk => x) := by
          rw [List.ofFn_eq_map]
          rw [show (fun x : Fin Nblk => x) = (id : Fin Nblk → Fin Nblk) from rfl]
          rw [List.map_id]
        have e1 : ((List.finRange Nblk)[i]'hi : ℕ) = i := by
          simp [hfn, List.getElem_ofFn]
        have e2 : ((List.finRange Nblk)[j]'hj : ℕ) = j := by
          simp [hfn, List.getElem_ofFn]
        rw [e1, e2]
        exact hij
      have hpair := main (List.finRange Nblk) (embed x) init hsorted
        embed_adm.1 embed_adm.2.1 embed_adm.2.2 init_P0 init_P1
        (fun i _ hskip => init_zero i hskip)
      exact ⟨hpair.1 eta, hpair.2 eta⟩
    change L.foldl F (embed x) (coefIdx eta sigma) =
      (if (sigma : ℕ) = 0 then Pterm x eta else Nterm x eta)
    rw [hLfold]
    have hP : Pterm x eta =
        (List.foldl (fun (st : St × St) (i : Fin Nblk) => (gO (i : ℕ)).foldl oneStep st) init (List.finRange Nblk)).1 x eta := by
      simp only [Pterm]
      rw [ops_fold_finRange]
    have hN : Nterm x eta =
        (List.foldl (fun (st : St × St) (i : Fin Nblk) => (gO (i : ℕ)).foldl oneStep st) init (List.finRange Nblk)).2 x eta := by
      simp only [Nterm]
      rw [ops_fold_finRange]
    rw [hP, hN]
    by_cases hs : (sigma : ℕ) = 0
    · have hsig : sigma = (0 : Fin 2) := Fin.ext (by simpa using hs)
      rw [if_pos hs, hsig]
      exact inv_final.1
    · have hs1 : (sigma : ℕ) = 1 := by
        have hlt := sigma.isLt
        omega
      have hsig : sigma = (1 : Fin 2) := Fin.ext (by simpa using hs1)
      rw [if_neg hs, hsig]
      exact inv_final.2
  have native_cross_statopia_math_node_1793012228_cde4affc : ∀ (d : ℕ) (hd : 2 ≤ d) (ell : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k), |c a| ≤ A)
    (i0 : Fin d) (hi0 : (i0 : ℕ) = 0)
    (ein : Fin (2 ^ d + 3 * d - 2) ≃ (({k : Fin d // k ≠ i0} → Fin 2) × Fin 2) ⊕ (({k : Fin d // k ≠ i0} × Fin 2) ⊕ Fin d)),
    let TI := {k : Fin d // k ≠ i0};
    let Eta := TI → Fin 2;
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i0;
    let pre : TI → ℕ := fun k => ∏ k' ∈ (Finset.univ.filter (fun k' : TI => k'.1 < k.1)), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k'.1;
    let dec : ℕ → (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1) :=
      fun i k => ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1, Nat.mod_lt _ (Nat.two_pow_pos (ell k.1))⟩;
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1;
    let cell : (b : Fin Kp) → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩;
    let Rfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → (Fin d → ℝ) → ℝ :=
      fun ab x => ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) * max (((ab k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0;
    let mfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x =>
        ∑ k : TI, (|c (cell b ab)| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) *
          max (((ab k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0;
    let qfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x =>
        (2 * |c (cell b ab)| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) *
          max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0 / 2 - |x i0 - (((b : ℕ) : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0|);
    let chi : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Eta :=
      fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩;
    let St := (Fin d → ℝ) → Eta → ℝ;
    let reset : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → St :=
      fun P ab x eta =>
        if h : ∀ k : TI, eta k = chi ab k then min (P x eta) (Rfun ab x) else P x eta;
    let insP : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → St :=
      fun P ab b x eta =>
        if h : ∀ k : TI, eta k = chi ab k then
          (if 0 ≤ c (cell b ab) then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
        else P x eta;
    
    
    
    
    
    
    
    
    let insN : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → St :=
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
    ∃ (blkR : (i : Fin Nblk) → Fin 2 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
      (blkI : (i : Fin Nblk) → Fin Kp → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
      (e : Fin Sd ≃ (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d)
      (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdim0 : Theta.dim 0 = Sd) (hdimout : Theta.dim (Theta.depth + 1) = Sd),
      let embed : (Fin d → ℝ) → Fin Sd → ℝ :=
        fun x i =>
          (match e i with
            | Sum.inl _ => 0
            | Sum.inr (Sum.inl _) => 0
            | Sum.inr (Sum.inr k) => x k);
      let coefIdx : Eta → Fin 2 → Fin Sd := fun eta sigma => e.symm (Sum.inl (eta, sigma));
      let geoIdx : TI → Fin 2 → Fin Sd := fun k gamma => e.symm (Sum.inr (Sum.inl (k, gamma)));
      let coordIdx : Fin d → Fin Sd := fun k => e.symm (Sum.inr (Sum.inr k));
      let L : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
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
          x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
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
          x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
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
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (eta : Eta) (sigma : Fin 2),
          evalT (embed x) (coefIdx eta sigma) =
            (if (sigma : ℕ) = 0 then Pterm x eta else Nterm x eta)) ∧
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k : Fin d, evalT (embed x) (coordIdx k) = x k) ∧
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (k : TI) (gamma : Fin 2),
          evalT (embed x) (geoIdx k gamma) = 0) ∧
      (∀ (L' : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN), L' <+: L → ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
          let u' : Fin Sd → ℝ :=
            L'.foldl
              (fun (u : Fin Sd → ℝ) (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) =>
                (if h : Th.dim 0 = Sd ∧ Th.dim (Th.depth + 1) = Sd then
                  (fun iF : Fin Sd =>
                    Th.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
                else u))
              (embed x);
          (∀ (eta : Eta) (sigma : Fin 2), 0 ≤ u' (coefIdx eta sigma)) ∧
            (∀ k : Fin d, u' (coordIdx k) = x k) ∧
              (∀ (k : TI) (gamma : Fin 2), u' (geoIdx k gamma) = 0)) ∧
      (∀ i sigma, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct (blkR i sigma) ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2)) ∧
      (∀ i b, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct (blkI i b) ≤ Real.sqrt (1 + 4 * (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) ^ 2 + ∑ k : TI, (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ (L.map PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct).prod ∧ e = ein := by
    intro d hd ell c A hA hc i0 hi0 ein
    classical
    dsimp only
    let TI : Type := {k : Fin d // k ≠ i0}
    have hTI : TI = {k : Fin d // k ≠ i0} := rfl
    let Eta : Type := TI → Fin 2
    have hEta : Eta = (TI → Fin 2) := rfl
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i0
    have hKp : Kp = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i0 := rfl
    let pre : TI → ℕ :=
      fun k => ∏ k' ∈ (Finset.univ.filter (fun k' : TI => k'.1 < k.1)), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k'.1
    have hpre : pre = fun k => ∏ k' ∈ (Finset.univ.filter (fun k' : TI => k'.1 < k.1)), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k'.1 := rfl
    let dec : ℕ → (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1) :=
      fun i k => ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1, Nat.mod_lt _ (Nat.two_pow_pos (ell k.1))⟩
    have hdec : dec = fun i k => ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1, Nat.mod_lt _ (Nat.two_pow_pos (ell k.1))⟩ := rfl
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1
    have hNblk : Nblk = ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1 := rfl
    let Sd : ℕ := 2 ^ d + 3 * d - 2
    have hSd : Sd = 2 ^ d + 3 * d - 2 := rfl
    let cell : (b : Fin Kp) → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let Rfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → (Fin d → ℝ) → ℝ :=
      fun ab x => ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) * max (((ab k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0
    let mfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x =>
        ∑ k : TI, (|c (cell b ab)| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) *
          max (((ab k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0
    let qfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x =>
        (2 * |c (cell b ab)| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) *
          max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0 / 2 - |x i0 - (((b : ℕ) : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0|)
    let chi : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Eta :=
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
    have hmeshpos : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k := by
      intro k
      have hpos : (0 : ℝ) < ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k : ℕ) : ℝ) := by
        exact_mod_cast Nat.two_pow_pos (ell k)
      show (0 : ℝ) < (((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k : ℕ)) : ℝ)⁻¹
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
          (∃ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d ∧ ∀ k : Fin d, u (coordIdx k) = x k) ∧
            (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0)
    have hRfun_nonneg : ∀ (ab : (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) (x : Fin d → ℝ),
        0 ≤ ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) * max (((ab k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0 := by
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
    have hAdm_embed : ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → Adm (embed x) := by
      intro x hx
      refine ⟨?_, ⟨x, hx, ?_⟩, ?_⟩
      · intro eta sigma
        rw [hembed_coef x eta sigma]
      · intro k
        exact hembed_coord x k
      · intro k gamma
        exact hembed_geo x k gamma
    let Lof : ((i : Fin Nblk) → Fin 2 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) → ((i : Fin Nblk) → Fin Kp → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) → List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
      fun blkR blkI =>
        (List.finRange Nblk).flatMap (fun (i : Fin Nblk) =>
          (if h : ¬ ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2 then [blkR i 0, blkR i 1] else [])
            ++ (List.finRange Kp).map (fun (b : Fin Kp) => blkI i b))
    let stepF : (Fin Sd → ℝ) → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN → (Fin Sd → ℝ) :=
      fun u Th =>
        if h : Th.dim 0 = Sd ∧ Th.dim (Th.depth + 1) = Sd then
          (fun iF : Fin Sd => Th.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
        else u
    have hunit : ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1 := by
      intro x hx k
      exact hx k
    have hunit_nonneg : ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k : Fin d, 0 ≤ x k := by
      intro x hx k
      exact (hunit x hx k).1
    have hunit_le : ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k : Fin d, x k ≤ 1 := by
      intro x hx k
      exact (hunit x hx k).2
    have adm_coef : ∀ {u : Fin Sd → ℝ}, Adm u → ∀ (eta : Eta) (sigma : Fin 2),
        0 ≤ u (coefIdx eta sigma) := fun h => h.1
    have adm_coord : ∀ {u : Fin Sd → ℝ}, Adm u →
        ∃ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d ∧ ∀ k : Fin d, u (coordIdx k) = x k := fun h => h.2.1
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
    have stepF_eq : ∀ (u : Fin Sd → ℝ) (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Th.dim 0 = Sd)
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
    have hAdm_nil : ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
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
    have hreset_narrow : ∀ (ab : (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)),
        ∃ (Θ0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ0.depth = 2) (h0 : Θ0.dim 0 = (d - 1) + 1)
          (h3 : Θ0.dim 3 = (d - 1) + 1) (hout : Θ0.dim (Θ0.depth + 1) = (d - 1) + 1),
          (∀ j : ℕ, j ≤ 3 → Θ0.dim j ≤ 2 * (d - 1) + 2) ∧
            (∀ (H : ℝ) (z : Fin (d - 1) → ℝ), 0 ≤ H → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin ((d - 1) + 1) =>
                  Θ0.eval (fun j : Fin (Θ0.dim 0) =>
                      @Fin.cons (d - 1) (fun _ : Fin ((d - 1) + 1) => ℝ) H z (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons (d - 1) (fun _ : Fin ((d - 1) + 1) => ℝ)
                  (min H (∑ j : Fin (d - 1),
                    (A / ((((ab (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1) -
                        (((ab (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1 - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1))) *
                      max ((((ab (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1) - z j) 0)) z) ∧
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ0 ≤ Real.sqrt (1 + ∑ j : Fin (d - 1), (A / ((((ab (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1) - (((ab (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1 - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1))) ^ 2) := by
      intro ab
      exact native_cross_statopia_math_node_273458687_bf76cead (d - 1) A
        (fun j => ((ab (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1 - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1)
        (fun j => ((ab (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1) hA
        (fun j => sub_lt_self _ (hmeshpos (φ j).1))
    have hreset_blk : ∀ (i : Fin Nblk) (sigma : Fin 2),
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (hdim0 : Θ.dim 0 = Sd)
          (hdim3 : Θ.dim (Θ.depth + 1) = Sd),
          (∀ j : ℕ, j ≤ 3 → Θ.dim j ≤ Sd + d + 1) ∧
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2) ∧
            ∀ (x : Fin d → ℝ) (u : Fin Sd → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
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
        native_cross_statopia_math_node_1793130427_6f2913ac Sd Θ0 hle hdepth0 hdim hwideAmbient g
      refine ⟨Θ, depth_eq, dim0_eq, by rw [depth_eq]; exact dim3_eq, ?_, ?_, ?_⟩
      · intro j hj
        have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj' with rfl | rfl | rfl | rfl
        · rw [dim0_eq]; omega
        · rw [dim1_eq]; have hh := hwide0 1 (by omega); rw [h0n]; omega
        · rw [dim2_eq]; have hh := hwide0 2 (by omega); rw [h0n]; omega
        · rw [dim3_eq]; omega
      · have hratio : (∑ j : Fin (d - 1),
            (A / ((((dec i (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1) -
                (((dec i (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1 - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1))) ^ 2) =
              ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2 := by
          simp only [sub_sub_cancel, div_pow]
          exact hTIsum (fun k => A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2)
        have hn : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ0 ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2) := by
          simpa only [hratio] using hnorm0
        apply hnormΘ.trans
        refine max_le ?_ hn
        have hs : (0:ℝ) ≤ ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2 :=
          Finset.sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2 from le_add_of_nonneg_right hs)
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
          (A / ((((dec i (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1) -
              (((dec i (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1 - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1))) *
            max ((((dec i (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1) - z0 j) 0
        have hsubeq : ∀ j : Fin (d - 1),
            ((((dec i (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1) -
                (((dec i (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1 - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1))
              = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1 := fun j => by ring
        have hzx : ∀ j : Fin (d - 1), z0 j = x (φ j) := fun j => hcoord (φ j)
        have hz0 : ∀ k : Fin (d - 1), z0 k ∈ Set.Icc (0 : ℝ) 1 := by
          intro k
          rw [hzx k]
          exact hx (φ k)
        have hH0 : 0 ≤ H0 := hnneg (chi (dec i)) sigma
        have hsum : Ssum = Rfun (dec i) x := by
          have h1 : Ssum = ∑ j : Fin (d - 1),
              (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1) *
                max ((((dec i (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1) - x (φ j)) 0 := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [hsubeq j, hzx j]
          have h2 : (∑ j : Fin (d - 1), (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1) *
                max ((((dec i (φ j) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1) - x (φ j)) 0)
              = ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) *
                max ((((dec i k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) - x k.1) 0 :=
            hTIsum (fun k : TI => (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) *
              max ((((dec i k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) - x k.1) 0)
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
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (hdim0 : Θ.dim 0 = Sd)
          (hdim3 : Θ.dim (Θ.depth + 1) = Sd),
          (∀ j : ℕ, j ≤ 3 → Θ.dim j ≤ Sd + d + 1) ∧
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + 4 * (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) ^ 2 + ∑ k : TI, (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2) ∧
            ∀ (x : Fin d → ℝ) (u : Fin Sd → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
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
        (native_cross_statopia_math_node_686620753_29e3d6fb).2.2 (d - 1)
          (2 * |c (cell b (dec i))| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0)
          ((((b : ℕ) : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0)
          (fun k => |c (cell b (dec i))| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ k).1)
          (fun k => ((dec i (φ k) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ k).1 - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ k).1)
          (fun k => ((dec i (φ k) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ k).1)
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
        native_cross_statopia_math_node_1793130427_6f2913ac Sd Θ0 hle hdepth0 hdim hwideAmbient g
      refine ⟨Θ, depth_eq, dim0_eq, by rw [depth_eq]; exact dim3_eq, ?_, ?_, ?_⟩
      · intro j hj
        have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj' with rfl | rfl | rfl | rfl
        · rw [dim0_eq]; omega
        · rw [dim1_eq]; have hh := hwide0 1 (by omega); rw [h0n]; omega
        · rw [dim2_eq]; have hh := hwide0 2 (by omega); rw [h0n]; omega
        · rw [dim3_eq]; omega
      · have hratio : (∑ j : Fin (d - 1),
            (|c (cell b (dec i))| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ j).1) ^ 2) =
              ∑ k : TI, (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2 := by
          simp only [div_pow, sq_abs]
          exact hTIsum (fun k => (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2)
        have hn : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ0 ≤ Real.sqrt (1 + 4 * (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) ^ 2 +
            ∑ k : TI, (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2) := by
          have hn := hnorm0
          simp only [div_pow, mul_pow, sq_abs, show (2:ℝ)^2 = 4 from by norm_num] at hn
          rw [hTIsum (fun k => (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2)] at hn
          exact hn
        apply hnormΘ.trans
        refine max_le ?_ hn
        rw [← Real.sqrt_one]
        apply Real.sqrt_le_sqrt
        have hsum : (0:ℝ) ≤ ∑ k : TI, (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2 :=
          Finset.sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
        have hdv : (0:ℝ) ≤ 4 * (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) ^ 2 := by positivity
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
        let T0 : ℝ := (2 * |c (cell b (dec i))| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) *
              max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0 / 2 - |y0 - (((b : ℕ) : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0|) -
            ∑ k : Fin (d - 1), (|c (cell b (dec i))| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ k).1) *
              max ((((dec i (φ k) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ k).1) - z0 k) 0
        have hcons_u : ∀ m : Fin ((d - 1) + 2), u (fI m) = cns2 H0 y0 z0 m := by
          intro m
          obtain ⟨n, hn⟩ := m
          rcases n with _ | n1
          · rfl
          · rcases n1 with _ | k
            · rfl
            · rfl
        have hq : qfun (dec i) b x = (2 * |c (cell b (dec i))| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) *
            max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0 / 2 - |y0 - (((b : ℕ) : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0|) := by
          rw [hy0]
        have hm : mfun (dec i) b x =
            ∑ k : Fin (d - 1), (|c (cell b (dec i))| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ k).1) *
              max ((((dec i (φ k) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ k).1) - z0 k) 0 := by
          have h1 : (∑ k : Fin (d - 1), (|c (cell b (dec i))| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ k).1) *
              max ((((dec i (φ k) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ k).1) - x (φ k)) 0)
              = ∑ k : TI, (|c (cell b (dec i))| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) *
                max ((((dec i k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) - x k.1) 0 :=
            hTIsum (fun k : TI => (|c (cell b (dec i))| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) *
              max ((((dec i k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) - x k.1) 0)
          have h2 : (∑ k : Fin (d - 1), (|c (cell b (dec i))| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ k).1) *
              max ((((dec i (φ k) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ k).1) - z0 k) 0)
              = ∑ k : Fin (d - 1), (|c (cell b (dec i))| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ k).1) *
                max ((((dec i (φ k) : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (φ k).1) - x (φ k)) 0 := by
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
        ∃ (blkR : (i : Fin Nblk) → Fin 2 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (blkI : (i : Fin Nblk) → Fin Kp → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN),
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
              x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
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
              x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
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
          (∀ i sigma, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct (blkR i sigma) ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2)) ∧
          (∀ i b, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct (blkI i b) ≤ Real.sqrt (1 + 4 * (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) ^ 2 + ∑ k : TI, (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2)) := by
      let blkR : (i : Fin Nblk) → Fin 2 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
        fun i sigma => Classical.choose (hreset_blk i sigma)
      let blkI : (i : Fin Nblk) → Fin Kp → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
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
    have hLof_mem : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN), Th ∈ Lof blkR blkI →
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
    have hLd : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN), Th ∈ Lof blkR blkI → Th.depth = 2 := by
      intro Th hTh
      rcases hLof_mem Th hTh with ⟨i, sigma, rfl⟩ | ⟨i, b, rfl⟩
      · exact (hbdR i sigma).1
      · exact (hbdI i b).1
    have hLin : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN), Th ∈ Lof blkR blkI → Th.dim 0 = Sd := by
      intro Th hTh
      rcases hLof_mem Th hTh with ⟨i, sigma, rfl⟩ | ⟨i, b, rfl⟩
      · exact (hbdR i sigma).2.1
      · exact (hbdI i b).2.1
    have hLout : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN), Th ∈ Lof blkR blkI → Th.dim (Th.depth + 1) = Sd := by
      intro Th hTh
      rcases hLof_mem Th hTh with ⟨i, sigma, rfl⟩ | ⟨i, b, rfl⟩
      · exact (hbdR i sigma).2.2.1
      · exact (hbdI i b).2.2.1
    have hLw : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN), Th ∈ Lof blkR blkI → ∀ j : ℕ, j ≤ 3 → Th.dim j ≤ Sd + d + 1 := by
      intro Th hTh
      rcases hLof_mem Th hTh with ⟨i, sigma, rfl⟩ | ⟨i, b, rfl⟩
      · exact (hbdR i sigma).2.2.2
      · exact (hbdI i b).2.2.2
    have hnonneg : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ Lof blkR blkI), ∀ u : Fin Sd → ℝ, Adm u →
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
    have hAdm_step : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ Lof blkR blkI), ∀ u : Fin Sd → ℝ, Adm u →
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
      native_cross_statopia_math_node_2413601690_d3070dfa Sd (Sd + d + 1) hW0 Adm (Lof blkR blkI)
        hLd hLin hLout hLw hnonneg hAdm_step
    have hcoord_step : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ Lof blkR blkI), ∀ (u : Fin Sd → ℝ)
        (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → (∀ k : Fin d, u (coordIdx k) = x k) → Adm u →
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
    have hfold_inv : ∀ (l : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN), (∀ Th ∈ l, Th ∈ Lof blkR blkI) →
        ∀ (v : Fin Sd → ℝ) (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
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
      exact native_cross_statopia_math_node_3282265903_5bbbd0b6 d hd ell c A hA hc i0 hi0 blkR blkI e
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
  have native_cross_statopia_math_node_1149439816_c4a81d2a : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ (k : Fin d)
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d) < (k : Fin d)), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    ∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((((i : ℕ) / pre k) % K k) * pre k) := by
    intro d hd ℓ
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ (k : Fin d)
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d) < (k : Fin d)), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    show ∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((((i : ℕ) / pre k) % K k) * pre k)
    intro i
    classical
    let Q : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (k : Fin d).val), K k'
    let S : TI → ℕ := fun k => ∑ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (k : Fin d).val), ((((i : ℕ) / pre k') % K k') * pre k')
    have hQunf : ∀ k : TI, Q k = ∏ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (k : Fin d).val), K k' := fun k => rfl
    have hSunf : ∀ k : TI, S k = ∑ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (k : Fin d).val), ((((i : ℕ) / pre k') % K k') * pre k') := fun k => rfl
    have hpreunf : ∀ k : TI, pre k = ∏ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d).val < (k : Fin d).val), K k' := fun k => rfl
    have hNblk : Nblk = ∏ k : TI, K k := rfl
    have hKpos : ∀ k : TI, 0 < K k := by
      intro k
      show 0 < 2 ^ (ℓ (k : Fin d))
      positivity
    have hTI_le : ∀ k : TI, 1 ≤ (k : Fin d).val := by
      intro k
      rcases Nat.eq_zero_or_pos (k : Fin d).val with h | h
      · exfalso
        have hi0 : (i0 : Fin d).val = 0 := rfl
        exact k.2 (Fin.ext (by omega))
      · exact h
    have hmod : ∀ (x a b : ℕ), 1 ≤ b → x % (a * b) = x % a + a * (x / a % b) := by
      intro x a b hb
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha
        simp
      · set q := x / a with hq
        set r := x % a with hr
        have hqx : x = a * q + r := by
          rw [hq, hr]
          exact (Nat.div_add_mod x a).symm
        have hqb : q = b * (q / b) + q % b := (Nat.div_add_mod q b).symm
        have haq : a * q = a * (q % b) + (a * b) * (q / b) := by
          conv_lhs => rw [hqb]
          ring
        have hbound : a * (q % b) + r < a * b := by
          have h1 : q % b < b := Nat.mod_lt q (by omega)
          have h2 : r < a := by rw [hr]; exact Nat.mod_lt x ha
          have h3 : a * (q % b) ≤ a * (b - 1) := Nat.mul_le_mul_left a (by omega)
          have h4 : a * (b - 1) + a = a * b := by
            rw [← Nat.mul_succ]
            congr 1
            omega
          omega
        have hconv : (a * (q % b) + (a * b) * (q / b)) + r = (a * (q % b) + r) + (a * b) * (q / b) := by ring
        rw [hqx, haq, hconv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]
        exact Nat.add_comm _ _
    let P : ℕ → Prop := fun m => ∀ k : TI, (k : Fin d).val = m → S k = (i : ℕ) % Q k
    have key : ∀ m, P m := by
      intro m
      refine Nat.strong_induction_on m ?_
      intro n ih
      intro k hk
      rcases n with _ | _ | m'
      · have h1 := hTI_le k
        omega
      · have hpre1 : pre k = 1 := by
          rw [hpreunf]
          apply Finset.prod_eq_one
          intro k' hk'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
          exfalso
          have h1 := hTI_le k'
          omega
        have hsingle : (Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (k : Fin d).val)) = {k} := by
          ext k'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            have h1 := hTI_le k'
            have h2 : (k' : Fin d).val = (k : Fin d).val := by omega
            exact Subtype.ext (Fin.ext h2)
          · intro h
            rw [h]
        have hQ1 : Q k = K k := by
          rw [hQunf, hsingle]
          simp
        have hSel : S k = (i : ℕ) % K k := by
          rw [hSunf, hsingle]
          simp [hpre1]
        rw [hSel, hQ1]
      · let kprev : TI := ⟨⟨m' + 1, by omega⟩, by
          intro h
          have hv : m' + 1 = (i0 : Fin d).val := congrArg Fin.val h
          have hi0 : (i0 : Fin d).val = 0 := rfl
          omega⟩
        have hkprev : (kprev : Fin d).val = m' + 1 := rfl
        have hIH : P (m' + 1) := ih (m' + 1) (by omega)
        have hIH' : S kprev = (i : ℕ) % Q kprev := hIH kprev hkprev
        have hfil : (Finset.univ.filter (fun k' : TI => (k' : Fin d).val < (k : Fin d).val)) = (Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (kprev : Fin d).val)) := by
          ext k'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hprek : pre k = Q kprev := by
          simp only [hpreunf, hQunf, hfil]
        have hsplit : (Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (k : Fin d).val)) = insert k (Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (kprev : Fin d).val)) := by
          ext k'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h
            rcases Nat.eq_or_lt_of_le h with he | hlt
            · exact Or.inl (Subtype.ext (Fin.ext he))
            · exact Or.inr (by omega)
          · intro h
            rcases h with h | h
            · rw [h]
            · omega
        have hknot : k ∉ (Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (kprev : Fin d).val)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hQk : Q k = pre k * K k := by
          rw [hprek]
          rw [hQunf, hsplit, Finset.prod_insert hknot]
          exact Nat.mul_comm _ _
        have hSk : S k = S kprev + ((((i : ℕ) / pre k) % K k) * pre k) := by
          rw [hSunf]
          rw [hsplit, Finset.sum_insert hknot]
          exact Nat.add_comm _ _
        have hmodk := hmod (i : ℕ) (pre k) (K k) (by have h := hKpos k; omega)
        calc S k = S kprev + ((((i : ℕ) / pre k) % K k) * pre k) := hSk
          _ = (i : ℕ) % Q kprev + ((((i : ℕ) / pre k) % K k) * pre k) := by rw [hIH']
          _ = (i : ℕ) % pre k + pre k * (((i : ℕ) / pre k) % K k) := by rw [← hprek]; ring
          _ = (i : ℕ) % (pre k * K k) := hmodk.symm
          _ = (i : ℕ) % Q k := by rw [hQk]
    have hSmain : ∀ k : TI, S k = (i : ℕ) % Q k := fun k => key (k : Fin d).val k rfl
    let ktop : TI := ⟨⟨d - 1, by omega⟩, by
      intro h
      have hv : d - 1 = (i0 : Fin d).val := congrArg Fin.val h
      have hi0 : (i0 : Fin d).val = 0 := rfl
      omega⟩
    have htopfilter : (Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (ktop : Fin d).val)) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hlt : (x : Fin d).val < d := (x : Fin d).isLt
      have hkt : (ktop : Fin d).val = d - 1 := rfl
      omega
    have hQtop : Q ktop = Nblk := by
      simp only [hQunf, htopfilter, hNblk]
    have hStop : S ktop = ∑ k : TI, ((((i : ℕ) / pre k) % K k) * pre k) := by
      simp only [hSunf, htopfilter]
    have hiN : (i : ℕ) % Q ktop = (i : ℕ) := by
      rw [hQtop]
      exact Nat.mod_eq_of_lt i.isLt
    rw [← hStop, hSmain ktop, hiN]
  have native_cross_statopia_math_node_1270382841_961a5620 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    let TB := (k : TI) → Fin (K k)
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % K k,
        Nat.mod_lt _ (by show (0 : ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1; dsimp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let chi : TB → (k : TI) → Fin 2 := fun ab k =>
      ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num : (0 : ℕ) < 2)⟩
    let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
    (∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k)) →
      ∀ i : Fin Nblk, first i ↔ ∀ (j : ℕ), j < (i : ℕ) → chi (dec j) ≠ chi (dec (i : ℕ)) := by
    intro d hd ℓ i0 TI K pre Nblk TB dec chi first hdec i
    have hdec' : ∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k) := hdec
    have hinj : Function.Injective (fun i : Fin Nblk => dec (i : ℕ)) := by
      intro a b hab
      apply Fin.ext
      have hab' : dec (a : ℕ) = dec (b : ℕ) := hab
      rw [hdec' a, hdec' b, hab']
    constructor
    · intro hf j hj heq
      have key : ∀ k : TI, (dec (i : ℕ) k : ℕ) ≤ (dec j k : ℕ) := by
        intro k
        have hv : ((chi (dec j)) k).val = ((chi (dec (i : ℕ))) k).val := by rw [heq]
        have h1 : (dec j k : ℕ) % 2 = (dec (i : ℕ) k : ℕ) % 2 := hv
        have h2 : (dec (i : ℕ) k : ℕ) % 2 = (dec (i : ℕ) k : ℕ) := Nat.mod_eq_of_lt (hf k)
        have h3 : (dec (i : ℕ) k : ℕ) = (dec j k : ℕ) % 2 := by rw [h2] at h1; exact h1.symm
        have h4 : (dec j k : ℕ) % 2 ≤ (dec j k : ℕ) := Nat.mod_le _ _
        omega
      have hsum_le : ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k) ≤ ∑ k : TI, ((dec j k : ℕ) * pre k) := by
        apply Finset.sum_le_sum
        intro k _
        gcongr
        exact key k
      have hjlt : j < Nblk := by
        have hi : (i : ℕ) < Nblk := i.isLt
        omega
      have h1 : j = ∑ k : TI, ((dec j k : ℕ) * pre k) := hdec' ⟨j, hjlt⟩
      have h2 : (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k) := hdec' i
      omega
    · intro hall
      by_contra hnf
      have hk0exists : ∃ k : TI, 2 ≤ (dec (i : ℕ) k : ℕ) := by
        by_contra hcon
        push_neg at hcon
        exact hnf hcon
      obtain ⟨k₀, hk₀⟩ := hk0exists
      let d0 : ℕ := (dec (i : ℕ) k₀ : ℕ)
      have hd0lt : d0 < K k₀ := (dec (i : ℕ) k₀).isLt
      have hd0mod : d0 % 2 < K k₀ := by
        have h1 : d0 % 2 ≤ d0 := Nat.mod_le _ _
        omega
      let d' : TB := fun k =>
        ⟨if k = k₀ then d0 % 2 else (dec (i : ℕ) k : ℕ), by
          by_cases hk : k = k₀
          · rw [hk, if_pos rfl]
            exact hd0mod
          · rw [if_neg hk]
            exact (dec (i : ℕ) k).isLt⟩
      have hd'_same : (d' k₀ : ℕ) = d0 % 2 := by
        show (if k₀ = k₀ then d0 % 2 else (dec (i : ℕ) k₀ : ℕ)) = d0 % 2
        rw [if_pos rfl]
      have hd'_ne : ∀ k : TI, k ≠ k₀ → (d' k : ℕ) = (dec (i : ℕ) k : ℕ) := by
        intro k hk
        show (if k = k₀ then d0 % 2 else (dec (i : ℕ) k : ℕ)) = (dec (i : ℕ) k : ℕ)
        rw [if_neg hk]
      have hKpos : ∀ k : TI, 0 < K k := by
        intro k
        show 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
        dsimp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]
        positivity
      have hpre_pos : 0 < pre k₀ := by
        show 0 < ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k₀.1), K k'
        exact Finset.prod_pos (fun k' _ => hKpos k')
      have hcardTB : Fintype.card TB = Nblk := by
        show Fintype.card ((k : TI) → Fin (K k)) = ∏ k : TI, K k
        rw [Fintype.card_pi]
        simp
      have hcard : Fintype.card (Fin Nblk) = Fintype.card TB := by
        rw [Fintype.card_fin, hcardTB]
      have hsurj : Function.Surjective (fun i : Fin Nblk => dec (i : ℕ)) := by
        let e : Fin Nblk ≃ TB := Fintype.equivOfCardEq hcard
        have hg : Function.Injective (fun i : Fin Nblk => e.symm (dec (i : ℕ))) := by
          intro a b hab
          exact hinj (e.symm.injective hab)
        have hgs : Function.Surjective (fun i : Fin Nblk => e.symm (dec (i : ℕ))) :=
          (Finite.injective_iff_surjective (f := fun i : Fin Nblk => e.symm (dec (i : ℕ)))).mp hg
        intro y
        obtain ⟨a₀, ha₀⟩ := hgs (e.symm y)
        exact ⟨a₀, e.symm.injective ha₀⟩
      have hsum_lt : ∑ k : TI, ((d' k : ℕ) * pre k) < ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k) := by
        apply Finset.sum_lt_sum
        · intro k _
          by_cases hk : k = k₀
          · rw [hk, hd'_same]
            gcongr
            exact Nat.mod_le d0 2
          · rw [hd'_ne k hk]
        · refine ⟨k₀, Finset.mem_univ k₀, ?_⟩
          rw [hd'_same]
          have h1 : d0 % 2 < d0 := by
            have h2 : d0 % 2 < 2 := Nat.mod_lt _ (by norm_num)
            omega
          exact Nat.mul_lt_mul_of_pos_right h1 hpre_pos
      obtain ⟨j₀, hj₀⟩ := hsurj d'
      let j : ℕ := (j₀ : ℕ)
      have hjsum : j = ∑ k : TI, ((d' k : ℕ) * pre k) := by
        have h := hdec' j₀
        have hj₀' : dec (j₀ : ℕ) = d' := hj₀
        rw [hj₀'] at h
        exact h
      have hilt : (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k) := hdec' i
      have hj_lt : j < (i : ℕ) := by omega
      have hdj : dec j = d' := hj₀
      have hchi : chi (dec j) = chi (dec (i : ℕ)) := by
        rw [hdj]
        funext k
        apply Fin.ext
        show (d' k : ℕ) % 2 = (dec (i : ℕ) k : ℕ) % 2
        by_cases hk : k = k₀
        · rw [hk, hd'_same]
          exact Nat.mod_eq_of_lt (Nat.mod_lt d0 (by norm_num : (0 : ℕ) < 2))
        · rw [hd'_ne k hk]
      exact hall j hj_lt hchi
  exact ⟨native_cross_statopia_math_node_3282265903_5bbbd0b6,native_cross_statopia_math_node_1793012228_cde4affc,native_cross_statopia_math_node_1149439816_c4a81d2a,native_cross_statopia_math_node_1270382841_961a5620⟩
  /- @proof-region region.target-node.session.40a7708cd005e896 end -/

end

end Statlib.Imported

