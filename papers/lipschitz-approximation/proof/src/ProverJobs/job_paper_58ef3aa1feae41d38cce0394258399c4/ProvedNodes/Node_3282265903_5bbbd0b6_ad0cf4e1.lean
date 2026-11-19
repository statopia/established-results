import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1318490083_25ca0857_47223828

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
theorem statopia_math_node_3282265903_5bbbd0b6 : ∀ (d : ℕ) (hd : 2 ≤ d) (ell : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (levK ell k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (levK ell k), |c a| ≤ A)
    (i0 : Fin d) (hi0 : (i0 : ℕ) = 0),
    let TI := {k : Fin d // k ≠ i0};
    let Eta := TI → Fin 2;
    let Kp : ℕ := levK ell i0;
    let pre : TI → ℕ :=
      fun k => ∏ k' ∈ (Finset.univ.filter (fun k' : TI => k'.1 < k.1)), levK ell k'.1;
    let dec : ℕ → (k : TI) → Fin (levK ell k.1) :=
      fun i k => ⟨(i / pre k) % levK ell k.1, Nat.mod_lt _ (Nat.two_pow_pos (ell k.1))⟩;
    let Nblk : ℕ := ∏ k : TI, levK ell k.1;
    let cell : (b : Fin Kp) → ((k : TI) → Fin (levK ell k.1)) →
        ((k : Fin d) → Fin (levK ell k)) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩;
    let Rfun : ((k : TI) → Fin (levK ell k.1)) → (Fin d → ℝ) → ℝ :=
      fun ab x => ∑ k : TI, (A / mesh ell k.1) * max (((ab k : ℕ) : ℝ) * mesh ell k.1 - x k.1) 0;
    let mfun : ((k : TI) → Fin (levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x => ∑ k : TI,
        (|c (cell b ab)| / mesh ell k.1) * max (((ab k : ℕ) : ℝ) * mesh ell k.1 - x k.1) 0;
    let qfun : ((k : TI) → Fin (levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x => (2 * |c (cell b ab)| / mesh ell i0) *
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
      (List.range Nblk).flatMap (fun i =>
        (i, (none : Option (Fin Kp))) :: (List.finRange Kp).map (fun b => (i, some b)));
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St :=
      fun st p => (match p.2 with
        | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
        | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b));
    let Pterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).1;
    let Nterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).2;
    let Sd : ℕ := 2 ^ d + 3 * d - 2;
    ∀ (blkR : (i : Fin Nblk) → Fin 2 → SSNN) (blkI : (i : Fin Nblk) → Fin Kp → SSNN)
      (e : Fin Sd ≃ (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d),
      let embed : (Fin d → ℝ) → Fin Sd → ℝ :=
        fun x i => (match e i with
          | Sum.inl _ => 0
          | Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr k) => x k);
      let coefIdx : Eta → Fin 2 → Fin Sd := fun eta sigma => e.symm (Sum.inl (eta, sigma));
      let geoIdx : TI → Fin 2 → Fin Sd := fun k gamma => e.symm (Sum.inr (Sum.inl (k, gamma)));
      let coordIdx : Fin d → Fin Sd := fun k => e.symm (Sum.inr (Sum.inr k));
      let L : List SSNN := (List.finRange Nblk).flatMap (fun (i : Fin Nblk) =>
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
          x ∈ unitCube d →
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
          x ∈ unitCube d →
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
      ∀ (x : Fin d → ℝ), x ∈ unitCube d → ∀ (eta : Eta) (sigma : Fin 2),
        List.foldl (fun (u : Fin Sd → ℝ) (Th : SSNN) =>
            (if h : Th.dim 0 = Sd ∧ Th.dim (Th.depth + 1) = Sd then
              (fun iF : Fin Sd => Th.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
            else u)) (embed x) L (coefIdx eta sigma) =
          (if (sigma : ℕ) = 0 then Pterm x eta else Nterm x eta) := by
  /- @proof-region region.target-node.session.9ce9a00a707c3e8a begin -/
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
  let F : (Fin Sd → ℝ) → SSNN → (Fin Sd → ℝ) := fun u Th =>
    if h : Th.dim 0 = Sd ∧ Th.dim (Th.depth + 1) = Sd then
      (fun iF : Fin Sd => Th.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
    else u
  have foldl_append : ∀ (l₁ l₂ : List SSNN) (b : Fin Sd → ℝ),
      (l₁ ++ l₂).foldl F b = l₂.foldl F (l₁.foldl F b) := by
    intro l₁ l₂ b
    induction l₁ generalizing b with
    | nil => rfl
    | cons a t ih => exact ih (F b a)
  have foldl_map' : ∀ (l : List (Fin Nblk)) (g : Fin Nblk → SSNN) (b : Fin Sd → ℝ),
      (l.map g).foldl F b = l.foldl (fun b a => F b (g a)) b := by
    intro l g b
    induction l generalizing b with
    | nil => rfl
    | cons a t ih => exact ih (F b (g a))
  have flatMap_cons' : ∀ (a : Fin Nblk) (t : List (Fin Nblk)) (g : Fin Nblk → List SSNN),
      (a :: t).flatMap g = g a ++ t.flatMap g := fun a t g => rfl
  have foldl_flatMap' : ∀ (l : List (Fin Nblk)) (g : Fin Nblk → List SSNN) (b : Fin Sd → ℝ),
      (l.flatMap g).foldl F b = l.foldl (fun b a => (g a).foldl F b) b := by
    intro l g b
    induction l generalizing b with
    | nil => rfl
    | cons a t ih =>
        rw [flatMap_cons' a t g, foldl_append]
        exact ih _
  have F_eval : ∀ (Th : SSNN) (u : Fin Sd → ℝ)
      (h0 : Th.dim 0 = Sd) (hout : Th.dim (Th.depth + 1) = Sd),
      F u Th = fun iF => Th.eval (fun k => u (Fin.cast h0 k)) (Fin.cast hout.symm iF) := by
    intro Th u h0 hout
    simp only [F]
    rw [dif_pos (show Th.dim 0 = Sd ∧ Th.dim (Th.depth + 1) = Sd from ⟨h0, hout⟩)]
  have hR_apply : ∀ (i : Fin Nblk) (sigma : Fin 2) (x : Fin d → ℝ) (u : Fin Sd → ℝ),
      x ∈ unitCube d →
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
      x ∈ unitCube d →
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
  have mesh_pos : ∀ (k : Fin d), (0 : ℝ) < mesh ell k := by
    intro k
    have hk : (0 : ℝ) < ((levK ell k : ℕ) : ℝ) := by
      show (0 : ℝ) < ((2 ^ ell k : ℕ) : ℝ)
      exact_mod_cast Nat.two_pow_pos (ell k)
    simp only [mesh]
    exact inv_pos.mpr hk
  have Rfun_nonneg : ∀ (ab : (k : TI) → Fin (levK ell k.1)) (y : Fin d → ℝ), 0 ≤ Rfun ab y := by
    intro ab y
    simp only [Rfun]
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (div_nonneg hA (le_of_lt (mesh_pos k.1))) (le_max_right _ _)
  have foldl_congr' : ∀ (l : List SSNN) (b : Fin Sd → ℝ) (g : (Fin Sd → ℝ) → SSNN → (Fin Sd → ℝ)),
      (∀ (b : Fin Sd → ℝ) (a : SSNN), g b a = F b a) → l.foldl g b = l.foldl F b := by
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
    have hsep := (statopia_math_node_1318490083_25ca0857 d hd ell) i' i hi'N hiN hi'i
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
  let gL : Fin Nblk → List SSNN := fun i =>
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
  have reset_noop : ∀ (P : St) (ab : (k : TI) → Fin (levK ell k.1)) (y : Fin d → ℝ),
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
      x ∈ unitCube d →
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
      x ∈ unitCube d →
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
  have reset_untouched : ∀ (P : St) (ab : (k : TI) → Fin (levK ell k.1)) (y : Fin d → ℝ)
      (eta : Eta), ¬ (∀ k : TI, eta k = chi ab k) → reset P ab y eta = P y eta := by
    intro P ab y eta h
    simp only [reset]
    rw [dif_neg h]
  have insP_untouched : ∀ (P : St) (ab : (k : TI) → Fin (levK ell k.1)) (b : Fin Kp)
      (y : Fin d → ℝ) (eta : Eta), ¬ (∀ k : TI, eta k = chi ab k) →
      insP P ab b y eta = P y eta := by
    intro P ab b y eta h
    simp only [insP]
    rw [dif_neg h]
  have insN_untouched : ∀ (N : St) (ab : (k : TI) → Fin (levK ell k.1)) (b : Fin Kp)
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
  have reset_chi : ∀ (P : St) (ab : (k : TI) → Fin (levK ell k.1)) (y : Fin d → ℝ),
      reset P ab y (chi ab) = min (P y (chi ab)) (Rfun ab y) := by
    intro P ab y
    simp only [reset]
    rw [dif_pos (fun _ => True.intro)]
  have insP_chi : ∀ (P : St) (ab : (k : TI) → Fin (levK ell k.1)) (b : Fin Kp) (y : Fin d → ℝ),
      insP P ab b y (chi ab) =
        (if 0 ≤ c (cell b ab) then max (P y (chi ab)) (qfun ab b y - mfun ab b y) else P y (chi ab)) := by
    intro P ab b y
    simp only [insP]
    rw [dif_pos (fun _ => True.intro)]
  have insN_chi : ∀ (N : St) (ab : (k : TI) → Fin (levK ell k.1)) (b : Fin Kp) (y : Fin d → ℝ),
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
      x ∈ unitCube d →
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
      x ∈ unitCube d →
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
      x ∈ unitCube d →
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
      x ∈ unitCube d →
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
      x ∈ unitCube d →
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
      x ∈ unitCube d →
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
      x ∈ unitCube d →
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
        show ([blkR i 0, blkR i 1] : List SSNN).foldl F u = F (F u (blkR i 0)) (blkR i 1) from rfl]
      rw [hins.1 e, gO_fold]
    · intro e
      rw [gL_fold i u, dif_pos hns,
        show ([blkR i 0, blkR i 1] : List SSNN).foldl F u = F (F u (blkR i 0)) (blkR i 1) from rfl]
      rw [hins.2 e, gO_fold]
  have per_index_skip : ∀ (i : Fin Nblk) (x : Fin d → ℝ) (u : Fin Sd → ℝ) (st : St × St),
      x ∈ unitCube d →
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
  have insP_fold_frame : ∀ (ab : (k : TI) → Fin (levK ell k.1)) (bs : List (Fin Kp))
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
  have insN_fold_frame : ∀ (ab : (k : TI) → Fin (levK ell k.1)) (bs : List (Fin Kp))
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
      x ∈ unitCube d →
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
      x ∈ unitCube d →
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
        show ([blkR i 0, blkR i 1] : List SSNN).foldl F u = F (F u (blkR i 0)) (blkR i 1) from rfl]
      exact hstep (F (F u (blkR i 0)) (blkR i 1))
        (blkR_pair_adm i x u hx hnn hcoord hgeo).1
        (blkR_pair_adm i x u hx hnn hcoord hgeo).2.1
        (blkR_pair_adm i x u hx hnn hcoord hgeo).2.2
    · rw [dif_neg hns,
        show ([] : List SSNN).foldl F u = u from rfl]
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
  /- @proof-region region.target-node.session.9ce9a00a707c3e8a end -/

end
end Statlib.Imported

