import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3270551141_41c526e2_4256901a

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1080757272_0905e82e : ∀ (d : ℕ) (sigma : Equiv.Perm (Fin d)),
    (∀ (s C : ℝ) (f : (Fin d → ℝ) → ℝ), f ∈ HolderClass d s C →
        (fun y : Fin d → ℝ => f (fun i : Fin d => y (sigma i))) ∈ HolderClass d s C) ∧
    (∀ (s : ℝ) (f : (Fin d → ℝ) → ℝ), f ∈ HolderClass d s 1 →
        (fun y : Fin d → ℝ => f (fun i : Fin d => y (sigma i))) ∈ HolderClass d s 1) ∧
    (∀ (s C : ℝ) (f : (Fin d → ℝ) → ℝ), f ∈ HolderClass d s C →
        ∀ (K : ℕ) (alpha : Fin d → ℕ) (x : Fin d → ℝ),
          midxNorm alpha ≤ Nat.ceil s - 1 →
          TKalpha K f alpha (fun i : Fin d => x (sigma i)) =
            TKalpha K (fun y : Fin d → ℝ => f (fun i : Fin d => y (sigma i)))
              (fun i : Fin d => alpha (sigma.symm i)) x) ∧
    (∀ (s C : ℝ) (f : (Fin d → ℝ) → ℝ), f ∈ HolderClass d s C →
        ∀ (K : ℕ) (alpha : Fin d → ℕ) (x : Fin d → ℝ),
          midxNorm alpha ≤ Nat.ceil s - 1 →
          TKalpha K f alpha x =
            TKalpha K (fun y : Fin d → ℝ => f (fun i : Fin d => y (sigma i)))
              (fun i : Fin d => alpha (sigma.symm i)) (fun i : Fin d => x (sigma.symm i))) ∧
    (∀ (W D : ℕ), d ≤ W → ∀ N : ReLUNet W D,
        ∃ N' : ReLUNet W D,
          netFun (d := d) N' =
              (fun x : Fin d → ℝ => netFun (d := d) N (fun i : Fin d => x (sigma i))) ∧
            ReLUNet.rho d N' ≤ ReLUNet.rho d N ∧
            (∀ B : ℝ, (∀ z ∈ unitCube d, |netFun (d := d) N z| ≤ B) →
              ∀ x ∈ unitCube d, |netFun (d := d) N' x| ≤ B)) := by
  /- @proof-region region.target-node.session.11b9a4135f67320a begin -/
  intro d sigma
  have l2norm_perm : ∀ {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n) (v : n → ℝ),
      l2norm (fun i : m => v (e i)) = l2norm v := by
    intro m n hm hn e v
    unfold l2norm
    simpa using congrArg Real.sqrt (Equiv.sum_comp e (fun i => v i ^ 2))
  have opNorm_submatrix : ∀ {a b b' : Type} [Fintype a] [Fintype b] [Fintype b']
      (A : Matrix a b' ℝ) (e : b ≃ b'),
      opNorm (A.submatrix id ⇑e) = opNorm A := by
    intro a b b' ha hb hb' A e

    have hmv : ∀ v : b → ℝ,
        (A.submatrix id ⇑e).mulVec v = A.mulVec (fun k : b' => v (e.symm k)) := by
      intro v
      simpa using Matrix.submatrix_mulVec_equiv A v (id : a → a) (e : b ≃ b')
    unfold opNorm
    congr 1
    ext r
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun k : b' => v (e.symm k), ?_, ?_⟩
      · intro h0
        apply hv
        funext j
        have := congrFun h0 (e j)
        simpa using this
      · rw [hmv v, l2norm_perm e.symm v]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun j : b => w (e j), ?_, ?_⟩
      · intro h0
        apply hw
        funext k
        have := congrFun h0 (e.symm k)
        simpa using this
      · have hnum : l2norm ((A.submatrix id ⇑e).mulVec (fun j : b => w (e j)))
            = l2norm (A.mulVec w) := by
          rw [hmv (fun j : b => w (e j))]
          congr 1
          funext k
          simp
        rw [hnum, l2norm_perm e w]
  have runLayers_congr : ∀ {W : ℕ} (l : List (Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ)))
      (y z : Fin W → ℝ), y = z → runLayers y l = runLayers z l := by
    intro W l
    induction l with
    | nil =>
      intro y z h
      exact h
    | cons p l ih =>
      intro y z h
      cases l with
      | nil =>
        show affineMap p.1 p.2 y = affineMap p.1 p.2 z
        rw [h]
      | cons q rest =>
        show runLayers (reluVec (affineMap p.1 p.2 y)) (q :: rest)
            = runLayers (reluVec (affineMap p.1 p.2 z)) (q :: rest)
        rw [h]
  have affineMap_transport : ∀ {W : ℕ} (M : Matrix (Fin W) (Fin W) ℝ) (b : Fin W → ℝ)
      (e : Equiv.Perm (Fin W)) (y : Fin W → ℝ),
      affineMap (M.submatrix id ⇑e) b y = affineMap M b (y ∘ ⇑e.symm) := by
    intro W M b e y
    have h := Matrix.submatrix_mulVec_equiv M y (id : Fin W → Fin W) (e : Fin W ≃ Fin W)
    funext i
    show ((M.submatrix id ⇑e).mulVec y) i + b i = (M.mulVec (y ∘ ⇑e.symm)) i + b i
    rw [h]
    simp
  have exists_ext : ∀ (d W : ℕ) (hdW : d ≤ W) (sigma : Equiv.Perm (Fin d)),
      ∃ e : Equiv.Perm (Fin W),
        (∀ (i : Fin W) (h : (i : ℕ) < d),
            (e i : ℕ) < d ∧ (e i : ℕ) = ((sigma ⟨(i : ℕ), h⟩ : Fin d) : ℕ)) ∧
        (∀ (i : Fin W), ¬ (i : ℕ) < d → e i = i) := by
    intro d W hdW sigma
    set f : Fin W → Fin W := fun i =>
      if h : (i : ℕ) < d then
        ⟨((sigma ⟨(i : ℕ), h⟩ : Fin d) : ℕ), lt_of_lt_of_le (sigma ⟨(i : ℕ), h⟩).isLt hdW⟩
      else i with hf
    have hfval : ∀ (i : Fin W) (h : (i : ℕ) < d),
        (f i : ℕ) = ((sigma ⟨(i : ℕ), h⟩ : Fin d) : ℕ) := by
      intro i h
      simp only [hf, dif_pos h]
    have hfid : ∀ (i : Fin W), ¬ (i : ℕ) < d → f i = i := by
      intro i h
      simp only [hf, dif_neg h]
    have hfdir : ∀ (i : Fin W) (h : (i : ℕ) < d), (f i : ℕ) < d := by
      intro i h
      rw [hfval i h]
      exact (sigma ⟨(i : ℕ), h⟩).isLt
    have hinj : Function.Injective f := by
      intro i j hij
      by_cases hi : (i : ℕ) < d
      · by_cases hj : (j : ℕ) < d
        · have hv : ((sigma ⟨(i : ℕ), hi⟩ : Fin d) : ℕ)
              = ((sigma ⟨(j : ℕ), hj⟩ : Fin d) : ℕ) := by
            have h : (f i : ℕ) = (f j : ℕ) := congrArg (fun t : Fin W => (t : ℕ)) hij
            rw [hfval i hi, hfval j hj] at h
            exact h
          have hd : (⟨(i : ℕ), hi⟩ : Fin d) = ⟨(j : ℕ), hj⟩ :=
            sigma.injective (Fin.ext hv)
          exact Fin.ext (congrArg (fun t : Fin d => (t : ℕ)) hd)
        · have hgt : ¬ ((f j : ℕ) < d) := by
            rw [hfid j hj]
            exact hj
          have hve : (f i : ℕ) = (f j : ℕ) := congrArg (fun t : Fin W => (t : ℕ)) hij
          exact absurd (hve ▸ hfdir i hi) hgt
      · by_cases hj : (j : ℕ) < d
        · have hgt : ¬ ((f i : ℕ) < d) := by
            rw [hfid i hi]
            exact hi
          have hve : (f i : ℕ) = (f j : ℕ) := congrArg (fun t : Fin W => (t : ℕ)) hij
          exact absurd (hve.symm ▸ hfdir j hj) hgt
        · rw [hfid i hi, hfid j hj] at hij
          exact hij
    have hsurj : Function.Surjective f := by
      intro j
      by_cases hj : (j : ℕ) < d
      · have hlt : ((sigma.symm ⟨(j : ℕ), hj⟩ : Fin d) : ℕ) < W :=
          lt_of_lt_of_le (sigma.symm ⟨(j : ℕ), hj⟩).isLt hdW
        refine ⟨⟨((sigma.symm ⟨(j : ℕ), hj⟩ : Fin d) : ℕ), hlt⟩, ?_⟩
        apply Fin.ext
        rw [hfval _ (sigma.symm ⟨(j : ℕ), hj⟩).isLt]
        have hpd : (⟨((sigma.symm ⟨(j : ℕ), hj⟩ : Fin d) : ℕ),
            (sigma.symm ⟨(j : ℕ), hj⟩).isLt⟩ : Fin d) = sigma.symm ⟨(j : ℕ), hj⟩ :=
          Fin.ext rfl
        rw [hpd]
        simp
      · exact ⟨j, hfid j hj⟩
    refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_, ?_⟩
    · intro i h
      constructor
      · show ((Equiv.ofBijective f ⟨hinj, hsurj⟩) i : ℕ) < d
        rw [show (Equiv.ofBijective f ⟨hinj, hsurj⟩) i = f i from rfl]
        exact hfdir i h
      · show ((Equiv.ofBijective f ⟨hinj, hsurj⟩) i : ℕ)
            = ((sigma ⟨(i : ℕ), h⟩ : Fin d) : ℕ)
        rw [show (Equiv.ofBijective f ⟨hinj, hsurj⟩) i = f i from rfl]
        exact hfval i h
    · intro i h
      show (Equiv.ofBijective f ⟨hinj, hsurj⟩) i = i
      rw [show (Equiv.ofBijective f ⟨hinj, hsurj⟩) i = f i from rfl]
      exact hfid i h
  have ofFn_cons : ∀ {W D : ℕ} (g : Fin (D + 1) → Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ)),
      List.ofFn g = g 0 :: List.ofFn (fun i : Fin D => g i.succ) := by
    intro W D
    induction D with
    | zero =>
      intro g
      rw [List.ofFn_succ']
      have hlast : (Fin.last 0 : Fin 1) = 0 := Fin.ext rfl
      simp [hlast]
    | succ D ih =>
      intro g
      rw [List.ofFn_succ']
      rw [ih (fun i : Fin (D + 1) => g i.castSucc)]
      rw [List.ofFn_succ']
      have h1 : (Fin.castSucc (0 : Fin (D + 1))) = (0 : Fin (D + 2)) := Fin.ext rfl
      have h2 : (Fin.last D).succ = (Fin.last (D + 1)) := Fin.ext rfl
      have hfun : (fun i : Fin D => g i.succ.castSucc) = (fun i : Fin D => g i.castSucc.succ) := by
        funext i
        exact congrArg g (Fin.ext rfl)
      rw [h1, h2, hfun]
      simp [List.concat]
  have runLayers_transport : ∀ {W : ℕ}
      (l : List (Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ)))
      (p q : Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ)) (y z : Fin W → ℝ),
      affineMap p.1 p.2 y = affineMap q.1 q.2 z →
      runLayers y (p :: l) = runLayers z (q :: l) := by
    intro W l
    induction l with
    | nil =>
      intro p q y z h
      exact h
    | cons r rest ih =>
      intro p q y z h
      show runLayers (reluVec (affineMap p.1 p.2 y)) (r :: rest)
          = runLayers (reluVec (affineMap q.1 q.2 z)) (r :: rest)
      exact ih r r _ _ (by rw [h])
  have pad_perm : ∀ (d W : ℕ) (e : Equiv.Perm (Fin W)) (sigma : Equiv.Perm (Fin d)),
      (∀ (i : Fin W) (h : (i : ℕ) < d),
          (e i : ℕ) < d ∧ (e i : ℕ) = ((sigma ⟨(i : ℕ), h⟩ : Fin d) : ℕ)) →
      (∀ (i : Fin W), ¬ (i : ℕ) < d → e i = i) →
      ∀ x : Fin d → ℝ,
        (fun i : Fin W => if h : (i : ℕ) < d then x ⟨(i : ℕ), h⟩ else 0) ∘ ⇑e
          = fun i : Fin W =>
              (if h : (i : ℕ) < d then x (sigma ⟨(i : ℕ), h⟩) else 0) := by
    intro d W e sigma h1 h2 x
    funext i
    simp only [Function.comp_apply]
    by_cases hi : (i : ℕ) < d
    · rw [dif_pos hi, dif_pos (h1 i hi).1]
      exact congrArg x (Fin.ext (h1 i hi).2)
    · have hni : ¬ (((e i : Fin W) : ℕ) < d) := by
        rw [h2 i hi]
        exact hi
      rw [dif_neg hni, dif_neg hi]
  have splitNorm_perm : ∀ {W : ℕ} (e : Equiv.Perm (Fin W))
      (M : Matrix (Fin W) (Fin W) ℝ) (I J : Finset (Fin W)),
      splitNorm (M.submatrix id ⇑e) I J = splitNorm M I (J.map e.toEmbedding) := by
    intro W e M I J
    set K := J.map e.toEmbedding with hK
    have hmaps : ∀ j : ↥J, e (j : Fin W) ∈ K := by
      intro j
      rw [hK]
      exact Finset.mem_map_of_mem e.toEmbedding j.2
    have kinj : Function.Injective (fun j : ↥J => (⟨e (j : Fin W), hmaps j⟩ : ↥K)) := by
      intro a b hab
      have h : e (a : Fin W) = e (b : Fin W) := congrArg (fun t : ↥K => (t : Fin W)) hab
      exact Subtype.ext (e.injective h)
    have ksurj : Function.Surjective (fun j : ↥J => (⟨e (j : Fin W), hmaps j⟩ : ↥K)) := by
      intro k
      obtain ⟨a, ha, hka⟩ := Finset.mem_map.1 (show (k : Fin W) ∈ J.map e.toEmbedding from k.2)
      exact ⟨⟨a, ha⟩, Subtype.ext hka⟩
    set κ : ↥J ≃ ↥K :=
      Equiv.ofBijective (fun j : ↥J => (⟨e (j : Fin W), hmaps j⟩ : ↥K)) ⟨kinj, ksurj⟩ with hκ
    have hκapp : ∀ j : ↥J, ((κ j : ↥K) : Fin W) = e (j : Fin W) := by
      intro j
      rw [hκ]
      rfl
    have hmat : (M.submatrix id ⇑e).submatrix (fun i : ↥I => (i : Fin W))
          (fun j : ↥J => (j : Fin W))
        = (M.submatrix (fun i : ↥I => (i : Fin W)) (fun k : ↥K => (k : Fin W))).submatrix id ⇑κ := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, hκapp]
    calc splitNorm (M.submatrix id ⇑e) I J
        = opNorm ((M.submatrix (fun i : ↥I => (i : Fin W))
              (fun k : ↥K => (k : Fin W))).submatrix id ⇑κ) := by
          rw [splitNorm, hmat]
      _ = opNorm (M.submatrix (fun i : ↥I => (i : Fin W)) (fun k : ↥K => (k : Fin W))) :=
          opNorm_submatrix _ κ
      _ = splitNorm M I K := rfl
  let mkπ : ∀ (tau : Equiv.Perm (Fin d)), (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    fun tau => ContinuousLinearMap.pi
      (fun i : Fin d => (ContinuousLinearMap.proj (tau i) : (Fin d → ℝ) →L[ℝ] ℝ))
  have mkπ_app : ∀ (tau : Equiv.Perm (Fin d)) (z : Fin d → ℝ) (i : Fin d),
      mkπ tau z i = z (tau i) := by
    intro tau z i
    show (ContinuousLinearMap.pi
      (fun j : Fin d => (ContinuousLinearMap.proj (tau j) : (Fin d → ℝ) →L[ℝ] ℝ))) z i = z (tau i)
    rfl
  have mkπ_eq : ∀ (tau : Equiv.Perm (Fin d)) (z : Fin d → ℝ),
      mkπ tau z = (fun i => z (tau i)) := by
    intro tau z
    funext i
    exact mkπ_app tau z i
  have mkπ_fderiv : ∀ (tau : Equiv.Perm (Fin d)) (y : Fin d → ℝ),
      fderiv ℝ (⇑(mkπ tau)) y = mkπ tau := by
    intro tau y
    exact (ContinuousLinearMap.hasFDerivAt (mkπ tau)).fderiv
  have mkπ_symm_comp : ∀ (tau : Equiv.Perm (Fin d)) (z : Fin d → ℝ),
      mkπ tau (mkπ tau.symm z) = z := by
    intro tau z
    funext i
    rw [mkπ_app, mkπ_app]
    simp
  have mkπ_symm_comp' : ∀ (tau : Equiv.Perm (Fin d)) (z : Fin d → ℝ),
      mkπ tau.symm (mkπ tau z) = z := by
    intro tau z
    funext i
    rw [mkπ_app, mkπ_app]
    simp
  have comp_eq : ∀ (f : (Fin d → ℝ) → ℝ),
      (f ∘ ⇑(mkπ sigma)) = (fun z : Fin d → ℝ => f (fun i => z (sigma i))) := by
    intro f
    funext z
    simp only [Function.comp_apply]
    rw [mkπ_eq]
  have diffAt_iff : ∀ (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      DifferentiableAt ℝ f (fun i => y (sigma i)) ↔
        DifferentiableAt ℝ (fun z : Fin d → ℝ => f (fun i => z (sigma i))) y := by
    intro f y
    constructor
    · intro hf
      have hf' : DifferentiableAt ℝ f (mkπ sigma y) := (mkπ_eq sigma y).symm ▸ hf
      have h := hf'.comp y ((ContinuousLinearMap.hasFDerivAt (mkπ sigma)).differentiableAt)
      rwa [comp_eq f] at h
    · intro hd
      have hcomp : DifferentiableAt ℝ (f ∘ ⇑(mkπ sigma)) y := by
        rw [comp_eq f]
        exact hd
      have hfun : ((f ∘ ⇑(mkπ sigma)) ∘ ⇑(mkπ sigma.symm)) = f := by
        funext z
        simp only [Function.comp_apply]
        rw [mkπ_symm_comp]
      have hcomp' : DifferentiableAt ℝ (f ∘ ⇑(mkπ sigma))
          (mkπ sigma.symm (mkπ sigma y)) := by
        rw [mkπ_symm_comp' sigma y]
        exact hcomp
      have h := DifferentiableAt.comp (x := mkπ sigma y) hcomp'
        ((ContinuousLinearMap.hasFDerivAt (mkπ sigma.symm)).differentiableAt)
      rw [hfun] at h
      rw [mkπ_eq sigma y] at h
      exact h
  have hcube_conv : Convex ℝ (unitCube d) :=
    show Convex ℝ (Set.Icc (0 : Fin d → ℝ) 1) from convex_Icc 0 1
  have hcube_int : (interior (unitCube d)).Nonempty := by
    refine ⟨fun _ => (1 / 2 : ℝ), ?_⟩
    rw [unitCube]
    exact mem_interior_iff_mem_nhds.2
      (pi_Icc_mem_nhds (fun i => by norm_num) (fun i => by norm_num))
  have hcube_uDiff : ∀ y ∈ unitCube d, UniqueDiffWithinAt ℝ (unitCube d) y :=
    fun y hy => uniqueDiffWithinAt_convex hcube_conv hcube_int (subset_closure hy)

  have mkπ_dirVec : ∀ (j : Fin d), mkπ sigma (dirVec j) = dirVec (sigma.symm j) := by
    intro j
    funext i
    have hiff : (sigma i = j) ↔ (i = sigma.symm j) := by
      constructor
      · intro hc
        rw [← hc]
        simp
      · intro hc
        rw [hc]
        simp
    rw [mkπ_app]
    simp only [dirVec]
    by_cases h : i = sigma.symm j
    · rw [if_pos (hiff.2 h), if_pos h]
    · rw [if_neg (fun hc => h (hiff.1 hc)), if_neg h]
  have dirDeriv_perm_on : ∀ (j : Fin d) (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      y ∈ unitCube d →
      dirDeriv j (fun z : Fin d → ℝ => f (fun i => z (sigma i))) y
        = dirDeriv (sigma.symm j) f (fun i => y (sigma i)) := by
    intro j f y hy
    have hU : UniqueDiffWithinAt ℝ (unitCube d) y := hcube_uDiff y hy
    have hmaps : Set.MapsTo (⇑(mkπ sigma)) (unitCube d) (unitCube d) :=
      fun z hz => Set.mem_Icc.2 ⟨fun i => (Set.mem_Icc.1 hz).1 (sigma i),
        fun i => (Set.mem_Icc.1 hz).2 (sigma i)⟩
    have hA : HasFDerivWithinAt (⇑(mkπ sigma)) (mkπ sigma) (unitCube d) y :=
      (ContinuousLinearMap.hasFDerivAt (mkπ sigma)).hasFDerivWithinAt
    by_cases hd : DifferentiableWithinAt ℝ f (unitCube d) (fun i => y (sigma i))
    · have hfd : HasFDerivWithinAt f
          (fderivWithin ℝ f (unitCube d) (fun i => y (sigma i))) (unitCube d) (mkπ sigma y) := by
        rw [mkπ_eq]
        exact hd.hasFDerivWithinAt
      have hcomp : HasFDerivWithinAt (f ∘ ⇑(mkπ sigma))
          ((fderivWithin ℝ f (unitCube d) (fun i => y (sigma i))).comp (mkπ sigma))
          (unitCube d) y :=
        HasFDerivWithinAt.comp y hfd hA hmaps
      have hfv : fderivWithin ℝ (f ∘ ⇑(mkπ sigma)) (unitCube d) y
          = (fderivWithin ℝ f (unitCube d) (fun i => y (sigma i))).comp (mkπ sigma) :=
        hcomp.fderivWithin hU
      show fderivWithin ℝ (fun z : Fin d → ℝ => f (fun i => z (sigma i))) (unitCube d) y
            (dirVec j)
          = fderivWithin ℝ f (unitCube d) (fun i => y (sigma i)) (dirVec (sigma.symm j))
      rw [← comp_eq f, hfv]
      show (fderivWithin ℝ f (unitCube d) (fun i => y (sigma i))) (mkπ sigma (dirVec j))
          = (fderivWithin ℝ f (unitCube d) (fun i => y (sigma i))) (dirVec (sigma.symm j))
      rw [mkπ_dirVec j]
    · have h0 : fderivWithin ℝ f (unitCube d) (fun i => y (sigma i)) = 0 :=
        fderivWithin_zero_of_not_differentiableWithinAt hd
      have hmaps' : Set.MapsTo (⇑(mkπ sigma.symm)) (unitCube d) (unitCube d) :=
        fun z hz => Set.mem_Icc.2 ⟨fun i => (Set.mem_Icc.1 hz).1 (sigma.symm i),
          fun i => (Set.mem_Icc.1 hz).2 (sigma.symm i)⟩
      have hnj : ¬ DifferentiableWithinAt ℝ
          (fun z : Fin d → ℝ => f (fun i => z (sigma i))) (unitCube d) y := by
        intro hc
        have hg : HasFDerivWithinAt (fun z : Fin d → ℝ => f (fun i => z (sigma i)))
            (fderivWithin ℝ (fun z : Fin d → ℝ => f (fun i => z (sigma i))) (unitCube d) y)
            (unitCube d) (mkπ sigma.symm (mkπ sigma y)) := by
          rw [mkπ_symm_comp' sigma y]
          exact hc.hasFDerivWithinAt
        have hAc : HasFDerivWithinAt (⇑(mkπ sigma.symm)) (mkπ sigma.symm) (unitCube d)
            (mkπ sigma y) :=
          (ContinuousLinearMap.hasFDerivAt (mkπ sigma.symm)).hasFDerivWithinAt
        have hcomp := HasFDerivWithinAt.comp (mkπ sigma y) hg hAc hmaps'
        have hfun : ((fun z : Fin d → ℝ => f (fun i => z (sigma i))) ∘ ⇑(mkπ sigma.symm)) = f := by
          funext z
          simp only [Function.comp_apply]
          congr 1
          funext i
          rw [mkπ_app]
          simp
        rw [hfun] at hcomp
        have hfin : DifferentiableWithinAt ℝ f (unitCube d) (mkπ sigma y) :=
          hcomp.differentiableWithinAt
        rw [mkπ_eq] at hfin
        exact hd hfin
      have h0' : fderivWithin ℝ (fun z : Fin d → ℝ => f (fun i => z (sigma i)))
          (unitCube d) y = 0 :=
        fderivWithin_zero_of_not_differentiableWithinAt hnj
      show fderivWithin ℝ (fun z : Fin d → ℝ => f (fun i => z (sigma i))) (unitCube d) y
            (dirVec j)
          = fderivWithin ℝ f (unitCube d) (fun i => y (sigma i)) (dirVec (sigma.symm j))
      rw [h0, h0']
      simp

  have iterDirDeriv_congr : ∀ (L : List (Fin d)) (H H' : (Fin d → ℝ) → ℝ),
      (∀ z ∈ unitCube d, H z = H' z) → ∀ y ∈ unitCube d,
        iterDirDeriv L H y = iterDirDeriv L H' y := by
    intro L
    induction L with
    | nil =>
      intro H H' h y hy
      exact h y hy
    | cons j l ih =>
      intro H H' h y hy
      show iterDirDeriv l (dirDeriv j H) y = iterDirDeriv l (dirDeriv j H') y
      refine ih (dirDeriv j H) (dirDeriv j H') (fun z hz => ?_) y hy
      show fderivWithin ℝ H (unitCube d) z (dirVec j)
          = fderivWithin ℝ H' (unitCube d) z (dirVec j)
      have hderiv : fderivWithin ℝ H (unitCube d) z = fderivWithin ℝ H' (unitCube d) z :=
        fderivWithin_congr (fun w hw => h w hw) (h z hz)
      rw [hderiv]
  have iterDirDeriv_perm_on : ∀ (L : List (Fin d)) (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      y ∈ unitCube d →
      iterDirDeriv L (fun z : Fin d → ℝ => f (fun i => z (sigma i))) y
        = iterDirDeriv (L.map sigma.symm) f (fun i => y (sigma i)) := by
    intro L
    induction L with
    | nil =>
      intro f y hy
      rfl
    | cons j l ih =>
      intro f y hy
      show iterDirDeriv l (dirDeriv j (fun z : Fin d → ℝ => f (fun i => z (sigma i)))) y
        = iterDirDeriv (l.map sigma.symm) (dirDeriv (sigma.symm j) f)
            (fun i => y (sigma i))
      rw [iterDirDeriv_congr l _ _ (fun z hz => dirDeriv_perm_on j f z hz) y hy]
      exact ih (dirDeriv (sigma.symm j) f) y hy


  have hfact : ∀ (alpha : Fin d → ℕ),
      midxFact (fun i => alpha (sigma.symm i)) = midxFact alpha := by
    intro alpha
    unfold midxFact
    exact Equiv.prod_comp sigma.symm (fun j => Nat.factorial (alpha j))
  have hPsiK : ∀ (K : ℕ) (t : Fin d → ℕ) (x : Fin d → ℝ),
      PsiK K (fun j => t (sigma j)) (fun i => x (sigma i)) = PsiK K t x := by
    intro K t x
    unfold PsiK
    exact Equiv.prod_comp sigma (fun i => psi ((K : ℝ) * x i - ((t i : ℕ) : ℝ)))
  have hgridPt : ∀ (K : ℕ) (t : Fin d → ℕ),
      gridPt K (fun j => t (sigma j)) = (fun i => gridPt K t (sigma i)) := by
    intro K t
    funext i
    rfl
  have hMono : ∀ (K : ℕ) (alpha : Fin d → ℕ) (t : Fin d → ℕ) (x : Fin d → ℝ),
      monomial ((fun i => x (sigma i)) - gridPt K (fun j => t (sigma j))) alpha
        = monomial (x - gridPt K t) (fun i => alpha (sigma.symm i)) := by
    intro K alpha t x
    unfold monomial
    have h := Equiv.prod_comp sigma
      (fun i => (x i - ((t i : ℕ) : ℝ) / (K : ℝ)) ^ (alpha (sigma.symm i)))
    simpa [gridPt, Pi.sub_apply] using h
  have TKalpha_perm : ∀ (f : (Fin d → ℝ) → ℝ) (K : ℕ) (alpha : Fin d → ℕ) (y : Fin d → ℝ),
      (∀ tau : Fin d → Fin (K + 1),
          partialDeriv (fun z : Fin d → ℝ => f (fun i => z (sigma i)))
              (fun i => alpha (sigma.symm i)) (gridPt K (fun j => (tau j : ℕ)))
            = partialDeriv f alpha (gridPt K (fun j => (tau (sigma j) : ℕ)))) →
      TKalpha K f alpha (fun i => y (sigma i))
        = TKalpha K (fun z : Fin d → ℝ => f (fun i => z (sigma i)))
            (fun i => alpha (sigma.symm i)) y := by
    intro f K alpha y hder
    let eΘ : (Fin d → Fin (K + 1)) ≃ (Fin d → Fin (K + 1)) :=
      { toFun := fun tau i => tau (sigma i)
        invFun := fun tau i => tau (sigma.symm i)
        left_inv := by
          intro tau
          funext i
          simp
        right_inv := by
          intro tau
          funext i
          simp }
    have heΘ : ∀ (tau : Fin d → Fin (K + 1)) (i : Fin d), eΘ tau i = tau (sigma i) :=
      fun tau i => rfl
    have hstep : ∀ tau : Fin d → Fin (K + 1),
        (partialDeriv f alpha (gridPt K (fun j => (eΘ tau j : ℕ))) / (midxFact alpha : ℝ)) *
            PsiK K (fun j => (eΘ tau j : ℕ)) (fun i => y (sigma i)) *
              monomial ((fun i => y (sigma i)) - gridPt K (fun j => (eΘ tau j : ℕ))) alpha
          = (partialDeriv (fun z : Fin d → ℝ => f (fun i => z (sigma i)))
                (fun i => alpha (sigma.symm i)) (gridPt K (fun j => (tau j : ℕ)))
                / (midxFact (fun i => alpha (sigma.symm i)) : ℝ)) *
              PsiK K (fun j => (tau j : ℕ)) y *
                monomial (y - gridPt K (fun j => (tau j : ℕ))) (fun i => alpha (sigma.symm i)) := by
      intro tau
      have hΘt : (fun j : Fin d => (eΘ tau j : ℕ)) = fun j => (tau (sigma j) : ℕ) := by
        funext j
        rw [heΘ]
      have hψ : PsiK K (fun j => (tau (sigma j) : ℕ)) (fun i => y (sigma i))
          = PsiK K (fun j => (tau j : ℕ)) y :=
        hPsiK K (fun j => (tau j : ℕ)) y
      have hm : monomial ((fun i => y (sigma i)) - gridPt K (fun j => (tau (sigma j) : ℕ)))
            alpha
          = monomial (y - gridPt K (fun j => (tau j : ℕ))) (fun i => alpha (sigma.symm i)) :=
        hMono K alpha (fun j => (tau j : ℕ)) y
      have hf' : midxFact (fun i => alpha (sigma.symm i)) = midxFact alpha := hfact alpha
      rw [hΘt, hder tau, hψ, hm, hf']
    rw [TKalpha, TKalpha]
    rw [← Equiv.sum_comp eΘ (fun rho => (partialDeriv f alpha (gridPt K (fun j => (rho j : ℕ)))
      / (midxFact alpha : ℝ)) * PsiK K (fun j => (rho j : ℕ)) (fun i => y (sigma i))
      * monomial ((fun i => y (sigma i)) - gridPt K (fun j => (rho j : ℕ))) alpha)]
    exact Finset.sum_congr rfl (fun tau _ => hstep tau)
  have hmidxNorm : ∀ (w : Fin d → ℕ), midxNorm (fun i => w (sigma i)) = midxNorm w := by
    intro w
    unfold midxNorm
    exact Equiv.sum_comp sigma w
  have hmidxNorm_symm : ∀ (w : Fin d → ℕ),
      midxNorm (fun i => w (sigma.symm i)) = midxNorm w := by
    intro w
    unfold midxNorm
    exact Equiv.sum_comp sigma.symm w
  have perm_mem : ∀ (z : Fin d → ℝ), z ∈ unitCube d →
      (fun i : Fin d => z (sigma i)) ∈ unitCube d := by
    intro z hz
    exact Set.mem_Icc.2 ⟨fun i => (Set.mem_Icc.1 hz).1 (sigma i),
      fun i => (Set.mem_Icc.1 hz).2 (sigma i)⟩
  have gridPt_mem : ∀ (K : ℕ) (t : Fin d → Fin (K + 1)),
      gridPt K (fun j => (t j : ℕ)) ∈ unitCube d := by
    intro K t
    refine Set.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · show (0 : ℝ) ≤ ((t i : ℕ) : ℝ) / (K : ℝ)
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · show ((t i : ℕ) : ℝ) / (K : ℝ) ≤ 1
      have hle : (t i : ℕ) ≤ K := by
        have := (t i).isLt
        omega
      rcases Nat.eq_zero_or_pos K with hK | hK
      · subst hK
        have h0 : (t i : ℕ) = 0 := by omega
        rw [h0]
        simp
      · have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
        have hle' : ((t i : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hle
        rw [div_le_iff₀ hK']
        simpa using hle'
  have hderiv_gen : ∀ (s C : ℝ) (f : (Fin d → ℝ) → ℝ), f ∈ HolderClass d s C →
      ∀ (gamma : Fin d → ℕ), midxNorm gamma ≤ Nat.ceil s - 1 → ∀ z ∈ unitCube d,
      partialDeriv (fun z : Fin d → ℝ => f (fun i => z (sigma i))) gamma z
        = partialDeriv f (fun i => gamma (sigma i)) (fun i => z (sigma i)) := by
    intro s C f hf gamma hgamma z hz
    exact statopia_math_node_3270551141_41c526e2 d sigma s C f hf gamma hgamma z hz
  have hderiv_perm : ∀ (s C : ℝ) (f : (Fin d → ℝ) → ℝ), f ∈ HolderClass d s C →
      ∀ (alpha : Fin d → ℕ), midxNorm alpha ≤ Nat.ceil s - 1 → ∀ z ∈ unitCube d,
      partialDeriv (fun z : Fin d → ℝ => f (fun i => z (sigma i)))
          (fun i => alpha (sigma.symm i)) z
        = partialDeriv f alpha (fun i => z (sigma i)) := by
    intro s C f hf alpha halpha z hz
    have hle : midxNorm (fun i => alpha (sigma.symm i)) ≤ Nat.ceil s - 1 := by
      rw [hmidxNorm_symm]
      exact halpha
    have h := hderiv_gen s C f hf (fun i => alpha (sigma.symm i)) hle z hz
    rwa [show (fun i : Fin d => (fun i : Fin d => alpha (sigma.symm i)) (sigma i)) = alpha from by
      funext i
      simp] at h
  have hA : ∀ (s C : ℝ) (f : (Fin d → ℝ) → ℝ), f ∈ HolderClass d s C →
      (fun y : Fin d → ℝ => f (fun i : Fin d => y (sigma i))) ∈ HolderClass d s C := by
    intro s C f hf
    obtain ⟨hf1, hf2, hf3⟩ := hf
    have hmem : f ∈ HolderClass d s C := ⟨hf1, hf2, hf3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      have hw' : midxNorm (fun i => w (sigma i)) + 2 ≤ Nat.ceil s := by
        rw [hmidxNorm]
        exact hw
      have hw'' : midxNorm w ≤ Nat.ceil s - 1 := by omega
      have hcomp : DifferentiableOn ℝ
          ((partialDeriv f (fun i => w (sigma i))) ∘ ⇑(mkπ sigma)) (unitCube d) :=
        DifferentiableOn.comp (hf1 (fun i => w (sigma i)) hw')
          (fun z _ =>
            ((ContinuousLinearMap.hasFDerivAt (mkπ sigma)).differentiableAt).differentiableWithinAt)
          (fun z hz => perm_mem z hz)
      refine hcomp.congr (fun z hz => ?_)
      show partialDeriv (fun y : Fin d → ℝ => f (fun i => y (sigma i))) w z
        = ((partialDeriv f (fun i => w (sigma i))) ∘ ⇑(mkπ sigma)) z
      rw [Function.comp_apply, mkπ_eq]
      exact hderiv_gen s C f hmem w hw'' z hz
    · intro w hw x hx
      have hw' : midxNorm (fun i => w (sigma i)) ≤ Nat.ceil s - 1 := by
        rw [hmidxNorm]
        exact hw
      have hx' : (fun i => x (sigma i)) ∈ unitCube d := perm_mem x hx
      rw [hderiv_gen s C f hmem w hw x hx]
      exact hf2 (fun i => w (sigma i)) hw' (fun i => x (sigma i)) hx'
    · intro w hw x hx y hy hxy
      have hw' : midxNorm (fun i => w (sigma i)) = Nat.ceil s - 1 := by
        rw [hmidxNorm]
        exact hw
      have hwle : midxNorm w ≤ Nat.ceil s - 1 := by omega
      have hx' : (fun i => x (sigma i)) ∈ unitCube d := perm_mem x hx
      have hy' : (fun i => y (sigma i)) ∈ unitCube d := perm_mem y hy
      have hxy' : (fun i => x (sigma i)) ≠ (fun i => y (sigma i)) := by
        intro h
        apply hxy
        funext i
        have hi := congrFun h (sigma.symm i)
        simpa using hi
      have h3 := hf3 (fun i => w (sigma i)) hw' (fun i => x (sigma i)) hx'
        (fun i => y (sigma i)) hy' hxy'
      have hln : l2norm (x - y) = l2norm ((fun i => x (sigma i)) - (fun i => y (sigma i))) := by
        have hsub : ((fun i => x (sigma i)) - (fun i => y (sigma i)))
            = (fun i => (x - y) (sigma i)) := by
          funext i
          simp
        rw [hsub, l2norm_perm sigma (x - y)]
      rw [hderiv_gen s C f hmem w hwle x hx, hderiv_gen s C f hmem w hwle y hy, hln]
      exact h3
  have hB : ∀ (s C : ℝ) (f : (Fin d → ℝ) → ℝ), f ∈ HolderClass d s C →
      ∀ (K : ℕ) (alpha : Fin d → ℕ), midxNorm alpha ≤ Nat.ceil s - 1 →
        ∀ x : Fin d → ℝ,
          (TKalpha K f alpha (fun i : Fin d => x (sigma i)) =
              TKalpha K (fun y : Fin d → ℝ => f (fun i : Fin d => y (sigma i)))
                (fun i : Fin d => alpha (sigma.symm i)) x ∧
            TKalpha K f alpha x =
              TKalpha K (fun y : Fin d → ℝ => f (fun i : Fin d => y (sigma i)))
                (fun i : Fin d => alpha (sigma.symm i))
                (fun i : Fin d => x (sigma.symm i))) := by
    intro s C f hf K alpha halpha x
    have hTK : ∀ (y : Fin d → ℝ),
        TKalpha K f alpha (fun i => y (sigma i))
          = TKalpha K (fun y : Fin d → ℝ => f (fun i => y (sigma i)))
              (fun i => alpha (sigma.symm i)) y := by
      intro y
      refine TKalpha_perm f K alpha y (fun tau => ?_)
      have h := hderiv_perm s C f hf alpha halpha (gridPt K (fun j => (tau j : ℕ)))
        (gridPt_mem K tau)
      rw [(hgridPt K (fun j => (tau j : ℕ))).symm] at h
      exact h
    have h2 : TKalpha K f alpha x
        = TKalpha K (fun y : Fin d → ℝ => f (fun i => y (sigma i)))
            (fun i => alpha (sigma.symm i)) (fun i => x (sigma.symm i)) := by
      have h := hTK (fun i => x (sigma.symm i))
      rwa [show (fun i : Fin d => (fun i : Fin d => x (sigma.symm i)) (sigma i)) = x from by
        funext i
        simp] at h
    exact ⟨hTK x, h2⟩
  have hC : ∀ (W D : ℕ), d ≤ W → ∀ N : ReLUNet W D,
      ∃ N' : ReLUNet W D,
        netFun N' = (fun x : Fin d → ℝ => netFun N (fun i : Fin d => x (sigma i))) ∧
          ReLUNet.rho d N' ≤ ReLUNet.rho d N ∧
            (ReLUNet.rho d N ≤ Gd d → ReLUNet.rho d N' ≤ Gd d) ∧
              (∀ B : ℝ, (∀ z ∈ unitCube d, |netFun N z| ≤ B) →
                ∀ x ∈ unitCube d, |netFun N' x| ≤ B) := by
    intro W D hdW N
    obtain ⟨e, he1, he2⟩ := exists_ext d W hdW sigma
    let N' : ReLUNet W D :=
      { weight := fun ℓ =>
          if h : ℓ = 0 then (N.weight 0).submatrix id ⇑e.symm else N.weight ℓ
        bias := fun ℓ => N.bias ℓ }
    have h0' : (N'.weight 0, N'.bias 0)
        = ((N.weight 0).submatrix id ⇑e.symm, N.bias 0) := by
      show (if h : (0 : Fin (D + 1)) = 0 then
          (N.weight 0).submatrix id ⇑e.symm else N.weight 0, N.bias 0)
        = ((N.weight 0).submatrix id ⇑e.symm, N.bias 0)
      rw [dif_pos rfl]
    have hL : List.ofFn (fun i : Fin D => (N'.weight i.succ, N'.bias i.succ))
        = List.ofFn (fun i : Fin D => (N.weight i.succ, N.bias i.succ)) := by
      congr 1
    have hlay' : N'.layers = ((N.weight 0).submatrix id ⇑e.symm, N.bias 0)
        :: List.ofFn (fun i : Fin D => (N.weight i.succ, N.bias i.succ)) := by
      rw [ReLUNet.layers, ofFn_cons, h0', hL]
    have hlay : N.layers = (N.weight 0, N.bias 0)
        :: List.ofFn (fun i : Fin D => (N.weight i.succ, N.bias i.succ)) := by
      rw [ReLUNet.layers, ofFn_cons]
    have hnet : netFun N' = (fun x : Fin d → ℝ => netFun N (fun i : Fin d => x (sigma i))) := by
      funext x
      have hpad := pad_perm d W e sigma he1 he2 x
      have haff : affineMap ((N.weight 0).submatrix id ⇑e.symm) (N.bias 0)
            (fun i : Fin W => if h : (i : ℕ) < d then x ⟨(i : ℕ), h⟩ else 0)
          = affineMap (N.weight 0) (N.bias 0)
            (fun i : Fin W => if h : (i : ℕ) < d then x (sigma ⟨(i : ℕ), h⟩) else 0) := by
        rw [affineMap_transport]
        have hsymm : (⇑(e.symm).symm : Fin W → Fin W) = ⇑e := by rw [Equiv.symm_symm]
        rw [hsymm, hpad]
      show outCoord (runLayers
            (fun i : Fin W => if h : (i : ℕ) < d then x ⟨(i : ℕ), h⟩ else 0) N'.layers)
          = outCoord (runLayers
            (fun i : Fin W => if h : (i : ℕ) < d then x (sigma ⟨(i : ℕ), h⟩) else 0) N.layers)
      rw [hlay', hlay]
      exact congrArg outCoord (runLayers_transport _ ((N.weight 0).submatrix id ⇑e.symm, N.bias 0)
        (N.weight 0, N.bias 0) _ _ haff)
    have he_iff : ∀ i : Fin W, (((e i : Fin W) : ℕ) < d ↔ ((i : Fin W) : ℕ) < d) := by
      intro i
      constructor
      · intro h
        by_contra h2
        rw [he2 i h2] at h
        exact h2 h
      · intro h
        exact (he1 i h).1
    have hS : (Finset.univ.filter (fun i : Fin W => (i : ℕ) < d)).map e.symm.toEmbedding
        = Finset.univ.filter (fun i : Fin W => (i : ℕ) < d) := by
      ext i
      rw [Finset.mem_map_equiv]
      simp only [Equiv.symm_symm, Finset.mem_filter, Finset.mem_univ, true_and]
      exact he_iff i
    have hsplit0 : ∀ I : Finset (Fin W),
        splitNorm ((N.weight 0).submatrix id ⇑e.symm) I
            (Finset.univ.filter (fun i : Fin W => (i : ℕ) < d))
          = splitNorm (N.weight 0) I (Finset.univ.filter (fun i : Fin W => (i : ℕ) < d)) := by
      intro I
      rw [splitNorm_perm, hS]
    have hadm : admissibleSets ((N.weight 0).submatrix id ⇑e.symm) (N.bias 0)
        = admissibleSets (N.weight 0) (N.bias 0) := by
      ext I
      simp only [admissibleSets, Set.mem_setOf_eq]
      constructor
      · intro h i hi j hj hij hcon
        have hM : (N.weight 0) i = -((N.weight 0) j) := by
          have hh := congrArg Prod.fst hcon
          simpa using hh
        have hb : N.bias 0 i = -(N.bias 0 j) := by
          have hh := congrArg Prod.snd hcon
          simpa using hh
        apply h i hi j hj hij
        apply Prod.ext
        · funext k
          have h1 := congrFun hM (e.symm k)
          simpa [Matrix.submatrix_apply] using h1
        · simpa using hb
      · intro h i hi j hj hij hcon
        have hM : (N.weight 0).submatrix id ⇑e.symm i
            = -((N.weight 0).submatrix id ⇑e.symm j) := by
          have hh := congrArg Prod.fst hcon
          simpa using hh
        have hb : N.bias 0 i = -(N.bias 0 j) := by
          have hh := congrArg Prod.snd hcon
          simpa using hh
        apply h i hi j hj hij
        apply Prod.ext
        · funext k
          have h1 := congrFun hM (e k)
          simpa [Matrix.submatrix_apply] using h1
        · simpa using hb
    have hlayer : ∀ (Icur : Set (Finset (Fin W))),
        layerNorm ((N.weight 0).submatrix id ⇑e.symm)
            ({Finset.univ.filter (fun i : Fin W => (i : ℕ) < d)} : Set (Finset (Fin W))) Icur
          = layerNorm (N.weight 0)
            ({Finset.univ.filter (fun i : Fin W => (i : ℕ) < d)} : Set (Finset (Fin W))) Icur := by
      intro Icur
      unfold layerNorm
      congr 1
      ext r
      constructor
      · rintro ⟨I, hI, J, hJ, rfl⟩
        rw [Set.mem_singleton_iff] at hJ
        refine ⟨I, hI, Finset.univ.filter (fun i : Fin W => (i : ℕ) < d),
          Set.mem_singleton _, ?_⟩
        rw [hJ]
        exact hsplit0 I
      · rintro ⟨I, hI, J, hJ, rfl⟩
        rw [Set.mem_singleton_iff] at hJ
        refine ⟨I, hI, Finset.univ.filter (fun i : Fin W => (i : ℕ) < d),
          Set.mem_singleton _, ?_⟩
        rw [hJ]
        exact (hsplit0 I).symm
    have hrhoStep : ∀ (L : List (Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ))),
        rhoList ({Finset.univ.filter (fun i : Fin W => (i : ℕ) < d)} : Set (Finset (Fin W)))
            (((N.weight 0).submatrix id ⇑e.symm, N.bias 0) :: L)
          = rhoList ({Finset.univ.filter (fun i : Fin W => (i : ℕ) < d)} : Set (Finset (Fin W)))
            ((N.weight 0, N.bias 0) :: L) := by
      intro L
      cases L with
      | nil => exact hlayer (outSet W)
      | cons q rest =>
        have h1 : rhoList
              ({Finset.univ.filter (fun i : Fin W => (i : ℕ) < d)} : Set (Finset (Fin W)))
              (((N.weight 0).submatrix id ⇑e.symm, N.bias 0) :: q :: rest)
            = layerNorm ((N.weight 0).submatrix id ⇑e.symm)
                ({Finset.univ.filter (fun i : Fin W => (i : ℕ) < d)} : Set (Finset (Fin W)))
                (admissibleSets ((N.weight 0).submatrix id ⇑e.symm) (N.bias 0))
              * rhoList (admissibleSets ((N.weight 0).submatrix id ⇑e.symm) (N.bias 0))
                  (q :: rest) := rfl
        have h2 : rhoList
              ({Finset.univ.filter (fun i : Fin W => (i : ℕ) < d)} : Set (Finset (Fin W)))
              ((N.weight 0, N.bias 0) :: q :: rest)
            = layerNorm (N.weight 0)
                ({Finset.univ.filter (fun i : Fin W => (i : ℕ) < d)} : Set (Finset (Fin W)))
                (admissibleSets (N.weight 0) (N.bias 0))
              * rhoList (admissibleSets (N.weight 0) (N.bias 0)) (q :: rest) := rfl
        rw [h1, h2, hadm, hlayer (admissibleSets (N.weight 0) (N.bias 0))]
    have hrho : ReLUNet.rho d N' = ReLUNet.rho d N := by
      rw [ReLUNet.rho, ReLUNet.rho, hlay', hlay]
      exact hrhoStep (List.ofFn (fun i : Fin D => (N.weight i.succ, N.bias i.succ)))
    refine ⟨N', ?_, ?_, ?_, ?_⟩
    · exact hnet
    · rw [hrho]
    · intro hGd
      rwa [hrho]
    · intro B hBound x hx
      have hcube : (fun i : Fin d => x (sigma i)) ∈ unitCube d := by
        have hx' := Set.mem_Icc.1 hx
        exact Set.mem_Icc.2 ⟨fun i => hx'.1 (sigma i), fun i => hx'.2 (sigma i)⟩
      rw [show netFun N' x = netFun N (fun i : Fin d => x (sigma i)) from congrFun hnet x]
      exact hBound _ hcube
  refine ⟨hA, ?_, ?_, ?_, ?_⟩
  · intro s f hf
    exact hA s 1 f hf
  · intro s C f hf K alpha x h
    exact (hB s C f hf K alpha h x).1
  · intro s C f hf K alpha x h
    exact (hB s C f hf K alpha h x).2
  · intro W D hdW N
    obtain ⟨N', h1, h2, h3, h4⟩ := hC W D hdW N
    exact ⟨N', h1, h2, h4⟩
  /- @proof-region region.target-node.session.11b9a4135f67320a end -/

end Statlib.Imported
end

