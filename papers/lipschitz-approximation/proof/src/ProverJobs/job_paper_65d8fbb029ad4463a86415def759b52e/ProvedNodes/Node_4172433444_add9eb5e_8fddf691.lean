import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_1825044008_ae90a331_ea1667da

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
theorem statopia_math_node_4172433444_add9eb5e : ∀ (d W0 W D0 : ℕ) (N : ReLUNet W0 D0)
    (hW : W0 ≤ W),
    ∃ M : ReLUNet W D0,
      (∀ x : Fin d → ℝ, netFun M x = netFun N x) ∧ M.rho d ≤ N.rho d := by
  /- @proof-region region.target-node.session.b4267065a7be9da9 begin -/
  intro d W0 W D0 N hW0
  classical
  let padV : (Fin W0 → ℝ) → Fin W → ℝ := fun y i => if h : (i : ℕ) < W0 then y ⟨i, h⟩ else 0
  let lead : (Fin W → ℝ) → Fin W0 → ℝ := fun z i => z ⟨i, i.isLt.trans_le hW0⟩
  let padM : Matrix (Fin W0) (Fin W0) ℝ → Matrix (Fin W) (Fin W) ℝ :=
    fun A i j => if h : (i : ℕ) < W0 then (if h' : (j : ℕ) < W0 then A ⟨i, h⟩ ⟨j, h'⟩ else 0) else 0
  let padB : (Fin W0 → ℝ) → Fin W → ℝ := fun b i => if h : (i : ℕ) < W0 then b ⟨i, h⟩ else 0
  let M : ReLUNet W D0 :=
    { weight := fun ℓ => padM (N.weight ℓ), bias := fun ℓ => padB (N.bias ℓ) }
  refine ⟨M, ?_, ?_⟩
  · have mulVec_pad_apply : ∀ (A : Matrix (Fin W0) (Fin W0) ℝ) (z : Fin W → ℝ) (i : Fin W)
        (hi : (i : ℕ) < W0), (padM A).mulVec z i = (A.mulVec (lead z)) ⟨i, hi⟩ := by
      intro A z i hi
      have hzero : ∀ j : Fin W, ¬ (j : ℕ) < W0 → padM A i j * z j = 0 := by
        intro j hj
        have h0 : padM A i j = 0 := by
          simp only [padM, dif_pos hi, dif_neg hj]
        rw [h0, zero_mul]
      have step1 : (padM A).mulVec z i
          = (Finset.univ.filter (fun j : Fin W => (j : ℕ) < W0)).sum
              (fun j => padM A i j * z j) := by
        show (∑ j : Fin W, padM A i j * z j) = _
        exact (Finset.sum_subset (fun j hj => by simpa using hj)
          (fun j _ hj => hzero j (by simpa using hj))).symm
      have himg : (Finset.univ.filter (fun j : Fin W => (j : ℕ) < W0))
          = (Finset.univ : Finset (Fin W0)).image (Fin.castLE hW0) := by
        ext j
        constructor
        · intro hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, by simp⟩
        · intro hj
          obtain ⟨k, hk⟩ := Finset.mem_image.mp hj
          obtain ⟨_, hk⟩ := hk
          rw [← hk]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact k.isLt
      have step2 : (Finset.univ.filter (fun j : Fin W => (j : ℕ) < W0)).sum
              (fun j => padM A i j * z j)
          = ∑ k : Fin W0, A ⟨i, hi⟩ k * lead z k := by
        rw [himg]
        rw [Finset.sum_image (fun x _ y _ hxy => Fin.castLE_injective hW0 hxy)]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hp : padM A i (Fin.castLE hW0 k) = A ⟨i, hi⟩ k := by
          simp only [padM, dif_pos hi]
          exact dif_pos (show ((Fin.castLE hW0 k : Fin W) : ℕ) < W0 from k.isLt)
        have hz : z (Fin.castLE hW0 k) = lead z k := rfl
        rw [hp, hz]
      rw [step1]
      rw [step2]
      rfl
    have pad_affine : ∀ (A : Matrix (Fin W0) (Fin W0) ℝ) (b : Fin W0 → ℝ) (z : Fin W → ℝ),
        affineMap (padM A) (padB b) z = padV (affineMap A b (lead z)) := by
      intro A b z
      funext i
      by_cases hi : (i : ℕ) < W0
      · simp only [affineMap, padV, dif_pos hi]
        rw [mulVec_pad_apply A z i hi]
        simp only [padB, dif_pos hi]
      · have h1 : (padM A).mulVec z i = 0 := by
          show (∑ j : Fin W, padM A i j * z j) = 0
          refine Finset.sum_eq_zero (fun j _ => ?_)
          have hz : padM A i j = 0 := by
            simp only [padM, dif_neg hi]
          rw [hz]
          exact zero_mul (z j)
        simp only [affineMap, padV, dif_neg hi]
        rw [h1]
        simp only [padB, dif_neg hi, zero_add]
    have pad_relu : ∀ y : Fin W0 → ℝ, reluVec (padV y) = padV (reluVec y) := by
      intro y
      funext i
      by_cases hi : (i : ℕ) < W0
      · simp only [reluVec, padV, dif_pos hi]
      · simp only [reluVec, padV, dif_neg hi]
        simp [relu]
    have lead_padV : ∀ y : Fin W0 → ℝ, lead (padV y) = y := by
      intro y
      funext k
      show (if h : (k : ℕ) < W0 then y ⟨k, h⟩ else 0) = y k
      exact dif_pos k.isLt
    have runLayers_pad : ∀ (l : List (Matrix (Fin W0) (Fin W0) ℝ × (Fin W0 → ℝ))), l ≠ [] →
        ∀ z : Fin W → ℝ,
          runLayers z (l.map (fun p : Matrix (Fin W0) (Fin W0) ℝ × (Fin W0 → ℝ) =>
            (padM p.1, padB p.2))) = padV (runLayers (lead z) l) := by
      intro l
      induction l with
      | nil =>
        intro h
        exact absurd rfl h
      | cons p l ih =>
        intro _
        intro z
        cases l with
        | nil =>
          show affineMap (padM p.1) (padB p.2) z = padV (affineMap p.1 p.2 (lead z))
          exact pad_affine p.1 p.2 z
        | cons q rest =>
          show runLayers (reluVec (affineMap (padM p.1) (padB p.2) z))
              ((q :: rest).map (fun p : Matrix (Fin W0) (Fin W0) ℝ × (Fin W0 → ℝ) =>
                (padM p.1, padB p.2)))
            = padV (runLayers (reluVec (affineMap p.1 p.2 (lead z))) (q :: rest))
          rw [ih (by simp) (reluVec (affineMap (padM p.1) (padB p.2) z))]
          rw [pad_affine p.1 p.2 z]
          rw [pad_relu]
          rw [lead_padV]
    have outCoord_padV : ∀ y : Fin W0 → ℝ, outCoord (padV y) = outCoord y := by
      intro y
      by_cases hW : 0 < W
      · by_cases h0 : 0 < W0
        · have h1 : padV y ⟨0, hW⟩ = y ⟨0, h0⟩ := by
            simp only [padV]
            exact dif_pos h0
          simp only [outCoord, dif_pos hW, dif_pos h0, h1]
        · have h1 : padV y ⟨0, hW⟩ = 0 := by
            simp only [padV]
            exact dif_neg h0
          simp only [outCoord, dif_pos hW, dif_neg h0, h1]
      · have h0 : ¬ 0 < W0 := by omega
        simp only [outCoord, dif_neg hW, dif_neg h0]
    have lead_rawPad : ∀ x : Fin d → ℝ,
        lead (fun i : Fin W => if h : (i : ℕ) < d then x ⟨i, h⟩ else 0)
          = fun k : Fin W0 => if h : (k : ℕ) < d then x ⟨k, h⟩ else 0 := by
      intro x
      funext k
      simp only [lead]
    have hMw : M.layers = N.layers.map (fun p : Matrix (Fin W0) (Fin W0) ℝ × (Fin W0 → ℝ) =>
        (padM p.1, padB p.2)) := by
      simp only [ReLUNet.layers, List.ofFn_eq_map, List.map_map]
      rfl
    have hne : N.layers ≠ [] := by
      intro h
      have hlen : N.layers.length = D0 + 1 := by simp [ReLUNet.layers]
      have h0 : N.layers.length = 0 := by rw [h]; rfl
      omega
    intro x
    show outCoord (runLayers (fun i : Fin W => if h : (i : ℕ) < d then x ⟨i, h⟩ else 0) M.layers)
        = outCoord (runLayers (fun i : Fin W0 => if h : (i : ℕ) < d then x ⟨i, h⟩ else 0) N.layers)
    rw [hMw]
    rw [runLayers_pad N.layers hne (fun i : Fin W => if h : (i : ℕ) < d then x ⟨i, h⟩ else 0)]
    rw [lead_rawPad x]
    exact outCoord_padV _
  · let down : Finset (Fin W) → Finset (Fin W0) := fun S =>
      Finset.univ.filter (fun k : Fin W0 => (Fin.castLE hW0 k) ∈ S)
    have down_mem : ∀ (S : Finset (Fin W)) (k : Fin W0),
        k ∈ down S ↔ (Fin.castLE hW0 k) ∈ S := by
      intro S k
      simp only [down, Finset.mem_filter, Finset.mem_univ, true_and]
    have padM_of_lt : ∀ (A : Matrix (Fin W0) (Fin W0) ℝ) (i j : Fin W)
        (hi : (i : ℕ) < W0) (hj : (j : ℕ) < W0), padM A i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
      intro A i j hi hj
      simp only [padM, dif_pos hi, dif_pos hj]
    have padM_of_ge_row : ∀ (A : Matrix (Fin W0) (Fin W0) ℝ) (i j : Fin W),
        W0 ≤ (i : ℕ) → padM A i j = 0 := by
      intro A i j hi
      simp only [padM, dif_neg (by omega : ¬ (i : ℕ) < W0)]
    have padM_of_ge_col : ∀ (A : Matrix (Fin W0) (Fin W0) ℝ) (i j : Fin W),
        W0 ≤ (j : ℕ) → padM A i j = 0 := by
      intro A i j hj
      by_cases hi : (i : ℕ) < W0
      · simp only [padM, dif_pos hi, dif_neg (by omega : ¬ (j : ℕ) < W0)]
      · simp only [padM, dif_neg hi]
    have splitNorm_pad_le : ∀ (A : Matrix (Fin W0) (Fin W0) ℝ) (I J : Finset (Fin W)),
        splitNorm (padM A) I J ≤ splitNorm A (down I) (down J) := by
      intro A I J
      let ri : ↥(down I) → ↥I := fun k =>
        ⟨Fin.castLE hW0 (k : Fin W0), (down_mem I (k : Fin W0)).mp k.2⟩
      let cj : ↥(down J) → ↥J := fun l =>
        ⟨Fin.castLE hW0 (l : Fin W0), (down_mem J (l : Fin W0)).mp l.2⟩
      have hri : Function.Injective ri := by
        intro k1 k2 hk
        refine Subtype.ext ?_
        exact Fin.castLE_injective hW0 (congrArg (fun x : ↥I => (x : Fin W)) hk)
      have hcj : Function.Injective cj := by
        intro l1 l2 hl
        refine Subtype.ext ?_
        exact Fin.castLE_injective hW0 (congrArg (fun x : ↥J => (x : Fin W)) hl)
      have hentry : ∀ (i : ↥(down I)) (j : ↥(down J)),
          ((padM A).submatrix (fun i : ↥I => (i : Fin W)) (fun j : ↥J => (j : Fin W)))
              (ri i) (cj j)
            = (A.submatrix (fun i : ↥(down I) => (i : Fin W0))
                (fun j : ↥(down J) => (j : Fin W0))) i j := by
        intro i j
        show padM A (Fin.castLE hW0 (i : Fin W0)) (Fin.castLE hW0 (j : Fin W0))
          = A (i : Fin W0) (j : Fin W0)
        rw [padM_of_lt A _ _ (i : Fin W0).isLt (j : Fin W0).isLt]
        rfl
      have hrow : ∀ (i' : ↥I) (j' : ↥J), i' ∉ Set.range ri →
          ((padM A).submatrix (fun i : ↥I => (i : Fin W)) (fun j : ↥J => (j : Fin W)))
            i' j' = 0 := by
        intro i' j' hi'
        show padM A (i' : Fin W) (j' : Fin W) = 0
        have hge : W0 ≤ ((i' : Fin W) : ℕ) := by
          by_contra hlt
          have hlt' : ((i' : Fin W) : ℕ) < W0 := by omega
          have hmem : (⟨((i' : Fin W) : ℕ), hlt'⟩ : Fin W0) ∈ down I := by
            rw [down_mem]
            exact i'.2
          exact hi' ⟨⟨⟨((i' : Fin W) : ℕ), hlt'⟩, hmem⟩, Subtype.ext rfl⟩
        exact padM_of_ge_row A _ _ hge
      have hcol : ∀ (i' : ↥I) (j' : ↥J), j' ∉ Set.range cj →
          ((padM A).submatrix (fun i : ↥I => (i : Fin W)) (fun j : ↥J => (j : Fin W)))
            i' j' = 0 := by
        intro i' j' hj'
        show padM A (i' : Fin W) (j' : Fin W) = 0
        have hge : W0 ≤ ((j' : Fin W) : ℕ) := by
          by_contra hlt
          have hlt' : ((j' : Fin W) : ℕ) < W0 := by omega
          have hmem : (⟨((j' : Fin W) : ℕ), hlt'⟩ : Fin W0) ∈ down J := by
            rw [down_mem]
            exact j'.2
          exact hj' ⟨⟨⟨((j' : Fin W) : ℕ), hlt'⟩, hmem⟩, Subtype.ext rfl⟩
        exact padM_of_ge_col A _ _ hge
      exact statopia_math_node_1825044008_ae90a331.2
        (↥(down I)) (↥(down J)) (↥I) (↥J)
        (A.submatrix (fun i : ↥(down I) => (i : Fin W0)) (fun j : ↥(down J) => (j : Fin W0)))
        ((padM A).submatrix (fun i : ↥I => (i : Fin W)) (fun j : ↥J => (j : Fin W)))
        ri cj hri hcj hentry hrow hcol
    have splitNorm_nonneg : ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℝ) (I J : Finset (Fin m)),
        0 ≤ splitNorm B I J := by
      intro m B I J
      exact statopia_math_node_1825044008_ae90a331.1 (↥I) (↥J)
        (B.submatrix (fun i : ↥I => (i : Fin m)) (fun j : ↥J => (j : Fin m)))
    have layer_nonneg : ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℝ)
        (Ip Ic : Set (Finset (Fin m))), 0 ≤ layerNorm B Ip Ic := by
      intro m B Ip Ic
      refine Real.sSup_nonneg ?_
      rintro r ⟨I, -, J, -, rfl⟩
      exact splitNorm_nonneg m B I J
    have bdd_layer : ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℝ) (Ic Ip : Set (Finset (Fin m))),
        BddAbove {r : ℝ | ∃ I ∈ Ic, ∃ J ∈ Ip, r = splitNorm B I J} := by
      intro m B Ic Ip
      obtain ⟨p₀, -, hmax⟩ := Finset.exists_max_image
        (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m)))
        (fun p : Finset (Fin m) × Finset (Fin m) => splitNorm B p.1 p.2)
        ⟨(∅, ∅), Finset.mem_univ _⟩
      exact ⟨splitNorm B p₀.1 p₀.2, fun r hr => by
        obtain ⟨I, -, J, -, rfl⟩ := hr
        exact hmax (I, J) (Finset.mem_univ _)⟩
    have rhoList_nonneg : ∀ (m : ℕ) (l : List (Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ)))
        (s : Set (Finset (Fin m))), 0 ≤ rhoList s l := by
      intro m l
      induction l with
      | nil =>
        intro s
        exact zero_le_one
      | cons p l ih =>
        intro s
        cases l with
        | nil => exact layer_nonneg m p.1 s (outSet m)
        | cons q rest =>
          show 0 ≤ layerNorm p.1 s (admissibleSets p.1 p.2) *
            rhoList (admissibleSets p.1 p.2) (q :: rest)
          exact mul_nonneg (layer_nonneg m p.1 s (admissibleSets p.1 p.2))
            (ih (admissibleSets p.1 p.2))
    have padB_of_lt : ∀ (b : Fin W0 → ℝ) (i : Fin W) (hi : (i : ℕ) < W0),
        padB b i = b ⟨i, hi⟩ := by
      intro b i hi
      simp only [padB, dif_pos hi]
    have adm_down : ∀ (A : Matrix (Fin W0) (Fin W0) ℝ) (b : Fin W0 → ℝ) (I : Finset (Fin W)),
        I ∈ admissibleSets (padM A) (padB b) → down I ∈ admissibleSets A b := by
      intro A b I hI k hk m hm hkm hneg
      have hk' : Fin.castLE hW0 k ∈ I := (down_mem I k).mp hk
      have hm' : Fin.castLE hW0 m ∈ I := (down_mem I m).mp hm
      have hne : Fin.castLE hW0 k ≠ Fin.castLE hW0 m := fun h =>
        hkm (Fin.castLE_injective hW0 h)
      have hrow : (padM A) (Fin.castLE hW0 k) = -((padM A) (Fin.castLE hW0 m)) := by
        funext j
        by_cases hj : (j : ℕ) < W0
        · have h1 : A k = -A m := by simpa using congrArg Prod.fst hneg
          have h2 : A k ⟨j, hj⟩ = -(A m ⟨j, hj⟩) := by simpa using congrFun h1 ⟨j, hj⟩
          simpa [padM_of_lt A (Fin.castLE hW0 k) j k.isLt hj,
            padM_of_lt A (Fin.castLE hW0 m) j m.isLt hj] using h2
        · have h0k : padM A (Fin.castLE hW0 k) j = 0 := padM_of_ge_col A _ j (by omega)
          have h0m : padM A (Fin.castLE hW0 m) j = 0 := padM_of_ge_col A _ j (by omega)
          simp [h0k, h0m]
      have hbias : padB b (Fin.castLE hW0 k) = -(padB b (Fin.castLE hW0 m)) := by
        rw [padB_of_lt b (Fin.castLE hW0 k) k.isLt, padB_of_lt b (Fin.castLE hW0 m) m.isLt]
        have h2 : b k = -b m := by simpa using congrArg Prod.snd hneg
        exact h2
      refine hI (Fin.castLE hW0 k) hk' (Fin.castLE hW0 m) hm' hne ?_
      show ((padM A) (Fin.castLE hW0 k), padB b (Fin.castLE hW0 k))
          = (-((padM A) (Fin.castLE hW0 m)), -(padB b (Fin.castLE hW0 m)))
      rw [hrow, hbias]
    have down_out : ∀ I ∈ outSet W, down I ∈ outSet W0 := by
      intro I hI
      have hI' : I = Finset.univ.filter (fun i : Fin W => (i : ℕ) = 0) := hI
      rw [hI']
      show down (Finset.univ.filter (fun i : Fin W => (i : ℕ) = 0))
          = Finset.univ.filter (fun i : Fin W0 => (i : ℕ) = 0)
      ext k
      simp only [down, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl
    have layer_cmp : ∀ (A : Matrix (Fin W0) (Fin W0) ℝ) (IcW IpW : Set (Finset (Fin W)))
        (Ic Ip : Set (Finset (Fin W0))),
        (∀ I ∈ IcW, down I ∈ Ic) → (∀ J ∈ IpW, down J ∈ Ip) →
        layerNorm (padM A) IpW IcW ≤ layerNorm A Ip Ic := by
      intro A IcW IpW Ic Ip hIc hIp
      refine Real.sSup_le ?_ (layer_nonneg W0 A Ip Ic)
      rintro r ⟨I, hI, J, hJ, rfl⟩
      exact (splitNorm_pad_le A I J).trans
        (le_csSup (bdd_layer W0 A Ic Ip) ⟨down I, hIc I hI, down J, hIp J hJ, rfl⟩)
    have rhoList_pad : ∀ (l : List (Matrix (Fin W0) (Fin W0) ℝ × (Fin W0 → ℝ)))
        (sW : Set (Finset (Fin W))) (s0 : Set (Finset (Fin W0))),
        (∀ I ∈ sW, down I ∈ s0) →
        rhoList sW (l.map (fun p : Matrix (Fin W0) (Fin W0) ℝ × (Fin W0 → ℝ) =>
          (padM p.1, padB p.2))) ≤ rhoList s0 l := by
      intro l
      induction l with
      | nil =>
        intro sW s0 _
        exact le_refl (1 : ℝ)
      | cons p l ih =>
        intro sW s0 hdown
        cases l with
        | nil =>
          exact layer_cmp p.1 (outSet W) sW (outSet W0) s0 down_out hdown
        | cons q rest =>
          exact mul_le_mul
            (layer_cmp p.1 (admissibleSets (padM p.1) (padB p.2)) sW
              (admissibleSets p.1 p.2) s0 (adm_down p.1 p.2) hdown)
            (ih (admissibleSets (padM p.1) (padB p.2)) (admissibleSets p.1 p.2)
              (adm_down p.1 p.2))
            (rhoList_nonneg W
              ((q :: rest).map (fun p : Matrix (Fin W0) (Fin W0) ℝ × (Fin W0 → ℝ) =>
                (padM p.1, padB p.2)))
              (admissibleSets (padM p.1) (padB p.2)))
            (layer_nonneg W0 p.1 s0 (admissibleSets p.1 p.2))
    have hMw2 : M.layers = N.layers.map (fun p : Matrix (Fin W0) (Fin W0) ℝ × (Fin W0 → ℝ) =>
        (padM p.1, padB p.2)) := by
      simp only [ReLUNet.layers, List.ofFn_eq_map, List.map_map]
      rfl
    show rhoList ({Finset.univ.filter (fun i : Fin W => (i : ℕ) < d)} : Set (Finset (Fin W)))
        M.layers
      ≤ rhoList ({Finset.univ.filter (fun i : Fin W0 => (i : ℕ) < d)} : Set (Finset (Fin W0)))
        N.layers
    rw [hMw2]
    exact rhoList_pad N.layers _ _ (fun I hI => by
      have hI' : I = Finset.univ.filter (fun i : Fin W => (i : ℕ) < d) := hI
      rw [hI']
      show down (Finset.univ.filter (fun i : Fin W => (i : ℕ) < d))
          = Finset.univ.filter (fun i : Fin W0 => (i : ℕ) < d)
      ext k
      simp only [down, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl)
  /- @proof-region region.target-node.session.b4267065a7be9da9 end -/

end Statlib.Imported
end

