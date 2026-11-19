import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_525214974_870e16cd_f849e771
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_1c32c16b8c6f451dadb7

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported
open PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2876950145_8d2fba33 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s) (L : ℕ) (hL : 1 ≤ L)
    (M : (Fin d → ℝ) → ℝ)
    (hM : M ∈
      PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.SSNN d
        (PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Wd d) L
        (PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Gds d s)),
    ∃ N : LNN.FNNRep d L,
      (∀ x : Fin d → ℝ, x ∈ LNN.cube d → N.toFun x = M x) ∧
      N.width ≤
        PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Wd d ∧
      N.rho ≤
        PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.Gds d s ∧
      (∀ g : (Fin d → ℝ) → ℝ,
        LNN.supNormOn (LNN.cube d) (fun x => N.toFun x - g x) =
          sSup ((fun x => |M x - g x|) ''
            PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.unitCube
              d)) := by
  /- @proof-region region.target-node.session.336cacfaa6e1b326 begin -/
  intro d hd s hs L hL M hM
  unfold SSNN at hM
  obtain ⟨N₀, hN, hρ⟩ := hM
  obtain ⟨weight, bias⟩ := N₀
  classical
  have hWpos : 0 < Wd d := by
    unfold Wd
    positivity
  have hWge1 : 1 ≤ Wd d := hWpos
  have hdle : d ≤ Wd d := by
    unfold Wd
    have h1 : (1 : ℕ) ≤ 20 * 4 ^ d :=
      Nat.succ_le_of_lt (Nat.mul_pos (by norm_num) (pow_pos (by norm_num) d))
    have h2 : d * 1 ≤ d * (20 * 4 ^ d) := Nat.mul_le_mul_left d h1
    have h3 : d ≤ 20 * d * 4 ^ d := by
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h2
    have h4 : 20 * d * 4 ^ d ≤ 20 * d * 4 ^ d + 8 * d + 2 := by omega
    exact le_trans h3 h4
  set pf : ℕ → ℕ := fun l => if l = 0 then d else if l = L + 1 then 1 else Wd d with hpf
  have hpf0 : pf 0 = d := by
    rw [hpf]
    simp
  have hpfL : pf (L + 1) = 1 := by
    rw [hpf]
    simp
  have hpfpos : ∀ l, l ≤ L + 1 → 1 ≤ pf l := by
    intro l hl
    simp only [hpf]
    split_ifs with h1 h2 <;> omega
  have hpfmid : ∀ l, 1 ≤ l → l ≤ L → pf l = Wd d := by
    intro l hl1 hl2
    simp only [hpf]
    split_ifs with h1 h2 <;> omega
  have hpfle : ∀ l, pf l ≤ Wd d := by
    intro l
    simp only [hpf]
    split_ifs with h1 h2 <;> omega
  set wm : ℕ → Matrix (Fin (Wd d)) (Fin (Wd d)) ℝ :=
    fun l => if h : l ≤ L then weight ⟨l, Nat.lt_succ_of_le h⟩ else 0 with hwm
  set bv : ℕ → Fin (Wd d) → ℝ :=
    fun l => if h : l ≤ L then bias ⟨l, Nat.lt_succ_of_le h⟩ else 0 with hbv
  set Wfun : (l : ℕ) → Matrix (Fin (pf (l + 1))) (Fin (pf l)) ℝ :=
    fun l i j => wm l ⟨i.1, lt_of_lt_of_le i.2 (hpfle (l + 1))⟩
      ⟨j.1, lt_of_lt_of_le j.2 (hpfle l)⟩ with hWfun
  set bfun : (l : ℕ) → Fin (pf (l + 1)) → ℝ :=
    fun l i => bv l ⟨i.1, lt_of_lt_of_le i.2 (hpfle (l + 1))⟩ with hbfun
  set N : LNN.FNNRep d L :=
    { p := pf
      hp_pos := hpfpos
      hp_zero := hpf0
      hp_last := hpfL
      W := Wfun
      b := bfun } with hNdef
  have hfun : ∀ x : Fin d → ℝ, x ∈ LNN.cube d → N.toFun x = M x := by
    intro x hx
    have hnn : ∀ i : Fin d, 0 ≤ x i := by
      have h := hx
      simp at h
      intro i
      have hi : (0 : ℝ) ≤ x i ∧ x i ≤ 1 := h i (Set.mem_univ i)
      exact hi.1
    have hpeel : ∀ (n : ℕ)
        (g : Fin (n + 1) → Matrix (Fin (Wd d)) (Fin (Wd d)) ℝ × (Fin (Wd d) → ℝ)),
        List.ofFn g = g 0 :: List.ofFn (fun i : Fin n => g i.succ) := by
      intro n g
      simp
    have hrun_single : ∀ (v : Fin (Wd d) → ℝ)
        (p : Matrix (Fin (Wd d)) (Fin (Wd d)) ℝ × (Fin (Wd d) → ℝ)),
        runLayers v [p] = affineMap p.1 p.2 v := by
      intro v p
      rfl
    have hrun_cons : ∀ (v : Fin (Wd d) → ℝ)
        (p : Matrix (Fin (Wd d)) (Fin (Wd d)) ℝ × (Fin (Wd d) → ℝ))
        (l : List (Matrix (Fin (Wd d)) (Fin (Wd d)) ℝ × (Fin (Wd d) → ℝ))), l ≠ [] →
        runLayers v (p :: l) = runLayers (reluVec (affineMap p.1 p.2 v)) l := by
      intro v p l hl
      cases l with
      | nil => exact absurd rfl hl
      | cons q rest => rfl
    have hcast_sum : ∀ (m n : ℕ) (h : m = n) (A : Fin n → ℝ) (v : Fin n → ℝ)
        (g : Fin m → ℝ),
        (∀ i : Fin m, g i = A (Fin.cast h i) * v (Fin.cast h i)) →
        ∑ i : Fin m, g i = ∑ j : Fin n, A j * v j := by
      intro m n h A v g hg
      subst h
      exact Finset.sum_congr rfl (fun i _ => hg i)
    let pad : Fin (Wd d) → ℝ := fun i => if h : (i : ℕ) < d then x ⟨i.1, h⟩ else 0
    let Q : ℕ → (Fin (Wd d) → ℝ) :=
      Nat.rec pad (fun j ih => reluVec (affineMap (wm j) (bv j) ih))
    have hQsucc : ∀ j : ℕ, Q (j + 1) = reluVec (affineMap (wm j) (bv j) (Q j)) := fun j => rfl
    have hwm_l : ∀ (l : ℕ) (hl : l ≤ L), wm l = weight ⟨l, Nat.lt_succ_of_le hl⟩ := by
      intro l hl
      simp only [hwm]
      exact dif_pos hl
    have hbv_l : ∀ (l : ℕ) (hl : l ≤ L), bv l = bias ⟨l, Nat.lt_succ_of_le hl⟩ := by
      intro l hl
      simp only [hbv]
      exact dif_pos hl
    have hdropNil : ∀ (m : ℕ)
        (g : Fin m → Matrix (Fin (Wd d)) (Fin (Wd d)) ℝ × (Fin (Wd d) → ℝ)),
        (List.ofFn g).drop m = [] := by
      intro m
      induction m with
      | zero =>
        intro g
        rfl
      | succ k ih =>
        intro g
        rw [hpeel k g]
        exact ih (fun i : Fin k => g i.succ)
    have hdropOfFn : ∀ (k m : ℕ)
        (g : Fin (m + 1) → Matrix (Fin (Wd d)) (Fin (Wd d)) ℝ × (Fin (Wd d) → ℝ))
        (hk : k < m + 1),
        (List.ofFn g).drop k = g ⟨k, hk⟩ :: (List.ofFn g).drop (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro m g hk
        rw [hpeel m g]
        rfl
      | succ k ih =>
        intro m g hk
        cases m with
        | zero => omega
        | succ m' =>
          rw [hpeel (Nat.succ m') g]
          show (List.ofFn (fun i : Fin (m' + 1) => g i.succ)).drop k
              = g ⟨k + 1, hk⟩ :: (List.ofFn (fun i : Fin (m' + 1) => g i.succ)).drop (k + 1)
          rw [ih m' (fun i : Fin (m' + 1) => g i.succ) (by omega)]
          rfl
    have hrunBridge : runLayers pad (List.ofFn (fun ℓ : Fin (L + 1) => (weight ℓ, bias ℓ)))
        = affineMap (wm L) (bv L) (Q L) := by
      have hmain : ∀ k : ℕ, k ≤ L →
          runLayers pad (List.ofFn (fun ℓ : Fin (L + 1) => (weight ℓ, bias ℓ)))
            = runLayers (Q k)
              ((List.ofFn (fun ℓ : Fin (L + 1) => (weight ℓ, bias ℓ))).drop k) := by
        intro k
        induction k with
        | zero =>
          intro _
          rfl
        | succ k ih =>
          intro hk
          have hkL : k ≤ L := by omega
          have hstep : (List.ofFn (fun ℓ : Fin (L + 1) => (weight ℓ, bias ℓ))).drop k
              = (weight ⟨k, by omega⟩, bias ⟨k, by omega⟩)
                :: (List.ofFn (fun ℓ : Fin (L + 1) => (weight ℓ, bias ℓ))).drop (k + 1) :=
            hdropOfFn k L (fun ℓ : Fin (L + 1) => (weight ℓ, bias ℓ)) (by omega)
          have hne : (List.ofFn (fun ℓ : Fin (L + 1) => (weight ℓ, bias ℓ))).drop (k + 1) ≠ [] := by
            rw [hdropOfFn (k + 1) L (fun ℓ : Fin (L + 1) => (weight ℓ, bias ℓ)) (by omega)]
            simp
          rw [ih hkL, hstep,
            hrun_cons (Q k) (weight ⟨k, by omega⟩, bias ⟨k, by omega⟩)
              ((List.ofFn (fun ℓ : Fin (L + 1) => (weight ℓ, bias ℓ))).drop (k + 1)) hne,
            hQsucc k, hwm_l k hkL, hbv_l k hkL]
      have hlast : (List.ofFn (fun ℓ : Fin (L + 1) => (weight ℓ, bias ℓ))).drop L
          = [(weight ⟨L, Nat.lt_succ_self L⟩, bias ⟨L, Nat.lt_succ_self L⟩)] := by
        rw [hdropOfFn L L (fun ℓ : Fin (L + 1) => (weight ℓ, bias ℓ)) (Nat.lt_succ_self L),
          hdropNil (L + 1) (fun ℓ : Fin (L + 1) => (weight ℓ, bias ℓ))]
      rw [hmain L (le_refl L), hlast, hrun_single (Q L), hwm_l L (le_refl L),
        hbv_l L (le_refl L)]
    have hprefix : ∀ (A : Fin (Wd d) → ℝ),
        (∀ j : Fin (Wd d), d ≤ (j : ℕ) → A j = 0) →
        (∑ i : Fin d, A ⟨(i : ℕ), lt_of_lt_of_le i.2 hdle⟩) = ∑ j : Fin (Wd d), A j := by
      intro A hA
      let f : ℕ → ℝ := fun k => A ⟨k % Wd d, Nat.mod_lt k hWpos⟩
      have hL : (∑ i : Fin d, A ⟨(i : ℕ), lt_of_lt_of_le i.2 hdle⟩)
          = ∑ k ∈ Finset.range d, f k := by
        rw [← Fin.sum_univ_eq_sum_range f d]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        show A ⟨(i : ℕ), lt_of_lt_of_le i.2 hdle⟩
          = A ⟨(i : ℕ) % Wd d, Nat.mod_lt (i : ℕ) hWpos⟩
        exact congrArg A (Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le i.2 hdle)).symm)
      have hR : (∑ j : Fin (Wd d), A j) = ∑ k ∈ Finset.range (Wd d), f k := by
        rw [← Fin.sum_univ_eq_sum_range f (Wd d)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        show A j = A ⟨(j : ℕ) % Wd d, Nat.mod_lt (j : ℕ) hWpos⟩
        exact congrArg A (Fin.ext (Nat.mod_eq_of_lt j.2).symm)
      rw [hL, hR]
      refine Finset.sum_subset (fun k hk => ?_) (fun k hk hnk => ?_)
      · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hdle)
      · show A ⟨k % Wd d, Nat.mod_lt k hWpos⟩ = 0
        rw [show (⟨k % Wd d, Nat.mod_lt k hWpos⟩ : Fin (Wd d))
            = ⟨k, Finset.mem_range.mp hk⟩ from
          Fin.ext (Nat.mod_eq_of_lt (Finset.mem_range.mp hk))]
        exact hA ⟨k, Finset.mem_range.mp hk⟩
          (Nat.le_of_not_lt (fun hc => hnk (Finset.mem_range.mpr hc)))
    set x0 : Fin (pf 0) → ℝ := fun i => x (Fin.cast hpf0 i) with hx0
    have hx0val : ∀ (i : Fin (pf 0)), x0 i = x ⟨(i : ℕ), hpf0 ▸ i.2⟩ := by
      intro i
      simp only [hx0]
      exact congrArg x (Fin.ext rfl)
    have hpadzero : ∀ (j : Fin (Wd d)), d ≤ (j : ℕ) → pad j = 0 := by
      intro j hj
      show (if h : (j : ℕ) < d then x ⟨(j : ℕ), h⟩ else 0) = 0
      exact dif_neg (by omega)
    have hcastsum : ∀ (k : ℕ) (h : pf k = Wd d) (Mm : Fin (Wd d) → Fin (Wd d) → ℝ)
        (uu : Fin (Wd d) → ℝ) (ir : Fin (Wd d)),
        (∑ j : Fin (pf k), Mm ir ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle k)⟩
            * uu ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle k)⟩)
          = ∑ j : Fin (Wd d), Mm ir j * uu j := by
      intro k h Mm uu ir
      exact hcast_sum (pf k) (Wd d) h (fun j => Mm ir j) uu
        (fun j => Mm ir ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle k)⟩
          * uu ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle k)⟩) (fun j => rfl)
    have hpadsum : ∀ (Mm : Fin (Wd d) → Fin (Wd d) → ℝ) (ir : Fin (Wd d)),
        (∑ j : Fin (pf 0), Mm ir ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle 0)⟩
            * pad ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle 0)⟩)
          = ∑ j : Fin (Wd d), Mm ir j * pad j := by
      intro Mm ir
      have hs1 : (∑ j : Fin (pf 0), Mm ir ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle 0)⟩
              * pad ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle 0)⟩)
          = ∑ j : Fin d, Mm ir ⟨(j : ℕ), lt_of_lt_of_le j.2 hdle⟩
              * pad ⟨(j : ℕ), lt_of_lt_of_le j.2 hdle⟩ :=
        hcast_sum (pf 0) d hpf0 (fun j : Fin d => Mm ir ⟨(j : ℕ), lt_of_lt_of_le j.2 hdle⟩)
          (fun j : Fin d => pad ⟨(j : ℕ), lt_of_lt_of_le j.2 hdle⟩)
          (fun j => Mm ir ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle 0)⟩
            * pad ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle 0)⟩) (fun j => rfl)
      rw [hs1]
      exact hprefix (fun j => Mm ir j * pad j) (fun j hj => by
        show Mm ir j * pad j = 0
        rw [hpadzero j hj, mul_zero])
    have hE : ∀ (k : ℕ), k ≤ L → ∀ (i : Fin (pf k)),
        Q k ⟨(i : ℕ), lt_of_lt_of_le i.2 (hpfle k)⟩ = relu ((N.evalAux x0 k) i) := by
      intro k
      induction k with
      | zero =>
        intro _ i
        have hval : Q 0 ⟨(i : ℕ), lt_of_lt_of_le i.2 (hpfle 0)⟩
            = x ⟨(i : ℕ), hpf0 ▸ i.2⟩ := by
          show (if h : (i : ℕ) < d then x ⟨(i : ℕ), h⟩ else 0) = x ⟨(i : ℕ), hpf0 ▸ i.2⟩
          exact dif_pos (hpf0 ▸ i.2)
        rw [hval]
        show x ⟨(i : ℕ), hpf0 ▸ i.2⟩ = relu (x0 i)
        rw [hx0val i]
        exact (max_eq_left (hnn ⟨(i : ℕ), hpf0 ▸ i.2⟩)).symm
      | succ k ih =>
        intro hk i
        have hkL : k ≤ L := by omega
        have hspec : (N.evalAux x0 (k + 1)) i
            = (N.W k).mulVec (fun j => relu ((N.evalAux x0 k) j)) i + N.b k i := rfl
        have hsumid : (wm k).mulVec (Q k) ⟨(i : ℕ), lt_of_lt_of_le i.2 (hpfle (k + 1))⟩
            = (N.W k).mulVec (fun j => relu ((N.evalAux x0 k) j)) i := by
          have h1 : (wm k).mulVec (Q k) ⟨(i : ℕ), lt_of_lt_of_le i.2 (hpfle (k + 1))⟩
              = ∑ j : Fin (Wd d),
                  (wm k) ⟨(i : ℕ), lt_of_lt_of_le i.2 (hpfle (k + 1))⟩ j * Q k j := rfl
          have h2 : (N.W k).mulVec (fun j => relu ((N.evalAux x0 k) j)) i
              = ∑ j : Fin (pf k),
                  (wm k) ⟨(i : ℕ), lt_of_lt_of_le i.2 (hpfle (k + 1))⟩
                    ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle k)⟩
                    * relu ((N.evalAux x0 k) j) := rfl
          rw [h1, h2]
          have hs : (∑ j : Fin (pf k),
                (wm k) ⟨(i : ℕ), lt_of_lt_of_le i.2 (hpfle (k + 1))⟩
                  ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle k)⟩
                  * relu ((N.evalAux x0 k) j))
              = ∑ j : Fin (pf k),
                (wm k) ⟨(i : ℕ), lt_of_lt_of_le i.2 (hpfle (k + 1))⟩
                  ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle k)⟩
                  * Q k ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle k)⟩ :=
            Finset.sum_congr rfl (fun j _ => by rw [← ih hkL j])
          rw [hs]
          by_cases hk0 : k = 0
          · subst hk0
            exact (hpadsum (fun a b => wm 0 a b)
              ⟨(i : ℕ), lt_of_lt_of_le i.2 (hpfle 1)⟩).symm
          · exact (hcastsum k (hpfmid k (by omega) hkL) (fun a b => wm k a b) (Q k)
              ⟨(i : ℕ), lt_of_lt_of_le i.2 (hpfle (k + 1))⟩).symm
        show relu ((wm k).mulVec (Q k) ⟨(i : ℕ), lt_of_lt_of_le i.2 (hpfle (k + 1))⟩
            + bv k ⟨(i : ℕ), lt_of_lt_of_le i.2 (hpfle (k + 1))⟩)
          = relu ((N.evalAux x0 (k + 1)) i)
        rw [hspec, hsumid]
    have htofun : N.toFun x
        = (N.evalAux x0 (L + 1)) ⟨0, hpfpos (L + 1) (le_refl (L + 1))⟩ := rfl
    have hLk : pf L = Wd d := hpfmid L hL le_rfl
    have hfinal : (N.evalAux x0 (L + 1)) ⟨0, hpfpos (L + 1) (le_refl (L + 1))⟩
        = affineMap (wm L) (bv L) (Q L) ⟨0, hWpos⟩ := by
      have hstep0 : (N.evalAux x0 (L + 1)) ⟨0, hpfpos (L + 1) (le_refl (L + 1))⟩
          = (∑ j : Fin (pf L),
              (wm L) ⟨0, hWpos⟩ ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle L)⟩
                * relu ((N.evalAux x0 L) j))
            + bv L ⟨0, hWpos⟩ := rfl
      rw [hstep0]
      have hs : (∑ j : Fin (pf L),
            (wm L) ⟨0, hWpos⟩ ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle L)⟩
              * relu ((N.evalAux x0 L) j))
          = ∑ j : Fin (pf L),
            (wm L) ⟨0, hWpos⟩ ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle L)⟩
              * Q L ⟨(j : ℕ), lt_of_lt_of_le j.2 (hpfle L)⟩ :=
        Finset.sum_congr rfl (fun j _ => by rw [← hE L le_rfl j])
      rw [hs, hcastsum L hLk (fun a b => wm L a b) (Q L) ⟨0, hWpos⟩]
      rfl
    have hMx : M x = affineMap (wm L) (bv L) (Q L) ⟨0, hWpos⟩ := by
      rw [← hN]
      show outCoord (runLayers pad
        (List.ofFn (fun ℓ : Fin (L + 1) => (weight ℓ, bias ℓ))))
        = affineMap (wm L) (bv L) (Q L) ⟨0, hWpos⟩
      rw [hrunBridge]
      show (if h : 0 < Wd d then ((wm L).mulVec (Q L)) ⟨0, h⟩ + bv L ⟨0, h⟩ else 0)
        = ((wm L).mulVec (Q L)) ⟨0, hWpos⟩ + bv L ⟨0, hWpos⟩
      rw [dif_pos hWpos]
    rw [htofun, hfinal, hMx]
  have hwidth : N.width ≤ Wd d := by
    simp only [LNN.FNNRep.width, hNdef]
    exact Finset.sup_le (fun l hl => hpfle l)
  have hrho : N.rho ≤ Gds d s := by
    have hwm_le : ∀ (l : ℕ) (hl : l ≤ L), wm l = weight ⟨l, Nat.lt_succ_of_le hl⟩ := by
      intro l hl
      simp only [hwm]
      exact dif_pos hl
    have hbv_le : ∀ (l : ℕ) (hl : l ≤ L), bv l = bias ⟨l, Nat.lt_succ_of_le hl⟩ := by
      intro l hl
      simp only [hbv]
      exact dif_pos hl
    rw [hNdef]
    refine le_trans (statopia_math_node_525214974_870e16cd d L hd hL weight bias
      ⟨pf, hpfpos, hpf0, hpfL,
        fun l i j => wm l ⟨i.1, lt_of_lt_of_le i.2 (hpfle (l + 1))⟩
          ⟨j.1, lt_of_lt_of_le j.2 (hpfle l)⟩,
        fun l i => bv l ⟨i.1, lt_of_lt_of_le i.2 (hpfle (l + 1))⟩⟩
      hpf0 hpfL hpfmid ?_ ?_) hρ
    · intro l hl i j hi hj
      simp only [hwm_le l hl]
    · intro l hl i hi
      simp only [hbv_le l hl]
  refine ⟨N, hfun, hwidth, hrho, ?_⟩
  intro g
  have hcube : LNN.cube d = unitCube d := by
    ext x
    simp [LNN.cube, unitCube, Pi.le_def]
  have himg : ((fun x => |N.toFun x - g x|) '' unitCube d)
      = ((fun x => |M x - g x|) '' unitCube d) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ LNN.cube d := by rw [hcube]; exact hx
      exact ⟨x, hx, by simp only [hfun x hx']⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ LNN.cube d := by rw [hcube]; exact hx
      exact ⟨x, hx, by simp only [hfun x hx']⟩
  rw [LNN.supNormOn, hcube, himg]
  /- @proof-region region.target-node.session.336cacfaa6e1b326 end -/

end Statlib.Imported

