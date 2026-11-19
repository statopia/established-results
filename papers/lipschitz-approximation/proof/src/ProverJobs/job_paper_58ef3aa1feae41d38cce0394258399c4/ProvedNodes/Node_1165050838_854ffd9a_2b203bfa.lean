import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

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
theorem statopia_math_node_1165050838_854ffd9a : ∀ (n : ℕ) (R : Fin n → ℝ)
    (I : Finset (Fin (4 + n))) (J : Finset (Fin ((n + 1) + n)))
    (h01 : ¬ ((⟨0, by omega⟩ : Fin (4 + n)) ∈ I ∧ (⟨1, by omega⟩ : Fin (4 + n)) ∈ I))
    (h23 : ¬ ((⟨2, by omega⟩ : Fin (4 + n)) ∈ I ∧ (⟨3, by omega⟩ : Fin (4 + n)) ∈ I))
    (huv : ∀ k : Fin n,
      ¬ ((⟨k.val + 1, by omega⟩ : Fin ((n + 1) + n)) ∈ J ∧
         (⟨(n + 1) + k.val, by omega⟩ : Fin ((n + 1) + n)) ∈ J))
    (w : ↥J → ℝ),
    let c : ℝ := (Real.sqrt 2)⁻¹;
    let mcf : Fin ((n + 1) + n) → ℝ := fun q =>
      if hq : (q : ℕ) = 0 then 1
      else if hq2 : (q : ℕ) ≤ n then R ⟨(q : ℕ) - 1, by omega⟩ else 0;
    let mcfm : Fin ((n + 1) + n) → ℝ := fun q =>
      if hq : (q : ℕ) = 0 then 1
      else if hq2 : (q : ℕ) ≤ n then -(R ⟨(q : ℕ) - 1, by omega⟩) else 0;
    let W : Matrix (Fin (4 + n)) (Fin ((n + 1) + n)) ℝ := fun i q =>
      if (i : ℕ) = 0 then c * mcf q
      else if (i : ℕ) = 1 then -(c * mcf q)
      else if (i : ℕ) = 2 then c * mcfm q
      else if (i : ℕ) = 3 then -(c * mcfm q)
      else if (q : ℕ) = (i : ℕ) - 3 then (-1 : ℝ)
      else if (q : ℕ) = (i : ℕ) - 4 + (n + 1) then (1 : ℝ)
      else 0;
    ∑ i : ↥I, (∑ j : ↥J, W (i : Fin (4 + n)) (j : Fin ((n + 1) + n)) * w j) ^ 2
      ≤ (1 + ∑ k : Fin n, R k ^ 2) * ∑ j : ↥J, w j ^ 2 := by
  /- @proof-region region.target-node.session.807f4861d156e568 begin -/
  intro n R I J h01 h23 huv w
  classical
  let c : ℝ := (Real.sqrt 2)⁻¹
  let mcf : Fin ((n + 1) + n) → ℝ := fun q =>
    if hq : (q : ℕ) = 0 then 1
    else if hq2 : (q : ℕ) ≤ n then R ⟨(q : ℕ) - 1, by omega⟩ else 0
  let mcfm : Fin ((n + 1) + n) → ℝ := fun q =>
    if hq : (q : ℕ) = 0 then 1
    else if hq2 : (q : ℕ) ≤ n then -(R ⟨(q : ℕ) - 1, by omega⟩) else 0
  let W : Matrix (Fin (4 + n)) (Fin ((n + 1) + n)) ℝ := fun i q =>
    if (i : ℕ) = 0 then c * mcf q
    else if (i : ℕ) = 1 then -(c * mcf q)
    else if (i : ℕ) = 2 then c * mcfm q
    else if (i : ℕ) = 3 then -(c * mcfm q)
    else if (q : ℕ) = (i : ℕ) - 3 then (-1 : ℝ)
    else if (q : ℕ) = (i : ℕ) - 4 + (n + 1) then (1 : ℝ)
    else 0
  change (∑ i : ↥I, (∑ j : ↥J, W (i : Fin (4 + n)) (j : Fin ((n + 1) + n)) * w j) ^ 2
      ≤ (1 + ∑ k : Fin n, R k ^ 2) * ∑ j : ↥J, w j ^ 2)
  let w' : Fin ((n + 1) + n) → ℝ := fun q => if h : q ∈ J then w ⟨q, h⟩ else 0
  have hw'pos : ∀ (q : Fin ((n + 1) + n)) (h : q ∈ J), w' q = w ⟨q, h⟩ := by
    intro q h
    show (if h : q ∈ J then w ⟨q, h⟩ else 0) = w ⟨q, h⟩
    rw [dif_pos h]
  have hw'neg : ∀ (q : Fin ((n + 1) + n)), q ∉ J → w' q = 0 := by
    intro q h
    show (if h : q ∈ J then w ⟨q, h⟩ else 0) = 0
    rw [dif_neg h]
  have hw'J : ∀ j : ↥J, w' (j : Fin ((n + 1) + n)) = w j := by
    intro j
    rw [hw'pos]
  have hJaux : ∀ G : Fin ((n + 1) + n) → ℝ, (∀ q, q ∉ J → G q = 0) →
      (∑ j : ↥J, G (j : Fin ((n + 1) + n))) = ∑ q, G q := by
    intro G hG
    rw [← Finset.attach_eq_univ (s := J), Finset.sum_attach]
    exact Finset.sum_subset (Finset.subset_univ J) (fun x _ hx => hG x hx)
  have hJ : ∀ g : Fin ((n + 1) + n) → ℝ,
      (∑ j : ↥J, g (j : Fin ((n + 1) + n)) * w j) = ∑ q, g q * w' q := by
    intro g
    have h1 : (∑ j : ↥J, g (j : Fin ((n + 1) + n)) * w j)
        = ∑ j : ↥J, (fun q => g q * w' q) (j : Fin ((n + 1) + n)) := by
      apply Finset.sum_congr rfl
      intro j _
      show g (j : Fin ((n + 1) + n)) * w j = g (j : Fin ((n + 1) + n)) * w' (j : Fin ((n + 1) + n))
      rw [hw'J j]
    rw [h1]
    exact hJaux (fun q => g q * w' q) (fun q hq => by
      show g q * w' q = 0
      rw [hw'neg q hq, mul_zero])
  let uh : Fin ((n + 1) + n) := ⟨0, by omega⟩
  let uk : Fin n → Fin ((n + 1) + n) := fun k => ⟨k.val + 1, by have h := k.isLt; omega⟩
  let vk : Fin n → Fin ((n + 1) + n) := fun k => ⟨(n + 1) + k.val, by have h := k.isLt; omega⟩
  have huhv : (uh : ℕ) = 0 := rfl
  have hukv : ∀ k : Fin n, (uk k : ℕ) = k.val + 1 := fun k => rfl
  have hvkv : ∀ k : Fin n, (vk k : ℕ) = (n + 1) + k.val := fun k => rfl
  have huk_inj : Function.Injective uk := by
    intro a b hab
    have hv : (uk a : ℕ) = (uk b : ℕ) := congrArg Fin.val hab
    rw [hukv a, hukv b] at hv
    show (⟨a.val, a.isLt⟩ : Fin n) = ⟨b.val, b.isLt⟩
    exact Fin.mk_eq_mk.mpr (by omega)
  have hvk_inj : Function.Injective vk := by
    intro a b hab
    have hv : (vk a : ℕ) = (vk b : ℕ) := congrArg Fin.val hab
    rw [hvkv a, hvkv b] at hv
    show (⟨a.val, a.isLt⟩ : Fin n) = ⟨b.val, b.isLt⟩
    exact Fin.mk_eq_mk.mpr (by omega)
  have uh_ne_uk : ∀ k : Fin n, uh ≠ uk k := by
    intro k h
    have h1 : (uh : ℕ) = (uk k : ℕ) := congrArg Fin.val h
    rw [huhv, hukv k] at h1
    omega
  have uh_ne_vk : ∀ k : Fin n, uh ≠ vk k := by
    intro k h
    have h1 : (uh : ℕ) = (vk k : ℕ) := congrArg Fin.val h
    rw [huhv, hvkv k] at h1
    omega
  have hdisj : Disjoint (Finset.univ.image uk) (Finset.univ.image vk) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    have h1 : (uk a : ℕ) = (vk b : ℕ) := by rw [ha, hb]
    rw [hukv a, hvkv b] at h1
    omega
  have hIns : uh ∉ ((Finset.univ.image uk) ∪ (Finset.univ.image vk)) := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      exact uh_ne_uk k hk.symm
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      exact uh_ne_vk k hk.symm
  have hsumImgU (g : Fin ((n + 1) + n) → ℝ) :
      ∑ q ∈ (Finset.univ.image uk), g q = ∑ k : Fin n, g (uk k) :=
    Finset.sum_image (by intro x _ y _ hxy; exact huk_inj hxy)
  have hsumImgV (g : Fin ((n + 1) + n) → ℝ) :
      ∑ q ∈ (Finset.univ.image vk), g q = ∑ k : Fin n, g (vk k) :=
    Finset.sum_image (by intro x _ y _ hxy; exact hvk_inj hxy)
  have hsumUnion (g : Fin ((n + 1) + n) → ℝ) :
      ∑ q ∈ ((Finset.univ.image uk) ∪ (Finset.univ.image vk)), g q
        = ∑ q ∈ (Finset.univ.image uk), g q + ∑ q ∈ (Finset.univ.image vk), g q :=
    Finset.sum_union hdisj
  have hsumIns (g : Fin ((n + 1) + n) → ℝ) :
      ∑ q ∈ insert uh ((Finset.univ.image uk) ∪ (Finset.univ.image vk)), g q
        = g uh + ∑ q ∈ ((Finset.univ.image uk) ∪ (Finset.univ.image vk)), g q :=
    Finset.sum_insert hIns
  have hcol : ∀ f : Fin ((n + 1) + n) → ℝ,
      ∑ q, f q = f uh + (∑ k : Fin n, f (uk k) + ∑ k : Fin n, f (vk k)) := by
    intro f
    have hsplit : (Finset.univ : Finset (Fin ((n + 1) + n)))
        = insert uh ((Finset.univ.image uk) ∪ (Finset.univ.image vk)) := by
      ext q
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        true_and]
      constructor
      · intro _
        obtain hq | hq := Nat.eq_zero_or_pos (q : ℕ)
        · left
          show (⟨q.val, q.isLt⟩ : Fin ((n + 1) + n)) = ⟨0, by omega⟩
          exact Fin.mk_eq_mk.mpr (by omega)
        · by_cases hq2 : (q : ℕ) ≤ n
          · right; left
            exact ⟨⟨(q : ℕ) - 1, by omega⟩, by
              show (⟨((q : ℕ) - 1) + 1, by omega⟩ : Fin ((n + 1) + n)) = ⟨q.val, q.isLt⟩
              exact Fin.mk_eq_mk.mpr (by omega)⟩
          · right; right
            exact ⟨⟨(q : ℕ) - (n + 1), by omega⟩, by
              show (⟨(n + 1) + ((q : ℕ) - (n + 1)), by omega⟩ : Fin ((n + 1) + n))
                = ⟨q.val, q.isLt⟩
              exact Fin.mk_eq_mk.mpr (by omega)⟩
      · intro _; trivial
    rw [hsplit, hsumIns f, hsumUnion f, hsumImgU f, hsumImgV f]
  have hmcf0 : mcf uh = 1 := by
    show (if hq : (uh : ℕ) = 0 then 1
      else if hq2 : (uh : ℕ) ≤ n then R ⟨(uh : ℕ) - 1, by omega⟩ else 0) = 1
    rw [dif_pos huhv]
  have hmcfuk : ∀ k : Fin n, mcf (uk k) = R k := by
    intro k
    show (if hq : (uk k : ℕ) = 0 then 1
      else if hq2 : (uk k : ℕ) ≤ n then R ⟨(uk k : ℕ) - 1, by omega⟩ else 0) = R k
    rw [dif_neg (by rw [hukv k]; omega), dif_pos (by rw [hukv k]; omega)]
    apply congrArg R
    rw [show k = (⟨k.val, k.isLt⟩ : Fin n) from rfl]
    exact Fin.mk_eq_mk.mpr (by rw [hukv k]; omega)
  have hmcfvk : ∀ k : Fin n, mcf (vk k) = 0 := by
    intro k
    show (if hq : (vk k : ℕ) = 0 then 1
      else if hq2 : (vk k : ℕ) ≤ n then R ⟨(vk k : ℕ) - 1, by omega⟩ else 0) = 0
    rw [dif_neg (by rw [hvkv k]; omega), dif_neg (by rw [hvkv k]; omega)]
  have hmcfm0 : mcfm uh = 1 := by
    show (if hq : (uh : ℕ) = 0 then 1
      else if hq2 : (uh : ℕ) ≤ n then -(R ⟨(uh : ℕ) - 1, by omega⟩) else 0) = 1
    rw [dif_pos huhv]
  have hmcfmuk : ∀ k : Fin n, mcfm (uk k) = -R k := by
    intro k
    show (if hq : (uk k : ℕ) = 0 then 1
      else if hq2 : (uk k : ℕ) ≤ n then -(R ⟨(uk k : ℕ) - 1, by omega⟩) else 0) = -R k
    rw [dif_neg (by rw [hukv k]; omega), dif_pos (by rw [hukv k]; omega)]
    rw [neg_inj]
    apply congrArg R
    rw [show k = (⟨k.val, k.isLt⟩ : Fin n) from rfl]
    exact Fin.mk_eq_mk.mpr (by rw [hukv k]; omega)
  have hmcfmvk : ∀ k : Fin n, mcfm (vk k) = 0 := by
    intro k
    show (if hq : (vk k : ℕ) = 0 then 1
      else if hq2 : (vk k : ℕ) ≤ n then -(R ⟨(vk k : ℕ) - 1, by omega⟩) else 0) = 0
    rw [dif_neg (by rw [hvkv k]; omega), dif_neg (by rw [hvkv k]; omega)]
  have hWval : ∀ (i : Fin (4 + n)) (q : Fin ((n + 1) + n)),
      W i q = (if (i : ℕ) = 0 then c * mcf q
        else if (i : ℕ) = 1 then -(c * mcf q)
        else if (i : ℕ) = 2 then c * mcfm q
        else if (i : ℕ) = 3 then -(c * mcfm q)
        else if (q : ℕ) = (i : ℕ) - 3 then (-1 : ℝ)
        else if (q : ℕ) = (i : ℕ) - 4 + (n + 1) then (1 : ℝ)
        else 0) := fun i q => rfl
  let u0 : Fin (4 + n) := ⟨0, by omega⟩
  let u1 : Fin (4 + n) := ⟨1, by omega⟩
  let u2 : Fin (4 + n) := ⟨2, by omega⟩
  let u3 : Fin (4 + n) := ⟨3, by omega⟩
  let ui : Fin n → Fin (4 + n) := fun k => ⟨4 + k.val, by have h := k.isLt; omega⟩
  have hu0v : (u0 : ℕ) = 0 := rfl
  have hu1v : (u1 : ℕ) = 1 := rfl
  have hu2v : (u2 : ℕ) = 2 := rfl
  have hu3v : (u3 : ℕ) = 3 := rfl
  have huiv : ∀ k : Fin n, (ui k : ℕ) = 4 + k.val := fun k => rfl
  have hW0 : ∀ q : Fin ((n + 1) + n), W u0 q = c * mcf q := by
    intro q
    rw [hWval, hu0v]
    simp
  have hW1 : ∀ q : Fin ((n + 1) + n), W u1 q = -(c * mcf q) := by
    intro q
    rw [hWval, hu1v]
    simp
  have hW2 : ∀ q : Fin ((n + 1) + n), W u2 q = c * mcfm q := by
    intro q
    rw [hWval, hu2v]
    simp
  have hW3 : ∀ q : Fin ((n + 1) + n), W u3 q = -(c * mcfm q) := by
    intro q
    rw [hWval, hu3v]
    simp
  set α : ℝ := w' uh with hα
  set t : ℝ := ∑ k : Fin n, R k * w' (uk k) with ht
  set U : ℝ := ∑ k : Fin n, (w' (uk k)) ^ 2 with hU
  set V : ℝ := ∑ k : Fin n, (w' (vk k)) ^ 2 with hV
  set S0 : ℝ := ∑ k : Fin n, R k ^ 2 with hS0
  have hsumneg : ∑ k : Fin n, (-R k) * w' (uk k) = -t := by
    have e : ∀ k : Fin n, (-R k) * w' (uk k) = -(R k * w' (uk k)) := fun k => by rw [neg_mul]
    rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_neg_distrib, ht]
  have hmcf_sum : ∑ q, mcf q * w' q = α + t := by
    rw [hcol (fun q => mcf q * w' q)]
    simp only [hmcf0, hmcfuk, hmcfvk, one_mul, zero_mul, Finset.sum_const_zero, add_zero, hα, ht]
  have hmcfm_sum : ∑ q, mcfm q * w' q = α + -t := by
    rw [hcol (fun q => mcfm q * w' q)]
    simp only [hmcfm0, hmcfmuk, hmcfmvk, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
      hα, ht, hsumneg]
  have hw2_sum : ∑ q, w' q ^ 2 = α ^ 2 + U + V := by
    rw [hcol (fun q => w' q ^ 2), hα, hU, hV]
    ring
  have hw2J : ∑ j : ↥J, w j ^ 2 = ∑ q, w' q ^ 2 := by
    have h := hJ (fun q => w' q)
    simp only [pow_two] at h ⊢
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    rw [hw'J j]
  have hS0v : ∑ q, W u0 q * w' q = c * (α + t) := by
    have e : ∀ q : Fin ((n + 1) + n),
        W u0 q * w' q = c * (mcf q * w' q) := by
      intro q; rw [hW0 q]; ring
    rw [Finset.sum_congr rfl (fun q _ => e q), ← Finset.mul_sum, hmcf_sum]
  have hS1v : ∑ q, W u1 q * w' q = -(c * (α + t)) := by
    have e : ∀ q : Fin ((n + 1) + n),
        W u1 q * w' q = -(c * (mcf q * w' q)) := by
      intro q; rw [hW1 q]; ring
    rw [Finset.sum_congr rfl (fun q _ => e q), Finset.sum_neg_distrib, ← Finset.mul_sum, hmcf_sum]
  have hS2v : ∑ q, W u2 q * w' q = c * (α + -t) := by
    have e : ∀ q : Fin ((n + 1) + n),
        W u2 q * w' q = c * (mcfm q * w' q) := by
      intro q; rw [hW2 q]; ring
    rw [Finset.sum_congr rfl (fun q _ => e q), ← Finset.mul_sum, hmcfm_sum]
  have hS3v : ∑ q, W u3 q * w' q = -(c * (α + -t)) := by
    have e : ∀ q : Fin ((n + 1) + n),
        W u3 q * w' q = -(c * (mcfm q * w' q)) := by
      intro q; rw [hW3 q]; ring
    rw [Finset.sum_congr rfl (fun q _ => e q), Finset.sum_neg_distrib, ← Finset.mul_sum, hmcfm_sum]
  have hWuh : ∀ k : Fin n, W (ui k) uh = 0 := by
    intro k
    rw [hWval, huiv k, huhv]
    rw [if_neg (show ¬ ((4 + k.val : ℕ) = 0) from by omega),
        if_neg (show ¬ ((4 + k.val : ℕ) = 1) from by omega),
        if_neg (show ¬ ((4 + k.val : ℕ) = 2) from by omega),
        if_neg (show ¬ ((4 + k.val : ℕ) = 3) from by omega),
        if_neg (show ¬ ((0 : ℕ) = (4 + k.val) - 3) from by omega),
        if_neg (show ¬ ((0 : ℕ) = (4 + k.val) - 4 + (n + 1)) from by omega)]
  have hvalne : ∀ (k k' : Fin n), k' ≠ k → k'.val ≠ k.val := by
    intro k k' h he
    exact h (by
      rw [show k' = (⟨k'.val, k'.isLt⟩ : Fin n) from rfl,
          show k = (⟨k.val, k.isLt⟩ : Fin n) from rfl]
      exact Fin.mk_eq_mk.mpr he)
  have hWuk : ∀ (k k' : Fin n), W (ui k) (uk k') = (if k' = k then (-1 : ℝ) else 0) := by
    intro k k'
    rw [hWval, huiv k, hukv k']
    rw [if_neg (show ¬ ((4 + k.val : ℕ) = 0) from by omega),
        if_neg (show ¬ ((4 + k.val : ℕ) = 1) from by omega),
        if_neg (show ¬ ((4 + k.val : ℕ) = 2) from by omega),
        if_neg (show ¬ ((4 + k.val : ℕ) = 3) from by omega)]
    by_cases h : k' = k
    · have hv : k'.val = k.val := congrArg Fin.val h
      rw [if_pos (show ((k'.val + 1 : ℕ) = (4 + k.val) - 3) from by omega), if_pos h]
    · have hv : k'.val ≠ k.val := hvalne k k' h
      rw [if_neg (show ¬ ((k'.val + 1 : ℕ) = (4 + k.val) - 3) from by omega),
          if_neg (show ¬ ((k'.val + 1 : ℕ) = (4 + k.val) - 4 + (n + 1)) from by omega),
          if_neg h]
  have hWvk : ∀ (k k' : Fin n), W (ui k) (vk k') = (if k' = k then (1 : ℝ) else 0) := by
    intro k k'
    rw [hWval, huiv k, hvkv k']
    rw [if_neg (show ¬ ((4 + k.val : ℕ) = 0) from by omega),
        if_neg (show ¬ ((4 + k.val : ℕ) = 1) from by omega),
        if_neg (show ¬ ((4 + k.val : ℕ) = 2) from by omega),
        if_neg (show ¬ ((4 + k.val : ℕ) = 3) from by omega)]
    by_cases h : k' = k
    · have hv : k'.val = k.val := congrArg Fin.val h
      rw [if_neg (show ¬ (((n + 1) + k'.val : ℕ) = (4 + k.val) - 3) from by omega),
          if_pos (show (((n + 1) + k'.val : ℕ) = (4 + k.val) - 4 + (n + 1)) from by omega),
          if_pos h]
    · have hv : k'.val ≠ k.val := hvalne k k' h
      rw [if_neg (show ¬ (((n + 1) + k'.val : ℕ) = (4 + k.val) - 3) from by omega),
          if_neg (show ¬ (((n + 1) + k'.val : ℕ) = (4 + k.val) - 4 + (n + 1)) from by omega),
          if_neg h]
  have hdelta : ∀ (f : Fin n → ℝ) (k : Fin n),
      ∑ k' : Fin n, (if k' = k then f k' else 0) = f k := by
    intro f k
    rw [← Finset.sum_subset (Finset.subset_univ ({k} : Finset (Fin n))) (by
      intro x _ hx
      simp only [Finset.mem_singleton] at hx
      exact if_neg hx)]
    rw [Finset.sum_singleton, if_pos rfl]
  have hone_uk : ∀ k : Fin n,
      ∑ k' : Fin n, (if k' = k then (-1 : ℝ) else 0) * w' (uk k') = -w' (uk k) := by
    intro k
    have e : ∀ k' : Fin n, (if k' = k then (-1 : ℝ) else 0) * w' (uk k')
        = (if k' = k then -(w' (uk k')) else 0) := by
      intro k'; by_cases h : k' = k <;> simp [h]
    rw [Finset.sum_congr rfl (fun k' _ => e k'), hdelta (fun k' => -(w' (uk k'))) k]
  have hone_vk : ∀ k : Fin n,
      ∑ k' : Fin n, (if k' = k then (1 : ℝ) else 0) * w' (vk k') = w' (vk k) := by
    intro k
    have e : ∀ k' : Fin n, (if k' = k then (1 : ℝ) else 0) * w' (vk k')
        = (if k' = k then (w' (vk k')) else 0) := by
      intro k'; by_cases h : k' = k <;> simp [h]
    rw [Finset.sum_congr rfl (fun k' _ => e k'), hdelta (fun k' => w' (vk k')) k]
  have hSkv : ∀ k : Fin n, ∑ q, W (ui k) q * w' q = w' (vk k) - w' (uk k) := by
    intro k
    rw [hcol (fun q => W (ui k) q * w' q), hWuh k, zero_mul, zero_add]
    rw [show (∑ k' : Fin n, W (ui k) (uk k') * w' (uk k'))
        = ∑ k' : Fin n, (if k' = k then (-1 : ℝ) else 0) * w' (uk k') from
      Finset.sum_congr rfl (fun k' _ => by rw [hWuk k k'])]
    rw [show (∑ k' : Fin n, W (ui k) (vk k') * w' (vk k'))
        = ∑ k' : Fin n, (if k' = k then (1 : ℝ) else 0) * w' (vk k') from
      Finset.sum_congr rfl (fun k' _ => by rw [hWvk k k'])]
    rw [hone_uk k, hone_vk k]
    ring
  have hIaux : ∀ H : Fin (4 + n) → ℝ, (∑ i : ↥I, H (i : Fin (4 + n))) = ∑ i ∈ I, H i := by
    intro H
    rw [← Finset.attach_eq_univ (s := I), Finset.sum_attach]
  have hrow : ∀ i : Fin (4 + n),
      (∑ j : ↥J, W i (j : Fin ((n + 1) + n)) * w j) = ∑ q, W i q * w' q :=
    fun i => hJ (fun q => W i q)
  have hstep1 : (∑ i : ↥I, (∑ j : ↥J, W (i : Fin (4 + n)) (j : Fin ((n + 1) + n)) * w j) ^ 2)
      = ∑ i : ↥I, (∑ q, W (i : Fin (4 + n)) q * w' q) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hrow (i : Fin (4 + n))]
  have hstep2 : (∑ i : ↥I, (∑ q, W (i : Fin (4 + n)) q * w' q) ^ 2)
      = ∑ i ∈ I, (∑ q, W i q * w' q) ^ 2 :=
    hIaux (fun i => (∑ q, W i q * w' q) ^ 2)
  rw [hstep1, hstep2, hw2J, hw2_sum]
  set P0 : ℝ := (c * (α + t)) ^ 2 with hP0
  set P2 : ℝ := (c * (α + -t)) ^ 2 with hP2
  have hdeltaI : ∀ (k : Fin (4 + n)) (X : ℝ),
      ∑ i ∈ I, (if i = k then X else 0) = if k ∈ I then X else 0 := by
    intro k X
    by_cases hk : k ∈ I
    · rw [if_pos hk]
      rw [← Finset.sum_subset (show ({k} : Finset (Fin (4 + n))) ⊆ I from by
          intro x hx
          rw [Finset.mem_singleton] at hx
          rw [hx]
          exact hk)
        (by
          intro x _ hx
          rw [Finset.mem_singleton] at hx
          exact if_neg hx)]
      rw [Finset.sum_singleton, if_pos rfl]
    · rw [if_neg hk]
      rw [← Finset.sum_subset (show (∅ : Finset (Fin (4 + n))) ⊆ I from by simp)
        (by
          intro x hx _
          rw [if_neg (by intro hxk; exact hk (hxk ▸ hx))])]
      simp
  have hdeltaJ : ∀ (j : ℕ) (X : ℝ),
      ∑ i ∈ I, (if (i : ℕ) = j then X else 0) = if (∃ i ∈ I, (i : ℕ) = j) then X else 0 := by
    intro j X
    by_cases hj : ∃ i ∈ I, (i : ℕ) = j
    · rw [if_pos hj]
      obtain ⟨k, hkI, hkj⟩ := hj
      rw [← Finset.sum_subset (show ({k} : Finset (Fin (4 + n))) ⊆ I from by
          intro x hx
          rw [Finset.mem_singleton] at hx
          rw [hx]
          exact hkI)
        (by
          intro x _ hx
          rw [Finset.mem_singleton] at hx
          rw [if_neg]
          intro hxj
          exact hx (by
            rw [show x = (⟨x.val, x.isLt⟩ : Fin (4 + n)) from rfl,
                show k = (⟨k.val, k.isLt⟩ : Fin (4 + n)) from rfl]
            exact Fin.mk_eq_mk.mpr (by omega)))]
      rw [Finset.sum_singleton, if_pos hkj]
    · rw [if_neg hj]
      rw [← Finset.sum_subset (show (∅ : Finset (Fin (4 + n))) ⊆ I from by simp)
        (by
          intro x hx _
          rw [if_neg (by intro hxj; exact hj ⟨x, hx, hxj⟩)])]
      simp
  have h01' : ¬ ((∃ i ∈ I, (i : ℕ) = 0) ∧ (∃ j ∈ I, (j : ℕ) = 1)) := by
    rintro ⟨⟨i, hiI, hi0⟩, ⟨j, hjI, hj1⟩⟩
    have hi : i = (⟨0, by omega⟩ : Fin (4 + n)) := by
      rw [show i = (⟨i.val, i.isLt⟩ : Fin (4 + n)) from rfl]
      exact Fin.mk_eq_mk.mpr (by omega)
    have hj : j = (⟨1, by omega⟩ : Fin (4 + n)) := by
      rw [show j = (⟨j.val, j.isLt⟩ : Fin (4 + n)) from rfl]
      exact Fin.mk_eq_mk.mpr (by omega)
    rw [hi] at hiI
    rw [hj] at hjI
    exact h01 ⟨hiI, hjI⟩
  have h23' : ¬ ((∃ i ∈ I, (i : ℕ) = 2) ∧ (∃ j ∈ I, (j : ℕ) = 3)) := by
    rintro ⟨⟨i, hiI, hi0⟩, ⟨j, hjI, hj1⟩⟩
    have hi : i = (⟨2, by omega⟩ : Fin (4 + n)) := by
      rw [show i = (⟨i.val, i.isLt⟩ : Fin (4 + n)) from rfl]
      exact Fin.mk_eq_mk.mpr (by omega)
    have hj : j = (⟨3, by omega⟩ : Fin (4 + n)) := by
      rw [show j = (⟨j.val, j.isLt⟩ : Fin (4 + n)) from rfl]
      exact Fin.mk_eq_mk.mpr (by omega)
    rw [hi] at hiI
    rw [hj] at hjI
    exact h23 ⟨hiI, hjI⟩
  have hSf0 : ∀ i : Fin (4 + n), (i : ℕ) = 0 → (∑ q, W i q * w' q) ^ 2 = P0 := by
    intro i h
    have hi : i = u0 := by
      rw [show i = (⟨i.val, i.isLt⟩ : Fin (4 + n)) from rfl]
      exact Fin.mk_eq_mk.mpr h
    rw [hi, hS0v, hP0]
  have hSf1 : ∀ i : Fin (4 + n), (i : ℕ) = 1 → (∑ q, W i q * w' q) ^ 2 = P0 := by
    intro i h
    have hi : i = u1 := by
      rw [show i = (⟨i.val, i.isLt⟩ : Fin (4 + n)) from rfl]
      exact Fin.mk_eq_mk.mpr h
    rw [hi, hS1v, hP0]
    ring
  have hSf2 : ∀ i : Fin (4 + n), (i : ℕ) = 2 → (∑ q, W i q * w' q) ^ 2 = P2 := by
    intro i h
    have hi : i = u2 := by
      rw [show i = (⟨i.val, i.isLt⟩ : Fin (4 + n)) from rfl]
      exact Fin.mk_eq_mk.mpr h
    rw [hi, hS2v, hP2]
  have hSf3 : ∀ i : Fin (4 + n), (i : ℕ) = 3 → (∑ q, W i q * w' q) ^ 2 = P2 := by
    intro i h
    have hi : i = u3 := by
      rw [show i = (⟨i.val, i.isLt⟩ : Fin (4 + n)) from rfl]
      exact Fin.mk_eq_mk.mpr h
    rw [hi, hS3v, hP2]
    ring
  have hP0nn : (0 : ℝ) ≤ P0 := by rw [hP0]; exact sq_nonneg _
  have hP2nn : (0 : ℝ) ≤ P2 := by rw [hP2]; exact sq_nonneg _
  have hA : ∑ i ∈ I, (if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then P0 else 0) ≤ P0 := by
    have hstep : ∑ i ∈ I, (if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then P0 else 0)
        = ∑ i ∈ I, (if (i : ℕ) = 0 then P0 else 0)
          + ∑ i ∈ I, (if (i : ℕ) = 1 then P0 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h0 : (i : ℕ) = 0
      · rw [if_pos (Or.inl h0), if_pos h0, if_neg (by omega : ¬ (i : ℕ) = 1)]
        ring
      · by_cases h1 : (i : ℕ) = 1
        · rw [if_pos (Or.inr h1), if_neg h0, if_pos h1]
          ring
        · rw [if_neg (by omega : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = 1)), if_neg h0, if_neg h1]
          ring
    rw [hstep, hdeltaJ 0 P0, hdeltaJ 1 P0]
    by_cases h0 : ∃ i ∈ I, (i : ℕ) = 0
    · by_cases h1 : ∃ i ∈ I, (i : ℕ) = 1
      · exact absurd ⟨h0, h1⟩ h01'
      · rw [if_pos h0, if_neg h1]; linarith
    · by_cases h1 : ∃ i ∈ I, (i : ℕ) = 1
      · rw [if_neg h0, if_pos h1]; linarith
      · rw [if_neg h0, if_neg h1]; linarith
  have hB : ∑ i ∈ I, (if (i : ℕ) = 2 ∨ (i : ℕ) = 3 then P2 else 0) ≤ P2 := by
    have hstep : ∑ i ∈ I, (if (i : ℕ) = 2 ∨ (i : ℕ) = 3 then P2 else 0)
        = ∑ i ∈ I, (if (i : ℕ) = 2 then P2 else 0)
          + ∑ i ∈ I, (if (i : ℕ) = 3 then P2 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h0 : (i : ℕ) = 2
      · rw [if_pos (Or.inl h0), if_pos h0, if_neg (by omega : ¬ (i : ℕ) = 3)]
        ring
      · by_cases h1 : (i : ℕ) = 3
        · rw [if_pos (Or.inr h1), if_neg h0, if_pos h1]
          ring
        · rw [if_neg (by omega : ¬ ((i : ℕ) = 2 ∨ (i : ℕ) = 3)), if_neg h0, if_neg h1]
          ring
    rw [hstep, hdeltaJ 2 P2, hdeltaJ 3 P2]
    by_cases h0 : ∃ i ∈ I, (i : ℕ) = 2
    · by_cases h1 : ∃ i ∈ I, (i : ℕ) = 3
      · exact absurd ⟨h0, h1⟩ h23'
      · rw [if_pos h0, if_neg h1]; linarith
    · by_cases h1 : ∃ i ∈ I, (i : ℕ) = 3
      · rw [if_neg h0, if_pos h1]; linarith
      · rw [if_neg h0, if_neg h1]; linarith
  have hmod : ∑ i ∈ I, (if (i : ℕ) < 4 then (∑ q, W i q * w' q) ^ 2 else 0) ≤ P0 + P2 := by
    have hpt : ∀ i ∈ I, (if (i : ℕ) < 4 then (∑ q, W i q * w' q) ^ 2 else 0)
        ≤ (if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then P0 else 0)
          + (if (i : ℕ) = 2 ∨ (i : ℕ) = 3 then P2 else 0) := by
      intro i _
      by_cases h4 : (i : ℕ) < 4
      · rw [if_pos h4]
        by_cases h0 : (i : ℕ) = 0
        · rw [hSf0 i h0, if_pos (Or.inl h0), if_neg (by omega : ¬ ((i : ℕ) = 2 ∨ (i : ℕ) = 3))]
          linarith
        · by_cases h1 : (i : ℕ) = 1
          · rw [hSf1 i h1, if_pos (Or.inr h1), if_neg (by omega : ¬ ((i : ℕ) = 2 ∨ (i : ℕ) = 3))]
            linarith
          · by_cases h2 : (i : ℕ) = 2
            · rw [hSf2 i h2, if_neg (by omega : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = 1)), if_pos (Or.inl h2)]
              linarith
            · have h3 : (i : ℕ) = 3 := by omega
              rw [hSf3 i h3, if_neg (by omega : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = 1)), if_pos (Or.inr h3)]
              linarith
      · rw [if_neg h4, if_neg (by omega : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = 1)),
          if_neg (by omega : ¬ ((i : ℕ) = 2 ∨ (i : ℕ) = 3))]
        linarith
    calc ∑ i ∈ I, (if (i : ℕ) < 4 then (∑ q, W i q * w' q) ^ 2 else 0)
        ≤ ∑ i ∈ I, ((if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then P0 else 0)
            + (if (i : ℕ) = 2 ∨ (i : ℕ) = 3 then P2 else 0)) := Finset.sum_le_sum hpt
      _ = (∑ i ∈ I, (if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then P0 else 0))
            + ∑ i ∈ I, (if (i : ℕ) = 2 ∨ (i : ℕ) = 3 then P2 else 0) :=
          Finset.sum_add_distrib
      _ ≤ P0 + P2 := add_le_add hA hB
  have hui_inj : Function.Injective ui := by
    intro a b hab
    have hv : (ui a : ℕ) = (ui b : ℕ) := congrArg Fin.val hab
    rw [huiv a, huiv b] at hv
    show (⟨a.val, a.isLt⟩ : Fin n) = ⟨b.val, b.isLt⟩
    exact Fin.mk_eq_mk.mpr (by omega)
  have hYeq : ∀ k : Fin n, (w' (vk k) - w' (uk k)) ^ 2
      = (w' (uk k)) ^ 2 + (w' (vk k)) ^ 2 := by
    intro k
    rcases (not_and_or.mp (huv k)) with h | h
    · rw [hw'neg (uk k) h]
      ring
    · rw [hw'neg (vk k) h]
      ring
  have hYsum : ∑ k : Fin n, (w' (vk k) - w' (uk k)) ^ 2 = U + V := by
    rw [Finset.sum_congr rfl (fun k _ => hYeq k), Finset.sum_add_distrib, ← hU, ← hV]
  have hmonge4 : ∑ i ∈ I, (if (i : ℕ) < 4 then (0 : ℝ) else (∑ q, W i q * w' q) ^ 2)
      = ∑ i ∈ (I.filter (fun i : Fin (4 + n) => ¬ ((i : ℕ) < 4))),
          (∑ q, W i q * w' q) ^ 2 := by
    rw [← Finset.sum_subset
      (show (I.filter (fun i : Fin (4 + n) => ¬ ((i : ℕ) < 4))) ⊆ I from by
        intro x hx
        exact (Finset.mem_filter.mp hx).1)
      (by
        intro x hxI hxnot
        have hx4 : (x : ℕ) < 4 := by
          by_contra hc
          exact hxnot (Finset.mem_filter.mpr ⟨hxI, hc⟩)
        rw [if_pos hx4])]
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_neg (Finset.mem_filter.mp hx).2]
  have hmonge5 : ∑ i ∈ (I.filter (fun i : Fin (4 + n) => ¬ ((i : ℕ) < 4))),
        (∑ q, W i q * w' q) ^ 2
      = ∑ k ∈ (Finset.univ.filter (fun k : Fin n => ui k ∈ I)),
          (w' (vk k) - w' (uk k)) ^ 2 := by
    have hset : I.filter (fun i : Fin (4 + n) => ¬ ((i : ℕ) < 4))
        = (Finset.univ.filter (fun k : Fin n => ui k ∈ I)).image ui := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hiI, hi4⟩
        have he : ∀ (h : (i : ℕ) - 4 < n), ui ⟨(i : ℕ) - 4, h⟩ = i := by
          intro h
          show (⟨4 + ((i : ℕ) - 4), by omega⟩ : Fin (4 + n)) = (⟨i.val, i.isLt⟩ : Fin (4 + n))
          exact Fin.mk_eq_mk.mpr (by omega)
        exact ⟨⟨(i : ℕ) - 4, by omega⟩, by rw [he]; exact hiI, he _⟩
      · rintro ⟨k, hkI, hki⟩
        refine ⟨?_, ?_⟩
        · rw [← hki]
          exact hkI
        · rw [← hki, huiv k]
          omega
    rw [hset, Finset.sum_image (by intro x _ y _ hxy; exact hui_inj hxy)]
    apply Finset.sum_congr rfl
    intro k _
    rw [hSkv k]
  have hmonge6 : ∑ k ∈ (Finset.univ.filter (fun k : Fin n => ui k ∈ I)),
        (w' (vk k) - w' (uk k)) ^ 2
      ≤ ∑ k : Fin n, (w' (vk k) - w' (uk k)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (by intro x _ _; exact sq_nonneg _)
  have hcar : ∑ i ∈ I, (if (i : ℕ) < 4 then (0 : ℝ) else (∑ q, W i q * w' q) ^ 2)
      ≤ U + V := by
    rw [hmonge4, hmonge5]
    exact le_trans hmonge6 (le_of_eq hYsum)
  have hsplitS : ∑ i ∈ I, (∑ q, W i q * w' q) ^ 2
      = (∑ i ∈ I, (if (i : ℕ) < 4 then (∑ q, W i q * w' q) ^ 2 else 0))
        + ∑ i ∈ I, (if (i : ℕ) < 4 then (0 : ℝ) else (∑ q, W i q * w' q) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : (i : ℕ) < 4
    · rw [if_pos h, if_pos h]
      ring
    · rw [if_neg h, if_neg h]
      ring
  have hc2 : c ^ 2 = 1 / 2 := by
    show ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hPsum : P0 + P2 = α ^ 2 + t ^ 2 := by
    have hexp : P0 + P2 = c ^ 2 * ((α + t) ^ 2 + (α + -t) ^ 2) := by
      rw [hP0, hP2]
      ring
    have hsum2 : (α + t) ^ 2 + (α + -t) ^ 2 = 2 * (α ^ 2 + t ^ 2) := by ring
    rw [hexp, hsum2, hc2]
    ring
  have hcs : t ^ 2 ≤ S0 * U := by
    rw [ht, hS0, hU]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ R (fun k => w' (uk k))
  have hS0nn : (0 : ℝ) ≤ S0 := by rw [hS0]; exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hUnn : (0 : ℝ) ≤ U := by rw [hU]; exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hVnn : (0 : ℝ) ≤ V := by rw [hV]; exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hfin : (P0 + P2) + (U + V) ≤ (1 + S0) * (α ^ 2 + U + V) := by
    rw [hPsum]
    have e1 : (1 + S0) * (α ^ 2 + U + V)
        = (α ^ 2 + U + V) + (S0 * α ^ 2 + (S0 * U + S0 * V)) := by ring
    rw [e1]
    have h1 : (0 : ℝ) ≤ S0 * α ^ 2 := mul_nonneg hS0nn (sq_nonneg α)
    have h2 : (0 : ℝ) ≤ S0 * V := mul_nonneg hS0nn hVnn
    linarith [hcs, h1, h2]
  rw [hsplitS]
  exact le_trans (add_le_add hmod hcar) hfin



  /- @proof-region region.target-node.session.807f4861d156e568 end -/

end
end Statlib.Imported

