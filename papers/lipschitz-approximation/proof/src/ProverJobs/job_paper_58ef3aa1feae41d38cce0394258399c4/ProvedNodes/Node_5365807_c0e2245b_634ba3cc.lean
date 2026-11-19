import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_125160783_d5238529_03a91928
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2375902559_1979b8df_f2bb97a4
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2396825819_ee738d60_97b0e6a1
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_788868173_d3fce9fe_c0b1e79b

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
theorem statopia_math_node_5365807_c0e2245b : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f) (ℓ : Fin d → ℕ)
    (beta : Fin d → ℝ) (hbeta_nonneg : ∀ k, 0 ≤ beta k) (hbeta_le_two : ∀ k, beta k ≤ 2)
    (hbeta_sum : (∑ k, beta k) < s)
    (a : (k : Fin d) → Fin (levK ℓ k)),
    |dCoeff f ℓ a| ≤ (2 : ℝ) ^ d * ∏ k, (mesh ℓ k) ^ (beta k) := by
  /- @proof-region region.target-node.session.cdcb6f3c5b19f4c1 begin -/
  intro d hd s hs f hf ℓ beta hbeta_nonneg hbeta_le_two hbeta_sum a
  classical
  obtain ⟨hP1, hP2, hP3⟩ := hf
  obtain ⟨hvertex, hvertexK, hweight, hdCoeffEq, hmesh, hcenter, hcube⟩ :=
    statopia_math_node_2396825819_ee738d60 d hd f ℓ a
  have hpoint : ∀ (w : Fin d → ℕ), (∑ k, w k) ≤ holderOrder s →
      ∀ x ∈ unitCube d, |partialDeriv w f x| ≤ 1 := by
    intro w hw x hx
    have h1 : cubeSup d (partialDeriv w f) ≤ 1 := hP2 w hw
    have h2 : ENNReal.ofReal |partialDeriv w f x| ≤ 1 :=
      le_trans (le_iSup (fun y : ↥(unitCube d) =>
        ENNReal.ofReal |partialDeriv w f (y : Fin d → ℝ)|) ⟨x, hx⟩) h1
    exact ENNReal.ofReal_le_one.mp h2
  have hdir : dirList (0 : Fin d → ℕ) = [] := by
    have h : ∀ l : List (Fin d),
        List.flatten (l.map (fun k => List.replicate ((0 : Fin d → ℕ) k) k)) = [] := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih => simp [ih]
    exact h (List.finRange d)
  have hpd : partialDeriv (0 : Fin d → ℕ) f = f := by
    rw [partialDeriv, hdir]
    rfl
  have hf_abs : ∀ x ∈ unitCube d, |f x| ≤ 1 := by
    intro x hx
    have h1 := hpoint (0 : Fin d → ℕ) (by simp) x hx
    rwa [hpd] at h1
  have huniv : (Finset.univ : Finset DiffSign) = {DiffSign.neg, DiffSign.zero, DiffSign.pos} := by
    decide
  have hwabs : (∑ σ : DiffSign, |DiffSign.weight σ|) = 2 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    norm_num [DiffSign.weight]
  have hsum : (∑ ν : Fin d → DiffSign, ∏ k, |DiffSign.weight (ν k)|) = (2 : ℝ) ^ d := by
    have key := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset DiffSign))
      (fun (k : Fin d) (σ : DiffSign) => |DiffSign.weight σ|)
    rw [Fintype.piFinset_univ] at key
    rw [← key]
    simp [hwabs]
  have hsup1 : ∀ (g : (Fin d → ℝ) → ℝ), (∀ x ∈ unitCube d, |g x| ≤ 1) →
      |dCoeff g ℓ a| ≤ (2 : ℝ) ^ d := by
    intro g hg
    have htermg : ∀ ν : Fin d → DiffSign,
        |signWeight ν * g (cellVertex ℓ a ν)| ≤ ∏ k, |DiffSign.weight (ν k)| := by
      intro ν
      rw [abs_mul, hweight ν, Finset.abs_prod]
      have h0 : (0 : ℝ) ≤ ∏ k, |DiffSign.weight (ν k)| := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left (hg _ (hcube ν)) h0) (le_of_eq (mul_one _))
    rw [dCoeff]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact le_trans (Finset.sum_le_sum fun ν _ => htermg ν) (le_of_eq hsum)

  have hnorm_single : ∀ (k : Fin d) (c : ℝ),
      euclidNorm (fun j => if j = k then c else 0) = |c| := by
    intro k c
    have hsq : (∑ j : Fin d, ((fun j => if j = k then c else 0) j) ^ 2) = c ^ 2 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hk
        simp at hk
    rw [euclidNorm, hsq, Real.sqrt_sq_eq_abs]
  have hholder_step : ∀ (w : Fin d → ℕ), (∑ k, w k) = holderOrder s →
      ∀ (k : Fin d) (y z : Fin d → ℝ), y ∈ unitCube d → z ∈ unitCube d →
      (∀ j, j ≠ k → y j = z j) →
      |partialDeriv w f y - partialDeriv w f z| ≤ |y k - z k| ^ (holderExp s) := by
    intro w hw k y z hy hz hdiff
    have h1 := hP3 w hw y hy z hz
    have hdiffeq : (y - z) = fun j => if j = k then (y k - z k) else 0 := by
      funext j
      by_cases hj : j = k
      · simp [hj]
      · simp [hj, hdiff j hj]
    rw [hdiffeq, hnorm_single] at h1
    exact h1
  have hsecond : ∀ (w : Fin d → ℕ), (∑ k, w k) = holderOrder s →
      ∀ (k : Fin d) (x y z : Fin d → ℝ), x ∈ unitCube d → y ∈ unitCube d →
      z ∈ unitCube d → (∀ j, j ≠ k → y j = x j) → (∀ j, j ≠ k → z j = x j) →
      |partialDeriv w f x - (1 / 2) * partialDeriv w f y - (1 / 2) * partialDeriv w f z| ≤
        (1 / 2) * |x k - y k| ^ (holderExp s) + (1 / 2) * |x k - z k| ^ (holderExp s) := by
    intro w hw k x y z hx hy hz hxy hxz
    have h1 : |partialDeriv w f x - partialDeriv w f y| ≤ |x k - y k| ^ (holderExp s) := by
      refine hholder_step w hw k x y hx hy ?_
      intro j hj
      rw [hxy j hj]
    have h2 : |partialDeriv w f x - partialDeriv w f z| ≤ |x k - z k| ^ (holderExp s) := by
      refine hholder_step w hw k x z hx hz ?_
      intro j hj
      rw [hxz j hj]
    calc |partialDeriv w f x - (1 / 2) * partialDeriv w f y - (1 / 2) * partialDeriv w f z|
        = |(1 / 2) * (partialDeriv w f x - partialDeriv w f y)
            + (1 / 2) * (partialDeriv w f x - partialDeriv w f z)| := by
          congr 1
          ring
      _ ≤ |(1 / 2) * (partialDeriv w f x - partialDeriv w f y)|
            + |(1 / 2) * (partialDeriv w f x - partialDeriv w f z)| := abs_add_le _ _
      _ = (1 / 2) * |partialDeriv w f x - partialDeriv w f y|
            + (1 / 2) * |partialDeriv w f x - partialDeriv w f z| := by
          rw [abs_mul, abs_mul]
          norm_num
      _ ≤ (1 / 2) * |x k - y k| ^ (holderExp s) + (1 / 2) * |x k - z k| ^ (holderExp s) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left h1 (by norm_num)
          · exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hnode_neg : ∀ (k : Fin d) (ak : Fin (levK ℓ k)),
      nodeCoord ℓ k ak DiffSign.zero - nodeCoord ℓ k ak DiffSign.neg = mesh ℓ k / 2 := by
    intro k ak
    show (((ak : ℕ) : ℝ) + 1 / 2) * mesh ℓ k - ((ak : ℕ) : ℝ) * mesh ℓ k = mesh ℓ k / 2
    ring
  have hnode_pos : ∀ (k : Fin d) (ak : Fin (levK ℓ k)),
      nodeCoord ℓ k ak DiffSign.pos - nodeCoord ℓ k ak DiffSign.zero = mesh ℓ k / 2 := by
    intro k ak
    show (((ak : ℕ) : ℝ) + 1) * mesh ℓ k - (((ak : ℕ) : ℝ) + 1 / 2) * mesh ℓ k = mesh ℓ k / 2
    ring
  have hsecond_vertex : ∀ (w : Fin d → ℕ), (∑ k, w k) = holderOrder s →
      ∀ (ν : Fin d → DiffSign) (k : Fin d), ν k = DiffSign.zero →
      |partialDeriv w f (cellVertex ℓ a ν)
          - (1 / 2) * partialDeriv w f (cellVertex ℓ a (Function.update ν k DiffSign.neg))
          - (1 / 2) * partialDeriv w f (cellVertex ℓ a (Function.update ν k DiffSign.pos))|
        ≤ (mesh ℓ k / 2) ^ (holderExp s) := by
    intro w hw ν k hk
    have hne1 : ∀ j, j ≠ k →
        cellVertex ℓ a (Function.update ν k DiffSign.neg) j = cellVertex ℓ a ν j := by
      intro j hj
      simp [cellVertex, Function.update, hj]
    have hne2 : ∀ j, j ≠ k →
        cellVertex ℓ a (Function.update ν k DiffSign.pos) j = cellVertex ℓ a ν j := by
      intro j hj
      simp [cellVertex, Function.update, hj]
    have hmain := hsecond w hw k (cellVertex ℓ a ν)
      (cellVertex ℓ a (Function.update ν k DiffSign.neg))
      (cellVertex ℓ a (Function.update ν k DiffSign.pos))
      (hcube ν) (hcube _) (hcube _) hne1 hne2
    have hgap1 : |cellVertex ℓ a ν k - cellVertex ℓ a (Function.update ν k DiffSign.neg) k|
        = mesh ℓ k / 2 := by
      have e0 : cellVertex ℓ a ν k = nodeCoord ℓ k (a k) DiffSign.zero := by
        show nodeCoord ℓ k (a k) (ν k) = nodeCoord ℓ k (a k) DiffSign.zero
        rw [hk]
      have e1 : cellVertex ℓ a (Function.update ν k DiffSign.neg) k
          = nodeCoord ℓ k (a k) DiffSign.neg := by
        show nodeCoord ℓ k (a k) (Function.update ν k DiffSign.neg k)
          = nodeCoord ℓ k (a k) DiffSign.neg
        simp [Function.update]
      rw [e0, e1, hnode_neg k (a k)]
      exact abs_of_nonneg (by linarith [(hmesh k).1])
    have hgap2 : |cellVertex ℓ a ν k - cellVertex ℓ a (Function.update ν k DiffSign.pos) k|
        = mesh ℓ k / 2 := by
      have e0 : cellVertex ℓ a ν k = nodeCoord ℓ k (a k) DiffSign.zero := by
        show nodeCoord ℓ k (a k) (ν k) = nodeCoord ℓ k (a k) DiffSign.zero
        rw [hk]
      have e2 : cellVertex ℓ a (Function.update ν k DiffSign.pos) k
          = nodeCoord ℓ k (a k) DiffSign.pos := by
        show nodeCoord ℓ k (a k) (Function.update ν k DiffSign.pos k)
          = nodeCoord ℓ k (a k) DiffSign.pos
        simp [Function.update]
      have hneg : nodeCoord ℓ k (a k) DiffSign.zero - nodeCoord ℓ k (a k) DiffSign.pos
          = -(mesh ℓ k / 2) := by
        linarith [hnode_pos k (a k)]
      rw [e0, e2, hneg, abs_neg]
      exact abs_of_nonneg (by linarith [(hmesh k).1])
    rw [hgap1, hgap2] at hmain
    have hhalf : (1 / 2) * (mesh ℓ k / 2) ^ (holderExp s)
        + (1 / 2) * (mesh ℓ k / 2) ^ (holderExp s) = (mesh ℓ k / 2) ^ (holderExp s) := by
      ring
    linarith [hmain, hhalf]
  have hdecay : ∀ (h p q : ℝ), 0 < h → h ≤ 1 → 0 ≤ p → p ≤ q → (h / 2) ^ q ≤ 2 * h ^ p := by
    intro h p q hpos hle1 hp0 hpq
    have hq0 : 0 ≤ q := le_trans hp0 hpq
    have hhalf : (h / 2) ^ q = h ^ q * (1 / 2) ^ q := by
      rw [show h / 2 = h * (1 / 2) by ring,
        Real.mul_rpow (le_of_lt hpos) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h12 : (1 / 2 : ℝ) ^ q ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hq0
    have hq_nonneg : (0 : ℝ) ≤ h ^ q := Real.rpow_nonneg (le_of_lt hpos) q
    have h1 : (h / 2) ^ q ≤ h ^ q := by
      rw [hhalf]
      calc h ^ q * (1 / 2) ^ q ≤ h ^ q * 1 := mul_le_mul_of_nonneg_left h12 hq_nonneg
        _ = h ^ q := mul_one _
    have h2 : h ^ q ≤ h ^ p := Real.rpow_le_rpow_of_exponent_ge hpos hle1 hpq
    have hp_nonneg : (0 : ℝ) ≤ h ^ p := Real.rpow_nonneg (le_of_lt hpos) p
    linarith
  have hfrac_vertex : ∀ (k : Fin d), beta k ≤ holderExp s →
      ∀ (w : Fin d → ℕ), (∑ j, w j) = holderOrder s →
      ∀ (ν : Fin d → DiffSign), ν k = DiffSign.zero →
      |partialDeriv w f (cellVertex ℓ a ν)
          - (1 / 2) * partialDeriv w f (cellVertex ℓ a (Function.update ν k DiffSign.neg))
          - (1 / 2) * partialDeriv w f (cellVertex ℓ a (Function.update ν k DiffSign.pos))|
        ≤ 2 * (mesh ℓ k) ^ (beta k) := by
    intro k hkbeta w hw ν hk
    have h1 := hsecond_vertex w hw ν k hk
    have h2 : (mesh ℓ k / 2) ^ (holderExp s) ≤ 2 * (mesh ℓ k) ^ (beta k) :=
      hdecay (mesh ℓ k) (beta k) (holderExp s) (hmesh k).1 (hmesh k).2 (hbeta_nonneg k) hkbeta
    linarith
  have hprod_nonneg : (0 : ℝ) ≤ ∏ k, (mesh ℓ k) ^ (beta k) :=
    Finset.prod_nonneg (fun k _ => Real.rpow_nonneg (le_of_lt (hmesh k).1) (beta k))
  have hprod_le_one : ∏ k, (mesh ℓ k) ^ (beta k) ≤ 1 :=
    Finset.prod_le_one (fun k _ => Real.rpow_nonneg (le_of_lt (hmesh k).1) (beta k))
      (fun k _ => Real.rpow_le_one (le_of_lt (hmesh k).1) (hmesh k).2 (hbeta_nonneg k))


  have hbeta_lt_s : ∀ k : Fin d, beta k < s := by
    intro k
    have hk : beta k ≤ ∑ j : Fin d, beta j :=
      Finset.single_le_sum (f := beta) (fun j _ => hbeta_nonneg j) (Finset.mem_univ k)
    linarith [hbeta_sum]
  have hbeta_le_exp : holderOrder s = 0 → ∀ k : Fin d, beta k ≤ holderExp s := by
    intro h0 k
    have h2 : holderExp s = s := by
      rw [holderExp, h0]
      simp
    have h1 : beta k < s := hbeta_lt_s k
    linarith
  have hord_sum : ((holderOrder s : ℕ) : ℝ) + holderExp s = s := by
    rw [holderExp]
    ring
  have hord_n : ∀ n : ℕ, holderOrder s = n → (n : ℝ) + holderExp s = s := by
    intro n h0
    have h := hord_sum
    rw [h0] at h
    exact h
  have hbeta_le_frac : holderOrder s = 1 → ∀ k : Fin d, beta k ≤ 1 + holderExp s := by
    intro h0 k
    have h1 : holderExp s = s - 1 := by
      rw [holderExp, h0]
      push_cast
      ring
    linarith [hbeta_lt_s k]
  have hceil_one : (1 : ℤ) ≤ Int.ceil s := by
    by_contra hcon
    have h1 : Int.ceil s < (1 : ℤ) := not_le.mp hcon
    have h2 : s ≤ ((1 : ℤ) : ℝ) - 1 := (Int.ceil_lt_iff (z := (1 : ℤ)) (a := s)).mp h1
    norm_num at h2
    linarith
  have horder_castR : ((holderOrder s : ℕ) : ℝ) = ((Int.ceil s : ℤ) : ℝ) - 1 := by
    have h0 : (0 : ℤ) ≤ Int.ceil s - 1 := by linarith
    have h1 : ((holderOrder s : ℕ) : ℤ) = Int.ceil s - 1 := Int.toNat_of_nonneg h0
    have h2 := congrArg (fun z : ℤ => (z : ℝ)) h1
    push_cast at h2
    exact h2
  have hexp_pos : 0 < holderExp s := by
    rw [holderExp]
    have h1 : ((Int.ceil s : ℤ) : ℝ) < s + 1 := Int.ceil_lt_add_one s
    linarith
  have hexp_le_one : holderExp s ≤ 1 := by
    rw [holderExp]
    have h1 : s ≤ ((Int.ceil s : ℤ) : ℝ) :=
      ((Int.ceil_eq_iff (z := Int.ceil s) (a := s)).mp rfl).2
    linarith

  have hupdate_neg : ∀ (ν : Fin d → DiffSign) (k j : Fin d), j ≠ k →
      cellVertex ℓ a (Function.update ν k DiffSign.neg) j = cellVertex ℓ a ν j := by
    intro ν k j hj
    simp [cellVertex, Function.update, hj]
  have hupdate_pos : ∀ (ν : Fin d → DiffSign) (k j : Fin d), j ≠ k →
      cellVertex ℓ a (Function.update ν k DiffSign.pos) j = cellVertex ℓ a ν j := by
    intro ν k j hj
    simp [cellVertex, Function.update, hj]

  have hholder_gen : ∀ (g : (Fin d → ℝ) → ℝ) (gam : ℝ),
      (∀ x ∈ unitCube d, ∀ y ∈ unitCube d, |g x - g y| ≤ (euclidNorm (x - y)) ^ gam) →
      ∀ (k : Fin d) (y z : Fin d → ℝ), y ∈ unitCube d → z ∈ unitCube d →
      (∀ j, j ≠ k → y j = z j) → |g y - g z| ≤ |y k - z k| ^ gam := by
    intro g gam hH k y z hy hz hdiff
    have h1 := hH y hy z hz
    have hdiffeq : (y - z) = fun j => if j = k then (y k - z k) else 0 := by
      funext j
      by_cases hj : j = k
      · simp [hj]
      · simp [hj, hdiff j hj]
    rw [hdiffeq, hnorm_single] at h1
    exact h1
  have hsecond_gen : ∀ (g : (Fin d → ℝ) → ℝ) (gam : ℝ),
      (∀ x ∈ unitCube d, ∀ y ∈ unitCube d, |g x - g y| ≤ (euclidNorm (x - y)) ^ gam) →
      ∀ (k : Fin d) (x y z : Fin d → ℝ), x ∈ unitCube d → y ∈ unitCube d →
      z ∈ unitCube d → (∀ j, j ≠ k → y j = x j) → (∀ j, j ≠ k → z j = x j) →
      |g x - (1 / 2) * g y - (1 / 2) * g z| ≤
        (1 / 2) * |x k - y k| ^ gam + (1 / 2) * |x k - z k| ^ gam := by
    intro g gam hH k x y z hx hy hz hxy hxz
    have h1 : |g x - g y| ≤ |x k - y k| ^ gam := by
      refine hholder_gen g gam hH k x y hx hy ?_
      intro j hj
      rw [hxy j hj]
    have h2 : |g x - g z| ≤ |x k - z k| ^ gam := by
      refine hholder_gen g gam hH k x z hx hz ?_
      intro j hj
      rw [hxz j hj]
    calc |g x - (1 / 2) * g y - (1 / 2) * g z|
        = |(1 / 2) * (g x - g y) + (1 / 2) * (g x - g z)| := by
          congr 1
          ring
      _ ≤ |(1 / 2) * (g x - g y)| + |(1 / 2) * (g x - g z)| := abs_add_le _ _
      _ = (1 / 2) * |g x - g y| + (1 / 2) * |g x - g z| := by
          rw [abs_mul, abs_mul]
          norm_num
      _ ≤ (1 / 2) * |x k - y k| ^ gam + (1 / 2) * |x k - z k| ^ gam := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left h1 (by norm_num)
          · exact mul_le_mul_of_nonneg_left h2 (by norm_num)

  have hsecond_gen_vertex : ∀ (g : (Fin d → ℝ) → ℝ) (gam : ℝ),
      (∀ x ∈ unitCube d, ∀ y ∈ unitCube d, |g x - g y| ≤ (euclidNorm (x - y)) ^ gam) →
      ∀ (k : Fin d) (ν : Fin d → DiffSign), ν k = DiffSign.zero →
      |g (cellVertex ℓ a ν)
          - (1 / 2) * g (cellVertex ℓ a (Function.update ν k DiffSign.neg))
          - (1 / 2) * g (cellVertex ℓ a (Function.update ν k DiffSign.pos))|
        ≤ (mesh ℓ k / 2) ^ gam := by
    intro g gam hH k ν hk
    have hne1 : ∀ j, j ≠ k →
        cellVertex ℓ a (Function.update ν k DiffSign.neg) j = cellVertex ℓ a ν j :=
      fun j hj => hupdate_neg ν k j hj
    have hne2 : ∀ j, j ≠ k →
        cellVertex ℓ a (Function.update ν k DiffSign.pos) j = cellVertex ℓ a ν j :=
      fun j hj => hupdate_pos ν k j hj
    have hmain := hsecond_gen g gam hH k (cellVertex ℓ a ν)
      (cellVertex ℓ a (Function.update ν k DiffSign.neg))
      (cellVertex ℓ a (Function.update ν k DiffSign.pos))
      (hcube ν) (hcube _) (hcube _) hne1 hne2
    have hgap1 : |cellVertex ℓ a ν k - cellVertex ℓ a (Function.update ν k DiffSign.neg) k|
        = mesh ℓ k / 2 := by
      have e0 : cellVertex ℓ a ν k = nodeCoord ℓ k (a k) DiffSign.zero := by
        show nodeCoord ℓ k (a k) (ν k) = nodeCoord ℓ k (a k) DiffSign.zero
        rw [hk]
      have e1 : cellVertex ℓ a (Function.update ν k DiffSign.neg) k
          = nodeCoord ℓ k (a k) DiffSign.neg := by
        show nodeCoord ℓ k (a k) (Function.update ν k DiffSign.neg k)
          = nodeCoord ℓ k (a k) DiffSign.neg
        simp [Function.update]
      rw [e0, e1, hnode_neg k (a k)]
      exact abs_of_nonneg (by linarith [(hmesh k).1])
    have hgap2 : |cellVertex ℓ a ν k - cellVertex ℓ a (Function.update ν k DiffSign.pos) k|
        = mesh ℓ k / 2 := by
      have e0 : cellVertex ℓ a ν k = nodeCoord ℓ k (a k) DiffSign.zero := by
        show nodeCoord ℓ k (a k) (ν k) = nodeCoord ℓ k (a k) DiffSign.zero
        rw [hk]
      have e2 : cellVertex ℓ a (Function.update ν k DiffSign.pos) k
          = nodeCoord ℓ k (a k) DiffSign.pos := by
        show nodeCoord ℓ k (a k) (Function.update ν k DiffSign.pos k)
          = nodeCoord ℓ k (a k) DiffSign.pos
        simp [Function.update]
      have hneg : nodeCoord ℓ k (a k) DiffSign.zero - nodeCoord ℓ k (a k) DiffSign.pos
          = -(mesh ℓ k / 2) := by
        linarith [hnode_pos k (a k)]
      rw [e0, e2, hneg, abs_neg]
      exact abs_of_nonneg (by linarith [(hmesh k).1])
    rw [hgap1, hgap2] at hmain
    have hhalf : (1 / 2) * (mesh ℓ k / 2) ^ gam + (1 / 2) * (mesh ℓ k / 2) ^ gam
        = (mesh ℓ k / 2) ^ gam := by
      ring
    linarith [hmain, hhalf]

  have hcv_zero : ∀ (ν : Fin d → DiffSign) (k : Fin d), ν k = DiffSign.zero →
      cellVertex ℓ a ν k = nodeCoord ℓ k (a k) DiffSign.zero := by
    intro ν k hk
    show nodeCoord ℓ k (a k) (ν k) = nodeCoord ℓ k (a k) DiffSign.zero
    rw [hk]
  have hcv_neg : ∀ (ν : Fin d → DiffSign) (k : Fin d),
      cellVertex ℓ a (Function.update ν k DiffSign.neg) k = nodeCoord ℓ k (a k) DiffSign.neg := by
    intro ν k
    show nodeCoord ℓ k (a k) (Function.update ν k DiffSign.neg k) = nodeCoord ℓ k (a k) DiffSign.neg
    simp [Function.update]
  have hcv_pos : ∀ (ν : Fin d → DiffSign) (k : Fin d),
      cellVertex ℓ a (Function.update ν k DiffSign.pos) k = nodeCoord ℓ k (a k) DiffSign.pos := by
    intro ν k
    show nodeCoord ℓ k (a k) (Function.update ν k DiffSign.pos k) = nodeCoord ℓ k (a k) DiffSign.pos
    simp [Function.update]
  have hpath : ∀ (g : (Fin d → ℝ) → ℝ) (ν : Fin d → DiffSign) (k : Fin d),
      ν k = DiffSign.zero →
      (g (fun j => cellVertex ℓ a ν j + (0 : ℝ) * (if j = k then (1 : ℝ) else 0))
          = g (cellVertex ℓ a ν))
      ∧ (g (fun j => cellVertex ℓ a ν j + (-(mesh ℓ k / 2)) * (if j = k then (1 : ℝ) else 0))
          = g (cellVertex ℓ a (Function.update ν k DiffSign.neg)))
      ∧ (g (fun j => cellVertex ℓ a ν j + (mesh ℓ k / 2) * (if j = k then (1 : ℝ) else 0))
          = g (cellVertex ℓ a (Function.update ν k DiffSign.pos))) := by
    intro g ν k hk
    refine ⟨?_, ?_, ?_⟩
    · congr 1
      funext j
      simp
    · congr 1
      funext j
      by_cases hj : j = k
      · rw [hj, if_pos rfl, mul_one]
        rw [hcv_zero ν k hk, hcv_neg ν k]
        linarith [hnode_neg k (a k)]
      · rw [if_neg hj, mul_zero, add_zero]
        exact (hupdate_neg ν k j hj).symm
    · congr 1
      funext j
      by_cases hj : j = k
      · rw [hj, if_pos rfl, mul_one]
        rw [hcv_zero ν k hk, hcv_pos ν k]
        linarith [hnode_pos k (a k)]
      · rw [if_neg hj, mul_zero, add_zero]
        exact (hupdate_pos ν k j hj).symm
  have hsecond_child_vertex : ∀ (g : (Fin d → ℝ) → ℝ) (ν : Fin d → DiffSign) (k : Fin d)
      (K : ℝ), 0 ≤ K → ν k = DiffSign.zero →
      ∀ (φ : ℝ → ℝ),
        φ 0 = g (cellVertex ℓ a ν) →
        φ (-(mesh ℓ k / 2)) = g (cellVertex ℓ a (Function.update ν k DiffSign.neg)) →
        φ (mesh ℓ k / 2) = g (cellVertex ℓ a (Function.update ν k DiffSign.pos)) →
        ContinuousOn φ (Set.Icc (-(mesh ℓ k / 2)) (mesh ℓ k / 2)) →
        (∀ t ∈ Set.Ioo (-(mesh ℓ k / 2)) (mesh ℓ k / 2), DifferentiableAt ℝ φ t) →
        (∀ t ∈ Set.Ioo (-(mesh ℓ k / 2)) (mesh ℓ k / 2), DifferentiableAt ℝ (deriv φ) t) →
        (∀ t ∈ Set.Ioo (-(mesh ℓ k / 2)) (mesh ℓ k / 2), |deriv (deriv φ) t| ≤ K) →
        |g (cellVertex ℓ a ν)
            - (1 / 2) * g (cellVertex ℓ a (Function.update ν k DiffSign.neg))
            - (1 / 2) * g (cellVertex ℓ a (Function.update ν k DiffSign.pos))|
          ≤ K * (mesh ℓ k / 2) ^ 2 / 2 := by
    intro g ν k K hK hk φ hφ0 hφneg hφpos hcont hdiff1 hdiff2 hbound
    have hchild := statopia_math_node_788868173_d3fce9fe φ (mesh ℓ k / 2) K
      (by linarith [(hmesh k).1]) hK hcont hdiff1 hdiff2 hbound
    obtain ⟨-, h2⟩ := hchild
    rw [hφ0, hφneg, hφpos] at h2
    exact h2

  have hthree : ∀ (g : (Fin d → ℝ) → ℝ) (ν : Fin d → DiffSign) (k : Fin d),
      ν k = DiffSign.zero →
      (∑ σ : DiffSign, DiffSign.weight σ * g (cellVertex ℓ a (Function.update ν k σ)))
        = g (cellVertex ℓ a ν)
          - (1 / 2) * g (cellVertex ℓ a (Function.update ν k DiffSign.neg))
          - (1 / 2) * g (cellVertex ℓ a (Function.update ν k DiffSign.pos)) := by
    intro g ν k hk
    have hupd0 : Function.update ν k DiffSign.zero = ν := by
      funext j
      by_cases hj : j = k
      · simp [Function.update, hj, hk]
      · simp [Function.update, hj]
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hupd0]
    show -(1 / 2 : ℝ) * g (cellVertex ℓ a (Function.update ν k DiffSign.neg))
        + (1 * g (cellVertex ℓ a ν)
          + -(1 / 2) * g (cellVertex ℓ a (Function.update ν k DiffSign.pos)))
      = g (cellVertex ℓ a ν) - (1 / 2) * g (cellVertex ℓ a (Function.update ν k DiffSign.neg))
        - (1 / 2) * g (cellVertex ℓ a (Function.update ν k DiffSign.pos))
    ring


  have hweight_split : ∀ (ν : Fin d → DiffSign) (k : Fin d),
      signWeight ν = DiffSign.weight (ν k) * ∏ j ∈ Finset.univ.erase k, DiffSign.weight (ν j) := by
    intro ν k
    rw [hweight ν]
    exact (Finset.mul_prod_erase Finset.univ (fun j => DiffSign.weight (ν j))
      (Finset.mem_univ k)).symm
  have hweight_upd : ∀ (ν : Fin d → DiffSign) (k : Fin d) (σ : DiffSign),
      signWeight (Function.update ν k σ)
        = DiffSign.weight σ * ∏ j ∈ Finset.univ.erase k, DiffSign.weight (ν j) := by
    intro ν k σ
    rw [hweight_split (Function.update ν k σ) k]
    have h1 : (∏ j ∈ Finset.univ.erase k, DiffSign.weight ((Function.update ν k σ) j))
        = ∏ j ∈ Finset.univ.erase k, DiffSign.weight (ν j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjne : j ≠ k := Finset.ne_of_mem_erase hj
      simp [Function.update, hjne]
    rw [h1]
    simp [Function.update]



  have hslice_factored : ∀ (phi : DiffSign → ℝ) (ν : Fin d → DiffSign) (k : Fin d),
      (∑ σ : DiffSign, signWeight (Function.update ν k σ) * phi σ)
        = (∑ σ : DiffSign, DiffSign.weight σ * phi σ)
          * ∏ j ∈ Finset.univ.erase k, DiffSign.weight (ν j) := by
    intro phi ν k
    have hC : ∀ σ : DiffSign, signWeight (Function.update ν k σ) * phi σ
        = (DiffSign.weight σ * phi σ) * ∏ j ∈ Finset.univ.erase k, DiffSign.weight (ν j) := by
      intro σ
      rw [hweight_upd ν k σ]
      ring
    calc (∑ σ : DiffSign, signWeight (Function.update ν k σ) * phi σ)
        = ∑ σ : DiffSign,
            (DiffSign.weight σ * phi σ) * ∏ j ∈ Finset.univ.erase k, DiffSign.weight (ν j) :=
          Finset.sum_congr rfl fun σ _ => hC σ
      _ = (∑ σ : DiffSign, DiffSign.weight σ * phi σ)
            * ∏ j ∈ Finset.univ.erase k, DiffSign.weight (ν j) :=
          (Finset.sum_mul (s := Finset.univ)
            (f := fun σ : DiffSign => DiffSign.weight σ * phi σ)
            (∏ j ∈ Finset.univ.erase k, DiffSign.weight (ν j))).symm

  have hpeel_gen : ∀ (S : DiffSign → ℝ) (C : ℝ) (k : Fin d) (ν : Fin d → DiffSign),
      |∑ σ : DiffSign, DiffSign.weight σ * S σ| ≤ C →
      |∑ σ : DiffSign, signWeight (Function.update ν k σ) * S σ|
        ≤ C * ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν j)| := by
    intro S C k ν hS
    have h1 := hslice_factored S ν k
    have h3 : |∑ σ : DiffSign, signWeight (Function.update ν k σ) * S σ|
        = |∑ σ : DiffSign, DiffSign.weight σ * S σ|
          * ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν j)| := by
      rw [h1, abs_mul, Finset.abs_prod]
    rw [h3]
    exact mul_le_mul_of_nonneg_right hS (Finset.prod_nonneg fun j _ => abs_nonneg _)


  have hupd_rep : ∀ (ν ν' : Fin d → DiffSign) (k : Fin d),
      Function.update ν k DiffSign.zero = ν' → ν = Function.update ν' k (ν k) := by
    intro ν ν' k h
    funext j
    by_cases hj : j = k
    · subst hj
      simp [Function.update]
    · have h1 : ν j = ν' j := by
        have hh := congrFun h j
        simpa [Function.update, hj] using hh
      show ν j = Function.update ν' k (ν k) j
      simpa [Function.update, hj] using h1
  have hfiber_eq : ∀ (k : Fin d) (ν' : Fin d → DiffSign), ν' k = DiffSign.zero →
      ∀ (G : (Fin d → DiffSign) → ℝ),
      (∑ ν ∈ Finset.univ.filter
          (fun ν : Fin d → DiffSign => Function.update ν k DiffSign.zero = ν'), G ν)
        = ∑ σ : DiffSign, G (Function.update ν' k σ) := by
    intro k ν' hν' G
    have hsplit := Finset.sum_fiberwise
      (Finset.univ.filter (fun ν : Fin d → DiffSign => Function.update ν k DiffSign.zero = ν'))
      (fun ν : Fin d → DiffSign => ν k) G
    rw [← hsplit]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsub : (Finset.univ.filter
        (fun ν : Fin d → DiffSign => Function.update ν k DiffSign.zero = ν')).filter
          (fun ν : Fin d → DiffSign => ν k = σ) = {Function.update ν' k σ} := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rw [hupd_rep ν ν' k h1, h2]
      · intro h
        subst h
        exact ⟨by
          funext j
          by_cases hj : j = k
          · subst hj
            simp [Function.update, hν']
          · simp [Function.update, hj],
          by simp [Function.update]⟩
    rw [hsub, Finset.sum_singleton]
  have hpeel_fiber : ∀ (k : Fin d) (G : (Fin d → DiffSign) → ℝ),
      (∑ ν : Fin d → DiffSign, signWeight ν * G ν)
        = ∑ ν' ∈ Finset.univ.filter (fun ν' : Fin d → DiffSign => ν' k = DiffSign.zero),
            ∑ σ : DiffSign, signWeight (Function.update ν' k σ) * G (Function.update ν' k σ) := by
    intro k G
    refine Eq.trans ?_ (Finset.sum_congr rfl fun ν' hν' =>
      hfiber_eq k ν' (Finset.mem_filter.mp hν').2 (fun ν => signWeight ν * G ν))
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.filter (fun ν' : Fin d → DiffSign => ν' k = DiffSign.zero))
      (g := fun ν : Fin d → DiffSign => Function.update ν k DiffSign.zero)
      (fun ν _ => by simp [Function.update]) (fun ν => signWeight ν * G ν)).symm

  have habs_upd : ∀ (ν' : Fin d → DiffSign) (k : Fin d) (σ : DiffSign),
      (∏ j, |DiffSign.weight ((Function.update ν' k σ) j)|)
        = |DiffSign.weight σ| * ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν' j)| := by
    intro ν' k σ
    have h1 : (∏ j, |DiffSign.weight ((Function.update ν' k σ) j)|)
        = |signWeight (Function.update ν' k σ)| := by
      rw [hweight (Function.update ν' k σ), Finset.abs_prod]
    rw [h1, hweight_upd ν' k σ, abs_mul, Finset.abs_prod]
  have hcount2 : ∀ (k : Fin d),
      2 * (∑ ν' ∈ Finset.univ.filter (fun ν' : Fin d → DiffSign => ν' k = DiffSign.zero),
          ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν' j)|) = (2 : ℝ) ^ d := by
    intro k
    have hterm : ∀ (ν' : Fin d → DiffSign), ν' k = DiffSign.zero →
        (∑ ν ∈ Finset.univ.filter
            (fun ν : Fin d → DiffSign => Function.update ν k DiffSign.zero = ν'),
            ∏ j, |DiffSign.weight (ν j)|)
          = 2 * ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν' j)| := by
      intro ν' hν'
      rw [hfiber_eq k ν' hν' (fun ν => ∏ j, |DiffSign.weight (ν j)|)]
      show (∑ σ : DiffSign, ∏ j, |DiffSign.weight ((Function.update ν' k σ) j)|)
          = 2 * ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν' j)|
      rw [Finset.sum_congr rfl (fun σ (_ : σ ∈ Finset.univ) => habs_upd ν' k σ)]
      rw [← Finset.sum_mul, hwabs]
    calc 2 * (∑ ν' ∈ Finset.univ.filter (fun ν' : Fin d → DiffSign => ν' k = DiffSign.zero),
            ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν' j)|)
        = ∑ ν' ∈ Finset.univ.filter (fun ν' : Fin d → DiffSign => ν' k = DiffSign.zero),
            2 * ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν' j)| := by
          rw [Finset.mul_sum]
      _ = ∑ ν' ∈ Finset.univ.filter (fun ν' : Fin d → DiffSign => ν' k = DiffSign.zero),
            ∑ ν ∈ Finset.univ.filter
              (fun ν : Fin d → DiffSign => Function.update ν k DiffSign.zero = ν'),
              ∏ j, |DiffSign.weight (ν j)| :=
          Finset.sum_congr rfl fun ν' hν' => (hterm ν' (Finset.mem_filter.mp hν').2).symm
      _ = ∑ ν : Fin d → DiffSign, ∏ j, |DiffSign.weight (ν j)| :=
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
            (t := Finset.univ.filter (fun ν' : Fin d → DiffSign => ν' k = DiffSign.zero))
            (g := fun ν : Fin d → DiffSign => Function.update ν k DiffSign.zero)
            (fun ν _ => by
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by
                show (Function.update ν k DiffSign.zero) k = DiffSign.zero
                exact if_pos rfl⟩)
            (fun ν => ∏ j, |DiffSign.weight (ν j)|)
      _ = (2 : ℝ) ^ d := hsum
  have hpeel_sum_G : ∀ (k : Fin d) (G : (Fin d → DiffSign) → ℝ) (C : ℝ),
      (∀ (ν : Fin d → DiffSign), ν k = DiffSign.zero →
        |∑ σ : DiffSign, signWeight (Function.update ν k σ) * G (Function.update ν k σ)|
          ≤ 2 * C * ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν j)|) →
      |∑ ν : Fin d → DiffSign, signWeight ν * G ν| ≤ C * (2 : ℝ) ^ d := by
    intro k G C hbound
    rw [hpeel_fiber k G]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun ν' hν' =>
      hbound ν' (Finset.mem_filter.mp hν').2) ?_
    have e1 : (∑ ν' ∈ Finset.univ.filter (fun ν' : Fin d → DiffSign => ν' k = DiffSign.zero),
          2 * C * ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν' j)|)
        = (2 * C) * (∑ ν' ∈ Finset.univ.filter (fun ν' : Fin d → DiffSign => ν' k = DiffSign.zero),
            ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν' j)|) :=
      (Finset.mul_sum
        (s := Finset.univ.filter (fun ν' : Fin d → DiffSign => ν' k = DiffSign.zero))
        (f := fun ν' : Fin d → DiffSign => ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν' j)|)
        (2 * C)).symm
    rw [e1]
    have e2 : (2 * C) * (∑ ν' ∈ Finset.univ.filter (fun ν' : Fin d → DiffSign => ν' k = DiffSign.zero),
          ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν' j)|)
        = C * (2 * (∑ ν' ∈ Finset.univ.filter (fun ν' : Fin d → DiffSign => ν' k = DiffSign.zero),
          ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν' j)|)) := by ring
    rw [e2, hcount2 k]

  have hex_min : ∃ k : Fin d, ∀ j : Fin d, mesh ℓ k ≤ mesh ℓ j := by
    obtain ⟨k, -, hkmin⟩ := Finset.exists_min_image (s := (Finset.univ : Finset (Fin d)))
      (f := fun k => mesh ℓ k) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    exact ⟨k, fun j => hkmin j (Finset.mem_univ j)⟩
  have hpeel_f_alpha : holderOrder s = 0 → ∀ (k : Fin d) (ν : Fin d → DiffSign),
      ν k = DiffSign.zero →
      |∑ σ : DiffSign, signWeight (Function.update ν k σ)
          * f (cellVertex ℓ a (Function.update ν k σ))|
        ≤ (mesh ℓ k / 2) ^ (holderExp s)
          * ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν j)| := by
    intro h0 k ν hk
    have hH : ∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
        |f x - f y| ≤ (euclidNorm (x - y)) ^ (holderExp s) := by
      intro x hx y hy
      have h := hP3 0 (by simp [h0]) x hx y hy
      rwa [hpd] at h
    have h1 : |∑ σ : DiffSign, DiffSign.weight σ * f (cellVertex ℓ a (Function.update ν k σ))|
        ≤ (mesh ℓ k / 2) ^ (holderExp s) := by
      have h2 := hsecond_gen_vertex f (holderExp s) hH k ν hk
      have h3 := hthree f ν k hk
      rw [h3]
      exact h2
    exact hpeel_gen (fun σ : DiffSign => f (cellVertex ℓ a (Function.update ν k σ)))
      ((mesh ℓ k / 2) ^ (holderExp s)) k ν h1
  have hpeel_one_alpha : holderOrder s = 0 → ∀ (k : Fin d),
      |dCoeff f ℓ a| ≤ ((mesh ℓ k / 2) ^ (holderExp s) / 2) * (2 : ℝ) ^ d := by
    intro h0 k
    have h := hpeel_sum_G k (fun ν => f (cellVertex ℓ a ν))
      ((mesh ℓ k / 2) ^ (holderExp s) / 2)
      (fun ν hk => by
        rw [show 2 * ((mesh ℓ k / 2) ^ (holderExp s) / 2)
          = (mesh ℓ k / 2) ^ (holderExp s) by ring]
        exact hpeel_f_alpha h0 k ν hk)
    simpa [dCoeff] using h

  have hdir_one : ∀ (k : Fin d), dirList (fun j : Fin d => if j = k then 1 else 0) = [k] := by
    intro k
    have key : ∀ (l : List (Fin d)),
        List.flatten (l.map (fun j => List.replicate ((fun j : Fin d => if j = k then 1 else 0) j) j))
          = l.filter (fun j => j = k) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
          by_cases ha : a = k
          · simp [ha, ih]
          · simp [ha, ih]
    rw [dirList, key]
    have hnodup : (List.finRange d).Nodup := List.nodup_finRange d
    have hmem : k ∈ List.finRange d := by simp
    suffices h : ∀ (l : List (Fin d)), l.Nodup → k ∈ l →
        l.filter (fun j : Fin d => j = k) = [k] from h _ hnodup hmem
    intro l
    induction l with
    | nil => intro _ hk; exact absurd hk (by simp)
    | cons a t ih =>
        intro hnd hk
        obtain ⟨hat, ht⟩ := List.nodup_cons.mp hnd
        by_cases hakt : a = k
        · have hnil : t.filter (fun j : Fin d => j = k) = [] := by
            refine List.filter_eq_nil_iff.mpr ?_
            intro b hb hbk
            have hbk' : b = k := by simpa using hbk
            exact hat (by rw [hakt, ← hbk']; exact hb)
          simp [hakt, hnil]
        · rcases List.mem_cons.mp hk with hk' | hk'
          · exact absurd hk'.symm hakt
          · simp [hakt, ih ht hk']
  have hpd_one : ∀ (k : Fin d),
      partialDeriv (fun j : Fin d => if j = k then 1 else 0) f = coordDerivWithin k f := by
    intro k
    rw [partialDeriv, hdir_one k]
    rfl
  have hsum_one : ∀ (k : Fin d), (∑ j : Fin d, (if j = k then (1 : ℕ) else 0)) = 1 := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hk
      simp at hk
  have hpath_mem : ∀ (ν : Fin d → DiffSign) (k : Fin d), ν k = DiffSign.zero →
      ∀ s : ℝ, |s| < mesh ℓ k / 2 →
        (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0)) ∈ unitCube d := by
    intro ν k hk s hs j
    have hc1 : mesh ℓ k / 2 ≤ cellVertex ℓ a ν k := by
      rw [hcv_zero ν k hk]
      exact (hcenter k (a k)).1
    have hc2 : cellVertex ℓ a ν k ≤ 1 - mesh ℓ k / 2 := by
      rw [hcv_zero ν k hk]
      exact (hcenter k (a k)).2
    have hs2 := abs_lt.mp hs
    by_cases hj : j = k
    · have hsub : (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0)) j
          = cellVertex ℓ a ν k + s := by
        simp [hj]
      rw [hsub]
      constructor <;> linarith [hc1, hc2, hs2.1, hs2.2]
    · have hsub : (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0)) j
          = cellVertex ℓ a ν j := by
        simp [hj]
      rw [hsub]
      exact hcube ν j
  have hpath_deriv_within : ∀ (g : (Fin d → ℝ) → ℝ) (ν : Fin d → DiffSign) (k : Fin d),
      ν k = DiffSign.zero → ∀ (t : ℝ), |t| < mesh ℓ k / 2 →
      DifferentiableWithinAt ℝ g (unitCube d)
        (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0)) →
      HasDerivAt (fun s => g (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0)))
        (fderivWithin ℝ g (unitCube d)
          (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
          (fun j => if j = k then (1 : ℝ) else 0)) t := by
    intro g ν k hk t ht hd
    have hline : HasDerivAt
        (fun s : ℝ => fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0))
        (fun j => if j = k then (1 : ℝ) else 0) t := by
      rw [hasDerivAt_pi]
      intro j
      have hfun : (fun s : ℝ => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0))
          = fun s : ℝ => s * (if j = k then (1 : ℝ) else 0) + cellVertex ℓ a ν j := by
        funext s
        ring
      rw [hfun]
      have h1 : HasDerivAt (fun s : ℝ => s * (if j = k then (1 : ℝ) else 0))
          (1 * (if j = k then (1 : ℝ) else 0)) t :=
        (hasDerivAt_id t).mul_const (if j = k then (1 : ℝ) else 0)
      have h2 : HasDerivAt
          (fun s : ℝ => s * (if j = k then (1 : ℝ) else 0) + cellVertex ℓ a ν j)
          (1 * (if j = k then (1 : ℝ) else 0) + 0) t :=
        h1.add (hasDerivAt_const t (cellVertex ℓ a ν j))
      simpa using h2
    have hev : ∀ᶠ s in nhds t,
        (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0)) ∈ unitCube d := by
      refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds (abs_lt.mp ht)) ?_
      intro s hs
      exact hpath_mem ν k hk s (abs_lt.mpr hs)
    have h3 := HasFDerivWithinAt.comp_hasDerivAt t hd.hasFDerivWithinAt hline hev
    simpa [Function.comp] using h3
  have hpath_mem_le : ∀ (ν : Fin d → DiffSign) (k : Fin d), ν k = DiffSign.zero →
      ∀ s : ℝ, |s| ≤ mesh ℓ k / 2 →
        (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0)) ∈ unitCube d := by
    intro ν k hk s hs j
    have hc1 : mesh ℓ k / 2 ≤ cellVertex ℓ a ν k := by
      rw [hcv_zero ν k hk]
      exact (hcenter k (a k)).1
    have hc2 : cellVertex ℓ a ν k ≤ 1 - mesh ℓ k / 2 := by
      rw [hcv_zero ν k hk]
      exact (hcenter k (a k)).2
    have hs2 := abs_le.mp hs
    by_cases hj : j = k
    · have hsub : (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0)) j
          = cellVertex ℓ a ν k + s := by
        simp [hj]
      rw [hsub]
      exact ⟨by linarith [hc1, hs2.1], by linarith [hc2, hs2.2]⟩
    · have hsub : (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0)) j
          = cellVertex ℓ a ν j := by
        simp [hj]
      rw [hsub]
      exact hcube ν j
  have hpath_deriv_one : ∀ (k : Fin d) (ν : Fin d → DiffSign), ν k = DiffSign.zero →
      holderOrder s = 1 → ∀ (t : ℝ), |t| < mesh ℓ k / 2 →
      deriv (fun s => f (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0))) t
        = partialDeriv (fun j : Fin d => if j = k then 1 else 0) f
            (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0)) := by
    intro k ν hk h1 t ht
    have hpos : (0 : ℕ) < holderOrder s := by
      rw [h1]
      norm_num
    have hf_diff : DifferentiableOn ℝ f (unitCube d) := by
      have h := hP1 (0 : Fin d → ℕ) (by simpa using hpos)
      rwa [hpd] at h
    have hderiv := hpath_deriv_within f ν k hk t ht (hf_diff _ (hpath_mem ν k hk t ht))
    have hsingle : Pi.single k (1 : ℝ) = fun j : Fin d => if j = k then (1 : ℝ) else 0 := by
      funext j
      simp [Pi.single, Function.update]
    have h2 : fderivWithin ℝ f (unitCube d)
        (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
        (fun j => if j = k then (1 : ℝ) else 0)
        = partialDeriv (fun j : Fin d => if j = k then 1 else 0) f
            (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0)) := by
      rw [← hsingle]
      show coordDerivWithin k f
        (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
        = partialDeriv (fun j : Fin d => if j = k then 1 else 0) f
            (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
      rw [← hpd_one k]
    rw [← h2]
    exact hderiv.deriv
  have hcont_path : holderOrder s = 1 → ∀ (k : Fin d) (ν : Fin d → DiffSign),
      ν k = DiffSign.zero →
      ContinuousOn (fun t => f (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0)))
        (Set.Icc (-(mesh ℓ k / 2)) (mesh ℓ k / 2)) := by
    intro h1 k ν hk
    have hf_diff : DifferentiableOn ℝ f (unitCube d) := by
      have hpos : (0 : ℕ) < holderOrder s := by
        rw [h1]
        norm_num
      have h := hP1 (0 : Fin d → ℕ) (by simpa using hpos)
      rwa [hpd] at h
    have hγc : Continuous (fun t : ℝ => fun j : Fin d =>
        cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0)) := by
      have hv : (fun t : ℝ => fun j : Fin d =>
            cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
          = fun t : ℝ => cellVertex ℓ a ν + t • (fun j : Fin d => if j = k then (1 : ℝ) else 0) := by
        funext t j
        simp
      rw [hv]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hmaps : Set.MapsTo
        (fun t : ℝ => fun j : Fin d => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
        (Set.Icc (-(mesh ℓ k / 2)) (mesh ℓ k / 2)) (unitCube d) := by
      intro t ht
      exact hpath_mem_le ν k hk t (abs_le.mpr ⟨ht.1, ht.2⟩)
    exact hf_diff.continuousOn.comp hγc.continuousOn hmaps
  have hderiv_one_path : holderOrder s = 1 → ∀ (k : Fin d) (ν : Fin d → DiffSign),
      ν k = DiffSign.zero → ∀ t ∈ Set.Ioo (-(mesh ℓ k / 2)) (mesh ℓ k / 2),
      DifferentiableAt ℝ
        (fun s => f (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0))) t
      ∧ |deriv (fun s => f (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0))) t|
        ≤ 1 := by
    intro h1 k ν hk t ht
    have ht' : |t| < mesh ℓ k / 2 := abs_lt.mpr ⟨ht.1, ht.2⟩
    have hpos : (0 : ℕ) < holderOrder s := by
      rw [h1]
      norm_num
    have hf_diff : DifferentiableOn ℝ f (unitCube d) := by
      have h := hP1 (0 : Fin d → ℕ) (by simpa using hpos)
      rwa [hpd] at h
    have hd := hpath_deriv_within f ν k hk t ht' (hf_diff _ (hpath_mem ν k hk t ht'))
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hpath_deriv_one k ν hk h1 t ht']
    exact hpoint (fun j : Fin d => if j = k then 1 else 0) (by simp [hsum_one k, h1]) _
      (hpath_mem ν k hk t ht')
  have hholder_one_path : holderOrder s = 1 → ∀ (k : Fin d) (ν : Fin d → DiffSign),
      ν k = DiffSign.zero → ∀ u ∈ Set.Ioo (-(mesh ℓ k / 2)) (mesh ℓ k / 2),
      ∀ t ∈ Set.Ioo (-(mesh ℓ k / 2)) (mesh ℓ k / 2),
      |deriv (fun s => f (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0))) u
        - deriv (fun s => f (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0))) t|
      ≤ 1 * |u - t| ^ holderExp s := by
    intro h1 k ν hk u hu t ht
    have hu' : |u| < mesh ℓ k / 2 := abs_lt.mpr ⟨hu.1, hu.2⟩
    have ht' : |t| < mesh ℓ k / 2 := abs_lt.mpr ⟨ht.1, ht.2⟩
    rw [hpath_deriv_one k ν hk h1 u hu', hpath_deriv_one k ν hk h1 t ht', one_mul]
    have hg := hholder_gen (partialDeriv (fun j : Fin d => if j = k then 1 else 0) f)
      (holderExp s)
      (fun x hx y hy => hP3 (fun j : Fin d => if j = k then 1 else 0)
        (by rw [hsum_one k, h1]) x hx y hy)
      k _ _ (hpath_mem ν k hk u hu') (hpath_mem ν k hk t ht')
      (fun j hj => by simp [hj])
    have hgap : (fun j => cellVertex ℓ a ν j + u * (if j = k then (1 : ℝ) else 0)) k
        - (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0)) k = u - t := by
      show cellVertex ℓ a ν k + u * (if k = k then (1 : ℝ) else 0)
        - (cellVertex ℓ a ν k + t * (if k = k then (1 : ℝ) else 0)) = u - t
      have hk1 : (if k = k then (1 : ℝ) else 0) = 1 := by simp
      rw [hk1]
      ring
    rwa [hgap] at hg
  have hfib_one : holderOrder s = 1 → ∀ (k : Fin d) (ν : Fin d → DiffSign),
      ν k = DiffSign.zero →
      |∑ σ : DiffSign, signWeight (Function.update ν k σ)
          * f (cellVertex ℓ a (Function.update ν k σ))|
        ≤ (mesh ℓ k / 2) ^ (1 + holderExp s)
          * ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν j)| := by
    intro h1 k ν hk
    have hchild := statopia_math_node_2375902559_1979b8df
      (fun s => f (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0)))
      (mesh ℓ k / 2) 1 (holderExp s) (by linarith [(hmesh k).1]) (by norm_num)
      hexp_pos hexp_le_one (hcont_path h1 k ν hk) (hderiv_one_path h1 k ν hk)
      (hholder_one_path h1 k ν hk)
    have hC : |∑ σ : DiffSign, DiffSign.weight σ * f (cellVertex ℓ a (Function.update ν k σ))|
        ≤ (mesh ℓ k / 2) ^ (1 + holderExp s) := by
      have e0 : (fun s => f (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0))) 0
          = f (cellVertex ℓ a ν) := by simpa using (hpath f ν k hk).1
      have e1 : (fun s => f (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0)))
            (-(mesh ℓ k / 2))
          = f (cellVertex ℓ a (Function.update ν k DiffSign.neg)) := by
        simpa using (hpath f ν k hk).2.1
      have e2 : (fun s => f (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0)))
            (mesh ℓ k / 2)
          = f (cellVertex ℓ a (Function.update ν k DiffSign.pos)) := by
        simpa using (hpath f ν k hk).2.2
      rw [e0, e1, e2] at hchild
      rw [hthree f ν k hk]
      simpa using hchild
    exact hpeel_gen (fun σ : DiffSign => f (cellVertex ℓ a (Function.update ν k σ)))
      ((mesh ℓ k / 2) ^ (1 + holderExp s)) k ν hC
  have hpeel_one_frac : holderOrder s = 1 → ∀ (k : Fin d),
      |dCoeff f ℓ a| ≤ ((mesh ℓ k) ^ (1 + holderExp s) / 2) * (2 : ℝ) ^ d := by
    intro h1 k
    have h := hpeel_sum_G k (fun ν => f (cellVertex ℓ a ν))
      ((mesh ℓ k) ^ (1 + holderExp s) / 2)
      (fun ν hk => by
        rw [show 2 * ((mesh ℓ k) ^ (1 + holderExp s) / 2)
          = (mesh ℓ k) ^ (1 + holderExp s) by ring]
        refine le_trans (hfib_one h1 k ν hk) ?_
        refine mul_le_mul_of_nonneg_right ?_
          (Finset.prod_nonneg fun j _ => abs_nonneg _)
        exact Real.rpow_le_rpow (by linarith [(hmesh k).1]) (by linarith [(hmesh k).1])
          (by linarith [hexp_pos]))
    simpa [dCoeff] using h
  have hfib_two_phi : ∀ (k : Fin d) (ν : Fin d → DiffSign), ν k = DiffSign.zero →
      ∀ (φ : ℝ → ℝ),
      φ 0 = f (cellVertex ℓ a ν) →
      φ (-(mesh ℓ k / 2)) = f (cellVertex ℓ a (Function.update ν k DiffSign.neg)) →
      φ (mesh ℓ k / 2) = f (cellVertex ℓ a (Function.update ν k DiffSign.pos)) →
      ContinuousOn φ (Set.Icc (-(mesh ℓ k / 2)) (mesh ℓ k / 2)) →
      (∀ t ∈ Set.Ioo (-(mesh ℓ k / 2)) (mesh ℓ k / 2), DifferentiableAt ℝ φ t) →
      (∀ t ∈ Set.Ioo (-(mesh ℓ k / 2)) (mesh ℓ k / 2), DifferentiableAt ℝ (deriv φ) t) →
      (∀ t ∈ Set.Ioo (-(mesh ℓ k / 2)) (mesh ℓ k / 2), |deriv (deriv φ) t| ≤ 1) →
      |∑ σ : DiffSign, signWeight (Function.update ν k σ)
          * f (cellVertex ℓ a (Function.update ν k σ))|
        ≤ ((mesh ℓ k / 2) ^ 2 / 2)
          * ∏ j ∈ Finset.univ.erase k, |DiffSign.weight (ν j)| := by
    intro k ν hk φ hφ0 hφn hφp hcont hd1 hd2 hb
    have h1 : |∑ σ : DiffSign, DiffSign.weight σ *
        f (cellVertex ℓ a (Function.update ν k σ))| ≤ (mesh ℓ k / 2) ^ 2 / 2 := by
      have h2 := hsecond_child_vertex f ν k 1 (by norm_num) hk
        φ hφ0 hφn hφp hcont hd1 hd2 hb
      rw [hthree f ν k hk]
      simpa using h2
    exact hpeel_gen (fun σ : DiffSign => f (cellVertex ℓ a (Function.update ν k σ)))
      ((mesh ℓ k / 2) ^ 2 / 2) k ν h1



  have hcont_path_gen : 0 < holderOrder s → ∀ (k : Fin d) (ν : Fin d → DiffSign),
      ν k = DiffSign.zero →
      ContinuousOn (fun t => f (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0)))
        (Set.Icc (-(mesh ℓ k / 2)) (mesh ℓ k / 2)) := by
    intro hpos k ν hk
    have hf_diff : DifferentiableOn ℝ f (unitCube d) := by
      have h := hP1 (0 : Fin d → ℕ) (by simpa using hpos)
      rwa [hpd] at h
    have hγc : Continuous (fun t : ℝ => fun j : Fin d =>
        cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0)) := by
      have hv : (fun t : ℝ => fun j : Fin d =>
            cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
          = fun t : ℝ => cellVertex ℓ a ν + t • (fun j : Fin d => if j = k then (1 : ℝ) else 0) := by
        funext t j
        simp
      rw [hv]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hmaps : Set.MapsTo
        (fun t : ℝ => fun j : Fin d => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
        (Set.Icc (-(mesh ℓ k / 2)) (mesh ℓ k / 2)) (unitCube d) := by
      intro t ht
      exact hpath_mem_le ν k hk t (abs_le.mpr ⟨ht.1, ht.2⟩)
    exact hf_diff.continuousOn.comp hγc.continuousOn hmaps
  have hpath_deriv_gen : 0 < holderOrder s → ∀ (k : Fin d) (ν : Fin d → DiffSign),
      ν k = DiffSign.zero → ∀ (t : ℝ), |t| < mesh ℓ k / 2 →
      DifferentiableAt ℝ
        (fun s => f (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0))) t
      ∧ deriv (fun s => f (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0))) t
          = partialDeriv (fun j : Fin d => if j = k then 1 else 0) f
              (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0)) := by
    intro hpos k ν hk t ht
    have hf_diff : DifferentiableOn ℝ f (unitCube d) := by
      have h := hP1 (0 : Fin d → ℕ) (by simpa using hpos)
      rwa [hpd] at h
    have hd := hpath_deriv_within f ν k hk t ht (hf_diff _ (hpath_mem ν k hk t ht))
    refine ⟨hd.differentiableAt, ?_⟩
    have hsingle : Pi.single k (1 : ℝ) = fun j : Fin d => if j = k then (1 : ℝ) else 0 := by
      funext j
      simp [Pi.single, Function.update]
    have h2 : fderivWithin ℝ f (unitCube d)
        (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
        (fun j => if j = k then (1 : ℝ) else 0)
        = partialDeriv (fun j : Fin d => if j = k then 1 else 0) f
            (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0)) := by
      rw [← hsingle]
      show coordDerivWithin k f
        (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
        = partialDeriv (fun j : Fin d => if j = k then 1 else 0) f
            (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
      rw [← hpd_one k]
    rw [hd.deriv, h2]
  have hdir_two : ∀ (k : Fin d), dirList (fun j : Fin d => if j = k then 2 else 0) = [k, k] := by
    intro k
    have key : ∀ (l : List (Fin d)),
        List.flatten (l.map (fun j => List.replicate ((fun j : Fin d => if j = k then 2 else 0) j) j))
          = List.flatten ((l.filter (fun j => j = k)).map (fun j => [j, j])) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
          by_cases ha : a = k
          · simp [ha, ih]
          · simp [ha, ih]
    rw [dirList, key]
    have hnodup : (List.finRange d).Nodup := List.nodup_finRange d
    have hmem : k ∈ List.finRange d := by simp
    have hfil : (List.finRange d).filter (fun j : Fin d => j = k) = [k] := by
      suffices h : ∀ (l : List (Fin d)), l.Nodup → k ∈ l →
          l.filter (fun j : Fin d => j = k) = [k] from h _ hnodup hmem
      intro l
      induction l with
      | nil => intro _ hk; exact absurd hk (by simp)
      | cons a t ih =>
          intro hnd hk
          obtain ⟨hat, ht⟩ := List.nodup_cons.mp hnd
          by_cases hakt : a = k
          · have hnil : t.filter (fun j : Fin d => j = k) = [] := by
              refine List.filter_eq_nil_iff.mpr ?_
              intro b hb hbk
              have hbk' : b = k := by simpa using hbk
              exact hat (by rw [hakt, ← hbk']; exact hb)
            simp [hakt, hnil]
          · rcases List.mem_cons.mp hk with hk' | hk'
            · exact absurd hk'.symm hakt
            · simp [hakt, ih ht hk']
    rw [hfil]
    simp
  have hpd_ind_gen : ∀ (g : (Fin d → ℝ) → ℝ) (k : Fin d),
      partialDeriv (fun j : Fin d => if j = k then 1 else 0) g = coordDerivWithin k g := by
    intro g k
    rw [partialDeriv, hdir_one k]
    rfl
  have hpd_two : ∀ (k : Fin d),
      partialDeriv (fun j : Fin d => if j = k then 2 else 0) f
        = coordDerivWithin k (coordDerivWithin k f) := by
    intro k
    rw [partialDeriv, hdir_two k]
    rfl
  have hsum_two : ∀ (k : Fin d), (∑ j : Fin d, (if j = k then (2 : ℕ) else 0)) = 2 := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hk
      simp at hk
  have hsecond_deriv_bound : 1 < holderOrder s → ∀ (k : Fin d) (ν : Fin d → DiffSign),
      ν k = DiffSign.zero → ∀ (t : ℝ), |t| < mesh ℓ k / 2 →
      |fderivWithin ℝ (partialDeriv (fun j : Fin d => if j = k then 1 else 0) f) (unitCube d)
        (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
        (fun j => if j = k then (1 : ℝ) else 0)| ≤ 1 := by
    intro h1 k ν hk t ht
    have hsingle : Pi.single k (1 : ℝ) = fun j : Fin d => if j = k then (1 : ℝ) else 0 := by
      funext j
      simp [Pi.single, Function.update]
    have h2 : fderivWithin ℝ (partialDeriv (fun j : Fin d => if j = k then 1 else 0) f)
        (unitCube d) (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
        (fun j => if j = k then (1 : ℝ) else 0)
        = partialDeriv (fun j : Fin d => if j = k then 2 else 0) f
            (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0)) := by
      rw [← hsingle]
      show coordDerivWithin k (partialDeriv (fun j : Fin d => if j = k then 1 else 0) f)
        (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
        = partialDeriv (fun j : Fin d => if j = k then 2 else 0) f
            (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
      rw [← hpd_ind_gen (partialDeriv (fun j : Fin d => if j = k then 1 else 0) f) k]
      rw [hpd_one k]
      rw [hpd_ind_gen (coordDerivWithin k f) k]
      rw [← hpd_two k]
    rw [h2]
    exact hpoint (fun j : Fin d => if j = k then 2 else 0) (by rw [hsum_two k]; exact h1) _
      (hpath_mem ν k hk t ht)
  have hderiv_deriv_path : 1 < holderOrder s → ∀ (k : Fin d) (ν : Fin d → DiffSign),
      ν k = DiffSign.zero → ∀ t ∈ Set.Ioo (-(mesh ℓ k / 2)) (mesh ℓ k / 2),
      DifferentiableAt ℝ
        (deriv (fun s => f (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0)))) t
      ∧ |deriv (deriv (fun s => f (fun j => cellVertex ℓ a ν j
            + s * (if j = k then (1 : ℝ) else 0)))) t| ≤ 1 := by
    intro h1 k ν hk t ht
    have ht' : |t| < mesh ℓ k / 2 := abs_lt.mpr ⟨ht.1, ht.2⟩
    have hlt : (∑ j : Fin d, (fun j : Fin d => if j = k then 1 else 0) j) < holderOrder s := by
      rw [hsum_one k]
      omega
    have hψ : HasDerivAt
        (fun s => partialDeriv (fun j : Fin d => if j = k then 1 else 0) f
          (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0)))
        (fderivWithin ℝ (partialDeriv (fun j : Fin d => if j = k then 1 else 0) f) (unitCube d)
          (fun j => cellVertex ℓ a ν j + t * (if j = k then (1 : ℝ) else 0))
          (fun j => if j = k then (1 : ℝ) else 0)) t :=
      hpath_deriv_within (partialDeriv (fun j : Fin d => if j = k then 1 else 0) f) ν k hk t ht'
        ((hP1 (fun j : Fin d => if j = k then 1 else 0) hlt) _ (hpath_mem ν k hk t ht'))
    have hev : (deriv (fun s => f (fun j => cellVertex ℓ a ν j
          + s * (if j = k then (1 : ℝ) else 0))))
        =ᶠ[nhds t] (fun s => partialDeriv (fun j : Fin d => if j = k then 1 else 0) f
          (fun j => cellVertex ℓ a ν j + s * (if j = k then (1 : ℝ) else 0))) := by
      refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) ?_
      intro s hs
      exact (hpath_deriv_gen (by omega) k ν hk s (abs_lt.mpr hs)).2
    have hmain := hψ.congr_of_eventuallyEq hev
    refine ⟨hmain.differentiableAt, ?_⟩
    rw [hmain.deriv]
    exact hsecond_deriv_bound h1 k ν hk t ht'
  have hpeel_two_ge2 : 1 < holderOrder s → ∀ (k : Fin d),
      |dCoeff f ℓ a| ≤ ((mesh ℓ k) ^ 2 / 16) * (2 : ℝ) ^ d := by
    intro h1 k
    have hpos : 0 < holderOrder s := by omega
    have h := hpeel_sum_G k (fun ν => f (cellVertex ℓ a ν)) ((mesh ℓ k) ^ 2 / 16)
      (fun ν hk => by
        have hfib := hfib_two_phi k ν hk _
          (by simpa using (hpath f ν k hk).1)
          (by simpa using (hpath f ν k hk).2.1)
          (by simpa using (hpath f ν k hk).2.2)
          (hcont_path_gen hpos k ν hk)
          (fun t ht => (hpath_deriv_gen hpos k ν hk t (abs_lt.mpr ⟨ht.1, ht.2⟩)).1)
          (fun t ht => (hderiv_deriv_path h1 k ν hk t ht).1)
          (fun t ht => (hderiv_deriv_path h1 k ν hk t ht).2)
        refine le_trans hfib ?_
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => abs_nonneg _)
        have h8 : (mesh ℓ k / 2) ^ 2 / 2 = (mesh ℓ k) ^ 2 / 8 := by ring
        rw [h8]
        have hsq : (0 : ℝ) < (mesh ℓ k) ^ 2 := by
          have hp2 := (hmesh k).1
          positivity
        linarith)
    simpa [dCoeff] using h

  by_cases hone : ∏ k, (mesh ℓ k) ^ (beta k) = 1
  · rw [hone, mul_one]
    exact hsup1 f hf_abs
  · have hprod_lt_one : ∏ k, (mesh ℓ k) ^ (beta k) < 1 :=
      lt_of_le_of_ne hprod_le_one hone
    have hbeta_pos : ∃ k : Fin d, 0 < beta k := by
      by_contra hcon
      apply hone
      have h0 : ∀ k : Fin d, beta k = 0 := fun k => by
        have h1 : ¬ (0 < beta k) := fun h => hcon ⟨k, h⟩
        linarith [hbeta_nonneg k]
      simp [h0]
    have hexists_decay : ∃ k : Fin d, 0 < beta k ∧ mesh ℓ k < 1 := by
      by_contra hcon
      apply hone
      have h1 : ∀ k : Fin d, mesh ℓ k ^ (beta k) = 1 := by
        intro k
        by_cases hb : beta k = 0
        · simp [hb]
        · have hnd : ¬ (0 < beta k ∧ mesh ℓ k < 1) := fun h => hcon ⟨k, h⟩
          have hbpos : 0 < beta k := lt_of_le_of_ne (hbeta_nonneg k) (Ne.symm hb)
          have hone1 : mesh ℓ k = 1 := by
            by_contra hne
            exact hnd ⟨hbpos, lt_of_le_of_ne (hmesh k).2 hne⟩
          simp [hone1]
      simp [h1]
    have htarget_lt : (2 : ℝ) ^ d * ∏ k, (mesh ℓ k) ^ (beta k) < (2 : ℝ) ^ d := by
      have h0 : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
      calc (2 : ℝ) ^ d * ∏ k, (mesh ℓ k) ^ (beta k) < (2 : ℝ) ^ d * 1 :=
            mul_lt_mul_of_pos_left hprod_lt_one h0
        _ = (2 : ℝ) ^ d := mul_one _
    by_cases h0 : holderOrder s = 0
    · obtain ⟨k₀, hkmin⟩ := hex_min
      have hmain := hpeel_one_alpha h0 k₀
      have hα : holderExp s = s := by
        rw [holderExp, h0]
        simp
      have hm_pos : (0 : ℝ) < mesh ℓ k₀ := (hmesh k₀).1
      have hm_le : mesh ℓ k₀ ≤ 1 := (hmesh k₀).2
      have hsumβ : (∑ j, beta j) ≤ holderExp s := by
        rw [hα]
        exact le_of_lt hbeta_sum
      have hstep1 : (mesh ℓ k₀ / 2) ^ (holderExp s) / 2 ≤ (mesh ℓ k₀) ^ (holderExp s) := by
        have h2 : (mesh ℓ k₀ / 2) ^ (holderExp s) ≤ (mesh ℓ k₀) ^ (holderExp s) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (le_of_lt hexp_pos)
        have h0a : (0 : ℝ) ≤ (mesh ℓ k₀ / 2) ^ (holderExp s) :=
          Real.rpow_nonneg (by linarith) _
        linarith
      have hprod : ∀ (S : Finset (Fin d)),
          (mesh ℓ k₀) ^ (∑ j ∈ S, beta j) = ∏ j ∈ S, (mesh ℓ k₀) ^ (beta j) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S' ha ih =>
            rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, Real.rpow_add hm_pos]
      have hstep2 : (mesh ℓ k₀) ^ (holderExp s) ≤ ∏ j, (mesh ℓ j) ^ (beta j) := by
        have hmono : (mesh ℓ k₀) ^ (holderExp s) ≤ (mesh ℓ k₀) ^ (∑ j, beta j) :=
          Real.rpow_le_rpow_of_exponent_ge hm_pos hm_le hsumβ
        have hle : ∏ j, (mesh ℓ k₀) ^ (beta j) ≤ ∏ j, (mesh ℓ j) ^ (beta j) :=
          Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (le_of_lt hm_pos) (beta j))
            (fun j _ => Real.rpow_le_rpow (le_of_lt hm_pos) (hkmin j) (hbeta_nonneg j))
        calc (mesh ℓ k₀) ^ (holderExp s) ≤ (mesh ℓ k₀) ^ (∑ j, beta j) := hmono
          _ = ∏ j, (mesh ℓ k₀) ^ (beta j) := hprod Finset.univ
          _ ≤ ∏ j, (mesh ℓ j) ^ (beta j) := hle
      have hfin : ((mesh ℓ k₀ / 2) ^ (holderExp s) / 2) * (2 : ℝ) ^ d
          ≤ (2 : ℝ) ^ d * ∏ j, (mesh ℓ j) ^ (beta j) := by
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
        calc ((mesh ℓ k₀ / 2) ^ (holderExp s) / 2) * (2 : ℝ) ^ d
            = (2 : ℝ) ^ d * ((mesh ℓ k₀ / 2) ^ (holderExp s) / 2) := mul_comm _ _
          _ ≤ (2 : ℝ) ^ d * ∏ j, (mesh ℓ j) ^ (beta j) :=
              mul_le_mul_of_nonneg_left (le_trans hstep1 hstep2) (le_of_lt hpos2)
      exact le_trans hmain hfin
    · by_cases h1 : holderOrder s = 1
      · obtain ⟨k₀, hkmin⟩ := hex_min
        have hmain := hpeel_one_frac h1 k₀
        have hs_eq : (1 : ℝ) + holderExp s = s := by
          simpa using hord_n 1 h1
        have hsumβ : (∑ j, beta j) ≤ 1 + holderExp s := by
          rw [hs_eq]
          exact le_of_lt hbeta_sum
        have hm_pos : (0 : ℝ) < mesh ℓ k₀ := (hmesh k₀).1
        have hm_le : mesh ℓ k₀ ≤ 1 := (hmesh k₀).2
        have hprod : ∀ (S : Finset (Fin d)),
            (mesh ℓ k₀) ^ (∑ j ∈ S, beta j) = ∏ j ∈ S, (mesh ℓ k₀) ^ (beta j) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S' ha ih =>
              rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, Real.rpow_add hm_pos]
        have hstep2 : (mesh ℓ k₀) ^ (1 + holderExp s) ≤ ∏ j, (mesh ℓ j) ^ (beta j) := by
          have hmono : (mesh ℓ k₀) ^ (1 + holderExp s) ≤ (mesh ℓ k₀) ^ (∑ j, beta j) :=
            Real.rpow_le_rpow_of_exponent_ge hm_pos hm_le hsumβ
          have hle : ∏ j, (mesh ℓ k₀) ^ (beta j) ≤ ∏ j, (mesh ℓ j) ^ (beta j) :=
            Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (le_of_lt hm_pos) (beta j))
              (fun j _ => Real.rpow_le_rpow (le_of_lt hm_pos) (hkmin j) (hbeta_nonneg j))
          calc (mesh ℓ k₀) ^ (1 + holderExp s) ≤ (mesh ℓ k₀) ^ (∑ j, beta j) := hmono
            _ = ∏ j, (mesh ℓ k₀) ^ (beta j) := hprod Finset.univ
            _ ≤ ∏ j, (mesh ℓ j) ^ (beta j) := hle
        have hfin : ((mesh ℓ k₀) ^ (1 + holderExp s) / 2) * (2 : ℝ) ^ d
            ≤ (2 : ℝ) ^ d * ∏ j, (mesh ℓ j) ^ (beta j) := by
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
          have hhalf : (mesh ℓ k₀) ^ (1 + holderExp s) / 2 ≤ ∏ j, (mesh ℓ j) ^ (beta j) := by
            have h0 : (0 : ℝ) ≤ (mesh ℓ k₀) ^ (1 + holderExp s) :=
              Real.rpow_nonneg (le_of_lt hm_pos) _
            linarith
          calc ((mesh ℓ k₀) ^ (1 + holderExp s) / 2) * (2 : ℝ) ^ d
              = (2 : ℝ) ^ d * ((mesh ℓ k₀) ^ (1 + holderExp s) / 2) := mul_comm _ _
            _ ≤ (2 : ℝ) ^ d * ∏ j, (mesh ℓ j) ^ (beta j) :=
                mul_le_mul_of_nonneg_left hhalf (le_of_lt hpos2)
        exact le_trans hmain hfin
      · by_cases h2b : (∑ j, beta j) ≤ 2
        · obtain ⟨k₀, hkmin⟩ := hex_min
          have hmain := hpeel_two_ge2 (by omega) k₀
          have hm_pos : (0 : ℝ) < mesh ℓ k₀ := (hmesh k₀).1
          have hm_le : mesh ℓ k₀ ≤ 1 := (hmesh k₀).2
          have hprod : ∀ (S : Finset (Fin d)),
              (mesh ℓ k₀) ^ (∑ j ∈ S, beta j) = ∏ j ∈ S, (mesh ℓ k₀) ^ (beta j) := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | insert a S' ha ih =>
                rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, Real.rpow_add hm_pos]
          have hstep2 : (mesh ℓ k₀) ^ (2 : ℝ) ≤ ∏ j, (mesh ℓ j) ^ (beta j) := by
            have hmono : (mesh ℓ k₀) ^ (2 : ℝ) ≤ (mesh ℓ k₀) ^ (∑ j, beta j) :=
              Real.rpow_le_rpow_of_exponent_ge hm_pos hm_le h2b
            have hle : ∏ j, (mesh ℓ k₀) ^ (beta j) ≤ ∏ j, (mesh ℓ j) ^ (beta j) :=
              Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (le_of_lt hm_pos) (beta j))
                (fun j _ => Real.rpow_le_rpow (le_of_lt hm_pos) (hkmin j) (hbeta_nonneg j))
            calc (mesh ℓ k₀) ^ (2 : ℝ) ≤ (mesh ℓ k₀) ^ (∑ j, beta j) := hmono
              _ = ∏ j, (mesh ℓ k₀) ^ (beta j) := hprod Finset.univ
              _ ≤ ∏ j, (mesh ℓ j) ^ (beta j) := hle
          have hsq : (mesh ℓ k₀) ^ (2 : ℝ) = (mesh ℓ k₀) ^ 2 := by
            simpa using Real.rpow_ofNat (mesh ℓ k₀) 2
          have hfin : ((mesh ℓ k₀) ^ 2 / 16) * (2 : ℝ) ^ d
              ≤ (2 : ℝ) ^ d * ∏ j, (mesh ℓ j) ^ (beta j) := by
            have hpos2 : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
            have hhalf : (mesh ℓ k₀) ^ 2 / 16 ≤ ∏ j, (mesh ℓ j) ^ (beta j) := by
              have hnn : (0 : ℝ) ≤ (mesh ℓ k₀) ^ (2 : ℝ) :=
                Real.rpow_nonneg (le_of_lt hm_pos) 2
              rw [← hsq]
              linarith
            calc ((mesh ℓ k₀) ^ 2 / 16) * (2 : ℝ) ^ d
                = (2 : ℝ) ^ d * ((mesh ℓ k₀) ^ 2 / 16) := mul_comm _ _
              _ ≤ (2 : ℝ) ^ d * ∏ j, (mesh ℓ j) ^ (beta j) :=
                  mul_le_mul_of_nonneg_left hhalf (le_of_lt hpos2)
          exact le_trans hmain hfin
        · refine statopia_math_node_125160783_d5238529 d hd s hs f ⟨hP1, hP2, hP3⟩ ℓ beta
            hbeta_nonneg hbeta_le_two (not_le.mp h2b) hbeta_sum a
  /- @proof-region region.target-node.session.cdcb6f3c5b19f4c1 end -/

end
end Statlib.Imported

