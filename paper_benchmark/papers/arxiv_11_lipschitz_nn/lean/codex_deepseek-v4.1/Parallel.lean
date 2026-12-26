import Binary
import Balanced

set_option maxHeartbeats 2000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

/-- One block of a vector of length `n * k`. -/
noncomputable def blockPart {n k : ℕ} (g : Fin n) (x : Fin (n * k) → ℝ) : Fin k → ℝ :=
  fun j => x (finProdFinEquiv (g, j))

/-- The set of local indices in block `g` lying in `T`. -/
noncomputable def blockSet (n k : ℕ) (g : Fin n) (T : Finset (Fin (n * k))) : Finset (Fin k) :=
  Finset.univ.filter (fun j => finProdFinEquiv (g, j) ∈ T)

lemma mem_blockSet {n k : ℕ} (g : Fin n) (T : Finset (Fin (n * k))) (j : Fin k) :
    j ∈ blockSet n k g T ↔ finProdFinEquiv (g, j) ∈ T := by
  simp [blockSet]

lemma blockSet_univ (n k : ℕ) (g : Fin n) :
    blockSet n k g (Finset.univ : Finset (Fin (n * k))) = Finset.univ := by
  ext j
  simp [blockSet]

lemma finProdFinEquiv_symm_pair {n k : ℕ} (g : Fin n) (j : Fin k) :
    finProdFinEquiv.symm (finProdFinEquiv (g, j)) = (g, j) := by
  simp

lemma finProdFinEquiv_symm_eta {n k : ℕ} (i : Fin (n * k)) :
    finProdFinEquiv (finProdFinEquiv.symm i) = i :=
  Equiv.apply_symm_apply finProdFinEquiv i

/-- Reassemble a vector from its blocks. -/
noncomputable def blockJoin {n k : ℕ} (f : Fin n → Fin k → ℝ) : Fin (n * k) → ℝ :=
  fun i => f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

lemma blockJoin_apply {n k : ℕ} (f : Fin n → Fin k → ℝ) (g : Fin n) (j : Fin k) :
    blockJoin f (finProdFinEquiv (g, j)) = f g j := by
  simp [blockJoin]

lemma blockPart_blockJoin {n k : ℕ} (f : Fin n → Fin k → ℝ) (g : Fin n) :
    blockPart g (blockJoin f) = f g := by
  funext j
  simp [blockPart, blockJoin]

/-- Block-diagonal parallel copy of a layer. -/
noncomputable def parLayer (n m k : ℕ) (L : Layer m k) : Layer (n * m) (n * k) where
  W := Matrix.of fun i j =>
    if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
      L.W (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    else 0
  b := fun i => L.b (finProdFinEquiv.symm i).2

lemma parLayer_W_apply {n m k : ℕ} (L : Layer m k) (g : Fin n) (r : Fin m)
    (j : Fin (n * k)) :
    (parLayer n m k L).W (finProdFinEquiv (g, r)) j =
      if g = (finProdFinEquiv.symm j).1 then L.W r (finProdFinEquiv.symm j).2 else 0 := by
  simp only [parLayer, Matrix.of_apply, finProdFinEquiv_symm_pair]

lemma parLayer_b_apply {n m k : ℕ} (L : Layer m k) (g : Fin n) (r : Fin m) :
    (parLayer n m k L).b (finProdFinEquiv (g, r)) = L.b r := by
  simp only [parLayer, finProdFinEquiv_symm_pair]

lemma parLayer_apply {n m k : ℕ} (L : Layer m k) (x : Fin (n * k) → ℝ) (g : Fin n)
    (r : Fin m) :
    (parLayer n m k L).apply x (finProdFinEquiv (g, r)) =
      L.apply (blockPart g x) r := by
  simp only [Layer.apply, Matrix.mulVec, dotProduct, parLayer_W_apply, parLayer_b_apply,
    Pi.add_apply]
  have hsum : (∑ j : Fin (n * k),
      (if g = (finProdFinEquiv.symm j).1 then
        L.W r (finProdFinEquiv.symm j).2 else 0) * x j) =
      ∑ p : Fin n × Fin k,
        (if g = p.1 then L.W r p.2 else 0) * x (finProdFinEquiv p) := by
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun p : Fin n × Fin k =>
        (if g = (finProdFinEquiv.symm (finProdFinEquiv p)).1 then
          L.W r (finProdFinEquiv.symm (finProdFinEquiv p)).2 else 0) *
          x (finProdFinEquiv p))
      (fun j : Fin (n * k) =>
        (if g = (finProdFinEquiv.symm j).1 then
          L.W r (finProdFinEquiv.symm j).2 else 0) * x j)
      (by intro p; rfl)]
    refine Finset.sum_congr rfl ?_
    intro p _
    obtain ⟨h, q⟩ := p
    simp [finProdFinEquiv_symm_pair]
  rw [hsum, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single g]
  · simp only [if_true, blockPart]
  · intro h hhg
    have hgh : g ≠ h := Ne.symm hhg
    simp [hgh]

/-- The parallel admissible-set family induced by a single-layer family. -/
noncomputable def parPrevFamily (n : ℕ) {k : ℕ} (prev : Finset (Finset (Fin k))) :
    Finset (Finset (Fin (n * k))) :=
  Finset.univ.filter (fun T => ∀ g : Fin n, blockSet n k g T ∈ prev)

lemma mem_parPrevFamily {n k : ℕ} {prev : Finset (Finset (Fin k))}
    {T : Finset (Fin (n * k))} :
    T ∈ parPrevFamily n prev ↔ ∀ g : Fin n, blockSet n k g T ∈ prev := by
  simp [parPrevFamily]

lemma parPrevFamily_univ (n k : ℕ) :
    parPrevFamily n ({Finset.univ} : Finset (Finset (Fin k))) =
      ({Finset.univ} : Finset (Finset (Fin (n * k)))) := by
  ext T
  simp only [mem_parPrevFamily, Finset.mem_singleton]
  constructor
  · intro h
    ext i
    simp only [Finset.mem_univ, iff_true]
    have hi := h (finProdFinEquiv.symm i).1
    have hmem : (finProdFinEquiv.symm i).2 ∈
        blockSet n k (finProdFinEquiv.symm i).1 T := by
      rw [hi]
      simp
    rw [mem_blockSet] at hmem
    rw [Prod.eta] at hmem
    rwa [finProdFinEquiv_symm_eta] at hmem
  · intro h g
    rw [h, blockSet_univ]

lemma parPrevFamily_mono {n k : ℕ} {prev₁ prev₂ : Finset (Finset (Fin k))}
    (hsub : prev₂ ⊆ prev₁) :
    parPrevFamily n prev₂ ⊆ parPrevFamily n prev₁ := by
  intro T hT
  rw [mem_parPrevFamily] at hT ⊢
  intro g
  exact hsub (hT g)

/-- Lift a subset of one block to the corresponding subset of all parallel blocks. -/
noncomputable def blockLiftSet (n k : ℕ) (T : Finset (Fin k)) :
    Finset (Fin (n * k)) := by
  classical
  exact Finset.univ.filter (fun i => ∃ (g : Fin n) (j : Fin k), finProdFinEquiv (g, j) = i ∧ j ∈ T)

lemma blockLiftSet_mem (n k : ℕ) (T : Finset (Fin k)) (g : Fin n) (j : Fin k) :
    finProdFinEquiv (g, j) ∈ blockLiftSet n k T ↔ j ∈ T := by
  classical
  constructor
  · intro h
    rcases (Finset.mem_filter.mp h).2 with ⟨g', j', heq, hj'⟩
    have hpair := finProdFinEquiv.injective heq
    have hj : j' = j := congrArg Prod.snd hpair
    exact hj ▸ hj'
  · intro hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨g, j, rfl, hj⟩⟩

lemma blockSet_blockLiftSet (n k : ℕ) (g : Fin n) (T : Finset (Fin k)) :
    blockSet n k g (blockLiftSet n k T) = T := by
  ext j
  rw [mem_blockSet, blockLiftSet_mem]

lemma parPrevFamily_nonempty (n : ℕ) {k : ℕ} {prev : Finset (Finset (Fin k))}
    (hprev : prev.Nonempty) : (parPrevFamily n prev).Nonempty := by
  obtain ⟨T, hT⟩ := hprev
  refine ⟨blockLiftSet n k T, ?_⟩
  rw [mem_parPrevFamily]
  intro g
  rw [blockSet_blockLiftSet]
  exact hT

lemma oppositeRow_parLayer_embed {n m k : ℕ} (L : Layer m k) {i j : Fin m}
    (h : OppositeRow L.W L.b i j) (g : Fin n) :
    OppositeRow (parLayer n m k L).W (parLayer n m k L).b
      (finProdFinEquiv (g, i)) (finProdFinEquiv (g, j)) := by
  constructor
  · funext c
    simp only [Pi.neg_apply]
    rw [parLayer_W_apply L g i c, parLayer_W_apply L g j c]
    by_cases hgh : g = (finProdFinEquiv.symm c).1
    · simp only [hgh, if_true]
      have hw := congrFun h.1 (finProdFinEquiv.symm c).2
      simp only [Pi.neg_apply] at hw
      rw [hw]
    · rw [if_neg hgh, if_neg hgh]
      simp
  · rw [parLayer_b_apply L g i, parLayer_b_apply L g j, h.2]

lemma admissible_parLayer_blockSet {n m k : ℕ} (L : Layer m k)
    {S : Finset (Fin (n * m))}
    (hS : Admissible (parLayer n m k L).W (parLayer n m k L).b S) (g : Fin n) :
    Admissible L.W L.b (blockSet n m g S) := by
  intro i hi j hj hij hOpp
  have hi' : finProdFinEquiv (g, i) ∈ S := (mem_blockSet g S i).mp hi
  have hj' : finProdFinEquiv (g, j) ∈ S := (mem_blockSet g S j).mp hj
  have hne : finProdFinEquiv (g, i) ≠ finProdFinEquiv (g, j) := by
    intro heq
    exact hij (congrArg Prod.snd (finProdFinEquiv.injective heq))
  exact hS _ hi' _ hj' hne (oppositeRow_parLayer_embed L hOpp g)

lemma admissibleSets_parLayer_subset {n m k : ℕ} (L : Layer m k) :
    admissibleSets (parLayer n m k L).W (parLayer n m k L).b ⊆
      parPrevFamily n (admissibleSets L.W L.b) := by
  intro S hS
  rw [mem_parPrevFamily]
  intro g
  simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  exact admissible_parLayer_blockSet L hS g

/-- Block-diagonal submatrix norm bound from per-block submatrix bounds. -/
lemma submatrixNorm_parLayer_le {n m k : ℕ} (L : Layer m k)
    (S : Finset (Fin (n * m))) (T : Finset (Fin (n * k))) {f : ℝ} (hf : 0 ≤ f)
    (h : ∀ g : Fin n, submatrixNorm L.W (blockSet n m g S) (blockSet n k g T) ≤ f) :
    submatrixNorm (parLayer n m k L).W S T ≤ f := by
  classical
  let M := parLayer n m k L
  let eSprod : {i // i ∈ S} ≃
      {p : Fin n × Fin m // finProdFinEquiv p ∈ S} :=
    Equiv.subtypeEquiv finProdFinEquiv.symm (by
      intro i
      rw [finProdFinEquiv_symm_eta])
  let eTprod : {j // j ∈ T} ≃
      {p : Fin n × Fin k // finProdFinEquiv p ∈ T} :=
    Equiv.subtypeEquiv finProdFinEquiv.symm (by
      intro j
      rw [finProdFinEquiv_symm_eta])
  let eSblock : {p : Fin n × Fin m // finProdFinEquiv p ∈ S} ≃
      {p : Fin n × Fin m // p.2 ∈ blockSet n m p.1 S} :=
    Equiv.subtypeEquivRight (by intro p; rw [mem_blockSet])
  let eTblock : {p : Fin n × Fin k // finProdFinEquiv p ∈ T} ≃
      {p : Fin n × Fin k // p.2 ∈ blockSet n k p.1 T} :=
    Equiv.subtypeEquivRight (by intro p; rw [mem_blockSet])
  let eS : {i // i ∈ S} ≃
      Σ g : Fin n, {r : Fin m // r ∈ blockSet n m g S} :=
    eSprod.trans (eSblock.trans (Equiv.subtypeProdEquivSigmaSubtype
      (fun g r => r ∈ blockSet n m g S)))
  let eT : {j // j ∈ T} ≃
      Σ g : Fin n, {c : Fin k // c ∈ blockSet n k g T} :=
    eTprod.trans (eTblock.trans (Equiv.subtypeProdEquivSigmaSubtype
      (fun g c => c ∈ blockSet n k g T)))
  let D0 : Matrix
      (Σ g : Fin n, {r : Fin m // r ∈ blockSet n m g S})
      (Σ g : Fin n, {c : Fin k // c ∈ blockSet n k g T}) ℝ :=
    Matrix.of fun p q => if p.1 = q.1 then L.W p.2.1 q.2.1 else 0
  have hB : D0.reindex eS.symm eT.symm =
      M.W.submatrix (fun i : {i // i ∈ S} => i.1)
        (fun j : {j // j ∈ T} => j.1) := by
    ext i j
    have hi : eS i = ⟨(finProdFinEquiv.symm i.1).1,
        ⟨(finProdFinEquiv.symm i.1).2, by
          rw [mem_blockSet]
          rw [finProdFinEquiv_symm_eta]
          exact i.2⟩⟩ := rfl
    have hj : eT j = ⟨(finProdFinEquiv.symm j.1).1,
        ⟨(finProdFinEquiv.symm j.1).2, by
          rw [mem_blockSet]
          rw [finProdFinEquiv_symm_eta]
          exact j.2⟩⟩ := rfl
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, D0, M, parLayer,
      Matrix.of_apply, Equiv.symm_symm, hi, hj]
  have hDnorm : ‖D0‖ = submatrixNorm M.W S T := by
    unfold submatrixNorm
    have hN := Matrix.norm_reindex_eq eS.symm eT.symm D0
    rw [hB] at hN
    exact hN.symm
  rw [← hDnorm]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hf ?_
  intro x
  change ‖Matrix.toEuclideanLin D0 x‖ ≤ f * ‖x‖
  let y := Matrix.toEuclideanLin D0 x
  let Ag : (g : Fin n) → Matrix
      {r : Fin m // r ∈ blockSet n m g S}
      {c : Fin k // c ∈ blockSet n k g T} ℝ :=
    fun g => L.W.submatrix (fun r => r.1) (fun c => c.1)
  let xg : (g : Fin n) → EuclideanSpace ℝ
      {c : Fin k // c ∈ blockSet n k g T} :=
    fun g => WithLp.toLp 2 (fun c => x.ofLp ⟨g, c⟩)
  have hxcoord (g : Fin n) :
      ‖xg g‖ ^ 2 = ∑ c : {c : Fin k // c ∈ blockSet n k g T},
          (x.ofLp ⟨g, c⟩) ^ 2 := by
    rw [euclidean_norm_sq]
  have hycoord (g : Fin n) (r : {r : Fin m // r ∈ blockSet n m g S}) :
      y.ofLp ⟨g, r⟩ = ((Ag g) *ᵥ (xg g).ofLp) r := by
    simp only [y, D0, Ag, xg, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Fintype.sum_sigma]
    rw [Fintype.sum_eq_single g]
    · simp
    · intro h hne
      have hgh : g ≠ h := Ne.symm hne
      simp [hgh]
  have hgroup (g : Fin n) :
      (∑ r : {r : Fin m // r ∈ blockSet n m g S}, (y.ofLp ⟨g, r⟩) ^ 2) ≤
        f ^ 2 * ‖xg g‖ ^ 2 := by
    have hnorm : ‖Matrix.toEuclideanLin (Ag g) (xg g)‖ ≤ f * ‖xg g‖ :=
      (Matrix.l2_opNorm_mulVec (Ag g) (xg g)).trans
        (mul_le_mul_of_nonneg_right (h g) (norm_nonneg _))
    have hsqgroup :
        (∑ r : {r : Fin m // r ∈ blockSet n m g S}, (y.ofLp ⟨g, r⟩) ^ 2) =
          ‖Matrix.toEuclideanLin (Ag g) (xg g)‖ ^ 2 := by
      rw [euclidean_norm_sq]
      simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [hycoord g r]
    rw [hsqgroup]
    calc
      ‖Matrix.toEuclideanLin (Ag g) (xg g)‖ ^ 2
          ≤ (f * ‖xg g‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = f ^ 2 * ‖xg g‖ ^ 2 := by ring
  have hysq : ‖y‖ ^ 2 = ∑ g : Fin n,
      ∑ r : {r : Fin m // r ∈ blockSet n m g S}, (y.ofLp ⟨g, r⟩) ^ 2 := by
    rw [euclidean_norm_sq]
    rw [Fintype.sum_sigma]
  have hxsq : ‖x‖ ^ 2 = ∑ g : Fin n, ‖xg g‖ ^ 2 := by
    calc
      ‖x‖ ^ 2 = ∑ p : (Σ g : Fin n,
          {c : Fin k // c ∈ blockSet n k g T}), (x.ofLp p) ^ 2 :=
        euclidean_norm_sq x
      _ = ∑ g : Fin n, ∑ c : {c : Fin k // c ∈ blockSet n k g T},
          (x.ofLp ⟨g, c⟩) ^ 2 := by rw [Fintype.sum_sigma]
      _ = ∑ g : Fin n, ‖xg g‖ ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro g _
        exact (hxcoord g).symm
  have hysqle : ‖y‖ ^ 2 ≤ (f * ‖x‖) ^ 2 := by
    calc
      ‖y‖ ^ 2 = ∑ g : Fin n,
          ∑ r : {r : Fin m // r ∈ blockSet n m g S}, (y.ofLp ⟨g, r⟩) ^ 2 := hysq
      _ ≤ ∑ g : Fin n, f ^ 2 * ‖xg g‖ ^ 2 := by
        exact Finset.sum_le_sum (by intro g _; exact hgroup g)
      _ = f ^ 2 * ∑ g : Fin n, ‖xg g‖ ^ 2 := by rw [Finset.mul_sum]
      _ = f ^ 2 * ‖x‖ ^ 2 := by rw [← hxsq]
      _ = (f * ‖x‖) ^ 2 := by ring
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hr0 : 0 ≤ f * ‖x‖ := mul_nonneg hf (norm_nonneg x)
  rw [← Real.sqrt_sq hy0, ← Real.sqrt_sq hr0]
  exact Real.sqrt_le_sqrt hysqle

lemma parLayer_boundOn {n m k : ℕ} (L : Layer m k)
    {prev : Finset (Finset (Fin k))} {g : ℝ}
    (hg : 0 ≤ g) (h : Layer.BoundOn L.W L.b prev g) :
    Layer.BoundOn (parLayer n m k L).W (parLayer n m k L).b
      (parPrevFamily n prev) g := by
  classical
  intro S T hS hT
  apply submatrixNorm_parLayer_le L S T hg
  intro g
  exact h (blockSet n m g S) (blockSet n k g T)
    (admissible_parLayer_blockSet L hS g) ((mem_parPrevFamily.mp hT) g)

/-- ReLU commutes with concatenating a family of blocks. -/
lemma reluVec_blockJoin {n k : ℕ} (f : Fin n → Fin k → ℝ) :
    reluVec (blockJoin f) = blockJoin (fun g => reluVec (f g)) := by
  funext i
  rcases finProdFinEquiv.symm i with ⟨g, j⟩
  simp [blockJoin, reluVec]

lemma parLayer_apply_blockJoin {n m k : ℕ} (L : Layer m k)
    (f : Fin n → Fin k → ℝ) :
    (parLayer n m k L).apply (blockJoin f) = blockJoin (fun g => L.apply (f g)) := by
  funext i
  rcases hsym : finProdFinEquiv.symm i with ⟨g, r⟩
  have hi : i = finProdFinEquiv (g, r) := by
    rw [← hsym]
    exact (Equiv.apply_symm_apply _ _).symm
  rw [hi]
  rw [parLayer_apply]
  rw [blockJoin_apply]
  simp [blockPart_blockJoin]

namespace Net

/-- `n` identical parallel copies of a network. -/
noncomputable def par (n : ℕ) : {m k : ℕ} → Net m k → Net (n * m) (n * k)
  | _, _, .affine L => .affine (parLayer n _ _ L)
  | _, _, .relu L rest => .relu (parLayer n _ _ L) (par n rest)

lemma evalVec_par : {m k : ℕ} → (net : Net m k) → (f : Fin n → Fin m → ℝ) →
    evalVec (par n net) (blockJoin f) = blockJoin (fun g => evalVec net (f g))
  | _, _, .affine L, f => by
      simpa [par, evalVec] using parLayer_apply_blockJoin (n := n) L f
  | _, _, .relu L rest, f => by
      simp only [par, evalVec]
      rw [parLayer_apply_blockJoin]
      rw [reluVec_blockJoin]
      exact evalVec_par rest (fun g => reluVec (L.apply (f g)))

lemma depth_par {m k : ℕ} (net : Net m k) : (par n net).depth = net.depth := by
  induction net with
  | affine L => rfl
  | relu L rest ih => simp [par, depth, ih]

lemma width_par_le (n : ℕ) : {m k : ℕ} → (net : Net m k) →
    (par n net).width ≤ n * net.width
  | _, _, .affine L => by
      simp only [par, width]
      exact max_le (Nat.mul_le_mul_left n (le_max_left _ _))
        (Nat.mul_le_mul_left n (le_max_right _ _))
  | _, _, .relu L rest => by
      simp only [par, width]
      have ih := width_par_le n rest
      exact max_le (Nat.mul_le_mul_left n (le_max_left _ _))
        (ih.trans (Nat.mul_le_mul_left n (le_max_right _ _)))

lemma fineBound_par (n : ℕ) : {m k : ℕ} → (net : Net m k) →
    ∀ {prev : Finset (Finset (Fin m))} {g : ℝ},
    FineBound net prev g → prev.Nonempty →
    FineBound (par n net) (parPrevFamily n prev) g
  | _, _, .affine L, prev, g, h, hprev => by
      cases h with
      | affine _ _ _ hL =>
          have hg : 0 ≤ g := Layer.boundOn_nonneg L.W L.b prev hprev hL
          exact FineBound.affine _ _ _ (parLayer_boundOn L hg hL)
  | _, _, .relu L rest, prev, g, h, hprev => by
      cases h with
      | relu _ _ _ g₁ g₂ hL hRest =>
          have hg₁ : 0 ≤ g₁ := Layer.boundOn_nonneg L.W L.b prev hprev hL
          have hL' : Layer.BoundOn (parLayer n _ _ L).W (parLayer n _ _ L).b
              (parPrevFamily n prev) g₁ := parLayer_boundOn L hg₁ hL
          have hprevRest : (admissibleSets L.W L.b).Nonempty :=
            admissibleSets_nonempty L.W L.b
          have hRest' : FineBound (par n rest)
              (parPrevFamily n (admissibleSets L.W L.b)) g₂ :=
            fineBound_par n rest hRest hprevRest
          have hsub := admissibleSets_parLayer_subset (n := n) L
          have hRest'' : FineBound (par n rest)
              (admissibleSets (parLayer n _ _ L).W (parLayer n _ _ L).b) g₂ :=
            Net.fineBound_mono hsub hRest'
          exact FineBound.relu _ _ _ _ _ hL' hRest''

lemma ssnpp_par_le {m k : ℕ} (net : Net m k) {g : ℝ}
    (h : FineBound net ({Finset.univ} : Finset (Finset (Fin m))) g) :
    Net.ssnppAux (par n net)
      ({Finset.univ} : Finset (Finset (Fin (n * m)))) (singleton_univ_nonempty _) ≤ g := by
  have hp : FineBound (par n net)
      (parPrevFamily n ({Finset.univ} : Finset (Finset (Fin m)))) g :=
    fineBound_par n net h (singleton_univ_nonempty m)
  rw [parPrevFamily_univ n m] at hp
  exact (ssnppAux_le_of_fineBound hp) (singleton_univ_nonempty _)

end Net

end LipschitzNN
