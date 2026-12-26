import Tight
import SerialAcc
import Balanced

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace ActNet

lemma evalVec_relu_nonneg : {n m p : ℕ} → (L : Layer p n) → (rest : ActNet p m) →
    (x : Fin n → ℝ) → ∀ i, 0 ≤ evalVec (.relu L rest) x i
  | _, _, _, _, .id _, _, i => by
      simp [evalVec, reluVec]
  | _, _, _, L, .relu L₂ rest, x, i => by
      simp only [evalVec_relu]
      exact evalVec_relu_nonneg L₂ rest (reluVec (L.apply x)) i

end ActNet

namespace Layer

/-- Restrict a layer to rows in `Q` and columns in `R`, zeroing biases. -/
noncomputable def restrictSupport {m n : ℕ} (L : Layer m n)
    (Q : Finset (Fin m)) (R : Finset (Fin n)) : Layer m n where
  W := colMask R (rowMask Q L.W)
  b := 0

lemma fullBound_restrictSupport {m n : ℕ} (L : Layer m n)
    (Q : Finset (Fin m)) (R : Finset (Fin n)) {g : ℝ}
    (hQR : submatrixNorm L.W Q R ≤ g) :
    FullBound (restrictSupport L Q R).W g := by
  apply Matrix.fullBound_of_norm_le
  exact (Layer.norm_mask_le_submatrix L.W Q R).trans hQR

lemma restrictSupport_W_of_mem {m n : ℕ} (L : Layer m n)
    (Q : Finset (Fin m)) (R : Finset (Fin n)) {i : Fin m} {j : Fin n}
    (hi : i ∈ Q) (hj : j ∈ R) :
    (restrictSupport L Q R).W i j = L.W i j := by
  simp [restrictSupport, rowMask, colMask, hi, hj]

lemma fullBound_mono {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {g h : ℝ}
    (hg : FullBound A g) (hgh : g ≤ h) : FullBound A h := by
  refine ⟨hg.1.trans hgh, ?_⟩
  intro S T
  exact (hg.2 S T).trans hgh

lemma boundOn_rescale {m n : ℕ} (cw db : ℝ) (hcw : 0 < cw) (hdb : 0 < db)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prev : Finset (Finset (Fin n))) {g : ℝ}
    (h : BoundOn A b prev g) :
    BoundOn (cw • A) (db • b) prev (cw * g) := by
  intro S T hS hT
  have hSold : Admissible A b S :=
    (admissible_rescale_iff cw db hcw hdb A b S).mp hS
  have hnorm := h S T hSold hT
  rw [submatrixNorm_scale cw hcw A S T]
  exact mul_le_mul_of_nonneg_left hnorm (le_of_lt hcw)

lemma embedNext_mask_eq_restrictSupport {p w₁ w₂ : ℕ} (L : Layer w₂ w₁)
    (S : Finset (Fin (p + w₂))) (T : Finset (Fin (p + w₁))) :
    let Q := finTailSet p w₂ S
    let R := finTailSet p w₁ T
    colMask T (rowMask S (embedNext p w₁ w₂ L).W) =
      colMask T (rowMask S (embedNext p w₁ w₂ (restrictSupport L Q R)).W) := by
  classical
  intro Q R
  ext i j
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ T
    · simp only [colMask, rowMask, Matrix.of_apply, hi, hj, if_true]
      cases hio : finSumFinEquiv.symm i with
      | inl r =>
          have hi_eq : i = Fin.castAdd w₂ r := by
            simpa using congrArg finSumFinEquiv hio
          cases hji : finSumFinEquiv.symm j with
          | inl s =>
              have hj_eq : j = Fin.castAdd w₁ s := by
                simpa using congrArg finSumFinEquiv hji
              subst hi_eq
              subst hj_eq
              simp [embedNext, blockDiagFin_apply_ll]
          | inr s =>
              have hj_eq : j = Fin.natAdd p s := by
                simpa using congrArg finSumFinEquiv hji
              subst hi_eq
              subst hj_eq
              simp [embedNext, blockDiagFin_apply_lr]
      | inr r =>
          have hi_eq : i = Fin.natAdd p r := by
            simpa using congrArg finSumFinEquiv hio
          have hrmem : r ∈ Q := by
            simp only [Q, finTailSet, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [hi_eq] using hi
          cases hji : finSumFinEquiv.symm j with
          | inl s =>
              have hj_eq : j = Fin.castAdd w₁ s := by
                simpa using congrArg finSumFinEquiv hji
              subst hi_eq
              subst hj_eq
              simp [embedNext, blockDiagFin_apply_rl]
          | inr s =>
              have hj_eq : j = Fin.natAdd p s := by
                simpa using congrArg finSumFinEquiv hji
              have hsR : s ∈ R := by
                simp only [R, finTailSet, Finset.mem_filter, Finset.mem_univ, true_and]
                simpa [hj_eq] using hj
              subst hi_eq
              subst hj_eq
              simp [embedNext, blockDiagFin_apply_rr, restrictSupport, rowMask, colMask,
                hrmem, hsR]
    · simp [colMask, rowMask, hi, hj]
  · simp [colMask, rowMask, hi]

lemma boundOn_embedNext_tail_one {p w₁ w₂ : ℕ} (L : Layer w₂ w₁)
    {prevS : Finset (Finset (Fin w₁))}
    {prevE : Finset (Finset (Fin (p + w₁)))}
    (htail : ∀ T ∈ prevE, finTailSet p w₁ T ∈ prevS)
    (hL : BoundOn L.W L.b prevS 1) :
    BoundOn (embedNext p w₁ w₂ L).W (embedNext p w₁ w₂ L).b prevE 1 := by
  classical
  intro S T hS hT
  let Q := finTailSet p w₂ S
  let R := finTailSet p w₁ T
  have hQ : Admissible L.W L.b Q := embedNext_admissible_tail L hS
  have hR : R ∈ prevS := htail T hT
  have hQR : submatrixNorm L.W Q R ≤ 1 := hL Q R hQ hR
  let L' := restrictSupport L Q R
  have hfull' : FullBound L'.W 1 := fullBound_restrictSupport L Q R hQR
  have hembed : FullBound (embedNext p w₁ w₂ L').W 1 := by
    have h := Layer.fullBound_blockDiag (A := (1 : Matrix (Fin p) (Fin p) ℝ))
      (B := L'.W) (g₁ := 1) (g₂ := 1) (fullBound_id p) hfull'
    simpa [embedNext] using h
  have hmask : colMask T (rowMask S (embedNext p w₁ w₂ L).W) =
      colMask T (rowMask S (embedNext p w₁ w₂ L').W) := by
    simpa [Q, R, L'] using embedNext_mask_eq_restrictSupport L S T
  have hnorm : ‖colMask T (rowMask S (embedNext p w₁ w₂ L).W)‖ ≤ 1 := by
    rw [hmask]
    exact hembed.2 S T
  rwa [Matrix.norm_colMask_rowMask_eq_submatrixNorm] at hnorm

lemma mergeAcc_mask_eq_restrictSupport {p w : ℕ}
    (acc : Fin p) (L : Layer 1 w)
    (S : Finset (Fin p)) (T : Finset (Fin (p + w))) :
    let Q : Finset (Fin 1) := if acc ∈ S then {0} else ∅
    let R := finTailSet p w T
    colMask T (rowMask S (mergeAcc p w acc L).W) =
      colMask T (rowMask S (mergeAcc p w acc (restrictSupport L Q R)).W) := by
  classical
  intro Q R
  ext i j
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ T
    · simp only [colMask, rowMask, Matrix.of_apply, hi, hj, if_true]
      cases hji : finSumFinEquiv.symm j with
      | inl s =>
          have hj_eq : j = Fin.castAdd w s := by
            simpa using congrArg finSumFinEquiv hji
          subst hj_eq
          simp [mergeAcc]
      | inr k =>
          have hj_eq : j = Fin.natAdd p k := by
            simpa using congrArg finSumFinEquiv hji
          have hkR : k ∈ R := by
            simp only [R, finTailSet, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [hj_eq] using hj
          subst hj_eq
          by_cases hia : i = acc
          · have haccS : acc ∈ S := hia ▸ hi
            have h0Q : (0 : Fin 1) ∈ Q := by simp [Q, haccS]
            simp only [mergeAcc, Matrix.of_apply, symm_finSumFinEquiv_inr]
            rw [if_pos hia, if_pos hia]
            rw [restrictSupport_W_of_mem L Q R h0Q hkR]
          · simp [mergeAcc, hia]
    · simp [colMask, rowMask, hi, hj]
  · simp [colMask, rowMask, hi]

lemma boundOn_mergeAcc_tail {p w : ℕ} (acc : Fin p) (L : Layer 1 w)
    {prevS : Finset (Finset (Fin w))}
    {prevE : Finset (Finset (Fin (p + w)))}
    (htail : ∀ T ∈ prevE, finTailSet p w T ∈ prevS)
    {g : ℝ} (hL : BoundOn L.W L.b prevS g) :
    BoundOn (mergeAcc p w acc L).W (mergeAcc p w acc L).b prevE
      (Real.sqrt (1 + g ^ 2)) := by
  classical
  intro S T _ hT
  let Q : Finset (Fin 1) := if acc ∈ S then {0} else ∅
  let R := finTailSet p w T
  have hQ : Admissible L.W L.b Q := by
    intro i _ j _ hij
    exact False.elim (hij (Subsingleton.elim i j))
  have hR : R ∈ prevS := htail T hT
  have hQR : submatrixNorm L.W Q R ≤ g := hL Q R hQ hR
  let L' := restrictSupport L Q R
  have hfull' : FullBound L'.W g := fullBound_restrictSupport L Q R hQR
  have hmerge : FullBound (mergeAcc p w acc L').W (Real.sqrt (1 + g ^ 2)) :=
    fullBound_mergeAcc_sqrt p w acc L' hfull'
  have hmask : colMask T (rowMask S (mergeAcc p w acc L).W) =
      colMask T (rowMask S (mergeAcc p w acc L').W) := by
    simpa [Q, R, L'] using mergeAcc_mask_eq_restrictSupport acc L S T
  have hnorm : ‖colMask T (rowMask S (mergeAcc p w acc L).W)‖ ≤
      Real.sqrt (1 + g ^ 2) := by
    rw [hmask]
    exact hmerge.2 S T
  rwa [Matrix.norm_colMask_rowMask_eq_submatrixNorm] at hnorm

lemma boundOn_mergeAcc_univ {p w : ℕ} (acc : Fin p) (L : Layer 1 w)
    {g : ℝ} (hL : BoundOn L.W L.b {Finset.univ} g) :
    BoundOn (mergeAcc p w acc L).W (mergeAcc p w acc L).b {Finset.univ}
      (Real.sqrt (1 + g ^ 2)) := by
  refine boundOn_mergeAcc_tail (p := p) (prevS := {Finset.univ}) acc L ?_ hL
  · intro T hT
    have hTuniv : T = Finset.univ := by simpa using hT
    subst hTuniv
    simp [finTailSet]

lemma boundOn_embedNext_univ {p w₁ w₂ : ℕ} (L : Layer w₂ w₁)
    (hL : BoundOn L.W L.b {Finset.univ} 1) :
    BoundOn (embedNext p w₁ w₂ L).W (embedNext p w₁ w₂ L).b
      {Finset.univ} 1 := by
  refine boundOn_embedNext_tail_one (p := p) (prevS := {Finset.univ}) L ?_ hL
  · intro T hT
    have hTuniv : T = Finset.univ := by simpa using hT
    subst hTuniv
    simp [finTailSet]

end Layer

namespace Net

/-- Rescale the tail of a network after its first hidden layer.  Intermediate hidden
weights stay fixed, hidden biases acquire a factor `sqrt a`, and the final layer
acquires factors `sqrt a` on weights and `a` on the bias. -/
noncomputable def scaleUpdateTail : {n m : ℕ} → Net n m → ℝ → Net n m
  | _, _, .affine L, a => .affine (Layer.rescale (Real.sqrt a) a L)
  | _, _, .relu L rest, a =>
      .relu (Layer.rescale 1 (Real.sqrt a) L) (scaleUpdateTail rest a)

/-- The balanced-endpoint rescaling used for serial accumulation.  For a network with
a hidden layer, the first hidden layer is scaled by `sqrt a` in both weights and bias,
the tail is handled by `scaleUpdateTail`, and an affine network is simply scaled by `a`. -/
noncomputable def scaleUpdate : {n m : ℕ} → Net n m → ℝ → Net n m
  | _, _, .affine L, a => .affine (L.scale a)
  | _, _, .relu L rest, a =>
      .relu (Layer.rescale (Real.sqrt a) (Real.sqrt a) L) (scaleUpdateTail rest a)

lemma evalVec_scaleUpdateTail : {n m : ℕ} → (net : Net n m) → {a : ℝ} → 0 ≤ a →
    (x : Fin n → ℝ) →
    evalVec (scaleUpdateTail net a) (Real.sqrt a • x) = a • evalVec net x
  | _, _, .affine L, a, ha, x => by
      simp only [scaleUpdateTail, evalVec]
      rw [Layer.apply_rescale_smul L (Real.sqrt a) (Real.sqrt a) a
        (Real.mul_self_sqrt ha).symm x]
      rw [Real.mul_self_sqrt ha]
  | _, _, .relu L rest, a, ha, x => by
      have hsqrt0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
      have hstep : (L.rescale 1 (Real.sqrt a)).apply (Real.sqrt a • x) =
          Real.sqrt a • L.apply x := by
        simpa using Layer.apply_rescale_smul L (Real.sqrt a) 1 (Real.sqrt a) (by ring) x
      simp only [scaleUpdateTail, evalVec]
      rw [hstep, reluVec_smul _ hsqrt0]
      exact evalVec_scaleUpdateTail rest ha (reluVec (L.apply x))

lemma evalVec_scaleUpdate : {n m : ℕ} → (net : Net n m) → {a : ℝ} → 0 ≤ a →
    (x : Fin n → ℝ) → evalVec (scaleUpdate net a) x = a • evalVec net x
  | _, _, .affine L, a, _, x => by
      simp only [scaleUpdate, evalVec]
      exact Layer.apply_scale a L x
  | _, _, .relu L rest, a, ha, x => by
      have hsqrt0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
      have hstep : (L.rescale (Real.sqrt a) (Real.sqrt a)).apply x =
          Real.sqrt a • L.apply x := by
        change (L.scale (Real.sqrt a)).apply x = _
        rw [Layer.apply_scale]
      simp only [scaleUpdate, evalVec]
      rw [hstep, reluVec_smul _ hsqrt0]
      simpa using evalVec_scaleUpdateTail rest ha (reluVec (L.apply x))

lemma balancedTail_scaleUpdateTail {n m : ℕ} (net : Net n m)
    (prevS : Finset (Finset (Fin n))) (last a : ℝ) (ha : 0 < a) :
    BalancedTail net prevS last →
      BalancedTail (scaleUpdateTail net a) prevS (Real.sqrt a * last) := by
  intro h
  induction h with
  | affine L prev last hL =>
      have hsqrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      have hb := Layer.boundOn_rescale (Real.sqrt a) a hsqrt ha L.W L.b prev hL
      simpa [scaleUpdateTail, mul_comm] using
        BalancedTail.affine (L.rescale (Real.sqrt a) a) prev (Real.sqrt a * last) hb
  | relu L rest prev last hL hTail ih =>
      have hsqrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      have hb := Layer.boundOn_rescale 1 (Real.sqrt a) one_pos hsqrt L.W L.b prev hL
      have hb' : Layer.BoundOn (Layer.rescale 1 (Real.sqrt a) L).W
          (Layer.rescale 1 (Real.sqrt a) L).b prev 1 := by
        simpa using hb
      have hset : admissibleSets (Layer.rescale 1 (Real.sqrt a) L).W
          (Layer.rescale 1 (Real.sqrt a) L).b = admissibleSets L.W L.b := by
        simp only [Layer.rescale_W, Layer.rescale_b]
        exact Layer.admissibleSets_rescale 1 (Real.sqrt a) one_pos hsqrt L.W L.b
      have hTail' : BalancedTail (scaleUpdateTail rest a)
          (admissibleSets (Layer.rescale 1 (Real.sqrt a) L).W
            (Layer.rescale 1 (Real.sqrt a) L).b) (Real.sqrt a * last) := by
        rw [hset]
        exact ih
      simpa [scaleUpdateTail] using
        BalancedTail.relu (Layer.rescale 1 (Real.sqrt a) L) (scaleUpdateTail rest a)
          prev (Real.sqrt a * last) hb' hTail'

lemma balanced_scaleUpdate {n m : ℕ} (net : Net n m)
    (prev : Finset (Finset (Fin n))) (first last a : ℝ) (ha : 0 < a) :
    Balanced net prev first last →
      Balanced (scaleUpdate net a) prev
        (Real.sqrt a * first) (Real.sqrt a * last) := by
  intro h
  cases h with
  | relu L rest prev first last hL hTail =>
      have hsqrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      have hb := Layer.boundOn_rescale (Real.sqrt a) (Real.sqrt a) hsqrt hsqrt
        L.W L.b prev hL
      have hset : admissibleSets (Layer.rescale (Real.sqrt a) (Real.sqrt a) L).W
          (Layer.rescale (Real.sqrt a) (Real.sqrt a) L).b = admissibleSets L.W L.b := by
        simp only [Layer.rescale_W, Layer.rescale_b]
        exact Layer.admissibleSets_rescale (Real.sqrt a) (Real.sqrt a) hsqrt hsqrt L.W L.b
      have hTail' : BalancedTail (scaleUpdateTail rest a)
          (admissibleSets (Layer.rescale (Real.sqrt a) (Real.sqrt a) L).W
            (Layer.rescale (Real.sqrt a) (Real.sqrt a) L).b) (Real.sqrt a * last) := by
        rw [hset]
        exact balancedTail_scaleUpdateTail rest (admissibleSets L.W L.b) last a ha hTail
      simpa [scaleUpdate] using
        Balanced.relu (Layer.rescale (Real.sqrt a) (Real.sqrt a) L)
          (scaleUpdateTail rest a) prev (Real.sqrt a * first)
          (Real.sqrt a * last) hb hTail'

end Net

namespace Net

/-- Width of the activation vector immediately before the final affine layer. -/
noncomputable def tailWidth : {n m : ℕ} → Net n m → ℕ
  | n, _, .affine _ => n
  | _, _, .relu _ rest => tailWidth rest

/-- The final affine layer of a network. -/
noncomputable def finalLayer : {n m : ℕ} → (net : Net n m) → Layer m (tailWidth net)
  | _, _, .affine L => L
  | _, _, .relu _ rest => finalLayer rest

/-- The admissible family reaching the final affine layer. -/
noncomputable def finalPrev : {n m : ℕ} → (net : Net n m) →
    Finset (Finset (Fin n)) → Finset (Finset (Fin (tailWidth net)))
  | _, _, .affine _, prev => prev
  | _, _, .relu L rest, _ => finalPrev rest (admissibleSets L.W L.b)

@[simp] lemma tailWidth_affine {n m : ℕ} (L : Layer m n) :
    tailWidth (Net.affine L) = n := rfl

@[simp] lemma tailWidth_relu {n m k : ℕ} (L : Layer m n) (rest : Net m k) :
    tailWidth (Net.relu L rest) = tailWidth rest := rfl

@[simp] lemma finalLayer_affine {n m : ℕ} (L : Layer m n) :
    finalLayer (Net.affine L) = L := rfl

@[simp] lemma finalLayer_relu {n m k : ℕ} (L : Layer m n) (rest : Net m k) :
    finalLayer (Net.relu L rest) = finalLayer rest := rfl

@[simp] lemma finalPrev_affine {n m : ℕ} (L : Layer m n)
    (prev : Finset (Finset (Fin n))) :
    finalPrev (Net.affine L) prev = prev := rfl

@[simp] lemma finalPrev_relu {n m k : ℕ} (L : Layer m n) (rest : Net m k)
    (prev : Finset (Finset (Fin n))) :
    finalPrev (Net.relu L rest) prev = finalPrev rest (admissibleSets L.W L.b) := rfl

/-- Embed all hidden layers of a network after an arbitrary persistent prefix `P` of
coordinates.  The first layer of the network is embedded with `embedNext`, because the
caller has already supplied the prefix. -/
noncomputable def embedAfterFirst (P : ℕ) : {n m : ℕ} → (net : Net n m) →
    ActNet (P + n) (P + tailWidth net) :=
  Net.rec
    (motive := fun n m net => ActNet (P + n) (P + tailWidth net))
    (fun {n m : ℕ} (L : Layer m n) => by
      simpa [tailWidth] using ActNet.id (P + n))
    (fun {n m k : ℕ} (L : Layer m n) (rest : Net m k)
        (ih : ActNet (P + m) (P + tailWidth rest)) => by
      simpa [tailWidth] using
        ActNet.relu (Layer.embedNext P n m L) ih)

@[simp] lemma embedAfterFirst_affine (P n m : ℕ) (L : Layer m n) :
    embedAfterFirst P (Net.affine L) = ActNet.id (P + n) := by
  simp [embedAfterFirst]

@[simp] lemma embedAfterFirst_relu (P n m k : ℕ) (L : Layer m n) (rest : Net m k) :
    embedAfterFirst P (Net.relu L rest) =
      ActNet.relu (Layer.embedNext P n m L) (embedAfterFirst P rest) := by
  simp [embedAfterFirst]

lemma reluVec_finConcat {m n : ℕ} (v : Fin m → ℝ) (w : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i) :
    reluVec (Layer.finConcat v w) = Layer.finConcat v (reluVec w) := by
  ext i
  cases hi : finSumFinEquiv.symm i with
  | inl j =>
      have hi' : i = finSumFinEquiv (Sum.inl j) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      simp only [reluVec, Layer.finConcat, Equiv.symm_apply_apply]
      rw [max_eq_left (hv j)]
  | inr k =>
      have hi' : i = finSumFinEquiv (Sum.inr k) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      simp only [reluVec, Layer.finConcat, Equiv.symm_apply_apply]

lemma finalLayer_eval_embedAfterFirst (P : ℕ) :
    {n m : ℕ} → (net : Net n m) → (state : Fin (P + n) → ℝ) →
      (∀ i, 0 ≤ state i) →
      (finalLayer net).apply
          (Layer.tailPart P (tailWidth net)
            (ActNet.evalVec (embedAfterFirst P net) state)) =
        Net.evalVec net (Layer.tailPart P n state) :=
  Net.rec
    (motive := fun n m net => ∀ state : Fin (P + n) → ℝ, (∀ i, 0 ≤ state i) →
      (finalLayer net).apply
          (Layer.tailPart P (tailWidth net)
            (ActNet.evalVec (embedAfterFirst P net) state)) =
        Net.evalVec net (Layer.tailPart P n state))
    (fun {n m : ℕ} (L : Layer m n) => by
      intro state hstate
      simp [embedAfterFirst, tailWidth, finalLayer, evalVec])
    (fun {n m k : ℕ} (L : Layer m n) (rest : Net m k)
        (ih : ∀ state : Fin (P + m) → ℝ, (∀ i, 0 ≤ state i) →
          (finalLayer rest).apply
              (Layer.tailPart P (tailWidth rest)
                (ActNet.evalVec (embedAfterFirst P rest) state)) =
            Net.evalVec rest (Layer.tailPart P m state)) => by
      intro state hstate
      let y : Fin (P + m) → ℝ := reluVec ((Layer.embedNext P n m L).apply state)
      have hy_nonneg : ∀ i, 0 ≤ y i := fun i => le_max_right _ _
      have hy_eq : y = Layer.finConcat (Layer.headPart P n state)
          (reluVec (L.apply (Layer.tailPart P n state))) := by
        dsimp [y]
        rw [Layer.embedNext_apply]
        exact reluVec_finConcat (Layer.headPart P n state)
          (L.apply (Layer.tailPart P n state))
          (fun i => hstate (Fin.castAdd n i))
      have htail_y : Layer.tailPart P m y =
          reluVec (L.apply (Layer.tailPart P n state)) := by
        rw [hy_eq]
        funext i
        simp [Layer.tailPart, Layer.finConcat]
      change (finalLayer rest).apply
          (Layer.tailPart P (tailWidth rest)
            (ActNet.evalVec (embedAfterFirst P rest) y)) =
        Net.evalVec rest (reluVec (L.apply (Layer.tailPart P n state)))
      rw [ih y hy_nonneg, htail_y])

lemma headPart_embedAfterFirst (P : ℕ) :
    {n m : ℕ} → (net : Net n m) → (state : Fin (P + n) → ℝ) →
      (∀ i, 0 ≤ state i) →
      Layer.headPart P (tailWidth net)
          (ActNet.evalVec (embedAfterFirst P net) state) =
        Layer.headPart P n state :=
  Net.rec
    (motive := fun n m net => ∀ state : Fin (P + n) → ℝ, (∀ i, 0 ≤ state i) →
      Layer.headPart P (tailWidth net)
          (ActNet.evalVec (embedAfterFirst P net) state) =
        Layer.headPart P n state)
    (fun {n m : ℕ} (L : Layer m n) => by
      intro state hstate
      simp [embedAfterFirst, tailWidth, ActNet.evalVec, Layer.headPart])
    (fun {n m k : ℕ} (L : Layer m n) (rest : Net m k)
        (ih : ∀ state : Fin (P + m) → ℝ, (∀ i, 0 ≤ state i) →
          Layer.headPart P (tailWidth rest)
              (ActNet.evalVec (embedAfterFirst P rest) state) =
            Layer.headPart P m state) => by
      intro state hstate
      let y : Fin (P + m) → ℝ := reluVec ((Layer.embedNext P n m L).apply state)
      have hy_nonneg : ∀ i, 0 ≤ y i := fun i => le_max_right _ _
      have hy_head : Layer.headPart P m y = Layer.headPart P n state := by
        have hy_eq : y = Layer.finConcat (Layer.headPart P n state)
            (reluVec (L.apply (Layer.tailPart P n state))) := by
          dsimp [y]
          rw [Layer.embedNext_apply]
          exact reluVec_finConcat (Layer.headPart P n state)
            (L.apply (Layer.tailPart P n state))
            (fun i => hstate (Fin.castAdd n i))
        rw [hy_eq]
        funext i
        simp [Layer.headPart, Layer.finConcat]
      change Layer.headPart P (tailWidth rest)
          (ActNet.evalVec (embedAfterFirst P rest) y) = Layer.headPart P n state
      rw [ih y hy_nonneg, hy_head])

lemma tailPrev_embedAfterFirst_map (P : ℕ) :
    {n m : ℕ} → (net : Net n m) →
      ∀ {prevS : Finset (Finset (Fin n))}
        {prevE : Finset (Finset (Fin (P + n)))},
      (∀ T ∈ prevE, finTailSet P n T ∈ prevS) →
      ∀ T ∈ ActNet.tailPrev (embedAfterFirst P net) prevE,
        finTailSet P (tailWidth net) T ∈ finalPrev net prevS :=
  Net.rec
    (motive := fun n m net => ∀ {prevS : Finset (Finset (Fin n))}
        {prevE : Finset (Finset (Fin (P + n)))},
        (∀ T ∈ prevE, finTailSet P n T ∈ prevS) →
        ∀ T ∈ ActNet.tailPrev (embedAfterFirst P net) prevE,
          finTailSet P (tailWidth net) T ∈ finalPrev net prevS)
    (fun {n m : ℕ} (L : Layer m n) => by
      intro prevS prevE htail T hT
      simpa [embedAfterFirst, tailWidth, finalPrev, ActNet.tailPrev] using htail T hT)
    (fun {n m k : ℕ} (L : Layer m n) (rest : Net m k)
        (ih : ∀ {prevS : Finset (Finset (Fin m))}
          {prevE : Finset (Finset (Fin (P + m)))},
          (∀ T ∈ prevE, finTailSet P m T ∈ prevS) →
          ∀ T ∈ ActNet.tailPrev (embedAfterFirst P rest) prevE,
            finTailSet P (tailWidth rest) T ∈ finalPrev rest prevS) => by
      intro prevS prevE htail T hT
      have htail' : ∀ S ∈ admissibleSets (Layer.embedNext P n m L).W
          (Layer.embedNext P n m L).b,
          finTailSet P m S ∈ admissibleSets L.W L.b := by
        intro S hS
        have hSad : Admissible (Layer.embedNext P n m L).W
            (Layer.embedNext P n m L).b S := by
          simpa [admissibleSets] using hS
        simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Layer.embedNext_admissible_tail L hSad
      exact ih htail' T (by
        simpa [embedAfterFirst, ActNet.tailPrev] using hT))

lemma balancedTail_finalBound {n m : ℕ} {net : Net n m}
    {prevS : Finset (Finset (Fin n))} {last : ℝ}
    (h : BalancedTail net prevS last) :
    Layer.BoundOn (finalLayer net).W (finalLayer net).b
      (finalPrev net prevS) last := by
  induction h with
  | affine L prev last hL => simpa [finalLayer, finalPrev] using hL
  | relu L rest prev last hL hTail ih => simpa [finalLayer, finalPrev] using ih

lemma hiddenProd_embedAfterFirst_le_one (P : ℕ) :
    {n m : ℕ} → (net : Net n m) →
      ∀ {prevS : Finset (Finset (Fin n))}
        {prevE : Finset (Finset (Fin (P + n)))} {last : ℝ},
      BalancedTail net prevS last →
      (∀ T ∈ prevE, finTailSet P n T ∈ prevS) →
      (hprevE : prevE.Nonempty) →
      ActNet.hiddenProd (embedAfterFirst P net) prevE hprevE ≤ 1 :=
  Net.rec
    (motive := fun n m net => ∀
      {prevS : Finset (Finset (Fin n))}
      {prevE : Finset (Finset (Fin (P + n)))} {last : ℝ},
      BalancedTail net prevS last →
      (∀ T ∈ prevE, finTailSet P n T ∈ prevS) →
      (hprevE : prevE.Nonempty) →
      ActNet.hiddenProd (embedAfterFirst P net) prevE hprevE ≤ 1)
    (fun {n m : ℕ} (L : Layer m n) => by
      intro prevS prevE last hTail htail hprevE
      cases hTail with
      | affine _ _ _ _ => simp [embedAfterFirst, ActNet.hiddenProd])
    (fun {n m k : ℕ} (L : Layer m n) (rest : Net m k)
        (ih : ∀ {prevS : Finset (Finset (Fin m))}
          {prevE : Finset (Finset (Fin (P + m)))} {last : ℝ},
          BalancedTail rest prevS last →
          (∀ T ∈ prevE, finTailSet P m T ∈ prevS) →
          (hprevE : prevE.Nonempty) →
          ActNet.hiddenProd (embedAfterFirst P rest) prevE hprevE ≤ 1) =>
      by
      intro prevS prevE last hTail htail hprevE
      cases hTail with
      | relu L0 rest0 prev last0 hL hTailRest =>
          have hBound : Layer.BoundOn (Layer.embedNext P n m L).W
              (Layer.embedNext P n m L).b prevE 1 :=
            Layer.boundOn_embedNext_tail_one (p := P) L htail hL
          have hfac : layerFactor (Layer.embedNext P n m L).W
              (Layer.embedNext P n m L).b prevE hprevE ≤ 1 :=
            Layer.layerFactor_le_of_boundOn _ _ prevE prevE hprevE subset_rfl hBound
          have htail' : ∀ S ∈ admissibleSets (Layer.embedNext P n m L).W
              (Layer.embedNext P n m L).b,
              finTailSet P m S ∈ admissibleSets L.W L.b := by
            intro S hS
            have hSad : Admissible (Layer.embedNext P n m L).W
                (Layer.embedNext P n m L).b S := by
              simpa [admissibleSets] using hS
            simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Layer.embedNext_admissible_tail L hSad
          have hrec := ih hTailRest htail' (admissibleSets_nonempty _ _)
          have hrec0 : 0 ≤ ActNet.hiddenProd (embedAfterFirst P rest)
              (admissibleSets (Layer.embedNext P n m L).W
                (Layer.embedNext P n m L).b) (admissibleSets_nonempty _ _) :=
            ActNet.hiddenProd_nonneg _ _ _
          have hmul := mul_le_mul hfac hrec hrec0 (by norm_num : (0 : ℝ) ≤ 1)
          simpa [embedAfterFirst, ActNet.hiddenProd] using hmul)

/-- The first layer produced by endpoint balancing when the input network is nonconstant. -/
noncomputable def balancedReluFirst {d m : ℕ} (L : Layer m d) (_rest : Net m 1)
    (first : ℝ) : Layer m d :=
  let hprev := singleton_univ_nonempty d
  let c := first / layerFactor L.W L.b {Finset.univ} hprev
  L.rescale c (1 * c)

/-- The tail (all layers after the first hidden layer) produced by endpoint balancing. -/
noncomputable def balancedReluTail {d m : ℕ} (L : Layer m d) (rest : Net m 1)
    (first : ℝ) : Net m 1 :=
  let hprev := singleton_univ_nonempty d
  let c := first / layerFactor L.W L.b {Finset.univ} hprev
  let last := ssnpp (Net.relu L rest) / first
  balanceAux rest (admissibleSets L.W L.b) (admissibleSets_nonempty _ _) 1 last (1 * c)

lemma balance_relu_eq {d m : ℕ} (L : Layer m d) (rest : Net m 1) (first : ℝ) :
    balance (Net.relu L rest) first =
      Net.relu (balancedReluFirst L rest first) (balancedReluTail L rest first) := by
  simp [balance, balanceAux, balancedReluFirst, balancedReluTail]

lemma depth_balanceAux {n m : ℕ} (net : Net n m) :
    ∀ (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) (cur last sPrev : ℝ),
      (balanceAux net prev hprev cur last sPrev).depth = net.depth := by
  induction net with
  | affine L =>
      intro prev hprev cur last sPrev
      rfl
  | relu L rest ih =>
      intro prev hprev cur last sPrev
      simp [balanceAux, Net.depth, ih]

lemma width_balanceAux {n m : ℕ} (net : Net n m) :
    ∀ (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) (cur last sPrev : ℝ),
      (balanceAux net prev hprev cur last sPrev).width = net.width := by
  induction net with
  | affine L =>
      intro prev hprev cur last sPrev
      rfl
  | relu L rest ih =>
      intro prev hprev cur last sPrev
      simp [balanceAux, Net.width, ih]

lemma depth_balancedReluTail {d m : ℕ} (L : Layer m d) (rest : Net m 1) (first : ℝ) :
    (balancedReluTail L rest first).depth = rest.depth := by
  simp [balancedReluTail, depth_balanceAux]

lemma width_balancedReluTail {d m : ℕ} (L : Layer m d) (rest : Net m 1) (first : ℝ) :
    (balancedReluTail L rest first).width = rest.width := by
  simp [balancedReluTail, width_balanceAux]

lemma depth_scaleUpdateTail {n m : ℕ} (net : Net n m) (a : ℝ) :
    (scaleUpdateTail net a).depth = net.depth := by
  induction net with
  | affine L => rfl
  | relu L rest ih => simp [scaleUpdateTail, Net.depth, ih]

lemma width_scaleUpdateTail {n m : ℕ} (net : Net n m) (a : ℝ) :
    (scaleUpdateTail net a).width = net.width := by
  induction net with
  | affine L => rfl
  | relu L rest ih => simp [scaleUpdateTail, Net.width, ih]

lemma depth_embedAfterFirst (P : ℕ) : {n m : ℕ} → (net : Net n m) →
    (embedAfterFirst P net).depth = net.depth
  | _, _, .affine L => by
      rw [embedAfterFirst_affine]
      simp [ActNet.depth, Net.depth]
  | _, _, .relu L rest => by
      rw [embedAfterFirst_relu]
      simp only [ActNet.depth, Net.depth]
      rw [depth_embedAfterFirst P rest]

lemma width_embedAfterFirst_le (P : ℕ) : {n m : ℕ} → (net : Net n m) →
    ActNet.width (embedAfterFirst P net) ≤ P + net.width
  | _, _, .affine L => by
      rw [embedAfterFirst_affine]
      simp [ActNet.width, Net.width]
  | n, k, .relu (m := m) L rest => by
      have h := width_embedAfterFirst_le P rest
      rw [embedAfterFirst_relu]
      change max (P + n) (ActNet.width (embedAfterFirst P rest)) ≤
        P + max n rest.width
      exact max_le (Nat.add_le_add_left (le_max_left n rest.width) P)
        (h.trans (Nat.add_le_add_left (le_max_right n rest.width) P))

end Net

/-- The activation network that adds `a` times a scalar network to accumulator `acc` of a
persistent state `(prefix, x)` of total width `q + d`.  Nonconstant networks are first
endpoint-balanced at parameter `Γ` and then endpoint-rescaled by `a`. -/
noncomputable def serialIdAct (q d : ℕ) (acc : Fin (q + d)) : ActNet (q + d) (q + d) :=
  ActNet.start (Layer.mergeTailAcc q d acc (⟨0, 0⟩ : Layer 1 d))

noncomputable def serialUpdateAct (q d : ℕ) (acc : Fin (q + d)) (a Γ : ℝ) :
    (net : Net d 1) → ActNet (q + d) (q + d)
  | net =>
      if a = 0 then serialIdAct q d acc
      else
        match net with
        | .affine L => ActNet.start (Layer.mergeTailAcc q d acc (L.scale a))
        | .relu (m := m) L rest =>
            let first := Real.sqrt Γ
            let Lb := Net.balancedReluFirst L rest first
            let restb := Net.balancedReluTail L rest first
            let L1 := Layer.rescale (Real.sqrt a) (Real.sqrt a) Lb
            let rest1 := Net.scaleUpdateTail restb a
            let hidden := ActNet.relu (Layer.embedFirst q d m L1)
              (Net.embedAfterFirst (q + d) rest1)
            ActNet.append hidden
              (Layer.mergeAcc (q + d) (Net.tailWidth rest1) acc (Net.finalLayer rest1))

noncomputable def serialUpdateReluAct (q d m : ℕ) (acc : Fin (q + d)) (a Γ : ℝ)
    (L : Layer m d) (rest : Net m 1) : ActNet (q + d) (q + d) :=
  let first := Real.sqrt Γ
  let Lb := Net.balancedReluFirst L rest first
  let restb := Net.balancedReluTail L rest first
  let L1 := Layer.rescale (Real.sqrt a) (Real.sqrt a) Lb
  let rest1 := Net.scaleUpdateTail restb a
  let hidden := ActNet.relu (Layer.embedFirst q d m L1)
    (Net.embedAfterFirst (q + d) rest1)
  ActNet.append hidden
    (Layer.mergeAcc (q + d) (Net.tailWidth rest1) acc (Net.finalLayer rest1))

lemma serialUpdateAct_affine_eq (q d : ℕ) (acc : Fin (q + d)) (a Γ : ℝ)
    (L : Layer 1 d) (ha0 : a ≠ 0) :
    serialUpdateAct q d acc a Γ (Net.affine L) =
      ActNet.start (Layer.mergeTailAcc q d acc (L.scale a)) := by
  simp [serialUpdateAct, ha0]

lemma serialUpdateAct_relu_eq (q d m : ℕ) (acc : Fin (q + d)) (a Γ : ℝ)
    (L : Layer m d) (rest : Net m 1) (ha0 : a ≠ 0) :
    serialUpdateAct q d acc a Γ (Net.relu L rest) =
      serialUpdateReluAct q d m acc a Γ L rest := by
  simp only [serialUpdateAct, if_neg ha0]
  rfl

lemma mergeTailAcc_zero_eq_id (q d : ℕ) (acc : Fin (q + d)) :
    Layer.mergeTailAcc q d acc (⟨0, 0⟩ : Layer 1 d) = Layer.id (q + d) := by
  refine congrArg₂ Layer.mk ?_ ?_
  · ext i j
    simp [Layer.id, Matrix.one_apply, eq_comm]
  · funext i
    simp [Layer.id]

lemma serialIdAct_eval (q d : ℕ) (acc : Fin (q + d)) (state : Fin (q + d) → ℝ)
    (hstate : ∀ i, 0 ≤ state i) :
    ActNet.evalVec (serialIdAct q d acc) state = state := by
  simp only [serialIdAct, ActNet.evalVec, ActNet.start, mergeTailAcc_zero_eq_id,
    Layer.apply_id]
  funext i
  simp [reluVec, hstate i]

lemma serialIdAct_hiddenProd (q d : ℕ) (acc : Fin (q + d)) :
    ActNet.hiddenProd (serialIdAct q d acc) {Finset.univ}
      (singleton_univ_nonempty (q + d)) ≤ 1 := by
  simp only [serialIdAct, ActNet.hiddenProd, ActNet.start, mergeTailAcc_zero_eq_id]
  simpa using Layer.layerFactor_id_le_one (q + d) {Finset.univ}
    (singleton_univ_nonempty (q + d))

lemma serialIdAct_depth (q d : ℕ) (acc : Fin (q + d)) :
    ActNet.depth (serialIdAct q d acc) = 1 := rfl

lemma serialIdAct_width (q d : ℕ) (acc : Fin (q + d)) :
    ActNet.width (serialIdAct q d acc) = q + d := by
  simp [serialIdAct, ActNet.start, ActNet.width, Layer.id]

lemma scaled_balance_relu_eval {d m : ℕ} (L : Layer m d) (rest : Net m 1)
    (a Γ : ℝ) (ha : 0 ≤ a) (hΓ : 0 < Γ)
    (hpos : 0 < Net.ssnpp (Net.relu L rest)) (x : Fin d → ℝ) :
    Net.evalVec
        (Net.relu
          (Layer.rescale (Real.sqrt a) (Real.sqrt a)
            (Net.balancedReluFirst L rest (Real.sqrt Γ)))
          (Net.scaleUpdateTail (Net.balancedReluTail L rest (Real.sqrt Γ)) a)) x =
      a • Net.evalVec (Net.relu L rest) x := by
  let bal := Net.balance (Net.relu L rest) (Real.sqrt Γ)
  have hbal : bal = Net.relu (Net.balancedReluFirst L rest (Real.sqrt Γ))
      (Net.balancedReluTail L rest (Real.sqrt Γ)) := by
    simpa [bal] using Net.balance_relu_eq L rest (Real.sqrt Γ)
  have hscale : Net.scaleUpdate bal a =
      Net.relu
        (Layer.rescale (Real.sqrt a) (Real.sqrt a)
          (Net.balancedReluFirst L rest (Real.sqrt Γ)))
        (Net.scaleUpdateTail (Net.balancedReluTail L rest (Real.sqrt Γ)) a) := by
    rw [hbal]
    rfl
  rw [← hscale]
  rw [Net.evalVec_scaleUpdate _ ha]
  congr 1
  simpa [bal] using congrFun
    (Net.evalVec_balance (Net.relu L rest) (Real.sqrt Γ)
      (Real.sqrt_pos.mpr hΓ) hpos) x

lemma serialHidden_head (q d m : ℕ) (L1 : Layer m d) (rest1 : Net m 1)
    (acc : Fin (q + d)) (state : Fin (q + d) → ℝ) (hstate : ∀ i, 0 ≤ state i) :
    Layer.headPart (q + d) (Net.tailWidth rest1)
        (ActNet.evalVec
          (ActNet.relu (Layer.embedFirst q d m L1)
            (Net.embedAfterFirst (q + d) rest1))
          state) = state := by
  simp only [ActNet.evalVec_relu]
  let y : Fin (q + d + m) → ℝ :=
    reluVec ((Layer.embedFirst q d m L1).apply state)
  have hy_nonneg : ∀ i, 0 ≤ y i := fun i => le_max_right _ _
  have hhead := Net.headPart_embedAfterFirst (P := q + d) rest1 y hy_nonneg
  have hy : y = Layer.finConcat state
      (reluVec (L1.apply (Layer.tailPart q d state))) := by
    dsimp [y]
    rw [Layer.embedFirst_apply]
    rw [Net.reluVec_finConcat]
    exact hstate
  have hy_head : Layer.headPart (q + d) m y = state := by
    rw [hy]
    funext i
    simp [Layer.headPart, Layer.finConcat]
  simpa [y, hy_head] using hhead

lemma serialHidden_final (q d m : ℕ) (L1 : Layer m d) (rest1 : Net m 1)
    (acc : Fin (q + d)) (state : Fin (q + d) → ℝ) (hstate : ∀ i, 0 ≤ state i) :
    (Net.finalLayer rest1).apply
        (Layer.tailPart (q + d) (Net.tailWidth rest1)
          (ActNet.evalVec
            (ActNet.relu (Layer.embedFirst q d m L1)
              (Net.embedAfterFirst (q + d) rest1))
            state)) 0 =
      (Net.evalVec (Net.relu L1 rest1) (Layer.tailPart q d state)) 0 := by
  simp only [ActNet.evalVec_relu]
  let y : Fin (q + d + m) → ℝ :=
    reluVec ((Layer.embedFirst q d m L1).apply state)
  have hy_nonneg : ∀ i, 0 ≤ y i := fun i => le_max_right _ _
  have hfinal := Net.finalLayer_eval_embedAfterFirst (P := q + d) rest1 y hy_nonneg
  have hy : y = Layer.finConcat state
      (reluVec (L1.apply (Layer.tailPart q d state))) := by
    dsimp [y]
    rw [Layer.embedFirst_apply]
    rw [Net.reluVec_finConcat]
    exact hstate
  have hy_tail : Layer.tailPart (q + d) m y =
      reluVec (L1.apply (Layer.tailPart q d state)) := by
    rw [hy]
    funext i
    simp [Layer.tailPart, Layer.finConcat]
  rw [hfinal, hy_tail]
  rfl

lemma serialUpdateAct_eval_affine (q d : ℕ) (acc : Fin (q + d)) (a Γ : ℝ)
    (L : Layer 1 d) (state : Fin (q + d) → ℝ)
    (hstate : ∀ i, 0 ≤ state i)
    (hout : 0 ≤ state acc + a * (L.apply (Layer.tailPart q d state)) 0) :
    ActNet.evalVec (serialUpdateAct q d acc a Γ (Net.affine L)) state =
      Function.update state acc
        (state acc + a * Net.evalVec (Net.affine L) (Layer.tailPart q d state) 0) := by
  by_cases ha0 : a = 0
  · subst a
    have hid := serialIdAct_eval q d acc state hstate
    simpa [serialUpdateAct, hid] using hid
  have hpoint : ∀ i, 0 ≤ (Function.update state acc
      (state acc + a * (L.apply (Layer.tailPart q d state)) 0)) i := by
    intro i
    by_cases hi : i = acc
    · subst i
      simpa [Function.update] using hout
    · simp [Function.update, hi, hstate i]
  have happly : (Layer.mergeTailAcc q d acc (L.scale a)).apply state =
      Function.update state acc
        (state acc + a * (L.apply (Layer.tailPart q d state)) 0) := by
    rw [Layer.mergeTailAcc_apply]
    funext i
    by_cases hi : i = acc
    · subst i
      simp [Function.update, Layer.apply, Pi.smul_apply, Matrix.smul_mulVec]
      ring
    · simp [Function.update, hi]
  simp only [serialUpdateAct, if_neg ha0, ActNet.evalVec, ActNet.start, Net.evalVec]
  rw [happly]
  funext i
  simp only [reluVec]
  rw [max_eq_left (hpoint i)]

lemma serialUpdateAct_eval_relu (q d m : ℕ) (acc : Fin (q + d)) (a Γ : ℝ)
    (L : Layer m d) (rest : Net m 1) (state : Fin (q + d) → ℝ)
    (ha : 0 ≤ a) (hΓ : 0 < Γ) (hpos : 0 < Net.ssnpp (Net.relu L rest))
    (hstate : ∀ i, 0 ≤ state i)
    (hout : 0 ≤ state acc + a * Net.evalVec (Net.relu L rest)
      (Layer.tailPart q d state) 0) :
    ActNet.evalVec (serialUpdateAct q d acc a Γ (Net.relu L rest)) state =
      Function.update state acc
        (state acc + a * Net.evalVec (Net.relu L rest)
          (Layer.tailPart q d state) 0) := by
  by_cases ha0 : a = 0
  · subst a
    have hid := serialIdAct_eval q d acc state hstate
    simpa [serialUpdateAct, hid] using hid
  let L1 : Layer m d := Layer.rescale (Real.sqrt a) (Real.sqrt a)
    (Net.balancedReluFirst L rest (Real.sqrt Γ))
  let rest1 : Net m 1 := Net.scaleUpdateTail
    (Net.balancedReluTail L rest (Real.sqrt Γ)) a
  let hidden : ActNet (q + d) (q + d + Net.tailWidth rest1) :=
    ActNet.relu (Layer.embedFirst q d m L1) (Net.embedAfterFirst (q + d) rest1)
  let merge : Layer (q + d) (q + d + Net.tailWidth rest1) :=
    Layer.mergeAcc (q + d) (Net.tailWidth rest1) acc (Net.finalLayer rest1)
  have hser : serialUpdateAct q d acc a Γ (Net.relu L rest) =
      ActNet.append hidden merge := by
    simp only [serialUpdateAct, if_neg ha0]
    rfl
  let x : Fin (q + d + Net.tailWidth rest1) → ℝ := ActNet.evalVec hidden state
  have hx := serialHidden_head q d m L1 rest1 acc state hstate
  have hf := serialHidden_final q d m L1 rest1 acc state hstate
  have hscaled := scaled_balance_relu_eval L rest a Γ ha hΓ hpos
    (Layer.tailPart q d state)
  have hscalar : (Net.finalLayer rest1).apply
      (Layer.tailPart (q + d) (Net.tailWidth rest1) x) 0 =
      a * Net.evalVec (Net.relu L rest) (Layer.tailPart q d state) 0 := by
    have hf' : (Net.finalLayer rest1).apply
        (Layer.tailPart (q + d) (Net.tailWidth rest1) x) 0 =
        (Net.evalVec (Net.relu L1 rest1) (Layer.tailPart q d state)) 0 := by
      simpa [x, hidden] using hf
    rw [hf']
    have hs := congrFun hscaled 0
    simpa [L1, rest1, Pi.smul_apply] using hs
  have hmerge_apply : merge.apply x =
      Function.update state acc
        (state acc + a * Net.evalVec (Net.relu L rest)
          (Layer.tailPart q d state) 0) := by
    rw [Layer.mergeAcc_apply]
    funext i
    have hxhead : Layer.headPart (q + d) (Net.tailWidth rest1) x =
        state := by
      simpa [x, hidden] using hx
    by_cases hi : i = acc
    · subst i
      simp only [Function.update_self, if_true]
      rw [hxhead, hscalar]
    · simp only [hi, if_false, add_zero, Function.update_of_ne hi]
      have := congrFun hxhead i
      simpa [Layer.headPart] using this
  have hpoint : ∀ i, 0 ≤ (Function.update state acc
      (state acc + a * Net.evalVec (Net.relu L rest)
        (Layer.tailPart q d state) 0)) i := by
    intro i
    by_cases hi : i = acc
    · subst i
      simpa [Function.update] using hout
    · simp [Function.update, hi, hstate i]
  rw [hser]
  simp only [ActNet.evalVec_append]
  rw [hmerge_apply]
  funext i
  simp only [reluVec]
  rw [max_eq_left (hpoint i)]

lemma serialUpdateAct_hiddenProd_affine_le (q d : ℕ) (acc : Fin (q + d))
    (a Γ : ℝ) (L : Layer 1 d) (ha : 0 ≤ a)
    (hss : Net.ssnpp (Net.affine L) ≤ Γ) :
    ActNet.hiddenProd (serialUpdateAct q d acc a Γ (Net.affine L)) {Finset.univ}
      (singleton_univ_nonempty (q + d)) ≤ 1 + a * Γ := by
  by_cases ha0 : a = 0
  · subst a
    have h := serialIdAct_hiddenProd q d acc
    simpa [serialUpdateAct, h] using h
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hLfac : layerFactor L.W L.b {Finset.univ} (singleton_univ_nonempty d) ≤ Γ := by
    simpa [Net.ssnpp, Net.ssnppAux] using hss
  have hLbound : Layer.BoundOn L.W L.b {Finset.univ} Γ := by
    intro S T hS hT
    exact (Layer.boundOn_layerFactor L.W L.b {Finset.univ}
      (singleton_univ_nonempty d) S T hS hT).trans hLfac
  have hres : Layer.BoundOn (L.scale a).W (L.scale a).b {Finset.univ} (a * Γ) := by
    simpa [Layer.scale, Layer.scale_eq_rescale] using
      Layer.boundOn_rescale a a hapos hapos L.W L.b {Finset.univ} hLbound
  have hQ : Admissible (L.scale a).W (L.scale a).b Finset.univ := by
    intro i _ j _ hij
    exact False.elim (hij (Subsingleton.elim i j))
  have hfullL : Layer.FullBound (L.scale a).W (a * Γ) := by
    have h := Layer.fullBound_rowMask_of_boundOn_univ
      (Q := (Finset.univ : Finset (Fin 1))) hQ hres
    simpa only [Layer.rowMask_univ] using h
  have hfullMerge : Layer.FullBound
      (Layer.mergeTailAcc q d acc (L.scale a)).W (1 + a * Γ) :=
    Layer.fullBound_mergeTailAcc acc (L.scale a) hfullL
  have hboundMerge : Layer.BoundOn
      (Layer.mergeTailAcc q d acc (L.scale a)).W
      (Layer.mergeTailAcc q d acc (L.scale a)).b {Finset.univ} (1 + a * Γ) :=
    Layer.boundOn_of_bound (Layer.fullBound_to_bound hfullMerge _) _
  have hfac := Layer.layerFactor_le_of_boundOn
    (Layer.mergeTailAcc q d acc (L.scale a)).W
    (Layer.mergeTailAcc q d acc (L.scale a)).b {Finset.univ} {Finset.univ}
    (singleton_univ_nonempty (q + d)) subset_rfl hboundMerge
  simpa [serialUpdateAct, if_neg ha0, ActNet.hiddenProd, ActNet.start] using hfac

lemma balanced_relu_first_bound {d m : ℕ} {L : Layer m d} {rest : Net m 1}
    {prev : Finset (Finset (Fin d))} {first last : ℝ}
    (h : Net.Balanced (Net.relu L rest) prev first last) :
    Layer.BoundOn L.W L.b prev first := by
  cases h with
  | relu _ _ _ _ _ hL _ => exact hL

lemma balanced_relu_tail_bound {d m : ℕ} {L : Layer m d} {rest : Net m 1}
    {prev : Finset (Finset (Fin d))} {first last : ℝ}
    (h : Net.Balanced (Net.relu L rest) prev first last) :
    Net.BalancedTail rest (admissibleSets L.W L.b) last := by
  cases h with
  | relu _ _ _ _ _ _ hTail => exact hTail

lemma serialUpdateAct_hiddenProd_relu_le (q d m : ℕ) (acc : Fin (q + d))
    (a Γ : ℝ) (L : Layer m d) (rest : Net m 1)
    (ha : 0 < a) (hΓ : 0 < Γ) (hpos : 0 < Net.ssnpp (Net.relu L rest))
    (hss : Net.ssnpp (Net.relu L rest) ≤ Γ) :
    ActNet.hiddenProd (serialUpdateAct q d acc a Γ (Net.relu L rest)) {Finset.univ}
      (singleton_univ_nonempty (q + d)) ≤ 1 + a * Γ := by
  let first : ℝ := Real.sqrt Γ
  let Lb : Layer m d := Net.balancedReluFirst L rest first
  let restb : Net m 1 := Net.balancedReluTail L rest first
  let last : ℝ := Net.ssnpp (Net.relu L rest) / first
  let L1 : Layer m d := Layer.rescale (Real.sqrt a) (Real.sqrt a) Lb
  let rest1 : Net m 1 := Net.scaleUpdateTail restb a
  let hidden : ActNet (q + d) (q + d + Net.tailWidth rest1) :=
    ActNet.relu (Layer.embedFirst q d m L1) (Net.embedAfterFirst (q + d) rest1)
  let merge : Layer (q + d) (q + d + Net.tailWidth rest1) :=
    Layer.mergeAcc (q + d) (Net.tailWidth rest1) acc (Net.finalLayer rest1)
  have hser : serialUpdateAct q d acc a Γ (Net.relu L rest) =
      ActNet.append hidden merge := by
    simp only [serialUpdateAct, if_neg (ne_of_gt ha)]
    rfl
  have hfirst_pos : 0 < first := Real.sqrt_pos.mpr hΓ
  have hbal : Net.balance (Net.relu L rest) first = Net.relu Lb restb := by
    simpa [Lb, restb, first] using Net.balance_relu_eq L rest (Real.sqrt Γ)
  have hcertBal : Net.Balanced (Net.relu Lb restb) {Finset.univ} first
      (Net.ssnpp (Net.relu L rest) / first) := by
    rw [← hbal]
    exact Net.balance_relu_balanced L rest first hfirst_pos hpos
  have hscaleCert := Net.balanced_scaleUpdate (Net.relu Lb restb) {Finset.univ}
    first last a ha hcertBal
  have hcert : Net.Balanced (Net.relu L1 rest1) {Finset.univ}
      (Real.sqrt a * first) (Real.sqrt a * last) := by
    simpa [Net.scaleUpdate, L1, rest1] using hscaleCert
  have hL1 : Layer.BoundOn L1.W L1.b {Finset.univ} (Real.sqrt a * first) :=
    balanced_relu_first_bound hcert
  have hTail : Net.BalancedTail rest1 (admissibleSets L1.W L1.b)
      (Real.sqrt a * last) := balanced_relu_tail_bound hcert
  have hfirst_nonneg : 0 ≤ Real.sqrt a * first :=
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg Γ)
  have hEmbedBound := Layer.boundOn_embedFirst_univ (q := q) (d := d) (w := m)
    (L := L1) hL1 hfirst_nonneg
  have hEmbedFacRaw : layerFactor (Layer.embedFirst q d m L1).W
      (Layer.embedFirst q d m L1).b {Finset.univ}
      (singleton_univ_nonempty (q + d)) ≤ Real.sqrt (1 + (Real.sqrt a * first) ^ 2) :=
    Layer.layerFactor_le_of_boundOn _ _ {Finset.univ} {Finset.univ}
      (singleton_univ_nonempty (q + d)) subset_rfl hEmbedBound
  have hfirst_sq : (Real.sqrt a * first) ^ 2 = a * Γ := by
    simp only [first]
    rw [mul_pow, Real.sq_sqrt (le_of_lt ha), Real.sq_sqrt (le_of_lt hΓ)]
  have hEmbedFac : layerFactor (Layer.embedFirst q d m L1).W
      (Layer.embedFirst q d m L1).b {Finset.univ}
      (singleton_univ_nonempty (q + d)) ≤ Real.sqrt (1 + a * Γ) := by
    have hEq : Real.sqrt (1 + (Real.sqrt a * first) ^ 2) =
        Real.sqrt (1 + a * Γ) := by rw [hfirst_sq]
    rwa [hEq] at hEmbedFacRaw
  have htailMap : ∀ T ∈ admissibleSets (Layer.embedFirst q d m L1).W
      (Layer.embedFirst q d m L1).b,
      finTailSet (q + d) m T ∈ admissibleSets L1.W L1.b := by
    intro T hT
    have hAd : Admissible (Layer.embedFirst q d m L1).W
        (Layer.embedFirst q d m L1).b T := by
      simpa [admissibleSets] using hT
    simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Layer.embedFirst_admissible_tail L1 hAd
  have hTailProd := Net.hiddenProd_embedAfterFirst_le_one (P := q + d) rest1
    hTail htailMap (admissibleSets_nonempty _ _)
  have hFinal := Net.balancedTail_finalBound hTail
  have hmap := Net.tailPrev_embedAfterFirst_map (P := q + d) rest1 htailMap
  have hMergeBoundRaw := Layer.boundOn_mergeAcc_tail (p := q + d)
    (w := Net.tailWidth rest1) acc (Net.finalLayer rest1) hmap hFinal
  have hMergeFacRaw : layerFactor merge.W merge.b
      (ActNet.tailPrev hidden {Finset.univ}) (ActNet.tailPrev_nonempty hidden
        {Finset.univ} (singleton_univ_nonempty (q + d))) ≤
      Real.sqrt (1 + (Real.sqrt a * last) ^ 2) := by
    have h := Layer.layerFactor_le_of_boundOn merge.W merge.b
      (ActNet.tailPrev hidden {Finset.univ}) (ActNet.tailPrev hidden {Finset.univ})
      (ActNet.tailPrev_nonempty hidden {Finset.univ} (singleton_univ_nonempty (q + d)))
      subset_rfl hMergeBoundRaw
    simpa [merge, hidden, ActNet.tailPrev] using h
  have hlast_nonneg : 0 ≤ Real.sqrt a * last := by
    exact mul_nonneg (Real.sqrt_nonneg a)
      (div_nonneg (Net.ssnppAux_nonneg _ _ _) (Real.sqrt_nonneg Γ))
  have hlast_le : Real.sqrt a * last ≤ Real.sqrt a * first := by
    have hdiv : Net.ssnpp (Net.relu L rest) / first ≤ first := by
      rw [div_le_iff₀ hfirst_pos]
      change Net.ssnpp (Net.relu L rest) ≤ first * first
      rw [show first = Real.sqrt Γ by rfl, Real.mul_self_sqrt (le_of_lt hΓ)]
      exact hss
    exact mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg a)
  have hlast_sq : (Real.sqrt a * last) ^ 2 ≤ a * Γ := by
    have hpow := pow_le_pow_left₀ hlast_nonneg hlast_le 2
    calc (Real.sqrt a * last) ^ 2 ≤ (Real.sqrt a * first) ^ 2 := hpow
      _ = a * Γ := hfirst_sq
  have hMergeFac : layerFactor merge.W merge.b
      (ActNet.tailPrev hidden {Finset.univ}) (ActNet.tailPrev_nonempty hidden
        {Finset.univ} (singleton_univ_nonempty (q + d))) ≤
      Real.sqrt (1 + a * Γ) := by
    refine hMergeFacRaw.trans ?_
    exact Real.sqrt_le_sqrt (by linarith)
  have hEmbedNonneg : 0 ≤ layerFactor (Layer.embedFirst q d m L1).W
      (Layer.embedFirst q d m L1).b {Finset.univ}
      (singleton_univ_nonempty (q + d)) :=
    Layer.layerFactor_nonneg _ _ _ _
  have hHiddenProd : ActNet.hiddenProd hidden {Finset.univ}
      (singleton_univ_nonempty (q + d)) ≤
      Real.sqrt (1 + a * Γ) * 1 := by
    have h := mul_le_mul hEmbedFac hTailProd
      (ActNet.hiddenProd_nonneg (Net.embedAfterFirst (q + d) rest1)
        (admissibleSets (Layer.embedFirst q d m L1).W
          (Layer.embedFirst q d m L1).b) (admissibleSets_nonempty _ _))
      (Real.sqrt_nonneg (1 + a * Γ))
    simpa [hidden, ActNet.hiddenProd] using h
  have hMergeNonneg : 0 ≤ layerFactor merge.W merge.b
      (ActNet.tailPrev hidden {Finset.univ}) (ActNet.tailPrev_nonempty hidden
        {Finset.univ} (singleton_univ_nonempty (q + d))) :=
    Layer.layerFactor_nonneg _ _ _ _
  have hcomb := mul_le_mul hHiddenProd hMergeFac hMergeNonneg
    (mul_nonneg (Real.sqrt_nonneg (1 + a * Γ)) (by norm_num))
  rw [hser, ActNet.hiddenProd_append]
  calc
    ActNet.hiddenProd hidden {Finset.univ} (singleton_univ_nonempty (q + d)) *
        layerFactor merge.W merge.b (ActNet.tailPrev hidden {Finset.univ})
          (ActNet.tailPrev_nonempty hidden {Finset.univ} (singleton_univ_nonempty (q + d)))
        ≤ Real.sqrt (1 + a * Γ) * 1 * Real.sqrt (1 + a * Γ) := hcomb
    _ = Real.sqrt (1 + a * Γ) * Real.sqrt (1 + a * Γ) := by ring
    _ = 1 + a * Γ := Real.mul_self_sqrt (by positivity)

lemma serialUpdateAct_depth_le (q d : ℕ) (acc : Fin (q + d)) (a Γ : ℝ)
    (net : Net d 1) :
    ActNet.depth (serialUpdateAct q d acc a Γ net) ≤ net.depth + 1 := by
  by_cases ha0 : a = 0
  · subst a
    have hser : serialUpdateAct q d acc 0 Γ net = serialIdAct q d acc := by
      cases net <;> simp [serialUpdateAct]
    rw [hser, serialIdAct_depth]
    omega
  · cases net with
    | affine L =>
        rw [serialUpdateAct_affine_eq q d acc a Γ L ha0]
        simp [ActNet.start, ActNet.depth, Net.depth]
    | relu L rest =>
        let first := Real.sqrt Γ
        let Lb := Net.balancedReluFirst L rest first
        let restb := Net.balancedReluTail L rest first
        let L1 := Layer.rescale (Real.sqrt a) (Real.sqrt a) Lb
        let rest1 := Net.scaleUpdateTail restb a
        have hser : serialUpdateAct q d acc a Γ (Net.relu L rest) =
            ActNet.append
              (ActNet.relu (Layer.embedFirst q d _ L1)
                (Net.embedAfterFirst (q + d) rest1))
              (Layer.mergeAcc (q + d) (Net.tailWidth rest1) acc (Net.finalLayer rest1)) := by
          rw [serialUpdateAct_relu_eq q d _ acc a Γ L rest ha0]
          simp only [serialUpdateReluAct]
          rfl
        rw [hser, ActNet.depth_append]
        simp only [ActNet.depth, Net.depth_embedAfterFirst]
        have hrest1 : rest1.depth = rest.depth := by
          simp [rest1, restb, Net.depth_scaleUpdateTail, Net.depth_balancedReluTail]
        rw [hrest1]
        simp [Net.depth]

lemma serialUpdateAct_width_le (q d : ℕ) (acc : Fin (q + d)) (a Γ : ℝ)
    (net : Net d 1) :
    ActNet.width (serialUpdateAct q d acc a Γ net) ≤ q + d + net.width := by
  by_cases ha0 : a = 0
  · subst a
    have hser : serialUpdateAct q d acc 0 Γ net = serialIdAct q d acc := by
      cases net <;> simp [serialUpdateAct]
    rw [hser, serialIdAct_width]
    omega
  · cases net with
    | affine L =>
        rw [serialUpdateAct_affine_eq q d acc a Γ L ha0]
        simp [ActNet.start, ActNet.width, Net.width]
    | relu L rest =>
        let first := Real.sqrt Γ
        let Lb := Net.balancedReluFirst L rest first
        let restb := Net.balancedReluTail L rest first
        let L1 := Layer.rescale (Real.sqrt a) (Real.sqrt a) Lb
        let rest1 := Net.scaleUpdateTail restb a
        let hidden := ActNet.relu (Layer.embedFirst q d _ L1)
          (Net.embedAfterFirst (q + d) rest1)
        have hser : serialUpdateAct q d acc a Γ (Net.relu L rest) =
            ActNet.append hidden
              (Layer.mergeAcc (q + d) (Net.tailWidth rest1) acc (Net.finalLayer rest1)) := by
          rw [serialUpdateAct_relu_eq q d _ acc a Γ L rest ha0]
          simp only [serialUpdateReluAct]
          rfl
        rw [hser, ActNet.width_append]
        have hrest1 : rest1.width = rest.width := by
          simp [rest1, restb, Net.width_scaleUpdateTail, Net.width_balancedReluTail]
        have htail := Net.width_embedAfterFirst_le (q + d) rest1
        have hhidden : ActNet.width hidden ≤ q + d + (Net.relu L rest).width := by
          have hnetw : (Net.relu L rest).width = max d rest.width := rfl
          rw [hnetw]
          change max (q + d) (ActNet.width (Net.embedAfterFirst (q + d) rest1)) ≤
            q + d + max d rest.width
          refine max_le (by omega) ?_
          exact htail.trans (by rw [hrest1]; omega)
        exact max_le hhidden (by omega)

end LipschitzNN
