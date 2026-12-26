import Product
import MultiIndex

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

noncomputable def xalphaNetAt {d : ℕ} (α : MultiIndex d) (m B : ℕ)
    (hP : multiOrder α ≤ 2 ^ m) : ActNet d 1 :=
  ActNet.comp (ActNet.start (monomialPadLayer α hP)) (prodCore B m)

lemma prod_monomialPad {d P : ℕ} (α : MultiIndex d) (hP : multiOrder α ≤ P)
    (x : Fin d → ℝ) :
    (∏ i : Fin P, (monomialPadLayer α hP).apply x i) = monoPow α x := by
  classical
  let f : Fin P → ℝ := fun i => (monomialPadLayer α hP).apply x i
  let s : Finset (Fin P) := Finset.univ.image (Fin.castLE hP)
  have hs : s ⊆ Finset.univ := by simp [s]
  have hone : ∀ i ∈ (Finset.univ : Finset (Fin P)), i ∉ s → f i = 1 := by
    intro i _ his
    dsimp [f]
    rw [monomialPadLayer_apply]
    have hnot : ¬ i.val < multiOrder α := by
      intro hi
      apply his
      refine Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      rfl
    simp [hnot]
  have hprod1 : (∏ i : Fin P, f i) = ∏ i ∈ s, f i := by
    rw [← Finset.prod_subset hs hone]
  have hinj : Set.InjOn (Fin.castLE hP) (↑(Finset.univ : Finset (Fin (multiOrder α)))) := by
    intro a _ b _ hab
    exact Fin.castLE_injective hP hab
  have hprod2 : (∏ i ∈ s, f i) =
      ∏ j : Fin (multiOrder α), f (Fin.castLE hP j) := by
    rw [show s = Finset.image (Fin.castLE hP) Finset.univ by simp [s]]
    rw [Finset.prod_image hinj]
  have hcast : ∀ j : Fin (multiOrder α), f (Fin.castLE hP j) = x (repeatIndex α j) := by
    intro j
    dsimp [f]
    rw [monomialPadLayer_apply]
    have hj : (Fin.castLE hP j).val < multiOrder α := by simp
    simp [hj, repeatIndex]
  calc
    (∏ i : Fin P, (monomialPadLayer α hP).apply x i)
        = ∏ i : Fin P, f i := rfl
    _ = ∏ i ∈ s, f i := hprod1
    _ = ∏ j : Fin (multiOrder α), f (Fin.castLE hP j) := hprod2
    _ = ∏ j : Fin (multiOrder α), x (repeatIndex α j) := by
          refine Finset.prod_congr rfl ?_
          intro j _
          exact hcast j
    _ = monoPow α x := prod_repeatIndex α x

lemma xalphaNetAt_eval {d : ℕ} (α : MultiIndex d) (m B : ℕ)
    (hP : multiOrder α ≤ 2 ^ m) (x : Fin d → ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    ActNet.evalVec (xalphaNetAt α m B hP) x 0 =
      ActNet.evalVec (prodCore B m)
        (fun i : Fin (2 ^ m) => (monomialPadLayer α hP).apply x i) 0 := by
  rw [xalphaNetAt, ActNet.evalVec_comp]
  have hrelu : reluVec ((monomialPadLayer α hP).apply x) =
      (monomialPadLayer α hP).apply x := by
    funext i
    simp only [reluVec]
    rw [max_eq_left (monomialPadLayer_range α hP x hx i).1]
  simp [ActNet.evalVec, ActNet.start, hrelu]

lemma xalphaNetAt_range {d : ℕ} (α : MultiIndex d) (m B : ℕ)
    (hP : multiOrder α ≤ 2 ^ m) (hB : 1 ≤ B) (x : Fin d → ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    0 ≤ ActNet.evalVec (xalphaNetAt α m B hP) x 0 ∧
      ActNet.evalVec (xalphaNetAt α m B hP) x 0 ≤ 1 := by
  rw [xalphaNetAt_eval α m B hP x hx]
  apply prodCore_mem_unit hB
  intro i
  exact monomialPadLayer_range α hP x hx i

lemma xalphaNetAt_error {d : ℕ} (α : MultiIndex d) (m B : ℕ)
    (hP : multiOrder α ≤ 2 ^ m) (hB : 1 ≤ B) (x : Fin d → ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    |ActNet.evalVec (xalphaNetAt α m B hP) x 0 - monoPow α x| ≤
      6 * ((2 : ℝ) ^ m - 1) * (1 / 2 : ℝ) ^ (2 * B) := by
  rw [xalphaNetAt_eval α m B hP x hx]
  have hy : ∀ i : Fin (2 ^ m), 0 ≤ (monomialPadLayer α hP).apply x i ∧
      (monomialPadLayer α hP).apply x i ≤ 1 := by
    intro i
    exact monomialPadLayer_range α hP x hx i
  have hcore := prodCore_error hB m (fun i => (monomialPadLayer α hP).apply x i) hy
  have hprod := prod_monomialPad α hP x
  simpa [hprod] using hcore

lemma xalphaNetAt_zero {d : ℕ} (α : MultiIndex d) (m B : ℕ)
    (hP : multiOrder α ≤ 2 ^ m) (hB : 1 ≤ B) (x : Fin d → ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hzero : ∃ j : Fin d, 0 < α j ∧ x j = 0) :
    ActNet.evalVec (xalphaNetAt α m B hP) x 0 = 0 := by
  rw [xalphaNetAt_eval α m B hP x hx]
  obtain ⟨j, hjpos, hjx⟩ := hzero
  let p : (Σ i : Fin d, Fin (α i)) := ⟨j, ⟨0, hjpos⟩⟩
  let idx : Fin (multiOrder α) := finSigmaFinEquiv (m := d) (n := α) p
  let idxP : Fin (2 ^ m) := Fin.castLE hP idx
  have hidxval : idxP.val < multiOrder α := by
    dsimp [idxP]
    simpa using idx.isLt
  have hrep : repeatIndex α idx = j := by
    dsimp [repeatIndex, idx, p]
    simp
  have hyzero : (fun i : Fin (2 ^ m) => (monomialPadLayer α hP).apply x i) idxP = 0 := by
    change (monomialPadLayer α hP).apply x idxP = 0
    rw [monomialPadLayer_apply]
    simp only [hidxval, dite_true]
    change x (repeatIndex α ⟨idxP.val, hidxval⟩) = 0
    have hfin : (⟨idxP.val, hidxval⟩ : Fin (multiOrder α)) = idx := by
      apply Fin.ext
      rfl
    rw [hfin, hrep, hjx]
  apply prodCore_zero hB m
  · intro i
    exact monomialPadLayer_range α hP x hx i
  · exact ⟨idxP, hyzero⟩

lemma xalphaNetAt_depth {d : ℕ} (α : MultiIndex d) (m B : ℕ)
    (hP : multiOrder α ≤ 2 ^ m) (hB : 1 ≤ B) :
    (xalphaNetAt α m B hP).depth = m * (B + 2) + 1 := by
  rw [xalphaNetAt, ActNet.depth_comp, depth_prodCore hB]
  simp [ActNet.depth, ActNet.start]
  omega

lemma two_pow_clog_le_two_mul {k : ℕ} (hk : 2 ≤ k) :
    2 ^ Nat.clog 2 k ≤ 2 * k := by
  have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < k)
  have hpos : 0 < Nat.clog 2 k := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
  rw [hm] at hlt ⊢
  simp only [Nat.succ_eq_add_one, Nat.pred_succ] at hlt
  rw [pow_succ]
  nlinarith

lemma xalphaNetAt_width_le {d : ℕ} (α : MultiIndex d) (k m B : ℕ)
    (hP : multiOrder α ≤ 2 ^ m) (hkP : k ≤ 2 ^ m) (hkm : 2 ^ m ≤ 2 * k)
    (hk : 2 ≤ k) (hB : 1 ≤ B) :
    (xalphaNetAt α m B hP).width ≤ max d (10 * k) := by
  have hmpos : 0 < m := by
    by_contra hm0
    have hm : m = 0 := by omega
    subst hm
    have h2k : 2 ^ 0 ≤ 2 * k := hkm
    have hkP' : k ≤ 2 ^ 0 := hkP
    norm_num at h2k hkP'
    omega
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hmpos)
  rw [xalphaNetAt]
  have hcomp := ActNet.width_comp
    (ActNet.start (monomialPadLayer α hP)) (prodCore B (m' + 1))
  refine hcomp.trans ?_
  apply max_le
  · have hpow2 : 2 ^ (m' + 1) ≤ 10 * k := by
      have hpow : 2 ^ (m' + 1) ≤ 2 * k := hkm
      omega
    simp only [ActNet.start, ActNet.width, ActNet.evalVec]
    apply max_le (le_max_left d _)
    exact hpow2.trans (le_max_right _ _)
  · have hw := width_prodCore_succ_le B m'
    have hpow : 2 ^ m' ≤ k := by
      rw [pow_succ] at hkm
      omega
    have hw10 : 10 * 2 ^ m' ≤ 10 * k := Nat.mul_le_mul_left 10 hpow
    exact (show (prodCore B (m' + 1)).width ≤ 10 * k from hw.trans hw10).trans
      (le_max_right d (10 * k))

lemma xalphaNetAt_fineBound {d : ℕ} (α : MultiIndex d) (m B : ℕ)
    (hP : multiOrder α ≤ 2 ^ m) (hB : 1 ≤ B) :
    ActNet.FineBound (xalphaNetAt α m B hP) {Finset.univ}
      (Real.sqrt ((2 ^ m : ℕ) : ℝ) * binFactor B ^ m) := by
  rw [xalphaNetAt]
  have hstart : ActNet.FineBound
      (ActNet.start (monomialPadLayer α hP))
      ({Finset.univ} : Finset (Finset (Fin d)))
      (Real.sqrt ((2 ^ m : ℕ) : ℝ)) := by
    have hrel := ActNet.FineBound.relu (monomialPadLayer α hP) (ActNet.id (2 ^ m))
      ({Finset.univ} : Finset (Finset (Fin d)))
      (Real.sqrt ((2 ^ m : ℕ) : ℝ)) 1 (Real.sqrt_nonneg _) (by norm_num)
      (monomialPadLayer_boundOn α hP {Finset.univ})
      (ActNet.FineBound.id (2 ^ m) _)
    simpa [ActNet.start] using hrel
  have hcore := fineBound_prodCore hB m
  have hcomp := ActNet.comp_fineBound
    (ActNet.start (monomialPadLayer α hP)) (prodCore B m) hstart hcore
  simpa [mul_assoc, pow_succ] using hcomp

lemma xalphaNetAt_ssnpp_le {d : ℕ} (α : MultiIndex d) (m B : ℕ)
    (hP : multiOrder α ≤ 2 ^ m) (hB : 1 ≤ B) :
    Net.ssnpp (xalphaNetAt α m B hP).toNet ≤
      Real.sqrt ((2 ^ m : ℕ) : ℝ) *
        (3 * Real.sqrt (2 * Real.exp 1)) ^ m := by
  have hf := xalphaNetAt_fineBound α m B hP hB
  have hss := ActNet.ssnppAux_toNet_le_fineBound (xalphaNetAt α m B hP)
    {Finset.univ} (singleton_univ_nonempty _) hf
  have hpow := pow_le_pow_left₀ (binFactor_nonneg B) (binFactor_le hB) m
  have hsqrt : 0 ≤ Real.sqrt ((2 ^ m : ℕ) : ℝ) := Real.sqrt_nonneg _
  exact hss.trans (mul_le_mul_of_nonneg_left hpow hsqrt)

/-- Monomial approximation from the balanced product construction. -/
lemma xalpha_approx {d : ℕ} (α : MultiIndex d) (k B : ℕ) (hk2 : 2 ≤ k)
    (hk : multiOrder α ≤ k) (hB : 1 ≤ B) :
    ∃ net : Net d 1,
      net.depth = Nat.clog 2 k * (B + 2) + 1 ∧
      net.width ≤ max d (10 * k) ∧
      Net.ssnpp net ≤
        Real.sqrt ((2 ^ Nat.clog 2 k : ℕ) : ℝ) *
          (3 * Real.sqrt (2 * Real.exp 1)) ^ Nat.clog 2 k ∧
      (∀ x ∈ cube d, 0 ≤ Net.eval net x ∧ Net.eval net x ≤ 1) ∧
      (∀ x ∈ cube d, (∃ i : Fin d, 0 < α i ∧ x.ofLp i = 0) → Net.eval net x = 0) ∧
      (∀ x ∈ cube d,
        |Net.eval net x - monoPowE α x| ≤
          6 * ((2 : ℝ) ^ Nat.clog 2 k - 1) * (1 / 2 : ℝ) ^ (2 * B)) := by
  classical
  let m := Nat.clog 2 k
  let P := 2 ^ m
  have hP : multiOrder α ≤ P := le_trans hk (Nat.le_pow_clog (by norm_num) k)
  let act := xalphaNetAt α m B hP
  have hkm : P ≤ 2 * k := two_pow_clog_le_two_mul hk2
  have hkP : k ≤ P := Nat.le_pow_clog (by norm_num) k
  refine ⟨act.toNet, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ActNet.depth_toNet, xalphaNetAt_depth α m B hP hB]
  · rw [ActNet.width_toNet]
    exact xalphaNetAt_width_le α k m B hP hkP hkm hk2 hB
  · exact xalphaNetAt_ssnpp_le α m B hP hB
  · intro x hx
    have hx' : ∀ j, 0 ≤ x.ofLp j ∧ x.ofLp j ≤ 1 := fun j => hx j
    change Net.evalVec act.toNet (fun j => x.ofLp j) 0 ∈ Set.Icc (0 : ℝ) 1
    rw [ActNet.evalVec_toNet]
    exact xalphaNetAt_range α m B hP hB (fun j => x.ofLp j) hx'
  · intro x hx hzero
    have hx' : ∀ j, 0 ≤ x.ofLp j ∧ x.ofLp j ≤ 1 := fun j => hx j
    change Net.evalVec act.toNet (fun j => x.ofLp j) 0 = 0
    rw [ActNet.evalVec_toNet]
    apply xalphaNetAt_zero α m B hP hB (fun j => x.ofLp j) hx'
    obtain ⟨i, hi, hxi⟩ := hzero
    exact ⟨i, hi, hxi⟩
  · intro x hx
    have hx' : ∀ j, 0 ≤ x.ofLp j ∧ x.ofLp j ≤ 1 := fun j => hx j
    change |Net.evalVec act.toNet (fun j => x.ofLp j) 0 - monoPowE α x| ≤ _
    rw [ActNet.evalVec_toNet]
    simpa [monoPowE] using xalphaNetAt_error α m B hP hB (fun j => x.ofLp j) hx'

end LipschitzNN
