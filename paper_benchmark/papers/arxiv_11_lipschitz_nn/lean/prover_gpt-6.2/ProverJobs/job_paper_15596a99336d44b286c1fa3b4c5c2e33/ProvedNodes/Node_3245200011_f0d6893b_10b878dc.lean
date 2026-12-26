import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_1455910016_242a906e_2d08ea81
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_2585676536_91b1ecb8_f2ed983a
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_2715926036_d16eb124_f22b994f


open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem parity_array_scanner_f0d6893b : ∀ (d n q : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n) (hnd : n ≤ d)
    (K : Fin n → ℕ) (hK : ∀ v : Fin n, 0 < K v)
    (e : ((v : Fin n) → Fin (K v)) → ℝ),
    let t : Fin n → ℝ := fun v => ((K v : ℝ))⁻¹
    let h : ℝ := t ⟨0, by omega⟩
    let cells : ℕ := ∏ v : Fin n, K v
    let A : ℝ := sSup (Set.range (fun k : (v : Fin n) → Fin (K v) => |e k|))
    h ≤ (1 : ℝ) / 2 → 0 < A →
    (∀ v : Fin n, (cells : ℝ) * A ^ (2 : ℕ) / (t v) ^ (2 : ℕ) ≤ (4 : ℝ) ^ (d - q)) →
    let outer : Fin (n - 1) → Fin n := fun j => ⟨j.val + 1, by
      have hj := j.isLt
      omega⟩
    let Dscan : ℕ := 2 * (∑ j : Fin (n - 1), K (outer j)) + 2 * cells +
      4 * ((∏ j : Fin (n - 1), K (outer j)) - (∏ j : Fin (n - 1), min 2 (K (outer j))))
    let ParityIndex := Fin (n - 1) → Fin 2
    let Output := Fin n ⊕ ((ParityIndex × Fin 2) ⊕ (Fin (n - 1) × Fin 2))
    let outputIndex := Fintype.equivFin Output
    let B : Fin (n - 1) → ℝ := fun j => Real.rpow (t (outer j)) ((3 : ℝ) / 2) / 2
    Dscan ≤ (2 * d + 4) * cells ∧
    ∃ (L : ℕ) (scan : VectorReLUNet n (Fintype.card Output) L),
      0 < L ∧ L ≤ Dscan ∧
      scan.width ≤ 10 * n * 2 ^ n ∧
      scan.ssnp ≤ Real.exp (((d : ℝ) + 1) * (4 : ℝ) ^ (d - 1) + ((n : ℝ) - 1) / 2) ∧
      (∀ x : UnitCube n,
        let y := scan.eval (fun v => (x v : ℝ))
        let P : ParityIndex → ℝ := fun xi => y (outputIndex (Sum.inr (Sum.inl (xi, 0))))
        let N : ParityIndex → ℝ := fun xi => y (outputIndex (Sum.inr (Sum.inl (xi, 1))))
        let Y : Fin (n - 1) → Fin 2 → ℝ := fun j gamma =>
          y (outputIndex (Sum.inr (Sum.inr (j, gamma))))
        let Xpos : ParityIndex → ℝ := fun xi => P xi / A
        let Xneg : ParityIndex → ℝ := fun xi => N xi / A
        let Z : Fin (n - 1) → Fin 2 → ℝ := fun j gamma => Y j gamma / B j
        (∀ v : Fin n, y (outputIndex (Sum.inl v)) = (x v : ℝ)) ∧
        (∀ xi : ParityIndex, P xi ∈ Set.Icc (0 : ℝ) A ∧ N xi ∈ Set.Icc (0 : ℝ) A) ∧
        (∀ (j : Fin (n - 1)) (gamma : Fin 2),
          Y j gamma = Real.sqrt (t (outer j)) *
            (∑ b ∈ (Finset.univ : Finset (Fin (K (outer j)))).filter
                (fun b => b.val % 2 = gamma.val),
              TaylorDyadic.tent (t (outer j)) b.val (x (outer j) : ℝ)) ∧
          Y j gamma ∈ Set.Icc (0 : ℝ) (B j)) ∧
        (∑ k : (v : Fin n) → Fin (K v), e k *
          (∏ v : Fin n, (2 / t v) * TaylorDyadic.tent (t v) (k v).val (x v : ℝ))) =
          A * (∑ xi : ParityIndex, (Xpos xi - Xneg xi) *
            (∏ j : Fin (n - 1), Z j (xi j)))) ∧
      ∃ padded : VectorReLUNet n (Fintype.card Output) Dscan,
        padded.width ≤ scan.width ∧ padded.ssnp ≤ scan.ssnp ∧
        ∀ x : UnitCube n, padded.eval (fun v => (x v : ℝ)) = scan.eval (fun v => (x v : ℝ)) := by
  /- @proof-region region.target-node.session.4621273f65df4703 begin -/
  classical
  intro d n q hq hqn hnd
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  intro K hK e t h cells A hh hA hscale outer Dscan ParityIndex Output outputIndex B
  let M := ∏ j : Fin ((m + 1) - 1), K (outer j)
  have ht (v : Fin (m + 1)) : 0 < t v := by
    change 0 < ((K v : ℝ))⁻¹
    have hv : (0 : ℝ) < K v := by exact_mod_cast hK v
    positivity
  have hc : 0 < cells := Finset.prod_pos (fun v _ => hK v)
  have houter (j : Fin m) : outer j = j.succ := rfl
  have hsplit : cells = K 0 * M := by
    change (∏ v : Fin (m + 1), K v) = _
    rw [Fin.prod_univ_succ]
    rfl
  have hK0 : 2 ≤ K 0 := by
    by_contra! hlt
    have heq : K 0 = 1 := by have := hK 0; omega
    change ((K 0 : ℝ))⁻¹ ≤ 1 / 2 at hh
    rw [heq] at hh
    norm_num at hh
  have htwice : 2 * M ≤ cells := by
    rw [hsplit]
    exact Nat.mul_le_mul_right M hK0
  have hterm (v : Fin (m + 1)) : K v ≤ cells :=
    Finset.single_le_prod' (fun w _ => hK w) (Finset.mem_univ v)
  have hsum : (∑ j : Fin m, K (outer j)) ≤ m * cells := by
    calc
      _ ≤ ∑ _j : Fin m, cells := Finset.sum_le_sum (fun j _ => hterm (outer j))
      _ = _ := by simp
  have hdepth : Dscan ≤ (2 * d + 4) * cells := by
    change 2 * (∑ j : Fin m, K (outer j)) + 2 * cells +
      4 * (M - ∏ j : Fin m, min 2 (K (outer j))) ≤ _
    have hsub : M - (∏ j : Fin m, min 2 (K (outer j))) ≤ M := Nat.sub_le _ _
    have hmm : m * cells ≤ d * cells := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  let J : Fin m → ℕ := fun j => K (outer j)
  let O := (j : Fin m) → Fin (J j)
  let E : Fin (K 0) × O → ℝ := fun a => e (Fin.cons a.1 a.2)
  have hE (i : Fin (K 0)) (b : O) : |E (i, b)| ≤ A := by
    apply le_csSup (Set.finite_range (fun k => |e k|)).bddAbove
    exact ⟨Fin.cons i b, rfl⟩
  obtain ⟨ops, hres, hwri, hresdim, hrun⟩ :=
    signed_coefficient_sweep_d16eb124 m (K 0) (hK 0) J (fun j => hK (outer j)) E A hA hE
  simp only [one_div] at hrun
  let Instr := (O × Fin 2) ⊕ (Fin (K 0) × O)
  obtain ⟨isReset, hres', hwri', htagL, htagR⟩ : ∃ f : Instr → Bool,
      (ops.filter f).length ≤ 2 * (M - ∏ j : Fin m, min 2 (J j)) ∧
      (ops.filter (fun a => !f a)).length = K 0 * M ∧
      (∀ a, f (Sum.inl a) = true) ∧ (∀ a, f (Sum.inr a) = false) := by
    refine ⟨_, hres, hwri, ?_, ?_⟩ <;> intro a <;> rfl
  rw [← hsplit] at hwri'
  have hlen : ops.length = (ops.filter isReset).length + cells :=
    (List.length_eq_length_filter_add (l := ops) isReset).trans (congrArg _ hwri')
  have hlenpos : 0 < ops.length := by rw [hlen]; omega
  have hlenbd : ops.length ≤ cells + 2 * (M - ∏ j : Fin m, min 2 (J j)) := by
    rw [hlen, Nat.add_comm]
    exact Nat.add_le_add_left hres' cells
  let G : ℝ := (4 : ℝ) ^ (d - q)
  let Wr : ℝ := ((m : ℝ) + 4) * G / (2 * (cells : ℝ))
  let Rs : ℝ := (m : ℝ) * G / (2 * (cells : ℝ))
  have hcR : 0 < (cells : ℝ) := by exact_mod_cast hc
  have hG : 0 < G := by dsimp [G]; positivity
  have hWr : 0 ≤ Wr := by dsimp [Wr]; positivity
  have hRs : 0 ≤ Rs := by dsimp [Rs]; positivity
  have hsqrt (u : ℝ) : Real.sqrt (1 + u) ≤ Real.exp (u / 2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨Real.exp_nonneg _, ?_⟩
    rw [pow_two, ← Real.exp_add, show u / 2 + u / 2 = u by ring]
    simpa only [add_comm] using Real.add_one_le_exp u
  have hscale' (v : Fin (m + 1)) : (A / t v)^2 ≤ G / cells := by
    apply (le_div_iff₀ hcR).2
    calc
      (A / t v)^2 * (cells : ℝ) = (cells : ℝ) * A^2 / (t v)^2 := by rw [div_pow]; ring
      _ ≤ G := hscale v
  have hscaleE (i : Fin (K 0)) (b : O) (v : Fin (m + 1)) :
      (|E (i, b)| / t v)^2 ≤ G / cells := by
    have hd : |E (i,b)| / t v ≤ A / t v := div_le_div_of_nonneg_right (hE i b) (ht v).le
    have hnon : 0 ≤ |E (i,b)| / t v := div_nonneg (abs_nonneg _) (ht v).le
    exact (pow_le_pow_left₀ hnon hd 2).trans (hscale' v)
  have hwritecost (i : Fin (K 0)) (b : O) :
      Real.sqrt (1 + (2 * |E (i, b)| / h)^2 +
        ∑ j : Fin m, (|E (i, b)| / t (outer j))^2) ≤ Real.exp Wr := by
    have hs : (∑ j : Fin m, (|E (i,b)| / t (outer j))^2) ≤ (m : ℝ) * (G / cells) := by
      calc
        _ ≤ ∑ _j : Fin m, G / cells := Finset.sum_le_sum (fun j _ => hscaleE i b (outer j))
        _ = _ := by simp
    have hh' : (|E (i,b)| / h)^2 ≤ G / cells := hscaleE i b 0
    rw [add_assoc]
    apply (hsqrt _).trans
    apply Real.exp_le_exp.mpr
    unfold Wr
    rw [show (2 * |E (i,b)| / h)^2 = 4 * (|E (i,b)| / h)^2 by ring]
    linarith [show ((m : ℝ) + 4) * G / (2 * cells) = ((m : ℝ) * (G / cells) + 4 * (G / cells)) / 2 by ring]
  have hresetcost : Real.sqrt (1 + ∑ j : Fin m, (A / t (outer j))^2) ≤ Real.exp Rs := by
    apply (hsqrt _).trans
    apply Real.exp_le_exp.mpr
    have hs : (∑ j : Fin m, (A / t (outer j))^2) ≤ (m : ℝ) * (G / cells) := by
      calc
        _ ≤ ∑ _j : Fin m, G / cells := Finset.sum_le_sum (fun j _ => hscale' (outer j))
        _ = _ := by simp
    unfold Rs
    rw [show (m : ℝ) * G / (2 * cells) = ((m : ℝ) * (G / cells)) / 2 by ring]
    linarith
  have hcostsum : ((ops.filter isReset).length : ℝ) * Rs +
      (cells : ℝ) * Wr + (m : ℝ) / 2 ≤
        ((d : ℝ) + 1) * (4 : ℝ) ^ (d - 1) + ((m + 1 : ℕ) - (1 : ℝ)) / 2 := by
    have hrN : (ops.filter isReset).length ≤ cells := by
      exact hres'.trans ((Nat.mul_le_mul_left 2 (Nat.sub_le _ _)).trans htwice)
    have hrR : ((ops.filter isReset).length : ℝ) ≤ cells := by exact_mod_cast hrN
    have hcostR := mul_le_mul_of_nonneg_right hrR hRs
    have hcancel : (cells : ℝ) * Rs + (cells : ℝ) * Wr = ((m : ℝ) + 2) * G := by
      dsimp [Rs, Wr]
      field_simp [hcR.ne']
      <;> ring
    have hmD : (m : ℝ) + 2 ≤ (d : ℝ) + 1 := by exact_mod_cast (show m + 2 ≤ d + 1 by omega)
    have hpG : G ≤ (4 : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod := mul_le_mul hmD hpG hG.le (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity)
    push_cast
    linarith
  have affineEmbed (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (f : Fin a ↪ Fin b) :
      ∃ P : VectorReLUNet a b 0, P.width ≤ max a b ∧ P.ssnp ≤ 1 ∧
        ∀ x i, P.eval x i = ∑ j : Fin a, if f j = i then x j else 0 := by
    let p : ℕ → ℕ := fun k => if k = 0 then a else b
    let W : Matrix (Fin b) (Fin a) ℝ := fun i j => if f j = i then 1 else 0
    let P : VectorReLUNet a b 0 :=
      { p := p
        inputWidth := rfl
        outputWidth := rfl
        positiveWidth := fun k => by change 0 < p k.val; unfold p; split <;> assumption
        weight := fun k i j => W (Fin.cast (by simp [p]) i)
          (Fin.cast (by
            have hk : k.val = 0 := by omega
            simp [p, hk]) j)
        bias := fun _ _ => 0 }
    have hW (x : Fin a → ℝ) (i : Fin b) :
        (∑ j : Fin a, W i j * x j) = ∑ j : Fin a, if f j = i then x j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : f j = i <;> simp [W, hj]
    have hsq (x : Fin a → ℝ) (i : Fin b) :
        (∑ j : Fin a, if f j = i then x j else 0)^2 =
          ∑ j : Fin a, if f j = i then (x j)^2 else 0 := by
      by_cases hi : ∃ j : Fin a, f j = i
      · obtain ⟨j, hj⟩ := hi
        have hx (z : Fin a → ℝ) : (∑ k : Fin a, if f k = i then z k else 0) = z j := by
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro k _ hkj
            have hki : f k ≠ i := fun e => hkj (f.injective (e.trans hj.symm))
            simp [hki]
          · simp
        rw [hx x, hx (fun k => (x k)^2)]
      · have hi' (j : Fin a) : f j ≠ i := fun h => hi ⟨j,h⟩
        simp [hi']
    refine ⟨P, ?_, ?_, ?_⟩
    · unfold VectorReLUNet.width
      apply Finset.sup_le
      intro k _
      change p k.val ≤ max a b
      unfold p
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    · unfold VectorReLUNet.ssnp
      have hkey : P.layerSSNP 0 ≤ 1 := by
        unfold VectorReLUNet.layerSSNP
        apply csSup_le
        · exact ⟨P.submatrixNorm 0 Finset.univ Finset.univ, Finset.univ, Finset.univ, rfl, rfl, rfl⟩
        · rintro _ ⟨I, U, hI, hU, rfl⟩
          change I = Finset.univ at hI
          change U = Finset.univ at hU
          subst I
          subst U
          unfold VectorReLUNet.submatrixNorm
          split
          · norm_num
          · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
            intro z
            rw [one_mul]
            apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            simp only [LinearMap.coe_toContinuousLinearMap, Matrix.toEuclideanLin_apply,
              Real.norm_eq_abs, sq_abs]
            let ea : {j : Fin a // j ∈ (Finset.univ : Finset (Fin a))} ≃ Fin a :=
              Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
            let eb : {j : Fin b // j ∈ (Finset.univ : Finset (Fin b))} ≃ Fin b :=
              Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
            let x : Fin a → ℝ := fun j => z.ofLp (ea.symm j)
            calc
              _ = ∑ i : Fin b, (∑ j : Fin a, W i j * x j)^2 := by
                apply Fintype.sum_equiv eb
                intro i
                congr 1
                apply Fintype.sum_equiv ea
                intro j
                rfl
              _ = ∑ i : Fin b, ∑ j : Fin a, if f j = i then (x j)^2 else 0 := by
                apply Finset.sum_congr rfl
                intro i _
                rw [hW, hsq]
              _ = ∑ j : Fin a, (x j)^2 := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro j _
                rw [Finset.sum_eq_single (f j)]
                · simp
                · intro i _ hi
                  simp [Ne.symm hi]
                · simp
              _ ≤ _ := by
                apply le_of_eq
                symm
                apply Fintype.sum_equiv ea
                intro j
                simp only [x, Equiv.symm_apply_apply]
      simpa using hkey
    · intro x i
      change (∑ j : Fin a, W i j * x j) + 0 = _
      rw [add_zero, hW]
  have ssnpNonneg {a b L : ℕ} (U : VectorReLUNet a b L) : 0 ≤ U.ssnp := by
    apply Finset.prod_nonneg
    intro k _
    apply Real.sSup_nonneg
    rintro _ ⟨I, V, _, _, rfl⟩
    unfold VectorReLUNet.submatrixNorm
    split <;> positivity
  have permNet {b : ℕ} (hb : 0 < b) (f : Equiv.Perm (Fin b)) :
      ∃ P : VectorReLUNet b b 0, P.width ≤ b ∧ P.ssnp ≤ 1 ∧
        ∀ x, P.eval x = x ∘ f := by
    obtain ⟨P, hw, hs, he⟩ := affineEmbed b b hb hb f.symm.toEmbedding
    refine ⟨P, by simpa using hw, hs, ?_⟩
    intro x
    funext i
    rw [he, Finset.sum_eq_single (f i)]
    · simp
    · intro j _ hj
      have hne : f.symm j ≠ i := fun h => hj (by simpa using congrArg f h)
      simp [hne]
    · simp
  have layout {a S : ℕ} (ha : a ≤ S) (f : Fin a ↪ Fin S) :
      ∃ F : Fin (a + (S - a)) ≃ Fin S,
        ∀ i : Fin a, F (Fin.castAdd (S-a) i) = f i := by
    let T : Fin (a + (S - a)) ≃ Fin S := Fin.castOrderIso (Nat.add_sub_of_le ha) |>.toEquiv
    let g : Fin a ↪ Fin S := ⟨fun i => T (Fin.castAdd (S-a) i), T.injective.comp (Fin.castAdd_injective _ _)⟩
    let p := (Equiv.ofInjective g g.injective).symm.trans (Equiv.ofInjective f f.injective)
    refine ⟨T.trans p.extendSubtype, ?_⟩
    intro i
    change p.extendSubtype (g i) = f i
    rw [Equiv.extendSubtype_apply_of_mem p (g i) (show g i ∈ Set.range g from ⟨i,rfl⟩)]
    change ((Equiv.ofInjective f f.injective) ((Equiv.ofInjective g g.injective).symm
      ((Equiv.ofInjective g g.injective) i))).val = f i
    rw [Equiv.symm_apply_apply]
    rfl
  let S := Fintype.card Output
  have hin : Function.Injective (fun v : Fin (m + 1) => outputIndex (Sum.inl v)) := by
    intro i j hh'; exact Sum.inl.inj (outputIndex.injective hh')
  let inp : Fin (m + 1) ↪ Fin S := ⟨fun v => outputIndex (Sum.inl v), hin⟩
  have hS : 0 < S := by
    have hh' := Fintype.card_le_of_injective _ inp.injective
    simpa [S] using (show 0 < Fintype.card (Fin (m+1)) from by simp).trans_le hh'
  have hcard : S = (m+1) + (2^m * 2 + m * 2) := by
    simp [S, Output, ParityIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun]
  have hwidth : S + (m + 3) ≤ 10 * (m + 1) * 2 ^ (m + 1) := by
    have hp : 0 < (2 : ℕ)^m := by positivity
    have hP : 1 ≤ (2 : ℕ)^m := hp
    have hmul : m ≤ m * 2^m := by simpa using Nat.mul_le_mul_left m hP
    rw [hcard, pow_succ, Nat.mul_add]
    nlinarith
  have conj {a b L : ℕ} (hb : 0 < b) (F : Fin a ≃ Fin b)
      (U : VectorReLUNet a a L) :
      ∃ P : VectorReLUNet b b L, P.width ≤ max b U.width ∧ P.ssnp ≤ U.ssnp ∧
        ∀ z i, P.eval z (F i) = U.eval (z ∘ F) i := by
    have heq : a = b := by simpa using Fintype.card_congr F
    subst a
    obtain ⟨V, hVw, hVs, hVe⟩ := permNet hb F
    obtain ⟨W, hWw, hWs, hWe⟩ := permNet hb F.symm
    obtain ⟨T, hTe, hTw, hTs⟩ := split_network_calculus_91b1ecb8.1 _ _ _ _ _ V U
    obtain ⟨P, hPe, hPw, hPs⟩ := split_network_calculus_91b1ecb8.1 _ _ _ _ _ T W
    have transfer {l l' : ℕ} (he : l = l') (N : VectorReLUNet b b l) :
        ∃ N' : VectorReLUNet b b l', N'.width = N.width ∧ N'.ssnp = N.ssnp ∧ N'.eval = N.eval := by
      subst l'
      exact ⟨N, rfl, rfl, rfl⟩
    obtain ⟨P', hP'w, hP's, hP'e⟩ := transfer (show 0 + L + 0 = L by simp) P
    refine ⟨P', ?_, ?_, ?_⟩
    · rw [hP'w]
      exact hPw.trans (max_le (hTw.trans (max_le (hVw.trans (le_max_left _ _)) (le_max_right _ _)))
        (hWw.trans (le_max_left _ _)))
    · rw [hP's]
      calc
        P.ssnp ≤ W.ssnp * T.ssnp := hPs
        _ ≤ 1 * (U.ssnp * 1) := mul_le_mul hWs
          (hTs.trans (mul_le_mul_of_nonneg_left hVs (ssnpNonneg U))) (ssnpNonneg T) (by norm_num)
        _ = U.ssnp := by ring
    · intro z i
      rw [hP'e, hPe, Function.comp_apply, hWe, Function.comp_apply, Equiv.symm_apply_apply,
        hTe, Function.comp_apply, hVe]
  have ssnp2 {a b : ℕ} (U : VectorReLUNet a b 2) {C : ℝ} (hC : 0 ≤ C)
      (h0 : U.layerSSNP 0 ≤ C) (h1 : U.layerSSNP 1 ≤ 1) (h2 : U.layerSSNP 2 ≤ 1) : U.ssnp ≤ C := by
    unfold VectorReLUNet.ssnp
    calc
      _ ≤ ∏ k : Fin 3, if k = 0 then C else 1 := by
        apply Finset.prod_le_prod
        · intro k _
          apply Real.sSup_nonneg
          rintro _ ⟨I, J', _, _, rfl⟩
          unfold VectorReLUNet.submatrixNorm
          split <;> positivity
        · intro k _
          fin_cases k <;> simpa using (by first | exact h0 | exact h1 | exact h2)
      _ = C := by simp [Fin.prod_univ_succ]
  have build {I : Type} {L₀ : ℕ} {C₀ : ℝ} (ls : List I) (cost : I → ℝ)
      (state : List I → UnitCube (m+1) → Fin S → ℝ)
      (start : ∃ N : VectorReLUNet (m+1) S L₀, N.width ≤ S+(m+3) ∧ N.ssnp ≤ Real.exp C₀ ∧
        ∀ x : UnitCube (m+1), N.eval (fun v => (x v : ℝ)) = state [] x)
      (gate : ∀ (l : List I) (a : I), l ++ [a] <+: ls →
        ∃ N : VectorReLUNet S S 2, N.width ≤ S+(m+3) ∧ N.ssnp ≤ Real.exp (cost a) ∧
          ∀ x, N.eval (state l x) = state (l ++ [a]) x) :
        ∃ N : VectorReLUNet (m+1) S (L₀ + 2 * ls.length), N.width ≤ S+(m+3) ∧
          N.ssnp ≤ Real.exp (C₀ + (ls.map cost).sum) ∧
          ∀ x : UnitCube (m+1), N.eval (fun v => (x v : ℝ)) = state ls x := by
    have go (l : List I) (hl : l <+: ls) :
        ∃ N : VectorReLUNet (m+1) S (L₀ + 2 * l.length), N.width ≤ S+(m+3) ∧
          N.ssnp ≤ Real.exp (C₀ + (l.map cost).sum) ∧
          ∀ x : UnitCube (m+1), N.eval (fun v => (x v : ℝ)) = state l x := by
      induction l using List.reverseRecOn with
      | nil => simpa using start
      | append_singleton l a ih =>
        obtain ⟨U, hUw, hUs, hUe⟩ := ih (show l <+: ls from (by exact ⟨[a], rfl⟩ : l <+: l ++ [a]).trans hl)
        obtain ⟨V, hVw, hVs, hVe⟩ := gate l a hl
        obtain ⟨P, hPe, hPw, hPs⟩ := split_network_calculus_91b1ecb8.1 _ _ _ _ _ U V
        have hL : L₀ + 2 * (l ++ [a]).length = L₀ + 2 * l.length + 2 := by simp [Nat.mul_add, Nat.add_assoc]
        rw [hL]
        refine ⟨P, hPw.trans (max_le hUw hVw), ?_, ?_⟩
        · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
            List.sum_nil, add_zero, ← add_assoc, Real.exp_add _ (cost a)]
          exact hPs.trans (by
            rw [mul_comm (Real.exp (C₀ + (l.map cost).sum))]
            exact mul_le_mul hVs hUs (ssnpNonneg U) (Real.exp_nonneg _))
        · intro x
          rw [hPe, Function.comp_apply, hUe, hVe]
    exact go ls ⟨[], by simp⟩
  have liftUpdate {a : ℕ} (ha : 0 < a) (f : Fin a ↪ Fin S) (key : Fin a)
      (D : (Fin a → ℝ) → Prop) (g : (Fin a → ℝ) → ℝ) (C : ℝ)
      (U : VectorReLUNet (a + (S-a)) (a + (S-a)) 2)
      (hUw : U.width ≤ S+(m+3)) (hUs : U.ssnp ≤ C)
      (hUe : ∀ x w, D x → (∀ i, 0 ≤ w i) →
        U.eval (Fin.append x w) = Fin.append (Function.update x key (g x)) w) :
      ∃ P : VectorReLUNet S S 2, P.width ≤ S+(m+3) ∧ P.ssnp ≤ C ∧
        ∀ v, D (v ∘ f) → (∀ i, 0 ≤ v i) →
          P.eval v = Function.update v (f key) (g (v ∘ f)) := by
    have has : a ≤ S := by simpa using Fintype.card_le_of_injective f f.injective
    obtain ⟨F, hF⟩ := layout has f
    obtain ⟨P, hPw, hPs, hPe⟩ := conj hS F U
    refine ⟨P, hPw.trans (max_le (by omega) hUw), hPs.trans hUs, ?_⟩
    intro v hv hv0
    let w : Fin (S-a) → ℝ := fun i => v (F (Fin.natAdd a i))
    have hinp : v ∘ F = Fin.append (v ∘ f) w := by
      funext i
      refine Fin.addCases (motive := fun i => (v ∘ F) i = Fin.append (v ∘ f) w i) ?_ ?_ i
      · intro j
        simp [Function.comp_def, hF]
      · intro j
        simp [Function.comp_def, w]
    funext p
    obtain ⟨i, rfl⟩ := F.surjective p
    rw [hPe, hinp, hUe _ _ hv (fun j => hv0 _)]
    refine Fin.addCases (motive := fun i =>
      Fin.append (Function.update (v ∘ f) key (g (v ∘ f))) w i =
        Function.update v (f key) (g (v ∘ f)) (F i)) ?_ ?_ i
    · intro j
      rw [Fin.append_left, hF]
      by_cases hj : j = key
      · subst j; simp
      · rw [Function.update_of_ne hj, Function.update_of_ne (fun he => hj (f.injective he))]
        rfl
    · intro j
      have hne : F (Fin.natAdd a j) ≠ f key := by
        rw [← hF key]
        intro he
        have hv' := congrArg Fin.val (F.injective he)
        change a + j.val = key.val at hv'
        have hk := key.isLt
        omega
      rw [Fin.append_right, Function.update_of_ne hne]
  let init (x : UnitCube (m+1)) : Fin S → ℝ := fun i =>
    match outputIndex.symm i with | Sum.inl v => (x v : ℝ) | Sum.inr _ => 0
  have hinit : ∃ N : VectorReLUNet (m+1) S 0, N.width ≤ S+(m+3) ∧ N.ssnp ≤ 1 ∧
      ∀ x : UnitCube (m+1), N.eval (fun v => (x v : ℝ)) = init x := by
    have hns : m+1 ≤ S := by simpa using Fintype.card_le_of_injective inp inp.injective
    obtain ⟨N, hNw, hNs, hNe⟩ := affineEmbed (m+1) S (by omega) hS inp
    refine ⟨N, hNw.trans (max_le (by omega) (by omega)), hNs, ?_⟩
    intro x
    funext p
    obtain ⟨i, rfl⟩ := outputIndex.surjective p
    rw [hNe]
    cases i with
    | inl v =>
      rw [Finset.sum_eq_single v]
      · simp [init, inp]
      · intro j _ hj
        have hn : inp j ≠ outputIndex (Sum.inl v) := fun he => hj (hin he)
        simp [hn]
      · simp
    | inr v =>
      have hn (j : Fin (m+1)) : inp j ≠ outputIndex (Sum.inr v) := by
        intro he
        have h' := outputIndex.injective he
        cases h'
      simp [init, hn]
  let ptr (k : ParityIndex × Fin 2) : Fin S := outputIndex (Sum.inr (Sum.inl k))
  let geo (k : Fin m × Fin 2) : Fin S := outputIndex (Sum.inr (Sum.inr k))
  have hptr : Function.Injective ptr := by
    intro a b he
    exact Sum.inl.inj (Sum.inr.inj (outputIndex.injective he))
  have hgeo : Function.Injective geo := by
    intro a b he
    exact Sum.inr.inj (Sum.inr.inj (outputIndex.injective he))
  have hptrInp (a : ParityIndex × Fin 2) (v : Fin (m+1)) : ptr a ≠ inp v := by
    intro he
    cases outputIndex.injective he
  have hgeoInp (a : Fin m × Fin 2) (v : Fin (m+1)) : geo a ≠ inp v := by
    intro he
    cases outputIndex.injective he
  have hgeoPtr (a : Fin m × Fin 2) (k : ParityIndex × Fin 2) : geo a ≠ ptr k := by
    intro he
    cases Sum.inr.inj (outputIndex.injective he)
  have mkActive {k : ℕ} (H : Fin S) (idx : Fin k ↪ Fin S) (hH : ∀ i, H ≠ idx i) :
      ∃ f : Fin (k+1) ↪ Fin S, f 0 = H ∧ ∀ i, f i.succ = idx i := by
    let g : Fin (k+1) → Fin S := Fin.cons H (fun i : Fin k => idx i)
    have hg0 : g 0 = H := Fin.cons_zero _ _
    have hgs (i : Fin k) : g i.succ = idx i := Fin.cons_succ _ _ _
    have hg : Function.Injective g := by
      intro a b
      refine Fin.cases (motive := fun a => g a = g b → a = b) ?_ ?_ a
      · refine Fin.cases (motive := fun b => g 0 = g b → (0 : Fin (k+1)) = b) ?_ ?_ b
        · simp
        · intro j hj
          exact (hH j (by simpa only [hg0, hgs] using hj)).elim
      · intro i
        refine Fin.cases (motive := fun b => g i.succ = g b → i.succ = b) ?_ ?_ b
        · intro hi
          exact (hH i (by simpa only [hg0, hgs] using hi.symm)).elim
        · intro j hj
          exact congrArg Fin.succ (idx.injective (by simpa only [hgs] using hj))
    exact ⟨⟨g, hg⟩, hg0, hgs⟩
  have writeGate {k : ℕ} (hk : k ≤ m) (key : Fin S) (idx : Fin (k+1) ↪ Fin S)
      (hd : ∀ i, key ≠ idx i) (c ctr a : ℝ) (mu beta : Fin k → ℝ)
      (hc' : 0 ≤ c) (hmu : ∀ j, 0 ≤ mu j) (ha : 0 < a) :
      ∃ P : VectorReLUNet S S 2, P.width ≤ S+(m+3) ∧
        P.ssnp ≤ Real.sqrt (1 + c^2 + ∑ j, (mu j)^2) ∧
        ∀ v, (∀ i, 0 ≤ v i) → (∀ i, v (idx i) ∈ Set.Icc (0 : ℝ) 1) →
          P.eval v = Function.update v key (max (v key)
            (c * (a/2 - |v (idx 0) - ctr|) - ∑ j, mu j * max (beta j - v (idx j.succ)) 0)) := by
    obtain ⟨f, hf0, hfs⟩ := mkActive key idx hd
    have hsize : k+2 ≤ S := by simpa using Fintype.card_le_of_injective f f.injective
    obtain ⟨U, hUw, hU0, hU1, hU2, hUe⟩ := split_tent_gates_242a906e.2.1 (k+1) (S-(k+2))
      (by omega) c ctr a mu beta hc' hmu ha
    have hUwidth : U.width ≤ S + (m+3) := by
      refine hUw.trans ?_
      have hm' : max (2 * (k+1) + 2) ((k+1)+4) ≤ k + 2 + (m+3) := max_le (by omega) (by omega)
      omega
    let D (v : Fin (k+2) → ℝ) := 0 ≤ v 0 ∧ ∀ i : Fin (k+1), v i.succ ∈ Set.Icc (0:ℝ) 1
    let g (v : Fin (k+2) → ℝ) := max (v 0)
      (c*(a/2 - |v (0 : Fin (k+1)).succ - ctr|) - ∑ j : Fin k, mu j * max (beta j - v j.succ.succ) 0)
    have hge (v : Fin (k+2) → ℝ) w (hv : D v) (hw : ∀ i, 0 ≤ w i) :
        U.eval (Fin.append v w) = Fin.append (Function.update v 0 (g v)) w := by
      let x : Set.Icc (0:ℝ) 1 := ⟨v (0 : Fin (k+1)).succ, hv.2 0⟩
      let z : UnitCube k := fun j => ⟨v j.succ.succ, hv.2 j.succ⟩
      have hz : Fin.cons (x : ℝ) (fun j => (z j : ℝ)) = (fun i : Fin (k+1) => v i.succ) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      have hx : Fin.cons (v 0) (fun i : Fin (k+1) => v i.succ) = v := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      have hu : Fin.cons (g v) (fun i : Fin (k+1) => v i.succ) = Function.update v 0 (g v) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      have he := hUe (v 0) x z w hv.1 hw
      change U.eval (Fin.append (Fin.cons (v 0) (Fin.cons (x : ℝ) (fun j => (z j : ℝ)))) w) =
        Fin.append (Fin.cons (g v) (Fin.cons (x : ℝ) (fun j => (z j : ℝ)))) w at he
      have hleft : (Fin.cons (v 0) (Fin.cons (x : ℝ) (fun j => (z j : ℝ))) : Fin (k+2) → ℝ) = v := by
        rw [hz, hx]
      have hr : (Fin.cons (g v) (Fin.cons (x : ℝ) (fun j => (z j : ℝ))) : Fin (k+2) → ℝ) =
          Function.update v 0 (g v) := by rw [hz, hu]
      have hleft' := congrArg (fun y : Fin (k+2) → ℝ => U.eval (Fin.append y w)) hleft
      have hr' := congrArg (fun y : Fin (k+2) → ℝ => Fin.append y w) hr
      exact hleft'.symm.trans (he.trans hr')
    obtain ⟨P, hPw, hPs, hPe⟩ := liftUpdate (a := k+2) (by omega) f 0 D g _ U hUwidth
      (ssnp2 U (Real.sqrt_nonneg _) hU0 hU1 hU2) hge
    refine ⟨P, hPw, hPs, ?_⟩
    intro v hv hi
    have hD : D (v ∘ f) := ⟨by simpa only [Function.comp_apply, hf0] using hv key,
      fun j => by simpa only [Function.comp_apply, hfs] using hi j⟩
    simpa only [g, Function.comp_apply, hf0, hfs] using hPe v hD hv
  let outInp : Fin m ↪ Fin S := ⟨fun j => inp (outer j), by
    intro i j he
    have hv := congrArg Fin.val (inp.injective he)
    change i.val + 1 = j.val + 1 at hv
    exact Fin.ext (by omega)⟩
  have resetGate (hm : 0 < m) (key : Fin S) (hd : ∀ j, key ≠ outInp j)
      (R beta : Fin m → ℝ) (hR : ∀ j, 0 ≤ R j) :
      ∃ P : VectorReLUNet S S 2, P.width ≤ S+(m+3) ∧
        P.ssnp ≤ Real.sqrt (1 + ∑ j, (R j)^2) ∧
        ∀ v, (∀ i, 0 ≤ v i) → (∀ i, v (outInp i) ∈ Set.Icc (0 : ℝ) 1) →
          P.eval v = Function.update v key (min (v key)
            (∑ j, R j * max (beta j - v (outInp j)) 0)) := by
    obtain ⟨f, hf0, hfs⟩ := mkActive key outInp hd
    have hsize : m+1 ≤ S := by simpa using Fintype.card_le_of_injective f f.injective
    obtain ⟨U, hUw, hU0, hU1, hU2, hUe⟩ := split_tent_gates_242a906e.2.2 (m+1) (S-(m+1))
      (by omega) R beta hR
    have hUwidth : U.width ≤ S + (m+3) := hUw.trans (by omega)
    let D (v : Fin (m+1) → ℝ) := 0 ≤ v 0 ∧ ∀ i : Fin m, v i.succ ∈ Set.Icc (0:ℝ) 1
    let g (v : Fin (m+1) → ℝ) := min (v 0) (∑ j : Fin m, R j * max (beta j - v j.succ) 0)
    have hge (v : Fin (m+1) → ℝ) w (hv : D v) (hw : ∀ i, 0 ≤ w i) :
        U.eval (Fin.append v w) = Fin.append (Function.update v 0 (g v)) w := by
      let z : UnitCube m := fun j => ⟨v j.succ, hv.2 j⟩
      have hx : Fin.cons (v 0) (fun i : Fin m => v i.succ) = v := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      have hu : Fin.cons (g v) (fun i : Fin m => v i.succ) = Function.update v 0 (g v) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      exact (congrArg (fun y : Fin (m+1) → ℝ => U.eval (Fin.append y w)) hx).symm.trans
        ((hUe (v 0) z w hv.1 hw).trans (congrArg (fun y : Fin (m+1) → ℝ => Fin.append y w) hu))
    obtain ⟨P, hPw, hPs, hPe⟩ := liftUpdate (a := m+1) (by omega) f 0 D g _ U hUwidth
      (ssnp2 U (Real.sqrt_nonneg _) hU0 hU1 hU2) hge
    refine ⟨P, hPw, hPs, ?_⟩
    intro v hv hi
    have hD : D (v ∘ f) := ⟨by simpa only [Function.comp_apply, hf0] using hv key,
      fun j => by simpa only [Function.comp_apply, hfs] using hi j⟩
    simpa only [g, Function.comp_apply, hf0, hfs] using hPe v hD hv
  let Q := ParityIndex × Fin 2
  let pbit (b : ℕ) : Fin 2 := ⟨b % 2, Nat.mod_lt _ (by decide)⟩
  let parity (b : O) : ParityIndex := fun j => pbit (b j).val
  let slot (r : ℝ) : Fin 2 := if 0 ≤ r then 0 else 1
  let T (j : Fin m) : ℝ := t (outer j)
  let cm (a : ℝ) (i : ℕ) : ℝ := ((i : ℝ) + 1 / 2) * a
  let β (b : O) (j : Fin m) : ℝ := ((b j).val : ℝ) * T j
  let bz (b : O) (z : UnitCube m) : ℝ := ∑ j, max (β b j - (z j : ℝ)) 0 / T j
  let zX (x : UnitCube (m+1)) : UnitCube m := fun j => x (outer j)
  let GKey := Fin m × Fin 2
  let pack (x : UnitCube (m+1)) (u : Q → ℝ) (w : GKey → ℝ) : Fin S → ℝ := fun i =>
    match outputIndex.symm i with
    | Sum.inl v => x v
    | Sum.inr (Sum.inl a) => u a
    | Sum.inr (Sum.inr a) => w a
  have packInp (x : UnitCube (m+1)) (u : Q → ℝ) (w : GKey → ℝ) (i : Fin (m+1)) :
      pack x u w (inp i) = (x i : ℝ) := by simp [pack, inp]
  have packPtr (x : UnitCube (m+1)) (u : Q → ℝ) (w : GKey → ℝ) (i : Q) :
      pack x u w (ptr i) = u i := by simp [pack, ptr]
  have packGeo (x : UnitCube (m+1)) (u : Q → ℝ) (w : GKey → ℝ) (i : GKey) :
      pack x u w (geo i) = w i := by simp [pack, geo]
  have packNonneg (x : UnitCube (m+1)) (u : Q → ℝ) (w : GKey → ℝ)
      (hu : ∀ j, 0 ≤ u j) (hw : ∀ j, 0 ≤ w j) (i : Fin S) : 0 ≤ pack x u w i := by
    obtain ⟨p, rfl⟩ := outputIndex.surjective i
    rcases p with a | (b | b)
    · change 0 ≤ pack x u w (inp a)
      rw [packInp]; exact (x a).property.1
    · change 0 ≤ pack x u w (ptr b)
      rw [packPtr]; exact hu b
    · change 0 ≤ pack x u w (geo b)
      rw [packGeo]; exact hw b
  have packU (x : UnitCube (m+1)) (u : Q → ℝ) (w : GKey → ℝ) (i : Q) (r : ℝ) :
      Function.update (pack x u w) (ptr i) r = pack x (Function.update u i r) w := by
    funext j
    obtain ⟨p, rfl⟩ := outputIndex.surjective j
    rcases p with a | (b | b)
    · change Function.update (pack x u w) (ptr i) r (inp a) = pack x (Function.update u i r) w (inp a)
      simp only [Function.update_of_ne (Ne.symm (hptrInp i a)), packInp]
    · change Function.update (pack x u w) (ptr i) r (ptr b) = pack x (Function.update u i r) w (ptr b)
      by_cases hb : b = i
      · subst b; simp [packPtr]
      · simp only [Function.update_of_ne (fun he => hb (hptr he)), Function.update_of_ne hb, packPtr]
    · change Function.update (pack x u w) (ptr i) r (geo b) = pack x (Function.update u i r) w (geo b)
      simp only [Function.update_of_ne (hgeoPtr b i), packGeo]
  have packW (x : UnitCube (m+1)) (u : Q → ℝ) (w : GKey → ℝ) (i : GKey) (r : ℝ) :
      Function.update (pack x u w) (geo i) r = pack x u (Function.update w i r) := by
    funext j
    obtain ⟨p, rfl⟩ := outputIndex.surjective j
    rcases p with a | (b | b)
    · change Function.update (pack x u w) (geo i) r (inp a) = pack x u (Function.update w i r) (inp a)
      simp only [Function.update_of_ne (Ne.symm (hgeoInp i a)), packInp]
    · change Function.update (pack x u w) (geo i) r (ptr b) = pack x u (Function.update w i r) (ptr b)
      simp only [Function.update_of_ne (Ne.symm (hgeoPtr i b)), packPtr]
    · change Function.update (pack x u w) (geo i) r (geo b) = pack x u (Function.update w i r) (geo b)
      by_cases hb : b = i
      · subst b; simp [packGeo]
      · simp only [Function.update_of_ne (fun he => hb (hgeo he)), Function.update_of_ne hb, packGeo]
  have packInit (x : UnitCube (m+1)) : pack x (fun _ => 0) (fun _ => 0) = init x := by
    funext i
    unfold pack init
    rcases outputIndex.symm i with a | (b | b) <;> rfl
  let csStep (x : Set.Icc (0 : ℝ) 1) (z : UnitCube m) (u : Q → ℝ) (a : Instr) : Q → ℝ :=
    match a with
    | Sum.inl (b, s) => Function.update u (parity b, s) (min (u (parity b,s)) (A * bz b z))
    | Sum.inr (i, b) => Function.update u (parity b, slot (E (i,b)))
        (max (u (parity b, slot (E (i,b))))
          ((2 * |E (i,b)| / h) * (h/2 - |(x : ℝ) - cm h i.val|) - |E (i,b)| * bz b z))
  let cf (x : UnitCube (m+1)) (l : List Instr) := l.foldl (csStep (x 0) (zX x)) (fun _ => 0)
  have childSpec (x : UnitCube (m+1)) :
      (∀ l : List Instr, l <+: ops → ∀ a, cf x l a ∈ Set.Icc (0:ℝ) A) ∧
      (∀ b : O, (∀ j : Fin m, β b j ≤ (x (outer j) : ℝ) ∧
        (x (outer j) : ℝ) ≤ (((b j).val : ℝ) + 1) * T j) →
        cf x ops (parity b,0) - cf x ops (parity b,1) =
          ∑ i : Fin (K 0), E (i,b) * (2 / h) * TaylorDyadic.tent h i.val (x 0 : ℝ)) := by
    obtain ⟨f, hf1, hf2, hf3, hf4⟩ : ∃ f : (Q → ℝ) → Instr → (Q → ℝ),
        (∀ u b s, f u (Sum.inl (b,s)) = csStep (x 0) (zX x) u (Sum.inl (b,s))) ∧
        (∀ u i b, f u (Sum.inr (i,b)) = csStep (x 0) (zX x) u (Sum.inr (i,b))) ∧
        (∀ k ≤ ops.length, ∀ a, (ops.take k).foldl f (fun _ => 0) a ∈ Set.Icc (0:ℝ) A) ∧
        (∀ b : O, (∀ j : Fin m, β b j ≤ (x (outer j) : ℝ) ∧
          (x (outer j) : ℝ) ≤ (((b j).val : ℝ) + 1) * T j) →
          ops.foldl f (fun _ => 0) (parity b,0) - ops.foldl f (fun _ => 0) (parity b,1) =
            ∑ i : Fin (K 0), E (i,b) * (2 / h) * TaylorDyadic.tent h i.val (x 0 : ℝ)) := by
      obtain ⟨hr1, hr2⟩ := hrun (x 0) (zX x)
      refine ⟨_, ?_, ?_, hr1, hr2⟩
      · intros; rfl
      · intro u i b
        simp only [csStep, cm, one_div, slot, bz, β, T, J, h, t]
        rfl
    have hfe : f = csStep (x 0) (zX x) := by
      funext u a
      rcases a with ⟨b,s⟩ | ⟨i,b⟩
      · exact hf1 u b s
      · exact hf2 u i b
    subst f
    refine ⟨?_, hf4⟩
    intro l hl a
    obtain ⟨l', hl'⟩ := hl
    have hle : l.length ≤ ops.length := by rw [← hl']; simp
    have he := (List.prefix_iff_eq_take.mp (show l <+: ops from ⟨l',hl'⟩))
    unfold cf
    rw [he]
    simpa only [← he] using hf3 l.length hle a
  let csCost (a : Instr) := if isReset a then Rs else Wr
  let coeffGateSpec (a : Instr) : Prop :=
    ∃ N : VectorReLUNet S S 2, N.width ≤ S+(m+3) ∧ N.ssnp ≤ Real.exp (csCost a) ∧
      ∀ (x : UnitCube (m+1)) (u : Q → ℝ) (w : GKey → ℝ),
        (∀ k, 0 ≤ u k) → (∀ k, 0 ≤ w k) →
        N.eval (pack x u w) = pack x (csStep (x 0) (zX x) u a) w
  have coeffGate (a : Instr) (ha : a ∈ ops) : coeffGateSpec a := by
    rcases a with ⟨b,s⟩ | ⟨i,b⟩
    · let k : Q := (parity b, s)
      obtain ⟨N, hNw, hNs, hNe⟩ := resetGate (hresdim b s ha) (ptr k)
        (fun j => hptrInp k (outer j)) (fun j => A / T j) (β b)
        (fun j => div_nonneg hA.le (ht (outer j)).le)
      refine ⟨N, hNw, ?_, ?_⟩
      · simpa only [csCost, htagL, if_true] using hNs.trans hresetcost
      · intro x u w hu hw
        rw [hNe _ (packNonneg x u w hu hw)]
        · have he : (∑ j : Fin m, A / T j * max (β b j - pack x u w (outInp j)) 0) = A * bz b (zX x) := by
            unfold bz
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            change A / T j * max (β b j - pack x u w (inp (outer j))) 0 = _
            rw [packInp]
            change A / T j * max (β b j - (x (outer j) : ℝ)) 0 = A * (max (β b j - (x (outer j) : ℝ)) 0 / T j)
            ring
          rw [he, packPtr, packU]
        · intro j
          change pack x u w (inp (outer j)) ∈ _
          rw [packInp]; exact (x (outer j)).property
    · let k : Q := (parity b, slot (E (i,b)))
      obtain ⟨N, hNw, hNs, hNe⟩ := writeGate (k := m) (by omega) (ptr k) inp (hptrInp k)
        (2 * |E (i,b)| / h) (cm h i.val) h (fun j => |E (i,b)| / T j) (β b)
        (div_nonneg (by positivity) (ht 0).le) (fun j => div_nonneg (abs_nonneg _) (ht (outer j)).le) (ht 0)
      refine ⟨N, hNw, ?_, ?_⟩
      · simpa only [csCost, htagR, Bool.false_eq_true, if_false] using hNs.trans (hwritecost i b)
      · intro x u w hu hw
        rw [hNe _ (packNonneg x u w hu hw) (fun j => by rw [packInp]; exact (x j).property)]
        have he : (∑ j : Fin m, |E (i,b)| / T j * max (β b j - pack x u w (inp j.succ)) 0) =
            |E (i,b)| * bz b (zX x) := by
          unfold bz
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [packInp, ← houter j]
          change |E (i,b)| / T j * max (β b j - (x (outer j) : ℝ)) 0 =
            |E (i,b)| * (max (β b j - (x (outer j) : ℝ)) 0 / T j)
          ring
        rw [he, packPtr, packInp, packU]
  let GI := (j : Fin m) × Fin (J j)
  let gl : List GI := Finset.univ.toList
  let gk (a : GI) : GKey := (a.1, pbit a.2.val)
  let gCost (a : GI) : ℝ := T a.1 / 2
  let gTent (x : UnitCube (m+1)) (a : GI) : ℝ :=
    Real.sqrt (T a.1) * TaylorDyadic.tent (T a.1) a.2.val (x (outer a.1) : ℝ)
  let gsStep (x : UnitCube (m+1)) (w : GKey → ℝ) (a : GI) : GKey → ℝ :=
    Function.update w (gk a) (max (w (gk a)) (gTent x a))
  let gf (x : UnitCube (m+1)) (l : List GI) := l.foldl (gsStep x) (fun _ => 0)
  have hgf (x : UnitCube (m+1)) (l : List GI) (k : GKey) : 0 ≤ gf x l k := by
    induction l using List.reverseRecOn generalizing k with
    | nil => exact le_rfl
    | append_singleton l a ih =>
      change 0 ≤ (l ++ [a]).foldl (gsStep x) (fun _ => 0) k
      rw [List.foldl_append]
      change 0 ≤ Function.update (gf x l) (gk a) (max (gf x l (gk a)) (gTent x a)) k
      by_cases h' : k = gk a
      · subst k
        rw [Function.update_self]
        exact (ih _).trans (le_max_left _ _)
      · rw [Function.update_of_ne h']
        exact ih k
  have geomGate (a : GI) : ∃ N : VectorReLUNet S S 2, N.width ≤ S+(m+3) ∧
      N.ssnp ≤ Real.exp (gCost a) ∧
      ∀ (x : UnitCube (m+1)) (u : Q → ℝ) (w : GKey → ℝ),
        (∀ k, 0 ≤ u k) → (∀ k, 0 ≤ w k) →
        N.eval (pack x u w) = pack x u (gsStep x w a) := by
    let idx : Fin 1 ↪ Fin S := ⟨fun _ => inp (outer a.1), fun i j _ => Subsingleton.elim i j⟩
    obtain ⟨N, hNw, hNs, hNe⟩ := writeGate (k := 0) (by omega) (geo (gk a)) idx
      (fun _ => hgeoInp _ _) (Real.sqrt (T a.1)) (cm (T a.1) a.2.val) (T a.1)
      (fun _ => 0) (fun _ => 0) (Real.sqrt_nonneg _) (fun _ => le_rfl) (ht (outer a.1))
    refine ⟨N, hNw, ?_, ?_⟩
    · apply hNs.trans
      have hs : Real.sqrt (T a.1) ^ 2 = T a.1 := Real.sq_sqrt (ht (outer a.1)).le
      rw [Fin.sum_univ_zero, add_zero, hs]
      exact hsqrt (T a.1)
    · intro x u w hu hw
      rw [hNe _ (packNonneg x u w hu hw) (fun j => by
        change pack x u w (inp (outer a.1)) ∈ _
        rw [packInp]; exact (x (outer a.1)).property)]
      change Function.update (pack x u w) (geo (gk a))
        (max (pack x u w (geo (gk a)))
          (Real.sqrt (T a.1) * (T a.1 / 2 - |pack x u w (inp (outer a.1)) - cm (T a.1) a.2.val|) - _)) = _
      rw [packGeo, packInp, Fin.sum_univ_zero, sub_zero, packW]
      simp only [gsStep, gTent, TaylorDyadic.tent, cm]
      set r := T a.1 / 2 - |(x (outer a.1) : ℝ) - ((a.2.val : ℝ) + 1 / 2) * T a.1|
      by_cases hr : 0 ≤ r
      · rw [max_eq_left hr]
      · have hz : r ≤ 0 := le_of_not_ge hr
        rw [max_eq_right hz, mul_zero, max_eq_left (hw _),
          max_eq_left ((mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hz).trans (hw _))]
  let cstate (l : List Instr) (x : UnitCube (m+1)) := pack x (cf x l) (fun _ => 0)
  have hstart : ∃ N : VectorReLUNet (m+1) S 0, N.width ≤ S+(m+3) ∧ N.ssnp ≤ Real.exp 0 ∧
      ∀ x : UnitCube (m+1), N.eval (fun v => (x v : ℝ)) = cstate [] x := by
    obtain ⟨N, hNw, hNs, hNe⟩ := hinit
    exact ⟨N, hNw, by simpa using hNs, fun x => (hNe x).trans (packInit x).symm⟩
  have hcg (l : List Instr) (a : Instr) (hl : l ++ [a] <+: ops) :
      ∃ N : VectorReLUNet S S 2, N.width ≤ S+(m+3) ∧ N.ssnp ≤ Real.exp (csCost a) ∧
        ∀ x, N.eval (cstate l x) = cstate (l ++ [a]) x := by
    obtain ⟨l', hl'⟩ := hl
    have ha : a ∈ ops := by rw [← hl']; exact List.mem_append_left _ List.mem_concat_self
    have hpre : l <+: ops := ⟨[a] ++ l', by rw [← List.append_assoc, hl']⟩
    obtain ⟨N, hNw, hNs, hNe⟩ := coeffGate a ha
    refine ⟨N, hNw, hNs, ?_⟩
    intro x
    have he := hNe x (cf x l) (fun _ => 0) (fun k => ((childSpec x).1 l hpre k).1) (fun _ => le_rfl)
    have hc' : cf x (l ++ [a]) = csStep (x 0) (zX x) (cf x l) a := by
      simp only [cf, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact he.trans (congrArg (fun u => pack x u (fun _ => 0)) hc'.symm)
  obtain ⟨CN, hCNw, hCNs, hCNe⟩ := build ops csCost cstate hstart hcg
  let gstate (l : List GI) (x : UnitCube (m+1)) := pack x (cf x ops) (gf x l)
  have hstartG : ∃ N : VectorReLUNet (m+1) S (0 + 2 * ops.length), N.width ≤ S+(m+3) ∧
      N.ssnp ≤ Real.exp (0 + (ops.map csCost).sum) ∧
      ∀ x : UnitCube (m+1), N.eval (fun v => (x v : ℝ)) = gstate [] x :=
    ⟨CN, hCNw, hCNs, hCNe⟩
  have hgg (l : List GI) (a : GI) (_ : l ++ [a] <+: gl) :
      ∃ N : VectorReLUNet S S 2, N.width ≤ S+(m+3) ∧ N.ssnp ≤ Real.exp (gCost a) ∧
        ∀ x, N.eval (gstate l x) = gstate (l ++ [a]) x := by
    obtain ⟨N, hNw, hNs, hNe⟩ := geomGate a
    refine ⟨N, hNw, hNs, ?_⟩
    intro x
    have he := hNe x (cf x ops) (gf x l) (fun k => ((childSpec x).1 ops ⟨[], by simp⟩ k).1) (hgf x l)
    have hg' : gf x (l ++ [a]) = gsStep x (gf x l) a := by
      simp only [gf, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact he.trans (congrArg (fun u => pack x (cf x ops) u) hg'.symm)
  obtain ⟨scan, hscanw, hscans, hscane⟩ := build gl gCost gstate hstartG hgg
  let L := (0 + 2 * ops.length) + 2 * gl.length
  have hgl : gl.length = ∑ j : Fin m, J j := by
    rw [show gl = (Finset.univ : Finset GI).toList from rfl, Finset.length_toList]
    simp [GI, Fintype.card_sigma]
  have hLpos : 0 < L := by dsimp [L]; omega
  have hLbd : L ≤ Dscan := by
    change L ≤ 2 * (∑ j : Fin m, J j) + 2 * cells + 4 * (M - ∏ j : Fin m, min 2 (J j))
    dsimp [L]
    rw [hgl]
    omega
  have cCost (l : List Instr) : (l.map csCost).sum =
      ((l.filter isReset).length : ℝ) * Rs + ((l.filter (fun a => !isReset a)).length : ℝ) * Wr := by
    induction l with
    | nil => simp
    | cons a l ih =>
      cases ha : isReset a <;> simp [csCost, ha, ih, List.filter_cons, add_mul] <;> ring
  have gCostSum : (gl.map gCost).sum = (m : ℝ) / 2 := by
    rw [← List.sum_toFinset gCost (Finset.nodup_toList (Finset.univ : Finset GI))]
    change (∑ i ∈ (Finset.univ : Finset GI).toList.toFinset, gCost i) = _
    simp only [Finset.toList_toFinset]
    rw [← Finset.univ_sigma_univ, ← Finset.sum_sigma' Finset.univ (fun _ => Finset.univ)
      (fun (j : Fin m) (_ : Fin (J j)) => T j / 2)]
    have he (j : Fin m) : (∑ _i : Fin (J j), T j / 2) = (1 : ℝ) / 2 := by
      have hJr : (J j : ℝ) ≠ 0 := by exact_mod_cast (hK (outer j)).ne'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (J j : ℝ) * ((J j : ℝ)⁻¹ / 2) = 1 / 2
      field_simp
    change (∑ j : Fin m, ∑ _i : Fin (J j), T j / 2) = _
    rw [Finset.sum_congr rfl (fun j _ => he j)]
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hscost : scan.ssnp ≤ Real.exp (((d : ℝ) + 1) * (4 : ℝ) ^ (d - 1) + ((m+1 : ℕ) - (1 : ℝ)) / 2) := by
    apply hscans.trans
    apply Real.exp_le_exp.mpr
    rw [zero_add, cCost, hwri', gCostSum]
    exact hcostsum
  have tentNonneg (a : ℝ) (i : ℕ) (x : ℝ) : 0 ≤ TaylorDyadic.tent a i x := le_max_right _ _
  have tentBound {a : ℝ} (ha : 0 ≤ a) (i : ℕ) (x : ℝ) : TaylorDyadic.tent a i x ≤ a / 2 := by
    apply max_le <;> linarith [abs_nonneg (x - ((i : ℝ) + 1 / 2) * a)]
  have tentCell {a : ℝ} {i : ℕ} {x : ℝ} (hp : 0 < TaylorDyadic.tent a i x) :
      (i : ℝ) * a < x ∧ x < ((i : ℝ) + 1) * a := by
    have h1 : 0 < a/2 - |x - ((i : ℝ) + 1/2)*a| := by
      by_contra! h1
      exact (not_lt_of_ge (max_le h1 le_rfl)) hp
    have hp' := abs_lt.mp (show |x - ((i : ℝ) + 1/2)*a| < a/2 by linarith)
    constructor <;> nlinarith [hp'.1, hp'.2]
  have tentUnique {a : ℝ} (ha : 0 < a) {i j : ℕ} {x : ℝ}
      (hi : 0 < TaylorDyadic.tent a i x) (hj : 0 < TaylorDyadic.tent a j x) : i = j := by
    have hdis (b c : ℕ) (hb : b < c) (h₁ : 0 < TaylorDyadic.tent a b x) (h₂ : 0 < TaylorDyadic.tent a c x) : False := by
      have hbc : (b : ℝ) + 1 ≤ c := by exact_mod_cast (show b + 1 ≤ c by omega)
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hbc ha.le)) ((tentCell h₁).2.trans' (tentCell h₂).1)
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hdis i j hij hi hj).elim
    · exact hij
    · exact (hdis j i hij hj hi).elim
  have gTentNonneg (x : UnitCube (m+1)) (a : GI) : 0 ≤ gTent x a := by
    exact mul_nonneg (Real.sqrt_nonneg _) (tentNonneg _ _ _)
  have gUnique (x : UnitCube (m+1)) (a b : GI) (hk : gk a = gk b)
      (ha : 0 < gTent x a) (hb : 0 < gTent x b) : a = b := by
    obtain ⟨j,i⟩ := a
    obtain ⟨k,l⟩ := b
    have hjk : j = k := congrArg Prod.fst hk
    subst k
    have hs : 0 < Real.sqrt (T j) := Real.sqrt_pos.2 (ht _)
    have hi : 0 < TaylorDyadic.tent (T j) i.val (x (outer j) : ℝ) := by
      exact (mul_pos_iff_of_pos_left hs).1 ha
    have hl : 0 < TaylorDyadic.tent (T j) l.val (x (outer j) : ℝ) := by
      exact (mul_pos_iff_of_pos_left hs).1 hb
    have he : i = l := Fin.ext (tentUnique (ht _) hi hl)
    subst l; rfl
  let gval (x : UnitCube (m+1)) (k : GKey) (a : GI) := if gk a = k then gTent x a else 0
  have gFold (x : UnitCube (m+1)) (l : List GI) (hl : l.Nodup) (k : GKey) :
      gf x l k = ∑ a ∈ l.toFinset, gval x k a := by
    induction l using List.reverseRecOn generalizing k with
    | nil => simp [gf]
    | append_singleton l a ih =>
      have hN := List.nodup_append.mp hl
      have ha : a ∉ l.toFinset := by
        intro h
        exact hN.2.2 a (by simpa using h) a (by simp) rfl
      have hUnion : (l ++ [a]).toFinset = insert a l.toFinset := by
        ext b; simp [or_comm]
      rw [hUnion, Finset.sum_insert ha]
      have he : gf x (l ++ [a]) = gsStep x (gf x l) a := by
        simp only [gf, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [he]
      by_cases hk : gk a = k
      · subst k
        simp only [gsStep, Function.update_self, gval, if_true]
        rw [ih hN.1]
        by_cases hp : 0 < gTent x a
        · have hz : (∑ b ∈ l.toFinset, gval x (gk a) b) = 0 := by
            apply Finset.sum_eq_zero
            intro b hb
            by_cases hbk : gk b = gk a
            · have hn : ¬ 0 < gTent x b := fun hp' => ha ((gUnique x b a hbk hp' hp) ▸ hb)
              simp only [gval, hbk, if_true]
              exact le_antisymm (le_of_not_gt hn) (gTentNonneg x b)
            · simp [gval, hbk]
          rw [hz, add_zero, max_eq_right (gTentNonneg x a)]
        · rw [show gTent x a = 0 from le_antisymm (le_of_not_gt hp) (gTentNonneg x a), zero_add]
          exact max_eq_left (by rw [← ih hN.1]; exact hgf x l _)
      · simp only [gsStep, Function.update_of_ne (Ne.symm hk), gval, hk, if_false, zero_add]
        exact ih hN.1 k
  have gEq (x : UnitCube (m+1)) (j : Fin m) (γ : Fin 2) :
      gf x gl (j,γ) = Real.sqrt (T j) * ∑ b ∈ (Finset.univ : Finset (Fin (J j))).filter
        (fun b => b.val % 2 = γ.val), TaylorDyadic.tent (T j) b.val (x (outer j) : ℝ) := by
    rw [gFold x gl (Finset.nodup_toList _)]
    change (∑ a ∈ (Finset.univ : Finset GI).toList.toFinset, gval x (j,γ) a) = _
    simp only [Finset.toList_toFinset]
    rw [← Finset.univ_sigma_univ, ← Finset.sum_sigma' Finset.univ (fun _ => Finset.univ)
      (fun (i : Fin m) (b : Fin (J i)) => gval x (j,γ) ⟨i,b⟩)]
    rw [Finset.sum_eq_single j]
    · rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      have hk : gk (⟨j,b⟩ : GI) = (j,γ) ↔ b.val % 2 = γ.val := by
        constructor
        · intro he; exact congrArg (fun k : GKey => k.2.val) he
        · intro he; exact congrArg (Prod.mk j) (Fin.ext he)
      simp [gval, hk, gTent]
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro b _
      have hk : gk (⟨i,b⟩ : GI) ≠ (j,γ) := fun he => hi (congrArg Prod.fst he)
      simp [gval, hk]
    · simp
  have Bform (j : Fin m) : B j = Real.sqrt (T j) * (T j / 2) := by
    change (T j) ^ ((3 : ℝ) / 2) / 2 = _
    rw [show (3 : ℝ)/2 = 1/2 + 1 by ring, Real.rpow_add (ht _), Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  let tv (x : UnitCube (m+1)) (j : Fin m) (b : Fin (J j)) : ℝ :=
    TaylorDyadic.tent (T j) b.val (x (outer j) : ℝ)
  have tvOther (x : UnitCube (m+1)) (j : Fin m) (b c : Fin (J j))
      (hb : 0 < tv x j b) (hc' : c ≠ b) : tv x j c = 0 := by
    apply le_antisymm _ (tentNonneg _ _ _)
    by_contra! hp
    exact hc' (Fin.ext (tentUnique (ht _) hp hb))
  have gfDiv (x : UnitCube (m+1)) (j : Fin m) (γ : Fin 2) :
      gf x gl (j,γ) / B j = (2 / T j) *
        ∑ b ∈ (Finset.univ : Finset (Fin (J j))).filter (fun b => b.val % 2 = γ.val), tv x j b := by
    rw [gEq, Bform]
    have hs : Real.sqrt (T j) ≠ 0 := (Real.sqrt_pos.2 (ht _)).ne'
    have hj : T j ≠ 0 := (ht _).ne'
    change Real.sqrt (T j) * (∑ b ∈ (Finset.univ : Finset (Fin (J j))).filter
      (fun b => b.val % 2 = γ.val), tv x j b) / (Real.sqrt (T j) * (T j / 2)) = _
    field_simp
  have tvSum (x : UnitCube (m+1)) (j : Fin m) (γ : Fin 2) :
      (∑ b ∈ (Finset.univ : Finset (Fin (J j))).filter (fun b => b.val % 2 = γ.val), tv x j b) ≤ T j / 2 := by
    let U : Finset (Fin (J j)) := Finset.univ.filter (fun b => b.val % 2 = γ.val)
    change (∑ b ∈ U, tv x j b) ≤ T j / 2
    by_cases hp : ∃ b ∈ U, 0 < tv x j b
    · obtain ⟨b, hb, hp⟩ := hp
      rw [Finset.sum_eq_single_of_mem b hb (fun c _ hcb => tvOther x j b c hp hcb)]
      exact tentBound (ht _).le _ _
    · have hz : (∑ b ∈ U, tv x j b) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        exact le_antisymm (le_of_not_gt (fun hh => hp ⟨b,hb,hh⟩)) (tentNonneg _ _ _)
      rw [hz]
      exact div_nonneg (ht _).le (by norm_num)
  have gRange (x : UnitCube (m+1)) (j : Fin m) (γ : Fin 2) : gf x gl (j,γ) ∈ Set.Icc (0:ℝ) (B j) := by
    refine ⟨hgf x gl _, ?_⟩
    rw [gEq, Bform]
    exact mul_le_mul_of_nonneg_left (tvSum x j γ) (Real.sqrt_nonneg _)
  let headF (x : UnitCube (m+1)) (b : O) : ℝ :=
    ∑ i : Fin (K 0), E (i,b) * (2 / h) * TaylorDyadic.tent h i.val (x 0 : ℝ)
  let outF (x : UnitCube (m+1)) (b : O) : ℝ := ∏ j : Fin m, (2 / T j) * tv x j (b j)
  have expanded (x : UnitCube (m+1)) :
      (∑ k : (v : Fin (m+1)) → Fin (K v), e k *
        (∏ v : Fin (m+1), (2 / t v) * TaylorDyadic.tent (t v) (k v).val (x v : ℝ))) =
        ∑ b : O, headF x b * outF x b := by
    let f (k : (v : Fin (m+1)) → Fin (K v)) := e k *
      (∏ v : Fin (m+1), (2 / t v) * TaylorDyadic.tent (t v) (k v).val (x v : ℝ))
    change (∑ k, f k) = _
    let eqv : Fin (K 0) × O ≃ ((v : Fin (m+1)) → Fin (K v)) := Fin.consEquiv (fun v : Fin (m+1) => Fin (K v))
    let F : Fin (K 0) × O → ℝ := fun a => f (eqv a)
    have hF1 : (∑ a : Fin (K 0) × O, F a) = ∑ k, f k :=
      Fintype.sum_equiv eqv F f (fun _ => rfl)
    have hF2 (g : Fin (K 0) × O → ℝ) : (∑ a, g a) = ∑ b : O, ∑ i : Fin (K 0), g (i,b) :=
      (Fintype.sum_prod_type g).trans (Finset.sum_comm (f := fun (i : Fin (K 0)) (b : O) => g (i,b)))
    let cat (i : Fin (K 0)) (b : O) : (v : Fin (m+1)) → Fin (K v) := Fin.cons i b
    have hprod (i : Fin (K 0)) (b : O) :
        (∏ v : Fin (m+1), (2 / t v) * TaylorDyadic.tent (t v) (cat i b v).val (x v : ℝ)) =
          ((2 / h) * TaylorDyadic.tent h i.val (x 0 : ℝ)) * outF x b := by
      rw [Fin.prod_univ_succ]
      have hhead : cat i b 0 = i := Fin.cons_zero _ _
      have htail (j : Fin m) : cat i b j.succ = b j := Fin.cons_succ _ _ _
      simp only [hhead, htail]
      rfl
    have hmul (i : Fin (K 0)) (b : O) : F (i,b) =
        (E (i,b) * (2 / h) * TaylorDyadic.tent h i.val (x 0 : ℝ)) * outF x b := by
      unfold F f
      change e (cat i b) * (∏ v : Fin (m+1), (2 / t v) *
        TaylorDyadic.tent (t v) (cat i b v).val (x v : ℝ)) = _
      rw [hprod]
      simp only [cat, E, mul_assoc]
    rw [← hF1, hF2 F]
    apply Finset.sum_congr rfl
    intro b _
    unfold headF
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => hmul i b)
  let fac (x : UnitCube (m+1)) (ξ : ParityIndex) : ℝ := ∏ j : Fin m, gf x gl (j, ξ j) / B j
  let coeff (x : UnitCube (m+1)) (ξ : ParityIndex) : ℝ := cf x ops (ξ,0) - cf x ops (ξ,1)
  have readout (x : UnitCube (m+1)) :
      (∑ b : O, headF x b * outF x b) = ∑ ξ : ParityIndex, coeff x ξ * fac x ξ := by
    by_cases hx : ∀ j : Fin m, ∃ b : Fin (J j), 0 < tv x j b
    · choose b hb using hx
      have hClosed : ∀ j : Fin m, β b j ≤ (x (outer j) : ℝ) ∧
          (x (outer j) : ℝ) ≤ (((b j).val : ℝ) + 1) * T j := by
        intro j
        exact ⟨(tentCell (hb j)).1.le, (tentCell (hb j)).2.le⟩
      have hCoeff : coeff x (parity b) = headF x b := (childSpec x).2 b hClosed
      have hParity (j : Fin m) (γ : Fin 2) : gf x gl (j,γ) / B j =
          if parity b j = γ then (2 / T j) * tv x j (b j) else 0 := by
        rw [gfDiv]
        let U : Finset (Fin (J j)) := Finset.univ.filter (fun c => c.val % 2 = γ.val)
        change (2 / T j) * (∑ c ∈ U, tv x j c) = _
        have hm : b j ∈ U ↔ parity b j = γ := by
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩
        split_ifs with hp
        · rw [Finset.sum_eq_single_of_mem _ (hm.2 hp) (fun c _ hcb => tvOther x j (b j) c (hb j) hcb)]
        · have hz : (∑ c ∈ U, tv x j c) = 0 := by
            apply Finset.sum_eq_zero
            intro c hc'
            exact tvOther x j (b j) c (hb j) (fun h' => hp (hm.1 (h' ▸ hc')))
          rw [hz, mul_zero]
      have hFac : fac x (parity b) = outF x b := by
        unfold fac outF
        apply Finset.prod_congr rfl
        intro j _
        rw [hParity, if_pos rfl]
      have hFac0 (ξ : ParityIndex) (hξ : ξ ≠ parity b) : fac x ξ = 0 := by
        have hh' : ∃ j, ξ j ≠ parity b j := by
          by_contra! hn
          exact hξ (funext hn)
        obtain ⟨j, hj⟩ := hh'
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hParity, if_neg (Ne.symm hj)])
      have hOut0 (c : O) (hc' : c ≠ b) : outF x c = 0 := by
        have hh' : ∃ j, c j ≠ b j := by
          by_contra! hn
          exact hc' (funext hn)
        obtain ⟨j, hj⟩ := hh'
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [tvOther x j (b j) (c j) (hb j) hj, mul_zero])
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) (fun c _ hc' => by rw [hOut0 c hc', mul_zero]),
        Finset.sum_eq_single_of_mem (parity b) (Finset.mem_univ _) (fun ξ _ hξ => by rw [hFac0 ξ hξ, mul_zero]),
        hCoeff, hFac]
    · push_neg at hx
      obtain ⟨j,hj⟩ := hx
      have hz (b : Fin (J j)) : tv x j b = 0 := le_antisymm (hj b) (tentNonneg _ _ _)
      have hzG (γ : Fin 2) : gf x gl (j,γ) / B j = 0 := by rw [gfDiv]; simp only [hz, Finset.sum_const_zero, mul_zero]
      have h1 (b : O) : outF x b = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hz, mul_zero])
      have h2 (ξ : ParityIndex) : fac x ξ = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (hzG (ξ j))
      simp only [h1, h2, mul_zero, Finset.sum_const_zero]
  have hNorm (x : UnitCube (m+1)) :
      (∑ ξ : ParityIndex, coeff x ξ * fac x ξ) = A * (∑ ξ : ParityIndex,
        (cf x ops (ξ,0) / A - cf x ops (ξ,1) / A) * fac x ξ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    unfold coeff
    field_simp [hA.ne']
  have hInpEval (x : UnitCube (m+1)) (v : Fin (m+1)) :
      scan.eval (fun v => (x v : ℝ)) (outputIndex (Sum.inl v)) = (x v : ℝ) := by
    rw [hscane]
    exact packInp x _ _ v
  have hPtrEval (x : UnitCube (m+1)) (ξ : ParityIndex) (s : Fin 2) :
      scan.eval (fun v => (x v : ℝ)) (outputIndex (Sum.inr (Sum.inl (ξ,s)))) = cf x ops (ξ,s) := by
    rw [hscane]
    exact packPtr x _ _ (ξ,s)
  have hGeoEval (x : UnitCube (m+1)) (j : Fin m) (γ : Fin 2) :
      scan.eval (fun v => (x v : ℝ)) (outputIndex (Sum.inr (Sum.inr (j,γ)))) = gf x gl (j,γ) := by
    rw [hscane]
    exact packGeo x _ _ (j,γ)
  refine ⟨hdepth, L, scan, hLpos, hLbd, hscanw.trans hwidth, hscost, ?_, ?_⟩
  · intro x
    dsimp only
    refine ⟨hInpEval x, ?_, ?_, ?_⟩
    · intro ξ
      rw [hPtrEval, hPtrEval]
      have hpre : ops <+: ops := ⟨[], by simp⟩
      exact ⟨(childSpec x).1 ops hpre (ξ,0), (childSpec x).1 ops hpre (ξ,1)⟩
    · intro j γ
      rw [hGeoEval]
      exact ⟨gEq x j γ, gRange x j γ⟩
    · simpa only [hPtrEval, hGeoEval, fac] using (expanded x).trans ((readout x).trans (hNorm x))
  · let D : Set (Fin (m+1) → ℝ) := Set.range (fun x : UnitCube (m+1) => fun v => (x v : ℝ))
    have hb : ∃ b : Fin S → ℝ, ∀ x ∈ D, ∀ i, b i ≤ scan.eval x i := by
      refine ⟨fun _ => 0, ?_⟩
      rintro _ ⟨x,rfl⟩ i
      rw [hscane]
      exact packNonneg x _ _ (fun k => ((childSpec x).1 ops ⟨[], by simp⟩ k).1) (hgf x gl) i
    rw [show Dscan = L + (Dscan-L) by omega]
    obtain ⟨P,hPe,hPw,hPs,_⟩ := split_network_calculus_91b1ecb8.2.2.1 _ _ _ scan D (Dscan-L) hb
    exact ⟨P, hPw, hPs, fun x => hPe ⟨x,rfl⟩⟩
  /- @proof-region region.target-node.session.4621273f65df4703 end -/

end

end Statlib.Imported
