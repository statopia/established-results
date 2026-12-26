import ProverJobs.job_paper_7a58f8b2547041b7a75601b439ce68cb.Vocabulary
import ProverJobs.job_paper_7a58f8b2547041b7a75601b439ce68cb.ProvedNodes
import ProverJobs.job_paper_7a58f8b2547041b7a75601b439ce68cb.Base

noncomputable section
open BigOperators
namespace Statlib.Imported
open TentInsertion

theorem paper_7a58f8b2547041b7a75601b439ce68cb
    (c t h : ℝ) (hc : 0 ≤ c) (hh : 0 < h) :
    ∃ Phi : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      Phi ∈ SSNN 2 2 2 5 (Real.sqrt (1 + c ^ 2)) ∧
        ∀ (H z : ℝ), 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
          Phi ![H, z] = ![H + relu (c * tentProfile t h z - H), z] ∧
          Phi ![H, z] = ![max H (c * tentProfile t h z), z]
:= by
  /- @proof-region region.root.d2a5e5afa359 begin -/
  let B : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 0, c; 0, -c]
  let A : Matrix (Fin 3) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 0, -1, -1; 0, 1, 0, 0]
  let a : ℝ := 1 / Real.sqrt 2
  let V : Matrix (Fin 5) (Fin 3) ℝ :=
    Matrix.of ![![a, a, 0], ![-a, -a, 0], ![a, -a, 0], ![-a, a, 0], ![0, 0, 1]]
  let R : Matrix (Fin 2) (Fin 5) ℝ :=
    Matrix.of ![![a, -a, a, a, 0], ![0, 0, 0, 0, 1]]
  let e : Fin 4 → ℝ := ![0, 0, -c*t, c*t]
  let b : Fin 3 → ℝ := ![0, c*h/2, 0]
  let p : ℕ → ℕ := fun k => match k with
    | 1 => 4
    | 2 => 5
    | _ => 2
  let N : ReLUNet 2 2 2 := {
    p := p
    inputWidth := rfl
    outputWidth := rfl
    positiveWidth := by intro k; fin_cases k <;> decide
    weight := fun k => match k with
      | ⟨0, _⟩ => B
      | ⟨1, _⟩ => V * A
      | ⟨2, _⟩ => R
      | ⟨k+3, hk⟩ => False.elim (by omega)
    bias := fun k => match k with
      | ⟨0, _⟩ => e
      | ⟨1, _⟩ => V.mulVec b
      | ⟨2, _⟩ => 0
      | ⟨k+3, hk⟩ => False.elim (by omega) }
  have hG : 0 < Real.sqrt (1 + c ^ 2) := by positivity
  refine ⟨N.eval, ⟨by decide, hG, N, ?_, ?_, rfl⟩, ?_⟩
  · change ∀ k : Fin 4, p k.val ≤ 5
    intro k
    fin_cases k <;> decide
  · have hI (I : Finset (Fin 4)) (h : N.admissible 1 I) :
        ¬ ((2 : Fin 4) ∈ I ∧ (3 : Fin 4) ∈ I) := by
      rintro ⟨h2, h3⟩
      apply h 2 3 h2 h3 (show (2 : Fin 4) ≠ 3 by decide)
      change (B 2, e 2) = (-B 3, -e 3)
      have hb : B 2 = -B 3 := by
        funext j
        fin_cases j <;> simp [B]
      rw [hb]
      simp [e]
    have hOpp (i j : Fin 5) (hv : V i = -V j) :
        ((V*A) i, V.mulVec b i) = (-(V*A) j, -V.mulVec b j) := by
      have hv' (k : Fin 3) : V i k = -V j k := congrFun hv k
      have hW : (V*A) i = -(V*A) j := by
        funext k
        change (V*A) i k = -((V*A) j k)
        simp only [Matrix.mul_apply, hv', neg_mul, Finset.sum_neg_distrib]
      rw [hW]
      congr 1
      simp only [Matrix.mulVec, dotProduct, hv', neg_mul, Finset.sum_neg_distrib]
    have hJ (J : Finset (Fin 5)) (h : N.admissible 2 J) :
        ¬ ((0 : Fin 5) ∈ J ∧ (1 : Fin 5) ∈ J) ∧
        ¬ ((2 : Fin 5) ∈ J ∧ (3 : Fin 5) ∈ J) := by
      constructor
      · rintro ⟨h0, h1⟩
        exact h 0 1 h0 h1 (show (0 : Fin 5) ≠ 1 by decide) (hOpp 0 1 (by funext k; fin_cases k <;> simp [V]))
      · rintro ⟨h2, h3⟩
        exact h 2 3 h2 h3 (show (2 : Fin 5) ≠ 3 by decide) (hOpp 2 3 (by funext k; fin_cases k <;> simp [V]))
    have hSup (k : Fin 3) (M : ℝ)
        (hM : ∀ I J, N.admissible (k.val + 1) I → N.admissible k.val J →
          N.submatrixNorm k I J ≤ M) :
        0 ≤ N.layerSSNP k ∧ N.layerSSNP k ≤ M := by
      let S : Set ℝ := {a | ∃ I J, N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧
        a = N.submatrixNorm k I J}
      have hzero : 0 ∈ S := by
        change ∃ I J, N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧
          0 = N.submatrixNorm k I J
        fin_cases k
        · exact ⟨∅, Finset.univ, by simp [ReLUNet.admissible], rfl, by simp [ReLUNet.submatrixNorm]⟩
        · exact ⟨∅, ∅, by simp [ReLUNet.admissible], by simp [ReLUNet.admissible],
            by simp [ReLUNet.submatrixNorm]⟩
        · exact ⟨Finset.univ, ∅, by simp [ReLUNet.admissible], by simp [ReLUNet.admissible],
            by simp [ReLUNet.submatrixNorm]⟩
      have hupper : ∀ v ∈ S, v ≤ M := by
        rintro v ⟨I, J, hI', hJ', rfl⟩
        exact hM I J hI' hJ'
      change 0 ≤ sSup S ∧ sSup S ≤ M
      exact ⟨le_csSup ⟨M, hupper⟩ hzero, csSup_le ⟨0, hzero⟩ hupper⟩
    let op {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :=
      (Matrix.toEuclideanLin M).toContinuousLinearMap
    have hrearr {m n : Type} [Fintype m] [Fintype n] (f : m ≃ n) (v : n → ℝ) :
        ‖(WithLp.toLp 2 (fun i => v (f i)) : EuclideanSpace ℝ m)‖ =
          ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ := by
      simp only [EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Fintype.sum_equiv f
        (fun i => ‖v (f i)‖ ^ 2) (fun j => ‖v j‖ ^ 2) (fun _ => rfl))
    have hreindex {m n m' n' : Type} [Fintype m] [Fintype n] [DecidableEq n]
        [Fintype m'] [Fintype n'] [DecidableEq n']
        (D : Matrix m n ℝ) (g : m' ≃ m) (f : n' ≃ n) :
        ‖op (D.submatrix g f)‖ ≤ ‖op D‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      let y : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j => x.ofLp (f.symm j))
      have hy : ‖y‖ = ‖x‖ := hrearr f.symm x.ofLp
      have hv : (D.submatrix g f).mulVec x.ofLp = fun i => D.mulVec y.ofLp (g i) := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        apply Fintype.sum_equiv f
        intro j
        change D (g i) (f j) * x.ofLp j = D (g i) (f j) * x.ofLp (f.symm (f j))
        rw [f.symm_apply_apply]
      have hout : ‖op (D.submatrix g f) x‖ = ‖op D y‖ := by
        change ‖Matrix.toEuclideanLin (D.submatrix g f) x‖ = ‖Matrix.toEuclideanLin D y‖
        simp only [Matrix.toEuclideanLin_apply, hv]
        exact hrearr g (D.mulVec y.ofLp)
      rw [hout, ← hy]
      exact (op D).le_opNorm y
    have hmul {m n q : Type} [Fintype m] [Fintype n] [DecidableEq n]
        [Fintype q] [DecidableEq q] (D : Matrix m n ℝ) (E : Matrix n q ℝ) :
        ‖op (D * E)‖ ≤ ‖op D‖ * ‖op E‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      intro x
      have hcomp : op (D * E) x = op D (op E x) := by
        change Matrix.toEuclideanLin (D * E) x = Matrix.toEuclideanLin D (Matrix.toEuclideanLin E x)
        simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
      rw [hcomp, mul_assoc]
      exact ((op D).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((op E).le_opNorm x) (norm_nonneg _))
    let U : {i : Fin 2 // i ∈ (Finset.univ : Finset (Fin 2))} ≃ Fin 2 :=
      { toFun := Subtype.val
        invFun := fun i => ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hu : (Finset.univ : Finset (Fin 2)) ≠ ∅ := Finset.univ_nonempty.ne_empty
    have h₀ : 0 ≤ N.layerSSNP 0 ∧ N.layerSSNP 0 ≤ Real.sqrt (1 + c ^ 2) := by
      apply hSup
      intro I J hi hj
      have hj' : J = Finset.univ := hj
      subst J
      have hb := (tent_hinge_restriction_bounds_97d267c1 c hc I (hI I hi)).1
      change (if I = ∅ ∨ (Finset.univ : Finset (Fin 2)) = ∅ then 0 else
        ‖op (B.submatrix (fun i : {i : Fin 4 // i ∈ I} => i.val) U)‖) ≤ _
      by_cases hI0 : I = ∅
      · simp [hI0, hG.le]
      rw [if_neg (not_or.mpr ⟨hI0, hu⟩)]
      let BI := B.submatrix (fun i : {i : Fin 4 // i ∈ I} => i.val) id
      change (if I = ∅ then 0 else ‖op BI‖) ≤ _ at hb
      rw [if_neg hI0] at hb
      exact (hreindex BI (Equiv.refl _) U).trans hb
    have h₁ : 0 ≤ N.layerSSNP 1 ∧ N.layerSSNP 1 ≤ 1 := by
      apply hSup
      intro J I hj hi
      have ha := (tent_hinge_restriction_bounds_97d267c1 c hc I (hI I hi)).2
      have hv := (split_maximum_block_2906540d.2 J (hJ J hj).1 (hJ J hj).2).1
      let iI : {i : Fin 4 // i ∈ I} → Fin 4 := Subtype.val
      let iJ : {i : Fin 5 // i ∈ J} → Fin 5 := Subtype.val
      let AI := A.submatrix id iI
      let VJ := V.submatrix iJ id
      change (if J = ∅ ∨ I = ∅ then 0 else ‖op ((V*A).submatrix iJ iI)‖) ≤ 1
      by_cases hI0 : I = ∅
      · simp [hI0]
      by_cases hJ0 : J = ∅
      · simp [hJ0]
      rw [if_neg (not_or.mpr ⟨hJ0, hI0⟩)]
      change (if I = ∅ then 0 else ‖op AI‖) ≤ 1 at ha
      change (if J = ∅ then 0 else ‖op VJ‖) ≤ 1 at hv
      rw [if_neg hI0] at ha
      rw [if_neg hJ0] at hv
      have hsub : (V*A).submatrix iJ iI = VJ * AI :=
        Matrix.submatrix_mul V A iJ (id : Fin 3 → Fin 3) iI Function.bijective_id
      rw [hsub]
      calc
        _ ≤ ‖op VJ‖ * ‖op AI‖ := hmul VJ AI
        _ ≤ 1 := by simpa using mul_le_mul hv ha (norm_nonneg (op AI)) zero_le_one
    have h₂ : 0 ≤ N.layerSSNP 2 ∧ N.layerSSNP 2 ≤ 1 := by
      apply hSup
      intro I J hi hj
      have hi' : I = Finset.univ := hi
      subst I
      have hr := (split_maximum_block_2906540d.2 J (hJ J hj).1 (hJ J hj).2).2
      change (if (Finset.univ : Finset (Fin 2)) = ∅ ∨ J = ∅ then 0 else
        ‖op (R.submatrix U (fun j : {j : Fin 5 // j ∈ J} => j.val))‖) ≤ 1
      by_cases hJ0 : J = ∅
      · simp [hJ0]
      rw [if_neg (not_or.mpr ⟨hu, hJ0⟩)]
      let RJ := R.submatrix id (fun j : {j : Fin 5 // j ∈ J} => j.val)
      change (if J = ∅ then 0 else ‖op RJ‖) ≤ 1 at hr
      rw [if_neg hJ0] at hr
      exact (hreindex RJ U (Equiv.refl _)).trans hr
    have hprod : N.ssnp = N.layerSSNP 0 * (N.layerSSNP 1 * (N.layerSSNP 2 * 1)) := by
      simp [ReLUNet.ssnp, Fin.prod_univ_succ]
    rw [hprod]
    calc
      _ ≤ Real.sqrt (1 + c ^ 2) * (1 * (1 * 1)) := by
        exact mul_le_mul h₀.2 (mul_le_mul h₁.2 (mul_le_mul_of_nonneg_right h₂.2 zero_le_one)
          (mul_nonneg h₂.1 zero_le_one) zero_le_one)
          (mul_nonneg h₁.1 (mul_nonneg h₂.1 zero_le_one)) hG.le
      _ = _ := by ring
  · intro H z hH hz
    have hz0 : 0 ≤ z := hz.1
    let x : Fin 4 → ℝ := fun i => relu ((B.mulVec ![H, z] + e) i)
    have hx : B.mulVec ![H, z] + e = ![H, z, c*(z-t), c*(t-z)] := by
      ext i
      fin_cases i <;> simp [B, e] <;> ring
    have hrelu (v : ℝ) : relu (c*v) = c * relu v := by
      rcases le_total v 0 with hv | hv
      · simp [relu, max_eq_right hv, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hv)]
      · simp [relu, max_eq_left hv, max_eq_left (mul_nonneg hc hv)]
    have hx' : x = ![H, z, c * relu (z-t), c * relu (t-z)] := by
      dsimp only [x]
      rw [hx]
      ext i
      fin_cases i
      · simp [relu, max_eq_left hH]
      · simp [relu, max_eq_left hz0]
      · exact hrelu (z-t)
      · exact hrelu (t-z)
    have hAx : A.mulVec x + b = ![H, c * tentProfile t h z, z] := by
      rw [hx']
      ext i
      fin_cases i <;> simp [A, b, tentProfile] <;> ring
    have hm : (V*A).mulVec x + V.mulVec b = V.mulVec ![H, c * tentProfile t h z, z] := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, hAx]
    have heval : N.eval ![H, z] = ![max H (c * tentProfile t h z), z] := by
      have he : N.eval ![H, z] =
          R.mulVec (fun i => relu (((V*A).mulVec x + V.mulVec b) i)) := by
        ext i
        simp [ReLUNet.eval, ReLUNet.hiddenEval, ReLUNet.affine, Matrix.mulVec, dotProduct,
          N, x, p, Fin.sum_univ_succ]
      rw [he, hm]
      exact split_maximum_block_2906540d.1 H _ z hz0
    refine ⟨?_, heval⟩
    rw [heval]
    have ht : max H (c * tentProfile t h z) = H + relu (c * tentProfile t h z - H) := by
      generalize c * tentProfile t h z = v
      rcases le_total H v with hv | hv
      · rw [max_eq_right hv, relu, max_eq_left (sub_nonneg.mpr hv)]
        ring
      · rw [max_eq_left hv, relu, max_eq_right (sub_nonpos.mpr hv), add_zero]
    rw [ht]
  /- @proof-region region.root.d2a5e5afa359 end -/

end Statlib.Imported
