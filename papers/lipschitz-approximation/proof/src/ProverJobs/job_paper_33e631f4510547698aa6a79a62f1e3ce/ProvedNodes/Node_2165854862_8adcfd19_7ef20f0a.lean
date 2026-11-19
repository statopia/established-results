import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_1686142488_06135b24_5df2c846
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2107152695_e125b1dd_5d101689
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_97128302_b476d2fe_cb7ece69

namespace PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce



open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNP then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNP))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2165854862_8adcfd19 : ∀ (D1 D2 : ℕ) (p1 p2 : ℕ → ℕ)
    (Theta1 : Representation D1 p1) (Theta2 : Representation D2 p2)
    (hcomp : p1 (D1 + 1) = p2 0)
    (p : ℕ → ℕ) (Theta : Representation (D1 + D2) p)
    (hple : ∀ k : ℕ, k ≤ D1 → p k = p1 k)
    (hpgt : ∀ k : ℕ, ¬ k ≤ D1 → p k = p2 (k - D1))
    (hWmid : ∀ (l : Fin (D1 + D2 + 1)) (hl : l.val = D1),
      Theta.W l =
        (((Theta2.W (⟨0, by omega⟩ : Fin (D2 + 1))).submatrix id (Fin.cast hcomp)) *
          (Theta1.W (⟨D1, by omega⟩ : Fin (D1 + 1)))).submatrix
          (Fin.cast (by
            have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
            have h2 : l.val + 1 - D1 = 0 + 1 := by omega
            rw [h1, h2]))
          (Fin.cast (by
            rw [hl]
            exact hple D1 (by omega))))
    (hBmid : ∀ (l : Fin (D1 + D2 + 1)) (hl : l.val = D1),
      Theta.b l = fun i =>
        ((((Theta2.W (⟨0, Nat.succ_pos D2⟩ : Fin (D2 + 1))).submatrix id
              (Fin.cast hcomp)).mulVec
            (Theta1.b (⟨D1, by omega⟩ : Fin (D1 + 1)))) +
          (Theta2.b (⟨0, Nat.succ_pos D2⟩ : Fin (D2 + 1))))
          ((Fin.cast (by
            have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
            have h2 : l.val + 1 - D1 = 0 + 1 := by omega
            rw [h1, h2])) i))
    (hWhigh : ∀ (l : Fin (D1 + D2 + 1)) (hge : ¬ l.val < D1) (hne : ¬ l.val = D1),
      Theta.W l =
        (Theta2.W (⟨l.val - (D1 + 1) + 1, by omega⟩ : Fin (D2 + 1))).submatrix
          (Fin.cast (by
            have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
            have h2 : l.val + 1 - D1 = l.val - (D1 + 1) + 1 + 1 := by omega
            rw [h1, h2]))
          (Fin.cast (by
            have h1 : p l.val = p2 (l.val - D1) := hpgt l.val (by omega)
            have h2 : l.val - D1 = l.val - (D1 + 1) + 1 := by omega
            rw [h1, h2])))
    (hBhigh : ∀ (l : Fin (D1 + D2 + 1)) (hge : ¬ l.val < D1) (hne : ¬ l.val = D1),
      Theta.b l = fun i =>
        Theta2.b (⟨l.val - (D1 + 1) + 1, by omega⟩ : Fin (D2 + 1))
          ((Fin.cast (by
            have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
            have h2 : l.val + 1 - D1 = l.val - (D1 + 1) + 1 + 1 := by omega
            rw [h1, h2])) i))
    (hk : 0 < D2) (a : D1 + 1 < D1 + D2 + 1) (b : 1 < D2 + 1),
    ssnp Theta (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1)) ≤ ssnp Theta2 (⟨1, b⟩ : Fin (D2 + 1)) := by
  /- @proof-region region.target-node.session.b9567f43f04cd660 begin -/
  intro D1 D2 p1 p2 Theta1 Theta2 hcomp p Theta hple hpgt hWmid hBmid hWhigh hBhigh hk a b
  have hbase1 := statopia_math_node_97128302_b476d2fe (D1 + D2) p Theta (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1))
  have hbase2 := statopia_math_node_97128302_b476d2fe D2 p2 Theta2 (⟨1, b⟩ : Fin (D2 + 1))
  obtain ⟨hne1, hbdd1, _, hssnp1, _⟩ := hbase1
  obtain ⟨_, hbdd2, _, hssnp2, _⟩ := hbase2
  have hrowdim : p ((D1 + 1) + 1) = p2 (1 + 1) := by
    have h := hpgt ((D1 + 1) + 1) (by omega)
    rwa [show (D1 + 1) + 1 - D1 = 1 + 1 from by omega] at h
  have hcoldim : p (D1 + 1) = p2 1 := by
    have h := hpgt (D1 + 1) (by omega)
    rwa [show D1 + 1 - D1 = 1 from by omega] at h
  have hmidrow : p (D1 + 1) = p2 (0 + 1) := by
    have h := hpgt (D1 + 1) (by omega)
    rwa [show D1 + 1 - D1 = 0 + 1 from by omega] at h
  have hmidcol : p D1 = p1 D1 := hple D1 (by omega)
  set grow : Fin (p ((D1 + 1) + 1)) → Fin (p2 (1 + 1)) := fun i => ⟨i.val, hrowdim ▸ i.isLt⟩ with hgrow
  set ecol : Fin (p (D1 + 1)) → Fin (p2 1) := fun c => ⟨c.val, hcoldim ▸ c.isLt⟩ with hecol
  have hgrow_inj : Function.Injective grow := by
    intro i j hij
    exact Fin.ext (by simpa [hgrow] using congrArg Fin.val hij)
  have hecol_inj : Function.Injective ecol := by
    intro i j hij
    exact Fin.ext (by simpa [hecol] using congrArg Fin.val hij)
  set k : Fin (D2 + 1) :=
    ⟨(↑(⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1)) - (D1 + 1) + 1), by
      rw [show (↑(⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1)) : ℕ) = D1 + 1 from rfl]
      omega⟩ with hk_def
  have hk1 : k = (⟨1, b⟩ : Fin (D2 + 1)) := by
    apply Fin.ext
    show (↑(⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1)) - (D1 + 1) + 1 : ℕ) = 1
    rw [show (↑(⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1)) : ℕ) = D1 + 1 from rfl]
    omega
  have htransW : ∀ {D : ℕ} {q : ℕ → ℕ}
      (M : (j : Fin (D + 1)) → Matrix (Fin (q (j.val + 1))) (Fin (q j.val)) ℝ)
      (j j' : Fin (D + 1)) (hj : j = j') (x : Fin (q (j.val + 1))) (y : Fin (q j.val)),
      M j x y =
        M j' (Fin.cast (by rw [← congrArg Fin.val hj]) x)
          (Fin.cast (by rw [← congrArg Fin.val hj]) y) := by
    intro D q M j j' hj x y
    subst hj
    congr 1 <;> exact Fin.ext rfl
  have htransb : ∀ {D : ℕ} {q : ℕ → ℕ}
      (B : (j : Fin (D + 1)) → Fin (q (j.val + 1)) → ℝ)
      (j j' : Fin (D + 1)) (hj : j = j') (x : Fin (q (j.val + 1))),
      B j x = B j' (Fin.cast (by rw [← congrArg Fin.val hj]) x) := by
    intro D q B j j' hj x
    subst hj
    congr 1 <;> exact Fin.ext rfl
  have hWentry : Theta.W (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1))
      = (Theta2.W (⟨1, b⟩ : Fin (D2 + 1))).submatrix grow ecol := by
    have h := hWhigh (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1)) (by simp) (by simp)
    rw [h]
    ext x y
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
    exact htransW (q := p2) Theta2.W k ⟨1, b⟩ hk1 _ _
  have hBentry : Theta.b (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1))
      = fun i => Theta2.b (⟨1, b⟩ : Fin (D2 + 1)) (grow i) := by
    have h := hBhigh (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1)) (by simp) (by simp)
    rw [h]
    funext i
    exact htransb (q := p2) Theta2.b k ⟨1, b⟩ hk1 _
  have norm_dom : ∀ {n m aa cc : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
      (e : Fin aa → Fin n) (f : Fin cc → Fin m) (he : Function.Injective e)
      (hf : Function.Injective f) (I' : Finset (Fin n)) (J' : Finset (Fin m)),
      (∀ x, e x ∈ I') → (∀ y, f y ∈ J') →
      Statlib.HighDim.MatrixAnalysis.opNorm (A.submatrix e f)
        ≤ Statlib.HighDim.MatrixAnalysis.opNorm
          (A.submatrix (I'.orderEmbOfFin rfl) (J'.orderEmbOfFin rfl)) := by
    intro n m aa cc A e f he hf I' J' hI' hJ'
    obtain ⟨-, -, -, hd, -, -, -⟩ := statopia_math_node_2107152695_e125b1dd n m A
    have hex : ∀ x : Fin aa, ∃ y : Fin I'.card, ⇑(I'.orderEmbOfFin rfl) y = e x := by
      intro x
      have hmem : e x ∈ Set.range ⇑(I'.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        simpa using hI' x
      exact hmem
    choose e₂ he₂ using hex
    have hfx : ∀ y : Fin cc, ∃ z : Fin J'.card, ⇑(J'.orderEmbOfFin rfl) z = f y := by
      intro y
      have hmem : f y ∈ Set.range ⇑(J'.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        simpa using hJ' y
      exact hmem
    choose f₂ hf₂ using hfx
    have he₂inj : Function.Injective e₂ := by
      intro x y hxy
      have h1 : e x = e y := by rw [← he₂ x, ← he₂ y, hxy]
      exact he h1
    have hf₂inj : Function.Injective f₂ := by
      intro x y hxy
      have h1 : f x = f y := by rw [← hf₂ x, ← hf₂ y, hxy]
      exact hf h1
    have key := hd I'.card J'.card aa cc
      (A.submatrix (I'.orderEmbOfFin rfl) (J'.orderEmbOfFin rfl)) e₂ f₂ he₂inj hf₂inj
    rw [Matrix.submatrix_submatrix] at key
    rw [show (⇑(I'.orderEmbOfFin rfl) ∘ e₂) = e from funext he₂,
      show (⇑(J'.orderEmbOfFin rfl) ∘ f₂) = f from funext hf₂] at key
    exact key
  have iadmiss_image : ∀ {r c r' c' : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) (bb : Fin r → ℝ)
      (W2 : Matrix (Fin r') (Fin c') ℝ) (b2 : Fin r' → ℝ)
      (e : Fin r → Fin r') (f : Fin c → Fin c') (he : Function.Injective e),
      (∀ x y, W x y = W2 (e x) (f y)) → (∀ x, bb x = b2 (e x)) →
      ∀ I, I ∈ Iadmiss W bb → I.image e ∈ Iadmiss W2 b2 := by
    intro r c r' c' W bb W2 b2 e f he hW hb I hI
    simp only [Iadmiss, Finset.mem_filter, Finset.mem_powerset] at hI ⊢
    obtain ⟨-, hI1⟩ := hI
    refine ⟨fun x _ => Finset.mem_univ x, ?_⟩
    intro i hi j hj hij
    rw [Finset.mem_image] at hi hj
    obtain ⟨i0, hi0, rfl⟩ := hi
    obtain ⟨j0, hj0, rfl⟩ := hj
    have hij0 : i0 ≠ j0 := fun h => hij (by rw [h])
    have hneg := hI1 i0 hi0 j0 hj0 hij0
    intro h
    have h1 : W2 (e i0) = -(W2 (e j0)) := congrArg Prod.fst h
    have h2 : b2 (e i0) = -(b2 (e j0)) := congrArg Prod.snd h
    apply hneg
    have hmk : (-(W j0, bb j0) : (Fin c → ℝ) × ℝ) = (-(W j0), -(bb j0)) := Prod.ext rfl rfl
    rw [hmk]
    refine Prod.ext ?_ ?_
    · funext y
      simp only [Pi.neg_apply, hW i0 y, hW j0 y, h1]
    · rw [hb i0, hb j0]
      exact h2
  set W20 : Matrix (Fin (p2 (0 + 1))) (Fin (p2 0)) ℝ :=
    Theta2.W (⟨0, Nat.succ_pos D2⟩ : Fin (D2 + 1)) with hW20
  set b20 : Fin (p2 (0 + 1)) → ℝ :=
    Theta2.b (⟨0, Nat.succ_pos D2⟩ : Fin (D2 + 1)) with hb20
  set A0 : Matrix (Fin (p2 (0 + 1))) (Fin (p1 (D1 + 1))) ℝ :=
    W20.submatrix id (Fin.cast hcomp) with hA0
  set B0 : Matrix (Fin (p1 (D1 + 1))) (Fin (p1 D1)) ℝ :=
    Theta1.W (⟨D1, by omega⟩ : Fin (D1 + 1)) with hB0
  set b10 : Fin (p1 (D1 + 1)) → ℝ :=
    Theta1.b (⟨D1, by omega⟩ : Fin (D1 + 1)) with hb10
  have hWm : Theta.W (⟨D1, by omega⟩ : Fin (D1 + D2 + 1))
      = (A0 * B0).submatrix ecol (Fin.cast hmidcol) := by
    have h := hWmid (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)) rfl
    simpa [hA0, hB0, hW20] using h
  have hBm : Theta.b (⟨D1, by omega⟩ : Fin (D1 + D2 + 1))
      = fun i => (A0.mulVec b10 + b20) (ecol i) := by
    have h := hBmid (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)) rfl
    simpa [hA0, hb10, hb20, hW20] using h
  have mat_neg : ∀ {r r1 q : ℕ} (A : Matrix (Fin r) (Fin r1) ℝ)
      (B : Matrix (Fin r1) (Fin q) ℝ) (b1 : Fin r1 → ℝ) (b2 : Fin r → ℝ) {i j : Fin r},
      (∀ y, A i y = -(A j y)) → b2 i = -(b2 j) →
      (∀ y, (A * B) i y = -((A * B) j y)) ∧
        (A.mulVec b1 + b2) i = -((A.mulVec b1 + b2) j) := by
    intro r r1 q A B b1 b2 i j hA hb
    constructor
    · intro y
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun k _ => by rw [hA k, neg_mul])
    · have h1 : (A.mulVec b1) i = ∑ k, A i k * b1 k := by
        simp only [Matrix.mulVec]
        rfl
      have h2 : (A.mulVec b1) j = ∑ k, A j k * b1 k := by
        simp only [Matrix.mulVec]
        rfl
      have h3 : (∑ k, A i k * b1 k) = -(∑ k, A j k * b1 k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun k _ => by rw [hA k, neg_mul])
      rw [Pi.add_apply, Pi.add_apply, h1, h2, hb, h3]
      ring
  have hwit : ∀ (I : Finset (Fin (p ((D1 + 1) + 1))))
      (_ : I ∈ Ifam Theta (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1)).succ)
      (J : Finset (Fin (p (D1 + 1))))
      (_ : J ∈ Ifam Theta (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1)).castSucc),
      ∃ I' ∈ Ifam Theta2 (⟨1, b⟩ : Fin (D2 + 1)).succ,
        ∃ J' ∈ Ifam Theta2 (⟨1, b⟩ : Fin (D2 + 1)).castSucc,
        Statlib.HighDim.MatrixAnalysis.opNorm
            ((Theta.W (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1))).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))
          ≤ Statlib.HighDim.MatrixAnalysis.opNorm
            ((Theta2.W (⟨1, b⟩ : Fin (D2 + 1))).submatrix (I'.orderEmbOfFin rfl) (J'.orderEmbOfFin rfl)) := by
    intro I hI J hJ
    have hIoe_inj : Function.Injective ⇑(I.orderEmbOfFin rfl) :=
      fun x y hxy => Fin.ext (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mp hxy)
    have hJoe_inj : Function.Injective ⇑(J.orderEmbOfFin rfl) :=
      fun x y hxy => Fin.ext (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mp hxy)
    have hunfI : Ifam Theta (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1)).succ
        = (if h : D1 + 1 = D1 + D2 then
            ({Finset.univ} : Finset (Finset (Fin (p ((D1 + 1) + 1)))))
          else Iadmiss (Theta.W (⟨D1 + 1, by omega⟩ : Fin (D1 + D2 + 1)))
            (Theta.b (⟨D1 + 1, by omega⟩ : Fin (D1 + D2 + 1)))) := rfl
    have hunfJ : Ifam Theta (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1)).castSucc
        = (if h : D1 = D1 + D2 then
            ({Finset.univ} : Finset (Finset (Fin (p (D1 + 1)))))
          else Iadmiss (Theta.W (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)))
            (Theta.b (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)))) := rfl
    have hunfI2 : Ifam Theta2 (⟨1, b⟩ : Fin (D2 + 1)).succ
        = (if h : 1 = D2 then
            ({Finset.univ} : Finset (Finset (Fin (p2 (1 + 1)))))
          else Iadmiss (Theta2.W (⟨1, by omega⟩ : Fin (D2 + 1)))
            (Theta2.b (⟨1, by omega⟩ : Fin (D2 + 1)))) := rfl
    have hunfJ2 : Ifam Theta2 (⟨1, b⟩ : Fin (D2 + 1)).castSucc
        = (if h : 0 = D2 then
            ({Finset.univ} : Finset (Finset (Fin (p2 (0 + 1)))))
          else Iadmiss (Theta2.W (⟨0, Nat.succ_pos D2⟩ : Fin (D2 + 1)))
            (Theta2.b (⟨0, Nat.succ_pos D2⟩ : Fin (D2 + 1)))) := rfl
    have hJmid : J ∈ Iadmiss (Theta.W (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)))
        (Theta.b (⟨D1, by omega⟩ : Fin (D1 + D2 + 1))) := by
      have h := hJ
      rw [hunfJ, dif_neg (by omega)] at h
      exact h
    have hJ2 : J.image ecol ∈ Iadmiss W20 b20 := by
      simp only [Iadmiss, Finset.mem_filter, Finset.mem_powerset] at hJmid ⊢
      obtain ⟨-, hJ1⟩ := hJmid
      refine ⟨fun x _ => Finset.mem_univ x, ?_⟩
      intro i hi j hj hij
      rw [Finset.mem_image] at hi hj
      obtain ⟨i0, hi0, rfl⟩ := hi
      obtain ⟨j0, hj0, rfl⟩ := hj
      have hij0 : i0 ≠ j0 := fun h => hij (by rw [h])
      have hneg := hJ1 i0 hi0 j0 hj0 hij0
      intro h
      have h1 : W20 (ecol i0) = -(W20 (ecol j0)) := congrArg Prod.fst h
      have h2 : b20 (ecol i0) = -(b20 (ecol j0)) := congrArg Prod.snd h
      have hA : ∀ y, A0 (ecol i0) y = -(A0 (ecol j0) y) := by
        intro y
        have hh := congrFun h1 (Fin.cast hcomp y)
        simpa [hA0, Matrix.submatrix_apply, Pi.neg_apply] using hh
      obtain ⟨hmul, hbias⟩ := mat_neg A0 B0 b10 b20 hA h2
      apply hneg
      have hw : Theta.W (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)) i0
          = -(Theta.W (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)) j0) := by
        funext y
        simpa only [hWm, Matrix.submatrix_apply, Pi.neg_apply] using hmul (Fin.cast hmidcol y)
      have hb : Theta.b (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)) i0
          = -(Theta.b (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)) j0) := by
        simpa only [hBm] using hbias
      have hmk : (-(Theta.W (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)) j0,
          Theta.b (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)) j0) : (Fin (p D1) → ℝ) × ℝ)
          = (-(Theta.W (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)) j0),
            -(Theta.b (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)) j0)) := Prod.ext rfl rfl
      rw [hmk]
      exact Prod.ext hw hb
    have hJfam : J.image ecol ∈ Ifam Theta2 (⟨1, b⟩ : Fin (D2 + 1)).castSucc := by
      rw [hunfJ2, dif_neg (by omega)]
      exact hJ2
    by_cases hD2 : D2 = 1
    · refine ⟨Finset.univ, ?_, J.image ecol, hJfam, ?_⟩
      · rw [hunfI2, dif_pos hD2.symm]
        exact Finset.mem_singleton.mpr rfl
      · rw [hWentry, Matrix.submatrix_submatrix]
        exact norm_dom (Theta2.W (⟨1, b⟩ : Fin (D2 + 1)))
          (grow ∘ ⇑(I.orderEmbOfFin rfl)) (ecol ∘ ⇑(J.orderEmbOfFin rfl))
          (hgrow_inj.comp hIoe_inj) (hecol_inj.comp hJoe_inj)
          Finset.univ (J.image ecol) (fun x => Finset.mem_univ _)
          (fun y => Finset.mem_image_of_mem ecol (Finset.orderEmbOfFin_mem J rfl y))
    · have hIad : I ∈ Iadmiss (Theta.W (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1)))
          (Theta.b (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1))) := by
        have h := hI
        rw [hunfI, dif_neg (by omega)] at h
        exact h
      have hI2 : I.image grow ∈ Iadmiss (Theta2.W (⟨1, b⟩ : Fin (D2 + 1)))
          (Theta2.b (⟨1, b⟩ : Fin (D2 + 1))) :=
        iadmiss_image (Theta.W (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1)))
          (Theta.b (⟨D1 + 1, a⟩ : Fin (D1 + D2 + 1)))
          (Theta2.W (⟨1, b⟩ : Fin (D2 + 1))) (Theta2.b (⟨1, b⟩ : Fin (D2 + 1)))
          grow ecol hgrow_inj
          (fun x y => by rw [hWentry, Matrix.submatrix_apply])
          (fun x => by rw [hBentry]) I hIad
      refine ⟨I.image grow, ?_, J.image ecol, hJfam, ?_⟩
      · rw [hunfI2, dif_neg (by omega)]
        exact hI2
      · rw [hWentry, Matrix.submatrix_submatrix]
        exact norm_dom (Theta2.W (⟨1, b⟩ : Fin (D2 + 1)))
          (grow ∘ ⇑(I.orderEmbOfFin rfl)) (ecol ∘ ⇑(J.orderEmbOfFin rfl))
          (hgrow_inj.comp hIoe_inj) (hecol_inj.comp hJoe_inj)
          (I.image grow) (J.image ecol)
          (fun x => Finset.mem_image_of_mem grow (Finset.orderEmbOfFin_mem I rfl x))
          (fun y => Finset.mem_image_of_mem ecol (Finset.orderEmbOfFin_mem J rfl y))
  rw [hssnp1, hssnp2]
  refine csSup_le hne1 ?_
  rintro v ⟨I, hI, J, hJ, rfl⟩
  obtain ⟨I', hI', J', hJ', hle⟩ := hwit I hI J hJ
  exact le_trans hle (le_csSup hbdd2 ⟨I', hI', J', hJ', rfl⟩)
  /- @proof-region region.target-node.session.b9567f43f04cd660 end -/

end Statlib.Imported

