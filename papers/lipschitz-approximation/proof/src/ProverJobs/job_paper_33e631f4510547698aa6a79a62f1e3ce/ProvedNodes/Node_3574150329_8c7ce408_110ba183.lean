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
theorem statopia_math_node_3574150329_8c7ce408 : ∀ (D q : ℕ) (hq : 0 < q) (p : ℕ → ℕ) (hp1 : p (D + 1) = 1)
    (Theta : Representation D p) (C : Fin (p (D + 1)) → ℝ),
    let pq : ℕ → ℕ := fun k => p (min k (D + 1))
    let Wq : (l : Fin (D + q + 1)) →
        Matrix (Fin (pq (l.val + 1))) (Fin (pq l.val)) ℝ :=
      fun l =>
        if h1 : l.val < D then
          (Theta.W ⟨l.val, by omega⟩).submatrix
            (Fin.cast (by
              show p (min (l.val + 1) (D + 1)) = p (l.val + 1)
              rw [min_eq_left (by
                show l.val + 1 ≤ D + 1
                omega)]))
            (Fin.cast (by
              show p (min l.val (D + 1)) = p l.val
              rw [min_eq_left (by
                show l.val ≤ D + 1
                omega)]))
        else if h2 : l.val = D then
          (Theta.W ⟨D, by omega⟩).submatrix
            (Fin.cast (by
              show p (min (l.val + 1) (D + 1)) = p (D + 1)
              rw [h2]
              simp))
            (Fin.cast (by
              show p (min l.val (D + 1)) = p D
              rw [h2, min_eq_left (by
                show D ≤ D + 1
                omega)]))
        else
          (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ).submatrix
            (Fin.cast (by
              show p (min (l.val + 1) (D + 1)) = p (D + 1)
              rw [min_eq_right (by
                show D + 1 ≤ l.val + 1
                omega)]))
            (Fin.cast (by
              show p (min l.val (D + 1)) = p (D + 1)
              rw [min_eq_right (by
                show D + 1 ≤ l.val
                omega)]))
    let bq : (l : Fin (D + q + 1)) → Fin (pq (l.val + 1)) → ℝ :=
      fun l =>
        if h1 : l.val < D then
          (fun i => Theta.b ⟨l.val, by omega⟩
            (Fin.cast (by
              show p (min (l.val + 1) (D + 1)) = p (l.val + 1)
              rw [min_eq_left (by
                show l.val + 1 ≤ D + 1
                omega)]) i))
        else if h2 : l.val = D then
          (fun i => Theta.b ⟨D, by omega⟩
              (Fin.cast (by
                show p (min (l.val + 1) (D + 1)) = p (D + 1)
                rw [h2]
                simp) i)
            + C (Fin.cast (by
                show p (min (l.val + 1) (D + 1)) = p (D + 1)
                rw [h2]
                simp) i))
        else
          (fun i =>
            if l.val = D + q then
              - C (Fin.cast (by
                  show p (min (l.val + 1) (D + 1)) = p (D + 1)
                  rw [min_eq_right (by
                    show D + 1 ≤ l.val + 1
                    omega)]) i)
            else 0)
    rho (⟨Wq, bq⟩ : Representation (D + q) pq) = rho Theta := by
  /- @proof-region region.target-node.session.ec7484d7582ddbcf begin -/
  intro D q hq p hp1 Theta C
  let pq : ℕ → ℕ := fun k => p (min k (D + 1))
  let Wq : (l : Fin (D + q + 1)) → Matrix (Fin (pq (l.val + 1))) (Fin (pq l.val)) ℝ :=
    fun l =>
      if h1 : l.val < D then
        (Theta.W ⟨l.val, by omega⟩).submatrix
          (Fin.cast (by
            show p (min (l.val + 1) (D + 1)) = p (l.val + 1)
            rw [min_eq_left (by
              show l.val + 1 ≤ D + 1
              omega)]))
          (Fin.cast (by
            show p (min l.val (D + 1)) = p l.val
            rw [min_eq_left (by
              show l.val ≤ D + 1
              omega)]))
      else if h2 : l.val = D then
        (Theta.W ⟨D, by omega⟩).submatrix
          (Fin.cast (by
            show p (min (l.val + 1) (D + 1)) = p (D + 1)
            rw [h2]
            simp))
          (Fin.cast (by
            show p (min l.val (D + 1)) = p D
            rw [h2, min_eq_left (by
              show D ≤ D + 1
              omega)]))
      else
        (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ).submatrix
          (Fin.cast (by
            show p (min (l.val + 1) (D + 1)) = p (D + 1)
            rw [min_eq_right (by
              show D + 1 ≤ l.val + 1
              omega)]))
          (Fin.cast (by
            show p (min l.val (D + 1)) = p (D + 1)
            rw [min_eq_right (by
              show D + 1 ≤ l.val
              omega)]))
  let bq : (l : Fin (D + q + 1)) → Fin (pq (l.val + 1)) → ℝ :=
    fun l =>
      if h1 : l.val < D then
        (fun i => Theta.b ⟨l.val, by omega⟩
          (Fin.cast (by
            show p (min (l.val + 1) (D + 1)) = p (l.val + 1)
            rw [min_eq_left (by
              show l.val + 1 ≤ D + 1
              omega)]) i))
      else if h2 : l.val = D then
        (fun i => Theta.b ⟨D, by omega⟩
            (Fin.cast (by
              show p (min (l.val + 1) (D + 1)) = p (D + 1)
              rw [h2]
              simp) i)
          + C (Fin.cast (by
              show p (min (l.val + 1) (D + 1)) = p (D + 1)
              rw [h2]
              simp) i))
      else
        (fun i =>
          if l.val = D + q then
            - C (Fin.cast (by
                show p (min (l.val + 1) (D + 1)) = p (D + 1)
                rw [min_eq_right (by
                  show D + 1 ≤ l.val + 1
                  omega)]) i)
          else 0)
  change rho (⟨Wq, bq⟩ : Representation (D + q) pq) = rho Theta
  have hpq_le : ∀ k : ℕ, k ≤ D + 1 → pq k = p k := by
    intro k hk
    show p (min k (D + 1)) = p k
    rw [min_eq_left hk]
  have hpq_gt : ∀ k : ℕ, D + 1 ≤ k → pq k = p (D + 1) := by
    intro k hk
    show p (min k (D + 1)) = p (D + 1)
    rw [min_eq_right hk]
  have hopN_nonneg : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm A :=
    fun A => (statopia_math_node_2107152695_e125b1dd _ _ A).1
  have hopN_inj : ∀ {r1 n1 r' n' : ℕ} (A1 : Matrix (Fin r1) (Fin n1) ℝ)
      (e : Fin r' → Fin r1) (f : Fin n' → Fin n1),
      Function.Injective e → Function.Injective f →
      Statlib.HighDim.MatrixAnalysis.opNorm (A1.submatrix e f) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm A1 :=
    fun A1 e f he hf =>
      (statopia_math_node_2107152695_e125b1dd _ _ A1).2.2.2.1 _ _ _ _ A1 e f he hf
  have hopN_bij : ∀ {r1 n1 r' n' : ℕ} (A1 : Matrix (Fin r1) (Fin n1) ℝ)
      (e : Fin r' → Fin r1) (f : Fin n' → Fin n1),
      Function.Bijective e → Function.Bijective f →
      Statlib.HighDim.MatrixAnalysis.opNorm (A1.submatrix e f) =
        Statlib.HighDim.MatrixAnalysis.opNorm A1 :=
    fun A1 e f he hf =>
      (statopia_math_node_2107152695_e125b1dd _ _ A1).2.2.2.2.1 _ _ _ _ A1 e f he hf
  have hopN_one_sub : ∀ {r1 r' n' : ℕ} (e : Fin r' → Fin r1) (f : Fin n' → Fin r1),
      Function.Injective e → Function.Injective f →
      Statlib.HighDim.MatrixAnalysis.opNorm ((1 : Matrix (Fin r1) (Fin r1) ℝ).submatrix e f) ≤ 1 :=
    fun e f he hf =>
      (statopia_math_node_2107152695_e125b1dd 0 0 (0 : Matrix (Fin 0) (Fin 0) ℝ)).2.2.2.2.2.1
        _ _ _ e f he hf
  have hopN_one : Statlib.HighDim.MatrixAnalysis.opNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
    (statopia_math_node_2107152695_e125b1dd 0 0 (0 : Matrix (Fin 0) (Fin 0) ℝ)).2.2.2.2.2.2
  have hIadmissImage : ∀ {r n r' n' : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) (u : Fin r → ℝ)
      (e : Fin r' → Fin r) (f : Fin n' → Fin n),
      Function.Injective e → Function.Surjective f →
      ∀ (I : Finset (Fin r')),
        I ∈ Iadmiss (A.submatrix e f) (fun i => u (e i)) → I.image e ∈ Iadmiss A u := by
    intro r n r' n' A u e f he hf I hI
    rw [Iadmiss, Finset.mem_filter, Finset.mem_powerset] at hI
    rw [Iadmiss, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro i hi j hj hij
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
    have hne : i' ≠ j' := fun h => hij (by rw [h])
    have hcontra := hI.2 i' hi' j' hj' hne
    intro hpair
    have h1 : A (e i') = -(A (e j')) := congrArg Prod.fst hpair
    have h2 : u (e i') = -(u (e j')) := congrArg Prod.snd hpair
    have hm : (A.submatrix e f) i' = -((A.submatrix e f) j') := by
      funext k
      show A (e i') (f k) = -(A (e j') (f k))
      rw [h1]
      simp
    exact hcontra (Prod.ext hm h2)
  have henum : ∀ {m r : ℕ} (e : Fin m → Fin r) (he : Function.Injective e) (I : Finset (Fin m)),
      ∃ (Φ : Fin I.card → Fin (I.image e).card), Function.Bijective Φ ∧
        ∀ k, (I.image e).orderEmbOfFin rfl (Φ k) = e (I.orderEmbOfFin rfl k) := by
    intro m r e he I
    classical
    set s := I.image e with hs
    set Φ : Fin I.card → Fin s.card := fun k =>
      (s.orderIsoOfFin rfl).symm ⟨e (I.orderEmbOfFin rfl k),
        Finset.mem_image.mpr ⟨_, Finset.orderEmbOfFin_mem I rfl k, rfl⟩⟩ with hΦ
    have key : ∀ k : Fin I.card, s.orderEmbOfFin rfl (Φ k) = e (I.orderEmbOfFin rfl k) := by
      intro k
      rw [hΦ]
      dsimp only
      rw [← Finset.coe_orderIsoOfFin_apply]
      simp
    refine ⟨Φ, ⟨?_, ?_⟩, fun k => key k⟩
    · intro a b hab
      have h1 : e (I.orderEmbOfFin rfl a) = e (I.orderEmbOfFin rfl b) := by
        rw [← key a, ← key b, hab]
      exact (I.orderEmbOfFin rfl).injective (he h1)
    · intro n
      obtain ⟨a, ha, hxa⟩ :=
        Finset.mem_image.mp (by rw [← hs]; exact Finset.orderEmbOfFin_mem s rfl n)
      have hmem : a ∈ Finset.univ.image (I.orderEmbOfFin rfl) := by
        rw [Finset.image_orderEmbOfFin_univ]
        exact ha
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hmem
      refine ⟨k, ?_⟩
      have h2 : s.orderEmbOfFin rfl (Φ k) = s.orderEmbOfFin rfl n := by
        rw [key k, hk]
        exact hxa
      exact (s.orderEmbOfFin rfl).injective h2
  have hopNormImage : ∀ {r n r' n' : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
      (e : Fin r' → Fin r) (f : Fin n' → Fin n),
      Function.Injective e → Function.Injective f →
      ∀ (I : Finset (Fin r')) (J : Finset (Fin n')),
        Statlib.HighDim.MatrixAnalysis.opNorm
            ((A.submatrix e f).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))
          = Statlib.HighDim.MatrixAnalysis.opNorm
            (A.submatrix ((I.image e).orderEmbOfFin rfl) ((J.image f).orderEmbOfFin rfl)) := by
    intro r n r' n' A e f he hf I J
    obtain ⟨Φ, hΦbij, hΦkey⟩ := henum e he I
    obtain ⟨Ψ, hΨbij, hΨkey⟩ := henum f hf J
    have hsq1 : (e ∘ I.orderEmbOfFin rfl) = (((I.image e).orderEmbOfFin rfl) ∘ Φ) :=
      funext fun k => (hΦkey k).symm
    have hsq2 : (f ∘ J.orderEmbOfFin rfl) = (((J.image f).orderEmbOfFin rfl) ∘ Ψ) :=
      funext fun k => (hΨkey k).symm
    rw [Matrix.submatrix_submatrix, hsq1, hsq2, ← Matrix.submatrix_submatrix]
    exact hopN_bij (A.submatrix ((I.image e).orderEmbOfFin rfl) ((J.image f).orderEmbOfFin rfl))
      Φ Ψ hΦbij hΨbij
  have hinjT : ∀ {a b : ℕ} (h : a = b), Function.Injective (Fin.cast h) := by
    intro a b h x y hxy
    apply Fin.ext
    simpa using congrArg Fin.val hxy
  have hleftT : ∀ {a b : ℕ} (h : a = b) (x : Fin b), Fin.cast h (Fin.cast h.symm x) = x := by
    intro a b h x
    exact Fin.ext rfl
  have hsurjT : ∀ {a b : ℕ} (h : a = b), Function.Surjective (Fin.cast h) := by
    intro a b h y
    exact ⟨Fin.cast h.symm y, hleftT h y⟩
  have hroundT : ∀ {a b : ℕ} (h : a = b) (X : Finset (Fin b)),
      (X.image (Fin.cast h.symm)).image (Fin.cast h) = X := by
    intro a b h X
    rw [Finset.image_image]
    rw [show (Fin.cast h) ∘ (Fin.cast h.symm) = id from funext fun x => hleftT h x,
      Finset.image_id]
  have hunivT : ∀ {a b : ℕ} (h : a = b),
      (Finset.univ : Finset (Fin a)).image (Fin.cast h) = Finset.univ := by
    intro a b h
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => ⟨Fin.cast h.symm y, hleftT h y⟩⟩
  have hIadmImg : ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) (u : Fin r → ℝ)
      {r' n' : ℕ} (h1' : r' = r) (h0' : n' = n),
      (Iadmiss (A.submatrix (Fin.cast h1') (Fin.cast h0'))
        (fun i => u (Fin.cast h1' i))).image (fun I => I.image (Fin.cast h1')) =
        Iadmiss A u := by
    intro r n A u r' n' h1' h0'
    apply Finset.ext
    intro X
    constructor
    · intro hX
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hX
      exact hIadmissImage A u (Fin.cast h1') (Fin.cast h0') (hinjT h1') (hsurjT h0') I hI
    · intro hX
      have hA : (A.submatrix (Fin.cast h1') (Fin.cast h0')).submatrix
          (Fin.cast h1'.symm) (Fin.cast h0'.symm) = A := by
        rw [Matrix.submatrix_submatrix]
        rw [show (Fin.cast h1') ∘ (Fin.cast h1'.symm) = id from funext fun x => hleftT h1' x,
          show (Fin.cast h0') ∘ (Fin.cast h0'.symm) = id from funext fun x => hleftT h0' x]
        ext i j
        simp
      have hu : ((fun i => u (Fin.cast h1' i)) ∘ (Fin.cast h1'.symm)) = u := by
        funext i
        simp only [Function.comp_apply, hleftT h1' i]
      rw [← hA, ← hu] at hX
      exact Finset.mem_image.mpr ⟨X.image (Fin.cast h1'.symm),
        hIadmissImage (A.submatrix (Fin.cast h1') (Fin.cast h0')) (fun i => u (Fin.cast h1' i))
          (Fin.cast h1'.symm) (Fin.cast h0'.symm) (hinjT h1'.symm) (hsurjT h0'.symm) X hX,
        hroundT h1' X⟩
  have hInd : ∀ (k : ℕ) (hk : k ≤ D + q + 1) (hk' : k ≤ D + 1) (hkD : k ≤ D),
      (IfamAux (D + q) pq (⟨Wq, bq⟩ : Representation (D + q) pq) k hk).image
        (fun I => I.image (Fin.cast (hpq_le k hk'))) =
      IfamAux D p Theta k hk' := by
    intro k
    induction k with
    | zero =>
      intro hk hk' hkD
      simp only [IfamAux, Finset.image_singleton, hunivT (hpq_le 0 hk')]
    | succ m ih =>
      intro hk hk' hkD
      have hmD : m < D := by omega
      rw [show IfamAux (D + q) pq (⟨Wq, bq⟩ : Representation (D + q) pq) (Nat.succ m) hk
            = Iadmiss (Wq ⟨m, by omega⟩) (bq ⟨m, by omega⟩) from by
          simp only [IfamAux]
          rw [dif_neg (by omega : ¬ (m = D + q))],
        show IfamAux D p Theta (Nat.succ m) hk'
            = Iadmiss (Theta.W ⟨m, by omega⟩) (Theta.b ⟨m, by omega⟩) from by
          simp only [IfamAux]
          rw [dif_neg (by omega : ¬ (m = D))]]
      rw [show Wq ⟨m, by omega⟩ = (Theta.W ⟨m, by omega⟩).submatrix
            (Fin.cast (hpq_le (m + 1) (by omega))) (Fin.cast (hpq_le m (by omega))) from by
          dsimp only [Wq]
          rw [dif_pos hmD],
        show bq ⟨m, by omega⟩ = fun i =>
            Theta.b ⟨m, by omega⟩ (Fin.cast (hpq_le (m + 1) (by omega)) i) from by
          dsimp only [bq]
          rw [dif_pos hmD]]
      exact hIadmImg (Theta.W ⟨m, by omega⟩) (Theta.b ⟨m, by omega⟩)
        (hpq_le (m + 1) (by omega)) (hpq_le m (by omega))

  have hfac : ∀ j : Fin (D + q + 1),
      ssnp (⟨Wq, bq⟩ : Representation (D + q) pq) j =
        (if j.val ≤ D then
          ssnp Theta ⟨min j.val D, Nat.lt_succ_of_le (min_le_right _ _)⟩ else 1) := by
    intro j
    by_cases h1 : j.val < D
    · rw [if_pos (show j.val ≤ D by omega)]
      rw [show (⟨min j.val D, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (D + 1))
            = ⟨j.val, by omega⟩ from Fin.ext (min_eq_left (le_of_lt h1))]
      have hinjT : ∀ {a b : ℕ} (h : a = b), Function.Injective (Fin.cast h) := by
        intro a b h x y hxy
        apply Fin.ext
        simpa using congrArg Fin.val hxy
      have hleftT : ∀ {a b : ℕ} (h : a = b) (x : Fin b), Fin.cast h (Fin.cast h.symm x) = x := by
        intro a b h x
        exact Fin.ext rfl
      have hsurjT : ∀ {a b : ℕ} (h : a = b), Function.Surjective (Fin.cast h) := by
        intro a b h y
        exact ⟨Fin.cast h.symm y, hleftT h y⟩
      have hroundT : ∀ {a b : ℕ} (h : a = b) (X : Finset (Fin b)),
          (X.image (Fin.cast h.symm)).image (Fin.cast h) = X := by
        intro a b h X
        rw [Finset.image_image]
        rw [show (Fin.cast h) ∘ (Fin.cast h.symm) = id from funext fun x => hleftT h x,
          Finset.image_id]
      have hunivT : ∀ {a b : ℕ} (h : a = b),
          (Finset.univ : Finset (Fin a)).image (Fin.cast h) = Finset.univ := by
        intro a b h
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun _ => trivial, fun _ => ⟨Fin.cast h.symm y, hleftT h y⟩⟩
      have hIadmImg : ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) (u : Fin r → ℝ)
          {r' n' : ℕ} (h1' : r' = r) (h0' : n' = n),
          (Iadmiss (A.submatrix (Fin.cast h1') (Fin.cast h0'))
            (fun i => u (Fin.cast h1' i))).image (fun I => I.image (Fin.cast h1')) =
            Iadmiss A u := by
        intro r n A u r' n' h1' h0'
        apply Finset.ext
        intro X
        constructor
        · intro hX
          obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hX
          exact hIadmissImage A u (Fin.cast h1') (Fin.cast h0') (hinjT h1') (hsurjT h0') I hI
        · intro hX
          have hA : (A.submatrix (Fin.cast h1') (Fin.cast h0')).submatrix
              (Fin.cast h1'.symm) (Fin.cast h0'.symm) = A := by
            rw [Matrix.submatrix_submatrix]
            rw [show (Fin.cast h1') ∘ (Fin.cast h1'.symm) = id from funext fun x => hleftT h1' x,
              show (Fin.cast h0') ∘ (Fin.cast h0'.symm) = id from funext fun x => hleftT h0' x]
            ext i j
            simp
          have hu : ((fun i => u (Fin.cast h1' i)) ∘ (Fin.cast h1'.symm)) = u := by
            funext i
            simp only [Function.comp_apply, hleftT h1' i]
          rw [← hA, ← hu] at hX
          exact Finset.mem_image.mpr ⟨X.image (Fin.cast h1'.symm),
            hIadmissImage (A.submatrix (Fin.cast h1') (Fin.cast h0')) (fun i => u (Fin.cast h1' i))
              (Fin.cast h1'.symm) (Fin.cast h0'.symm) (hinjT h1'.symm) (hsurjT h0'.symm) X hX,
            hroundT h1' X⟩
      have hInd : ∀ (k : ℕ) (hk : k ≤ D + q + 1) (hk' : k ≤ D + 1) (hkj : k ≤ j.val + 1),
          (IfamAux (D + q) pq (⟨Wq, bq⟩ : Representation (D + q) pq) k hk).image
            (fun I => I.image (Fin.cast (hpq_le k hk'))) =
          IfamAux D p Theta k hk' := by
        intro k
        induction k with
        | zero =>
          intro hk hk' hkj
          simp only [IfamAux, Finset.image_singleton, hunivT (hpq_le 0 hk')]
        | succ m ih =>
          intro hk hk' hkj
          have hmD : m < D := by omega
          rw [show IfamAux (D + q) pq (⟨Wq, bq⟩ : Representation (D + q) pq) (Nat.succ m) hk
                = Iadmiss (Wq ⟨m, by omega⟩) (bq ⟨m, by omega⟩) from by
              simp only [IfamAux]
              rw [dif_neg (by omega : ¬ (m = D + q))],
            show IfamAux D p Theta (Nat.succ m) hk'
                = Iadmiss (Theta.W ⟨m, by omega⟩) (Theta.b ⟨m, by omega⟩) from by
              simp only [IfamAux]
              rw [dif_neg (by omega : ¬ (m = D))]]
          rw [show Wq ⟨m, by omega⟩ = (Theta.W ⟨m, by omega⟩).submatrix
                (Fin.cast (hpq_le (m + 1) (by omega))) (Fin.cast (hpq_le m (by omega))) from by
              dsimp only [Wq]
              rw [dif_pos hmD],
            show bq ⟨m, by omega⟩ = fun i =>
                Theta.b ⟨m, by omega⟩ (Fin.cast (hpq_le (m + 1) (by omega)) i) from by
              dsimp only [bq]
              rw [dif_pos hmD]]
          exact hIadmImg (Theta.W ⟨m, by omega⟩) (Theta.b ⟨m, by omega⟩)
            (hpq_le (m + 1) (by omega)) (hpq_le m (by omega))
      obtain ⟨hne, hbd, hnn, hssnp, -⟩ :=
        statopia_math_node_97128302_b476d2fe (D + q) pq (⟨Wq, bq⟩ : Representation (D + q) pq) j
      obtain ⟨hne', hbd', hnn', hssnp', -⟩ :=
        statopia_math_node_97128302_b476d2fe D p Theta ⟨j.val, by omega⟩
      rw [hssnp, hssnp']
      have hrowq : (Ifam (⟨Wq, bq⟩ : Representation (D + q) pq) j.succ).image
          (fun I => I.image (Fin.cast (hpq_le (j.val + 1) (by omega)))) =
          Ifam Theta (⟨j.val, by omega⟩ : Fin (D + 1)).succ :=
        hInd (j.val + 1) (by omega) (by omega) (by omega)
      have hcolq : (Ifam (⟨Wq, bq⟩ : Representation (D + q) pq) j.castSucc).image
          (fun I => I.image (Fin.cast (hpq_le j.val (by omega)))) =
          Ifam Theta (⟨j.val, by omega⟩ : Fin (D + 1)).castSucc :=
        hInd j.val (by omega) (by omega) (by omega)
      have hWj : (⟨Wq, bq⟩ : Representation (D + q) pq).W j = (Theta.W ⟨j.val, by omega⟩).submatrix
          (Fin.cast (hpq_le (j.val + 1) (by omega))) (Fin.cast (hpq_le j.val (by omega))) := by
        dsimp only [Wq]
        rw [dif_pos h1]
      refine le_antisymm ?_ ?_
      · refine csSup_le hne ?_
        rintro v ⟨I, hI, J, hJ, rfl⟩
        have hI' : I.image (Fin.cast (hpq_le (j.val + 1) (by omega))) ∈
            Ifam Theta (⟨j.val, by omega⟩ : Fin (D + 1)).succ := by
          rw [← hrowq]
          exact Finset.mem_image.mpr ⟨I, hI, rfl⟩
        have hJ' : J.image (Fin.cast (hpq_le j.val (by omega))) ∈
            Ifam Theta (⟨j.val, by omega⟩ : Fin (D + 1)).castSucc := by
          rw [← hcolq]
          exact Finset.mem_image.mpr ⟨J, hJ, rfl⟩
        rw [hWj]
        exact le_csSup hbd' ⟨_, hI', _, hJ',
          hopNormImage (Theta.W ⟨j.val, by omega⟩) (Fin.cast (hpq_le (j.val + 1) (by omega)))
            (Fin.cast (hpq_le j.val (by omega))) (hinjT (hpq_le (j.val + 1) (by omega)))
            (hinjT (hpq_le j.val (by omega))) I J⟩
      · refine csSup_le hne' ?_
        rintro v ⟨I', hI', J', hJ', rfl⟩
        rw [← hrowq] at hI'
        rw [← hcolq] at hJ'
        obtain ⟨I, hI, hFI⟩ := Finset.mem_image.mp hI'
        obtain ⟨J, hJ, hFJ⟩ := Finset.mem_image.mp hJ'
        refine le_csSup hbd ⟨I, hI, J, hJ, ?_⟩
        rw [← hFI, ← hFJ, hWj]
        exact (hopNormImage (Theta.W ⟨j.val, by omega⟩) (Fin.cast (hpq_le (j.val + 1) (by omega)))
          (Fin.cast (hpq_le j.val (by omega))) (hinjT (hpq_le (j.val + 1) (by omega)))
          (hinjT (hpq_le j.val (by omega))) I J).symm
    · by_cases h2 : j.val = D
      · rw [if_pos (show j.val ≤ D by omega)]
        rw [show (⟨min j.val D, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (D + 1))
              = ⟨D, by omega⟩ from Fin.ext (by
                show min j.val D = D
                rw [min_eq_left (le_of_eq h2), h2])]
        rw [show ssnp (⟨Wq, bq⟩ : Representation (D + q) pq) j =
            ssnp (⟨Wq, bq⟩ : Representation (D + q) pq) (⟨D, by omega⟩ : Fin (D + q + 1)) from
          congrArg (ssnp (⟨Wq, bq⟩ : Representation (D + q) pq)) (Fin.ext h2)]
        have hrow1 : pq (D + 1) = p (D + 1) := hpq_le (D + 1) (by omega)
        have hcol1 : pq D = p D := hpq_le D (by omega)
        haveI hs : Subsingleton (Fin (pq (D + 1))) :=
          ⟨fun a b => Fin.ext (by
            have ha := a.isLt
            have hb := b.isLt
            have h1' := hrow1
            have h2' := hp1
            omega)⟩
        obtain ⟨hne, hbd, hnn, hssnp, -⟩ :=
          statopia_math_node_97128302_b476d2fe (D + q) pq (⟨Wq, bq⟩ : Representation (D + q) pq)
            ⟨D, by omega⟩
        obtain ⟨hne', hbd', hnn', hssnp', -⟩ :=
          statopia_math_node_97128302_b476d2fe D p Theta ⟨D, by omega⟩
        rw [hssnp, hssnp']
        have hrowθ : Ifam Theta (⟨D, by omega⟩ : Fin (D + 1)).succ = {Finset.univ} := by
          show IfamAux D p Theta (D + 1) (by omega) = {Finset.univ}
          simp only [IfamAux]
          simp
        have hrowq : Ifam (⟨Wq, bq⟩ : Representation (D + q) pq)
            (⟨D, by omega⟩ : Fin (D + q + 1)).succ =
            Iadmiss (Wq ⟨D, by omega⟩) (bq ⟨D, by omega⟩) := by
          show IfamAux (D + q) pq (⟨Wq, bq⟩ : Representation (D + q) pq) (D + 1) (by omega) =
            Iadmiss (Wq ⟨D, by omega⟩) (bq ⟨D, by omega⟩)
          simp only [IfamAux]
          rw [dif_neg (by omega : ¬ (D = D + q))]
        have hcolq : (Ifam (⟨Wq, bq⟩ : Representation (D + q) pq)
              (⟨D, by omega⟩ : Fin (D + q + 1)).castSucc).image
            (fun J => J.image (Fin.cast hcol1)) =
            Ifam Theta (⟨D, by omega⟩ : Fin (D + 1)).castSucc :=
          hInd D (by omega) (by omega) (by omega)
        have hWq : (⟨Wq, bq⟩ : Representation (D + q) pq).W ⟨D, by omega⟩ =
            (Theta.W ⟨D, by omega⟩).submatrix (Fin.cast hrow1) (Fin.cast hcol1) := by
          dsimp only [Wq]
          rw [dif_neg (by simp : ¬ ((⟨D, by omega⟩ : Fin (D + q + 1)).val < D)),
            dif_pos (show ((⟨D, by omega⟩ : Fin (D + q + 1)).val) = D from rfl)]
        have hfactor : ∀ {n pt r r' c : ℕ} (A2 : Matrix (Fin n) (Fin pt) ℝ) (g : Fin r → Fin n)
            (g' : Fin r' → Fin n) (h : Fin c → Fin pt) (φ : Fin r → Fin r'),
            Function.Injective g → g' ∘ φ = g →
            Statlib.HighDim.MatrixAnalysis.opNorm (A2.submatrix g h) ≤
              Statlib.HighDim.MatrixAnalysis.opNorm (A2.submatrix g' h) := by
          intro n pt r r' c A2 g g' h φ hg hcomp
          have hφinj : Function.Injective φ := by
            intro a b hab
            have hh : g a = g b := by
              refine ((congrFun hcomp a).symm).trans ?_
              refine (congrArg g' hab).trans ?_
              exact congrFun hcomp b
            exact hg hh
          have hEq : A2.submatrix g h = (A2.submatrix g' h).submatrix φ id := by
            rw [Matrix.submatrix_submatrix, hcomp]
            simp
          rw [hEq]
          exact hopN_inj (A2.submatrix g' h) φ id hφinj (fun x y hxy => hxy)
        have hfactorC : ∀ {n pt r c c' : ℕ} (A2 : Matrix (Fin n) (Fin pt) ℝ) (g : Fin r → Fin n)
            (h : Fin c → Fin pt) (h' : Fin c' → Fin pt) (ψ : Fin c → Fin c'),
            Function.Injective h → h' ∘ ψ = h →
            Statlib.HighDim.MatrixAnalysis.opNorm (A2.submatrix g h) ≤
              Statlib.HighDim.MatrixAnalysis.opNorm (A2.submatrix g h') := by
          intro n pt r c c' A2 g h h' ψ hh hcomp
          have hψinj : Function.Injective ψ := by
            intro a b hab
            have hh' : h a = h b := by
              refine ((congrFun hcomp a).symm).trans ?_
              refine (congrArg h' hab).trans ?_
              exact congrFun hcomp b
            exact hh hh'
          have hEq : A2.submatrix g h = (A2.submatrix g h').submatrix id ψ := by
            rw [Matrix.submatrix_submatrix, hcomp]
            simp
          rw [hEq]
          exact hopN_inj (A2.submatrix g h') id ψ (fun x y hxy => hxy) hψinj
        refine le_antisymm ?_ ?_
        · refine csSup_le hne ?_
          rintro v ⟨I, hI, J, hJ, rfl⟩
          have hI'u : Finset.univ ∈ Ifam Theta (⟨D, by omega⟩ : Fin (D + 1)).succ := by
            rw [hrowθ]
            exact Finset.mem_singleton_self _
          have hJ' : J.image (Fin.cast hcol1) ∈
              Ifam Theta (⟨D, by omega⟩ : Fin (D + 1)).castSucc := by
            rw [← hcolq]
            exact Finset.mem_image.mpr ⟨J, hJ, rfl⟩
          have step1 : Statlib.HighDim.MatrixAnalysis.opNorm
              (((⟨Wq, bq⟩ : Representation (D + q) pq).W ⟨D, by omega⟩).submatrix
                (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))
              = Statlib.HighDim.MatrixAnalysis.opNorm ((Theta.W ⟨D, by omega⟩).submatrix
                ((I.image (Fin.cast hrow1)).orderEmbOfFin rfl)
                ((J.image (Fin.cast hcol1)).orderEmbOfFin rfl)) := by
            rw [hWq]
            exact hopNormImage (Theta.W ⟨D, by omega⟩) (Fin.cast hrow1) (Fin.cast hcol1)
              (hinjT hrow1) (hinjT hcol1) I J
          have step2 : Statlib.HighDim.MatrixAnalysis.opNorm ((Theta.W ⟨D, by omega⟩).submatrix
                ((I.image (Fin.cast hrow1)).orderEmbOfFin rfl)
                ((J.image (Fin.cast hcol1)).orderEmbOfFin rfl))
              ≤ Statlib.HighDim.MatrixAnalysis.opNorm ((Theta.W ⟨D, by omega⟩).submatrix
                ((Finset.univ : Finset (Fin (p (D + 1)))).orderEmbOfFin rfl)
                ((J.image (Fin.cast hcol1)).orderEmbOfFin rfl)) := by
            refine hfactor (Theta.W ⟨D, by omega⟩)
              ((I.image (Fin.cast hrow1)).orderEmbOfFin rfl)
              ((Finset.univ : Finset (Fin (p (D + 1)))).orderEmbOfFin rfl)
              ((J.image (Fin.cast hcol1)).orderEmbOfFin rfl)
              (fun i => ((Finset.univ : Finset (Fin (p (D + 1)))).orderIsoOfFin rfl).symm
                ⟨(I.image (Fin.cast hrow1)).orderEmbOfFin rfl i, Finset.mem_univ _⟩)
              ((I.image (Fin.cast hrow1)).orderEmbOfFin rfl).injective ?_
            funext i
            simp only [Function.comp_apply]
            rw [← Finset.coe_orderIsoOfFin_apply]
            simp
          refine le_trans step1.le (le_trans step2 (le_csSup hbd' ?_))
          exact ⟨Finset.univ, hI'u, J.image (Fin.cast hcol1), hJ', rfl⟩
        · refine csSup_le hne' ?_
          rintro v ⟨I', hI', J', hJ', rfl⟩
          rw [← hcolq] at hJ'
          obtain ⟨J, hJ, hFJ⟩ := Finset.mem_image.mp hJ'
          have hmemrow : Finset.univ ∈ Ifam (⟨Wq, bq⟩ : Representation (D + q) pq)
              (⟨D, by omega⟩ : Fin (D + q + 1)).succ := by
            rw [hrowq]
            rw [Iadmiss, Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.subset_univ _, fun i _ j' _ hne => absurd (hs.allEq i j') hne⟩
          have hstepA : Statlib.HighDim.MatrixAnalysis.opNorm
              ((Theta.W ⟨D, by omega⟩).submatrix (I'.orderEmbOfFin rfl) (J'.orderEmbOfFin rfl))
              ≤ Statlib.HighDim.MatrixAnalysis.opNorm ((Theta.W ⟨D, by omega⟩).submatrix
                ((Finset.univ : Finset (Fin (p (D + 1)))).orderEmbOfFin rfl)
                (J'.orderEmbOfFin rfl)) := by
            refine hfactor (Theta.W ⟨D, by omega⟩) (I'.orderEmbOfFin rfl)
              ((Finset.univ : Finset (Fin (p (D + 1)))).orderEmbOfFin rfl)
              (J'.orderEmbOfFin rfl)
              (fun i => ((Finset.univ : Finset (Fin (p (D + 1)))).orderIsoOfFin rfl).symm
                ⟨I'.orderEmbOfFin rfl i, Finset.mem_univ _⟩)
              (I'.orderEmbOfFin rfl).injective ?_
            funext i
            simp only [Function.comp_apply]
            rw [← Finset.coe_orderIsoOfFin_apply]
            simp
          have hstepB : Statlib.HighDim.MatrixAnalysis.opNorm ((Theta.W ⟨D, by omega⟩).submatrix
                ((Finset.univ : Finset (Fin (p (D + 1)))).orderEmbOfFin rfl)
                (J'.orderEmbOfFin rfl))
              ≤ Statlib.HighDim.MatrixAnalysis.opNorm ((Theta.W ⟨D, by omega⟩).submatrix
                ((Finset.univ : Finset (Fin (p (D + 1)))).orderEmbOfFin rfl)
                ((J.image (Fin.cast hcol1)).orderEmbOfFin rfl)) := by
            refine hfactorC (Theta.W ⟨D, by omega⟩)
              ((Finset.univ : Finset (Fin (p (D + 1)))).orderEmbOfFin rfl)
              (J'.orderEmbOfFin rfl)
              ((J.image (Fin.cast hcol1)).orderEmbOfFin rfl)
              (fun i => ((J.image (Fin.cast hcol1)).orderIsoOfFin rfl).symm
                ⟨J'.orderEmbOfFin rfl i, hFJ.symm ▸ Finset.orderEmbOfFin_mem J' rfl i⟩)
              (J'.orderEmbOfFin rfl).injective ?_
            funext i
            simp only [Function.comp_apply]
            rw [← Finset.coe_orderIsoOfFin_apply]
            simp
          have hstepC : Statlib.HighDim.MatrixAnalysis.opNorm ((Theta.W ⟨D, by omega⟩).submatrix
                ((Finset.univ : Finset (Fin (p (D + 1)))).orderEmbOfFin rfl)
                ((J.image (Fin.cast hcol1)).orderEmbOfFin rfl))
              ≤ Statlib.HighDim.MatrixAnalysis.opNorm ((Theta.W ⟨D, by omega⟩).submatrix
                (((Finset.univ : Finset (Fin (pq (D + 1)))).image (Fin.cast hrow1)).orderEmbOfFin rfl)
                ((J.image (Fin.cast hcol1)).orderEmbOfFin rfl)) := by
            refine hfactor (Theta.W ⟨D, by omega⟩)
              ((Finset.univ : Finset (Fin (p (D + 1)))).orderEmbOfFin rfl)
              (((Finset.univ : Finset (Fin (pq (D + 1)))).image (Fin.cast hrow1)).orderEmbOfFin rfl)
              ((J.image (Fin.cast hcol1)).orderEmbOfFin rfl)
              (fun i => (((Finset.univ : Finset (Fin (pq (D + 1)))).image
                  (Fin.cast hrow1)).orderIsoOfFin rfl).symm
                ⟨(Finset.univ : Finset (Fin (p (D + 1)))).orderEmbOfFin rfl i, by
                  rw [hunivT hrow1]; exact Finset.mem_univ _⟩)
              ((Finset.univ : Finset (Fin (p (D + 1)))).orderEmbOfFin rfl).injective ?_
            funext i
            simp only [Function.comp_apply]
            rw [← Finset.coe_orderIsoOfFin_apply]
            simp
          have hfin : Statlib.HighDim.MatrixAnalysis.opNorm
              (((⟨Wq, bq⟩ : Representation (D + q) pq).W ⟨D, by omega⟩).submatrix
                ((Finset.univ : Finset (Fin (pq (D + 1)))).orderEmbOfFin rfl)
                (J.orderEmbOfFin rfl))
              = Statlib.HighDim.MatrixAnalysis.opNorm ((Theta.W ⟨D, by omega⟩).submatrix
                (((Finset.univ : Finset (Fin (pq (D + 1)))).image (Fin.cast hrow1)).orderEmbOfFin rfl)
                ((J.image (Fin.cast hcol1)).orderEmbOfFin rfl)) := by
            rw [hWq]
            exact hopNormImage (Theta.W ⟨D, by omega⟩) (Fin.cast hrow1) (Fin.cast hcol1)
              (hinjT hrow1) (hinjT hcol1) Finset.univ J
          refine le_trans hstepA (le_trans hstepB (le_trans hstepC ?_))
          rw [← hfin]
          exact le_csSup hbd ⟨Finset.univ, hmemrow, J, hJ, rfl⟩
      · have hjD : D + 1 ≤ j.val := by omega
        rw [if_neg (show ¬ (j.val ≤ D) by omega)]
        obtain ⟨hne, hbd, hnn, hssnp, hnonneg⟩ :=
          statopia_math_node_97128302_b476d2fe (D + q) pq (⟨Wq, bq⟩ : Representation (D + q) pq) j
        rw [hssnp]
        refine le_antisymm ?_ ?_
        · refine csSup_le hne ?_
          rintro v ⟨I, hI, J, hJ, rfl⟩
          show Statlib.HighDim.MatrixAnalysis.opNorm
              ((Wq j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) ≤ 1
          have hinj_cast : ∀ {a b : ℕ} (h : a = b), Function.Injective (Fin.cast h) := by
            intro a b h x y hxy
            apply Fin.ext
            simpa using congrArg Fin.val hxy
          dsimp only [Wq]
          rw [dif_neg (by omega : ¬ (j.val < D)), dif_neg (by omega : ¬ (j.val = D))]
          rw [Matrix.submatrix_submatrix]
          refine hopN_one_sub (Fin.cast _ ∘ I.orderEmbOfFin rfl) (Fin.cast _ ∘ J.orderEmbOfFin rfl)
            (hinj_cast _ |>.comp (I.orderEmbOfFin rfl).injective)
            (hinj_cast _ |>.comp (J.orderEmbOfFin rfl).injective)
        · refine le_csSup hbd ?_
          have hpq1' : pq (j.val + 1) = 1 := by rw [hpq_gt (j.val + 1) (by omega), hp1]
          have hpq0' : pq j.val = 1 := by rw [hpq_gt j.val (by omega), hp1]
          haveI hs1 : Subsingleton (Fin (pq (j.val + 1))) :=
            ⟨fun a b => Fin.ext (by have h1 := a.isLt; have h2 := b.isLt; omega)⟩
          haveI hs0 : Subsingleton (Fin (pq j.val)) :=
            ⟨fun a b => Fin.ext (by have h1 := a.isLt; have h2 := b.isLt; omega)⟩
          have hinj_cast : ∀ {a b : ℕ} (h : a = b), Function.Injective (Fin.cast h) := by
            intro a b h x y hxy
            apply Fin.ext
            simpa using congrArg Fin.val hxy
          have hIfam_univ : ∀ (k : ℕ) (hk : k ≤ D + q + 1), Subsingleton (Fin (pq k)) →
              Finset.univ ∈ IfamAux (D + q) pq (⟨Wq, bq⟩ : Representation (D + q) pq) k hk := by
            intro k
            induction k with
            | zero =>
              intro hk hs
              exact Finset.mem_singleton_self _
            | succ k ih =>
              intro hk hs
              by_cases htop : k = D + q
              · rw [show IfamAux (D + q) pq (⟨Wq, bq⟩ : Representation (D + q) pq) (Nat.succ k) hk
                      = {Finset.univ} from by
                  simp only [IfamAux]
                  rw [dif_pos htop]]
                exact Finset.mem_singleton_self _
              · rw [show IfamAux (D + q) pq (⟨Wq, bq⟩ : Representation (D + q) pq) (Nat.succ k) hk
                      = Iadmiss (Wq ⟨k, by omega⟩) (bq ⟨k, by omega⟩) from by
                  simp only [IfamAux]
                  rw [dif_neg htop]]
                rw [Iadmiss, Finset.mem_filter, Finset.mem_powerset]
                exact ⟨Finset.subset_univ _, fun i _ j' _ hne => absurd (hs.allEq i j') hne⟩
          have hmem1 : Finset.univ ∈ Ifam (⟨Wq, bq⟩ : Representation (D + q) pq) j.succ :=
            hIfam_univ (j.val + 1) (by omega) hs1
          have hmem0 : Finset.univ ∈ Ifam (⟨Wq, bq⟩ : Representation (D + q) pq) j.castSucc :=
            hIfam_univ j.val (by omega) hs0
          refine ⟨Finset.univ, hmem1, Finset.univ, hmem0, ?_⟩
          show (1 : ℝ) = Statlib.HighDim.MatrixAnalysis.opNorm
              ((Wq j).submatrix (Finset.univ.orderEmbOfFin rfl) (Finset.univ.orderEmbOfFin rfl))
          have hbij_cast : ∀ {a : ℕ} (h : pq a = p (D + 1)), Function.Bijective (Fin.cast h) := by
            intro a h
            refine ⟨hinj_cast h, ?_⟩
            intro y
            refine ⟨⟨0, by omega⟩, ?_⟩
            apply Fin.ext
            have hy := y.isLt
            show (0 : ℕ) = y.val
            omega
          have hsurj_univ : ∀ (a : ℕ), Function.Surjective
              (Finset.univ.orderEmbOfFin (rfl : (Finset.univ : Finset (Fin (pq a))).card =
                (Finset.univ : Finset (Fin (pq a))).card)) := by
            intro a y
            have hmem : y ∈ Finset.image
                (⇑(Finset.univ.orderEmbOfFin (rfl : (Finset.univ : Finset (Fin (pq a))).card =
                  (Finset.univ : Finset (Fin (pq a))).card)))
                (Finset.univ : Finset (Fin (Finset.univ : Finset (Fin (pq a))).card)) := by
              rw [Finset.image_orderEmbOfFin_univ]
              exact Finset.mem_univ y
            obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hmem
            exact ⟨x, hx⟩
          have hbij_comp : ∀ (a : ℕ) (h : pq a = p (D + 1)), Function.Bijective
              (Fin.cast h ∘ Finset.univ.orderEmbOfFin (rfl : (Finset.univ : Finset (Fin (pq a))).card =
                (Finset.univ : Finset (Fin (pq a))).card)) := by
            intro a h
            refine ⟨(hinj_cast h).comp
              (Finset.univ.orderEmbOfFin (rfl : (Finset.univ : Finset (Fin (pq a))).card =
                (Finset.univ : Finset (Fin (pq a))).card)).injective, ?_⟩
            intro y
            obtain ⟨z, hz⟩ := (hbij_cast h).2 y
            obtain ⟨x, hx⟩ := hsurj_univ a z
            exact ⟨x, by rw [Function.comp_apply, hx, hz]⟩
          dsimp only [Wq]
          rw [dif_neg (by omega : ¬ (j.val < D)), dif_neg (by omega : ¬ (j.val = D))]
          rw [Matrix.submatrix_submatrix]
          refine Eq.trans ?_ (hopN_bij (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ)
            _ _ ?_ ?_).symm
          · rw [hp1, hopN_one]
          · exact hbij_comp (j.val + 1) (hpq_gt (j.val + 1) (by omega))
          · exact hbij_comp j.val (hpq_gt j.val (by omega))
  have hprod : (∏ j : Fin (D + q + 1),
        (if j.val ≤ D then
          ssnp Theta ⟨min j.val D, Nat.lt_succ_of_le (min_le_right _ _)⟩ else 1))
      = ∏ i : Fin (D + 1), ssnp Theta i := by
    classical
    have hsplit : (∏ j : Fin (D + q + 1),
          (if j.val ≤ D then
            ssnp Theta ⟨min j.val D, Nat.lt_succ_of_le (min_le_right _ _)⟩ else 1))
        = ∏ j ∈ Finset.univ.filter (fun j : Fin (D + q + 1) => j.val ≤ D),
          (if j.val ≤ D then
            ssnp Theta ⟨min j.val D, Nat.lt_succ_of_le (min_le_right _ _)⟩ else 1) := by
      refine (Finset.prod_subset
        (s₁ := Finset.univ.filter (fun j : Fin (D + q + 1) => j.val ≤ D))
        (s₂ := Finset.univ)
        (f := fun j : Fin (D + q + 1) =>
          (if j.val ≤ D then
            ssnp Theta ⟨min j.val D, Nat.lt_succ_of_le (min_le_right _ _)⟩ else 1))
        ?_ ?_).symm
      · intro x _
        exact Finset.mem_univ x
      · intro x _ hx
        exact if_neg (fun hle => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hle⟩))
    rw [hsplit]
    refine (Finset.prod_bij
      (s := Finset.univ)
      (t := Finset.univ.filter (fun j : Fin (D + q + 1) => j.val ≤ D))
      (f := fun i : Fin (D + 1) => ssnp Theta i)
      (g := fun j : Fin (D + q + 1) =>
        (if j.val ≤ D then
          ssnp Theta ⟨min j.val D, Nat.lt_succ_of_le (min_le_right _ _)⟩ else 1))
      (fun i _ => (⟨i.val, by omega⟩ : Fin (D + q + 1))) ?_ ?_ ?_ ?_).symm
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show i.val ≤ D; omega⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro b hb
      rw [Finset.mem_filter] at hb
      exact ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      have hb : i.val ≤ D := by omega
      dsimp only
      rw [if_pos hb]
      exact (congrArg (ssnp Theta) (Fin.ext (min_eq_left hb))).symm
  show (∏ j : Fin (D + q + 1), ssnp (⟨Wq, bq⟩ : Representation (D + q) pq) j)
      = ∏ i : Fin (D + 1), ssnp Theta i
  exact (Finset.prod_congr rfl (fun j _ => hfac j)).trans hprod
  /- @proof-region region.target-node.session.ec7484d7582ddbcf end -/

end Statlib.Imported

