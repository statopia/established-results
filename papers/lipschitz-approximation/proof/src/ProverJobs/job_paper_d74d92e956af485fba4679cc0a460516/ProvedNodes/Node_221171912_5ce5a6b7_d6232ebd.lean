import Lean
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Vocabulary
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Base
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ProvedNodes.Node_2059537268_b44fa042_216b05b5

namespace PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet
open ReLUNet

open scoped BigOperators
namespace Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
namespace Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet

set_option autoImplicit false in
theorem statopia_math_node_221171912_5ce5a6b7 : ∀ (B Hc : ℕ) (hB : 1 ≤ B) (C : Net Hc) (S : Net B)
    (hcomp : C.dims (Hc + 1) = S.dims 0) (k : ℕ) (hk : k + 1 ≤ B),
    let C' : Net (Hc + B) :=
    (let Rdims : ℕ → ℕ := fun t => if t ≤ Hc then C.dims t else S.dims (t - Hc)
     let W' : (t : Fin (Hc + B + 1)) → Matrix (Fin (Rdims (t.1 + 1))) (Fin (Rdims t.1)) ℝ :=
       fun t =>
         if h : t.1 < Hc then
           Matrix.of (fun (i : Fin (Rdims (t.1 + 1))) (j : Fin (Rdims t.1)) =>
             C.W ⟨t.1, by omega⟩
               (Fin.cast (by
                 have hle : t.1 + 1 ≤ Hc := by omega
                 show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = C.dims (t.1 + 1)
                 rw [if_pos hle]) i)
               (Fin.cast (by
                 have hle : t.1 ≤ Hc := by omega
                 show (if t.1 ≤ Hc then C.dims t.1 else S.dims (t.1 - Hc)) = C.dims t.1
                 rw [if_pos hle]) j))
         else if he : t.1 = Hc then
           Matrix.of (fun (i : Fin (Rdims (t.1 + 1))) (j : Fin (Rdims t.1)) =>
             ∑ p : Fin (S.dims 0),
               S.W ⟨0, by omega⟩
                   (Fin.cast (by
                     have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
                     have hsub : t.1 + 1 - Hc = 1 := by omega
                     show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims 1
                     rw [if_neg hle, hsub]) i) p *
                 C.W ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p)
                   (Fin.cast (by
                     have hle : t.1 ≤ Hc := by omega
                     show (if t.1 ≤ Hc then C.dims t.1 else S.dims (t.1 - Hc)) = C.dims Hc
                     rw [if_pos hle, he]) j))
         else
           Matrix.of (fun (i : Fin (Rdims (t.1 + 1))) (j : Fin (Rdims t.1)) =>
             S.W ⟨t.1 - Hc, by omega⟩
               (Fin.cast (by
                 have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
                 have hsub : t.1 + 1 - Hc = t.1 - Hc + 1 := by omega
                 show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims (t.1 - Hc + 1)
                 rw [if_neg hle, hsub]) i)
               (Fin.cast (by
                 have hle : ¬ (t.1 ≤ Hc) := by omega
                 show (if t.1 ≤ Hc then C.dims t.1 else S.dims (t.1 - Hc)) = S.dims (t.1 - Hc)
                 rw [if_neg hle]) j))
     let b' : (t : Fin (Hc + B + 1)) → Fin (Rdims (t.1 + 1)) → ℝ :=
       fun t =>
         if h : t.1 < Hc then
           fun i => C.b ⟨t.1, by omega⟩
             (Fin.cast (by
               have hle : t.1 + 1 ≤ Hc := by omega
               show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = C.dims (t.1 + 1)
               rw [if_pos hle]) i)
         else if he : t.1 = Hc then
           fun i =>
             (∑ p : Fin (S.dims 0),
               S.W ⟨0, by omega⟩
                   (Fin.cast (by
                     have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
                     have hsub : t.1 + 1 - Hc = 1 := by omega
                     show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims 1
                     rw [if_neg hle, hsub]) i) p *
                 C.b ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p)) +
               S.b ⟨0, by omega⟩
                 (Fin.cast (by
                   have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
                   have hsub : t.1 + 1 - Hc = 1 := by omega
                   show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims 1
                   rw [if_neg hle, hsub]) i)
         else
           fun i => S.b ⟨t.1 - Hc, by omega⟩
             (Fin.cast (by
               have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
               have hsub : t.1 + 1 - Hc = t.1 - Hc + 1 := by omega
               show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims (t.1 - Hc + 1)
               rw [if_neg hle, hsub]) i)
     ({ dims := Rdims, W := W', b := b' } : Net (Hc + B)))
  ∀ (I : Finset (Fin (C'.dims (Hc + (k + 1) + 1)))) (J : Finset (Fin (C'.dims (Hc + (k + 1))))),
    I ∈ Irows C' (Hc + (k + 1)) (by omega) →
    J ∈ Icols C' (Hc + (k + 1)) (by omega) →
    ∃ (eR : C'.dims (Hc + (k + 1) + 1) = S.dims (k + 1 + 1))
      (eC : C'.dims (Hc + (k + 1)) = S.dims (k + 1)),
      (I.image (Fin.cast eR) ∈ Irows S (k + 1) (by omega)) ∧
      (J.image (Fin.cast eC) ∈ Icols S (k + 1) (by omega)) ∧
      matOpNorm ((C'.W ⟨Hc + (k + 1), by omega⟩).submatrix
          (fun i : {i // i ∈ I} => i.1) (fun j : {j // j ∈ J} => j.1))
        = matOpNorm ((S.W ⟨k + 1, by omega⟩).submatrix
          (fun i : {i // i ∈ I.image (Fin.cast eR)} => i.1)
          (fun j : {j // j ∈ J.image (Fin.cast eC)} => j.1)) := by
  /- @proof-region region.target-node.session.4c7f8f1a177a155d begin -/
  intro B Hc hB C S hcomp k hk C' I J hI hJ
  have hsub1 : Hc + (k + 1) + 1 - Hc = k + 1 + 1 := by omega
  have hsub0 : Hc + (k + 1) - Hc = k + 1 := by omega
  have eR : C'.dims (Hc + (k + 1) + 1) = S.dims (k + 1 + 1) := by
    show (if Hc + (k + 1) + 1 ≤ Hc then C.dims (Hc + (k + 1) + 1)
        else S.dims (Hc + (k + 1) + 1 - Hc)) = S.dims (k + 1 + 1)
    rw [if_neg (by omega), hsub1]
  have eC : C'.dims (Hc + (k + 1)) = S.dims (k + 1) := by
    show (if Hc + (k + 1) ≤ Hc then C.dims (Hc + (k + 1))
        else S.dims (Hc + (k + 1) - Hc)) = S.dims (k + 1)
    rw [if_neg (by omega), hsub0]
  have hAdmiss : ∀ {r p r' p' : ℕ} (W : Matrix (Fin r) (Fin p) ℝ) (c : Fin r → ℝ)
      (W₀ : Matrix (Fin r') (Fin p') ℝ) (c₀ : Fin r' → ℝ)
      (e₁ : r' = r) (e₂ : p' = p),
      W₀ = W.submatrix (Fin.cast e₁) (Fin.cast e₂) →
      (∀ i, c₀ i = c (Fin.cast e₁ i)) →
      ∀ (I : Finset (Fin r')), I ∈ admissible W₀ c₀ →
        I.image (Fin.cast e₁) ∈ admissible W c := by
    intro r p r' p' W c W₀ c₀ e₁ e₂ hW hc I hI
    simp only [admissible, Set.mem_setOf_eq] at hI ⊢
    intro i hi j hj hij heq
    rw [Finset.mem_image] at hi hj
    obtain ⟨i₀, hi₀, rfl⟩ := hi
    obtain ⟨j₀, hj₀, rfl⟩ := hj
    have hij₀ : i₀ ≠ j₀ := by rintro rfl; exact hij rfl
    have hWk : ∀ (a : Fin r') (b : Fin p'), W₀ a b = W (Fin.cast e₁ a) (Fin.cast e₂ b) := by
      intro a b; simp only [hW, Matrix.submatrix_apply]
    refine hI i₀ hi₀ j₀ hj₀ hij₀ ?_
    have h1 : (fun k : Fin p' => W₀ i₀ k) = -(fun k : Fin p' => W₀ j₀ k) := by
      funext k
      have hk := congrFun (congrArg Prod.fst heq) (Fin.cast e₂ k)
      show W₀ i₀ k = -(W₀ j₀ k)
      rw [hWk i₀ k, hWk j₀ k]
      simpa using hk
    have h2 : c₀ i₀ = -(c₀ j₀) := by
      have hk := congrArg Prod.snd heq
      rw [hc i₀, hc j₀]
      simpa using hk
    exact Prod.ext h1 h2
  have hWcast : ∀ {H : ℕ} (N : Net H) (a b : Fin (H + 1)) (hab : a = b),
      N.W b = (N.W a).submatrix
        (Fin.cast (congrArg (fun x : Fin (H + 1) => N.dims (x.1 + 1)) hab.symm))
        (Fin.cast (congrArg (fun x : Fin (H + 1) => N.dims x.1) hab.symm)) := by
    intro H N a b hab
    cases hab
    ext i j
    rfl
  have hbcast : ∀ {H : ℕ} (N : Net H) (a b : Fin (H + 1)) (hab : a = b)
      (x : Fin (N.dims (b.1 + 1))),
      N.b b x = N.b a (Fin.cast (congrArg (fun y : Fin (H + 1) => N.dims (y.1 + 1)) hab.symm) x) := by
    intro H N a b hab x
    cases hab
    rfl
  have hWl : C'.W ⟨Hc + (k + 1), by omega⟩
      = (S.W ⟨k + 1, by omega⟩).submatrix (Fin.cast eR) (Fin.cast eC) := by
    ext i j
    simp only [C', Fin.val_mk]
    rw [dif_neg (by omega : ¬ (Hc + (k + 1) < Hc)),
        dif_neg (by omega : ¬ (Hc + (k + 1) = Hc))]
    simp only [Matrix.of_apply, Matrix.submatrix_apply]
    rw [hWcast S ⟨Hc + (k + 1) - Hc, by omega⟩ ⟨k + 1, by omega⟩ (Fin.ext (by omega)),
        Matrix.submatrix_apply]
    rfl
  have hBl : ∀ i, C'.b ⟨Hc + (k + 1), by omega⟩ i
      = S.b ⟨k + 1, by omega⟩ (Fin.cast eR i) := by
    intro i
    simp only [C', Fin.val_mk]
    rw [dif_neg (by omega : ¬ (Hc + (k + 1) < Hc)),
        dif_neg (by omega : ¬ (Hc + (k + 1) = Hc))]
    rw [hbcast S ⟨Hc + (k + 1) - Hc, by omega⟩ ⟨k + 1, by omega⟩ (Fin.ext (by omega)) (Fin.cast eR i)]
    rfl
  refine ⟨eR, eC, ?_, ?_, ?_⟩
  · by_cases hkB : k + 1 = B
    · have hIt : Hc + (k + 1) = Hc + B := by omega
      simp only [Irows] at hI
      rw [dif_pos hIt] at hI
      simp only [Set.mem_singleton_iff] at hI
      simp only [Irows]
      rw [dif_pos hkB]
      simp only [Set.mem_singleton_iff]
      rw [hI]
      apply Finset.eq_univ_of_forall
      intro x
      rw [Finset.mem_image]
      exact ⟨Fin.cast eR.symm x, Finset.mem_univ _, Fin.ext rfl⟩
    · have hIt : ¬ (Hc + (k + 1) = Hc + B) := by omega
      simp only [Irows] at hI
      rw [dif_neg hIt] at hI
      simp only [Irows]
      rw [dif_neg hkB]
      exact hAdmiss (S.W ⟨k + 1, by omega⟩) (S.b ⟨k + 1, by omega⟩)
        (C'.W ⟨Hc + (k + 1), by omega⟩) (C'.b ⟨Hc + (k + 1), by omega⟩)
        eR eC hWl hBl I hI
  · by_cases hk0 : k = 0
    · subst hk0
      have hJ' : J ∈ admissible (C'.W ⟨Hc, by omega⟩) (C'.b ⟨Hc, by omega⟩) := hJ
      show J.image (Fin.cast eC) ∈ admissible (S.W ⟨0, by omega⟩) (S.b ⟨0, by omega⟩)
      simp only [admissible, Set.mem_setOf_eq] at hJ' ⊢
      intro i hi j hj hij heq
      rw [Finset.mem_image] at hi hj
      obtain ⟨i₀, hi₀, rfl⟩ := hi
      obtain ⟨j₀, hj₀, rfl⟩ := hj
      have hi₀j₀ : i₀ ≠ j₀ := fun h => hij (by rw [h])
      refine hJ' i₀ hi₀ j₀ hj₀ hi₀j₀ ?_
      have hrow : ∀ p : Fin (S.dims 0), S.W ⟨0, by omega⟩ (Fin.cast eC i₀) p
          = -(S.W ⟨0, by omega⟩ (Fin.cast eC j₀) p) := by
        intro p
        have h1 := congrFun (congrArg Prod.fst heq) p
        simpa using h1
      have hbias : S.b ⟨0, by omega⟩ (Fin.cast eC i₀)
          = -(S.b ⟨0, by omega⟩ (Fin.cast eC j₀)) := by
        have h1 := congrArg Prod.snd heq
        simpa using h1
      simp only [C', Fin.val_mk]
      rw [dif_neg (by omega : ¬ Hc < Hc), dif_pos True.intro]
      simp only [Matrix.of_apply, Prod.neg_mk]
      apply Prod.ext
      · funext j'
        simp only [Pi.neg_apply]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro p _
        rw [hrow p, neg_mul]
      · simp only [Pi.neg_apply, Fin.val_mk]
        rw [dif_neg (by omega : ¬ Hc < Hc), dif_pos True.intro]
        rw [neg_add, ← Finset.sum_neg_distrib, hbias]
        congr 1
        apply Finset.sum_congr rfl
        intro p _
        rw [hrow p, neg_mul]
    · have hkpos : 1 ≤ k := by omega
      have ek : C'.dims (Hc + k) = S.dims k := by
        show (if Hc + k ≤ Hc then C.dims (Hc + k) else S.dims (Hc + k - Hc)) = S.dims k
        rw [if_neg (by omega), show Hc + k - Hc = k by omega]
      have hWk : C'.W ⟨Hc + k, by omega⟩
          = (S.W ⟨k, by omega⟩).submatrix (Fin.cast eC) (Fin.cast ek) := by
        ext i j
        simp only [C', Fin.val_mk]
        rw [dif_neg (by omega : ¬ (Hc + k < Hc)),
            dif_neg (by omega : ¬ (Hc + k = Hc))]
        simp only [Matrix.of_apply, Matrix.submatrix_apply]
        rw [hWcast S ⟨Hc + k - Hc, by omega⟩ ⟨k, by omega⟩
            (Fin.ext (show Hc + k - Hc = k from by omega)),
            Matrix.submatrix_apply]
        rfl
      have hBk : ∀ i, C'.b ⟨Hc + k, by omega⟩ i
          = S.b ⟨k, by omega⟩ (Fin.cast eC i) := by
        intro i
        simp only [C', Fin.val_mk]
        rw [dif_neg (by omega : ¬ (Hc + k < Hc)),
            dif_neg (by omega : ¬ (Hc + k = Hc))]
        rw [hbcast S ⟨Hc + k - Hc, by omega⟩ ⟨k, by omega⟩
            (Fin.ext (show Hc + k - Hc = k from by omega)) (Fin.cast eC i)]
        rfl
      exact hAdmiss (S.W ⟨k, by omega⟩) (S.b ⟨k, by omega⟩)
        (C'.W ⟨Hc + k, by omega⟩) (C'.b ⟨Hc + k, by omega⟩)
        eC ek hWk hBk J hJ
  · rw [hWl, Matrix.submatrix_submatrix]
    let φ : {i // i ∈ I} ≃ {i // i ∈ I.image (Fin.cast eR)} :=
      { toFun := fun x => ⟨Fin.cast eR x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨Fin.cast eR.symm y.1, by
          obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp y.2
          rw [show Fin.cast eR.symm y.1 = a from by rw [← hEq]; exact Fin.ext rfl]
          exact ha⟩
        left_inv := fun x => Subtype.ext (Fin.ext rfl)
        right_inv := fun y => Subtype.ext (Fin.ext rfl) }
    let ψ : {j // j ∈ J} ≃ {j // j ∈ J.image (Fin.cast eC)} :=
      { toFun := fun x => ⟨Fin.cast eC x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨Fin.cast eC.symm y.1, by
          obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp y.2
          rw [show Fin.cast eC.symm y.1 = a from by rw [← hEq]; exact Fin.ext rfl]
          exact ha⟩
        left_inv := fun x => Subtype.ext (Fin.ext rfl)
        right_inv := fun y => Subtype.ext (Fin.ext rfl) }
    have hmat : (S.W ⟨k + 1, by omega⟩).submatrix
          ((Fin.cast eR) ∘ (fun i : {i // i ∈ I} => i.1))
          ((Fin.cast eC) ∘ (fun j : {j // j ∈ J} => j.1))
        = ((S.W ⟨k + 1, by omega⟩).submatrix
          (fun i : {i // i ∈ I.image (Fin.cast eR)} => i.1)
          (fun j : {j // j ∈ J.image (Fin.cast eC)} => j.1)).submatrix ⇑φ ⇑ψ := by
      ext i j
      rfl
    rw [hmat]
    exact statopia_math_node_2059537268_b44fa042 _ φ ψ
  /- @proof-region region.target-node.session.4c7f8f1a177a155d end -/

end Imported
end Statlib

