import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.ExternalNodes.Node_cb35f250531a46c88d88
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.ExternalNodes.Node_cfbbadf1042e4b659c8f
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.ExternalNodes.Node_f014efcf77bf45a98a44
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Vocabulary
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.ProvedNodes
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Base

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

theorem Theorem_1_thm_lnn_holder_approx_Optimal_Deep_Nonparametric_Regression_with_Lipschitz_Control
    (d : ℕ) (hd : 0 < d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s) :
    ∃ (C : ℝ) (Wapp : ℕ) (Gapp : ℝ), 1 ≤ C ∧ 0 < Wapp ∧ 1 ≤ Gapp ∧
      ∀ (B0 : ℝ) (f : UnitCube d → ℝ), 0 ≤ B0 → f ∈ HolderClass d s B0 →
        ∀ D : ℕ, 0 < D →
          let LD : ℕ := Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))
          ∃ PhiD : (Fin d → ℝ) → ℝ,
            PhiD ∈ SSNN d LD Wapp (max 1 B0 * Gapp) ∧
              ∀ x : UnitCube d,
                |f x - PhiD (fun j => (x j : ℝ))| ≤
                  C * B0 * Real.rpow (D : ℝ) (-s / (d : ℝ))
:= by
  /- @proof-region region.root.b4cbbf67b057 begin -/
  classical
  obtain ⟨A0, c0, hA0, hc0, hnodal⟩ :=
    PaperProofTasks.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Statlib.Imported.paper_a1a80c52fb4d4b03aefc22a2f99445f1 d hd
  obtain ⟨P0, G0, hP0, hG0, hnodal⟩ := hnodal s hs
  obtain ⟨Alo, clo, hAlo, hclo, hlo⟩ :=
    PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.paper_15596a99336d44b286c1fa3b4c5c2e33 d hd
  obtain ⟨Ahi, chi, Whi, Ghi, hAhi, hchi, hWhi, hGhi, hhi⟩ :=
    PaperProofTasks.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Statlib.Imported.paper_1cf3f453579142fc9a749ecab4ca04e3 d hd s hs
  obtain ⟨CT, hCT, htaylor⟩ := dyadic_taylor_error_59e19e9b d hd s hs
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hspos : 0 < s := by linarith
  let u : ℕ := Nat.ceil s - 1
  have zero_index (f : UnitCube d → ℝ) : multiPartial (fun _ => 0) f = f := by
    have hnil (l : List (Fin d)) : l.flatMap (fun _ => ([] : List (Fin d))) = [] := by
      induction l with
      | nil => rfl
      | cons a l ih => simpa using ih
    simp [multiPartial, partialIndices, hnil, iteratedPartial]
  let point (K : ℕ) (hK : 0 < K) (tau : Fin d → Fin (K+1)) : UnitCube d := fun j =>
    ⟨((tau j).val : ℝ) / K, ⟨by positivity, (div_le_one (by exact_mod_cast hK)).2 (by exact_mod_cast Nat.le_of_lt_succ (tau j).isLt)⟩⟩
  let hat (K : ℕ) (tau : Fin d → Fin (K+1)) (x : UnitCube d) : ℝ :=
    ∏ j : Fin d, max 0 (1 - |(K : ℝ) * (x j : ℝ) - ((tau j).val : ℝ)|)
  let component (K : ℕ) (hK : 0 < K) (w : Fin d → ℕ) (f : UnitCube d → ℝ) (x : UnitCube d) : ℝ :=
    ∑ tau : Fin d → Fin (K+1), hat K tau x * multiPartial w f (point K hK tau) *
      (∏ j : Fin d, ((x j : ℝ) - (point K hK tau j : ℝ)) ^ w j) /
      (∏ j : Fin d, (Nat.factorial (w j) : ℝ))
  have nodal (J : ℕ) (hJ : 0 < J) (f : UnitCube d → ℝ)
      (hf : f ∈ HolderClass d s 1) (L : ℕ) (hL : A0 * ((2^J : ℕ) : ℝ)^d ≤ L) :
      ∃ N : ReLUNet d L, (∀ k : Fin (L+2), N.p k.val ≤ 12*d*2^d) ∧ N.ssnp ≤ G0 ∧
        ∀ x : UnitCube d, |N.eval (fun j => (x j : ℝ)) - component (2^J) (by positivity) (fun _ => 0) f x|
          ≤ P0 * Real.rpow 2 (-c0*(L : ℝ)/((J : ℝ)+1)^d) := by
    have hfe : f ∈ PaperProofTasks.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Statlib.Imported.HolderApprox.HolderClass d s 1 := by
      let E := @PaperProofTasks.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Statlib.Imported.HolderApprox.iteratedPartial d
      have hE (l : List (Fin d)) : E l f = iteratedPartial l f := by
        induction l with
        | nil => rfl
        | cons i l ih =>
          change PaperProofTasks.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Statlib.Imported.HolderApprox.coordPartial i (E l f) = coordPartial i (iteratedPartial l f)
          rw [ih]
          rfl
      have hM (w : Fin d → ℕ) : PaperProofTasks.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Statlib.Imported.HolderApprox.multiPartial w f = multiPartial w f := hE _
      have hEx (l : List (Fin d)) : iteratedPartialExists l f → PaperProofTasks.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Statlib.Imported.HolderApprox.iteratedPartialExists l f := by
        induction l with
        | nil => intro; trivial
        | cons i l ih =>
          intro hl
          refine ⟨ih hl.1, ?_⟩
          change ∀ x, DifferentiableWithinAt ℝ (coordSlice (E l f) i x) (Set.Icc 0 1) (x i : ℝ)
          rw [hE]
          exact hl.2
      refine ⟨?_, ?_⟩
      · intro w hw
        have hh := hf.1 w hw
        exact ⟨hEx _ hh.1, by rw [hM]; exact hh.2⟩
      · intro w hw x y hxy
        rw [hM]
        exact hf.2 w hw x y hxy
    obtain ⟨Phi, hPhi, herr⟩ := hnodal J hJ f hfe L hL
    rcases hPhi with ⟨hLp, hGp, N, hW, hG, rfl⟩
    let M : ReLUNet d L := ⟨N.p, N.inputWidth, N.outputWidth, N.positiveWidth, N.weight, N.bias⟩
    have he : M.eval = N.eval := by
      funext x
      have hh (k : ℕ) (hk : k ≤ L) : M.hiddenEval x k hk = N.hiddenEval x k hk := by
        induction k with
        | zero => rfl
        | succ k ih =>
          funext i
          change max (M.affine ⟨k, by omega⟩ (M.hiddenEval x k (by omega)) i) 0 = max (M.affine ⟨k, by omega⟩ (N.hiddenEval x k (by omega)) i) 0
          rw [ih (by omega)]
      change M.affine ⟨L, by omega⟩ (M.hiddenEval x L le_rfl) _ = M.affine ⟨L, by omega⟩ (N.hiddenEval x L le_rfl) _
      rw [hh]
    have hg : M.ssnp = N.ssnp := by
      unfold ReLUNet.ssnp PaperProofTasks.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Statlib.Imported.HolderApprox.ReLUNet.ssnp
      congr 1
      funext k
      unfold ReLUNet.layerSSNP PaperProofTasks.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Statlib.Imported.HolderApprox.ReLUNet.layerSSNP
      congr 1
      ext y
      refine exists_congr fun I => exists_congr fun J => ?_
      have had (a : ℕ) (S : Finset (Fin (M.p a))) : M.admissible a S ↔ N.admissible a S := by
        cases a <;> rfl
      rw [had, had]
      rfl
    refine ⟨M, hW, hg ▸ hG, fun x => ?_⟩
    rw [he]
    have hc : component (2^J) (by positivity) (fun _ => 0) f x =
        PaperProofTasks.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Statlib.Imported.HolderApprox.zerothInterpolant (2^J) f x := by
      simp only [component, zero_index, pow_zero, Finset.prod_const_one, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      rfl
    rw [hc]
    exact herr x
  let Wlo := PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.lowOrderW d
  let Glo := PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.lowOrderG d s
  let Plo : ℝ := 2^(3*d+2) * (PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.lowOrderN d : ℝ)
  let Phi := (Fin d → ℝ) → ℝ
  have class_transport (f : UnitCube d → ℝ) (hf : f ∈ HolderClass d s 1) :
      (f ∈ PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.HolderClass d s 1) ∧
      (f ∈ PaperProofTasks.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Statlib.Imported.HolderApprox.HolderClass d s 1) := by
    constructor
    all_goals
      first
      | let E := @PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.iteratedPartial d
        let X := @PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.iteratedPartialExists d
        let P := @PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.multiPartial d
        change (∀ w : Fin d → ℕ, (∑ j, w j) ≤ u → X (partialIndices w) f ∧ ∀ x, |P w f x| ≤ 1) ∧
          ∀ w : Fin d → ℕ, (∑ j, w j) = u → ∀ x y, x ≠ y → |P w f x - P w f y| / Real.rpow (cubeDist x y) (s - u) ≤ 1
      | let E := @PaperProofTasks.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Statlib.Imported.HolderApprox.iteratedPartial d
        let X := @PaperProofTasks.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Statlib.Imported.HolderApprox.iteratedPartialExists d
        let P := @PaperProofTasks.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Statlib.Imported.HolderApprox.multiPartial d
        change (∀ w : Fin d → ℕ, (∑ j, w j) ≤ u → X (partialIndices w) f ∧ ∀ x, |P w f x| ≤ 1) ∧
          ∀ w : Fin d → ℕ, (∑ j, w j) = u → ∀ x y, x ≠ y → |P w f x - P w f y| / Real.rpow (cubeDist x y) (s - u) ≤ 1
      have hE (l : List (Fin d)) : E l f = iteratedPartial l f := by
        induction l with
        | nil => rfl
        | cons i l ih =>
          change coordPartial i (E l f) = coordPartial i (iteratedPartial l f)
          rw [ih]
      have hM (w : Fin d → ℕ) : P w f = multiPartial w f := hE _
      have hX (l : List (Fin d)) : iteratedPartialExists l f → X l f := by
        induction l with
        | nil => intro; trivial
        | cons i l ih =>
          intro hl
          refine ⟨ih hl.1, ?_⟩
          change ∀ x, DifferentiableWithinAt ℝ (coordSlice (E l f) i x) (Set.Icc 0 1) (x i : ℝ)
          rw [hE]
          exact hl.2
      refine ⟨?_, ?_⟩
      · intro w hw
        have hh := hf.1 w hw
        exact ⟨hX _ hh.1, by rw [hM]; exact hh.2⟩
      · intro w hw x y hxy
        rw [hM]
        exact hf.2 w hw x y hxy
  have net_transport (L W : ℕ) (G : ℝ) (F : Phi) :
      (F ∈ PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.SSNN d L W G → F ∈ SSNN d L W G) ∧
      (F ∈ PaperProofTasks.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Statlib.Imported.HolderApprox.SSNN d L W G → F ∈ SSNN d L W G) := by
    constructor
    all_goals
      rintro ⟨hL, hG, N, hW, hnorm, rfl⟩
      let M : ReLUNet d L := ⟨N.p, N.inputWidth, N.outputWidth, N.positiveWidth, N.weight, N.bias⟩
      have he : M.eval = N.eval := by
        funext x
        have hh (k : ℕ) (hk : k ≤ L) : M.hiddenEval x k hk = N.hiddenEval x k hk := by
          induction k with
          | zero => rfl
          | succ k ih =>
            funext i
            change max (M.affine ⟨k, by omega⟩ (M.hiddenEval x k (by omega)) i) 0 = max (M.affine ⟨k, by omega⟩ (N.hiddenEval x k (by omega)) i) 0
            rw [ih (by omega)]
        change M.affine ⟨L, by omega⟩ (M.hiddenEval x L le_rfl) _ = M.affine ⟨L, by omega⟩ (N.hiddenEval x L le_rfl) _
        rw [hh]
      have hn : M.ssnp = N.ssnp := by
        unfold ReLUNet.ssnp
        first
        | unfold PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.ReLUNet.ssnp
        | unfold PaperProofTasks.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Statlib.Imported.HolderApprox.ReLUNet.ssnp
        congr 1
        funext k
        unfold ReLUNet.layerSSNP
        first
        | unfold PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.ReLUNet.layerSSNP
        | unfold PaperProofTasks.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Statlib.Imported.HolderApprox.ReLUNet.layerSSNP
        congr 1
        ext y
        refine exists_congr fun I => exists_congr fun J => ?_
        have had (a : ℕ) (S : Finset (Fin (M.p a))) : M.admissible a S ↔ N.admissible a S := by
          cases a <;> rfl
        rw [had, had]
        rfl
      exact ⟨hL, hG, M, hW, hn ▸ hnorm, he.symm⟩
  let deg (w : Fin d → ℕ) := ∑ j, w j
  let box (r : ℕ) : Finset (Fin d → Fin (r+1)) := Finset.univ
  let val {r : ℕ} (a : Fin d → Fin (r+1)) : Fin d → ℕ := fun j => (a j).val
  have high_eq (K : ℕ) (hK : 0 < K) (w : Fin d → ℕ) (f : UnitCube d → ℝ) (x : UnitCube d) :
      PaperProofTasks.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Statlib.Imported.HolderApprox.taylorComponent K hK w f x = component K hK w f x := by
    let E := @PaperProofTasks.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Statlib.Imported.HolderApprox.iteratedPartial d
    have hE (l : List (Fin d)) : E l f = iteratedPartial l f := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        change coordPartial i (E l f) = coordPartial i (iteratedPartial l f)
        rw [ih]
    have hm : PaperProofTasks.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Statlib.Imported.HolderApprox.multiPartial w f = multiPartial w f := hE _
    unfold PaperProofTasks.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Statlib.Imported.HolderApprox.taylorComponent
    dsimp [component]
    apply Finset.sum_congr rfl
    intro a _
    rw [hm, Nat.cast_prod]
    have hv : PaperProofTasks.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Statlib.Imported.HolderApprox.gridVertex K hK a = point K hK a := rfl
    have hh : PaperProofTasks.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Statlib.Imported.HolderApprox.gridHat K a x = hat K a x := by
      apply Finset.prod_congr rfl
      intro j hj
      exact max_comm _ _
    rw [hv, hh]
    ring
  have low_eq (K : ℕ) (hK : 0 < K) (r : ℕ) (f : UnitCube d → ℝ) (x : UnitCube d) :
      PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.taylorCorrection hK r f x =
        ∑ a ∈ (box r).filter (fun a => deg (val a) = r), component K hK (val a) f x := by
    unfold PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.taylorCorrection
    apply Finset.sum_congr rfl
    intro a ha
    unfold PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.taylorMultiTerm
    dsimp [component, val]
    apply Finset.sum_congr rfl
    intro tau _
    let w := val a
    let E := @PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.iteratedPartial d
    have hE (l : List (Fin d)) : E l f = iteratedPartial l f := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        change coordPartial i (E l f) = coordPartial i (iteratedPartial l f)
        rw [ih]
    have hm : PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.multiPartial w f = multiPartial w f := hE _
    rw [hm]
    have hv : PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.gridVertex hK tau = point K hK tau := rfl
    have hh : PaperProofTasks.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Statlib.Imported.HolderApprox.gridWeight tau x = hat K tau x := by
      apply Finset.prod_congr rfl
      intro j hj
      first | rfl | exact max_comm _ _
    rw [hv, hh]
    dsimp [w, val]
    push_cast
    ring
  have coord_le_deg (w : Fin d → ℕ) (j : Fin d) : w j ≤ deg w :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (w i)) (Finset.mem_univ j)
  let S := (box u).filter (fun a => deg (val a) ≤ u)
  let I := ℕ ⊕ (Fin d → Fin (u+1))
  let key (a : Fin d → Fin (u+1)) : I := if deg (val a) ≤ d then Sum.inl (deg (val a)) else Sum.inr a
  let F : Finset I := S.image key
  let target (K : ℕ) (hK : 0 < K) (g : UnitCube d → ℝ) (j : I) (x : UnitCube d) : ℝ :=
    match j with
    | Sum.inl r => if r = 0 then component K hK (fun _ => 0) g x else
        ∑ a ∈ (box r).filter (fun a => deg (val a) = r), component K hK (val a) g x
    | Sum.inr a => component K hK (val a) g x
  have key_sum (K : ℕ) (hK : 0 < K) (g : UnitCube d → ℝ) (x : UnitCube d) :
      F.sum (fun j => target K hK g j x) = S.sum (fun a => component K hK (val a) g x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := F) (fun a ha => Finset.mem_image.mpr ⟨a, ha, rfl⟩)]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨a, ha, hja⟩ := Finset.mem_image.mp hj
    have hau : deg (val a) ≤ u := (Finset.mem_filter.mp ha).2
    by_cases had : deg (val a) ≤ d
    · have hj' : Sum.inl (deg (val a)) = j := by simpa only [key, if_pos had] using hja
      rw [← hj']
      let r := deg (val a)
      change target K hK g (Sum.inl r) x = ∑ b ∈ S.filter (fun b => key b = Sum.inl r), component K hK (val b) g x
      have hmem (b : Fin d → Fin (u+1)) : b ∈ S.filter (fun b => key b = Sum.inl r) ↔ deg (val b) = r := by
        simp only [S, box, Finset.mem_filter, Finset.mem_univ, true_and, key]
        by_cases hb : deg (val b) ≤ d
        · simp only [if_pos hb]
          exact ⟨fun h => Sum.inl.inj h.2, fun h => ⟨h.symm ▸ hau, congrArg Sum.inl h⟩⟩
        · simp only [if_neg hb, reduceCtorEq, and_false, false_iff]
          intro h; exact hb (h.symm ▸ had)
      by_cases hr : r = 0
      · have hz (b : Fin d → Fin (u+1)) (hb : deg (val b) = r) : val b = fun _ => 0 := by
          funext i
          have hh := coord_le_deg (val b) i
          omega
        let z : Fin d → Fin (u+1) := fun _ => 0
        have hzmem : z ∈ S.filter (fun b => key b = Sum.inl r) := (hmem z).2 (by simp [z, deg, val, hr])
        rw [Finset.sum_eq_single z (fun b hb hne => False.elim (hne (by
          funext i
          apply Fin.ext
          exact congrFun (hz b ((hmem b).1 hb)) i))) (fun h => False.elim (h hzmem))]
        simp only [target, if_pos hr]
        rw [hz z ((hmem z).1 hzmem)]
      · simp only [target, if_neg hr]
        symm
        refine Finset.sum_bij (fun b hb i => ⟨(b i).val, Nat.lt_succ_of_le ((coord_le_deg (val b) i).trans_eq ((hmem b).1 hb))⟩) ?_ ?_ ?_ ?_
        · intro b hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem b).1 hb⟩
        · intro b hb c hc hbc
          funext i
          exact Fin.ext (congrArg (fun z : Fin d → Fin (r+1) => (z i).val) hbc)
        · intro b hb
          have hbr := (Finset.mem_filter.mp hb).2
          let c : Fin d → Fin (u+1) := fun i => ⟨(b i).val, Nat.lt_succ_of_le ((coord_le_deg (val b) i).trans (hbr.trans_le hau))⟩
          exact ⟨c, (hmem c).2 hbr, by funext i; rfl⟩
        · intros; rfl
    · have hj' : Sum.inr a = j := by simpa only [key, if_neg had] using hja
      rw [← hj']
      have he : S.filter (fun b => key b = Sum.inr a) = {a} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_singleton, key]
        by_cases hb : deg (val b) ≤ d
        · simp only [if_pos hb, reduceCtorEq, and_false, false_iff]
          rintro rfl; exact had hb
        · simp only [if_neg hb]
          exact ⟨fun h => Sum.inr.inj h.2, fun h => ⟨h.symm ▸ ha, congrArg Sum.inr h⟩⟩
      rw [he, Finset.sum_singleton]
  have normalize (B : ℝ) (f : UnitCube d → ℝ) (hB : 0 ≤ B)
      (hf : f ∈ HolderClass d s B) :
      ∃ g : UnitCube d → ℝ, g ∈ HolderClass d s 1 ∧ ∀ x, f x = B * g x := by
    let b := B⁻¹
    let g : UnitCube d → ℝ := fun x => b * f x
    have hb : 0 ≤ b := inv_nonneg.mpr hB
    have hbB : b * B ≤ 1 := by
      rcases hB.eq_or_lt with he | hp
      · simp [b, ← he]
      · simp [b, hp.ne']
    have slice (v : UnitCube d → ℝ) (i : Fin d) (x : UnitCube d) :
        coordSlice (fun y => b * v y) i x = fun t => b * coordSlice v i x t := by
      funext t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [coordSlice, ht]
    have iter (l : List (Fin d)) (hl : iteratedPartialExists l f) :
        iteratedPartialExists l g ∧ iteratedPartial l g = fun x => b * iteratedPartial l f x := by
      induction l with
      | nil => exact ⟨trivial, rfl⟩
      | cons i l ih =>
        obtain ⟨hex, heq⟩ := ih hl.1
        constructor
        · refine ⟨hex, fun x => ?_⟩
          rw [heq, slice]
          exact (hl.2 x).const_mul b
        · funext x
          change coordPartial i (iteratedPartial l g) x = b * coordPartial i (iteratedPartial l f) x
          rw [heq]
          unfold coordPartial
          rw [slice, derivWithin_const_mul b (hl.2 x)]
    have hm (w : Fin d → ℕ) (hw : (∑ j, w j) ≤ u) :
        multiPartial w g = fun x => b * multiPartial w f x := (iter _ (hf.1 w hw).1).2
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · intro w hw
      refine ⟨(iter _ (hf.1 w hw).1).1, fun x => ?_⟩
      rw [hm w hw, abs_mul, abs_of_nonneg hb]
      exact (mul_le_mul_of_nonneg_left ((hf.1 w hw).2 x) hb).trans hbB
    · intro w hw x y hxy
      rw [hm w hw.le, ← mul_sub, abs_mul, abs_of_nonneg hb, mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (hf.2 w hw x y hxy) hb).trans hbB
    · intro x
      rcases hB.eq_or_lt with he | hp
      · have hz := (hf.1 (fun _ => 0) (by simp)).2 x
        rw [zero_index, ← he, abs_nonpos_iff] at hz
        simp [← he, hz]
      · dsimp [g, b]
        field_simp
  have grid (D : ℕ) (hD : 0 < D) : ∃ J : ℕ, 0 < J ∧
      (((2^J : ℕ) : ℝ)^d * ((J : ℝ) + 1) ≤ 2^(d+1) * D * Real.logb 2 (2 * D)) ∧
      Real.rpow ((2^J : ℕ) : ℝ) (-s) ≤ Real.rpow (D : ℝ) (-s / d) := by
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hDp : (0 : ℝ) < D := by positivity
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    let t := Real.logb 2 (D : ℝ)
    have ht : 0 ≤ t := Real.logb_nonneg (by norm_num) hD1
    let q := t / (d : ℝ)
    have hq : 0 ≤ q := div_nonneg ht hdR.le
    have hqt : q ≤ t := (div_le_iff₀ hdR).2 (by nlinarith)
    let J : ℕ := max 1 (Nat.ceil q)
    have hJ : 0 < J := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hJlo : q ≤ (J : ℝ) := (Nat.le_ceil q).trans (by exact_mod_cast (le_max_right 1 (Nat.ceil q)))
    have hceil : (Nat.ceil q : ℝ) ≤ q + 1 := by
      have hh : Nat.ceil q ≤ Nat.floor q + 1 := Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one q).le)
      have hh' : (Nat.ceil q : ℝ) ≤ (Nat.floor q : ℝ) + 1 := by exact_mod_cast hh
      linarith [Nat.floor_le hq]
    have hJhi : (J : ℝ) ≤ q + 1 := by simpa [J] using (max_le (show (1 : ℝ) ≤ q + 1 by linarith) hceil)
    have hlog : Real.logb 2 (2 * (D : ℝ)) = 1 + t := by
      rw [Real.logb_mul (by norm_num) hDp.ne']
      have htwo := Real.logb_rpow (b := (2 : ℝ)) (x := (1 : ℝ)) (by norm_num) (by norm_num)
      have hh : Real.logb 2 2 = 1 := by simpa using htwo
      rw [hh]
    have hbase : (2 : ℝ) ^ t = (D : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hDp
    have hqd : q * (d : ℝ) = t := div_mul_cancel₀ _ hdR.ne'
    have hcast : ((2^J : ℕ) : ℝ) = (2 : ℝ) ^ (J : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    have hKlo : (2 : ℝ) ^ q ≤ ((2^J : ℕ) : ℝ) := hcast ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) hJlo
    have hKhi : ((2^J : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ q := by
      rw [hcast, ← show (2 : ℝ) ^ (1 + q) = 2 * (2 : ℝ)^q by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hKpow : ((2 : ℝ) ^ q)^d = D := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hqd, hbase]
    have hKd : ((2^J : ℕ) : ℝ)^d ≤ (2 : ℝ)^d * D := by
      simpa only [mul_pow, hKpow] using pow_le_pow_left₀ (by positivity) hKhi d
    refine ⟨J, hJ, ?_, ?_⟩
    · calc
        ((2^J : ℕ) : ℝ)^d * ((J : ℝ) + 1) ≤ (2 : ℝ)^d * (D : ℝ) * (2 * Real.logb 2 (2 * D)) :=
          mul_le_mul hKd (by rw [hlog]; linarith) (by positivity) (by positivity)
        _ = _ := by rw [pow_succ]; ring
    · calc
        Real.rpow ((2^J : ℕ) : ℝ) (-s) ≤ ((2 : ℝ) ^ q) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hKlo (by linarith)
        _ = _ := by
          change ((2 : ℝ) ^ q) ^ (-s) = (D : ℝ) ^ (-s / d)
          rw [← Real.rpow_mul (by norm_num), ← hbase, ← Real.rpow_mul (by norm_num)]
          congr 1
          dsimp [q]
          ring
  have poly : ∃ M : ℝ, 1 ≤ M ∧ ∀ J : ℕ, 0 < J →
      (J : ℝ) * ((J : ℝ) + 2)^d ≤ M * (((2^J : ℕ) : ℝ)^d) := by
    let a := Real.log 2
    have ha : 0 < a := Real.log_pos (by norm_num)
    let m : ℝ := 3^d * ((d+1).factorial : ℝ) / a^(d+1)
    have hm : 0 ≤ m := by positivity
    refine ⟨max 1 m, le_max_left _ _, ?_⟩
    intro J hJ
    have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hK : Real.exp (a * (J : ℝ)) = ((2^J : ℕ) : ℝ) := by
      rw [Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      push_cast
      rfl
    have hpow : (J : ℝ)^(d+1) ≤ ((d+1).factorial : ℝ) * ((2^J : ℕ) : ℝ) / a^(d+1) := by
      apply (le_div_iff₀ (by positivity)).2
      have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < ↑(d+1).factorial)).1
        (Real.pow_div_factorial_le_exp (a * (J : ℝ)) (by positivity) (d+1))
      rw [hK, mul_pow] at hh
      simpa only [mul_comm] using hh
    have hK1 : (1 : ℝ) ≤ ((2^J : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ (2 : ℕ)^J from one_le_pow₀ (by decide))
    have hKd : ((2^J : ℕ) : ℝ) ≤ ((2^J : ℕ) : ℝ)^d := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [hn, pow_succ]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK1)
    calc
      (J : ℝ) * ((J : ℝ) + 2)^d ≤ (J : ℝ) * (3 * (J : ℝ))^d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity)
      _ = 3^d * (J : ℝ)^(d+1) := by rw [mul_pow, pow_succ]; ring
      _ ≤ 3^d * (((d+1).factorial : ℝ) * ((2^J : ℕ) : ℝ) / a^(d+1)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = m * ((2^J : ℕ) : ℝ) := by dsimp [m]; ring
      _ ≤ max 1 m * (((2^J : ℕ) : ℝ)^d) :=
        mul_le_mul (le_max_right _ _) hKd (by positivity) (le_trans (by norm_num) (le_max_left _ _))
  obtain ⟨M, hM, hpoly⟩ := poly
  let A : ℝ := max (max A0 (max Alo Ahi)) (max (s*M/c0) (max (s*M/clo) (s/chi)))
  have hA0' : A0 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hAlo' : Alo ≤ A := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hAhi' : Ahi ≤ A := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hA : 1 ≤ A := hA0.trans hA0'
  have hAc0 : s*M ≤ c0*A := by
    rw [mul_comm c0 A]
    exact (div_le_iff₀ hc0).1 ((le_max_left _ _).trans (le_max_right _ _))
  have hAclo : s*M ≤ clo*A := by
    rw [mul_comm clo A]
    exact (div_le_iff₀ hclo).1 (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hAchi : s ≤ chi*A := by
    rw [mul_comm]
    exact (div_le_iff₀ hchi).1 (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have depth_bounds (J : ℕ) (hJ : 0 < J) (L : ℕ)
      (hL : A * (((2^J : ℕ) : ℝ)^d) * ((J : ℝ)+1) ≤ L) :
      let K : ℝ := ((2^J : ℕ) : ℝ)
      A0*K^d ≤ L ∧ Alo*K^d ≤ L ∧ Ahi*K^d ≤ L ∧
        (-c0*(L : ℝ)/((J : ℝ)+1)^d ≤ -s*(J : ℝ)) ∧
        (-clo*(L : ℝ)/((J : ℝ)+2)^(d-1) ≤ -s*(J : ℝ)) ∧
        (-chi*(L : ℝ)/K^d ≤ -s*(J : ℝ)) := by
    dsimp only
    let K : ℝ := ((2^J : ℕ) : ℝ)
    have hK : 0 < K := by dsimp [K]; positivity
    have hL' : A*K^d ≤ L := (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) J] : (1 : ℝ) ≤ (J : ℝ)+1)).trans hL
    have bound (c : ℝ) (hc : 0 < c) (hAc : s*M ≤ c*A) (v : ℝ) (hv : 0 < v)
        (hv' : v ≤ ((J : ℝ)+2)^d) : -c*(L : ℝ)/v ≤ -s*(J : ℝ) := by
      apply (div_le_iff₀ hv).2
      have hh : s * (J : ℝ) * v ≤ c*(L : ℝ) := calc
        s * (J : ℝ) * v ≤ s * ((J : ℝ) * ((J : ℝ)+2)^d) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hv' (by positivity)
        _ ≤ s * (M * K^d) := mul_le_mul_of_nonneg_left (hpoly J hJ) hspos.le
        _ = s*M*K^d := by ring
        _ ≤ (c*A)*K^d := mul_le_mul_of_nonneg_right hAc (by positivity)
        _ = c*(A*K^d) := by ring
        _ ≤ c*(L : ℝ) := mul_le_mul_of_nonneg_left hL' hc.le
      linarith only [hh]
    refine ⟨(mul_le_mul_of_nonneg_right hA0' (by positivity)).trans hL',
      (mul_le_mul_of_nonneg_right hAlo' (by positivity)).trans hL',
      (mul_le_mul_of_nonneg_right hAhi' (by positivity)).trans hL',
      bound c0 hc0 hAc0 _ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) d),
      bound clo hclo hAclo _ (by positivity) ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [hn, pow_succ]
      change ((J : ℝ)+2)^n ≤ ((J : ℝ)+2)^n * ((J : ℝ)+2)
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    · apply (div_le_iff₀ (by positivity : 0 < K^d)).2
      have hh : s * (J : ℝ) * K^d ≤ chi * (L : ℝ) := calc
        _ ≤ s * ((J : ℝ)+1) * K^d := by gcongr; linarith
        _ = s * (K^d * ((J : ℝ)+1)) := by ring
        _ ≤ (chi*A) * (K^d * ((J : ℝ)+1)) := mul_le_mul_of_nonneg_right hAchi (by positivity)
        _ = chi * (A*K^d*((J : ℝ)+1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hL hchi.le
      linarith only [hh]
  have assemble : ∃ (W : ℕ) (G E : ℝ), 0 < W ∧ 1 ≤ G ∧ 0 ≤ E ∧
      ∀ (J : ℕ), 0 < J → ∀ (L : ℕ),
        A * (((2^J : ℕ) : ℝ)^d) * ((J : ℝ)+1) ≤ L →
        ∀ g ∈ HolderClass d s 1, ∃ N : ReLUNet d L,
          (∀ k : Fin (L+2), N.p k.val ≤ W) ∧ N.ssnp ≤ G ∧
          ∀ x : UnitCube d, |g x - N.eval (fun j => (x j : ℝ))| ≤ E * Real.rpow ((2^J : ℕ) : ℝ) (-s) := by
    let width : I → ℕ := fun j => match j with
      | Sum.inl r => if r = 0 then 12*d*2^d else Wlo
      | Sum.inr _ => Whi
    let budget : I → ℝ := fun j => match j with
      | Sum.inl r => if r = 0 then G0 else Glo
      | Sum.inr _ => Ghi
    let pref : I → ℝ := fun j => match j with
      | Sum.inl r => if r = 0 then P0 else Plo
      | Sum.inr _ => 2^(d+2)
    have hpref (j : I) : 0 ≤ pref j := by
      cases j with
      | inl r => by_cases hr : r = 0 <;> simp only [pref, hr, if_true, if_false] <;> first | exact hP0.le | dsimp [Plo]; positivity
      | inr a => dsimp [pref]; positivity
    refine ⟨max d (max 1 (F.sum width)), max 1 (F.sum budget), CT + F.sum pref,
      hd.trans_le (le_max_left _ _), le_max_left _ _,
      add_nonneg hCT.le (Finset.sum_nonneg (fun j _ => hpref j)), ?_⟩
    intro J hJ L hL g hg
    let K : ℕ := 2^J
    have hK : 0 < K := by dsimp [K]; positivity
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    let R := Real.rpow (K : ℝ) (-s)
    have hdec (z : ℝ) (hz : z ≤ -s * (J : ℝ)) : Real.rpow 2 z ≤ R := by
      have hk : (K : ℝ) = (2 : ℝ) ^ (J : ℝ) := by rw [Real.rpow_natCast]; dsimp [K]; push_cast; rfl
      change (2 : ℝ)^z ≤ (K : ℝ)^(-s)
      rw [hk, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (J : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hz
    have hfac (r : ℕ) : Real.rpow (K : ℝ) (-(r : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hK1 (neg_nonpos.mpr (Nat.cast_nonneg _))
    obtain ⟨hL0, hLlo, hLhi, hz0, hzlo, hzhi⟩ := depth_bounds J hJ L hL
    have hLp : 0 < L := by exact_mod_cast (show (0 : ℝ) < L from lt_of_lt_of_le (by positivity) hL)
    have branches (j : ↥F) : ∃ N : ReLUNet d L, (∀ k : Fin (L+2), N.p k.val ≤ width j.val) ∧
        N.ssnp ≤ budget j.val ∧ ∀ x : UnitCube d,
          |N.eval (fun i => (x i : ℝ)) - target K hK g j.val x| ≤ pref j.val * R := by
      obtain ⟨j, hj⟩ := j
      obtain ⟨a, ha, hja⟩ := Finset.mem_image.mp hj
      have hau : deg (val a) ≤ u := (Finset.mem_filter.mp ha).2
      subst j
      by_cases had : deg (val a) ≤ d
      · simp only [key, if_pos had]
        let r := deg (val a)
        change ∃ N : ReLUNet d L, (∀ k : Fin (L+2), N.p k.val ≤ width (Sum.inl r)) ∧
          N.ssnp ≤ budget (Sum.inl r) ∧ ∀ x : UnitCube d,
            |N.eval (fun i => (x i : ℝ)) - target K hK g (Sum.inl r) x| ≤ pref (Sum.inl r) * R
        by_cases hr : r = 0
        · obtain ⟨N, hNW, hNG, hNe⟩ := nodal J hJ g hg L hL0
          simp only [width, budget, pref, target, if_pos hr]
          exact ⟨N, hNW, hNG, fun x => (hNe x).trans (mul_le_mul_of_nonneg_left (hdec _ hz0) hP0.le)⟩
        · have hr1 : 1 ≤ r := by omega
          have hrdu : r ≤ min d u := le_min had hau
          obtain ⟨P, hP, herr⟩ := hlo s hs J hJ g (class_transport g hg).1 r hr1 hrdu L hLlo
          obtain ⟨_, _, N, hNW, hNG, he⟩ := (net_transport L Wlo Glo P).1 hP
          refine ⟨N, by simpa only [width, if_neg hr] using hNW,
            by simpa only [budget, if_neg hr] using hNG, fun x => ?_⟩
          simp only [target, pref, if_neg hr]
          rw [← he, ← low_eq]
          refine (herr x).trans ?_
          change Plo * Real.rpow (K : ℝ) (-(r : ℝ)) * Real.rpow 2 (-clo*(L : ℝ)/((J : ℝ)+2)^(d-1)) ≤ Plo * R
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by dsimp [Plo]; positivity)
          exact (mul_le_mul_of_nonneg_right (hfac r) (Real.rpow_nonneg (by norm_num) _)).trans (by simpa using hdec _ hzlo)
      · simp only [key, if_neg had, width, budget, pref, target]
        have hda : d+1 ≤ deg (val a) := by omega
        obtain ⟨P, hP, herr⟩ := hhi J hJ g (class_transport g hg).2 (val a) hda hau L hLhi
        obtain ⟨_, _, N, hNW, hNG, he⟩ := (net_transport L Whi Ghi P).2 hP
        refine ⟨N, hNW, hNG, fun x => ?_⟩
        rw [← he, ← high_eq]
        refine (herr x).trans ?_
        change (2 : ℝ)^(d+2) * _ * Real.rpow 2 (-chi*(L : ℝ)/(K : ℝ)^d) ≤ 2^(d+2) * R
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hdecay : Real.rpow 2 (-chi*(L : ℝ)/(K : ℝ)^d) ≤ R := hdec _ hzhi
        have hbound : Real.rpow (K : ℝ) (-(deg (val a) : ℝ)) * Real.rpow 2 (-chi*(L : ℝ)/(K : ℝ)^d) ≤ R := by
          calc
            _ ≤ 1 * Real.rpow 2 (-chi*(L : ℝ)/(K : ℝ)^d) := mul_le_mul_of_nonneg_right (hfac (deg (val a))) (Real.rpow_nonneg (by norm_num) _)
            _ ≤ R := by rw [one_mul]; exact hdecay
        change (K : ℝ) ^ (-(deg (val a) : ℤ)) * Real.rpow 2 (-chi*(L : ℝ)/(K : ℝ)^d) ≤ R
        rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
        exact hbound
    choose N hNW hNG hNerr using branches
    obtain ⟨Q, hQW, hQeval, hQG⟩ := same_input_ssnp_sum_60bce01f d L hd hLp F N (fun j => width j.val) hNW
    refine ⟨Q, by simpa only [Finset.sum_attach] using hQW, ?_, ?_⟩
    · apply hQG.trans
      calc
        F.attach.sum (fun j => (N j).ssnp) ≤ F.attach.sum (fun j => budget j.val) := Finset.sum_le_sum (fun j _ => hNG j)
        _ ≤ max 1 (F.sum budget) := by rw [Finset.sum_attach]; exact le_max_right _ _
    · intro x
      let T := F.sum (fun j => target K hK g j x)
      have hT : |g x - T| ≤ CT * R := by
        dsimp only [T]
        rw [key_sum K hK g x]
        exact htaylor J hJ g hg x
      have hQ : |T - Q.eval (fun i => (x i : ℝ))| ≤ F.sum pref * R := by
        rw [abs_sub_comm, hQeval, show T = F.attach.sum (fun j => target K hK g j.val x) from (Finset.sum_attach _ _).symm, ← Finset.sum_sub_distrib]
        calc
          _ ≤ F.attach.sum (fun j => |(N j).eval (fun i => (x i : ℝ)) - target K hK g j.val x|) := Finset.abs_sum_le_sum_abs _ _
          _ ≤ F.attach.sum (fun j => pref j.val * R) := Finset.sum_le_sum (fun j _ => hNerr j x)
          _ = _ := (Finset.sum_attach F (fun j => pref j * R)).trans (Finset.sum_mul F pref R).symm
      calc
        _ = |(g x - T) + (T - Q.eval (fun i => (x i : ℝ)))| := by congr 1; ring
        _ ≤ |g x - T| + |T - Q.eval (fun i => (x i : ℝ))| := abs_add_le _ _
        _ ≤ CT * R + F.sum pref * R := add_le_add hT hQ
        _ = _ := by ring
  obtain ⟨W, G, E, hW, hG, hE, hunit⟩ := assemble
  let C : ℝ := max 1 (max (A * (2 : ℝ)^(d+1)) E)
  have hC : 1 ≤ C := le_max_left _ _
  have hCA : A * (2 : ℝ)^(d+1) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCE : E ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, W, G, hC, hW, hG, ?_⟩
  intro B f hB hf D hD
  dsimp only
  let LD : ℕ := Nat.ceil (C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)))
  obtain ⟨J, hJ, hdepth, hrate⟩ := grid D hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog : 0 ≤ Real.logb 2 (2 * (D : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  have hLD : A * (((2^J : ℕ) : ℝ)^d) * ((J : ℝ)+1) ≤ (LD : ℝ) := calc
    _ = A * ((((2^J : ℕ) : ℝ)^d) * ((J : ℝ)+1)) := by ring
    _ ≤ A * ((2 : ℝ)^(d+1) * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))) := mul_le_mul_of_nonneg_left hdepth (by positivity)
    _ = (A * (2 : ℝ)^(d+1) * (D : ℝ)) * Real.logb 2 (2 * (D : ℝ)) := by ring
    _ ≤ C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA (by positivity)) hlog
    _ ≤ (LD : ℝ) := Nat.le_ceil _
  have hLDp : 0 < LD := by exact_mod_cast (show (0 : ℝ) < LD from lt_of_lt_of_le (by positivity) hLD)
  obtain ⟨g, hg, hfg⟩ := normalize B f hB hf
  obtain ⟨N, hNW, hNG, hNerr⟩ := hunit J hJ LD hLD g hg
  obtain ⟨Q, hQp, hQeval, hQnorm⟩ := scalar_output_scale_ssnp_a73dd249 d LD N B hB
  refine ⟨Q.eval, ⟨hLDp, by positivity, Q, fun k => ?_, ?_, rfl⟩, ?_⟩
  · rw [hQp]; exact hNW k
  · rw [hQnorm]
    exact (mul_le_mul_of_nonneg_left hNG hB).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro x
    rw [hfg x, hQeval, ← mul_sub, abs_mul, abs_of_nonneg hB]
    calc
      _ ≤ B * (E * Real.rpow ((2^J : ℕ) : ℝ) (-s)) := mul_le_mul_of_nonneg_left (hNerr x) hB
      _ ≤ B * (E * Real.rpow (D : ℝ) (-s / d)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrate hE) hB
      _ ≤ B * (C * Real.rpow (D : ℝ) (-s / d)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCE (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hB
      _ = _ := by ring
  /- @proof-region region.root.b4cbbf67b057 end -/

end Statlib.Imported
