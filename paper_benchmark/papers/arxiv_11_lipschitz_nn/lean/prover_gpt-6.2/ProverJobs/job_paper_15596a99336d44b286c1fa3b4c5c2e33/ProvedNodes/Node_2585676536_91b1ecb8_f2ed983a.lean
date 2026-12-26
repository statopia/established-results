import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_3065758074_8d6e3160_5b30c4fd
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_531185222_9e634e7f_ba978b17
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
theorem split_network_calculus_91b1ecb8 : (∀ (d m e L₁ L₂ : ℕ) (N₁ : VectorReLUNet d m L₁) (N₂ : VectorReLUNet m e L₂),
      ∃ P : VectorReLUNet d e (L₁ + L₂),
        P.eval = N₂.eval ∘ N₁.eval ∧
        P.width ≤ max N₁.width N₂.width ∧
        P.ssnp ≤ N₂.ssnp * N₁.ssnp) ∧
    (∀ (m L : ℕ) (d e : Fin (m + 1) → ℕ)
        (N : (j : Fin (m + 1)) → VectorReLUNet (d j) (e j) L),
      ∃ P : VectorReLUNet (∑ j, d j) (∑ j, e j) L,
        (∀ (x : Fin (∑ j, d j) → ℝ) (j : Fin (m + 1)) (i : Fin (e j)),
          P.eval x (finSigmaFinEquiv (n := e) ⟨j, i⟩) =
            (N j).eval (fun a : Fin (d j) => x (finSigmaFinEquiv (n := d) ⟨j, a⟩)) i) ∧
        P.width ≤ ∑ j, (N j).width ∧
        ∀ k : Fin (L + 1),
          P.layerSSNP k ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin (m + 1) => (N j).layerSSNP k)) ∧
    (∀ (d e L : ℕ) (N : VectorReLUNet d e L) (E : Set (Fin d → ℝ)) (q : ℕ),
      (∃ b : Fin e → ℝ, ∀ (x : Fin d → ℝ), x ∈ E → ∀ i : Fin e, b i ≤ N.eval x i) →
      ∃ P : VectorReLUNet d e (L + q),
        Set.EqOn P.eval N.eval E ∧ P.width ≤ N.width ∧ P.ssnp ≤ N.ssnp ∧
        (e = 1 → P.ssnp = N.ssnp)) ∧
    (∀ (d e L : ℕ) (N : VectorReLUNet d e L) (c : ℝ),
      0 < L → 0 < N.ssnp → 0 < c →
      ∃ P : VectorReLUNet d e L,
        P.eval = N.eval ∧
        (∀ k : Fin (L + 2), P.p k.val = N.p k.val) ∧
        ∀ k : Fin (L + 1),
          P.layerSSNP k = (if k.val = 0 then c else if k.val = L then N.ssnp / c else 1)) := by
  /- @proof-region region.target-node.session.53e8a1ef86e9cec3 begin -/
  classical
  have admissible_exists {d e L : ℕ} (N : VectorReLUNet d e L) (k : ℕ) :
      ∃ I, N.admissible k I := by
    cases k with
    | zero => exact ⟨Finset.univ, rfl⟩
    | succ k =>
      by_cases hk : k < L
      · refine ⟨∅, ?_⟩
        simp [VectorReLUNet.admissible, hk]
      · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hk]⟩
  have norm_nonneg' {d e L : ℕ} (N : VectorReLUNet d e L) (k : Fin (L + 1))
      (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))) :
      0 ≤ N.submatrixNorm k I J := by
    unfold VectorReLUNet.submatrixNorm
    split <;> positivity
  have layer_lower {d e L : ℕ} (N : VectorReLUNet d e L) (k : Fin (L + 1))
      (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val)))
      (hI : N.admissible (k.val + 1) I) (hJ : N.admissible k.val J) :
      N.submatrixNorm k I J ≤ N.layerSSNP k := by
    unfold VectorReLUNet.layerSSNP
    refine le_csSup ?_ ?_
    swap
    · exact ⟨I, J, hI, hJ, rfl⟩
    apply Set.Finite.bddAbove
    apply (Set.finite_range (fun t : Finset (Fin (N.p (k.val + 1))) ×
        Finset (Fin (N.p k.val)) => N.submatrixNorm k t.1 t.2)).subset
    rintro a ⟨I', J', _, _, rfl⟩
    exact ⟨(I', J'), rfl⟩
  have layer_upper {d e L : ℕ} (N : VectorReLUNet d e L) (k : Fin (L + 1)) (r : ℝ)
      (h : ∀ I J, N.admissible (k.val + 1) I → N.admissible k.val J →
        N.submatrixNorm k I J ≤ r) : N.layerSSNP k ≤ r := by
    obtain ⟨I, hI⟩ := admissible_exists N (k.val + 1)
    obtain ⟨J, hJ⟩ := admissible_exists N k.val
    unfold VectorReLUNet.layerSSNP
    refine csSup_le ?_ ?_
    · exact ⟨_, I, J, hI, hJ, rfl⟩
    rintro a ⟨I', J', hI', hJ', rfl⟩
    exact h I' J' hI' hJ'
  have layer_nonneg {d e L : ℕ} (N : VectorReLUNet d e L) (k : Fin (L + 1)) :
      0 ≤ N.layerSSNP k := by
    obtain ⟨I, hI⟩ := admissible_exists N (k.val + 1)
    obtain ⟨J, hJ⟩ := admissible_exists N k.val
    exact (norm_nonneg' N k I J).trans (layer_lower N k I J hI hJ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact vector_relu_serial_8d6e3160
  · intro m L d e N
    obtain ⟨P, hev, hw, hnorm⟩ := vector_relu_parallel_9e634e7f m L d e N
    refine ⟨P, hev, hw, fun k => (hnorm k).trans ?_⟩
    exact ciSup_le (fun j => Finset.le_sup' (fun j => (N j).layerSSNP k) (Finset.mem_univ j))
  · intro d e L N E q hb
    cases q with
    | zero => exact ⟨N, fun _ _ => rfl, le_rfl, le_rfl, fun _ => rfl⟩
    | succ q =>
      obtain ⟨b, hb⟩ := hb
      let p (n : ℕ) := if n ≤ L + 1 then N.p n else N.p (L + 1)
      let w (k : Fin (L + q.succ + 1)) : Matrix (Fin (p (k.val + 1))) (Fin (p k.val)) ℝ :=
        if h : k.val ≤ L then
          (N.weight ⟨k.val, by omega⟩).submatrix
            (Fin.cast (if_pos (by omega))) (Fin.cast (if_pos (by omega)))
        else fun i j => if i.val = j.val then 1 else 0
      let B (k : Fin (L + q.succ + 1)) : Fin (p (k.val + 1)) → ℝ :=
        if h : k.val < L then
          fun i => N.bias ⟨k.val, by omega⟩ (Fin.cast (if_pos (by omega)) i)
        else if h' : k.val = L then
          fun i => N.bias ⟨L, by omega⟩ (Fin.cast (show p (k.val + 1) = N.p (L + 1) by
            change (if k.val + 1 ≤ L + 1 then N.p (k.val + 1) else N.p (L + 1)) = N.p (L + 1)
            rw [h', if_pos le_rfl]) i) -
            b (Fin.cast (show p (k.val + 1) = e by
              change (if k.val + 1 ≤ L + 1 then N.p (k.val + 1) else N.p (L + 1)) = e
              rw [h', if_pos le_rfl, N.outputWidth]) i)
        else if k.val = L + q.succ then
          fun i => b (Fin.cast (show p (k.val + 1) = e by
            change (if k.val + 1 ≤ L + 1 then N.p (k.val + 1) else N.p (L + 1)) = e
            rw [if_neg (by omega), N.outputWidth]) i)
        else fun _ => 0
      let P : VectorReLUNet d e (L + q.succ) := {
        p := p
        inputWidth := (if_pos (by omega)).trans N.inputWidth
        outputWidth := (if_neg (by omega)).trans N.outputWidth
        positiveWidth := fun k => by
          change 0 < if k.val ≤ L + 1 then N.p k.val else N.p (L + 1)
          split
          · rename_i h
            exact N.positiveWidth ⟨k.val, by omega⟩
          · exact N.positiveWidth ⟨L + 1, by omega⟩
        weight := w
        bias := B }
      have hp (n : ℕ) (h : n ≤ L + 1) : p n = N.p n := if_pos h
      have pe (n : ℕ) (h : L + 1 ≤ n) : p n = e := by
        by_cases hn : n ≤ L + 1
        · have he : n = L + 1 := by omega
          subst n
          exact (hp _ le_rfl).trans N.outputWidth
        · exact (if_neg hn).trans N.outputWidth
      have hsum (k : Fin (L + q.succ + 1)) (hk : k.val ≤ L)
          (z : Fin (N.p k.val) → ℝ) (i : Fin (p (k.val + 1))) :
          (∑ j, P.weight k i j * z (Fin.cast (hp _ (by omega)) j)) =
            ∑ j, N.weight ⟨k.val, by omega⟩ (Fin.cast (hp _ (by omega)) i) j * z j := by
        change (∑ j, w k i j * z (Fin.cast (hp _ (by omega)) j)) = _
        unfold w
        rw [dif_pos hk]
        exact (Fin.castOrderIso (hp k.val (by omega))).toEquiv.sum_comp
          (fun j => N.weight ⟨k.val, by omega⟩ (Fin.cast (hp _ (by omega)) i) j * z j)
      have htail (k : Fin (L + q.succ + 1)) (hk : L < k.val)
          (z : Fin (p k.val) → ℝ) (i : Fin (p (k.val + 1))) :
          P.affine k z i = z (Fin.cast ((pe _ (by omega)).trans (pe _ (by omega)).symm) i) +
            (if k.val = L + q.succ then b (Fin.cast (pe _ (by omega)) i) else 0) := by
        change (∑ j, w k i j * z j) + B k i = _
        have hn : ¬k.val ≤ L := by omega
        have hn' : ¬k.val < L := by omega
        have hn'' : k.val ≠ L := by omega
        unfold w B
        rw [dif_neg hn, dif_neg hn', dif_neg hn'']
        congr 1
        · let j₀ : Fin (p k.val) := Fin.cast ((pe _ (by omega)).trans (pe _ (by omega)).symm) i
          calc
            (∑ j : Fin (p k.val), (if i.val = j.val then 1 else 0) * z j) =
                (if i.val = j₀.val then 1 else 0) * z j₀ := by
              apply Finset.sum_eq_single j₀
              · intro j hj hne
                have hval : i.val ≠ j.val := fun he => hne (Fin.ext he.symm)
                simp [hval]
              · simp
            _ = z j₀ := by simp [j₀]
        · split <;> rfl
      let op {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (M : Matrix α β ℝ) :
          EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α :=
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
      have op_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (M : Matrix α β ℝ)
          (x : EuclideanSpace ℝ β) (i : α) : (op M x).ofLp i = ∑ j, M i j * x.ofLp j := by
        change (Matrix.toEuclideanLin M x).ofLp i = _
        rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
        rfl
      have sum_embed {α β : Type} [Fintype α] [Fintype β] (f : α ↪ β)
          (u : β → ℝ) (hu : ∀ i, 0 ≤ u i) : (∑ i, u (f i)) ≤ ∑ i, u i := by
        rw [← Finset.sum_map Finset.univ f u]
        apply Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_univ _)
        exact fun i _ _ => hu i
      have op_restrict {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
          (M : Matrix α β ℝ) (f : γ ↪ α) (g : δ ↪ β) :
          ‖op (M.submatrix f g)‖ ≤ ‖op M‖ := by
        apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        intro x
        let u (j : β) : ℝ := if h : ∃ i : δ, g i = j then x.ofLp (Classical.choose h) else 0
        let y : EuclideanSpace ℝ β := WithLp.toLp 2 u
        have huy (j : δ) : y.ofLp (g j) = x.ofLp j := by
          change u (g j) = _
          have h : ∃ i : δ, g i = g j := ⟨j, rfl⟩
          rw [show u (g j) = x.ofLp (Classical.choose h) from dif_pos h]
          rw [g.injective (Classical.choose_spec h)]
        have hzero (j : β) (hj : j ∉ Finset.univ.map g) : y.ofLp j = 0 := by
          change u j = _
          have hn : ¬∃ i : δ, g i = j := by
            rintro ⟨i, hi⟩
            exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
          exact dif_neg hn
        have hsum' (v : β → ℝ) (hv : ∀ j, j ∉ Finset.univ.map g → v j = 0) :
            (∑ j, v j) = ∑ j, v (g j) := by
          rw [← Finset.sum_map Finset.univ g v]
          exact (Finset.sum_subset (fun _ _ => Finset.mem_univ _) (fun j _ hj => hv j hj)).symm
        have hy : ‖y‖ = ‖x‖ := by
          have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            rw [hsum' (fun j => ‖y.ofLp j‖ ^ 2) (fun j hj => by simp [hzero j hj])]
            simp only [huy]
          nlinarith [norm_nonneg y, norm_nonneg x]
        have hf (i : γ) : (op (M.submatrix f g) x).ofLp i = (op M y).ofLp (f i) := by
          rw [op_apply, op_apply, hsum' (fun j => M (f i) j * y.ofLp j)
            (fun j hj => by simp [hzero j hj])]
          simp only [huy]
          rfl
        have hh : ‖op (M.submatrix f g) x‖ ≤ ‖op M y‖ := by
          apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          simp only [EuclideanSpace.norm_sq_eq, hf]
          exact sum_embed f (fun i => ‖(op M y).ofLp i‖ ^ 2) (fun _ => by positivity)
        exact hh.trans (hy ▸ (op M).le_opNorm y)
      have norm_cmp {d₁ e₁ l₁ d₂ e₂ l₂ : ℕ} (U : VectorReLUNet d₁ e₁ l₁)
          (V : VectorReLUNet d₂ e₂ l₂) (k : Fin (l₁ + 1)) (l : Fin (l₂ + 1))
          (I : Finset (Fin (U.p (k.val + 1)))) (J : Finset (Fin (U.p k.val)))
          (I' : Finset (Fin (V.p (l.val + 1)))) (J' : Finset (Fin (V.p l.val)))
          (f : Fin (U.p (k.val + 1)) ↪ Fin (V.p (l.val + 1)))
          (g : Fin (U.p k.val) ↪ Fin (V.p l.val))
          (hf : ∀ i ∈ I, f i ∈ I') (hg : ∀ j ∈ J, g j ∈ J')
          (hW : ∀ i j, U.weight k i j = V.weight l (f i) (g j)) :
          U.submatrixNorm k I J ≤ V.submatrixNorm l I' J' := by
        by_cases h : I = ∅ ∨ J = ∅
        · simpa only [VectorReLUNet.submatrixNorm, if_pos h] using norm_nonneg' V l I' J'
        have h' : ¬(I' = ∅ ∨ J' = ∅) := by
          rintro (hI' | hJ')
          · apply h; left
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro i hi
            simpa [hI'] using hf i hi
          · apply h; right
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro j hj
            simpa [hJ'] using hg j hj
        let ff : {i // i ∈ I} ↪ {i // i ∈ I'} :=
          ⟨fun i => ⟨f i.val, hf _ i.property⟩, fun a b hab => Subtype.ext (f.injective (congrArg Subtype.val hab))⟩
        let gg : {j // j ∈ J} ↪ {j // j ∈ J'} :=
          ⟨fun j => ⟨g j.val, hg _ j.property⟩, fun a b hab => Subtype.ext (g.injective (congrArg Subtype.val hab))⟩
        simp only [VectorReLUNet.submatrixNorm, if_neg h, if_neg h']
        let M := (V.weight l).submatrix (fun i : {i // i ∈ I'} => i.val) (fun j : {j // j ∈ J'} => j.val)
        have he : (U.weight k).submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val) =
            M.submatrix ff gg := by
          funext i j
          exact hW i.val j.val
        rw [he]
        exact op_restrict M ff gg
      let A (n : ℕ) (h : n ≤ L + 1) := (Fin.castOrderIso (hp n h)).toEquiv
      have wold (k : Fin (L + q.succ + 1)) (hk : k.val ≤ L)
          (i : Fin (p (k.val + 1))) (j : Fin (p k.val)) :
          P.weight k i j = N.weight ⟨k.val, by omega⟩ (A _ (by omega) i) (A _ (by omega) j) := by
        change w k i j = _
        unfold w
        rw [dif_pos hk]
        rfl
      have ad_old (n : ℕ) (hn : n ≤ L) (I : Finset (Fin (p n))) :
          P.admissible n I ↔ N.admissible n (I.map (A n (by omega)).toEmbedding) := by
        cases n with
        | zero =>
          change I = Finset.univ ↔ I.map (A 0 (by omega)).toEmbedding = Finset.univ
          conv_rhs => rw [← Finset.map_univ_equiv (A 0 (by omega)), Finset.map_inj]
        | succ n =>
          have hN : n < L := by omega
          have hP : n < L + q.succ := by omega
          simp only [VectorReLUNet.admissible, dif_pos hN, dif_pos hP]
          let f := A (n + 1) (by omega)
          let g := A n (by omega)
          let k : Fin (L + q.succ + 1) := ⟨n, by omega⟩
          let l : Fin (L + 1) := ⟨n, by omega⟩
          have wb (i : Fin (p (n + 1))) : P.bias k i = N.bias l (f i) := by
            change B k i = _
            unfold B
            rw [dif_pos (show k.val < L from hN)]
            rfl
          have opp (i j : Fin (p (n + 1))) :
              (P.weight k i, P.bias k i) = (-P.weight k j, -P.bias k j) ↔
              (N.weight l (f i), N.bias l (f i)) = (-N.weight l (f j), -N.bias l (f j)) := by
            constructor
            · intro h
              apply Prod.ext
              · funext a
                obtain ⟨a', rfl⟩ := g.surjective a
                have h' := congrFun (congrArg Prod.fst h) a'
                change P.weight k i a' = -P.weight k j a' at h'
                rw [wold k hN.le, wold k hN.le] at h'
                exact h'
              · have h' := congrArg Prod.snd h
                change P.bias k i = -P.bias k j at h'
                rw [wb, wb] at h'
                exact h'
            · intro h
              apply Prod.ext
              · funext a
                change P.weight k i a = -P.weight k j a
                rw [wold k hN.le, wold k hN.le]
                exact congrFun (congrArg Prod.fst h) (g a)
              · change P.bias k i = -P.bias k j
                rw [wb, wb]
                exact congrArg Prod.snd h
          constructor
          · intro had i j hi hj hij hop
            obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
            obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
            exact had i' j' hi' hj' (fun he => hij (congrArg f he)) ((opp i' j').mpr hop)
          · intro had i j hi hj hij hop
            exact had (f i) (f j) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
              (Finset.mem_map.mpr ⟨j, hj, rfl⟩) (fun he => hij (f.injective he)) ((opp i j).mp hop)
      have ad_last (I : Finset (Fin (N.p (L + 1)))) :
          N.admissible (L + 1) I ↔ I = Finset.univ := by
        simp [VectorReLUNet.admissible]
      have scalar_full (he : e = 1) : P.admissible (L + 1) Finset.univ := by
        have hp' : p (L + 1) = 1 := (pe _ le_rfl).trans he
        have hL : L < L + q.succ := by omega
        simp only [VectorReLUNet.admissible, dif_pos hL]
        intro i j hi hj hij
        exfalso
        apply hij
        apply Fin.ext
        have hi' : i.val < p (L + 1) := i.isLt
        have hj' : j.val < p (L + 1) := j.isLt
        omega
      have old_bound (k : Fin (L + q.succ + 1)) (hk : k.val ≤ L) :
          P.layerSSNP k ≤ N.layerSSNP ⟨k.val, by omega⟩ := by
        let l : Fin (L + 1) := ⟨k.val, by omega⟩
        change P.layerSSNP k ≤ N.layerSSNP l
        apply layer_upper
        intro I J hI hJ
        let f := A (k.val + 1) (by omega)
        let g := A k.val (by omega)
        let I' := if k.val < L then I.map f.toEmbedding else Finset.univ
        have hI' : N.admissible (k.val + 1) I' := by
          by_cases h : k.val < L
          · simpa only [I', if_pos h] using (ad_old (k.val + 1) (by omega) I).mp hI
          · have hN : ¬k.val < L := h
            change N.admissible (k.val + 1) (if k.val < L then I.map f.toEmbedding else Finset.univ)
            rw [if_neg h]
            simp [VectorReLUNet.admissible, hN]
        have hJ' := (ad_old k.val hk J).mp hJ
        have hmem (i : Fin (p (k.val + 1))) (hi : i ∈ I) : f i ∈ I' := by
          change f i ∈ if k.val < L then I.map f.toEmbedding else Finset.univ
          split
          · exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
          · exact Finset.mem_univ _
        exact (norm_cmp P N k l I J I' (J.map g.toEmbedding) f.toEmbedding g.toEmbedding
          hmem (fun j hj => Finset.mem_map.mpr ⟨j, hj, rfl⟩) (wold k hk)).trans
            (layer_lower N l I' (J.map g.toEmbedding) hI' hJ')
      have map_symm_map {α β : Type} (f : α ≃ β) (I : Finset β) :
          (I.map f.symm.toEmbedding).map f.toEmbedding = I := by
        ext i
        constructor
        · intro hi
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
          obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hj
          simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using hl
        · intro hi
          apply Finset.mem_map.mpr
          exact ⟨f.symm i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, f.apply_symm_apply i⟩
      have old_reverse (he : e = 1) (k : Fin (L + q.succ + 1)) (hk : k.val ≤ L) :
          N.layerSSNP ⟨k.val, by omega⟩ ≤ P.layerSSNP k := by
        let l : Fin (L + 1) := ⟨k.val, by omega⟩
        change N.layerSSNP l ≤ P.layerSSNP k
        apply layer_upper
        intro I J hI hJ
        let f := A (k.val + 1) (by omega)
        let g := A k.val (by omega)
        let I' := I.map f.symm.toEmbedding
        let J' := J.map g.symm.toEmbedding
        have hJ' : P.admissible k.val J' := by
          apply (ad_old k.val hk J').mpr
          rw [map_symm_map]
          exact hJ
        have hI' : P.admissible (k.val + 1) I' := by
          by_cases h : k.val < L
          · apply (ad_old (k.val + 1) (by omega) I').mpr
            rw [map_symm_map]
            exact hI
          · have hval : k.val = L := by omega
            have hu : I = Finset.univ := by
              change N.admissible (k.val + 1) I at hI
              simpa only [VectorReLUNet.admissible, dif_neg h] using hI
            have hU : I' = Finset.univ := by
              change I.map f.symm.toEmbedding = Finset.univ
              rw [hu, Finset.map_univ_equiv]
            rw [hU]
            have hv : k.val + 1 = L + 1 := by omega
            exact hv.symm ▸ scalar_full he
        have hW (i : Fin (N.p (k.val + 1))) (j : Fin (N.p k.val)) :
            N.weight l i j = P.weight k (f.symm i) (g.symm j) := by
          rw [wold k hk]
          change N.weight l i j = N.weight l (f (f.symm i)) (g (g.symm j))
          rw [f.apply_symm_apply, g.apply_symm_apply]
        exact (norm_cmp N P l k I J I' J' f.symm.toEmbedding g.symm.toEmbedding
          (fun i hi => Finset.mem_map.mpr ⟨i, hi, rfl⟩)
          (fun j hj => Finset.mem_map.mpr ⟨j, hj, rfl⟩) hW).trans (layer_lower P k I' J' hI' hJ')
      have ep : 0 < e := by
        rw [← N.outputWidth]
        exact N.positiveWidth ⟨L + 1, by omega⟩
      letI : Nonempty (Fin e) := ⟨⟨0, ep⟩⟩
      have op_one : ‖op (1 : Matrix (Fin e) (Fin e) ℝ)‖ = 1 := by
        have hi : op (1 : Matrix (Fin e) (Fin e) ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin e)) := by
          apply ContinuousLinearMap.ext
          intro x
          change WithLp.toLp 2 (op (1 : Matrix (Fin e) (Fin e) ℝ) x).ofLp = WithLp.toLp 2 x.ofLp
          congr 1
          funext i
          rw [op_apply]
          simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [hi, ContinuousLinearMap.norm_id]
      have tail_sub (k : Fin (L + q.succ + 1)) (hk : L < k.val)
          (I : Finset (Fin (p (k.val + 1)))) (J : Finset (Fin (p k.val))) (h : ¬(I = ∅ ∨ J = ∅)) :
          P.submatrixNorm k I J = ‖op ((1 : Matrix (Fin e) (Fin e) ℝ).submatrix
            (fun i : {i // i ∈ I} => Fin.cast (pe _ (by omega)) i.val)
            (fun j : {j // j ∈ J} => Fin.cast (pe _ (by omega)) j.val))‖ := by
        simp only [VectorReLUNet.submatrixNorm, if_neg h]
        change ‖op _‖ = ‖op _‖
        apply congrArg (fun M : Matrix {i // i ∈ I} {j // j ∈ J} ℝ => ‖op M‖)
        funext i j
        change w k i.val j.val = _
        unfold w
        rw [dif_neg (show ¬k.val ≤ L by omega)]
        change (if i.val.val = j.val.val then (1 : ℝ) else 0) =
          (1 : Matrix (Fin e) (Fin e) ℝ) (Fin.cast (pe _ (by omega)) i.val) (Fin.cast (pe _ (by omega)) j.val)
        rw [Matrix.one_apply]
        have hh : (Fin.cast (pe (k.val + 1) (by omega)) i.val = Fin.cast (pe k.val (by omega)) j.val) ↔
            i.val.val = j.val.val := ⟨fun he => congrArg Fin.val he, fun he => Fin.ext he⟩
        by_cases he : i.val.val = j.val.val
        · rw [if_pos he, if_pos (hh.mpr he)]
        · rw [if_neg he, if_neg (fun h' => he (hh.mp h'))]
      have tail_bound (k : Fin (L + q.succ + 1)) (hk : L < k.val) : P.layerSSNP k ≤ 1 := by
        apply layer_upper
        intro I J hI hJ
        by_cases h : I = ∅ ∨ J = ∅
        · simp [VectorReLUNet.submatrixNorm, h]
        rw [tail_sub k hk I J h, ← op_one]
        exact op_restrict (1 : Matrix (Fin e) (Fin e) ℝ)
          ((Function.Embedding.subtype _).trans (Fin.castOrderIso (pe (k.val + 1) (by omega))).toEquiv.toEmbedding)
          ((Function.Embedding.subtype _).trans (Fin.castOrderIso (pe k.val (by omega))).toEquiv.toEmbedding)
      have ad_tail_full (he : e = 1) (n : ℕ) (hn : L + 1 ≤ n) : P.admissible n Finset.univ := by
        cases n with
        | zero => omega
        | succ n =>
          by_cases h : n < L + q.succ
          · have hp' : p (n + 1) = 1 := (pe _ hn).trans he
            simp only [VectorReLUNet.admissible, dif_pos h]
            intro i j hi hj hij
            exfalso
            apply hij
            apply Fin.ext
            have h₁ : i.val < p (n + 1) := i.isLt
            have h₂ : j.val < p (n + 1) := j.isLt
            omega
          · simp [VectorReLUNet.admissible, h]
      have tail_reverse (he : e = 1) (k : Fin (L + q.succ + 1)) (hk : L < k.val) : 1 ≤ P.layerSSNP k := by
        have hi : (Finset.univ : Finset (Fin (p (k.val + 1)))) ≠ ∅ := by
          apply Finset.nonempty_iff_ne_empty.mp
          exact ⟨Fin.cast (pe _ (by omega)).symm ⟨0, ep⟩, Finset.mem_univ _⟩
        have hj : (Finset.univ : Finset (Fin (p k.val))) ≠ ∅ := by
          apply Finset.nonempty_iff_ne_empty.mp
          exact ⟨Fin.cast (pe _ (by omega)).symm ⟨0, ep⟩, Finset.mem_univ _⟩
        have h := layer_lower P k Finset.univ Finset.univ
          (ad_tail_full he _ (by omega)) (ad_tail_full he _ (by omega))
        rw [tail_sub k hk _ _ (fun h => h.elim hi hj)] at h
        let f : Fin e ↪ {i : Fin (p (k.val + 1)) // i ∈ (Finset.univ : Finset _)} :=
          ⟨fun i => ⟨Fin.cast (pe _ (by omega)).symm i, Finset.mem_univ _⟩,
            fun a b hab => Fin.ext (congrArg (fun z => z.val.val) hab)⟩
        let g : Fin e ↪ {j : Fin (p k.val) // j ∈ (Finset.univ : Finset _)} :=
          ⟨fun j => ⟨Fin.cast (pe _ (by omega)).symm j, Finset.mem_univ _⟩,
            fun a b hab => Fin.ext (congrArg (fun z => z.val.val) hab)⟩
        let M := (1 : Matrix (Fin e) (Fin e) ℝ).submatrix
          (fun i : {i : Fin (p (k.val + 1)) // i ∈ (Finset.univ : Finset _)} => Fin.cast (pe _ (by omega)) i.val)
          (fun j : {j : Fin (p k.val) // j ∈ (Finset.univ : Finset _)} => Fin.cast (pe _ (by omega)) j.val)
        have hM : M.submatrix f g = 1 := by
          funext i j
          rfl
        have hR := op_restrict M f g
        rw [hM] at hR
        have hR' : ‖op (1 : Matrix (Fin e) (Fin e) ℝ)‖ ≤ ‖op M‖ := hR
        rw [op_one] at hR'
        exact hR'.trans h
      let C := (Fin.castOrderIso (show (L + 1) + q.succ = L + q.succ + 1 by omega)).toEquiv
      have prod_split : P.ssnp =
          (∏ k : Fin (L + 1), P.layerSSNP (C (Fin.castAdd q.succ k))) *
          (∏ k : Fin q.succ, P.layerSSNP (C (Fin.natAdd (L + 1) k))) := by
        rw [VectorReLUNet.ssnp, ← C.prod_comp P.layerSSNP]
        exact Fin.prod_univ_add (fun k => P.layerSSNP (C k))
      have hfirst (k : Fin (L + 1)) : (C (Fin.castAdd q.succ k)).val = k.val := rfl
      have hrest (k : Fin q.succ) : (C (Fin.natAdd (L + 1) k)).val = L + 1 + k.val := rfl
      refine ⟨P, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hpre (n : ℕ) (hn : n ≤ L) (i : Fin (p n)) :
            P.hiddenEval x n (by omega) i = N.hiddenEval x n hn (Fin.cast (hp _ (by omega)) i) := by
          induction n with
          | zero =>
            change x (Fin.cast P.inputWidth i) = x (Fin.cast N.inputWidth (Fin.cast (hp _ (by omega)) i))
            rfl
          | succ n ih =>
            simp only [VectorReLUNet.hiddenEval]
            congr 1
            let k : Fin (L + q.succ + 1) := ⟨n, by omega⟩
            change (∑ j, P.weight k i j * P.hiddenEval x n (by omega) j) + B k i = _
            rw [show P.hiddenEval x n (by omega) = fun j =>
              N.hiddenEval x n (by omega) (Fin.cast (hp _ (by omega)) j) from funext (ih (by omega)),
              hsum k (by dsimp [k]; omega)]
            have hk : k.val < L := by dsimp [k]; omega
            simp only [B, dif_pos hk, VectorReLUNet.affine]
            rfl
        have hpost (n : ℕ) (hlo : L + 1 ≤ n) (hhi : n ≤ L + q.succ) (i : Fin (p n)) :
            P.hiddenEval x n hhi i = N.eval x (Fin.cast (pe _ hlo) i) - b (Fin.cast (pe _ hlo) i) := by
          induction n with
          | zero => omega
          | succ n ih =>
            simp only [VectorReLUNet.hiddenEval]
            by_cases hn : n = L
            · subst n
              let k : Fin (L + q.succ + 1) := ⟨L, by omega⟩
              have haff : P.affine k (P.hiddenEval x L (by omega)) i =
                  N.eval x (Fin.cast (pe _ hlo) i) - b (Fin.cast (pe _ hlo) i) := by
                change (∑ j, P.weight k i j * P.hiddenEval x L (by omega) j) + B k i = _
                rw [show P.hiddenEval x L (by omega) = fun j =>
                  N.hiddenEval x L le_rfl (Fin.cast (hp _ (by omega)) j) from funext (hpre L le_rfl),
                  hsum k (by dsimp [k]; omega)]
                have hcast : Fin.cast N.outputWidth.symm (Fin.cast (pe _ hlo) i) =
                    Fin.cast (hp (L + 1) le_rfl) i := Fin.ext rfl
                simp only [B, k, dif_neg (show ¬L < L by omega), dite_true,
                  VectorReLUNet.eval, VectorReLUNet.affine, hcast]
                ring
              rw [haff]
              exact max_eq_left (sub_nonneg.mpr (hb x hx _))
            · let k : Fin (L + q.succ + 1) := ⟨n, by omega⟩
              have hk : L < k.val := by dsimp [k]; omega
              have hkn : k.val ≠ L + q.succ := by dsimp [k]; omega
              change max (P.affine k (P.hiddenEval x n (by omega)) i) 0 = _
              rw [htail k hk, if_neg hkn, add_zero, ih (by omega)]
              have he : Fin.cast (pe n (by omega))
                  (Fin.cast ((pe (n + 1) (by omega)).trans (pe n (by omega)).symm) i) =
                    Fin.cast (pe _ hlo) i := Fin.ext rfl
              rw [he]
              exact max_eq_left (sub_nonneg.mpr (hb x hx _))
        funext i
        let k : Fin (L + q.succ + 1) := ⟨L + q.succ, by omega⟩
        change P.affine k (P.hiddenEval x (L + q.succ) le_rfl) (Fin.cast P.outputWidth.symm i) = _
        rw [htail k (by dsimp [k]; omega), if_pos (show k.val = L + q.succ from rfl), hpost _ (by omega)]
        have h₁ : Fin.cast (pe (L + q.succ) (by omega))
            (Fin.cast ((pe (L + q.succ + 1) (by omega)).trans (pe (L + q.succ) (by omega)).symm)
              (Fin.cast P.outputWidth.symm i)) = i := Fin.ext rfl
        have h₂ : Fin.cast (pe (L + q.succ + 1) (by omega)) (Fin.cast P.outputWidth.symm i) = i := Fin.ext rfl
        rw [h₁, h₂]
        ring
      · apply Finset.sup_le
        intro k hk
        change p k.val ≤ N.width
        dsimp [p]
        split
        · rename_i h
          exact Finset.le_sup (f := fun j : Fin (L + 2) => N.p j.val)
            (Finset.mem_univ (⟨k.val, by omega⟩ : Fin (L + 2)))
        · exact Finset.le_sup (f := fun j : Fin (L + 2) => N.p j.val)
            (Finset.mem_univ (⟨L + 1, by omega⟩ : Fin (L + 2)))
      · rw [prod_split]
        have h₁ : (∏ k : Fin (L + 1), P.layerSSNP (C (Fin.castAdd q.succ k))) ≤ N.ssnp := by
          apply Finset.prod_le_prod (fun k _ => layer_nonneg P _)
          intro k _
          have hk : (C (Fin.castAdd q.succ k)).val ≤ L := by rw [hfirst]; have := k.isLt; omega
          exact old_bound _ hk
        have h₂ : (∏ k : Fin q.succ, P.layerSSNP (C (Fin.natAdd (L + 1) k))) ≤ 1 := by
          rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin q.succ))) (M := ℝ)]
          apply Finset.prod_le_prod (fun k _ => layer_nonneg P _)
          intro k _
          apply tail_bound
          rw [hrest]
          omega
        have hn : 0 ≤ N.ssnp := Finset.prod_nonneg (fun k _ => layer_nonneg N k)
        have htail' : 0 ≤ ∏ k : Fin q.succ, P.layerSSNP (C (Fin.natAdd (L + 1) k)) :=
          Finset.prod_nonneg (fun k _ => layer_nonneg P (C (Fin.natAdd (L + 1) k)))
        simpa only [mul_one] using mul_le_mul h₁ h₂ htail' hn
      · intro he
        rw [prod_split]
        have h₁ : (∏ k : Fin (L + 1), P.layerSSNP (C (Fin.castAdd q.succ k))) = N.ssnp := by
          apply Finset.prod_congr rfl
          intro k _
          have hk : (C (Fin.castAdd q.succ k)).val ≤ L := by rw [hfirst]; have := k.isLt; omega
          exact le_antisymm (old_bound _ hk) (old_reverse he _ hk)
        have h₂ : (∏ k : Fin q.succ, P.layerSSNP (C (Fin.natAdd (L + 1) k))) = 1 := by
          rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin q.succ))) (M := ℝ)]
          apply Finset.prod_congr rfl
          intro k _
          have hk : L < (C (Fin.natAdd (L + 1) k)).val := by rw [hrest]; omega
          exact le_antisymm (tail_bound _ hk) (tail_reverse he _ hk)
        rw [h₁, h₂, mul_one]
  · intro d e L N c hL hN hc
    have ha (k : Fin (L + 1)) : 0 < N.layerSSNP k := by
      by_contra! hn
      have hz := le_antisymm hn (layer_nonneg N k)
      have hprod : N.ssnp = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hz
      linarith
    let a (n : ℕ) : ℝ := if hn : n < L + 1 then N.layerSSNP ⟨n, hn⟩ else 1
    have ap (n : ℕ) : 0 < a n := by
      dsimp [a]
      split
      · exact ha _
      · norm_num
    let A (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, a i
    have Ap (n : ℕ) : 0 < A n := Finset.prod_pos (fun i _ => ap i)
    have As (n : ℕ) : A (n + 1) = A n * a n := Finset.prod_range_succ a n
    have AL : A (L + 1) = N.ssnp := by
      unfold A VectorReLUNet.ssnp
      rw [← Fin.prod_univ_eq_prod_range]
      apply Finset.prod_congr rfl
      intro i hi
      change (if hn : i.val < L + 1 then N.layerSSNP ⟨i.val, hn⟩ else 1) = N.layerSSNP i
      rw [dif_pos i.isLt]
    let s (n : ℕ) : ℝ := if n = 0 ∨ L < n then 1 else c / A n
    have sp (n : ℕ) : 0 < s n := by
      change 0 < if n = 0 ∨ L < n then 1 else c / A n
      split
      · norm_num
      · exact div_pos hc (Ap n)
    have s0 : s 0 = 1 := by simp [s]
    have sL : s (L + 1) = 1 := by simp [s]
    let t (k : ℕ) : ℝ := s (k + 1) / s k
    have tp (k : ℕ) : 0 < t k := div_pos (sp _) (sp _)
    let P : VectorReLUNet d e L :=
      { N with
        weight := fun k => t k.val • N.weight k
        bias := fun k => s (k.val + 1) • N.bias k }
    refine ⟨P, ?_, fun _ => rfl, ?_⟩
    · have haf (k : Fin (L + 1)) (z : Fin (N.p k.val) → ℝ) (i : Fin (N.p (k.val + 1))) :
          P.affine k (fun j => s k.val * z j) i = s (k.val + 1) * N.affine k z i := by
        change (∑ j, (t k.val * N.weight k i j) * (s k.val * z j)) +
            s (k.val + 1) * N.bias k i = s (k.val + 1) * ((∑ j, N.weight k i j * z j) + N.bias k i)
        rw [mul_add, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [t]
        field_simp [(sp k.val).ne']
        <;> ring
      have hh (x : Fin d → ℝ) (n : ℕ) (hn : n ≤ L) (i : Fin (N.p n)) :
          P.hiddenEval x n hn i = s n * N.hiddenEval x n hn i := by
        induction n with
        | zero => simp [VectorReLUNet.hiddenEval, P, s0]
        | succ n ih =>
          simp only [VectorReLUNet.hiddenEval]
          have hf : P.hiddenEval x n (by omega) = fun j => s n * N.hiddenEval x n (by omega) j :=
            funext (ih (by omega))
          rw [hf, haf]
          simpa only [zero_mul, mul_comm] using
            (max_mul_of_nonneg (N.affine ⟨n, by omega⟩ (N.hiddenEval x n (by omega)) i)
              0 (sp (n + 1)).le).symm
      funext x i
      unfold VectorReLUNet.eval
      have hf : P.hiddenEval x L le_rfl = fun j => s L * N.hiddenEval x L le_rfl j :=
        funext (hh x L le_rfl)
      rw [hf, haf, sL, one_mul]
    · have had (n : ℕ) (I : Finset (Fin (N.p n))) : P.admissible n I ↔ N.admissible n I := by
        cases n with
        | zero => rfl
        | succ n =>
          by_cases hn : n < L
          · simp only [VectorReLUNet.admissible, dif_pos hn]
            let jn : Fin (L + 1) := ⟨n, by omega⟩
            have hop (i j : Fin (N.p (n + 1))) :
                (P.weight jn i, P.bias jn i) = (-P.weight jn j, -P.bias jn j) ↔
                (N.weight jn i, N.bias jn i) = (-N.weight jn j, -N.bias jn j) := by
              constructor
              · intro h
                apply Prod.ext
                · funext l
                  have h' := congrFun (congrArg Prod.fst h) l
                  change t n * N.weight jn i l = -(t n * N.weight jn j l) at h'
                  change N.weight jn i l = -N.weight jn j l
                  apply mul_left_cancel₀ (tp n).ne'
                  simpa only [mul_neg] using h'
                · have h' := congrArg Prod.snd h
                  change s (n + 1) * N.bias jn i = -(s (n + 1) * N.bias jn j) at h'
                  apply mul_left_cancel₀ (sp (n + 1)).ne'
                  simpa only [mul_neg] using h'
              · intro h
                apply Prod.ext
                · funext l
                  have h' := congrFun (congrArg Prod.fst h) l
                  change N.weight jn i l = -N.weight jn j l at h'
                  change t n * N.weight jn i l = -(t n * N.weight jn j l)
                  rw [h', mul_neg]
                · have h' := congrArg Prod.snd h
                  change N.bias jn i = -N.bias jn j at h'
                  change s (n + 1) * N.bias jn i = -(s (n + 1) * N.bias jn j)
                  rw [h', mul_neg]
            constructor
            · intro h i j hi hj hij hnopp
              exact h i j hi hj hij ((hop i j).mpr hnopp)
            · intro h i j hi hj hij hpop
              exact h i j hi hj hij ((hop i j).mp hpop)
          · simp [VectorReLUNet.admissible, hn]
      have hsub (k : Fin (L + 1)) (I : Finset (Fin (N.p (k.val + 1))))
          (J : Finset (Fin (N.p k.val))) :
          P.submatrixNorm k I J = t k.val * N.submatrixNorm k I J := by
        by_cases h : I = ∅ ∨ J = ∅
        · simp [VectorReLUNet.submatrixNorm, h]
        let M := (N.weight k).submatrix (fun i : {i // i ∈ I} => i.val)
          (fun j : {j // j ∈ J} => j.val)
        change (if I = ∅ ∨ J = ∅ then 0 else
          ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (t k.val • M))‖) =
            t k.val * (if I = ∅ ∨ J = ∅ then 0 else
              ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖)
        simp only [if_neg h, map_smul]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (tp k.val)]
      intro k
      have hl : P.layerSSNP k = t k.val * N.layerSSNP k := by
        apply le_antisymm
        · apply layer_upper
          intro I J hI hJ
          rw [hsub]
          exact mul_le_mul_of_nonneg_left (layer_lower N k I J ((had _ I).mp hI)
            ((had _ J).mp hJ)) (tp _).le
        · have hle : N.layerSSNP k ≤ P.layerSSNP k / t k.val := by
            apply layer_upper
            intro I J hI hJ
            have hh := layer_lower P k I J ((had _ I).mpr hI) ((had _ J).mpr hJ)
            rw [hsub] at hh
            apply (le_div_iff₀ (tp _)).mpr
            simpa only [mul_comm] using hh
          have hh := (le_div_iff₀ (tp _)).mp hle
          simpa only [mul_comm] using hh
      rw [hl]
      have hak : a k.val = N.layerSSNP k := by
        change (if hn : k.val < L + 1 then N.layerSSNP ⟨k.val, hn⟩ else 1) = _
        rw [dif_pos k.isLt]
      rw [← hak]
      have hs (n : ℕ) (h0 : 0 < n) (h1 : n ≤ L) : s n = c / A n := by
        change (if n = 0 ∨ L < n then 1 else c / A n) = _
        rw [if_neg (by omega)]
      by_cases hk0 : k.val = 0
      · rw [if_pos hk0, hk0]
        change (s 1 / s 0) * a 0 = c
        have hA1 : A 1 = a 0 := by rw [As 0]; simp [A]
        rw [s0, div_one, hs 1 (by omega) (by omega), hA1]
        field_simp [(ap 0).ne']
      · rw [if_neg hk0]
        by_cases hkL : k.val = L
        · rw [if_pos hkL, hkL]
          change (s (L + 1) / s L) * a L = N.ssnp / c
          rw [sL, hs L hL le_rfl, ← AL, As]
          field_simp [hc.ne', (Ap L).ne']
        · rw [if_neg hkL]
          change (s (k.val + 1) / s k.val) * a k.val = 1
          rw [hs (k.val + 1) (by omega) (by have := k.isLt; omega),
            hs k.val (by omega) (by have := k.isLt; omega), As]
          field_simp [hc.ne', (Ap k.val).ne', (ap k.val).ne']
  /- @proof-region region.target-node.session.53e8a1ef86e9cec3 end -/

end

end Statlib.Imported
