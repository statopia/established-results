import IntermediateIdentity
open BigOperators
namespace LipschitzNN
set_option maxHeartbeats 16000000

lemma detailTailEquiv_apply_active_probe {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J))
    (f : intermediateDetailTailType α σ) (p : Fin (intermediateP σ)) :
    (intermediateDetailTailEquiv α σ f) (intermediateActiveEquiv α σ p).1 =
      Fin.cast (by rw [detailLev_succ]) (f p) := by
  classical
  let i := (intermediateActiveEquiv α σ p).1
  have hsome := intermediateActiveEquiv_isSome α σ p
  have hσ : σ i ≠ none := by
    intro hnone
    simp [i, hnone] at hsome
  unfold intermediateDetailTailEquiv
  change intermediateDetailOfTail α σ f i = _
  rw [intermediateDetailOfTail_active α σ f i hσ p rfl]

lemma probe_current2 {d J : ℕ} (α : MultiIndex d)
    (f : E d → ℝ) (s : ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (hq : 1 ≤ alphaQ α) (x : E d) (hx : x ∈ cube d) :
    intermediateScannerCoeff α f s η σ ε hq
      (intermediateOuterCellOf α σ hq x hx)
      (intermediateInnerCellOf α σ hq x hx) =
    intermediateCoeff α f J s η σ ε
      (activeCellVec α (Nat.two_pow_pos J) hx)
      (detailCellOfX σ (alphaInactiveVec_mem_cube α hx)) := by
  classical
  let a := intermediateOuterCellOf α σ hq x hx
  let a0 := intermediateInnerCellOf α σ hq x hx
  let k : Fin (alphaQ α) → Fin (2 ^ J) := fun i =>
    Fin.cons (α := fun _ => Fin (2 ^ J)) (Fin.cast (by rw [intermediateCrossLev_zero α σ hq]) a0)
      (fun j => Fin.cast (by rw [intermediateCrossLev_succ_activeTail α σ hq j])
        (a (intermediateActiveTailIndex α σ hq j)))
      (Fin.cast (by omega : alphaQ α = alphaQ α - 1 + 1) i)
  let bTail : intermediateDetailTailType α σ := fun p =>
    Fin.cast (by rw [intermediateCrossLev_succ_detailTail α σ hq p])
      (a (intermediateDetailTailIndex α σ hq p))
  let b : DetailCell σ := intermediateDetailTailEquiv α σ bTail
  change intermediateCoeff α f J s η σ ε k b =
    intermediateCoeff α f J s η σ ε
      (activeCellVec α (Nat.two_pow_pos J) hx)
      (detailCellOfX σ (alphaInactiveVec_mem_cube α hx))
  have hk : k = activeCellVec α (Nat.two_pow_pos J) hx := by
    funext i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hq⟩ := by apply Fin.ext; exact hi0
      have hcast0 : Fin.cast (by omega : alphaQ α = alphaQ α - 1 + 1) i = ⟨0, by omega⟩ := by
        apply Fin.ext
        simpa using hi0
      dsimp [k]
      rw [hcast0]
      change Fin.cons (α := fun _ => Fin (2 ^ J))
        (Fin.cast (by rw [intermediateCrossLev_zero α σ hq]) a0)
        (fun j => Fin.cast (by rw [intermediateCrossLev_succ_activeTail α σ hq j])
          (a (intermediateActiveTailIndex α σ hq j)))
        (0 : Fin (alphaQ α - 1 + 1)) = activeCellVec α (Nat.two_pow_pos J) hx i
      rw [Fin.cons_zero]
      dsimp [a0]
      rw [intermediateInnerCellOf_cast α σ hq x hx]
      rw [hi_eq]
    · let j : Fin (alphaQ α - 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hi_eq : i = ⟨j.val + 1, by have := i.isLt; omega⟩ := by
        apply Fin.ext
        dsimp [j]
        omega
      have hcastsucc : Fin.cast (by omega : alphaQ α = alphaQ α - 1 + 1) i = j.succ := by
        apply Fin.ext
        change i.val = j.val + 1
        dsimp [j]
        omega
      dsimp [k]
      rw [hcastsucc, Fin.cons_succ]
      dsimp [a]
      rw [intermediateOuterCellOf_activeTail_cast α σ hq x hx j]
      rw [← hi_eq]
  have hb : b = detailCellOfX σ (alphaInactiveVec_mem_cube α hx) := by
    funext i
    by_cases hσ : σ i = none
    · apply Fin.ext
      have hpow : 2 ^ detailLev σ i.succ = 1 := by
        rw [detailLev_succ, sigmaLevel_eq_zero_of_none hσ]
        norm_num
      have hb : (b i).val < 1 := Nat.lt_of_lt_of_eq (b i).isLt hpow
      have hd : (detailCellOfX σ (alphaInactiveVec_mem_cube α hx) i).val < 1 :=
        Nat.lt_of_lt_of_eq (detailCellOfX σ (alphaInactiveVec_mem_cube α hx) i).isLt hpow
      omega
    · have hsome : (σ i).isSome = true := isSome_of_ne_none hσ
      have hi : i ∈ activeList σ := by simp [activeList, hsome, List.mem_filter]
      let p : Fin (intermediateP σ) :=
        (intermediateActiveEquiv α σ).symm ⟨i, by simpa [activeFinset] using List.mem_toFinset.mpr hi⟩
      have hp : (intermediateActiveEquiv α σ p).1 = i := by simp [p]
      dsimp [b]
      rw [← hp]
      unfold bTail
      rw [detailTailEquiv_apply_active_probe]
      rw [intermediateOuterCellOf_detailTail_sigma α σ hq x hx p]
      -- compare cast chain with detailCellOfX at i'
      let i' := (intermediateActiveEquiv α σ p).1
      change Fin.cast (by rw [detailLev_succ])
          (Fin.cast (by rw [activeK_eq_two_pow_sigmaLevel σ i'])
            (activeCell σ (alphaInactiveVec α x) i' (alphaInactiveVec_mem_cube α hx))) =
        detailCellOfX σ (alphaInactiveVec_mem_cube α hx) i'
      unfold detailCellOfX
      apply Fin.ext
      rfl
  rw [hk, hb]
end LipschitzNN
