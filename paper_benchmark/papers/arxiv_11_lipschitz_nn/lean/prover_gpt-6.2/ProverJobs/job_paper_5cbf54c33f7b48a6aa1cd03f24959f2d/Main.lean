import ProverJobs.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.ExternalNodes.Node_1cf08875f2124c259c04
import ProverJobs.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.Vocabulary
import ProverJobs.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.ProvedNodes
import ProverJobs.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.Base

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

theorem paper_5cbf54c33f7b48a6aa1cd03f24959f2d (k : ℕ) (hk : 2 ≤ k) :
    let m : ℕ := Nat.ceil (Real.logb 2 (k : ℝ))
    (∀ D : ℕ, 1 ≤ D →
      let Dk : ℕ := D + Nat.ceil (Real.logb 2 (90 * ((2.1 : ℝ) ^ m - 1)) / 2)
      ∃ phi : (Fin k → ℝ) → ℝ,
        phi ∈ SSNN k (m * Dk) (10 * k) ((6 * Real.sqrt (2 * Real.exp 1)) ^ m) ∧
        ∀ x : UnitCube k,
          let y : Fin k → ℝ := fun j => (x j : ℝ)
          let p : ℝ := ∏ j : Fin k, y j
          |phi y - p| ≤ 9 * ((2.1 : ℝ) ^ m - 1) * (2 : ℝ) ^ (-(2 * (Dk : ℤ))) ∧
          phi y ∈ Set.Icc (0 : ℝ) 1 ∧ (p = 0 → phi y = 0)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ∃ psi : (Fin k → ℝ) → ℝ,
        psi ∈ SSNN k (m * B) (10 * k) ((3 * Real.sqrt (2 * Real.exp 1)) ^ m) ∧
        ∀ x : UnitCube k,
          let y : Fin k → ℝ := fun j => (x j : ℝ)
          let p : ℝ := ∏ j : Fin k, y j
          |psi y - p| ≤ 6 * ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ (-(2 * (B : ℤ))) ∧
          psi y ∈ Set.Icc (0 : ℝ) 1 ∧ (p = 0 → psi y = 0))
:= by
  /- @proof-region region.root.5151a63e1bc5 begin -/
  intro m
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlog : 1 ≤ Real.logb 2 (k : ℝ) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) hkpos).2
    norm_num
    exact_mod_cast hk
  have hmceil : Real.logb 2 (k : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm : 1 ≤ m := by exact_mod_cast (hlog.trans hmceil)
  have hkle : k ≤ 2 ^ m := by
    have h := (Real.logb_le_iff_le_rpow (by norm_num) hkpos).1 hmceil
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  have hmlo : (↑(m - 1) : ℝ) < Real.logb 2 (k : ℝ) := by
    by_contra! h
    have hm' : m ≤ m - 1 := Nat.ceil_le.mpr h
    omega
  have hklt : 2 ^ (m - 1) < k := by
    have h := (Real.lt_logb_iff_rpow_lt (by norm_num) hkpos).1 hmlo
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  let G : ℝ := 3 * Real.sqrt (2 * Real.exp 1)
  have hG : 0 < G := by dsimp [G]; positivity
  have arb : ∀ B : ℕ, 1 ≤ B →
      ∃ psi ∈ SSNN k (m * B) (10 * k) (G ^ m),
        ∀ x : UnitCube k,
          let y : Fin k → ℝ := fun j => x j
          let p := ∏ j, y j
          |psi y - p| ≤ 6 * ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ (-(2 * (B : ℤ))) ∧
            psi y ∈ Set.Icc (0 : ℝ) 1 ∧ (p = 0 → psi y = 0) := by
    intro B hB
    obtain ⟨g, hg, happrox, hrange, haxes⟩ :=
      PaperProofTasks.job_paper_80d10284ed5441ab944c8ea56e6519a0.Statlib.Imported.paper_80d10284ed5441ab944c8ea56e6519a0 B hB
    obtain ⟨_, _, E, hEwidth, hEssnp, rfl⟩ := hg
    let N : ReLUNet 2 B := ⟨E.p, E.inputWidth, E.outputWidth, E.positiveWidth, E.weight, E.bias⟩
    have hNwidth : ∀ j : Fin (B + 2), N.p j.val ≤ 9 := hEwidth
    have hNssnp : N.ssnp ≤ G := by
      have hadm (r : ℕ) (I : Finset (Fin (N.p r))) :
          N.admissible r I = E.admissible r I := by cases r <;> rfl
      unfold ReLUNet.ssnp
      have heq (j : Fin (B + 1)) : N.layerSSNP j = E.layerSSNP j := by
        unfold ReLUNet.layerSSNP
        change sSup {a : ℝ | ∃ I J, N.admissible (j.val + 1) I ∧
          N.admissible j.val J ∧ a = N.submatrixNorm j I J} = _
        simp only [hadm]
        rfl
      simp only [heq]
      exact hEssnp
    have hNeval : N.eval = E.eval := by
      funext x
      have hh (r : ℕ) (hr : r ≤ B) : N.hiddenEval x r hr = E.hiddenEval x r hr := by
        induction r with
        | zero => rfl
        | succ r ih =>
          simp only [ReLUNet.hiddenEval, PaperProofTasks.job_paper_80d10284ed5441ab944c8ea56e6519a0.Statlib.Imported.HolderApprox.ReLUNet.hiddenEval, ih]
          rfl
      unfold ReLUNet.eval
      rw [hh]
      rfl
    let v (u v : ℝ) : Fin 2 → ℝ := ![u, v]
    let f (u w : ℝ) := N.eval (v u w)
    let δ : ℝ := 6 * (2 : ℝ) ^ (-(2 * (B : ℤ)))
    have hv (x : Fin 2 → ℝ) : v (x 0) (x 1) = x := by
      funext i
      fin_cases i <;> rfl
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hbdd : BddAbove (Set.range (fun x : UnitCube 2 =>
        |E.eval (fun j => (x j : ℝ)) - (x 0 : ℝ) * (x 1 : ℝ)|)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, rfl⟩
      have h0 := (x 0).property
      have h1 := (x 1).property
      have h := hrange x
      have hp0 : 0 ≤ (x 0 : ℝ) * (x 1 : ℝ) := mul_nonneg h0.1 h1.1
      have hp1 : (x 0 : ℝ) * (x 1 : ℝ) ≤ 1 := by
        simpa using mul_le_mul h0.2 h1.2 h1.1 (by norm_num : (0 : ℝ) ≤ 1)
      exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    have hvconditions (u w : ℝ) (hu : u ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1) :
        f u w ∈ Set.Icc 0 1 ∧ |f u w - u * w| ≤ δ := by
      let x : UnitCube 2 := fun i => ⟨v u w i, by fin_cases i <;> assumption⟩
      have hpt := le_csSup hbdd ⟨x, rfl⟩
      have herr := hpt.trans happrox
      change |E.eval (v u w) - u * w| ≤ δ at herr
      refine ⟨?_, ?_⟩ <;> unfold f <;> rw [hNeval]
      · exact hrange x
      · exact herr
    have hfaxes (u : ℝ) (hu : u ∈ Set.Icc 0 1) : f 0 u = 0 ∧ f u 0 = 0 := by
      unfold f
      rw [hNeval]
      exact haxes u hu
    let stage : (n : ℕ) → (Fin (2 * n) → ℝ) → Fin n → ℝ := fun n x j =>
      f (x ⟨2 * j.val, by have hj := j.isLt; omega⟩)
        (x ⟨2 * j.val + 1, by have hj := j.isLt; omega⟩)
    have hdim (r : ℕ) : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ, Nat.mul_comm]
    let tree : (t : ℕ) → (Fin (2 ^ t) → ℝ) → ℝ :=
      Nat.rec (motive := fun r => (Fin (2 ^ r) → ℝ) → ℝ)
        (fun x => x 0) (fun r prev x => prev (stage (2 ^ r) (fun j => x (Fin.cast (hdim r) j))))
    have htree := balanced_tree_cube_error_9f55c79e f δ hδ
      (fun u w hu hw => (hvconditions u w hu hw).1)
      (fun u w hu hw => (hvconditions u w hu hw).2) hfaxes
    have hnorm0 {d q L : ℕ} (A : VectorReLUNet d q L) : 0 ≤ A.ssnp := by
      apply Finset.prod_nonneg
      intro j _
      apply Real.sSup_nonneg
      rintro _ ⟨I, J, _, _, rfl⟩
      unfold VectorReLUNet.submatrixNorm
      split <;> positivity
    have hstage (r : ℕ) : ∃ A : VectorReLUNet (2 ^ (r + 1)) (2 ^ r) B,
        (∀ j : Fin (B + 2), A.p j.val ≤ 9 * 2 ^ r) ∧ A.ssnp ≤ G ∧
        ∀ x, A.eval x = stage (2 ^ r) (fun j => x (Fin.cast (hdim r) j)) := by
      obtain ⟨A, hw, hs, he⟩ := parallel_binary_copies_18c99289 B (2 ^ r) 9 hB
        (show 0 < (2 : ℕ) ^ r by positivity) N hNwidth
      have he' (x : Fin (2 * 2 ^ r) → ℝ) : A.eval x = stage (2 ^ r) x := by
        rw [he]
        funext j
        unfold stage f
        congr 1
        funext i
        fin_cases i <;> rfl
      have transport {d d' q : ℕ} (h : d = d') (M : VectorReLUNet d q B)
          (F : (Fin d → ℝ) → Fin q → ℝ) (hF : ∀ x, M.eval x = F x)
          (hw : ∀ j : Fin (B + 2), M.p j.val ≤ 9 * 2 ^ r) (hs : M.ssnp ≤ G) :
          ∃ M' : VectorReLUNet d' q B,
            (∀ j : Fin (B + 2), M'.p j.val ≤ 9 * 2 ^ r) ∧ M'.ssnp ≤ G ∧
            ∀ x, M'.eval x = F (fun j => x (Fin.cast h j)) := by
        subst d'; exact ⟨M, hw, hs, hF⟩
      exact transport (hdim r) A (stage (2 ^ r)) he'
        (fun j => by simpa only [Nat.mul_comm 9] using hw j) (hs.trans hNssnp)
    have hnet (r : ℕ) : ∃ M : VectorReLUNet (2 ^ (r + 1)) 1 ((r + 1) * B),
        (∀ j : Fin ((r + 1) * B + 2), M.p j.val ≤ 9 * 2 ^ r) ∧
        M.ssnp ≤ G ^ (r + 1) ∧ ∀ x, M.eval x 0 = tree (r + 1) x := by
      induction r with
      | zero =>
        obtain ⟨A, hw, hs, he⟩ := hstage 0
        change ∃ M : VectorReLUNet 2 1 (1 * B),
          (∀ j : Fin (1 * B + 2), M.p j.val ≤ 9) ∧
          M.ssnp ≤ G ^ (1 : ℕ) ∧ ∀ x, M.eval x 0 = tree 1 x
        rw [one_mul, pow_one]
        exact ⟨A, hw, hs, fun x => congrFun (he x) 0⟩
      | succ r ih =>
        obtain ⟨A, hAw, hAs, hAe⟩ := hstage (r + 1)
        obtain ⟨M, hMw, hMs, hMe⟩ := ih
        have hW : 9 * (2 : ℕ) ^ r ≤ 9 * 2 ^ (r + 1) := by
          rw [pow_succ]; omega
        have hMw' (j : Fin ((r + 1) * B + 2)) : M.p j.val ≤ 9 * 2 ^ (r + 1) :=
          (hMw j).trans hW
        obtain ⟨C, hCe, hCw, hCs⟩ := serial_affine_merge_99dad987 _ _ _ _ _ _ _ A M hAw hMw'
        have hL : (r + 1 + 1) * B = B + (r + 1) * B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [hL]
        refine ⟨C, fun j => by simpa using hCw j, ?_, ?_⟩
        · calc
            C.ssnp ≤ M.ssnp * A.ssnp := hCs
            _ ≤ G ^ (r + 1) * G := mul_le_mul hMs hAs (hnorm0 A) (by positivity)
            _ = G ^ (r + 1 + 1) := (pow_succ _ _).symm
        · intro x
          rw [hCe]
          change M.eval (A.eval x) 0 = _
          rw [hMe, hAe]
    have hm' : m - 1 + 1 = m := by omega
    have hnetm : ∃ M : VectorReLUNet (2 ^ m) 1 (m * B),
        (∀ j : Fin (m * B + 2), M.p j.val ≤ 9 * 2 ^ (m - 1)) ∧
        M.ssnp ≤ G ^ m ∧ ∀ x, M.eval x 0 = tree m x := by
      have reindex (s t : ℕ) (h : s = t) (w : ℕ)
          (H : ∃ M : VectorReLUNet (2 ^ s) 1 (s * B),
            (∀ j : Fin (s * B + 2), M.p j.val ≤ w) ∧
            M.ssnp ≤ G ^ s ∧ ∀ x, M.eval x 0 = tree s x) :
          ∃ M : VectorReLUNet (2 ^ t) 1 (t * B),
            (∀ j : Fin (t * B + 2), M.p j.val ≤ w) ∧
            M.ssnp ≤ G ^ t ∧ ∀ x, M.eval x 0 = tree t x := by
        subst t; exact H
      exact reindex _ _ hm' _ (hnet (m - 1))
    obtain ⟨M, hMw, hMs, hMe⟩ := hnetm
    let n := (2 : ℕ) ^ m
    let W := 9 * (2 : ℕ) ^ (m - 1)
    have hnW : n ≤ W := by
      change 2 ^ m ≤ 9 * 2 ^ (m - 1)
      calc
        (2 : ℕ) ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, hm']
        _ ≤ _ := by omega
    have hWk : W ≤ 10 * k := by dsimp [W]; omega
    let p (i : ℕ) := if i = 0 then k else n
    let w : Matrix (Fin n) (Fin k) ℝ := fun i j => if i.val = j.val then 1 else 0
    let b : Fin n → ℝ := fun i => if i.val < k then 0 else 1
    let A : VectorReLUNet k n 0 := {
      p := p
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := fun i => by dsimp [p]; split <;> omega
      weight := fun j => by
        have hj : j = 0 := by fin_cases j <;> rfl
        subst j
        exact w
      bias := fun j => by
        have hj : j = 0 := by fin_cases j <;> rfl
        subst j
        exact b }
    have hAw (j : Fin (0 + 2)) : A.p j.val ≤ W := by
      change p j.val ≤ W
      dsimp [p]; split <;> omega
    let P (x : Fin k → ℝ) (i : Fin n) := if hi : i.val < k then x ⟨i.val, hi⟩ else 1
    have hwact (x : Fin k → ℝ) (i : Fin n) :
        (∑ j : Fin k, w i j * x j) = if hi : i.val < k then x ⟨i.val, hi⟩ else 0 := by
      split
      · rename_i hi
        rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin k)]
        · simp [w]
        · intro j _ hj
          have hv : i.val ≠ j.val := by
            intro h; apply hj; exact Fin.ext h.symm
          simp [w, hv]
        · simp
      · rename_i hi
        have hne (j : Fin k) : i.val ≠ j.val := by have hj := j.isLt; omega
        simp [w, hne]
    have hAe (x : Fin k → ℝ) : A.eval x = P x := by
      funext i
      change (∑ j : Fin k, w i j * x j) + b i = P x i
      rw [hwact]
      by_cases hi : i.val < k <;> simp [hi, b, P]
    have himage : Finset.univ.image (Fin.castLE hkle) =
        (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k) := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        exact j.isLt
      · intro hi
        exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    have hinj : Function.Injective (Fin.castLE hkle) := by
      intro i j h
      exact Fin.ext (congrArg (fun a : Fin n => a.val) h)
    have hAs : A.ssnp ≤ 1 := by
      change (∏ j : Fin 1, A.layerSSNP j) ≤ 1
      rw [Finset.univ_unique, Finset.prod_singleton]
      change A.layerSSNP 0 ≤ 1
      unfold VectorReLUNet.layerSSNP
      apply csSup_le
      · exact ⟨_, Finset.univ, Finset.univ, rfl, rfl, rfl⟩
      rintro _ ⟨I, J, hI, hJ, rfl⟩
      change I = Finset.univ at hI
      change J = Finset.univ at hJ
      subst I J
      unfold VectorReLUNet.submatrixNorm
      split
      · norm_num
      change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (w.submatrix (fun i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n))} => i.val)
          (fun j : {j : Fin k // j ∈ (Finset.univ : Finset (Fin k))} => j.val)))‖ ≤ 1
      let In := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n))}
      let Ik := {i : Fin k // i ∈ (Finset.univ : Finset (Fin k))}
      let w' : Matrix In Ik ℝ := w.submatrix Subtype.val Subtype.val
      change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin w')‖ ≤ 1
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro x
      rw [one_mul]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      change ‖Matrix.toEuclideanLin w' x‖ ^ 2 ≤ ‖x‖ ^ 2
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Matrix.toEuclideanLin_apply]
      let z (j : Fin k) := x.ofLp (⟨j, Finset.mem_univ j⟩ : Ik)
      have hcoord (i : In) : w'.mulVec x.ofLp i =
          if hi : i.val.val < k then z ⟨i.val.val, hi⟩ else 0 := by
        change (∑ j : Ik, w i.val j.val * x.ofLp j) = _
        calc
          (∑ j : Ik, w i.val j.val * x.ofLp j) = ∑ j : Fin k, w i.val j * z j := by
            exact (Finset.sum_subtype Finset.univ (fun _ => Iff.rfl) (fun j => w i.val j * z j)).symm
          _ = _ := hwact z i.val
      let s (i : Fin n) : ℝ := if hi : i.val < k then ‖z ⟨i.val, hi⟩‖ ^ 2 else 0
      change (∑ i : In, ‖w'.mulVec x.ofLp i‖ ^ 2) ≤ ∑ j : Ik, ‖x.ofLp j‖ ^ 2
      apply le_of_eq
      calc
        (∑ i : In, ‖w'.mulVec x.ofLp i‖ ^ 2) = ∑ i : In, s i.val := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hcoord]
          by_cases hi : i.val.val < k <;> simp [s, hi]
        _ = ∑ i : Fin n, s i :=
          (Finset.sum_subtype Finset.univ (fun _ => Iff.rfl) s).symm
        _ = ∑ i ∈ Finset.univ.image (Fin.castLE hkle), s i := by
          rw [himage, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i.val < k <;> simp [s, hi]
        _ = ∑ j : Fin k, ‖z j‖ ^ 2 := by
          rw [Finset.sum_image hinj.injOn]
          apply Finset.sum_congr rfl
          intro j _
          exact dif_pos j.isLt
        _ = ∑ j : Ik, ‖x.ofLp j‖ ^ 2 :=
          Finset.sum_subtype Finset.univ (fun _ => Iff.rfl) (fun j => ‖z j‖ ^ 2)
    obtain ⟨C, hCe, hCw, hCs⟩ := serial_affine_merge_99dad987 k n 1 0 (m * B) W W A M hAw hMw
    have hCsw : C.ssnp ≤ G ^ m := by
      calc
        C.ssnp ≤ M.ssnp * A.ssnp := hCs
        _ ≤ G ^ m * 1 := mul_le_mul hMs hAs (hnorm0 A) (by positivity)
        _ = G ^ m := mul_one _
    have hdepth : 0 + m * B = m * B := zero_add _
    let H : VectorReLUNet k 1 (m * B) := hdepth ▸ C
    have hH : (∀ j : Fin (m * B + 2), H.p j.val ≤ W) ∧ H.ssnp ≤ G ^ m ∧
        ∀ x, H.eval x 0 = tree m (P x) := by
      have transport {s t : ℕ} (h : s = t) (K : VectorReLUNet k 1 s)
          (hw : ∀ j : Fin (s + 2), K.p j.val ≤ W) (hs : K.ssnp ≤ G ^ m)
          (he : ∀ x, K.eval x 0 = tree m (P x)) :
          let K' : VectorReLUNet k 1 t := h ▸ K
          (∀ j : Fin (t + 2), K'.p j.val ≤ W) ∧ K'.ssnp ≤ G ^ m ∧
            ∀ x, K'.eval x 0 = tree m (P x) := by subst t; exact ⟨hw, hs, he⟩
      apply transport hdepth C (fun j => by simpa using hCw j) hCsw
      intro x
      rw [hCe]
      change M.eval (A.eval x) 0 = _
      rw [hAe, hMe]
    let S : ReLUNet k (m * B) := ⟨H.p, H.inputWidth, H.outputWidth, H.positiveWidth, H.weight, H.bias⟩
    have hSs : S.ssnp ≤ G ^ m := by
      have hadm (r : ℕ) (I : Finset (Fin (S.p r))) :
          S.admissible r I = H.admissible r I := by cases r <;> rfl
      unfold ReLUNet.ssnp
      have heq (j : Fin (m * B + 1)) : S.layerSSNP j = H.layerSSNP j := by
        unfold ReLUNet.layerSSNP
        change sSup {a : ℝ | ∃ I J, S.admissible (j.val + 1) I ∧
          S.admissible j.val J ∧ a = S.submatrixNorm j I J} = _
        simp only [hadm]
        rfl
      simp only [heq]
      exact hH.2.1
    have hSe (x : Fin k → ℝ) : S.eval x = H.eval x 0 := by
      have hh (r : ℕ) (hr : r ≤ m * B) : S.hiddenEval x r hr = H.hiddenEval x r hr := by
        induction r with
        | zero => rfl
        | succ r ih =>
          simp only [ReLUNet.hiddenEval, VectorReLUNet.hiddenEval, ih]
          rfl
      unfold ReLUNet.eval
      rw [hh]
      rfl
    refine ⟨S.eval, ⟨by positivity, by positivity, S, fun j => (hH.1 j).trans hWk, hSs, rfl⟩, ?_⟩
    intro x
    let y : Fin k → ℝ := fun j => x j
    let a : UnitCube n := fun i => ⟨P y i, by
      by_cases hi : i.val < k
      · simpa only [P, dif_pos hi] using (x ⟨i.val, hi⟩).property
      · simp [P, hi]⟩
    have hprod : (∏ i : Fin n, P y i) = ∏ j : Fin k, y j := by
      calc
        (∏ i : Fin n, P y i) = ∏ i ∈ Finset.univ.image (Fin.castLE hkle), P y i := by
          rw [himage, Finset.prod_filter]
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i.val < k <;> simp [P, hi]
        _ = ∏ j : Fin k, y j := by
          rw [Finset.prod_image hinj.injOn]
          apply Finset.prod_congr rfl
          intro j _
          exact dif_pos j.isLt
    have hta := htree m a
    change |tree m (P y) - (∏ i : Fin n, P y i)| ≤ δ * ((2 : ℝ) ^ m - 1) ∧
      tree m (P y) ∈ Set.Icc (0 : ℝ) 1 ∧ ((∏ i : Fin n, P y i) = 0 → tree m (P y) = 0) at hta
    rw [hprod] at hta
    change |S.eval y - (∏ j : Fin k, y j)| ≤ _ ∧ S.eval y ∈ Set.Icc (0 : ℝ) 1 ∧
      ((∏ j : Fin k, y j) = 0 → S.eval y = 0)
    rw [hSe, hH.2.2]
    refine ⟨hta.1.trans_eq ?_, hta.2⟩
    dsimp [δ]
    ring
  refine ⟨?_, arb⟩
  intro D hD
  intro Dk
  have hDk : 1 ≤ Dk := by dsimp [Dk]; omega
  obtain ⟨phi, hphi, hcube⟩ := arb Dk hDk
  have hG' : G ≤ 6 * Real.sqrt (2 * Real.exp 1) := by
    dsimp [G]
    have hs := Real.sqrt_nonneg (2 * Real.exp 1)
    linarith
  have hnorm : G ^ m ≤ (6 * Real.sqrt (2 * Real.exp 1)) ^ m := by gcongr
  obtain ⟨hdepth, hpos, N, hwidth, hss, rfl⟩ := hphi
  refine ⟨N.eval, ⟨hdepth, hpos.trans_le hnorm, N, hwidth, hss.trans hnorm, rfl⟩, ?_⟩
  intro x
  obtain ⟨herr, hrange, hzero⟩ := hcube x
  have hp2 : (1 : ℝ) ≤ 2 ^ m := by
    calc
      (1 : ℝ) = 1 ^ m := by simp
      _ ≤ 2 ^ m := by gcongr <;> norm_num
  have hp21 : (2 : ℝ) ^ m ≤ (2.1 : ℝ) ^ m := by gcongr <;> norm_num
  have hcoef : 6 * ((2 : ℝ) ^ m - 1) ≤ 9 * ((2.1 : ℝ) ^ m - 1) := by linarith
  exact ⟨herr.trans (mul_le_mul_of_nonneg_right hcoef (by positivity)), hrange, hzero⟩
  /- @proof-region region.root.5151a63e1bc5 end -/

end Statlib.Imported
