import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_1336947591_2991e5bc : ∀ (P a c : ℕ) (W : Matrix (Fin a) (Fin c) ℝ)
    (I : Finset (Fin (P * a))) (J : Finset (Fin (P * c))) (M : ℝ)
    (hM : 0 ≤ M)
    (hblock : ∀ p : Fin P,
      opNormSpectral (W.submatrix
        (fun i : ↥(Finset.univ.filter (fun i : Fin a =>
          finProdFinEquiv (m := P) (n := a) (p, i) ∈ I)) => (i : Fin a))
        (fun j : ↥(Finset.univ.filter (fun j : Fin c =>
          finProdFinEquiv (m := P) (n := c) (p, j) ∈ J)) => (j : Fin c))) ≤ M),
    let What : Matrix (Fin (P * a)) (Fin (P * c)) ℝ :=
      fun u u' =>
        if ((finProdFinEquiv (m := P) (n := a)).symm u).1 =
            ((finProdFinEquiv (m := P) (n := c)).symm u').1
        then W (((finProdFinEquiv (m := P) (n := a)).symm u).2)
               (((finProdFinEquiv (m := P) (n := c)).symm u').2)
        else 0
    opNormSpectral (What.submatrix (fun i : ↥I => (i : Fin (P * a)))
      (fun j : ↥J => (j : Fin (P * c)))) ≤ M := by
  /- @proof-region region.target-node.session.4d37fa4d20f1d26f begin -/
  classical
  intro P a c W I J M hM hblocks
  set e1 : Fin P × Fin a ≃ Fin (P * a) := finProdFinEquiv (m := P) (n := a) with he1
  set e2 : Fin P × Fin c ≃ Fin (P * c) := finProdFinEquiv (m := P) (n := c) with he2
  set What : Matrix (Fin (P * a)) (Fin (P * c)) ℝ :=
    (fun u u' => if (e1.symm u).1 = (e2.symm u').1 then W (e1.symm u).2 (e2.symm u').2 else 0) with hWhat
  let blkA : Fin (P * a) → Fin P := fun u => (e1.symm u).1
  let idxA : Fin (P * a) → Fin a := fun u => (e1.symm u).2
  let blkB : Fin (P * c) → Fin P := fun u => (e2.symm u).1
  let idxB : Fin (P * c) → Fin c := fun u => (e2.symm u).2
  let Ip : Fin P → Finset (Fin a) := fun p => Finset.univ.filter (fun i => finProdFinEquiv (p, i) ∈ I)
  let Jp : Fin P → Finset (Fin c) := fun p => Finset.univ.filter (fun j => finProdFinEquiv (p, j) ∈ J)
  have hblk_e1 : ∀ (p : Fin P) (i : Fin a), blkA (e1 (p, i)) = p := by
    intro p i
    show (e1.symm (e1 (p, i))).1 = p
    rw [Equiv.symm_apply_apply]
  have hidxA_e1 : ∀ (p : Fin P) (i : Fin a), idxA (e1 (p, i)) = i := by
    intro p i
    show (e1.symm (e1 (p, i))).2 = i
    rw [Equiv.symm_apply_apply]
  have he1_blk : ∀ u : Fin (P * a), e1 (blkA u, idxA u) = u := by
    intro u
    rw [show (blkA u, idxA u) = e1.symm u from Prod.ext rfl rfl]
    exact Equiv.apply_symm_apply e1 u
  have hblkB_e2 : ∀ (p : Fin P) (j : Fin c), blkB (e2 (p, j)) = p := by
    intro p j
    show (e2.symm (e2 (p, j))).1 = p
    rw [Equiv.symm_apply_apply]
  have hidxB_e2 : ∀ (p : Fin P) (j : Fin c), idxB (e2 (p, j)) = j := by
    intro p j
    show (e2.symm (e2 (p, j))).2 = j
    rw [Equiv.symm_apply_apply]
  have he2_blk : ∀ u : Fin (P * c), e2 (blkB u, idxB u) = u := by
    intro u
    rw [show (blkB u, idxB u) = e2.symm u from Prod.ext rfl rfl]
    exact Equiv.apply_symm_apply e2 u
  have hWhat_apply : ∀ (u : Fin (P * a)) (u' : Fin (P * c)),
      What u u' = if blkA u = blkB u' then W (idxA u) (idxB u') else 0 := by
    intro u u'
    rw [hWhat]
  have hIp_mem : ∀ (p : Fin P) (i : Fin a), i ∈ Ip p ↔ e1 (p, i) ∈ I := by
    intro p i
    show i ∈ Finset.univ.filter (fun i : Fin a => finProdFinEquiv (p, i) ∈ I) ↔ e1 (p, i) ∈ I
    rw [Finset.mem_filter, he1]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hJp_mem : ∀ (p : Fin P) (j : Fin c), j ∈ Jp p ↔ e2 (p, j) ∈ J := by
    intro p j
    show j ∈ Finset.univ.filter (fun j : Fin c => finProdFinEquiv (p, j) ∈ J) ↔ e2 (p, j) ∈ J
    rw [Finset.mem_filter, he2]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have keySq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) (x : κ → ℝ),
      ∑ i, (∑ j, B i j * x j) ^ 2 ≤ (opNormSpectral B) ^ 2 * ∑ j, x j ^ 2 := by
    intro ι κ _ _ B x
    have hN : 0 ≤ opNormSpectral B := by
      unfold opNormSpectral
      exact Real.sSup_nonneg (fun c hc => by
        obtain ⟨y, -, rfl⟩ := hc
        exact Real.sqrt_nonneg _)
    have hbdd : BddAbove {c : ℝ | ∃ y : κ → ℝ, (∑ j, y j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i, (∑ j, B i j * y j) ^ 2)} := by
      refine ⟨Real.sqrt (∑ i, ∑ j, B i j ^ 2), ?_⟩
      rintro c ⟨y, hy, rfl⟩
      apply Real.sqrt_le_sqrt
      calc ∑ i, (∑ j, B i j * y j) ^ 2
          ≤ ∑ i, (∑ j, B i j ^ 2) * (∑ j, y j ^ 2) := by
            apply Finset.sum_le_sum
            intro i _
            simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (fun j => B i j) y
        _ = ∑ i, ∑ j, B i j ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hy, mul_one]
    have hunit : ∀ y : κ → ℝ, (∑ j, y j ^ 2) = 1 →
        Real.sqrt (∑ i, (∑ j, B i j * y j) ^ 2) ≤ opNormSpectral B := by
      intro y hy
      exact le_csSup hbdd ⟨y, hy, rfl⟩
    by_cases hx : ∑ j, x j ^ 2 = 0
    · have hx0 : x = fun _ => 0 := by
        funext j
        have hle : x j ^ 2 ≤ ∑ i, x i ^ 2 := by
          apply Finset.single_le_sum (f := fun i => x i ^ 2)
          · intro i _
            exact sq_nonneg (x i)
          · exact Finset.mem_univ j
        rw [hx] at hle
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (x j)))
      rw [hx0]
      simp
    · have hxpos : 0 < ∑ j, x j ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => sq_nonneg (x j))) (Ne.symm hx)
      let t : ℝ := Real.sqrt (∑ j, x j ^ 2)
      have htpos : 0 < t := Real.sqrt_pos.2 hxpos
      have ht2 : t ^ 2 = ∑ j, x j ^ 2 := Real.sq_sqrt (le_of_lt hxpos)
      let y : κ → ℝ := fun j => x j / t
      have hy : ∑ j, y j ^ 2 = 1 := by
        have h1 : ∀ j, y j ^ 2 = x j ^ 2 / t ^ 2 := by
          intro j
          rw [div_pow]
        calc ∑ j, y j ^ 2 = ∑ j, x j ^ 2 / t ^ 2 := Finset.sum_congr rfl (fun j _ => h1 j)
          _ = (∑ j, x j ^ 2) / t ^ 2 := by rw [Finset.sum_div]
          _ = 1 := by rw [ht2, div_self (ne_of_gt hxpos)]
      have hxy : ∀ j, x j = t * y j := by
        intro j
        show x j = t * (x j / t)
        rw [mul_comm]
        exact (div_mul_cancel₀ (x j) (ne_of_gt htpos)).symm
      have hstep : ∀ i, ∑ j, B i j * x j = t * ∑ j, B i j * y j := by
        intro i
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hxy j]
        ring
      calc ∑ i, (∑ j, B i j * x j) ^ 2
          = ∑ i, (t * ∑ j, B i j * y j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hstep i]
        _ = t ^ 2 * ∑ i, (∑ j, B i j * y j) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ ≤ t ^ 2 * (opNormSpectral B) ^ 2 := by
            have hSnn : 0 ≤ ∑ i, (∑ j, B i j * y j) ^ 2 :=
              Finset.sum_nonneg (fun i _ => sq_nonneg _)
            have hsq : (Real.sqrt (∑ i, (∑ j, B i j * y j) ^ 2)) ^ 2
                = ∑ i, (∑ j, B i j * y j) ^ 2 := Real.sq_sqrt hSnn
            have hle : ∑ i, (∑ j, B i j * y j) ^ 2 ≤ (opNormSpectral B) ^ 2 := by
              nlinarith [hunit y hy, hsq, hN,
                Real.sqrt_nonneg (∑ i, (∑ j, B i j * y j) ^ 2)]
            exact mul_le_mul_of_nonneg_left hle (sq_nonneg t)
        _ = (opNormSpectral B) ^ 2 * ∑ j, x j ^ 2 := by
            rw [← ht2]
            ring
  have hsumI : ∀ (F : Fin (P * a) → ℝ),
      ∑ i : ↥I, F (i : Fin (P * a)) = ∑ p : Fin P, ∑ i : ↥(Ip p), F (e1 (p, (i : Fin a))) := by
    intro F
    have h1 : ∑ i : ↥I, F (i : Fin (P * a)) = ∑ u ∈ I, F u := by
      rw [← Finset.sum_attach I F]
      rw [Finset.univ_eq_attach]
    have h2 : ∑ u ∈ I, F u = ∑ p : Fin P, ∑ u ∈ I.filter (fun u => blkA u = p), F u := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := I) (t := (Finset.univ : Finset (Fin P)))
        (g := blkA) (fun u _ => Finset.mem_univ (blkA u)) F]
    have h3 : ∀ p : Fin P, ∑ u ∈ I.filter (fun u => blkA u = p), F u
        = ∑ i : ↥(Ip p), F (e1 (p, (i : Fin a))) := by
      intro p
      have himg : I.filter (fun u => blkA u = p) = (Ip p).image (fun i => e1 (p, i)) := by
        ext u
        rw [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨huI, hublk⟩
          exact ⟨idxA u, by rw [hIp_mem, ← hublk, he1_blk]; exact huI,
            by rw [← hublk, he1_blk]⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨(hIp_mem p i).mp hi, hblk_e1 p i⟩
      have hsum_image : ∑ u ∈ (Ip p).image (fun i => e1 (p, i)), F u = ∑ i ∈ Ip p, F (e1 (p, i)) :=
        Finset.sum_image (fun x _ y _ hxy => by simpa using e1.injective hxy)
      rw [himg, hsum_image, ← Finset.sum_attach (Ip p) (fun i : Fin a => F (e1 (p, i)))]
      rw [Finset.univ_eq_attach]
    rw [h1, h2]
    exact Finset.sum_congr rfl (fun p _ => h3 p)
  have hsumJ : ∀ (G : Fin (P * c) → ℝ),
      ∑ j : ↥J, G (j : Fin (P * c)) = ∑ p : Fin P, ∑ j : ↥(Jp p), G (e2 (p, (j : Fin c))) := by
    intro G
    have h1 : ∑ j : ↥J, G (j : Fin (P * c)) = ∑ u ∈ J, G u := by
      rw [← Finset.sum_attach J G]
      rw [Finset.univ_eq_attach]
    have h2 : ∑ u ∈ J, G u = ∑ p : Fin P, ∑ u ∈ J.filter (fun u => blkB u = p), G u := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := J) (t := (Finset.univ : Finset (Fin P)))
        (g := blkB) (fun u _ => Finset.mem_univ (blkB u)) G]
    have h3 : ∀ p : Fin P, ∑ u ∈ J.filter (fun u => blkB u = p), G u
        = ∑ j : ↥(Jp p), G (e2 (p, (j : Fin c))) := by
      intro p
      have himg : J.filter (fun u => blkB u = p) = (Jp p).image (fun j => e2 (p, j)) := by
        ext u
        rw [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨huI, hublk⟩
          exact ⟨idxB u, by rw [hJp_mem, ← hublk, he2_blk]; exact huI,
            by rw [← hublk, he2_blk]⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨(hJp_mem p j).mp hj, hblkB_e2 p j⟩
      have hsum_image : ∑ u ∈ (Jp p).image (fun j => e2 (p, j)), G u = ∑ j ∈ Jp p, G (e2 (p, j)) :=
        Finset.sum_image (fun x _ y _ hxy => by simpa using e2.injective hxy)
      rw [himg, hsum_image, ← Finset.sum_attach (Jp p) (fun j : Fin c => G (e2 (p, j)))]
      rw [Finset.univ_eq_attach]
    rw [h1, h2]
    exact Finset.sum_congr rfl (fun p _ => h3 p)
  have opNN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ), 0 ≤ opNormSpectral B := by
    intro ι κ _ _ B
    unfold opNormSpectral
    exact Real.sSup_nonneg (fun v hv => by
      obtain ⟨y, -, rfl⟩ := hv
      exact Real.sqrt_nonneg _)
  unfold opNormSpectral
  refine Real.sSup_le ?_ hM
  rintro v ⟨x, hx, rfl⟩
  let X : Fin (P * c) → ℝ := fun u => if h : u ∈ J then x ⟨u, h⟩ else 0
  let xp : (p : Fin P) → ↥(Jp p) → ℝ := fun p j => X (e2 (p, (j : Fin c)))
  have hXJ : ∀ j : ↥J, X (j : Fin (P * c)) = x j := by
    intro j
    show (if h : (j : Fin (P * c)) ∈ J then x ⟨(j : Fin (P * c)), h⟩ else 0) = x j
    rw [dif_pos j.2]
  have hinner : ∀ (p : Fin P) (i : Fin a),
      ∑ j : ↥J, What (e1 (p, i)) (j : Fin (P * c)) * x j
        = ∑ j : ↥(Jp p), W i (j : Fin c) * xp p j := by
    intro p i
    have hsingle : ∑ p' : Fin P, ∑ j : ↥(Jp p'),
          What (e1 (p, i)) (e2 (p', (j : Fin c))) * X (e2 (p', (j : Fin c)))
        = ∑ j : ↥(Jp p),
            What (e1 (p, i)) (e2 (p, (j : Fin c))) * X (e2 (p, (j : Fin c))) := by
      rw [Finset.sum_eq_single p]
      · intro p' _ hne
        apply Finset.sum_eq_zero
        intro j _
        rw [hWhat_apply, hblk_e1, hidxA_e1, hblkB_e2, hidxB_e2, if_neg (Ne.symm hne),
          zero_mul]
      · intro h
        exact absurd (Finset.mem_univ p) h
    have hsingle2 : ∑ j : ↥(Jp p),
          What (e1 (p, i)) (e2 (p, (j : Fin c))) * X (e2 (p, (j : Fin c)))
        = ∑ j : ↥(Jp p), W i (j : Fin c) * xp p j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hWhat_apply, hblk_e1, hidxA_e1, hblkB_e2, hidxB_e2, if_pos rfl]
    calc ∑ j : ↥J, What (e1 (p, i)) (j : Fin (P * c)) * x j
        = ∑ j : ↥J, What (e1 (p, i)) (j : Fin (P * c)) * X (j : Fin (P * c)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hXJ j]
      _ = ∑ p' : Fin P, ∑ j : ↥(Jp p'),
            What (e1 (p, i)) (e2 (p', (j : Fin c))) * X (e2 (p', (j : Fin c))) := by
          rw [hsumJ (fun u : Fin (P * c) => What (e1 (p, i)) u * X u)]
      _ = ∑ j : ↥(Jp p), W i (j : Fin c) * xp p j := by
          rw [hsingle, hsingle2]
  have hJsum : ∑ p : Fin P, ∑ j : ↥(Jp p), (xp p j) ^ 2 = ∑ j : ↥J, x j ^ 2 := by
    rw [← hsumJ (fun u : Fin (P * c) => X u ^ 2)]
    apply Finset.sum_congr rfl
    intro j _
    rw [hXJ j]
  have hmain : ∑ i : ↥I,
      (∑ j : ↥J, (What.submatrix (fun i : ↥I => (i : Fin (P * a)))
        (fun j : ↥J => (j : Fin (P * c)))) i j * x j) ^ 2 ≤ M ^ 2 := by
    simp only [Matrix.submatrix_apply]
    have hstepI : ∑ i : ↥I,
          (∑ j : ↥J, What (i : Fin (P * a)) (j : Fin (P * c)) * x j) ^ 2
        = ∑ p : Fin P, ∑ i : ↥(Ip p),
            (∑ j : ↥J, What (e1 (p, (i : Fin a))) (j : Fin (P * c)) * x j) ^ 2 :=
      hsumI (fun u => (∑ j : ↥J, What u (j : Fin (P * c)) * x j) ^ 2)
    have hA : ∑ p : Fin P, ∑ i : ↥(Ip p),
          (∑ j : ↥J, What (e1 (p, (i : Fin a))) (j : Fin (P * c)) * x j) ^ 2
        = ∑ p : Fin P, ∑ i : ↥(Ip p),
            (∑ j : ↥(Jp p), W (i : Fin a) (j : Fin c) * xp p j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro i _
      rw [hinner p (i : Fin a)]
    calc ∑ i : ↥I, (∑ j : ↥J, What (i : Fin (P * a)) (j : Fin (P * c)) * x j) ^ 2
        = ∑ p : Fin P, ∑ i : ↥(Ip p),
            (∑ j : ↥J, What (e1 (p, (i : Fin a))) (j : Fin (P * c)) * x j) ^ 2 := hstepI
      _ = ∑ p : Fin P, ∑ i : ↥(Ip p),
            (∑ j : ↥(Jp p), W (i : Fin a) (j : Fin c) * xp p j) ^ 2 := hA
      _ ≤ ∑ p : Fin P, (opNormSpectral (W.submatrix (fun i : ↥(Ip p) => (i : Fin a))
            (fun j : ↥(Jp p) => (j : Fin c)))) ^ 2 * ∑ j : ↥(Jp p), (xp p j) ^ 2 := by
          apply Finset.sum_le_sum
          intro p _
          exact keySq (W.submatrix (fun i : ↥(Ip p) => (i : Fin a))
            (fun j : ↥(Jp p) => (j : Fin c))) (xp p)
      _ ≤ ∑ p : Fin P, M ^ 2 * ∑ j : ↥(Jp p), (xp p j) ^ 2 := by
          apply Finset.sum_le_sum
          intro p _
          have hMp : opNormSpectral (W.submatrix (fun i : ↥(Ip p) => (i : Fin a))
              (fun j : ↥(Jp p) => (j : Fin c))) ≤ M := hblocks p
          have h1 : (opNormSpectral (W.submatrix (fun i : ↥(Ip p) => (i : Fin a))
              (fun j : ↥(Jp p) => (j : Fin c)))) ^ 2 ≤ M ^ 2 := by
            nlinarith [hMp, hM, opNN (W.submatrix (fun i : ↥(Ip p) => (i : Fin a))
              (fun j : ↥(Jp p) => (j : Fin c)))]
          exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg (fun j _ => sq_nonneg (xp p j)))
      _ = M ^ 2 * ∑ p : Fin P, ∑ j : ↥(Jp p), (xp p j) ^ 2 := by rw [Finset.mul_sum]
      _ = M ^ 2 * ∑ j : ↥J, x j ^ 2 := by rw [hJsum]
      _ = M ^ 2 := by rw [hx, mul_one]
  calc Real.sqrt (∑ i : ↥I,
        (∑ j : ↥J, (What.submatrix (fun i : ↥I => (i : Fin (P * a)))
          (fun j : ↥J => (j : Fin (P * c)))) i j * x j) ^ 2)
      ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hmain
    _ = M := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hM]
  /- @proof-region region.target-node.session.4d37fa4d20f1d26f end -/

end Statlib.Imported

