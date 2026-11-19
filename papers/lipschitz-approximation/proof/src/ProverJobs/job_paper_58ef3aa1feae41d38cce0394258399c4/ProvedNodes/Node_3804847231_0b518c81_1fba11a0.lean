import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3804847231_0b518c81 : ∀ (N : ℕ) (hN : 2 ≤ N)
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (a : ι → Fin 2 → Fin N) (cd : ι → Fin N) (Θb : ι → SSNN)
    (hdepth : ∀ i, 0 < (Θb i).depth)
    (hinb : ∀ i, (Θb i).dim 0 = 2)
    (houtb : ∀ i, (Θb i).dim ((Θb i).depth + 1) = 2)
    (hwidth : ∀ i, ∀ j, j ≤ (Θb i).depth + 1 → (Θb i).dim j ≤ 5)
    (ha : ∀ i, a i 0 ≠ a i 1)
    (hcd : ∀ i j γ, cd i ≠ a j γ)
    (hdisj : ∀ i j, i ≠ j → ∀ γ γ' : Fin 2, a i γ ≠ a j γ'),
    ∃ (Θ : SSNN) (hin : Θ.dim 0 = N) (hout : Θ.dim (Θ.depth + 1) = N),
      Θ.depth = ∑ i, (Θb i).depth ∧
      (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ N + 3) ∧
      (∀ (z : Fin N → ℝ),
        (∀ q, (∀ i γ, q ≠ a i γ) → 0 ≤ z q) →
        (∀ i γ, 0 ≤ (Θb i).eval
          (fun j : Fin ((Θb i).dim 0) => if (j : ℕ) = 0 then 0 else z (cd i))
          (Fin.cast (houtb i).symm γ)) →
        (∀ q, (∀ i γ, q ≠ a i γ) →
          Θ.eval (fun j : Fin (Θ.dim 0) => z (Fin.cast hin j))
            (Fin.cast hout.symm q) = z q) ∧
        (∀ i γ, Θ.eval (fun j : Fin (Θ.dim 0) => z (Fin.cast hin j))
            (Fin.cast hout.symm (a i γ))
          = (Θb i).eval
              (fun j : Fin ((Θb i).dim 0) => if (j : ℕ) = 0 then 0 else z (cd i))
              (Fin.cast (houtb i).symm γ))) := by
  /- @proof-region region.target-node.session.74225ae19ed40d45 begin -/
  intro N hN ι _ _ a cd Θb hdepth hinb houtb hwidth ha hcd hdisj
  classical
  have hreindex : ∀ {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (g : β → ℝ),
      (∑ x : α, g (e x)) = ∑ y : β, g y := by
    intro α β _ _ e g
    have h : (∑ x : α, g (e.toEmbedding x)) = ∑ y : β, g y := by
      rw [← Finset.sum_map (s := (Finset.univ : Finset α)) (e := e.toEmbedding),
        Finset.map_univ_equiv]
    simpa using h
  have hsingle : ∀ {n : ℕ} (j : Fin n) (g : Fin n → ℝ), (∀ i, i ≠ j → g i = 0) →
      (∑ i : Fin n, g i) = g j := by
    intro n j g hg
    exact Finset.sum_eq_single j (fun i _ hi => hg i hi) (by simp)
  have htwo : ∀ (g : Fin 2 → ℝ), (∑ i : Fin 2, g i) = g 0 + g 1 := fun g => Fin.sum_univ_two g
  have hsumL : ∀ (f : ι → ℕ) (l : List ι), l.Nodup → (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
    intro f l hl
    induction l with
    | nil => simp
    | cons x t ih =>
      have ht : t.Nodup := (List.nodup_cons.mp hl).2
      have hx : x ∉ t := (List.nodup_cons.mp hl).1
      have hx' : x ∉ t.toFinset := by simpa using hx
      rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hx', ih ht]
  let D : ι → ℕ := fun i => (Θb i).depth
  let L : List ι := (Finset.univ : Finset ι).toList
  have hLnodup : L.Nodup := Finset.nodup_toList _
  have hLmem : ∀ i, i ∈ L := fun i => by simp [L]
  have hLtoFinset : L.toFinset = Finset.univ := by
    ext i
    simp [List.mem_toFinset, hLmem i]
  have hsum_eq : (L.map D).sum = ∑ i, (Θb i).depth := by
    rw [hsumL D L hLnodup, hLtoFinset]
  have himage : ∀ {m M : ℕ} (e : Fin m ↪ Fin M) (F : Fin M → ℝ),
      (∀ q, (∀ c, e c ≠ q) → F q = 0) → (∑ q : Fin M, F q) = ∑ c : Fin m, F (e c) := by
    intro m M e F hF
    rw [← Finset.sum_map (s := (Finset.univ : Finset (Fin m))) (e := e)]
    exact (Finset.sum_subset (fun x _ => Finset.mem_univ x) (fun q _ hq => hF q (fun c hc => by
      exact hq (Finset.mem_map.mpr ⟨c, Finset.mem_univ c, hc⟩)))).symm
  let posv : ι → Fin 5 → ℕ := fun i c =>
    if (c : ℕ) = 0 then ((a i 0 : Fin N) : ℕ)
    else if (c : ℕ) = 1 then ((a i 1 : Fin N) : ℕ)
    else if (c : ℕ) = 2 then N
    else if (c : ℕ) = 3 then N + 1
    else N + 2
  have hposv_lt : ∀ i (c : Fin 5), posv i c < N + 3 := by
    intro i c
    have h0 : ((a i 0 : Fin N) : ℕ) < N := (a i 0).isLt
    have h1 : ((a i 1 : Fin N) : ℕ) < N := (a i 1).isLt
    fin_cases c <;> simp [posv] <;> omega
  have hposv_inj : ∀ i, ∀ c c' : Fin 5, posv i c = posv i c' → c = c' := by
    intro i c c' h
    have h0 : ((a i 0 : Fin N) : ℕ) < N := (a i 0).isLt
    have h1 : ((a i 1 : Fin N) : ℕ) < N := (a i 1).isLt
    have h01 : ((a i 0 : Fin N) : ℕ) ≠ ((a i 1 : Fin N) : ℕ) := fun hh => ha i (Fin.ext hh)
    fin_cases c <;> fin_cases c' <;> simp [posv] at h ⊢ <;> omega
  let posc : ι → Fin 5 → Fin (N + 3) := fun i c => ⟨posv i c, hposv_lt i c⟩
  let pve : ι → Fin 5 ↪ Fin (N + 3) := fun i =>
    ⟨posc i, fun x y hxy => hposv_inj i x y (by simpa using congrArg Fin.val hxy)⟩
  let ndec : ι → ℕ → Option (Fin 5) := fun i q =>
    if h : ∃ c : Fin 5, posv i c = q then some (Classical.choose h) else none
  have hndec_pv : ∀ i (c : Fin 5), ndec i (posv i c) = some c := by
    intro i c
    have h : ∃ c' : Fin 5, posv i c' = posv i c := ⟨c, rfl⟩
    show (if h : ∃ c' : Fin 5, posv i c' = posv i c then some (Classical.choose h) else none) = some c
    rw [dif_pos h]
    exact congrArg some (hposv_inj i _ c (Classical.choose_spec h))
  have hndec_sound : ∀ i (q : ℕ) (c : Fin 5), ndec i q = some c → posv i c = q := by
    intro i q c h
    by_cases hq : ∃ c' : Fin 5, posv i c' = q
    · have h2 : ndec i q = some (Classical.choose hq) :=
        show (if h : ∃ c' : Fin 5, posv i c' = q then some (Classical.choose h) else none) =
          some (Classical.choose hq) from dif_pos hq
      rw [h2, Option.some.injEq] at h
      rw [← h]
      exact Classical.choose_spec hq
    · have h2 : ndec i q = none :=
        show (if h : ∃ c' : Fin 5, posv i c' = q then some (Classical.choose h) else none) =
          none from dif_neg hq
      rw [h2] at h
      exact absurd h (by simp)
  let idW : ℕ → ℕ → ℝ := fun r c => if r = c then 1 else 0
  let brow : ι → ℕ → ℕ → ℕ → ℝ := fun i m r c =>
    match ndec i r, ndec i c with
    | some c₀, some c' =>
      if h : (c₀ : ℕ) < (Θb i).dim (m + 1) then
        (if h2 : (c' : ℕ) < (Θb i).dim m then
          (Θb i).weight m ⟨c₀.val, h⟩ ⟨c'.val, h2⟩ else 0)
      else 0
    | _, _ => 0
  let bbia : ι → ℕ → ℕ → ℝ := fun i m r =>
    match ndec i r with
    | some c₀ => if h : (c₀ : ℕ) < (Θb i).dim (m + 1) then (Θb i).bias m ⟨c₀.val, h⟩ else 0
    | none => 0
  let expRow : ι → ℕ → ℕ → ℝ := fun i r c =>
    match ndec i r with
    | some c₀ =>
      if h : (c₀ : ℕ) < (Θb i).dim 1 then
        (if c = ((cd i : Fin N) : ℕ) then
          (Θb i).weight 0 ⟨c₀.val, h⟩ ⟨1, by have := hinb i; omega⟩ else 0)
      else 0
    | none => idW r c
  let irow : ι → ℕ → ℕ → ℕ → ℝ := fun i m r c =>
    if ndec i r = none then idW r c else brow i m r c
  let trow : ι → ι → ℕ → ℕ → ℝ := fun i i' r c =>
    if ndec i r = some 0 then brow i (Θb i).depth r c
    else if ndec i r = some 1 then brow i (Θb i).depth r c
    else if ndec i' r = none then idW r c else expRow i' r c
  let tbia : ι → ι → ℕ → ℝ := fun i i' r =>
    if ndec i r = some 0 then bbia i (Θb i).depth r
    else if ndec i r = some 1 then bbia i (Θb i).depth r
    else bbia i' 0 r
  let finRow : ι → ℕ → ℕ → ℝ := fun i r c =>
    if ndec i r = some 0 then brow i (Θb i).depth r c
    else if ndec i r = some 1 then brow i (Θb i).depth r c
    else idW r c
  let finBias : ι → ℕ → ℝ := fun i r =>
    if ndec i r = some 0 then bbia i (Θb i).depth r
    else if ndec i r = some 1 then bbia i (Θb i).depth r
    else 0
  let deepth : ℕ := (L.map D).sum
  let sch : List ι → ℕ → ℕ → ℕ → ℝ := fun l =>
    List.rec (fun (_ : ℕ) (r c : ℕ) => idW r c)
      (fun i rest ih m r c =>
        if m = 0 then expRow i r c
        else if m < (Θb i).depth then irow i m r c
        else if m = (Θb i).depth then
          (match rest with
           | [] => finRow i r c
           | i' :: _ => trow i i' r c)
        else ih (m - (Θb i).depth) r c) l
  let scb : List ι → ℕ → ℕ → ℝ := fun l =>
    List.rec (fun (_ : ℕ) (_ : ℕ) => (0 : ℝ))
      (fun i rest ih m r =>
        if m = 0 then bbia i 0 r
        else if m < (Θb i).depth then bbia i m r
        else if m = (Θb i).depth then
          (match rest with
           | [] => finBias i r
           | i' :: _ => tbia i i' r)
        else ih (m - (Θb i).depth) r) l
  let dimf : ℕ → ℕ := fun j => if j = 0 then N else if j = deepth + 1 then N else N + 3
  let Θ : SSNN :=
    { depth := deepth
      dim := dimf
      weight := fun j r c => sch L j r.val c.val
      bias := fun j r => scb L j r.val }
  have hin : Θ.dim 0 = N := by
    show (if (0 : ℕ) = 0 then N else if (0 : ℕ) = deepth + 1 then N else N + 3) = N
    rw [if_pos rfl]
  have hout : Θ.dim (Θ.depth + 1) = N := by
    show (if deepth + 1 = 0 then N else if deepth + 1 = deepth + 1 then N else N + 3) = N
    rw [if_neg (by omega), if_pos rfl]
  have hdepth_eq : Θ.depth = ∑ i, (Θb i).depth := hsum_eq
  have hwidth' : ∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ N + 3 := by
    intro j _
    show (if j = 0 then N else if j = deepth + 1 then N else N + 3) ≤ N + 3
    split_ifs <;> omega
  refine ⟨Θ, hin, hout, hdepth_eq, hwidth', ?_⟩
  intro z hz hbn
  have hcast_val : ∀ {n m : ℕ} (h : n = m) (x : Fin n), (Fin.cast h x).val = x.val := by
    intro n m h x
    cases h
    rfl
  let X : Fin (Θ.dim 0) → ℝ := fun j => z (Fin.cast hin j)
  have hX : ∀ (r : ℕ) (hr : r < N), X ⟨r, by rw [hin]; exact hr⟩ = z ⟨r, hr⟩ := by
    intro r hr
    show z (Fin.cast hin ⟨r, by rw [hin]; exact hr⟩) = z ⟨r, hr⟩
    have he : (Fin.cast hin ⟨r, by rw [hin]; exact hr⟩ : Fin N) = ⟨r, hr⟩ :=
      Fin.ext (by rw [hcast_val])
    rw [he]
  let blkW : (i : ι) → Fin ((Θb i).dim 0) → ℝ := fun i j => if (j : ℕ) = 0 then 0 else z (cd i)
  let blkOut : (i : ι) → Fin 2 → ℝ := fun i γ => (Θb i).eval (blkW i) (Fin.cast (houtb i).symm γ)
  let nextC : (Fin N → ℝ) → ι → Fin N → ℝ := fun s i q =>
    if q = a i 0 then blkOut i 0 else if q = a i 1 then blkOut i 1 else max (s q) 0
  let TMv : ι → ℕ → (Fin N → ℝ) → ℕ → ℝ := fun i m s q =>
    match ndec i q with
    | some c =>
      (if h : (c : ℕ) < (Θb i).dim m then (evalAux (Θb i) m (blkW i)) ⟨c.val, h⟩ else 0)
    | none => (if h : q < N then max (s ⟨q, h⟩) 0 else 0)
  let Y : ℕ → ℕ → ℝ := fun j r => if h : r < Θ.dim j then evalAux Θ j X ⟨r, h⟩ else 0
  have hdim_mid : ∀ j, 1 ≤ j → j ≤ deepth → Θ.dim j = N + 3 := by
    intro j h1 h2
    show (if j = 0 then N else if j = deepth + 1 then N else N + 3) = N + 3
    rw [if_neg (by omega), if_neg (by omega)]
  have hYmid : ∀ (j r : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ deepth) (hr : r < N + 3),
      Y j r = evalAux Θ j X ⟨r, by rw [hdim_mid j h1 h2]; exact hr⟩ := by
    intro j r h1 h2 hr
    show (if h : r < Θ.dim j then evalAux Θ j X ⟨r, h⟩ else 0) = _
    rw [dif_pos (by rw [hdim_mid j h1 h2]; exact hr)]
  have hsch_nil : ∀ (m r c : ℕ), sch [] m r c = idW r c := fun m r c => rfl
  have hscb_nil : ∀ (m r : ℕ), scb [] m r = 0 := fun m r => rfl
  have hsch_cons : ∀ (i : ι) (rest : List ι) (m r c : ℕ), sch (i :: rest) m r c =
      (if m = 0 then expRow i r c
       else if m < (Θb i).depth then irow i m r c
       else if m = (Θb i).depth then
         (match rest with | [] => finRow i r c | i' :: _ => trow i i' r c)
       else sch rest (m - (Θb i).depth) r c) := fun i rest m r c => rfl
  have hscb_cons : ∀ (i : ι) (rest : List ι) (m r : ℕ), scb (i :: rest) m r =
      (if m = 0 then bbia i 0 r
       else if m < (Θb i).depth then bbia i m r
       else if m = (Θb i).depth then
         (match rest with | [] => finBias i r | i' :: _ => tbia i i' r)
       else scb rest (m - (Θb i).depth) r) := fun i rest m r => rfl
  have hsch_exp : ∀ (i : ι) (rest : List ι) (r c : ℕ), sch (i :: rest) 0 r c = expRow i r c := by
    intro i rest r c
    rw [hsch_cons, if_pos rfl]
  have hscb_exp : ∀ (i : ι) (rest : List ι) (r : ℕ), scb (i :: rest) 0 r = bbia i 0 r := by
    intro i rest r
    rw [hscb_cons, if_pos rfl]
  have hsch_irow : ∀ (i : ι) (rest : List ι) (m r c : ℕ), 1 ≤ m → m < (Θb i).depth →
      sch (i :: rest) m r c = irow i m r c := by
    intro i rest m r c h1 h2
    rw [hsch_cons, if_neg (by omega), if_pos h2]
  have hscb_irow : ∀ (i : ι) (rest : List ι) (m r : ℕ), 1 ≤ m → m < (Θb i).depth →
      scb (i :: rest) m r = bbia i m r := by
    intro i rest m r h1 h2
    rw [hscb_cons, if_neg (by omega), if_pos h2]
  have hsch_trow : ∀ (i i' : ι) (rest : List ι) (r c : ℕ),
      sch (i :: i' :: rest) (Θb i).depth r c = trow i i' r c := by
    intro i i' rest r c
    have hd : 0 < (Θb i).depth := hdepth i
    have h := hsch_cons i (i' :: rest) (Θb i).depth r c
    rw [if_neg (show ¬((Θb i).depth = 0) by omega),
      if_neg (show ¬((Θb i).depth < (Θb i).depth) by omega),
      if_pos (show (Θb i).depth = (Θb i).depth from rfl)] at h
    exact h
  have hscb_trow : ∀ (i i' : ι) (rest : List ι) (r : ℕ),
      scb (i :: i' :: rest) (Θb i).depth r = tbia i i' r := by
    intro i i' rest r
    have hd : 0 < (Θb i).depth := hdepth i
    have h := hscb_cons i (i' :: rest) (Θb i).depth r
    rw [if_neg (show ¬((Θb i).depth = 0) by omega),
      if_neg (show ¬((Θb i).depth < (Θb i).depth) by omega),
      if_pos (show (Θb i).depth = (Θb i).depth from rfl)] at h
    exact h
  have hsch_fin : ∀ (i : ι) (r c : ℕ), sch (i :: []) (Θb i).depth r c = finRow i r c := by
    intro i r c
    have hd : 0 < (Θb i).depth := hdepth i
    have h := hsch_cons i [] (Θb i).depth r c
    rw [if_neg (show ¬((Θb i).depth = 0) by omega),
      if_neg (show ¬((Θb i).depth < (Θb i).depth) by omega),
      if_pos (show (Θb i).depth = (Θb i).depth from rfl)] at h
    exact h
  have hscb_fin : ∀ (i : ι) (r : ℕ), scb (i :: []) (Θb i).depth r = finBias i r := by
    intro i r
    have hd : 0 < (Θb i).depth := hdepth i
    have h := hscb_cons i [] (Θb i).depth r
    rw [if_neg (show ¬((Θb i).depth = 0) by omega),
      if_neg (show ¬((Θb i).depth < (Θb i).depth) by omega),
      if_pos (show (Θb i).depth = (Θb i).depth from rfl)] at h
    exact h
  have hsch_shift : ∀ (a : ι) (rest : List ι) (m r c : ℕ), 1 ≤ m →
      sch (a :: rest) (D a + m) r c = sch rest m r c := by
    intro a rest m r c hm
    have hDa : D a = (Θb a).depth := rfl
    rw [hsch_cons, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [show D a + m - (Θb a).depth = m by omega]
  have hscb_shift : ∀ (a : ι) (rest : List ι) (m r : ℕ), 1 ≤ m →
      scb (a :: rest) (D a + m) r = scb rest m r := by
    intro a rest m r hm
    have hDa : D a = (Θb a).depth := rfl
    rw [hscb_cons, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [show D a + m - (Θb a).depth = m by omega]
  have hLempty_or : L = [] ∨ ∃ (i₀ : ι) (t : List ι), L = i₀ :: t := by
    cases h : L with
    | nil => exact Or.inl rfl
    | cons i t => exact Or.inr ⟨i, t, rfl⟩
  have hcin : ∀ (n : ℕ), n = N + 3 → ∀ (F : ℕ → ℝ),
      (∑ q : Fin n, F q.val) = ∑ q : Fin (N + 3), F q.val := by
    intro n hn F
    rw [hn]
  have hlayer : ∀ (j : ℕ) (Row : ℕ → ℕ → ℝ) (Bias T T' : ℕ → ℝ),
      (1 ≤ j) → (j < deepth) →
      (∀ r c, sch L j r c = Row r c) → (∀ r, scb L j r = Bias r) →
      (∀ r : Fin (N + 3), Y j r = T r.val) →
      (∀ r : Fin (N + 3),
        max ((∑ q : Fin (N + 3), Row r.val q.val * T q.val) + Bias r.val) 0 = T' r.val) →
      ∀ r : Fin (N + 3), Y (j + 1) r = T' r.val := by
    intro j Row Bias T T' h1 h2 hR hB hT hT' r
    have hr3 : r.val < N + 3 := r.isLt
    have hdj : Θ.dim j = N + 3 := hdim_mid j h1 (by omega)
    have hdj1 : Θ.dim (j + 1) = N + 3 := hdim_mid (j + 1) (by omega) (by omega)
    have hlt : r.val < Θ.dim (j + 1) := by rw [hdj1]; exact hr3
    have hev : Y (j + 1) r =
        (if j < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          ((∑ q : Fin (Θ.dim j), Θ.weight j ⟨r.val, hlt⟩ q * evalAux Θ j X q)
            + Θ.bias j ⟨r.val, hlt⟩) := by
      have h1' : Y (j + 1) r = evalAux Θ (j + 1) X ⟨r.val, hlt⟩ := by
        show (if h : r.val < Θ.dim (j + 1) then evalAux Θ (j + 1) X ⟨r.val, h⟩ else 0) =
          evalAux Θ (j + 1) X ⟨r.val, hlt⟩
        exact dif_pos hlt
      exact h1'.trans rfl
    rw [hev, if_pos h2]
    have hW : ∀ q : Fin (Θ.dim j), Θ.weight j ⟨r.val, hlt⟩ q = Row r.val q.val := by
      intro q
      exact hR r.val q.val
    have hB' : Θ.bias j ⟨r.val, hlt⟩ = Bias r.val := hB r.val
    have hE : ∀ q : Fin (Θ.dim j), evalAux Θ j X q = T q.val := by
      intro q
      have hq : Y j q.val = evalAux Θ j X q := by
        show (if h : q.val < Θ.dim j then evalAux Θ j X ⟨q.val, h⟩ else 0) = evalAux Θ j X q
        rw [dif_pos q.isLt]
      rw [← hq]
      exact hT ⟨q.val, by rw [← hdj]; exact q.isLt⟩
    have hfin : (∑ q : Fin (Θ.dim j), Θ.weight j ⟨r.val, hlt⟩ q * evalAux Θ j X q)
        = ∑ q : Fin (N + 3), Row r.val q.val * T q.val := by
      rw [Finset.sum_congr rfl (fun q (_ : q ∈ Finset.univ) => by rw [hW q, hE q])]
      exact hcin (Θ.dim j) hdj (fun c => Row r.val c * T c)
    rw [hfin, hB']
    simpa using hT' r
  have hcinN : ∀ (n : ℕ), n = N → ∀ (F : ℕ → ℝ),
      (∑ q : Fin n, F q.val) = ∑ q : Fin N, F q.val := by
    intro n hn F
    rw [hn]
  have hshift_all : ∀ (pre l : List ι) (m r c : ℕ), 1 ≤ m →
      sch (pre ++ l) ((pre.map D).sum + m) r c = sch l m r c := by
    intro pre
    induction pre with
    | nil =>
      intro l m r c _
      simp
    | cons a pre ih =>
      intro l m r c hm
      have h2 : D a + (pre.map D).sum + m = D a + ((pre.map D).sum + m) := by omega
      rw [List.cons_append, List.map_cons, List.sum_cons, h2,
        hsch_shift a (pre ++ l) ((pre.map D).sum + m) r c (by omega)]
      exact ih l m r c hm
  have hshift_allb : ∀ (pre l : List ι) (m r : ℕ), 1 ≤ m →
      scb (pre ++ l) ((pre.map D).sum + m) r = scb l m r := by
    intro pre
    induction pre with
    | nil =>
      intro l m r _
      simp
    | cons a pre ih =>
      intro l m r hm
      have h2 : D a + (pre.map D).sum + m = D a + ((pre.map D).sum + m) := by omega
      rw [List.cons_append, List.map_cons, List.sum_cons, h2,
        hscb_shift a (pre ++ l) ((pre.map D).sum + m) r (by omega)]
      exact ih l m r hm
  have hp2 : ∀ i, posv i 2 = N := by intro i; simp [posv]
  have hp3 : ∀ i, posv i 3 = N + 1 := by intro i; simp [posv]
  have hp4 : ∀ i, posv i 4 = N + 2 := by intro i; simp [posv]
  have hTMvP : ∀ (i : ι) (m : ℕ) (s : Fin N → ℝ) (c : Fin 5), (hc : (c : ℕ) < (Θb i).dim m) →
      TMv i m s (posv i c) = (evalAux (Θb i) m (blkW i)) ⟨c.val, hc⟩ := by
    intro i m s c hc
    show (match ndec i (posv i c) with
      | some c' => (if h : (c' : ℕ) < (Θb i).dim m then (evalAux (Θb i) m (blkW i)) ⟨c'.val, h⟩ else 0)
      | none => (if h : posv i c < N then max (s ⟨posv i c, h⟩) 0 else 0)) =
      (evalAux (Θb i) m (blkW i)) ⟨c.val, hc⟩
    rw [hndec_pv i c]
    exact dif_pos hc
  have hTMvN : ∀ (i : ι) (m : ℕ) (s : Fin N → ℝ) (q : ℕ), ndec i q = none → ∀ (hq : q < N),
      TMv i m s q = max (s ⟨q, hq⟩) 0 := by
    intro i m s q hn hq
    show (match ndec i q with
      | some c' => (if h : (c' : ℕ) < (Θb i).dim m then (evalAux (Θb i) m (blkW i)) ⟨c'.val, h⟩ else 0)
      | none => (if h : q < N then max (s ⟨q, h⟩) 0 else 0)) = max (s ⟨q, hq⟩) 0
    rw [hn]
    exact dif_pos hq
  have hbrow : ∀ (i : ι) (m : ℕ) (r q : ℕ), ndec i r = none → irow i m r q = idW r q := by
    intro i m r q hn
    show (if ndec i r = none then idW r q else brow i m r q) = idW r q
    rw [if_pos hn]
  have hbrow2 : ∀ (i : ι) (m : ℕ) (r q : ℕ), ndec i r ≠ none → irow i m r q = brow i m r q := by
    intro i m r q hc
    show (if ndec i r = none then idW r q else brow i m r q) = brow i m r q
    rw [if_neg hc]
  have hbrow0 : ∀ (i : ι) (m r q : ℕ), ndec i q = none → brow i m r q = 0 := by
    intro i m r q hn
    show (match ndec i r, ndec i q with
      | some c₀, some c' => if h : (c₀ : ℕ) < (Θb i).dim (m + 1) then
          (if h2 : (c' : ℕ) < (Θb i).dim m then
            (Θb i).weight m ⟨c₀.val, h⟩ ⟨c'.val, h2⟩ else 0)
        else 0
      | _, _ => 0) = 0
    rw [hn]
    cases ndec i r <;> rfl
  have hcol : ∀ (i : ι) (m : ℕ), m ≤ (Θb i).depth + 1 → Fin ((Θb i).dim m) ↪ Fin (N + 3) := by
    intro i m hm
    refine ⟨fun c => posc i ⟨c.val, by have hw := hwidth i m hm; omega⟩, ?_⟩
    intro x y hxy
    have hx5 : x.val < 5 := by have hw := hwidth i m hm; omega
    have hy5 : y.val < 5 := by have hw := hwidth i m hm; omega
    have hv : posv i ⟨x.val, hx5⟩ = posv i ⟨y.val, hy5⟩ := congrArg Fin.val hxy
    have hinj := hposv_inj i ⟨x.val, hx5⟩ ⟨y.val, hy5⟩ hv
    exact Fin.ext (by simpa using congrArg (fun t : Fin 5 => (t : ℕ)) hinj)
  have hstepI : ∀ (i : ι) (m : ℕ) (s : Fin N → ℝ) (k : ℕ),
      (1 ≤ m) → (m < (Θb i).depth) → (1 ≤ k) → (k < deepth) →
      (∀ r c, sch L k r c = irow i m r c) → (∀ r, scb L k r = bbia i m r) →
      (∀ r : Fin (N + 3), Y k r = TMv i m s r.val) →
      ∀ r : Fin (N + 3), Y (k + 1) r = TMv i (m + 1) s r.val := by
    intro i m s k hm1 hm2 hk1 hk2 hR hB hT
    refine hlayer k (irow i m) (bbia i m) (TMv i m s) (TMv i (m + 1) s) hk1 hk2 hR hB hT ?_
    intro r
    cases hnd : ndec i r.val with
    | none =>
      have hrN : r.val < N := by
        have hq2 := hndec_pv i 2
        rw [hp2 i] at hq2
        have hq3 := hndec_pv i 3
        rw [hp3 i] at hq3
        have hq4 := hndec_pv i 4
        rw [hp4 i] at hq4
        rcases Nat.lt_or_ge r.val N with h | h
        · exact h
        · exfalso
          have h2 : r.val = N ∨ r.val = N + 1 ∨ r.val = N + 2 := by omega
          rcases h2 with h2 | h2 | h2
          · rw [h2] at hnd; rw [hq2] at hnd; exact absurd hnd (by simp)
          · rw [h2] at hnd; rw [hq3] at hnd; exact absurd hnd (by simp)
          · rw [h2] at hnd; rw [hq4] at hnd; exact absurd hnd (by simp)
      have hsl : (∑ q : Fin (N + 3), irow i m r.val q.val * TMv i m s q.val)
          = TMv i m s r.val := by
        have h1 : (∑ q : Fin (N + 3), irow i m r.val q.val * TMv i m s q.val)
            = ∑ q : Fin (N + 3), (if r.val = (q : ℕ) then (1 : ℝ) else 0) * TMv i m s q.val := by
          apply Finset.sum_congr rfl
          intro q _
          rw [hbrow i m r.val q.val hnd]
        rw [h1, hsingle r
          (fun q' => (if r.val = (q' : ℕ) then (1 : ℝ) else 0) * TMv i m s q') (by
            intro q' hq'
            have hne : r.val ≠ (q' : ℕ) := fun hh => hq' (Fin.ext hh.symm)
            show (if r.val = (q' : ℕ) then (1 : ℝ) else 0) * TMv i m s q'.val = 0
            rw [if_neg hne, zero_mul]), if_pos rfl, one_mul]
      have hb0 : bbia i m r.val = 0 := by
        show (match ndec i r.val with
          | some c₀ => if h : (c₀ : ℕ) < (Θb i).dim (m + 1) then (Θb i).bias m ⟨c₀.val, h⟩ else 0
          | none => 0) = 0
        simp only [hnd]
      rw [hsl, hb0, hTMvN i m s r.val hnd hrN, hTMvN i (m + 1) s r.val hnd hrN,
        add_zero, max_assoc, max_self]
    | some c₀ =>
      by_cases hc : (c₀ : ℕ) < (Θb i).dim (m + 1)
      · have hbB : bbia i m r.val = (Θb i).bias m ⟨c₀.val, hc⟩ := by
          show (match ndec i r.val with
            | some c' => if h : (c' : ℕ) < (Θb i).dim (m + 1) then (Θb i).bias m ⟨c'.val, h⟩ else 0
            | none => 0) = (Θb i).bias m ⟨c₀.val, hc⟩
          rw [hnd]
          exact dif_pos hc
        have hTm : TMv i (m + 1) s r.val = (evalAux (Θb i) (m + 1) (blkW i)) ⟨c₀.val, hc⟩ := by
          show (match ndec i r.val with
            | some c' => (if h : (c' : ℕ) < (Θb i).dim (m + 1) then
                (evalAux (Θb i) (m + 1) (blkW i)) ⟨c'.val, h⟩ else 0)
            | none => (if h : r.val < N then max (s ⟨r.val, h⟩) 0 else 0)) =
            (evalAux (Θb i) (m + 1) (blkW i)) ⟨c₀.val, hc⟩
          rw [hnd]
          exact dif_pos hc
        rw [hbB, hTm]
        have hmle : m ≤ (Θb i).depth + 1 := by omega
        have hs : (∑ q : Fin (N + 3), irow i m r.val q.val * TMv i m s q.val)
            = ∑ c : Fin 5, (if h : (c : ℕ) < (Θb i).dim m then
                (Θb i).weight m ⟨c₀.val, hc⟩ ⟨c.val, h⟩ *
                  (evalAux (Θb i) m (blkW i)) ⟨c.val, h⟩ else 0) := by
          rw [himage (pve i) (fun q => irow i m r.val q * TMv i m s q) (by
            intro q hq
            cases hq5 : ndec i q.val with
            | none =>
              show irow i m r.val q.val * TMv i m s q.val = 0
              rw [hbrow2 i m r.val q.val (by rw [hnd]; simp),
                hbrow0 i m r.val q.val hq5, zero_mul]
            | some c' =>
              exact absurd (Fin.ext (by simpa using hndec_sound i q.val c' hq5)) (hq c'))]
          apply Finset.sum_congr rfl
          intro c _
          have hpv : ((pve i c : Fin (N + 3)) : ℕ) = posv i c := rfl
          rw [hpv, hbrow2 i m r.val (posv i c) (by rw [hnd]; simp)]
          show (match ndec i r.val, ndec i (posv i c) with
            | some c₀', some c'' => if h : (c₀' : ℕ) < (Θb i).dim (m + 1) then
                (if h2 : (c'' : ℕ) < (Θb i).dim m then
                  (Θb i).weight m ⟨c₀'.val, h⟩ ⟨c''.val, h2⟩ else 0) else 0
            | _, _ => 0) *
            (match ndec i (posv i c) with
            | some c' => (if h : (c' : ℕ) < (Θb i).dim m then
                (evalAux (Θb i) m (blkW i)) ⟨c'.val, h⟩ else 0)
            | none => (if h : posv i c < N then max (s ⟨posv i c, h⟩) 0 else 0)) =
            (if h : (c : ℕ) < (Θb i).dim m then
              (Θb i).weight m ⟨c₀.val, hc⟩ ⟨c.val, h⟩ *
                (evalAux (Θb i) m (blkW i)) ⟨c.val, h⟩ else 0)
          rw [hnd, hndec_pv i c]
          by_cases h2 : (c : ℕ) < (Θb i).dim m
          · simp only [dif_pos hc, dif_pos h2]
          · simp only [dif_pos hc, dif_neg h2, zero_mul]
        have hs2 : (∑ c : Fin 5, (if h : (c : ℕ) < (Θb i).dim m then
              (Θb i).weight m ⟨c₀.val, hc⟩ ⟨c.val, h⟩ *
                (evalAux (Θb i) m (blkW i)) ⟨c.val, h⟩ else 0))
            = ∑ c : Fin ((Θb i).dim m), (Θb i).weight m ⟨c₀.val, hc⟩ c *
                (evalAux (Θb i) m (blkW i)) c := by
          rw [himage (⟨fun c => ⟨c.val, by have hw := hwidth i m hmle; omega⟩,
              fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy)⟩ :
                Fin ((Θb i).dim m) ↪ Fin 5)
            (fun c => if h : (c : ℕ) < (Θb i).dim m then
              (Θb i).weight m ⟨c₀.val, hc⟩ ⟨c.val, h⟩ *
                (evalAux (Θb i) m (blkW i)) ⟨c.val, h⟩ else 0) ?_]
          · apply Finset.sum_congr rfl
            intro c _
            have hlt : (↑((⟨fun c => ⟨c.val, by have hw := hwidth i m hmle; omega⟩,
                fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy)⟩ :
                  Fin ((Θb i).dim m) ↪ Fin 5) c)) < (Θb i).dim m := c.isLt
            rw [dif_pos hlt]
            simp
          · intro c hc'
            have hnc : ¬((c : ℕ) < (Θb i).dim m) := by
              intro h
              exact hc' ⟨c.val, h⟩ (Fin.ext rfl)
            simp only [dif_neg hnc]
        rw [hs, hs2]
        rw [show (evalAux (Θb i) (m + 1) (blkW i)) ⟨c₀.val, hc⟩ =
            max ((∑ c : Fin ((Θb i).dim m), (Θb i).weight m ⟨c₀.val, hc⟩ c *
              (evalAux (Θb i) m (blkW i)) c) + (Θb i).bias m ⟨c₀.val, hc⟩) 0 from by
          show (if m < (Θb i).depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q : Fin ((Θb i).dim m), (Θb i).weight m ⟨c₀.val, hc⟩ q *
              evalAux (Θb i) m (blkW i) q) + (Θb i).bias m ⟨c₀.val, hc⟩) = _
          rw [if_pos hm2]]
      · have hbB : bbia i m r.val = 0 := by
          show (match ndec i r.val with
            | some c' => if h : (c' : ℕ) < (Θb i).dim (m + 1) then (Θb i).bias m ⟨c'.val, h⟩ else 0
            | none => 0) = 0
          rw [hnd]
          exact dif_neg hc
        have hTm : TMv i (m + 1) s r.val = 0 := by
          show (match ndec i r.val with
            | some c' => (if h : (c' : ℕ) < (Θb i).dim (m + 1) then
                (evalAux (Θb i) (m + 1) (blkW i)) ⟨c'.val, h⟩ else 0)
            | none => (if h : r.val < N then max (s ⟨r.val, h⟩) 0 else 0)) = 0
          rw [hnd]
          exact dif_neg hc
        rw [hbB, hTm]
        have hz : ∀ q : ℕ, irow i m r.val q = 0 := by
          intro q
          rw [hbrow2 i m r.val q (by rw [hnd]; simp)]
          show (match ndec i r.val, ndec i q with
            | some c₀', some c'' => if h : (c₀' : ℕ) < (Θb i).dim (m + 1) then
                (if h2 : (c'' : ℕ) < (Θb i).dim m then
                  (Θb i).weight m ⟨c₀'.val, h⟩ ⟨c''.val, h2⟩ else 0) else 0
            | _, _ => 0) = 0
          cases hq : ndec i q with
          | none => simp only [hnd]
          | some c'' => simp only [hnd, dif_neg hc]
        have hs0 : (∑ q : Fin (N + 3), irow i m r.val q.val * TMv i m s q.val) = 0 := by
          rw [show (∑ q : Fin (N + 3), irow i m r.val q.val * TMv i m s q.val)
            = ∑ q : Fin (N + 3), (0 : ℝ) from
            Finset.sum_congr rfl (fun q _ => by rw [hz q.val, zero_mul])]
          simp
        rw [hs0, zero_add, max_self]
  have hY0 : ∀ (q : Fin N), Y 0 q.val = z q := by
    intro q
    have h1 : Y 0 q.val = evalAux Θ 0 X ⟨q.val, by rw [hin]; exact q.isLt⟩ := by
      show (if h : q.val < Θ.dim 0 then evalAux Θ 0 X ⟨q.val, h⟩ else 0) = _
      exact dif_pos (by rw [hin]; exact q.isLt)
    rw [h1]
    exact (hX q.val q.isLt).trans (congrArg z (Fin.ext rfl))
  have hstep0 : ∀ (i : ι), 0 < deepth →
      (∀ r c, sch L 0 r c = expRow i r c) → (∀ r, scb L 0 r = bbia i 0 r) →
      ∀ r : Fin (N + 3), Y 1 r = TMv i 1 z r.val := by
    intro i hd0 hR hB r
    have hr3 : r.val < N + 3 := r.isLt
    have hd1 : Θ.dim 1 = N + 3 := hdim_mid 1 (by omega) hd0
    have hlt : r.val < Θ.dim 1 := by rw [hd1]; exact hr3
    have hq0 : ∀ q : Fin (Θ.dim 0), q.val < N := by
      intro q; rw [← hin]; exact q.isLt
    have hXq : ∀ q : Fin (Θ.dim 0), X q = (if h : q.val < N then z ⟨q.val, h⟩ else 0) := by
      intro q
      show z (Fin.cast hin q) = (if h : q.val < N then z ⟨q.val, h⟩ else 0)
      rw [dif_pos (hq0 q),
        show Fin.cast hin q = (⟨q.val, hq0 q⟩ : Fin N) from Fin.ext (hcast_val hin q)]
    have hstep1 : Y 1 r = max ((∑ q : Fin (Θ.dim 0),
        Θ.weight 0 ⟨r.val, hlt⟩ q * evalAux Θ 0 X q) + Θ.bias 0 ⟨r.val, hlt⟩) 0 := by
      have h1 : Y 1 r = evalAux Θ 1 X ⟨r.val, hlt⟩ := by
        show (if h : r.val < Θ.dim 1 then evalAux Θ 1 X ⟨r.val, h⟩ else 0) = _
        exact dif_pos hlt
      rw [h1]
      show (if 0 < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
        ((∑ q : Fin (Θ.dim 0), Θ.weight 0 ⟨r.val, hlt⟩ q * evalAux Θ 0 X q)
          + Θ.bias 0 ⟨r.val, hlt⟩) = _
      rw [if_pos hd0]
    have hsum : (∑ q : Fin (Θ.dim 0), Θ.weight 0 ⟨r.val, hlt⟩ q * evalAux Θ 0 X q)
        = ∑ c : Fin N, expRow i r.val c.val * z c := by
      have ha : (∑ q : Fin (Θ.dim 0), Θ.weight 0 ⟨r.val, hlt⟩ q * evalAux Θ 0 X q)
          = ∑ q : Fin (Θ.dim 0), expRow i r.val q.val *
              (if h : q.val < N then z ⟨q.val, h⟩ else 0) := by
        apply Finset.sum_congr rfl
        intro q _
        have hW : Θ.weight 0 ⟨r.val, hlt⟩ q = expRow i r.val q.val := hR r.val q.val
        rw [hW]
        show expRow i r.val q.val * X q =
          expRow i r.val q.val * (if h : q.val < N then z ⟨q.val, h⟩ else 0)
        rw [hXq q]
      have hb : (∑ q : Fin (Θ.dim 0), expRow i r.val q.val *
            (if h : q.val < N then z ⟨q.val, h⟩ else 0))
          = ∑ c : Fin N, expRow i r.val c.val * (if h : c.val < N then z ⟨c.val, h⟩ else 0) :=
        hcinN (Θ.dim 0) hin (fun c => expRow i r.val c * (if h : c < N then z ⟨c, h⟩ else 0))
      have hc2 : (∑ c : Fin N, expRow i r.val c.val * (if h : c.val < N then z ⟨c.val, h⟩ else 0))
          = ∑ c : Fin N, expRow i r.val c.val * z c := by
        apply Finset.sum_congr rfl
        intro c _
        rw [dif_pos c.isLt]
      rw [ha, hb, hc2]
    have hBias : Θ.bias 0 ⟨r.val, hlt⟩ = bbia i 0 r.val := hB r.val
    rw [hstep1, hsum, hBias]
    cases hnd : ndec i r.val with
    | none =>
      have hrN : r.val < N := by
        have hq2 := hndec_pv i 2
        rw [hp2 i] at hq2
        have hq3 := hndec_pv i 3
        rw [hp3 i] at hq3
        have hq4 := hndec_pv i 4
        rw [hp4 i] at hq4
        rcases Nat.lt_or_ge r.val N with h | h
        · exact h
        · exfalso
          have h2 : r.val = N ∨ r.val = N + 1 ∨ r.val = N + 2 := by omega
          rcases h2 with h2 | h2 | h2
          · rw [h2] at hnd; rw [hq2] at hnd; exact absurd hnd (by simp)
          · rw [h2] at hnd; rw [hq3] at hnd; exact absurd hnd (by simp)
          · rw [h2] at hnd; rw [hq4] at hnd; exact absurd hnd (by simp)
      have hval : (∑ c : Fin N, expRow i r.val c.val * z c) = z ⟨r.val, hrN⟩ := by
        have h1 : (∑ c : Fin N, expRow i r.val c.val * z c)
            = ∑ c : Fin N, (if r.val = (c : ℕ) then (1 : ℝ) else 0) * z c := by
          apply Finset.sum_congr rfl
          intro c _
          show (match ndec i r.val with
            | some c₀ => (if h : (c₀ : ℕ) < (Θb i).dim 1 then
                (if (c : ℕ) = ((cd i : Fin N) : ℕ) then
                  (Θb i).weight 0 ⟨c₀.val, h⟩ ⟨1, by have := hinb i; omega⟩ else 0) else 0)
            | none => idW r.val c.val) * z c
            = (if r.val = (c : ℕ) then (1 : ℝ) else 0) * z c
          rw [hnd]
        rw [h1, hsingle ⟨r.val, hrN⟩
          (fun c : Fin N => (if r.val = (c : ℕ) then (1 : ℝ) else 0) * z c) (by
            intro c hc'
            have hne : r.val ≠ (c : ℕ) := fun hh => hc' (Fin.ext hh.symm)
            show (if r.val = (c : ℕ) then (1 : ℝ) else 0) * z c = 0
            rw [if_neg hne, zero_mul]), if_pos rfl, one_mul]
      have hb0 : bbia i 0 r.val = 0 := by
        show (match ndec i r.val with
          | some c₀ => if h : (c₀ : ℕ) < (Θb i).dim 1 then (Θb i).bias 0 ⟨c₀.val, h⟩ else 0
          | none => 0) = 0
        rw [hnd]
      rw [hval, hTMvN i 1 z r.val hnd hrN, hb0, add_zero]
    | some c₀ =>
      by_cases hc : (c₀ : ℕ) < (Θb i).dim 1
      · have hpv : posv i c₀ = r.val := hndec_sound i r.val c₀ hnd
        have hTm2 : TMv i 1 z r.val = (evalAux (Θb i) 1 (blkW i)) ⟨c₀.val, hc⟩ := by
          rw [← hpv]
          exact hTMvP i 1 z c₀ hc
        have hbB : bbia i 0 r.val = (Θb i).bias 0 ⟨c₀.val, hc⟩ := by
          show (match ndec i r.val with
            | some c' => if h : (c' : ℕ) < (Θb i).dim 1 then (Θb i).bias 0 ⟨c'.val, h⟩ else 0
            | none => 0) = (Θb i).bias 0 ⟨c₀.val, hc⟩
          rw [hnd]
          exact dif_pos hc
        have hval : (∑ c : Fin N, expRow i r.val c.val * z c)
            = (Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ * z (cd i) := by
          have h1 : (∑ c : Fin N, expRow i r.val c.val * z c)
              = ∑ c : Fin N, (if (c : ℕ) = ((cd i : Fin N) : ℕ) then
                  (Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ else 0) * z c := by
            apply Finset.sum_congr rfl
            intro c _
            show (match ndec i r.val with
              | some c' => (if h : (c' : ℕ) < (Θb i).dim 1 then
                  (if (c : ℕ) = ((cd i : Fin N) : ℕ) then
                    (Θb i).weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i; omega⟩ else 0) else 0)
              | none => idW r.val c.val) * z c = _
            simp only [hnd, dif_pos hc]
          rw [h1, hsingle ⟨(cd i).val, (cd i).isLt⟩ (fun c : Fin N =>
              (if (c : ℕ) = ((cd i : Fin N) : ℕ) then
                (Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ else 0) * z c) (by
              intro c hc'
              have hne : (c : ℕ) ≠ ((cd i : Fin N) : ℕ) := fun hh => hc' (Fin.ext hh)
              show (if (c : ℕ) = ((cd i : Fin N) : ℕ) then
                (Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ else 0) * z c = 0
              rw [if_neg hne, zero_mul]), if_pos rfl]
        have heval : (evalAux (Θb i) 1 (blkW i)) ⟨c₀.val, hc⟩ =
            max ((Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ * z (cd i)
              + (Θb i).bias 0 ⟨c₀.val, hc⟩) 0 := by
          show (if 0 < (Θb i).depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q : Fin ((Θb i).dim 0), (Θb i).weight 0 ⟨c₀.val, hc⟩ q * blkW i q)
              + (Θb i).bias 0 ⟨c₀.val, hc⟩) = _
          rw [if_pos (hdepth i)]
          have hb1 : blkW i (⟨1, by have := hinb i; omega⟩ : Fin ((Θb i).dim 0)) = z (cd i) := rfl
          have hsum2 : (∑ q : Fin ((Θb i).dim 0), (Θb i).weight 0 ⟨c₀.val, hc⟩ q * blkW i q)
              = (Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ * z (cd i) :=
            calc (∑ q : Fin ((Θb i).dim 0), (Θb i).weight 0 ⟨c₀.val, hc⟩ q * blkW i q)
                = (Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ *
                    blkW i ⟨1, by have := hinb i; omega⟩ :=
                  hsingle (⟨1, by have := hinb i; omega⟩ : Fin ((Θb i).dim 0))
                    (fun q => (Θb i).weight 0 ⟨c₀.val, hc⟩ q * blkW i q) (by
                      intro q hq
                      have hq2 : (q : ℕ) = 0 := by
                        have hlt : (q : ℕ) < 2 := by rw [← hinb i]; exact q.isLt
                        have hne : (q : ℕ) ≠ 1 := fun hh => hq (Fin.ext hh)
                        omega
                      show (Θb i).weight 0 ⟨c₀.val, hc⟩ q * blkW i q = 0
                      rw [show blkW i q = 0 from by
                        show (if (q : ℕ) = 0 then 0 else z (cd i)) = 0
                        rw [if_pos hq2]]
                      rw [mul_zero])
              _ = (Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ * z (cd i) := by
                  rw [hb1]
          rw [hsum2]
        rw [hTm2, heval, hval, hbB]
      · have hTm2 : TMv i 1 z r.val = 0 := by
          show (match ndec i r.val with
            | some c' => (if h : (c' : ℕ) < (Θb i).dim 1 then
                (evalAux (Θb i) 1 (blkW i)) ⟨c'.val, h⟩ else 0)
            | none => (if h : r.val < N then max (z ⟨r.val, h⟩) 0 else 0)) = 0
          rw [hnd]
          exact dif_neg hc
        have hbB : bbia i 0 r.val = 0 := by
          show (match ndec i r.val with
            | some c' => if h : (c' : ℕ) < (Θb i).dim 1 then (Θb i).bias 0 ⟨c'.val, h⟩ else 0
            | none => 0) = 0
          rw [hnd]
          exact dif_neg hc
        have hval : (∑ c : Fin N, expRow i r.val c.val * z c) = 0 := by
          have h1 : (∑ c : Fin N, expRow i r.val c.val * z c)
              = ∑ c : Fin N, (0 : ℝ) := by
            apply Finset.sum_congr rfl
            intro c _
            show (match ndec i r.val with
              | some c' => (if h : (c' : ℕ) < (Θb i).dim 1 then
                  (if (c : ℕ) = ((cd i : Fin N) : ℕ) then
                    (Θb i).weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i; omega⟩ else 0) else 0)
              | none => idW r.val c.val) * z c = 0
            rw [hnd]
            simp only [dif_neg hc, zero_mul]
          rw [h1]
          simp
        rw [hTm2, hval, hbB, add_zero, max_self]
  have hblkW0 : ∀ (i : ι), blkW i (⟨0, by have := hinb i; omega⟩ : Fin ((Θb i).dim 0)) = 0 :=
    fun i => rfl
  have hblkW1 : ∀ (i : ι), blkW i (⟨1, by have := hinb i; omega⟩ : Fin ((Θb i).dim 0)) = z (cd i) :=
    fun i => rfl
  have hnextC0 : ∀ (s : Fin N → ℝ) (i : ι), nextC s i (a i 0) = blkOut i 0 := by
    intro s i
    show (if a i 0 = a i 0 then blkOut i 0
      else if a i 0 = a i 1 then blkOut i 1 else max (s (a i 0)) 0) = blkOut i 0
    rw [if_pos rfl]
  have hnextC1 : ∀ (s : Fin N → ℝ) (i : ι), nextC s i (a i 1) = blkOut i 1 := by
    intro s i
    show (if a i 1 = a i 0 then blkOut i 0
      else if a i 1 = a i 1 then blkOut i 1 else max (s (a i 1)) 0) = blkOut i 1
    rw [if_neg (fun hh => ha i hh.symm), if_pos rfl]
  have hnextCns : ∀ (s : Fin N → ℝ) (i : ι) (q : Fin N), (∀ γ : Fin 2, q ≠ a i γ) →
      nextC s i q = max (s q) 0 := by
    intro s i q hq
    show (if q = a i 0 then blkOut i 0
      else if q = a i 1 then blkOut i 1 else max (s q) 0) = max (s q) 0
    rw [if_neg (hq 0), if_neg (hq 1)]
  have hnextCnn : ∀ (s : Fin N → ℝ) (i : ι) (q : Fin N), 0 ≤ nextC s i q := by
    intro s i q
    show 0 ≤ (if q = a i 0 then blkOut i 0
      else if q = a i 1 then blkOut i 1 else max (s q) 0)
    split_ifs with h1 h2
    · exact hbn i 0
    · exact hbn i 1
    · exact le_max_right (s q) 0
  have hINVprop : ∀ (s : Fin N → ℝ) (i : ι),
      (∀ q : Fin N, (∀ (j : ι) (γ : Fin 2), q ≠ a j γ) → max (s q) 0 = z q) →
      ∀ q : Fin N, (∀ (j : ι) (γ : Fin 2), q ≠ a j γ) → max (nextC s i q) 0 = z q := by
    intro s i hs q hq
    rw [hnextCns s i q (fun γ => hq i γ), max_assoc, max_self]
    exact hs q hq
  have hYfin : ∀ (r : ℕ) (hr : r < N),
      Y (deepth + 1) r = evalAux Θ (deepth + 1) X ⟨r, by rw [hout]; exact hr⟩ := by
    intro r hr
    show (if h : r < Θ.dim (deepth + 1) then evalAux Θ (deepth + 1) X ⟨r, h⟩ else 0) = _
    rw [dif_pos (by rw [hout]; exact hr)]
  have hfin1 : ∀ (q : Fin N), Θ.eval X (Fin.cast hout.symm q) = Y (deepth + 1) q.val := by
    intro q
    show evalAux Θ (Θ.depth + 1) X (Fin.cast hout.symm q) = Y (deepth + 1) q.val
    have he : (Fin.cast hout.symm q : Fin (Θ.dim (Θ.depth + 1))) =
        ⟨q.val, by rw [hout]; exact q.isLt⟩ := Fin.ext (by rw [hcast_val])
    rw [he, ← hYfin q.val q.isLt]
  have hblkOutEv : ∀ (i : ι) (c : Fin 5), (hc : (c : ℕ) < (Θb i).dim ((Θb i).depth + 1)) →
      blkOut i ⟨c.val, by have h1 := houtb i; have h2 := c.isLt; omega⟩ =
        (evalAux (Θb i) ((Θb i).depth + 1) (blkW i)) ⟨c.val, hc⟩ := by
    intro i c hc
    show (Θb i).eval (blkW i)
      (Fin.cast (houtb i).symm
        ⟨c.val, by have h1 := houtb i; have h2 := c.isLt; omega⟩) = _
    have he : (Fin.cast (houtb i).symm
          ⟨c.val, by have h1 := houtb i; have h2 := c.isLt; omega⟩ :
        Fin ((Θb i).dim ((Θb i).depth + 1))) = ⟨c.val, hc⟩ := Fin.ext (by rw [hcast_val])
    rw [he]
    rfl
  have hreadout : ∀ (i : ι) (s : Fin N → ℝ) (c : Fin 5),
      (hc : (c : ℕ) < (Θb i).dim ((Θb i).depth + 1)) →
      (∑ q : Fin (N + 3), brow i (Θb i).depth (posv i c) q.val * TMv i (Θb i).depth s q.val)
        + bbia i (Θb i).depth (posv i c)
      = (evalAux (Θb i) ((Θb i).depth + 1) (blkW i)) ⟨c.val, hc⟩ := by
    intro i s c hc
    have hmle : (Θb i).depth ≤ (Θb i).depth + 1 := by omega
    have hs : (∑ q : Fin (N + 3), brow i (Θb i).depth (posv i c) q.val *
          TMv i (Θb i).depth s q.val)
        = ∑ c' : Fin 5, (if h : (c' : ℕ) < (Θb i).dim (Θb i).depth then
            (Θb i).weight (Θb i).depth ⟨c.val, hc⟩ ⟨c'.val, h⟩ *
              (evalAux (Θb i) (Θb i).depth (blkW i)) ⟨c'.val, h⟩ else 0) := by
      rw [himage (pve i) (fun q => brow i (Θb i).depth (posv i c) q * TMv i (Θb i).depth s q)
        (by
          intro q hq
          cases hq5 : ndec i q.val with
          | none =>
            show brow i (Θb i).depth (posv i c) q.val * TMv i (Θb i).depth s q.val = 0
            rw [hbrow0 i (Θb i).depth (posv i c) q.val hq5, zero_mul]
          | some c' =>
            exact absurd (Fin.ext (by simpa using hndec_sound i q.val c' hq5)) (hq c'))]
      apply Finset.sum_congr rfl
      intro c' _
      have hpv : ((pve i c' : Fin (N + 3)) : ℕ) = posv i c' := rfl
      rw [hpv]
      show (match ndec i (posv i c), ndec i (posv i c') with
        | some c₀', some c'' => if h : (c₀' : ℕ) < (Θb i).dim ((Θb i).depth + 1) then
            (if h2 : (c'' : ℕ) < (Θb i).dim (Θb i).depth then
              (Θb i).weight (Θb i).depth ⟨c₀'.val, h⟩ ⟨c''.val, h2⟩ else 0) else 0
        | _, _ => 0) * (match ndec i (posv i c') with
        | some c'' => (if h : (c'' : ℕ) < (Θb i).dim (Θb i).depth then
            (evalAux (Θb i) (Θb i).depth (blkW i)) ⟨c''.val, h⟩ else 0)
        | none => (if h : posv i c' < N then max (s ⟨posv i c', h⟩) 0 else 0)) =
        (if h : (c' : ℕ) < (Θb i).dim (Θb i).depth then
          (Θb i).weight (Θb i).depth ⟨c.val, hc⟩ ⟨c'.val, h⟩ *
            (evalAux (Θb i) (Θb i).depth (blkW i)) ⟨c'.val, h⟩ else 0)
      rw [hndec_pv i c, hndec_pv i c']
      by_cases h2 : (c' : ℕ) < (Θb i).dim (Θb i).depth
      · simp only [dif_pos hc, dif_pos h2]
      · simp only [dif_pos hc, dif_neg h2, zero_mul]
    have hs2 : (∑ c' : Fin 5, (if h : (c' : ℕ) < (Θb i).dim (Θb i).depth then
          (Θb i).weight (Θb i).depth ⟨c.val, hc⟩ ⟨c'.val, h⟩ *
            (evalAux (Θb i) (Θb i).depth (blkW i)) ⟨c'.val, h⟩ else 0))
        = ∑ c' : Fin ((Θb i).dim (Θb i).depth),
            (Θb i).weight (Θb i).depth ⟨c.val, hc⟩ c' *
              (evalAux (Θb i) (Θb i).depth (blkW i)) c' := by
      rw [himage (⟨fun c' => ⟨c'.val, by have hw := hwidth i (Θb i).depth hmle; omega⟩,
          fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy)⟩ :
            Fin ((Θb i).dim (Θb i).depth) ↪ Fin 5)
        (fun c' => if h : (c' : ℕ) < (Θb i).dim (Θb i).depth then
          (Θb i).weight (Θb i).depth ⟨c.val, hc⟩ ⟨c'.val, h⟩ *
            (evalAux (Θb i) (Θb i).depth (blkW i)) ⟨c'.val, h⟩ else 0) ?_]
      · apply Finset.sum_congr rfl
        intro c' _
        have hlt : (↑((⟨fun c' => ⟨c'.val, by have hw := hwidth i (Θb i).depth hmle; omega⟩,
            fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy)⟩ :
              Fin ((Θb i).dim (Θb i).depth) ↪ Fin 5) c')) < (Θb i).dim (Θb i).depth := c'.isLt
        rw [dif_pos hlt]
        simp
      · intro c' hc'
        have hnc : ¬((c' : ℕ) < (Θb i).dim (Θb i).depth) := by
          intro h
          exact hc' ⟨c'.val, h⟩ (Fin.ext rfl)
        simp only [dif_neg hnc]
    have hbB : bbia i (Θb i).depth (posv i c) =
        (Θb i).bias (Θb i).depth ⟨c.val, hc⟩ := by
      show (match ndec i (posv i c) with
        | some c' => if h : (c' : ℕ) < (Θb i).dim ((Θb i).depth + 1) then
            (Θb i).bias (Θb i).depth ⟨c'.val, h⟩ else 0
        | none => 0) = (Θb i).bias (Θb i).depth ⟨c.val, hc⟩
      rw [hndec_pv i c]
      exact dif_pos hc
    have hnev : (evalAux (Θb i) ((Θb i).depth + 1) (blkW i)) ⟨c.val, hc⟩ =
        (∑ c' : Fin ((Θb i).dim (Θb i).depth),
            (Θb i).weight (Θb i).depth ⟨c.val, hc⟩ c' *
              (evalAux (Θb i) (Θb i).depth (blkW i)) c')
          + (Θb i).bias (Θb i).depth ⟨c.val, hc⟩ := by
      show (if (Θb i).depth < (Θb i).depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
        ((∑ c' : Fin ((Θb i).dim (Θb i).depth),
            (Θb i).weight (Θb i).depth ⟨c.val, hc⟩ c' *
              (evalAux (Θb i) (Θb i).depth (blkW i)) c')
          + (Θb i).bias (Θb i).depth ⟨c.val, hc⟩) = _
      rw [if_neg (by omega)]
    rw [hs, hs2, hbB, hnev]
  have hfinRow_none : ∀ (i : ι) (q c : ℕ), ndec i q = none → finRow i q c = idW q c := by
    intro i q c hq
    show (if ndec i q = some 0 then brow i (Θb i).depth q c
      else if ndec i q = some 1 then brow i (Θb i).depth q c else idW q c) = idW q c
    split_ifs with h1 h2 <;>
      (first | rfl | exact absurd (h1.symm.trans hq) (by simp) | exact absurd (h2.symm.trans hq) (by simp))
  have hfinBias_none : ∀ (i : ι) (q : ℕ), ndec i q = none → finBias i q = 0 := by
    intro i q hq
    show (if ndec i q = some 0 then bbia i (Θb i).depth q
      else if ndec i q = some 1 then bbia i (Θb i).depth q else 0) = 0
    split_ifs with h1 h2 <;>
      (first | rfl | exact absurd (h1.symm.trans hq) (by simp) | exact absurd (h2.symm.trans hq) (by simp))
  have hfinRow_01 : ∀ (i : ι) (q c : ℕ), (ndec i q = some 0 ∨ ndec i q = some 1) →
      finRow i q c = brow i (Θb i).depth q c := by
    intro i q c hq
    show (if ndec i q = some 0 then brow i (Θb i).depth q c
      else if ndec i q = some 1 then brow i (Θb i).depth q c else idW q c) =
      brow i (Θb i).depth q c
    rcases hq with hq | hq
    · split_ifs with h1 h2 <;> (first | rfl | exact absurd hq h1 | exact absurd hq h2)
    · split_ifs with h1 h2 <;> (first | rfl | exact absurd hq h2 | exact absurd hq h1)
  have hfinBias_01 : ∀ (i : ι) (q : ℕ), (ndec i q = some 0 ∨ ndec i q = some 1) →
      finBias i q = bbia i (Θb i).depth q := by
    intro i q hq
    show (if ndec i q = some 0 then bbia i (Θb i).depth q
      else if ndec i q = some 1 then bbia i (Θb i).depth q else 0) =
      bbia i (Θb i).depth q
    rcases hq with hq | hq
    · split_ifs with h1 h2 <;> (first | rfl | exact absurd hq h1 | exact absurd hq h2)
    · split_ifs with h1 h2 <;> (first | rfl | exact absurd hq h2 | exact absurd hq h1)
  have htrow_rd : ∀ (i i' : ι) (q c : ℕ), (ndec i q = some 0 ∨ ndec i q = some 1) →
      trow i i' q c = brow i (Θb i).depth q c := by
    intro i i' q c hq
    show (if ndec i q = some 0 then brow i (Θb i).depth q c
      else if ndec i q = some 1 then brow i (Θb i).depth q c
      else if ndec i' q = none then idW q c else expRow i' q c) = brow i (Θb i).depth q c
    rcases hq with hq | hq
    · split_ifs with h1 h2 h3 <;> (first | rfl | exact absurd hq h1 | exact absurd hq h2)
    · split_ifs with h1 h2 h3 <;> (first | rfl | exact absurd hq h2 | exact absurd hq h1)
  have htbia_rd : ∀ (i i' : ι) (q : ℕ), (ndec i q = some 0 ∨ ndec i q = some 1) →
      tbia i i' q = bbia i (Θb i).depth q := by
    intro i i' q hq
    show (if ndec i q = some 0 then bbia i (Θb i).depth q
      else if ndec i q = some 1 then bbia i (Θb i).depth q else bbia i' 0 q) =
      bbia i (Θb i).depth q
    rcases hq with hq | hq
    · split_ifs with h1 h2 <;> (first | rfl | exact absurd hq h1 | exact absurd hq h2)
    · split_ifs with h1 h2 <;> (first | rfl | exact absurd hq h2 | exact absurd hq h1)
  have htrow_c : ∀ (i i' : ι) (q c : ℕ), ndec i q ≠ some 0 → ndec i q ≠ some 1 →
      ndec i' q = none → trow i i' q c = idW q c := by
    intro i i' q c h0 h1 h2
    show (if ndec i q = some 0 then brow i (Θb i).depth q c
      else if ndec i q = some 1 then brow i (Θb i).depth q c
      else if ndec i' q = none then idW q c else expRow i' q c) = idW q c
    rw [if_neg h0, if_neg h1, if_pos h2]
  have htrow_e : ∀ (i i' : ι) (q c : ℕ), ndec i q ≠ some 0 → ndec i q ≠ some 1 →
      ndec i' q ≠ none → trow i i' q c = expRow i' q c := by
    intro i i' q c h0 h1 h2
    show (if ndec i q = some 0 then brow i (Θb i).depth q c
      else if ndec i q = some 1 then brow i (Θb i).depth q c
      else if ndec i' q = none then idW q c else expRow i' q c) = expRow i' q c
    rw [if_neg h0, if_neg h1, if_neg h2]
  have htbia_e : ∀ (i i' : ι) (q : ℕ), ndec i q ≠ some 0 → ndec i q ≠ some 1 →
      tbia i i' q = bbia i' 0 q := by
    intro i i' q h0 h1
    show (if ndec i q = some 0 then bbia i (Θb i).depth q
      else if ndec i q = some 1 then bbia i (Θb i).depth q else bbia i' 0 q) = bbia i' 0 q
    rw [if_neg h0, if_neg h1]
  have hposv0 : ∀ (i : ι), posv i 0 = ((a i 0 : Fin N) : ℕ) := by
    intro i
    simp [posv]
  have hposv1 : ∀ (i : ι), posv i 1 = ((a i 1 : Fin N) : ℕ) := by
    intro i
    simp [posv]
  have hposvγ : ∀ (i : ι) (γ : Fin 2), posv i ⟨(γ : ℕ), by omega⟩ = ((a i γ : Fin N) : ℕ) := by
    intro i γ
    fin_cases γ <;> simp [posv]
  have hstepF : ∀ (i : ι) (s : Fin N → ℝ),
      (0 < deepth) →
      (∀ r c, sch L deepth r c = finRow i r c) →
      (∀ r, scb L deepth r = finBias i r) →
      (∀ r : Fin (N + 3), Y deepth r = TMv i (D i) s r) →
      ∀ r : Fin (N + 3),
        Y (deepth + 1) r = (if h : r.val < N then max (nextC s i ⟨r.val, h⟩) 0 else 0) := by
    intro i s hd0 hR hB hT r
    have hdd : Θ.dim deepth = N + 3 := hdim_mid deepth (by omega) le_rfl
    by_cases hN : r.val < N
    · rw [dif_pos hN]
      have hlt : r.val < Θ.dim (deepth + 1) := by rw [hout]; exact hN
      rw [hYfin r.val hN]
      have hnr : ¬ (deepth < Θ.depth) := by
        show ¬ (deepth < deepth)
        omega
      have hval : evalAux Θ (deepth + 1) X ⟨r.val, hlt⟩ =
          (∑ q : Fin (Θ.dim deepth), Θ.weight deepth ⟨r.val, hlt⟩ q * evalAux Θ deepth X q)
            + Θ.bias deepth ⟨r.val, hlt⟩ := by
        show (if deepth < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          ((∑ q : Fin (Θ.dim deepth), Θ.weight deepth ⟨r.val, hlt⟩ q * evalAux Θ deepth X q)
            + Θ.bias deepth ⟨r.val, hlt⟩) = _
        rw [if_neg hnr]
      rw [hval]
      have hE : ∀ q : Fin (Θ.dim deepth), evalAux Θ deepth X q = TMv i (D i) s q.val := by
        intro q
        have hq : Y deepth q.val = evalAux Θ deepth X q := by
          show (if h : q.val < Θ.dim deepth then evalAux Θ deepth X ⟨q.val, h⟩ else 0) = _
          rw [dif_pos q.isLt]
        have hq3 : q.val < N + 3 := lt_of_lt_of_le q.isLt (le_of_eq hdd)
        rw [← hq]
        exact hT ⟨q.val, hq3⟩
      have hbB : Θ.bias deepth ⟨r.val, hlt⟩ = finBias i r.val := hB r.val
      have hW : ∀ q : Fin (Θ.dim deepth),
          Θ.weight deepth ⟨r.val, hlt⟩ q = finRow i r.val q.val := by
        intro q
        exact hR r.val q.val
      have hfin : (∑ q : Fin (Θ.dim deepth),
            Θ.weight deepth ⟨r.val, hlt⟩ q * evalAux Θ deepth X q)
          = ∑ q : Fin (N + 3), finRow i r.val q.val * TMv i (D i) s q.val := by
        rw [Finset.sum_congr rfl (fun q (_ : q ∈ Finset.univ) => by rw [hW q, hE q])]
        exact hcin (Θ.dim deepth) hdd (fun c => finRow i r.val c * TMv i (D i) s c)
      rw [hfin, hbB]
      cases hnd : ndec i r.val with
      | none =>
        have hR1 : ∀ q, finRow i r.val q = idW r.val q := fun q => hfinRow_none i r.val q hnd
        have hB1 : finBias i r.val = 0 := hfinBias_none i r.val hnd
        have hsl : (∑ q : Fin (N + 3), finRow i r.val q.val * TMv i (D i) s q.val)
            = TMv i (D i) s r.val := by
          have h1 : (∑ q : Fin (N + 3), finRow i r.val q.val * TMv i (D i) s q.val)
              = ∑ q : Fin (N + 3),
                  (if r.val = (q : ℕ) then (1 : ℝ) else 0) * TMv i (D i) s q.val := by
            apply Finset.sum_congr rfl
            intro q _
            rw [hR1 q.val]
          rw [h1, hsingle r (fun q' : Fin (N + 3) =>
              (if r.val = (q' : ℕ) then (1 : ℝ) else 0) * TMv i (D i) s q') (by
            intro q' hq'
            have hne : r.val ≠ (q' : ℕ) := fun hh => hq' (Fin.ext hh.symm)
            show (if r.val = (q' : ℕ) then (1 : ℝ) else 0) * TMv i (D i) s q'.val = 0
            rw [if_neg hne, zero_mul]), if_pos rfl, one_mul]
        rw [hsl, hB1, add_zero]
        have hne : ∀ γ : Fin 2, (⟨r.val, hN⟩ : Fin N) ≠ a i γ := by
          intro γ hγ
          have h1 : r.val = ((a i γ : Fin N) : ℕ) := congrArg (fun t : Fin N => (t : ℕ)) hγ
          have hpv : posv i ⟨(γ : ℕ), by omega⟩ = r.val := by
            rw [hposvγ i γ, ← h1]
          have h2 := hndec_pv i ⟨(γ : ℕ), by omega⟩
          rw [hpv, hnd] at h2
          exact absurd h2 (by simp)
        rw [hnextCns s i ⟨r.val, hN⟩ hne, hTMvN i (D i) s r.val hnd hN,
          max_assoc, max_self]
      | some c₀ =>
        have hpv : posv i c₀ = r.val := hndec_sound i r.val c₀ hnd
        have hc01 : c₀ = 0 ∨ c₀ = 1 := by
          have h5 : (c₀ : ℕ) < 5 := c₀.isLt
          rcases Nat.lt_or_ge (c₀ : ℕ) 2 with h2 | h2
          · have h3 : (c₀ : ℕ) = 0 ∨ (c₀ : ℕ) = 1 := by omega
            rcases h3 with h3 | h3
            · exact Or.inl (Fin.ext h3)
            · exact Or.inr (Fin.ext (by omega))
          · exfalso
            have h3 : (c₀ : ℕ) = 2 ∨ (c₀ : ℕ) = 3 ∨ (c₀ : ℕ) = 4 := by omega
            rcases h3 with h3 | h3 | h3
            · have hp : posv i c₀ = N := by
                show (if (c₀ : ℕ) = 0 then ((a i 0 : Fin N) : ℕ)
                  else if (c₀ : ℕ) = 1 then ((a i 1 : Fin N) : ℕ)
                  else if (c₀ : ℕ) = 2 then N
                  else if (c₀ : ℕ) = 3 then N + 1 else N + 2) = N
                rw [if_neg (by omega), if_neg (by omega), if_pos h3]
              omega
            · have hp : posv i c₀ = N + 1 := by
                show (if (c₀ : ℕ) = 0 then ((a i 0 : Fin N) : ℕ)
                  else if (c₀ : ℕ) = 1 then ((a i 1 : Fin N) : ℕ)
                  else if (c₀ : ℕ) = 2 then N
                  else if (c₀ : ℕ) = 3 then N + 1 else N + 2) = N + 1
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h3]
              omega
            · have hp : posv i c₀ = N + 2 := by
                show (if (c₀ : ℕ) = 0 then ((a i 0 : Fin N) : ℕ)
                  else if (c₀ : ℕ) = 1 then ((a i 1 : Fin N) : ℕ)
                  else if (c₀ : ℕ) = 2 then N
                  else if (c₀ : ℕ) = 3 then N + 1 else N + 2) = N + 2
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              omega
        rcases hc01 with hc0 | hc0
        · subst hc0
          have hR1 : ∀ q, finRow i r.val q = brow i (Θb i).depth r.val q :=
            fun q => hfinRow_01 i r.val q (Or.inl hnd)
          have hB1 : finBias i r.val = bbia i (Θb i).depth r.val :=
            hfinBias_01 i r.val (Or.inl hnd)
          rw [hB1]
          have hsum : (∑ q : Fin (N + 3), finRow i r.val q.val * TMv i (D i) s q.val)
              = ∑ q : Fin (N + 3),
                  brow i (Θb i).depth (posv i 0) q.val * TMv i (D i) s q.val := by
            apply Finset.sum_congr rfl
            intro q _
            rw [hR1 q.val, ← hpv]
          rw [hsum]
          have hc5 : ((0 : Fin 5) : ℕ) < (Θb i).dim ((Θb i).depth + 1) := by
            rw [houtb i]
            simp
          have hr8 : (∑ q : Fin (N + 3),
                brow i (Θb i).depth (posv i 0) q.val * TMv i (D i) s q.val)
              + bbia i (Θb i).depth r.val
              = (Θb i).evalAux ((Θb i).depth + 1) (blkW i) ⟨(0 : Fin 5).val, hc5⟩ := by
            have hbias : bbia i (Θb i).depth r.val = bbia i (Θb i).depth (posv i 0) := by
              rw [← hpv]
            rw [hbias]
            exact hreadout i s 0 hc5
          rw [hr8]
          rw [← hblkOutEv i 0 hc5]
          have hr : (⟨r.val, hN⟩ : Fin N) = a i 0 := by
            apply Fin.ext
            rw [hposv0 i] at hpv
            exact hpv.symm
          rw [hr, hnextC0]
          exact (le_antisymm (max_le le_rfl (hbn i 0)) (le_max_left _ 0)).symm
        · subst hc0
          have hR1 : ∀ q, finRow i r.val q = brow i (Θb i).depth r.val q :=
            fun q => hfinRow_01 i r.val q (Or.inr hnd)
          have hB1 : finBias i r.val = bbia i (Θb i).depth r.val :=
            hfinBias_01 i r.val (Or.inr hnd)
          rw [hB1]
          have hsum : (∑ q : Fin (N + 3), finRow i r.val q.val * TMv i (D i) s q.val)
              = ∑ q : Fin (N + 3),
                  brow i (Θb i).depth (posv i 1) q.val * TMv i (D i) s q.val := by
            apply Finset.sum_congr rfl
            intro q _
            rw [hR1 q.val, ← hpv]
          rw [hsum]
          have hc5 : ((1 : Fin 5) : ℕ) < (Θb i).dim ((Θb i).depth + 1) := by
            rw [houtb i]
            simp
          have hr8 : (∑ q : Fin (N + 3),
                brow i (Θb i).depth (posv i 1) q.val * TMv i (D i) s q.val)
              + bbia i (Θb i).depth r.val
              = (Θb i).evalAux ((Θb i).depth + 1) (blkW i) ⟨(1 : Fin 5).val, hc5⟩ := by
            have hbias : bbia i (Θb i).depth r.val = bbia i (Θb i).depth (posv i 1) := by
              rw [← hpv]
            rw [hbias]
            exact hreadout i s 1 hc5
          rw [hr8]
          rw [← hblkOutEv i 1 hc5]
          have hr : (⟨r.val, hN⟩ : Fin N) = a i 1 := by
            apply Fin.ext
            rw [hposv1 i] at hpv
            exact hpv.symm
          rw [hr, hnextC1]
          exact (le_antisymm (max_le le_rfl (hbn i 1)) (le_max_left _ 0)).symm
    · rw [dif_neg hN]
      show (if h : r.val < Θ.dim (deepth + 1) then evalAux Θ (deepth + 1) X ⟨r.val, h⟩ else 0) = 0
      rw [dif_neg (show ¬ (r.val < Θ.dim (deepth + 1)) by rw [hout]; exact hN)]
  have hcdnone : ∀ (i j : ι), ndec i (cd j).val = none := by
    intro i j
    by_cases h : ∃ c : Fin 5, posv i c = (cd j).val
    · exfalso
      obtain ⟨c, hc⟩ := h
      have hcv : ((cd j : Fin N) : ℕ) < N := (cd j).isLt
      fin_cases c
      · simp [posv] at hc
        exact hcd j i 0 (Fin.ext hc).symm
      · simp [posv] at hc
        exact hcd j i 1 (Fin.ext hc).symm
      · simp [posv] at hc; omega
      · simp [posv] at hc; omega
      · simp [posv] at hc; omega
    · show (if h : ∃ c : Fin 5, posv i c = (cd j).val then some (Classical.choose h) else none) = none
      rw [dif_neg h]
  have hdisjnone : ∀ (i j : ι), i ≠ j → ∀ γ : Fin 2, ndec j (a i γ).val = none := by
    intro i j hne γ
    by_cases h : ∃ c : Fin 5, posv j c = (a i γ).val
    · exfalso
      obtain ⟨c, hc⟩ := h
      have hlv : ((a i γ : Fin N) : ℕ) < N := (a i γ).isLt
      fin_cases c
      · simp [posv] at hc
        exact hdisj i j hne γ 0 (Fin.ext hc).symm
      · simp [posv] at hc
        exact hdisj i j hne γ 1 (Fin.ext hc).symm
      · simp [posv] at hc; omega
      · simp [posv] at hc; omega
      · simp [posv] at hc; omega
    · show (if h : ∃ c : Fin 5, posv j c = (a i γ).val then some (Classical.choose h) else none) = none
      rw [dif_neg h]

  have hstepR : ∀ (i i' : ι) (s : Fin N → ℝ) (k : ℕ),
      (i ≠ i') → (1 ≤ k) → (k < deepth) →
      (∀ r c, sch L k r c = trow i i' r c) →
      (∀ r, scb L k r = tbia i i' r) →
      (∀ r : Fin (N + 3), Y k r = TMv i (D i) s r) →
      (∀ q : Fin N, (∀ (j : ι) (γ : Fin 2), q ≠ a j γ) → max (s q) 0 = z q) →
      ∀ r : Fin (N + 3), Y (k + 1) r = TMv i' 1 (nextC s i) r.val := by
    intro i i' s k hne hk1 hk2 hR hB hY hs
    have hposv_ge2 : ∀ (j j' : ι) (c : Fin 5), 2 ≤ (c : ℕ) → posv j c = posv j' c := by
      intro j j' c hc
      show (if (c : ℕ) = 0 then ((a j 0 : Fin N) : ℕ)
          else if (c : ℕ) = 1 then ((a j 1 : Fin N) : ℕ)
          else if (c : ℕ) = 2 then N else if (c : ℕ) = 3 then N + 1 else N + 2)
        = (if (c : ℕ) = 0 then ((a j' 0 : Fin N) : ℕ)
          else if (c : ℕ) = 1 then ((a j' 1 : Fin N) : ℕ)
          else if (c : ℕ) = 2 then N else if (c : ℕ) = 3 then N + 1 else N + 2)
      rw [if_neg (show ¬((c : ℕ) = 0) by omega), if_neg (show ¬((c : ℕ) = 1) by omega),
        if_neg (show ¬((c : ℕ) = 0) by omega), if_neg (show ¬((c : ℕ) = 1) by omega)]

    refine hlayer k (trow i i') (tbia i i') (TMv i (D i) s) (TMv i' 1 (nextC s i))
      hk1 hk2 hR hB hY ?_
    intro r
    by_cases hAr : ndec i r.val = some 0 ∨ ndec i r.val = some 1
    · obtain ⟨c, hcnd, hc01⟩ : ∃ c : Fin 5, ndec i r.val = some c ∧ (c = 0 ∨ c = 1) := by
        rcases hAr with h | h
        · exact ⟨0, h, Or.inl rfl⟩
        · exact ⟨1, h, Or.inr rfl⟩
      have hpv : posv i c = r.val := hndec_sound i r.val c hcnd
      have hrN : r.val < N := by
        rcases hc01 with rfl | rfl
        · have h2 := (a i 0).isLt
          have h3 : posv i 0 = r.val := hpv
          rw [hposv0 i] at h3
          omega
        · have h2 := (a i 1).isLt
          have h3 : posv i 1 = r.val := hpv
          rw [hposv1 i] at h3
          omega
      have hnd' : ndec i' r.val = none := by
        rcases hc01 with rfl | rfl
        · have hv : r.val = ((a i 0 : Fin N) : ℕ) := hpv.symm.trans (hposv0 i)
          rw [hv]
          exact hdisjnone i i' hne 0
        · have hv : r.val = ((a i 1 : Fin N) : ℕ) := hpv.symm.trans (hposv1 i)
          rw [hv]
          exact hdisjnone i i' hne 1
      rw [hTMvN i' 1 (nextC s i) r.val hnd' hrN, htbia_rd i i' r.val hAr]
      have hsum : (∑ q : Fin (N + 3), trow i i' r.val q.val * TMv i (D i) s q.val)
          = ∑ q : Fin (N + 3), brow i (Θb i).depth (posv i c) q.val * TMv i (D i) s q.val := by
        apply Finset.sum_congr rfl
        intro q _
        rw [htrow_rd i i' r.val q.val hAr, ← hpv]
      rw [hsum]
      have hcw : (c : ℕ) < (Θb i).dim ((Θb i).depth + 1) := by
        have h1 := houtb i
        have h2 : (c : ℕ) < 2 := by
          rcases hc01 with rfl | rfl <;> simp
        omega
      have hr8 : (∑ q : Fin (N + 3),
            brow i (Θb i).depth (posv i c) q.val * TMv i (D i) s q.val)
          + bbia i (Θb i).depth r.val
          = (Θb i).evalAux ((Θb i).depth + 1) (blkW i) ⟨c.val, hcw⟩ := by
        have hbias : bbia i (Θb i).depth r.val = bbia i (Θb i).depth (posv i c) := by
          rw [hpv]
        rw [hbias]
        exact hreadout i s c hcw
      rw [hr8, ← hblkOutEv i c hcw]
      rcases hc01 with rfl | rfl
      · have hr0 : (⟨r.val, hrN⟩ : Fin N) = a i 0 := by
          apply Fin.ext
          rw [hposv0 i] at hpv
          exact hpv.symm
        rw [hr0, hnextC0]
        rfl
      · have hr1 : (⟨r.val, hrN⟩ : Fin N) = a i 1 := by
          apply Fin.ext
          rw [hposv1 i] at hpv
          exact hpv.symm
        rw [hr1, hnextC1]
        rfl
    · have h0 : ndec i r.val ≠ some 0 := fun h => hAr (Or.inl h)
      have h1 : ndec i r.val ≠ some 1 := fun h => hAr (Or.inr h)
      by_cases hB' : ndec i' r.val = none
      · have hnd : ndec i r.val = none := by
          by_contra hne
          obtain ⟨c, hc⟩ : ∃ c : Fin 5, ndec i r.val = some c := by
            cases h : ndec i r.val with
            | none => exact absurd h hne
            | some c => exact ⟨c, rfl⟩
          have hc2 : 2 ≤ (c : ℕ) := by
            rcases Nat.lt_or_ge (c : ℕ) 2 with h2 | h2
            · exfalso
              have h5 : (c : ℕ) < 5 := c.isLt
              have h3 : (c : ℕ) = 0 ∨ (c : ℕ) = 1 := by omega
              rcases h3 with h3 | h3
              · have hc0 : c = (0 : Fin 5) := Fin.ext (show (c : ℕ) = ((0 : Fin 5) : ℕ) from h3)
                rw [hc0] at hc
                exact h0 hc
              · have hc1 : c = (1 : Fin 5) := Fin.ext (show (c : ℕ) = ((1 : Fin 5) : ℕ) from h3)
                rw [hc1] at hc
                exact h1 hc
            · exact h2
          have hpv : posv i c = r.val := hndec_sound i r.val c hc
          have hpv' : posv i' c = r.val := by rw [← hposv_ge2 i i' c hc2, hpv]
          have h4 := hndec_pv i' c
          rw [hpv', hB'] at h4
          exact absurd h4 (by simp)
        have hrN : r.val < N := by
          have hq2 := hndec_pv i 2
          rw [hp2 i] at hq2
          have hq3 := hndec_pv i 3
          rw [hp3 i] at hq3
          have hq4 := hndec_pv i 4
          rw [hp4 i] at hq4
          rcases Nat.lt_or_ge r.val N with h | h
          · exact h
          · exfalso
            have h3 : r.val < N + 3 := r.isLt
            have h2 : r.val = N ∨ r.val = N + 1 ∨ r.val = N + 2 := by omega
            rcases h2 with h2 | h2 | h2
            · rw [h2] at hnd; rw [hq2] at hnd; exact absurd hnd (by simp)
            · rw [h2] at hnd; rw [hq3] at hnd; exact absurd hnd (by simp)
            · rw [h2] at hnd; rw [hq4] at hnd; exact absurd hnd (by simp)
        rw [hTMvN i' 1 (nextC s i) r.val hB' hrN, htbia_e i i' r.val h0 h1]
        have hb0 : bbia i' 0 r.val = 0 := by
          show (match ndec i' r.val with
            | some c₀ => if h : (c₀ : ℕ) < (Θb i').dim (0 + 1) then (Θb i').bias 0 ⟨c₀.val, h⟩ else 0
            | none => 0) = 0
          rw [hB']
        rw [hb0, add_zero]
        have hsum : (∑ q : Fin (N + 3), trow i i' r.val q.val * TMv i (D i) s q.val)
            = TMv i (D i) s r.val := by
          have h1' : (∑ q : Fin (N + 3), trow i i' r.val q.val * TMv i (D i) s q.val)
              = ∑ q : Fin (N + 3),
                  (if r.val = (q : ℕ) then (1 : ℝ) else 0) * TMv i (D i) s q.val := by
            apply Finset.sum_congr rfl
            intro q _
            rw [htrow_c i i' r.val q.val h0 h1 hB']
          rw [h1', hsingle r (fun q' : Fin (N + 3) =>
              (if r.val = (q' : ℕ) then (1 : ℝ) else 0) * TMv i (D i) s q') (by
            intro q' hq'
            have hne2 : r.val ≠ (q' : ℕ) := fun hh => hq' (Fin.ext hh.symm)
            show (if r.val = (q' : ℕ) then (1 : ℝ) else 0) * TMv i (D i) s q'.val = 0
            rw [if_neg hne2, zero_mul]), if_pos rfl, one_mul]
        rw [hsum, hTMvN i (D i) s r.val hnd hrN]
        have hne2 : ∀ γ : Fin 2, (⟨r.val, hrN⟩ : Fin N) ≠ a i γ := by
          intro γ hγ
          have h2 : r.val = ((a i γ : Fin N) : ℕ) := congrArg (fun t : Fin N => (t : ℕ)) hγ
          have hpv : posv i ⟨(γ : ℕ), by omega⟩ = r.val := by
            rw [hposvγ i γ, ← h2]
          have h3 := hndec_pv i ⟨(γ : ℕ), by omega⟩
          rw [hpv, hnd] at h3
          exact absurd h3 (by simp)
        rw [hnextCns s i ⟨r.val, hrN⟩ hne2, max_assoc, max_self]
      · obtain ⟨c', hc'nd⟩ : ∃ c' : Fin 5, ndec i' r.val = some c' := by
          cases h : ndec i' r.val with
          | none => exact absurd h hB'
          | some c' => exact ⟨c', rfl⟩
        have hpv' : posv i' c' = r.val := hndec_sound i' r.val c' hc'nd
        have hbT : TMv i' 1 (nextC s i) r.val =
            (if h : (c' : ℕ) < (Θb i').dim 1 then (evalAux (Θb i') 1 (blkW i')) ⟨c'.val, h⟩ else 0) := by
          show (match ndec i' r.val with
            | some c₀ => (if h : (c₀ : ℕ) < (Θb i').dim 1 then
                (evalAux (Θb i') 1 (blkW i')) ⟨c₀.val, h⟩ else 0)
            | none => (if h : r.val < N then max (nextC s i ⟨r.val, h⟩) 0 else 0)) = _
          rw [hc'nd]
        have hcol : ∀ q : Fin (N + 3), expRow i' r.val q.val * TMv i (D i) s q.val
            = (if h : (c' : ℕ) < (Θb i').dim 1 then
                (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                  (Θb i').weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i'; omega⟩ else 0) else 0)
              * TMv i (D i) s q.val := by
          intro q
          show (match ndec i' r.val with
            | some c₀ => (if h : (c₀ : ℕ) < (Θb i').dim 1 then
                (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                  (Θb i').weight 0 ⟨c₀.val, h⟩ ⟨1, by have := hinb i'; omega⟩ else 0) else 0)
            | none => idW r.val q.val) * TMv i (D i) s q.val = _
          rw [hc'nd]
        rw [htbia_e i i' r.val h0 h1]
        have hsum : (∑ q : Fin (N + 3), trow i i' r.val q.val * TMv i (D i) s q.val)
            = ∑ q : Fin (N + 3), expRow i' r.val q.val * TMv i (D i) s q.val := by
          apply Finset.sum_congr rfl
          intro q _
          rw [htrow_e i i' r.val q.val h0 h1 hB']
        rw [hsum, Finset.sum_congr rfl (fun q (_ : q ∈ Finset.univ) => hcol q), hbT]
        have hzz : TMv i (D i) s ((cd i').val) = z (cd i') := by
          have hcn : ndec i ((cd i').val) = none := hcdnone i i'
          have hcl : ((cd i').val) < N := (cd i').isLt
          rw [hTMvN i (D i) s ((cd i').val) hcn hcl]
          exact hs ⟨(cd i').val, hcl⟩ (fun j γ => hcd i' j γ)
        by_cases hcd1 : (c' : ℕ) < (Θb i').dim 1
        · rw [dif_pos hcd1]
          have hcollapse : (∑ q : Fin (N + 3),
                (if h : (c' : ℕ) < (Θb i').dim 1 then
                  (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                    (Θb i').weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i'; omega⟩ else 0) else 0)
                * TMv i (D i) s q.val)
              = (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩
                  * TMv i (D i) s ((cd i').val) := by
            have hcol2 : ∀ q : Fin (N + 3),
                (if h : (c' : ℕ) < (Θb i').dim 1 then
                  (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                    (Θb i').weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i'; omega⟩ else 0) else 0)
                  * TMv i (D i) s q.val
                = (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                    (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ else 0)
                  * TMv i (D i) s q.val := by
              intro q
              rw [dif_pos hcd1]
            rw [show (∑ q : Fin (N + 3),
                  (if h : (c' : ℕ) < (Θb i').dim 1 then
                    (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                      (Θb i').weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i'; omega⟩ else 0) else 0)
                  * TMv i (D i) s q.val)
                = ∑ q : Fin (N + 3),
                  (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                    (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ else 0)
                  * TMv i (D i) s q.val from Finset.sum_congr rfl (fun q _ => hcol2 q)]
            rw [hsingle (⟨(cd i').val, by have h := (cd i').isLt; omega⟩ : Fin (N + 3))
              (fun q : Fin (N + 3) => (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ else 0)
                * TMv i (D i) s q.val) (by
                intro q hq
                have hne3 : (q : ℕ) ≠ ((cd i' : Fin N) : ℕ) := fun hh => hq (Fin.ext hh)
                show (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                  (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ else 0)
                  * TMv i (D i) s q.val = 0
                rw [if_neg hne3, zero_mul]), if_pos rfl]
          rw [hcollapse]
          have hev : (evalAux (Θb i') 1 (blkW i')) ⟨c'.val, hcd1⟩ =
              max ((Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ * z (cd i')
                + (Θb i').bias 0 ⟨c'.val, hcd1⟩) 0 := by
            show (if 0 < (Θb i').depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin ((Θb i').dim 0), (Θb i').weight 0 ⟨c'.val, hcd1⟩ q * blkW i' q)
                + (Θb i').bias 0 ⟨c'.val, hcd1⟩) = _
            rw [if_pos (hdepth i')]
            have hsum2 : (∑ q : Fin ((Θb i').dim 0),
                  (Θb i').weight 0 ⟨c'.val, hcd1⟩ q * blkW i' q)
                = (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ * z (cd i') := by
              calc (∑ q : Fin ((Θb i').dim 0), (Θb i').weight 0 ⟨c'.val, hcd1⟩ q * blkW i' q)
                  = (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ *
                      blkW i' ⟨1, by have := hinb i'; omega⟩ :=
                    hsingle ⟨1, by have := hinb i'; omega⟩
                      (fun q => (Θb i').weight 0 ⟨c'.val, hcd1⟩ q * blkW i' q) (by
                        intro q hq
                        have hq2 : (q : ℕ) = 0 := by
                          have hlt : (q : ℕ) < 2 := by rw [← hinb i']; exact q.isLt
                          have hne3 : (q : ℕ) ≠ 1 := fun hh => hq (Fin.ext hh)
                          omega
                        show (Θb i').weight 0 ⟨c'.val, hcd1⟩ q * blkW i' q = 0
                        rw [show blkW i' q = 0 from by
                          show (if (q : ℕ) = 0 then 0 else z (cd i')) = 0
                          rw [if_pos hq2]]
                        rw [mul_zero])
                _ = (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ * z (cd i') := by
                    rw [hblkW1 i']
            rw [hsum2]
          rw [hev]
          have hbB : bbia i' 0 r.val = (Θb i').bias 0 ⟨c'.val, hcd1⟩ := by
            show (match ndec i' r.val with
              | some c₀ => if h : (c₀ : ℕ) < (Θb i').dim (0 + 1) then
                  (Θb i').bias 0 ⟨c₀.val, h⟩ else 0
              | none => 0) = (Θb i').bias 0 ⟨c'.val, hcd1⟩
            rw [hc'nd]
            exact dif_pos hcd1
          rw [hzz, hbB]
        · rw [dif_neg hcd1]
          have hbB : bbia i' 0 r.val = 0 := by
            show (match ndec i' r.val with
              | some c₀ => if h : (c₀ : ℕ) < (Θb i').dim (0 + 1) then
                  (Θb i').bias 0 ⟨c₀.val, h⟩ else 0
              | none => 0) = 0
            rw [hc'nd]
            exact dif_neg hcd1
          rw [show (∑ q : Fin (N + 3),
                (if h : (c' : ℕ) < (Θb i').dim 1 then
                  (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                    (Θb i').weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i'; omega⟩ else 0) else 0)
                * TMv i (D i) s q.val) = 0 from by
            rw [show (∑ q : Fin (N + 3),
                  (if h : (c' : ℕ) < (Θb i').dim 1 then
                    (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                      (Θb i').weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i'; omega⟩ else 0) else 0)
                  * TMv i (D i) s q.val) = ∑ q : Fin (N + 3), (0 : ℝ) from
              Finset.sum_congr rfl (fun q _ => by rw [dif_neg hcd1, zero_mul])]
            simp]
          rw [hbB, add_zero, max_self]
  let Yv : List ι → (Fin N → ℝ) → ℕ → ℕ → ℝ := fun l =>
    List.rec (fun (s : Fin N → ℝ) (_ : ℕ) (r : ℕ) => if h : r < N then max (s ⟨r, h⟩) 0 else 0)
      (fun i t ih (s : Fin N → ℝ) (m r : ℕ) =>
        if m ≤ D i then TMv i m s r else ih (nextC s i) (m - D i) r) l
  have hYv_end : ∀ (l : List ι) (s : Fin N → ℝ) (m r : ℕ), (l.map D).sum + 1 ≤ m →
      Yv l s m r =
        (if h : r < N then max (l.foldl (fun s i => nextC s i) s ⟨r, h⟩) 0 else 0) := by
    intro l
    induction l with
    | nil =>
      intro s m r _
      rfl
    | cons i t ih =>
      intro s m r hm
      have hm2 : (t.map D).sum + 1 ≤ m - D i := by
        rw [List.map_cons, List.sum_cons] at hm
        omega
      have hmi : ¬ (m ≤ D i) := by
        rw [List.map_cons, List.sum_cons] at hm
        omega
      show (if m ≤ D i then TMv i m s r else Yv t (nextC s i) (m - D i) r) = _
      rw [if_neg hmi, ih (nextC s i) (m - D i) r hm2]
      rfl
  have hblock : ∀ (t : List ι) (i : ι) (pre : List ι) (s : Fin N → ℝ) (p : ℕ),
      L = pre ++ (i :: t) → p + 1 ≤ D i →
      (∀ r : Fin (N + 3), Y ((pre.map D).sum + 1) r = TMv i 1 s r) →
      ∀ r : Fin (N + 3), Y ((pre.map D).sum + (p + 1)) r = TMv i (p + 1) s r := by
    intro t i pre s p hL
    induction p with
    | zero =>
      intro hp hb r
      exact hb r
    | succ q ihq =>
      intro hp hb r
      have hq1 : q + 1 ≤ D i := by omega
      have hlt : q + 1 < D i := by omega
      have hde : deepth = (pre.map D).sum + (D i + (t.map D).sum) := by
        show (L.map D).sum = _
        rw [hL, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hlt2 : (pre.map D).sum + (q + 1) < deepth := by
        rw [hde]
        omega
      have hR : ∀ r c, sch L ((pre.map D).sum + (q + 1)) r c = irow i (q + 1) r c := by
        intro r c
        have h1 : sch (pre ++ (i :: t)) ((pre.map D).sum + (q + 1)) r c = irow i (q + 1) r c := by
          rw [hshift_all pre (i :: t) (q + 1) r c (by omega)]
          exact hsch_irow i t (q + 1) r c (by omega) hlt
        rw [← hL] at h1
        exact h1
      have hB : ∀ r, scb L ((pre.map D).sum + (q + 1)) r = bbia i (q + 1) r := by
        intro r
        have h1 : scb (pre ++ (i :: t)) ((pre.map D).sum + (q + 1)) r = bbia i (q + 1) r := by
          rw [hshift_allb pre (i :: t) (q + 1) r (by omega)]
          exact hscb_irow i t (q + 1) r (by omega) hlt
        rw [← hL] at h1
        exact h1
      have hst := hstepI i (q + 1) s ((pre.map D).sum + (q + 1)) (by omega) hlt
        (by omega) hlt2 hR hB (fun r => ihq hq1 hb r)
      rw [show (pre.map D).sum + (q + 1 + 1) = (pre.map D).sum + (q + 1) + 1 from by omega]
      exact hst r
  have hnodup_suffix : ∀ (pre : List ι) (i : ι) (rest : List ι),
      (pre ++ (i :: rest)).Nodup → (i :: rest).Nodup := by
    intro pre
    induction pre with
    | nil => intro i rest h; exact h
    | cons a pre ih =>
      intro i rest h
      exact ih i rest (List.nodup_cons.mp h).2
  have hchain : ∀ (t : List ι) (i : ι) (pre : List ι) (s : Fin N → ℝ),
      L = pre ++ (i :: t) →
      (∀ r : Fin (N + 3), Y ((pre.map D).sum + 1) r = TMv i 1 s r) →
      (∀ q : Fin N, (∀ (j : ι) (γ : Fin 2), q ≠ a j γ) → max (s q) 0 = z q) →
      ∀ m, 2 ≤ m → m ≤ (D i + (t.map D).sum) + 1 →
        ∀ r : Fin (N + 3), Y ((pre.map D).sum + m) r = Yv (i :: t) s m r := by
    intro t
    induction t with
    | nil =>
      intro i pre s hL hb hs m hm2 hmle r
      have hDi : 0 < D i := hdepth i
      have hde : (pre.map D).sum + D i = deepth := by
        show (pre.map D).sum + D i = (L.map D).sum
        rw [hL, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil]
        omega
      by_cases hmD : m ≤ D i
      · have hb' : Y ((pre.map D).sum + m) r = TMv i m s r := by
          have h3 := hblock [] i pre s (m - 1) hL (by omega) hb r
          rw [show (pre.map D).sum + ((m - 1) + 1) = (pre.map D).sum + m from by omega] at h3
          rwa [show (m - 1) + 1 = m from by omega] at h3
        show Y ((pre.map D).sum + m) r
          = (if m ≤ D i then TMv i m s r else Yv [] (nextC s i) (m - D i) r)
        rw [if_pos hmD]
        exact hb'
      · have hmle' : m ≤ D i + 1 := by simpa using hmle
        have hm1 : m = D i + 1 := by omega
        subst hm1
        show Y ((pre.map D).sum + (D i + 1)) r
          = (if D i + 1 ≤ D i then TMv i (D i + 1) s r
            else Yv [] (nextC s i) (D i + 1 - D i) r)
        rw [if_neg (by omega), show D i + 1 - D i = 1 from by omega]
        have hd0 : 0 < deepth := by rw [← hde]; omega
        have hRf : ∀ r c, sch L deepth r c = finRow i r c := by
          intro r c
          have h1 : sch (pre ++ [i]) deepth r c = finRow i r c := by
            rw [← hde, hshift_all pre [i] (D i) r c (by omega), hsch_fin i r c]
          rw [← hL] at h1
          exact h1
        have hBf : ∀ r, scb L deepth r = finBias i r := by
          intro r
          have h1 : scb (pre ++ [i]) deepth r = finBias i r := by
            rw [← hde, hshift_allb pre [i] (D i) r (by omega), hscb_fin i r]
          rw [← hL] at h1
          exact h1
        have hTf : ∀ r : Fin (N + 3), Y deepth r = TMv i (D i) s r := by
          intro r
          have h3 := hblock [] i pre s (D i - 1) hL (by omega) hb r
          have hidx : (pre.map D).sum + (D i - 1 + 1) = deepth := by
            rw [show D i - 1 + 1 = D i from by omega]
            exact hde
          rw [hidx] at h3
          rwa [show D i - 1 + 1 = D i from by omega] at h3
        have hfin := hstepF i s hd0 hRf hBf hTf r
        have hidx2 : (pre.map D).sum + (D i + 1) = deepth + 1 := by
          rw [show (pre.map D).sum + (D i + 1) = (pre.map D).sum + D i + 1 from by omega, hde]
        rw [hidx2]
        exact hfin
    | cons j u ih =>
      intro i pre s hL hb hs m hm2 hmle r
      have hDi : 0 < D i := hdepth i
      have hDj : 0 < D j := hdepth j
      have hde : deepth = (pre.map D).sum + (D i + (D j + (u.map D).sum)) := by
        show (L.map D).sum = _
        rw [hL, List.map_append, List.map_cons, List.map_cons, List.sum_append, List.sum_cons,
          List.sum_cons]
      have hblk : ∀ q, q + 1 ≤ D i → ∀ r : Fin (N + 3),
          Y ((pre.map D).sum + (q + 1)) r = TMv i (q + 1) s r :=
        fun q hq r => hblock (j :: u) i pre s q hL hq hb r
      have hij : i ≠ j := by
        intro he
        have hnd2 : (pre ++ (i :: j :: u)).Nodup := by rw [← hL]; exact hLnodup
        rw [he] at hnd2
        have h3 : (j :: j :: u).Nodup := hnodup_suffix pre j (j :: u) hnd2
        exact (List.nodup_cons.mp h3).1 (by simp)
      have hdisp : ∀ r : Fin (N + 3), Y ((pre.map D).sum + D i + 1) r = TMv j 1 (nextC s i) r := by
        intro r
        have hk1 : 1 ≤ (pre.map D).sum + D i := by omega
        have hk2 : (pre.map D).sum + D i < deepth := by
          rw [hde]
          omega
        have hRd : ∀ r c, sch L ((pre.map D).sum + D i) r c = trow i j r c := by
          intro r c
          have h1 : sch (pre ++ (i :: j :: u)) ((pre.map D).sum + D i) r c = trow i j r c := by
            rw [hshift_all pre (i :: j :: u) (D i) r c (by omega)]
            exact hsch_trow i j u r c
          rw [← hL] at h1
          exact h1
        have hBd : ∀ r, scb L ((pre.map D).sum + D i) r = tbia i j r := by
          intro r
          have h1 : scb (pre ++ (i :: j :: u)) ((pre.map D).sum + D i) r = tbia i j r := by
            rw [hshift_allb pre (i :: j :: u) (D i) r (by omega)]
            exact hscb_trow i j u r
          rw [← hL] at h1
          exact h1
        have hTd : ∀ r : Fin (N + 3), Y ((pre.map D).sum + D i) r = TMv i (D i) s r := by
          intro r
          have h3 := hblock (j :: u) i pre s (D i - 1) hL (by omega) hb r
          rw [show (pre.map D).sum + (D i - 1 + 1) = (pre.map D).sum + D i from by omega] at h3
          rwa [show D i - 1 + 1 = D i from by omega] at h3
        exact hstepR i j s ((pre.map D).sum + D i) hij hk1 hk2 hRd hBd hTd hs r
      have hprei : ((pre ++ [i]).map D).sum = (pre.map D).sum + D i := by
        rw [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil]
        omega
      by_cases hmD : m ≤ D i
      · have hb' : Y ((pre.map D).sum + m) r = TMv i m s r := by
          have h3 := hblk (m - 1) (by omega) r
          rw [show (pre.map D).sum + ((m - 1) + 1) = (pre.map D).sum + m from by omega] at h3
          rwa [show (m - 1) + 1 = m from by omega] at h3
        show Y ((pre.map D).sum + m) r
          = (if m ≤ D i then TMv i m s r else Yv (j :: u) (nextC s i) (m - D i) r)
        rw [if_pos hmD]
        exact hb'
      · by_cases hm1 : m = D i + 1
        · subst hm1
          show Y ((pre.map D).sum + (D i + 1)) r
            = (if D i + 1 ≤ D i then TMv i (D i + 1) s r
              else Yv (j :: u) (nextC s i) (D i + 1 - D i) r)
          rw [if_neg (by omega), show D i + 1 - D i = 1 from by omega]
          show Y ((pre.map D).sum + (D i + 1)) r
            = (if 1 ≤ D j then TMv j 1 (nextC s i) r
              else Yv u (nextC (nextC s i) j) (1 - D j) r)
          rw [if_pos (show 1 ≤ D j from by omega)]
          rw [show (pre.map D).sum + (D i + 1) = (pre.map D).sum + D i + 1 from by omega]
          exact hdisp r
        · have hm5 : D i + 2 ≤ m := by omega
          have hL' : L = (pre ++ [i]) ++ (j :: u) := by
            rw [hL, List.append_assoc]
            rfl
          have hb' : ∀ r : Fin (N + 3), Y (((pre ++ [i]).map D).sum + 1) r
              = TMv j 1 (nextC s i) r := by
            intro r
            rw [hprei]
            exact hdisp r
          have hs' : ∀ q : Fin N, (∀ (j' : ι) (γ : Fin 2), q ≠ a j' γ) →
              max ((nextC s i) q) 0 = z q :=
            fun q hq => hINVprop s i hs q hq
          have hm'1 : 2 ≤ m - D i := by omega
          have hmle' : m ≤ D i + (D j + (u.map D).sum) + 1 := by simpa using hmle
          have hm'2 : m - D i ≤ (D j + (u.map D).sum) + 1 := by omega
          have hres := ih j (pre ++ [i]) (nextC s i) hL' hb' hs' (m - D i) hm'1 hm'2 r
          have hidx : ((pre ++ [i]).map D).sum + (m - D i) = (pre.map D).sum + m := by
            rw [hprei]
            omega
          rw [hidx] at hres
          show Y ((pre.map D).sum + m) r
            = (if m ≤ D i then TMv i m s r else Yv (j :: u) (nextC s i) (m - D i) r)
          rw [if_neg (by omega)]
          exact hres



  have hmain : (∀ q : Fin N, (∀ (i : ι) (γ : Fin 2), q ≠ a i γ) → Y (deepth + 1) q.val = z q) ∧
      (∀ (i : ι) (γ : Fin 2), Y (deepth + 1) (a i γ).val = blkOut i γ) := by
    have hz0 : ∀ q : Fin N, (∀ (j : ι) (γ : Fin 2), q ≠ a j γ) → max (z q) 0 = z q := by
      intro q hq
      exact le_antisymm (max_le le_rfl (hz q hq)) (le_max_left _ 0)
    have hstt_ns : ∀ (l : List ι) (s : Fin N → ℝ),
        (∀ q : Fin N, (∀ (j : ι) (γ : Fin 2), q ≠ a j γ) → max (s q) 0 = z q) →
        ∀ q : Fin N, (∀ (j : ι) (γ : Fin 2), q ≠ a j γ) →
          max ((l.foldl (fun s i => nextC s i) s) q) 0 = z q := by
      intro l
      induction l with
      | nil => intro s hs q hq; exact hs q hq
      | cons i u ih =>
        intro s hs q hq
        exact ih (nextC s i) (fun q' hq' => hINVprop s i hs q' hq') q hq
    have hfold_keep : ∀ (l : List ι) (s : Fin N → ℝ) (i : ι), (∀ k, k ∈ l → k ≠ i) → ∀ γ : Fin 2,
        max ((l.foldl (fun s i => nextC s i) s) (a i γ)) 0 = max (s (a i γ)) 0 := by
      intro l
      induction l with
      | nil => intro s i _ γ; rfl
      | cons j u ih =>
        intro s i hne γ
        show max ((u.foldl (fun s i => nextC s i) (nextC s j)) (a i γ)) 0 = max (s (a i γ)) 0
        rw [ih (nextC s j) i (fun k hk => hne k (by simp [hk])) γ]
        have hji : i ≠ j := fun he => hne j (by simp) he.symm
        rw [hnextCns s j (a i γ) (fun γ' => hdisj i j hji γ γ'), max_assoc, max_self]
    have hstt_slot : ∀ (l : List ι) (s : Fin N → ℝ) (i : ι) (γ : Fin 2), l.Nodup → i ∈ l →
        max ((l.foldl (fun s i => nextC s i) s) (a i γ)) 0 = blkOut i γ := by
      intro l
      induction l with
      | nil => intro s i γ _ hi; exact absurd hi (by simp)
      | cons j u ih =>
        intro s i γ hnd hi
        have hu : u.Nodup := (List.nodup_cons.mp hnd).2
        have hju : j ∉ u := (List.nodup_cons.mp hnd).1
        rcases List.mem_cons.mp hi with heq | hiu
        · subst heq
          have hnc : (nextC s i) (a i γ) = blkOut i γ := by
            fin_cases γ
            · exact hnextC0 s i
            · exact hnextC1 s i
          calc max (((i :: u).foldl (fun s i => nextC s i) s) (a i γ)) 0
              = max ((u.foldl (fun s i => nextC s i) (nextC s i)) (a i γ)) 0 := rfl
            _ = max ((nextC s i) (a i γ)) 0 :=
                hfold_keep u (nextC s i) i (fun k hk hki => hju (hki ▸ hk)) γ
            _ = max (blkOut i γ) 0 := by rw [hnc]
            _ = blkOut i γ := le_antisymm (max_le le_rfl (hbn i γ)) (le_max_left _ 0)
        · exact ih (nextC s j) i γ hu hiu
    rcases hLempty_or with hLn | ⟨i₀, t₀, hLc⟩
    · have hde0 : deepth = 0 := by
        show (L.map D).sum = 0
        rw [hLn]
        simp
      have hWL : ∀ (m r c : ℕ), sch L m r c = idW r c := by
        intro m r c
        rw [hLn]
      have hBL : ∀ (m r : ℕ), scb L m r = 0 := by
        intro m r
        rw [hLn]
      have hY1 : ∀ (r : ℕ) (hr : r < N), Y 1 r = z ⟨r, hr⟩ := by
        intro r hr
        have hd1 : Θ.dim 1 = N := by
          show (if (1 : ℕ) = 0 then N else if (1 : ℕ) = deepth + 1 then N else N + 3) = N
          rw [if_neg (by omega), if_pos (by omega)]
        have hlt : r < Θ.dim 1 := by rw [hd1]; exact hr
        have h1 : Y 1 r = evalAux Θ 1 X ⟨r, hlt⟩ := by
          show (if h : r < Θ.dim 1 then evalAux Θ 1 X ⟨r, h⟩ else 0) = _
          exact dif_pos hlt
        rw [h1]
        have hnotrelu : ¬ (0 < Θ.depth) := by
          show ¬ (0 < deepth)
          rw [hde0]
          omega
        have hval : evalAux Θ 1 X ⟨r, hlt⟩ =
            (∑ q : Fin (Θ.dim 0), Θ.weight 0 ⟨r, hlt⟩ q * evalAux Θ 0 X q)
              + Θ.bias 0 ⟨r, hlt⟩ := by
          show (if 0 < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q : Fin (Θ.dim 0), Θ.weight 0 ⟨r, hlt⟩ q * evalAux Θ 0 X q)
              + Θ.bias 0 ⟨r, hlt⟩) = _
          rw [if_neg hnotrelu]
        rw [hval]
        have hW : ∀ q : Fin (Θ.dim 0),
            Θ.weight 0 ⟨r, hlt⟩ q = (if r = (q : ℕ) then (1 : ℝ) else 0) := by
          intro q
          exact hWL 0 r q.val
        have hB : Θ.bias 0 ⟨r, hlt⟩ = 0 := hBL 0 r
        have hXq : ∀ q : Fin (Θ.dim 0), evalAux Θ 0 X q = z ⟨q.val, by rw [← hin]; exact q.isLt⟩ := by
          intro q
          exact hX q.val (by rw [← hin]; exact q.isLt)
        rw [hB, add_zero]
        have hsum : (∑ q : Fin (Θ.dim 0), Θ.weight 0 ⟨r, hlt⟩ q * evalAux Θ 0 X q)
            = z ⟨r, hr⟩ := by
          rw [Finset.sum_congr rfl (fun q (_ : q ∈ Finset.univ) => by rw [hW q, hXq q])]
          have hlt0 : r < Θ.dim 0 := by rw [hin]; exact hr
          rw [hsingle ⟨r, hlt0⟩ (fun q : Fin (Θ.dim 0) =>
              (if r = (q : ℕ) then (1 : ℝ) else 0) * z ⟨q.val, by rw [← hin]; exact q.isLt⟩) (by
            intro q hq
            have hne : r ≠ (q : ℕ) := fun hh => hq (Fin.ext hh.symm)
            show (if r = (q : ℕ) then (1 : ℝ) else 0) *
              z ⟨q.val, by rw [← hin]; exact q.isLt⟩ = 0
            rw [if_neg hne, zero_mul]), if_pos rfl, one_mul]
        rw [hsum]
      constructor
      · intro q hq
        rw [hde0, Nat.zero_add]
        exact hY1 q.val q.isLt
      · intro i γ
        exact absurd (hLmem i) (by rw [hLn]; simp)
    · have hde : deepth = D i₀ + (t₀.map D).sum := by
        show (L.map D).sum = _
        rw [hLc, List.map_cons, List.sum_cons]
      have hd0 : 0 < deepth := by
        have h1 : 0 < D i₀ := hdepth i₀
        omega
      have hb0 : ∀ r : Fin (N + 3),
          Y ((([] : List ι).map D).sum + 1) r = TMv i₀ 1 z r := by
        intro r
        have hR : ∀ r c, sch L 0 r c = expRow i₀ r c := by
          intro r c
          have h1 : sch (i₀ :: t₀) 0 r c = expRow i₀ r c := hsch_exp i₀ t₀ r c
          rwa [← hLc] at h1
        have hB : ∀ r, scb L 0 r = bbia i₀ 0 r := by
          intro r
          have h1 : scb (i₀ :: t₀) 0 r = bbia i₀ 0 r := hscb_exp i₀ t₀ r
          rwa [← hLc] at h1
        exact hstep0 i₀ hd0 hR hB r
      have hmem' : ∀ i, i ∈ (i₀ :: t₀) := by
        intro i
        rw [← hLc]
        exact hLmem i
      have hnd' : (i₀ :: t₀).Nodup := by
        rw [← hLc]
        exact hLnodup
      have hidx : ((i₀ :: t₀).map D).sum = deepth := by
        show ((i₀ :: t₀).map D).sum = (L.map D).sum
        rw [hLc]
      have hval : ∀ r : Fin (N + 3), Y (deepth + 1) r
          = (if h : r.val < N
              then max (((i₀ :: t₀).foldl (fun s i => nextC s i) z) ⟨r.val, h⟩) 0 else 0) := by
        intro r
        have h1 : Y (deepth + 1) r = Yv (i₀ :: t₀) z (deepth + 1) r := by
          simpa using hchain t₀ i₀ [] z (by rw [hLc]; rfl) hb0 hz0 (deepth + 1)
            (by omega) (by omega) r
        rw [h1]
        exact hYv_end (i₀ :: t₀) z (deepth + 1) r.val (by rw [hidx])
      constructor
      · intro q hq
        rw [hval ⟨q.val, by have := q.isLt; omega⟩, dif_pos q.isLt]
        exact hstt_ns (i₀ :: t₀) z hz0 q hq
      · intro i γ
        rw [hval ⟨(a i γ).val, by have := (a i γ).isLt; omega⟩, dif_pos (a i γ).isLt]
        exact hstt_slot (i₀ :: t₀) z i γ hnd' (hmem' i)
  refine ⟨?_, ?_⟩
  · intro q hq
    exact (hfin1 q).trans (hmain.1 q hq)
  · intro i γ
    exact (hfin1 (a i γ)).trans (hmain.2 i γ)
  /- @proof-region region.target-node.session.74225ae19ed40d45 end -/

end
end Statlib.Imported

