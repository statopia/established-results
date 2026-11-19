import Lean
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Vocabulary
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNNRep))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3609951342_599ace65 : ∀ (D : ℕ) (hD : 1 ≤ D) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1),
    (let dimfun : ℕ → ℕ := fun l => if l = 0 then 1 else if l = D + 1 then 1 else 3
     let a : ℕ → ℝ := fun l => (1 / 2 : ℝ) ^ l
     let Wt : (l : ℕ) → Matrix (Fin (dimfun (l + 1))) (Fin (dimfun l)) ℝ := fun l =>
       Matrix.of (fun (i : Fin (dimfun (l + 1))) (j : Fin (dimfun l)) =>
         if l = 0 then (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 1)
         else if l = D then (if j.val = 0 then a D else if j.val = 1 then a D else 1)
         else (if i.val = 0 then (if j.val = 0 then -1 else if j.val = 1 then -1 else 0)
               else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
               else (if j.val = 0 then a l else if j.val = 1 then a l else 1)))
     let bt : (l : ℕ) → Fin (dimfun (l + 1)) → ℝ := fun l =>
       fun (i : Fin (dimfun (l + 1))) =>
         if l = 0 then (if i.val = 0 then -(1 / 2 : ℝ) else if i.val = 1 then 1 / 2 else 0)
         else if l = D then - (a D) ^ 2
         else (if i.val = 0 then a l / 2 else if i.val = 1 then -(a l / 2) else - (a l) ^ 2)
     let u : ℕ → ℝ → ℝ := fun j t =>
       t ^ 2 + (a j) ^ 2 * Int.fract (t / a j) * (1 - Int.fract (t / a j))
     let Θ : Net D := ⟨dimfun, Wt, bt⟩
     Θ.eval (fun _ : Fin (Θ.dim 0) => t)
       (Fin.cast (by
         show (1 : ℕ) = (if D + 1 = 0 then 1 else if D + 1 = D + 1 then 1 else 3)
         rw [if_neg (by omega), if_pos rfl]) (0 : Fin 1))
       = u D t) := by
  /- @proof-region region.target-node.session.e229c47cba2db111 begin -/
  intro D hD t ht0 ht1
  dsimp only
  let dimfun : ℕ → ℕ := fun l => if l = 0 then 1 else if l = D + 1 then 1 else 3
  let a : ℕ → ℝ := fun l => (1 / 2 : ℝ) ^ l
  let Wt : (l : ℕ) → Matrix (Fin (dimfun (l + 1))) (Fin (dimfun l)) ℝ := fun l =>
    Matrix.of (fun (i : Fin (dimfun (l + 1))) (j : Fin (dimfun l)) =>
      if l = 0 then (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 1)
      else if l = D then (if j.val = 0 then a D else if j.val = 1 then a D else 1)
      else (if i.val = 0 then (if j.val = 0 then -1 else if j.val = 1 then -1 else 0)
            else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
            else (if j.val = 0 then a l else if j.val = 1 then a l else 1)))
  let bt : (l : ℕ) → Fin (dimfun (l + 1)) → ℝ := fun l =>
    fun (i : Fin (dimfun (l + 1))) =>
      if l = 0 then (if i.val = 0 then -(1 / 2 : ℝ) else if i.val = 1 then 1 / 2 else 0)
      else if l = D then - (a D) ^ 2
      else (if i.val = 0 then a l / 2 else if i.val = 1 then -(a l / 2) else - (a l) ^ 2)
  let u : ℕ → ℝ → ℝ := fun j s =>
    s ^ 2 + (a j) ^ 2 * Int.fract (s / a j) * (1 - Int.fract (s / a j))
  let Θ : Net D := ⟨dimfun, Wt, bt⟩
  change Θ.eval (fun _ : Fin (Θ.dim 0) => t)
      (Fin.cast (by
        show (1 : ℕ) = Θ.dim (D + 1)
        dsimp only [Θ, dimfun]
        rw [if_neg (by omega), if_pos rfl]) (0 : Fin 1))
      = u D t
  have hmax0 : ∀ y : ℝ, y ≤ 0 → max y 0 = 0 := by
    intro y hy
    exact le_antisymm (max_le_iff.mpr ⟨hy, le_refl 0⟩) (le_max_right y 0)
  have hmax1 : ∀ y : ℝ, 0 ≤ y → max y 0 = y := by
    intro y hy
    exact le_antisymm (max_le_iff.mpr ⟨le_refl y, hy⟩) (le_max_left y 0)
  have relu_neg : ∀ x : ℝ, relu x + relu (-x) = |x| := by
    intro x
    unfold relu
    rcases le_total x 0 with h | h
    · rw [hmax0 x h, hmax1 (-x) (by linarith), abs_of_nonpos h]; ring
    · rw [hmax1 x h, hmax0 (-x) (by linarith), abs_of_nonneg h]; ring
  have relu_of_nonneg : ∀ x : ℝ, 0 ≤ x → relu x = x := by
    intro x hx; unfold relu; exact hmax1 x hx
  have a_pos : ∀ l : ℕ, 0 < a l := by
    intro l; dsimp only [a]; positivity
  have a_succ : ∀ l : ℕ, a (l + 1) = a l / 2 := by
    intro l; dsimp only [a]; rw [pow_succ]; ring
  have a_prev : ∀ l : ℕ, 1 ≤ l → a (l - 1) = 2 * a l := by
    intro l hl
    have h := a_succ (l - 1)
    rw [Nat.sub_add_cancel hl] at h
    linarith
  have fract_two_mul_lt : ∀ (z : ℝ), Int.fract z < 1/2 → Int.fract (2 * z) = 2 * Int.fract z := by
    intro z hz
    have hdecomp : z = Int.fract z + ↑⌊z⌋ := (Int.fract_add_floor z).symm
    have h2 : 2 * z = 2 * Int.fract z + ↑(2 * ⌊z⌋) := by
      conv_lhs => rw [hdecomp]
      push_cast; ring
    rw [h2, Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨by linarith [Int.fract_nonneg z], by linarith⟩]
  have fract_two_mul_ge : ∀ (z : ℝ), 1/2 ≤ Int.fract z → Int.fract (2 * z) = 2 * Int.fract z - 1 := by
    intro z hz
    have hdecomp : z = Int.fract z + ↑⌊z⌋ := (Int.fract_add_floor z).symm
    have h2 : 2 * z = (2 * Int.fract z - 1) + ↑(2 * ⌊z⌋ + 1) := by
      conv_lhs => rw [hdecomp]
      push_cast; ring
    rw [h2, Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨by linarith, by linarith [Int.fract_lt_one z]⟩]
  have phi_two : ∀ (z : ℝ), Int.fract (2 * z) * (1 - Int.fract (2 * z))
      = 4 * (Int.fract z * (1 - Int.fract z)) - 2 * (1/2 - |Int.fract z - 1/2|) := by
    intro z
    rcases lt_or_ge (Int.fract z) (1/2) with h | h
    · rw [fract_two_mul_lt z h, abs_of_neg (by linarith : Int.fract z - 1/2 < 0)]; ring
    · rw [fract_two_mul_ge z h, abs_of_nonneg (by linarith : 0 ≤ Int.fract z - 1/2)]; ring
  have tau_two : ∀ (z : ℝ), (1/2 - |Int.fract (2 * z) - 1/2|)
      = 1/2 - |2 * (1/2 - |Int.fract z - 1/2|) - 1/2| := by
    intro z
    rcases lt_or_ge (Int.fract z) (1/2) with h | h
    · rw [fract_two_mul_lt z h, abs_of_neg (by linarith : Int.fract z - 1/2 < 0)]
      rw [show 2 * (1/2 - -(Int.fract z - 1/2)) - 1/2 = 2 * Int.fract z - 1/2 from by ring]
    · rw [fract_two_mul_ge z h, abs_of_nonneg (by linarith : 0 ≤ Int.fract z - 1/2)]
      rw [show 2 * (1/2 - (Int.fract z - 1/2)) - 1/2 = -(2 * Int.fract z - 1 - 1/2) from by ring,
        abs_neg]
  have u_eq : ∀ (j : ℕ) (s : ℝ),
      u j s = s ^ 2 + (a j)^2 * (Int.fract (s / a j) * (1 - Int.fract (s / a j))) := by
    intro j s; dsimp only [u]; ring
  have u_nonneg : ∀ k : ℕ, 0 ≤ u k t := by
    intro k
    rw [u_eq]
    have hφ : 0 ≤ Int.fract (t / a k) * (1 - Int.fract (t / a k)) :=
      mul_nonneg (Int.fract_nonneg _) (by linarith [Int.fract_lt_one (t / a k)])
    have h2 : 0 ≤ (a k)^2 * (Int.fract (t / a k) * (1 - Int.fract (t / a k))) :=
      mul_nonneg (sq_nonneg _) hφ
    nlinarith [sq_nonneg t, h2]
  let Z : ℕ → ℝ := fun l => a (l - 1) * (1/2 - |Int.fract (t / a (l - 1)) - 1/2|)
  have hZeq : ∀ l : ℕ, Z l = a (l - 1) * (1/2 - |Int.fract (t / a (l - 1)) - 1/2|) := by
    intro l; dsimp only [Z]
  have hzr : ∀ l : ℕ, a (l - 1) = 2 * a l → t / a l = 2 * (t / a (l - 1)) := by
    intro l hae
    rw [hae]; field_simp
  have Zstep : ∀ l : ℕ, 1 ≤ l → |(a l - Z l) - a l / 2| = a (l + 1) - Z (l + 1) := by
    intro l hl
    have hae : a (l - 1) = 2 * a l := a_prev l hl
    have hz : t / a l = 2 * (t / a (l - 1)) := hzr l hae
    have hpos : 0 < a l := a_pos l
    have hZs2 : Z (l + 1) = a l * (1/2 - |Int.fract (t / a l) - 1/2|) := by
      dsimp only [Z]; rw [Nat.add_sub_cancel]
    have hLHS : (a l - Z l) - a l / 2 = a l * (2 * |Int.fract (t / a (l - 1)) - 1/2| - 1/2) := by
      rw [hZeq, hae]; ring
    have hRHS : a (l + 1) - Z (l + 1) = a l * |Int.fract (t / a l) - 1/2| := by
      rw [hZs2, a_succ]; ring
    have habs2 : |Int.fract (2 * (t / a (l - 1))) - 1/2|
        = |2 * |Int.fract (t / a (l - 1)) - 1/2| - 1/2| := by
      have h := tau_two (t / a (l - 1))
      have h2 : |2 * (1/2 - |Int.fract (t / a (l - 1)) - 1/2|) - 1/2|
          = |2 * |Int.fract (t / a (l - 1)) - 1/2| - 1/2| := by
        rw [show 2 * (1/2 - |Int.fract (t / a (l - 1)) - 1/2|) - 1/2
            = -(2 * |Int.fract (t / a (l - 1)) - 1/2| - 1/2) from by ring, abs_neg]
      rw [h2] at h
      linarith [h]
    have hfl : |Int.fract (t / a l) - 1/2| = |2 * |Int.fract (t / a (l - 1)) - 1/2| - 1/2| := by
      rw [hz]; exact habs2
    rw [hLHS, hRHS, hfl, abs_mul, abs_of_pos hpos]
  have Rstep : ∀ l : ℕ, 1 ≤ l → u (l - 1) t - a l * Z l = u l t := by
    intro l hl
    have hae : a (l - 1) = 2 * a l := a_prev l hl
    have hz : t / a l = 2 * (t / a (l - 1)) := hzr l hae
    rw [u_eq, u_eq, hZeq, hz, phi_two (t / a (l - 1)), hae]
    ring
  have evalAux_succ : ∀ (m : ℕ) (w : Fin (Θ.dim 0) → ℝ),
      evalAux Θ (m + 1) w = reluVec (affine Θ m (evalAux Θ m w)) := by
    intro m w; rfl
  have hdim0 : Θ.dim 0 = 1 := by
    show dimfun 0 = 1
    dsimp only [dimfun]; simp
  have htop : Θ.dim (D + 1) = 1 := by
    show dimfun (D + 1) = 1
    dsimp only [dimfun]
    rw [if_neg (by omega), if_pos rfl]
  have hdim3 : ∀ l, 1 ≤ l → l ≤ D → Θ.dim l = 3 := by
    intro l hl1 hlD
    show dimfun l = 3
    dsimp only [dimfun]
    rw [if_neg (by omega), if_neg (by omega)]
  have sum1 : ∀ {n : ℕ} (h : n = 1) (f : Fin n → ℝ), ∑ i : Fin n, f i = f (Fin.cast h.symm 0) := by
    intro n h f
    subst h
    simp
  have sum3 : ∀ {n : ℕ} (h : n = 3) (f : Fin n → ℝ),
      ∑ i : Fin n, f i = f (Fin.cast h.symm 0) + f (Fin.cast h.symm 1) + f (Fin.cast h.symm 2) := by
    intro n h f
    subst h
    rw [Fin.sum_univ_three]
    simp
  let v : Fin (Θ.dim 0) → ℝ := fun _ => t
  have ev0 : evalAux Θ 0 v = v := rfl
  have h1 : Θ.dim 1 = 3 := hdim3 1 le_rfl hD
  have ha0 : a 0 = 1 := by dsimp only [a]; norm_num
  have ha1 : a 1 = 1/2 := by dsimp only [a]; norm_num
  have e1v : evalAux Θ 1 v = reluVec (affine Θ 0 v) := by
    simpa [ev0] using (evalAux_succ 0 v)
  have haff0 : ∀ i : Fin (Θ.dim 1), (affine Θ 0 v) i
      = (if i.val = 0 then (1:ℝ) else if i.val = 1 then -1 else 1) * t
        + (if i.val = 0 then -(1/2) else if i.val = 1 then 1/2 else 0) := by
    intro i
    rw [show (affine Θ 0 v) i = (∑ j : Fin (Θ.dim 0), (Θ.W 0) i j * v j) + (Θ.b 0) i from rfl,
      sum1 hdim0]
    show (Wt 0) i (Fin.cast hdim0.symm 0) * t + (bt 0) i = _
    dsimp only [Wt, bt]
    simp
  have hb0 : (evalAux Θ 1 v) (Fin.cast h1.symm 0) = relu (t - 1/2) := by
    rw [e1v]
    show relu ((affine Θ 0 v) (Fin.cast h1.symm 0)) = relu (t - 1/2)
    rw [haff0]
    congr 1
    rw [show (Fin.cast h1.symm (0:Fin 3)).val = 0 from rfl]
    simp <;> ring
  have hb1 : (evalAux Θ 1 v) (Fin.cast h1.symm 1) = relu (1/2 - t) := by
    rw [e1v]
    show relu ((affine Θ 0 v) (Fin.cast h1.symm 1)) = relu (1/2 - t)
    rw [haff0]
    congr 1
    rw [show (Fin.cast h1.symm (1:Fin 3)).val = 1 from rfl]
    simp <;> ring
  have hb2 : (evalAux Θ 1 v) (Fin.cast h1.symm 2) = relu t := by
    rw [e1v]
    show relu ((affine Θ 0 v) (Fin.cast h1.symm 2)) = relu t
    rw [haff0]
    congr 1
    rw [show (Fin.cast h1.symm (2:Fin 3)).val = 2 from rfl]
    simp <;> ring
  have hfr : |Int.fract t - 1/2| = |t - 1/2| := by
    rcases lt_or_eq_of_le ht1 with hlt | heq
    · rw [Int.fract_eq_self.mpr ⟨ht0, hlt⟩]
    · subst heq
      have hf1 : Int.fract (1:ℝ) = 0 := by rw [← Int.self_sub_floor (1:ℝ)]; norm_num
      rw [hf1]; norm_num
  have hu0 : u 0 t = t := by
    rw [u_eq]
    rw [ha0, one_pow, one_mul, div_one]
    rcases lt_or_eq_of_le ht1 with hlt | heq
    · rw [Int.fract_eq_self.mpr ⟨ht0, hlt⟩]; ring
    · subst heq
      have hf1 : Int.fract (1:ℝ) = 0 := by rw [← Int.self_sub_floor (1:ℝ)]; norm_num
      rw [hf1]; norm_num
  have hZ1 : Z 1 = 1/2 - |t - 1/2| := by
    rw [hZeq]
    simp only [Nat.sub_self, ha0, one_mul, div_one, hfr]
  have hbaseH : (evalAux Θ 1 v) (Fin.cast h1.symm 0) + (evalAux Θ 1 v) (Fin.cast h1.symm 1) = a 1 - Z 1 := by
    rw [hb0, hb1]
    have e : relu (t - 1/2) + relu (1/2 - t) = |t - 1/2| := by
      rw [show (1/2 - t) = -(t - 1/2) from by ring, relu_neg]
    have e2 : a 1 - Z 1 = |t - 1/2| := by rw [hZ1, ha1]; ring
    rw [e, e2]
  have hbaseR : (evalAux Θ 1 v) (Fin.cast h1.symm 2) = u 0 t := by
    rw [hb2, hu0]; exact relu_of_nonneg t ht0
  have hW : ∀ (m : ℕ), m ≠ 0 → m ≠ D → ∀ (i : Fin (Θ.dim (m + 1))) (jj : Fin (Θ.dim m)),
      (Θ.W m) i jj = if i.val = 0 then (if jj.val = 0 then (-1:ℝ) else if jj.val = 1 then -1 else 0)
        else if i.val = 1 then (if jj.val = 0 then 1 else if jj.val = 1 then 1 else 0)
        else (if jj.val = 0 then a m else if jj.val = 1 then a m else 1) := by
    intro m hm0 hmD i jj
    show (if m = 0 then (if i.val = 0 then (1:ℝ) else if i.val = 1 then -1 else 1)
        else if m = D then (if jj.val = 0 then a D else if jj.val = 1 then a D else 1)
        else (if i.val = 0 then (if jj.val = 0 then -1 else if jj.val = 1 then -1 else 0)
              else if i.val = 1 then (if jj.val = 0 then 1 else if jj.val = 1 then 1 else 0)
              else (if jj.val = 0 then a m else if jj.val = 1 then a m else 1))) = _
    rw [if_neg hm0, if_neg hmD]
  have hbt : ∀ (m : ℕ), m ≠ 0 → m ≠ D → ∀ (i : Fin (Θ.dim (m + 1))),
      (Θ.b m) i = if i.val = 0 then a m / 2 else if i.val = 1 then -(a m / 2) else -(a m)^2 := by
    intro m hm0 hmD i
    show (bt m) i = _
    dsimp only [bt]
    rw [if_neg hm0, if_neg hmD]
  have aff_m_0 : ∀ (m : ℕ) (hkm : Θ.dim m = 3) (hk : Θ.dim (m + 1) = 3), 1 ≤ m → m < D →
      (affine Θ m (evalAux Θ m v)) (Fin.cast hk.symm 0)
        = -((evalAux Θ m v) (Fin.cast hkm.symm 0) + (evalAux Θ m v) (Fin.cast hkm.symm 1)) + a m / 2 := by
    intro m hkm hk hm1 hmD
    have hm0 : ¬ m = 0 := by omega
    have hmD' : ¬ m = D := by omega
    rw [show (affine Θ m (evalAux Θ m v)) (Fin.cast hk.symm 0)
        = (∑ jj : Fin (Θ.dim m), (Θ.W m) (Fin.cast hk.symm 0) jj * (evalAux Θ m v) jj) + (Θ.b m) (Fin.cast hk.symm 0) from rfl,
      sum3 hkm]
    simp only [hW m hm0 hmD', hbt m hm0 hmD',
      show (Fin.cast hk.symm (0:Fin 3)).val = 0 from rfl,
      show (Fin.cast hkm.symm (0:Fin 3)).val = 0 from rfl,
      show (Fin.cast hkm.symm (1:Fin 3)).val = 1 from rfl,
      show (Fin.cast hkm.symm (2:Fin 3)).val = 2 from rfl]
    simp <;> ring
  have aff_m_1 : ∀ (m : ℕ) (hkm : Θ.dim m = 3) (hk : Θ.dim (m + 1) = 3), 1 ≤ m → m < D →
      (affine Θ m (evalAux Θ m v)) (Fin.cast hk.symm 1)
        = ((evalAux Θ m v) (Fin.cast hkm.symm 0) + (evalAux Θ m v) (Fin.cast hkm.symm 1)) - a m / 2 := by
    intro m hkm hk hm1 hmD
    have hm0 : ¬ m = 0 := by omega
    have hmD' : ¬ m = D := by omega
    rw [show (affine Θ m (evalAux Θ m v)) (Fin.cast hk.symm 1)
        = (∑ jj : Fin (Θ.dim m), (Θ.W m) (Fin.cast hk.symm 1) jj * (evalAux Θ m v) jj) + (Θ.b m) (Fin.cast hk.symm 1) from rfl,
      sum3 hkm]
    simp only [hW m hm0 hmD', hbt m hm0 hmD',
      show (Fin.cast hk.symm (1:Fin 3)).val = 1 from rfl,
      show (Fin.cast hkm.symm (0:Fin 3)).val = 0 from rfl,
      show (Fin.cast hkm.symm (1:Fin 3)).val = 1 from rfl,
      show (Fin.cast hkm.symm (2:Fin 3)).val = 2 from rfl]
    simp <;> ring
  have aff_m_2 : ∀ (m : ℕ) (hkm : Θ.dim m = 3) (hk : Θ.dim (m + 1) = 3), 1 ≤ m → m < D →
      (affine Θ m (evalAux Θ m v)) (Fin.cast hk.symm 2)
        = a m * ((evalAux Θ m v) (Fin.cast hkm.symm 0) + (evalAux Θ m v) (Fin.cast hkm.symm 1))
          + (evalAux Θ m v) (Fin.cast hkm.symm 2) - (a m)^2 := by
    intro m hkm hk hm1 hmD
    have hm0 : ¬ m = 0 := by omega
    have hmD' : ¬ m = D := by omega
    rw [show (affine Θ m (evalAux Θ m v)) (Fin.cast hk.symm 2)
        = (∑ jj : Fin (Θ.dim m), (Θ.W m) (Fin.cast hk.symm 2) jj * (evalAux Θ m v) jj) + (Θ.b m) (Fin.cast hk.symm 2) from rfl,
      sum3 hkm]
    simp only [hW m hm0 hmD', hbt m hm0 hmD',
      show (Fin.cast hk.symm (2:Fin 3)).val = 2 from rfl,
      show (Fin.cast hkm.symm (0:Fin 3)).val = 0 from rfl,
      show (Fin.cast hkm.symm (1:Fin 3)).val = 1 from rfl,
      show (Fin.cast hkm.symm (2:Fin 3)).val = 2 from rfl]
    simp <;> ring

  have hD3 : Θ.dim D = 3 := hdim3 D hD le_rfl
  have hWD : ∀ (i : Fin (Θ.dim (D + 1))) (jj : Fin (Θ.dim D)),
      (Θ.W D) i jj = if jj.val = 0 then a D else if jj.val = 1 then a D else 1 := by
    intro i jj
    show (if D = 0 then (if i.val = 0 then (1:ℝ) else if i.val = 1 then -1 else 1)
        else if D = D then (if jj.val = 0 then a D else if jj.val = 1 then a D else 1)
        else (if i.val = 0 then (if jj.val = 0 then -1 else if jj.val = 1 then -1 else 0)
              else if i.val = 1 then (if jj.val = 0 then 1 else if jj.val = 1 then 1 else 0)
              else (if jj.val = 0 then a D else if jj.val = 1 then a D else 1))) = _
    rw [if_neg (by omega : ¬ D = 0), if_pos rfl]
  have hbD : ∀ (i : Fin (Θ.dim (D + 1))), (Θ.b D) i = -(a D)^2 := by
    intro i
    show (if D = 0 then (if i.val = 0 then -(1/2:ℝ) else if i.val = 1 then 1/2 else 0)
        else if D = D then -(a D)^2
        else (if i.val = 0 then a D / 2 else if i.val = 1 then -(a D / 2) else -(a D)^2)) = _
    rw [if_neg (by omega : ¬ D = 0), if_pos rfl]
  have aff_D : ∀ (i : Fin (Θ.dim (D + 1))),
      (affine Θ D (evalAux Θ D v)) i
        = a D * ((evalAux Θ D v) (Fin.cast hD3.symm 0) + (evalAux Θ D v) (Fin.cast hD3.symm 1))
          + (evalAux Θ D v) (Fin.cast hD3.symm 2) - (a D)^2 := by
    intro i
    rw [show (affine Θ D (evalAux Θ D v)) i
        = (∑ jj : Fin (Θ.dim D), (Θ.W D) i jj * (evalAux Θ D v) jj) + (Θ.b D) i from rfl,
      sum3 hD3]
    simp only [hWD, hbD,
      show (Fin.cast hD3.symm (0:Fin 3)).val = 0 from rfl,
      show (Fin.cast hD3.symm (1:Fin 3)).val = 1 from rfl,
      show (Fin.cast hD3.symm (2:Fin 3)).val = 2 from rfl]
    simp <;> ring
  have key : ∀ k, 1 ≤ k → k ≤ D → ∀ (hk : Θ.dim k = 3),
      (evalAux Θ k v) (Fin.cast hk.symm 0) + (evalAux Θ k v) (Fin.cast hk.symm 1) = a k - Z k ∧
      (evalAux Θ k v) (Fin.cast hk.symm 2) = u (k - 1) t := by
    intro k
    induction k using Nat.strong_induction_on with
    | h n ih =>
      intro hn1 hnD hk
      rcases Nat.lt_or_ge 1 n with hlt | hge
      · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        subst hm
        have hm1 : 1 ≤ m := by omega
        have hmlD : m < D := by omega
        have hmD : m ≤ D := by omega
        have hkm : Θ.dim m = 3 := hdim3 m hm1 hmD
        obtain ⟨ihH, ihR⟩ := ih m (by omega) hm1 hmD hkm
        constructor
        · rw [evalAux_succ m v]
          show relu ((affine Θ m (evalAux Θ m v)) (Fin.cast hk.symm 0))
             + relu ((affine Θ m (evalAux Θ m v)) (Fin.cast hk.symm 1)) = a (m + 1) - Z (m + 1)
          rw [aff_m_0 m hkm hk hm1 hmlD, aff_m_1 m hkm hk hm1 hmlD, ihH]
          have eH : relu (-(a m - Z m) + a m / 2) + relu ((a m - Z m) - a m / 2)
              = |(a m - Z m) - a m / 2| := by
            rw [show -(a m - Z m) + a m / 2 = -((a m - Z m) - a m / 2) from by ring, add_comm, relu_neg]
          rw [eH, Zstep m hm1]
        · rw [evalAux_succ m v]
          show relu ((affine Θ m (evalAux Θ m v)) (Fin.cast hk.symm 2)) = u ((m + 1) - 1) t
          rw [aff_m_2 m hkm hk hm1 hmlD, ihH, ihR]
          rw [show a m * (a m - Z m) + u (m - 1) t - (a m)^2 = u (m - 1) t - a m * Z m from by ring,
            Rstep m hm1, show (m + 1) - 1 = m from by omega]
          exact relu_of_nonneg _ (u_nonneg m)
      · have hn : n = 1 := by omega
        subst hn
        exact ⟨hbaseH, hbaseR⟩
  obtain ⟨hDH, hDR⟩ := key D hD le_rfl hD3
  rw [show Θ.eval (fun _ : Fin (Θ.dim 0) => t) = affine Θ D (evalAux Θ D v) from rfl]
  rw [aff_D, hDH, hDR]
  rw [show a D * (a D - Z D) + u (D - 1) t - (a D)^2 = u (D - 1) t - a D * Z D from by ring,
    Rstep D hD]
  /- @proof-region region.target-node.session.e229c47cba2db111 end -/

end Statlib.Imported

