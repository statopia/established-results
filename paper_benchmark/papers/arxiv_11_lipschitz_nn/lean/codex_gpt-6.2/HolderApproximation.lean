import LowOrderRate
import GridFinish
import HighOrderGroup

open Set WithLp
open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

private theorem eachTaylorTerm_grid_rate {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : (d:ℝ)/2+1 < s)
    (α : MultiIndex d) (hα : order α ≤ degree s) :
    ∃ (C W : ℕ) (G E : ℝ), 0 ≤ G ∧ 0 ≤ E ∧
      ∀ {f : Point d → ℝ}, HolderOnCube s 1 f → ∀ J : ℕ, ∃ N : Network d 1,
        0 < N.depth ∧ N.depth ≤ C*(2^J)^d*(J+1) ∧ N.width ≤ W ∧ (N.ssnp : ℝ) ≤ G ∧
        ∀ x ∈ cube d, |taylorTerm (2^J) α f x-N.scalar x.ofLp| ≤ E*((2:ℝ)^J)^(-s) := by
  have hs₀ : 0 ≤ s := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    linarith
  have hcast : ∀ {K : ℕ} {f : Point d → ℝ} {x : Point d},
      taylorTerm K 0 f x = taylorDegree K 0 f x := by
    intro K f x
    rw [taylorDegree_zero]
    simp [taylorTerm, monomial, multiFactorial, partialWithin_zero, mul_comm]
  have hbase :
      ∃ (C W : ℕ) (G E : ℝ), 0 ≤ E ∧
        ∀ {f : Point d → ℝ}, HolderOnCube s 1 f → ∀ J : ℕ, ∃ N : Network d 1,
          N.depth ≤ C*(2^J)^d*(J+1) ∧ N.width ≤ W ∧ (N.ssnp : ℝ) ≤ G ∧
          ∀ x ∈ cube d, |taylorTerm (2^J) α f x-N.scalar x.ofLp| ≤ E*((2:ℝ)^J)^(-s) := by
    by_cases hz : order α = 0
    · rw [eq_zero_of_order_zero hz]
      obtain ⟨C,W,G,E,hB⟩ := zerothOrder_grid_rate hd hs
      refine ⟨C,W,G,max E 0,le_max_right _ _,?_⟩
      intro f hf J
      obtain ⟨N,hNd,hNw,hNg,hNe⟩ := hB hf J
      refine ⟨N,hNd,hNw,hNg,?_⟩
      intro x hx
      rw [hcast, abs_sub_comm]
      exact (hNe x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · by_cases hh : d+1 ≤ order α
      · obtain ⟨W,C,G,hB⟩ := highTaylorTerm_grid_rate (d := d) hs₀
        refine ⟨C,W,G,1,zero_le_one,?_⟩
        intro f hf J
        obtain ⟨N,_,hNd,hNw,hNg,hNe⟩ := hB hf hh hα J
        exact ⟨N,hNd,hNw,hNg,by simpa only [one_mul] using hNe⟩
      · exact lowOrderTaylorTerm_grid_rate hd hs α (Nat.pos_of_ne_zero hz) hα
  obtain ⟨C,W,G,E,hE,hB⟩ := hbase
  refine ⟨C+1,W,max G 0,E,le_max_right _ _,hE,?_⟩
  intro f hf J
  obtain ⟨N,hNd,hNw,hNg,hNe⟩ := hB hf J
  let K : ℕ := 2^J
  have hK : 0 < K := by dsimp [K]; positivity
  let L := (C+1)*K^d*(J+1)
  have hL : 0 < L := by dsimp [L]; positivity
  let M := 1+E*((2:ℝ)^J)^(-s)
  have hNlow (x : Point d) (hx : x ∈ cube d) : -M ≤ N.scalar x.ofLp := by
    have ht := (abs_le.mp (taylorTerm_le_one hK hf hα hx)).1
    have he := (abs_le.mp (hNe x hx)).2
    change -(1+E*((2:ℝ)^J)^(-s)) ≤ _
    linarith
  have hNd' : N.depth ≤ L := hNd.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  obtain ⟨P,hP,hPe⟩ := N.pad_to_depth hNd' hNw (hNg.trans (le_max_left _ _)) hNlow
  refine ⟨P, by rw [hP.1]; exact hL, hP.1.le, hP.2.1, hP.2.2, ?_⟩
  intro x hx
  simpa only [hPe x hx] using hNe x hx

theorem taylorGrid_ssnn_rate {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : (d:ℝ)/2+1 < s) :
    ∃ (C W : ℕ) (G E : ℝ), 0 ≤ E ∧
      ∀ {f : Point d → ℝ}, HolderOnCube s 1 f → ∀ J : ℕ, 0 < J →
        ∃ N : Network d 1, N.depth ≤ C*(2^J)^d*(J+1) ∧ N.width ≤ W ∧
          (N.ssnp : ℝ) ≤ G ∧ ∀ x ∈ cube d,
            |taylorGrid (2^J) (degree s) f x - N.scalar x.ofLp| ≤ E*((2:ℝ)^J)^(-s) := by
  classical
  let T := indices d (degree s)
  let I := {a // a ∈ T}
  have hI (a : I) : order a.val ≤ degree s := mem_indices.mp a.2
  letI : Fintype I := Finset.Subtype.fintype T
  choose C W G E h using fun a : I => eachTaylorTerm_grid_rate hd hs a.val (hI a)
  let C₀ := ∑ a, (C a+1)
  let W₀ := ∑ a, W a
  let G₀ := ∑ a, G a
  let E₀ := ∑ a, E a
  have hG₀ : 0 ≤ G₀ := Finset.sum_nonneg (fun a _ => (h a).1)
  have hE₀ : 0 ≤ E₀ := Finset.sum_nonneg (fun a _ => (h a).2.1)
  refine ⟨C₀,(1+d)+W₀,Real.exp G₀,E₀,hE₀,?_⟩
  intro f hf J _
  let K : ℕ := 2^J
  let e := ((2:ℝ)^J)^(-s)
  have hs₀ : 0 ≤ s := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    linarith
  have he : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (neg_nonpos.mpr hs₀)
  have he₀ : 0 ≤ e := by dsimp [e]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  choose A hA using fun a : I => (h a).2.2 hf J
  let budget (a : I) := 1+E a
  have hb (a : I) (x : Vec d) (hx : ∀ i, x i ∈ Icc 0 1) : |(A a).scalar x| ≤ budget a := by
    let y : Point d := toLp 2 x
    have hT := taylorTerm_le_one hK hf (hI a) (x := y) hx
    have hE := ((hA a).2.2.2.2 y hx).trans (mul_le_of_le_one_right (h a).2.1 he)
    have hp := abs_sub_le ((A a).scalar x) (taylorTerm K a.val f y) (0:ℝ)
    rw [sub_zero,sub_zero,abs_sub_comm] at hp
    exact hp.trans ((add_le_add hE hT).trans_eq (by dsimp [budget]; ring))
  obtain ⟨N,hNd,hNw,hNg,hNe⟩ := serialSumIndexed (Finset.univ : Finset I) A budget
    (fun a _ => ⟨(hA a).1,(hA a).2.2.1.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)),
      add_nonneg zero_le_one (h a).2.1⟩) (fun a _ => hb a)
  refine ⟨N, ?_, hNw, hNg.trans (Real.exp_le_exp.mpr (Finset.sum_le_sum fun a _ => (hA a).2.2.2.1)), ?_⟩
  · rw [hNd]
    dsimp only [C₀]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    have hL : 1 ≤ K^d*(J+1) := Nat.mul_pos (Nat.pow_pos hK) (Nat.succ_pos J)
    rw [Nat.add_mul, Nat.add_mul, one_mul]
    exact Nat.add_le_add (hA a).2.1 hL
  · intro x hx
    have hI' := Finset.sum_subtype (p := fun a => a ∈ T) (F := Finset.Subtype.fintype T) T (fun _ => Iff.rfl)
      (fun a => taylorTerm K a f x)
    rw [taylorGrid_sum_terms, hNe x.ofLp hx]
    change (|(∑ a ∈ T, taylorTerm K a f x) - ∑ a : I, (A a).scalar x.ofLp| ≤ _)
    rw [hI', ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a : I, |taylorTerm K a.val f x-(A a).scalar x.ofLp| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : I, E a*e := Finset.sum_le_sum fun a _ => (hA a).2.2.2.2 x hx
      _ = _ := by rw [← Finset.sum_mul]

theorem lnn_holder_approx {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : (d:ℝ)/2+1 < s) :
    ∃ C G : ℝ, ∃ W : ℕ, 1 ≤ C ∧ 1 ≤ G ∧ 0 < W ∧
      ∀ {B₀ : ℝ} {f : Point d → ℝ}, 0 ≤ B₀ → HolderOnCube s B₀ f →
        ∀ D : ℕ, 0 < D → ∃ N : Network d 1,
          IsSSNN N (targetDepth C D) W (max 1 B₀ * G) ∧
          uniformError f N ≤ C * B₀ * (D : ℝ)^(-s/(d:ℝ)) := by
  obtain ⟨C,W,G,E,hE,hA⟩ := taylorGrid_ssnn_rate hd hs
  exact holder_grid_rate_finish hd hs hE hA

end LipschitzApproximation
