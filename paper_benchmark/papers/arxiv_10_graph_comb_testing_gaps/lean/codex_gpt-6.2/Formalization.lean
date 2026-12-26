import Mathlib

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

noncomputable section
namespace GraphTesting

/-- An edge is an unordered two-element subset of the vertex set. -/
abbrev Edge (m : ℕ) := {e : Finset (Fin m) // e.card = 2}
abbrev VertexSet (m k : ℕ) := {v : Finset (Fin m) // v.card = k}
abbrev Observation (m : ℕ) := Edge m → ℝ

def edges {m : ℕ} (v : Finset (Fin m)) : Finset (Edge m) :=
  Finset.univ.filter (fun e => e.val ⊆ v)

theorem card_vertexSet (m k : ℕ) : Fintype.card (VertexSet m k) = m.choose k := by
  classical
  let e : VertexSet m k ≃ ↥((Finset.univ : Finset (Fin m)).powersetCard k) :=
    { toFun := fun v => ⟨v.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, v.property⟩⟩
      invFun := fun v => ⟨v.val, (Finset.mem_powersetCard.mp v.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_edges {m : ℕ} (v : Finset (Fin m)) : (edges v).card = v.card.choose 2 := by
  classical
  let e : ↥(edges v) ≃ ↥(v.powersetCard 2) :=
    { toFun := fun x => ⟨x.val.val, Finset.mem_powersetCard.mpr
        ⟨(Finset.mem_filter.mp x.property).2, x.val.property⟩⟩
      invFun := fun x => ⟨⟨x.val, (Finset.mem_powersetCard.mp x.property).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp x.property).1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard]

theorem overlap_edges {m : ℕ} (v w : Finset (Fin m)) :
    edges v ∩ edges w = edges (v ∩ w) := by
  ext e
  simp only [edges, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => Finset.subset_inter h.1 h.2, fun h => ⟨h.trans Finset.inter_subset_left, h.trans Finset.inter_subset_right⟩⟩

theorem overlap_card {m : ℕ} (v w : Finset (Fin m)) :
    (edges v ∩ edges w).card = (v ∩ w).card.choose 2 := by
  rw [overlap_edges, card_edges]

/-- Uniform expectation over the k-subsets of [m], the prior of (8). -/
def priorMean {m k : ℕ} (f : VertexSet m k → ℝ) : ℝ :=
  (∑ v, f v) / (m.choose k : ℝ)

theorem priorMean_le {m k : ℕ} (hk : k ≤ m) {f : VertexSet m k → ℝ} {C : ℝ}
    (h : ∀ v, f v ≤ C) : priorMean f ≤ C := by
  unfold priorMean
  apply (div_le_iff₀ (by exact_mod_cast Nat.choose_pos hk)).2
  calc
    ∑ v, f v ≤ ∑ _v : VertexSet m k, C := Finset.sum_le_sum (fun v _ => h v)
    _ = C * (m.choose k : ℝ) := by simp [card_vertexSet, mul_comm]

def overlapMean (m k : ℕ) (f : ℕ → ℝ) : ℝ :=
  priorMean (fun v : VertexSet m k => priorMean (fun w : VertexSet m k => f (v.val ∩ w.val).card))

/-- The expectation of the binomial law, using its probability mass function. -/
def binomialMean (k : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * p^j * (1-p)^(k-j) * f j

/-- Hoeffding (1963), Theorem 4: sampling without replacement is dominated
in convex order by sampling with replacement. Applied to a population of
m zeros and ones, with k ones and k draws. -/
axiom hoeffding_convex_order {m k : ℕ} (hk : k ≤ m) (hm : 0 < m)
    (v : VertexSet m k) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ici 0) f) :
    priorMean (fun w : VertexSet m k => f ((v.val ∩ w.val).card : ℝ)) ≤
    binomialMean k ((k : ℝ)/m) (fun j => f j)

def bernoulliProductMean (k : ℕ) (p : ℝ) (f : Finset (Fin k) → ℝ) : ℝ :=
  ∑ s : Finset (Fin k), p^s.card * (1-p)^(k-s.card) * f s

/-- The count of independent Bernoulli coordinates has the binomial mass function. -/
theorem bernoulli_count (k : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    bernoulliProductMean k p (fun s => f s.card) = binomialMean k p f := by
  unfold bernoulliProductMean binomialMean
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (k+1))
    (g := fun s : Finset (Fin k) => s.card) (fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_card (Finset.subset_univ s))))]
  apply Finset.sum_congr rfl
  intro j hj
  have he : Finset.univ.filter (fun s : Finset (Fin k) => s.card = j) = (Finset.univ : Finset (Fin k)).powersetCard j := by
    ext s; simp [Finset.mem_powersetCard]
  rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2]), he]
  calc
    _ = ∑ _s ∈ (Finset.univ : Finset (Fin k)).powersetCard j, p^j*(1-p)^(k-j)*f j := by
      apply Finset.sum_congr rfl
      intro s hs
      dsimp only
      rw [(Finset.mem_powersetCard.mp hs).2]
    _ = _ := by simp [Finset.card_powersetCard, mul_assoc]

/-- Finner (1992), Theorem 2.1, for all unordered pairs of independent
Bernoulli coordinates. The factors use the same function of the count of
selected endpoints. Each vertex belongs to k-1 pairs. -/
axiom finner_pair_product {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    bernoulliProductMean k p (fun s => ∏ e : Edge k, g (e.val ∩ s).card) ≤
      (binomialMean 2 p (fun j => (g j)^(k-1))) ^ ((k.choose 2 : ℝ)/((k : ℝ)-1))

theorem pair_selected {k : ℕ} (s : Finset (Fin k)) (e : Edge k) :
    (e.val ∩ s).card = 2 ↔ e ∈ edges s := by
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have he : e.val ∩ s = e.val := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h, e.property])
    exact Finset.inter_eq_left.mp he
  · intro h
    rw [Finset.inter_eq_left.mpr h, e.property]

theorem bernoulli_pair_exp {k : ℕ} (s : Finset (Fin k)) (t : ℝ) :
    (∏ e : Edge k, Real.exp (if (e.val ∩ s).card = 2 then t else 0)) = Real.exp (t * (s.card.choose 2 : ℝ)) := by
  rw [← Real.exp_sum]
  congr 1
  simp_rw [pair_selected]
  rw [← Finset.sum_filter]
  simp [card_edges, mul_comm]

/-- Finner applied to the exponential pair factors, including the Bernoulli
pair MGF calculation in equation (18). -/
theorem finner_bernoulli_pairs {k : ℕ} (hk : 2 ≤ k) {p t : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (_ht : 0 ≤ t) :
    binomialMean k p (fun j => Real.exp (t * (j.choose 2 : ℝ))) ≤
      (1 + p^2 * (Real.exp (t * ((k : ℝ)-1)) - 1)) ^ ((k : ℝ)/2) := by
  have h := finner_pair_product hk hp hp1 (fun j => Real.exp (if j=2 then t else 0)) (fun _ => Real.exp_nonneg _)
  simp only [bernoulli_pair_exp] at h
  rw [bernoulli_count k p (fun j => Real.exp (t * (j.choose 2 : ℝ)))] at h
  have hmgf : binomialMean 2 p (fun j => Real.exp (if j = 2 then t else 0) ^ (k-1)) =
      1 + p^2*(Real.exp (t*((k : ℝ)-1))-1) := by
    unfold binomialMean
    norm_num [Finset.sum_range_succ, ← Real.exp_nat_mul, Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  have hexp : (k.choose 2 : ℝ)/((k : ℝ)-1) = (k : ℝ)/2 := by
    have hNat : k.choose 2 * 2 = k*(k-1) := by rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
    have hReal := congrArg (fun n : ℕ => (n : ℝ)) hNat
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at hReal
    have hne : (k : ℝ)-1 ≠ 0 := by
      have hh : 2 ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    field_simp
    linarith
  rw [hmgf, hexp] at h
  exact h

theorem binomial_mgf (k : ℕ) (p t : ℝ) :
    binomialMean k p (fun j => Real.exp (t*j)) = (1+p*(Real.exp t-1))^k := by
  unfold binomialMean
  rw [show 1+p*(Real.exp t-1) = (p*Real.exp t)+(1-p) by ring, add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only
  rw [mul_comm t, Real.exp_nat_mul, mul_pow]
  ring

theorem binomial_norm (k : ℕ) (p : ℝ) : binomialMean k p (fun _ => 1) = 1 := by
  simpa using binomial_mgf k p 0

theorem binomial_firstMoment (k : ℕ) (p : ℝ) : binomialMean k p (fun j => j) = (k : ℝ)*p := by
  cases k with
  | zero => simp [binomialMean]
  | succ k =>
    unfold binomialMean
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    calc
      _ = ∑ j ∈ Finset.range (k+1), ((k+1 : ℕ) : ℝ)*p * ((k.choose j : ℝ)*p^j*(1-p)^(k-j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hc : ((k+1 : ℕ) : ℝ)*(k.choose j : ℝ) = ((k+1).choose (j+1) : ℝ)*(j+1 : ℕ) := by exact_mod_cast Nat.add_one_mul_choose_eq k j
        simp only [Nat.succ_eq_add_one, Nat.add_sub_add_right, pow_succ]
        push_cast at hc ⊢
        linear_combination -(p^j*p*(1-p)^(k-j))*hc
      _ = _ := by
        rw [← Finset.mul_sum]
        have h := binomial_norm k p
        simp only [binomialMean, mul_one] at h
        rw [h, mul_one]

theorem binomial_subPoisson (k : ℕ) {p t : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t) :
    binomialMean k p (fun j => Real.exp (t*j)) ≤ Real.exp ((k : ℝ)*p*(Real.exp t-1)) := by
  rw [binomial_mgf]
  have hnonneg : 0 ≤ p*(Real.exp t-1) := mul_nonneg hp (sub_nonneg.mpr (Real.one_le_exp ht.le))
  calc
    _ ≤ Real.exp (p*(Real.exp t-1))^k := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (p*(Real.exp t-1))]) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Ahle (2022), Corollary 1 (paper Lemma 5), for a finitely supported
nonnegative random variable with integer values. -/
axiom ahle_subPoisson_moment {N : ℕ} (w : ℕ → ℝ) (hw : ∀ j ∈ Finset.range (N+1), 0 ≤ w j)
    (hprob : ∑ j ∈ Finset.range (N+1), w j = 1) (lam : ℝ) (hlam : 0 < lam)
    (hmean : ∑ j ∈ Finset.range (N+1), w j*(j : ℝ) = lam)
    (hmgf : ∀ t : ℝ, 0 < t → (∑ j ∈ Finset.range (N+1), w j*Real.exp (t*j)) ≤ Real.exp (lam*(Real.exp t-1)))
    {r : ℕ} (hr : 0 < r) :
    (∑ j ∈ Finset.range (N+1), w j*(j : ℝ)^r) ≤ ((r : ℝ)/Real.log (1+(r : ℝ)/lam))^r

theorem ahle_binomial_moment {k : ℕ} {p : ℝ} (hk : 0 < k)
    (hp : 0 < p) (hp1 : p ≤ 1) {r : ℕ} (hr : 0 < r) :
    binomialMean k p (fun j => (j : ℝ)^r) ≤
      ((r : ℝ) / Real.log (1 + (r : ℝ) / ((k : ℝ)*p))) ^ r := by
  apply ahle_subPoisson_moment (fun j => (k.choose j : ℝ)*p^j*(1-p)^(k-j))
  · intro j hj
    have h : 0 ≤ 1-p := by linarith
    positivity
  · simpa [binomialMean] using binomial_norm k p
  · positivity
  · exact binomial_firstMoment k p
  · intro t ht
    exact binomial_subPoisson k hp.le hp1 ht
  · exact hr

theorem choose_two_real (j : ℕ) : (j.choose 2 : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
  cases j with
  | zero => norm_num
  | succ j =>
    have h : (j+1).choose 2 * 2 = (j+1)*j := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (j+1)).two_dvd
    have h' : ((j+1).choose 2 : ℝ) * 2 = ((j : ℝ)+1)*j := by exact_mod_cast h
    push_cast
    nlinarith

theorem convex_exp_pairs (t : ℝ) (ht : 0 ≤ t) :
    ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => Real.exp (t * (x*(x-1)/2))) := by
  have hc : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => t*(x*(x-1)/2)) := by
    refine ⟨convex_Ici _, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    have h : 0 ≤ t*a*b*(x-y)^2 := by positivity
    have heq : a*t*(x*(x-1)/2) + b*t*(y*(y-1)/2) - t*((a*x+b*y)*(a*x+b*y-1)/2) = t*a*b*(x-y)^2/2 := by
      rw [show b = 1-a by linarith]
      ring
    linarith
  refine ⟨hc.1, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (Real.exp_le_exp.mpr (hc.2 hx hy ha hb hab)).trans
    (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

theorem binomial_overlap_exp {m k : ℕ} (hk : k ≤ m) (hm : 0 < m) (t : ℝ) (ht : 0 ≤ t) :
    overlapMean m k (fun j => Real.exp (t * (j.choose 2 : ℝ))) ≤
      binomialMean k ((k : ℝ)/m) (fun j => Real.exp (t * (j.choose 2 : ℝ))) := by
  apply priorMean_le hk
  intro v
  simpa only [choose_two_real] using hoeffding_convex_order hk hm v _ (convex_exp_pairs t ht)

theorem binomial_overlap_pow {m k : ℕ} (hk : k ≤ m) (hm : 0 < m) (d : ℕ) :
    overlapMean m k (fun j => (j : ℝ)^d) ≤ binomialMean k ((k : ℝ)/m) (fun j => (j : ℝ)^d) := by
  apply priorMean_le hk
  intro v
  exact hoeffding_convex_order hk hm v _ (convexOn_pow d)


theorem priorMean_mono {m k : ℕ} {f g : VertexSet m k → ℝ} (h : ∀ v, f v ≤ g v) :
    priorMean f ≤ priorMean g := by
  unfold priorMean
  gcongr
  exact h _

theorem overlapMean_mono {m k : ℕ} {f g : ℕ → ℝ} (h : ∀ j, f j ≤ g j) :
    overlapMean m k f ≤ overlapMean m k g := by
  apply priorMean_mono
  intro v
  apply priorMean_mono
  intro w
  exact h _

theorem priorMean_const {m k : ℕ} (hk : k ≤ m) (c : ℝ) :
    priorMean (fun _ : VertexSet m k => c) = c := by
  have h : (m.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  simp [priorMean, card_vertexSet, h]

theorem priorMean_mul {m k : ℕ} (c : ℝ) (f : VertexSet m k → ℝ) :
    priorMean (fun v => c * f v) = c * priorMean f := by
  unfold priorMean
  rw [← Finset.mul_sum, mul_div_assoc]

theorem priorMean_sum {m k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → VertexSet m k → ℝ) :
    priorMean (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, priorMean (f i) := by
  simp only [priorMean, Finset.sum_div]
  exact Finset.sum_comm

def fullOverlap (m k : ℕ) (μ : ℝ) : ℝ :=
  overlapMean m k (fun j => Real.exp (μ^2 * (j.choose 2 : ℝ)))

def truncatedOverlap (m k D : ℕ) (μ : ℝ) : ℝ :=
  overlapMean m k (fun j => ∑ d ∈ Finset.range (D+1), (μ^2 * (j.choose 2 : ℝ))^d / (d.factorial : ℝ))

/-- B.3, equation (18). -/
theorem finner_exponential_bound {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (μ : ℝ) :
    fullOverlap m k μ ≤ Real.exp ((k : ℝ)^3 / (2*(m : ℝ)^2) *
      (Real.exp (μ^2 * k) - 1)) := by
  have hm : 0 < m := by omega
  have hp : 0 ≤ (k : ℝ) / m := by positivity
  have hp1 : (k : ℝ)/m ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simpa using (show (k : ℝ) ≤ m by exact_mod_cast hkm))
  have hx : 0 ≤ ((k : ℝ)/m)^2 * (Real.exp (μ^2 * ((k : ℝ)-1))-1) := by
    apply mul_nonneg (sq_nonneg _)
    have : 0 ≤ (k : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega))
    exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (sq_nonneg _) this))
  calc
    fullOverlap m k μ ≤ binomialMean k ((k : ℝ)/m) (fun j => Real.exp (μ^2 * (j.choose 2 : ℝ))) :=
      binomial_overlap_exp hkm hm _ (sq_nonneg _)
    _ ≤ (1 + ((k : ℝ)/m)^2 * (Real.exp (μ^2*((k : ℝ)-1))-1)) ^ ((k : ℝ)/2) :=
      finner_bernoulli_pairs hk hp hp1 (sq_nonneg _)
    _ ≤ (Real.exp (((k : ℝ)/m)^2 * (Real.exp (μ^2*((k : ℝ)-1))-1))) ^ ((k : ℝ)/2) := by
      apply Real.rpow_le_rpow (by linarith) _ (by positivity)
      linarith [Real.add_one_le_exp (((k : ℝ)/m)^2 * (Real.exp (μ^2*((k : ℝ)-1))-1))]
    _ = Real.exp ((k : ℝ)^3 / (2*(m : ℝ)^2) * (Real.exp (μ^2*((k : ℝ)-1))-1)) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      gcongr
      nlinarith [sq_nonneg μ]

/-- Sparse branch of Lemma 3, with the signal condition squared. -/
theorem lemma3_sparse {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (μ δ : ℝ)
    (hδ : 0 < δ) (hs : (k : ℝ)^3 / (m : ℝ)^2 ≤ (m : ℝ)^(-δ))
    (hμ : μ^2 * k ≤ δ * Real.log m) : fullOverlap m k μ ≤ Real.exp (1/2) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hE : Real.exp (μ^2 * k) ≤ (m : ℝ)^δ := by
    rw [Real.rpow_def_of_pos hm, mul_comm (Real.log _) δ]
    exact Real.exp_le_exp.mpr hμ
  have h := finner_exponential_bound hk hkm μ
  apply h.trans (Real.exp_le_exp.mpr ?_)
  have h1 : 0 ≤ Real.exp (μ^2 * k) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  calc
    _ = ((k : ℝ)^3/(m : ℝ)^2) * (Real.exp (μ^2*k)-1)/2 := by ring
    _ ≤ (m : ℝ)^(-δ) * (m : ℝ)^δ / 2 := by gcongr; linarith
    _ = 1/2 := by rw [← Real.rpow_add hm]; simp

/-- Dense branch of Lemma 3. -/
theorem lemma3_dense {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (μ c C : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (hμ0 : 0 ≤ μ)
    (hd : c ≤ (k : ℝ)^3 / (m : ℝ)^2) (hμ : μ ≤ C * m / (k : ℝ)^2) :
    fullOverlap m k μ ≤ Real.exp (C^2/2 * Real.exp (C^2/c)) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hq : μ^2 ≤ (C*m/(k : ℝ)^2)^2 := by gcongr
  have hh : μ^2*(k : ℝ)^4 ≤ C^2*(m : ℝ)^2 := by
    calc
      _ ≤ (C*m/(k : ℝ)^2)^2*(k : ℝ)^4 := by gcongr
      _ = _ := by field_simp
  have hb : μ^2*k ≤ C^2/c := by
    apply (le_div_iff₀ hc).2
    have hd' := (le_div_iff₀ (sq_pos_of_pos hm)).1 hd
    have hmul := mul_le_mul_of_nonneg_left hd' (sq_nonneg μ)
    apply (le_of_mul_le_mul_right ?_ (sq_pos_of_pos hm))
    nlinarith
  have hex : Real.exp (μ^2*k)-1 ≤ (μ^2*k)*Real.exp (μ^2*k) := by
    have he := Real.add_one_le_exp (-(μ^2*k))
    have he' := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (μ^2*k))
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)] at he'
    nlinarith
  refine (finner_exponential_bound hk hkm μ).trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ (k : ℝ)^3/(2*(m : ℝ)^2) * ((μ^2*k)*Real.exp (μ^2*k)) := by gcongr
    _ = (μ^2*(k : ℝ)^4 / (m : ℝ)^2 / 2) * Real.exp (μ^2*k) := by ring
    _ ≤ C^2/2 * Real.exp (C^2/c) := by
      gcongr
      exact (div_le_iff₀ (sq_pos_of_pos hm)).2 hh

/-- Each overlap moment is dominated by a binomial moment of twice the order. -/
theorem overlap_moment_bound {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (d : ℕ) (hd : 0 < d) :
    overlapMean m k (fun j => (j.choose 2 : ℝ)^d) ≤
      (1/2 : ℝ)^d * ((2*(d : ℝ)) / Real.log (1 + 2*(d : ℝ)*m/(k : ℝ)^2))^(2*d) := by
  have hm : 0 < m := by omega
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hp : 0 < (k : ℝ)/m := by positivity
  have hp1 : (k : ℝ)/m ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simpa using (show (k : ℝ) ≤ m by exact_mod_cast hkm))
  calc
    _ ≤ overlapMean m k (fun j => (1/2 : ℝ)^d * (j : ℝ)^(2*d)) := by
      apply overlapMean_mono
      intro j
      rw [pow_mul, ← mul_pow]
      gcongr
      rw [choose_two_real]
      nlinarith [show 0 ≤ (j : ℝ) by positivity]
    _ = (1/2 : ℝ)^d * overlapMean m k (fun j => (j : ℝ)^(2*d)) := by
      simp only [overlapMean, priorMean_mul]
    _ ≤ (1/2 : ℝ)^d * binomialMean k ((k : ℝ)/m) (fun j => (j : ℝ)^(2*d)) := by
      gcongr
      exact binomial_overlap_pow hkm hm _
    _ ≤ _ := by
      gcongr
      have h := ahle_binomial_moment (show 0 < k by omega) hp hp1 (show 0 < 2*d by omega)
      push_cast at h
      convert h using 2 <;> field_simp <;> ring

/-- Equation (19) of B.4. -/
theorem low_degree_series {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (D : ℕ) (μ : ℝ) :
    truncatedOverlap m k D μ ≤
      1 + ∑ i ∈ Finset.range D, (2*μ^2)^(i+1) / ((i+1).factorial : ℝ) *
        ((i+1 : ℕ) / Real.log (1 + 2*(i+1 : ℕ)*m/(k : ℝ)^2))^(2*(i+1)) := by
  unfold truncatedOverlap overlapMean
  simp_rw [priorMean_sum]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, priorMean_const hkm]
  rw [add_comm]

  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i hi
  let d := i+1
  change priorMean (fun v : VertexSet m k => priorMean (fun w : VertexSet m k =>
    (μ^2 * ((v.val ∩ w.val).card.choose 2 : ℝ))^d / (d.factorial : ℝ))) ≤ _
  have he : ∀ j : ℕ, (μ^2*(j.choose 2 : ℝ))^d / (d.factorial : ℝ) =
      ((μ^2)^d / (d.factorial : ℝ)) * (j.choose 2 : ℝ)^d := by
    intro j; rw [mul_pow]; ring
  simp only [he, priorMean_mul]
  calc
    _ ≤ (μ^2)^d / (d.factorial : ℝ) * ((1/2 : ℝ)^d *
        ((2*(d : ℝ)) / Real.log (1+2*(d : ℝ)*m/(k : ℝ)^2))^(2*d)) := by
      gcongr
      exact overlap_moment_bound hk hkm d (by omega)
    _ = _ := by
      change _ = (2*μ^2)^d / (d.factorial : ℝ) * ((d : ℝ) / Real.log (1+2*(d : ℝ)*m/(k : ℝ)^2))^(2*d)
      rw [show (2*(d : ℝ)) / Real.log (1+2*(d : ℝ)*m/(k : ℝ)^2) = 2*((d : ℝ)/Real.log (1+2*(d : ℝ)*m/(k : ℝ)^2)) by ring, mul_pow, ← pow_mul, show (2:ℝ)^(2*d) = (4:ℝ)^d by rw [pow_mul]; norm_num, ← mul_assoc, div_mul_eq_mul_div]
      have heq : (1/2 : ℝ)^d * (4:ℝ)^d = (2:ℝ)^d := by rw [← mul_pow]; norm_num
      rw [mul_pow 2, pow_mul μ]
      rw [show (μ^2)^d * (1/2 : ℝ)^d / (d.factorial : ℝ) * (4^d * ((d : ℝ) / Real.log (1+2*(d : ℝ)*m/(k : ℝ)^2))^(2*d)) = ((1/2 : ℝ)^d * 4^d) * ((μ^2)^d / (d.factorial : ℝ) * ((d : ℝ) / Real.log (1+2*(d : ℝ)*m/(k : ℝ)^2))^(2*d)) by ring, heq]
      ring

/-- The geometric series bound used in the sparse-degree regime. -/
theorem half_geometric (D : ℕ) : (∑ i ∈ Finset.range D, (1/2 : ℝ)^(i+1)) ≤ 1 := by
  have h : (∑ i ∈ Finset.range D, (1/2 : ℝ)^(i+1)) + (1/2 : ℝ)^D = 1 := by
    induction D with
    | zero => simp
    | succ D ih =>
      rw [Finset.sum_range_succ, pow_succ (1/2 : ℝ) D]
      nlinarith
  linarith [pow_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)) D]

/-- A finite-series comparison in the first regime of Lemma 4. The paper
uses consecutive-term ratios; bounding d^d/d! by e^d gives the same
geometric majorant with a constant sufficient for its signal condition. -/
theorem lemma4_sparse {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (D : ℕ) (μ L : ℝ)
    (hL : 0 < L) (hlog : L ≤ Real.log ((m : ℝ)/(k : ℝ)^2))
    (hμ : 2 * Real.exp 1 * μ^2 * D / L^2 ≤ 1/2) :
    truncatedOverlap m k D μ ≤ 2 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  refine (low_degree_series hk hkm D μ).trans ?_
  have hs : ∀ i ∈ Finset.range D, (2*μ^2)^(i+1) / ((i+1).factorial : ℝ) *
      ((i+1 : ℕ) / Real.log (1+2*(i+1 : ℕ)*m/(k : ℝ)^2))^(2*(i+1)) ≤ (1/2 : ℝ)^(i+1) := by
    intro i hi
    let d := i+1
    have hd : 0 < (d : ℝ) := by positivity
    have hdD : (d : ℝ) ≤ D := by exact_mod_cast (show d ≤ D by simpa [d] using Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    have hlog' : L ≤ Real.log (1+2*(d : ℝ)*m/(k : ℝ)^2) := by
      refine hlog.trans (Real.log_le_log (by positivity) ?_)
      have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      have h : (m : ℝ)/(k : ℝ)^2 ≤ 2*(d : ℝ)*m/(k : ℝ)^2 := by
        gcongr; nlinarith
      linarith
    have hfac : 0 < (d.factorial : ℝ) := by positivity
    have hExp : (d : ℝ)^d / (d.factorial : ℝ) ≤ (Real.exp 1)^d := by
      rw [← Real.exp_nat_mul, mul_one]
      calc
        _ ≤ ∑ j ∈ Finset.range (d+1), (d : ℝ)^j/(j.factorial : ℝ) :=
          Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))
        _ ≤ _ := Real.sum_le_exp_of_nonneg hd.le _
    change (2*μ^2)^d / (d.factorial : ℝ) * ((d : ℝ)/Real.log (1+2*(d : ℝ)*m/(k : ℝ)^2))^(2*d) ≤ _
    calc
      _ ≤ (2*μ^2)^d / (d.factorial : ℝ) * ((d : ℝ)/L)^(2*d) := by
        have hpos : 0 < Real.log (1+2*(d : ℝ)*m/(k : ℝ)^2) := hL.trans_le hlog'
        gcongr
      _ = ((d : ℝ)^d / (d.factorial : ℝ)) * (2*μ^2*d/L^2)^d := by
        rw [pow_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_pow, ← mul_pow]
        congr 2
        ring
      _ ≤ (Real.exp 1)^d * (2*μ^2*d/L^2)^d := by gcongr
      _ = (2*Real.exp 1*μ^2*d/L^2)^d := by rw [← mul_pow]; congr 1; ring
      _ ≤ (1/2 : ℝ)^d := by
        apply pow_le_pow_left₀ (by positivity)
        exact (show 2*Real.exp 1*μ^2*d/L^2 ≤ 2*Real.exp 1*μ^2*D/L^2 by gcongr).trans hμ
  linarith [Finset.sum_le_sum hs, half_geometric D]

/-- Dense-degree regime of Lemma 4. -/
theorem lemma4_dense {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (D : ℕ) (μ : ℝ)
    (hD : (D : ℝ) ≤ (k : ℝ)^2/m) :
    truncatedOverlap m k D μ ≤ Real.exp (2*μ^2*(k : ℝ)^4/(m : ℝ)^2) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  refine (low_degree_series hk hkm D μ).trans ?_
  have hs : ∀ i ∈ Finset.range D, (2*μ^2)^(i+1) / ((i+1).factorial : ℝ) *
      ((i+1 : ℕ) / Real.log (1+2*(i+1 : ℕ)*m/(k : ℝ)^2))^(2*(i+1)) ≤
      (2*μ^2*(k : ℝ)^4/(m : ℝ)^2)^(i+1) / ((i+1).factorial : ℝ) := by
    intro i hi
    let d := i+1
    have hd : 0 < (d : ℝ) := by positivity
    have hdD : (d : ℝ) ≤ D := by exact_mod_cast (show d ≤ D by simpa [d] using Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    let x : ℝ := (d : ℝ)*m/(k : ℝ)^2
    have hx : 0 < x := by dsimp [x]; positivity
    have hx1 : x ≤ 1 := by
      dsimp [x]
      apply (div_le_iff₀ (by positivity)).2
      have h := (le_div_iff₀ hm).1 (hdD.trans hD)
      linarith
    have hlog : x ≤ Real.log (1+2*x) := by
      refine le_trans ?_ (Real.le_log_one_add_of_nonneg (show 0 ≤ 2*x by positivity))
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]
    change (2*μ^2)^d / (d.factorial : ℝ) * ((d : ℝ)/Real.log (1+2*(d : ℝ)*m/(k : ℝ)^2))^(2*d) ≤ _
    have he : Real.log (1+2*(d : ℝ)*m/(k : ℝ)^2) = Real.log (1+2*x) := by congr 1; dsimp [x]; ring
    rw [he]
    calc
      _ ≤ (2*μ^2)^d / (d.factorial : ℝ) * ((d : ℝ)/x)^(2*d) := by
        have hpos : 0 < Real.log (1+2*x) := hx.trans_le hlog
        gcongr
      _ = _ := by
        have heq : (d : ℝ)/x = (k : ℝ)^2/m := by dsimp [x]; field_simp
        change _ = (2*μ^2*(k : ℝ)^4/(m : ℝ)^2)^d / (d.factorial : ℝ)
        rw [heq, pow_mul, div_mul_eq_mul_div, ← mul_pow]
        congr 2
        ring
  calc
    _ ≤ 1 + ∑ i ∈ Finset.range D, (2*μ^2*(k : ℝ)^4/(m : ℝ)^2)^(i+1)/((i+1).factorial : ℝ) := by gcongr; exact hs _ ‹_›
    _ = ∑ i ∈ Finset.range (D+1), (2*μ^2*(k : ℝ)^4/(m : ℝ)^2)^i/(i.factorial : ℝ) := by rw [Finset.sum_range_succ']; simp; ring
    _ ≤ _ := Real.sum_le_exp_of_nonneg (by positivity) _

/-! Gaussian graph model, with the exact product laws and uniform mixture. -/

def gaussianProduct {m : ℕ} (a : Edge m → ℝ) : Measure (Observation m) :=
  Measure.pi (fun e => gaussianReal (a e) 1)

instance gaussianProduct_probability {m : ℕ} (a : Edge m → ℝ) :
    IsProbabilityMeasure (gaussianProduct a) := by unfold gaussianProduct; infer_instance

def nullLaw (m : ℕ) : Measure (Observation m) := gaussianProduct (fun _ => 0)
instance nullLaw_probability (m : ℕ) : IsProbabilityMeasure (nullLaw m) := by
  unfold nullLaw; infer_instance

def plantedLaw {m k : ℕ} (μ : ℝ) (v : VertexSet m k) : Measure (Observation m) :=
  gaussianProduct (fun e => if e ∈ edges v.val then μ else 0)
instance plantedLaw_probability {m k : ℕ} (μ : ℝ) (v : VertexSet m k) :
    IsProbabilityMeasure (plantedLaw μ v) := by unfold plantedLaw; infer_instance

def alternative (m k : ℕ) (μ : ℝ) : Measure (Observation m) :=
  ((m.choose k : ℝ≥0∞)⁻¹) • ∑ v : VertexSet m k, plantedLaw μ v

theorem alternative_apply {m k : ℕ} (μ : ℝ) (A : Set (Observation m)) :
    alternative m k μ A = (m.choose k : ℝ≥0∞)⁻¹ * ∑ v : VertexSet m k, plantedLaw μ v A := by
  simp [alternative, Measure.smul_apply, Measure.finset_sum_apply]

theorem alternative_probability {m k : ℕ} (hkm : k ≤ m) (μ : ℝ) :
    IsProbabilityMeasure (alternative m k μ) := by
  constructor
  rw [alternative_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, card_vertexSet, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.choose_pos hkm).ne') (ENNReal.natCast_ne_top _)

theorem alternative_real {m k : ℕ} (μ : ℝ) (A : Set (Observation m)) :
    (alternative m k μ).real A = priorMean (fun v : VertexSet m k => (plantedLaw μ v).real A) := by
  rw [measureReal_def, alternative_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp [priorMean, measureReal_def, div_eq_mul_inv, mul_comm]

/-- A test is its measurable rejection region. -/
abbrev Test (m : ℕ) := {A : Set (Observation m) // MeasurableSet A}

def risk {m : ℕ} (k : ℕ) (μ : ℝ) (A : Test m) : ℝ :=
  (nullLaw m).real A.val + (alternative m k μ).real A.valᶜ

theorem risk_nonneg {m k : ℕ} (μ : ℝ) (A : Test m) : 0 ≤ risk k μ A := by
  exact add_nonneg measureReal_nonneg measureReal_nonneg

/-- The full likelihood ratio, as a Radon--Nikodym derivative. -/
def likelihood (m k : ℕ) (μ : ℝ) (y : Observation m) : ℝ :=
  ((alternative m k μ).rnDeriv (nullLaw m) y).toReal

def fullSecond (m k : ℕ) (μ : ℝ) : ℝ :=
  ∫ y, (likelihood m k μ y)^2 ∂(nullLaw m)

/-- The squared norm of the degree-D projection is represented by its
variational characterization (Equation (6) of Lemma 2, Bandeira et al. (2022)). -/
def polynomialMean {m : ℕ} (P : Measure (Observation m)) (f : MvPolynomial (Edge m) ℝ) : ℝ :=
  ∫ y, MvPolynomial.eval y f ∂P

def polynomialVariance {m : ℕ} (P : Measure (Observation m)) (f : MvPolynomial (Edge m) ℝ) : ℝ :=
  ∫ y, (MvPolynomial.eval y f - polynomialMean P f)^2 ∂P

def degreeRatios (m k D : ℕ) (μ : ℝ) : Set ℝ :=
  insert 0 {r : ℝ | ∃ f : MvPolynomial (Edge m) ℝ,
    f.totalDegree ≤ D ∧ 0 < polynomialVariance (nullLaw m) f ∧
      r = (polynomialMean (alternative m k μ) f - polynomialMean (nullLaw m) f)^2 /
        polynomialVariance (nullLaw m) f}

def lowDegreeSecond (m k D : ℕ) (μ : ℝ) : ℝ :=
  1 + sSup (degreeRatios m k D μ)

/-- External Gaussian likelihood-ratio overlap identities, Proposition 1
(Arias-Castro et al. 2008; Banks et al. 2017; Hopkins 2018; Kunisky et al. 2019).
The statement uses arbitrary clique edge intersections, which are converted
to vertex-overlap counts by `overlap_card` below. -/
axiom gaussian_full_overlap {m k : ℕ} (hkm : k ≤ m) (μ : ℝ) :
    alternative m k μ ≪ nullLaw m ∧
    Integrable (fun y => (likelihood m k μ y)^2) (nullLaw m) ∧
    fullSecond m k μ = priorMean (fun v : VertexSet m k => priorMean (fun w : VertexSet m k =>
      Real.exp (μ^2 * ((edges v.val ∩ edges w.val).card : ℝ))))

axiom gaussian_low_degree_overlap {m k : ℕ} (hkm : k ≤ m) (μ : ℝ) (D : ℕ) :
    lowDegreeSecond m k D μ = priorMean (fun v : VertexSet m k => priorMean (fun w : VertexSet m k =>
      ∑ d ∈ Finset.range (D+1), (μ^2 * ((edges v.val ∩ edges w.val).card : ℝ))^d / (d.factorial : ℝ)))

theorem proposition1_full {m k : ℕ} (hkm : k ≤ m) (μ : ℝ) : fullSecond m k μ = fullOverlap m k μ := by
  rw [(gaussian_full_overlap hkm μ).2.2]
  simp only [overlap_card, fullOverlap, overlapMean]

theorem proposition1_low_degree {m k : ℕ} (hkm : k ≤ m) (μ : ℝ) (D : ℕ) :
    lowDegreeSecond m k D μ = truncatedOverlap m k D μ := by
  rw [gaussian_low_degree_overlap hkm μ D]
  simp only [overlap_card, truncatedOverlap, overlapMean]

/-- Bretagnolle--Huber inequality in its testing form (Tsybakov 2009,
Section 2.4.1), the inequality (16) used in the proof of Lemma 1. -/
axiom bretagnolle_huber {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hLog : Integrable (fun y => Real.log ((P.rnDeriv Q y).toReal)) P)
    (A : Set Ω) (hA : MeasurableSet A) :
    1 - Real.sqrt (1 - Real.exp (-(∫ y, Real.log ((P.rnDeriv Q y).toReal) ∂P))) ≤
      Q.real A + P.real Aᶜ

/-- Jensen's step in B.1, using the tangent bound for log. -/
theorem log_likelihood_le {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (h2 : Integrable (fun y => ((P.rnDeriv Q y).toReal)^2) Q) {C : ℝ} (hC : 0 < C)
    (hbound : (∫ y, ((P.rnDeriv Q y).toReal)^2 ∂Q) ≤ C) :
    Integrable (fun y => Real.log ((P.rnDeriv Q y).toReal)) P ∧
      (∫ y, Real.log ((P.rnDeriv Q y).toReal) ∂P) ≤ Real.log C := by
  let L := fun y => (P.rnDeriv Q y).toReal
  have hLm : Measurable L := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hL : Integrable L P := by
    apply (integrable_rnDeriv_smul_iff hPQ).mp
    simpa [L, smul_eq_mul, pow_two] using h2
  have hLP : ∀ᵐ y ∂P, 0 < L y := by
    filter_upwards [Measure.rnDeriv_pos hPQ, hPQ.ae_le (Measure.rnDeriv_lt_top P Q)] with y hpos htop
    exact ENNReal.toReal_pos hpos.ne' htop.ne
  have hlogInt : Integrable (fun y => Real.log (L y)) P := by
    apply (integrable_rnDeriv_smul_iff hPQ).mp
    apply (h2.add (integrable_const (1:ℝ))).mono' (by fun_prop)
    filter_upwards [] with y
    change |L y * Real.log (L y)| ≤ L y ^ 2 + 1
    have hn : 0 ≤ L y := ENNReal.toReal_nonneg
    rcases hn.eq_or_lt with hz | hp
    · simp [← hz]
    · have hlog := Real.log_le_sub_one_of_pos hp
      have hlogInv := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [Real.log_inv] at hlogInv
      have hu := mul_le_mul_of_nonneg_left hlog hn
      have hl := mul_le_mul_of_nonneg_left hlogInv hn
      rw [mul_sub, mul_inv_cancel₀ hp.ne', mul_one] at hl
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hchange : ∫ y, L y ∂P = ∫ y, L y^2 ∂Q := by
    simpa [L, smul_eq_mul, pow_two] using (integral_rnDeriv_smul (f := L) hPQ).symm
  refine ⟨hlogInt, ?_⟩
  calc
    _ ≤ ∫ y, Real.log C + L y/C - 1 ∂P := by
      apply integral_mono_ae hlogInt (((integrable_const _).add (hL.div_const C)).sub (integrable_const _))
      filter_upwards [hLP] with y hy
      have h := Real.log_le_sub_one_of_pos (div_pos hy hC)
      rw [Real.log_div hy.ne' hC.ne'] at h
      change Real.log (L y) ≤ Real.log C + L y/C-1
      linarith
    _ = Real.log C + (∫ y, L y ∂P)/C - 1 := by
      have hi : Integrable (fun y => Real.log C + L y/C) P := (integrable_const _).add (hL.div_const C)
      rw [integral_sub hi (integrable_const (1:ℝ)), integral_add (integrable_const (Real.log C)) (hL.div_const C), integral_div]
      simp
    _ ≤ Real.log C := by rw [hchange]; have hh := (div_le_iff₀ hC).2 (by simpa [L] using hbound : (∫ y, L y^2 ∂Q) ≤ 1*C); linarith

theorem lemma1 {m k : ℕ} (hkm : k ≤ m) (μ C : ℝ) (hC : 1 < C)
    (hbound : fullSecond m k μ ≤ C) (A : Test m) :
    1 - Real.sqrt (1-C⁻¹) ≤ risk k μ A := by
  letI := alternative_probability hkm μ
  obtain ⟨hac, hi, _⟩ := gaussian_full_overlap hkm μ
  obtain ⟨hlog, hj⟩ := log_likelihood_le _ _ hac hi (by linarith : 0 < C) hbound
  refine le_trans ?_ (bretagnolle_huber _ _ hac hlog A.val A.property)
  have he : C⁻¹ ≤ Real.exp (-(∫ y, Real.log (((alternative m k μ).rnDeriv (nullLaw m) y).toReal) ∂(alternative m k μ))) := by
    rw [← Real.exp_log (by linarith : 0 < C), ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg hj)
  gcongr

/-- Every normalized polynomial mean difference is bounded by the full second
moment. This also proves that the supremum in the variational definition of
the low-degree second moment is finite. -/
theorem polynomial_ratio_bound {m k : ℕ} (hkm : k ≤ m) (μ : ℝ)
    (f : MvPolynomial (Edge m) ℝ) (hv : 0 < polynomialVariance (nullLaw m) f) :
    (polynomialMean (alternative m k μ) f - polynomialMean (nullLaw m) f)^2 /
      polynomialVariance (nullLaw m) f ≤ fullSecond m k μ := by
  let P := alternative m k μ
  let Q := nullLaw m
  letI : IsProbabilityMeasure (alternative m k μ) := alternative_probability hkm μ
  letI : IsProbabilityMeasure P := alternative_probability hkm μ
  letI : (alternative m k μ).HaveLebesgueDecomposition (nullLaw m) := Measure.haveLebesgueDecomposition_of_finiteMeasure
  let X : Observation m → ℝ := fun y => MvPolynomial.eval y f
  let g : Observation m → ℝ := fun y => X y - polynomialMean Q f
  let L := likelihood m k μ
  let V := polynomialVariance Q f
  have hgM : Measurable g := (MvPolynomial.continuous_eval (p := f)).measurable.sub measurable_const
  have hLM : Measurable L := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hg2 : Integrable (fun y => g y^2) Q := by
    by_contra h
    have hz := integral_undef h
    exact hv.ne' hz
  have hg : Integrable g Q := by
    apply (hg2.add (integrable_const (1:ℝ))).mono' hgM.aestronglyMeasurable
    filter_upwards [] with y
    change |g y| ≤ g y^2+1
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (g y+1)], by nlinarith [sq_nonneg (g y-1)]⟩
  obtain ⟨hac, hL2, _⟩ := gaussian_full_overlap hkm μ
  have hLg : Integrable (fun y => L y * g y) Q := by
    apply (hL2.add hg2).mono' (hLM.mul hgM).aestronglyMeasurable
    filter_upwards [] with y
    change |L y * g y| ≤ L y^2 + g y^2
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (L y+g y)], by nlinarith [sq_nonneg (L y-g y)]⟩
  have hgP : Integrable g P := (integrable_rnDeriv_smul_iff hac).mp hLg
  have hXP : Integrable X P := by
    have h := hgP.add (integrable_const (polynomialMean Q f))
    convert h using 1
    ext y; simp [g]
  have hchange : (∫ y, L y*g y ∂Q) = polynomialMean P f - polynomialMean Q f := by
    have h := integral_rnDeriv_smul (f := g) hac
    change (∫ y, L y*g y ∂Q) = (∫ y, g y ∂P) at h
    rw [h]
    change (∫ y, X y - polynomialMean Q f ∂P) = _
    rw [integral_sub hXP (integrable_const _)]; simp [polynomialMean, X]
  let B := polynomialMean P f - polynomialMean Q f
  let a := B/V
  have hpos : 0 ≤ ∫ y, (L y-a*g y)^2 ∂Q := integral_nonneg fun y => sq_nonneg _
  have heq : (fun y => (L y-a*g y)^2) = fun y => L y^2 - (2*a)*(L y*g y) + a^2*g y^2 := by
    funext y; ring
  have hi1 : Integrable (fun y => L y^2 - (2*a)*(L y*g y)) Q := hL2.sub (hLg.const_mul (2*a))
  have hi2 : Integrable (fun y => a^2*g y^2) Q := hg2.const_mul (a^2)
  have hi3 : Integrable (fun y => L y^2) Q := hL2
  have hi4 : Integrable (fun y => (2*a)*(L y*g y)) Q := hLg.const_mul (2*a)
  rw [heq, integral_add hi1 hi2, integral_sub hi3 hi4, integral_const_mul, integral_const_mul, hchange] at hpos
  change 0 ≤ fullSecond m k μ - 2*a*B + a^2*V at hpos
  have hv' : 0 < V := hv
  change B^2/V ≤ fullSecond m k μ
  have he : fullSecond m k μ - 2*a*B + a^2*V = fullSecond m k μ - B^2/V := by
    dsimp [a]
    field_simp [hv'.ne']
    ring
  linarith

theorem degreeRatios_bdd {m k : ℕ} (hkm : k ≤ m) (μ : ℝ) (D : ℕ) :
    BddAbove (degreeRatios m k D μ) := by
  refine ⟨fullSecond m k μ, ?_⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl | hr
  · exact integral_nonneg (fun y => sq_nonneg (likelihood m k μ y))
  · obtain ⟨f, hf, hv, rfl⟩ := hr
    exact polynomial_ratio_bound hkm μ f hv

/-- Equation (6), as an inequality for each polynomial in the variational
class. -/
theorem lemma2 {m k D : ℕ} (hkm : k ≤ m) (μ : ℝ) (f : MvPolynomial (Edge m) ℝ)
    (hf : f.totalDegree ≤ D) (hv : 0 < polynomialVariance (nullLaw m) f) :
    (polynomialMean (alternative m k μ) f - polynomialMean (nullLaw m) f)^2 /
      polynomialVariance (nullLaw m) f ≤ lowDegreeSecond m k D μ - 1 := by
  have h := le_csSup (degreeRatios_bdd hkm μ D) (show _ ∈ degreeRatios m k D μ from
    Set.mem_insert_of_mem _ ⟨f, hf, hv, rfl⟩)
  unfold lowDegreeSecond
  linarith

/-! Upper bounds, Appendix B.2. -/

def sumStatistic {m : ℕ} (s : Finset (Edge m)) (y : Observation m) : ℝ := ∑ e ∈ s, y e

theorem gaussian_sum_mgf {m : ℕ} (a : Edge m → ℝ) (s : Finset (Edge m)) (t : ℝ) :
    mgf (sumStatistic s) (gaussianProduct a) t = Real.exp ((∑ e ∈ s, a e)*t + (s.card : ℝ)*t^2/2) := by
  have hmeas : ∀ e : Edge m, Measurable (fun y : Observation m => y e) := fun _ => by fun_prop
  have hind : iIndepFun (fun e (y : Observation m) => y e) (gaussianProduct a) := by
    unfold gaussianProduct
    exact iIndepFun_pi (X := fun _ (x : ℝ) => x) (fun _ => aemeasurable_id)
  have hsum : sumStatistic s = ∑ e ∈ s, (fun y : Observation m => y e) := by ext y; simp [sumStatistic]
  rw [hsum, hind.mgf_sum hmeas]
  have hmap : ∀ e : Edge m, (gaussianProduct a).map (fun y => y e) = gaussianReal (a e) 1 := by
    intro e
    exact (measurePreserving_eval (μ := fun e => gaussianReal (a e) 1) e).map_eq
  simp_rw [mgf_gaussianReal (hmap _), NNReal.coe_one, one_mul, ← Real.exp_sum]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  ring

theorem gaussian_upper_tail {m : ℕ} (a : Edge m → ℝ) (s : Finset (Edge m)) (hs : 0 < s.card)
    (u : ℝ) (hu : ∑ e ∈ s, a e ≤ u) :
    (gaussianProduct a).real {y | u < sumStatistic s y} ≤
      Real.exp (-(u - ∑ e ∈ s, a e)^2 / (2*(s.card : ℝ))) := by
  let t : ℝ := (u - ∑ e ∈ s, a e)/s.card
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu) (by positivity)
  have hi : Integrable (fun y => Real.exp (t * sumStatistic s y)) (gaussianProduct a) := by
    rw [← mgf_pos_iff, gaussian_sum_mgf]
    exact Real.exp_pos _
  refine (measureReal_mono (show {y | u < sumStatistic s y} ⊆ {y | u ≤ sumStatistic s y} from fun _ hy => le_of_lt (show u < sumStatistic s _ from hy))).trans ?_
  refine (measure_ge_le_exp_mul_mgf u ht hi).trans ?_
  rw [gaussian_sum_mgf, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [t]
  have hsc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp
  <;> ring_nf
  <;> linarith

theorem gaussian_lower_tail {m : ℕ} (a : Edge m → ℝ) (s : Finset (Edge m)) (hs : 0 < s.card)
    (u : ℝ) (hu : u ≤ ∑ e ∈ s, a e) :
    (gaussianProduct a).real {y | sumStatistic s y ≤ u} ≤
      Real.exp (-(u - ∑ e ∈ s, a e)^2 / (2*(s.card : ℝ))) := by
  let t : ℝ := (u - ∑ e ∈ s, a e)/s.card
  have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (by positivity)
  have hi : Integrable (fun y => Real.exp (t * sumStatistic s y)) (gaussianProduct a) := by
    rw [← mgf_pos_iff, gaussian_sum_mgf]
    exact Real.exp_pos _
  refine (measure_le_le_exp_mul_mgf u ht hi).trans ?_
  rw [gaussian_sum_mgf, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [t]
  have hsc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp
  <;> ring_nf
  <;> linarith

theorem card_edge (m : ℕ) : Fintype.card (Edge m) = m.choose 2 := card_vertexSet m 2

def outlierTest (m : ℕ) (t : ℝ) : Test m :=
  ⟨{y | ∃ e : Edge m, t < y e}, by
    have h : {y : Observation m | ∃ e : Edge m, t < y e} = ⋃ e : Edge m, {y | t < y e} := by ext; simp
    rw [h]; exact MeasurableSet.iUnion (fun e => measurableSet_lt measurable_const (by fun_prop))⟩

def averageTest (m : ℕ) (t : ℝ) : Test m :=
  ⟨{y | t < sumStatistic Finset.univ y}, measurableSet_lt measurable_const (by unfold sumStatistic; fun_prop)⟩

def scanTest (m k : ℕ) (t : ℝ) : Test m :=
  ⟨{y | ∃ v : VertexSet m k, t < sumStatistic (edges v.val) y}, by
    have h : {y : Observation m | ∃ v : VertexSet m k, t < sumStatistic (edges v.val) y} =
        ⋃ v : VertexSet m k, {y | t < sumStatistic (edges v.val) y} := by ext; simp
    rw [h]; exact MeasurableSet.iUnion (fun v => measurableSet_lt measurable_const (by unfold sumStatistic; fun_prop))⟩

theorem union_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ι → Set Ω) : P.real (⋃ i, A i) ≤ ∑ i, P.real (A i) := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  have h := measure_iUnion_le (μ := P) A
  rw [tsum_fintype] at h
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)) h

theorem planted_mean_edges {m k : ℕ} (v : VertexSet m k) (μ : ℝ) :
    (∑ e ∈ edges v.val, if e ∈ edges v.val then μ else 0) = (k.choose 2 : ℝ)*μ := by
  rw [Finset.sum_congr rfl (fun e he => if_pos he)]
  simp [card_edges, v.property]

theorem planted_mean_all {m k : ℕ} (v : VertexSet m k) (μ : ℝ) :
    (∑ e : Edge m, if e ∈ edges v.val then μ else 0) = (k.choose 2 : ℝ)*μ := by
  rw [← Finset.sum_filter]
  simp [card_edges, v.property]

/-- Outlier union bound and conditional type II bound, before choosing the
threshold to achieve a specific target risk. -/
theorem outlier_risk {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) {μ t : ℝ} (ht : 0 ≤ t) (htμ : t ≤ μ) :
    risk k μ (outlierTest m t) ≤ (m.choose 2 : ℝ)*Real.exp (-t^2/2) + Real.exp (-(μ-t)^2/2) := by
  unfold risk
  rw [alternative_real]
  apply add_le_add
  · have hset : (outlierTest m t).val = ⋃ e : Edge m, {y : Observation m | t < y e} := by ext; simp [outlierTest]
    rw [hset]
    refine (union_bound _ _).trans ?_
    calc
      _ ≤ ∑ _e : Edge m, Real.exp (-t^2/2) := by
        apply Finset.sum_le_sum
        intro e he
        have h := gaussian_upper_tail (fun _ : Edge m => 0) {e} (by simp) t (by simpa using ht)
        simpa [nullLaw, sumStatistic] using h
      _ = _ := by simp [card_edge]
  · apply priorMean_le hkm
    intro v
    have hcard : 0 < (edges v.val).card := by rw [card_edges, v.property]; exact Nat.choose_pos hk
    obtain ⟨e, he⟩ := Finset.card_pos.mp hcard
    have h := gaussian_lower_tail (fun e => if e ∈ edges v.val then μ else 0) {e} (by simp) t (by simpa [he] using htμ)
    refine (measureReal_mono (show (outlierTest m t).valᶜ ⊆ {y | sumStatistic {e} y ≤ t} from ?_)).trans ?_
    · intro y hy
      simp only [outlierTest, Set.mem_compl_iff, Set.mem_setOf_eq, not_exists, not_lt] at hy
      simpa [sumStatistic] using hy e
    · simp only [Finset.sum_singleton, if_pos he, Finset.card_singleton, Nat.cast_one, mul_one] at h
      rw [show (t-μ)^2 = (μ-t)^2 by ring] at h
      exact h

/-- Average test, B.2. -/
theorem average_risk {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (μ : ℝ) (hμ : 0 ≤ μ) :
    risk k μ (averageTest m (μ*(k.choose 2 : ℝ)/2)) ≤
      2 * Real.exp (-(μ*(k.choose 2 : ℝ))^2/(8*(m.choose 2 : ℝ))) := by
  have hn : 0 < m.choose 2 := Nat.choose_pos (hk.trans hkm)
  let t := μ*(k.choose 2 : ℝ)/2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  unfold risk
  rw [alternative_real]
  rw [two_mul]
  apply add_le_add
  · have h := gaussian_upper_tail (fun _ : Edge m => 0) Finset.univ (by simpa [card_edge] using hn) t (by simpa using ht)
    convert h using 2 <;> simp [averageTest, nullLaw, t, card_edge] <;> ring_nf
  · apply priorMean_le hkm
    intro v
    have h := gaussian_lower_tail (fun e => if e ∈ edges v.val then μ else 0) Finset.univ (by simpa [card_edge] using hn) t (by rw [planted_mean_all]; dsimp [t]; nlinarith [mul_nonneg hμ (show 0 ≤ (k.choose 2 : ℝ) by positivity)])
    have he : (averageTest m t).valᶜ = {y | sumStatistic Finset.univ y ≤ t} := by ext y; simp [averageTest, not_lt]
    change (plantedLaw μ v).real (averageTest m t).valᶜ ≤ _
    rw [he]
    simp only [Finset.card_univ, card_edge, planted_mean_all] at h
    convert h using 2 <;> simp [plantedLaw, t] <;> ring_nf

/-- Scan test, B.2, with an arbitrary threshold between the null and planted means. -/
theorem scan_risk {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) {μ t : ℝ} (ht : 0 ≤ t)
    (htμ : t ≤ μ*(k.choose 2 : ℝ)) :
    risk k μ (scanTest m k t) ≤ (m.choose k : ℝ)*Real.exp (-t^2/(2*(k.choose 2 : ℝ))) +
      Real.exp (-(t-μ*(k.choose 2 : ℝ))^2/(2*(k.choose 2 : ℝ))) := by
  unfold risk
  rw [alternative_real]
  apply add_le_add
  · have he : (scanTest m k t).val = ⋃ v : VertexSet m k, {y | t < sumStatistic (edges v.val) y} := by ext; simp [scanTest]
    rw [he]
    refine (union_bound _ _).trans ?_
    calc
      _ ≤ ∑ _v : VertexSet m k, Real.exp (-t^2/(2*(k.choose 2 : ℝ))) := by
        apply Finset.sum_le_sum
        intro v hv
        have h := gaussian_upper_tail (fun _ : Edge m => 0) (edges v.val) (by rw [card_edges, v.property]; exact Nat.choose_pos hk) t (by simpa using ht)
        simpa [nullLaw, card_edges, v.property] using h
      _ = _ := by simp [card_vertexSet]
  · apply priorMean_le hkm
    intro v
    have h := gaussian_lower_tail (fun e => if e ∈ edges v.val then μ else 0) (edges v.val)
      (by rw [card_edges, v.property]; exact Nat.choose_pos hk) t (by rw [planted_mean_edges, mul_comm]; exact htμ)
    refine (measureReal_mono (show (scanTest m k t).valᶜ ⊆ {y | sumStatistic (edges v.val) y ≤ t} from ?_)).trans ?_
    · intro y hy
      simp only [scanTest, Set.mem_compl_iff, Set.mem_setOf_eq, not_exists, not_lt] at hy
      exact hy v
    · simpa [plantedLaw, card_edges, v.property, mul_comm μ] using h

/-! Real-arithmetic computation model. A program is a finite list of register
instructions, with input reads, arithmetic and conditional selection. Instructions
can use values from prior registers, so the model allows shared computations.
The paper's polynomial-time assertions are interpreted in the real-arithmetic
operation model (as is usual for the Gaussian observations). -/
inductive Instruction (m : ℕ) where
  | load (r : ℕ) (e : Edge m)
  | constant (r : ℕ) (c : ℝ)
  | add (r a b : ℕ)
  | mul (r a b : ℕ)
  | neg (r a : ℕ)
  | inv (r a : ℕ)
  | select (r a b c d : ℕ)
  | addInput (r : ℕ) (e : Edge m)
  | maxInput (r : ℕ) (e : Edge m)

def Instruction.step {m : ℕ} (y : Observation m) (s : ℕ → ℝ) : Instruction m → ℕ → ℝ
  | .load r e => Function.update s r (y e)
  | .constant r c => Function.update s r c
  | .add r a b => Function.update s r (s a + s b)
  | .mul r a b => Function.update s r (s a * s b)
  | .neg r a => Function.update s r (-s a)
  | .inv r a => Function.update s r (s a)⁻¹
  | .select r a b c d => Function.update s r (if s a < s b then s c else s d)
  | .addInput r e => Function.update s r (s r + y e)
  | .maxInput r e => Function.update s r (max (s r) (y e))

structure RealProgram (m : ℕ) where
  instructions : List (Instruction m)
  threshold : ℝ

def RealProgram.rejects {m : ℕ} (p : RealProgram m) (y : Observation m) : Prop :=
  p.threshold < (p.instructions.foldl (Instruction.step y) (fun _ => 0)) 0

/-- Polynomially many real-arithmetic operations, with input size of order m². -/
def PolynomialTime (A : ∀ m, Test m) : Prop :=
  ∃ (p : ∀ m, RealProgram m) (C r : ℕ),
    (∀ᶠ m in atTop, (p m).instructions.length ≤ C*m^r) ∧
    ∀ᶠ m in atTop, ∀ y, (p m).rejects y ↔ y ∈ (A m).val

theorem run_addInput {m : ℕ} (y : Observation m) (l : List (Edge m)) (s : ℕ → ℝ) :
    ((l.map (Instruction.addInput 0)).foldl (Instruction.step y) s) 0 = s 0 + (l.map y).sum := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih => simp [ih, Instruction.step, add_assoc]

theorem run_maxInput {m : ℕ} (y : Observation m) (l : List (Edge m)) (s : ℕ → ℝ) (t : ℝ) :
    t < ((l.map (Instruction.maxInput 0)).foldl (Instruction.step y) s) 0 ↔ t < s 0 ∨ ∃ e ∈ l, t < y e := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih => simp [ih, Instruction.step, lt_max_iff, or_assoc]

theorem average_polynomialTime (t : ℕ → ℝ) : PolynomialTime (fun m => averageTest m (t m)) := by
  let p : ∀ m, RealProgram m := fun m => ⟨(Finset.univ : Finset (Edge m)).toList.map (Instruction.addInput 0), t m⟩
  refine ⟨p, 1, 2, Eventually.of_forall (fun m => ?_), Eventually.of_forall (fun m y => ?_)⟩
  · simp [p, card_edge, Nat.choose_le_pow]
  · change t m < (((Finset.univ : Finset (Edge m)).toList.map (Instruction.addInput 0)).foldl (Instruction.step y) (fun _ => 0)) 0 ↔ _
    rw [run_addInput, zero_add, sum_map_toList]
    rfl

theorem outlier_polynomialTime (t : ℕ → ℝ) : PolynomialTime (fun m => outlierTest m (t m)) := by
  let p : ∀ m, RealProgram m := fun m => ⟨Instruction.constant 0 (t m) ::
    (Finset.univ : Finset (Edge m)).toList.map (Instruction.maxInput 0), t m⟩
  refine ⟨p, 2, 2, ?_, Eventually.of_forall (fun m y => ?_)⟩
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have h := Nat.choose_le_pow m 2
    simp only [p, List.length_cons, List.length_map, Finset.length_toList, Finset.card_univ, card_edge]
    nlinarith
  · simp only [RealProgram.rejects, p, List.foldl_cons, run_maxInput, Instruction.step, Function.update_self, lt_self_iff_false, false_or, Finset.mem_toList, Finset.mem_univ, true_and, outlierTest, Set.mem_setOf_eq]

/-! Polynomial-order threshold definitions, Section 1.3 and Definition 3. -/

/-- Polynomial separation. The constant in ≲ can be absorbed by reducing the
positive exponent, since m tends to infinity. -/
def PolyBelow (a b : ℕ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m in atTop, a m ≤ (m : ℝ)^(-ε) * b m

def StrongDetection (k : ℕ → ℕ) (μ : ℕ → ℝ) (A : ∀ m, Test m) : Prop :=
  Tendsto (fun m => risk (k m) (μ m) (A m)) atTop (𝓝 0)

def Detectable (k : ℕ → ℕ) (μ : ℕ → ℝ) : Prop := ∃ A, StrongDetection k μ A

def EfficientlyDetectable (k : ℕ → ℕ) (μ : ℕ → ℝ) : Prop :=
  ∃ A, PolynomialTime A ∧ StrongDetection k μ A

def BoundedSecond (u : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ᶠ m in atTop, u m ≤ C

/-- Conjecture 1 is a conditional hypothesis concerning the given signal
sequence. The logarithm uses the observation dimension n = choose(m,2). -/
def WorkingLowDegree (k : ℕ → ℕ) (μ : ℕ → ℝ) : Prop :=
  (∃ (ε : ℝ) (D : ℕ → ℕ), 0 < ε ∧
    (∀ᶠ m in atTop, (Real.log (m.choose 2 : ℝ))^(1+ε) ≤ (D m : ℝ)) ∧
    BoundedSecond (fun m => lowDegreeSecond m (k m) (D m) (μ m))) →
    ¬ EfficientlyDetectable k μ

def StatisticalThreshold (k : ℕ → ℕ) (s : ℕ → ℝ) : Prop :=
  ∀ μ : ℕ → ℝ, (∀ᶠ m in atTop, 0 < μ m) →
    (PolyBelow s μ → Detectable k μ) ∧ (PolyBelow μ s → ¬ Detectable k μ)

def ComputationalThreshold (k : ℕ → ℕ) (s : ℕ → ℝ) : Prop :=
  ∀ μ : ℕ → ℝ, (∀ᶠ m in atTop, 0 < μ m) →
    (PolyBelow s μ → EfficientlyDetectable k μ) ∧
    (PolyBelow μ s → WorkingLowDegree k μ → ¬ EfficientlyDetectable k μ)

def sparseStatScale (k : ℕ → ℕ) : ℕ → ℝ := fun m => (k m : ℝ)^(-(1:ℝ)/2)
def denseScale (k : ℕ → ℕ) : ℕ → ℝ := fun m => (m : ℝ)/(k m : ℝ)^2

def cliqueSize (k : ℕ → ℕ) : Prop :=
  (∀ᶠ m in atTop, k m ≤ m) ∧ ∃ a : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop, (m : ℝ)^a ≤ (k m : ℝ)

theorem eventually_rpow_ge (a : ℝ) (ha : 0 < a) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C ≤ (m : ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

theorem eventually_log_ge (C : ℝ) : ∀ᶠ m : ℕ in atTop, C ≤ Real.log (m : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

theorem eventually_log_rpow_le (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, (Real.log (m : ℝ))^b ≤ c*(m : ℝ)^a := by
  have h := (isLittleO_log_rpow_rpow_atTop b ha).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop (1:ℕ)] with m hm hm1
  have hm1' : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hm1') _), abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (m : ℝ)) _)] using hm

theorem cliqueSize_eventually {k : ℕ → ℕ} (h : cliqueSize k) :
    ∀ᶠ m in atTop, 2 ≤ k m ∧ k m ≤ m := by
  obtain ⟨hkm, a, ha, hka⟩ := h
  filter_upwards [hkm, hka, eventually_rpow_ge a ha 2] with m hkm hka hma
  exact ⟨by exact_mod_cast hma.trans hka, hkm⟩

/-- Asymptotic version of Lemma 1. -/
theorem bounded_full_no_detection {k : ℕ → ℕ} {μ : ℕ → ℝ}
    (hk : cliqueSize k) (hbounded : BoundedSecond (fun m => fullSecond m (k m) (μ m))) :
    ¬ Detectable k μ := by
  obtain ⟨C, hC⟩ := hbounded
  let B := max C 2
  have hB : 1 < B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hbpos : 0 < 1 - Real.sqrt (1-B⁻¹) := by
    have hpos : 0 < B⁻¹ := by positivity
    have hlt : Real.sqrt (1-B⁻¹) < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
    linarith
  rintro ⟨A, hA⟩
  have hlow : ∀ᶠ m in atTop, 1 - Real.sqrt (1-B⁻¹) ≤ risk (k m) (μ m) (A m) := by
    filter_upwards [hC, cliqueSize_eventually hk] with m hm hkm
    exact lemma1 hkm.2 (μ m) B hB (hm.trans (le_max_left _ _)) (A m)
  have hup := hA.eventually (gt_mem_nhds hbpos)
  obtain ⟨m, hl, hu⟩ := (hlow.and hup).exists
  exact (not_lt_of_ge hl) hu

/-- Definition 2, for polynomial statistic sequences. -/
def StrongSeparation (k : ℕ → ℕ) (μ : ℕ → ℝ)
    (f : ∀ m, MvPolynomial (Edge m) ℝ) : Prop :=
  Tendsto (fun m =>
    (polynomialMean (alternative m (k m) (μ m)) (f m) - polynomialMean (nullLaw m) (f m)) /
      Real.sqrt (max (polynomialVariance (alternative m (k m) (μ m)) (f m))
        (polynomialVariance (nullLaw m) (f m)))) atTop atTop

/-- Zero null variance among square-integrable statistics implies a zero mean
shift, since the alternative is absolutely continuous with respect to the null. -/
theorem zero_variance_mean_eq {m k : ℕ} (hkm : k ≤ m) (μ : ℝ)
    (f : MvPolynomial (Edge m) ℝ)
    (hi : Integrable (fun y => (MvPolynomial.eval y f)^2) (nullLaw m))
    (hv : polynomialVariance (nullLaw m) f = 0) :
    polynomialMean (alternative m k μ) f = polynomialMean (nullLaw m) f := by
  let P := alternative m k μ
  let Q := nullLaw m
  letI : IsProbabilityMeasure P := alternative_probability hkm μ
  let X : Observation m → ℝ := fun y => MvPolynomial.eval y f
  let c := polynomialMean Q f
  have hX : Integrable X Q := by
    apply (hi.add (integrable_const (1:ℝ))).mono' (MvPolynomial.continuous_eval (p := f)).measurable.aestronglyMeasurable
    filter_upwards [] with y
    change |X y| ≤ X y^2+1
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (X y+1)], by nlinarith [sq_nonneg (X y-1)]⟩
  have hg : Integrable (fun y => (X y-c)^2) Q := by
    have he : (fun y => (X y-c)^2) = fun y => X y^2 - (2*c)*X y + c^2 := by funext y; ring
    rw [he]
    exact (hi.sub (hX.const_mul (2*c))).add (integrable_const _)
  have hv' : ∫ y, (X y-c)^2 ∂Q = 0 := hv
  have ha := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg (X y-c)) hg).mp hv'
  have hae : ∀ᵐ y ∂Q, X y = c := by
    filter_upwards [ha] with y hy
    change (X y-c)^2 = 0 at hy
    exact sub_eq_zero.mp (pow_eq_zero hy)
  have hP := (gaussian_full_overlap hkm μ).1.ae_le hae
  change (∫ y, X y ∂P) = c
  rw [integral_congr_ae (show X =ᵐ[P] (fun _ => c) from hP)]
  simp

/-- Consequence in Lemma 2: bounded degree-D projected second moments exclude
strong separation by the square-integrable polynomials under consideration. -/
theorem lemma2_no_strong_separation {k : ℕ → ℕ} {μ : ℕ → ℝ} {D : ℕ → ℕ}
    (hk : cliqueSize k) (f : ∀ m, MvPolynomial (Edge m) ℝ)
    (hf : ∀ᶠ m in atTop, (f m).totalDegree ≤ D m)
    (hi : ∀ᶠ m in atTop, Integrable (fun y => (MvPolynomial.eval y (f m))^2) (nullLaw m))
    (h : BoundedSecond (fun m => lowDegreeSecond m (k m) (D m) (μ m))) :
    ¬ StrongSeparation k μ f := by
  obtain ⟨C, hC⟩ := h
  intro hsep
  have hlarge := hsep.eventually_ge_atTop (max C 0 + 2)
  obtain ⟨m, hd, h_int, hb, hl, hkm⟩ := (hf.and (hi.and (hC.and (hlarge.and (cliqueSize_eventually hk))))).exists
  let x := polynomialMean (alternative m (k m) (μ m)) (f m) - polynomialMean (nullLaw m) (f m)
  let v := polynomialVariance (nullLaw m) (f m)
  let w := max (polynomialVariance (alternative m (k m) (μ m)) (f m)) v
  have hv : 0 ≤ v := integral_nonneg (fun y => sq_nonneg _)
  have hB : 0 ≤ max C 0 := le_max_right _ _
  change max C 0 + 2 ≤ x / Real.sqrt w at hl
  rcases hv.eq_or_lt with hz | hp
  · have hx : x = 0 := sub_eq_zero.mpr (zero_variance_mean_eq hkm.2 (μ m) (f m) h_int hz.symm)
    rw [hx, zero_div] at hl
    linarith
  · have hw : 0 < w := hp.trans_le (le_max_right _ _)
    have hs : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
    have hx : 0 < x := by
      have hh := (le_div_iff₀ hs).1 hl
      exact (mul_pos (by linarith : 0 < max C 0+2) hs).trans_le hh
    have hratio : x^2/v ≤ C-1 := (lemma2 hkm.2 (μ m) (f m) hd hp).trans (by linarith)
    have hratio' : (x/Real.sqrt w)^2 ≤ C-1 := by
      rw [div_pow, Real.sq_sqrt hw.le]
      exact (div_le_div_of_nonneg_left (sq_nonneg _) hp (le_max_right _ _)).trans hratio
    have hl2 := pow_le_pow_left₀ (show 0 ≤ max C 0+2 by linarith) hl 2
    nlinarith [le_max_left C 0, sq_nonneg (max C 0)]

/-- A polynomial gap is unchanged if a fixed multiplicative constant is
included, as in the notation of Section 1.3. -/
theorem polyBelow_iff {a b : ℕ → ℝ} (hb : ∀ᶠ m in atTop, 0 ≤ b m) :
    PolyBelow a b ↔ ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ m in atTop, a m ≤ c*(m : ℝ)^(-ε)*b m := by
  constructor
  · rintro ⟨ε, hε, h⟩
    exact ⟨1, ε, one_pos, hε, by simpa using h⟩
  · rintro ⟨c, ε, hc, hε, h⟩
    refine ⟨ε/2, by positivity, ?_⟩
    filter_upwards [h, hb, eventually_rpow_ge (ε/2) (by positivity) c, eventually_ge_atTop (1:ℕ)] with m hm hb hpow hm1
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    refine hm.trans (mul_le_mul_of_nonneg_right ?_ hb)
    calc
      _ ≤ (m : ℝ)^(ε/2) * (m : ℝ)^(-ε) := by gcongr
      _ = _ := by rw [← Real.rpow_add hm0]; congr 1; ring

theorem rpow_gap_upper {x y a b : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (r : ℕ) (h : y ≤ x^(-a)*x^b) : y^r ≤ x^((b-a)*(r : ℝ)) := by
  rw [Real.rpow_mul hx.le, Real.rpow_natCast]
  apply pow_le_pow_left₀ hy
  rw [sub_eq_add_neg, Real.rpow_add hx, mul_comm]
  exact h

theorem rpow_gap_lower {x y a b : ℝ} (hx : 0 < x)
    (h : x^b ≤ x^(-a)*y) : x^(b+a) ≤ y := by
  rw [Real.rpow_add hx]
  have hmul := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le a)
  rw [mul_right_comm, ← Real.rpow_add hx (-a) a, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
  exact hmul

theorem signal_gap_lower {x a s μ : ℝ} (hx : 0 < x) (h : s ≤ x^(-a)*μ) :
    x^a*s ≤ μ := by
  have hmul := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le a)
  rw [← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  exact hmul

theorem square_sparse_scale {x : ℝ} (hx : 0 < x) : (x^(-(1:ℝ)/2))^2 = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num [Real.rpow_neg_one]

theorem sparse_stat_signal_upper {x y μ a : ℝ} (hx : 0 < x) (hy : 0 < y) (hμ0 : 0 ≤ μ)
    (h : μ ≤ x^(-a) * y^(-(1:ℝ)/2)) : μ^2*y ≤ x^(-2*a) := by
  calc
    _ ≤ (x^(-a)*y^(-(1:ℝ)/2))^2*y := by gcongr
    _ = _ := by rw [mul_pow, square_sparse_scale hy, mul_assoc, inv_mul_cancel₀ hy.ne', mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring

theorem sparse_stat_signal_lower {x y μ a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : y^(-(1:ℝ)/2) ≤ x^(-a)*μ) : x^(2*a) ≤ μ^2*y := by
  have h' := signal_gap_lower hx h
  calc
    _ = (x^a*y^(-(1:ℝ)/2))^2*y := by rw [mul_pow, square_sparse_scale hy, mul_assoc, inv_mul_cancel₀ hy.ne', mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
    _ ≤ _ := by gcongr

theorem choose_two_bounds {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ)^2/4 ≤ (k.choose 2 : ℝ) ∧ (k.choose 2 : ℝ) ≤ (k : ℝ)^2 := by
  rw [choose_two_real]
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  constructor <;> nlinarith

theorem risk_tends_zero {r : ℕ → ℝ} {c a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ m in atTop, 0 ≤ r m ∧ r m ≤ c*Real.exp (-(m : ℝ)^a)) :
    Tendsto r atTop (𝓝 0) := by
  have ht := tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hexp := (Real.tendsto_exp_atBot.comp ht).const_mul c
  simp only [mul_zero] at hexp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)

/-- B.5, statistical lower bound in the sparse regime. -/
theorem sparse_stat_full_bounded {k : ℕ → ℕ} {μ : ℕ → ℝ} (hk : cliqueSize k)
    (hs : PolyBelow (fun m => (k m : ℝ)) (fun m => (m : ℝ)^((2:ℝ)/3)))
    (hμ : PolyBelow μ (sparseStatScale k)) (hμpos : ∀ᶠ m in atTop, 0 < μ m) :
    BoundedSecond (fun m => fullSecond m (k m) (μ m)) := by
  obtain ⟨a, ha, hka⟩ := hs
  obtain ⟨b, hb, hmb⟩ := hμ
  refine ⟨Real.exp (1/2), ?_⟩
  filter_upwards [cliqueSize_eventually hk, hka, hmb, hμpos, eventually_log_ge (1/(3*a))] with m hkm hka hmb hp hlog
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hk0 : 0 < (k m : ℝ) := by exact_mod_cast (show 0 < k m by omega)
  rw [proposition1_full hkm.2]
  apply lemma3_sparse hkm.1 hkm.2 (μ m) (3*a) (by positivity)
  · apply (div_le_iff₀ (by positivity)).2
    have h := rpow_gap_upper hm0 hk0.le 3 hka
    norm_num at h
    convert h using 1
    rw [← Real.rpow_natCast, ← Real.rpow_add hm0]
    congr 1
    norm_num; ring
  · have h := sparse_stat_signal_upper hm0 hk0 hp.le hmb
    have h1 : (m : ℝ)^(-2*b) ≤ 1 := by
      simpa using (Real.rpow_le_rpow_of_exponent_le hm1 (show -2*b ≤ 0 by linarith))
    have h2 : 1 ≤ 3*a*Real.log m := by
      have hh := (div_le_iff₀ (by positivity : 0 < 3*a)).1 hlog
      linarith
    exact h.trans (h1.trans h2)

/-- B.5, statistical lower bound in the dense regime. -/
theorem dense_stat_full_bounded {k : ℕ → ℕ} {μ : ℕ → ℝ} (hk : cliqueSize k)
    (hd : PolyBelow (fun m => (m : ℝ)^((2:ℝ)/3)) (fun m => (k m : ℝ)))
    (hμ : PolyBelow μ (denseScale k)) (hμpos : ∀ᶠ m in atTop, 0 < μ m) :
    BoundedSecond (fun m => fullSecond m (k m) (μ m)) := by
  obtain ⟨a, ha, hka⟩ := hd
  obtain ⟨b, hb, hmb⟩ := hμ
  refine ⟨Real.exp (1^2/2 * Real.exp (1^2/1)), ?_⟩
  filter_upwards [cliqueSize_eventually hk, hka, hmb, hμpos] with m hkm hka hmb hp
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hk0 : 0 < (k m : ℝ) := by exact_mod_cast (show 0 < k m by omega)
  rw [proposition1_full hkm.2]
  apply lemma3_dense hkm.1 hkm.2 (μ m) 1 1 one_pos zero_le_one hp.le
  · apply (le_div_iff₀ (by positivity)).2
    have h := rpow_gap_lower hm0 hka
    have h2 : (m : ℝ)^((2:ℝ)/3) ≤ (k m : ℝ) := (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith : (2:ℝ)/3 ≤ 2/3+a)).trans h
    have h3 := pow_le_pow_left₀ (Real.rpow_nonneg hm0.le _) h2 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le] at h3
    norm_num at h3
    simpa using h3
  · have h1 : (m : ℝ)^(-b) ≤ 1 := by simpa using (Real.rpow_le_rpow_of_exponent_le hm1 (show -b ≤ 0 by linarith))
    exact hmb.trans (by simpa using mul_le_mul_of_nonneg_right h1 (show 0 ≤ denseScale k m by unfold denseScale; positivity))

/-- B.5, dense upper bound from the average test. -/
theorem dense_average_detection {k : ℕ → ℕ} {μ : ℕ → ℝ} (hk : cliqueSize k)
    (hμ : PolyBelow (denseScale k) μ) (hμpos : ∀ᶠ m in atTop, 0 < μ m) : EfficientlyDetectable k μ := by
  obtain ⟨a, ha, hma⟩ := hμ
  let t := fun m => μ m*((k m).choose 2 : ℝ)/2
  refine ⟨fun m => averageTest m (t m), average_polynomialTime t, risk_tends_zero (c := 2) ha ?_⟩
  filter_upwards [cliqueSize_eventually hk, hma, hμpos, eventually_rpow_ge a ha 128] with m hkm hma hμ0 hpow
  refine ⟨risk_nonneg _ _, ?_⟩
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hk0 : 0 < (k m : ℝ) := by exact_mod_cast (show 0 < k m by omega)
  have hn0 : 0 < (m.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (hkm.1.trans hkm.2)
  have h := signal_gap_lower hm0 hma
  have h1 : (m : ℝ)^a * m ≤ μ m*(k m : ℝ)^2 := by
    apply (div_le_iff₀ (by positivity)).1
    simpa [denseScale, mul_div_assoc] using h
  have h2 : (m : ℝ)^a * m / 4 ≤ μ m*((k m).choose 2 : ℝ) := by
    calc
      _ ≤ μ m*(k m : ℝ)^2/4 := by gcongr
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (choose_two_bounds hkm.1).1 hμ0.le
        linarith
  have h3 : (m : ℝ)^a ≤ (μ m*((k m).choose 2 : ℝ))^2/(8*(m.choose 2 : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ (m : ℝ)^a*(8*(m : ℝ)^2) := by gcongr; exact (choose_two_bounds (hkm.1.trans hkm.2)).2
      _ ≤ ((m : ℝ)^a*m/4)^2 := by
        have hh : 0 ≤ (m : ℝ)^a*((m : ℝ)^a-128)*(m : ℝ)^2 := mul_nonneg (mul_nonneg (Real.rpow_nonneg hm0.le a) (sub_nonneg.mpr hpow)) (sq_nonneg _)
        nlinarith
      _ ≤ _ := by gcongr
  exact (average_risk hkm.1 hkm.2 (μ m) hμ0.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg h3)) (by norm_num))

/-- B.5, sparse computational upper bound from the outlier test. -/
theorem sparse_outlier_detection {k : ℕ → ℕ} {μ : ℕ → ℝ} (hk : cliqueSize k)
    (hμ : PolyBelow (fun _ => 1) μ) (hμpos : ∀ᶠ m in atTop, 0 < μ m) : EfficientlyDetectable k μ := by
  obtain ⟨a, ha, hma⟩ := hμ
  let t := fun m => μ m/2
  refine ⟨fun m => outlierTest m (t m), outlier_polynomialTime t, risk_tends_zero (c := 2) ha ?_⟩
  filter_upwards [cliqueSize_eventually hk, hma, hμpos, eventually_rpow_ge a ha 32, eventually_log_rpow_le a 1 1 ha one_pos] with m hkm hma hμ0 hpow hlog
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have h : (m : ℝ)^a ≤ μ m := by simpa using signal_gap_lower hm0 hma
  have h2 : (m : ℝ)^a + 2*Real.log m ≤ (μ m)^2/8 := by
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hm0.le a) h 2
    simp only [Real.rpow_one, one_mul] at hlog
    nlinarith [mul_nonneg (Real.rpow_nonneg hm0.le a) (sub_nonneg.mpr hpow)]
  refine ⟨risk_nonneg _ _, (outlier_risk hkm.1 hkm.2 (μ := μ m) (t := t m) (by dsimp [t]; positivity) (by dsimp [t]; linarith)).trans ?_⟩
  have ht : -(t m)^2/2 = -(μ m)^2/8 := by dsimp [t]; ring
  have ht' : -(μ m-t m)^2/2 = -(μ m)^2/8 := by dsimp [t]; ring
  rw [ht, ht']
  calc
    _ = ((m.choose 2 : ℝ)+1)*Real.exp (-(μ m)^2/8) := by ring
    _ ≤ (2*(m : ℝ)^2)*Real.exp (-(μ m)^2/8) := by
      gcongr
      nlinarith [(choose_two_bounds (hkm.1.trans hkm.2)).2]
    _ = 2*Real.exp (2*Real.log m - (μ m)^2/8) := by
      rw [show 2*Real.log m - (μ m)^2/8 = (2:ℕ)*Real.log m + (-(μ m)^2/8) by norm_num; ring]
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hm0]
      ring
    _ ≤ _ := by gcongr; linarith

/-- B.5, sparse statistical upper bound from the exhaustive scan. -/
theorem sparse_scan_detection {k : ℕ → ℕ} {μ : ℕ → ℝ} (hk : cliqueSize k)
    (hμ : PolyBelow (sparseStatScale k) μ) (hμpos : ∀ᶠ m in atTop, 0 < μ m) : Detectable k μ := by
  obtain ⟨a, ha, hma⟩ := hμ
  let t := fun m => μ m*((k m).choose 2 : ℝ)/2
  refine ⟨fun m => scanTest m (k m) (t m), risk_tends_zero (c := 2) ha ?_⟩
  filter_upwards [cliqueSize_eventually hk, hma, hμpos, eventually_rpow_ge a ha 64, eventually_log_rpow_le a 1 1 ha one_pos] with m hkm hma hp hpow hlog
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hk0 : 0 < (k m : ℝ) := by exact_mod_cast (show 0 < k m by omega)
  have hk1 : 1 ≤ (k m : ℝ) := by exact_mod_cast (show 1 ≤ k m by omega)
  have hK : 0 < ((k m).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hkm.1
  have hsq := sparse_stat_signal_lower hm0 hk0 hma
  have hsq' : ((m : ℝ)^a)^2 ≤ (μ m)^2*k m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    convert hsq using 1 <;> push_cast <;> ring
  have h2 : (m : ℝ)^a + (k m : ℝ)*Real.log m ≤ (μ m)^2*((k m).choose 2 : ℝ)/8 := by
    have hK' := mul_le_mul_of_nonneg_left (choose_two_bounds hkm.1).1 (sq_nonneg (μ m))
    have hsq'' := mul_le_mul_of_nonneg_right hsq' hk0.le
    simp only [Real.rpow_one, one_mul] at hlog
    have hlog' := mul_le_mul_of_nonneg_left hlog hk0.le
    have hpow' : 64*(m : ℝ)^a * (k m : ℝ) ≤ ((m : ℝ)^a)^2 * (k m : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hm0.le a)
      gcongr
      nlinarith
    have hka : (m : ℝ)^a ≤ (k m : ℝ)*(m : ℝ)^a := by nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (Real.rpow_nonneg hm0.le a)]
    nlinarith
  refine ⟨risk_nonneg _ _, (scan_risk hkm.1 hkm.2 (μ := μ m) (t := t m) (by dsimp [t]; positivity) (by dsimp [t]; nlinarith [mul_nonneg hp.le hK.le])).trans ?_⟩
  have ht : -(t m)^2/(2*((k m).choose 2 : ℝ)) = -(μ m)^2*((k m).choose 2 : ℝ)/8 := by dsimp [t]; field_simp; ring
  have ht' : -(t m-μ m*((k m).choose 2 : ℝ))^2/(2*((k m).choose 2 : ℝ)) = -(μ m)^2*((k m).choose 2 : ℝ)/8 := by dsimp [t]; field_simp; ring
  rw [ht, ht']
  calc
    _ = ((m.choose (k m) : ℝ)+1)*Real.exp (-(μ m)^2*((k m).choose 2 : ℝ)/8) := by ring
    _ ≤ (2*(m : ℝ)^(k m))*Real.exp (-(μ m)^2*((k m).choose 2 : ℝ)/8) := by
      gcongr
      have hc : (m.choose (k m) : ℝ) ≤ (m : ℝ)^(k m) := by exact_mod_cast Nat.choose_le_pow m (k m)
      have hp : 1 ≤ (m : ℝ)^(k m) := one_le_pow₀ hm1
      linarith
    _ = 2*Real.exp ((k m : ℝ)*Real.log m - (μ m)^2*((k m).choose 2 : ℝ)/8) := by
      rw [show (k m : ℝ)*Real.log m - (μ m)^2*((k m).choose 2 : ℝ)/8 = (k m : ℝ)*Real.log m + (-(μ m)^2*((k m).choose 2 : ℝ)/8) by ring]
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hm0]
      ring
    _ ≤ _ := by gcongr; linarith

/-- The polylogarithmic degree used below. A fixed degree exponent of two is
admissible at polynomial separation, by the finite-series bounds above. -/
def degree (m : ℕ) : ℕ := ⌊(Real.log (m : ℝ))^2⌋₊

theorem degree_eventually_le_power (a : ℝ) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, (degree m : ℝ) ≤ (m : ℝ)^a := by
  filter_upwards [eventually_log_rpow_le a 2 1 ha one_pos] with m hm
  exact (Nat.floor_le (sq_nonneg _)).trans (by simpa [Real.rpow_natCast] using hm)

theorem degree_sufficient : ∀ᶠ m : ℕ in atTop, (Real.log (m.choose 2 : ℝ))^(1+(1:ℝ)/2) ≤ (degree m : ℝ) := by
  have ht := (tendsto_rpow_atTop (show 0 < (1:ℝ)/2 by norm_num)).comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop (2:ℕ), eventually_log_ge 2, ht.eventually_ge_atTop (2 * (2:ℝ)^(1+(1:ℝ)/2))] with m hm hlog hp
  have hm0 : 0 < (m : ℝ) := by positivity
  have hn : 0 < (m.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hn1 : 1 ≤ (m.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hl : Real.log (m.choose 2 : ℝ) ≤ 2 * Real.log m := by
    have h := Real.log_le_log hn (choose_two_bounds hm).2
    rwa [Real.log_pow] at h
  change 2 * (2:ℝ)^(1+(1:ℝ)/2) ≤ (Real.log (m : ℝ))^((1:ℝ)/2) at hp
  have h1 : (Real.log (m.choose 2 : ℝ))^(1+(1:ℝ)/2) ≤ (Real.log (m : ℝ))^2/2 := by
    calc
      _ ≤ (2*Real.log m)^(1+(1:ℝ)/2) := by gcongr
      _ = (2:ℝ)^(1+(1:ℝ)/2) * (Real.log m)^(1+(1:ℝ)/2) := by rw [Real.mul_rpow (by norm_num) (by linarith)]
      _ ≤ (Real.log m)^((1+(1:ℝ)/2)+(1:ℝ)/2)/2 := by
        rw [Real.rpow_add (by linarith : 0 < Real.log (m : ℝ)) (1+(1:ℝ)/2) ((1:ℝ)/2)]
        have hp' : (2:ℝ)^(1+(1:ℝ)/2) ≤ (Real.log (m : ℝ))^((1:ℝ)/2)/2 := by linarith
        calc
          _ ≤ ((Real.log (m : ℝ))^((1:ℝ)/2)/2) * (Real.log m)^(1+(1:ℝ)/2) := mul_le_mul_of_nonneg_right hp' (Real.rpow_nonneg (by linarith) _)
          _ = _ := by ring
      _ = _ := by
        rw [show ((1+(1:ℝ)/2)+(1:ℝ)/2) = (2:ℝ) by norm_num]
        norm_num
  refine h1.trans ?_
  have hfloor := Nat.lt_floor_add_one ((Real.log (m : ℝ))^2)
  change _ ≤ (⌊(Real.log (m : ℝ))^2⌋₊ : ℝ)
  nlinarith

/-- B.5, low-degree obstruction for k polynomially below sqrt(m). -/
theorem sparse_comp_low_bounded {k : ℕ → ℕ} {μ : ℕ → ℝ} (hk : cliqueSize k)
    (hs : PolyBelow (fun m => (k m : ℝ)) (fun m => (m : ℝ)^((1:ℝ)/2)))
    (hμ : PolyBelow μ (fun _ => 1)) (hpos : ∀ᶠ m in atTop, 0 < μ m) :
    BoundedSecond (fun m => lowDegreeSecond m (k m) (degree m) (μ m)) := by
  obtain ⟨a, ha, hka⟩ := hs
  obtain ⟨b, hb, hmb⟩ := hμ
  refine ⟨2, ?_⟩
  filter_upwards [cliqueSize_eventually hk, hka, hmb, hpos, eventually_log_ge (1/(2*a)), degree_eventually_le_power b hb, eventually_rpow_ge b hb (4*Real.exp 1)] with m hkm hka hmb hpos hlog hD hpow
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hk0 : 0 < (k m : ℝ) := by exact_mod_cast (show 0 < k m by omega)
  let L := 2*a*Real.log (m : ℝ)
  have hL : 1 ≤ L := by
    have hh := (div_le_iff₀ (by positivity : 0 < 2*a)).1 hlog
    dsimp [L]; linarith
  have hratio : (k m : ℝ)^2/(m : ℝ) ≤ (m : ℝ)^(-2*a) := by
    apply (div_le_iff₀ hm0).2
    have hh := rpow_gap_upper hm0 hk0.le 2 hka
    norm_num at hh
    convert hh using 1
    calc
      _ = (m : ℝ)^(-2*a)*(m : ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hm0]; congr 1; ring
  have hlog' : L ≤ Real.log ((m : ℝ)/(k m : ℝ)^2) := by
    have h := Real.log_le_log (by positivity) hratio
    rw [Real.log_rpow hm0, Real.log_div (by positivity : (k m : ℝ)^2 ≠ 0) hm0.ne'] at h
    rw [Real.log_div hm0.ne' (by positivity : (k m : ℝ)^2 ≠ 0)]
    dsimp [L]
    linarith
  have hμ' : μ m ≤ (m : ℝ)^(-b) := by simpa using hmb
  have hsq : (μ m)^2 ≤ (m : ℝ)^(-2*b) := by
    have h := pow_le_pow_left₀ hpos.le hμ' 2
    rw [← Real.rpow_natCast ((m : ℝ)^(-b)) 2, ← Real.rpow_mul hm0.le] at h
    convert h using 1 <;> push_cast <;> ring
  have hbound : 2*Real.exp 1*(μ m)^2*(degree m : ℝ)/L^2 ≤ 1/2 := by
    calc
      _ ≤ 2*Real.exp 1*(m : ℝ)^(-2*b)*(m : ℝ)^b/L^2 := by gcongr
      _ = 2*Real.exp 1*(m : ℝ)^(-b)/L^2 := by rw [mul_assoc, ← Real.rpow_add hm0]; congr 2; ring
      _ ≤ 2*Real.exp 1*(m : ℝ)^(-b) := by
        apply div_le_self (by positivity)
        nlinarith
      _ ≤ 1/2 := by
        rw [Real.rpow_neg hm0.le, ← div_eq_mul_inv]
        apply (div_le_iff₀ (Real.rpow_pos_of_pos hm0 b)).2
        linarith
  rw [proposition1_low_degree hkm.2]
  exact lemma4_sparse hkm.1 hkm.2 _ _ L (by linarith) hlog' hbound

/-- B.5, low-degree obstruction for k polynomially above sqrt(m). -/
theorem dense_comp_low_bounded {k : ℕ → ℕ} {μ : ℕ → ℝ} (hk : cliqueSize k)
    (hd : PolyBelow (fun m => (m : ℝ)^((1:ℝ)/2)) (fun m => (k m : ℝ)))
    (hμ : PolyBelow μ (denseScale k)) (hpos : ∀ᶠ m in atTop, 0 < μ m) :
    BoundedSecond (fun m => lowDegreeSecond m (k m) (degree m) (μ m)) := by
  obtain ⟨a, ha, hka⟩ := hd
  obtain ⟨b, hb, hmb⟩ := hμ
  refine ⟨Real.exp 2, ?_⟩
  filter_upwards [cliqueSize_eventually hk, hka, hmb, hpos, degree_eventually_le_power (2*a) (by positivity)] with m hkm hka hmb hp hD
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hk0 : 0 < (k m : ℝ) := by exact_mod_cast (show 0 < k m by omega)
  have hratio : (m : ℝ)^(2*a) ≤ (k m : ℝ)^2/m := by
    apply (le_div_iff₀ hm0).2
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hm0.le _) (rpow_gap_lower hm0 hka) 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le] at h
    convert h using 1
    calc
      _ = (m : ℝ)^(2*a)*(m : ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hm0]; congr 1; push_cast; ring
  have hμ' : μ m ≤ (m : ℝ)/(k m : ℝ)^2 := by
    have h1 : (m : ℝ)^(-b) ≤ 1 := by simpa using Real.rpow_le_rpow_of_exponent_le hm1 (show -b ≤ 0 by linarith)
    exact hmb.trans (by simpa using mul_le_mul_of_nonneg_right h1 (show 0 ≤ denseScale k m by unfold denseScale; positivity))
  rw [proposition1_low_degree hkm.2]
  refine (lemma4_dense hkm.1 hkm.2 _ _ (hD.trans hratio)).trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ 2*((m : ℝ)/(k m : ℝ)^2)^2*(k m : ℝ)^4/(m : ℝ)^2 := by gcongr
    _ = _ := by field_simp

theorem conjecture1_apply {k : ℕ → ℕ} {μ : ℕ → ℝ} (hc : WorkingLowDegree k μ)
    (h : BoundedSecond (fun m => lowDegreeSecond m (k m) (degree m) (μ m))) :
    ¬ EfficientlyDetectable k μ := hc ⟨1/2, degree, by norm_num, degree_sufficient, h⟩

/-- **Theorem 1 (p.13, arXiv:2610.41995v1).** The four branches of the two
polynomial-order thresholds for fixed-size planted Gaussian cliques.  The
computational lower bounds have exactly the conditional meaning in Definition 3. -/
theorem theorem1 (k : ℕ → ℕ) (hk : cliqueSize k) :
    (PolyBelow (fun m => (k m : ℝ)) (fun m => (m : ℝ)^((2:ℝ)/3)) → StatisticalThreshold k (sparseStatScale k)) ∧
    (PolyBelow (fun m => (m : ℝ)^((2:ℝ)/3)) (fun m => (k m : ℝ)) → StatisticalThreshold k (denseScale k)) ∧
    (PolyBelow (fun m => (k m : ℝ)) (fun m => (m : ℝ)^((1:ℝ)/2)) → ComputationalThreshold k (fun _ => 1)) ∧
    (PolyBelow (fun m => (m : ℝ)^((1:ℝ)/2)) (fun m => (k m : ℝ)) → ComputationalThreshold k (denseScale k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs μ hpos
    exact ⟨fun h => sparse_scan_detection hk h hpos,
      fun h => bounded_full_no_detection hk (sparse_stat_full_bounded hk hs h hpos)⟩
  · intro hd μ hpos
    refine ⟨?_, fun h => bounded_full_no_detection hk (dense_stat_full_bounded hk hd h hpos)⟩
    intro h
    obtain ⟨A, _, hA⟩ := dense_average_detection hk h hpos
    exact ⟨A, hA⟩
  · intro hs μ hpos
    exact ⟨fun h => sparse_outlier_detection hk h hpos,
      fun h hc => conjecture1_apply hc (sparse_comp_low_bounded hk hs h hpos)⟩
  · intro hd μ hpos
    exact ⟨fun h => dense_average_detection hk h hpos,
      fun h hc => conjecture1_apply hc (dense_comp_low_bounded hk hd h hpos)⟩

#print axioms theorem1

end GraphTesting
