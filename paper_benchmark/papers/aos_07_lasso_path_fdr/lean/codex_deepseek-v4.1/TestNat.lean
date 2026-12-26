example (m : ℕ) : m ≤ 100 * ((m + 99) / 100) := by omega
example (m : ℕ) : (m + 99) / 100 ≤ m + 1 := by omega
example (m : ℕ) (hm : 1 ≤ m) : (m + 99) / 100 ≤ m := by omega
example (m : ℕ) (hm : 1 ≤ m) : 1 ≤ (m + 99) / 100 := by omega
example (m : ℕ) (hm : 1 ≤ m) : m ≤ 100 * ((m + 99) / 100) := by omega
