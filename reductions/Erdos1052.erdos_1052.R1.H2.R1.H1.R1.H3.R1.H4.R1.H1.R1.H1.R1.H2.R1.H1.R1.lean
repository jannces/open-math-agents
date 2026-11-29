import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @jannces
-- Split on the exponent of the prime 1906220881 in n: either it is exactly 1 (H1),
-- or its square divides n, so (being prime) it lies in S (H2).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let v := n.factorization
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S →
    a % 820 ≠ 410 →
    41 ∣ 1+5^v 5 → v 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    9161 ∣ v 5 → 1942133 ∈ S → 1906220881 ∣ n →
    v 1906220881 = 1 →
    a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let v := n.factorization
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S →
    a % 820 ≠ 410 →
    41 ∣ 1+5^v 5 → v 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    9161 ∣ v 5 → 1942133 ∈ S → 1906220881 ∈ S →
    a ≤ A

set_option maxRecDepth 100000 in
lemma prime_1906220881 : Nat.Prime 1906220881 := by norm_num

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A1 A2, ?_⟩
  intro n v a hU S hS hc hneg h3 ha hp1 hq2 hz hcard hzS h20 h5 h41 h820 h415 hv5 h13 h9161
    h9161v h194 hdiv
  by_cases hsq : 1906220881 ^ 2 ∣ n
  · have hmem : 1906220881 ∈ S := (hS _).2 ⟨prime_1906220881, by norm_num, hsq⟩
    exact le_trans (hA2 n hU S hS hc hneg h3 ha hp1 hq2 hz hcard hzS h20 h5 h41 h820 h415 hv5
      h13 h9161 h9161v h194 hmem) (le_max_right _ _)
  · have hn : n ≠ 0 := Nat.pos_iff_ne_zero.mp hU.2
    have hpos : 1 ≤ v 1906220881 := by
      have := (prime_1906220881.pow_dvd_iff_le_factorization hn (k := 1)).mp (by simpa using hdiv)
      exact this
    have hlt : v 1906220881 < 2 := by
      by_contra hge
      exact hsq ((prime_1906220881.pow_dvd_iff_le_factorization hn).mpr (not_lt.mp hge))
    have hv1 : v 1906220881 = 1 := by omega
    exact le_trans (hA1 n hU S hS hc hneg h3 ha hp1 hq2 hz hcard hzS h20 h5 h41 h820 h415 hv5
      h13 h9161 h9161v h194 hdiv hv1) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
