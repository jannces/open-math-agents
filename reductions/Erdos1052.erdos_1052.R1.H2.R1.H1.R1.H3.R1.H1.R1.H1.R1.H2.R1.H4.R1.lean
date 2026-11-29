import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H4
-- Credit: @jannces
-- Split of H4 by the active index d: H1 covers d = 17, 23; H2 covers d = 25, 29;
-- H3 covers d = 31, 35; H4 covers d = 37. The redundant parity hypothesis is dropped.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1

def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 2 ≤ S.card →
    ((n.factorization 3 % 34 = 17 ∧ 103 ∣ n ∧ 307 ∣ n ∧ 1021 ∣ n) ∨
      n.factorization 3 % 46 = 23) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 2 ≤ S.card →
    ((n.factorization 3 % 50 = 25 ∧ 61 ∣ n ∧ 151 ∣ n) ∨
      (n.factorization 3 % 58 = 29 ∧ 523 ∣ n ∧ 6091 ∣ n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H3 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 2 ≤ S.card →
    ((n.factorization 3 % 62 = 31 ∧ 6883 ∣ n) ∨
      (n.factorization 3 % 70 = 35 ∧ 61 ∣ n ∧ 547 ∣ n ∧
        ∀ q ∈ ([17, 23, 25, 29, 31, 37] : List ℕ), ¬ q ∣ n.factorization 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H4 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 2 ≤ S.card →
    n.factorization 3 % 74 = 37 → 18427 ∣ n →
    (∀ q ∈ ([17, 23, 25, 29, 31, 35] : List ℕ), ¬ q ∣ n.factorization 3) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩ ⟨K3, h3⟩ ⟨K4, h4⟩
  refine ⟨K1 + K2 + K3 + K4, ?_⟩
  intro n hn S hS h3S hcard _hodd ⟨d, hd, hmod, c17, c25, c29, c31, c35, c37⟩ hsup
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := h1 n hn S hS h3S hcard (Or.inl ⟨hmod, c17 rfl⟩) hsup; omega
  · have := h1 n hn S hS h3S hcard (Or.inr hmod) hsup; omega
  · have := h2 n hn S hS h3S hcard (Or.inl ⟨hmod, c25 rfl⟩) hsup; omega
  · have := h2 n hn S hS h3S hcard (Or.inr ⟨hmod, c29 rfl⟩) hsup; omega
  · have := h3 n hn S hS h3S hcard (Or.inl ⟨hmod, c31 rfl⟩) hsup; omega
  · have := h3 n hn S hS h3S hcard (Or.inr ⟨hmod, c35 rfl⟩) hsup; omega
  · obtain ⟨a, b⟩ := c37 rfl
    have := h4 n hn S hS h3S hcard hmod a b hsup; omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
