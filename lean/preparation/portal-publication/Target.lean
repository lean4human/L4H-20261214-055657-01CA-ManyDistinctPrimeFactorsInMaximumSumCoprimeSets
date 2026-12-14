import Mathlib

def wishpool_target_prop : Prop := (
let admissible : ℕ → Finset ℕ → Prop := fun n S =>
  S ⊆ Finset.Icc 1 n ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime a b
let weight : Finset ℕ → ℕ := fun S => Finset.sum S (fun a => a)
∀ r : ℕ, 1 ≤ r →
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
    ∀ S : Finset ℕ, admissible n S →
      (∀ T : Finset ℕ, admissible n T → weight T ≤ weight S) →
      ∃ a ∈ S, r < (Nat.primeFactors a).card
)
