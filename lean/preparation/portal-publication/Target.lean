import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Prime.Basic

def octuplePrime (m : ℕ) : Prop :=
  ∀ h ∈ ({0, 2, 12, 14, 18, 20, 30, 32} : Finset ℕ), (m + h).Prime

def wishpool_target_prop : Prop :=
  octuplePrime 663569 ∧ ∀ m : ℕ, m < 663569 → ¬ octuplePrime m
