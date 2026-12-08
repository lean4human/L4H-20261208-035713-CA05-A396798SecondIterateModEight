import Mathlib.RingTheory.PowerSeries.Substitution

open PowerSeries

/-- Iteration by formal substitution, starting with the identity series X. -/
noncomputable def a396798Iterate (A : PowerSeries ℤ) : ℕ → PowerSeries ℤ
  | 0 => X
  | k + 1 => (a396798Iterate A k).subst A

/-- Hanna's second conjecture for OEIS A396798. -/
def wishpool_target_prop : Prop :=
  ∀ (A : PowerSeries ℤ), constantCoeff A = 0 →
    A = X + a396798Iterate A 4 * a396798Iterate A 5 →
    ∀ n : ℕ, 3 < n → (8 : ℤ) ∣ coeff n (a396798Iterate A 2)
