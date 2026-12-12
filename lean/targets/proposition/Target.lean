import Mathlib

def ramseySquaredNormProgression : Prop :=
  (∀ (n M : ℕ) (a d : EuclideanSpace ℝ (Fin n)) (U : ℝ), 2 ≤ M →
    ‖d‖^2 = U → ∃ β γ : ℝ, ∀ k : Fin M, ‖a + k.val • d‖^2 = U * (k.val : ℝ)^2 + β * k.val + γ) ∧
  (∀ (n : ℕ) (a d : EuclideanSpace ℝ (Fin n)) (R : ℝ), ‖d‖^2 = R →
    ‖a‖^2 - 2 * ‖a+d‖^2 + ‖a+2 • d‖^2 = 2*R)

def wishpool_target_prop : Prop :=
  ramseySquaredNormProgression
