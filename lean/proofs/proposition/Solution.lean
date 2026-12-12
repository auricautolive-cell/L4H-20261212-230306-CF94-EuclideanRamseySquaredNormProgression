import Target

private theorem ramseySquaredNormShift {n : ℕ} (a d : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖a + k • d‖ ^ 2 =
      ‖d‖ ^ 2 * (k : ℝ) ^ 2 + (2 * inner ℝ a d) * (k : ℝ) + ‖a‖ ^ 2 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro n M a d U _ hU
    refine ⟨2 * inner ℝ a d, ‖a‖ ^ 2, fun k => ?_⟩
    rw [ramseySquaredNormShift, hU]
  · intro n a d R hR
    have h₁ := ramseySquaredNormShift a d 1
    have h₂ := ramseySquaredNormShift a d 2
    norm_num at h₁ h₂
    rw [h₁, h₂, hR]
    ring
