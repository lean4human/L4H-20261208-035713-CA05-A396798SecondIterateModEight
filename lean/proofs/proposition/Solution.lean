-- trureturing-ref: 2c59c13aa5f9f7bccf16b802de9a1d3fc22cc71f
import Target
import D5.S1.Recurrence.Residue.IterateProductFourFiveThirdModEight

open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (Agree agree_subst iterate)
open D5.S1.Recurrence.Residue.IterateProductFourFiveEighthModEight (generatingSeries)

private theorem a396798_iterate_constant {R : Type} [CommRing R] (F : PowerSeries R)
    (hF : constantCoeff F = 0)
    (k : ℕ) : constantCoeff (iterate F k) = 0 := by
  induction k with
  | zero => exact constantCoeff_X
  | succ k ih => exact constantCoeff_subst_eq_zero hF _ ih

private theorem a396798_iterate_agree {d : ℕ} {F G : PowerSeries ℤ}
    (hF : constantCoeff F = 0) (hG : constantCoeff G = 0) (h : Agree d F G)
    (k : ℕ) : Agree d (iterate F k) (iterate G k) := by
  induction k with
  | zero => intro n hn; rfl
  | succ k ih => exact agree_subst hF hG ih h

private theorem a396798_step_contract {d : ℕ} {F G : PowerSeries ℤ}
    (hF : constantCoeff F = 0) (hG : constantCoeff G = 0)
    (h : (X : PowerSeries ℤ) ^ d ∣ F - G) :
    (X : PowerSeries ℤ) ^ (d + 1) ∣
      (X + iterate F 4 * iterate F 5) - (X + iterate G 4 * iterate G 5) := by
  have hAgree : Agree d F G := by
    simpa only [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero] using h
  have hDiff (k : ℕ) : (X : PowerSeries ℤ) ^ d ∣ iterate F k - iterate G k := by
    simpa only [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero] using
      a396798_iterate_agree hF hG hAgree k
  have first := mul_dvd_mul (hDiff 4) (X_dvd_iff.mpr (a396798_iterate_constant F hF 5))
  have second := mul_dvd_mul (hDiff 5) (X_dvd_iff.mpr (a396798_iterate_constant G hG 4))
  rw [← pow_succ] at first second
  convert dvd_add first second using 1
  ring

private theorem a396798_eq_generatingSeries (A : PowerSeries ℤ)
    (hA0 : constantCoeff A = 0) (hA : A = X + iterate A 4 * iterate A 5) :
    A = generatingSeries := by
  let step : PowerSeries ℤ → PowerSeries ℤ := fun F => X + iterate F 4 * iterate F 5
  let approx : ℕ → PowerSeries ℤ := fun d => step^[d] 0
  have approx_succ (d : ℕ) : approx (d + 1) = step (approx d) :=
    Function.iterate_succ_apply' step d 0
  have approx_zero (d : ℕ) : constantCoeff (approx d) = 0 := by
    induction d with
    | zero => simp [approx]
    | succ d ih =>
      rw [approx_succ]
      simp only [step, map_add, constantCoeff_X, map_mul,
        a396798_iterate_constant _ ih, mul_zero, zero_add]
  have agree_approx (d : ℕ) : (X : PowerSeries ℤ) ^ d ∣ A - approx d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [approx_succ]
      have h := a396798_step_contract hA0 (approx_zero d) ih
      change (X : PowerSeries ℤ) ^ (d + 1) ∣ step A - step (approx d) at h
      exact (show step A = A from hA.symm) ▸ h
  ext n
  have hn := X_pow_dvd_iff.mp (agree_approx (n + 1)) n (Nat.lt_succ_self n)
  simpa only [map_sub, sub_eq_zero, generatingSeries, coeff_mk, approx, step] using hn

open D5.S1.Recurrence.Residue

private theorem a396798_map_iterate (A : PowerSeries ℤ) (hA : constantCoeff A = 0)
    (k : ℕ) :
    (iterate A k).map (Int.castRingHom (ZMod 8)) =
      iterate (A.map (Int.castRingHom (ZMod 8))) k := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    change ((iterate A k).subst A).map _ = (iterate (A.map _) k).subst (A.map _)
    rw [map_subst (.of_constantCoeff_zero hA), ih]
    rfl

private theorem a396798_iterate_add {F : PowerSeries (ZMod 8)} (hF : constantCoeff F = 0)
    (j k : ℕ) : iterate F (j + k) = (iterate F j).subst (iterate F k) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    change (iterate F (j + k)).subst F = (iterate F j).subst ((iterate F k).subst F)
    rw [ih]
    exact subst_comp_subst_apply
      (.of_constantCoeff_zero (a396798_iterate_constant F hF k))
      (.of_constantCoeff_zero hF) (iterate F j)

private theorem a396798_subst_linear (f u : PowerSeries (ZMod 8))
    (hu : constantCoeff u = 0) : coeff 1 (f.subst u) = coeff 1 f * coeff 1 u := by
  rw [coeff_subst' (.of_constantCoeff_zero hu)]
  simp only [smul_eq_mul]
  rw [finsum_eq_single (a := 1)]
  · simp
  · intro k hk
    rcases k with _ | _ | k
    · simp
    · exact (hk rfl).elim
    · have hp : coeff 1 (u ^ (k + 2)) = 0 :=
        X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hu) (k + 2)) 1 (by omega)
      rw [hp, mul_zero]

private theorem a396798_clear_period (U : PowerSeries (ZMod 8))
    (c₂ c₃ c₄ c₅ : ZMod 8) (h₀ : coeff 0 U = 0) (h₁ : coeff 1 U = 1)
    (hperiod : ∀ n : ℕ, 1 < n → coeff n U =
      if (n - 2) % 4 = 0 then c₂ else if (n - 2) % 4 = 1 then c₃ else
      if (n - 2) % 4 = 2 then c₄ else c₅) :
    U * (1 - X ^ 4) =
      X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4 + C (c₅ - 1) * X ^ 5 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']
  simp only [map_add, coeff_X, coeff_C_mul, coeff_X_pow]
  by_cases hn : n < 6
  · interval_cases n <;>
      simp (disch := decide) [h₀, h₁, hperiod]
  · have hprev : 1 < n - 4 := by omega
    have hmod : (n - 4 - 2) % 4 = (n - 2) % 4 := by omega
    rw [ite_eq_left (by omega : 4 ≤ n), hperiod n (by omega), hperiod (n - 4) hprev,
      hmod, sub_self]
    simp only [ite_eq_right (by omega : n ≠ 1), ite_eq_right (by omega : n ≠ 2),
      ite_eq_right (by omega : n ≠ 3), ite_eq_right (by omega : n ≠ 4),
      ite_eq_right (by omega : n ≠ 5), mul_zero, add_zero]

private theorem a396798_polynomial_identity {R : Type} [CommRing R] (h8 : (8 : R) = 0)
    (x u v : R) (hD : IsUnit (1 - x ^ 4))
    (hu : u * (1 - x ^ 4) = x + 3 * x ^ 2 + x ^ 3 + 7 * x ^ 4 + 4 * x ^ 5)
    (hv : v * (1 - x ^ 4) = x + 5 * x ^ 2 + x ^ 3 + x ^ 4 + 4 * x ^ 5) :
    u + 2 * u ^ 2 + 4 * u ^ 3 = v := by
  let D := 1 - x ^ 4
  apply (hD.pow 3).mul_right_cancel
  change (u + 2 * u ^ 2 + 4 * u ^ 3) * D ^ 3 = v * D ^ 3
  calc
    _ = (u * D) * D ^ 2 + 2 * (u * D) ^ 2 * D + 4 * (u * D) ^ 3 := by ring
    _ = (v * D) * D ^ 2 := by
      change u * (1 - x ^ 4) * D ^ 2 + 2 * (u * (1 - x ^ 4)) ^ 2 * D +
        4 * (u * (1 - x ^ 4)) ^ 3 = v * (1 - x ^ 4) * D ^ 2
      rw [hu, hv]
      dsimp only [D]
      linear_combination (2 * x ^ 3 +
        8 * x ^ 4 +
        20 * x ^ 5 +
        46 * x ^ 6 +
        92 * x ^ 7 +
        166 * x ^ 8 +
        212 * x ^ 9 +
        342 * x ^ 10 +
        346 * x ^ 11 +
        314 * x ^ 12 +
        304 * x ^ 13 +
        164 * x ^ 14 +
        32 * x ^ 15) * h8
    _ = _ := by ring

/-- The full series identity verifies the low-degree coefficients as well as the tail. -/
theorem a396798_second_iterate_modEight (A : PowerSeries ℤ) (hA₀ : constantCoeff A = 0)
    (hA : A = X + a396798Iterate A 4 * a396798Iterate A 5) :
    (a396798Iterate A 2).map (Int.castRingHom (ZMod 8)) =
      X + 2 * X ^ 2 + 4 * X ^ 3 := by
  change A = X + iterate A 4 * iterate A 5 at hA
  change (iterate A 2).map _ = _
  rw [a396798_map_iterate A hA₀]
  let F := A.map (Int.castRingHom (ZMod 8))
  change iterate F 2 = _
  have hF₀ : constantCoeff F = 0 := by
    dsimp only [F]
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hA₀, map_zero]
  have hA₁ : coeff 1 A = 1 := by
    simpa only [map_add, coeff_one_X, coeff_one_mul,
      a396798_iterate_constant _ hA₀, mul_zero, zero_mul, add_zero] using congrArg (coeff 1) hA
  have hF₁ : coeff 1 F = 1 := by
    dsimp only [F]
    rw [coeff_map, hA₁, map_one]
  have iterate_zero := a396798_iterate_constant F hF₀
  have iterate_linear (k : ℕ) : coeff 1 (iterate F k) = 1 := by
    induction k with
    | zero => exact coeff_one_X
    | succ k ih => rw [iterate, a396798_subst_linear _ _ hF₀, ih, hF₁, mul_one]
  have hsource_eq := a396798_eq_generatingSeries A hA₀ hA
  have cast_coeff (n k : ℕ) :
      coeff n (iterate F k) = ((coeff n (iterate generatingSeries k) : ℤ) : ZMod 8) := by
    dsimp only [F]
    rw [← a396798_map_iterate A hA₀, coeff_map, hsource_eq]
    rfl
  have third_period (n : ℕ) (hn : 1 < n) :
      coeff n (iterate F 3) = if (n - 2) % 4 = 0 then 3 else
        if (n - 2) % 4 = 1 then 1 else if (n - 2) % 4 = 2 then 7 else 5 := by
    rw [cast_coeff]
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_one] using
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mpr
        (dvd_sub_comm.mp (IterateProductFourFiveThirdModEight.result n hn))
  have fifth_period (n : ℕ) (hn : 1 < n) :
      coeff n (iterate F 5) = if (n - 2) % 4 = 0 then 5 else
        if (n - 2) % 4 = 1 then 1 else if (n - 2) % 4 = 2 then 1 else 5 := by
    rw [cast_coeff]
    have h : ((coeff n (iterate generatingSeries 5) : ℤ) : ZMod 8) =
        if (n - 2) % 4 = 0 ∨ (n - 2) % 4 = 3 then 5 else 1 := by
      simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_one] using
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mpr
          (dvd_sub_comm.mp (IterateProductFourFiveFifthModEight.result n hn))
    rw [h]
    have hmod := Nat.mod_lt (n - 2) (by decide : 0 < 4)
    interval_cases (n - 2) % 4 <;> decide
  let K := iterate F 3
  let J := iterate F 5
  have hK₀ : constantCoeff K = 0 := iterate_zero 3
  have hK₁ : coeff 1 K = 1 := iterate_linear 3
  have hK := a396798_clear_period K 3 1 7 5
    (by rw [coeff_zero_eq_constantCoeff, hK₀]) hK₁ third_period
  have hJ := a396798_clear_period J 5 1 1 5
    (by rw [coeff_zero_eq_constantCoeff, iterate_zero 5]) (iterate_linear 5) fifth_period
  have h8 : (8 : PowerSeries (ZMod 8)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := ZMod 8)) (show (8 : ZMod 8) = 0 by decide)
  have hD : IsUnit (1 - X ^ 4 : PowerSeries (ZMod 8)) := by
    apply isUnit_iff_constantCoeff.mpr
    simp
  have hfive : K + 2 * K ^ 2 + 4 * K ^ 3 = J := by
    apply a396798_polynomial_identity h8 X K J hD
    · simpa only [map_ofNat, map_one, one_mul,
        show (5 : ZMod 8) - 1 = 4 by decide] using hK
    · simpa only [map_ofNat, map_one, one_mul,
        show (5 : ZMod 8) - 1 = 4 by decide] using hJ
  have hsubst : (X + 2 * X ^ 2 + 4 * X ^ 3 : PowerSeries (ZMod 8)).subst K = J := by
    let hSub : HasSubst K := .of_constantCoeff_zero hK₀
    rw [← coe_substAlgHom (R := ZMod 8) hSub]
    simpa only [map_add, map_mul, map_pow, map_ofNat, substAlgHom_X] using hfive
  have hEq : (iterate F 2).subst K =
      (X + 2 * X ^ 2 + 4 * X ^ 3 : PowerSeries (ZMod 8)).subst K := by
    exact (a396798_iterate_add hF₀ 2 3).symm.trans hsubst.symm
  have hunit : IsUnit (coeff 1 K) := hK₁.symm ▸ isUnit_one
  have hh := congrArg (fun p : PowerSeries (ZMod 8) => p.subst (K.substInvOfIsUnit hunit)) hEq
  rw [subst_comp_subst_apply (.of_constantCoeff_zero hK₀) (.substInvOfIsUnit K hunit),
    subst_comp_subst_apply (.of_constantCoeff_zero hK₀) (.substInvOfIsUnit K hunit),
    subst_substInvOfIsUnit_right K hK₀ hunit, X_subst, X_subst] at hh
  exact hh

theorem wishpool_solution : wishpool_target_prop := by
  intro A hA₀ hA n hn
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have h := congrArg (coeff n) (a396798_second_iterate_modEight A hA₀ hA)
  simpa (disch := omega) only [coeff_map, Int.coe_castRingHom, map_add,
    coeff_X, ← map_ofNat C, coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero, zero_add] using h
