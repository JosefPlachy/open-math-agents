import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2


open WeierstrassCurve EllipticCurveRank

def M (A B : ℚ) : Affine ℚ := ⟨0, 0, 0, A, B⟩

theorem ns {A B C D u x y : ℚ} (hu : u ≠ 0)
    (hC : C = u ^ 4 * A) (hD : D = u ^ 6 * B) (h : (M A B).Nonsingular x y) :
    (M C D).Nonsingular (u ^ 2 * x) (u ^ 3 * y) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff] at h ⊢
  simp only [M, zero_mul, add_zero, zero_sub] at h ⊢
  rw [hC, hD]
  constructor
  · linear_combination (u ^ 6) * h.1
  · rcases h.2 with h | h
    · left
      have hne := mul_ne_zero (pow_ne_zero 4 hu) h
      convert hne using 1
      ring
    · right
      have hne := mul_ne_zero (pow_ne_zero 3 hu) h
      convert hne using 1
      ring

def sP {A B C D u : ℚ} (hu : u ≠ 0)
    (hC : C = u ^ 4 * A) (hD : D = u ^ 6 * B) :
    (M A B).Point → (M C D).Point
  | .zero => .zero
  | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) (ns hu hC hD h)

theorem sx {u x₁ x₂ : ℚ} (hu : u ≠ 0) :
    u ^ 2 * x₁ = u ^ 2 * x₂ ↔ x₁ = x₂ :=
  ⟨mul_left_cancel₀ (pow_ne_zero 2 hu), congrArg (fun x => u ^ 2 * x)⟩

theorem sy {A B C D u x₂ y₁ y₂ : ℚ} (hu : u ≠ 0) :
    u ^ 3 * y₁ = (M C D).negY (u ^ 2 * x₂) (u ^ 3 * y₂) ↔
      y₁ = (M A B).negY x₂ y₂ := by
  simp only [Affine.negY, M, zero_mul, sub_zero, ← mul_neg]
  exact ⟨mul_left_cancel₀ (pow_ne_zero 3 hu), congrArg (fun y => u ^ 3 * y)⟩

theorem sr (u s t : ℚ) (k : ℕ) (hu : u ≠ 0) :
    (u ^ (k + 1) * s) / (u ^ k * t) = u * (s / t) := by
  rw [pow_succ, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero k hu), mul_div_assoc]

theorem ss {A B C D u x₁ x₂ y₁ y₂ : ℚ} (hu : u ≠ 0)
    (hC : C = u ^ 4 * A) :
    (M C D).slope (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * (M A B).slope x₁ x₂ y₁ y₂ := by
  simp only [Affine.slope, sx hu, sy (A := A) (B := B) hu]
  split_ifs
  · ring
  · simp only [M, Affine.negY, mul_zero, zero_mul, add_zero, sub_zero, hC]
    have hn : 3 * (u ^ 2 * x₁) ^ 2 + u ^ 4 * A = u ^ 4 * (3 * x₁ ^ 2 + A) := by ring
    have hd : u ^ 3 * y₁ - -(u ^ 3 * y₁) = u ^ 3 * (y₁ - -y₁) := by ring
    rw [hn, hd]
    exact sr u _ _ 3 hu
  · rw [← mul_sub, ← mul_sub]
    exact sr u _ _ 2 hu

theorem sA {A B C D u : ℚ} (hu : u ≠ 0)
    (hC : C = u ^ 4 * A) (hD : D = u ^ 6 * B)
    (P Q : (M A B).Point) :
    sP hu hC hD (P + Q) = sP hu hC hD P + sP hu hC hD Q := by
  cases P with
  | zero => rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      have hex :
          (u ^ 2 * x₁ = u ^ 2 * x₂ ∧
            u ^ 3 * y₁ = (M C D).negY (u ^ 2 * x₂) (u ^ 3 * y₂)) ↔
          (x₁ = x₂ ∧ y₁ = (M A B).negY x₂ y₂) :=
        and_congr (sx hu) (sy hu)
      by_cases hv : x₁ = x₂ ∧ y₁ = (M A B).negY x₂ y₂
      · obtain ⟨hx, hy⟩ := hex.mpr hv
        simp only [Affine.Point.add_of_Y_eq hv.1 hv.2, sP,
          Affine.Point.add_of_Y_eq hx hy]
        rfl
      · have hv' := fun h => hv (hex.mp h)
        simp only [Affine.Point.add_some hv, sP, Affine.Point.add_some hv',
          Affine.Point.some.injEq]
        constructor <;> simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY] <;>
          rw [ss (B := B) (D := D) hu hC] <;>
          simp only [M, zero_mul, add_zero, sub_zero] <;> ring

def sE {A B C D u : ℚ} (hu : u ≠ 0)
    (hC : C = u ^ 4 * A) (hD : D = u ^ 6 * B) :
    (M A B).Point ≃+ (M C D).Point := by
  have hA : A = u⁻¹ ^ 4 * C := by rw [hC]; field_simp [hu]
  have hB : B = u⁻¹ ^ 6 * D := by rw [hD]; field_simp [hu]
  exact
    { toFun := sP hu hC hD
      invFun := sP (inv_ne_zero hu) hA hB
      left_inv := by
        intro P
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [sP, Affine.Point.some.injEq]
          constructor <;> field_simp [hu]
      right_inv := by
        intro P
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [sP, Affine.Point.some.injEq]
          constructor <;> field_simp [hu]
      map_add' := sA hu hC hD }

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2.H2 := by
  intro E a b _ hb
  have hu : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold RatEllipticCurve.twistRank RatEllipticCurve.quadraticTwist
  exact (sE (u := (b : ℚ)) hu (by push_cast; ring)
    (by push_cast; ring)).toIntLinearEquiv.finrank_eq.symm
