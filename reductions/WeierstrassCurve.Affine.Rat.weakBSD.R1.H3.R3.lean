import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3
-- Credit: JosefPlachy
--
-- H1 is the Hasse-Weil continuation over Q together with a finite order at s = 1.
-- H2 is the arithmetic growth of the concrete product D n * s n at that same order.
-- The parent hypothesis is exactly the conjunction of those two inputs.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3

/-- A meromorphic continuation of finite order at the central point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a

/-- The level counts grow by the central order and stay positive. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
      let D : ℕ → ℕ := fun n ↦
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
      let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ N, ∀ n, N ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 := by
  intro hCont hGrow E _
  obtain ⟨L, a, hL, ha⟩ := hCont E
  obtain ⟨N, hN⟩ := hGrow E L a hL ha
  refine ⟨L, a, hL, ha, N, ?_⟩
  exact hN

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3
