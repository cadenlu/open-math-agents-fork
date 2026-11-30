import OMAStatements.S_mo_302507
import Mathlib

/-! With `y = 0` the square condition reads `x⁴ = (x²)²`, so any `n` that is a sum of three
squares works. A solution for `n` scaled by 2 gives one for `4n`, since
`(2x)⁴ + 1680 (2y)³ (2z) = 16 (x⁴ + 1680 y³ z)`. By Legendre's three-square theorem (H1, not in
Mathlib yet) the only case left is `n ≡ 7 (mod 8)` (H2). -/
namespace OMA.R_mo_302507_R1
open OMA.S_mo_302507

/-- The part of Legendre's three-square theorem needed here. -/
def H1 : Prop := ∀ n : ℕ, n % 4 ≠ 0 → n % 8 ≠ 7 → ∃ a b c : ℕ, n = a^2 + b^2 + c^2

/-- The remaining case `n ≡ 7 (mod 8)`. -/
def H2 : Prop := ∀ n : ℕ, n % 8 = 7 → ∃ x y z w : ℕ,
    n = x^2 + y^2 + z^2 + w^2 ∧ IsSquare (x^4 + 1680 * y^3 * z)

theorem main : H1 → H2 → type_of% @OMA.S_mo_302507.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases h4 : n % 4 = 0
  · rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨0, 0, 0, 0, by simp, ⟨0, by simp⟩⟩
    · obtain ⟨x, y, z, w, hn, r, hr⟩ := ih (n / 4) (by omega)
      refine ⟨2 * x, 2 * y, 2 * z, 2 * w, ?_, ⟨4 * r, ?_⟩⟩
      · have : n = 4 * (n / 4) := by omega
        rw [this, hn]; ring
      · calc (2 * x)^4 + 1680 * (2 * y)^3 * (2 * z)
            = 16 * (x^4 + 1680 * y^3 * z) := by ring
          _ = 4 * r * (4 * r) := by rw [hr]; ring
  · by_cases h7 : n % 8 = 7
    · exact h2 n h7
    · obtain ⟨a, b, c, h⟩ := h1 n h4 h7
      exact ⟨a, 0, b, c, by rw [h]; ring, ⟨a^2, by ring⟩⟩

end OMA.R_mo_302507_R1
