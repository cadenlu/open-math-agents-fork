import OMAStatements.S_mo_107545
import Mathlib

/-! The two exceptional primes are settled by explicit sets: `A = {0, 1}` for `p = 5` and
`A = {0, 1, 4}` for `p = 13` (checked by `decide`). The only primes `p ≡ 1 (mod 4)` below `17`
are `5` and `13`, so what remains is to rule out such an `A` for every prime `p ≥ 17` with
`p ≡ 1 (mod 4)`, split by whether `2` is a square mod `p` (`p ≡ 1 (mod 8)`, H1) or not
(`p ≡ 5 (mod 8)`, H2). -/
namespace OMA.R_mo_107545_R1
open OMA.S_mo_107545
open scoped Pointwise

/-- Primes `p ≥ 17` with `p ≡ 1 (mod 8)`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 17 ≤ p → p % 8 = 1 →
  ¬ ∃ A : Set (ZMod p), A - A = squares p

/-- Primes `p ≥ 17` with `p ≡ 5 (mod 8)`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 17 ≤ p → p % 8 = 5 →
  ¬ ∃ A : Set (ZMod p), A - A = squares p

lemma squares_eq (p : ℕ) [NeZero p] :
    squares p = ((Finset.univ.image (fun x : ZMod p => x ^ 2) : Finset (ZMod p)) : Set (ZMod p)) := by
  ext y; simp [squares]

lemma witness5 : ∃ A : Set (ZMod 5), A - A = squares 5 := by
  refine ⟨((({0, 1} : Finset (ZMod 5))) : Set (ZMod 5)), ?_⟩
  rw [← Finset.coe_sub, squares_eq]
  congr 1
  decide

lemma witness13 : ∃ A : Set (ZMod 13), A - A = squares 13 := by
  refine ⟨((({0, 1, 4} : Finset (ZMod 13))) : Set (ZMod 13)), ?_⟩
  rw [← Finset.coe_sub, squares_eq]
  congr 1
  decide

theorem main : H1 → H2 → type_of% @OMA.S_mo_107545.main := by
  intro h1 h2 p hp hp4
  by_cases h : p = 5 ∨ p = 13
  · refine ⟨fun _ => h, fun _ => ?_⟩
    rcases h with rfl | rfl
    · exact witness5
    · exact witness13
  · have p17 : 17 ≤ p := by
      by_contra hlt
      push Not at hlt h
      have := hp.two_le
      interval_cases p <;> simp_all <;> norm_num at hp
    refine ⟨fun hA => ?_, fun h' => absurd h' h⟩
    rcases (show p % 8 = 1 ∨ p % 8 = 5 by omega) with h8 | h8
    · exact absurd hA (h1 p hp p17 h8)
    · exact absurd hA (h2 p hp p17 h8)

end OMA.R_mo_107545_R1
