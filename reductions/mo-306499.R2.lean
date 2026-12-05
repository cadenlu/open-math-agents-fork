import OMAStatements.S_mo_306499
import Mathlib

/-! If `n > 1` is not a perfect power, the only pairs with `c ^ d = n` are `(n, 1)`, so the
proper exp-divisors of `n` are just `{1}`, `t(n) = 1 = t(1)`, and the orbit is periodic from
step 1. What remains is `n = c ^ d` with `c ≥ 2`, `d ≥ 2`, split by whether `d` is prime.
For a prime `d` and `c` not itself a perfect power, the exp-divisors are `{1, c, d}`. -/
namespace OMA.R_mo_306499_R2
open OMA.S_mo_306499

/-- Perfect powers with a prime exponent. -/
def H1 : Prop := ∀ c d : ℕ, 2 ≤ c → d.Prime →
  ∃ k p : ℕ, 0 < p ∧ t^[k + p] (c ^ d) = t^[k] (c ^ d)

/-- Perfect powers with a composite exponent. -/
def H2 : Prop := ∀ c d : ℕ, 2 ≤ c → 2 ≤ d → ¬ d.Prime →
  ∃ k p : ℕ, 0 < p ∧ t^[k + p] (c ^ d) = t^[k] (c ^ d)

theorem main : H1 → H2 → type_of% @OMA.S_mo_306499.main := by
  intro h1 h2 n hn
  by_cases hpp : ∃ c d : ℕ, 2 ≤ d ∧ n = c ^ d
  · obtain ⟨c, d, hd, rfl⟩ := hpp
    have hc : 2 ≤ c := by
      rcases Nat.lt_or_ge c 2 with hc | hc
      · interval_cases c
        · rw [zero_pow (by omega)] at hn; omega
        · rw [one_pow] at hn; omega
      · exact hc
    by_cases hdp : d.Prime
    · exact h1 c d hc hdp
    · exact h2 c d hc hd hdp
  · have ht : t n = 1 := by
      unfold t
      rw [if_neg (by omega)]
      apply Finset.prod_eq_one
      intro x hx
      simp only [expDivisors, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hx
      obtain ⟨hxn, ⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, hx⟩ := hx
      simp only at hab hx
      rcases Nat.lt_or_ge b 2 with hb2 | hb2
      · interval_cases b
        · rw [pow_zero] at hab; omega
        · rw [pow_one] at hab
          rcases hx with rfl | rfl
          · exact absurd hab hxn
          · rfl
      · exact absurd ⟨a, b, hb2, hab.symm⟩ hpp
    have t1 : t 1 = 1 := by unfold t; simp
    refine ⟨1, 1, one_pos, ?_⟩
    show t^[2] n = t^[1] n
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id, ht, t1]

end OMA.R_mo_306499_R2
