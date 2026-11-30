import OMAStatements.S_mo_303516
import Mathlib

/-! Two explicit choices of `n` settle most `m`.

* `m` odd with `2φ(m) ≥ m + 3`: take `n = 2φ(m) - m`. Then `n ≥ 3`, so `φ(n)` is even, and
  `m + n = 2φ(m)` divides `φ(m)φ(n)`. This covers every odd prime.
* `m = 2^e·o` with `o` odd, `e ≥ 2` and `φ(m) ≥ o + 3`: take `n = 2^e (φ(m) - o)`. Here
  `x = φ(m) - o` is odd and at least 3, so `φ(n) = 2^(e-1) φ(x)` is divisible by `2^e`, and
  `m + n = 2^e φ(m)` divides `φ(m)φ(n)`. This covers every power of two from 8 on and most
  multiples of 4.

What remains: `m ≡ 2 (mod 4)` (H1), multiples of 4 with `φ(m) ≤ o + 2` such as
`m = 4·105` (H2), and odd `m` with `2φ(m) ≤ m + 2` such as `m = 105` (H3). -/
namespace OMA.R_mo_303516_R2
open OMA.S_mo_303516

/-- `m ≡ 2 (mod 4)`, written `m = 2o` with `o` odd. -/
def H1 : Prop := ∀ o : ℕ, Odd o → 6 < 2 * o →
  ∃ n : ℕ, 0 < n ∧ (2 * o + n) ∣ Nat.totient (2 * o) * Nat.totient n

/-- `m = 2^e·o` with `o` odd, `e ≥ 2` and `φ(m) ≤ o + 2`. -/
def H2 : Prop := ∀ e o : ℕ, 2 ≤ e → Odd o → 6 < 2 ^ e * o →
  Nat.totient (2 ^ e * o) ≤ o + 2 →
  ∃ n : ℕ, 0 < n ∧ (2 ^ e * o + n) ∣ Nat.totient (2 ^ e * o) * Nat.totient n

/-- Odd `m` with `2φ(m) ≤ m + 2`. -/
def H3 : Prop := ∀ m : ℕ, 6 < m → Odd m → 2 * Nat.totient m ≤ m + 2 →
  ∃ n : ℕ, 0 < n ∧ (m + n) ∣ Nat.totient m * Nat.totient n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_303516.main := by
  intro h1 h2 h3 m hm
  rcases Nat.even_or_odd m with hev | hodd
  · obtain ⟨e, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (by omega)
    rcases Nat.lt_or_ge e 2 with he | he
    · interval_cases e
      · exfalso
        simp only [pow_zero, one_mul] at hev
        exact (Nat.not_even_iff_odd.mpr ho) hev
      · simpa using h1 o ho (by simpa using hm)
    · by_cases hc : o + 3 ≤ Nat.totient (2 ^ e * o)
      · set g := Nat.totient (2 ^ e * o) with hg
        have hge : Even g := Nat.totient_even (by omega)
        have hx : Odd (g - o) := by
          obtain ⟨a, ha⟩ := hge
          obtain ⟨b, hb⟩ := ho
          exact ⟨a - b - 1, by omega⟩
        obtain ⟨c, hc'⟩ := Nat.totient_even (n := g - o) (by omega)
        have hcop : Nat.Coprime (2 ^ e) (g - o) :=
          Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr hx)
        have htn : Nat.totient (2 ^ e * (g - o)) = 2 ^ e * c := by
          rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (by omega), hc']
          obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
          simp [pow_succ]
          ring
        refine ⟨2 ^ e * (g - o), Nat.mul_pos (by positivity) (by omega), ?_⟩
        rw [htn, show 2 ^ e * o + 2 ^ e * (g - o) = 2 ^ e * g by
          rw [← mul_add]; congr 1; omega]
        exact ⟨c, by ring⟩
      · exact h2 e o he ho hm (by omega)
  · by_cases hc : m + 3 ≤ 2 * Nat.totient m
    · refine ⟨2 * Nat.totient m - m, by omega, ?_⟩
      obtain ⟨k, hk⟩ := Nat.totient_even (n := 2 * Nat.totient m - m) (by omega)
      rw [show m + (2 * Nat.totient m - m) = 2 * Nat.totient m by omega, hk]
      exact ⟨k, by ring⟩
    · exact h3 m hm hodd (by omega)

end OMA.R_mo_303516_R2
