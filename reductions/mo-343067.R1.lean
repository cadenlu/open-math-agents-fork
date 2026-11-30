import OMAStatements.S_mo_343067
import Mathlib

/-! An even number `n` with `h(n) ≥ 4` is divisible by `16`. Pairwise coprime `a, b, c` have at
most one even member. If all three are odd, `a + b`, `b + c`, `c + a` would all be divisible by
`16`, forcing `16 ∣ 2a`, which is impossible for odd `a`. So a counterexample has exactly one
even member; by symmetry call it `a`, and then `16 ∣ a` and `16 ∣ b + c`. The remaining case is
split by whether `3` divides one of the six numbers (it then divides it at least `3⁴` times). -/
namespace OMA.R_mo_343067_R1
open OMA.S_mo_343067

/-- The remaining case when `3` divides none of the six numbers. -/
def H1 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    Nat.gcd a b = 1 → Nat.gcd b c = 1 → Nat.gcd c a = 1 →
    16 ∣ a → Odd b → Odd c → 16 ∣ b + c →
    ¬ 3 ∣ a → ¬ 3 ∣ b → ¬ 3 ∣ c → ¬ 3 ∣ a + b → ¬ 3 ∣ b + c → ¬ 3 ∣ c + a →
    h a ≤ 3 ∨ h b ≤ 3 ∨ h c ≤ 3 ∨ h (a + b) ≤ 3 ∨ h (b + c) ≤ 3 ∨ h (c + a) ≤ 3

/-- The remaining case when `3` divides one of the six numbers. -/
def H2 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    Nat.gcd a b = 1 → Nat.gcd b c = 1 → Nat.gcd c a = 1 →
    16 ∣ a → Odd b → Odd c → 16 ∣ b + c →
    (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c ∨ 3 ∣ a + b ∨ 3 ∣ b + c ∨ 3 ∣ c + a) →
    h a ≤ 3 ∨ h b ≤ 3 ∨ h c ≤ 3 ∨ h (a + b) ≤ 3 ∨ h (b + c) ≤ 3 ∨ h (c + a) ≤ 3

lemma sixteen_dvd {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) (hh : 3 < h n) : 16 ∣ n := by
  have hp : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.ne'⟩
  unfold h at hh
  rw [dif_pos ⟨2, hp⟩] at hh
  have hle := Finset.inf'_le n.factorization hp
  have h4 : 4 ≤ n.factorization 2 := by omega
  exact (Nat.pow_dvd_pow 2 h4).trans (Nat.ordProj_dvd n 2)

lemma not_both_even {x y : ℕ} (hxy : Nat.gcd x y = 1) (hx : Even x) (hy : Even y) : False := by
  have : 2 ∣ Nat.gcd x y := Nat.dvd_gcd (even_iff_two_dvd.mp hx) (even_iff_two_dvd.mp hy)
  rw [hxy] at this
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_343067.main := by
  intro h1 h2
  -- the case with exactly one even member, placed first
  have one : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      Nat.gcd x y = 1 → Nat.gcd y z = 1 → Nat.gcd z x = 1 →
      Even x → Odd y → Odd z →
      3 < h x → 3 < h y → 3 < h z → 3 < h (x + y) → 3 < h (y + z) → 3 < h (z + x) → False := by
    intro x y z hx hy hz hxy hyz hzx ex oy oz b1 b2 b3 b4 b5 b6
    have d1 : 16 ∣ x := sixteen_dvd hx (even_iff_two_dvd.mp ex) b1
    have d2 : 16 ∣ y + z := sixteen_dvd (by omega) (even_iff_two_dvd.mp (oy.add_odd oz)) b5
    by_cases h3 : 3 ∣ x ∨ 3 ∣ y ∨ 3 ∣ z ∨ 3 ∣ x + y ∨ 3 ∣ y + z ∨ 3 ∣ z + x
    · rcases h2 x y z hx hy hz hxy hyz hzx d1 oy oz d2 h3 with c | c | c | c | c | c <;> omega
    · push Not at h3
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h3
      rcases h1 x y z hx hy hz hxy hyz hzx d1 oy oz d2 n1 n2 n3 n4 n5 n6 with
        c | c | c | c | c | c <;> omega
  intro a b c ha hb hc hab hbc hca
  by_contra hcon
  push Not at hcon
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hcon
  rcases Nat.even_or_odd a with ea | oa <;> rcases Nat.even_or_odd b with eb | ob <;>
    rcases Nat.even_or_odd c with ec | oc
  · exact not_both_even hab ea eb
  · exact not_both_even hab ea eb
  · exact not_both_even hca ec ea
  · exact one a b c ha hb hc hab hbc hca ea ob oc b1 b2 b3 b4 b5 b6
  · exact not_both_even hbc eb ec
  · exact one b c a hb hc ha hbc hca hab eb oc oa b2 b3 b1 b5 b6 b4
  · exact one c a b hc ha hb hca hab hbc ec oa ob b3 b1 b2 b6 b4 b5
  · have d1 := sixteen_dvd (by omega) (even_iff_two_dvd.mp (oa.add_odd ob)) b4
    have d2 := sixteen_dvd (by omega) (even_iff_two_dvd.mp (ob.add_odd oc)) b5
    have d3 := sixteen_dvd (by omega) (even_iff_two_dvd.mp (oc.add_odd oa)) b6
    obtain ⟨k, hk⟩ := oa
    omega

end OMA.R_mo_343067_R1
