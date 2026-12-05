import OMAStatements.S_mo_270785
import Mathlib

/-! For every `r ≥ 2`, `a 1 = -1` and `a 2 = 0`, so `n = 2` is always a zero. For `r = 2` and
`r = 3` the recurrence modulo `3` has period dividing `6`: for `r = 2`,
`a n mod 3 = 1, 2, 0, 2, 1, 0` according to `n mod 6`, and for `r = 3`,
`a n mod 3 = 1, 2, 0` according to `n mod 3`. Hence for `r ∈ {2, 3}`, `a n ≠ 0` unless
`n ≡ 2 (mod 3)`. What remains: `n ≡ 2 (mod 3)`, `n ≠ 2` for `r ∈ {2, 3}` (H1), and `r ≥ 4` (H2). -/
namespace OMA.R_mo_270785_R2
open OMA.S_mo_270785

/-- `r ∈ {2, 3}` and `n ≡ 2 (mod 3)` with `n ≠ 2`. -/
def H1 : Prop := ∀ (r : ℕ), (r = 2 ∨ r = 3) → ∀ (a : ℕ → ℤ), a 0 = 1 →
    (∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k)) →
    ∀ n, n % 3 = 2 → n ≠ 2 → a n ≠ 0

/-- `r ≥ 4` and `n ≠ 2`. -/
def H2 : Prop := ∀ (r : ℕ), 4 ≤ r → ∀ (a : ℕ → ℤ), a 0 = 1 →
    (∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k)) →
    ∀ n, n ≠ 2 → a n ≠ 0

lemma choose_two_add_three (n : ℕ) : (n + 3).choose 2 = n.choose 2 + 3 * n + 3 := by
  simp [Nat.choose_succ_succ', Nat.choose_one_right]
  omega

lemma choose_two_mod (n : ℕ) : (n.choose 2) % 3 = if n % 3 = 2 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | n + 3 =>
      rw [choose_two_add_three, show (n + 3) % 3 = n % 3 by omega]
      have := ih n (by omega)
      split_ifs at this ⊢ <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_270785.main := by
  intro h1 h2 r hr a h0 hrec
  have a1 : a 1 = -1 := by
    rw [hrec 0]; simp [h0]
  have a2 : a 2 = 0 := by
    rw [hrec 1, show min 1 (r - 1) + 1 = 2 by omega]
    simp [Finset.sum_range_succ, a1, h0]
  intro n
  constructor
  swap
  · rintro rfl; exact a2
  intro hn
  by_contra hn2
  rcases (show r = 2 ∨ r = 3 ∨ 4 ≤ r by omega) with rfl | rfl | r4
  · -- r = 2
    have hrc : ∀ m, a (m + 2) = -(a (m + 1) + ((m + 1 : ℕ) : ℤ) * a m) := by
      intro m
      rw [hrec (m + 1), show min (m + 1) (2 - 1) + 1 = 2 by omega]
      simp [Finset.sum_range_succ]
    have key : ∀ m, a m % 3 =
        if m % 3 = 2 then 0 else if m % 6 = 0 ∨ m % 6 = 4 then 1 else 2 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        match m with
        | 0 => simp [h0]
        | 1 => simp [a1]
        | m + 2 =>
          have i1 := ih (m + 1) (by omega)
          have i0 := ih m (by omega)
          rw [hrc m]
          have hm : (((m + 1 : ℕ) : ℤ) * a m) % 3 = ((((m + 1 : ℕ) : ℤ) % 3) * (a m % 3)) % 3 :=
            Int.mul_emod _ _ _
          push_cast at hm ⊢
          rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with c | c | c
          · rw [show ((m : ℤ) + 1) % 3 = 1 by omega] at hm
            split_ifs at i0 i1 ⊢ <;> omega
          · rw [show ((m : ℤ) + 1) % 3 = 2 by omega] at hm
            split_ifs at i0 i1 ⊢ <;> omega
          · rw [show ((m : ℤ) + 1) % 3 = 0 by omega] at hm
            split_ifs at i0 i1 ⊢ <;> omega
    by_cases h3 : n % 3 = 2
    · exact h1 2 (Or.inl rfl) a h0 hrec n h3 hn2 hn
    · have := key n
      rw [hn] at this
      split_ifs at this <;> omega
  · -- r = 3
    have hrc : ∀ m, a (m + 3) =
        -(a (m + 2) + ((m + 2 : ℕ) : ℤ) * a (m + 1) + (((m + 2).choose 2 : ℕ) : ℤ) * a m) := by
      intro m
      rw [hrec (m + 2), show min (m + 2) (3 - 1) + 1 = 3 by omega]
      simp [Finset.sum_range_succ]
    have key : ∀ m, a m % 3 = if m % 3 = 2 then 0 else if m % 3 = 0 then 1 else 2 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        match m with
        | 0 => simp [h0]
        | 1 => simp [a1]
        | 2 => simp [a2]
        | m + 3 =>
          have i2 := ih (m + 2) (by omega)
          have i1 := ih (m + 1) (by omega)
          have i0 := ih m (by omega)
          rw [hrc m]
          have hc := choose_two_mod (m + 2)
          have hm1 : (((m + 2 : ℕ) : ℤ) * a (m + 1)) % 3 =
              ((((m + 2 : ℕ) : ℤ) % 3) * (a (m + 1) % 3)) % 3 := Int.mul_emod _ _ _
          have hm2 : ((((m + 2).choose 2 : ℕ) : ℤ) * a m) % 3 =
              (((((m + 2).choose 2 : ℕ) : ℤ) % 3) * (a m % 3)) % 3 := Int.mul_emod _ _ _
          have hcz : (((m + 2).choose 2 : ℕ) : ℤ) % 3 = if (m + 2) % 3 = 2 then 1 else 0 := by
            split_ifs at hc ⊢ <;> omega
          rw [hcz] at hm2
          rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with c | c | c
          · rw [show (((m + 2 : ℕ) : ℤ)) % 3 = 2 by omega] at hm1
            split_ifs at i0 i1 i2 hm2 ⊢ <;> omega
          · rw [show (((m + 2 : ℕ) : ℤ)) % 3 = 0 by omega] at hm1
            split_ifs at i0 i1 i2 hm2 ⊢ <;> omega
          · rw [show (((m + 2 : ℕ) : ℤ)) % 3 = 1 by omega] at hm1
            split_ifs at i0 i1 i2 hm2 ⊢ <;> omega
    by_cases h3 : n % 3 = 2
    · exact h1 3 (Or.inr rfl) a h0 hrec n h3 hn2 hn
    · have := key n
      rw [hn] at this
      split_ifs at this <;> omega
  · exact h2 r r4 a h0 hrec n hn2 hn

end OMA.R_mo_270785_R2
