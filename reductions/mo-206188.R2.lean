import OMAStatements.S_mo_206188
import Mathlib

-- Reduction mo-206188.R2 of Generalization of the fundamental theorem of cyclic groups 2
-- Credit: @cadenlu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! The problem reduces to the case where `H` is self-normalizing in `G`.

If `N = N_G(H)` is strictly larger than `H`, induct on the index: `N` satisfies the same
uniqueness hypothesis, so `G = ⟨N, g₀⟩` for some `g₀`. Every subgroup containing `H` is normalized
by `N` (its conjugates by `N` contain `H` and have the same order). So a maximal subgroup `M ⊇ H`
either contains `N`, and then `g₀ n ∉ M` for every `n ∈ N`, or is normal in `G` of prime index.
The normal ones have pairwise distinct prime indices, so `n ∈ N` can be chosen, one maximal
subgroup at a time (using elements of prime power order), with `g₀ n` outside all of them.
Then `g₀ n` lies in no maximal subgroup containing `H`, hence `⟨H, g₀ n⟩ = G`.

The two remaining cases (self-normalizing `H`, split by whether the conjugates of `H` generate
`G`) are the hypotheses `H1` and `H2`.

This goes further than splitting into normal and non-normal `H`: the argument above proves the
claim for every `H` that is not self-normalizing, in particular for every normal `H ≠ G`. -/
namespace OMA.R_mo_206188_R2

def H1 : Prop := ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    Subgroup.normalizer (H : Set G) = H → Subgroup.normalClosure (H : Set G) = ⊤ →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

def H2 : Prop := ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    Subgroup.normalizer (H : Set G) = H → Subgroup.normalClosure (H : Set G) ≠ ⊤ →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

lemma mem_of_pow_mem_of_coprime {G : Type} [Group G] {M : Subgroup G} {x : G} {a b : ℕ}
    (hab : Nat.Coprime a b) (ha : x ^ a ∈ M) (hb : x ^ b ∈ M) : x ∈ M := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one] at h
  have hx : x = (x ^ a) ^ (Nat.gcdA a b) * (x ^ b) ^ (Nat.gcdB a b) := by
    rw [← zpow_natCast x a, ← zpow_natCast x b, ← zpow_mul, ← zpow_mul, ← zpow_add, ← h]
    simp
  rw [hx]
  exact M.mul_mem (M.zpow_mem ha _) (M.zpow_mem hb _)

lemma normalizer_le_normalizer {G : Type} [Group G] [Finite G] {H K : Subgroup G}
    (hU : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) (hK : H ≤ K) :
    Subgroup.normalizer (H : Set G) ≤ Subgroup.normalizer (K : Set G) := by
  intro n hn
  have hmap : K.map (MulAut.conj n).toMonoidHom = K := by
    apply hU
    · intro h hh
      refine ⟨n⁻¹ * h * n, hK ?_, ?_⟩
      · exact (Subgroup.mem_normalizer_iff.mp hn (n⁻¹ * h * n)).mpr (by simpa [mul_assoc] using hh)
      · simp [MulAut.conj_apply, mul_assoc]
    · exact hK
    · exact (Nat.card_congr (K.equivMapOfInjective _ (MulAut.conj n).injective).toEquiv).symm
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    rw [← hmap]
    exact ⟨h, hh, by simp [MulAut.conj_apply]⟩
  · intro hh
    have hh' : n * h * n⁻¹ ∈ K.map (MulAut.conj n).toMonoidHom := by rw [hmap]; exact hh
    obtain ⟨k, hk, hke⟩ := hh'
    have hkh : k = h := by simpa [MulAut.conj_apply] using hke
    exact hkh ▸ hk

lemma index_prime_of_normal_coatom {G : Type} [Group G] [Finite G] {M : Subgroup G}
    (hn : M.Normal) (hM : IsCoatom M) : M.index.Prime := by
  have hne : M.index ≠ 1 := by
    rw [Ne, Subgroup.index_eq_one]
    exact hM.1
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  have := hn
  have : Fact q.Prime := ⟨hq⟩
  have hcard : Nat.card (G ⧸ M) = M.index := rfl
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q (hcard ▸ hqd)
  have hMK : M ≤ (Subgroup.zpowers x).comap (QuotientGroup.mk' M) := by
    intro m hm
    have h1 : QuotientGroup.mk' M m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
    show QuotientGroup.mk' M m ∈ Subgroup.zpowers x
    rw [h1]
    exact one_mem _
  have hKtop : (Subgroup.zpowers x).comap (QuotientGroup.mk' M) = ⊤ := by
    rcases hM.le_iff.mp hMK with h | h
    · exact h
    · exfalso
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M x
      have hg : g ∈ (Subgroup.zpowers (QuotientGroup.mk' M g)).comap (QuotientGroup.mk' M) :=
        Subgroup.mem_zpowers _
      rw [h] at hg
      have h1 : QuotientGroup.mk' M g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
      rw [h1, orderOf_one] at hx
      exact hq.one_lt.ne hx
  have hz : Subgroup.zpowers x = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M y
    have hg : g ∈ (Subgroup.zpowers x).comap (QuotientGroup.mk' M) := hKtop ▸ Subgroup.mem_top g
    exact hg
  have hq' : Nat.card (G ⧸ M) = q := by
    rw [← hx, ← Nat.card_zpowers, hz, Subgroup.card_top]
  rw [← hcard, hq']
  exact hq

lemma exists_adjust {G : Type} [Group G] [Finite G] {N M' : Subgroup G} (S : Finset (Subgroup G))
    (hM'n : M'.Normal) (hM'p : M'.index.Prime) (hN : ¬ N ≤ M')
    (hS : ∀ M ∈ S, M.Normal ∧ M.index.Prime ∧ M.index ≠ M'.index) :
    ∃ n ∈ N, n ∉ M' ∧ ∀ M ∈ S, n ∈ M := by
  obtain ⟨n1, hn1N, hn1M⟩ := SetLike.not_le_iff_exists.mp hN
  have ho : orderOf n1 ≠ 0 := (orderOf_pos n1).ne'
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (orderOf n1) M'.index
  refine ⟨n1 ^ (orderOf n1 / M'.index ^ (orderOf n1).factorization M'.index),
    N.pow_mem hn1N _, ?_, ?_⟩
  · intro hmem
    have := hM'n
    have hcop : Nat.Coprime (orderOf n1 / M'.index ^ (orderOf n1).factorization M'.index)
        M'.index :=
      ((Nat.Prime.coprime_iff_not_dvd hM'p).mpr (Nat.not_dvd_ordCompl hM'p ho)).symm
    exact hn1M (mem_of_pow_mem_of_coprime hcop hmem (Subgroup.pow_index_mem M' n1))
  · intro M hM
    obtain ⟨hMn, hMp, hne⟩ := hS M hM
    have := hMn
    have hcop : Nat.Coprime (M'.index ^ (orderOf n1).factorization M'.index) M.index :=
      Nat.Coprime.pow_left _ ((Nat.coprime_primes hM'p hMp).mpr (Ne.symm hne))
    refine mem_of_pow_mem_of_coprime hcop ?_ (Subgroup.pow_index_mem M _)
    rw [← pow_mul, mul_comm, hmul, pow_orderOf_eq_one]
    exact M.one_mem

lemma exists_avoid {G : Type} [Group G] [Finite G] {N : Subgroup G} (g0 : G)
    (S : Finset (Subgroup G))
    (hS : ∀ M ∈ S, M.Normal ∧ M.index.Prime ∧ ¬ N ≤ M)
    (hinj : ∀ M ∈ S, ∀ M' ∈ S, M.index = M'.index → M = M') :
    ∃ n ∈ N, ∀ M ∈ S, g0 * n ∉ M := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, N.one_mem, by simp⟩
  | insert M' S hM' ih =>
    obtain ⟨n, hnN, hn⟩ := ih (fun M hM => hS M (Finset.mem_insert_of_mem hM))
      (fun M hM M2 hM2 => hinj M (Finset.mem_insert_of_mem hM) M2 (Finset.mem_insert_of_mem hM2))
    by_cases hg : g0 * n ∈ M'
    · obtain ⟨hM'n, hM'p, hNM'⟩ := hS M' (Finset.mem_insert_self _ _)
      obtain ⟨n', hn'N, hn'M', hn'S⟩ := exists_adjust S hM'n hM'p hNM' (fun M hM =>
        ⟨(hS M (Finset.mem_insert_of_mem hM)).1, (hS M (Finset.mem_insert_of_mem hM)).2.1,
          fun h => hM' ((hinj M (Finset.mem_insert_of_mem hM) M' (Finset.mem_insert_self _ _) h) ▸ hM)⟩)
      refine ⟨n * n', N.mul_mem hnN hn'N, ?_⟩
      intro M hM
      rw [← mul_assoc]
      rcases Finset.mem_insert.mp hM with rfl | hM
      · intro h
        exact hn'M' ((Subgroup.mul_mem_cancel_left _ hg).mp h)
      · intro h
        exact hn M hM ((Subgroup.mul_mem_cancel_right _ (hn'S M hM)).mp h)
    · refine ⟨n, hnN, ?_⟩
      intro M hM
      rcases Finset.mem_insert.mp hM with rfl | hM
      · exact hg
      · exact hn M hM

theorem main : H1 → H2 → type_of% @OMA.S_mo_206188.main := by
  intro h1 h2 G _ _ H
  suffices key : ∀ n : ℕ, ∀ H : Subgroup G, H.index = n →
      (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
      ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ from key _ H rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H hn hU
    by_cases hN : Subgroup.normalizer (H : Set G) = H
    · by_cases hT : Subgroup.normalClosure (H : Set G) = ⊤
      · exact h1 G H hN hT hU
      · exact h2 G H hN hT hU
    · have hlt : H < Subgroup.normalizer (H : Set G) := lt_of_le_of_ne Subgroup.le_normalizer (Ne.symm hN)
      have hidx : (Subgroup.normalizer (H : Set G)).index < n := hn ▸ Subgroup.index_strictAnti hlt
      have hUN : ∀ K L : Subgroup G, Subgroup.normalizer (H : Set G) ≤ K → Subgroup.normalizer (H : Set G) ≤ L →
          Nat.card K = Nat.card L → K = L :=
        fun K L hK hL h => hU K L (Subgroup.le_normalizer.trans hK) (Subgroup.le_normalizer.trans hL) h
      obtain ⟨g0, hg0⟩ := ih _ hidx (Subgroup.normalizer (H : Set G)) rfl hUN
      have hfin : {M : Subgroup G | IsCoatom M ∧ H ≤ M ∧ ¬ Subgroup.normalizer (H : Set G) ≤ M}.Finite := Set.toFinite _
      have hSprop : ∀ M ∈ hfin.toFinset, M.Normal ∧ M.index.Prime ∧ ¬ Subgroup.normalizer (H : Set G) ≤ M := by
        intro M hM
        obtain ⟨hco, hHM, hNM⟩ := hfin.mem_toFinset.mp hM
        have hnorm : M.Normal := by
          rw [← Subgroup.normalizer_eq_top_iff]
          rcases hco.le_iff.mp (Subgroup.le_normalizer (H := M)) with h | h
          · exact h
          · exact absurd (h ▸ normalizer_le_normalizer hU hHM) hNM
        exact ⟨hnorm, index_prime_of_normal_coatom hnorm hco, hNM⟩
      have hinj : ∀ M ∈ hfin.toFinset, ∀ M' ∈ hfin.toFinset, M.index = M'.index → M = M' := by
        intro M hM M' hM' h
        apply hU M M' (hfin.mem_toFinset.mp hM).2.1 (hfin.mem_toFinset.mp hM').2.1
        have e1 := M.card_mul_index
        have e2 := M'.card_mul_index
        rw [h] at e1
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
          (e1.trans e2.symm)
      obtain ⟨n', hn'N, hn'⟩ := exists_avoid g0 hfin.toFinset hSprop hinj
      refine ⟨g0 * n', ?_⟩
      by_contra hne
      obtain ⟨M, hMco, hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hne
      have hHM : H ≤ M := le_sup_left.trans hle
      have hgM : g0 * n' ∈ M := hle (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
      by_cases hNM : Subgroup.normalizer (H : Set G) ≤ M
      · have hg0M : g0 ∈ M := (Subgroup.mul_mem_cancel_right _ (hNM hn'N)).mp hgM
        have htop : (⊤ : Subgroup G) ≤ M := hg0 ▸ sup_le hNM ((Subgroup.zpowers_le).mpr hg0M)
        exact hMco.1 (top_le_iff.mp htop)
      · exact hn' M (hfin.mem_toFinset.mpr ⟨hMco, hHM, hNM⟩) hgM

end OMA.R_mo_206188_R2
