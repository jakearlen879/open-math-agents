import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-!
# Parity of the prime support in the repeated-257 case

When both exponents are even and 5 occurs, the unitary balance modulo 3
after cancellation of its single factor of 3 forces an odd support size.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

namespace Erdos1052SupportParity

private theorem pow_two_even {a : ℕ} (h : Even a) : (2 : ZMod 3)^a = 1 := by
  obtain ⟨k, hk⟩ := h
  rw [show a = 2*k by omega, pow_mul]
  have eh : (2 : ZMod 3)^2 = 1 := by decide
  rw [eh, one_pow]

theorem balance_card_odd {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (ha : Even a) (he : Even e) (h5 : 5 ∈ P) : Odd P.card := by
  classical
  have core (c : ℕ) (hc : c.Prime) (hd : c ∣ 257 ^ e) : c ∈ ({257} : Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨shift, _, unique, _, _, _, _, _⟩ := facts hP core E
  have h3 := shift 3 Nat.prime_three (by decide) (by decide) 5 h5 (by decide)
  let S := (P.erase 5).erase 3
  have h3' : 3 ∈ P.erase 5 := mem_erase.mpr ⟨by decide, h3⟩
  have hresidue : ∀ p ∈ S, p % 3 = 1 := by
    intro p hp
    obtain ⟨hp3, hp'⟩ := mem_erase.mp hp
    obtain ⟨hp5, hpP⟩ := mem_erase.mp hp'
    have h0 : p % 3 ≠ 0 := fun h =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hpP).1).mp
        (Nat.dvd_of_mod_eq_zero h)).symm
    have h2 : p % 3 ≠ 2 := fun h =>
      hp5 (unique 3 Nat.prime_three (by decide) (by decide) p hpP 5 h5
        (Nat.dvd_of_mod_eq_zero (by omega)) (by decide))
    omega
  have hcast : ∀ p ∈ S, (p : ZMod 3) = 1 := by
    intro p hp
    rw [← ZMod.natCast_mod p 3, hresidue p hp]
    rfl
  have el : ∏ p ∈ P, (p + 1) = 6 * (4 * ∏ p ∈ S, (p + 1)) := by
    rw [← mul_prod_erase P (fun p => p+1) h5, ← mul_prod_erase (P.erase 5) (fun p => p+1) h3']
  have er : ∏ p ∈ P, p = 5 * (3 * ∏ p ∈ S, p) := by
    rw [← mul_prod_erase P (fun p : ℕ => p) h5, ← mul_prod_erase (P.erase 5) (fun p : ℕ => p) h3']
  rw [el, er] at E
  have hc : 3 * ((2^a + 1) * (1 + 257^e) * (8 * ∏ p ∈ S, (p+1))) =
      3 * (2^(a+1) * 257^e * (5 * ∏ p ∈ S, p)) := by
    calc
      _ = (2^a + 1) * (1 + 257^e) * (6 * (4 * ∏ p ∈ S, (p+1))) := by ring
      _ = 2^(a+1) * 257^e * (5 * (3 * ∏ p ∈ S, p)) := E
      _ = _ := by ring
  have hc' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hc
  have hL : ((∏ p ∈ S, (p+1) : ℕ) : ZMod 3) = (2 : ZMod 3)^S.card := by
    rw [Nat.cast_prod, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_add, Nat.cast_one, hcast p hp]
    decide
  have hR : ((∏ p ∈ S, p : ℕ) : ZMod 3) = 1 := by
    rw [Nat.cast_prod]
    exact Finset.prod_eq_one hcast
  have hZ := congrArg (fun x : ℕ => (x : ZMod 3)) hc'
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hZ
  have hz : (257 : ZMod 3) = 2 := by decide
  rw [hL, hR, hz, pow_two_even ha, pow_two_even he] at hZ
  rw [pow_succ, pow_two_even ha] at hZ
  have hS : Odd S.card := by
    by_contra h
    have hh : Even S.card := Nat.not_odd_iff_even.mp h
    rw [pow_two_even hh] at hZ
    exact (by decide : ¬ ((1+1)*(1+1)*(8*1) : ZMod 3) = 1*2*1*(5*1)) hZ
  have hcard3 := card_erase_of_mem h3'
  have hcard5 := card_erase_of_mem h5
  have hcard : S.card + 2 = P.card := by
    dsimp [S]
    have hle := Finset.card_pos.mpr ⟨3,h3'⟩
    omega
  obtain ⟨k,hk⟩ := hS
  exact ⟨k+1, by omega⟩

set_option maxRecDepth 512 in
theorem primeFactors_card_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : Even (padicValNat 2 n)) (he : Even (n.factorization 257))
    (h5 : 5 ∣ n) : Odd n.primeFactors.card := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hsimple
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h5,hn.2.ne'⟩
  have h5P : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,h5pf⟩, by decide⟩
  have hOdd := balance_card_odd hP E ha he h5P
  have heq : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) =
      (n.primeFactors.erase 2).erase 257 := by
    ext p
    simp only [mem_filter, mem_erase, mem_singleton]
    exact ⟨fun ⟨⟨h2, hmem⟩, hz⟩ => ⟨hz, h2, hmem⟩,
      fun ⟨hz, h2, hmem⟩ => ⟨⟨h2, hmem⟩, hz⟩⟩
  rw [heq] at hOdd
  have hz0 : 257 ∈ n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,hzpf⟩
  have hzC := card_erase_of_mem hz0
  have h2C := card_erase_of_mem h2pf
  have hzle := Finset.card_pos.mpr ⟨257,hz0⟩
  obtain ⟨k,hk⟩ := hOdd
  exact ⟨k+1, by omega⟩

end Erdos1052SupportParity
