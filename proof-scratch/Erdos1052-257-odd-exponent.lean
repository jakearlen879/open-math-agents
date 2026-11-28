import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-!
# Odd divisors of the repeated exponent of 257

Each excluded residue supplies a certified odd prime via a power sum.
The prime shifts then supply a repeated simple prime, either from a
single square or from two different shifts.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

namespace Erdos1052OddExponent

private def powTwoMod (p z : ℕ) : ℕ → ℕ
  | 0 => z % p
  | k + 1 => (powTwoMod p z k * powTwoMod p z k) % p

private theorem powTwoMod_eq (p z k : ℕ) : powTwoMod p z k = z ^ (2 ^ k) % p := by
  induction k with
  | zero => simp [powTwoMod]
  | succ k ih =>
    rw [powTwoMod, ih, pow_succ, pow_mul, sq]
    exact (Nat.mul_mod _ _ _).symm

private theorem seed {p s d : ℕ}
    (h : (1 % p + (powTwoMod p 257 s)^d % p) % p = 0) : p ∣ 1 + 257 ^ (2^s*d) := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [pow_mul, Nat.add_mod, Nat.pow_mod, ← powTwoMod_eq]
  exact h

-- The prime factors of the power sum all exceed 2^(s+1).
private theorem prime_of_seed {p s d : ℕ} (h : p ∣ 1 + 257 ^ (2^s*d))
    (hp : 1 < p) (hOdd : p % 2 = 1) (hSmall : p < (2^(s+1)+1)^2) : p.Prime := by
  by_contra hn
  have hmin := Nat.minFac_prime (show p ≠ 1 by omega)
  have hdiv := Nat.minFac_dvd p
  have hne : p.minFac ≠ 2 := by
    intro he
    rw [he] at hdiv
    have := Nat.dvd_iff_mod_eq_zero.mp hdiv
    omega
  have hpow : p.minFac ∣ (257 ^ d) ^ (2 ^ s) + 1 := by
    rw [← pow_mul, mul_comm d, add_comm]
    exact hdiv.trans h
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hmin hne hpow
  have hpos : 1 ≤ k := by
    by_contra! hz
    have := hmin.two_le
    obtain rfl : k = 0 := by omega
    simp at hk
    omega
  have hb : 2^(s+1)+1 ≤ p.minFac := by
    rw [hk]
    have this := Nat.mul_le_mul_right (2^(s+1)) hpos
    omega
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hb 2).trans (Nat.minFac_sq_le_self (by omega) hn))) hSmall

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem balance_exclusions {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p) :
    e % (2 * (2^10*3)) ≠ 2^10*3 ∧
    e % (2 * (2^10*13)) ≠ 2^10*13 ∧
    e % (2 * (2^10*17)) ≠ 2^10*17 ∧
    e % (2 * (2^10*19)) ≠ 2^10*19 ∧
    e % (2 * (2^10*23)) ≠ 2^10*23 ∧
    e % (2 * (2^19*13)) ≠ 2^19*13 ∧
    e % (2 * (2^19*47)) ≠ 2^19*47 ∧
    e % (2 * (2^22*5)) ≠ 2^22*5 ∧
    e % (2 * (2^22*11)) ≠ 2^22*11 ∧
    e % (2 * (2^23*3)) ≠ 2^23*3 ∧
    e % (2 * (2^25*7)) ≠ 2^25*7 ∧
    e % (2 * (2^26*13)) ≠ 2^26*13 ∧
    e % (2 * (2^27*23)) ≠ 2^27*23 ∧
    e % (2 * (2^30*7)) ≠ 2^30*7 := by
  have core (c : ℕ) (hc : c.Prime) (hd : c ∣ 257 ^ e) : c ∈ ({257} : Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨shift, _, unique, _, _, square, source, _⟩ := facts hP core E
  have fromSeed {p s d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp257 : p ≠ 257)
      (hmod : (1 % p + (powTwoMod p 257 s)^d % p) % p = 0)
      (he : e % (2 * (2^s*d)) = 2^s*d) : p ∈ P :=
    source p hp hp2 (fun h => hp257 (mem_singleton.mp h))
      ((seed hmod).trans (one_add_pow_dvd_of_odd_mul he))
  have fromSmallSeed {p s d : ℕ} (hp : 1 < p) (hpOdd : p % 2 = 1) (hp257 : p ≠ 257)
      (hpSmall : p < (2^(s+1)+1)^2)
      (hmod : (1 % p + (powTwoMod p 257 s)^d % p) % p = 0)
      (he : e % (2 * (2^s*d)) = 2^s*d) : p ∈ P :=
    fromSeed (prime_of_seed (seed hmod) hp hpOdd hpSmall) (by omega) hp257 hmod he
  have hop {p q : ℕ} (hp : p ∈ P)
      (hq : q.Prime ∧ q ≠ 2 ∧ q ≠ 257 ∧ q ∣ p + 1) : q ∈ P :=
    shift q hq.1 hq.2.1 (fun h => hq.2.2.1 (mem_singleton.mp h)) p hp hq.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have hp := fromSeed (p := 1130497) (s := 10) (d := 3) (by norm_num) (by decide) (by decide) (by decide +kernel) he
    have h37 := hop (q := 37) hp (by norm_num)
    have h19 := hop (q := 19) h37 (by norm_num)
    have h15277 := hop (q := 15277) hp (by norm_num)
    have h7639 := hop (q := 7639) h15277 (by norm_num)
    exact (by decide : (19 : ℕ) ≠ 7639)
      (unique 5 (by norm_num) (by decide) (by decide) 19 h19 7639 h7639 (by decide) (by decide))
  · intro he
    have hp := fromSeed (p := 79873) (s := 10) (d := 13) (by norm_num) (by decide) (by decide) (by decide +kernel) he
    have h39937 := hop (q := 39937) hp (by norm_num)
    have h19 := hop (q := 19) h39937 (by norm_num)
    have h5 := hop (q := 5) h19 (by norm_num)
    have h1051 := hop (q := 1051) h39937 (by norm_num)
    have h263 := hop (q := 263) h1051 (by norm_num)
    exact (by decide : (5 : ℕ) ≠ 263)
      (unique 3 (by norm_num) (by decide) (by decide) 5 h5 263 h263 (by decide) (by decide))
  · intro he
    have hp := fromSeed (p := 5431297) (s := 10) (d := 17) (by norm_num) (by decide) (by decide) (by decide +kernel) he
    have hq := hop (q := 2715649) hp (by norm_num)
    exact square 5 (by norm_num) (by decide) (by decide) 2715649 hq (by decide)
  · intro he
    have hp := fromSeed (p := 2101249) (s := 10) (d := 19) (by norm_num) (by decide) (by decide) (by decide +kernel) he
    exact square 5 (by norm_num) (by decide) (by decide) 2101249 hp (by decide)
  · intro he
    have hp := fromSeed (p := 188417) (s := 10) (d := 23) (by norm_num) (by decide) (by decide) (by decide +kernel) he
    have hq := hop (q := 1013) hp (by norm_num)
    exact (by decide : (188417 : ℕ) ≠ 1013)
      (unique 3 (by norm_num) (by decide) (by decide) 188417 hp 1013 hq (by decide) (by decide))
  · intro he
    have hp := fromSmallSeed (p := 13631489) (s := 19) (d := 13)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    exact square 3 (by norm_num) (by decide) (by decide) 13631489 hp (by decide)
  · intro he
    have hp := fromSmallSeed (p := 147849217) (s := 19) (d := 47)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    have hq := hop (q := 233) hp (by norm_num)
    exact square 3 (by norm_num) (by decide) (by decide) 233 hq (by decide)
  · intro he
    have hp := fromSmallSeed (p := 167772161) (s := 22) (d := 5)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    have hq := hop (q := 27962027) hp (by norm_num)
    exact square 3 (by norm_num) (by decide) (by decide) 27962027 hq (by decide)
  · intro he
    have hp := fromSmallSeed (p := 645922817) (s := 22) (d := 11)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    exact square 3 (by norm_num) (by decide) (by decide) 645922817 hp (by decide)
  · intro he
    have hp := fromSmallSeed (p := 2868903937) (s := 23) (d := 3)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    have hq := hop (q := 29) hp (by norm_num)
    have hr := hop (q := 273281) hp (by norm_num)
    exact (by decide : (29 : ℕ) ≠ 273281)
      (unique 3 (by norm_num) (by decide) (by decide) 29 hq 273281 hr (by decide) (by decide))
  · intro he
    have hp := fromSmallSeed (p := 469762049) (s := 25) (d := 7)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    exact square 5 (by norm_num) (by decide) (by decide) 469762049 hp (by decide)
  · intro he
    have hp := fromSmallSeed (p := 3489660929) (s := 26) (d := 13)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    exact square 7 (by norm_num) (by decide) (by decide) 3489660929 hp (by decide)
  · intro he
    have hp := fromSmallSeed (p := 12348030977) (s := 27) (d := 23)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    exact square 3 (by norm_num) (by decide) (by decide) 12348030977 hp (by decide)
  · intro he
    have hp := fromSmallSeed (p := 75161927681) (s := 30) (d := 7)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    exact square 3 (by norm_num) (by decide) (by decide) 75161927681 hp (by decide)

theorem exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) :
    let e := n.factorization 257
    e % (2 * (2^10*3)) ≠ 2^10*3 ∧
    e % (2 * (2^10*13)) ≠ 2^10*13 ∧
    e % (2 * (2^10*17)) ≠ 2^10*17 ∧
    e % (2 * (2^10*19)) ≠ 2^10*19 ∧
    e % (2 * (2^10*23)) ≠ 2^10*23 ∧
    e % (2 * (2^19*13)) ≠ 2^19*13 ∧
    e % (2 * (2^19*47)) ≠ 2^19*47 ∧
    e % (2 * (2^22*5)) ≠ 2^22*5 ∧
    e % (2 * (2^22*11)) ≠ 2^22*11 ∧
    e % (2 * (2^23*3)) ≠ 2^23*3 ∧
    e % (2 * (2^25*7)) ≠ 2^25*7 ∧
    e % (2 * (2^26*13)) ≠ 2^26*13 ∧
    e % (2 * (2^27*23)) ≠ 2^27*23 ∧
    e % (2 * (2^30*7)) ≠ 2^30*7 := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hsimple
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by decide) hs
  exact balance_exclusions hP E

end Erdos1052OddExponent
