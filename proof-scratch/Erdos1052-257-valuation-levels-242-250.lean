import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-!
# Full valuation exclusions for the repeated exponent of 257

Each excluded residue supplies a certified odd prime via a power sum.
The prime shifts then supply a repeated simple prime, either from a
single square or from two different shifts.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

namespace Erdos1052HigherExponent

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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem balance_exclusions {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p) :
    e % (2*2^242) ≠ 2^242 ∧
      e % (2*2^250) ≠ 2^250 := by
  have core (c : ℕ) (hc : c.Prime) (hd : c ∣ 257 ^ e) : c ∈ ({257} : Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨shift, _, unique, _, _, square, source, _⟩ := facts hP core E
  have fromSeed {p s : ℕ} (hp : 1 < p) (hpOdd : p % 2 = 1) (hp257 : p ≠ 257)
      (hpSmall : p < (2^(s+1)+1)^2)
      (hmod : (1 % p + (powTwoMod p 257 s)^1 % p) % p = 0)
      (he : e % (2*2^s) = 2^s) : p ∈ P := by
    have h := seed (d := 1) hmod
    have hPrime : p.Prime := prime_of_seed h hp hpOdd hpSmall
    have h1 : p ∣ 1 + 257^(2^s) := by simpa only [mul_one] using h
    exact source p hPrime (by omega) (fun h => hp257 (mem_singleton.mp h))
      (h1.trans (one_add_pow_dvd_of_odd_mul he))
  have hop {p q : ℕ} (hp : p ∈ P)
      (hq : q.Prime ∧ q ≠ 2 ∧ q ≠ 257 ∧ q ∣ p + 1) : q ∈ P :=
    shift q hq.1 hq.2.1 (fun h => hq.2.2.1 (mem_singleton.mp h)) p hp hq.2.2.2
  refine ⟨?_, ?_⟩
  · intro he
    have h1594742025892451468807247657790552309037760345448758666648896784437108268859393 := fromSeed (p := 1594742025892451468807247657790552309037760345448758666648896784437108268859393) (s := 242)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    have h11 := hop (q := 11) h1594742025892451468807247657790552309037760345448758666648896784437108268859393 (by norm_num)
    have h419 := hop (q := 419) h1594742025892451468807247657790552309037760345448758666648896784437108268859393 (by norm_num)
    exact (by decide : (11 : ℕ) ≠ 419)
      (unique 3 (by norm_num) (by decide) (by decide)
        11 h11 419 h419 (by decide) (by decide))
  · intro he
    have h141121608757979113172477137979338387696172793811249437423088930509644126748673 := fromSeed (p := 141121608757979113172477137979338387696172793811249437423088930509644126748673) (s := 250)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    have h11321 := hop (q := 11321) h141121608757979113172477137979338387696172793811249437423088930509644126748673 (by norm_num)
    exact square 3 (by norm_num) (by decide) (by decide)
      11321 h11321 (by decide)

theorem exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) :
    let e := n.factorization 257
    e % (2*2^242) ≠ 2^242 ∧
      e % (2*2^250) ≠ 2^250 := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hsimple
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by decide) hs
  exact balance_exclusions hP E

end Erdos1052HigherExponent
