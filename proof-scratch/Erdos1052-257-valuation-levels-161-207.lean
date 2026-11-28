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
    e % (2*2^161) ≠ 2^161 ∧
      e % (2*2^171) ≠ 2^171 ∧
      e % (2*2^194) ≠ 2^194 ∧
      e % (2*2^207) ≠ 2^207 := by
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    have h52614058943912505055332653977786188707613571547137 := fromSeed (p := 52614058943912505055332653977786188707613571547137) (s := 161)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    have h809 := hop (q := 809) h52614058943912505055332653977786188707613571547137 (by norm_num)
    exact square 3 (by norm_num) (by decide) (by decide)
      809 h809 (by decide)
  · intro he
    have h5064634364890676352226806583836480392468998328030179885057 := fromSeed (p := 5064634364890676352226806583836480392468998328030179885057) (s := 171)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    have h443 := hop (q := 443) h5064634364890676352226806583836480392468998328030179885057 (by norm_num)
    have h37 := hop (q := 37) h443 (by norm_num)
    have h19 := hop (q := 19) h37 (by norm_num)
    have h5 := hop (q := 5) h19 (by norm_num)
    exact (by decide : (443 : ℕ) ≠ 5)
      (unique 3 (by norm_num) (by decide) (by decide)
        443 h443 5 h5 (by decide) (by decide))
  · intro he
    have h17324800789667238908186778808053159308442501026720735255592961 := fromSeed (p := 17324800789667238908186778808053159308442501026720735255592961) (s := 194)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    have h19 := hop (q := 19) h17324800789667238908186778808053159308442501026720735255592961 (by norm_num)
    have h5654689 := hop (q := 5654689) h17324800789667238908186778808053159308442501026720735255592961 (by norm_num)
    exact (by decide : (19 : ℕ) ≠ 5654689)
      (unique 5 (by norm_num) (by decide) (by decide)
        19 h19 5654689 h5654689 (by decide) (by decide))
  · intro he
    have h14170262495371565832017517115592623873658829906903572993226546610177 := fromSeed (p := 14170262495371565832017517115592623873658829906903572993226546610177) (s := 207)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    have h17475247 := hop (q := 17475247) h14170262495371565832017517115592623873658829906903572993226546610177 (by norm_num)
    exact (by decide : (14170262495371565832017517115592623873658829906903572993226546610177 : ℕ) ≠ 17475247)
      (unique 7 (by norm_num) (by decide) (by decide)
        14170262495371565832017517115592623873658829906903572993226546610177 h14170262495371565832017517115592623873658829906903572993226546610177 17475247 h17475247 (by decide) (by decide))

theorem exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) :
    let e := n.factorization 257
    e % (2*2^161) ≠ 2^161 ∧
      e % (2*2^171) ≠ 2^171 ∧
      e % (2*2^194) ≠ 2^194 ∧
      e % (2*2^207) ≠ 2^207 := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hsimple
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by decide) hs
  exact balance_exclusions hP E

end Erdos1052HigherExponent
