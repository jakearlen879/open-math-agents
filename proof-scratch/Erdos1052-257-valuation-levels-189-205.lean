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

private theorem prime_4415529959 : Nat.Prime 4415529959 := by
  refine lucas_primality 4415529959 (7 : ZMod 4415529959) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 4415529959 - 1 = [2 ^ 1, 7 ^ 1, 53 ^ 1, 2179 ^ 1, 2731 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_35324239673 : Nat.Prime 35324239673 := by
  refine lucas_primality 35324239673 (3 : ZMod 35324239673) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 35324239673 - 1 = [2 ^ 3, 4415529959 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_4415529959).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_7059426279158449603661 : Nat.Prime 7059426279158449603661 := by
  refine lucas_primality 7059426279158449603661 (2 : ZMod 7059426279158449603661) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 7059426279158449603661 - 1 = [2 ^ 2, 5 ^ 1, 11 ^ 1, 3067 ^ 1, 296183 ^ 1, 35324239673 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_35324239673).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_14727943 : Nat.Prime 14727943 := by
  refine lucas_primality 14727943 (3 : ZMod 14727943) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 14727943 - 1 = [2 ^ 1, 3 ^ 2, 818219 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_58911773 : Nat.Prime 58911773 := by
  refine lucas_primality 58911773 (2 : ZMod 58911773) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 58911773 - 1 = [2 ^ 2, 14727943 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_14727943).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_901671674047489365070456037 : Nat.Prime 901671674047489365070456037 := by
  refine lucas_primality 901671674047489365070456037 (2 : ZMod 901671674047489365070456037) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 901671674047489365070456037 - 1 = [2 ^ 2, 109 ^ 1, 151 ^ 1, 313 ^ 1, 509 ^ 1, 1931 ^ 1, 755681 ^ 1, 58911773 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_58911773).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_234482177 : Nat.Prime 234482177 := by
  refine lucas_primality 234482177 (3 : ZMod 234482177) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 234482177 - 1 = [2 ^ 9, 53 ^ 1, 8641 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_288001972440407534135890051 : Nat.Prime 288001972440407534135890051 := by
  refine lucas_primality 288001972440407534135890051 (2 : ZMod 288001972440407534135890051) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 288001972440407534135890051 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 2, 13 ^ 1, 439 ^ 1, 56681 ^ 1, 8437771 ^ 1, 234482177 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_234482177).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_4608031559046520546174240817 : Nat.Prime 4608031559046520546174240817 := by
  refine lucas_primality 4608031559046520546174240817 (3 : ZMod 4608031559046520546174240817) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 4608031559046520546174240817 - 1 = [2 ^ 4, 288001972440407534135890051 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_288001972440407534135890051).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_1142791826643537095451211722617 : Nat.Prime 1142791826643537095451211722617 := by
  refine lucas_primality 1142791826643537095451211722617 (3 : ZMod 1142791826643537095451211722617) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 1142791826643537095451211722617 - 1 = [2 ^ 3, 31 ^ 1, 4608031559046520546174240817 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_4608031559046520546174240817).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem balance_exclusions {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p) :
    e % (2*2^189) ≠ 2^189 ∧
      e % (2*2^205) ≠ 2^205 := by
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
    have h3083626227508706925234331554150766126910282112092956954460161 := fromSeed (p := 3083626227508706925234331554150766126910282112092956954460161) (s := 189)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    have h7059426279158449603661 := hop (q := 7059426279158449603661) h3083626227508706925234331554150766126910282112092956954460161 ⟨prime_7059426279158449603661, by decide, by decide, by decide⟩
    have h901671674047489365070456037 := hop (q := 901671674047489365070456037) h3083626227508706925234331554150766126910282112092956954460161 ⟨prime_901671674047489365070456037, by decide, by decide, by decide⟩
    exact (by decide : (7059426279158449603661 : ℕ) ≠ 901671674047489365070456037)
      (unique 3 (by norm_num) (by decide) (by decide)
        7059426279158449603661 h7059426279158449603661 901671674047489365070456037 h901671674047489365070456037 (by decide) (by decide))
  · intro he
    have h8124678751773454833140160338876918118352258336565800575283757057 := fromSeed (p := 8124678751773454833140160338876918118352258336565800575283757057) (s := 205)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide +kernel) he
    have h1142791826643537095451211722617 := hop (q := 1142791826643537095451211722617) h8124678751773454833140160338876918118352258336565800575283757057 ⟨prime_1142791826643537095451211722617, by decide, by decide, by decide⟩
    exact (by decide : (8124678751773454833140160338876918118352258336565800575283757057 : ℕ) ≠ 1142791826643537095451211722617)
      (unique 3 (by norm_num) (by decide) (by decide)
        8124678751773454833140160338876918118352258336565800575283757057 h8124678751773454833140160338876918118352258336565800575283757057 1142791826643537095451211722617 h1142791826643537095451211722617 (by decide) (by decide))

theorem exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) :
    let e := n.factorization 257
    e % (2*2^189) ≠ 2^189 ∧
      e % (2*2^205) ≠ 2^205 := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hsimple
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by decide) hs
  exact balance_exclusions hP E

end Erdos1052HigherExponent
