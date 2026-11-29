import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-!
Additional prime divisors excluded from a/8 when a is the exponent of 2,
a = 8 mod 16, and 257 is the sole repeated odd prime.
FactorDB was used to find candidate seed factors; all divisibility and
primality certificates needed by the proof are verified below.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

namespace Erdos1052BinaryExponent

private theorem prime_3067572419617 : Nat.Prime 3067572419617 := by
  refine lucas_primality 3067572419617 (5 : ZMod 3067572419617) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 3067572419617 - 1 = [2 ^ 5, 3 ^ 1, 17 ^ 1, 421 ^ 1, 733 ^ 1, 6091 ^ 1].prod := by norm_num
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_19029721 : Nat.Prime 19029721 := by
  refine lucas_primality 19029721 (22 : ZMod 19029721) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 19029721 - 1 = [2 ^ 3, 3 ^ 1, 5 ^ 1, 158581 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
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

private theorem prime_74215911901 : Nat.Prime 74215911901 := by
  refine lucas_primality 74215911901 (6 : ZMod 74215911901) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 74215911901 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 2, 13 ^ 1, 19029721 ^ 1].prod := by norm_num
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_19029721).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_10093364018537 : Nat.Prime 10093364018537 := by
  refine lucas_primality 10093364018537 (3 : ZMod 10093364018537) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 10093364018537 - 1 = [2 ^ 3, 17 ^ 1, 74215911901 ^ 1].prod := by norm_num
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_74215911901).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_148364611617059392599025409 : Nat.Prime 148364611617059392599025409 := by
  refine lucas_primality 148364611617059392599025409 (3 : ZMod 148364611617059392599025409) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 148364611617059392599025409 - 1 = [2 ^ 8, 7 ^ 1, 431 ^ 1, 673 ^ 1, 28279 ^ 1, 10093364018537 ^ 1].prod := by norm_num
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_10093364018537).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_22960583617 : Nat.Prime 22960583617 := by
  refine lucas_primality 22960583617 (5 : ZMod 22960583617) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 22960583617 - 1 = [2 ^ 6, 3 ^ 1, 433 ^ 1, 276181 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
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

private theorem prime_44325451 : Nat.Prime 44325451 := by
  refine lucas_primality 44325451 (11 : ZMod 44325451) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 44325451 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 2, 13 ^ 1, 7577 ^ 1].prod := by norm_num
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

private theorem prime_53085579809 : Nat.Prime 53085579809 := by
  refine lucas_primality 53085579809 (3 : ZMod 53085579809) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 53085579809 - 1 = [2 ^ 5, 137 ^ 1, 439 ^ 1, 27583 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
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

private theorem prime_26023639 : Nat.Prime 26023639 := by
  refine lucas_primality 26023639 (3 : ZMod 26023639) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 26023639 - 1 = [2 ^ 1, 3 ^ 1, 4337273 ^ 1].prod := by norm_num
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

private theorem prime_15419110202057 : Nat.Prime 15419110202057 := by
  refine lucas_primality 15419110202057 (3 : ZMod 15419110202057) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 15419110202057 - 1 = [2 ^ 3, 11 ^ 1, 6733 ^ 1, 26023639 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_26023639).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_2047164423306703777 : Nat.Prime 2047164423306703777 := by
  refine lucas_primality 2047164423306703777 (5 : ZMod 2047164423306703777) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 2047164423306703777 - 1 = [2 ^ 5, 3 ^ 2, 461 ^ 1, 15419110202057 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_15419110202057).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_507030907 : Nat.Prime 507030907 := by
  refine lucas_primality 507030907 (2 : ZMod 507030907) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 507030907 - 1 = [2 ^ 1, 3 ^ 1, 23 ^ 1, 37 ^ 1, 199 ^ 1, 499 ^ 1].prod := by norm_num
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_33484321098281 : Nat.Prime 33484321098281 := by
  refine lucas_primality 33484321098281 (3 : ZMod 33484321098281) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 33484321098281 - 1 = [2 ^ 3, 5 ^ 1, 13 ^ 1, 127 ^ 1, 507030907 ^ 1].prod := by norm_num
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_507030907).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_16262509 : Nat.Prime 16262509 := by
  refine lucas_primality 16262509 (6 : ZMod 16262509) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 16262509 - 1 = [2 ^ 2, 3 ^ 1, 67 ^ 1, 113 ^ 1, 179 ^ 1].prod := by norm_num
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

private theorem prime_1791868291657 : Nat.Prime 1791868291657 := by
  refine lucas_primality 1791868291657 (7 : ZMod 1791868291657) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 1791868291657 - 1 = [2 ^ 3, 3 ^ 1, 4591 ^ 1, 16262509 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_16262509).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_15350438805385608347041 : Nat.Prime 15350438805385608347041 := by
  refine lucas_primality 15350438805385608347041 (7 : ZMod 15350438805385608347041) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 15350438805385608347041 - 1 = [2 ^ 5, 3 ^ 2, 5 ^ 1, 467 ^ 1, 12739 ^ 1, 1791868291657 ^ 1].prod := by norm_num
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_1791868291657).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_4951542529 : Nat.Prime 4951542529 := by
  refine lucas_primality 4951542529 (13 : ZMod 4951542529) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 4951542529 - 1 = [2 ^ 8, 3 ^ 3, 491 ^ 1, 1459 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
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

private theorem prime_20763535201 : Nat.Prime 20763535201 := by
  refine lucas_primality 20763535201 (11 : ZMod 20763535201) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 20763535201 - 1 = [2 ^ 5, 3 ^ 1, 5 ^ 2, 23 ^ 1, 509 ^ 1, 739 ^ 1].prod := by norm_num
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_390724993 : Nat.Prime 390724993 := by
  refine lucas_primality 390724993 (11 : ZMod 390724993) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 390724993 - 1 = [2 ^ 7, 3 ^ 3, 7 ^ 1, 31 ^ 1, 521 ^ 1].prod := by norm_num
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

private theorem prime_854745377 : Nat.Prime 854745377 := by
  refine lucas_primality 854745377 (3 : ZMod 854745377) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 854745377 - 1 = [2 ^ 5, 97 ^ 1, 509 ^ 1, 541 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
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

private theorem prime_150366613 : Nat.Prime 150366613 := by
  refine lucas_primality 150366613 (2 : ZMod 150366613) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 150366613 - 1 = [2 ^ 2, 3 ^ 1, 11 ^ 1, 1139141 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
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

private theorem prime_3308065487 : Nat.Prime 3308065487 := by
  refine lucas_primality 3308065487 (10 : ZMod 3308065487) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 3308065487 - 1 = [2 ^ 1, 11 ^ 1, 150366613 ^ 1].prod := by norm_num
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_150366613).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_19848392923 : Nat.Prime 19848392923 := by
  refine lucas_primality 19848392923 (2 : ZMod 19848392923) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 19848392923 - 1 = [2 ^ 1, 3 ^ 1, 3308065487 ^ 1].prod := by norm_num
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_3308065487).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_66158065584378473947201 : Nat.Prime 66158065584378473947201 := by
  refine lucas_primality 66158065584378473947201 (31 : ZMod 66158065584378473947201) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 66158065584378473947201 - 1 = [2 ^ 6, 3 ^ 2, 5 ^ 2, 137 ^ 1, 563 ^ 1, 3001 ^ 1, 19848392923 ^ 1].prod := by norm_num
  rw [factorization] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_19848392923).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

private theorem prime_9668448001 : Nat.Prime 9668448001 := by
  refine lucas_primality 9668448001 (85 : ZMod 9668448001) (by reduce_mod_char) (fun q hq hd => ?_)
  have factorization : 9668448001 - 1 = [2 ^ 8, 3 ^ 2, 5 ^ 3, 59 ^ 1, 569 ^ 1].prod := by norm_num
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

def excludedPrimes : List ℕ := [421, 431, 433, 439, 461, 467, 491, 509, 521, 541, 563, 569]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem balance_excludes {a e t : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (ha : a % 16 = 8) (ht : t ∈ excludedPrimes) : ¬ t ∣ a / 8 := by
  intro hd
  have hform : a = 8*(a/8) := by omega
  have hm : Odd (a/8) := Nat.odd_iff.mpr (by omega)
  obtain ⟨k, hk⟩ := hd
  rw [hk] at hm
  have hkodd := (Nat.odd_mul.mp hm).2
  have hseed : 2^(8*t)+1 ∣ 2^a+1 := by
    have hEqA : a = (8*t)*k := by conv_lhs => rw [hform, hk, ← mul_assoc]
    rw [hEqA, pow_mul (2 : ℕ) (8*t) k]
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (2^(8*t)) 1 hkodd
  have core (c : ℕ) (hc : c.Prime) (hd : c ∣ 257 ^ e) : c ∈ ({257} : Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨shift, root, unique, _, _, square, _, _⟩ := facts hP core E
  have liftSeed (r q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257)
      (hdq : q ∣ 2^(8*r)+1) (hr : r = t) : q ∈ P := by
    subst r
    exact root q hq hq2 (fun h => hq257 (mem_singleton.mp h)) (hdq.trans hseed)
  have hop (q : ℕ) {p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257)
      (hp : p ∈ P) (h : q ∣ p+1) : q ∈ P :=
    shift q hq hq2 (fun h => hq257 (mem_singleton.mp h)) p hp h
  simp only [excludedPrimes, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h3067572419617 := liftSeed 421 3067572419617 prime_3067572419617 (by decide) (by decide)
        (by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char) rfl
    have h199 := hop 199 (by norm_num) (by decide) (by decide) h3067572419617 (by decide)
    exact square 5 (by norm_num) (by decide) (by decide) 199 h199 (by decide)
  · have h148364611617059392599025409 := liftSeed 431 148364611617059392599025409 prime_148364611617059392599025409 (by decide) (by decide)
        (by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char) rfl
    have h5 := hop 5 (by norm_num) (by decide) (by decide) h148364611617059392599025409 (by decide)
    exact (by decide : (148364611617059392599025409 : ℕ) ≠ 5)
      (unique 3 (by norm_num) (by decide) (by decide) 148364611617059392599025409 h148364611617059392599025409 5 h5 (by decide) (by decide))
  · have h22960583617 := liftSeed 433 22960583617 prime_22960583617 (by decide) (by decide)
        (by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char) rfl
    have h44325451 := hop 44325451 prime_44325451 (by decide) (by decide) h22960583617 (by decide)
    have h181 := hop 181 (by norm_num) (by decide) (by decide) h44325451 (by decide)
    exact (by decide : (22960583617 : ℕ) ≠ 181)
      (unique 7 (by norm_num) (by decide) (by decide) 22960583617 h22960583617 181 h181 (by decide) (by decide))
  · have h53085579809 := liftSeed 439 53085579809 prime_53085579809 (by decide) (by decide)
        (by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char) rfl
    have h5 := hop 5 (by norm_num) (by decide) (by decide) h53085579809 (by decide)
    exact (by decide : (53085579809 : ℕ) ≠ 5)
      (unique 3 (by norm_num) (by decide) (by decide) 53085579809 h53085579809 5 h5 (by decide) (by decide))
  · have h2047164423306703777 := liftSeed 461 2047164423306703777 prime_2047164423306703777 (by decide) (by decide)
        (by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char) rfl
    have h11 := hop 11 (by norm_num) (by decide) (by decide) h2047164423306703777 (by decide)
    have h33484321098281 := hop 33484321098281 prime_33484321098281 (by decide) (by decide) h2047164423306703777 (by decide)
    exact (by decide : (11 : ℕ) ≠ 33484321098281)
      (unique 3 (by norm_num) (by decide) (by decide) 11 h11 33484321098281 h33484321098281 (by decide) (by decide))
  · have h15350438805385608347041 := liftSeed 467 15350438805385608347041 prime_15350438805385608347041 (by decide) (by decide)
        (by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char) rfl
    have h19 := hop 19 (by norm_num) (by decide) (by decide) h15350438805385608347041 (by decide)
    have h839 := hop 839 (by norm_num) (by decide) (by decide) h15350438805385608347041 (by decide)
    exact (by decide : (19 : ℕ) ≠ 839)
      (unique 5 (by norm_num) (by decide) (by decide) 19 h19 839 h839 (by decide) (by decide))
  · have h4951542529 := liftSeed 491 4951542529 prime_4951542529 (by decide) (by decide)
        (by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char) rfl
    have h5 := hop 5 (by norm_num) (by decide) (by decide) h4951542529 (by decide)
    have h11 := hop 11 (by norm_num) (by decide) (by decide) h4951542529 (by decide)
    exact (by decide : (5 : ℕ) ≠ 11)
      (unique 3 (by norm_num) (by decide) (by decide) 5 h5 11 h11 (by decide) (by decide))
  · have h20763535201 := liftSeed 509 20763535201 prime_20763535201 (by decide) (by decide)
        (by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char) rfl
    have h32987 := hop 32987 (by norm_num) (by decide) (by decide) h20763535201 (by decide)
    have h314723 := hop 314723 (by norm_num) (by decide) (by decide) h20763535201 (by decide)
    exact (by decide : (32987 : ℕ) ≠ 314723)
      (unique 3 (by norm_num) (by decide) (by decide) 32987 h32987 314723 h314723 (by decide) (by decide))
  · have h390724993 := liftSeed 521 390724993 prime_390724993 (by decide) (by decide)
        (by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char) rfl
    have h11 := hop 11 (by norm_num) (by decide) (by decide) h390724993 (by decide)
    have h224813 := hop 224813 (by norm_num) (by decide) (by decide) h390724993 (by decide)
    exact (by decide : (11 : ℕ) ≠ 224813)
      (unique 3 (by norm_num) (by decide) (by decide) 11 h11 224813 h224813 (by decide) (by decide))
  · have h854745377 := liftSeed 541 854745377 prime_854745377 (by decide) (by decide)
        (by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char) rfl
    have h409 := hop 409 (by norm_num) (by decide) (by decide) h854745377 (by decide)
    have h5 := hop 5 (by norm_num) (by decide) (by decide) h409 (by decide)
    exact (by decide : (854745377 : ℕ) ≠ 5)
      (unique 3 (by norm_num) (by decide) (by decide) 854745377 h854745377 5 h5 (by decide) (by decide))
  · have h66158065584378473947201 := liftSeed 563 66158065584378473947201 prime_66158065584378473947201 (by decide) (by decide)
        (by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char) rfl
    have h17 := hop 17 (by norm_num) (by decide) (by decide) h66158065584378473947201 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 17 h17 (by decide)
  · have h9668448001 := liftSeed 569 9668448001 prime_9668448001 (by decide) (by decide)
        (by rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char) rfl
    have h10477 := hop 10477 (by norm_num) (by decide) (by decide) h9668448001 (by decide)
    exact square 13 (by norm_num) (by decide) (by decide) 10477 h10477 (by decide)

theorem exclusions {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : padicValNat 2 n % 16 = 8) (ht : t ∈ excludedPrimes) :
    ¬ t ∣ padicValNat 2 n / 8 := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hsimple
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact balance_excludes hP E ha ht

end Erdos1052BinaryExponent
