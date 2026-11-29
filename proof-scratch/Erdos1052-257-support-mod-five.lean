import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

namespace Erdos1052SupportModFive

def residueWeight (p : ℕ) : ℕ :=
  if p % 5 = 1 then 1 else if p % 5 = 2 then 2 else 3

private theorem pow_four {a : ℕ} (h : 4 ∣ a) : (2 : ZMod 5)^a = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul, show (2 : ZMod 5)^4 = 1 by decide, one_pow]

private theorem balance_weight {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (ha : 4 ∣ a) (he : 4 ∣ e) (h19 : 19 ∈ P) :
    (∑ p ∈ ((P.erase 19).erase 5).erase 3, residueWeight p) % 4 = 0 := by
  classical
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have core (c : ℕ) (hc : c.Prime) (hd : c ∣ 257 ^ e) : c ∈ ({257} : Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨shift, _, unique, _, _, _, _, _⟩ := facts hP core E
  have h5 := shift 5 (by norm_num) (by decide) (by decide) 19 h19 (by decide)
  have h3 := shift 3 Nat.prime_three (by decide) (by decide) 5 h5 (by decide)
  let S := ((P.erase 19).erase 5).erase 3
  have h5' : 5 ∈ P.erase 19 := mem_erase.mpr ⟨by decide, h5⟩
  have h3' : 3 ∈ (P.erase 19).erase 5 := mem_erase.mpr ⟨by decide, mem_erase.mpr ⟨by decide, h3⟩⟩
  have residues : ∀ p ∈ S, p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 := by
    intro p hp
    obtain ⟨_, hp⟩ := mem_erase.mp hp
    obtain ⟨hp5, hp⟩ := mem_erase.mp hp
    obtain ⟨hp19, hpP⟩ := mem_erase.mp hp
    have h0 : p % 5 ≠ 0 := fun h =>
      hp5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hpP).1).mp
        (Nat.dvd_of_mod_eq_zero h)).symm
    have h4 : p % 5 ≠ 4 := fun h =>
      hp19 (unique 5 (by norm_num) (by decide) (by decide) p hpP 19 h19
        (Nat.dvd_of_mod_eq_zero (by omega)) (by decide))
    omega
  have el : ∏ p ∈ P, (p + 1) = 20 * (6 * (4 * ∏ p ∈ S, (p + 1))) := by
    rw [← mul_prod_erase P (fun p => p+1) h19,
      ← mul_prod_erase (P.erase 19) (fun p => p+1) h5',
      ← mul_prod_erase ((P.erase 19).erase 5) (fun p => p+1) h3']
  have er : ∏ p ∈ P, p = 19 * (5 * (3 * ∏ p ∈ S, p)) := by
    rw [← mul_prod_erase P (fun p : ℕ => p) h19,
      ← mul_prod_erase (P.erase 19) (fun p : ℕ => p) h5',
      ← mul_prod_erase ((P.erase 19).erase 5) (fun p : ℕ => p) h3']
  rw [el, er] at E
  have hc : 5 * ((2^a + 1) * (1 + 257^e) * (96 * ∏ p ∈ S, (p+1))) =
      5 * (2^(a+1) * 257^e * (57 * ∏ p ∈ S, p)) := by
    calc
      _ = (2^a + 1) * (1 + 257^e) * (20 * (6 * (4 * ∏ p ∈ S, (p+1)))) := by ring
      _ = 2^(a+1) * 257^e * (19 * (5 * (3 * ∏ p ∈ S, p))) := E
      _ = _ := by ring
  have hZ := congrArg (fun x : ℕ => (x : ZMod 5)) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) hc)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_prod] at hZ
  rw [pow_succ] at hZ
  rw [show (257 : ZMod 5) = 2 by decide, pow_four ha, pow_four he] at hZ
  have hL : ((1+1)*(1+1)*96 : ZMod 5) = 4 := by decide
  have hR : ((1*2)*1*57 : ZMod 5) = 4 := by decide
  have hEq : ∏ p ∈ S, ((p : ZMod 5) + 1) = ∏ p ∈ S, (p : ZMod 5) := by
    simp only [← mul_assoc] at hZ
    rw [hL, hR] at hZ
    exact mul_left_cancel₀ (by decide : (4 : ZMod 5) ≠ 0) hZ
  have cast_residue (p k : ℕ) (hp : p % 5 = k) : (p : ZMod 5) = (k : ZMod 5) := by
    rw [← ZMod.natCast_mod p 5, hp]
  have ratio : ∀ p ∈ S, (p : ZMod 5) + 1 = (2 : ZMod 5)^residueWeight p * (p : ZMod 5) := by
    intro p hp
    rcases residues p hp with h | h | h <;> rw [cast_residue p _ h] <;>
      simp [residueWeight, h] <;> decide
  have hNZ : ∏ p ∈ S, (p : ZMod 5) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    rcases residues p hp with h | h | h <;> rw [cast_residue p _ h] <;> decide
  rw [Finset.prod_congr rfl ratio, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hEq
  have hPowers : (2 : ZMod 5)^(∑ p ∈ S, residueWeight p) = 1 := by
    apply mul_right_cancel₀ hNZ
    simpa only [one_mul] using hEq
  let W := ∑ p ∈ S, residueWeight p
  change (2 : ZMod 5)^W = 1 at hPowers
  have hW : W = 4 * (W / 4) + W % 4 := by omega
  rw [hW, pow_add, pow_four (dvd_mul_right 4 (W / 4)), one_mul] at hPowers
  have test : ∀ k < (4 : ℕ), (2 : ZMod 5)^k = 1 → k = 0 := by
    intro k hk
    interval_cases k <;> decide
  exact test _ (Nat.mod_lt _ (by decide)) hPowers

theorem primeFactors_weight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : 4 ∣ padicValNat 2 n) (he : 4 ∣ n.factorization 257) (h19 : 19 ∣ n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 257 ∧ p ≠ 19 ∧ p ≠ 5 ∧ p ≠ 3)
    (∑ p ∈ S, residueWeight p) % 4 = 0 := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hsimple
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have h19pf : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h19,hn.2.ne'⟩
  have h19P : 19 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,h19pf⟩, by decide⟩
  have hweight := balance_weight hP E ha he h19P
  dsimp
  have heq : ((((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))).erase 19).erase 5).erase 3 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 257 ∧ p ≠ 19 ∧ p ≠ 5 ∧ p ≠ 3) := by
    ext p
    simp only [mem_filter, mem_erase, mem_singleton]
    exact ⟨fun ⟨h3, h5, h19, ⟨h2, hm⟩, hz⟩ => ⟨hm, h2, hz, h19, h5, h3⟩,
      fun ⟨hm, h2, hz, h19, h5, h3⟩ => ⟨h3, h5, h19, ⟨h2, hm⟩, hz⟩⟩
  rw [heq] at hweight
  exact hweight

end Erdos1052SupportModFive
