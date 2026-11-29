import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity

open Finset

namespace Erdos1052DonorBudget

def beta (p : ℕ) : ℚ := 1 + 1/p
def weight (p : ℕ) : ℕ := (p+1).factorization 2
private def rate : ℚ := 32/31
private def correction (p k : ℕ) : ℚ :=
  if p=k then beta k / rate^weight k else 1

private theorem beta_nonneg (p : ℕ) : (0:ℚ) ≤ beta p := by
  unfold beta
  positivity

private theorem beta_le {p q : ℕ} (hp : 0 < p) (hle : p ≤ q) : beta q ≤ beta p := by
  unfold beta
  gcongr

private theorem weight_pos {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 1 ≤ weight p := by
  apply (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp
  have h := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem local_bound (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hrem : p = 5 ∨ p % 3 ≠ 2) :
    beta p ≤ rate^weight p * correction p 3 * correction p 5 *
      correction p 7 * correction p 13 := by
  have rate_ge : 1 ≤ rate := by norm_num [rate]
  by_cases h : 31 ≤ p
  · have hw := pow_le_pow_right₀ rate_ge (weight_pos hp hp2)
    rw [pow_one] at hw
    have hbase : beta p ≤ rate := by
      rw [show rate = beta 31 by norm_num [beta,rate]]
      exact beta_le (by decide) h
    have n3 : p ≠ 3 := by omega
    have n5 : p ≠ 5 := by omega
    have n7 : p ≠ 7 := by omega
    have n13 : p ≠ 13 := by omega
    simpa [correction,n3,n5,n7,n13] using hbase.trans hw
  · have check : ∀ x : Fin 31, x.val.Prime → x.val ≠ 2 → (x.val = 5 ∨ x.val % 3 ≠ 2) →
        beta x.val ≤ rate^weight x.val * correction x.val 3 * correction x.val 5 *
          correction x.val 7 * correction x.val 13 := by decide +kernel
    exact check ⟨p,by omega⟩ hp hp2 hrem

private theorem correction_prod {S : Finset ℕ} {k : ℕ}
    (hk : 1 ≤ beta k / rate^weight k) : (∏ p∈S, correction p k) ≤ beta k / rate^weight k := by
  unfold correction
  rw [Finset.prod_ite_eq']
  split
  · exact le_rfl
  · exact hk

theorem abundance_le {T : Finset ℕ} {root : ℕ}
    (hT : ∀ p∈T, p.Prime ∧ p ≠ 2 ∧ (p=5 ∨ p%3≠2))
    (hroot : root ∈ T) (hlarge : 193 ≤ root) (hbudget : (∑ p∈T, weight p) ≤ 8) :
    ∏ p∈T, beta p ≤ 99/50 := by
  classical
  let S := T.erase root
  have sub : S ⊆ T := erase_subset _ _
  have hw : (∑ p∈S, weight p) ≤ 7 := by
    have hsum := add_sum_erase T weight hroot
    have hp := weight_pos (hT root hroot).1 (hT root hroot).2.1
    change weight root + (∑ p ∈ S, weight p) = _ at hsum
    omega
  have hprod : ∏ p∈T, beta p = beta root * ∏ p∈S, beta p :=
    (mul_prod_erase T beta hroot).symm
  have hrange : beta root ≤ (194/193 : ℚ) := by
    rw [show (194/193 : ℚ) = beta 193 by norm_num [beta]]
    exact beta_le (by decide) hlarge
  have hprodS := Finset.prod_le_prod (fun p _ => beta_nonneg p)
    (fun p hp => local_bound p (hT p (sub hp)).1 (hT p (sub hp)).2.1 (hT p (sub hp)).2.2)
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprodS
  have hpowers : rate^(∑p∈S,weight p) ≤ rate^7 := pow_le_pow_right₀ (by norm_num [rate]) hw
  have c3 := correction_prod (S:=S) (k:=3) (by decide +kernel)
  have c5 := correction_prod (S:=S) (k:=5) (by decide +kernel)
  have c7 := correction_prod (S:=S) (k:=7) (by decide +kernel)
  have c13 := correction_prod (S:=S) (k:=13) (by decide +kernel)
  have cnonneg : ∀ p k, 0 ≤ correction p k := by
    intro p k
    unfold correction
    split
    · exact div_nonneg (beta_nonneg k) (pow_nonneg (by norm_num [rate]) _)
    · norm_num
  have pnonneg (k : ℕ) : 0 ≤ ∏ p∈S, correction p k :=
    prod_nonneg fun p _ => cnonneg p k
  have rnonneg : 0 ≤ rate^(∑p∈S,weight p) := pow_nonneg (by norm_num [rate]) _
  have Snonneg : 0 ≤ ∏ p∈S, beta p := prod_nonneg fun p _ => beta_nonneg p
  calc
    ∏ p∈T, beta p = beta root * ∏ p∈S, beta p := hprod
    _ ≤ (194/193) * (rate^7 * (beta 3 / rate^weight 3) *
        (beta 5 / rate^weight 5) * (beta 7 / rate^weight 7) *
        (beta 13 / rate^weight 13)) := by
      have nonnegRate : 0 ≤ rate^7 := pow_nonneg (by norm_num [rate]) _
      have nonnegCorrection (q : ℕ) : 0 ≤ beta q / rate^weight q :=
        div_nonneg (beta_nonneg q) (pow_nonneg (by norm_num [rate]) _)
      have h0 := mul_le_mul hpowers c3 (pnonneg 3) nonnegRate
      have hn0 := mul_nonneg nonnegRate (nonnegCorrection 3)
      have h1 := mul_le_mul h0 c5 (pnonneg 5) hn0
      have hn1 := mul_nonneg hn0 (nonnegCorrection 5)
      have h2 := mul_le_mul h1 c7 (pnonneg 7) hn1
      have hn2 := mul_nonneg hn1 (nonnegCorrection 7)
      have h3 := mul_le_mul h2 c13 (pnonneg 13) hn2
      exact mul_le_mul hrange (hprodS.trans h3) Snonneg (by norm_num)
    _ ≤ 99/50 := by decide +kernel

private def rateNoFive : ℚ := 14/13

private def correctionNoFive (p : ℕ) : ℚ :=
  if p=3 then beta 3 / rateNoFive^weight 3 else 1

private theorem local_no_five (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hp5 : p≠5) :
    beta p ≤ rateNoFive^weight p * correctionNoFive p := by
  by_cases h : 13≤p
  · have hRate : 1≤rateNoFive := by norm_num [rateNoFive]
    have hPow := pow_le_pow_right₀ hRate (weight_pos hp hp2)
    rw [pow_one] at hPow
    have hBase : beta p ≤ rateNoFive := by
      rw [show rateNoFive=beta 13 by norm_num [beta,rateNoFive]]
      exact beta_le (by decide) h
    have hp3 : p≠3 := by omega
    simpa [correctionNoFive,hp3] using hBase.trans hPow
  · have checked : ∀ p : Fin 13, p.val.Prime → p.val≠2 → p.val≠5 →
      beta p.val ≤ rateNoFive^weight p.val * correctionNoFive p.val := by decide +kernel
    exact checked ⟨p,by omega⟩ hp hp2 hp5

private theorem no_five_bound {T : Finset ℕ} {root : ℕ}
    (hT : ∀p∈T,p.Prime ∧ p≠2) (h5 : 5∉T)
    (hroot : root∈T) (hlarge : 193≤root) (hbudget : (∑p∈T,weight p)≤8) :
    ∏p∈T,beta p ≤ 99/50 := by
  classical
  let S := T.erase root
  have sub : S ⊆ T := erase_subset _ _
  have hw : (∑p∈S,weight p)≤7 := by
    have hsum := add_sum_erase T weight hroot
    have hp := weight_pos (hT root hroot).1 (hT root hroot).2
    change weight root + (∑ p∈S,weight p) = _ at hsum
    omega
  have hprod : ∏p∈T,beta p = beta root * ∏p∈S,beta p :=
    (mul_prod_erase T beta hroot).symm
  have hrange : beta root ≤ (194/193:ℚ) := by
    rw [show (194/193:ℚ)=beta 193 by norm_num [beta]]
    exact beta_le (by decide) hlarge
  have hprodS := Finset.prod_le_prod (fun p _ => beta_nonneg p)
    (fun p hp => local_no_five p (hT p (sub hp)).1 (hT p (sub hp)).2
      (fun h => h5 (h ▸ sub hp)))
  simp only [prod_mul_distrib,prod_pow_eq_pow_sum] at hprodS
  have corr : (∏p∈S,correctionNoFive p)≤beta 3/rateNoFive^weight 3 := by
    unfold correctionNoFive
    rw [Finset.prod_ite_eq']
    split
    · exact le_rfl
    · decide +kernel
  have corrNonneg (p : ℕ) : 0≤correctionNoFive p := by
    unfold correctionNoFive
    split
    · exact div_nonneg (beta_nonneg _) (pow_nonneg (by norm_num [rateNoFive]) _)
    · norm_num
  have boundS : (∏p∈S,beta p)≤rateNoFive^7*(beta 3/rateNoFive^weight 3) := by
    apply hprodS.trans
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num [rateNoFive]) hw) corr
      (prod_nonneg fun p _ => corrNonneg p) (pow_nonneg (by norm_num [rateNoFive]) _)
  rw [hprod]
  refine (mul_le_mul hrange boundS (prod_nonneg fun p _ => beta_nonneg p) (by norm_num)).trans ?_
  decide +kernel

end Erdos1052DonorBudget

/-
The finite descendant set construction adapts BinarySourceComponent.component_set
from lefttosolve2/open-math-agents, proof of the repeated-3 branch. The
new argument bounds the abundance of the repeated-257 component.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

namespace Erdos1052DonorBudget

def fromRepeatedSeed (P : Finset ℕ) (e p : ℕ) : Prop :=
  ∃ q ∈ P, q ∣ 1+257^e ∧
    Relation.ReflTransGen (fun r s => r ∈ P ∧ s ∈ P ∧ s ∣ r+1) q p

private theorem fact_pow_apply {p : ℕ} (hp : p.Prime) (e q : ℕ) :
    (p^e).factorization q = if p=q then e else 0 := by
  rw [hp.factorization_pow, Finsupp.single_apply]

private theorem fact_prod_primes {T : Finset ℕ} (hT : ∀ p∈T,p.Prime) (q : ℕ) :
    (∏ p∈T,p).factorization q = if q∈T then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hT p hp).ne_zero)]
  calc
    ∑ p∈T,p.factorization q = ∑ p∈T, if p=q then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      simpa only [pow_one] using fact_pow_apply (hT p hp) 1 q
    _ = _ := Finset.sum_ite_eq' T q (fun _ => 1)

private theorem grouped {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (hT : ∀ p∈T,p.Prime ∧ p≠2 ∧ p≠257)
    (hsupp : ∀ p, p.Prime → p≠2 → p≠257 → (p∣X ↔ p∈T))
    (hsimple : ∀ p∈T, ¬p^2∣X) :
    X = 2^X.factorization 2 * 257^X.factorization 257 * ∏ p∈T,p := by
  have prod_ne : ∏ p∈T,p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  apply Nat.eq_of_factorization_eq hX (mul_ne_zero (by positivity) prod_ne)
  intro q
  rw [Nat.factorization_mul (by positivity) prod_ne, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    fact_pow_apply Nat.prime_two, fact_pow_apply (by norm_num : Nat.Prime 257),
    fact_prod_primes (fun p hp => (hT p hp).1)]
  by_cases q2 : q=2
  · subst q
    simp [show 2∉T from fun h => (hT 2 h).2.1 rfl]
  by_cases q257 : q=257
  · subst q
    simp [show 257∉T from fun h => (hT 257 h).2.2 rfl]
  simp only [Ne.symm q2,Ne.symm q257,if_false,add_zero,zero_add]
  by_cases hq : q∈T
  · rw [if_pos hq]
    have pr := (hT q hq).1
    have h1 := (pr.dvd_iff_one_le_factorization hX).mp ((hsupp q pr q2 q257).mpr hq)
    have h2 : ¬2 ≤ X.factorization q :=
      fun he => hsimple q hq ((pr.pow_dvd_iff_le_factorization hX).mpr he)
    omega
  · rw [if_neg hq]
    by_cases pr : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hq ((hsupp q pr q2 q257).mp h))
    · exact Nat.factorization_eq_zero_of_not_prime X pr

private theorem beta_as_div (p : ℕ) (hp : 0<p) :
    beta p = ((p:ℚ)+1)/(p:ℚ) := by
  have h : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold beta
  field_simp

private theorem product_ratio {T : Finset ℕ} (hT : ∀ p∈T, p.Prime) :
    (∏ p∈T,beta p) = (∏ p∈T,((p:ℚ)+1))/(∏ p∈T,(p:ℚ)) := by
  rw [← Finset.prod_div_distrib]
  exact prod_congr rfl fun p hp => beta_as_div p (hT p hp).pos

private theorem beta_one_le (p : ℕ) : (1:ℚ) ≤ beta p := by
  unfold beta
  linarith [(show 0 ≤ (1:ℚ)/(p:ℚ) by positivity)]

private theorem core_component_too_small {T : Finset ℕ} {root e : ℕ}
    (hT : ∀p∈T, p.Prime ∧ p≠2)
    (h5rem : 5∈T → ∀p∈T, p=5 ∨ p%3≠2)
    (he : 0<e) (rootMem : root∈T) (rootLarge : 193≤root)
    (global : ∏p∈T,beta p < 2)
    (hbalance : (1+257^e)*(∏p∈T,(p+1)) =
      2^((∑p∈T,weight p)+1)*257^(e-1)*(∏p∈T,p)) : False := by
  let u := ∑ p∈T,weight p
  let M : ℚ := 257^(e-1)
  let B := ∏ p∈T,beta p
  have hM : 1≤M := one_le_pow₀ (by norm_num)
  have hMpos : 0<M := lt_of_lt_of_le zero_lt_one hM
  have hm : (257:ℚ)^e = 257*M := by
    dsimp [M]
    rw [← pow_succ', Nat.sub_add_cancel he]
  have casted : (1+(257:ℚ)^e)*(∏p∈T,((p:ℚ)+1)) =
      (2:ℚ)^(u+1)*M*(∏p∈T,(p:ℚ)) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_prod]
      using congrArg (fun x : ℕ => (x:ℚ)) hbalance
  have prod_ne : ∏p∈T,(p:ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hT p hp).1.ne_zero
  have hcross : B*(1+257*M) = (2:ℚ)^(u+1)*M := by
    dsimp [B]
    rw [product_ratio (fun p hp => (hT p hp).1)]
    rw [hm,mul_comm (1+257*M)] at casted
    exact (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff prod_ne).mpr casted)
  have hb : 1≤B := Finset.one_le_prod fun p _ => beta_one_le p
  have hpos : 0<1+257*M := by positivity
  have u8le : 8 ≤ u := by
    by_contra! hu
    have power : (2:ℚ)^(u+1) ≤ 2^8 := pow_le_pow_right₀ (by norm_num) (by omega)
    have lo := mul_le_mul_of_nonneg_right hb hpos.le
    have hi := mul_le_mul_of_nonneg_right power hMpos.le
    rw [hcross,one_mul] at lo
    norm_num at hi
    linarith
  have ule8 : u≤8 := by
    by_contra! hu
    have power : (2:ℚ)^10 ≤ 2^(u+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have lo := mul_le_mul_of_nonneg_right power hMpos.le
    have hi := mul_lt_mul_of_pos_right global hpos
    change B*(1+257*M)<_ at hi
    rw [hcross] at hi
    norm_num at lo
    linarith
  have upper : B ≤ 99/50 := by
    by_cases h5 : 5∈T
    · exact abundance_le (fun p hp => ⟨(hT p hp).1,(hT p hp).2,h5rem h5 p hp⟩) rootMem rootLarge ule8
    · exact no_five_bound hT h5 rootMem rootLarge ule8
  have hbgt := mul_le_mul_of_nonneg_right upper hpos.le
  rw [hcross, show u=8 by omega] at hbgt
  norm_num at hbgt
  linarith

end Erdos1052DonorBudget

namespace Erdos1052DonorBudget

private theorem full_abundance {P : Finset ℕ} {a e : ℕ} (hP : ∀p∈P,p.Prime)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) =
      2^(a+1)*257^e*(∏p∈P,p)) : ∏p∈P,beta p < 2 := by
  let A : ℚ := (2:ℚ)^a
  let C : ℚ := (257:ℚ)^e
  have Ecast : (A+1)*(1+C)*(∏p∈P,((p:ℚ)+1)) = 2*A*C*(∏p∈P,(p:ℚ)) := by
    simpa only [A,C,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_prod,pow_succ',mul_assoc] using congrArg (fun z : ℕ => (z:ℚ)) E
  have hPnz : ∏p∈P,(p:ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hP p hp).ne_zero
  have hA : 0<A := by dsimp [A]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hc : 0 < (A+1)*(1+C) := by positivity
  have hweighted : (A+1)*(1+C)*(∏p∈P,beta p) = 2*A*C := by
    rw [product_ratio hP, ← mul_div_assoc, div_eq_iff hPnz]
    exact Ecast
  apply (mul_lt_mul_iff_left₀ hc).mp
  rw [mul_comm (∏ p∈P, beta p), hweighted]
  nlinarith

private theorem repeated_seed_root_large {p e : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (he : e%32=0) (hd : p ∣ 1+257^e) : 193 ≤ p := by
  have hpow : p ∣ (257^(e/32))^(2^5)+1 := by
    rw [← pow_mul, show (e/32)*2^5=e by omega, add_comm]
    exact hd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 hpow
  change p=k*64+1 at hk
  by_contra! hsmall
  have hk' : k≤2 := by omega
  interval_cases k <;> norm_num at hk <;> subst p <;> norm_num at hp

end Erdos1052DonorBudget

namespace Erdos1052DyadicCharge

private theorem binary_range {d : ℕ} (hd : 0<d) (hdmax : d≤177) :
    (2:ℚ)^(8*d) < (257:ℚ)^d ∧ (257:ℚ)^d+1 < (2:ℚ)^(8*d+1) := by
  rw [pow_succ, pow_mul, show (2:ℚ)^8=256 by norm_num]
  constructor
  · exact pow_lt_pow_left₀ (by norm_num : (256:ℚ)<257) (by norm_num) hd.ne'
  · have hf : (257/256:ℚ)^d ≤ (257/256:ℚ)^177 :=
      pow_le_pow_right₀ (by norm_num) hdmax
    have hd256 : (256:ℚ) ≤ 256^d := by
      have := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤256) (show 1≤d from hd)
      simpa only [pow_one] using this
    have hinv : (1:ℚ)/256^d ≤ 1/256 := one_div_le_one_div_of_le (by norm_num) hd256
    have hrat : (257/256:ℚ)^177 + 1/256 < 2 := by decide +kernel
    have hsum := (add_le_add hf hinv).trans_lt hrat
    rw [div_pow, ← add_div] at hsum
    have h := (div_lt_iff₀ (by positivity : (0:ℚ)<256^d)).mp hsum
    simpa only [mul_comm] using h

set_option maxHeartbeats 2000000 in
theorem charge {B : ℚ} {d e u : ℕ} (hd : 0<d) (hdmax : d≤177) (hde : d≤e)
    (hB1 : 1≤B) (hB2 : B<2)
    (hbal : B*(1+(257:ℚ)^e) = (2:ℚ)^(u+1)*(257:ℚ)^(e-d)) :
    u = 8*d := by
  let M : ℚ := (257:ℚ)^(e-d)
  have hM : 1≤M := one_le_pow₀ (by norm_num)
  have hMpos : 0<M := lt_of_lt_of_le zero_lt_one hM
  have he : (257:ℚ)^e = 257^d * M := by
    dsimp [M]
    rw [←pow_add, Nat.add_sub_of_le hde]
  let A := (1+(257:ℚ)^e)/M
  have hA : A = 257^d+1/M := by
    dsimp [A]
    rw [he,add_div,mul_div_cancel_right₀ _ hMpos.ne',add_comm]
  have hAlow : (2:ℚ)^(8*d) < A := by
    rw [hA]
    exact (binary_range hd hdmax).1.trans_le (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/M))
  have hAup : A < (2:ℚ)^(8*d+1) := by
    rw [hA]
    have hinv : (1:ℚ)/M ≤ 1 := by
      simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hM
    exact (add_le_add_right hinv _).trans_lt (binary_range hd hdmax).2
  have hApos : 0<A := lt_trans (by positivity) hAlow
  have exactPower : B*A = (2:ℚ)^(u+1) := by
    dsimp [A]
    have E : B*(1+(257:ℚ)^e) = (2:ℚ)^(u+1)*M := hbal
    rw [← mul_div_assoc,E,mul_div_cancel_right₀ _ hMpos.ne']
  have low := mul_le_mul_of_nonneg_right hB1 hApos.le
  rw [one_mul,exactPower] at low
  have up := mul_lt_mul_of_pos_right hB2 hApos
  rw [exactPower] at up
  have h1 : 8*d < u+1 := by
    by_contra! h
    have hh : (2:ℚ)^(u+1) ≤ 2^(8*d) := pow_le_pow_right₀ (by norm_num) h
    exact (not_lt_of_ge (low.trans hh)) hAlow
  have h2 : u+1 < 8*d+2 := by
    by_contra! h
    have hh : (2:ℚ)^(8*d+2) ≤ 2^(u+1) := pow_le_pow_right₀ (by norm_num) h
    have hup : 2*A < (2:ℚ)^(8*d+2) := by
      rw [show 8*d+2=(8*d+1)+1 by omega, pow_succ']
      exact mul_lt_mul_of_pos_left hAup (by norm_num)
    exact (not_lt_of_ge hh) (up.trans hup)
  omega

end Erdos1052DyadicCharge

namespace Erdos1052DonorBudget

private theorem balance_ratio {T : Finset ℕ} {c d : ℕ} (hp : ∀p∈T,p.Prime)
    (h : c*(∏p∈T,(p+1)) = d*(∏p∈T,p)) :
    (c:ℚ)*(∏p∈T,beta p) = (d:ℚ) := by
  have hn : ∏p∈T,(p:ℚ) ≠0 :=
    Finset.prod_ne_zero_iff.mpr fun p hin => by exact_mod_cast (hp p hin).ne_zero
  rw [product_ratio hp, ←mul_div_assoc, div_eq_iff hn]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_prod]
    using congrArg (fun z : ℕ => (z:ℚ)) h

set_option maxHeartbeats 3000000 in
private theorem low_support_contradiction {P T : Finset ℕ} {a e d : ℕ}
    (hP : ∀p∈P,p.Prime) (sub : T⊆P)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) =
      2^(a+1)*257^e*(∏p∈P,p))
    (hd : 0<d) (hdmax : d≤35) (hde : d≤e)
    (ET : (1+257^e)*(∏p∈T,(p+1)) =
      2^((∑p∈T,weight p)+1)*257^(e-d)*(∏p∈T,p))
    (known : ({3,5,7,19,31,223}:Finset ℕ)⊆P)
    (h223 : 7∈T ↔ 223∈T) (h19 : 5∈T → 19∈T) : False := by
  classical
  let U := P\T
  let A : ℚ := (2:ℚ)^a
  let M : ℚ := (257:ℚ)^(e-d)
  let J : ℚ := (257:ℚ)^d
  let K : ℚ := (256:ℚ)^d
  let B := ∏p∈T,beta p
  let F := ∏p∈U,beta p
  have hA : 0<A := by dsimp [A]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  have hJ : 0<J := by dsimp [J]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  have eM : (257:ℚ)^e = J * M := by
    dsimp [J,M]
    rw [←pow_add,Nat.add_sub_of_le hde]
  have part : B*(1+(257:ℚ)^e) =
      (2:ℚ)^((∑p∈T,weight p)+1)*M := by
    have h := balance_ratio (fun p hp => hP p (sub hp)) ET
    simpa only [B,M,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      mul_comm (1+(257:ℚ)^e)] using h
  have hB1 : 1≤B := Finset.one_le_prod fun p _ => beta_one_le p
  have hB2 : B<2 :=
    (prod_le_prod_of_subset_of_one_le sub (fun p _ => beta_nonneg p)
      (fun p _ _ => beta_one_le p)).trans_lt (full_abundance hP E)
  have charge : (∑p∈T,weight p)=8*d :=
    Erdos1052DyadicCharge.charge hd (hdmax.trans (by decide)) hde hB1 hB2 part
  have partFixed : B*(1+J*M) = 2*K*M := by
    rw [charge,pow_succ',pow_mul,show (2:ℚ)^8=256 by norm_num] at part
    simpa only [eM,K] using part
  have setEq : U ∪ T = P := Finset.sdiff_union_of_subset sub
  have prodEq : ∏p∈P,beta p = F*B := by
    change ∏p∈P,beta p = (∏p∈U,beta p)*(∏p∈T,beta p)
    rw [←setEq,prod_union Finset.sdiff_disjoint]
  have all : (A+1)*(1+J*M)*(F*B) = 2*A*(J*M) := by
    have h := balance_ratio hP E
    rw [prodEq] at h
    simpa only [A,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      pow_succ',mul_assoc,eM] using h
  have exactU : K*((A+1)*F) = A*J := by
    apply mul_right_cancel₀ hM.ne'
    apply mul_left_cancel₀ (by norm_num : (2:ℚ)≠0)
    calc
      _ = ((A+1)*F)*(2*K*M) := by ring
      _ = (A+1)*(1+J*M)*(F*B) := by rw [← partFixed]; ring
      _ = 2*A*(J*M) := all
      _ = _ := by ring
  have Flt : F < (257/256:ℚ)^d := by
    rw [div_pow]
    change F<J/K
    by_contra! h
    have h1 := (div_le_iff₀ hK).mp h
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0≤A+1)
    nlinarith
  have Bup : B ≤ 2*(256/257:ℚ)^d := by
    have hprod : B*J*M ≤ 2*K*M := by nlinarith only [partFixed,hB1]
    have hcancel : B*J ≤ 2*K := (mul_le_mul_iff_left₀ hM).mp hprod
    rw [div_pow, ← mul_div_assoc]
    exact (le_div_iff₀ hJ).mpr hcancel
  have small {p b : ℕ} (hp : p∈P) (hb : d≤b) (bound : (257/256:ℚ)^b < beta p) : p∈T := by
    by_contra hn
    have hu : p∈U := mem_sdiff.mpr ⟨hp,hn⟩
    have hsub : ({p}:Finset ℕ)⊆U := singleton_subset_iff.mpr hu
    have hi := prod_le_prod_of_subset_of_one_le hsub (fun r _ => beta_nonneg r)
      (fun r _ _ => beta_one_le r)
    have f : beta p ≤ F := by simpa only [Finset.prod_singleton,F] using hi
    have hbound := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤257/256) hb
    exact (not_lt_of_ge f) ((Flt.trans_le hbound).trans bound)
  have p3 := known (by decide : 3∈({3,5,7,19,31,223}:Finset ℕ))
  have p5 := known (by decide : 5∈({3,5,7,19,31,223}:Finset ℕ))
  have p7 := known (by decide : 7∈({3,5,7,19,31,223}:Finset ℕ))
  have p31 := known (by decide : 31∈({3,5,7,19,31,223}:Finset ℕ))
  have p223 := known (by decide : 223∈({3,5,7,19,31,223}:Finset ℕ))
  have in3 := small p3 hdmax (by decide +kernel)
  have in5 := small p5 hdmax (by decide +kernel)
  have in7 : 7∈T := by
    by_contra hn
    have h7 : 7∈U := mem_sdiff.mpr ⟨p7,hn⟩
    have h223U : 223∈U := mem_sdiff.mpr ⟨p223,fun h=>hn (h223.mpr h)⟩
    have pair : ({7,223}:Finset ℕ)⊆U :=
      insert_subset_iff.mpr ⟨h7,singleton_subset_iff.mpr h223U⟩
    have hit := prod_le_prod_of_subset_of_one_le pair (fun r _ => beta_nonneg r)
      (fun r _ _ => beta_one_le r)
    have lower : beta 7 * beta 223 ≤ F := by
      simpa only [prod_pair (by decide : (7:ℕ)≠223),F] using hit
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤257/256) hdmax
    have strict : (257/256:ℚ)^35 < beta 7 * beta 223 := by decide +kernel
    exact (not_lt_of_ge lower) ((Flt.trans_le hpow).trans strict)
  have in19 := h19 in5
  have in223 := h223.mp in7
  have upper (r : ℕ) (hr : r≤d) : B≤2*(256/257:ℚ)^r :=
    Bup.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤256/257) (by norm_num) hr) (by norm_num))
  by_cases h8 : d≤8
  · have in31 := small p31 h8 (by decide +kernel)
    have hsub : ({3,5,7,19,31,223}:Finset ℕ)⊆T := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
      exacts [in3,in5,in7,in19,in31,in223]
    have lb := prod_le_prod_of_subset_of_one_le hsub (fun r _ => beta_nonneg r)
      (fun r _ _ => beta_one_le r)
    have strict : 2*(256/257:ℚ)^1 < ∏p∈({3,5,7,19,31,223}:Finset ℕ),beta p := by decide +kernel
    exact not_lt_of_ge ((show _≤B from lb).trans (upper 1 hd)) strict
  · have hsub : ({3,5,7,19,223}:Finset ℕ)⊆T := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl
      exacts [in3,in5,in7,in19,in223]
    have lb := prod_le_prod_of_subset_of_one_le hsub (fun r _ => beta_nonneg r)
      (fun r _ _ => beta_one_le r)
    have strict : 2*(256/257:ℚ)^9 < ∏p∈({3,5,7,19,223}:Finset ℕ),beta p := by decide +kernel
    exact not_lt_of_ge ((show _≤B from lb).trans (upper 9 (by omega))) strict

end Erdos1052DonorBudget

namespace Erdos1052DonorBudget

noncomputable def repeatedDescendants (P : Finset ℕ) (e : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fromRepeatedSeed P e)

set_option maxRecDepth 768 in
private theorem balance_requires_outside {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) =
      2^(a+1)*257^e*(∏p∈P,p))
    (he : 0<e) (he32 : e%32=0)
    (hSeed : (2^a+1).factorization 257=1) :
    (∃ p∈P, 257∣p+1 ∧ ¬ fromRepeatedSeed P e p) ∧
    (({3,5,7,19,31,223}:Finset ℕ)⊆P →
      35 ≤ ∑ p∈P\repeatedDescendants P e,(p+1).factorization 257) := by
  classical
  let C := 1+257^e
  let T := repeatedDescendants P e
  have sub : T⊆P := Finset.filter_subset _ _
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have excl {p : ℕ} (hne : p≠257) : p∉({257}:Finset ℕ) := by simpa using hne
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  obtain ⟨shift, _, unique, _, _, _, root, _⟩ := facts primeP core E
  have hRoot {p : ℕ} (hp : p∈P) (hd : p∣C) : p∈T :=
    mem_filter.mpr ⟨hp,p,hp,hd,Relation.ReflTransGen.refl⟩
  have hShift {p q : ℕ} (hp : p∈T) (hq : q∈P) (hd : q∣p+1) : q∈T := by
    obtain ⟨hpP,r,hr,hrC,path⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hq,r,hr,hrC,path.tail ⟨hpP,hq,hd⟩⟩
  have hin {q : ℕ} (hq : q∈T) : q∣C ∨ ∃ p∈T,q∣p+1 := by
    obtain ⟨_,r,hr,hrC,path⟩ := mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hrC
    | tail prev step => exact Or.inr ⟨_,mem_filter.mpr ⟨step.1,r,hr,hrC,prev⟩,step.2.2⟩
  let X := C * ∏p∈T,(p+1)
  have hC : C≠0 := by dsimp [C]; positivity
  have hTprod : ∏p∈T,(p+1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hX : X≠0 := mul_ne_zero hC hTprod
  have supp (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hp257 : p≠257) : p∣X ↔ p∈T := by
    constructor
    · intro hd
      rcases hp.dvd_mul.mp hd with d | d
      · exact hRoot (root p hp hp2 (excl hp257) d) d
      · obtain ⟨r,hr,hrd⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
        exact hShift hr (shift p hp hp2 (excl hp257) r (sub hr) hrd) hrd
    · intro h
      rcases hin h with d | ⟨r,hr,rd⟩
      · exact d.mul_right _
      · exact (rd.trans (dvd_prod_of_mem (fun z : ℕ => z+1) hr)).mul_left C
  have hXdiv : X ∣ (2^a+1)*C*(∏p∈P,(p+1)) := mul_dvd_mul
    (dvd_mul_left C (2^a+1)) (prod_dvd_prod_of_subset T P (fun p : ℕ => p+1) sub)
  have hSimple (p : ℕ) (hp : p∈T) : ¬p^2∣X := by
    intro hd
    obtain ⟨pr,ne2,nez⟩ := hP p (sub hp)
    exact S_sq primeP core E pr ne2 (excl nez) ((by simpa only [pow_two] using hd : p*p∣X).trans hXdiv)
  have hgroup := grouped hX (fun p hp => hP p (sub hp)) supp hSimple
  have hC257 : ¬257∣C := by
    dsimp [C]
    rw [add_comm,Nat.dvd_add_right (dvd_pow_self 257 he.ne')]
    decide
  have hCmod : C%4=2 := by
    dsimp [C]
    rw [Nat.add_mod,Nat.pow_mod,show (257:ℕ)%4=1 by decide,one_pow]
    decide
  have hC2d : 2∣C := Nat.dvd_of_mod_eq_zero (by omega)
  have hC2 : C.factorization 2=1 := by
    have lo := (Nat.prime_two.dvd_iff_one_le_factorization hC).mp hC2d
    have hi : ¬2 ≤ C.factorization 2 := by
      intro h
      have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization hC).mpr h
      change 4∣C at h4
      omega
    omega
  let D := C/2
  have info : 2*D=C := Nat.mul_div_cancel' hC2d
  have Dodd : ¬2∣D := by
    intro h
    have h4 : 4∣C := info ▸ (Nat.mul_dvd_mul_left 2 h)
    omega
  have Dgt : 1<D := by
    have hp : 257 ≤ 257^e := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<257) (show 1≤e from he)
    change 2*D=1+257^e at info
    omega
  let q := D.minFac
  have qPrime : q.Prime := Nat.minFac_prime (by omega)
  have qD : q∣D := Nat.minFac_dvd D
  have qC : q∣C := info ▸ qD.mul_left 2
  have q2 : q≠2 := fun eq => Dodd (eq ▸ qD)
  have q257 : q≠257 := fun eq => hC257 (eq ▸ qC)
  have qT : q∈T := hRoot (root q qPrime q2 (excl q257) qC) qC
  have qLarge := repeated_seed_root_large qPrime q2 he32 qC
  have bp (h5 : 5∈T) (p : ℕ) (hp : p∈T) : p=5 ∨ p%3≠2 := by
    obtain ⟨pr,p2,_⟩ := hP p (sub hp)
    by_cases h : p%3=2
    · exact Or.inl (unique 3 Nat.prime_three (by decide) (by decide) p (sub hp) 5 (sub h5)
        (Nat.dvd_of_mod_eq_zero (by omega)) (by decide))
    · exact Or.inr h
  have Tlt : ∏p∈T,beta p < 2 :=
    (prod_le_prod_of_subset_of_one_le sub (fun p _ => beta_nonneg p)
      (fun p _ _ => beta_one_le p)).trans_lt (full_abundance (fun p hp => (hP p hp).1) E)
  have fac257 := congrArg (fun x : ℕ => x.factorization 257) E
  have hPprod : ∏p∈P,(p+1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hPlain : ∏p∈P,p ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hNo : 257∉P := fun hp => (hP 257 hp).2.2 rfl
  change ((2^a+1)*C*(∏p∈P,(p+1))).factorization 257 =
    (2^(a+1)*257^e*(∏p∈P,p)).factorization 257 at fac257
  rw [Nat.factorization_mul (by positivity : (2^a+1)*C ≠ 0) hPprod,Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2^a+1 ≠ 0) hC,Finsupp.add_apply,
    hSeed,Nat.factorization_eq_zero_of_not_dvd hC257,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (by positivity : 2^(a+1)*257^e ≠ 0) hPlain,Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2^(a+1) ≠ 0) (by positivity : 257^e ≠ 0),
    Finsupp.add_apply, fact_pow_apply Nat.prime_two, fact_pow_apply hz,
    fact_prod_primes (fun p hp => (hP p hp).1) 257,
    if_neg hNo] at fac257
  norm_num at fac257
  have hX2 : X.factorization 2=(∑p∈T,weight p)+1 := by
    dsimp only [X,weight]
    rw [Nat.factorization_mul hC hTprod,Finsupp.add_apply,hC2,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),add_comm]
  have hX257 : X.factorization 257=∑p∈T,(p+1).factorization 257 := by
    dsimp only [X]
    rw [Nat.factorization_mul hC hTprod,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hC257,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),zero_add]
  rw [hX2,hX257] at hgroup
  have exists_donor : ∃ p∈P, 257∣p+1 ∧ ¬fromRepeatedSeed P e p := by
    by_contra hnone
    have outside (p : ℕ) (hp : p∈P) (hpT : p∉T) : (p+1).factorization 257=0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun hd => hnone ⟨p,hp,hd,fun h => hpT (mem_filter.mpr ⟨hp,h⟩)⟩
    have sums : (∑p∈T,(p+1).factorization 257) = ∑p∈P,(p+1).factorization 257 :=
      sum_subset sub outside
    have val : (∑p∈T,(p+1).factorization 257)=e-1 := by omega
    rw [val] at hgroup
    exact core_component_too_small (fun p hp => primeP p (sub hp)) bp he qT qLarge Tlt hgroup
  refine ⟨exists_donor,?_⟩
  intro known
  change 35 ≤ ∑p∈P\T,(p+1).factorization 257
  by_contra! h
  let d := (∑p∈P\T,(p+1).factorization 257)+1
  have combined := Finset.sum_sdiff (s₁:=T) (s₂:=P) (f:=fun r : ℕ => (r+1).factorization 257) sub
  have dpos : 0<d := by dsimp [d]; omega
  have dmax : d≤35 := by dsimp [d]; omega
  have de : d≤e := by dsimp [d]; omega
  have val : (∑p∈T,(p+1).factorization 257)=e-d := by dsimp [d]; omega
  rw [val] at hgroup
  have start223 := known (by decide : 223∈({3,5,7,19,31,223}:Finset ℕ))
  have start7 := known (by decide : 7∈({3,5,7,19,31,223}:Finset ℕ))
  have start19 := known (by decide : 19∈({3,5,7,19,31,223}:Finset ℕ))
  have back7 : 7∈T ↔ 223∈T := by
    constructor
    · intro h7
      rcases hin h7 with seed | ⟨r,hr,hdiv⟩
      · have bad := repeated_seed_root_large (by norm_num : Nat.Prime 7) (by decide) he32 seed
        omega
      · have eq := unique 7 (by norm_num) (by decide) (by decide)
          r (sub hr) 223 start223 hdiv (by decide)
        exact eq ▸ hr
    · intro h223
      exact hShift h223 start7 (by decide)
  have back5 : 5∈T → 19∈T := by
    intro h5
    rcases hin h5 with seed | ⟨r,hr,hdiv⟩
    · have bad := repeated_seed_root_large (by norm_num : Nat.Prime 5) (by decide) he32 seed
      omega
    · have eq := unique 5 (by norm_num) (by decide) (by decide)
        r (sub hr) 19 start19 hdiv (by decide)
      exact eq ▸ hr
  exact low_support_contradiction (fun q hq => (hP q hq).1) sub E dpos dmax de hgroup known back7 back5

theorem requires_outside_donor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he32 : n.factorization 257%32=0)
    (hSeed : (2^(padicValNat 2 n)+1).factorization 257=1) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r∈({257}:Finset ℕ))
    ∃ p∈P, 257∣p+1 ∧ ¬fromRepeatedSeed P (n.factorization 257) p := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hsimple
  have hzpf : 257∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he := hz.factorization_pos_of_dvd hn.2.ne' hzn
  have prs (p : ℕ) (hp : p∈(n.primeFactors.erase 2).filter (fun r => ¬ r∈({257}:Finset ℕ))) :
      p.Prime ∧ p≠2 ∧ p≠257 := ⟨(hP p hp).1,(hP p hp).2,
        fun h => (mem_filter.mp hp).2 (mem_singleton.mpr h)⟩
  exact (balance_requires_outside prs E he he32 hSeed).1

end Erdos1052DonorBudget

/- Every simple prime can be traced to one of the two seed factors. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

namespace Erdos1052DonorBudget

def fromBinarySeed (P : Finset ℕ) (a p : ℕ) : Prop :=
  ∃ q ∈ P, q ∣ 2^a+1 ∧
    Relation.ReflTransGen (fun r s => r ∈ P ∧ s ∈ P ∧ s ∣ r+1) q p

private theorem has_seed {P : Finset ℕ} {a e : ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) =
      2^(a+1)*257^e*(∏p∈P,p)) :
    ∀ p∈P, fromBinarySeed P a p ∨ fromRepeatedSeed P e p := by
  classical
  intro p hp
  by_contra hbad
  let V := P.filter (fun r => ¬(fromBinarySeed P a r ∨ fromRepeatedSeed P e r))
  have hne : V.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp,hbad⟩⟩
  let r := V.max' hne
  have hrV : r∈V := Finset.max'_mem V hne
  obtain ⟨hr,hrbad⟩ := Finset.mem_filter.mp hrV
  obtain ⟨pr,r2⟩ := hP r hr
  have hd := (Finset.dvd_prod_of_mem (fun x : ℕ => x) hr).mul_left (2^(a+1)*257^e)
  rw [← E] at hd
  apply hrbad
  rcases pr.dvd_mul.mp hd with hc | hprod
  · rcases pr.dvd_mul.mp hc with ha | he
    · exact Or.inl ⟨r,hr,ha,Relation.ReflTransGen.refl⟩
    · exact Or.inr ⟨r,hr,he,Relation.ReflTransGen.refl⟩
  · obtain ⟨q,hq,d⟩ := (pr.prime.dvd_finsetProd_iff _).mp hprod
    have hlarge := two_mul_le pr r2 (hP q hq).1 (hP q hq).2 d
    have hlt : r<q := by have := pr.two_le; omega
    have hqgood : fromBinarySeed P a q ∨ fromRepeatedSeed P e q := by
      by_contra hnot
      have hqV : q∈V := Finset.mem_filter.mpr ⟨hq,hnot⟩
      exact (not_le_of_gt hlt) (V.le_max' q hqV)
    rcases hqgood with h | h
    · obtain ⟨t,ht,tseed,path⟩ := h
      exact Or.inl ⟨t,ht,tseed,path.tail ⟨hq,hr,d⟩⟩
    · obtain ⟨t,ht,tseed,path⟩ := h
      exact Or.inr ⟨t,ht,tseed,path.tail ⟨hq,hr,d⟩⟩


theorem requires_binary_donor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he32 : n.factorization 257%32=0)
    (hSeed : (2^(padicValNat 2 n)+1).factorization 257=1) :
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r∈({257}:Finset ℕ))
    ∃ p∈P, 257∣p+1 ∧ fromBinarySeed P a p ∧ ¬fromRepeatedSeed P e p := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hsimple
  have hzpf : 257∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨p,hp,hp257,houtside⟩ := requires_outside_donor hn hsimple he32 hSeed
  exact ⟨p,hp,hp257,(has_seed hP E p hp).resolve_right houtside,houtside⟩

end Erdos1052DonorBudget

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

namespace Erdos1052DonorBudget

private theorem seed_check_prime : Nat.Prime 346637541139803649 := by
  refine lucas_primality _ (17 : ZMod 346637541139803649)
    (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 346637541139803649 - 1 =
      [2^9, 3^2, 7^1, 107^1, 257^1, 3221^1, 121327^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
      reduce_mod_char
      decide

/-
The fact that the binary seed has exactly one factor of 257 in this
residue class is already used by @lewiszou's registered reduction.
This shorter verification uses a single successor-square obstruction.
https://github.com/lefttosolve2/open-math-agents/commit/bc11e83b9796f4ba127a6cc5d1d0c01032cf87cb
-/
private theorem binary_seed_valuation {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) =
      2^(a+1)*257^e*(∏p∈P,p)) (ha : a%16=8) :
    (2^a+1).factorization 257 = 1 := by
  have hz : Nat.Prime 257 := by norm_num
  have hCore (p : ℕ) (hp : p.Prime) (hd : p∣257^e) : p∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp hz).mp (hp.dvd_of_dvd_pow hd))
  obtain ⟨_,root,_,_,_,square,_,_⟩ := facts hP hCore E
  have haFree : ¬257∣a := by
    rintro ⟨k,hk⟩
    have hkmod : k%16=8 := by
      simpa only [hk,Nat.mul_mod 257 k 16,show 257%16=1 by decide,one_mul,Nat.mod_mod] using ha
    have form : a=4112*(k/16)+2056 := by omega
    have face : a%(2*2056)=2056 := by rw [form]; omega
    have hsource : 1+2^2056 ∣ 2^a+1 := by
      simpa only [add_comm (2^a) 1] using one_add_pow_dvd_of_odd_mul (z:=2) face
    have hs : 346637541139803649 ∣ 1+2^2056 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      reduce_mod_char
    have hm := root _ seed_check_prime (by decide) (by decide) (hs.trans hsource)
    exact square 5 (by norm_num) (by decide) (by decide) _ hm (by decide)
  let m := a/8
  have ma : a=8*m := by dsimp [m]; omega
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hmFree : ¬257∣m := fun h => haFree (ma ▸ h.mul_left 8)
  letI : Fact (Nat.Prime 257) := ⟨hz⟩
  have vl := padicValNat.pow_add_pow (p:=257) (x:=256) (y:=1)
    (by decide) (by decide) (by decide) hm
  have ae : 2^a+1=256^m+1^m := by rw [ma,pow_mul,one_pow]; rfl
  rw [Nat.factorization_def _ hz, ae, vl, show 256+1=257 by decide,
    padicValNat.self (by decide), padicValNat.eq_zero_of_not_dvd hmFree, add_zero]

/-- In H3, a simple supplier of 257 descends from the binary seed. -/
theorem registered_requires_binary_donor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he32 : n.factorization 257%32=0) (ha : padicValNat 2 n%16=8) :
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r∈({257}:Finset ℕ))
    ∃ p∈P, 257∣p+1 ∧ fromBinarySeed P a p ∧ ¬fromRepeatedSeed P e p := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated hn.2.ne' hsimple
  have hzpf : 257∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact requires_binary_donor hn hsimple he32 (binary_seed_valuation hP E ha)

end Erdos1052DonorBudget

namespace Erdos1052DonorBudget

theorem registered_requires_35_factors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he32 : n.factorization 257%32=0) (ha : padicValNat 2 n%16=8)
    (known : ({3,5,7,19,31,223}:Finset ℕ)⊆n.primeFactors) :
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r∈({257}:Finset ℕ))
    35 ≤ ∑ p∈P\repeatedDescendants P e, (p+1).factorization 257 := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated hn.2.ne' hsimple
  have hzpf : 257∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he := hz.factorization_pos_of_dvd hn.2.ne' hzn
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({257}:Finset ℕ))
  have prs (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p≠257 :=
    ⟨(hP p hp).1,(hP p hp).2,fun h => (mem_filter.mp hp).2 (mem_singleton.mpr h)⟩
  have hsix : ({3,5,7,19,31,223}:Finset ℕ)⊆P := by
    intro p hp
    have test : ∀ q∈({3,5,7,19,31,223}:Finset ℕ), q≠2 ∧ q≠257 := by decide
    obtain ⟨h2,hz⟩ := test p hp
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨h2,known hp⟩,fun h => hz (mem_singleton.mp h)⟩
  exact (balance_requires_outside prs E he he32 (binary_seed_valuation hP E ha)).2 hsix

end Erdos1052DonorBudget
