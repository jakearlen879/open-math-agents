import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R1
import Mathlib

/-! The small allocation range in the 1783-present branch is empty. The three certificates below force 991, identify index 44, and rule out its regional Euler product. -/

/-
# Split the 19-present branch by the sources of the repeated prime

The forced small support is separated from the asymptotic argument.
After it is established, the 607 case requires at least 177 factors of
257 from the binary-seed side. With 991 present, the only smaller possible
allocation has 43 such factors and fixed ancestry for three support groups.

The support-forcing problem is based on @jakubkrcmar's note #203182.
The grouped-product calculation and finite comparisons are recorded in
notes #242618, #244680 and #246053.
-/

open Finset

namespace Erdos1052AllocationWindow

private def beta (p : ℕ) : ℚ := 1 + 1/p
private def weight (p : ℕ) : ℕ := (p+1).factorization 2
private theorem beta_nonneg (p : ℕ) : (0:ℚ) ≤ beta p := by
  unfold beta
  positivity

end Erdos1052AllocationWindow

/-
The finite descendant set construction adapts BinarySourceComponent.component_set
from lefttosolve2/open-math-agents, proof of the repeated-3 branch. The
new argument bounds the abundance of the repeated-257 component.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

namespace Erdos1052AllocationWindow

private def fromRepeatedSeed (P : Finset ℕ) (e p : ℕ) : Prop :=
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

end Erdos1052AllocationWindow

namespace Erdos1052AllocationWindow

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

end Erdos1052AllocationWindow

namespace Erdos1052SmallDyadicCharge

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
private theorem charge {B : ℚ} {d e u : ℕ} (hd : 0<d) (hdmax : d≤177) (hde : d≤e)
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

end Erdos1052SmallDyadicCharge

namespace Erdos1052AllocationWindow

private theorem balance_ratio {T : Finset ℕ} {c d : ℕ} (hp : ∀p∈T,p.Prime)
    (h : c*(∏p∈T,(p+1)) = d*(∏p∈T,p)) :
    (c:ℚ)*(∏p∈T,beta p) = (d:ℚ) := by
  have hn : ∏p∈T,(p:ℚ) ≠0 :=
    Finset.prod_ne_zero_iff.mpr fun p hin => by exact_mod_cast (hp p hin).ne_zero
  rw [product_ratio hp, ←mul_div_assoc, div_eq_iff hn]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_prod]
    using congrArg (fun z : ℕ => (z:ℚ)) h

end Erdos1052AllocationWindow

/- Exact finite abundance comparisons for the three fixed support groups. -/

namespace Erdos1052ChargeWindow

private def rho : ℚ := 257/256

private inductive Mode where
  | six
  | with607
  | with991

private def group0 : Mode → ℚ
  | .with607 => 1024/607
  | _ => 32/19

private def group2 : Mode → ℚ
  | .with991 => 1024/991
  | _ => 32/31

private def mass (mode : Mode) (a b c : Bool) : ℚ :=
  (if a then group0 mode else 1) * (if b then (256/223 : ℚ) else 1) *
    (if c then group2 mode else 1)

private theorem lower_index {d k : ℕ} {L : ℚ} (hL : L<rho^d)
    (hk : rho^(k-1)≤L) : k≤d := by
  by_contra! h
  have bound : d≤k-1 := by omega
  have hm := pow_le_pow_right₀ (by norm_num [rho] : 1≤rho) bound
  exact (not_lt_of_ge (hm.trans hk)) hL

private theorem upper_index {d k : ℕ} {R : ℚ} (hR : R*rho^d≤2) (hn : 0≤R)
    (hk : 2<R*rho^k) : d<k := by
  by_contra! h
  have hm := pow_le_pow_right₀ (by norm_num [rho] : 1≤rho) h
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hm hn).trans hR)) hk

set_option maxHeartbeats 4500000 in
private theorem classify {d : ℕ} (mode : Mode) (a b c : Bool) (hpos : 0<d) (hmax : d≤177)
    (left : mass mode a b c < rho^d)
    (right : mass mode (!a) (!b) (!c)*rho^d ≤ 2) :
    match mode with
    | .six =>
        (d=44 ∧ a=false ∧ b=true ∧ c=true) ∨
        (d=134 ∧ a=true ∧ b=false ∧ c=false) ∨
        (d=142 ∧ a=true ∧ b=false ∧ c=true)
    | .with607 => False
    | .with991 => d=44 ∧ a=false ∧ b=true ∧ c=true := by
  cases mode <;> cases a <;> cases b <;> cases c
  · -- six, binary-side groups false false false
    have lo : 1 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 1 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- six, binary-side groups false false true
    have lo : 9 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 9 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- six, binary-side groups false true false
    have lo : 36 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 36 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- six, binary-side groups false true true
    have lo : 44 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 45 := upper_index right (by decide +kernel) (by decide +kernel)
    simp [show d = 44 by omega]
  · -- six, binary-side groups true false false
    have lo : 134 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 135 := upper_index right (by decide +kernel) (by decide +kernel)
    simp [show d = 134 by omega]
  · -- six, binary-side groups true false true
    have lo : 142 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 143 := upper_index right (by decide +kernel) (by decide +kernel)
    simp [show d = 142 by omega]
  · -- six, binary-side groups true true false
    have lo : 170 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 170 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- six, binary-side groups true true true
    have lo : 178 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 178 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups false false false
    have lo : 1 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 1 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups false false true
    have lo : 9 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 9 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups false true false
    have lo : 36 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 36 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups false true true
    have lo : 44 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 44 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups true false false
    have lo : 135 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 135 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups true false true
    have lo : 143 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 143 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups true true false
    have lo : 170 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 170 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups true true true
    have lo : 178 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 178 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with991, binary-side groups false false false
    have lo : 1 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 1 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with991, binary-side groups false false true
    have lo : 9 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 9 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with991, binary-side groups false true false
    have lo : 36 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 36 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with991, binary-side groups false true true
    have lo : 44 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 45 := upper_index right (by decide +kernel) (by decide +kernel)
    simp [show d = 44 by omega]
  · -- with991, binary-side groups true false false
    have lo : 134 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 134 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with991, binary-side groups true false true
    have lo : 143 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 143 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with991, binary-side groups true true false
    have lo : 170 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 170 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with991, binary-side groups true true true
    have lo : 178 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 178 := upper_index right (by decide +kernel) (by decide +kernel)
    omega

end Erdos1052ChargeWindow

namespace Erdos1052AllocationWindow

open Erdos1052ChargeWindow (Mode rho mass group0 group2)

private def firstGroup : Mode → Finset ℕ
  | .with607 => {3,5,19,607}
  | _ => {3,5,19}

private def middleGroup : Finset ℕ := {7,223}

private def lastGroup : Mode → Finset ℕ
  | .with991 => {31,991}
  | _ => {31}

private theorem selected_mass_le (mode : Mode) (a b c : Bool) {S : Finset ℕ}
    (hA : a=true → firstGroup mode ⊆ S) (hB : b=true → middleGroup ⊆ S)
    (hC : c=true → lastGroup mode ⊆ S) :
    mass mode a b c ≤ ∏ p∈S,beta p := by
  classical
  let A : Finset ℕ := if a then firstGroup mode else ∅
  let B : Finset ℕ := if b then middleGroup else ∅
  let C : Finset ℕ := if c then lastGroup mode else ∅
  have select_sub (b : Bool) (G : Finset ℕ) : (if b then G else ∅) ⊆ G := by
    cases b <;> simp
  have select_target (b : Bool) (G : Finset ℕ) (h : b=true → G⊆S) :
      (if b then G else ∅) ⊆ S := by
    cases b
    · simp
    · simpa using h rfl
  have subA : A ⊆ firstGroup mode := select_sub a _
  have subB : B ⊆ middleGroup := select_sub b _
  have subC : C ⊆ lastGroup mode := select_sub c _
  have full : A∪B∪C⊆S := union_subset
    (union_subset (select_target a _ hA) (select_target b _ hB)) (select_target c _ hC)
  have dAB : Disjoint (firstGroup mode) middleGroup := by cases mode <;> decide
  have dAC : Disjoint (firstGroup mode) (lastGroup mode) := by cases mode <;> decide
  have dBC : Disjoint middleGroup (lastGroup mode) := by cases mode <;> decide
  have d : Disjoint (A∪B) C := Finset.disjoint_union_left.mpr
    ⟨dAC.mono subA subC,dBC.mono subB subC⟩
  have g0 : ∏ p∈firstGroup mode,beta p = group0 mode := by cases mode <;> decide +kernel
  have g1 : ∏ p∈middleGroup,beta p = (256/223:ℚ) := by decide +kernel
  have g2 : ∏ p∈lastGroup mode,beta p = group2 mode := by cases mode <;> decide +kernel
  have vA : ∏ p∈A,beta p = if a then group0 mode else 1 := by cases a <;> simp [A,g0]
  have vB : ∏ p∈B,beta p = if b then (256/223:ℚ) else 1 := by cases b <;> simp [B,g1]
  have vC : ∏ p∈C,beta p = if c then group2 mode else 1 := by cases c <;> simp [C,g2]
  have h := prod_le_prod_of_subset_of_one_le full (fun p _ => beta_nonneg p)
    (fun p _ _ => beta_one_le p)
  rw [prod_union d,prod_union (dAB.mono subA subB),vA,vB,vC] at h
  exact h

private def modeExtra (mode : Mode) (P : Finset ℕ) : Prop :=
  match mode with
  | .six => True
  | .with607 => 607∈P
  | .with991 => 991∈P

private theorem selected_groups {P T : Finset ℕ} (mode : Mode)
    (sub : T⊆P)
    (known : ({3,5,7,19,31,223}:Finset ℕ)⊆P)
    (extra : modeExtra mode P)
    (edge : ∀ p∈P, ∀ q∈P, q<193 → q∣p+1 → (q∈T ↔ p∈T)) :
    let a := decide (3∉T)
    let b := decide (7∉T)
    let c := decide (31∉T)
    mass mode a b c ≤ ∏ p∈P\T,beta p ∧
      mass mode (!a) (!b) (!c) ≤ ∏ p∈T,beta p := by
  classical
  let U := P\T
  have h3 := known (by decide : 3∈({3,5,7,19,31,223}:Finset ℕ))
  have h5 := known (by decide : 5∈({3,5,7,19,31,223}:Finset ℕ))
  have h7 := known (by decide : 7∈({3,5,7,19,31,223}:Finset ℕ))
  have h19 := known (by decide : 19∈({3,5,7,19,31,223}:Finset ℕ))
  have h31 := known (by decide : 31∈({3,5,7,19,31,223}:Finset ℕ))
  have h223 := known (by decide : 223∈({3,5,7,19,31,223}:Finset ℕ))
  have e35 := edge 5 h5 3 h3 (by decide) (by decide)
  have e519 := edge 19 h19 5 h5 (by decide) (by decide)
  have e7223 := edge 223 h223 7 h7 (by decide) (by decide)
  have data0 : ∀p∈firstGroup mode, p∈P ∧ (p∈T ↔ 3∈T) := by
    intro p hp
    cases mode
    · simp only [firstGroup,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact ⟨h3,Iff.rfl⟩
      · exact ⟨h5,e35.symm⟩
      · exact ⟨h19,e519.symm.trans e35.symm⟩
    · simp only [firstGroup,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl
      · exact ⟨h3,Iff.rfl⟩
      · exact ⟨h5,e35.symm⟩
      · exact ⟨h19,e519.symm.trans e35.symm⟩
      · exact ⟨extra,(edge 607 extra 19 h19 (by decide) (by decide)).symm.trans
          (e519.symm.trans e35.symm)⟩
    · simp only [firstGroup,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact ⟨h3,Iff.rfl⟩
      · exact ⟨h5,e35.symm⟩
      · exact ⟨h19,e519.symm.trans e35.symm⟩
  have data1 : ∀p∈middleGroup, p∈P ∧ (p∈T ↔ 7∈T) := by
    intro p hp
    simp only [middleGroup,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact ⟨h7,Iff.rfl⟩
    · exact ⟨h223,e7223.symm⟩
  have data2 : ∀p∈lastGroup mode, p∈P ∧ (p∈T ↔ 31∈T) := by
    intro p hp
    cases mode
    · simp only [lastGroup,mem_singleton] at hp
      subst p
      exact ⟨h31,Iff.rfl⟩
    · simp only [lastGroup,mem_singleton] at hp
      subst p
      exact ⟨h31,Iff.rfl⟩
    · simp only [lastGroup,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact ⟨h31,Iff.rfl⟩
      · exact ⟨extra,(edge 991 extra 31 h31 (by decide) (by decide)).symm⟩
  have outside {K : Finset ℕ} {p : ℕ} (data : ∀q∈K, q∈P ∧ (q∈T ↔ p∈T))
      (h : decide (p∉T)=true) : K⊆U := by
    intro q hq
    obtain ⟨hP,hT⟩ := data q hq
    exact mem_sdiff.mpr ⟨hP,fun hqT => (of_decide_eq_true h) (hT.mp hqT)⟩
  have inside {K : Finset ℕ} {p : ℕ} (data : ∀q∈K, q∈P ∧ (q∈T ↔ p∈T))
      (h : (!decide (p∉T))=true) : K⊆T := by
    have hp : p∈T := by
      by_contra hn
      simp [decide_eq_true hn] at h
    exact fun q hq => (data q hq).2.mpr hp
  exact ⟨selected_mass_le mode _ _ _ (outside data0) (outside data1) (outside data2),
    selected_mass_le mode _ _ _ (inside data0) (inside data1) (inside data2)⟩

end Erdos1052AllocationWindow

namespace Erdos1052AllocationWindow
open Erdos1052ChargeWindow (Mode rho mass)

set_option maxHeartbeats 3000000 in
private theorem component_window {P T : Finset ℕ} {a e d : ℕ}
    (hP : ∀p∈P,p.Prime) (sub : T⊆P)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) =
      2^(a+1)*257^e*(∏p∈P,p))
    (hd : 0<d) (hdmax : d≤177) (hde : d≤e)
    (ET : (1+257^e)*(∏p∈T,(p+1)) =
      2^((∑p∈T,weight p)+1)*257^(e-d)*(∏p∈T,p)) :
    ((∏p∈P\T,beta p) < rho^d) ∧ ((∏p∈T,beta p)*rho^d ≤ 2) := by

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
    Erdos1052SmallDyadicCharge.charge hd hdmax hde hB1 hB2 part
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
  refine ⟨Flt,?_⟩
  have hprod : B*J*M ≤ 2*K*M := by nlinarith only [partFixed,hB1]
  have hcancel : B*J ≤ 2*K := (mul_le_mul_iff_left₀ hM).mp hprod
  rw [rho, div_pow, ← mul_div_assoc, div_le_iff₀ hK]
  exact hcancel

end Erdos1052AllocationWindow

namespace Erdos1052AllocationWindow

private noncomputable def repeatedDescendants (P : Finset ℕ) (e : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fromRepeatedSeed P e)

open Erdos1052ChargeWindow (Mode rho mass)

private def BinaryAllocation (P : Finset ℕ) (e : ℕ) : Prop :=
  let T := repeatedDescendants P e
  let d := 1 + ∑ p∈P\T, (p+1).factorization 257
  (d≤177 → d=44 ∨ d=134 ∨ d=142) ∧
  (607∈P → 178≤d) ∧
  (991∈P → d≤177 → d=44 ∧ 3∈T ∧ 7∉T ∧ 31∉T)

set_option maxRecDepth 768 in
private theorem balance_allocation {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) =
      2^(a+1)*257^e*(∏p∈P,p))
    (he : 0<e) (he32 : e%32=0)
    (hSeed : (2^a+1).factorization 257=1)
    (known : ({3,5,7,19,31,223}:Finset ℕ)⊆P) : BinaryAllocation P e := by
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
  let d := 1 + ∑ p∈P\T,(p+1).factorization 257
  have combined := Finset.sum_sdiff (s₁:=T) (s₂:=P) (f:=fun r : ℕ => (r+1).factorization 257) sub
  have dpos : 0<d := by dsimp [d]; omega
  have de : d≤e := by dsimp [d]; omega
  have val : (∑p∈T,(p+1).factorization 257)=e-d := by dsimp [d]; omega
  rw [val] at hgroup
  have connected (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P) (hsmall : q<193)
      (hd : q∣p+1) : q∈T ↔ p∈T := by
    constructor
    · intro hqT
      rcases hin hqT with hseed | ⟨r,hr,hdiv⟩
      · have bad := repeated_seed_root_large (hP q hq).1 (hP q hq).2.1 he32 hseed
        omega
      · have eq := unique q (hP q hq).1 (hP q hq).2.1 (excl (hP q hq).2.2)
          r (sub hr) p hp hdiv hd
        exact eq ▸ hr
    · intro hpT
      exact hShift hpT hq hd
  let aSide := decide (3∉T)
  let bSide := decide (7∉T)
  let cSide := decide (31∉T)
  have consider (mode : Mode) (extra : modeExtra mode P) (hmax : d≤177) :=
    let bounds := component_window (fun p hp => (hP p hp).1) sub E dpos hmax de hgroup
    let groupBounds := selected_groups mode sub known extra connected
    Erdos1052ChargeWindow.classify mode aSide bSide cSide dpos hmax
      (groupBounds.1.trans_lt bounds.1) ((mul_le_mul_of_nonneg_right groupBounds.2
        (pow_nonneg (by norm_num [rho]) d)).trans bounds.2)
  change (d≤177 → d=44 ∨ d=134 ∨ d=142) ∧
    (607∈P → 178≤d) ∧ (991∈P → d≤177 → d=44 ∧ 3∈T ∧ 7∉T ∧ 31∉T)
  refine ⟨?_,?_,?_⟩
  · intro hmax
    rcases consider .six trivial hmax with ca|cb|cc
    · exact Or.inl ca.1
    · exact Or.inr (Or.inl cb.1)
    · exact Or.inr (Or.inr cc.1)
  · intro h607
    by_contra! h
    exact consider .with607 h607 (by omega)
  · intro h991 hmax
    obtain ⟨d44,a0,b1,c1⟩ := consider .with991 h991 hmax
    have h3 : 3∈T := by
      by_contra hn
      change decide (3∉T)=false at a0
      exact (by decide : true ≠ false) ((decide_eq_true hn).symm.trans a0)
    exact ⟨d44,h3,of_decide_eq_true b1,of_decide_eq_true c1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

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

end Erdos1052AllocationWindow

namespace Erdos1052AllocationWindow

private theorem registered_allocation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he32 : n.factorization 257%32=0) (ha : padicValNat 2 n%16=8)
    (known : ({3,5,7,19,31,223}:Finset ℕ)⊆n.primeFactors) :
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r∈({257}:Finset ℕ))
    BinaryAllocation P e := by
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
  exact balance_allocation prs E he he32 (binary_seed_valuation hP E ha) hsix

end Erdos1052AllocationWindow


/- Residual path estimates for forcing 607 or 991 in the 19-present branch. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_step facts exists_child path_bound two_mul_le tail_bound zleaf_bound)

namespace Erdos1052SupportForcing

private def ratio (q : ℕ) : ℚ := ((q : ℚ)+1)/((q : ℚ)-1)

private def free (K : Finset ℕ) : Finset ℕ :=
  K.filter fun r => ∀ p∈K, ¬ r∣p+1

private theorem core257 {e : ℕ} (p : ℕ) (hp : p.Prime) (hd : p∣257^e) :
    p∈({257}:Finset ℕ) :=
  mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : (257:ℕ).Prime)).mp
    (hp.dvd_of_dvd_pow hd))

private theorem residual_paths {a e : ℕ} {P K : Finset ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) :
    ∃ L ⊆ P\K,
      (∀ q∈L, ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈insert 257 K) ∧
      (∏p∈P\K, (1+1/(p:ℚ))) ≤ ∏q∈L,ratio q := by
  classical
  let Q := P\K
  let N := insert 257 K
  obtain ⟨shift,_,unique,_,_,_,_,_⟩ := facts hP core257 E
  obtain ⟨g,hg⟩ := exists_child N
  have fromQ {p : ℕ} (hp : p∈Q) : p∈P := (mem_sdiff.mp hp).1
  have good {p : ℕ} (hp : g p ≠ 1) :
      (g p).Prime ∧ g p≠2 ∧ g p≠257 ∧ g p∉K := by
    obtain ⟨pr,h2,hn⟩ := (hg p).2.2.1 hp
    exact ⟨pr,h2,fun h => hn (h ▸ mem_insert_self ..),fun h => hn (mem_insert_of_mem h)⟩
  have closed {p : ℕ} (hp : p∈Q) (hg1 : g p ≠ 1) : g p∈Q := by
    obtain ⟨pr,h2,hz,hK⟩ := good hg1
    exact mem_sdiff.mpr ⟨shift _ pr h2 (by simpa using hz) p (fromQ hp) (hg p).1,hK⟩
  have gpPrime {p : ℕ} (hp : g p∈Q) : (g p).Prime := (hP _ (fromQ hp)).1
  have gpInfo {p : ℕ} (hp : g p∈Q) := good ((gpPrime hp).ne_one)
  let L := Q.filter (fun q => g q∉Q)
  refine ⟨L,filter_subset _ _,?_,?_⟩
  · intro q hq r hr hr2 hd
    obtain ⟨hqQ,hgq⟩ := mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h r hr hr2 hd
    · exact False.elim (hgq (closed hqQ h))
  · apply path_bound g ratio Q.card Q rfl
    · exact fun p hp => (hP p (fromQ hp)).1.pos
    · intro p hp hgp
      have hi := gpInfo hgp
      have ht := two_mul_le hi.1 hi.2.1 (hP p (fromQ hp)).1 (hP p (fromQ hp)).2 (hg p).1
      have h2 := hi.1.two_le
      omega
    · intro p hp q hq hgp heq
      have hi := gpInfo hgp
      exact unique _ hi.1 hi.2.1 (by simpa using hi.2.2.1) p (fromQ hp) q (fromQ hq)
        (hg p).1 (heq ▸ (hg q).1)
    · intro p hp
      have h2 : (2:ℚ)≤p := by exact_mod_cast (hP p (fromQ hp)).1.two_le
      unfold ratio
      have p0 : (0:ℚ)<p := by linarith
      calc
        1 + 1/(p:ℚ) = ((p:ℚ)+1)/p := by rw [add_div,div_self p0.ne']
        _ ≤ _ := (div_le_div_iff₀ p0 (by linarith : 0<(p:ℚ)-1)).mpr (by nlinarith)
    · intro p hp hgp
      have hi := gpInfo hgp
      exact B_step hi.1.two_le (two_mul_le hi.1 hi.2.1 (hP p (fromQ hp)).1
        (hP p (fromQ hp)).2 (hg p).1)

private theorem residual_leaf_factor {a e q : ℕ} {P K : Finset ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2) (hKP : K⊆P) (hq : q∈P\K)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p))
    (hL : ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈insert 257 K) :
    ∃ b j : ℕ, 1≤b ∧ ∃ S ⊆ free K,
      (∀ r∈S,r∣q+1) ∧ q+1=2^b*257^j*(∏r∈S,r) := by
  classical
  obtain ⟨_,_,unique,_,_,square,_,_⟩ := facts hP core257 E
  let A := (q+1).primeFactors
  let S := (A.erase 2).erase 257
  let b := (q+1).factorization 2
  let j := (q+1).factorization 257
  have kn := (mem_sdiff.mp hq).2
  have qp := (mem_sdiff.mp hq).1
  have qnz : q+1≠0 := Nat.succ_ne_zero q
  have twoD : 2∣q+1 := by
    apply Nat.dvd_of_mod_eq_zero
    have hOdd := Nat.odd_iff.mp ((hP q qp).1.odd_of_ne_two (hP q qp).2)
    omega
  have bpos : 1≤b := Nat.prime_two.factorization_pos_of_dvd qnz twoD
  have factsS {r : ℕ} (hr : r∈S) : r.Prime ∧ r≠2 ∧ r≠257 ∧ r∣q+1 := by
    obtain ⟨h257,hafter⟩ := mem_erase.mp hr
    obtain ⟨h2,hprime⟩ := mem_erase.mp hafter
    have spec := Nat.mem_primeFactors.mp hprime
    exact ⟨spec.1,h2,h257,spec.2.1⟩
  refine ⟨b,j,bpos,S,?_,fun r hr => (factsS hr).2.2.2,?_⟩
  · intro r hr
    obtain ⟨pr,h2,hz,hd⟩ := factsS hr
    have rK := (mem_insert.mp (hL r pr h2 hd)).resolve_left hz
    refine mem_filter.mpr ⟨rK,?_⟩
    intro t ht td
    have equal := unique r pr h2 (by simpa using hz) q qp t (hKP ht) hd td
    exact kn (equal.symm ▸ ht)
  · have expand : (∏ p∈A,p^(q+1).factorization p)=q+1 := by
      simpa only [A, Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self qnz
    have twoMem : 2∈A := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,twoD,qnz⟩
    rw [← mul_prod_erase A _ twoMem] at expand
    have other : (∏ p∈S,p^(q+1).factorization p)=∏p∈S,p := by
      apply prod_congr rfl
      intro p hp
      obtain ⟨pr,h2,hz,hd⟩ := factsS hp
      have h1 := pr.factorization_pos_of_dvd qnz hd
      have h2le : ¬2≤(q+1).factorization p := fun h =>
        square p pr h2 (by simpa using hz) q qp
          (by simpa only [pow_two] using (pr.pow_dvd_iff_le_factorization qnz).mpr h)
      rw [show (q+1).factorization p=1 by omega,pow_one]
    by_cases hzMem : 257∈A.erase 2
    · rw [← mul_prod_erase (A.erase 2) _ hzMem] at expand
      change 2^b*(257^j*(∏ p∈S,p^(q+1).factorization p))=q+1 at expand
      rw [other,←mul_assoc] at expand
      exact expand.symm
    · have hj : j=0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        exact hzMem (mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num,hd,qnz⟩⟩)
      have hS : (A.erase 2).erase 257 = A.erase 2 := erase_eq_of_notMem hzMem
      change 2^b*(∏p∈A.erase 2,p^(q+1).factorization p)=q+1 at expand
      rw [←hS,other] at expand
      simpa only [hj,pow_zero,mul_one] using expand.symm

private abbrev admissible (N q : ℕ) : Prop :=
  q.Prime ∧ q%3=1 ∧ N≤q ∧ q≠607 ∧ q≠991

/-- The numerical comparisons only need a sieve. In their tested ranges
every composite has a prime factor at most 400. -/
private abbrev sieved (N q : ℕ) : Prop :=
  q%3=1 ∧ N≤q ∧ q≠607 ∧ q≠991 ∧ (q≤400 ∨ Nat.Coprime q (Nat.factorial 400))

private theorem to_sieved {N q : ℕ} (hq : admissible N q) : sieved N q := by
  obtain ⟨pr,h3,hN,h607,h991⟩ := hq
  refine ⟨h3,hN,h607,h991,?_⟩
  by_cases h : q≤400
  · exact Or.inl h
  · exact Or.inr (pr.coprime_iff_not_dvd.mpr (fun hd => h (pr.dvd_factorial.mp hd)))

private theorem one_le_ratio {q : ℕ} (hq : 2≤q) : 1≤ratio q := by
  have hq' : (2:ℚ)≤q := by exact_mod_cast hq
  apply (le_div_iff₀ (by linarith : 0<(q:ℚ)-1)).mpr
  linarith

private theorem ratio_mono {p q : ℕ} (hp : 2≤p) (hpq : p≤q) : ratio q≤ratio p := by
  have hp' : (2:ℚ)≤p := by exact_mod_cast hp
  have hpq' : (p:ℚ)≤q := by exact_mod_cast hpq
  unfold ratio
  exact (div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) (by linarith : 0<(p:ℚ)-1)).mpr
    (by nlinarith)

private theorem small_leaf_certificate {N q b j : ℕ} {K S : Finset ℕ} {C : ℕ → Finset ℕ → Prop}
    (hb : 1≤b) (hq : q<65536) (hf : S⊆free K)
    (heq : q+1=2^b*257^j*(∏r∈S,r)) (ha : admissible N q)
    (cert : ∀ (u : Fin 17) (v : Fin 2), ∀ s∈(free K).powerset,
      1≤u.val → (2^u.val*257^v.val*(∏r∈s,r)-1)<65536 →
      sieved N (2^u.val*257^v.val*(∏r∈s,r)-1) →
      C (2^u.val*257^v.val*(∏r∈s,r)-1) s) :
    C q S := by
  have prodPos : 1≤∏r∈S,r := by
    have hd : 0<2^b*257^j*(∏r∈S,r) := by rw [←heq]; omega
    exact (Nat.pos_of_mul_pos_left hd)
  have hBase : 2^b*257^j ≤ q+1 := by
    rw [heq]
    simpa only [mul_one] using Nat.mul_le_mul_left (2^b*257^j) prodPos
  have b17 : b<17 := by
    by_contra! h
    have lo := Nat.pow_le_pow_right (by decide : 0<2) h
    have hi : 2^b ≤ 2^b*257^j := by
      simpa only [mul_one] using Nat.mul_le_mul_left (2^b) (show 1≤257^j from Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
    have total := (lo.trans hi).trans hBase
    norm_num at total
    omega
  have j2 : j<2 := by
    by_contra! h
    have lo := Nat.pow_le_pow_right (by decide : 0<257) h
    have hi : 257^j ≤ 2^b*257^j := by
      simpa only [one_mul] using Nat.mul_le_mul_right (257^j) (show 1≤2^b from Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
    have total := (lo.trans hi).trans hBase
    norm_num at total
    omega
  have equal : 2^b*257^j*(∏r∈S,r)-1=q := by omega
  exact equal ▸ cert ⟨b,b17⟩ ⟨j,j2⟩ S (mem_powerset.mpr hf) hb (equal.symm ▸ hq) (equal.symm ▸ to_sieved ha)

private theorem pure_fiber_bound {N u limit : ℕ} {L Small : Finset ℕ}
    (hV : 3≤2^(limit-1)*u) (hLimit : 1≤limit)
    (spec : ∀ p∈L, admissible N p)
    (hSmall : ∀ p∈Small, 2≤p)
    (fib : ∀ p∈L, ∃ b : ℕ, 1≤b ∧ p+1=2^b*u)
    (test : ∀ b : Fin limit, sieved N (2^b.val*u-1) → 2^b.val*u-1∈Small) :
    (∏ p∈L,ratio p) ≤
      (∏ p∈Small,ratio p)*((2^(limit-1)*u:ℕ):ℚ)/(((2^(limit-1)*u:ℕ):ℚ)-2) := by
  classical
  let quick (p : ℕ) : Prop := ∃ b : Fin limit, p+1=2^b.val*u
  let first := L.filter quick
  let tail := L.filter (fun p => ¬quick p)
  have included : first⊆Small := by
    intro p hp
    obtain ⟨inL,b,hb⟩ := mem_filter.mp hp
    have hEq : 2^b.val*u-1=p := by omega
    exact hEq ▸ test b (hEq.symm ▸ to_sieved (spec p inL))
  have hFirst := prod_le_prod_of_subset_of_one_le included
    (fun p hp => zero_le_one.trans (one_le_ratio ((spec p (mem_filter.mp hp).1).1.two_le)))
    (fun p hp _ => one_le_ratio (hSmall p hp))
  have stretch : ∀ p∈tail, ∃ b : ℕ, 1≤b ∧ p+1=2^b*(2^(limit-1)*u) := by
    intro p hp
    obtain ⟨b,hb,hEq⟩ := fib p (mem_filter.mp hp).1
    have hl : limit≤b := by
      by_contra! ht
      exact (mem_filter.mp hp).2 ⟨⟨b,ht⟩,hEq⟩
    refine ⟨b-(limit-1),by omega,?_⟩
    rw [←mul_assoc,←pow_add,show b-(limit-1)+(limit-1)=b by omega]
    exact hEq
  have hTail := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.fiber_bound hV tail stretch
  have firstNonneg : 0≤∏ p∈Small,ratio p :=
    prod_nonneg fun p hp => zero_le_one.trans (one_le_ratio (hSmall p hp))
  have tailNonneg : 0≤∏ p∈tail,ratio p :=
    prod_nonneg fun p hp => zero_le_one.trans
      (one_le_ratio ((spec p (mem_filter.mp hp).1).1.two_le))
  rw [←prod_filter_mul_prod_filter_not L quick ratio, mul_div_assoc]
  exact mul_le_mul hFirst hTail tailNonneg firstNonneg


private theorem mixed_bound {a e : ℕ} {P K L : Finset ℕ} {lower : ℕ → ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2) (hL : L⊆P)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p))
    (cert : ∀ q∈L, ∃ r∈free K, r.Prime ∧ r≠2 ∧ r≠257 ∧ r∣q+1 ∧ lower r≤q)
    (lowerPos : ∀ r∈free K, 2≤lower r) :
    (∏ q∈L,ratio q) ≤ ∏ r∈free K,ratio (lower r) := by
  classical
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts hP core257 E
  choose! owner hF ho h2 hz hd hb using cert
  have hInj : Set.InjOn owner L := by
    intro p hp q hq eq
    exact unique (owner p) (ho p hp) (h2 p hp) (by simpa using hz p hp) p (hL hp) q (hL hq)
      (hd p hp) (eq ▸ hd q hq)
  have imSub : L.image owner ⊆ free K := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact hF q hq
  calc
    (∏ q∈L,ratio q) ≤ ∏ q∈L,ratio (lower (owner q)) :=
      prod_le_prod (fun p hp => zero_le_one.trans (one_le_ratio (hP p (hL hp)).1.two_le))
        (fun q hq => ratio_mono (lowerPos _ (hF q hq)) (hb q hq))
    _ = ∏ r∈L.image owner,ratio (lower r) := (Finset.prod_image (f:=fun r => ratio (lower r)) hInj).symm
    _ ≤ ∏ r∈free K,ratio (lower r) :=
      prod_le_prod_of_subset_of_one_le imSub
        (fun r hr => zero_le_one.trans (one_le_ratio (lowerPos r (imSub hr))))
        (fun r hr _ => one_le_ratio (lowerPos r hr))

private def single257Leaves (N : ℕ) : Finset ℕ :=
  if 4112≤N then {16447} else {4111,16447}

private def pureCap (N : ℕ) : ℚ :=
  ((∏ q∈({8191,131071}:Finset ℕ),ratio q) * 131072 / 131070) *
    ((∏ q∈single257Leaves N,ratio q) * 131584 / 131582) *
    ((257:ℚ)^2 / ((257:ℚ)^2-3))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem pure_bound {N : ℕ} {L : Finset ℕ} (hN : 1784≤N)
    (adm : ∀ q∈L, admissible N q)
    (pure : ∀ q∈L, ∃ b j : ℕ, 1≤b ∧ q+1=2^b*257^j) :
    (∏ q∈L,ratio q) ≤ pureCap N := by
  classical
  choose! b j hb heq using pure
  let L0 := L.filter (fun q => j q=0)
  let LR := L.filter (fun q => j q≠0)
  let L1 := LR.filter (fun q => j q=1)
  let L2 := LR.filter (fun q => j q≠1)
  have hA {q : ℕ} (hq : q∈L) : admissible 1784 q :=
    ⟨(adm q hq).1,(adm q hq).2.1,hN.trans (adm q hq).2.2.1,(adm q hq).2.2.2⟩
  have c0 : (∏ q∈L0,ratio q) ≤ (∏ q∈({8191,131071}:Finset ℕ),ratio q)*131072/131070 := by
    have step := pure_fiber_bound (N:=1784) (u:=1) (limit:=18) (L:=L0)
      (Small:=({8191,131071}:Finset ℕ)) (by decide) (by decide)
      (fun q hq => hA (mem_filter.mp hq).1) (by decide)
      (fun q hq => by
        obtain ⟨hL,hj⟩ := mem_filter.mp hq
        exact ⟨b q,hb q hL,by simpa only [hj,pow_zero,mul_one] using heq q hL⟩)
      (by decide +kernel)
    norm_num at step ⊢
    exact step
  have c1 : (∏ q∈L1,ratio q) ≤ (∏ q∈single257Leaves N,ratio q)*131584/131582 := by
    have smallPos : ∀ q∈single257Leaves N, 2≤q := by
      unfold single257Leaves
      split <;> decide
    have smallTest : ∀ k : Fin 10, sieved N (2^k.val*257-1) → 2^k.val*257-1∈single257Leaves N := by
      intro k hk
      unfold single257Leaves
      split
      · rename_i hN'
        have h : sieved 4112 (2^k.val*257-1) :=
          ⟨hk.1,hN'.trans hk.2.1,hk.2.2⟩
        exact (by decide +kernel : ∀ v : Fin 10,
          sieved 4112 (2^v.val*257-1) → 2^v.val*257-1∈({16447}:Finset ℕ)) k h
      · have h : sieved 1784 (2^k.val*257-1) :=
          ⟨hk.1,hN.trans hk.2.1,hk.2.2⟩
        exact (by decide +kernel : ∀ v : Fin 10,
          sieved 1784 (2^v.val*257-1) → 2^v.val*257-1∈({4111,16447}:Finset ℕ)) k h
    have step := pure_fiber_bound (N:=N) (u:=257) (limit:=10) (L:=L1) (Small:=single257Leaves N)
      (by decide) (by decide) (fun q hq => adm q (mem_filter.mp (mem_filter.mp hq).1).1)
      smallPos (fun q hq => by
        have hL := (mem_filter.mp (mem_filter.mp hq).1).1
        exact ⟨b q,hb q hL,by simpa only [(mem_filter.mp hq).2,pow_one] using heq q hL⟩)
      smallTest
    norm_num at step ⊢
    exact step
  have c2 : (∏ q∈L2,ratio q) ≤ (257:ℚ)^2/((257:ℚ)^2-3) := by
    apply zleaf_bound (by decide) 2 (by decide) L2
    intro q hq
    obtain ⟨hLR,hj1⟩ := mem_filter.mp hq
    obtain ⟨hqL,hj0⟩ := mem_filter.mp hLR
    exact ⟨b q,j q,hb q hqL,by omega,heq q hqL⟩
  have nonnegative1 : 0≤∏ q∈L1,ratio q :=
    prod_nonneg fun q hq => zero_le_one.trans (one_le_ratio
      (adm q (mem_filter.mp (mem_filter.mp hq).1).1).1.two_le)
  have nonnegative2 : 0≤∏ q∈L2,ratio q :=
    prod_nonneg fun q hq => zero_le_one.trans (one_le_ratio
      (adm q (mem_filter.mp (mem_filter.mp hq).1).1).1.two_le)
  have cap0 : 0≤(∏ q∈({8191,131071}:Finset ℕ),ratio q)*131072/131070 := by norm_num [ratio]
  have cap1 : 0≤(∏ q∈single257Leaves N,ratio q)*131584/131582 :=
    nonnegative1.trans c1
  have partition0 : (∏ q∈L,ratio q)=(∏ q∈L0,ratio q)*(∏ q∈LR,ratio q) :=
    (prod_filter_mul_prod_filter_not L (fun q => j q=0) ratio).symm
  have partition1 : (∏ q∈LR,ratio q)=(∏ q∈L1,ratio q)*(∏ q∈L2,ratio q) :=
    (prod_filter_mul_prod_filter_not LR (fun q => j q=1) ratio).symm
  rw [partition0,partition1,←mul_assoc]
  exact mul_le_mul (mul_le_mul c0 c1 nonnegative1 cap0) c2 nonnegative2 (mul_nonneg cap0 cap1)


private theorem advance {a e N next : ℕ} {P K : Finset ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2) (hKP : K⊆P) (hnext : next≤65536)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p))
    (spec : ∀ q∈P\K, admissible N q)
    (cert : ∀ (u : Fin 17) (v : Fin 2), ∀ s∈(free K).powerset,
      1≤u.val → (2^u.val*257^v.val*(∏r∈s,r)-1)<65536 →
      sieved N (2^u.val*257^v.val*(∏r∈s,r)-1) →
      next≤(2^u.val*257^v.val*(∏r∈s,r)-1)) :
    ∀ p∈P\K, next≤p := by
  intro p hp
  by_contra! hlt
  let Q := P\K
  let hne : Q.Nonempty := ⟨p,hp⟩
  let q := Q.min' hne
  have hq : q∈Q := Q.min'_mem hne
  have qp := (mem_sdiff.mp hq).1
  have le := (Q.min'_le _ hp).trans_lt hlt
  have check q' (pr : Nat.Prime q') (h2 : q'≠2) (hd : q'∣q+1) :
      q'∈insert 257 K := by
    by_contra! hn
    have hz : q'≠257 := fun eq => hn (eq ▸ mem_insert_self ..)
    have hK : q'∉K := fun hk => hn (mem_insert_of_mem hk)
    obtain ⟨shift,_,_,_,_,_,_,_⟩ := facts hP core257 E
    have hq' : q'∈Q := mem_sdiff.mpr ⟨shift _ pr h2 (by simpa using hz) q qp hd,hK⟩
    have less := two_mul_le pr h2 (hP q qp).1 (hP q qp).2 hd
    have hle := Q.min'_le q' hq'
    have hpos := pr.two_le
    omega
  obtain ⟨b,j,hb,S,hS,_,eq⟩ := residual_leaf_factor hP hKP hq E check
  exact (not_le_of_gt le) (small_leaf_certificate hb (le.trans_le hnext) hS eq
    (spec q hq) (C:=fun q _ => next≤q) cert)

private def beta (p : ℕ) : ℚ := 1+1/(p:ℚ)
private def frontCap : ℚ := (1+1/(2:ℚ)^24)*(1+1/(257:ℚ)^32)

private theorem beta_nonneg (p : ℕ) : 0≤beta p := by unfold beta; positivity
private theorem beta_one_le (p : ℕ) : 1≤beta p := by
  unfold beta
  exact le_add_of_nonneg_right (by positivity)

private theorem exact_abundance {a e : ℕ} {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) :
    (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*(∏p∈P,beta p)=2 := by
  let A : ℚ := (2:ℚ)^a
  let Z : ℚ := (257:ℚ)^e
  have a0 : 0<A := by dsimp [A]; positivity
  have z0 : 0<Z := by dsimp [Z]; positivity
  have p0 : 0<∏ p∈P,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (hP p hp).pos
  have eq : (A+1)*(1+Z)*(∏ p∈P,((p:ℚ)+1)) = 2*A*Z*(∏ p∈P,(p:ℚ)) := by
    simpa only [A,Z,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_prod,pow_succ',mul_assoc] using congrArg (fun z : ℕ => (z:ℚ)) E
  have fact : ∏ p∈P,beta p = (∏ p∈P,((p:ℚ)+1))/(∏ p∈P,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have hpq : (0:ℚ)<p := by exact_mod_cast (hP p hp).pos
    unfold beta
    field_simp
  change (1+1/A)*(1+1/Z)*(∏p∈P,beta p)=2
  rw [fact]
  field_simp
  nlinarith only [eq]

private theorem residual_mod3 {a e : ℕ} {P K : Finset ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2) (hKP : K⊆P)
    (h3 : 3∈K) (h5 : 5∈K)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) :
    ∀ q∈P\K, q%3=1 := by
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts hP core257 E
  intro q hq
  obtain ⟨qp,qK⟩ := mem_sdiff.mp hq
  have hn3 : q≠3 := fun eq => qK (eq ▸ h3)
  have hn5 : q≠5 := fun eq => qK (eq ▸ h5)
  have hbad2 : q%3≠2 := by
    intro h
    have hd : 3∣q+1 := Nat.dvd_of_mod_eq_zero (by omega)
    exact hn5 (unique 3 (by decide) (by decide) (by decide) q qp 5 (hKP h5) hd (by decide))
  have hbad0 : q%3≠0 := by
    intro h
    exact hn3 (((Nat.prime_dvd_prime_iff_eq (by decide) (hP q qp).1).mp
      (Nat.dvd_of_mod_eq_zero h)).symm)
  omega

set_option maxRecDepth 768 in
private theorem close_state {a e N : ℕ} {P K : Finset ℕ} {lower : ℕ → ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2) (hKP : K⊆P)
    (hm : 24≤a) (he : 32≤e) (hN : 1784≤N)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p))
    (spec : ∀ q∈P\K, admissible N q)
    (lowPos : ∀ r∈free K, 2≤lower r ∧ lower r≤65536)
    (h257 : 257∉K)
    (cert : ∀ (u : Fin 17) (v : Fin 2), ∀ s∈(free K).powerset,
      1≤u.val → (2^u.val*257^v.val*(∏r∈s,r)-1)<65536 →
      sieved N (2^u.val*257^v.val*(∏r∈s,r)-1) →
      s.Nonempty → lower (s.sup id)≤(2^u.val*257^v.val*(∏r∈s,r)-1))
    (hbound : frontCap * (∏ p∈K,beta p) * (pureCap N*(∏ r∈free K,ratio (lower r))) < 2) :
    False := by
  classical
  obtain ⟨L,hL,hLeaf,paths⟩ := residual_paths hP E
  let Lpure := L.filter (fun q => ¬∃r∈free K,r∣q+1)
  let Lmixed := L.filter (fun q => ∃r∈free K,r∣q+1)
  have leaf (q : ℕ) (hq : q∈L) := residual_leaf_factor hP hKP (hL hq) E (hLeaf q hq)
  have pureShape : ∀ q∈Lpure, ∃ b j : ℕ, 1≤b ∧ q+1=2^b*257^j := by
    intro q hq
    obtain ⟨hqL,hn⟩ := mem_filter.mp hq
    obtain ⟨b,j,hb,S,hS,hdiv,hEq⟩ := leaf q hqL
    have S0 : S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun r hr => hn ⟨r,hS hr,hdiv r hr⟩
    exact ⟨b,j,hb,by simpa only [S0,prod_empty,mul_one] using hEq⟩
  have mixedShape : ∀ q∈Lmixed, ∃ r∈free K, r.Prime ∧ r≠2 ∧ r≠257 ∧ r∣q+1 ∧ lower r≤q := by
    intro q hq
    obtain ⟨hqL,r0,hr0,hd0⟩ := mem_filter.mp hq
    obtain ⟨b,j,hb,S,hS,hdiv,hEq⟩ := leaf q hqL
    have r0K := (mem_filter.mp hr0).1
    have r0P := hKP r0K
    obtain ⟨r0p,r02⟩ := hP r0 r0P
    have r0257 : r0≠257 := fun heq => h257 (heq ▸ r0K)
    have hne : S.Nonempty := by
      by_contra! hn
      have hz : S=∅ := hn
      rw [hz,prod_empty,mul_one] at hEq
      rw [hEq] at hd0
      rcases r0p.dvd_mul.mp hd0 with h|h
      · exact r02 ((Nat.prime_dvd_prime_iff_eq r0p Nat.prime_two).mp (r0p.dvd_of_dvd_pow h))
      · exact r0257 ((Nat.prime_dvd_prime_iff_eq r0p (by norm_num)).mp (r0p.dvd_of_dvd_pow h))
    let r := S.max' hne
    have hr := S.max'_mem hne
    have rf := hS hr
    have rK := (mem_filter.mp rf).1
    have rs := hP r (hKP rK)
    refine ⟨r,rf,rs.1,rs.2,fun eq => h257 (eq ▸ rK),hdiv r hr,?_⟩
    by_cases qsmall : q<65536
    · have compare := small_leaf_certificate hb qsmall hS hEq (spec q (hL hqL))
        (C:=fun t s => s.Nonempty → lower (s.sup id)≤t) cert hne
      have sup_eq : S.sup id = r :=
        le_antisymm (Finset.sup_le (fun w hw => S.le_max' _ hw)) (Finset.le_sup (f:=id) hr)
      simpa only [sup_eq] using compare
    · exact (lowPos r rf).2.trans (by omega)
  have hPure := pure_bound hN (fun q hq => spec q (hL (mem_filter.mp hq).1)) pureShape
  have hMix := mixed_bound hP (L:=Lmixed) (K:=K)
    (fun q hq => (mem_sdiff.mp (hL (mem_filter.mp hq).1)).1) E mixedShape
    (fun r hr => (lowPos r hr).1)
  have mixedNonneg : 0≤∏ q∈Lmixed,ratio q := prod_nonneg fun q hq =>
    zero_le_one.trans (one_le_ratio ((spec q (hL (mem_filter.mp hq).1)).1.two_le))
  have pureCapNonneg : 0≤pureCap N := (prod_nonneg fun q hq =>
    zero_le_one.trans (one_le_ratio ((spec q (hL (mem_filter.mp hq).1)).1.two_le))).trans hPure
  have residualBound : (∏ q∈P\K,beta q) ≤ pureCap N*(∏ r∈free K,ratio (lower r)) := by
    apply paths.trans
    rw [←prod_filter_mul_prod_filter_not L (fun q => ¬∃r∈free K,r∣q+1) ratio]
    simp only [not_not]
    exact mul_le_mul hPure hMix mixedNonneg pureCapNonneg
  have prodBound : (∏ q∈P,beta q) ≤ (∏ q∈K,beta q)*(pureCap N*(∏ r∈free K,ratio (lower r))) := by
    rw [←sdiff_union_of_subset hKP,prod_union sdiff_disjoint,mul_comm]
    exact mul_le_mul_of_nonneg_left residualBound (prod_nonneg fun q _ => beta_nonneg q)
  have frontNN : 0≤frontCap := by unfold frontCap; positivity
  have frontB : (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e) ≤ frontCap := by
    have haPow : (2:ℚ)^24≤2^a := pow_le_pow_right₀ (by norm_num) hm
    have hePow : (257:ℚ)^32≤257^e := pow_le_pow_right₀ (by norm_num) he
    unfold frontCap
    exact mul_le_mul (add_le_add_right (one_div_le_one_div_of_le (by positivity) haPow) 1)
      (add_le_add_right (one_div_le_one_div_of_le (by positivity) hePow) 1)
      (by positivity) (by positivity)
  have whole := mul_le_mul frontB prodBound (prod_nonneg fun q _ => beta_nonneg q) frontNN
  rw [exact_abundance (fun q hq => (hP q hq).1) E, ←mul_assoc] at whole
  exact (not_le_of_gt hbound) whole


private def K0 : Finset ℕ := {3,5,7,19,31,223}
private def K1 : Finset ℕ := insert 1783 K0
private def K2 : Finset ℕ := insert 3967 K1
private def K3 : Finset ℕ := insert 4111 K2
private def K4 : Finset ℕ := insert 7933 K3

private theorem start_cutoff {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2) (hK : K0⊆P)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) :
    ∀ q∈P\K0, 477≤q := by
  classical
  have total := exact_abundance (fun p hp => (hP p hp).1) E
  have front : (1:ℚ)<(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e) := by
    have hA : (0:ℚ)<1/(2:ℚ)^a := by positivity
    have hE : (0:ℚ)<1/(257:ℚ)^e := by positivity
    nlinarith only [hA,hE,mul_nonneg hA.le hE.le]
  have prodPos : 0<∏p∈P,beta p :=
    zero_lt_one.trans_le (one_le_prod fun p _ => beta_one_le p)
  have hbound := mul_lt_mul_of_pos_right front prodPos
  rw [one_mul,total] at hbound
  intro q hq
  by_contra! hbad
  obtain ⟨hqP,hq0⟩ := mem_sdiff.mp hq
  have extra : insert q K0⊆P := insert_subset_iff.mpr ⟨hqP,hK⟩
  have lo := prod_le_prod_of_subset_of_one_le extra
    (fun p _ => beta_nonneg p) (fun p _ _ => beta_one_le p)
  rw [prod_insert hq0] at lo
  have qpos : (0:ℚ)<q := by exact_mod_cast (hP q hqP).1.pos
  have le476 : (q:ℚ)≤476 := by exact_mod_cast (show q≤476 by omega)
  have hr : beta 476≤beta q := by
    unfold beta
    exact add_le_add_right (one_div_le_one_div_of_le qpos le476) 1
  have big : (2:ℚ)≤beta 476*(∏p∈K0,beta p) := by decide +kernel
  have comp := mul_le_mul_of_nonneg_right hr (prod_nonneg (s:=K0) fun p _ => beta_nonneg p)
  exact (not_lt_of_ge ((big.trans comp).trans lo)) hbound

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
/-- The no-607, no-991 branch has no abundance-two solution. -/
theorem has607_or_991 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2) (known : K0⊆P)
    (hm : 24≤a) (he : 32≤e)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) :
    607∈P ∨ 991∈P := by
  classical
  by_contra! hbad
  obtain ⟨no607,no991⟩ := hbad
  have states {N : ℕ} {K : Finset ℕ} (sub : K⊆P) (h3 : 3∈K) (h5 : 5∈K)
      (threshold : ∀ q∈P\K,N≤q) : ∀ q∈P\K, admissible N q := by
    intro q hq
    have p := (mem_sdiff.mp hq).1
    exact ⟨(hP q p).1,residual_mod3 hP sub h3 h5 E q hq,threshold q hq,
      fun eq => no607 (eq ▸ p),fun eq => no991 (eq ▸ p)⟩
  have skip {K : Finset ℕ} {next : ℕ} (absent : next∉P) (old : ∀q∈P\K,next≤q) :
      ∀ q∈P\K,next+1≤q := by
    intro q hq
    have neq : q≠next := fun h => absent (h ▸ (mem_sdiff.mp hq).1)
    have h := old q hq
    omega
  have take {K : Finset ℕ} {next : ℕ} (old : ∀q∈P\K,next≤q) :
      ∀ q∈P\(insert next K),next+1≤q := by
    intro q hq
    obtain ⟨hp,out⟩ := mem_sdiff.mp hq
    have neq : q≠next := fun h => out (h ▸ mem_insert_self ..)
    have h := old q (mem_sdiff.mpr ⟨hp,fun hK => out (mem_insert_of_mem hK)⟩)
    omega
  have advance0 := advance (next:=1783) hP known (by decide) E
    (states known (by decide) (by decide) (start_cutoff hP known E)) (by decide +kernel)
  by_cases has1783 : 1783∈P
  · have sub1 : K1⊆P := insert_subset_iff.mpr ⟨has1783,known⟩
    have advance1 := advance (next:=3967) hP sub1 (by decide) E
      (states sub1 (by decide) (by decide) (take advance0)) (by decide +kernel)
    by_cases has3967 : 3967∈P
    · have sub2 : K2⊆P := insert_subset_iff.mpr ⟨has3967,sub1⟩
      have advance2 := advance (next:=4111) hP sub2 (by decide) E
        (states sub2 (by decide) (by decide) (take advance1)) (by decide +kernel)
      by_cases has4111 : 4111∈P
      · have sub3 : K3⊆P := insert_subset_iff.mpr ⟨has4111,sub2⟩
        have advance3 := advance (next:=7933) hP sub3 (by decide) E
          (states sub3 (by decide) (by decide) (take advance2)) (by decide +kernel)
        by_cases has7933 : 7933∈P
        · have sub4 : K4⊆P := insert_subset_iff.mpr ⟨has7933,sub3⟩
          exact close_state (N:=7934) (lower:=fun r =>
            if r=19 then 19531 else if r=4111 then 8221 else if r=7933 then 63463 else 65536)
            hP sub4 hm he (by decide) E (states sub4 (by decide) (by decide) (take advance3))
            (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        · exact close_state (N:=7934) (lower:=fun r =>
            if r=19 then 19531 else if r=4111 then 8221 else 65536)
            hP sub3 hm he (by decide) E (states sub3 (by decide) (by decide) (skip has7933 advance3))
            (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      · exact close_state (N:=4112) (lower:=fun r =>
          if r=19 then 19531 else if r=3967 then 7933 else 65536)
          hP sub2 hm he (by decide) E (states sub2 (by decide) (by decide) (skip has4111 advance2))
          (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    · exact close_state (N:=3968) (lower:=fun r =>
        if r=19 then 19531 else if r=31 then 63487 else 65536)
        hP sub1 hm he (by decide) E (states sub1 (by decide) (by decide) (skip has3967 advance1))
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  · exact close_state (N:=1784) (lower:=fun r =>
      if r=19 then 19531 else if r=31 then 3967 else 57089)
      hP known hm he (by decide) E (states known (by decide) (by decide) (skip has1783 advance0))
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)


end Erdos1052SupportForcing

/-
# Excluding the binary allocation index 44

The 2-power side is closed under odd successors other than 257.
Its Euler product has a narrow interval fixed by the index 44.
A finite branch certificate with geometric bounds on the large
unclassified factors proves that its product cannot reach the interval.
-/

open Finset

namespace Erdos1052DonorBudget

private def beta (p : ℕ) : ℚ := 1 + 1/p
private def weight (p : ℕ) : ℕ := (p+1).factorization 2
private theorem beta_nonneg (p : ℕ) : (0:ℚ) ≤ beta p := by
  unfold beta
  positivity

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

private def fromRepeatedSeed (P : Finset ℕ) (e p : ℕ) : Prop :=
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
private theorem charge {B : ℚ} {d e u : ℕ} (hd : 0<d) (hdmax : d≤177) (hde : d≤e)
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

private noncomputable def repeatedDescendants (P : Finset ℕ) (e : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fromRepeatedSeed P e)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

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

end Erdos1052DonorBudget

/-- The odd prime successors of a binary-side prime stay on that side;
257 is the one repeated prime and is accounted for separately. -/
structure Erdos1052RegionalData (U : Finset ℕ) : Prop where
  prime : ∀ p∈U, p.Prime ∧ p≠2
  mod3 : ∀ p∈U, p%3=1
  no607 : 607∉U
  closed : ∀ p∈U, ∀ q : ℕ, q.Prime → q≠2 → q≠257 → q∣p+1 → q∈U
  unique : ∀ p∈U, ∀ r∈U, ∀ q : ℕ, q.Prime → q≠2 → q≠257 → q∣p+1 → q∣r+1 → p=r
  square : ∀ p∈U, ∀ q : ℕ, q.Prime → q≠2 → q≠257 → ¬q*q∣p+1

namespace Erdos1052DonorBudget

private def binaryTarget : ℚ := (257/256:ℚ)^44
private def binaryLower : ℚ := ((2:ℚ)^24/((2:ℚ)^24+1))*binaryTarget

private theorem exact_binary_window {P T : Finset ℕ} {a e d : ℕ}
    (hP : ∀p∈P,p.Prime) (sub : T⊆P)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p))
    (hd : 0<d) (hdmax : d≤177) (hde : d≤e)
    (ET : (1+257^e)*(∏p∈T,(p+1)) =
      2^((∑p∈T,weight p)+1)*257^(e-d)*(∏p∈T,p)) :
    (∏p∈P\T,beta p) = ((2:ℚ)^a/((2:ℚ)^a+1))*(257/256:ℚ)^d := by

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
    Erdos1052DyadicCharge.charge hd hdmax hde hB1 hB2 part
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
  change F=(A/(A+1))*(257/256:ℚ)^d
  rw [div_pow]
  change F=(A/(A+1))*(J/K)
  field_simp [hK.ne',show A+1≠0 by positivity]
  nlinarith only [exactU]

set_option maxRecDepth 768 in
private theorem binary_region {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p))
    (he : 0<e) (hSeed : (2^a+1).factorization 257=1) (ha : 24≤a)
    (known : ({3,5,7,19,31,223,991}:Finset ℕ)⊆P) (no607 : 607∉P)
    (d44 : 1+(∑p∈P\repeatedDescendants P e,(p+1).factorization 257)=44)
    (in3 : 3∈repeatedDescendants P e)
    (out7 : 7∉repeatedDescendants P e) (out31 : 31∉repeatedDescendants P e) :
    let U := P\repeatedDescendants P e
    Erdos1052RegionalData U ∧ ({7,31,223,991}:Finset ℕ)⊆U ∧
      binaryLower≤(∏p∈U,beta p) ∧ (∏p∈U,beta p)<binaryTarget := by

  classical
  let C := 1+257^e
  let T := repeatedDescendants P e
  have sub : T⊆P := Finset.filter_subset _ _
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have excl {p : ℕ} (hne : p≠257) : p∉({257}:Finset ℕ) := by simpa using hne
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  obtain ⟨shift, _, unique, _, _, square, root, separate⟩ := facts primeP core E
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
  let d := 1 + ∑ p∈P\T,(p+1).factorization 257
  have combined := Finset.sum_sdiff (s₁:=T) (s₂:=P) (f:=fun r : ℕ => (r+1).factorization 257) sub
  have dpos : 0<d := by dsimp [d]; omega
  have de : d≤e := by dsimp [d]; omega
  have val : (∑p∈T,(p+1).factorization 257)=e-d := by dsimp [d]; omega
  rw [val] at hgroup
  let U := P\T
  have closed {p : ℕ} (hp : p∈U) (q : ℕ) (pr : q.Prime) (h2 : q≠2)
      (hzq : q≠257) (hd : q∣p+1) : q∈U := by
    obtain ⟨pP,pOut⟩ := mem_sdiff.mp hp
    refine mem_sdiff.mpr ⟨shift q pr h2 (excl hzq) p pP hd,?_⟩
    intro inT
    rcases hin inT with fromSeed | ⟨r,rIn,rDiv⟩
    · exact separate q pr h2 (excl hzq) fromSeed p pP hd
    · exact pOut (unique q pr h2 (excl hzq) r (sub rIn) p pP rDiv hd ▸ rIn)
  have hp5 := known (by decide : 5∈({3,5,7,19,31,223,991}:Finset ℕ))
  have outside3 : 3∉U := fun h => (mem_sdiff.mp h).2 in3
  have outside5 : 5∉U := fun h => outside3 (closed h 3 (by decide) (by decide) (by decide) (by decide))
  have modThree (p : ℕ) (hp : p∈U) : p%3=1 := by
    have pP := (mem_sdiff.mp hp).1
    have h3 : p≠3 := fun h => outside3 (h ▸ hp)
    have h5 : p≠5 := fun h => outside5 (h ▸ hp)
    have mod0 : p%3≠0 := by
      intro h
      exact h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p pP).1).mp
        (Nat.dvd_of_mod_eq_zero h)).symm)
    have mod2 : p%3≠2 := by
      intro h
      exact h5 (unique 3 (by decide) (by decide) (by decide) p pP 5 hp5
        (Nat.dvd_of_mod_eq_zero (by omega)) (by decide))
    omega
  have data : Erdos1052RegionalData U :=
    ⟨fun p hp => primeP p (mem_sdiff.mp hp).1,modThree,fun hp => no607 (mem_sdiff.mp hp).1,
      fun _ hp => closed hp,
      fun p hp r hr q pr h2 hzq => unique q pr h2 (excl hzq) p (mem_sdiff.mp hp).1 r (mem_sdiff.mp hr).1,
      fun p hp q pr h2 hzq => square q pr h2 (excl hzq) p (mem_sdiff.mp hp).1⟩
  have h7 := known (by decide : 7∈({3,5,7,19,31,223,991}:Finset ℕ))
  have h31 := known (by decide : 31∈({3,5,7,19,31,223,991}:Finset ℕ))
  have h223 := known (by decide : 223∈({3,5,7,19,31,223,991}:Finset ℕ))
  have h991 := known (by decide : 991∈({3,5,7,19,31,223,991}:Finset ℕ))
  have knownU : ({7,31,223,991}:Finset ℕ)⊆U := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact mem_sdiff.mpr ⟨h7,out7⟩
    · exact mem_sdiff.mpr ⟨h31,out31⟩
    · exact mem_sdiff.mpr ⟨h223,fun h => out7 (hShift h h7 (by decide))⟩
    · exact mem_sdiff.mpr ⟨h991,fun h => out31 (hShift h h31 (by decide))⟩
  change d=44 at d44
  have exactForm := exact_binary_window (fun p hp => (hP p hp).1) sub E dpos
    (show d≤177 by omega) de hgroup
  rw [d44] at exactForm
  change (∏p∈U,beta p)=((2:ℚ)^a/((2:ℚ)^a+1))*binaryTarget at exactForm
  have targetPos : 0<binaryTarget := by unfold binaryTarget; positivity
  have monotone : (2:ℚ)^24/((2:ℚ)^24+1) ≤ (2:ℚ)^a/((2:ℚ)^a+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
    linarith
  have fracLT : (2:ℚ)^a/((2:ℚ)^a+1)<1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  refine ⟨data,knownU,?_,?_⟩ <;> rw [exactForm]
  · exact mul_le_mul_of_nonneg_right monotone targetPos.le
  · exact (mul_lt_mul_of_pos_right fracLT targetPos).trans_eq (one_mul _)

end Erdos1052DonorBudget

/- Finite bounds for the binary-side prime collection when its index is 44. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_step exists_child path_bound two_mul_le tail_bound zleaf_bound)

namespace Erdos1052BinaryCertificate

open Erdos1052DonorBudget (binaryTarget binaryLower)


private def ratio (q : ℕ) : ℚ := ((q : ℚ)+1)/((q : ℚ)-1)

private def free (K : Finset ℕ) : Finset ℕ :=
  K.filter fun r => ∀ p∈K, ¬ r∣p+1

private theorem residual_paths {P K : Finset ℕ}
    (hR : Erdos1052RegionalData P) :
    ∃ L ⊆ P\K,
      (∀ q∈L, ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈insert 257 K) ∧
      (∏p∈P\K, (1+1/(p:ℚ))) ≤ ∏q∈L,ratio q := by
  classical
  let Q := P\K
  let N := insert 257 K
  obtain ⟨g,hg⟩ := exists_child N
  have fromQ {p : ℕ} (hp : p∈Q) : p∈P := (mem_sdiff.mp hp).1
  have good {p : ℕ} (hp : g p ≠ 1) :
      (g p).Prime ∧ g p≠2 ∧ g p≠257 ∧ g p∉K := by
    obtain ⟨pr,h2,hn⟩ := (hg p).2.2.1 hp
    exact ⟨pr,h2,fun h => hn (h ▸ mem_insert_self ..),fun h => hn (mem_insert_of_mem h)⟩
  have closed {p : ℕ} (hp : p∈Q) (hg1 : g p ≠ 1) : g p∈Q := by
    obtain ⟨pr,h2,hz,hK⟩ := good hg1
    exact mem_sdiff.mpr ⟨hR.closed p (fromQ hp) _ pr h2 hz (hg p).1,hK⟩
  have gpPrime {p : ℕ} (hp : g p∈Q) : (g p).Prime := (hR.prime _ (fromQ hp)).1
  have gpInfo {p : ℕ} (hp : g p∈Q) := good ((gpPrime hp).ne_one)
  let L := Q.filter (fun q => g q∉Q)
  refine ⟨L,filter_subset _ _,?_,?_⟩
  · intro q hq r hr hr2 hd
    obtain ⟨hqQ,hgq⟩ := mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h r hr hr2 hd
    · exact False.elim (hgq (closed hqQ h))
  · apply path_bound g ratio Q.card Q rfl
    · exact fun p hp => (hR.prime p (fromQ hp)).1.pos
    · intro p hp hgp
      have hi := gpInfo hgp
      have ht := two_mul_le hi.1 hi.2.1 (hR.prime p (fromQ hp)).1 (hR.prime p (fromQ hp)).2 (hg p).1
      have h2 := hi.1.two_le
      omega
    · intro p hp q hq hgp heq
      have hi := gpInfo hgp
      exact hR.unique p (fromQ hp) q (fromQ hq) _ hi.1 hi.2.1 hi.2.2.1
        (hg p).1 (heq ▸ (hg q).1)
    · intro p hp
      have h2 : (2:ℚ)≤p := by exact_mod_cast (hR.prime p (fromQ hp)).1.two_le
      unfold ratio
      have p0 : (0:ℚ)<p := by linarith
      calc
        1 + 1/(p:ℚ) = ((p:ℚ)+1)/p := by rw [add_div,div_self p0.ne']
        _ ≤ _ := (div_le_div_iff₀ p0 (by linarith : 0<(p:ℚ)-1)).mpr (by nlinarith)
    · intro p hp hgp
      have hi := gpInfo hgp
      exact B_step hi.1.two_le (two_mul_le hi.1 hi.2.1 (hR.prime p (fromQ hp)).1
        (hR.prime p (fromQ hp)).2 (hg p).1)

private theorem residual_leaf_factor {q : ℕ} {P K : Finset ℕ}
    (hR : Erdos1052RegionalData P) (hKP : K⊆P) (hq : q∈P\K)
    (hL : ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈insert 257 K) :
    ∃ b j : ℕ, 1≤b ∧ ∃ S ⊆ free K,
      (∀ r∈S,r∣q+1) ∧ q+1=2^b*257^j*(∏r∈S,r) := by
  classical
  let A := (q+1).primeFactors
  let S := (A.erase 2).erase 257
  let b := (q+1).factorization 2
  let j := (q+1).factorization 257
  have kn := (mem_sdiff.mp hq).2
  have qp := (mem_sdiff.mp hq).1
  have qnz : q+1≠0 := Nat.succ_ne_zero q
  have twoD : 2∣q+1 := by
    apply Nat.dvd_of_mod_eq_zero
    have hOdd := Nat.odd_iff.mp ((hR.prime q qp).1.odd_of_ne_two (hR.prime q qp).2)
    omega
  have bpos : 1≤b := Nat.prime_two.factorization_pos_of_dvd qnz twoD
  have factsS {r : ℕ} (hr : r∈S) : r.Prime ∧ r≠2 ∧ r≠257 ∧ r∣q+1 := by
    obtain ⟨h257,hafter⟩ := mem_erase.mp hr
    obtain ⟨h2,hprime⟩ := mem_erase.mp hafter
    have spec := Nat.mem_primeFactors.mp hprime
    exact ⟨spec.1,h2,h257,spec.2.1⟩
  refine ⟨b,j,bpos,S,?_,fun r hr => (factsS hr).2.2.2,?_⟩
  · intro r hr
    obtain ⟨pr,h2,hz,hd⟩ := factsS hr
    have rK := (mem_insert.mp (hL r pr h2 hd)).resolve_left hz
    refine mem_filter.mpr ⟨rK,?_⟩
    intro t ht td
    have equal := hR.unique q qp t (hKP ht) r pr h2 hz hd td
    exact kn (equal.symm ▸ ht)
  · have expand : (∏ p∈A,p^(q+1).factorization p)=q+1 := by
      simpa only [A, Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self qnz
    have twoMem : 2∈A := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,twoD,qnz⟩
    rw [← mul_prod_erase A _ twoMem] at expand
    have other : (∏ p∈S,p^(q+1).factorization p)=∏p∈S,p := by
      apply prod_congr rfl
      intro p hp
      obtain ⟨pr,h2,hz,hd⟩ := factsS hp
      have h1 := pr.factorization_pos_of_dvd qnz hd
      have h2le : ¬2≤(q+1).factorization p := fun h =>
        hR.square q qp p pr h2 hz
          (by simpa only [pow_two] using (pr.pow_dvd_iff_le_factorization qnz).mpr h)
      rw [show (q+1).factorization p=1 by omega,pow_one]
    by_cases hzMem : 257∈A.erase 2
    · rw [← mul_prod_erase (A.erase 2) _ hzMem] at expand
      change 2^b*(257^j*(∏ p∈S,p^(q+1).factorization p))=q+1 at expand
      rw [other,←mul_assoc] at expand
      exact expand.symm
    · have hj : j=0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        exact hzMem (mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num,hd,qnz⟩⟩)
      have hS : (A.erase 2).erase 257 = A.erase 2 := erase_eq_of_notMem hzMem
      change 2^b*(∏p∈A.erase 2,p^(q+1).factorization p)=q+1 at expand
      rw [←hS,other] at expand
      simpa only [hj,pow_zero,mul_one] using expand.symm

private def sievePrimes : Finset ℕ :=
  {5,7,11,13,17,19,23,29,37,41,47,67,71,83,107,137,181,193,233,467,541,829,1367,1447,1531}

private def sieveProduct : ℕ := ∏ p∈sievePrimes,p

set_option maxRecDepth 4096 in
private theorem sieve_prime : ∀ p∈sievePrimes,p.Prime := by decide +kernel

private abbrev admissible (K : Finset ℕ) (N q : ℕ) : Prop :=
  q.Prime ∧ q%3=1 ∧ N≤q ∧ q≠607 ∧ q∉K

private abbrev sieved (K : Finset ℕ) (N q : ℕ) : Prop :=
  q%3=1 ∧ N≤q ∧ q≠607 ∧ q∉K ∧ (q∈sievePrimes ∨ Nat.Coprime q sieveProduct)

private theorem to_sieved {K : Finset ℕ} {N q : ℕ} (hq : admissible K N q) : sieved K N q := by
  obtain ⟨pr,h3,hN,h607,hK⟩ := hq
  refine ⟨h3,hN,h607,hK,?_⟩
  by_cases h : q∈sievePrimes
  · exact Or.inl h
  · refine Or.inr (pr.coprime_iff_not_dvd.mpr ?_)
    intro hd
    obtain ⟨p,hp,dp⟩ := (pr.prime.dvd_finsetProd_iff _).mp hd
    have eq := (Nat.prime_dvd_prime_iff_eq pr (sieve_prime p hp)).mp dp
    exact h (eq.symm ▸ hp)


private theorem one_le_ratio {q : ℕ} (hq : 2≤q) : 1≤ratio q := by
  have hq' : (2:ℚ)≤q := by exact_mod_cast hq
  apply (le_div_iff₀ (by linarith : 0<(q:ℚ)-1)).mpr
  linarith

private theorem ratio_mono {p q : ℕ} (hp : 2≤p) (hpq : p≤q) : ratio q≤ratio p := by
  have hp' : (2:ℚ)≤p := by exact_mod_cast hp
  have hpq' : (p:ℚ)≤q := by exact_mod_cast hpq
  unfold ratio
  exact (div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) (by linarith : 0<(p:ℚ)-1)).mpr
    (by nlinarith)

private theorem small_leaf_certificate {N q b j : ℕ} {K S : Finset ℕ} {C : ℕ → Finset ℕ → Prop}
    (hb : 1≤b) (hq : q<16777216) (hf : S⊆free K)
    (heq : q+1=2^b*257^j*(∏r∈S,r)) (ha : admissible K N q)
    (cert : ∀ (u : Fin 25) (v : Fin 3), ∀ s∈(free K).powerset,
      1≤u.val → (2^u.val*257^v.val*(∏r∈s,r)-1)<16777216 →
      sieved K N (2^u.val*257^v.val*(∏r∈s,r)-1) →
      C (2^u.val*257^v.val*(∏r∈s,r)-1) s) :
    C q S := by
  have prodPos : 1≤∏r∈S,r := by
    have hd : 0<2^b*257^j*(∏r∈S,r) := by rw [←heq]; omega
    exact (Nat.pos_of_mul_pos_left hd)
  have hBase : 2^b*257^j ≤ q+1 := by
    rw [heq]
    simpa only [mul_one] using Nat.mul_le_mul_left (2^b*257^j) prodPos
  have b25 : b<25 := by
    by_contra! h
    have lo := Nat.pow_le_pow_right (by decide : 0<2) h
    have hi : 2^b ≤ 2^b*257^j := by
      simpa only [mul_one] using Nat.mul_le_mul_left (2^b) (show 1≤257^j from Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
    have total := (lo.trans hi).trans hBase
    norm_num at total
    omega
  have j3 : j<3 := by
    by_contra! h
    have lo := Nat.pow_le_pow_right (by decide : 0<257) h
    have hi : 257^j ≤ 2^b*257^j := by
      simpa only [one_mul] using Nat.mul_le_mul_right (257^j) (show 1≤2^b from Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
    have total := (lo.trans hi).trans hBase
    norm_num at total
    omega
  have equal : 2^b*257^j*(∏r∈S,r)-1=q := by omega
  exact equal ▸ cert ⟨b,b25⟩ ⟨j,j3⟩ S (mem_powerset.mpr hf) hb (equal.symm ▸ hq) (equal.symm ▸ to_sieved ha)

private theorem pure_fiber_bound {N u limit : ℕ} {L Small : Finset ℕ}
    (hV : 3≤2^(limit-1)*u) (hLimit : 1≤limit)
    (spec : ∀ p∈L, admissible ∅ N p)
    (hSmall : ∀ p∈Small, 2≤p)
    (fib : ∀ p∈L, ∃ b : ℕ, 1≤b ∧ p+1=2^b*u)
    (test : ∀ b : Fin limit, sieved ∅ N (2^b.val*u-1) → 2^b.val*u-1∈Small) :
    (∏ p∈L,ratio p) ≤
      (∏ p∈Small,ratio p)*((2^(limit-1)*u:ℕ):ℚ)/(((2^(limit-1)*u:ℕ):ℚ)-2) := by
  classical
  let quick (p : ℕ) : Prop := ∃ b : Fin limit, p+1=2^b.val*u
  let first := L.filter quick
  let tail := L.filter (fun p => ¬quick p)
  have included : first⊆Small := by
    intro p hp
    obtain ⟨inL,b,hb⟩ := mem_filter.mp hp
    have hEq : 2^b.val*u-1=p := by omega
    exact hEq ▸ test b (hEq.symm ▸ to_sieved (spec p inL))
  have hFirst := prod_le_prod_of_subset_of_one_le included
    (fun p hp => zero_le_one.trans (one_le_ratio ((spec p (mem_filter.mp hp).1).1.two_le)))
    (fun p hp _ => one_le_ratio (hSmall p hp))
  have stretch : ∀ p∈tail, ∃ b : ℕ, 1≤b ∧ p+1=2^b*(2^(limit-1)*u) := by
    intro p hp
    obtain ⟨b,hb,hEq⟩ := fib p (mem_filter.mp hp).1
    have hl : limit≤b := by
      by_contra! ht
      exact (mem_filter.mp hp).2 ⟨⟨b,ht⟩,hEq⟩
    refine ⟨b-(limit-1),by omega,?_⟩
    rw [←mul_assoc,←pow_add,show b-(limit-1)+(limit-1)=b by omega]
    exact hEq
  have hTail := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.fiber_bound hV tail stretch
  have firstNonneg : 0≤∏ p∈Small,ratio p :=
    prod_nonneg fun p hp => zero_le_one.trans (one_le_ratio (hSmall p hp))
  have tailNonneg : 0≤∏ p∈tail,ratio p :=
    prod_nonneg fun p hp => zero_le_one.trans
      (one_le_ratio ((spec p (mem_filter.mp hp).1).1.two_le))
  rw [←prod_filter_mul_prod_filter_not L quick ratio, mul_div_assoc]
  exact mul_le_mul hFirst hTail tailNonneg firstNonneg


private theorem mixed_bound {P K L : Finset ℕ} {lower : ℕ → ℕ}
    (hR : Erdos1052RegionalData P) (hL : L⊆P)
    (cert : ∀ q∈L, ∃ r∈free K, r.Prime ∧ r≠2 ∧ r≠257 ∧ r∣q+1 ∧ lower r≤q)
    (lowerPos : ∀ r∈free K, 2≤lower r) :
    (∏ q∈L,ratio q) ≤ ∏ r∈free K,ratio (lower r) := by
  classical
  choose! owner hF ho h2 hz hd hb using cert
  have hInj : Set.InjOn owner L := by
    intro p hp q hq eq
    exact hR.unique p (hL hp) q (hL hq) (owner p) (ho p hp) (h2 p hp) (hz p hp)
      (hd p hp) (eq ▸ hd q hq)
  have imSub : L.image owner ⊆ free K := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact hF q hq
  calc
    (∏ q∈L,ratio q) ≤ ∏ q∈L,ratio (lower (owner q)) :=
      prod_le_prod (fun p hp => zero_le_one.trans (one_le_ratio (hR.prime p (hL hp)).1.two_le))
        (fun q hq => ratio_mono (lowerPos _ (hF q hq)) (hb q hq))
    _ = ∏ r∈L.image owner,ratio (lower r) := (Finset.prod_image (f:=fun r => ratio (lower r)) hInj).symm
    _ ≤ ∏ r∈free K,ratio (lower r) :=
      prod_le_prod_of_subset_of_one_le imSub
        (fun r hr => zero_le_one.trans (one_le_ratio (lowerPos r (imSub hr))))
        (fun r hr _ => one_le_ratio (lowerPos r hr))

private def pure0 : Finset ℕ := {8191,131071,524287}
private def pure1 : Finset ℕ := {4111,16447,263167}
private def pure2 : Finset ℕ := {528391,2113567}

private def selected (N : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter (N≤·)

private def pureCap (N : ℕ) : ℚ :=
  ((∏ q∈selected N pure0,ratio q)*16777216/16777214) *
    ((∏ q∈selected N pure1,ratio q)*8421376/8421374) *
    ((∏ q∈selected N pure2,ratio q)*8454272/8454270) *
    ((257:ℚ)^3/((257:ℚ)^3-3))

set_option maxRecDepth 4096 in
private theorem pure0_checked : ∀ b : Fin 25, sieved ∅ 477 (2^b.val*1-1) → 2^b.val*1-1∈pure0 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem pure1_checked : ∀ b : Fin 16, sieved ∅ 477 (2^b.val*257-1) → 2^b.val*257-1∈pure1 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem pure2_checked : ∀ b : Fin 8, sieved ∅ 477 (2^b.val*66049-1) → 2^b.val*66049-1∈pure2 := by
  decide +kernel

private theorem pure_selected {N u limit : ℕ} {L Small : Finset ℕ} (hN : 477≤N)
    (hV : 3≤2^(limit-1)*u) (hLimit : 1≤limit)
    (spec : ∀ p∈L, admissible ∅ N p)
    (hSmall : ∀ p∈Small, 2≤p)
    (fib : ∀ p∈L, ∃ b : ℕ, 1≤b ∧ p+1=2^b*u)
    (test : ∀ b : Fin limit, sieved ∅ 477 (2^b.val*u-1) → 2^b.val*u-1∈Small) :
    (∏ p∈L,ratio p) ≤ (∏ p∈selected N Small,ratio p) *
      ((2^(limit-1)*u:ℕ):ℚ)/(((2^(limit-1)*u:ℕ):ℚ)-2) := by
  apply pure_fiber_bound hV hLimit spec (fun p hp => hSmall p (mem_filter.mp hp).1) fib
  intro b h
  exact mem_filter.mpr ⟨test b ⟨h.1,hN.trans h.2.1,h.2.2⟩,h.2.1⟩

set_option maxHeartbeats 3000000 in
private theorem pure_bound {N : ℕ} {L : Finset ℕ} (hN : 477≤N)
    (adm : ∀ q∈L, admissible ∅ N q)
    (pure : ∀ q∈L, ∃ b j : ℕ, 1≤b ∧ q+1=2^b*257^j) :
    (∏ q∈L,ratio q) ≤ pureCap N := by
  classical
  choose! b j hb heq using pure
  let L0 := L.filter (fun q => j q=0)
  let R1 := L.filter (fun q => j q≠0)
  let L1 := R1.filter (fun q => j q=1)
  let R2 := R1.filter (fun q => j q≠1)
  let L2 := R2.filter (fun q => j q=2)
  let L3 := R2.filter (fun q => j q≠2)
  have c0 : (∏ q∈L0,ratio q) ≤ (∏ q∈selected N pure0,ratio q)*16777216/16777214 := by
    have h := pure_selected (L:=L0) hN (by decide) (by decide)
      (fun q hq => adm q (mem_filter.mp hq).1) (by decide : ∀q∈pure0,2≤q)
      (fun q hq => by
        obtain ⟨hqL,hj⟩ := mem_filter.mp hq
        exact ⟨b q,hb q hqL,by simpa only [hj,pow_zero] using heq q hqL⟩)
      pure0_checked
    exact_mod_cast h
  have c1 : (∏ q∈L1,ratio q) ≤ (∏ q∈selected N pure1,ratio q)*8421376/8421374 := by
    have h := pure_selected (L:=L1) hN (by decide) (by decide)
      (fun q hq => adm q (mem_filter.mp (mem_filter.mp hq).1).1)
      (by decide : ∀q∈pure1,2≤q)
      (fun q hq => by
        have hL := (mem_filter.mp (mem_filter.mp hq).1).1
        exact ⟨b q,hb q hL,by simpa only [(mem_filter.mp hq).2,pow_one] using heq q hL⟩)
      pure1_checked
    exact_mod_cast h
  have c2 : (∏ q∈L2,ratio q) ≤ (∏ q∈selected N pure2,ratio q)*8454272/8454270 := by
    have h := pure_selected (L:=L2) hN (by decide) (by decide)
      (fun q hq => adm q (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1)
      (by decide : ∀q∈pure2,2≤q)
      (fun q hq => by
        have hL := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
        exact ⟨b q,hb q hL,by simpa only [(mem_filter.mp hq).2,show (257:ℕ)^2=66049 by decide] using heq q hL⟩)
      pure2_checked
    exact_mod_cast h
  have c3 : (∏ q∈L3,ratio q) ≤ (257:ℚ)^3/((257:ℚ)^3-3) := by
    apply zleaf_bound (by decide) 3 (by decide) L3
    intro q hq
    obtain ⟨hR2,hj2⟩ := mem_filter.mp hq
    obtain ⟨hR1,hj1⟩ := mem_filter.mp hR2
    obtain ⟨hL,hj0⟩ := mem_filter.mp hR1
    exact ⟨b q,j q,hb q hL,by omega,heq q hL⟩
  have nnFor {S : Finset ℕ} (hs : S⊆L) : 0≤∏ q∈S,ratio q :=
    prod_nonneg fun q hq => zero_le_one.trans (one_le_ratio (adm q (hs hq)).1.two_le)
  have nonnegative0 : 0≤∏ q∈L0,ratio q := nnFor (filter_subset _ _)
  have nonnegative1 : 0≤∏ q∈L1,ratio q := nnFor (subset_trans (filter_subset _ _) (filter_subset _ _))
  have nonnegative2 : 0≤∏ q∈L2,ratio q :=
    nnFor (subset_trans (filter_subset _ _) (subset_trans (filter_subset _ _) (filter_subset _ _)))
  have nonnegative3 : 0≤∏ q∈L3,ratio q :=
    nnFor (subset_trans (filter_subset _ _) (subset_trans (filter_subset _ _) (filter_subset _ _)))
  have p0 : (∏ q∈L,ratio q)=(∏ q∈L0,ratio q)*(∏ q∈R1,ratio q) :=
    (prod_filter_mul_prod_filter_not L (fun q => j q=0) ratio).symm
  have p1 : (∏ q∈R1,ratio q)=(∏ q∈L1,ratio q)*(∏ q∈R2,ratio q) :=
    (prod_filter_mul_prod_filter_not R1 (fun q => j q=1) ratio).symm
  have p2 : (∏ q∈R2,ratio q)=(∏ q∈L2,ratio q)*(∏ q∈L3,ratio q) :=
    (prod_filter_mul_prod_filter_not R2 (fun q => j q=2) ratio).symm
  rw [p0,p1,p2,←mul_assoc,←mul_assoc]
  have prod01 := mul_le_mul c0 c1 nonnegative1 (nonnegative0.trans c0)
  have prod012 := mul_le_mul prod01 c2 nonnegative2
    (mul_nonneg (nonnegative0.trans c0) (nonnegative1.trans c1))
  exact mul_le_mul prod012 c3 nonnegative3
    (mul_nonneg (mul_nonneg (nonnegative0.trans c0) (nonnegative1.trans c1)) (nonnegative2.trans c2))

private theorem region_spec {K P : Finset ℕ} {N : ℕ}
    (hR : Erdos1052RegionalData P) (cut : ∀ p∈P\K,N≤p) :
    ∀ q∈P\K, admissible K N q := by
  intro q hq
  obtain ⟨hP,hK⟩ := mem_sdiff.mp hq
  exact ⟨(hR.prime q hP).1,hR.mod3 q hP,cut q hq,fun eq => hR.no607 (eq ▸ hP),hK⟩

private theorem of_admissible_empty {K : Finset ℕ} {N q : ℕ}
    (h : admissible K N q) : admissible ∅ N q :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,by simp⟩

private theorem skip {P K : Finset ℕ} {next : ℕ} (absent : next∉P)
    (old : ∀q∈P\K,next≤q) : ∀ q∈P\K,next+1≤q := by
  intro q hq
  have neq : q≠next := fun h => absent (h ▸ (mem_sdiff.mp hq).1)
  have h := old q hq
  omega

private theorem take {P K : Finset ℕ} {next : ℕ} (old : ∀q∈P\K,next≤q) :
    ∀ q∈P\(insert next K),next+1≤q := by
  intro q hq
  obtain ⟨hp,out⟩ := mem_sdiff.mp hq
  have neq : q≠next := fun h => out (h ▸ mem_insert_self ..)
  have h := old q (mem_sdiff.mpr ⟨hp,fun hK => out (mem_insert_of_mem hK)⟩)
  omega


private def beta (p : ℕ) : ℚ := 1+1/(p:ℚ)

private theorem beta_nonneg (p : ℕ) : 0≤beta p := by unfold beta; positivity
private theorem beta_one_le (p : ℕ) : 1≤beta p := by
  unfold beta
  exact le_add_of_nonneg_right (by positivity)

private theorem excess {P K : Finset ℕ} (hK : K⊆P)
    (hi : (∏ q∈P,beta q)<binaryTarget) (large : binaryTarget≤∏ q∈K,beta q) : False :=
  (not_lt_of_ge (large.trans (prod_le_prod_of_subset_of_one_le hK
    (fun p _ => beta_nonneg p) (fun p _ _ => beta_one_le p)))) hi

private theorem jump {P K : Finset ℕ} {M : ℕ} (hR : Erdos1052RegionalData P)
    (hK : K⊆P) (hi : (∏ q∈P,beta q)<binaryTarget)
    (large : binaryTarget≤beta (M-1)*(∏ q∈K,beta q)) :
    ∀ q∈P\K, M≤q := by
  classical
  intro q hq
  by_contra! hbad
  obtain ⟨hqP,hqK⟩ := mem_sdiff.mp hq
  have sub : insert q K⊆P := insert_subset_iff.mpr ⟨hqP,hK⟩
  have lo := prod_le_prod_of_subset_of_one_le sub
    (fun p _ => beta_nonneg p) (fun p _ _ => beta_one_le p)
  rw [prod_insert hqK] at lo
  have qpos : (0:ℚ)<q := by exact_mod_cast (hR.prime q hqP).1.pos
  have hqle : (q:ℚ)≤((M-1:ℕ):ℚ) := by exact_mod_cast (show q≤M-1 by omega)
  have hr : beta (M-1)≤beta q := by
    unfold beta
    exact add_le_add_right (one_div_le_one_div_of_le qpos hqle) 1
  have comp := mul_le_mul_of_nonneg_right hr (prod_nonneg (s:=K) fun p _ => beta_nonneg p)
  exact (not_lt_of_ge ((large.trans comp).trans lo)) hi


private theorem advance {N next : ℕ} {P K : Finset ℕ}
    (hR : Erdos1052RegionalData P) (hKP : K⊆P) (hnext : next≤16777216)
    (cut : ∀ q∈P\K,N≤q)
    (cert : ∀ (u : Fin 25) (v : Fin 3), ∀ s∈(free K).powerset,
      1≤u.val → (2^u.val*257^v.val*(∏r∈s,r)-1)<16777216 →
      sieved K N (2^u.val*257^v.val*(∏r∈s,r)-1) →
      next≤(2^u.val*257^v.val*(∏r∈s,r)-1)) :
    ∀ p∈P\K, next≤p := by
  have spec := region_spec hR cut
  intro p hp
  by_contra! hlt
  let Q := P\K
  let hne : Q.Nonempty := ⟨p,hp⟩
  let q := Q.min' hne
  have hq : q∈Q := Q.min'_mem hne
  have qp := (mem_sdiff.mp hq).1
  have le := (Q.min'_le _ hp).trans_lt hlt
  have check q' (pr : Nat.Prime q') (h2 : q'≠2) (hd : q'∣q+1) :
      q'∈insert 257 K := by
    by_contra! hn
    have hz : q'≠257 := fun eq => hn (eq ▸ mem_insert_self ..)
    have hK : q'∉K := fun hk => hn (mem_insert_of_mem hk)
    have hq' : q'∈Q := mem_sdiff.mpr ⟨hR.closed q qp _ pr h2 hz hd,hK⟩
    have less := two_mul_le pr h2 (hR.prime q qp).1 (hR.prime q qp).2 hd
    have hle := Q.min'_le q' hq'
    have hpos := pr.two_le
    omega
  obtain ⟨b,j,hb,S,hS,_,eq⟩ := residual_leaf_factor hR hKP hq check
  exact (not_le_of_gt le) (small_leaf_certificate hb (le.trans_le hnext) hS eq
    (spec q hq) (C:=fun q _ => next≤q) cert)

set_option maxRecDepth 768 in
private theorem close_state {N : ℕ} {P K : Finset ℕ} {lower : ℕ → ℕ}
    (hR : Erdos1052RegionalData P) (hKP : K⊆P)
    (hN : 477≤N) (lo : binaryLower≤∏ q∈P,beta q)
    (cut : ∀ q∈P\K,N≤q)
    (lowPos : ∀ r∈free K, 2≤lower r ∧ lower r≤16777216)
    (h257 : 257∉K)
    (cert : ∀ (u : Fin 25) (v : Fin 3), ∀ s∈(free K).powerset,
      1≤u.val → (2^u.val*257^v.val*(∏r∈s,r)-1)<16777216 →
      sieved K N (2^u.val*257^v.val*(∏r∈s,r)-1) →
      s.Nonempty → lower (s.sup id)≤(2^u.val*257^v.val*(∏r∈s,r)-1))
    (hbound : (∏ p∈K,beta p) * (pureCap N*(∏ r∈free K,ratio (lower r))) < binaryLower) :
    False := by
  classical
  have spec := region_spec hR cut
  obtain ⟨L,hL,hLeaf,paths⟩ := residual_paths hR
  let Lpure := L.filter (fun q => ¬∃r∈free K,r∣q+1)
  let Lmixed := L.filter (fun q => ∃r∈free K,r∣q+1)
  have leaf (q : ℕ) (hq : q∈L) := residual_leaf_factor hR hKP (hL hq) (hLeaf q hq)
  have pureShape : ∀ q∈Lpure, ∃ b j : ℕ, 1≤b ∧ q+1=2^b*257^j := by
    intro q hq
    obtain ⟨hqL,hn⟩ := mem_filter.mp hq
    obtain ⟨b,j,hb,S,hS,hdiv,hEq⟩ := leaf q hqL
    have S0 : S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun r hr => hn ⟨r,hS hr,hdiv r hr⟩
    exact ⟨b,j,hb,by simpa only [S0,prod_empty,mul_one] using hEq⟩
  have mixedShape : ∀ q∈Lmixed, ∃ r∈free K, r.Prime ∧ r≠2 ∧ r≠257 ∧ r∣q+1 ∧ lower r≤q := by
    intro q hq
    obtain ⟨hqL,r0,hr0,hd0⟩ := mem_filter.mp hq
    obtain ⟨b,j,hb,S,hS,hdiv,hEq⟩ := leaf q hqL
    have r0K := (mem_filter.mp hr0).1
    have r0P := hKP r0K
    obtain ⟨r0p,r02⟩ := hR.prime r0 r0P
    have r0257 : r0≠257 := fun heq => h257 (heq ▸ r0K)
    have hne : S.Nonempty := by
      by_contra! hn
      have hz : S=∅ := hn
      rw [hz,prod_empty,mul_one] at hEq
      rw [hEq] at hd0
      rcases r0p.dvd_mul.mp hd0 with h|h
      · exact r02 ((Nat.prime_dvd_prime_iff_eq r0p Nat.prime_two).mp (r0p.dvd_of_dvd_pow h))
      · exact r0257 ((Nat.prime_dvd_prime_iff_eq r0p (by norm_num)).mp (r0p.dvd_of_dvd_pow h))
    let r := S.max' hne
    have hr := S.max'_mem hne
    have rf := hS hr
    have rK := (mem_filter.mp rf).1
    have rs := hR.prime r (hKP rK)
    refine ⟨r,rf,rs.1,rs.2,fun eq => h257 (eq ▸ rK),hdiv r hr,?_⟩
    by_cases qsmall : q<16777216
    · have compare := small_leaf_certificate hb qsmall hS hEq (spec q (hL hqL))
        (C:=fun t s => s.Nonempty → lower (s.sup id)≤t) cert hne
      have sup_eq : S.sup id = r :=
        le_antisymm (Finset.sup_le (fun w hw => S.le_max' _ hw)) (Finset.le_sup (f:=id) hr)
      simpa only [sup_eq] using compare
    · exact (lowPos r rf).2.trans (by omega)
  have hPure := pure_bound hN (fun q hq => of_admissible_empty (spec q (hL (mem_filter.mp hq).1))) pureShape
  have hMix := mixed_bound hR (L:=Lmixed) (K:=K)
    (fun q hq => (mem_sdiff.mp (hL (mem_filter.mp hq).1)).1) mixedShape
    (fun r hr => (lowPos r hr).1)
  have mixedNonneg : 0≤∏ q∈Lmixed,ratio q := prod_nonneg fun q hq =>
    zero_le_one.trans (one_le_ratio ((spec q (hL (mem_filter.mp hq).1)).1.two_le))
  have pureCapNonneg : 0≤pureCap N := (prod_nonneg fun q hq =>
    zero_le_one.trans (one_le_ratio ((spec q (hL (mem_filter.mp hq).1)).1.two_le))).trans hPure
  have residualBound : (∏ q∈P\K,beta q) ≤ pureCap N*(∏ r∈free K,ratio (lower r)) := by
    apply paths.trans
    rw [←prod_filter_mul_prod_filter_not L (fun q => ¬∃r∈free K,r∣q+1) ratio]
    simp only [not_not]
    exact mul_le_mul hPure hMix mixedNonneg pureCapNonneg
  have prodBound : (∏ q∈P,beta q) ≤ (∏ q∈K,beta q)*(pureCap N*(∏ r∈free K,ratio (lower r))) := by
    rw [←sdiff_union_of_subset hKP,prod_union sdiff_disjoint,mul_comm]
    exact mul_le_mul_of_nonneg_left residualBound (prod_nonneg fun q _ => beta_nonneg q)
  exact (not_lt_of_ge (lo.trans prodBound)) hbound

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
/-- Exact rational certificate for the binary-side window at index 44. -/
theorem no_binary_region {P : Finset ℕ} (hR : Erdos1052RegionalData P)
    (known : ({7,31,223,991}:Finset ℕ)⊆P)
    (lo : binaryLower≤∏ q∈P,beta q) (hi : (∏ q∈P,beta q)<binaryTarget) : False := by
  classical
  let initial : Finset ℕ := {7,31,223,991}
  have support : initial⊆P := known
  have cut1 := jump (M:=1287) hR support hi (by decide +kernel)
  have first2 := advance (next:=1783) hR support (by decide) cut1 (by decide +kernel)
  by_cases hasPrime2 : 1783∈P
  · let known2 := insert 1783 initial
    have support2 : known2⊆P := insert_subset_iff.mpr ⟨hasPrime2,support⟩
    have cut2 := take first2
    have cut4 := jump (M:=4618) hR support2 hi (by decide +kernel)
    have first8 := advance (next:=7927) hR support2 (by decide) cut4 (by decide +kernel)
    by_cases hasPrime8 : 7927∈P
    · let known8 := insert 7927 known2
      have support8 : known8⊆P := insert_subset_iff.mpr ⟨hasPrime8,support2⟩
      have cut8 := take first8
      have cut16 := jump (M:=11062) hR support8 hi (by decide +kernel)
      have first32 := advance (next:=16447) hR support8 (by decide) cut16 (by decide +kernel)
      by_cases hasPrime32 : 16447∈P
      · let known32 := insert 16447 known8
        have support32 : known32⊆P := insert_subset_iff.mpr ⟨hasPrime32,support8⟩
        have cut32 := take first32
        have cut64 := jump (M:=33788) hR support32 hi (by decide +kernel)
        have first128 := advance (next:=131071) hR support32 (by decide) cut64 (by decide +kernel)
        by_cases hasPrime128 : 131071∈P
        · let known128 := insert 131071 known32
          have support128 : known128⊆P := insert_subset_iff.mpr ⟨hasPrime128,support32⟩
          have cut128 := take first128
          have first256 := advance (next:=228223) hR support128 (by decide) cut128 (by decide +kernel)
          by_cases hasPrime256 : 228223∈P
          · let known256 := insert 228223 known128
            have support256 : known256⊆P := insert_subset_iff.mpr ⟨hasPrime256,support128⟩
            have cut256 := take first256
            have first512 := advance (next:=263167) hR support256 (by decide) cut256 (by decide +kernel)
            by_cases hasPrime512 : 263167∈P
            · let known512 := insert 263167 known256
              have support512 : known512⊆P := insert_subset_iff.mpr ⟨hasPrime512,support256⟩
              have cut512 := take first512
              exact close_state (N:=263168) (lower:=fun r => if r=131071 then 4194271 else 16777216)
                hR support512 (by decide) lo cut512 (by decide +kernel) (by decide)
                (by decide +kernel) (by decide +kernel)
            · have cut512 := skip hasPrime512 first512
              exact close_state (N:=263168) (lower:=fun r => if r=131071 then 4194271 else 16777216)
                hR support256 (by decide) lo cut512 (by decide +kernel) (by decide)
                (by decide +kernel) (by decide +kernel)
          · have cut256 := skip hasPrime256 first256
            exact close_state (N:=228224) (lower:=fun r => if r=131071 then 4194271 else 16777216)
              hR support128 (by decide) lo cut256 (by decide +kernel) (by decide)
              (by decide +kernel) (by decide +kernel)
        · have cut128 := skip hasPrime128 first128
          exact close_state (N:=131072) (lower:=fun r => if r=1783 then 228223 else 16777216)
            hR support32 (by decide) lo cut128 (by decide +kernel) (by decide)
            (by decide +kernel) (by decide +kernel)
      · have cut32 := skip hasPrime32 first32
        exact close_state (N:=16448) (lower:=fun r => if r=1783 then 228223 else 16777216)
          hR support8 (by decide) lo cut32 (by decide +kernel) (by decide)
          (by decide +kernel) (by decide +kernel)
    · have cut8 := skip hasPrime8 first8
      have first17 := advance (next:=8191) hR support2 (by decide) cut8 (by decide +kernel)
      by_cases hasPrime17 : 8191∈P
      · let known17 := insert 8191 known2
        have support17 : known17⊆P := insert_subset_iff.mpr ⟨hasPrime17,support2⟩
        have cut17 := take first17
        have cut34 := jump (M:=10586) hR support17 hi (by decide +kernel)
        have first68 := advance (next:=16381) hR support17 (by decide) cut34 (by decide +kernel)
        by_cases hasPrime68 : 16381∈P
        · let known68 := insert 16381 known17
          have support68 : known68⊆P := insert_subset_iff.mpr ⟨hasPrime68,support17⟩
          have cut68 := take first68
          have cut136 := jump (M:=29925) hR support68 hi (by decide +kernel)
          have first272 := advance (next:=131071) hR support68 (by decide) cut136 (by decide +kernel)
          by_cases hasPrime272 : 131071∈P
          · let known272 := insert 131071 known68
            have support272 : known272⊆P := insert_subset_iff.mpr ⟨hasPrime272,support68⟩
            have cut272 := take first272
            have first544 := advance (next:=228223) hR support272 (by decide) cut272 (by decide +kernel)
            by_cases hasPrime544 : 228223∈P
            · let known544 := insert 228223 known272
              have support544 : known544⊆P := insert_subset_iff.mpr ⟨hasPrime544,support272⟩
              have cut544 := take first544
              exact close_state (N:=228224) (lower:=fun r => if r=991 then 2029567 else if r=131071 then 4194271 else 16777216)
                hR support544 (by decide) lo cut544 (by decide +kernel) (by decide)
                (by decide +kernel) (by decide +kernel)
            · have cut544 := skip hasPrime544 first544
              exact close_state (N:=228224) (lower:=fun r => if r=991 then 2029567 else if r=131071 then 4194271 else 16777216)
                hR support272 (by decide) lo cut544 (by decide +kernel) (by decide)
                (by decide +kernel) (by decide +kernel)
          · have cut272 := skip hasPrime272 first272
            exact close_state (N:=131072) (lower:=fun r => if r=991 then 2029567 else if r=1783 then 228223 else 16777216)
              hR support68 (by decide) lo cut272 (by decide +kernel) (by decide)
              (by decide +kernel) (by decide +kernel)
        · have cut68 := skip hasPrime68 first68
          have first137 := advance (next:=16447) hR support17 (by decide) cut68 (by decide +kernel)
          by_cases hasPrime137 : 16447∈P
          · let known137 := insert 16447 known17
            have support137 : known137⊆P := insert_subset_iff.mpr ⟨hasPrime137,support17⟩
            have cut137 := take first137
            have cut274 := jump (M:=29708) hR support137 hi (by decide +kernel)
            have first548 := advance (next:=131071) hR support137 (by decide) cut274 (by decide +kernel)
            by_cases hasPrime548 : 131071∈P
            · let known548 := insert 131071 known137
              have support548 : known548⊆P := insert_subset_iff.mpr ⟨hasPrime548,support137⟩
              have cut548 := take first548
              have first1096 := advance (next:=228223) hR support548 (by decide) cut548 (by decide +kernel)
              by_cases hasPrime1096 : 228223∈P
              · let known1096 := insert 228223 known548
                have support1096 : known1096⊆P := insert_subset_iff.mpr ⟨hasPrime1096,support548⟩
                have cut1096 := take first1096
                have first2192 := advance (next:=262111) hR support1096 (by decide) cut1096 (by decide +kernel)
                by_cases hasPrime2192 : 262111∈P
                · let known2192 := insert 262111 known1096
                  have support2192 : known2192⊆P := insert_subset_iff.mpr ⟨hasPrime2192,support1096⟩
                  have cut2192 := take first2192
                  have first4384 := advance (next:=263167) hR support2192 (by decide) cut2192 (by decide +kernel)
                  by_cases hasPrime4384 : 263167∈P
                  · let known4384 := insert 263167 known2192
                    have support4384 : known4384⊆P := insert_subset_iff.mpr ⟨hasPrime4384,support2192⟩
                    have cut4384 := take first4384
                    have first8768 := advance (next:=524221) hR support4384 (by decide) cut4384 (by decide +kernel)
                    by_cases hasPrime8768 : 524221∈P
                    · let known8768 := insert 524221 known4384
                      have support8768 : known8768⊆P := insert_subset_iff.mpr ⟨hasPrime8768,support4384⟩
                      have cut8768 := take first8768
                      exact close_state (N:=524222) (lower:=fun r => if r=991 then 2029567 else if r=131071 then 4194271 else 16777216)
                        hR support8768 (by decide) lo cut8768 (by decide +kernel) (by decide)
                        (by decide +kernel) (by decide +kernel)
                    · have cut8768 := skip hasPrime8768 first8768
                      exact close_state (N:=524222) (lower:=fun r => if r=991 then 2029567 else if r=131071 then 4194271 else 16777216)
                        hR support4384 (by decide) lo cut8768 (by decide +kernel) (by decide)
                        (by decide +kernel) (by decide +kernel)
                  · have cut4384 := skip hasPrime4384 first4384
                    exact close_state (N:=263168) (lower:=fun r => if r=991 then 2029567 else if r=131071 then 4194271 else if r=262111 then 524221 else 16777216)
                      hR support2192 (by decide) lo cut4384 (by decide +kernel) (by decide)
                      (by decide +kernel) (by decide +kernel)
                · have cut2192 := skip hasPrime2192 first2192
                  exact close_state (N:=262112) (lower:=fun r => if r=991 then 2029567 else if r=8191 then 1048447 else if r=131071 then 4194271 else 16777216)
                    hR support1096 (by decide) lo cut2192 (by decide +kernel) (by decide)
                    (by decide +kernel) (by decide +kernel)
              · have cut1096 := skip hasPrime1096 first1096
                have first2193 := advance (next:=262111) hR support548 (by decide) cut1096 (by decide +kernel)
                by_cases hasPrime2193 : 262111∈P
                · let known2193 := insert 262111 known548
                  have support2193 : known2193⊆P := insert_subset_iff.mpr ⟨hasPrime2193,support548⟩
                  have cut2193 := take first2193
                  have first4386 := advance (next:=263167) hR support2193 (by decide) cut2193 (by decide +kernel)
                  by_cases hasPrime4386 : 263167∈P
                  · let known4386 := insert 263167 known2193
                    have support4386 : known4386⊆P := insert_subset_iff.mpr ⟨hasPrime4386,support2193⟩
                    have cut4386 := take first4386
                    exact close_state (N:=263168) (lower:=fun r => if r=991 then 2029567 else if r=131071 then 4194271 else if r=262111 then 524221 else 16777216)
                      hR support4386 (by decide) lo cut4386 (by decide +kernel) (by decide)
                      (by decide +kernel) (by decide +kernel)
                  · have cut4386 := skip hasPrime4386 first4386
                    exact close_state (N:=263168) (lower:=fun r => if r=991 then 2029567 else if r=131071 then 4194271 else if r=262111 then 524221 else 16777216)
                      hR support2193 (by decide) lo cut4386 (by decide +kernel) (by decide)
                      (by decide +kernel) (by decide +kernel)
                · have cut2193 := skip hasPrime2193 first2193
                  exact close_state (N:=262112) (lower:=fun r => if r=991 then 2029567 else if r=8191 then 1048447 else if r=131071 then 4194271 else 16777216)
                    hR support548 (by decide) lo cut2193 (by decide +kernel) (by decide)
                    (by decide +kernel) (by decide +kernel)
            · have cut548 := skip hasPrime548 first548
              have first1097 := advance (next:=228223) hR support137 (by decide) cut548 (by decide +kernel)
              by_cases hasPrime1097 : 228223∈P
              · let known1097 := insert 228223 known137
                have support1097 : known1097⊆P := insert_subset_iff.mpr ⟨hasPrime1097,support137⟩
                have cut1097 := take first1097
                exact close_state (N:=228224) (lower:=fun r => if r=991 then 2029567 else if r=8191 then 262111 else 16777216)
                  hR support1097 (by decide) lo cut1097 (by decide +kernel) (by decide)
                  (by decide +kernel) (by decide +kernel)
              · have cut1097 := skip hasPrime1097 first1097
                exact close_state (N:=228224) (lower:=fun r => if r=991 then 2029567 else if r=8191 then 262111 else 16777216)
                  hR support137 (by decide) lo cut1097 (by decide +kernel) (by decide)
                  (by decide +kernel) (by decide +kernel)
          · have cut137 := skip hasPrime137 first137
            exact close_state (N:=16448) (lower:=fun r => if r=991 then 2029567 else if r=1783 then 228223 else if r=8191 then 262111 else 16777216)
              hR support17 (by decide) lo cut137 (by decide +kernel) (by decide)
              (by decide +kernel) (by decide +kernel)
      · have cut17 := skip hasPrime17 first17
        exact close_state (N:=8192) (lower:=fun r => if r=991 then 2029567 else if r=1783 then 228223 else 16777216)
          hR support2 (by decide) lo cut17 (by decide +kernel) (by decide)
          (by decide +kernel) (by decide +kernel)
  · have cut2 := skip hasPrime2 first2
    have first5 := advance (next:=4111) hR support (by decide) cut2 (by decide +kernel)
    by_cases hasPrime5 : 4111∈P
    · let known5 := insert 4111 initial
      have support5 : known5⊆P := insert_subset_iff.mpr ⟨hasPrime5,support⟩
      have cut5 := take first5
      have first10 := advance (next:=7927) hR support5 (by decide) cut5 (by decide +kernel)
      by_cases hasPrime10 : 7927∈P
      · let known10 := insert 7927 known5
        have support10 : known10⊆P := insert_subset_iff.mpr ⟨hasPrime10,support5⟩
        have cut10 := take first10
        have first20 := advance (next:=8191) hR support10 (by decide) cut10 (by decide +kernel)
        by_cases hasPrime20 : 8191∈P
        · let known20 := insert 8191 known10
          have support20 : known20⊆P := insert_subset_iff.mpr ⟨hasPrime20,support10⟩
          have cut20 := take first20
          have first40 := advance (next:=8221) hR support20 (by decide) cut20 (by decide +kernel)
          by_cases hasPrime40 : 8221∈P
          · let known40 := insert 8221 known20
            have support40 : known40⊆P := insert_subset_iff.mpr ⟨hasPrime40,support20⟩
            have cut40 := take first40
            have first80 := advance (next:=16381) hR support40 (by decide) cut40 (by decide +kernel)
            by_cases hasPrime80 : 16381∈P
            · let known80 := insert 16381 known40
              have support80 : known80⊆P := insert_subset_iff.mpr ⟨hasPrime80,support40⟩
              have cut80 := take first80
              have first160 := advance (next:=16447) hR support80 (by decide) cut80 (by decide +kernel)
              by_cases hasPrime160 : 16447∈P
              · let known160 := insert 16447 known80
                have support160 : known160⊆P := insert_subset_iff.mpr ⟨hasPrime160,support80⟩
                have cut160 := take first160
                have cut320 := jump (M:=23631) hR support160 hi (by decide +kernel)
                exact close_state (N:=23631) (lower:=fun r => if r=7927 then 14141767 else if r=8221 then 263071 else 16777216)
                  hR support160 (by decide) lo cut320 (by decide +kernel) (by decide)
                  (by decide +kernel) (by decide +kernel)
              · have cut160 := skip hasPrime160 first160
                exact close_state (N:=16448) (lower:=fun r => if r=7927 then 14141767 else if r=8221 then 263071 else 16777216)
                  hR support80 (by decide) lo cut160 (by decide +kernel) (by decide)
                  (by decide +kernel) (by decide +kernel)
            · have cut80 := skip hasPrime80 first80
              have first161 := advance (next:=16447) hR support40 (by decide) cut80 (by decide +kernel)
              by_cases hasPrime161 : 16447∈P
              · let known161 := insert 16447 known40
                have support161 : known161⊆P := insert_subset_iff.mpr ⟨hasPrime161,support40⟩
                have cut161 := take first161
                exact close_state (N:=16448) (lower:=fun r => if r=7927 then 14141767 else if r=8191 then 262111 else if r=8221 then 263071 else 16777216)
                  hR support161 (by decide) lo cut161 (by decide +kernel) (by decide)
                  (by decide +kernel) (by decide +kernel)
              · have cut161 := skip hasPrime161 first161
                exact close_state (N:=16448) (lower:=fun r => if r=7927 then 14141767 else if r=8191 then 262111 else if r=8221 then 263071 else 16777216)
                  hR support40 (by decide) lo cut161 (by decide +kernel) (by decide)
                  (by decide +kernel) (by decide +kernel)
          · have cut40 := skip hasPrime40 first40
            have first81 := advance (next:=16381) hR support20 (by decide) cut40 (by decide +kernel)
            by_cases hasPrime81 : 16381∈P
            · let known81 := insert 16381 known20
              have support81 : known81⊆P := insert_subset_iff.mpr ⟨hasPrime81,support20⟩
              have cut81 := take first81
              exact close_state (N:=16382) (lower:=fun r => if r=4111 then 32887 else if r=7927 then 14141767 else 16777216)
                hR support81 (by decide) lo cut81 (by decide +kernel) (by decide)
                (by decide +kernel) (by decide +kernel)
            · have cut81 := skip hasPrime81 first81
              exact close_state (N:=16382) (lower:=fun r => if r=4111 then 32887 else if r=7927 then 14141767 else if r=8191 then 262111 else 16777216)
                hR support20 (by decide) lo cut81 (by decide +kernel) (by decide)
                (by decide +kernel) (by decide +kernel)
        · have cut20 := skip hasPrime20 first20
          exact close_state (N:=8192) (lower:=fun r => if r=4111 then 8221 else if r=7927 then 14141767 else 16777216)
            hR support10 (by decide) lo cut20 (by decide +kernel) (by decide)
            (by decide +kernel) (by decide +kernel)
      · have cut10 := skip hasPrime10 first10
        have first21 := advance (next:=8191) hR support5 (by decide) cut10 (by decide +kernel)
        by_cases hasPrime21 : 8191∈P
        · let known21 := insert 8191 known5
          have support21 : known21⊆P := insert_subset_iff.mpr ⟨hasPrime21,support5⟩
          have cut21 := take first21
          have first42 := advance (next:=8221) hR support21 (by decide) cut21 (by decide +kernel)
          by_cases hasPrime42 : 8221∈P
          · let known42 := insert 8221 known21
            have support42 : known42⊆P := insert_subset_iff.mpr ⟨hasPrime42,support21⟩
            have cut42 := take first42
            exact close_state (N:=8222) (lower:=fun r => if r=991 then 1767943 else if r=8191 then 16381 else if r=8221 then 263071 else 16777216)
              hR support42 (by decide) lo cut42 (by decide +kernel) (by decide)
              (by decide +kernel) (by decide +kernel)
          · have cut42 := skip hasPrime42 first42
            exact close_state (N:=8222) (lower:=fun r => if r=991 then 1767943 else if r=4111 then 32887 else if r=8191 then 16381 else 16777216)
              hR support21 (by decide) lo cut42 (by decide +kernel) (by decide)
              (by decide +kernel) (by decide +kernel)
        · have cut21 := skip hasPrime21 first21
          exact close_state (N:=8192) (lower:=fun r => if r=991 then 1767943 else if r=4111 then 8221 else 16777216)
            hR support5 (by decide) lo cut21 (by decide +kernel) (by decide)
            (by decide +kernel) (by decide +kernel)
    · have cut5 := skip hasPrime5 first5
      exact close_state (N:=4112) (lower:=fun r => if r=991 then 7927 else 16777216)
        hR support (by decide) lo cut5 (by decide +kernel) (by decide)
        (by decide +kernel) (by decide +kernel)

end Erdos1052BinaryCertificate

open Erdos1052DonorBudget (repeatedDescendants binary_region binary_seed_valuation)

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R1.H1 := by
  intro fixedExponent
  refine ⟨0,?_⟩
  intro n hc no607 hIndex _
  obtain ⟨hn,hS,he32,ha,ha24,h3,h5,h7,_,h19,h31,_,_,_,_,h223,_⟩ := hc
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hzpf : 257∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hp,E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({257}:Finset ℕ))
  have he : 0<e := hz.factorization_pos_of_dvd hn.2.ne' hzn
  have hE2 : 2≤e := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 257).mpr rfl).2.2
  have he32' : e%32=0 := he32
  have hLarge : 32≤e := Nat.le_of_dvd he (Nat.dvd_of_mod_eq_zero he32')
  have hP (p : ℕ) (h : p∈P) : p.Prime ∧ p≠2 ∧ p≠257 :=
    ⟨(hp p h).1,(hp p h).2,fun eq => (mem_filter.mp h).2 (mem_singleton.mpr eq)⟩
  have dvdMem (p : ℕ) (hp : p.Prime) (h2 : p≠2) (h257 : p≠257) (hd : p∣n) : p∈P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩⟩,
      fun eq => h257 (mem_singleton.mp eq)⟩
  have six : ({3,5,7,19,31,223}:Finset ℕ)⊆P := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact dvdMem _ (by norm_num) (by decide) (by decide) (by assumption)
  have no607P : 607∉P := fun h =>
    no607 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h).1))
  have has991 := (Erdos1052SupportForcing.has607_or_991 hp six ha24 hLarge E).resolve_left no607P
  have hSeed := binary_seed_valuation hp E ha
  have alloc := Erdos1052AllocationWindow.balance_allocation hP E he he32 hSeed six
  change 1 + (∑ p∈P\repeatedDescendants P e,(p+1).factorization 257)≤177 at hIndex
  obtain ⟨hd,in3,out7,out31⟩ := alloc.2.2 has991 hIndex
  have seven : ({3,5,7,19,31,223,991}:Finset ℕ)⊆P := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      first | exact has991 | exact six (by decide)
  obtain ⟨reg,fixed,lo,hi⟩ := binary_region hP E he hSeed ha24 seven no607P hd in3 out7 out31
  exact (Erdos1052BinaryCertificate.no_binary_region reg fixed lo hi).elim
