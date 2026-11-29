import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R2
import Mathlib

/-! Residual path estimates for forcing 607 or 991 in the 19-present branch. -/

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

/- The two preliminary support results, 31 and 223, are taken from
   @albertmorenos's merged reduction #47647. The new nine-state
   calculation forces 607 or 991 once those primes are present. -/
namespace Erdos1052SupportPrereqs

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one
  master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill
  far_step zleaves_one)

theorem zl257 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257) :
    ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3) *
        ((((4111 : ℕ) : ℚ) + 1) / (((4111 : ℕ) : ℚ) - 1) *
          (((2 ^ 5 * 257 : ℕ) : ℚ) / (((2 ^ 5 * 257 : ℕ) : ℚ) - 2))) := by
  refine zleaves_one (z := 257) (s := 5) (q0 := 4111) (by norm_num) (by norm_num) (by norm_num)
    ?_ hLp hleaf
  intro k hk1 hk5 hp
  interval_cases k <;> first | rfl | (norm_num at hp)

theorem close257 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hM : (1 + 1 / (2 : ℚ) ^ 24) * ((1 + (257 : ℚ) ^ 2) / (257 : ℚ) ^ 2) *
      ((β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
        ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3) *
          ((((4111 : ℕ) : ℚ) + 1) / (((4111 : ℕ) : ℚ) - 1) *
            (((2 ^ 5 * 257 : ℕ) : ℚ) / (((2 ^ 5 * 257 : ℕ) : ℚ) - 2))))) < 2) :
    False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hMb : ∏ x ∈ L.filter (fun x => ¬ 257 ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro x hx
      exact (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨hpos x hxL, hBq x hxL⟩
    · exact h1
  have hZ1 : ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x ≤
      ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp hx).1)
  have hZ2 := zl257 (fun x hx => hP x (hLP hx)) hleaf
  have hZ := hZ1.trans hZ2
  have hZ0 : (0 : ℚ) ≤ ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x :=
    Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    have := h1.1; have := h1.2.1; have := h1.2.2.1; have := h1.2.2.2; positivity
  have hLprod : ∏ x ∈ L, β x ≤
      (β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
        ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3) *
          ((((4111 : ℕ) : ℚ) + 1) / (((4111 : ℕ) : ℚ) - 1) *
            (((2 ^ 5 * 257 : ℕ) : ℚ) / (((2 ^ 5 * 257 : ℕ) : ℚ) - 2)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hMb hZ hZ0 hM0
  have hpow : (1 + 1 / (2 : ℚ) ^ m) ≤ 1 + 1 / (2 : ℚ) ^ 24 := by
    have hle : (2 : ℚ) ^ 24 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hdiv : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 24 := one_div_le_one_div_of_le (by positivity) hle
    linarith
  have hkk : (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) ≤
      (1 + (257 : ℚ) ^ 2) / (257 : ℚ) ^ 2 := by
    have hpow2 : (257 : ℚ) ^ 2 ≤ (257 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he
    have hpos2 : (0 : ℚ) < (257 : ℚ) ^ 2 := by positivity
    have hpose : (0 : ℚ) < (257 : ℚ) ^ e := by positivity
    push_cast
    rw [div_le_div_iff₀ hpose hpos2]
    nlinarith
  have hfront : (1 + 1 / (2 : ℚ) ^ m) * (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 24) * ((1 + (257 : ℚ) ^ 2) / (257 : ℚ) ^ 2) :=
    mul_le_mul hpow hkk (by positivity) (by positivity)
  have hL0 : (0 : ℚ) ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have htot := hmain.trans (mul_le_mul hfront hLprod hL0 (by positivity))
  linarith

-- Section 2. Arithmetic helpers and kept-parent lower bounds.
theorem mod3_of_unique {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hno3 : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  have h1 : p % 3 ≠ 0 := fun h0 => hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
    (Nat.dvd_of_mod_eq_zero h0)).symm
  have h2 : p % 3 ≠ 2 := fun h2 => hno3 (Nat.dvd_of_mod_eq_zero (by omega))
  omega


-- Section 1b. Lower bounds for kept parents (each candidate below the bound is excluded explicitly).

theorem nx19_151 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 19 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 19 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({37} : Finset ℕ))
    : 151 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 9 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem nx7_223 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hx : ∀ q ∈ ({13} : Finset ℕ), ¬ q ∣ p + 1)
    (hne : p ∉ ({13} : Finset ℕ))
    : 223 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 33 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 13 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem nx37_3181 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 37 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 37 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hx : ∀ q ∈ ({13, 31} : Finset ℕ), ¬ q ∣ p + 1)
    (hne : p ∉ ({73} : Finset ℕ))
    : 3181 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 87 := by omega
  obtain rfl : p = 37 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 11 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 31 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem nx127_39877 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 127 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 127 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hx : ∀ q ∈ ({13, 31} : Finset ℕ), ¬ q ∣ p + 1)
    : 39877 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 315 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 13 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 31 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 37 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 29 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 61 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 73 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 103 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 17 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 71 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 37 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem nx7_1777 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hx : ∀ q ∈ ({13, 19, 31, 43, 61, 67, 73} : Finset ℕ), ¬ q ∣ p + 1)
    (hne : p ∉ ({13, 223} : Finset ℕ))
    : 1777 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 255 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 13 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 31 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 43 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 13 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 61 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 67 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 73 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 19 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

-- Section 2. Facts shared by every case of the branch `3, 5, 7, 19 ∈ P`, `13 ∉ P`.

theorem base_facts {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) :
    (∀ p ∈ P, 3 ∣ p + 1 → p = 5) ∧ (∀ p ∈ P, 5 ∣ p + 1 → p = 19) ∧
    (∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1) ∧
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1) ∧
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1) ∧
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → q ∈ P) ∧
    (∀ p ∈ P, ∀ p' ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → q ∣ p' + 1 →
      p = p') := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have n257 : ∀ q : ℕ, q ≠ 257 → q ∉ ({257} : Finset ℕ) := fun q hq h =>
    hq (Finset.mem_singleton.mp h)
  have hu3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp h3p =>
    F3 3 (by norm_num) (by norm_num) (by decide) p hp 5 h5P h3p (by decide)
  have hu5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp h5p =>
    F3 5 (by norm_num) (by norm_num) (by decide) p hp 19 h19P h5p (by decide)
  have hmod : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 := fun p hp hp3 hp5 =>
    mod3_of_unique (hP p hp).1 hp3 (fun h3p => hp5 (hu3 p hp h3p))
  refine ⟨hu3, hu5, hmod, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq hq2 hq257 hq3 hq5 hd
    have hqP := F1 q hq hq2 (n257 q hq257) p hp hd
    have := hmod q hqP (by omega) hq5
    omega
  · intro p hp q hq hq2 hq257
    exact F6 q hq hq2 (n257 q hq257) p hp
  · intro p hp q hq hq2 hq257 hd
    exact F1 q hq hq2 (n257 q hq257) p hp hd
  · intro p hp p' hp' q hq hq2 hq257 hd hd'
    exact F3 q hq hq2 (n257 q hq257) p hp p' hp' hd hd'

theorem ne35_of_dvd {p c : ℕ} (hc : 7 ≤ c) (hd : c ∣ p + 1) : p ≠ 3 ∧ p ≠ 5 := by
  constructor
  · rintro rfl
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  · rintro rfl
    have := Nat.le_of_dvd (by norm_num) hd
    obtain ⟨k, hk⟩ := hd
    have hk1 : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · nlinarith
    subst hk1
    omega

-- Section 3. The four leaves of the branch `31 ∉ P`.

/-- `127 ∉ P`, `37 ∉ P`. -/
theorem leafA {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P) (h31P : 31 ∉ P)
    (h127P : 127 ∉ P) (h37P : 37 ∉ P) : False := by
  classical
  obtain ⟨hu3, hu5, hmod, hbad, hsq, hF1, -⟩ := base_facts hP E h5P h19P
  have hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp h =>
    h13P (hF1 p hp 13 (by norm_num) (by norm_num) (by norm_num) h)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5 * (20 / 19 * (152 / 150))
    else if x = 5 then 6 / 5 * (20 / 19 * (152 / 150))
    else if x = 19 then 20 / 19 * (152 / 150)
    else if x = 7 then 8 / 7 * (224 / 222)
    else if x = 31 then 1
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
    have hp127 : p ≠ 127 := fun h => h127P (h ▸ hp)
    by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
    by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
    by_cases e3 : p = 19; · subst e3; simp [β]; norm_num
    by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
    simp only [β, e1, e2, e3, e4, hp31, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
    have hc127 : c ≠ 127 := fun h => h127P (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 19 ∨ c = 7 := by
      by_contra hcon; push Not at hcon
      simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2, hc31, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl
    · rw [hu3 p hp hd]; simp [β]; norm_num
    · rw [hu5 p hp hd]; simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx19_151 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h37P hp)
      exact far_step (c := 19) (N := 151) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx7_223 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact hno13 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h13P hp)
      exact far_step (c := 7) (N := 223) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

/-- `127 ∉ P`, `37 ∈ P`, `73 ∉ P`. -/
theorem leafB {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P) (h31P : 31 ∉ P)
    (h127P : 127 ∉ P) (h37P : 37 ∈ P) (h73P : 73 ∉ P) : False := by
  classical
  obtain ⟨hu3, hu5, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E h5P h19P
  have hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp h =>
    h13P (hF1 p hp 13 (by norm_num) (by norm_num) (by norm_num) h)
  have hno31 : ∀ p ∈ P, ¬ 31 ∣ p + 1 := fun p hp h =>
    h31P (hF1 p hp 31 (by norm_num) (by norm_num) (by norm_num) h)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))
    else if x = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))
    else if x = 19 then 20 / 19 * (38 / 37 * (3182 / 3180))
    else if x = 37 then 38 / 37 * (3182 / 3180)
    else if x = 7 then 8 / 7 * (224 / 222)
    else if x = 31 then 1
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
    have hp127 : p ≠ 127 := fun h => h127P (h ▸ hp)
    by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
    by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
    by_cases e3 : p = 19; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 37; · subst e5; simp [β]; norm_num
    by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
    simp only [β, e1, e2, e3, e5, e4, hp31, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
    have hc127 : c ≠ 127 := fun h => h127P (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 19 ∨ c = 37 ∨ c = 7 := by
      by_contra hcon; push Not at hcon
      simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2, hc31, hc127,
        ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl
    · rw [hu3 p hp hd]; simp [β]; norm_num
    · rw [hu5 p hp hd]; simp [β]; norm_num
    · rw [hF3 p hp 37 h37P 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)]
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx37_3181 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hno13 p hp
          · exact hno31 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h73P hp)
      exact far_step (c := 37) (N := 3181) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx7_223 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact hno13 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h13P hp)
      exact far_step (c := 7) (N := 223) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

/-- `127 ∈ P`, `37 ∉ P`. -/
theorem leafC {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P) (h31P : 31 ∉ P)
    (h37P : 37 ∉ P) : False := by
  classical
  obtain ⟨hu3, hu5, hmod, hbad, hsq, hF1, -⟩ := base_facts hP E h5P h19P
  have hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp h =>
    h13P (hF1 p hp 13 (by norm_num) (by norm_num) (by norm_num) h)
  have hno31 : ∀ p ∈ P, ¬ 31 ∣ p + 1 := fun p hp h =>
    h31P (hF1 p hp 31 (by norm_num) (by norm_num) (by norm_num) h)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5 * (20 / 19 * (152 / 150))
    else if x = 5 then 6 / 5 * (20 / 19 * (152 / 150))
    else if x = 19 then 20 / 19 * (152 / 150)
    else if x = 7 then 8 / 7 * (224 / 222)
    else if x = 127 then 128 / 127 * (39878 / 39876)
    else if x = 31 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
    by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
    by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
    by_cases e3 : p = 19; · subst e3; simp [β]; norm_num
    by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
    by_cases e5 : p = 127; · subst e5; simp [β]; norm_num
    simp only [β, e1, e2, e3, e4, e5, hp31, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 19 ∨ c = 7 ∨ c = 127 := by
      by_contra hcon; push Not at hcon
      simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2, hc31,
        ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl
    · rw [hu3 p hp hd]; simp [β]; norm_num
    · rw [hu5 p hp hd]; simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx19_151 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h37P hp)
      exact far_step (c := 19) (N := 151) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx7_223 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact hno13 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h13P hp)
      exact far_step (c := 7) (N := 223) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx127_39877 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hno13 p hp
          · exact hno31 p hp)
      exact far_step (c := 127) (N := 39877) (by norm_num) hfar (hBd p hp).2
        (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

/-- `127 ∈ P`, `37 ∈ P`, `73 ∉ P`, `223 ∉ P`. -/
theorem leafD {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P) (h31P : 31 ∉ P)
    (h37P : 37 ∈ P) (h73P : 73 ∉ P) (h223P : 223 ∉ P) : False := by
  classical
  obtain ⟨hu3, hu5, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E h5P h19P
  have hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp h =>
    h13P (hF1 p hp 13 (by norm_num) (by norm_num) (by norm_num) h)
  have hno31 : ∀ p ∈ P, ¬ 31 ∣ p + 1 := fun p hp h =>
    h31P (hF1 p hp 31 (by norm_num) (by norm_num) (by norm_num) h)
  have hno73 : ∀ p ∈ P, ¬ 73 ∣ p + 1 := fun p hp h =>
    h73P (hF1 p hp 73 (by norm_num) (by norm_num) (by norm_num) h)
  -- `43`, `61`, `67` are not in `P`: their successors carry `11`, `31`, `17`.
  have hno43 : ∀ p ∈ P, ¬ 43 ∣ p + 1 := fun p hp h => by
    have h43 := hF1 p hp 43 (by norm_num) (by norm_num) (by norm_num) h
    exact hbad 43 h43 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hno61 : ∀ p ∈ P, ¬ 61 ∣ p + 1 := fun p hp h => by
    have h61 := hF1 p hp 61 (by norm_num) (by norm_num) (by norm_num) h
    exact hno31 61 h61 (by norm_num)
  have hno67 : ∀ p ∈ P, ¬ 67 ∣ p + 1 := fun p hp h => by
    have h67 := hF1 p hp 67 (by norm_num) (by norm_num) (by norm_num) h
    exact hbad 67 h67 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))
    else if x = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))
    else if x = 19 then 20 / 19 * (38 / 37 * (3182 / 3180))
    else if x = 37 then 38 / 37 * (3182 / 3180)
    else if x = 7 then 8 / 7 * (1778 / 1776)
    else if x = 127 then 128 / 127 * (39878 / 39876)
    else if x = 31 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
    by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
    by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
    by_cases e3 : p = 19; · subst e3; simp [β]; norm_num
    by_cases e6 : p = 37; · subst e6; simp [β]; norm_num
    by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
    by_cases e5 : p = 127; · subst e5; simp [β]; norm_num
    simp only [β, e1, e2, e3, e6, e4, e5, hp31, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 19 ∨ c = 37 ∨ c = 7 ∨ c = 127 := by
      by_contra hcon; push Not at hcon
      simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1, hcon.2.2.2.2.2,
        hc31, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hu3 p hp hd]; simp [β]; norm_num
    · rw [hu5 p hp hd]; simp [β]; norm_num
    · rw [hF3 p hp 37 h37P 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)]
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx37_3181 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hno13 p hp
          · exact hno31 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h73P hp)
      exact far_step (c := 37) (N := 3181) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx7_1777 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hno13 p hp
          · intro h19
            have := hF3 p hp 37 h37P 19 (by norm_num) (by norm_num) (by norm_num) h19 (by norm_num)
            subst this
            norm_num at hd
          · exact hno31 p hp
          · exact hno43 p hp
          · exact hno61 p hp
          · exact hno67 p hp
          · exact hno73 p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact h13P hp
          · exact h223P hp)
      exact far_step (c := 7) (N := 1777) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx127_39877 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hno13 p hp
          · exact hno31 p hp)
      exact far_step (c := 127) (N := 39877) (by norm_num) hfar (hBd p hp).2
        (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

/-- The whole branch `31 ∉ P` is impossible. -/
theorem no31 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P)
    (h31P : 31 ∉ P) : False := by
  have hz : Nat.Prime 257 := by norm_num
  by_cases h37P : 37 ∈ P
  · have h73P : 73 ∉ P := fun h73P => by
      have hsub : ({3, 5, 7, 19, 37, 73} : Finset ℕ) ⊆ P := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      exact lower_kill hP hz E hsub (by norm_num)
    by_cases h127P : 127 ∈ P
    · have h223P : 223 ∉ P := fun h223P => by
        have hsub : ({3, 5, 7, 19, 37, 127, 223} : Finset ℕ) ⊆ P := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        exact lower_kill hP hz E hsub (by norm_num)
      exact leafD hP hm he E h5P h19P h13P h31P h37P h73P h223P
    · exact leafB hP hm he E h5P h19P h13P h31P h127P h37P h73P
  · by_cases h127P : 127 ∈ P
    · exact leafC hP hm he E h5P h19P h13P h31P h37P
    · exact leafA hP hm he E h5P h19P h13P h31P h127P h37P

-- Section 3b. The branch `31 ∈ P`, `223 ∉ P` (generated case tree).

theorem b223_nx1 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 1213 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 1213 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 14761 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 14 := by omega
  obtain rfl : p = 1213 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega

theorem b223_nx2 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 3463 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 3463 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 22162 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 8 := by omega
  obtain rfl : p = 3463 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega

theorem b223_leaf1 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hI_433 : 433 ∈ P) (hI_607 : 607 ∈ P) (hI_1213 : 1213 ∈ P) (hI_3463 : 3463 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (3779072 / 2237985)
    else if x = 5 then (944768 / 745995)
    else if x = 7 then (87942784 / 76743543)
    else if x = 19 then (472384 / 447597)
    else if x = 31 then (32 / 31)
    else if x = 433 then (76949936 / 76743543)
    else if x = 607 then (2243824 / 2237985)
    else if x = 1213 then (4480267 / 4475970)
    else if x = 3463 then (76772632 / 76743543)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => hX_127 (h ▸ hp)
    by_cases e3 : p = 3; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp [β]; norm_num
    by_cases e19 : p = 19; · subst e19; simp [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp [β]; norm_num
    by_cases e433 : p = 433; · subst e433; simp [β]; norm_num
    by_cases e607 : p = 607; · subst e607; simp [β]; norm_num
    by_cases e1213 : p = 1213; · subst e1213; simp [β]; norm_num
    by_cases e3463 : p = 3463; · subst e3463; simp [β]; norm_num
    simp only [β, e3, e5, e7, e19, e31, e433, e607, e1213, e3463, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => hX_127 (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 433 ∨ c = 607 ∨ c = 1213 ∨ c = 3463 := by
      by_contra hcon; push Not at hcon
      obtain ⟨n3, n5, n7, n19, n31, n433, n607, n1213, n3463⟩ := hcon
      simp only [β, n3, n5, n7, n19, n31, n433, n607, n1213, n3463, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e := hF3 p hp 5 hI_5 3 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 19 hI_19 5 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 433 hI_433 7 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 607 hI_607 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 433 hI_433 31 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num)
    · have e := hF3 p hp 3463 hI_3463 433 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 1213 hI_1213 607 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx1 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 1213) (N := 14761) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx2 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 3463) (N := 22162) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

theorem b223_nx3 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 1213 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 1213 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 7235 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 7 := by omega
  obtain rfl : p = 1213 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega

theorem b223_nx4 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 433 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 433 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({3463} : Finset ℕ))
    : 8403 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 21 := by omega
  obtain rfl : p = 433 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem b223_leaf2 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hI_433 : 433 ∈ P) (hI_607 : 607 ∈ P) (hI_1213 : 1213 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) (hX_3463 : 3463 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (7409664 / 4387421)
    else if x = 5 then (5557248 / 4387421)
    else if x = 7 then (2084192 / 1819033)
    else if x = 19 then (4631040 / 4387421)
    else if x = 31 then (32 / 31)
    else if x = 433 then (1823668 / 1819033)
    else if x = 607 then (4399488 / 4387421)
    else if x = 1213 then (4392252 / 4387421)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => hX_127 (h ▸ hp)
    by_cases e3 : p = 3; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp [β]; norm_num
    by_cases e19 : p = 19; · subst e19; simp [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp [β]; norm_num
    by_cases e433 : p = 433; · subst e433; simp [β]; norm_num
    by_cases e607 : p = 607; · subst e607; simp [β]; norm_num
    by_cases e1213 : p = 1213; · subst e1213; simp [β]; norm_num
    simp only [β, e3, e5, e7, e19, e31, e433, e607, e1213, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => hX_127 (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 433 ∨ c = 607 ∨ c = 1213 := by
      by_contra hcon; push Not at hcon
      obtain ⟨n3, n5, n7, n19, n31, n433, n607, n1213⟩ := hcon
      simp only [β, n3, n5, n7, n19, n31, n433, n607, n1213, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e := hF3 p hp 5 hI_5 3 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 19 hI_19 5 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 433 hI_433 7 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 607 hI_607 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 433 hI_433 31 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx4 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl)
          · exact hX_3463 hp)
      exact far_step (c := 433) (N := 8403) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · have e := hF3 p hp 1213 hI_1213 607 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx3 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 1213) (N := 7235) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

theorem b223_nx5 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 607 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 607 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({1213} : Finset ℕ))
    : 2629 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 6 := by omega
  obtain rfl : p = 607 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · omega
  · omega

theorem b223_nx6 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 433 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 433 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 3462 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 9 := by omega
  obtain rfl : p = 433 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem b223_leaf3 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hI_433 : 433 ∈ P) (hI_607 : 607 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) (hX_1213 : 1213 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (673280 / 398799)
    else if x = 5 then (168320 / 132933)
    else if x = 7 then (1717648 / 1498613)
    else if x = 19 then (420800 / 398799)
    else if x = 31 then (32 / 31)
    else if x = 433 then (1502942 / 1498613)
    else if x = 607 then (399760 / 398799)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => hX_127 (h ▸ hp)
    by_cases e3 : p = 3; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp [β]; norm_num
    by_cases e19 : p = 19; · subst e19; simp [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp [β]; norm_num
    by_cases e433 : p = 433; · subst e433; simp [β]; norm_num
    by_cases e607 : p = 607; · subst e607; simp [β]; norm_num
    simp only [β, e3, e5, e7, e19, e31, e433, e607, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => hX_127 (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 433 ∨ c = 607 := by
      by_contra hcon; push Not at hcon
      obtain ⟨n3, n5, n7, n19, n31, n433, n607⟩ := hcon
      simp only [β, n3, n5, n7, n19, n31, n433, n607, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e := hF3 p hp 5 hI_5 3 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 19 hI_19 5 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 433 hI_433 7 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 607 hI_607 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 433 hI_433 31 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx6 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 433) (N := 3462) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx5 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl)
          · exact hX_1213 hp)
      exact far_step (c := 607) (N := 2629) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

theorem b223_nx7 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 19 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 19 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({37, 151, 607} : Finset ℕ))
    : 1094 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 59 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · omega

theorem b223_nx8 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 433 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 433 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 1730 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 5 := by omega
  obtain rfl : p = 433 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega

theorem b223_leaf4 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hI_433 : 433 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) (hX_607 : 607 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (35040 / 20767)
    else if x = 5 then (26280 / 20767)
    else if x = 7 then (858576 / 748657)
    else if x = 19 then (21900 / 20767)
    else if x = 31 then (32 / 31)
    else if x = 433 then (107322 / 106951)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => hX_127 (h ▸ hp)
    by_cases e3 : p = 3; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp [β]; norm_num
    by_cases e19 : p = 19; · subst e19; simp [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp [β]; norm_num
    by_cases e433 : p = 433; · subst e433; simp [β]; norm_num
    simp only [β, e3, e5, e7, e19, e31, e433, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => hX_127 (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 433 := by
      by_contra hcon; push Not at hcon
      obtain ⟨n3, n5, n7, n19, n31, n433⟩ := hcon
      simp only [β, n3, n5, n7, n19, n31, n433, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
    · have e := hF3 p hp 5 hI_5 3 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 19 hI_19 5 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 433 hI_433 7 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx7 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl)
          · exact hX_37 hp
          · exact hX_151 hp
          · exact hX_607 hp)
      exact far_step (c := 19) (N := 1094) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · have e := hF3 p hp 433 hI_433 31 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx8 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 433) (N := 1730) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

theorem b223_nx9 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 607 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 607 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 1213 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 3 := by omega
  obtain rfl : p = 607 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · omega
  · omega

theorem b223_nx10 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({13, 181, 223, 433, 601, 727, 853, 937, 1021, 1063, 1777, 2113, 2281, 2953, 3121} : Finset ℕ))
    : 3188 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 457 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega

theorem b223_nx11 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 991 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 991 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 5547 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 7 := by omega
  obtain rfl : p = 991 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega

theorem b223_leaf5 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hI_607 : 607 ∈ P) (hI_991 : 991 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) (hX_433 : 433 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  have hn_181 : 181 ∉ P := fun hq => hX_13 (hF1 181 hq 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_11 : 11 ∉ P := fun hq => by have := hmod 11 hq (by norm_num) (by norm_num); norm_num at this
  have hn_43 : 43 ∉ P := fun hq => hn_11 (hF1 43 hq 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_601 : 601 ∉ P := fun hq => hn_43 (hF1 601 hq 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_727 : 727 ∉ P := fun hq => hX_13 (hF1 727 hq 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_853 : 853 ∉ P := fun hq => hX_61 (hF1 853 hq 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_17 : 17 ∉ P := fun hq => by have := hmod 17 hq (by norm_num) (by norm_num); norm_num at this
  have hn_67 : 67 ∉ P := fun hq => hn_17 (hF1 67 hq 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_937 : 937 ∉ P := fun hq => hn_67 (hF1 937 hq 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_73 : 73 ∉ P := fun hq => hX_37 (hF1 73 hq 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_1021 : 1021 ∉ P := fun hq => hn_73 (hF1 1021 hq 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_1063 : 1063 ∉ P := fun hq => by have := hF3 1063 hq 607 hI_607 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); norm_num at this
  have hn_1777 : 1777 ∉ P := fun hq => hX_127 (hF1 1777 hq 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_2113 : 2113 ∉ P := fun hq => hX_151 (hF1 2113 hq 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_41 : 41 ∉ P := fun hq => by have := hmod 41 hq (by norm_num) (by norm_num); norm_num at this
  have hn_163 : 163 ∉ P := fun hq => hn_41 (hF1 163 hq 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_2281 : 2281 ∉ P := fun hq => hn_163 (hF1 2281 hq 163 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_53 : 53 ∉ P := fun hq => by have := hmod 53 hq (by norm_num) (by norm_num); norm_num at this
  have hn_211 : 211 ∉ P := fun hq => hn_53 (hF1 211 hq 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_2953 : 2953 ∉ P := fun hq => hn_211 (hF1 2953 hq 211 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_3121 : 3121 ∉ P := fun hq => hX_223 (hF1 3121 hq 223 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (512 / 303)
    else if x = 5 then (128 / 101)
    else if x = 7 then (25512 / 22309)
    else if x = 19 then (320 / 303)
    else if x = 31 then (2840576 / 2748043)
    else if x = 607 then (304 / 303)
    else if x = 991 then (2751808 / 2748043)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => hX_127 (h ▸ hp)
    by_cases e3 : p = 3; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp [β]; norm_num
    by_cases e19 : p = 19; · subst e19; simp [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp [β]; norm_num
    by_cases e607 : p = 607; · subst e607; simp [β]; norm_num
    by_cases e991 : p = 991; · subst e991; simp [β]; norm_num
    simp only [β, e3, e5, e7, e19, e31, e607, e991, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => hX_127 (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 607 ∨ c = 991 := by
      by_contra hcon; push Not at hcon
      obtain ⟨n3, n5, n7, n19, n31, n607, n991⟩ := hcon
      simp only [β, n3, n5, n7, n19, n31, n607, n991, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e := hF3 p hp 5 hI_5 3 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 19 hI_19 5 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx10 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hX_13 hp
          · exact hn_181 hp
          · exact hX_223 hp
          · exact hX_433 hp
          · exact hn_601 hp
          · exact hn_727 hp
          · exact hn_853 hp
          · exact hn_937 hp
          · exact hn_1021 hp
          · exact hn_1063 hp
          · exact hn_1777 hp
          · exact hn_2113 hp
          · exact hn_2281 hp
          · exact hn_2953 hp
          · exact hn_3121 hp)
      exact far_step (c := 7) (N := 3188) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · have e := hF3 p hp 607 hI_607 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 991 hI_991 31 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx9 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 607) (N := 1213) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx11 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 991) (N := 5547) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

theorem b223_nx12 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 607 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 607 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    : 1213 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 3 := by omega
  obtain rfl : p = 607 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · omega
  · omega

theorem b223_nx13 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({13, 181, 223, 433, 601, 727, 853, 937, 1021, 1063} : Finset ℕ))
    : 1568 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 226 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega

theorem b223_nx14 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 31 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 31 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({61, 991, 2293} : Finset ℕ))
    : 2774 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 91 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega

theorem b223_leaf6 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hI_607 : 607 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) (hX_433 : 433 ∉ P) (hX_991 : 991 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  have hn_181 : 181 ∉ P := fun hq => hX_13 (hF1 181 hq 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_11 : 11 ∉ P := fun hq => by have := hmod 11 hq (by norm_num) (by norm_num); norm_num at this
  have hn_43 : 43 ∉ P := fun hq => hn_11 (hF1 43 hq 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_601 : 601 ∉ P := fun hq => hn_43 (hF1 601 hq 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_727 : 727 ∉ P := fun hq => hX_13 (hF1 727 hq 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_853 : 853 ∉ P := fun hq => hX_61 (hF1 853 hq 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_17 : 17 ∉ P := fun hq => by have := hmod 17 hq (by norm_num) (by norm_num); norm_num at this
  have hn_67 : 67 ∉ P := fun hq => hn_17 (hF1 67 hq 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_937 : 937 ∉ P := fun hq => hn_67 (hF1 937 hq 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_73 : 73 ∉ P := fun hq => hX_37 (hF1 73 hq 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_1021 : 1021 ∉ P := fun hq => hn_73 (hF1 1021 hq 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_1063 : 1063 ∉ P := fun hq => by have := hF3 1063 hq 607 hI_607 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); norm_num at this
  have hn_2293 : 2293 ∉ P := fun hq => hX_37 (hF1 2293 hq 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (512 / 303)
    else if x = 5 then (128 / 101)
    else if x = 7 then (12552 / 10969)
    else if x = 19 then (320 / 303)
    else if x = 31 then (88800 / 85963)
    else if x = 607 then (304 / 303)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => hX_127 (h ▸ hp)
    by_cases e3 : p = 3; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp [β]; norm_num
    by_cases e19 : p = 19; · subst e19; simp [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp [β]; norm_num
    by_cases e607 : p = 607; · subst e607; simp [β]; norm_num
    simp only [β, e3, e5, e7, e19, e31, e607, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => hX_127 (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 607 := by
      by_contra hcon; push Not at hcon
      obtain ⟨n3, n5, n7, n19, n31, n607⟩ := hcon
      simp only [β, n3, n5, n7, n19, n31, n607, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
    · have e := hF3 p hp 5 hI_5 3 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 19 hI_19 5 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx13 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hX_13 hp
          · exact hn_181 hp
          · exact hX_223 hp
          · exact hX_433 hp
          · exact hn_601 hp
          · exact hn_727 hp
          · exact hn_853 hp
          · exact hn_937 hp
          · exact hn_1021 hp
          · exact hn_1063 hp)
      exact far_step (c := 7) (N := 1568) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · have e := hF3 p hp 607 hI_607 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx14 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl)
          · exact hX_61 hp
          · exact hX_991 hp
          · exact hn_2293 hp)
      exact far_step (c := 31) (N := 2774) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx12 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
      exact far_step (c := 607) (N := 1213) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

theorem b223_nx15 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 19 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 19 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({37, 151, 607} : Finset ℕ))
    : 1437 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 77 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 17 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega

theorem b223_nx16 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({13, 181, 223, 433, 601, 727, 853, 937, 1021} : Finset ℕ))
    : 1063 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 153 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem b223_nx17 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 31 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 31 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({61} : Finset ℕ))
    : 991 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 33 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem b223_leaf7 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) (hX_433 : 433 ∉ P) (hX_607 : 607 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  have hn_181 : 181 ∉ P := fun hq => hX_13 (hF1 181 hq 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_11 : 11 ∉ P := fun hq => by have := hmod 11 hq (by norm_num) (by norm_num); norm_num at this
  have hn_43 : 43 ∉ P := fun hq => hn_11 (hF1 43 hq 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_601 : 601 ∉ P := fun hq => hn_43 (hF1 601 hq 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_727 : 727 ∉ P := fun hq => hX_13 (hF1 727 hq 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_853 : 853 ∉ P := fun hq => hX_61 (hF1 853 hq 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_17 : 17 ∉ P := fun hq => by have := hmod 17 hq (by norm_num) (by norm_num); norm_num at this
  have hn_67 : 67 ∉ P := fun hq => hn_17 (hF1 67 hq 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_937 : 937 ∉ P := fun hq => hn_67 (hF1 937 hq 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_73 : 73 ∉ P := fun hq => hX_37 (hF1 73 hq 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hn_1021 : 1021 ∉ P := fun hq => hn_73 (hF1 1021 hq 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (11504 / 6821)
    else if x = 5 then (8628 / 6821)
    else if x = 7 then (608 / 531)
    else if x = 19 then (7190 / 6821)
    else if x = 31 then (512 / 495)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => hX_127 (h ▸ hp)
    by_cases e3 : p = 3; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 5; · subst e5; simp [β]; norm_num
    by_cases e7 : p = 7; · subst e7; simp [β]; norm_num
    by_cases e19 : p = 19; · subst e19; simp [β]; norm_num
    by_cases e31 : p = 31; · subst e31; simp [β]; norm_num
    simp only [β, e3, e5, e7, e19, e31, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => hX_127 (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 := by
      by_contra hcon; push Not at hcon
      obtain ⟨n3, n5, n7, n19, n31⟩ := hcon
      simp only [β, n3, n5, n7, n19, n31, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl
    · have e := hF3 p hp 5 hI_5 3 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · have e := hF3 p hp 19 hI_19 5 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
      subst e
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx16 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hX_13 hp
          · exact hn_181 hp
          · exact hX_223 hp
          · exact hX_433 hp
          · exact hn_601 hp
          · exact hn_727 hp
          · exact hn_853 hp
          · exact hn_937 hp
          · exact hn_1021 hp)
      exact far_step (c := 7) (N := 1063) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx15 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl)
          · exact hX_37 hp
          · exact hX_151 hp
          · exact hX_607 hp)
      exact far_step (c := 19) (N := 1437) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := b223_nx17 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl)
          · exact hX_61 hp)
      exact far_step (c := 31) (N := 991) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

theorem no223 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hI_3 : 3 ∈ P) (hI_5 : 5 ∈ P) (hI_7 : 7 ∈ P) (hI_19 : 19 ∈ P) (hI_31 : 31 ∈ P) (hX_13 : 13 ∉ P) (hX_37 : 37 ∉ P) (hX_61 : 61 ∉ P) (hX_127 : 127 ∉ P) (hX_151 : 151 ∉ P) (hX_223 : 223 ∉ P) : False := by
  classical
  obtain ⟨-, -, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E hI_5 hI_19
  by_cases hI_433 : 433 ∈ P
  · by_cases hI_607 : 607 ∈ P
    · by_cases hI_1213 : 1213 ∈ P
      · by_cases hI_3463 : 3463 ∈ P
        · exact b223_leaf1 hP hm he E hI_3 hI_5 hI_7 hI_19 hI_31 hI_433 hI_607 hI_1213 hI_3463 hX_13 hX_37 hX_61 hX_127 hX_151 hX_223
        · have hX_3463 : 3463 ∉ P := hI_3463
          exact b223_leaf2 hP hm he E hI_3 hI_5 hI_7 hI_19 hI_31 hI_433 hI_607 hI_1213 hX_13 hX_37 hX_61 hX_127 hX_151 hX_223 hX_3463
      · have hX_1213 : 1213 ∉ P := hI_1213
        exact b223_leaf3 hP hm he E hI_3 hI_5 hI_7 hI_19 hI_31 hI_433 hI_607 hX_13 hX_37 hX_61 hX_127 hX_151 hX_223 hX_1213
    · have hX_607 : 607 ∉ P := hI_607
      exact b223_leaf4 hP hm he E hI_3 hI_5 hI_7 hI_19 hI_31 hI_433 hX_13 hX_37 hX_61 hX_127 hX_151 hX_223 hX_607
  · have hX_433 : 433 ∉ P := hI_433
    by_cases hI_607 : 607 ∈ P
    · by_cases hI_991 : 991 ∈ P
      · exact b223_leaf5 hP hm he E hI_3 hI_5 hI_7 hI_19 hI_31 hI_607 hI_991 hX_13 hX_37 hX_61 hX_127 hX_151 hX_223 hX_433
      · have hX_991 : 991 ∉ P := hI_991
        exact b223_leaf6 hP hm he E hI_3 hI_5 hI_7 hI_19 hI_31 hI_607 hX_13 hX_37 hX_61 hX_127 hX_151 hX_223 hX_433 hX_991
    · have hX_607 : 607 ∉ P := hI_607
      exact b223_leaf7 hP hm he E hI_3 hI_5 hI_7 hI_19 hI_31 hX_13 hX_37 hX_61 hX_127 hX_151 hX_223 hX_433 hX_607

-- Section 4. Assembly.

end Erdos1052SupportPrereqs

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill)

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R2.H1 := by
  intro n hc
  obtain ⟨hn,hS,he32,_,ha24,h3,h5,h7,h13,h19⟩ := hc
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hz : Nat.Prime 257 := by norm_num
  have hzpf : 257∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2≤n.factorization 257 :=
    (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 257).mpr rfl).2.2
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r∈({257}:Finset ℕ))
  have memDvd (p : ℕ) (hp : p∈P) : p∣n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have dvdMem (p : ℕ) (hp : p.Prime) (h2 : p≠2) (h257 : p≠257) (hd : p∣n) : p∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,
      Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩⟩,by simpa using h257⟩
  have h3P := dvdMem 3 (by norm_num) (by decide) (by decide) h3
  have h5P := dvdMem 5 (by norm_num) (by decide) (by decide) h5
  have h7P := dvdMem 7 (by norm_num) (by decide) (by decide) h7
  have h19P := dvdMem 19 (by norm_num) (by decide) (by decide) h19
  have h13P : 13∉P := fun h => h13 (memDvd 13 h)
  have h31P : 31∈P := by
    by_contra h
    exact Erdos1052SupportPrereqs.no31 hP ha24 he2 E h3P h5P h7P h19P h13P h
  have killed : ∀ q∈({37,61,127,151}:Finset ℕ), q∉P := by
    intro q hq hqp
    have hsub : ({3,5,7,19,31,q}:Finset ℕ)⊆P := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    refine lower_kill hP hz E hsub ?_
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  have h223P : 223∈P := by
    by_contra h
    exact Erdos1052SupportPrereqs.no223 hP ha24 he2 E h3P h5P h7P h19P h31P h13P
      (killed 37 (by decide)) (killed 61 (by decide)) (killed 127 (by decide)) (killed 151 (by decide)) h
  have six : ({3,5,7,19,31,223}:Finset ℕ)⊆P := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have hLargeE : 32≤n.factorization 257 := by omega
  have alternatives := Erdos1052SupportForcing.has607_or_991 hP six ha24 hLargeE E
  change 31∣n ∧ 223∣n ∧ (607∣n ∨ 991∣n)
  exact ⟨memDvd 31 h31P,memDvd 223 h223P,alternatives.imp (memDvd 607) (memDvd 991)⟩
