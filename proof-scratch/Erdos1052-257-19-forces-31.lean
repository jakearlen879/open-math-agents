import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-!
# A unitary perfect number with repeated odd prime 257 and simple prime 19 needs 31

For a two-adic valuation of at least 24, four Graham weight tables rule out
31 being absent. The tables differ according to the presence of 7, 127
and 37. All finite checks use kernel reduction.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts B_anti one_add_le_B master_gen mersenne_bound two_pow_of_no_odd_prime kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (zleaves_one lower_kill)

namespace Erdos1052Nineteen

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private abbrev countFactor (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private abbrev cap (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private abbrev leafCap : ℚ := (66049 / 66046) * ((4112 / 4110) * (8224 / 8222))

private theorem core {e : ℕ} (p : ℕ) (hp : p.Prime) (hd : p ∣ 257 ^ e) :
    p ∈ ({257} : Finset ℕ) :=
  mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hd))

private theorem byWeights {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 2 ≤ e) (β : ℕ → ℚ)
    (hb : ∀ p ∈ P, countFactor p ≤ β p ∧ β p ≤ cap p)
    (ht : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({257} : Finset ℕ) → d ∣ p + 1 → c ≤ d) →
      β c ≠ cap c → countFactor c * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hf : ((1 + 1 / (2 : ℚ)^24) * (66050 / 66049)) *
      (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * leafCap) < 2) : False := by
  classical
  obtain ⟨L, hLP, hL, hmain⟩ := master_gen hP core (by positivity) E β hb ht
  have hpL : ∀ p ∈ L, 0 < β p := fun p hp =>
    lt_of_lt_of_le (by dsimp [countFactor]; positivity) (hb p (hLP hp)).1
  have hLeaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257 :=
    fun x hx c hc hc2 hd => mem_singleton.mp (hL x hx c hc hc2 hd)
  have hZ : ∏ p ∈ L.filter (fun p => 257 ∣ p + 1), β p ≤ leafCap := by
    apply le_trans (Finset.prod_le_prod (fun p hp => (hpL p (Finset.mem_filter.mp hp).1).le)
      (fun p hp => (hb p (hLP (Finset.mem_filter.mp hp).1)).2))
    have hz := zleaves_one (z := 257) (s := 5) (q0 := 4111) (by norm_num) (by decide) (by decide)
      (by
        intro k hk hk' hprime
        interval_cases k <;> first | (norm_num at hprime; done) | norm_num)
      (fun p hp => hP p (hLP hp)) hLeaf
    exact hz.trans (by norm_num [leafCap])
  have hM : ∏ p ∈ L.filter (fun p => ¬ 257 ∣ p + 1), β p ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun p hp => (hP p (hLP (Finset.mem_filter.mp hp).1)).1)
      (fun p hp => ?_) (fun p hp =>
        ⟨hpL p (Finset.mem_filter.mp hp).1, (hb p (hLP (Finset.mem_filter.mp hp).1)).2⟩) h1
    obtain ⟨hpL', hpn⟩ := Finset.mem_filter.mp hp
    exact two_pow_of_no_odd_prime
      (fun c hc hc2 hd => hpn (hLeaf p hpL' c hc hc2 hd ▸ hd))
  have hX : ∏ p ∈ L, β p ≤ ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => 257 ∣ p + 1) β, mul_comm]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg (fun p hp => (hpL p (Finset.mem_filter.mp hp).1).le))
      (by rcases h1 with ⟨h3,h7,h31,h127⟩; positivity)
  have hTime : (1 + 1 / (2 : ℚ)^m) ≤ 1 + 1 / (2 : ℚ)^24 := by
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hm
    have hd := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2^24) hp
    linarith
  have hExp : (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) ≤ 66050 / 66049 := by
    push_cast
    have hp : (0 : ℚ) < 257 ^ e := by positivity
    rw [add_div, div_self hp.ne', ← add_comm]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 257 ^ 2)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 257) he)
    norm_num at h ⊢
    linarith
  have hA := mul_le_mul hTime hExp (by positivity) (by positivity)
  have hI := mul_le_mul hA hX (Finset.prod_nonneg (fun p hp => (hpL p hp).le)) (by positivity)
  exact (not_lt_of_ge (hmain.trans hI)) hf

-- A parent is an odd prime of the form 2*c*k-1.  Only the multiplier is enumerated.
private theorem smallParent {p c N : ℕ} {ok : ℕ → Prop} {S : Finset ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hc : Odd c) (hd : c ∣ p + 1)
    (hlt : p < N) (hOk : ok p)
    (check : ∀ k : Fin (N / (2*c) + 1),
      (2*c*k.val-1).Prime → ok (2*c*k.val-1) → 2*c*k.val-1 ∈ S) : p ∈ S := by
  have htwo : 2 ∣ p + 1 := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨k+1, by omega⟩
  have hco : Nat.Coprime 2 c := Nat.coprime_two_left.mpr hc
  obtain ⟨k, hk⟩ := hco.mul_dvd_of_dvd_of_dvd htwo hd
  have hbound : k < N / (2*c) + 1 := by
    apply Nat.lt_succ_of_le
    exact (Nat.le_div_iff_mul_le (by obtain ⟨j,hj⟩ := hc; omega)).mpr
      (by rw [Nat.mul_comm, ← hk]; omega)
  have heq : p = 2*c*k-1 := by omega
  exact heq ▸ check ⟨k,hbound⟩ (heq ▸ hp) (heq ▸ hOk)

private abbrev legal (p : ℕ) : Prop := (3 ∣ p + 1 → p = 5) ∧ (5 ∣ p + 1 → p = 19)
private abbrev legal37 (p : ℕ) : Prop := legal p ∧ (19 ∣ p + 1 → p = 37)

private theorem near7 {p : ℕ} (hp : p.Prime ∧ p ≠ 2) (h : 7 ∣ p + 1)
    (hOk : legal p) (h13 : p ≠ 13) (h181 : p ≠ 181) (h97 : p ≠ 97) :
    p = 223 ∨ 307 ≤ p := by
  by_cases hlt : p < 307
  · have hc := smallParent hp.1 hp.2 (c := 7) (by decide) h hlt hOk
      (S := {13, 97, 181, 223}) (by decide +kernel)
    simp only [mem_insert, mem_singleton] at hc
    exact Or.inl (hc.resolve_left h13 |>.resolve_left h97 |>.resolve_left h181)
  · exact Or.inr (by omega)

private theorem near19 {p : ℕ} (hp : p.Prime ∧ p ≠ 2) (h : 19 ∣ p + 1)
    (hOk : legal p) : p = 37 ∨ 151 ≤ p := by
  by_cases hlt : p < 151
  · have hc := smallParent hp.1 hp.2 (c := 19) (by decide) h hlt hOk
      (S := {37}) (by decide +kernel)
    exact Or.inl (mem_singleton.mp hc)
  · exact Or.inr (by omega)

private theorem near37 {p : ℕ} (hp : p.Prime ∧ p ≠ 2) (h : 37 ∣ p + 1)
    (hOk : legal p) (h73 : p ≠ 73) : 750 ≤ p := by
  by_contra! hlt
  have hc := smallParent hp.1 hp.2 (c := 37) (by decide) h hlt hOk
    (S := {73}) (by decide +kernel)
  exact h73 (mem_singleton.mp hc)

private theorem near223 {p : ℕ} (hp : p.Prime ∧ p ≠ 2) (h : 223 ∣ p + 1)
    (hOk : legal p) : 1783 ≤ p := by
  by_contra! hlt
  exact Finset.notMem_empty p
    (smallParent hp.1 hp.2 (c := 223) (by decide) h hlt hOk (by decide +kernel))

private theorem near127 {p : ℕ} (hp : p.Prime ∧ p ≠ 2) (h : 127 ∣ p + 1)
    (hOk : legal p) : 507 ≤ p := by
  by_contra! hlt
  exact Finset.notMem_empty p
    (smallParent hp.1 hp.2 (c := 127) (by decide) h hlt hOk (by decide +kernel))

private theorem far7 {p : ℕ} (hp : p.Prime ∧ p ≠ 2) (h : 7 ∣ p + 1)
    (hOk : legal37 p)
    (blocked : ∀ r ∈ ({13, 97, 181, 223, 307, 433, 601, 643, 727, 811, 853, 937,
      1021, 1231, 1483, 1567, 1693} : Finset ℕ), p ≠ r) : 1777 ≤ p := by
  by_contra! hlt
  have hc := smallParent hp.1 hp.2 (c := 7) (by decide) h hlt hOk
    (S := {13, 97, 181, 223, 307, 433, 601, 643, 727, 811, 853, 937,
      1021, 1231, 1483, 1567, 1693}) (by decide +kernel)
  exact blocked p hc rfl

private theorem far37 {p : ℕ} (hp : p.Prime ∧ p ≠ 2) (h : 37 ∣ p + 1)
    (hOk : legal37 p) (blocked : ∀ r ∈ ({73, 1627, 2293, 3181, 3847} : Finset ℕ), p ≠ r) :
    4000 ≤ p := by
  by_contra! hlt
  have hc := smallParent hp.1 hp.2 (c := 37) (by decide) h hlt hOk
    (S := {73, 1627, 2293, 3181, 3847}) (by decide +kernel)
  exact blocked p hc rfl

private theorem far127 {p : ℕ} (hp : p.Prime ∧ p ≠ 2) (h : 127 ∣ p + 1)
    (hOk : legal37 p) (h1777 : p ≠ 1777) (h3301 : p ≠ 3301) : 4000 ≤ p := by
  by_contra! hlt
  have hc := smallParent hp.1 hp.2 (c := 127) (by decide) h hlt hOk
      (S := {1777, 3301}) (by decide +kernel)
  simp only [mem_insert, mem_singleton] at hc
  exact hc.elim h1777 h3301

private def weights (i : Fin 4) (p : ℕ) : ℚ :=
  if p = 3 then
    ![(16/9 : ℚ), countFactor 3 * countFactor 5 * countFactor 19 * (countFactor 37 * cap 750),
      countFactor 3 * countFactor 5 * countFactor 19 * cap 151,
      countFactor 3 * countFactor 5 * countFactor 19 * (countFactor 37 * cap 4000)] i
  else if p = 5 then
    ![(4/3 : ℚ), countFactor 5 * countFactor 19 * (countFactor 37 * cap 750),
      countFactor 5 * countFactor 19 * cap 151,
      countFactor 5 * countFactor 19 * (countFactor 37 * cap 4000)] i
  else if p = 7 then
    ![1, countFactor 7 * cap 307, countFactor 7 * cap 223, countFactor 7 * cap 1777] i
  else if p = 19 then
    ![cap 19, countFactor 19 * (countFactor 37 * cap 750), countFactor 19 * cap 151,
      countFactor 19 * (countFactor 37 * cap 4000)] i
  else if p = 31 then 1
  else if p = 37 then ![cap 37, countFactor 37 * cap 750, cap 37, countFactor 37 * cap 4000] i
  else if p = 127 then ![cap 127, 1, countFactor 127 * cap 507, countFactor 127 * cap 4000] i
  else if p = 223 ∧ i = 1 then countFactor 223 * cap 1783
  else cap p

private theorem weightBounds (i : Fin 4) {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31)
    (h7 : i = 0 → p ≠ 7) (h127 : i = 1 → p ≠ 127) :
    countFactor p ≤ weights i p ∧ weights i p ≤ cap p := by
  by_cases h : p < 224
  · have check : ∀ (i : Fin 4) (x : Fin 224), 2 ≤ x.val → x.val ≠ 31 →
        (i = 0 → x.val ≠ 7) → (i = 1 → x.val ≠ 127) →
        countFactor x.val ≤ weights i x.val ∧ weights i x.val ≤ cap x.val := by decide +kernel
    exact check i ⟨p,h⟩ hp h31 h7 h127
  · have heq : weights i p = cap p := by
      have x : p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 19 ∧ p ≠ 37 ∧ p ≠ 127 ∧ p ≠ 223 := by omega
      obtain ⟨h3,h5,h7',h19,h37,h127',h223⟩ := x
      simp [weights, h3, h5, h7', h19, h31, h37, h127', h223]
    rw [heq]
    exact ⟨one_add_le_B hp, le_rfl⟩

private theorem weightsGood (i : Fin 4) :
    (1 ≤ weights i 3 ∧ 1 ≤ weights i 7 ∧ 1 ≤ weights i 31 ∧ 1 ≤ weights i 127) ∧
      ((1 + 1 / (2 : ℚ)^24) * (66050 / 66049)) *
        (((weights i 3 * weights i 7 * weights i 31 * weights i 127) * (2048 / 2047)) * leafCap) < 2 := by
  fin_cases i <;> norm_num [weights, countFactor, cap, leafCap]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem excludes_no31 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 2 ≤ e) (h19 : 19 ∈ P) (h31 : 31 ∉ P) : False := by
  classical
  obtain ⟨shift, _, unique, _, _, square, _, _⟩ := facts hP core E
  have h5 := shift 5 (by decide) (by decide) (by decide) 19 h19 (by decide)
  have h3 := shift 3 (by decide) (by decide) (by decide) 5 h5 (by decide)
  have hlegal : ∀ p ∈ P, legal p := fun p hp =>
    ⟨fun h => unique 3 (by decide) (by decide) (by decide) p hp 5 h5 h (by decide),
      fun h => unique 5 (by decide) (by decide) (by decide) p hp 19 h19 h (by decide)⟩
  have hlegal37 : 37 ∈ P → ∀ p ∈ P, legal37 p := fun h37 p hp =>
    ⟨hlegal p hp, fun h => unique 19 (by decide) (by decide) (by decide) p hp 37 h37 h (by decide)⟩
  have h97 : 97 ∉ P := fun h => square 7 (by decide) (by decide) (by decide) 97 h (by decide)
  have h13 : 7 ∈ P → 13 ∉ P := by
    intro h7 h
    refine lower_kill hP (by decide) E (S := {3,5,7,13,19}) ?_ ?_
    · simpa only [insert_subset_iff, singleton_subset_iff] using And.intro h3 ⟨h5,h7,h,h19⟩
    · rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
        prod_insert (by decide), prod_singleton]
      norm_num
  have h73 : 7 ∈ P → 73 ∉ P := by
    intro h7 h
    have h37 := shift 37 (by decide) (by decide) (by decide) 73 h (by decide)
    refine lower_kill hP (by decide) E (S := {3,5,7,19,37,73}) ?_ ?_
    · simpa only [insert_subset_iff, singleton_subset_iff] using And.intro h3 ⟨h5,h7,h19,h37,h⟩
    · rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
        prod_insert (by decide), prod_insert (by decide), prod_singleton]
      norm_num
  have h223 : 7 ∈ P → 37 ∈ P → 127 ∈ P → 223 ∉ P := by
    intro h7 h37 h127 h
    refine lower_kill hP (by decide) E (S := {3,5,7,19,37,127,223}) ?_ ?_
    · simpa only [insert_subset_iff, singleton_subset_iff] using And.intro h3 ⟨h5,h7,h19,h37,h127,h⟩
    · rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
        prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_singleton]
      norm_num
  have near7' (h7 : 7 ∈ P) (p : ℕ) (hp : p ∈ P) (hd : 7 ∣ p + 1) :
      p = 223 ∨ 307 ≤ p :=
    near7 (hP p hp) hd (hlegal p hp) (fun h => h13 h7 (h ▸ hp))
      (fun h => h13 h7 (shift 13 (by decide) (by decide) (by decide) 181 (h ▸ hp) (by decide)))
      (fun h => h97 (h ▸ hp))
  have far7' (h7 : 7 ∈ P) (h37 : 37 ∈ P) (h127 : 127 ∈ P)
      (p : ℕ) (hp : p ∈ P) (hd : 7 ∣ p + 1) : 1777 ≤ p := by
    refine far7 (hP p hp) hd (hlegal37 h37 p hp) ?_
    intro r hr hpr
    subst p
    simp only [mem_insert, mem_singleton] at hr
    have hbad3 (r : ℕ) (hr : r ∈ P) (hd : 3 ∣ r + 1) (hne : r ≠ 5) : False :=
      hne ((hlegal r hr).1 hd)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact h13 h7 hp
    · exact h97 hp
    · exact h13 h7 (shift 13 (by decide) (by decide) (by decide) 181 hp (by decide))
    · exact h223 h7 h37 h127 hp
    · exact hbad3 11 (shift 11 (by decide) (by decide) (by decide) 307 hp (by decide))
        (by decide) (by decide)
    · exact h31 (shift 31 (by decide) (by decide) (by decide) 433 hp (by decide))
    · have h43 := shift 43 (by decide) (by decide) (by decide) 601 hp (by decide)
      exact hbad3 11 (shift 11 (by decide) (by decide) (by decide) 43 h43 (by decide))
        (by decide) (by decide)
    · exact hbad3 23 (shift 23 (by decide) (by decide) (by decide) 643 hp (by decide))
        (by decide) (by decide)
    · exact h13 h7 (shift 13 (by decide) (by decide) (by decide) 727 hp (by decide))
    · exact hbad3 29 (shift 29 (by decide) (by decide) (by decide) 811 hp (by decide))
        (by decide) (by decide)
    · have h61 := shift 61 (by decide) (by decide) (by decide) 853 hp (by decide)
      exact h31 (shift 31 (by decide) (by decide) (by decide) 61 h61 (by decide))
    · have h67 := shift 67 (by decide) (by decide) (by decide) 937 hp (by decide)
      exact hbad3 17 (shift 17 (by decide) (by decide) (by decide) 67 h67 (by decide))
        (by decide) (by decide)
    · exact h73 h7 (shift 73 (by decide) (by decide) (by decide) 1021 hp (by decide))
    · exact hbad3 11 (shift 11 (by decide) (by decide) (by decide) 1231 hp (by decide))
        (by decide) (by decide)
    · exact hbad3 53 (shift 53 (by decide) (by decide) (by decide) 1483 hp (by decide))
        (by decide) (by decide)
    · exact square 7 (by decide) (by decide) (by decide) 1567 hp (by decide)
    · exact square 11 (by decide) (by decide) (by decide) 1693 hp (by decide)
  have far37' (h7 : 7 ∈ P) (h37 : 37 ∈ P) (p : ℕ) (hp : p ∈ P)
      (hd : 37 ∣ p + 1) : 4000 ≤ p := by
    refine far37 (hP p hp) hd (hlegal37 h37 p hp) ?_
    intro r hr hpr
    subst p
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact h73 h7 hp
    · have h11 := shift 11 (by decide) (by decide) (by decide) 1627 hp (by decide)
      exact (by decide : (11 : ℕ) ≠ 5) ((hlegal 11 h11).1 (by decide))
    · exact h31 (shift 31 (by decide) (by decide) (by decide) 2293 hp (by decide))
    · have h43 := shift 43 (by decide) (by decide) (by decide) 3181 hp (by decide)
      have h11 := shift 11 (by decide) (by decide) (by decide) 43 h43 (by decide)
      exact (by decide : (11 : ℕ) ≠ 5) ((hlegal 11 h11).1 (by decide))
    · exact h13 h7 (shift 13 (by decide) (by decide) (by decide) 3847 hp (by decide))
  have main (i : Fin 4)
      (h7no : i = 0 → 7 ∉ P) (h7yes : i ≠ 0 → 7 ∈ P)
      (h127no : i = 1 → 127 ∉ P) (h37no : i = 2 → 37 ∉ P)
      (h37yes : i = 3 → 37 ∈ P) (h127yes : i = 3 → 127 ∈ P) : False := by
    have hb (p : ℕ) (hp : p ∈ P) := weightBounds i (hP p hp).1.two_le
      (fun h => h31 (h ▸ hp)) (fun hi h => h7no hi (h ▸ hp))
      (fun hi h => h127no hi (h ▸ hp))
    refine byWeights hP E hm he (weights i) hb ?_ (weightsGood i).1 (weightsGood i).2
    intro p hp c hc hd least hne
    have capAt (n : ℕ) (hn : 2 ≤ n) (hle : n ≤ p) :
        countFactor c * weights i p ≤ countFactor c * cap n :=
      mul_le_mul_of_nonneg_left ((hb p hp).2.trans (B_anti hn hle)) (by positivity)
    have cases : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 37 ∨ c = 127 ∨ c = 223 := by
      by_contra! h
      exact hne (by simp [weights, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2])
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp' := (hlegal p hp).1 hd
      subst p
      fin_cases i <;> norm_num [weights, countFactor, cap]
    · have hp' := (hlegal p hp).2 hd
      subst p
      fin_cases i <;> norm_num [weights, countFactor, cap]
    · fin_cases i
      · exact (h7no rfl hc).elim
      · rcases near7' hc p hp hd with rfl | hfar
        · norm_num [weights, countFactor, cap]
        · exact (capAt 307 (by decide) hfar).trans (by norm_num [weights, countFactor, cap])
      · have hfar : 223 ≤ p := by rcases near7' hc p hp hd with rfl | hfar <;> omega
        exact (capAt 223 (by decide) hfar).trans (by norm_num [weights, countFactor, cap])
      · have hfar := far7' hc (h37yes rfl) (h127yes rfl) p hp hd
        exact (capAt 1777 (by decide) hfar).trans (by norm_num [weights, countFactor, cap])
    · fin_cases i
      · exact (hne (by norm_num [weights])).elim
      · rcases near19 (hP p hp) hd (hlegal p hp) with rfl | hfar
        · norm_num [weights, countFactor, cap]
        · exact (capAt 151 (by decide) hfar).trans (by norm_num [weights, countFactor, cap])
      · rcases near19 (hP p hp) hd (hlegal p hp) with rfl | hfar
        · exact (h37no rfl hp).elim
        · exact (capAt 151 (by decide) hfar).trans (by norm_num [weights, countFactor, cap])
      · have hp' := (hlegal37 (h37yes rfl) p hp).2 hd
        subst p
        norm_num [weights, countFactor, cap]
    · exact (h31 hc).elim
    · fin_cases i
      · exact (hne (by norm_num [weights])).elim
      · have hfar := near37 (hP p hp) hd (hlegal p hp) (fun h => h73 (h7yes (by decide)) (h ▸ hp))
        exact (capAt 750 (by decide) hfar).trans (by norm_num [weights, countFactor, cap])
      · exact (h37no rfl hc).elim
      · have hfar := far37' (h7yes (by decide)) hc p hp hd
        exact (capAt 4000 (by decide) hfar).trans (by norm_num [weights, countFactor, cap])
    · fin_cases i
      · exact (hne (by norm_num [weights])).elim
      · exact (h127no rfl hc).elim
      · have hfar := near127 (hP p hp) hd (hlegal p hp)
        exact (capAt 507 (by decide) hfar).trans (by norm_num [weights, countFactor, cap])
      · have h1777 : p ≠ 1777 := by
          intro h
          subst p
          exact (by decide : ¬(127 : ℕ) ≤ 7)
            (least 7 (by decide) (by decide) (by decide) (by decide))
        have h3301 : p ≠ 3301 := fun h => h13 (h7yes (by decide))
          (shift 13 (by decide) (by decide) (by decide) 3301 (h ▸ hp) (by decide))
        have hfar := far127 (hP p hp) hd (hlegal37 (h37yes rfl) p hp) h1777 h3301
        exact (capAt 4000 (by decide) hfar).trans (by norm_num [weights, countFactor, cap])
    · fin_cases i
      · exact (hne (by norm_num [weights])).elim
      · have hfar := near223 (hP p hp) hd (hlegal p hp)
        exact (capAt 1783 (by decide) hfar).trans (by norm_num [weights, countFactor, cap])
      · exact (hne (by norm_num [weights])).elim
      · exact (hne (by norm_num [weights])).elim
  by_cases h7 : 7 ∈ P
  · by_cases h127 : 127 ∈ P
    · by_cases h37 : 37 ∈ P
      · exact main 3 (fun h => ((by decide : (3 : Fin 4) ≠ 0) h).elim)
          (fun _ => h7) (fun h => ((by decide : (3 : Fin 4) ≠ 1) h).elim)
          (fun h => ((by decide : (3 : Fin 4) ≠ 2) h).elim) (fun _ => h37) (fun _ => h127)
      · exact main 2 (fun h => ((by decide : (2 : Fin 4) ≠ 0) h).elim)
          (fun _ => h7) (fun h => ((by decide : (2 : Fin 4) ≠ 1) h).elim) (fun _ => h37)
          (fun h => ((by decide : (2 : Fin 4) ≠ 3) h).elim)
          (fun h => ((by decide : (2 : Fin 4) ≠ 3) h).elim)
    · exact main 1 (fun h => ((by decide : (1 : Fin 4) ≠ 0) h).elim)
        (fun _ => h7) (fun _ => h127) (fun h => ((by decide : (1 : Fin 4) ≠ 2) h).elim)
        (fun h => ((by decide : (1 : Fin 4) ≠ 3) h).elim)
        (fun h => ((by decide : (1 : Fin 4) ≠ 3) h).elim)
  · exact main 0 (fun _ => h7) (fun h => False.elim (h rfl))
      (fun h => ((by decide : (0 : Fin 4) ≠ 1) h).elim)
      (fun h => ((by decide : (0 : Fin 4) ≠ 2) h).elim)
      (fun h => ((by decide : (0 : Fin 4) ≠ 3) h).elim)
      (fun h => ((by decide : (0 : Fin 4) ≠ 3) h).elim)

theorem dvd31_of_dvd19 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (hm : 24 ≤ padicValNat 2 n) (h19 : 19 ∣ n) : 31 ∣ n := by
  by_contra h31
  have hz : Nat.Prime 257 := by decide
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hsimple
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hsimple 257).mpr rfl).2.2
  have h19pf : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h19, h.2.ne'⟩
  refine excludes_no31 hP E hm he ?_ ?_
  · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, h19pf⟩, by decide⟩
  · intro hp
    exact h31 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1))

end Erdos1052Nineteen
