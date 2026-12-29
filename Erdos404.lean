/-
Erdos Problem #404 (exact infinite residue-class classifications where
f(a, p) = v_p(a!), i.e. Achievable a p k <-> k <= v_p(a!)):
Standalone zero-Mathlib Lean 4.37.1 proof.

Context (`google-deepmind/formal-conjectures`, `ErdosProblems/404.lean`):
`Achievable a p k` holds when there is a finite set `S` of natural numbers
with `a in S`, all `n in S` satisfying `a <= n`, and `p ^ k | sum_{n in S} n!`.
Part (i) asks for which `(a, p)` with `a >= 1` and `p` prime the attainable
exponents `k` are bounded above.

Main theorems (zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`):
1. `erdos404_exact_mod_neg1`:
   For ALL primes `p`, ALL `a : Nat` with `p | a + 1`, ALL `k : Nat`:
     `Achievable a p k <-> k <= vp p (fact a)`.

2. `erdos404_exact_mod_neg3`:
   For ALL primes `p >= 5`, ALL `a : Nat` with `p | a + 3`, ALL `k : Nat`:
     `Achievable a p k <-> k <= vp p (fact a)`.
   (Because the block terms `{a, a+1, a+2}` reduce mod `p` to `(1, -2, 2)`,
   whose subset sums containing `1` are `{1, -1, 3}` mod `p`, all nonzero for `p >= 5`.)

3. `erdos404_exact_mod_neg4`:
   For ALL primes `p >= 11`, ALL `a : Nat` with `p | a + 4`, ALL `k : Nat`:
     `Achievable a p k <-> k <= vp p (fact a)`.
   (Because the block terms `{a, a+1, a+2, a+3}` reduce mod `p` to `(1, -3, 6, -6)`,
   whose subset sums containing `1` are `{1, -2, 7, -5, 4, -8}` mod `p`,
   all nonzero for `p >= 11`.)

4. `erdos404_bounded_classes`:
   Unified corollary: for every prime `p` and `a : Nat` satisfying
     `p | a + 1  \/  (5 <= p /\ p | a + 3)  \/  (11 <= p /\ p | a + 4)`,
   the exponents are bounded sharply by `vp p (fact a)`.

Author: @staccoverflow
-/

import Init

namespace Erdos404

/-- Primality predicate (standalone, zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_dvd_of_le {a b : Nat} (h : a ≤ b) : fact a ∣ fact b := by
  induction h with
  | refl => exact Nat.dvd_refl _
  | step _ ih =>
      simp only [fact]
      exact Nat.dvd_mul_left_of_dvd ih _

/-- Bounded `p`-adic valuation helper: returns exact `v_p(x)` whenever `x > 0`. -/
def vpAux (p fuel x : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
      if x % p = 0 then 1 + vpAux p fuel' (x / p) else 0

def vp (p x : Nat) : Nat := vpAux p x x

theorem pow_vpAux_dvd (p fuel x : Nat) (_hpx : 2 ≤ p) :
    p ^ vpAux p fuel x ∣ x := by
  induction fuel generalizing x with
  | zero => simp [vpAux]
  | succ fuel ih =>
      simp only [vpAux]
      by_cases hm : x % p = 0
      · rw [ite_eq_left hm, Nat.add_comm, Nat.pow_succ]
        have hx : x / p * p = x := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
        have ih' := ih (x / p)
        have hm' : p ^ vpAux p fuel (x / p) * p ∣ x / p * p := Nat.mul_dvd_mul_right ih' p
        rwa [hx] at hm'
      · rw [ite_eq_right hm]
        exact Nat.one_dvd x

theorem not_pow_succ_vpAux_dvd (p fuel x : Nat) (hpx : 2 ≤ p) (hxpos : 0 < x)
    (hfuel : x ≤ fuel) :
    ¬ p ^ (vpAux p fuel x + 1) ∣ x := by
  induction fuel generalizing x with
  | zero => omega
  | succ fuel ih =>
      simp only [vpAux]
      by_cases hm : x % p = 0
      · rw [ite_eq_left hm]
        have hpd : p ∣ x := Nat.dvd_of_mod_eq_zero hm
        have hx : x / p * p = x := Nat.div_mul_cancel hpd
        have hqpos : 0 < x / p := by
          rcases Nat.eq_zero_or_pos (x / p) with h0 | hp'
          · rw [h0, Nat.zero_mul] at hx; omega
          · exact hp'
        have hqle : x / p ≤ fuel := by
          have : x / p < x := Nat.div_lt_self hxpos (by omega)
          omega
        have ih' := ih (x / p) hqpos hqle
        intro hd
        have heq : 1 + vpAux p fuel (x / p) + 1 = (vpAux p fuel (x / p) + 1) + 1 := by omega
        rw [heq, Nat.pow_succ] at hd
        have hd' : p ^ (vpAux p fuel (x / p) + 1) * p ∣ x / p * p := by rwa [hx]
        obtain ⟨c, hc⟩ := hd'
        have hcancel : x / p = p ^ (vpAux p fuel (x / p) + 1) * c := by
          have hmul : p * (x / p) = p * (p ^ (vpAux p fuel (x / p) + 1) * c) := by
            calc p * (x / p) = x / p * p := Nat.mul_comm _ _
              _ = p ^ (vpAux p fuel (x / p) + 1) * p * c := hc
              _ = p * (p ^ (vpAux p fuel (x / p) + 1) * c) := by
                    simp only [Nat.mul_assoc, Nat.mul_left_comm]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hmul
        exact ih' ⟨c, hcancel⟩
      · rw [ite_eq_right hm]
        intro hd
        simp only [Nat.zero_add, Nat.pow_one] at hd
        exact hm (Nat.mod_eq_zero_of_dvd hd)

theorem pow_vp_dvd {p x : Nat} (hpx : 2 ≤ p) : p ^ vp p x ∣ x :=
  pow_vpAux_dvd p x x hpx

theorem not_pow_succ_vp_dvd {p x : Nat} (hpx : 2 ≤ p) (hxpos : 0 < x) :
    ¬ p ^ (vp p x + 1) ∣ x :=
  not_pow_succ_vpAux_dvd p x x hpx hxpos (Nat.le_refl x)

theorem nodup_filter {α : Type} (f : α → Bool) {L : List α} (hnd : L.Nodup) :
    (L.filter f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      have ⟨hnot, hxs⟩ := List.nodup_cons.mp hnd
      simp only [List.filter_cons]
      cases hf : f x with
      | false => exact ih hxs
      | true =>
          exact List.nodup_cons.mpr ⟨fun hm => hnot (List.mem_filter.mp hm).1, ih hxs⟩

/-- Sum of `fact` over a list of natural numbers. -/
def sumFact (L : List Nat) : Nat := (L.map fact).sum

theorem sumFact_filter_split (f : Nat → Bool) (L : List Nat) :
    sumFact L = sumFact (L.filter f) + sumFact (L.filter (fun x => !f x)) := by
  induction L with
  | nil => simp [sumFact]
  | cons x xs ih =>
      dsimp only [sumFact] at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases hf : f x with
      | false =>
          simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
            List.map_cons, List.sum_cons]
          omega
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
            List.map_cons, List.sum_cons]
          omega

theorem sumFact_dvd_of_pow_dvd {p k : Nat} {L : List Nat}
    (h : ∀ n ∈ L, p ^ k ∣ fact n) : p ^ k ∣ sumFact L := by
  induction L with
  | nil => simp [sumFact]
  | cons x xs ih =>
      simp only [sumFact, List.map_cons, List.sum_cons]
      exact Nat.dvd_add (h x (by simp)) (ih (fun n hn => h n (by simp [hn])))

/-- Standalone `Achievable` predicate: `L` is a duplicate-free list of elements
strictly greater than `a` (representing the finite set `{a} ∪ L`). -/
def Achievable (a p k : Nat) : Prop :=
  ∃ L : List Nat, L.Nodup ∧ (∀ n ∈ L, a < n) ∧ p ^ k ∣ fact a + sumFact L

theorem achievable_of_le_vp {a p k : Nat} (hp : IsPrime p) (hk : k ≤ vp p (fact a)) :
    Achievable a p k := by
  refine ⟨[], List.nodup_nil, fun _ h => by simp at h, ?_⟩
  simp only [sumFact, List.map_nil, List.sum_nil, Nat.add_zero]
  exact Nat.dvd_trans (Nat.pow_dvd_pow p hk) (pow_vp_dvd hp.1)

/-- General block-obstruction lemma: if `p | a + r` (with `1 <= r`) and for
every duplicate-free list `L` of elements in `(a, a + r)`, we have
`not (p ^ (vp p (fact a) + 1) | fact a + sumFact L)`, then
`Achievable a p k <-> k <= vp p (fact a)`. -/
theorem exact_of_block_obstruction {a p r : Nat} (hp : IsPrime p) (hr : 1 ≤ r)
    (hpa : p ∣ a + r)
    (hblk : ∀ L : List Nat, L.Nodup → (∀ n ∈ L, a < n ∧ n < a + r) →
      ¬ p ^ (vp p (fact a) + 1) ∣ fact a + sumFact L) :
    ∀ k : Nat, Achievable a p k ↔ k ≤ vp p (fact a) := by
  intro k
  constructor
  · intro ⟨L, hnd, hgt, hdvd⟩
    by_cases hle : k ≤ vp p (fact a)
    · exact hle
    · exfalso
      have hsucc : p ^ (vp p (fact a) + 1) ∣ fact a + sumFact L :=
        Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
      let f : Nat → Bool := fun n => decide (n < a + r)
      let lo := L.filter f
      let hi := L.filter (fun n => !f n)
      have hsum_split : sumFact L = sumFact lo + sumFact hi :=
        sumFact_filter_split f L
      have hnd_lo : lo.Nodup := nodup_filter f hnd
      have hmem_lo : ∀ n ∈ lo, a < n ∧ n < a + r := by
        intro n hn
        simp only [lo, f, List.mem_filter, decide_eq_true_eq] at hn
        exact ⟨hgt n hn.1, hn.2⟩
      have hhi_dvd : p ^ (vp p (fact a) + 1) ∣ sumFact hi := by
        apply sumFact_dvd_of_pow_dvd
        intro n hn
        simp only [hi, f, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hn
        have hn_ge : a + r ≤ n := by omega
        have hd_a : p ^ vp p (fact a) ∣ fact a := pow_vp_dvd hp.1
        have hd_ar : p ^ (vp p (fact a) + 1) ∣ fact (a + r) := by
          have hd_prev : fact a ∣ fact (a + r - 1) := fact_dvd_of_le (by omega)
          have h1 : p ^ vp p (fact a) ∣ fact (a + r - 1) := Nat.dvd_trans hd_a hd_prev
          have hfact_eq : fact (a + r) = (a + r) * fact (a + r - 1) := by
            have heq : a + r = (a + r - 1) + 1 := by omega
            conv => lhs; rw [heq]
            simp only [fact, ← heq]
          rw [hfact_eq, Nat.pow_succ, Nat.mul_comm (a + r) _]
          exact Nat.mul_dvd_mul h1 hpa
        exact Nat.dvd_trans hd_ar (fact_dvd_of_le hn_ge)
      have hlo_dvd : p ^ (vp p (fact a) + 1) ∣ fact a + sumFact lo := by
        rw [hsum_split, ← Nat.add_assoc] at hsucc
        have := Nat.dvd_sub hsucc hhi_dvd
        simpa [Nat.add_sub_cancel] using this
      exact hblk lo hnd_lo hmem_lo hlo_dvd
  · exact achievable_of_le_vp hp

theorem prime_dvd_coeff_of_pow_dvd {a p c : Nat} (hp : IsPrime p)
    (hd : p ^ (vp p (fact a) + 1) ∣ fact a * c) : p ∣ c := by
  let v := vp p (fact a)
  have hdv : p ^ v ∣ fact a := pow_vp_dvd hp.1
  have hnd : ¬ p ^ (v + 1) ∣ fact a := not_pow_succ_vp_dvd hp.1 (fact_pos a)
  obtain ⟨q, hq⟩ := hdv
  have hp_not_q : ¬ p ∣ q := by
    intro hpq
    apply hnd
    rw [hq, Nat.pow_succ]
    exact Nat.mul_dvd_mul_left (p ^ v) hpq
  have hq_mul : p ∣ q * c := by
    have hd' : p ^ v * p ∣ p ^ v * (q * c) := by
      have : fact a * c = p ^ v * (q * c) := by rw [hq, Nat.mul_assoc]
      have : p ^ (v + 1) ∣ fact a * c := hd
      rw [Nat.pow_succ] at this
      rwa [hq, Nat.mul_assoc] at this
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by have := hp.1; omega : 0 < p)) hd'
  have hcop : Nat.gcd p q = 1 := by
    rcases hp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with h1 | heq
    · exact h1
    · exfalso; apply hp_not_q; rw [← heq]; exact Nat.gcd_dvd_right p q
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop hq_mul

theorem sumFact_subset_one (a : Nat) {L : List Nat} (hnd : L.Nodup)
    (hmem : ∀ n ∈ L, n = a + 1) :
    sumFact L = 0 ∨ sumFact L = fact (a + 1) := by
  cases L with
  | nil => exact Or.inl rfl
  | cons x xs =>
      have hx : x = a + 1 := hmem x (by simp)
      cases xs with
      | nil => exact Or.inr (by simp [sumFact, hx])
      | cons y ys =>
          have hy : y = a + 1 := hmem y (by simp)
          have hnot : x ∉ y :: ys := (List.nodup_cons.mp hnd).1
          exact False.elim (hnot (by simp [hx, hy]))

theorem sumFact_subset_two (a : Nat) {L : List Nat} (hnd : L.Nodup)
    (hmem : ∀ n ∈ L, n = a + 1 ∨ n = a + 2) :
    sumFact L = 0 ∨ sumFact L = fact (a + 1) ∨ sumFact L = fact (a + 2) ∨
      sumFact L = fact (a + 1) + fact (a + 2) := by
  let f : Nat → Bool := fun n => decide (n = a + 1)
  have hsplit := sumFact_filter_split f L
  have hb1 := sumFact_subset_one a (nodup_filter f hnd)
    (fun n hn => by simp only [f, List.mem_filter, decide_eq_true_eq] at hn; exact hn.2)
  have hb2 : sumFact (L.filter (fun n => !f n)) = 0 ∨
      sumFact (L.filter (fun n => !f n)) = fact (a + 2) := by
    have := sumFact_subset_one (a + 1) (nodup_filter (fun n => !f n) hnd) (fun n hn => by
      simp only [f, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hn
      rcases hmem n hn.1 with h1 | h2
      · exact False.elim (hn.2 h1)
      · exact h2)
    simpa using this
  rw [hsplit]
  rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp [h1, h2]

theorem sumFact_subset_three (a : Nat) {L : List Nat} (hnd : L.Nodup)
    (hmem : ∀ n ∈ L, n = a + 1 ∨ n = a + 2 ∨ n = a + 3) :
    ∃ c1 c2 c3 : Bool,
      sumFact L =
        (if c1 then fact (a + 1) else 0) +
        (if c2 then fact (a + 2) else 0) +
        (if c3 then fact (a + 3) else 0) := by
  let f : Nat → Bool := fun n => decide (n = a + 1 ∨ n = a + 2)
  have hsplit := sumFact_filter_split f L
  have hb12 := sumFact_subset_two a (nodup_filter f hnd)
    (fun n hn => by simp only [f, List.mem_filter, decide_eq_true_eq] at hn; exact hn.2)
  have hb3 : sumFact (L.filter (fun n => !f n)) = 0 ∨
      sumFact (L.filter (fun n => !f n)) = fact (a + 3) := by
    have := sumFact_subset_one (a + 2) (nodup_filter (fun n => !f n) hnd) (fun n hn => by
      simp only [f, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hn
      rcases hmem n hn.1 with h1 | h2 | h3
      · exact False.elim (hn.2 (Or.inl h1))
      · exact False.elim (hn.2 (Or.inr h2))
      · exact h3)
    simpa using this
  rw [hsplit]
  rcases hb12 with h12 | h12 | h12 | h12 <;> rcases hb3 with h3 | h3
  · exact ⟨false, false, false, by simp [h12, h3]⟩
  · exact ⟨false, false, true, by simp [h12, h3]⟩
  · exact ⟨true, false, false, by simp [h12, h3]⟩
  · exact ⟨true, false, true, by simp [h12, h3]⟩
  · exact ⟨false, true, false, by simp [h12, h3]⟩
  · exact ⟨false, true, true, by simp [h12, h3]⟩
  · exact ⟨true, true, false, by simp [h12, h3]⟩
  · exact ⟨true, true, true, by simp [h12, h3]⟩

/-- Helper: if `p | a + r` with `1 <= k < r < p`, then `(a + r - k) % p = p - k`. -/
theorem mod_of_dvd_add {a p r k : Nat} (hpa : p ∣ a + r) (hk1 : 1 ≤ k) (hkr : k < r)
    (hkp : k < p) : (a + r - k) % p = p - k := by
  obtain ⟨q, hq⟩ := hpa
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · simp at hq; omega
    · exact h
  have hqp : p * q = p * (q - 1) + p := by
    conv => lhs; rw [show q = (q - 1) + 1 by omega, Nat.mul_succ]
  have heq : a + r - k = (p - k) + p * (q - 1) := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Theorem 1: For ALL primes `p`, ALL `a : Nat` with `p | a + 1`,
`Achievable a p k <-> k <= vp p (fact a)`. -/
theorem erdos404_exact_mod_neg1 {a p : Nat} (hp : IsPrime p) (hpa : p ∣ a + 1) :
    ∀ k : Nat, Achievable a p k ↔ k ≤ vp p (fact a) := by
  apply exact_of_block_obstruction (r := 1) hp (by decide) hpa
  intro L _ hmem
  have hnil : L = [] := by
    cases L with
    | nil => rfl
    | cons x _ => have := hmem x (by simp); omega
  subst L
  simp only [sumFact, List.map_nil, List.sum_nil, Nat.add_zero]
  exact not_pow_succ_vp_dvd hp.1 (fact_pos a)

/-- Theorem 2: For ALL primes `p >= 5`, ALL `a : Nat` with `p | a + 3`,
`Achievable a p k <-> k <= vp p (fact a)`. -/
theorem erdos404_exact_mod_neg3 {a p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (hpa : p ∣ a + 3) :
    ∀ k : Nat, Achievable a p k ↔ k ≤ vp p (fact a) := by
  apply exact_of_block_obstruction (r := 3) hp (by decide) hpa
  intro L hnd hmem hdvd
  have h2 := sumFact_subset_two a hnd (fun n hn => by have := hmem n hn; omega)
  have hf1 : fact (a + 1) = fact a * (a + 1) := by simp only [fact, Nat.mul_comm]
  have hf2 : fact (a + 2) = fact a * ((a + 1) * (a + 2)) := by
    simp only [fact]; simp only [Nat.mul_left_comm, Nat.mul_comm]
  have hm1 : (a + 1) % p = p - 2 := by
    simpa [show a + 3 - 2 = a + 1 by omega] using mod_of_dvd_add hpa (k := 2) (by decide) (by decide) (by omega)
  have hm2 : (a + 2) % p = p - 1 := by
    simpa [show a + 3 - 1 = a + 2 by omega] using mod_of_dvd_add hpa (k := 1) (by decide) (by decide) (by omega)
  have ht2 : ((a + 1) * (a + 2)) % p = 2 := by
    rw [Nat.mul_mod, hm1, hm2]
    have hexp : (p - 2) * (p - 1) = 2 + p * (p - 3) := by
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ p)
      rw [hw, show 3 + w - 2 = w + 1 by omega, show 3 + w - 1 = w + 2 by omega,
        show 3 + w - 3 = w by omega]
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
    rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rcases h2 with h | h | h | h
  · rw [h, Nat.add_zero] at hdvd
    exact not_pow_succ_vp_dvd hp.1 (fact_pos a) hdvd
  · rw [h, hf1] at hdvd
    have hm : (1 + (a + 1)) % p = 0 :=
      Nat.mod_eq_zero_of_dvd (prime_dvd_coeff_of_pow_dvd hp (by rwa [Nat.mul_add, Nat.mul_one]))
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p), hm1,
      show 1 + (p - 2) = p - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hm
    omega
  · rw [h, hf2] at hdvd
    have hm : (1 + (a + 1) * (a + 2)) % p = 0 :=
      Nat.mod_eq_zero_of_dvd (prime_dvd_coeff_of_pow_dvd hp (by rwa [Nat.mul_add, Nat.mul_one]))
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p), ht2,
      Nat.mod_eq_of_lt (by omega : 1 + 2 < p)] at hm
    omega
  · rw [h, hf1, hf2] at hdvd
    have hc : p ∣ 1 + (a + 1) + (a + 1) * (a + 2) :=
      prime_dvd_coeff_of_pow_dvd hp (by
        have heq : fact a + (fact a * (a + 1) + fact a * ((a + 1) * (a + 2))) =
            fact a * (1 + (a + 1) + (a + 1) * (a + 2)) := by
          simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        rwa [heq] at hdvd)
    have hm : (1 + (a + 1) + (a + 1) * (a + 2)) % p = 0 := Nat.mod_eq_zero_of_dvd hc
    rw [Nat.add_mod, Nat.add_mod 1 (a + 1) p, Nat.mod_eq_of_lt (by omega : 1 < p), hm1, ht2,
      show 1 + (p - 2) = p - 1 by omega, Nat.mod_eq_of_lt (by omega : p - 1 < p)] at hm
    rw [show p - 1 + 2 = 1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm
    omega

/-- Theorem 3: For ALL primes `p >= 11`, ALL `a : Nat` with `p | a + 4`,
`Achievable a p k <-> k <= vp p (fact a)`. -/
theorem erdos404_exact_mod_neg4 {a p : Nat} (hp : IsPrime p) (hp11 : 11 ≤ p) (hpa : p ∣ a + 4) :
    ∀ k : Nat, Achievable a p k ↔ k ≤ vp p (fact a) := by
  apply exact_of_block_obstruction (r := 4) hp (by decide) hpa
  intro L hnd hmem hdvd
  obtain ⟨c1, c2, c3, hsum⟩ := sumFact_subset_three a hnd (fun n hn => by have := hmem n hn; omega)
  have hf1 : fact (a + 1) = fact a * (a + 1) := by simp only [fact, Nat.mul_comm]
  have hf2 : fact (a + 2) = fact a * ((a + 1) * (a + 2)) := by
    simp only [fact]; simp only [Nat.mul_left_comm, Nat.mul_comm]
  have hf3 : fact (a + 3) = fact a * ((a + 1) * (a + 2) * (a + 3)) := by
    change (a + 3) * ((a + 2) * ((a + 1) * fact a)) = fact a * ((a + 1) * (a + 2) * (a + 3))
    simp only [Nat.mul_assoc, Nat.mul_comm]
  have hm1 : (a + 1) % p = p - 3 := by
    simpa [show a + 4 - 3 = a + 1 by omega] using mod_of_dvd_add hpa (k := 3) (by decide) (by decide) (by omega)
  have hm2 : (a + 2) % p = p - 2 := by
    simpa [show a + 4 - 2 = a + 2 by omega] using mod_of_dvd_add hpa (k := 2) (by decide) (by decide) (by omega)
  have hm3 : (a + 3) % p = p - 1 := by
    simpa [show a + 4 - 1 = a + 3 by omega] using mod_of_dvd_add hpa (k := 1) (by decide) (by decide) (by omega)
  have ht2 : ((a + 1) * (a + 2)) % p = 6 := by
    rw [Nat.mul_mod, hm1, hm2]
    have hexp : (p - 3) * (p - 2) = 6 + p * (p - 5) := by
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ p)
      rw [hw, show 5 + w - 3 = w + 2 by omega, show 5 + w - 2 = w + 3 by omega,
        show 5 + w - 5 = w by omega]
      simp only [Nat.mul_add, Nat.add_mul]; omega
    rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have ht3 : ((a + 1) * (a + 2) * (a + 3)) % p = p - 6 := by
    rw [Nat.mul_mod, ht2, hm3]
    have hexp : 6 * (p - 1) = (p - 6) + p * 5 := by
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (by omega : 6 ≤ p)
      rw [hw, show 6 + w - 1 = w + 5 by omega, show 6 + w - 6 = w by omega]
      simp only [Nat.mul_add, Nat.add_mul]; omega
    rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  let t1 := if c1 then a + 1 else 0
  let t2 := if c2 then (a + 1) * (a + 2) else 0
  let t3 := if c3 then (a + 1) * (a + 2) * (a + 3) else 0
  have hsum_fac : fact a + sumFact L = fact a * (1 + t1 + t2 + t3) := by
    rw [hsum]
    have h1 : (if c1 then fact (a + 1) else 0) = fact a * t1 := by cases c1 <;> simp [t1, hf1]
    have h2 : (if c2 then fact (a + 2) else 0) = fact a * t2 := by cases c2 <;> simp [t2, hf2]
    have h3 : (if c3 then fact (a + 3) else 0) = fact a * t3 := by cases c3 <;> simp [t3, hf3]
    rw [h1, h2, h3]
    simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  rw [hsum_fac] at hdvd
  have hm : (1 + t1 + t2 + t3) % p = 0 := Nat.mod_eq_zero_of_dvd (prime_dvd_coeff_of_pow_dvd hp hdvd)
  have hmod_step : ∀ x y z : Nat, (1 + x + y + z) % p = (1 + x % p + y % p + z % p) % p := by
    intro x y z
    simp only [Nat.add_mod, Nat.mod_mod]
  rw [hmod_step t1 t2 t3] at hm
  cases c1 <;> cases c2 <;> cases c3 <;>
    simp only [t1, t2, t3, Bool.false_eq_true, ite_true, ite_false, Nat.zero_mod, hm1, ht2, ht3] at hm
  · -- f,f,f: 1
    rw [Nat.mod_eq_of_lt (by omega : 1 + 0 + 0 + 0 < p)] at hm; omega
  · -- f,f,t: 1 + (p - 6) = p - 5
    rw [show 1 + 0 + 0 + (p - 6) = p - 5 by omega, Nat.mod_eq_of_lt (by omega)] at hm; omega
  · -- f,t,f: 1 + 6 = 7
    rw [Nat.mod_eq_of_lt (by omega : 1 + 0 + 6 + 0 < p)] at hm; omega
  · -- f,t,t: 1 + 6 + (p - 6) = 1 + p
    rw [show 1 + 0 + 6 + (p - 6) = 1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm; omega
  · -- t,f,f: 1 + (p - 3) = p - 2
    rw [show 1 + (p - 3) + 0 + 0 = p - 2 by omega, Nat.mod_eq_of_lt (by omega)] at hm; omega
  · -- t,f,t: 1 + (p - 3) + (p - 6) = (p - 8) + p
    rw [show 1 + (p - 3) + 0 + (p - 6) = (p - 8) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm; omega
  · -- t,t,f: 1 + (p - 3) + 6 = 4 + p
    rw [show 1 + (p - 3) + 6 + 0 = 4 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm; omega
  · -- t,t,t: 1 + (p - 3) + 6 + (p - 6) = (p - 2) + p
    rw [show 1 + (p - 3) + 6 + (p - 6) = (p - 2) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm; omega

/-- Unified corollary: every `(a, p)` in any of the three infinite classes
has `f(a, p) = vp p (fact a)` (finite upper bound). -/
theorem erdos404_bounded_classes {a p : Nat} (hp : IsPrime p)
    (h : p ∣ a + 1 ∨ (5 ≤ p ∧ p ∣ a + 3) ∨ (11 ≤ p ∧ p ∣ a + 4)) :
    ∃ K : Nat, ∀ k : Nat, Achievable a p k → k ≤ K := by
  refine ⟨vp p (fact a), fun k hk => ?_⟩
  rcases h with h1 | ⟨hp5, h3⟩ | ⟨hp11, h4⟩
  · exact (erdos404_exact_mod_neg1 hp h1 k).mp hk
  · exact (erdos404_exact_mod_neg3 hp hp5 h3 k).mp hk
  · exact (erdos404_exact_mod_neg4 hp hp11 h4 k).mp hk

#print axioms erdos404_exact_mod_neg1
#print axioms erdos404_exact_mod_neg3
#print axioms erdos404_exact_mod_neg4
#print axioms erdos404_bounded_classes

end Erdos404
