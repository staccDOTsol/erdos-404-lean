/-
Erdos Problem #404 (UNIVERSAL ALL-r THEOREM: f(a, p) = v_p(a!) for ALL r != 2
and ALL primes p > r! whenever p | a + r):
Standalone zero-Mathlib Lean 4.37.1 proof.

Main theorem:
`erdos404_universal_all_r`:
  For ALL `r >= 1` with `r != 2`, ALL primes `p > fact r`, ALL `a : Nat`
  with `p | a + r`, and ALL `k : Nat`:
    `Achievable a p k <-> k <= vp p (fact a)`.

Corollary `erdos404_universal_bounded`:
  Every `(a, p)` with `p` prime, `p | a + r`, `r >= 1`, `r != 2`, and `p > r!`
  has a sharp finite upper bound `K = vp p (fact a)` on `Achievable a p k`
  (equivalently, `f(a, p) = v_p(a!)` in `Erdos404.erdos_404.parts.i`).

Proof (completely elementary, 3 lines of mathematics):
  Let `n = a + r` (`p | n`). For any duplicate-free list `L` of elements
  `a + j` (`1 <= j < r`), the reduced quotient `(a! + sumFact L) / a!` satisfies
    `c = 1 + sum_{j in S} prod_{t=1..j} (a + t)  ==  1 + sum_{j in S} t_j  (mod p)`
  where `t_j = (-1)^j * prod_{t=1..j} (r - t) in Int`.
  1. Nonzero: every `t_j` (`j >= 1`) is divisible by `(r - 1)`, so
     `1 + sum_{j in S} t_j == 1 (mod r - 1)`. Since `r >= 3`, `r - 1 >= 2`,
     so `Z != 0` (`1 <= Z.natAbs`).
  2. Bounded: `|t_j| <= (r - 1)!` for all `1 <= j < r`, so
     `|Z| <= 1 + (r - 1) * (r - 1)! <= r! < p`.
  3. Since `1 <= |Z| < p` and `(c : Int) == Z (mod p)`, `not (p | c)`.
  4. By `exact_of_block_obstruction`, `Achievable a p k <-> k <= vp p (fact a)`.

(Note: `r = 2` is the unique exception because `r - 1 = 1` and `1 + t_1 = 1 - 1 = 0`.)

Zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`,
standard axioms only.

Author: @staccoverflow
-/

import Init

namespace Erdos404AllR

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
        have hm' : p ^ vpAux p fuel (x / p) * p ∣ x / p * p :=
          Nat.mul_dvd_mul_right (ih (x / p)) p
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
      have hsum_split : sumFact L = sumFact lo + sumFact hi := sumFact_filter_split f L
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
      have h1 : p ^ (v + 1) ∣ fact a * c := hd
      rw [Nat.pow_succ] at h1
      rwa [hq, Nat.mul_assoc] at h1
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by have := hp.1; omega : 0 < p)) hd'
  have hcop : Nat.gcd p q = 1 := by
    rcases hp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with h1 | heq
    · exact h1
    · exfalso; apply hp_not_q; rw [← heq]; exact Nat.gcd_dvd_right p q
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop hq_mul

/-- Rising product `(a + 1) * (a + 2) * ... * (a + j)`. -/
def riseProd (a : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => riseProd a j * (a + j + 1)

theorem fact_add_eq_mul_riseProd (a j : Nat) :
    fact (a + j) = fact a * riseProd a j := by
  induction j with
  | zero => simp [riseProd]
  | succ j ih =>
      rw [Nat.add_succ, fact, riseProd, ih, Nat.mul_comm (a + j + 1), Nat.mul_assoc]

/-- Signed falling product in `Int`:
`negFall r j = (-1)^j * (r - 1) * (r - 2) * ... * (r - j)`. -/
def negFall (r : Nat) : Nat → Int
  | 0 => 1
  | j + 1 => negFall r j * (-(↑(r - (j + 1)) : Int))

/-- Exact divisibility: `(r - 1 : Int) | negFall r j` for all `1 <= j`. -/
theorem dvd_negFall {r j : Nat} (hj : 1 ≤ j) :
    (↑(r - 1) : Int) ∣ negFall r j := by
  induction j with
  | zero => omega
  | succ j ih =>
      simp only [negFall]
      cases j with
      | zero =>
          simp only [negFall, Int.one_mul]
          refine ⟨-1, by omega⟩
      | succ j' =>
          exact Int.dvd_mul_of_dvd_left (ih (by omega))

/-- Exact magnitude bound: `(negFall r j).natAbs <= fact (r - 1)` for all `j <= r`. -/
theorem natAbs_negFall_le_fact (r j : Nat) (hjr : j ≤ r) :
    (negFall r j).natAbs ≤ fact (r - 1) := by
  have aux : ∀ j : Nat, j < r → (negFall r j).natAbs * fact (r - 1 - j) = fact (r - 1) := by
    intro j hj
    induction j with
    | zero => simp [negFall]
    | succ j ih =>
        have ih' := ih (by omega)
        simp only [negFall, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
        have hstep : fact (r - 1 - j) = (r - 1 - j) * fact (r - 1 - (j + 1)) := by
          have heq : r - 1 - j = (r - 1 - (j + 1)) + 1 := by omega
          conv => lhs; rw [heq]
          simp only [fact, ← heq]
        have hsub : r - (j + 1) = r - 1 - j := by omega
        rw [hsub]
        calc
          (negFall r j).natAbs * (r - 1 - j) * fact (r - 1 - (j + 1))
              = (negFall r j).natAbs * ((r - 1 - j) * fact (r - 1 - (j + 1))) := by
                rw [Nat.mul_assoc]
          _ = (negFall r j).natAbs * fact (r - 1 - j) := by rw [← hstep]
          _ = fact (r - 1) := ih'
  by_cases hlt : j < r
  · have h := aux j hlt
    rw [← h]
    exact Nat.le_mul_of_pos_right _ (fact_pos _)
  · have heq : j = r := by omega
    subst j
    cases r with
    | zero => simp [negFall, fact]
    | succ r' =>
        simp only [negFall, Nat.sub_self, Int.natCast_zero, Int.neg_zero, Int.mul_zero,
          Int.natAbs_zero]
        exact Nat.zero_le _

/-- Congruence: `p | ((riseProd a j : Int) - negFall r j)` whenever `p | a + r` and `j < r`. -/
theorem dvd_riseProd_sub_negFall {a p r j : Nat} (hpa : p ∣ a + r) (hjr : j < r) :
    (↑p : Int) ∣ (↑(riseProd a j) : Int) - negFall r j := by
  induction j with
  | zero => simp [riseProd, negFall]
  | succ j ih =>
      have ih' := ih (by omega)
      simp only [riseProd, negFall, Int.natCast_mul]
      have hfac : (↑p : Int) ∣ (↑(a + j + 1) : Int) - (-(↑(r - (j + 1)) : Int)) := by
        have heq : (↑(a + j + 1) : Int) - (-(↑(r - (j + 1)) : Int)) = (↑(a + r) : Int) := by
          omega
        rw [heq]
        obtain ⟨q, hq⟩ := hpa
        exact ⟨↑q, by omega⟩
      have hsplit : (↑(riseProd a j) : Int) * (↑(a + j + 1) : Int) -
            negFall r j * (-(↑(r - (j + 1)) : Int)) =
          ((↑(riseProd a j) : Int) - negFall r j) * (↑(a + j + 1) : Int) +
          negFall r j * ((↑(a + j + 1) : Int) - (-(↑(r - (j + 1)) : Int))) := by
        simp only [Int.sub_mul, Int.mul_sub]
        omega
      rw [hsplit]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left ih') (Int.dvd_mul_of_dvd_right hfac)

/-- Sum of `riseProd a (n - a)` over a list `L`. -/
def sumRise (a : Nat) (L : List Nat) : Nat :=
  (L.map (fun n => riseProd a (n - a))).sum

/-- Sum of `negFall r (n - a)` over a list `L` in `Int`. -/
def sumNeg (a r : Nat) (L : List Nat) : Int :=
  match L with
  | [] => 0
  | n :: ns => negFall r (n - a) + sumNeg a r ns

theorem sumFact_eq_mul_sumRise (a : Nat) {L : List Nat} (hgt : ∀ n ∈ L, a ≤ n) :
    sumFact L = fact a * sumRise a L := by
  induction L with
  | nil => simp [sumFact, sumRise]
  | cons n ns ih =>
      have hn : a ≤ n := hgt n (by simp)
      have hns := ih (fun m hm => hgt m (by simp [hm]))
      simp only [sumFact, sumRise, List.map_cons, List.sum_cons, Nat.mul_add]
      rw [show n = a + (n - a) by omega, fact_add_eq_mul_riseProd]
      rw [show (a + (n - a)) - a = n - a by omega]
      rw [show fact a * riseProd a (n - a) + (List.map fact ns).sum =
          fact a * riseProd a (n - a) + sumFact ns from rfl]
      rw [hns]
      rfl

theorem dvd_sumRise_sub_sumNeg {a p r : Nat} {L : List Nat}
    (hpa : p ∣ a + r) (hmem : ∀ n ∈ L, a < n ∧ n < a + r) :
    (↑p : Int) ∣ (↑(sumRise a L) : Int) - sumNeg a r L := by
  induction L with
  | nil => simp [sumRise, sumNeg]
  | cons n ns ih =>
      have ⟨hlo, hhi⟩ := hmem n (by simp)
      have h0 := dvd_riseProd_sub_negFall (a := a) (j := n - a) hpa (by omega)
      have h1 := ih (fun m hm => hmem m (by simp [hm]))
      simp only [sumRise, sumNeg, List.map_cons, List.sum_cons, Int.natCast_add]
      have hsplit : (↑(riseProd a (n - a)) : Int) + (↑(List.map (fun m => riseProd a (m - a)) ns).sum : Int) -
            (negFall r (n - a) + sumNeg a r ns) =
          ((↑(riseProd a (n - a)) : Int) - negFall r (n - a)) +
          ((↑(sumRise a ns) : Int) - sumNeg a r ns) := by
        dsimp only [sumRise]; omega
      rw [hsplit]
      exact Int.dvd_add h0 h1

theorem dvd_sumNeg {a r : Nat} {L : List Nat} (hmem : ∀ n ∈ L, a < n) :
    (↑(r - 1) : Int) ∣ sumNeg a r L := by
  induction L with
  | nil => simp [sumNeg]
  | cons n ns ih =>
      have hn : a < n := hmem n (by simp)
      simp only [sumNeg]
      exact Int.dvd_add (dvd_negFall (by omega)) (ih (fun m hm => hmem m (by simp [hm])))

theorem natAbs_sumNeg_le {a r : Nat} {L : List Nat}
    (hmem : ∀ n ∈ L, a < n ∧ n < a + r) :
    (sumNeg a r L).natAbs ≤ L.length * fact (r - 1) := by
  induction L with
  | nil => simp [sumNeg]
  | cons n ns ih =>
      have ⟨_, hhi⟩ := hmem n (by simp)
      have h0 : (negFall r (n - a)).natAbs ≤ fact (r - 1) :=
        natAbs_negFall_le_fact r (n - a) (by omega)
      have h1 := ih (fun m hm => hmem m (by simp [hm]))
      simp only [sumNeg, List.length_cons, Nat.succ_mul]
      have htri : (negFall r (n - a) + sumNeg a r ns).natAbs ≤
          (negFall r (n - a)).natAbs + (sumNeg a r ns).natAbs :=
        Int.natAbs_add_le _ _
      omega

/-- Helper: a duplicate-free list of naturals all lying in `[lo, hi)` has length `<= hi - lo`. -/
theorem length_le_of_nodup_range {lo hi : Nat} {L : List Nat}
    (hnd : L.Nodup) (hmem : ∀ n ∈ L, lo ≤ n ∧ n < hi) :
    L.length ≤ hi - lo := by
  have aux_strong : ∀ d : Nat, ∀ a b : Nat, ∀ M : List Nat,
      b - a ≤ d → M.Nodup → (∀ n ∈ M, a ≤ n ∧ n < b) → M.length ≤ b - a := by
    intro d
    induction d with
    | zero =>
        intro a b M hba _ hm
        cases M with
        | nil => simp
        | cons z _ => have := hm z (by simp); omega
    | succ d ihd =>
        intro a b M hba hMnd hMmem
        cases M with
        | nil => simp
        | cons z zs =>
            have ⟨hznot, hzs⟩ := List.nodup_cons.mp hMnd
            have ⟨hza, hzb⟩ := hMmem z (by simp)
            let lt' := zs.filter (fun n => decide (n < z))
            let gt' := zs.filter (fun n => decide (z < n))
            have hlen' : zs.length = lt'.length + gt'.length := by
              have aux2 : ∀ ys : List Nat, (∀ y ∈ ys, y ≠ z) →
                  ys.length = (ys.filter (fun n => decide (n < z))).length +
                              (ys.filter (fun n => decide (z < n))).length := by
                intro ys hne
                induction ys with
                | nil => simp
                | cons y ys' ih' =>
                    have hyne : y ≠ z := hne y (by simp)
                    have hrest := ih' (fun w hw => hne w (by simp [hw]))
                    by_cases hlt : y < z
                    · simp only [List.filter_cons, show decide (y < z) = true by simp [hlt],
                        show decide (z < y) = false by simp; omega,
                        Bool.false_eq_true, ite_true, ite_false, List.length_cons, hrest]
                      omega
                    · simp only [List.filter_cons, show decide (y < z) = false by simp; omega,
                        show decide (z < y) = true by simp; omega,
                        Bool.false_eq_true, ite_true, ite_false, List.length_cons, hrest]
                      omega
              exact aux2 zs (fun y hy heq => hznot (by rwa [← heq]))
            have hlt_len : lt'.length ≤ z - a :=
              ihd a z lt' (by omega) (nodup_filter _ hzs)
                (fun n hn => by
                  simp only [lt', List.mem_filter, decide_eq_true_eq] at hn
                  exact ⟨(hMmem n (by simp [hn.1])).1, hn.2⟩)
            have hgt_len : gt'.length ≤ b - (z + 1) :=
              ihd (z + 1) b gt' (by omega) (nodup_filter _ hzs)
                (fun n hn => by
                  simp only [gt', List.mem_filter, decide_eq_true_eq] at hn
                  exact ⟨by omega, (hMmem n (by simp [hn.1])).2⟩)
            simp only [List.length_cons, hlen']
            omega
  exact aux_strong (hi - lo) lo hi L (Nat.le_refl _) hnd hmem

/-- Main theorem (UNIVERSAL ALL-`r` CLASSIFICATION for Erdos #404):
For ALL `r >= 1` with `r != 2`, ALL primes `p > fact r`, ALL `a : Nat`
with `p | a + r`, and ALL `k : Nat`:
  `Achievable a p k <-> k <= vp p (fact a)`. -/
theorem erdos404_universal_all_r (r a p : Nat)
    (hr : 1 ≤ r) (hrne2 : r ≠ 2) (hp : IsPrime p) (hp_gt : fact r < p)
    (hpa : p ∣ a + r) :
    ∀ k : Nat, Achievable a p k ↔ k ≤ vp p (fact a) := by
  apply exact_of_block_obstruction (r := r) hp hr hpa
  intro L hnd hmem hdvd
  by_cases hr1 : r = 1
  · subst r
    have hnil : L = [] := by
      cases L with
      | nil => rfl
      | cons x _ => have := hmem x (by simp); omega
    subst L
    simp only [sumFact, List.map_nil, List.sum_nil, Nat.add_zero] at hdvd
    exact not_pow_succ_vp_dvd hp.1 (fact_pos a) hdvd
  · have hr3 : 3 ≤ r := by omega
    have hfac : fact a + sumFact L = fact a * (1 + sumRise a L) := by
      rw [sumFact_eq_mul_sumRise a (fun n hn => by have := (hmem n hn).1; omega),
        Nat.mul_add, Nat.mul_one]
    rw [hfac] at hdvd
    have hp_c : p ∣ 1 + sumRise a L := prime_dvd_coeff_of_pow_dvd hp hdvd
    let Z : Int := 1 + sumNeg a r L
    -- 1. p | Z (since (1 + sumRise) - Z = sumRise - sumNeg is divisible by p)
    have hp_Z : (↑p : Int) ∣ Z := by
      have hd1 : (↑p : Int) ∣ (↑(1 + sumRise a L) : Int) := by
        obtain ⟨q, hq⟩ := hp_c; exact ⟨↑q, by omega⟩
      have hd2 := dvd_sumRise_sub_sumNeg hpa hmem
      have hsub := Int.dvd_sub hd1 hd2
      have heq : (↑(1 + sumRise a L) : Int) - ((↑(sumRise a L) : Int) - sumNeg a r L) = Z := by
        dsimp only [Z]; omega
      rwa [heq] at hsub
    -- 2. Z != 0 (since Z == 1 mod (r - 1) and r - 1 >= 2)
    have hZ_ne : Z ≠ 0 := by
      intro h0
      have hd_neg : (↑(r - 1) : Int) ∣ sumNeg a r L :=
        dvd_sumNeg (fun n hn => (hmem n hn).1)
      have hd_Z : (↑(r - 1) : Int) ∣ Z := by rw [h0]; exact Int.dvd_zero _
      have hd_one : (↑(r - 1) : Int) ∣ (1 : Int) := by
        have := Int.dvd_sub hd_Z hd_neg
        have heq : Z - sumNeg a r L = (1 : Int) := by dsimp only [Z]; omega
        rwa [heq] at this
      have hle := Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp hd_one)
      omega
    -- 3. |Z| <= 1 + (r - 1) * (r - 1)! <= r! < p
    have hlen_le : L.length ≤ r - 1 := by
      have := length_le_of_nodup_range (lo := a + 1) (hi := a + r) hnd
        (fun n hn => by have := hmem n hn; omega)
      omega
    have hZ_abs_le : Z.natAbs ≤ fact r := by
      have htri : Z.natAbs ≤ 1 + (sumNeg a r L).natAbs := by
        dsimp only [Z]
        exact Int.natAbs_add_le 1 (sumNeg a r L)
      have hsum_le : (sumNeg a r L).natAbs ≤ (r - 1) * fact (r - 1) :=
        Nat.le_trans (natAbs_sumNeg_le hmem) (Nat.mul_le_mul_right _ hlen_le)
      have hfact_r : fact r = (r - 1) * fact (r - 1) + fact (r - 1) := by
        have heq : r = (r - 1) + 1 := by omega
        conv => lhs; rw [heq, fact]
        rw [Nat.succ_mul, Nat.add_comm]
      have hpos : 1 ≤ fact (r - 1) := fact_pos (r - 1)
      omega
    -- 4. Contradiction: p | Z.natAbs and 1 <= Z.natAbs <= fact r < p
    have hnat_dvd : p ∣ Z.natAbs := Int.natCast_dvd_natCast.mp (by
      exact (Int.dvd_natAbs (a := (↑p : Int)) (b := Z)).mpr hp_Z)
    have hZ_pos : 0 < Z.natAbs := Int.natAbs_pos.mpr hZ_ne
    have := Nat.le_of_dvd hZ_pos hnat_dvd
    omega

/-- Corollary: for every `r >= 1` with `r != 2`, every prime `p > r!`, and every `a`
with `p | a + r`, the exponents in `Erdos404.erdos_404.parts.i` are bounded sharply
by `vp p (fact a)`. -/
theorem erdos404_universal_bounded (r a p : Nat)
    (hr : 1 ≤ r) (hrne2 : r ≠ 2) (hp : IsPrime p) (hp_gt : fact r < p)
    (hpa : p ∣ a + r) :
    ∃ K : Nat, ∀ k : Nat, Achievable a p k → k ≤ K :=
  ⟨vp p (fact a), fun k hk => (erdos404_universal_all_r r a p hr hrne2 hp hp_gt hpa k).mp hk⟩

#print axioms erdos404_universal_all_r
#print axioms erdos404_universal_bounded

end Erdos404AllR
