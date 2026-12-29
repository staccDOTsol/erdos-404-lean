> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-404-lean

Standalone zero-Mathlib Lean 4.37.1 formalization proving exact `f(a, p) = v_p(a!)` classifications on three infinite residue classes for Erdos Problem #404.

Author: Jarett Dunn (`@staccoverflow`).

## Context and Exact Scope

Erdos Problem #404 (`google-deepmind/formal-conjectures`, `ErdosProblems/404.lean`) asks for which integers `a >= 1` and primes `p` there is a finite upper bound on the exponents `k` such that there exist `a = a_1 < a_2 < ... < a_n` with `p^k | (a_1! + ... + a_n!)`, and how the greatest such exponent `f(a, p)` behaves.

The full problem remains open. This repository proves unconditionally in standalone Lean 4.37.1 (`import Init` only, zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`, standard axioms only) that `Achievable a p k <-> k <= vp p (fact a)` (so `f(a, p) = v_p(a!)` sharply) for:

- `p | a + 1` for all primes `p >= 2` (`Erdos404.erdos404_exact_mod_neg1`).
- `p | a + 3` for all primes `p >= 5` (`Erdos404.erdos404_exact_mod_neg3`).
- `p | a + 4` for all primes `p >= 11` (`Erdos404.erdos404_exact_mod_neg4`).
- Unified finite-bound corollary (`Erdos404.erdos404_bounded_classes`).
- **Universal all-`r != 2` theorem (`Erdos404AllR.lean`):**
  - `Erdos404AllR.erdos404_universal_all_r`: for ALL `r >= 1` with `r != 2`, ALL primes `p > r!`, ALL `a : Nat` with `p | a + r`, and ALL `k : Nat`, `Achievable a p k <-> k <= vp p (fact a)`.
  - `Erdos404AllR.erdos404_universal_bounded`: unified finite-bound corollary for `Erdos404.erdos_404.parts.i`.
  - Note: `r = 2` is the unique exception because `r - 1 = 1` and `1 + t_1 = 1 - 1 = 0`.

Representation note: under `import Init`, `Achievable a p k` represents the finite set `{a} u S` as a duplicate-free list `L : List Nat` with `L.Nodup` and `forall n in L, a < n`.

## Proof Outline

If `p | a + r` (`r >= 1`), every factorial `n!` with `n >= a + r` is divisible by `p^(v_p(a!) + 1)`, so it suffices to check all duplicate-free subsets `L` of `(a, a + r)`:

- `r = 1`: `L = []`, reduced sum `1` (nonzero mod `p` for all `p >= 2`).
- `r = 3`: reduced block terms mod `p` are `(1, -2, 2)`, whose subset sums containing `1` lie in `{1, -1, 3}` (all nonzero mod `p` for `p >= 5`).
- `r = 4`: reduced block terms mod `p` are `(1, -3, 6, -6)`, whose subset sums containing `1` lie in `{-8, -5, -2, 1, 4, 7}` (all nonzero mod `p` for `p >= 11`).
- General `r >= 3`: every reduced term `t_j = (-1)^j * (r - 1) ... (r - j)` (`j >= 1`) is divisible by `r - 1`, so `Z = 1 + sum_{j in S} t_j == 1 (mod r - 1)` is always nonzero; meanwhile `|Z| <= 1 + (r - 1) * (r - 1)! <= r! < p`, so `p` cannot divide `Z`.

## Verification

Toolchain: Lean `4.37.1`.

```sh
lean -DautoImplicit=false Erdos404.lean
lean -DautoImplicit=false Erdos404AllR.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom audit output:

- `Erdos404.erdos404_exact_mod_neg1`: `[propext, Classical.choice, Quot.sound]`
- `Erdos404.erdos404_exact_mod_neg3`: `[propext, Classical.choice, Quot.sound]`
- `Erdos404.erdos404_exact_mod_neg4`: `[propext, Classical.choice, Quot.sound]`
- `Erdos404.erdos404_bounded_classes`: `[propext, Classical.choice, Quot.sound]`
- `Erdos404AllR.erdos404_universal_all_r`: `[propext, Classical.choice, Quot.sound]`
- `Erdos404AllR.erdos404_universal_bounded`: `[propext, Classical.choice, Quot.sound]`

No `sorry`, no `native_decide`, no custom axioms, no Mathlib, and no warnings.

## License

MIT. See [LICENSE](LICENSE).
