# Erdős Problem 291: upper density one

This folder holds a Lean 4 and Mathlib formalization of an unconditional
density result about the denominators of harmonic numbers.

For $n \ge 1$, let $L_n = \operatorname{lcm}(1, \ldots, n)$ and
$a_n = \sum_{k=1}^{n} L_n / k$, so that $H_n = a_n / L_n$. Erdős and Graham asked
how often $\gcd(a_n, L_n) > 1$, which is when the fraction $a_n / L_n$ is not
already in lowest terms ([Erdős Problem 291](https://www.erdosproblems.com/291)).

This project proves that the set of such $n$ has upper density one:

```lean
theorem erdos_291_upper_density_one :
    atTop.limsup (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (a n) (L n) > 1)).card : ℝ) /
        (N : ℝ) : EReal)) = 1
```

This formalizes Theorem 2 of Jonathan Agustin,
[Densities of Denominator Cancellation in Harmonic Numbers](https://doi.org/10.5281/zenodo.25123544).
The Lean result concerns upper natural density only. Wu and Yan proved
the conclusion under rational linear independence of the reciprocals
of prime logarithms ([Theorem 2](https://doi.org/10.5802/crmath.282)).
The current theorem removes this hypothesis. Whether infinitely many
indices have no cancellation remains open.

## Files

- `Challenge.lean` holds the statement and the definitions of `L` and `a`.
  It imports only Mathlib.
- `Solution.lean` holds the proof, which has five steps:
  1. some prime $p$ divides $a_k$ for each $k \ge 2$;
  2. a spaced simultaneous Dirichlet-type return lemma;
  3. a transfer lemma: if $p$ is prime, $p \mid a_k$, $m \ge 1$ and
     $k p^m \le n < (k+1) p^m$, then $\gcd(a_n, L_n) > 1$;
  4. powers of finitely many primes that are simultaneously close to one
     common number $X$;
  5. for every $c < 1$, arbitrarily large $N$ with density at least $c$ up to
     $N$, so the limsup is $1$.
- `comparator.json` sets up the statement check for
  [Comparator](https://github.com/leanprover/comparator).
- `formalization.yaml` holds the Palomar metadata.

## Checking

The toolchain is `leanprover/lean4:v4.36.0` with Mathlib `v4.36.0`. From this
directory:

```bash
lake exe cache get
lake build
```

From the repository root, `scripts/verify-comparator.sh erdos/291` runs the
same check as Palomar. It needs `bwrap`, and it replays the solution through
the Lean kernel, NanoDa and con-ron. The only axioms used are `propext`,
`Classical.choice` and `Quot.sound`.

## AI assistance

I used OpenAI language models and Anthropic's Claude to propose candidate
arguments, draft portions of the proofs and exposition, generate code for
numerical checks, and review arguments and references. I personally worked
through the proof of the main theorem and take responsibility for the
manuscript's claims, citations, and text. This assistance does not constitute
independent human peer review.

## Licence

Apache-2.0. See `LICENSE` at the repository root.
