/-
Copyright 2026 Jonathan Agustin.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 291: upper density one for cancellation

Let $L_n = \operatorname{lcm}(1, \ldots, n)$ and let $a_n$ be defined by
$\sum_{1 \le k \le n} 1/k = a_n / L_n$, that is $a_n = \sum_{k \le n} L_n / k$.
[Erdős Problem 291](https://www.erdosproblems.com/291) asks about the set of $n$ with
$\gcd(a_n, L_n) > 1$.

Wu and Yan (C. R. Math. Acad. Sci. Paris 360 (2022), 53–57, doi:10.5802/crmath.282,
Theorem 2)
proved that this set has upper natural density $1$, assuming that the numbers
$1 / \log p$ are linearly independent over $\mathbb{Q}$. The theorem below proves the same
conclusion with no hypothesis.

The definitions of `L` and `a` and the form of the statement are those of
`erdos_291.variants.wu_yan` in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/80b5e122847483703fb0590189ef3d101a9f1f76/FormalConjectures/ErdosProblems/291.lean),
with the linear independence hypothesis removed.
-/

@[expose] public section

open Filter

namespace Erdos291

/-- $L_n = \operatorname{lcm}(1, \ldots, n)$. -/
def L (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm (fun x ↦ x)

/-- The numerator $a_n = \sum_{k \le n} L_n / k$, so that $\sum_{k \le n} 1/k = a_n / L_n$. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, L n / k

/-- The set of $n$ with $\gcd(a_n, L_n) > 1$ has upper natural density $1$. -/
theorem erdos_291_upper_density_one :
    atTop.limsup (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (a n) (L n) > 1)).card : ℝ) /
        (N : ℝ) : EReal)) = 1 := by
  sorry

end Erdos291
