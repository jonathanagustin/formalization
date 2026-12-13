/-
Copyright 2026 The Erdos513UpperBound Authors.
Modified for the 12399/20000 upper bound and its verification.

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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Algebraic.Pi

/-!
# Palomar challenge for the bound 12399/20000 in Erdős Problem 513

The definitions of the ratio and maximum-term constant follow Formal Conjectures.
The challenge asks for the sharpened upper bound on that constant.
-/

@[expose] public section

open scoped Nat
open Filter Polynomial

namespace Polynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

noncomputable instance instAlgebraPi : Algebra R[X] (S → S) :=
  (RingHom.pi fun s ↦ (Polynomial.aeval s).toRingHom).toAlgebra

end Polynomial

namespace Erdos513

/-- The ratio $\mu(r, f) / M(r, f)$ of the maximum power-series term at the origin
to the maximum modulus on the circle $|z| = r$. -/
noncomputable def ratio (r : ℝ) (f : ℂ → ℂ) : ℝ :=
  (⨆ n, ‖iteratedDeriv n f 0 * (n ! : ℝ)⁻¹ * r ^ n‖) / (⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖)

/-- The **Erdős maximum term constant** $B$: the supremum, over all transcendental entire
functions $f$, of $\liminf_{r \to \infty} \mu(r, f) / M(r, f)$. -/
noncomputable def maxTermConstant : ℝ :=
  ⨆ f : {f : ℂ → ℂ // Transcendental ℂ[X] f ∧ Differentiable ℂ f},
    liminf (fun r : ℝ => ratio r f) atTop

/-- The Erdős maximum-term constant satisfies $B \le 12399/20000$. -/
theorem maxTermConstant_le : Erdos513.maxTermConstant ≤ (12399 : ℝ) / 20000 := by
  sorry

end Erdos513
