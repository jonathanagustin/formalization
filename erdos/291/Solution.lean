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
# Erdős Problem 291: upper density one (solution)

Proof of the unconditional upper density one result for Erdős Problem 291.
Comparator checks that `Erdos291.erdos_291_upper_density_one` below has exactly the statement
of its counterpart in `Challenge.lean`.
-/

@[expose] public section

open Filter Finset
namespace Erdos291
def L (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm (fun x ↦ x)
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, L n / k

lemma exists_prime_dvd_a {k : ℕ} (hk : 2 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a k := by
  have h : L k ≠ 0 := by simp [L, Finset.lcm_eq_zero_iff]
  have hd : 2 ∣ L k := Finset.dvd_lcm (f := fun x : ℕ => x) (mem_Icc.mpr ⟨by decide, hk⟩)
  have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
  have ha : L k / 1 ≤ a k := Finset.single_le_sum (f := fun i => L k / i)
    (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  exact Nat.exists_prime_and_dvd (by omega)

/-- Two sufficiently separated terms of a convergent subsequence of fractional
parts give a simultaneous return with strictly positive exponents. -/
lemma exists_spaced_dirichlet_return {I : Type*} [Fintype I]
    (α : I → ℝ) (hα : ∀ i, 0 < α i) {ε : ℝ} (hε : 0 < ε) (T₀ : ℕ) :
    ∃ t : ℕ, T₀ ≤ t ∧ ∀ i : I, ∃ m : ℕ, 1 ≤ m ∧ |((t : ℝ) * α i) - (m : ℝ)| < ε := by
  let x : ℕ → I → ℝ := fun n i => Int.fract (n * α i)
  have hx : ∀ n, x n ∈ Set.Icc (0 : I → ℝ) 1 :=
    fun n => ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  obtain ⟨y, _, f, hf, hy⟩ := isCompact_Icc.tendsto_subseq hx
  have ht : Tendsto f atTop atTop := tendsto_atTop_mono (fun n => hf.id_le n) tendsto_id
  have near : ∀ᶠ n in atTop, ∀ i, |x (f n) i - y i| < ε/2 := by
    refine eventually_all.mpr fun i => ?_
    simpa [Real.dist_eq, Function.comp_def] using
      (Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp hy i) (ε/2) (by positivity))
  obtain ⟨b, hb⟩ := near.exists
  have far : ∀ᶠ n in atTop, ∀ i, (f b : ℝ) * α i + 1 ≤ f n * α i := by
    refine eventually_all.mpr fun i => ?_
    exact (((tendsto_natCast_atTop_atTop.comp ht).atTop_mul_const
      (hα i))).eventually (eventually_ge_atTop _)
  obtain ⟨c, hc, hd, he⟩ := (near.and (far.and
    (ht.eventually (eventually_ge_atTop (f b + T₀))))).exists
  refine ⟨f c - f b, by omega, fun i => ?_⟩
  have hm := Int.floor_mono (hd i)
  rw [Int.floor_add_one] at hm
  let z := ⌊(f c : ℝ) * α i⌋ - ⌊(f b : ℝ) * α i⌋
  have hz : 1 ≤ z := by unfold z; omega
  refine ⟨z.toNat, by omega, ?_⟩
  rw [Nat.cast_sub (by omega : f b ≤ f c), ← Int.cast_natCast (R := ℝ) z.toNat, Int.toNat_of_nonneg (by omega : 0 ≤ z)]
  unfold z
  rw [Int.cast_sub, ← Int.self_sub_fract, ← Int.self_sub_fract]
  have h1 := abs_lt.mp (hc i)
  have h2 := abs_lt.mp (hb i)
  unfold x at h1 h2
  apply abs_lt.mpr
  constructor <;> linarith

/-- Scale the whole prefix. The multiples contribute a multiple of a k;
every remaining summand is divisible by p separately. -/
lemma transfer {k p m n : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hd : p ∣ a k) (hm : 1 ≤ m)
    (lo : k * p ^ m ≤ n) (hi : n < (k+1) * p ^ m) :
    1 < Nat.gcd (a n) (L n) := by
  let q := p ^ m
  have hq : 0 < q := pow_pos hp.pos _
  have sub : ∀ i ∈ Icc 1 k, i*q ∈ Icc 1 n := by
    intro i hi'
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi'
    exact mem_Icc.mpr ⟨by simpa using Nat.mul_le_mul hl (show 1 ≤ q from hq),
      (Nat.mul_le_mul_right q hu).trans lo⟩
  have dv (i) (h : i ∈ Icc 1 n) : i ∣ L n := dvd_lcm (f := id) h
  have dq : q ∣ L n := by simpa using dv _ (sub 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩))
  have dk : L k ∣ L n / q := by
    apply Finset.lcm_dvd_iff.mpr
    intro i hi'
    exact (Nat.dvd_div_iff_mul_dvd dq).mpr (by rw [mul_comm]; exact dv _ (sub i hi'))
  obtain ⟨b,hb⟩ := dk
  have eq : L n = L k * b * q := by rw [← hb, Nat.div_mul_cancel dq]
  let s := (Icc 1 k).image (fun i => i*q)
  have hs : s ⊆ Icc 1 n := by
    intro i hi'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
    exact sub _ hj
  have main : ∑ i ∈ s, L n / i = a k * b := by
    unfold s a
    rw [sum_image, sum_mul]
    · apply sum_congr rfl
      intro i h
      have ip := (mem_Icc.mp h).1
      apply Nat.div_eq_of_eq_mul_left (by positivity)
      rw [eq, show L k / i * b * (i*q) = L k / i * i * b * q by ring,
        Nat.div_mul_cancel (show i ∣ L k from dvd_lcm (f := id) h)]
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hq h
  have da : p ∣ a n := by
    unfold a
    rw [← sum_sdiff hs, main]
    apply dvd_add _ (dvd_mul_of_dvd_left hd _)
    apply Finset.dvd_sum
    intro i h
    obtain ⟨hin,hout⟩ := mem_sdiff.mp h
    by_contra hn
    have cop := (hp.coprime_iff_not_dvd.mpr hn).pow_left m
    have di : q ∣ i := cop.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' (dv _ hin)]; exact dq)
    obtain ⟨r,hr⟩ := di
    rw [mul_comm] at hr
    apply hout
    refine mem_image.mpr ⟨r,mem_Icc.mpr ⟨?_,?_⟩,hr.symm⟩
    · have := (mem_Icc.mp hin).1
      by_contra! he
      simp [show r = 0 by omega] at hr
      omega
    · have hh : r*q < (k+1)*q := hr ▸ ((mem_Icc.mp hin).2.trans_lt hi)
      exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right hh (Nat.zero_le _))
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by
    unfold L
    exact Nat.pos_of_ne_zero (by simp [Finset.lcm_eq_zero_iff])))
    (Nat.dvd_gcd da ((dvd_pow_self p (by omega : m ≠ 0)).trans dq)))

open Real
lemma simultaneous_powers {I : Type*} [Fintype I] (p : I → ℕ)
    (hp : ∀ i, (p i).Prime) {δ : ℝ} (hd : 0 < δ) (B : ℝ) :
    ∃ X : ℝ, B ≤ X ∧ 0 < X ∧ ∀ i, ∃ m : ℕ, 1 ≤ m ∧
      |(p i : ℝ)^m - X| < δ * X := by
  have lp (i) : 0 < Real.log (p i) := Real.log_pos (by exact_mod_cast (hp i).one_lt)
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt (x := 0)) δ hd
  let D := ∑ i, Real.log (p i)
  have hD : 0 ≤ D := sum_nonneg fun i _ => (lp i).le
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop B))
  obtain ⟨t,ht,H⟩ := exists_spaced_dirichlet_return (fun i => 1 / Real.log (p i))
    (fun i => by exact one_div_pos.mpr (lp i)) (show 0 < r / (D+1) by positivity) T
  refine ⟨Real.exp t,hT t ht,Real.exp_pos _,fun i => ?_⟩
  obtain ⟨m,hm,h⟩ := H i
  refine ⟨m,hm,?_⟩
  have le : Real.log (p i) ≤ D := single_le_sum (f := fun j => Real.log (p j))
    (fun j _ => (lp j).le) (mem_univ i)
  have hh : |(m : ℝ) * Real.log (p i) - t| < r := by
    rw [abs_sub_comm]
    have e := lp i
    have u := (lt_div_iff₀ (by positivity : 0 < D+1)).mp h
    have v := (mul_le_mul_of_nonneg_left (show Real.log (p i) ≤ D+1 by linarith)
      (abs_nonneg ((t : ℝ) * (1 / Real.log (p i)) - m))).trans_lt u
    rw [← abs_of_pos e, ← abs_mul, abs_of_pos e] at v
    rwa [sub_mul, mul_assoc, one_div_mul_cancel e.ne', mul_one] at v
  have w := hr' (x := (m : ℝ)*Real.log (p i) - t) (by simpa [Real.dist_eq] using hh)
  rw [Real.dist_eq, Real.exp_zero, Real.exp_sub, Real.exp_nat_mul,
    Real.exp_log (by exact_mod_cast (hp i).pos : 0 < (p i : ℝ)),
    div_sub_one (Real.exp_pos _).ne', abs_div, abs_of_pos (Real.exp_pos _)] at w
  exact (div_lt_iff₀ (Real.exp_pos _)).mp w

def count (N : ℕ) :=
  ((Icc 1 N).filter (fun n => Nat.gcd (a n) (L n) > 1)).card

/-- Trim each scaled cell by d on both sides before rounding to integers.
The resulting cells are disjoint even when the chosen primes repeat. -/
lemma dense_prefix (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (B : ℕ) :
    ∃ N : ℕ, B ≤ N ∧ 0 < N ∧ c ≤ (count N : ℝ) / N := by
  let d := (1-c)/4
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (2/d)
  have hMd := (div_lt_iff₀ hd).mp hM
  let k (i : Fin M) := i.val + 2
  choose p hp ha using fun i : Fin M => exists_prime_dvd_a (k := k i) (by unfold k; omega)
  let R : ℝ := M + 2
  have hr : 1 ≤ R := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨X,hX,hx,H⟩ := simultaneous_powers p hp (show 0 < d/R by
    exact div_pos hd (by linarith)) (max (B+1 : ℝ) (1/d))
  obtain ⟨hb,hu⟩ := max_le_iff.mp hX
  have hdx := (div_le_iff₀ hd).mp hu
  let N := ⌊R*X⌋₊
  have hn : B+1 ≤ N := Nat.le_floor (by push_cast; nlinarith)
  refine ⟨N,by omega,by omega,?_⟩
  let S (i : Fin M) := Ico ⌈((k i : ℝ)+d)*X⌉₊ ⌈((k i : ℝ)+1-d)*X⌉₊
  have mem (i : Fin M) (n : ℕ) (h : n ∈ S i) :
      ((k i : ℝ)+d)*X ≤ n ∧ (n : ℝ) < ((k i : ℝ)+1-d)*X :=
    ⟨Nat.ceil_le.mp (mem_Ico.mp h).1, Nat.lt_ceil.mp (mem_Ico.mp h).2⟩
  have dis : (↑(univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint S := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro n h g
    obtain ⟨il,iu⟩ := mem i n h
    obtain ⟨jl,ju⟩ := mem j n g
    have sep (u v : Fin M) (h : u < v) : (k u : ℝ)+1 ≤ k v := by
      exact_mod_cast (show k u + 1 ≤ k v by unfold k; omega)
    rcases lt_or_gt_of_ne hij with h'|h'
    · nlinarith [mul_le_mul_of_nonneg_right (sep i j h') hx.le]
    · nlinarith [mul_le_mul_of_nonneg_right (sep j i h') hx.le]
  have sub : univ.biUnion S ⊆ (Icc 1 N).filter (fun n => Nat.gcd (a n) (L n) > 1) := by
    intro n h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    obtain ⟨l,u⟩ := mem i n hi
    have kr : (k i : ℝ)+1 ≤ R := by
      unfold R
      exact_mod_cast (show k i + 1 ≤ M+2 by unfold k; omega)
    obtain ⟨m,hm,he⟩ := H i
    have bd (z : ℝ) (hz : 0 ≤ z) (zr : z ≤ R) :
        |z*((p i : ℝ)^m-X)| ≤ d*X := by
      rw [abs_mul, abs_of_nonneg hz]
      refine (mul_le_mul zr he.le (abs_nonneg _) (by linarith)).trans ?_
      have rr : 0 < R := by linarith
      exact le_of_eq (by field_simp)
    have lo : k i * p i ^ m ≤ n := by
      have hh := (abs_le.mp (bd (k i) (by positivity) (by linarith))).2
      exact_mod_cast (show (k i : ℝ) * (p i : ℝ)^m ≤ n by linarith)
    have up : n < (k i + 1) * p i ^ m := by
      have hh := (abs_le.mp (bd (k i + 1) (by positivity) kr)).1
      exact_mod_cast (show (n : ℝ) < ((k i : ℝ)+1) * (p i : ℝ)^m by linarith)
    have pos := (hp i).pos
    have kp : 0 < k i := by unfold k; omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(show 0 < k i * p i ^ m by positivity).trans_le lo,
      Nat.le_floor (by nlinarith [mul_le_mul_of_nonneg_right kr hx.le])⟩,
      transfer (by unfold k; omega) (hp i) (ha i) hm lo up⟩
  have size (i : Fin M) : (1-3*d)*X ≤ ((S i).card : ℝ) := by
    unfold S
    rw [Nat.card_Ico]
    have suble (a b : ℕ) : (a : ℝ) - b ≤ ((a-b : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show a ≤ a-b+b by omega)
    refine le_trans ?_ (suble _ _)
    linarith [Nat.ceil_lt_add_one (show 0 ≤ ((k i : ℝ)+d)*X by positivity),
      Nat.le_ceil (((k i : ℝ)+1-d)*X)]
  have total : (M : ℝ)*((1-3*d)*X) ≤ (count N : ℝ) := by
    have hh : ((univ.biUnion S).card : ℝ) ≤ count N := by exact_mod_cast card_le_card sub
    rw [card_biUnion dis, Nat.cast_sum] at hh
    apply le_trans _ hh
    simpa using sum_le_sum (s := univ) (fun i _ => size i)
  apply (le_div_iff₀ (by exact_mod_cast (show 0 < N by omega) : 0 < (N : ℝ))).mpr
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by nlinarith : 0 ≤ R*X)) hc).trans
    (le_trans ?_ total)
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hx.le
  show c * R ≤ _
  unfold R d at *
  linarith

/-- Unconditional upper density one for cancellation (Theorem 2). -/
theorem upper_density_one :
    atTop.limsup (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (a n) (L n) > 1)).card : ℝ) /
        (N : ℝ) : EReal)) = 1 := by
  change limsup (fun N : ℕ => ((count N : ℝ) / N : EReal)) atTop = 1
  apply le_antisymm
  · refine limsup_le_of_le (h := ?_)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have le : count N ≤ N := by
      unfold count
      exact (card_filter_le _ _).trans (by simp)
    have hh : (count N : ℝ) / N ≤ 1 := by
      rw [div_le_iff₀ (by exact_mod_cast (show 0 < N by omega) : 0 < (N : ℝ)), one_mul]
      exact_mod_cast le
    exact (EReal.coe_le_coe_iff.mpr hh).trans (by simp)
  · by_contra! h
    obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real h
    have hc1 : c < 1 := by exact_mod_cast hc'
    apply (not_le_of_gt hc)
    refine le_limsup_of_frequently_le ?_
    rw [frequently_atTop]
    intro B
    obtain ⟨N,hN,_,h⟩ := dense_prefix (max c 0) (le_max_right _ _)
      (max_lt hc1 zero_lt_one) B
    exact ⟨N,hN,EReal.coe_le_coe_iff.mpr ((le_max_left _ _).trans h)⟩

/-- The headline statement, as in `Challenge.lean`. -/
theorem erdos_291_upper_density_one :
    atTop.limsup (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (a n) (L n) > 1)).card : ℝ) /
        (N : ℝ) : EReal)) = 1 :=
  upper_density_one

end Erdos291
