/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Data.ZMod.Basic
public import PrimitiveWords.Alphabet
public import PrimitiveWords.ClosedWalk
public import PrimitiveWords.Quiver

/-!
# Primitive words, primitive closed walks and the Gauss congruences

A word is primitive if it is not a proper power. This file contains the main results of the library
on primitive closed walks in a finite directed multigraph with adjacency matrix `A`, and their
consequences for the traces of powers of integer matrices. The closed walk trace formulas
assume `n ≠ 0`.

* `trace_pow_eq_sum_ncard`: `trace (A ^ n)` is the sum over the divisors `d` of `n` of the numbers
  of primitive closed walks of length `d`.
* `ncard_primitive_isClosedWalk_eq_sum_moebius`: the number of primitive closed walks of length `n`
  is `∑ d ∣ n, μ d * trace (A ^ (n / d))`.
* `ncard_primitive_isClosedWalk_eq_mul`: this number is `n` times the number of primitive closed
  walks of length `n` up to the choice of the starting edge.
* `ncard_primitive_chain_eq_sum_moebius`, `ncard_primitive_chain_eq_mul`: the same counts for a
  relation, with words of vertices.
* `gauss_congruence`: for every square matrix `A` over `ℤ` and every `n`, the number `n` divides
  `∑ d ∣ n, μ d * trace (A ^ (n / d))`.
* `trace_pow_prime_pow_modEq`: `trace (A ^ p ^ (k + 1)) ≡ trace (A ^ p ^ k)` modulo `p ^ (k + 1)`.

The results on words are in `PrimitiveWords.Primitive` and `PrimitiveWords.Alphabet`.
-/

@[expose] public section

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

namespace PrimitiveWords

/-- For a nonempty word `w` the following are equivalent: `w` is primitive; the rotations of `w` by
`0, 1, …, w.length - 1` letters are pairwise distinct; Mathlib's list of cyclic permutations of `w`
has no repetition; the least period of `w` under rotation by one letter is the length of `w`. -/
theorem isPrimitive_tfae {α : Type*} {w : List α} (hw : w ≠ []) :
    List.TFAE [
      IsPrimitive w,
      Set.InjOn (fun t ↦ w.rotate t) (Set.Iio w.length),
      w.cyclicPermutations.Nodup,
      Function.minimalPeriod (fun l : List α ↦ l.rotate 1) w = w.length] := by
  tfae_have 1 ↔ 2 := isPrimitive_iff_injOn hw
  tfae_have 1 ↔ 3 := isPrimitive_iff_nodup hw
  tfae_have 1 ↔ 4 := isPrimitive_iff_minimalPeriod hw
  tfae_finish

/-! ### Primitive closed walks -/

section ClosedWalk

variable {V E : Type*} [Fintype V] [DecidableEq V] [Finite E] (src tgt : E → V)

/-- The trace of the `n`-th power of the adjacency matrix, `n ≠ 0`, is the sum over the divisors `d`
of `n` of the numbers of primitive closed walks of length `d`. -/
theorem trace_pow_eq_sum_ncard {n : ℕ} (hn : n ≠ 0) :
    (adjacency src tgt ^ n).trace =
      ∑ d ∈ n.divisors,
        {w : List E | w.length = d ∧ IsPrimitive w ∧ IsClosedWalk src tgt w}.ncard := by
  rw [← ncard_isClosedWalk_eq_trace src tgt hn]
  exact ncard_eq_sum_ncard_isPrimitive (S := Cycle.Chain fun e f ↦ tgt e = src f)
    (fun v _ _ hk ↦ chain_power_iff _ v hk) hn

/-- The number of primitive closed walks of length `n ≠ 0` in a finite directed multigraph with
adjacency matrix `A` is the sum over the divisors `d` of `n` of `μ d * trace (A ^ (n / d))`. -/
theorem ncard_primitive_isClosedWalk_eq_sum_moebius {n : ℕ} (hn : n ≠ 0) :
    ({w : List E | w.length = n ∧ IsPrimitive w ∧ IsClosedWalk src tgt w}.ncard : ℤ) =
      ∑ d ∈ n.divisors, μ d * ((adjacency src tgt ^ (n / d)).trace : ℤ) := by
  refine (ncard_isPrimitive_eq_sum_moebius (S := Cycle.Chain fun e f ↦ tgt e = src f)
    (fun v _ _ hk ↦ chain_power_iff _ v hk) hn).trans (sum_congr rfl fun d hd ↦ ?_)
  rw [← ncard_isClosedWalk_eq_trace src tgt
    (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne']
  rfl

omit [Fintype V] [DecidableEq V] in
/-- The number of primitive closed walks of length `n` is `n` times the number of primitive closed
walks of length `n` up to the choice of the starting edge. -/
theorem ncard_primitive_isClosedWalk_eq_mul (n : ℕ) :
    {w : List E | w.length = n ∧ IsPrimitive w ∧ IsClosedWalk src tgt w}.ncard =
      n * {c : Cycle E |
        c.length = n ∧ IsAperiodic c ∧ Cycle.Chain (fun e f ↦ tgt e = src f) c}.ncard :=
  ncard_isPrimitive_eq_mul (Cycle.Chain fun e f ↦ tgt e = src f) n

omit [Fintype V] [DecidableEq V] in
/-- The number of primitive closed walks of length `n` is divisible by `n`. -/
theorem dvd_ncard_primitive_isClosedWalk (n : ℕ) :
    n ∣ {w : List E | w.length = n ∧ IsPrimitive w ∧ IsClosedWalk src tgt w}.ncard :=
  ⟨_, ncard_primitive_isClosedWalk_eq_mul src tgt n⟩

/-- The number of all closed walks of length `n ≠ 0` up to the choice of the starting edge,
primitive or not: multiplied by `n` it is the sum over the divisors `d` of `n` of
`φ d * trace (A ^ (n / d))`. -/
theorem mul_ncard_cycle_chain_eq_sum_totient {n : ℕ} (hn : n ≠ 0) :
    n * {c : Cycle E | c.length = n ∧ Cycle.Chain (fun e f ↦ tgt e = src f) c}.ncard =
      ∑ d ∈ n.divisors, d.totient * (adjacency src tgt ^ (n / d)).trace := by
  refine (mul_ncard_cycle_eq_sum_totient (S := Cycle.Chain fun e f ↦ tgt e = src f)
    (fun v _ _ hk ↦ chain_power_iff _ v hk) hn).trans (sum_congr rfl fun d hd ↦ ?_)
  rw [← ncard_isClosedWalk_eq_trace src tgt
    (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne']
  rfl

end ClosedWalk

/-- The version for a relation `r` on a finite type, or a directed graph without parallel edges,
where closed walks are written as words in the vertices: the number of primitive words `a₁ ⋯ aₙ`
with `r a₁ a₂, …, r aₙ₋₁ aₙ, r aₙ a₁` is the sum over the divisors `d` of `n ≠ 0` of
`μ d * trace (M ^ (n / d))`, where `M` is the 0-1 matrix of `r`. -/
theorem ncard_primitive_chain_eq_sum_moebius {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) [DecidableRel r] {n : ℕ} (hn : n ≠ 0) :
    ({w : List V | w.length = n ∧ IsPrimitive w ∧ Cycle.Chain r (w : Cycle V)}.ncard : ℤ) =
      ∑ d ∈ n.divisors, μ d * ((relMatrix r ^ (n / d)).trace : ℤ) := by
  rw [ncard_isPrimitive_eq_sum_moebius (S := Cycle.Chain r)
    (fun v _ _ hk ↦ chain_power_iff r v hk) hn]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [ncard_chain_eq_trace r (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne']

/-- The number of primitive words `a₁ ⋯ aₙ` with `r a₁ a₂, …, r aₙ₋₁ aₙ, r aₙ a₁` is `n` times the
number of their rotation classes. -/
theorem ncard_primitive_chain_eq_mul {V : Type*} [Finite V] (r : V → V → Prop) (n : ℕ) :
    {w : List V | w.length = n ∧ IsPrimitive w ∧ Cycle.Chain r (w : Cycle V)}.ncard =
      n * {c : Cycle V | c.length = n ∧ IsAperiodic c ∧ Cycle.Chain r c}.ncard :=
  ncard_isPrimitive_eq_mul (Cycle.Chain r) n

/-! ### Congruences for traces -/

section Congruence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Gauss congruence for a square matrix `A` over `ℕ`: the sum over the divisors `d` of `n` of
`μ d * trace (A ^ (n / d))` is divisible by `n`. -/
theorem gauss_congruence_nat (A : Matrix V V ℕ) (n : ℕ) :
    (n : ℤ) ∣ ∑ d ∈ n.divisors, μ d * ((A ^ (n / d)).trace : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h := ncard_primitive_isClosedWalk_eq_sum_moebius
    (E := Σ p : V × V, Fin (A p.1 p.2)) (fun e ↦ e.1.1) (fun e ↦ e.1.2) hn
  rw [adjacency_edgeSet] at h
  rw [← h]
  exact Int.natCast_dvd_natCast.2 (dvd_ncard_primitive_isClosedWalk _ _ n)

/-- For every square matrix over `ℤ` and every `n ≠ 0` there is a matrix over `ℕ` such that the
traces of all powers agree modulo `n`. -/
theorem exists_nat_matrix_trace_pow_modEq (A : Matrix V V ℤ) {n : ℕ} (hn : n ≠ 0) :
    ∃ B : Matrix V V ℕ, ∀ m, (A ^ m).trace ≡ ((B ^ m).trace : ℤ) [ZMOD n] := by
  refine ⟨Matrix.of fun i j ↦ (A i j % n).toNat, fun m ↦ ?_⟩
  set B : Matrix V V ℕ := Matrix.of fun i j ↦ (A i j % n).toNat with hB
  have hmap : (Int.castRingHom (ZMod n)).mapMatrix A = (Nat.castRingHom (ZMod n)).mapMatrix B := by
    ext i j
    have h : ((A i j % n).toNat : ℤ) = A i j % n :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn))
    have h' : ((A i j % n).toNat : ZMod n) = A i j := by
      rw [← Int.cast_natCast, h, ZMod.intCast_mod]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hB, Matrix.of_apply, eq_intCast,
      eq_natCast, h']
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
  have h₁ := AddMonoidHom.map_trace (Int.castRingHom (ZMod n)) (A ^ m)
  have h₂ := AddMonoidHom.map_trace (Nat.castRingHom (ZMod n)) (B ^ m)
  rw [← RingHom.mapMatrix_apply, map_pow] at h₁ h₂
  rw [hmap, ← h₂] at h₁
  simpa using h₁

/-- The Gauss congruence: for every square matrix `A` over `ℤ` and every `n`, the sum over the
divisors `d` of `n` of `μ d * trace (A ^ (n / d))` is divisible by `n`. -/
theorem gauss_congruence (A : Matrix V V ℤ) (n : ℕ) :
    (n : ℤ) ∣ ∑ d ∈ n.divisors, μ d * (A ^ (n / d)).trace := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨B, hB⟩ := exists_nat_matrix_trace_pow_modEq A hn
  refine (Int.ModEq.dvd_iff (Int.ModEq.sum fun d _ ↦ (hB (n / d)).mul_left (μ d))).2 ?_
  exact gauss_congruence_nat B n

/-- The companion of the Gauss congruence with Euler's function: for every square matrix `A` over
`ℤ` and every `n`, the sum over the divisors `d` of `n` of `φ d * trace (A ^ (n / d))` is divisible
by `n`. -/
theorem dvd_sum_totient_mul_trace_pow (A : Matrix V V ℤ) (n : ℕ) :
    (n : ℤ) ∣ ∑ d ∈ n.divisors, (d.totient : ℤ) * (A ^ (n / d)).trace := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨B, hB⟩ := exists_nat_matrix_trace_pow_modEq A hn
  refine (Int.ModEq.dvd_iff
    (Int.ModEq.sum fun d _ ↦ (hB (n / d)).mul_left (d.totient : ℤ))).2 ?_
  have h := mul_ncard_cycle_chain_eq_sum_totient
    (E := Σ p : V × V, Fin (B p.1 p.2)) (fun e ↦ e.1.1) (fun e ↦ e.1.2) hn
  rw [adjacency_edgeSet] at h
  exact_mod_cast Dvd.intro _ h

/-- The case of prime powers: for a prime `p` and a square matrix `A` over `ℤ`, the traces of
`A ^ p ^ (k + 1)` and `A ^ p ^ k` are congruent modulo `p ^ (k + 1)`. -/
theorem trace_pow_prime_pow_modEq (A : Matrix V V ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (A ^ p ^ (k + 1)).trace ≡ (A ^ p ^ k).trace [ZMOD (p ^ (k + 1) : ℕ)] := by
  have h := gauss_congruence A (p ^ (k + 1))
  rw [Nat.divisors_prime_pow hp, sum_map, sum_range_succ', sum_range_succ'] at h
  have hzero : ∑ i ∈ range k,
      μ (p ^ (i + 1 + 1)) * (A ^ (p ^ (k + 1) / p ^ (i + 1 + 1))).trace = 0 :=
    sum_eq_zero fun i _ ↦ by rw [moebius_apply_prime_pow hp (by omega)]; simp
  have hdiv : p ^ (k + 1) / p = p ^ k := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  simp only [Function.Embedding.coeFn_mk, hzero, zero_add, pow_one, pow_zero, Nat.div_one, hdiv,
    moebius_apply_prime hp, moebius_apply_one, neg_one_mul, one_mul] at h
  refine (Int.modEq_iff_dvd.2 ?_).symm
  rwa [neg_add_eq_sub] at h

/-- The Gauss congruence for the powers of an integer `a`: the sum over the divisors `d` of `n` of
`μ d * a ^ (n / d)` is divisible by `n`. For a prime `n` this is Fermat's little theorem. -/
theorem gauss_congruence_pow (a : ℤ) (n : ℕ) :
    (n : ℤ) ∣ ∑ d ∈ n.divisors, μ d * a ^ (n / d) := by
  simpa [Matrix.diagonal_pow, Matrix.trace_diagonal] using
    gauss_congruence (Matrix.diagonal fun _ : Unit ↦ a) n

end Congruence

end PrimitiveWords
