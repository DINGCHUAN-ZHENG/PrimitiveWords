/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import PrimitiveWords.Counting

/-!
# Primitive words over a finite alphabet

Let `α` be an alphabet with `k` letters and `n ≠ 0`.

* `card_pow_eq_sum_ncard_isPrimitive`: `k ^ n` is the sum over the divisors `d` of `n` of the
  numbers of primitive words of length `d`.
* `ncard_isPrimitive_eq_sum_moebius_card_pow`: the number of primitive words of length `n` is
  `∑ d ∣ n, μ d * k ^ (n / d)`.
* `ncard_isPrimitive_eq_mul_ncard_isAperiodic`: this number is `n` times the number of aperiodic
  necklaces of length `n`.
* `mul_ncard_cycle_eq_sum_totient_mul_card_pow`: `n` times the number of all necklaces of length
  `n` is `∑ d ∣ n, φ d * k ^ (n / d)`.
* `exists_isPrimitive_length_eq`: if `α` has two letters, there is a primitive word of length `n`.
-/

@[expose] public section

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

namespace PrimitiveWords

variable (α : Type*)

/-- If the alphabet has at least two letters, every length `n ≠ 0` occurs for primitive words. -/
theorem exists_isPrimitive_length_eq [Nontrivial α] {n : ℕ} (hn : n ≠ 0) :
    ∃ w : List α, w.length = n ∧ IsPrimitive w := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact ⟨List.replicate (n - 1) a ++ [b], by simp; omega, isPrimitive_replicate_append hab _⟩

variable [Fintype α]

/-- There are `k ^ n` words of length `n` over an alphabet with `k` letters. -/
theorem ncard_length_eq (n : ℕ) : {w : List α | w.length = n}.ncard = Fintype.card α ^ n := by
  rw [← card_vector n, ← Nat.card_eq_fintype_card]
  rfl

/-- Over an alphabet with `k` letters, `k ^ n` is the sum over the divisors `d` of `n ≠ 0` of the
numbers of primitive words of length `d`. -/
theorem card_pow_eq_sum_ncard_isPrimitive {n : ℕ} (hn : n ≠ 0) :
    Fintype.card α ^ n = ∑ d ∈ n.divisors, {w : List α | w.length = d ∧ IsPrimitive w}.ncard := by
  simpa [ncard_length_eq] using
    ncard_eq_sum_ncard_isPrimitive (α := α) (S := fun _ ↦ True) (by simp) hn

/-- Over an alphabet with `k` letters, the number of primitive words of length `n ≠ 0` is the sum
over the divisors `d` of `n` of `μ d * k ^ (n / d)`. -/
theorem ncard_isPrimitive_eq_sum_moebius_card_pow {n : ℕ} (hn : n ≠ 0) :
    ({w : List α | w.length = n ∧ IsPrimitive w}.ncard : ℤ) =
      ∑ d ∈ n.divisors, μ d * (Fintype.card α : ℤ) ^ (n / d) := by
  simpa [ncard_length_eq] using
    ncard_isPrimitive_eq_sum_moebius (α := α) (S := fun _ ↦ True) (by simp) hn

/-- The number of primitive words of length `n` is `n` times the number of aperiodic necklaces of
length `n`. -/
theorem ncard_isPrimitive_eq_mul_ncard_isAperiodic (n : ℕ) :
    {w : List α | w.length = n ∧ IsPrimitive w}.ncard =
      n * {c : Cycle α | c.length = n ∧ IsAperiodic c}.ncard := by
  simpa using ncard_isPrimitive_eq_mul (α := α) (fun _ ↦ True) n

/-- The number of primitive words of length `n` is divisible by `n`. -/
theorem dvd_ncard_isPrimitive (n : ℕ) :
    n ∣ {w : List α | w.length = n ∧ IsPrimitive w}.ncard :=
  ⟨_, ncard_isPrimitive_eq_mul_ncard_isAperiodic α n⟩

/-- The number of aperiodic necklaces of length `n` over an alphabet with `k` letters, as a
quotient: `(∑ d ∣ n, μ d * k ^ (n / d)) / n`. -/
theorem ncard_isAperiodic_eq_div {n : ℕ} (hn : n ≠ 0) :
    ({c : Cycle α | c.length = n ∧ IsAperiodic c}.ncard : ℤ) =
      (∑ d ∈ n.divisors, μ d * (Fintype.card α : ℤ) ^ (n / d)) / n := by
  rw [← ncard_isPrimitive_eq_sum_moebius_card_pow α hn,
    ncard_isPrimitive_eq_mul_ncard_isAperiodic, Nat.cast_mul,
    Int.mul_ediv_cancel_left _ (by exact_mod_cast hn)]

/-- Over an alphabet with `k` letters, `n` times the number of all necklaces of length `n ≠ 0` is
the sum over the divisors `d` of `n` of `φ d * k ^ (n / d)`. -/
theorem mul_ncard_cycle_eq_sum_totient_mul_card_pow {n : ℕ} (hn : n ≠ 0) :
    n * {c : Cycle α | c.length = n}.ncard =
      ∑ d ∈ n.divisors, d.totient * Fintype.card α ^ (n / d) := by
  simpa [ncard_length_eq] using
    mul_ncard_cycle_eq_sum_totient (α := α) (S := fun _ ↦ True) (by simp) hn

end PrimitiveWords
