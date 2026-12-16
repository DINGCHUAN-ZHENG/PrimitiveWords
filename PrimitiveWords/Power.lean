/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.List.Rotate

/-!
# Powers of words

A word over the alphabet `α` is a list `w : List α`. The power `power v k` is the concatenation of
`k` copies of `v`. It is the power in the free monoid on `α` (`toList_pow`).

Main results:

* `rotate_power`: rotating a power rotates its base.
* `append_comm_iff`: two words commute if and only if they are powers of a common word
  (the theorem of Lyndon and Schützenberger).
-/

@[expose] public section

namespace PrimitiveWords

variable {α β : Type*}

/-- The word `v ++ v ++ ⋯ ++ v` with `k` factors. -/
def power (v : List α) (k : ℕ) : List α := (List.replicate k v).flatten

/-- The zeroth power of a word is the empty word. -/
@[simp]
theorem power_zero (v : List α) : power v 0 = [] := by
  simp [power]

/-- The first power of a word is the word itself. -/
@[simp]
theorem power_one (v : List α) : power v 1 = v := by
  simp [power]

/-- All powers of the empty word are empty. -/
@[simp]
theorem nil_power (k : ℕ) : power ([] : List α) k = [] := by
  simp [power]

/-- A power begins with a copy of its base. -/
theorem power_succ (v : List α) (k : ℕ) : power v (k + 1) = v ++ power v k := by
  simp [power, List.replicate_succ]

/-- Exponents add under concatenation. -/
theorem power_add (v : List α) (j k : ℕ) : power v (j + k) = power v j ++ power v k := by
  rw [power, List.replicate_add, List.flatten_append, power, power]

/-- A power ends with a copy of its base. -/
theorem power_succ' (v : List α) (k : ℕ) : power v (k + 1) = power v k ++ v := by
  rw [power_add, power_one]

/-- Exponents multiply under iterated powers. -/
theorem power_mul (v : List α) (j k : ℕ) : power v (j * k) = power (power v j) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, power_add, ih, power_succ']

/-- The length of the `k`-th power is `k` times the length of the base. -/
@[simp]
theorem length_power (v : List α) (k : ℕ) : (power v k).length = k * v.length := by
  simp [power]

/-- A power is empty exactly when its base is empty or its exponent is zero. -/
@[simp]
theorem power_eq_nil_iff {v : List α} {k : ℕ} : power v k = [] ↔ k = 0 ∨ v = [] := by
  rw [← List.length_eq_zero_iff, length_power, Nat.mul_eq_zero, List.length_eq_zero_iff]

/-- `power` is the power operation of the free monoid. -/
theorem toList_pow (v : FreeMonoid α) (k : ℕ) :
    FreeMonoid.toList (v ^ k) = power (FreeMonoid.toList v) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', FreeMonoid.toList_mul, ih, power_succ]

/-- The power of a one-letter word is a constant word. -/
theorem singleton_power (a : α) (k : ℕ) : power [a] k = List.replicate k a := by
  simp [power]

/-- Reversal commutes with powers. -/
theorem reverse_power (v : List α) (k : ℕ) : (power v k).reverse = power v.reverse k := by
  induction k with
  | zero => simp
  | succ k ih => rw [power_succ, List.reverse_append, ih, power_succ']

/-- Letter-to-letter maps commute with powers. -/
theorem map_power (f : α → β) (v : List α) (k : ℕ) :
    (power v k).map f = power (v.map f) k := by
  simp [power, List.map_flatten]

/-- A word is determined by its `k`-th power, for `k ≠ 0`. -/
theorem power_left_injective {k : ℕ} (hk : k ≠ 0) :
    Function.Injective fun v : List α ↦ power v k := by
  intro v w h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hlen : v.length = w.length := by
    have := congrArg List.length h
    simp only [length_power] at this
    exact Nat.eq_of_mul_eq_mul_left j.succ_pos this
  simp only [Nat.succ_eq_add_one, power_succ] at h
  exact (List.append_inj h hlen).1

/-- Moving the factor `x` through a power of `x ++ y` turns it into a power of `y ++ x`. -/
theorem power_append_append (x y : List α) (k : ℕ) :
    power (x ++ y) k ++ x = x ++ power (y ++ x) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [power_succ, power_succ, List.append_assoc, ih]; simp

/-- Rotating a power rotates its base. -/
theorem rotate_power (v : List α) (k t : ℕ) : (power v k).rotate t = power (v.rotate t) k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← List.rotate_rotate, ih, ← List.rotate_rotate]
    rcases k with _ | k
    · simp
    rcases v.rotate t with _ | ⟨a, u⟩
    · simp
    have h := power_append_append [a] u k
    rw [power_succ, power_succ]
    simpa using h

/-- If `x` and `y` commute and the length of `y` is `k` times the length of `x`, then `y` is the
`k`-th power of `x`. -/
theorem eq_power_of_append_comm {x y : List α} {k : ℕ} (h : x ++ y = y ++ x)
    (hlen : y.length = k * x.length) : y = power x k := by
  induction k generalizing y with
  | zero => simpa using hlen
  | succ k ih =>
    obtain ⟨z, rfl⟩ : x <+: y :=
      List.prefix_of_prefix_length_le (l₃ := x ++ y) (List.prefix_append x y)
        (h ▸ List.prefix_append y x) (by rw [hlen, Nat.succ_mul]; exact Nat.le_add_left _ _)
    rw [List.append_assoc, List.append_cancel_left_eq] at h
    rw [power_succ, ih h]
    rw [List.length_append, Nat.succ_mul] at hlen
    omega

/-- The theorem of Lyndon and Schützenberger: two words commute if and only if both are powers of
one word. -/
theorem append_comm_iff {x y : List α} :
    x ++ y = y ++ x ↔ ∃ (z : List α) (i j : ℕ), x = power z i ∧ y = power z j := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction hn : x.length + y.length using Nat.strong_induction_on generalizing x y with
    | _ n ih =>
      subst hn
      wlog hle : x.length ≤ y.length generalizing x y
      · obtain ⟨z, i, j, hy, hx⟩ :=
          this h.symm (fun m hm ↦ ih m (by omega)) (by omega)
        exact ⟨z, j, i, hx, hy⟩
      rcases eq_or_ne x [] with rfl | hx
      · exact ⟨y, 0, 1, by simp, by simp⟩
      obtain ⟨t, rfl⟩ : x <+: y :=
        List.prefix_of_prefix_length_le (l₃ := x ++ y) (List.prefix_append x y)
          (h ▸ List.prefix_append y x) hle
      rw [List.append_assoc, List.append_cancel_left_eq] at h
      have hpos := List.length_pos_iff.2 hx
      obtain ⟨z, i, j, hi, hj⟩ := ih (x.length + t.length) (by simp; omega) h rfl
      exact ⟨z, i, i + j, hi, by rw [power_add, ← hi, ← hj]⟩
  · rintro ⟨z, i, j, rfl, rfl⟩
    rw [← power_add, ← power_add, Nat.add_comm]

end PrimitiveWords
