/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Dynamics.PeriodicPts.Defs
public import PrimitiveWords.Power

/-!
# Primitive words and their rotations

A word is primitive if it is not a power `power v k` with `k ≥ 2`. The empty word is a power of
itself, so it is not primitive.

The rotation period `period w` is the least period of `w` under the map `l ↦ l.rotate 1`
(Mathlib's `Function.minimalPeriod`). It divides the length of `w`.

Main results, for a nonempty word `w`:

* `isPrimitive_iff_minimalPeriod`: `w` is primitive if and only if its period is its length.
* `isPrimitive_iff_injOn`, `isPrimitive_iff_nodup`: equivalently, the rotations of `w` are pairwise
  distinct.
* `existsUnique_power_eq`: `w` is a power of exactly one primitive word, with exactly one exponent.
* `append_comm_iff_root_eq`: two nonempty words commute if and only if they have the same root.
* `isPrimitive_iff_forall_append_comm`: `w` is primitive if and only if only its powers commute
  with it.
-/

@[expose] public section

open Function

namespace PrimitiveWords

variable {α β : Type*} {v w : List α}

/-- A word is primitive if it is not the `k`-th power of a word with `k ≥ 2`. -/
def IsPrimitive (w : List α) : Prop := ∀ (v : List α) (k : ℕ), 2 ≤ k → w ≠ power v k

/-- The empty word is not primitive. -/
theorem not_isPrimitive_nil : ¬ IsPrimitive ([] : List α) := fun h ↦ h [] 2 le_rfl (by simp)

/-- A primitive word is not empty. -/
theorem IsPrimitive.ne_nil (h : IsPrimitive w) : w ≠ [] := by
  rintro rfl
  exact not_isPrimitive_nil h

/-! ### The rotation period -/

/-- The least `t > 0` such that rotation by `t` letters fixes `w`. For the empty word it is `1`. -/
noncomputable def period (w : List α) : ℕ := minimalPeriod (fun l : List α ↦ l.rotate 1) w

/-- The `t`-th iterate of rotation by one letter is rotation by `t` letters. -/
theorem iterate_rotate_one (w : List α) (t : ℕ) :
    (fun l : List α ↦ l.rotate 1)^[t] w = w.rotate t := by
  induction t with
  | zero => simp
  | succ t ih => rw [iterate_succ_apply', ih, List.rotate_rotate]

/-- Rotation by `t` letters fixes `w` if and only if the period of `w` divides `t`. -/
theorem rotate_eq_self_iff {t : ℕ} : w.rotate t = w ↔ period w ∣ t := by
  rw [period, ← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, iterate_rotate_one]

/-- The period of a word divides its length. -/
theorem period_dvd_length (w : List α) : period w ∣ w.length :=
  rotate_eq_self_iff.1 w.rotate_length

/-- The period of a word is positive. -/
theorem period_pos (w : List α) : 0 < period w := by
  rcases eq_or_ne w [] with rfl | hw
  · exact Nat.pos_of_dvd_of_pos (rotate_eq_self_iff.1 (List.rotate_nil 1)) Nat.one_pos
  · exact Nat.pos_of_dvd_of_pos (period_dvd_length w) (List.length_pos_iff.2 hw)

/-- The period of a nonempty word is at most its length. -/
theorem period_le_length (hw : w ≠ []) : period w ≤ w.length :=
  Nat.le_of_dvd (List.length_pos_iff.2 hw) (period_dvd_length w)

/-- Rotations by `s` and by `t` letters agree if and only if `s` and `t` are congruent modulo the
period. -/
theorem rotate_eq_rotate_iff {s t : ℕ} : w.rotate s = w.rotate t ↔ s ≡ t [MOD period w] := by
  wlog h : s ≤ t generalizing s t
  · rw [eq_comm, this (Nat.le_of_not_le h), Nat.ModEq.comm]
  have hrot : w.rotate t = (w.rotate (t - s)).rotate s := by
    rw [List.rotate_rotate, Nat.sub_add_cancel h]
  rw [hrot, List.rotate_eq_rotate, eq_comm, rotate_eq_self_iff, Nat.modEq_iff_dvd' h]

/-- All rotations of a word have the same period. -/
@[simp]
theorem period_rotate (w : List α) (t : ℕ) : period (w.rotate t) = period w := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun s ↦ ?_
  simp only [IsPeriodicPt, IsFixedPt, iterate_rotate_one]
  rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate, List.rotate_eq_rotate]

/-- A word and its nontrivial powers have the same period. -/
theorem period_power (v : List α) {k : ℕ} (hk : k ≠ 0) : period (power v k) = period v := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun t ↦ ?_
  simp only [IsPeriodicPt, IsFixedPt, iterate_rotate_one, rotate_power]
  exact (power_left_injective hk).eq_iff

/-! ### The root of a word -/

/-- The root of a nonempty word is its prefix of length `period w`. The empty word has root `[]`. -/
noncomputable def root (w : List α) : List α := w.take (period w)

/-- The length of the root of a nonempty word is the period. -/
theorem length_root (hw : w ≠ []) : (root w).length = period w := by
  rw [root, List.length_take, min_eq_left (period_le_length hw)]

/-- Every word is a power of its root. -/
theorem power_root (w : List α) : power (root w) (w.length / period w) = w := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  obtain ⟨k, hk⟩ := period_dvd_length w
  have hle := period_le_length hw
  have hrot : w.drop (period w) ++ root w = w := by
    rw [root, ← List.rotate_eq_drop_append_take hle]
    exact rotate_eq_self_iff.2 dvd_rfl
  have hcomm : root w ++ w = w ++ root w := calc
    root w ++ w = root w ++ (w.drop (period w) ++ root w) := by rw [hrot]
    _ = w ++ root w := by rw [← List.append_assoc, root, List.take_append_drop]
  have := eq_power_of_append_comm (k := k) hcomm (by rw [length_root hw, hk, Nat.mul_comm])
  rw [hk, Nat.mul_div_cancel_left _ (period_pos w), ← this]

/-- The exponent of a nonempty word over its root is not zero. -/
theorem length_div_period_ne_zero (hw : w ≠ []) : w.length / period w ≠ 0 :=
  (Nat.div_pos (period_le_length hw) (period_pos w)).ne'

/-- The root of a nonempty word has the same period as the word. -/
theorem period_root (hw : w ≠ []) : period (root w) = period w := by
  conv_rhs => rw [← power_root w]
  exact (period_power _ (length_div_period_ne_zero hw)).symm

/-! ### Characterizations of primitive words -/

/-- A nonempty word is primitive if and only if its period equals its length. -/
theorem isPrimitive_iff_period (hw : w ≠ []) : IsPrimitive w ↔ period w = w.length := by
  constructor
  · intro h
    have hk : w.length / period w = 1 := by
      have h₁ := length_div_period_ne_zero hw
      have h₂ : ¬ 2 ≤ w.length / period w := fun h₂ ↦ h _ _ h₂ (power_root w).symm
      generalize w.length / period w = k at *
      omega
    rw [← Nat.mul_div_cancel' (period_dvd_length w), hk, Nat.mul_one]
  · rintro h v k hk rfl
    have hv : v ≠ [] := by rintro rfl; simp at hw
    have hle := period_le_length hv
    rw [← period_power v (by omega : k ≠ 0), h, length_power] at hle
    have := Nat.mul_le_mul_right v.length hk
    have := List.length_pos_iff.2 hv
    omega

/-- A nonempty word is primitive if and only if its length is its least period under rotation by
one letter. -/
theorem isPrimitive_iff_minimalPeriod (hw : w ≠ []) :
    IsPrimitive w ↔ minimalPeriod (fun l : List α ↦ l.rotate 1) w = w.length :=
  isPrimitive_iff_period hw

/-- A nonempty word is primitive if and only if no rotation by `t` letters, `0 < t < w.length`,
fixes it. -/
theorem isPrimitive_iff_rotate_ne (hw : w ≠ []) :
    IsPrimitive w ↔ ∀ t, 0 < t → t < w.length → w.rotate t ≠ w := by
  rw [isPrimitive_iff_period hw]
  constructor
  · intro h t ht htw he
    exact absurd (Nat.le_of_dvd ht (rotate_eq_self_iff.1 he)) (by omega)
  · intro h
    by_contra hne
    exact h _ (period_pos w) (lt_of_le_of_ne (period_le_length hw) hne)
      (rotate_eq_self_iff.2 dvd_rfl)

/-- A nonempty word is primitive if and only if its rotations by `0, 1, …, w.length - 1` letters are
pairwise distinct. -/
theorem isPrimitive_iff_injOn (hw : w ≠ []) :
    IsPrimitive w ↔ Set.InjOn (fun t ↦ w.rotate t) (Set.Iio w.length) := by
  constructor
  · intro h s hs t ht hst
    have hmod := rotate_eq_rotate_iff.1 hst
    rw [(isPrimitive_iff_period hw).1 h] at hmod
    exact hmod.eq_of_lt_of_lt hs ht
  · refine fun h ↦ (isPrimitive_iff_rotate_ne hw).2 fun t ht htw he ↦ ht.ne' ?_
    exact h htw (List.length_pos_iff.2 hw) (by simpa using he)

/-- A nonempty word is primitive if and only if Mathlib's list of its cyclic permutations has no
repetition. -/
theorem isPrimitive_iff_nodup (hw : w ≠ []) : IsPrimitive w ↔ w.cyclicPermutations.Nodup := by
  rw [isPrimitive_iff_injOn hw, List.nodup_iff_injective_getElem]
  constructor
  · intro h i j hij
    simp only [List.getElem_cyclicPermutations] at hij
    have hlen := List.length_cyclicPermutations_of_ne_nil w hw
    exact Fin.ext (h (hlen ▸ i.2 : i.1 < w.length) (hlen ▸ j.2 : j.1 < w.length) hij)
  · intro h s hs t ht hst
    have hlen := List.length_cyclicPermutations_of_ne_nil w hw
    have := @h ⟨s, hlen.symm ▸ hs⟩ ⟨t, hlen.symm ▸ ht⟩ (by simpa using hst)
    exact congrArg Fin.val this

/-- The root of a nonempty word is primitive. -/
theorem isPrimitive_root (hw : w ≠ []) : IsPrimitive (root w) := by
  have h : root w ≠ [] := by
    rw [← List.length_pos_iff, length_root hw]
    exact period_pos w
  rw [isPrimitive_iff_period h, period_root hw, length_root hw]

/-- Whether a word is primitive can be decided by comparing its cyclic permutations. -/
instance [DecidableEq α] : DecidablePred (IsPrimitive (α := α)) := fun w ↦
  decidable_of_iff (w ≠ [] ∧ w.cyclicPermutations.Nodup)
    ⟨fun h ↦ (isPrimitive_iff_nodup h.1).2 h.2,
      fun h ↦ ⟨h.ne_nil, (isPrimitive_iff_nodup h.ne_nil).1 h⟩⟩

/-- A word and its nontrivial powers have the same root. -/
theorem root_power (v : List α) {k : ℕ} (hk : k ≠ 0) : root (power v k) = root v := by
  rcases eq_or_ne v [] with rfl | hv
  · simp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [root, period_power v hk, Nat.succ_eq_add_one, power_succ,
    List.take_append_of_le_length (period_le_length hv), root]

/-- The root of a primitive word is the word itself. -/
theorem IsPrimitive.root_eq (hv : IsPrimitive v) : root v = v := by
  rw [root, (isPrimitive_iff_period hv.ne_nil).1 hv, List.take_length]

/-- Two nontrivial powers of primitive words agree only if bases and exponents agree. -/
theorem power_inj {j k : ℕ} (hv : IsPrimitive v) (hw : IsPrimitive w) (hj : j ≠ 0)
    (h : power v j = power w k) : v = w ∧ j = k := by
  have hk : k ≠ 0 := by
    rintro rfl
    rw [power_zero, power_eq_nil_iff] at h
    exact h.elim hj hv.ne_nil
  have hvw : v = w := by
    rw [← hv.root_eq, ← root_power v hj, h, root_power w hk, hw.root_eq]
  subst hvw
  refine ⟨rfl, Nat.eq_of_mul_eq_mul_right (List.length_pos_iff.2 hv.ne_nil) ?_⟩
  simpa only [length_power] using congrArg List.length h

/-- Every nonempty word is a power of exactly one primitive word, with exactly one exponent. -/
theorem existsUnique_power_eq (hw : w ≠ []) :
    ∃! p : List α × ℕ, IsPrimitive p.1 ∧ power p.1 p.2 = w := by
  refine ⟨(root w, w.length / period w), ⟨isPrimitive_root hw, power_root w⟩, ?_⟩
  rintro ⟨v, k⟩ ⟨hv, hk⟩
  have h := power_inj (isPrimitive_root hw) hv (length_div_period_ne_zero hw)
    ((power_root w).trans hk.symm)
  exact Prod.ext h.1.symm h.2.symm

/-- Two nonempty words commute if and only if they have the same root. -/
theorem append_comm_iff_root_eq (hv : v ≠ []) (hw : w ≠ []) :
    v ++ w = w ++ v ↔ root v = root w := by
  constructor
  · intro h
    obtain ⟨z, i, j, hi, hj⟩ := append_comm_iff.1 h
    have hi₀ : i ≠ 0 := by rintro rfl; exact hv (by simpa using hi)
    have hj₀ : j ≠ 0 := by rintro rfl; exact hw (by simpa using hj)
    rw [hi, hj, root_power z hi₀, root_power z hj₀]
  · exact fun h ↦ append_comm_iff.2 ⟨root v, _, _, (power_root v).symm, h ▸ (power_root w).symm⟩

/-- Two words with a common nontrivial power commute, and hence are powers of one word. -/
theorem append_comm_of_power_eq_power {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : power v j = power w k) : v ++ w = w ++ v := by
  rcases eq_or_ne v [] with rfl | hv
  · simp
  rcases eq_or_ne w [] with rfl | hw
  · simp
  rw [append_comm_iff_root_eq hv hw, ← root_power v hj, h, root_power w hk]

/-! ### Operations which preserve primitivity -/

/-- A word is primitive if and only if its rotations are. -/
@[simp]
theorem isPrimitive_rotate_iff {t : ℕ} : IsPrimitive (w.rotate t) ↔ IsPrimitive w := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  rw [isPrimitive_iff_period hw, isPrimitive_iff_period (by simpa using hw), period_rotate,
    List.length_rotate]

/-- A word is primitive if and only if its reversal is. -/
@[simp]
theorem isPrimitive_reverse_iff : IsPrimitive w.reverse ↔ IsPrimitive w := by
  suffices H : ∀ w : List α, IsPrimitive w → IsPrimitive w.reverse from
    ⟨fun h ↦ by simpa using H _ h, H w⟩
  intro w h v k hk he
  exact h v.reverse k hk (by rw [← reverse_power, ← he, List.reverse_reverse])

/-- If the image of a word under a letter-to-letter map is primitive, then so is the word. -/
theorem IsPrimitive.of_map {f : α → β} (h : IsPrimitive (w.map f)) : IsPrimitive w :=
  fun v k hk he ↦ h (v.map f) k hk (by rw [he, map_power])

/-- An injective letter-to-letter map preserves primitivity. -/
theorem isPrimitive_map_iff {f : α → β} (hf : Injective f) :
    IsPrimitive (w.map f) ↔ IsPrimitive w := by
  refine ⟨IsPrimitive.of_map, fun h ↦ ?_⟩
  rw [isPrimitive_iff_rotate_ne (by simpa using h.ne_nil)]
  intro t ht htw he
  rw [← List.map_rotate] at he
  exact (isPrimitive_iff_rotate_ne h.ne_nil).1 h t ht (by simpa using htw)
    (List.map_injective_iff.2 hf he)

/-- A nonempty word is primitive if and only if the words commuting with it are exactly its
powers. -/
theorem isPrimitive_iff_forall_append_comm (hw : w ≠ []) :
    IsPrimitive w ↔ ∀ v : List α, v ++ w = w ++ v → ∃ k, v = power w k := by
  constructor
  · intro h v hv
    obtain ⟨z, i, j, hi, hj⟩ := append_comm_iff.1 hv
    have hj₀ : j ≠ 0 := by rintro rfl; exact hw (by simpa using hj)
    have hj₁ : ¬ 2 ≤ j := fun h₂ ↦ h z j h₂ hj
    obtain rfl : j = 1 := by omega
    exact ⟨i, by rw [hi, hj, power_one]⟩
  · rintro h v k hk rfl
    obtain ⟨j, hj⟩ := h v (by rw [← power_succ, ← power_succ'])
    have hv : 0 < v.length := List.length_pos_iff.2 (by rintro rfl; simp at hw)
    have hlen := congrArg List.length hj
    simp only [length_power] at hlen
    have hj₀ : j ≠ 0 := by rintro rfl; omega
    have h₁ : 1 * (2 * v.length) ≤ j * (k * v.length) :=
      Nat.mul_le_mul (Nat.one_le_iff_ne_zero.2 hj₀) (Nat.mul_le_mul_right _ hk)
    omega

/-! ### Examples -/

/-- One-letter words are primitive. -/
theorem isPrimitive_singleton (a : α) : IsPrimitive [a] :=
  (isPrimitive_iff_rotate_ne (by simp)).2 fun t ht htw ↦ by simp at htw; omega

/-- The word `a ⋯ a b` with `n` letters `a` and `a ≠ b` is primitive. -/
theorem isPrimitive_replicate_append {a b : α} (hab : a ≠ b) (n : ℕ) :
    IsPrimitive (List.replicate n a ++ [b]) := by
  classical
  intro v k hk he
  have h := congrArg (List.count b) he
  have hcount : List.count b (power v k) = k * List.count b v := by
    simp [power, List.count_flatten]
  rw [hcount, List.count_append, List.count_replicate] at h
  simp only [beq_iff_eq, hab, ite_false, List.count_singleton_self, Nat.zero_add] at h
  exact absurd (Nat.eq_one_of_mul_eq_one_right h.symm) (by omega)

end PrimitiveWords
