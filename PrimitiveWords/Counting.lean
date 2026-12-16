/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Data.List.Cycle
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Finite.List
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import PrimitiveWords.Primitive

/-!
# Counting words, primitive words and necklaces

A necklace is a word up to rotation, that is, an element of Mathlib's type `Cycle α`. This file
counts words of positive length `n` over a finite alphabet whose necklace has a given property
`S : Cycle α → Prop`. The divisor sums assume that for nonempty words the property is preserved
and reflected by every positive power.

* `ncard_eq_sum_ncard_isPrimitive`: the number of words of length `n` with property `S` is the sum
  over the divisors `d` of `n` of the numbers of primitive words of length `d` with property `S`.
* `ncard_isPrimitive_eq_sum_moebius`: the Möbius inversion of this formula.
* `ncard_isPrimitive_eq_mul`: the number of primitive words of length `n` with property `S` is `n`
  times the number of aperiodic necklaces of length `n` with property `S`.
* `ncard_cycle_eq_sum`, `mul_ncard_cycle_eq_sum_totient`: the number of all necklaces of length `n`
  with property `S`.

The case where `S` is true for all necklaces is treated in `PrimitiveWords.Alphabet`.
-/

@[expose] public section

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

namespace PrimitiveWords

variable {α : Type*}

/-! ### Necklaces -/

/-- The period of a necklace is the rotation period of any word representing it. -/
noncomputable def cyclePeriod (c : Cycle α) : ℕ :=
  Quotient.liftOn' c period fun v _ ⟨t, ht⟩ ↦ ht ▸ (period_rotate v t).symm

/-- The period of the necklace of a word is the period of the word. -/
@[simp]
theorem cyclePeriod_coe (w : List α) : cyclePeriod (w : Cycle α) = period w := rfl

/-- A necklace is aperiodic if it is not empty and the words obtained by reading it from its
different starting points are pairwise distinct. -/
def IsAperiodic (c : Cycle α) : Prop := c ≠ Cycle.nil ∧ c.lists.Nodup

/-- A word is primitive if and only if its necklace is aperiodic. -/
@[simp]
theorem isAperiodic_coe {w : List α} : IsAperiodic (w : Cycle α) ↔ IsPrimitive w := by
  rw [IsAperiodic, Cycle.lists_coe, Multiset.coe_nodup, ne_eq, Cycle.coe_eq_nil]
  exact ⟨fun h ↦ (isPrimitive_iff_nodup h.1).2 h.2,
    fun h ↦ ⟨h.ne_nil, (isPrimitive_iff_nodup h.ne_nil).1 h⟩⟩

/-- A nonempty necklace is aperiodic if and only if its period is its length. -/
theorem isAperiodic_iff_cyclePeriod {c : Cycle α} (hc : c ≠ Cycle.nil) :
    IsAperiodic c ↔ cyclePeriod c = c.length := by
  induction c using Quotient.inductionOn' with
  | _ w => exact isAperiodic_coe.trans (isPrimitive_iff_period fun h ↦ hc (by rw [h]; rfl))

/-- The number of words representing a necklace is the period of the necklace. -/
theorem ncard_coe_eq (c : Cycle α) : {w : List α | (w : Cycle α) = c}.ncard = cyclePeriod c := by
  induction c using Quotient.inductionOn' with
  | _ v =>
  have h : {w : List α | (w : Cycle α) = (v : Cycle α)} =
      (fun t ↦ v.rotate t) '' (range (period v) : Set ℕ) := by
    ext w
    simp only [Set.mem_ofPred_eq, Cycle.coe_eq_coe, Set.mem_image, coe_range, Set.mem_Iio]
    rw [List.isRotated_comm]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t % period v, Nat.mod_lt _ (period_pos v),
        rotate_eq_rotate_iff.2 (Nat.mod_modEq _ _)⟩
    · rintro ⟨t, -, rfl⟩
      exact ⟨t, rfl⟩
  change {w : List α | (w : Cycle α) = (v : Cycle α)}.ncard = period v
  rw [h, Set.InjOn.ncard_image, Set.ncard_coe_finset, card_range]
  intro s hs t ht hst
  simp only [coe_range, Set.mem_Iio] at hs ht
  exact (rotate_eq_rotate_iff.1 hst).eq_of_lt_of_lt hs ht

/-! ### Words whose necklace has a given property -/

variable [Finite α] (S : Cycle α → Prop)

/-- A set of words of length `n` is finite if the alphabet is finite. -/
theorem finite_setOf_length_eq_and (n : ℕ) (p : List α → Prop) :
    {w : List α | w.length = n ∧ p w}.Finite :=
  (List.finite_length_eq α n).subset fun _ h ↦ h.1

/-- The words of length `n` and period `d` are distributed evenly over their necklaces, with `d`
words in each necklace. -/
theorem ncard_period_eq_mul (n d : ℕ) :
    {w : List α | w.length = n ∧ period w = d ∧ S w}.ncard =
      d * {c : Cycle α | c.length = n ∧ cyclePeriod c = d ∧ S c}.ncard := by
  classical
  set A := {w : List α | w.length = n ∧ period w = d ∧ S w}
  have hA : A.Finite := finite_setOf_length_eq_and n _
  have himage : {c : Cycle α | c.length = n ∧ cyclePeriod c = d ∧ S c} =
      (fun w : List α ↦ (w : Cycle α)) '' A := by
    ext c
    constructor
    · induction c using Quotient.inductionOn' with
      | _ w => exact fun h ↦ ⟨w, h, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact hw
  obtain ⟨s, hs⟩ := hA.exists_finset_coe
  rw [himage, ← hs, ← coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset,
    card_eq_sum_card_image (fun w : List α ↦ (w : Cycle α)) s, mul_comm]
  refine sum_const_nat fun c hc ↦ ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hc
  have hv' : v ∈ A := hs ▸ mem_coe.2 hv
  rw [← hv'.2.1, ← cyclePeriod_coe, ← ncard_coe_eq, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro hw
  rw [← mem_coe, hs]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Cycle.length_coe, hw, Cycle.length_coe, hv'.1]
  · rw [← cyclePeriod_coe, hw, cyclePeriod_coe, hv'.2.1]
  · rw [hw]
    exact hv'.2.2

/-- The number of primitive words of length `n` with property `S` is `n` times the number of
aperiodic necklaces of length `n` with property `S`. -/
theorem ncard_isPrimitive_eq_mul (n : ℕ) :
    {w : List α | w.length = n ∧ IsPrimitive w ∧ S w}.ncard =
      n * {c : Cycle α | c.length = n ∧ IsAperiodic c ∧ S c}.ncard := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h : {w : List α | w.length = 0 ∧ IsPrimitive w ∧ S w} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, List.length_eq_zero_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, h, -⟩
      exact not_isPrimitive_nil h
    rw [h, Set.ncard_empty, Nat.zero_mul]
  convert ncard_period_eq_mul S n n using 3
  · ext w
    refine and_congr_right fun hw ↦ ?_
    rw [isPrimitive_iff_period (List.length_pos_iff.1 (by omega)), hw]
  · ext c
    refine and_congr_right fun hc ↦ ?_
    rw [isAperiodic_iff_cyclePeriod, hc]
    rintro rfl
    exact hn (by simpa using hc.symm)

variable {S}

omit [Finite α] in
/-- For a divisor `d` of `n`, the words of length `n` and period `d` with property `S` are the
powers of the primitive words of length `d` with property `S`. -/
theorem ncard_period_eq_ncard_isPrimitive
    (hS : ∀ (v : List α) (k : ℕ), v ≠ [] → k ≠ 0 → (S (power v k : List α) ↔ S v))
    {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    {w : List α | w.length = n ∧ period w = d ∧ S w}.ncard =
      {w : List α | w.length = d ∧ IsPrimitive w ∧ S w}.ncard := by
  obtain ⟨k, rfl⟩ := hd
  have hd : d ≠ 0 := left_ne_zero_of_mul hn
  have hk : k ≠ 0 := right_ne_zero_of_mul hn
  rw [← Set.ncard_image_of_injective {w : List α | w.length = d ∧ IsPrimitive w ∧ S w}
    (power_left_injective (α := α) hk)]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hlen, hper, hw⟩
    have hne : w ≠ [] := by rintro rfl; simp_all
    have hroot : power (root w) k = w := by
      conv_rhs => rw [← power_root w, hlen, hper, Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨root w, ⟨(length_root hne).trans hper, isPrimitive_root hne, ?_⟩, hroot⟩
    exact (hS _ k (isPrimitive_root hne).ne_nil hk).1 (hroot.symm ▸ hw)
  · rintro ⟨v, ⟨hlen, hv, hw⟩, rfl⟩
    refine ⟨by rw [length_power, hlen, mul_comm], ?_, (hS v k hv.ne_nil hk).2 hw⟩
    rw [period_power v hk, (isPrimitive_iff_period hv.ne_nil).1 hv, hlen]

/-- The number of words of length `n ≠ 0` with property `S` is the sum over the divisors `d` of `n`
of the numbers of primitive words of length `d` with property `S`. -/
theorem ncard_eq_sum_ncard_isPrimitive
    (hS : ∀ (v : List α) (k : ℕ), v ≠ [] → k ≠ 0 → (S (power v k : List α) ↔ S v))
    {n : ℕ} (hn : n ≠ 0) :
    {w : List α | w.length = n ∧ S w}.ncard =
      ∑ d ∈ n.divisors, {w : List α | w.length = d ∧ IsPrimitive w ∧ S w}.ncard := by
  classical
  obtain ⟨s, hs⟩ := (finite_setOf_length_eq_and n fun w : List α ↦ S w).exists_finset_coe
  have hmem (w : List α) : w ∈ s ↔ w.length = n ∧ S w := by rw [← mem_coe, hs]; rfl
  rw [← hs, Set.ncard_coe_finset, card_eq_sum_card_fiberwise (f := period) (t := n.divisors)]
  · refine sum_congr rfl fun d hd ↦ ?_
    rw [← ncard_period_eq_ncard_isPrimitive hS hn (Nat.dvd_of_mem_divisors hd),
      ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp only [coe_filter, hmem, Set.mem_ofPred_eq]
    tauto
  · intro w hw
    rw [mem_coe, hmem] at hw
    exact mem_coe.2 (Nat.mem_divisors.2 ⟨hw.1 ▸ period_dvd_length w, hn⟩)

/-- The number of primitive words of length `n ≠ 0` with property `S` by Möbius inversion. -/
theorem ncard_isPrimitive_eq_sum_moebius
    (hS : ∀ (v : List α) (k : ℕ), v ≠ [] → k ≠ 0 → (S (power v k : List α) ↔ S v))
    {n : ℕ} (hn : n ≠ 0) :
    ({w : List α | w.length = n ∧ IsPrimitive w ∧ S w}.ncard : ℤ) =
      ∑ d ∈ n.divisors, μ d * ({w : List α | w.length = n / d ∧ S w}.ncard : ℤ) := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun d ↦ ({w : List α | w.length = d ∧ IsPrimitive w ∧ S w}.ncard : ℤ))
    (g := fun m ↦ ({w : List α | w.length = m ∧ S w}.ncard : ℤ))).1
    (fun m hm ↦ by rw [ncard_eq_sum_ncard_isPrimitive hS hm.ne', Nat.cast_sum])
    n (Nat.pos_of_ne_zero hn)
  simp only [Int.cast_id] at h
  rw [← h, Nat.sum_divisorsAntidiagonal
    (f := fun d m ↦ μ d * ({w : List α | w.length = m ∧ S w}.ncard : ℤ))]

/-- The number of all necklaces of length `n ≠ 0` with property `S` is the sum over the divisors
`d` of `n` of the numbers of aperiodic necklaces of length `d` with property `S`. -/
theorem ncard_cycle_eq_sum
    (hS : ∀ (v : List α) (k : ℕ), v ≠ [] → k ≠ 0 → (S (power v k : List α) ↔ S v))
    {n : ℕ} (hn : n ≠ 0) :
    {c : Cycle α | c.length = n ∧ S c}.ncard =
      ∑ d ∈ n.divisors, {c : Cycle α | c.length = d ∧ IsAperiodic c ∧ S c}.ncard := by
  classical
  have hfin : {c : Cycle α | c.length = n ∧ S c}.Finite := by
    refine ((finite_setOf_length_eq_and n fun w : List α ↦ S w).image
      (fun w : List α ↦ (w : Cycle α))).subset fun c ↦ ?_
    induction c using Quotient.inductionOn' with
    | _ w => exact fun h ↦ ⟨w, h, rfl⟩
  obtain ⟨s, hs⟩ := hfin.exists_finset_coe
  have hmem (c : Cycle α) : c ∈ s ↔ c.length = n ∧ S c := by rw [← mem_coe, hs]; rfl
  rw [← hs, Set.ncard_coe_finset, card_eq_sum_card_fiberwise (f := cyclePeriod) (t := n.divisors)]
  · refine sum_congr rfl fun d hd ↦ ?_
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hd) ?_
    rw [← ncard_isPrimitive_eq_mul,
      ← ncard_period_eq_ncard_isPrimitive hS hn (Nat.dvd_of_mem_divisors hd),
      ncard_period_eq_mul, ← Set.ncard_coe_finset]
    congr 2
    ext c
    simp only [coe_filter, hmem, Set.mem_ofPred_eq]
    tauto
  · intro c hc
    rw [mem_coe, hmem] at hc
    refine mem_coe.2 (Nat.mem_divisors.2 ⟨hc.1 ▸ ?_, hn⟩)
    induction c using Quotient.inductionOn' with
    | _ w => exact period_dvd_length w

/-- Burnside's formula for the number of necklaces of length `n ≠ 0` with property `S`: multiplied
by `n` it is the sum of `φ d` times the number of words of length `n / d` with property `S`. -/
theorem mul_ncard_cycle_eq_sum_totient
    (hS : ∀ (v : List α) (k : ℕ), v ≠ [] → k ≠ 0 → (S (power v k : List α) ↔ S v))
    {n : ℕ} (hn : n ≠ 0) :
    n * {c : Cycle α | c.length = n ∧ S c}.ncard =
      ∑ d ∈ n.divisors, d.totient * {w : List α | w.length = n / d ∧ S w}.ncard := by
  set P : ℕ → ℕ := fun d ↦ {w : List α | w.length = d ∧ IsPrimitive w ∧ S w}.ncard with hP
  have hleft : n * {c : Cycle α | c.length = n ∧ S c}.ncard =
      ∑ d ∈ n.divisors, ∑ e ∈ (n / d).divisors, e.totient * P d := by
    rw [ncard_cycle_eq_sum hS hn, mul_sum]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [← sum_mul, Nat.sum_totient, hP]
    dsimp only
    rw [ncard_isPrimitive_eq_mul, ← mul_assoc, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  have hright : ∑ d ∈ n.divisors, d.totient * {w : List α | w.length = n / d ∧ S w}.ncard =
      ∑ e ∈ n.divisors, ∑ d ∈ (n / e).divisors, e.totient * P d := by
    refine sum_congr rfl fun e he ↦ ?_
    rw [ncard_eq_sum_ncard_isPrimitive hS, mul_sum]
    exact (Nat.div_pos (Nat.divisor_le he) (Nat.pos_of_mem_divisors he)).ne'
  rw [hleft, hright]
  refine sum_comm' fun d e ↦ ?_
  have key (a b : ℕ) : a ∈ n.divisors ∧ b ∈ (n / a).divisors ↔ a * b ∣ n := by
    constructor
    · rintro ⟨ha, hb⟩
      exact (Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors ha)).1 (Nat.dvd_of_mem_divisors hb)
    · intro h
      have ha : a ∣ n := dvd_of_mul_right_dvd h
      have ha₀ : 0 < a := Nat.pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero hn)
      refine ⟨Nat.mem_divisors.2 ⟨ha, hn⟩, Nat.mem_divisors.2
        ⟨(Nat.dvd_div_iff_mul_dvd ha).2 h, ?_⟩⟩
      exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ha) ha₀).ne'
  rw [key, and_comm, key, mul_comm]

end PrimitiveWords
