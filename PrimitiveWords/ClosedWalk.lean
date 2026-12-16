/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import PrimitiveWords.Counting

/-!
# Closed walks and traces

A finite directed multigraph is given by two maps `src tgt : E → V` from its edges to its vertices.
Loops and parallel edges are allowed. A closed walk is a word `w = e₁ e₂ ⋯ eₙ` in the edges such
that each edge ends where the next one starts, and `eₙ` ends where `e₁` starts. In Mathlib's terms,
`Cycle.Chain (fun e f ↦ tgt e = src f) w`. At positive length the word has a first edge.
Forgetting which edge is the first means passing to its necklace. The empty word satisfies the
chain condition vacuously.

* `ncard_chain_eq_trace`: for a relation `r` on a finite type, the number of words `a₁ ⋯ aₙ` of
  positive length with `r a₁ a₂, …, r aₙ₋₁ aₙ, r aₙ a₁` is the trace of the `n`-th power of
  the 0-1 matrix of `r`.
* `ncard_isClosedWalk_eq_trace`: the number of closed walks of length `n ≠ 0` in a multigraph is
  the trace of the `n`-th power of its adjacency matrix.
* `isClosedWalk_power_iff`: a nontrivial power of a word is a closed walk if and only if the word
  is.
* `adjacency_edgeSet`: every square matrix over `ℕ` is the adjacency matrix of a multigraph.
-/

@[expose] public section

open Finset

namespace PrimitiveWords

variable {α : Type*}

/-! ### Cyclic chains for a relation -/

/-- A nontrivial power of a word is a cyclic chain if and only if the word is. -/
theorem chain_power_iff (r : α → α → Prop) (v : List α) {k : ℕ} (hk : k ≠ 0) :
    Cycle.Chain r (power v k : List α) ↔ Cycle.Chain r (v : Cycle α) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rcases v with _ | ⟨a, l⟩
  · simp
  have key (m : ℕ) : List.IsChain r (power (a :: l) (m + 1) ++ [a]) ↔
      List.IsChain r (a :: l ++ [a]) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h₁ : power (a :: l) (m + 2) ++ [a] =
          (a :: l) ++ a :: (l ++ power (a :: l) m ++ [a]) := by
        simp [power_succ]
      have h₂ : power (a :: l) (m + 1) ++ [a] = a :: (l ++ power (a :: l) m ++ [a]) := by
        simp [power_succ]
      rw [h₁, List.isChain_split, ← h₂, ih, and_self]
  have h := key k
  rw [power_succ] at h ⊢
  simpa using h

/-- The cyclic chain condition in terms of indices: for every `i` the letter number `i` is related
to the letter number `i + 1`, where `i + 1` is taken modulo the length. -/
theorem chain_iff_getElem (r : α → α → Prop) {w : List α} :
    Cycle.Chain r (w : Cycle α) ↔ ∀ (i : ℕ) (hi : i < w.length),
      r w[i] (w[(i + 1) % w.length]'(Nat.mod_lt _ (by omega))) := by
  rcases w with _ | ⟨a, l⟩
  · simp
  rw [Cycle.chain_coe_cons, ← List.cons_append, List.isChain_iff_getElem]
  have hlen : (a :: l ++ [a]).length = (a :: l).length + 1 := by simp
  have hnext (i : ℕ) (hi : i < (a :: l).length) : (a :: l ++ [a])[i + 1]'(by omega) =
      (a :: l)[(i + 1) % (a :: l).length]'(Nat.mod_lt _ (by omega)) := by
    rcases Nat.lt_or_ge (i + 1) (a :: l).length with h | h
    · simp only [Nat.mod_eq_of_lt h]
      exact List.getElem_append_left h
    · obtain h : i + 1 = (a :: l).length := by omega
      simp only [h, Nat.mod_self]
      simp
  constructor
  · intro h i hi
    rw [← hnext i hi, ← List.getElem_append_left (bs := [a])]
    exact h i (by omega)
  · intro h i hi
    rw [hnext i (by omega), List.getElem_append_left (by omega)]
    exact h i (by omega)

/-- The 0-1 matrix of a relation. -/
def relMatrix (r : α → α → Prop) [DecidableRel r] : Matrix α α ℕ :=
  Matrix.of fun a b ↦ if r a b then 1 else 0

/-- The entries of the 0-1 matrix of a relation. -/
@[simp]
theorem relMatrix_apply (r : α → α → Prop) [DecidableRel r] (a b : α) :
    relMatrix r a b = if r a b then 1 else 0 := rfl

/-- The words `a₁ ⋯ aₙ` with `r i a₁, r a₁ a₂, …, r aₙ₋₁ aₙ` and `aₙ = j` (and `i = j` if `n = 0`).
-/
abbrev ChainFromTo (r : α → α → Prop) (n : ℕ) (i j : α) : Type _ :=
  {l : List α // l.length = n ∧ List.IsChain r (i :: l) ∧ l.getLastD i = j}

/-- A chain with `n + 1` steps consists of a first step and a chain with `n` steps. -/
def chainFromToSuccEquiv (r : α → α → Prop) (n : ℕ) (i j : α) :
    ChainFromTo r (n + 1) i j ≃ Σ k : {k // r i k}, ChainFromTo r n k j where
  toFun
    | ⟨[], h⟩ => absurd h.1 (by simp)
    | ⟨k :: l, h⟩ => ⟨⟨k, (List.isChain_cons_cons.1 h.2.1).1⟩,
        ⟨l, by simpa using h.1, (List.isChain_cons_cons.1 h.2.1).2,
          List.getLastD_cons.symm.trans h.2.2⟩⟩
  invFun x := ⟨x.1.1 :: x.2.1, by simpa using x.2.2.1,
    List.isChain_cons_cons.2 ⟨x.1.2, x.2.2.2.1⟩, List.getLastD_cons.trans x.2.2.2.2⟩
  left_inv
    | ⟨[], h⟩ => absurd h.1 (by simp)
    | ⟨k :: l, h⟩ => rfl
  right_inv _ := rfl

/-- There are finitely many chains with `n` steps over a finite type. -/
instance finite_chainFromTo [Finite α] (r : α → α → Prop) (n : ℕ) (i j : α) :
    Finite (ChainFromTo r n i j) :=
  (finite_setOf_length_eq_and n _).to_subtype

variable [Fintype α] [DecidableEq α]

/-- The entry of the `n`-th power of the matrix of `r` in row `i` and column `j` is the number of
chains with `n` steps from `i` to `j`. -/
theorem relMatrix_pow_apply (r : α → α → Prop) [DecidableRel r] (n : ℕ) (i j : α) :
    (relMatrix r ^ n) i j = Nat.card (ChainFromTo r n i j) := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · have : Unique (ChainFromTo r 0 i j) :=
        { default := ⟨[], rfl, by simp, h⟩
          uniq := fun l ↦ Subtype.ext (List.length_eq_zero_iff.1 l.2.1) }
      exact Nat.card_unique.symm
    · have : IsEmpty (ChainFromTo r 0 i j) := ⟨fun l ↦ h (by
        have hl := List.length_eq_zero_iff.1 l.2.1
        simpa [hl] using l.2.2.2)⟩
      exact Nat.card_of_isEmpty.symm
  | succ n ih =>
    rw [Nat.card_congr (chainFromToSuccEquiv r n i j), Nat.card_sigma, pow_succ', Matrix.mul_apply,
      ← sum_subtype (univ.filter (r i)) (by simp) fun k ↦ Nat.card (ChainFromTo r n k j),
      sum_filter]
    exact sum_congr rfl fun k _ ↦ by rw [relMatrix_apply, ih, ite_mul, one_mul, zero_mul]

/-- For a relation `r` on a finite type, the number of words `a₁ ⋯ aₙ` of length `n ≠ 0` with
`r a₁ a₂, …, r aₙ₋₁ aₙ, r aₙ a₁` is the trace of the `n`-th power of the 0-1 matrix of `r`. -/
theorem ncard_chain_eq_trace (r : α → α → Prop) [DecidableRel r] {n : ℕ} (hn : n ≠ 0) :
    {w : List α | w.length = n ∧ Cycle.Chain r (w : Cycle α)}.ncard = (relMatrix r ^ n).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, relMatrix_pow_apply]
  rw [← Nat.card_sigma]
  have hlast (l : List α) (i : α) (hl : l.length = n) :
      ∃ hne : l ≠ [], l.getLastD i = l.getLast hne := by
    have hne : l ≠ [] := List.length_pos_iff.1 (by omega)
    refine ⟨hne, ?_⟩
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne, Option.getD_some]
  let f : (Σ i, ChainFromTo r n i i) → {w : List α | w.length = n ∧ Cycle.Chain r (w : Cycle α)} :=
    fun x ↦ ⟨x.2.1, x.2.2.1, by
      obtain ⟨hne, hi⟩ := hlast x.2.1 x.1 x.2.2.1
      rw [Cycle.chain_ne_nil r hne, ← hi, x.2.2.2.2]
      exact x.2.2.2.1⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · rintro ⟨i, l, hl, hc, hi⟩ ⟨j, m, hm, hd, hj⟩ h
    obtain rfl : l = m := congrArg Subtype.val h
    obtain ⟨hne, hl'⟩ := hlast l i hl
    obtain ⟨_, hm'⟩ := hlast l j hl
    obtain rfl : i = j := by rw [← hi, hl', ← hm', hj]
    rfl
  · rintro ⟨l, hl, hc⟩
    obtain ⟨hne, h⟩ := hlast l (l.getLast (List.length_pos_iff.1 (by omega))) hl
    exact ⟨⟨l.getLast hne, l, hl, (Cycle.chain_ne_nil r hne).1 hc, h⟩, rfl⟩

/-! ### Closed walks in a directed multigraph -/

variable {V E : Type*} (src tgt : E → V)

omit [Fintype α] [DecidableEq α]

/-- A word in the edges of a directed multigraph is a closed walk if each edge ends at the start of
the next one, and the last edge ends at the start of the first one. -/
def IsClosedWalk (w : List E) : Prop := Cycle.Chain (fun e f ↦ tgt e = src f) (w : Cycle E)

/-- The closed walk condition in terms of indices: for every `i` the edge number `i` ends at the
start of the edge number `i + 1`, taken modulo the length. -/
theorem isClosedWalk_iff_getElem {w : List E} :
    IsClosedWalk src tgt w ↔ ∀ (i : ℕ) (hi : i < w.length),
      tgt w[i] = src (w[(i + 1) % w.length]'(Nat.mod_lt _ (by omega))) :=
  chain_iff_getElem _

/-- A nontrivial power of a word is a closed walk if and only if the word is. -/
theorem isClosedWalk_power_iff (w : List E) {k : ℕ} (hk : k ≠ 0) :
    IsClosedWalk src tgt (power w k) ↔ IsClosedWalk src tgt w :=
  chain_power_iff _ w hk

/-- The adjacency matrix of a directed multigraph: the entry in row `u` and column `v` is the
number of edges from `u` to `v`, with `Set.ncard` returning zero for an infinite set of edges. -/
noncomputable def adjacency : Matrix V V ℕ :=
  Matrix.of fun u v ↦ {e | src e = u ∧ tgt e = v}.ncard

/-- The entries of the adjacency matrix. -/
@[simp]
theorem adjacency_apply (u v : V) : adjacency src tgt u v = {e | src e = u ∧ tgt e = v}.ncard := rfl

/-- The number of closed walks of length `n ≠ 0` in a finite directed multigraph is the trace of the
`n`-th power of its adjacency matrix. -/
theorem ncard_isClosedWalk_eq_trace [Finite E] [Fintype V] [DecidableEq V] {n : ℕ} (hn : n ≠ 0) :
    {w : List E | w.length = n ∧ IsClosedWalk src tgt w}.ncard = (adjacency src tgt ^ n).trace := by
  classical
  have := Fintype.ofFinite E
  let T : Matrix E V ℕ := Matrix.of fun e v ↦ if tgt e = v then 1 else 0
  let S : Matrix V E ℕ := Matrix.of fun v e ↦ if src e = v then 1 else 0
  have hTS : relMatrix (fun e f ↦ tgt e = src f) = T * S := by
    ext e f
    simp [T, S, Matrix.mul_apply, eq_comm]
  have hST : adjacency src tgt = S * T := by
    ext u v
    simp [T, S, Matrix.mul_apply, Set.ncard_eq_toFinset_card', ← ite_and, Finset.sum_boole,
      and_comm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hpow (m : ℕ) : (T * S) ^ (m + 1) = T * ((S * T) ^ m * S) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', ih, pow_succ']; simp only [Matrix.mul_assoc]
  refine (ncard_chain_eq_trace _ hn).trans ?_
  rw [hTS, hST, Nat.succ_eq_add_one, hpow, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ]

/-- Every square matrix `A` over `ℕ` is the adjacency matrix of a multigraph, the one with `A u v`
edges from `u` to `v`. -/
theorem adjacency_edgeSet (A : Matrix V V ℕ) :
    adjacency (E := Σ p : V × V, Fin (A p.1 p.2)) (fun e ↦ e.1.1) (fun e ↦ e.1.2) = A := by
  ext u v
  have h : {e : Σ p : V × V, Fin (A p.1 p.2) | e.1.1 = u ∧ e.1.2 = v} =
      Set.range fun i : Fin (A u v) ↦ ⟨(u, v), i⟩ := by
    ext ⟨⟨a, b⟩, i⟩
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨j, hj⟩
      have := congrArg Sigma.fst hj
      exact ⟨congrArg Prod.fst this.symm, congrArg Prod.snd this.symm⟩
  have hinj : Function.Injective fun i : Fin (A u v) ↦
      (⟨(u, v), i⟩ : Σ p : V × V, Fin (A p.1 p.2)) :=
    fun i j hij ↦ eq_of_heq (Sigma.mk.inj hij).2
  rw [adjacency_apply, h, ← Set.image_univ]
  refine (Set.ncard_image_of_injective _ hinj).trans ?_
  rw [Set.ncard_univ, Nat.card_fin]

end PrimitiveWords
