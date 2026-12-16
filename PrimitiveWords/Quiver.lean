/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Combinatorics.Quiver.Subquiver
public import PrimitiveWords.ClosedWalk

/-!
# Closed paths in a quiver

Mathlib's paths in a quiver `V` are the dependent type `Quiver.Path u v`. This file compares them
with the words of edges used in `PrimitiveWords.ClosedWalk`. The path counts below assume finitely
many vertices and finitely many arrows between any two vertices.

* `card_path_length_eq`: the number of paths of length `n` from `u` to `v` is the entry of the
  `n`-th power of the matrix of numbers of arrows.
* `card_closedPath_eq_trace`: the number of closed paths of length `n` is the trace of this power.
* `adjacency_total`: this matrix is the adjacency matrix of the multigraph of all arrows.
* `edgeWord_bijOn`: for `n ≠ 0`, reading off the arrows of a path is a bijection from the closed
  paths of length `n` with arbitrary base vertex to the closed walks of length `n` in the sense of
  `IsClosedWalk`.
-/

@[expose] public section

open Finset Quiver

namespace PrimitiveWords

variable {V : Type*} [Quiver V]

/-- A path of length `n + 1` is a path of length `n` followed by an arrow. -/
noncomputable def pathSuccEquiv (n : ℕ) (u v : V) :
    (Σ b, {p : Path u b // p.length = n} × (b ⟶ v)) ≃ {p : Path u v // p.length = n + 1} :=
  Equiv.ofBijective (fun x ↦ ⟨x.2.1.1.cons x.2.2, congrArg (· + 1) x.2.1.2⟩) <| by
    constructor
    · rintro ⟨b, ⟨p, hp⟩, e⟩ ⟨c, ⟨q, hq⟩, f⟩ h
      cases congrArg Subtype.val h
      rfl
    · rintro ⟨_ | ⟨p, e⟩, hp⟩
      · exact absurd hp (Nat.succ_ne_zero n).symm
      · exact ⟨⟨_, ⟨p, Nat.succ.inj hp⟩, e⟩, rfl⟩

/-- The entry in row `u` and column `v` counts the arrows from `u` to `v`. For an infinite arrow
type, `Nat.card` returns zero. -/
noncomputable def homMatrix (V : Type*) [Quiver V] : Matrix V V ℕ :=
  Matrix.of fun u v ↦ Nat.card (u ⟶ v)

/-- The matrix of numbers of arrows is the adjacency matrix of the multigraph of all arrows. -/
theorem adjacency_total : adjacency (Total.left : Total V → V) Total.right = homMatrix V := by
  ext u v
  have h : {e : Total V | e.left = u ∧ e.right = v} =
      Set.range fun e : u ⟶ v ↦ (⟨u, v, e⟩ : Total V) := by
    ext ⟨a, b, e⟩
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨e, rfl⟩
    · rintro ⟨f, hf⟩
      cases hf
      exact ⟨rfl, rfl⟩
  have hinj : Function.Injective fun e : u ⟶ v ↦ (⟨u, v, e⟩ : Total V) := by
    intro e f hef
    cases hef
    rfl
  rw [adjacency_apply, h, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
  rfl

section Finite

variable [∀ u v : V, Finite (u ⟶ v)]

/-- There are finitely many paths of given length between two vertices. -/
instance finite_path_length_eq [Finite V] (n : ℕ) (u v : V) :
    Finite {p : Path u v // p.length = n} := by
  induction n generalizing v with
  | zero =>
    have : Subsingleton {p : Path u v // p.length = 0} := by
      refine ⟨?_⟩
      rintro ⟨_ | _, hp⟩ ⟨_ | _, hq⟩
      · rfl
      · simp at hq
      · simp at hp
      · simp at hp
    infer_instance
  | succ n ih => exact Finite.of_equiv _ (pathSuccEquiv n u v)

/-- The number of paths of length `n` from `u` to `v` is the entry in row `u` and column `v` of the
`n`-th power of the matrix of numbers of arrows. -/
theorem card_path_length_eq [Fintype V] [DecidableEq V] (n : ℕ) (u v : V) :
    Nat.card {p : Path u v // p.length = n} = (homMatrix V ^ n) u v := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h
      have : Unique {p : Path u u // p.length = 0} :=
        { default := ⟨.nil, rfl⟩
          uniq := by
            rintro ⟨_ | _, hp⟩
            · rfl
            · simp at hp }
      exact Nat.card_unique
    · have : IsEmpty {p : Path u v // p.length = 0} :=
        ⟨fun p ↦ h (Path.eq_of_length_zero p.1 p.2)⟩
      exact Nat.card_of_isEmpty
  | succ n ih =>
    rw [← Nat.card_congr (pathSuccEquiv n u v), Nat.card_sigma, pow_succ, Matrix.mul_apply]
    exact sum_congr rfl fun b _ ↦ by rw [Nat.card_prod, ih]; rfl

/-- The number of closed paths of length `n`, with arbitrary base vertex, is the trace of the `n`-th
power of the matrix of numbers of arrows. This includes the case `n = 0`. -/
theorem card_closedPath_eq_trace [Fintype V] [DecidableEq V] (n : ℕ) :
    Nat.card (Σ v : V, {p : Path v v // p.length = n}) = (homMatrix V ^ n).trace := by
  rw [Nat.card_sigma]
  exact sum_congr rfl fun v _ ↦ card_path_length_eq n v v

end Finite

/-! ### The word of arrows of a path -/

/-- The word of arrows of a path, in the order in which they are traversed. -/
noncomputable def edgeWord {u v : V} : Path u v → List (Total V)
  | .nil => []
  | .cons (b := b) p e => edgeWord p ++ [⟨b, v, e⟩]

/-- The length of the word of arrows is the length of the path. -/
@[simp]
theorem length_edgeWord {u v : V} (p : Path u v) : (edgeWord p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [edgeWord, ih]

/-- A path between given vertices is determined by its word of arrows. -/
theorem edgeWord_injective (u v : V) :
    Function.Injective (edgeWord : Path u v → List (Total V)) := by
  intro p
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => rfl
    | cons q e => simp [edgeWord] at h
  | cons p e ih =>
    intro q h
    cases q with
    | nil => simp [edgeWord] at h
    | cons q f =>
      obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
      cases h₂
      rw [ih h₁]

/-- A word is a closed walk if and only if each edge ends at the start of the next one, and the last
edge ends at the start of the first one. -/
theorem isClosedWalk_iff_of_ne_nil {V E : Type*} {src tgt : E → V} {w : List E} (hw : w ≠ []) :
    IsClosedWalk src tgt w ↔
      tgt (w.getLast hw) = src (w.head hw) ∧ List.IsChain (fun e f ↦ tgt e = src f) w := by
  rw [IsClosedWalk, Cycle.chain_ne_nil _ hw]
  rcases w with _ | ⟨a, l⟩
  · exact absurd rfl hw
  · exact List.isChain_cons_cons

/-- The word of arrows of a nonempty path from `u` to `v` is a chain which starts at `u` and ends at
`v`. -/
theorem edgeWord_spec {u v : V} (p : Path u v) (hp : edgeWord p ≠ []) :
    ((edgeWord p).head hp).left = u ∧ ((edgeWord p).getLast hp).right = v ∧
      List.IsChain (fun e f : Total V ↦ e.right = f.left) (edgeWord p) := by
  induction p with
  | nil => exact absurd rfl hp
  | cons p e ih =>
    rcases eq_or_ne (edgeWord p) [] with h | h
    · cases p with
      | nil => simp [edgeWord]
      | cons p f => simp [edgeWord] at h
    · obtain ⟨h₁, h₂, h₃⟩ := ih h
      refine ⟨?_, by simp [edgeWord], ?_⟩
      · simpa only [edgeWord, List.head_append_of_ne_nil h] using h₁
      · rw [edgeWord, List.isChain_append]
        refine ⟨h₃, by simp, ?_⟩
        simp [List.getLast?_eq_getLast_of_ne_nil h, h₂]

/-- Every chain of arrows is the word of arrows of a path. -/
theorem exists_edgeWord_eq (w : List (Total V)) (hw : w ≠ [])
    (hc : List.IsChain (fun e f : Total V ↦ e.right = f.left) w) {u v : V}
    (hu : (w.head hw).left = u) (hv : (w.getLast hw).right = v) :
    ∃ p : Path u v, edgeWord p = w := by
  induction w using List.reverseRecOn generalizing v with
  | nil => exact absurd rfl hw
  | append_singleton l e ih =>
    obtain ⟨a, b, e⟩ := e
    simp only [List.getLast_append_singleton] at hv
    subst hv
    rcases eq_or_ne l [] with rfl | hl
    · obtain rfl : a = u := hu
      exact ⟨Path.nil.cons e, rfl⟩
    · rw [List.isChain_append] at hc
      rw [List.head_append_of_ne_nil hl] at hu
      have hlast : (l.getLast hl).right = a :=
        hc.2.2 _ (List.getLast?_eq_getLast_of_ne_nil hl) _ rfl
      obtain ⟨p, rfl⟩ := ih hl hc.1 hu hlast
      exact ⟨p.cons e, rfl⟩

/-- For `n ≠ 0`, reading off the arrows is a bijection from the closed paths of length `n`, with
arbitrary base vertex, to the closed walks of length `n` in the multigraph of arrows. -/
theorem edgeWord_bijOn {n : ℕ} (hn : n ≠ 0) :
    Set.BijOn (fun x : Σ v : V, Path v v ↦ edgeWord x.2) {x | x.2.length = n}
      {w | w.length = n ∧ IsClosedWalk Total.left Total.right w} := by
  have hne {w : List (Total V)} (h : w.length = n) : w ≠ [] := by rintro rfl; simp_all
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨v, p⟩ hp
    have hlen : (edgeWord p).length = n := (length_edgeWord p).trans hp
    obtain ⟨h₁, h₂, h₃⟩ := edgeWord_spec p (hne hlen)
    exact ⟨hlen, (isClosedWalk_iff_of_ne_nil (hne hlen)).2 ⟨h₂.trans h₁.symm, h₃⟩⟩
  · rintro ⟨u, p⟩ hp ⟨v, q⟩ hq (h : edgeWord p = edgeWord q)
    have hp' := hne ((length_edgeWord p).trans hp)
    have hq' := hne ((length_edgeWord q).trans hq)
    obtain rfl : u = v := by
      rw [← (edgeWord_spec p hp').1, ← (edgeWord_spec q hq').1]
      simp only [h]
    rw [edgeWord_injective u u h]
  · rintro w ⟨hlen, hw⟩
    obtain ⟨h₁, h₂⟩ := (isClosedWalk_iff_of_ne_nil (hne hlen)).1 hw
    obtain ⟨p, hp⟩ := exists_edgeWord_eq w (hne hlen) h₂ rfl h₁
    exact ⟨⟨_, p⟩, (length_edgeWord p).symm.trans ((congrArg List.length hp).trans hlen), hp⟩

end PrimitiveWords
