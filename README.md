# PrimitiveWords

A word is primitive if it is not a power v^k with k ≥ 2. This Lean library proves that a nonempty word is primitive if and only if its rotations are pairwise distinct, and that every nonempty word is a power of exactly one primitive word. It counts primitive words, primitive closed walks in finite directed multigraphs, and the corresponding necklaces. As a consequence it proves the Gauss congruences: for every square integer matrix A and every n, the number n divides Σ_{d|n} μ(d) tr(A^{n/d}).

## What is proved

A word over α is a list `w : List α`. The power `power v k` is `(List.replicate k v).flatten`, the concatenation of k copies of v. Sums over d | n run over the positive divisors `n.divisors`, μ is the Möbius function and φ is Euler's function. Sets are counted with `Set.ncard`.

**Primitive words.** The alphabet is arbitrary in this part.

| Statement | Declaration |
| --- | --- |
| For a nonempty word w the following are equivalent: w is primitive; the rotations of w by 0, 1, …, \|w\| − 1 letters are pairwise distinct; `w.cyclicPermutations` has no repetition; the `Function.minimalPeriod` of w under rotation by one letter is \|w\|. | `isPrimitive_tfae` |
| For every nonempty word w there is exactly one pair (v, k) with v primitive and v^k = w. | `existsUnique_power_eq` |
| The primitive word v is the prefix of w whose length is the rotation period of w. | `power_root`, `isPrimitive_root` |
| A word is primitive if and only if its rotations are, if and only if its reversal is, and if and only if its image under an injective map of alphabets is. | `isPrimitive_rotate_iff`, `isPrimitive_reverse_iff`, `isPrimitive_map_iff` |
| Two words x, y satisfy xy = yx if and only if both are powers of one word (Lyndon and Schützenberger). For nonempty words this means that they have the same root. | `append_comm_iff`, `append_comm_iff_root_eq` |
| A nonempty word is primitive if and only if the words commuting with it are its powers. | `isPrimitive_iff_forall_append_comm` |

**Words over a finite alphabet.** Let α have k letters, let n ≥ 1, and let P(n) be the number of primitive words of length n.

| Statement | Declaration |
| --- | --- |
| k^n = Σ_{d\|n} P(d) | `card_pow_eq_sum_ncard_isPrimitive` |
| P(n) = Σ_{d\|n} μ(d) k^{n/d} | `ncard_isPrimitive_eq_sum_moebius_card_pow` |
| P(n) = n · (number of aperiodic necklaces of length n). In particular n divides P(n). | `ncard_isPrimitive_eq_mul_ncard_isAperiodic`, `dvd_ncard_isPrimitive` |
| n · (number of all necklaces of length n) = Σ_{d\|n} φ(d) k^{n/d} | `mul_ncard_cycle_eq_sum_totient_mul_card_pow` |

A necklace is a word up to rotation, that is, an element of Mathlib's `Cycle α`. It is aperiodic if it is nonempty and the words obtained by reading it from its different starting points are pairwise distinct (`IsAperiodic`). The necklace of a word is aperiodic if and only if the word is primitive (`isAperiodic_coe`).

**Closed walks.** A finite directed multigraph is given by maps `src tgt : E → V` with E and V finite. Loops and parallel edges are allowed. Fix n ≥ 1. A closed walk of length n is a word e₁e₂⋯eₙ of edges with tgt(eᵢ) = src(eᵢ₊₁) for i < n and tgt(eₙ) = src(e₁) (`IsClosedWalk`, and `isClosedWalk_iff_getElem` for this description by indices). We count distinct edge lists. Rotating a list of period d gives exactly d distinct lists (`ncard_coe_eq`). For example, traversing one loop twice gives a single list, while a primitive closed walk has n distinct rotations. Let A be the adjacency matrix over ℕ, whose entry at (u, v) is the number of edges from u to v.

| Statement | Declaration |
| --- | --- |
| The number of closed walks of length n is tr(A^n). | `ncard_isClosedWalk_eq_trace` |
| tr(A^n) is the sum over d \| n of the numbers of primitive closed walks of length d. | `trace_pow_eq_sum_ncard` |
| The number of primitive closed walks of length n is Σ_{d\|n} μ(d) tr(A^{n/d}). | `ncard_primitive_isClosedWalk_eq_sum_moebius` |
| This number is n times the number of primitive closed walks of length n up to rotation. | `ncard_primitive_isClosedWalk_eq_mul` |
| n · (number of all closed walks of length n up to rotation) = Σ_{d\|n} φ(d) tr(A^{n/d}) | `mul_ncard_cycle_chain_eq_sum_totient` |

For a relation r on a finite type V, or a directed graph without parallel edges, closed walks can be written as words of vertices a₁⋯aₙ with r(a₁, a₂), …, r(aₙ₋₁, aₙ), r(aₙ, a₁). The formulas for the numbers of all and of primitive closed walks are also given in this form, with the 0-1 matrix of r (`ncard_chain_eq_trace`, `ncard_primitive_chain_eq_sum_moebius`, `ncard_primitive_chain_eq_mul`). For a quiver in Mathlib's sense with finitely many vertices and arrows, the number of closed paths `Quiver.Path v v` of length n, summed over v, is tr(A^n) as well, where A is the matrix of numbers of arrows (`card_closedPath_eq_trace`, `adjacency_total`), and for n ≥ 1 reading off the arrows is a bijection between these paths and the closed walks above (`edgeWord_bijOn`).

**Congruences.** Let A be a square matrix over ℤ with a finite index type and let n be a natural number.

| Statement | Declaration |
| --- | --- |
| n divides Σ_{d\|n} μ(d) tr(A^{n/d}). | `gauss_congruence`, and `gauss_congruence_nat` over ℕ |
| n divides Σ_{d\|n} φ(d) tr(A^{n/d}). | `dvd_sum_totient_mul_trace_pow` |
| tr(A^{p^{k+1}}) ≡ tr(A^{p^k}) modulo p^{k+1}, for a prime p and k ≥ 0. | `trace_pow_prime_pow_modEq` |
| n divides Σ_{d\|n} μ(d) a^{n/d} for every integer a. | `gauss_congruence_pow` |

## The proof

*Powers.* If xy = yx and the length of y is k times the length of x, with k ≥ 1, then x is a prefix of y, and induction on k gives y = x^k. Apply this to a nonempty word w and its prefix x whose length d is the rotation period of w. Rotation by d letters fixes w, which means xw = wx. Hence w is a power of x. This proves the period criterion. For k ≥ 1, rotation commutes with taking the k-th power, and the power map is injective. Thus w^k and w have the same period, which gives uniqueness of the root.

*Counting.* Let S be a property of necklaces such that a nonempty word w has it if and only if w^k has it, for k ≥ 1. For n ≥ 1 and d dividing n, the words of length n and period d with property S are the (n/d)-th powers of the primitive words of length d with property S. This gives the divisor sum, and Möbius inversion gives the number of primitive words. A necklace of period d is represented by exactly d words. In particular, each aperiodic necklace of length n contributes n primitive words. The case of all words is S = true.

*Closed walks.* Being a closed walk is a property of this kind: it is Mathlib's `Cycle.Chain` for the relation tgt(e) = src(f) on the edges. For a relation on a finite set, the entries of powers of its 0-1 matrix count chains. For a multigraph this matrix on the edges is a product TS, and the adjacency matrix is ST. The traces of (TS)^n and (ST)^n agree for n ≥ 1.

*Congruences.* Every square matrix over ℕ is the adjacency matrix of a multigraph (`adjacency_edgeSet`). A matrix over ℤ can be replaced by its residues modulo n, because only traces modulo n matter.

## Module guide

- [Power](PrimitiveWords/Power.lean): powers of words, rotation of powers, commuting words.
- [Primitive](PrimitiveWords/Primitive.lean): primitive words, the rotation period, the root.
- [Counting](PrimitiveWords/Counting.lean): necklaces, and the counting formulas for a property of necklaces.
- [Alphabet](PrimitiveWords/Alphabet.lean): words and necklaces over a finite alphabet.
- [ClosedWalk](PrimitiveWords/ClosedWalk.lean): closed walks in multigraphs and traces.
- [Quiver](PrimitiveWords/Quiver.lean): comparison with Mathlib's paths in a quiver.
- [The main module](PrimitiveWords.lean): the equivalent descriptions of primitive words, primitive closed walks and the congruences.

## Example

```lean
import PrimitiveWords

open PrimitiveWords ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

/-- Primitivity of an explicit word is decidable. -/
example : IsPrimitive [0, 1, 0, 0] ∧ ¬ IsPrimitive [0, 1, 0, 1] := by decide

/-- There are 14 binary necklaces of length 6. -/
example : {c : Cycle Bool | c.length = 6}.ncard = 14 := by
  have h := mul_ncard_cycle_eq_sum_totient_mul_card_pow Bool (n := 6) (by norm_num)
  have : ∑ d ∈ Nat.divisors 6, d.totient * Fintype.card Bool ^ (6 / d) = 84 := by decide
  omega

/-- A two-vertex graph: the Gauss congruences for the matrix of the golden mean shift. -/
example (n : ℕ) : (n : ℤ) ∣
    ∑ d ∈ n.divisors, μ d * ((!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ (n / d)).trace :=
  gauss_congruence _ n
```

## Boundary cases

- The empty word is equal to its own square. Its period is 1 and its `root` is the empty word, which is not primitive (`not_isPrimitive_nil`). The uniqueness theorem assumes w ≠ []. Indeed, any primitive word raised to the zeroth power gives the empty word. Over a binary alphabet the two one-letter words already give distinct decompositions.
- The divisor sums for counting words and necklaces assume n ≠ 0. For n = 0 the divisor sums are empty, while there is one word of length 0. The formula P(n) = n · (number of aperiodic necklaces of length n) and the congruences hold for n = 0 too, in a trivial way.
- The alphabet may be empty or have one letter. With one letter the only primitive word has length 1. With at least two letters there is a primitive word of every length n ≥ 1 (`exists_isPrimitive_length_eq`).
- The vertex set may be empty. Vertices without edges are allowed. The matrix power formulas use `[Fintype V]` and `[DecidableEq V]`. The relation matrix also uses `[DecidableRel r]`. The multigraph counts assume `[Finite E]`, and the quiver counts require finitely many arrows for each ordered pair of vertices. The bijection `edgeWord_bijOn` itself needs no finiteness hypothesis.
- In `gauss_congruence` the entries of A may be negative. The numbers Σ_{d|n} μ(d) tr(A^{n/d}) are then not claimed to be nonnegative or to count anything.
- In `ncard_isClosedWalk_eq_trace` the case n = 0 is excluded, because tr(A^0) is the number of vertices and there is only one empty word of edges. The statement for quivers includes n = 0.

## What is not proved

The library does not treat Lyndon words or factorization into Lyndon words. Zeta functions and Euler products are not treated. The Gauss congruences are proved for traces of powers of integer matrices only. There is no characterization of the sequences which satisfy them, and no statement about fixed points of maps. The proof for commuting words uses induction. The library does not treat equations in three or more words. Closed walks are considered up to rotation but not up to reversal.

## Related work

For the classical theory see M. Lothaire, *Combinatorics on Words*, Chapter 1. [Moreau (1872)](https://www.numdam.org/item/NAM_1872_2_11__309_0/) counts circular arrangements with prescribed letter multiplicities, separating those that decompose into repeated blocks.

**Words and necklaces.** Mathlib proves the [Fine–Wilf periodicity lemma](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/PeriodicityLemma.lean) for linear periods. Lean Pool treats [primitive words and rotations](https://github.com/LeanPool/lean-pool/blob/1cb5cd5c268406aa67c0aca30ebcdd1a96d29a3f/LeanPool/DeciSigma1/Words/Periods.lean). Tau Ceti proves [uniqueness of the primitive root and the divisor sum for primitive words](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/Combinatorics/Words/Primitive.lean).

PaperLib proves [primitive root and commutation theorems](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Words/Primitivity.lean) and the [Möbius formula for primitive words](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Words/PrimitiveCount.lean). It counts [rotation classes of functions on `Fin n`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Words/Necklace.lean) and studies [their periods and fixed-weight binary counts](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Words/NecklacePeriod.lean).

**Walks and traces.** Mathlib counts [walks in simple graphs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/AdjMatrix.lean) by powers of the adjacency matrix. It also proves [`ZMod.trace_pow_card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/FiniteField.lean) for matrices over the prime field. Tau Ceti proves the [closed-walk formula for simple graphs](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/Combinatorics/SimpleGraph/WalkFrom.lean) and the [scalar Gauss congruence via Euler products](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/RingTheory/PowerSeries/EulerTransform.lean).

PaperLib gives [trace formulas for directed graphs](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Digraph/WalkCounting.lean) and [primitive root factorizations of closed quiver paths](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Quiver/PrimitivePath/Basic.lean). Its [matrix trace congruences](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Matrix/TraceCongruence.lean) include both the Gauss congruence for positive n (`Matrix.isDoldCongruent_traceSeq`) and the prime-power case (`Matrix.trace_pow_prime_pow_succ_modEq`). The divisor sum there has the same terms after exchanging d and n/d.

Here the counting formulas apply to any property of Mathlib's `Cycle α` preserved and reflected by positive powers of nonempty words. Applying them to `Cycle.Chain` counts primitive edge lists and rotation classes in directed multigraphs with parallel edges. The library relates those lists to `Quiver.Path` and derives both the Möbius and the totient divisibility formulas for integer matrices by reduction to nonnegative matrices. Mathlib is the only direct library dependency.

## Build and verification

Use Git, Python 3.9 or later, and elan with the pinned Lean 4.36.0 toolchain. Mathlib is locked at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [lake-manifest.json](lake-manifest.json). Run these commands at the root of a fresh checkout.

```sh
lake exe cache get
python3 scripts/audit.py
lake env python3 scripts/audit.py --negative
```

For ordinary development run `lake build`. The audit builds the project itself. Start with no project directory at `.lake/build/lib/lean`. A populated dependency cache is allowed. The Mathlib cache is optional and building from source may take substantially longer.

[The audit](scripts/audit.py) checks the Lean version and commit, compares the sources, build inputs, audit scripts, README, workflow, license, citation and Git metadata files with [reviewed hashes](scripts/reviewed.json), checks dependency revisions and Git status, and requires all three object parts for each module. The hashes detect changes relative to this revision. Review intentional edits and update the corresponding hashes before repeating the checks.

[Inspection](scripts/Inspect.lean.in) loads the package root at the private level. It compares actual module membership with the [inventory](scripts/declarations.json), rejects local axioms and unsafe or partial constants, then visits dependencies of all local constants, including generated and private ones. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The script also prints explicit types and individual axiom reports for 93 named declarations and compiles the Lean example above.

The pinned toolchain's `replayFromImports` in `$(lean --print-prefix)/src/lean/LeanChecker.lean` runs in a separate process for each project module. It uses Lean's kernel and trusts the imported environments. The underlying replay skips unsafe and partial constants, hence the separate check. The optional `--fresh` requests a larger replay including imports. It can be expensive and is outside the default checks. Neither replay authenticates the compiler or the dependency cache.

The negative tests distinguish several checks. Removing a name from the pinned list triggers a digest mismatch. Requesting a nonexistent declaration separately exercises membership in the compiled project. Disposable source mutations cover unlisted modules, incomplete proofs, extra axioms, compilation errors, native evaluation, partial definitions and failed subprocesses. The source guard includes comments. Separate compiled controls test the object checker on native evaluation, a partial definition and a nonrecursive unsafe definition without the source guard. The two declaration flags have distinct diagnostics. Additional controls delete a private object part, add a stray object and change the citation and workflow files on disposable copies. The review hash file itself must be checked against the intended Git commit.

## Author, license and citation

This library grew out of earlier Lean proofs and was adapted for independent use with Mathlib. Many proofs were rewritten and further results were added on the way. The novelty of this formalization has not yet been established.

Claude (Anthropic) carried out the extraction, the rewritten and added Lean proofs, the documentation and the local verification. Astra (OpenAI Codex) assisted with independent review and revisions. The earlier project was developed with the assistance of other AI agents; its records mention Astra and Gemini-based agents. The contribution of each tool to individual proofs has not been determined. Local verification is described above. Human mathematical review and a hosted CI run require separate confirmation.

Copyright (c) 2026 Dingchuan Zheng. [Apache License 2.0](LICENSE). Dependencies retain their respective licenses.

Please cite Dingchuan Zheng, **PrimitiveWords**, together with the commit and Lean declaration used. See [CITATION.cff](CITATION.cff).
