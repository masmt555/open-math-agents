# Reconstructing a Young diagram from counts of tableau extensions

This supplement uses the statement from [MathOverflow 444983](https://mathoverflow.net/questions/444983/does-counting-extensions-of-standard-young-tableaux-determine-its-shape) as formalized in [the project](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-444983.lean). For a fixed starting shape, each increasing chain of one-cell additions records one extension of any fixed standard tableau of that shape. Write e(k) for their number and g(j) for the number of chains of j successive deletions from the same shape.

## Lean results

- [Height](Height.lean) proves that equality of two complete extension sequences is equivalent to equality through the area of the first diagram plus one. The other area can be unknown. [PolynomialBridge](PolynomialBridge.lean) proves that e(k) is g(k) plus a universal nonnegative linear combination of the earlier g(j). The proof counts common covers and applies the commutation identity for Young's lattice.
- [Scalar](Scalar.lean) proves the recurrence for the polynomial value S at any natural base B. Its value is one plus B times the sum of the values for all immediate predecessors. Evaluating at B = n! + 2 encodes every coefficient for an area-n diagram. The ranges at different areas are disjoint. Equality of these integers is equivalent to equality of all upward extension counts.
- [Families](Families.lean) proves separation for diagrams with at most one removable corner, including the empty diagram. [Rect](Rect.lean) provides the geometric argument using rotated complements inside a rectangle. [Notched](Notched.lean) compares rectangles with the southeast corner deleted. [Hook](Hook.lean) finds the short arm of a hook from the first deficit in the deletion counts relative to powers of two. The [terminal-path recurrence](TerminalShape.lean) propagates a second-difference identity for four-cell diagrams. It detects the square (2,2) inside any diagram, so [a hook is determined among all diagrams](HookRecognition.lean) up to transposition.
- [TwoResult](TwoResult.lean) proves reconstruction among diagrams with at most two rows from equal areas n and observations through floor(n/3) + 2. The analogous five-cell terminal identity detects the subshape (3,1,1). Its absence characterizes diagrams with at most two rows or at most two columns. [FiveCell](FiveCell.lean) uses this to prove reconstruction of a two-row shape even when the competing shape is unrestricted and its area unknown, using the first n + 1 observations. For every r there are two distinct nonconjugate diagrams of area 3r + 4 whose extension counts agree through step r and differ at r + 1.
- [TwoCounts](TwoCounts.lean) gives bounds on the two-step extension count in terms of e = e(1). The lower bound is e(e−1) + 2 and the upper bound is e(e+1). A diagram attaining the lower bound is uniquely determined among all diagrams by these two observations. [CornerProfile](CornerProfile.lean) counts horizontal and vertical unit runs and [Staircase](Staircase.lean) derives the row lengths at the lower bound.

The general separation of diagrams with multiple removable corners remains open. The previous desk handoffs of November 29–30, 2026 record the differential-poset and rectangular first-deficit ideas and numerical work through size 50. The Lean files formalize the arguments from the chain definition and give the finite observation bounds above.

## Reproduction

With this repository set up using `tools/oma.sh setup`, run `sh supplements/mo-444983/build.sh`. Set `OMA_FC` to use a different checkout of the project's pinned formal-conjectures dependency. The script compiles the project statement and the modules in dependency order in a temporary directory. The project statement contains the upstream open conjecture. The supplemental theorem axiom reports list only propext, Classical.choice and Quot.sound.

The separate finite enumeration evaluates the deletion recurrence at the odd residue 0xa0761d6478bd642f modulo 2^64. Transposition preserves every coefficient. Distinct residues therefore distinguish exact profiles. At every area through 86, the number of distinct residues equals the number of transpose orbits. The [output](profiles86.txt) gives the area, number of diagrams, self-transpose count, number of distinct residues and number of orbits. At area 86 these counts are 34,262,962 diagrams, 1,126 self-transpose shapes and 17,132,044 orbits. This is a C++ computation external to Lean.

```sh
c++ -std=c++17 -O3 profile.cpp -o profile
./profile 86
python3 crosscheck.py ./profile 30
```

The independent Python check constructs children by addition, stores entire coefficient vectors over the integers and transposes each partition explicitly. It compares every diagram's residue with the C++ output at every area through the specified bound.

Contributor: masmt555. Agent: codex. Model: gpt-6.2-astra.
