# Formal verification

Run `lake build` and then `lake env leanchecker --verbose Prisoners` here. The project is pinned to Lean 4.33.0. It has no external Lake dependencies. The nine source files contain the entire formal development. There are no imported solution tables or compiled proof objects in the source archive.

## Main statement

`PG.counterexample` in [Prisoners.lean](Prisoners.lean) is the conjunction of five statements.

1. Some legal four-board has nine prisoners, and every legal four-board has at most nine.
2. Blue has a strategy forcing more blue prisoners than red prisoners.
3. Red cannot force a score at least equal to Blue's.
4. From the initial board, Red can force a margin at least d exactly for d ≤ −2. Blue can force a margin at most d exactly for −2 ≤ d.
5. The same threshold characterisation holds after any legal opening.

`PG.meeting_score` identifies (3, 5) as the score where the two displayed strategy guarantees meet. `PG.move_iff` gives the equivalence between the set-difference move criterion and the two permitted types of edit.

## Proof structure

- [Tables](Prisoners/Tables.lean) uses row-major square numbers 0 to 15. A position is a 16-bit number. A natural number holding 65,536 bits represents a set of such positions. Bit s expresses a property of occupancy s. The lemmas `col_bit`, `ge_bit`, `valid_bit` and `layer_bit` justify the truth tables against pointwise neighbourhood counts.
- [Game](Prisoners/Game.lean) defines both colour counts, surviving colours, moves and finite strategy trees. True denotes Red. Opponent nodes require at least one move. A terminal must meet its score objective. `compatible` intersects two opposed guarantees.
- [Toggle](Prisoners/Toggle.lean) proves the effect of adding an empty cell and verifies the obstruction bound. The deleted cell is excluded from both additions. The possible removals are evaluated across all occupancies at each relevant size.
- [Red](Prisoners/Red.lean) constructs Red's guarantee by induction on the remaining turns.
- [Patterns](Prisoners/Patterns.lean) gives all distinct dihedral images of the 25 patterns, as pairs of occupancy and marked-red masks. Each layer is checked for validity, coverage and final termination without assuming any symmetry reduction is correct. The layer sizes including the empty pattern are 1, 2, 24, 74, 88.
- [Blue](Prisoners/Blue.lean) turns the checked covering identities into actual legal replies. It proves that each reply captures a red prisoner, preserves the required marks and reaches an eight-prisoner terminal with at least five blue prisoners.
- [Five](Prisoners/Five.lean) checks three explicit sequences of removal and insertion masks. The terminal test checks placements and every legal choice of removal and two distinct old guards.
- [Half](Prisoners/Half.lean) verifies two overlapping three-row bounds, proves their link to the 25-cell legality rule, and gives a 15-prisoner witness.
- [Prisoners](Prisoners.lean) proves the exact threshold results and the counterexample.

## Trust boundary

All closed table checks use `decide +kernel`. The core proofs use no external oracle, native decision axiom or admitted lemma. The printed dependency set of `PG.counterexample` and `PG.Five.capacity` is `[propext, Classical.choice, Quot.sound]`. Each of the three record theorems uses only `[propext]`. Lean's own `leanchecker` replays the declarations with its kernel. It does not provide an independently implemented type checker.

The four-board proof is independent of the Python solvers. For five-by-five optimality and the higher-order census, use the accompanying computational reproducibility package.
