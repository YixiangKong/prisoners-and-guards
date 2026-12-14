# Reproducing the calculations

Run commands from this directory. All scripts read only local files.

## Reproduction

The short certificate and quick checks use only the Python standard library. Use a normal interpreter with assertions enabled.

```text
python short.py
python run.py
```

The first command prints four pairs ending with `6 937` and then `PASS`. The second recomputes the four-board argument and checks the saved tables and sample games. It does not repeat the five-board search.

For the full calculation, use a 64-bit Python installation. The tested interpreter is Python 3.12.8 with the numerical packages pinned in `requirements.txt`. Allow several GiB for the intermediate arrays. Keeping at least 10 GiB of RAM available is recommended. The driver defaults to at most 12 Numba threads. Set `NUMBA_NUM_THREADS` to choose a different limit.

```text
python -m pip install -r requirements.txt
python run.py --full
```

The driver recomputes all results and compares the transcripts line by line. It should end with `PASS full recomputation`. It stops on an error or a mismatch. The two game solvers enumerate their own legal boards and do not load precomputed values. The audit compares individual entries in memory. The archive contains the transcripts and code needed to regenerate those entries without storing billions of values.

## Individual computations

| Command | Purpose | Saved result |
| --- | --- | --- |
| `python verify.py` | Expanded four-board certificate and blocked cells | Printed directly |
| `python small.py` | Solve boards of side 1, 2 and 3 | `direct123.txt` |
| `python extensions.py` | Check both bounds of Theorem 4 through side 5 | `extensions.txt` |
| `python solve.py 5` | Direct recursion with dihedral symmetry | `direct5.txt` |
| `python factored.py 5` | Independent fixed-red recursion with two single extensions | `factor5.txt` |
| `python audit.py 5` | Compare every legal set, terminal flag and score | `audit5.txt` |
| `python spectra.py` | All optimal lengths and three optimal lines | `spectra5.txt` |
| `python goals.py` | Simultaneous Boolean objectives | `goals5.txt` |
| `python independent_goals.py` | Recheck the five strategic objectives independently | `independent5.txt` |
| `python transfer.py 10` | Count by population up to side 10 using row masks | `transfer.txt` |
| `python frontier.py 10` | Check the two totals per board by a cell scan | `frontier.txt` |
| `python check.py` | Verify the saved summaries and replay the three games | Printed directly |

Use argument `4` with `solve.py`, `factored.py` or `audit.py` to obtain the corresponding side-four transcript. The game solvers in this package are sized for sides 1 through 5. The row recurrence applies to arbitrary side lengths. The independent cell scan stores fixed-size integers sufficient through side 10.

### Reading the tables

The program indices are zero-based in row-major order. On side five the letters A through Y stand for indices 0 through 24. In `factor5.txt` the columns BB, RB, BR, RR give the value for the four assignments at the two named cells, in increasing cell order. In `direct5.txt` the two move counts in each layer sum over uncoloured occupancies, before multiplying by the number of colourings. The value sums and sums of squares use the current player's sign in both aggregate tables. The audit converts each individual entry to Red minus Blue.

The Boolean flags in `goals5.txt` are separate objectives. A set bit means the specified player has a strategy for that objective. It does not require one common strategy for all set bits. The bit order appears at the top of `goals.py`. In `spectra5.txt` the set of lengths is the union over value-preserving successors. The final three lines of play show the surviving red and blue cells at every step.
