# A spaceship of speed c/5 in the Life-like rule B37/S2378

In a Life-like rule `B/R` on `ℤ²`, a live cell survives when its number of live neighbours (out of eight) is in `R`, and a dead cell
becomes alive when it is in `B`. Conway's Game of Life is B3/S23. A spaceship is a finite configuration that returns to itself, moved,
after some generations; one that takes `p` generations to move one cell along a row or column has speed `c/p`.

This project proves in Lean 4 that the rule B37/S2378, and three rules next to it, have an orthogonal spaceship of speed c/5 with 177
cells.

| Theorem | Statement |
|---|---|
| `C5Spaceship.c5_spaceship` | in each of B37/S237, B37/S2378, B378/S237 and B378/S2378 there is a configuration of 177 cells that five generations move by one cell, `(-1, 0)`, and that after one, two, three or four generations is not a translate of itself by any vector (zero included) |
| `C5Spaceship.b37s2378_c5_spaceship` | the case B37/S2378 |

Both use only the axioms `propext`, `Classical.choice` and `Quot.sound`; there is no `native_decide`.

Registered in Palomar as [PALOMAR-2026-12-08-000058](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000058)
(commit `b9b6c7c`, Lean and Mathlib 4.35.0).

## The pattern

[`data/c5.rle`](data/c5.rle), 15 × 40, mirror-symmetric:

```
#N c/5 spaceship of B37/S2378 (177 cells)
x = 15, y = 40, rule = B37/S2378
```

Its five phases have 177, 186, 194, 184 and 180 live cells, and no cell ever has 8 live neighbours, which is why survival and birth on
8 make no difference. It does not work in Conway's Life (this is not part of the theorems).

## The proof

The six phases (the five of one period and the first one moved) are written out in
[`C5Spaceship/Phases.lean`](C5Spaceship/Phases.lean) as grids of 45 × 19 cells, generated from the RLE file by
[`scripts/genera.py`](scripts/genera.py). [`C5Spaceship/Check.lean`](C5Spaceship/Check.lean), in core Lean, checks with
`decide +kernel` that every live cell of every phase lies in rows 2..42 and columns 2..16, that for every cell in rows 1..43 and columns
1..17 one generation of B37/S237 gives the next phase and no cell has 8 live neighbours, and that the last phase is the first moved up
one row. The kernel does all of it in about ten seconds.

[`C5Spaceship/Bridge.lean`](C5Spaceship/Bridge.lean) turns this into the statements of [`Challenge.lean`](Challenge.lean): the number
of neighbours there is a cardinal (`Set.ncard`), equal to the count along the list of the eight neighbours; outside rows 1..43 and
columns 1..17 no cell has a live neighbour, so the finite check covers the whole plane; the four birth and survival sets agree when the
count is not 8. That the configuration is not a translate of itself after one to four generations follows from the populations, which
differ from 177.

## What was known

* The pattern was first published in [life-like-rule-b37s2378](https://github.com/joelcanary/life-like-rule-b37s2378) by the same
  author (November 2026), with its rule range and a check in core Lean on a finite board for B37/S2378 alone
  ([`lean/Spaceships.lean`](https://github.com/joelcanary/life-like-rule-b37s2378/blob/1cfdae8f40c9b6802e4b3ce1cfa509bf154510f5/lean/Spaceships.lean)).
  [`data/c5.rle`](data/c5.rle) here is that file, byte for byte. It was found by a row-by-row search in the style of
  [Eppstein's gfind](https://arxiv.org/abs/cs/0004003); the search is not part of this project.
* [David Eppstein's database of Life-like spaceships](https://www.ics.uci.edu/~eppstein/ca/) (`glider.db`, checked on
  20 November 2026) has orthogonal c/5 ships in many rules, but none that works in any rule from B37/S237 to B378/S2378.
  Catagolue had no census of any of these four rules on 25 November or on 9 December 2026.
* **There is an earlier c/5 ship in these four rules.** [Kermit](https://conwaylife.com/wiki/Kermit), 76 cells, 23 × 15, was found
  by Frank Everdij with qfind and [posted on the ConwayLife forums](https://conwaylife.com/forums/viewtopic.php?p=141177#p141177)
  on 3 February 2022. LifeWiki gives its rule range as B3/S23 – B378/S2378, so it works in Conway's Life and in all four rules
  here (we reran it in each). The 177-cell ship of this project is a different, larger one, and it is not the first c/5 ship of
  B37/S2378: what this project adds is the proof in Lean, not the existence of a c/5 ship.

## Definitions

A configuration is a set `S` of cells of `ℤ²`. `N S x` is the number of cells of `S`, other than `x`, among the eight around `x`.
`step B R S` is one generation of the rule `B/R`. `shift v S` is the translate `S + v`.

## Files

| File | |
|---|---|
| `Challenge.lean` | the definitions and statements, with `sorry` |
| `Solution.lean` | the same statements, proved (imports `C5Spaceship`) |
| `C5Spaceship/Defs.lean` | the definitions of `Challenge.lean`, word for word |
| `C5Spaceship/Phases.lean` | the six phases (generated) |
| `C5Spaceship/Check.lean` | the finite checks, core Lean, `decide +kernel` |
| `C5Spaceship/Bridge.lean` | from the checks to the statements |
| `comparator.json`, `formalization.yaml` | for the [Palomar registry](https://palomar-registry.org) |
| `data/c5.rle`, `scripts/genera.py` | the pattern and the generator of `Phases.lean` (which also repeats every check in Python) |

Lean 4 v4.35.0 and Mathlib (`lakefile.toml`). Build with `lake exe cache get && lake build`.

## License

Apache 2.0.
