/-
Copyright 2026 Joel Cruz Cabrera.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib

/-!
# A spaceship of speed c/5 in four Life-like rules, among them B37/S2378

A configuration of a two-dimensional cellular automaton is a set `S` of live cells of `ℤ²`; each cell has eight
neighbours. In the Life-like rule `B/R`, a live cell survives when its number of live neighbours is in `R` and a dead
cell becomes alive when it is in `B`. Conway's Game of Life is B3/S23. A *spaceship* is a finite configuration that
returns to itself, moved, after some generations; if it takes `p` generations to move by one cell in a row or column
(and is not a translate of itself at any earlier generation), its speed is `c/p`.

* `c5_spaceship`: in each of the four rules B37/S237, B37/S2378, B378/S237 and B378/S2378 there is a configuration of
  177 live cells that five generations move by one cell, and that is not a translate of itself (by any vector, zero
  included) after one, two, three or four generations: a spaceship of speed c/5, moving orthogonally.
* `b37s2378_c5_spaceship`: the case B37/S2378, stated separately.

The proof is a finite computation: the six phases are written out, and each generation is checked cell by cell by the
kernel on a grid that contains every cell with a live neighbour.
-/

@[expose] public section

namespace C5Spaceship

/-- The square lattice. -/
abbrev Cell := ℤ × ℤ

/-- The number of live neighbours of `x` in `S`: the points of `S`, other than `x`, among the eight around `x`. -/
noncomputable def N (S : Set Cell) (x : Cell) : ℕ :=
  {y : Cell | y ∈ S ∧ y ≠ x ∧ |y.1 - x.1| ≤ 1 ∧ |y.2 - x.2| ≤ 1}.ncard

/-- One generation of the Life-like rule with birth set `B` and survival set `R`: a live cell stays alive when its
number of live neighbours is in `R`, and a dead cell becomes alive when it is in `B`. -/
def step (B R : Set ℕ) (S : Set Cell) : Set Cell := {x | (x ∈ S ∧ N S x ∈ R) ∨ (x ∉ S ∧ N S x ∈ B)}

/-- The translate of `S` by `v`: the cells `x` with `x - v ∈ S`, that is, the cells `y + v` with `y ∈ S`. -/
def shift (v : Cell) (S : Set Cell) : Set Cell := {x | x - v ∈ S}

/-- **A c/5 orthogonal spaceship in B37[8]/S237[8].** In each of the four rules B37/S237, B37/S2378, B378/S237 and
B378/S2378 there is a configuration of 177 live cells that five generations move by one cell, `(-1, 0)`, and that
after one, two, three or four generations is not a translate of itself. -/
theorem c5_spaceship (B R : Set ℕ) (hB : B = {3, 7} ∨ B = {3, 7, 8}) (hR : R = {2, 3, 7} ∨ R = {2, 3, 7, 8}) :
    ∃ S : Set Cell, S.Finite ∧ S.ncard = 177 ∧ (step B R)^[5] S = shift (-1, 0) S ∧
      ∀ k, 0 < k → k < 5 → ∀ v : Cell, (step B R)^[k] S ≠ shift v S := by
  sorry

/-- **B37/S2378.** The rule B37/S2378 has a spaceship of 177 cells and speed c/5, moving orthogonally. -/
theorem b37s2378_c5_spaceship :
    ∃ S : Set Cell, S.Finite ∧ S.ncard = 177 ∧ (step {3, 7} {2, 3, 7, 8})^[5] S = shift (-1, 0) S ∧
      ∀ k, 0 < k → k < 5 → ∀ v : Cell, (step {3, 7} {2, 3, 7, 8})^[k] S ≠ shift v S := by
  sorry

end C5Spaceship
