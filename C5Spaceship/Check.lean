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

public import C5Spaceship.Phases

/-!
# The finite checks

Core Lean only, no Mathlib. A phase is a grid `P : List (List Nat)`; `bit P r c` says whether the cell in row `r`
and column `c` is alive (always false outside the 45 × 19 grid). Every check below is a `Bool` computed by the
kernel (`decide +kernel`, no `native_decide`):

* `marginOk P`: the grid has 45 rows of 19 entries and every live cell is in rows 2..42 and columns 2..16;
* `stepOk P Q`: for every cell in rows 1..43 and columns 1..17, its number of live neighbours in `P` is not 8, and
  it is alive in `Q` exactly when the rule B37/S237 makes it alive from `P`;
* `shiftOk P Q`: `Q` is `P` moved up one row.

`Bridge.lean` turns these into statements about sets of cells of `ℤ × ℤ`. Outside rows 1..43 and columns 1..17
every cell has no live neighbour, which is why the check of `stepOk` can stop there.
-/

@[expose] public section

namespace C5Spaceship

/-- Whether the cell in row `r` and column `c` of the grid `P` is alive. -/
def bit (P : List (List Nat)) (r c : Nat) : Bool :=
  decide (r < 45) && decide (c < 19) && ((P.getD r []).getD c 0 == 1)

/-- The eight neighbours of `(r, c)`, for `r, c ≥ 1`. -/
def nbrsN (r c : Nat) : List (Nat × Nat) :=
  [(r - 1, c - 1), (r - 1, c), (r - 1, c + 1), (r, c - 1), (r, c + 1), (r + 1, c - 1), (r + 1, c), (r + 1, c + 1)]

/-- The number of live neighbours of `(r, c)` in `P`. -/
def countN (P : List (List Nat)) (r c : Nat) : Nat := (nbrsN r c).countP fun q => bit P q.1 q.2

/-- The rule B37/S237: whether a cell is alive in the next generation, given whether it is alive now and its number
of live neighbours. -/
def next (alive : Bool) (n : Nat) : Bool := if alive then n == 2 || n == 3 || n == 7 else n == 3 || n == 7

def cellOk (P Q : List (List Nat)) (r c : Nat) : Bool :=
  countN P r c != 8 && (bit Q r c == next (bit P r c) (countN P r c))

def stepOk (P Q : List (List Nat)) : Bool :=
  (List.range 43).all fun i => (List.range 17).all fun j => cellOk P Q (i + 1) (j + 1)

def marginOk (P : List (List Nat)) : Bool :=
  (List.range 45).all fun r => (List.range 19).all fun c =>
    (decide (2 ≤ r) && decide (r ≤ 42) && decide (2 ≤ c) && decide (c ≤ 16)) || !bit P r c

def shiftOk (P Q : List (List Nat)) : Bool :=
  (List.range 45).all fun r => (List.range 19).all fun c => bit Q r c == bit P (r + 1) c

theorem margin0 : marginOk phase0 = true := by decide +kernel
theorem margin1 : marginOk phase1 = true := by decide +kernel
theorem margin2 : marginOk phase2 = true := by decide +kernel
theorem margin3 : marginOk phase3 = true := by decide +kernel
theorem margin4 : marginOk phase4 = true := by decide +kernel
theorem margin5 : marginOk phase5 = true := by decide +kernel

theorem step01 : stepOk phase0 phase1 = true := by decide +kernel
theorem step12 : stepOk phase1 phase2 = true := by decide +kernel
theorem step23 : stepOk phase2 phase3 = true := by decide +kernel
theorem step34 : stepOk phase3 phase4 = true := by decide +kernel
theorem step45 : stepOk phase4 phase5 = true := by decide +kernel

theorem shift05 : shiftOk phase0 phase5 = true := by decide +kernel

end C5Spaceship
