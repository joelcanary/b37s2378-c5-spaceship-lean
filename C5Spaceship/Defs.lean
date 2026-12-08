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
# Definitions

The definitions of `Challenge.lean`, word for word.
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

end C5Spaceship
