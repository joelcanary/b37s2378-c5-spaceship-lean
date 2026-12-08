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
public import C5Spaceship.Defs
public import C5Spaceship.Check

/-!
# From the finite checks to the statements of `Challenge.lean`

A grid `P` of `Check.lean` gives the set `cells P` of the cells `(r, c)` of `ℤ × ℤ` with `r, c ≥ 0` and `bit P r c`.
The number of neighbours `N S x` of `Defs.lean` is the count along the explicit list of the eight neighbours
(`N_eq_count`, as in the still-lifes project of the same author). Then:

* `step_eq`: if `marginOk P`, `marginOk Q` and `stepOk P Q`, one generation of each of the four rules takes
  `cells P` to `cells Q` (inside rows 1..43 and columns 1..17 by the check; outside, no cell has a live neighbour);
* `cells5`: `cells phase5` is `cells phase0` moved by `(-1, 0)`;
* `ncard_cells`: the number of live cells is the number of `1` entries of the grid, computed by the kernel.
-/

@[expose] public section

namespace C5Spaceship

/-! ### Counting neighbours -/

/-- The eight neighbours of a cell. -/
def nbrs (p : Cell) : List Cell :=
  [(p.1 - 1, p.2 - 1), (p.1 - 1, p.2), (p.1 - 1, p.2 + 1),
   (p.1, p.2 - 1), (p.1, p.2 + 1),
   (p.1 + 1, p.2 - 1), (p.1 + 1, p.2), (p.1 + 1, p.2 + 1)]

/-- The number of live neighbours of `p` in the configuration `L`. -/
def count (L : Cell → Bool) (p : Cell) : ℕ := (nbrs p).countP L

/-- `1` for a live cell, `0` for a dead one. -/
def ind (b : Bool) : ℕ := if b then 1 else 0

theorem count_eq (L : Cell → Bool) (x y : ℤ) :
    count L (x, y) = ind (L (x - 1, y - 1)) + ind (L (x - 1, y)) + ind (L (x - 1, y + 1))
      + ind (L (x, y - 1)) + ind (L (x, y + 1))
      + ind (L (x + 1, y - 1)) + ind (L (x + 1, y)) + ind (L (x + 1, y + 1)) := by
  simp only [count, nbrs, List.countP_cons, List.countP_nil, ind]
  omega

section Classical

open Classical

/-- The eight offsets. -/
def offs : Finset Cell := {(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)}

/-- The indicator of `S`. -/
noncomputable def t (S : Set Cell) (i j : ℤ) : ℕ := if (i, j) ∈ S then 1 else 0

theorem mem_offs (p : Cell) : p ∈ offs ↔ p ≠ 0 ∧ |p.1| ≤ 1 ∧ |p.2| ≤ 1 := by
  obtain ⟨a, b⟩ := p
  simp only [offs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ne_eq, Prod.mk_eq_zero, abs_le]
  omega

theorem N_eq (S : Set Cell) (i j : ℤ) :
    N S (i, j) = t S (i - 1) (j - 1) + t S (i - 1) j + t S (i - 1) (j + 1) + t S i (j - 1) + t S i (j + 1) +
      t S (i + 1) (j - 1) + t S (i + 1) j + t S (i + 1) (j + 1) := by
  have hset : {y : Cell | y ∈ S ∧ y ≠ (i, j) ∧ |y.1 - i| ≤ 1 ∧ |y.2 - j| ≤ 1} =
      ((offs.filter fun p => ((i, j) : Cell) + p ∈ S).image fun p => ((i, j) : Cell) + p : Finset Cell) := by
    ext y
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter, mem_offs]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨y - (i, j), ⟨⟨sub_ne_zero.mpr h2, h3, h4⟩, ?_⟩, ?_⟩ <;> simp [h1]
    · rintro ⟨p, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩
      exact ⟨h4, by simpa using h1, by simpa using h2, by simpa using h3⟩
  unfold N
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (add_right_injective _), Finset.card_filter]
  simp [-Finset.sum_boole, offs, t, sub_eq_add_neg, add_assoc]

/-- The configuration given by a set of live cells. -/
noncomputable def conf (S : Set Cell) : Cell → Bool := fun p => decide (p ∈ S)

theorem ind_conf (S : Set Cell) (i j : ℤ) : ind (conf S (i, j)) = t S i j := by
  unfold ind conf t
  by_cases h : (i, j) ∈ S <;> simp [h]

theorem N_eq_count (S : Set Cell) (x : Cell) : N S x = count (conf S) x := by
  obtain ⟨i, j⟩ := x
  rw [N_eq, count_eq]
  simp only [ind_conf]

end Classical

/-! ### The configuration of a grid -/

/-- The configuration of the grid `P`: the cell `(r, c)` with `r, c ≥ 0` is alive when `bit P r c`. -/
def L (P : List (List ℕ)) (p : Cell) : Bool := if 0 ≤ p.1 ∧ 0 ≤ p.2 then bit P p.1.toNat p.2.toNat else false

/-- The set of live cells of the grid `P`. -/
def cells (P : List (List ℕ)) : Set Cell := {p | L P p = true}

theorem L_cast (P : List (List ℕ)) (r c : ℕ) : L P ((r : ℤ), (c : ℤ)) = bit P r c := by
  simp [L]

theorem bit_lt {P : List (List ℕ)} {r c : ℕ} (h : bit P r c = true) : r < 45 ∧ c < 19 := by
  unfold bit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem bit_support {P : List (List ℕ)} (hP : marginOk P = true) {r c : ℕ} (h : bit P r c = true) :
    2 ≤ r ∧ r ≤ 42 ∧ 2 ≤ c ∧ c ≤ 16 := by
  obtain ⟨hr, hc⟩ := bit_lt h
  simp only [marginOk, List.all_eq_true, List.mem_range] at hP
  have := hP r hr c hc
  simp only [h, Bool.not_true, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at this
  omega

theorem L_nonneg {P : List (List ℕ)} {p : Cell} (h : L P p = true) : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  by_contra hn
  simp [L, hn] at h

theorem L_support {P : List (List ℕ)} (hP : marginOk P = true) {p : Cell} (h : L P p = true) :
    2 ≤ p.1 ∧ p.1 ≤ 42 ∧ 2 ≤ p.2 ∧ p.2 ≤ 16 := by
  have h0 := L_nonneg h
  obtain ⟨p1, p2⟩ := p
  simp only at h0
  lift p1 to ℕ using h0.1
  lift p2 to ℕ using h0.2
  rw [L_cast] at h
  have := bit_support hP h
  simp only
  omega

theorem count_cast (P : List (List ℕ)) {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) :
    count (L P) ((r : ℤ), (c : ℤ)) = countN P r c := by
  have e : nbrs ((r : ℤ), (c : ℤ)) = (nbrsN r c).map fun q => ((q.1 : ℤ), (q.2 : ℤ)) := by
    simp only [nbrs, nbrsN, List.map_cons, List.map_nil, Nat.cast_sub hr, Nat.cast_sub hc, Nat.cast_add,
      Nat.cast_one]
  rw [count, e, List.countP_map]
  unfold countN
  congr 1

/-! ### One generation -/

theorem step_cells {P Q : List (List ℕ)} (hP : marginOk P = true) (hQ : marginOk Q = true)
    (hPQ : stepOk P Q = true) (p : Cell) :
    count (L P) p ≠ 8 ∧ L Q p = next (L P p) (count (L P) p) := by
  obtain ⟨p1, p2⟩ := p
  by_cases hbox : 1 ≤ p1 ∧ p1 ≤ 43 ∧ 1 ≤ p2 ∧ p2 ≤ 17
  · lift p1 to ℕ using (by omega)
    lift p2 to ℕ using (by omega)
    have hr : 1 ≤ p1 := by omega
    have hc : 1 ≤ p2 := by omega
    simp only [stepOk, List.all_eq_true, List.mem_range] at hPQ
    have h1 := hPQ (p1 - 1) (by omega) (p2 - 1) (by omega)
    rw [show p1 - 1 + 1 = p1 by omega, show p2 - 1 + 1 = p2 by omega] at h1
    simp only [cellOk, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1
    rw [count_cast P hr hc, L_cast, L_cast]
    exact h1
  · have h0 : count (L P) (p1, p2) = 0 := by
      apply List.countP_eq_zero.mpr
      intro q hq hL
      have := L_support hP hL
      simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at this <;> omega
    have hP0 : L P (p1, p2) = false := by
      by_contra h
      have := L_support hP (by simpa using h)
      simp only at this
      omega
    have hQ0 : L Q (p1, p2) = false := by
      by_contra h
      have := L_support hQ (by simpa using h)
      simp only at this
      omega
    rw [h0, hP0, hQ0]
    decide

theorem mem_R {R : Set ℕ} (hR : R = {2, 3, 7} ∨ R = {2, 3, 7, 8}) {n : ℕ} (h8 : n ≠ 8) :
    n ∈ R ↔ (n == 2 || n == 3 || n == 7) = true := by
  rcases hR with rfl | rfl <;> simp [h8, or_assoc]

theorem mem_B {B : Set ℕ} (hB : B = {3, 7} ∨ B = {3, 7, 8}) {n : ℕ} (h8 : n ≠ 8) :
    n ∈ B ↔ (n == 3 || n == 7) = true := by
  rcases hB with rfl | rfl <;> simp [h8]

theorem step_eq {B R : Set ℕ} (hB : B = {3, 7} ∨ B = {3, 7, 8}) (hR : R = {2, 3, 7} ∨ R = {2, 3, 7, 8})
    {P Q : List (List ℕ)} (hP : marginOk P = true) (hQ : marginOk Q = true) (hPQ : stepOk P Q = true) :
    step B R (cells P) = cells Q := by
  have hconf : conf (cells P) = L P := by
    funext p
    unfold conf cells
    by_cases h : L P p = true <;> simp [h]
  ext x
  obtain ⟨h8, hn⟩ := step_cells hP hQ hPQ x
  unfold step
  rw [Set.mem_ofPred_eq, N_eq_count, hconf, mem_R hR h8, mem_B hB h8]
  simp only [cells, Set.mem_ofPred_eq, hn]
  cases L P x <;> simp [next]

theorem iterate_cells {B R : Set ℕ} (hB : B = {3, 7} ∨ B = {3, 7, 8}) (hR : R = {2, 3, 7} ∨ R = {2, 3, 7, 8}) :
    (step B R)^[1] (cells phase0) = cells phase1 ∧ (step B R)^[2] (cells phase0) = cells phase2 ∧
      (step B R)^[3] (cells phase0) = cells phase3 ∧ (step B R)^[4] (cells phase0) = cells phase4 ∧
      (step B R)^[5] (cells phase0) = cells phase5 := by
  have e1 := step_eq hB hR margin0 margin1 step01
  have e2 := step_eq hB hR margin1 margin2 step12
  have e3 := step_eq hB hR margin2 margin3 step23
  have e4 := step_eq hB hR margin3 margin4 step34
  have e5 := step_eq hB hR margin4 margin5 step45
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, e1, e2, e3, e4, e5]

/-! ### The translation -/

theorem L_shift {P Q : List (List ℕ)} (hP : marginOk P = true) (hQ : marginOk Q = true)
    (h : shiftOk P Q = true) (p : Cell) : L Q p = L P (p.1 + 1, p.2) := by
  obtain ⟨p1, p2⟩ := p
  show L Q (p1, p2) = L P (p1 + 1, p2)
  by_cases hin : 0 ≤ p1 ∧ p1 ≤ 44 ∧ 0 ≤ p2 ∧ p2 ≤ 18
  · lift p1 to ℕ using hin.1
    lift p2 to ℕ using hin.2.2.1
    simp only [shiftOk, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    have := h p1 (by omega) p2 (by omega)
    rw [L_cast, show ((p1 : ℤ) + 1) = ((p1 + 1 : ℕ) : ℤ) by omega, L_cast]
    exact this
  · have h1 : L Q (p1, p2) = false := by
      by_contra h'
      have := L_support hQ (by simpa using h')
      simp only at this
      omega
    have h2 : L P (p1 + 1, p2) = false := by
      by_contra h'
      have := L_support hP (by simpa using h')
      simp only at this
      omega
    rw [h1, h2]

theorem cells5 : cells phase5 = shift (-1, 0) (cells phase0) := by
  ext p
  have e : p - ((-1 : ℤ), (0 : ℤ)) = (p.1 + 1, p.2) := Prod.ext (by simp) (by simp)
  simp only [cells, shift, Set.mem_ofPred_eq, e]
  rw [L_shift margin0 margin5 shift05 p]

/-! ### Counting the live cells -/

/-- The live entries of a grid, as pairs of natural numbers. -/
def gridFinset (P : List (List ℕ)) : Finset (ℕ × ℕ) :=
  (Finset.range 45 ×ˢ Finset.range 19).filter fun q => bit P q.1 q.2 = true

theorem cells_eq_image (P : List (List ℕ)) :
    cells P = ((gridFinset P).image fun q : ℕ × ℕ => ((q.1 : ℤ), (q.2 : ℤ)) : Set Cell) := by
  ext ⟨x, y⟩
  simp only [cells, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · intro h
    have h0 := L_nonneg h
    simp only at h0
    lift x to ℕ using h0.1
    lift y to ℕ using h0.2
    rw [L_cast] at h
    obtain ⟨hx, hy⟩ := bit_lt h
    exact ⟨(x, y), by simp [gridFinset, hx, hy, h], rfl⟩
  · rintro ⟨⟨r, c⟩, hq, he⟩
    simp only [gridFinset, Finset.mem_filter] at hq
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [L_cast]
    exact hq.2

theorem ncard_cells (P : List (List ℕ)) : (cells P).ncard = (gridFinset P).card := by
  rw [cells_eq_image, Set.ncard_coe_finset, Finset.card_image_of_injective]
  intro a b h
  simp only [Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

theorem card0 : (gridFinset phase0).card = 177 := by decide +kernel
theorem card1 : (gridFinset phase1).card = 186 := by decide +kernel
theorem card2 : (gridFinset phase2).card = 194 := by decide +kernel
theorem card3 : (gridFinset phase3).card = 184 := by decide +kernel
theorem card4 : (gridFinset phase4).card = 180 := by decide +kernel

theorem shift_eq_image (v : Cell) (S : Set Cell) : shift v S = (fun x => x + v) '' S := by
  ext x
  constructor
  · intro h
    exact ⟨x - v, h, sub_add_cancel x v⟩
  · rintro ⟨y, hy, rfl⟩
    show y + v - v ∈ S
    rwa [add_sub_cancel_right]

theorem ncard_shift (v : Cell) (S : Set Cell) : (shift v S).ncard = S.ncard := by
  rw [shift_eq_image]
  exact Set.ncard_image_of_injective S (add_left_injective v)

/-! ### The statements of `Challenge.lean` -/

theorem c5_spaceship (B R : Set ℕ) (hB : B = {3, 7} ∨ B = {3, 7, 8}) (hR : R = {2, 3, 7} ∨ R = {2, 3, 7, 8}) :
    ∃ S : Set Cell, S.Finite ∧ S.ncard = 177 ∧ (step B R)^[5] S = shift (-1, 0) S ∧
      ∀ k, 0 < k → k < 5 → ∀ v : Cell, (step B R)^[k] S ≠ shift v S := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := iterate_cells hB hR
  have n0 : (cells phase0).ncard = 177 := by rw [ncard_cells, card0]
  refine ⟨cells phase0, ?_, n0, by rw [e5, cells5], ?_⟩
  · rw [cells_eq_image]
    exact Finset.finite_toSet _
  · intro k hk0 hk5 v h
    have := congrArg Set.ncard h
    rw [ncard_shift, n0] at this
    interval_cases k
    · rw [e1, ncard_cells, card1] at this
      omega
    · rw [e2, ncard_cells, card2] at this
      omega
    · rw [e3, ncard_cells, card3] at this
      omega
    · rw [e4, ncard_cells, card4] at this
      omega

theorem b37s2378_c5_spaceship :
    ∃ S : Set Cell, S.Finite ∧ S.ncard = 177 ∧ (step {3, 7} {2, 3, 7, 8})^[5] S = shift (-1, 0) S ∧
      ∀ k, 0 < k → k < 5 → ∀ v : Cell, (step {3, 7} {2, 3, 7, 8})^[k] S ≠ shift v S :=
  c5_spaceship _ _ (Or.inl rfl) (Or.inr rfl)

end C5Spaceship
