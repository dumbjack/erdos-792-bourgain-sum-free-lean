/-
Copyright 2026 The Formal Conjectures Authors.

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

@[expose] public section

open scoped Pointwise

/--
A set $A$ is said to be sum-free if the sumset $A + A$ is disjoint from $A$, i.e.
if the equation $a + b = c$ has no solution with $a, b, c \in A$.
-/
def IsSumFree {M : Type*} [Add M] (S : Set M) : Prop := Disjoint (S + S) S

namespace Erdos792

section BourgainProof

open MeasureTheory intervalIntegral

/-- Indicator of `[1/3, 2/3)` applied to the fractional part, shifted by `-1/3`. -/
private noncomputable def f (t : ℝ) : ℝ :=
  (if 1 / 3 ≤ Int.fract t ∧ Int.fract t < 2 / 3 then (1 : ℝ) else 0) - 1 / 3

/-- Sum of `f(a * x)` over a finite set of natural numbers `A`. -/
private noncomputable def fA (A : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ a ∈ A, f ((a : ℝ) * x)

/-- The slice of `A` whose dilates by `x` land in `[1/3, 2/3) mod 1`. -/
private noncomputable def slice (A : Finset ℕ) (x : ℝ) : Finset ℕ :=
  letI := Classical.decPred (fun a : ℕ => 1 / 3 ≤ Int.fract ((a : ℝ) * x) ∧ Int.fract ((a : ℝ) * x) < 2 / 3)
  A.filter (fun a => 1 / 3 ≤ Int.fract ((a : ℝ) * x) ∧ Int.fract ((a : ℝ) * x) < 2 / 3)

/-- The Dirichlet character mod 3: `1` if `n ≡ 1`, `-1` if `n ≡ 2`, `0` if `n ≡ 0 (mod 3)`. -/
private def chi (n : ℕ) : ℝ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- Cosine weight coefficient `c(a, m) = χ(m/a) / (m/a)` if `a ∣ m`, else `0`. -/
private noncomputable def coeff (a m : ℕ) : ℝ :=
  if a ∣ m then chi (m / a) / ((m / a : ℕ) : ℝ) else 0

private lemma isSumFree_iff_aux {M : Type*} [Add M] {S : Set M} :
    IsSumFree S ↔ ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S := by
  simp only [IsSumFree, Set.disjoint_left, Set.mem_add]
  constructor
  · intro h x hx y hy hxy
    exact h ⟨x, hx, y, hy, rfl⟩ hxy
  · rintro h _ ⟨x, hx, y, hy, rfl⟩ hxy
    exact h x hx y hy hxy

private lemma isSumFree_slice_int (A : Finset ℕ) (x : ℝ) :
    IsSumFree (((slice A x).image (fun a : ℕ => (a : ℤ)) : Finset ℤ) : Set ℤ) := by
  rw [isSumFree_iff_aux]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_image, slice, Finset.mem_filter] at ha hb hab
  rcases ha with ⟨a', ⟨_, ha1, ha2⟩, rfl⟩
  rcases hb with ⟨b', ⟨_, hb1, hb2⟩, rfl⟩
  rcases hab with ⟨c', ⟨_, hc1, hc2⟩, hc_eq⟩
  have hc_nat : a' + b' = c' := by omega
  have hsum : ((a' : ℝ) * x) + ((b' : ℝ) * x) = (c' : ℝ) * x := by
    rw [← hc_nat]; push_cast; ring
  have hfa : Int.fract ((a' : ℝ) * x) = (a' : ℝ) * x - ⌊(a' : ℝ) * x⌋ := rfl
  have hfb : Int.fract ((b' : ℝ) * x) = (b' : ℝ) * x - ⌊(b' : ℝ) * x⌋ := rfl
  have hfc : Int.fract ((c' : ℝ) * x) = (c' : ℝ) * x - ⌊(c' : ℝ) * x⌋ := rfl
  have hint : Int.fract ((a' : ℝ) * x) + Int.fract ((b' : ℝ) * x) - Int.fract ((c' : ℝ) * x) =
      ((⌊(c' : ℝ) * x⌋ - ⌊(a' : ℝ) * x⌋ - ⌊(b' : ℝ) * x⌋ : ℤ) : ℝ) := by
    rw [hfa, hfb, hfc]; push_cast; linarith
  set k : ℤ := ⌊(c' : ℝ) * x⌋ - ⌊(a' : ℝ) * x⌋ - ⌊(b' : ℝ) * x⌋
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : (k : ℝ) < 1 := by linarith
  have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
  have hk1' : k < 1 := by exact_mod_cast hk1
  omega

private lemma slice_subset (A : Finset ℕ) (x : ℝ) : slice A x ⊆ A := by
  intro a ha
  simp only [slice, Finset.mem_filter] at ha
  exact ha.1

private lemma fA_eq (A : Finset ℕ) (x : ℝ) :
    fA A x = ((slice A x).card : ℝ) - (A.card : ℝ) / 3 := by
  classical
  simp only [fA, f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_boole, slice]
  have hcard : ({a ∈ A | 1 / 3 ≤ Int.fract ((a : ℝ) * x) ∧ Int.fract ((a : ℝ) * x) < 2 / 3} : Finset ℕ).card =
      ({a ∈ A | 1 / 3 ≤ Int.fract (x * (a : ℝ)) ∧ Int.fract (x * (a : ℝ)) < 2 / 3} : Finset ℕ).card := by
    congr 1; ext a; simp [mul_comm]
  rw [hcard]; ring

private lemma f_add_int (t : ℝ) (k : ℤ) : f (t + k) = f t := by
  simp only [f, Int.fract_add_intCast]

private lemma f_period_one (t : ℝ) : f (t + 1) = f t := by
  simpa using f_add_int t 1

private lemma f_eq_two_thirds {t : ℝ} (h1 : 1 / 3 ≤ Int.fract t) (h2 : Int.fract t < 2 / 3) :
    f t = 2 / 3 := by
  simp only [f, h1, h2, and_self, ↓reduceIte]; ring

private lemma f_eq_neg_third {t : ℝ} (h : Int.fract t < 1 / 3 ∨ 2 / 3 ≤ Int.fract t) :
    f t = -1 / 3 := by
  have hn : ¬ (1 / 3 ≤ Int.fract t ∧ Int.fract t < 2 / 3) := by
    rcases h with h | h <;> intro ⟨h1, h2⟩ <;> linarith
  simp only [f, hn, ↓reduceIte]; ring

private lemma f_shift_third_sum (t : ℝ) :
    f t + f (t + 1 / 3) + f (t + 2 / 3) = 0 := by
  have h0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have h1 : Int.fract t < 1 := Int.fract_lt_one t
  have hf1 : Int.fract (t + 1 / 3) =
      if Int.fract t < 2 / 3 then Int.fract t + 1 / 3 else Int.fract t - 2 / 3 := by
    split_ifs with h
    · have hEq : t + 1 / 3 = (Int.fract t + 1 / 3) + ⌊t⌋ := by rw [Int.fract]; ring
      rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    · have hEq : t + 1 / 3 = (Int.fract t - 2 / 3) + (⌊t⌋ + 1 : ℤ) := by
        rw [Int.fract]; push_cast; ring
      rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  have hf2 : Int.fract (t + 2 / 3) =
      if Int.fract t < 1 / 3 then Int.fract t + 2 / 3 else Int.fract t - 1 / 3 := by
    split_ifs with h
    · have hEq : t + 2 / 3 = (Int.fract t + 2 / 3) + ⌊t⌋ := by rw [Int.fract]; ring
      rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    · have hEq : t + 2 / 3 = (Int.fract t - 1 / 3) + (⌊t⌋ + 1 : ℤ) := by
        rw [Int.fract]; push_cast; ring
      rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  by_cases hlt1 : Int.fract t < 1 / 3
  · have hlt2 : Int.fract t < 2 / 3 := by linarith
    simp only [hlt1, hlt2, ↓reduceIte] at hf1 hf2
    rw [f_eq_neg_third (Or.inl hlt1),
      f_eq_two_thirds (by rw [hf1]; linarith) (by rw [hf1]; linarith),
      f_eq_neg_third (Or.inr (by rw [hf2]; linarith))]
    ring
  · by_cases hlt2 : Int.fract t < 2 / 3
    · simp only [hlt1, hlt2, ↓reduceIte] at hf1 hf2
      rw [f_eq_two_thirds (by linarith) hlt2,
        f_eq_neg_third (Or.inr (by rw [hf1]; linarith)),
        f_eq_neg_third (Or.inl (by rw [hf2]; linarith))]
      ring
    · simp only [hlt1, hlt2, ↓reduceIte] at hf1 hf2
      rw [f_eq_neg_third (Or.inr (by linarith)),
        f_eq_neg_third (Or.inl (by rw [hf1]; linarith)),
        f_eq_two_thirds (by rw [hf2]; linarith) (by rw [hf2]; linarith)]
      ring

private lemma f_mul_third_sum {a : ℕ} (ha : ¬ 3 ∣ a) (x : ℝ) :
    f ((a : ℝ) * x) + f ((a : ℝ) * (x + 1 / 3)) + f ((a : ℝ) * (x + 2 / 3)) = 0 := by
  have hmod : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · have hq : a = 3 * (a / 3) + 1 := by omega
    have hA : (a : ℝ) * (x + 1 / 3) = (a : ℝ) * x + 1 / 3 + ((a / 3 : ℕ) : ℤ) := by
      have : (a : ℝ) = 3 * (a / 3 : ℕ) + 1 := by exact_mod_cast hq
      rw [Int.cast_natCast, this]; ring
    have hB : (a : ℝ) * (x + 2 / 3) = (a : ℝ) * x + 2 / 3 + ((2 * (a / 3) : ℕ) : ℤ) := by
      have : (a : ℝ) = 3 * (a / 3 : ℕ) + 1 := by exact_mod_cast hq
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, this]; ring
    rw [hA, hB, f_add_int, f_add_int]
    exact f_shift_third_sum ((a : ℝ) * x)
  · have hq : a = 3 * (a / 3) + 2 := by omega
    have hA : (a : ℝ) * (x + 1 / 3) = (a : ℝ) * x + 2 / 3 + ((a / 3 : ℕ) : ℤ) := by
      have : (a : ℝ) = 3 * (a / 3 : ℕ) + 2 := by exact_mod_cast hq
      rw [Int.cast_natCast, this]; ring
    have hB : (a : ℝ) * (x + 2 / 3) = (a : ℝ) * x + 1 / 3 + ((2 * (a / 3) + 1 : ℕ) : ℤ) := by
      have : (a : ℝ) = 3 * (a / 3 : ℕ) + 2 := by exact_mod_cast hq
      rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, this]; ring
    rw [hA, hB, f_add_int, f_add_int]
    linarith [f_shift_third_sum ((a : ℝ) * x)]

private lemma f_mul_third_eq {a : ℕ} (ha : 3 ∣ a) (x : ℝ) (j : ℕ) :
    f ((a : ℝ) * (x + (j : ℝ) / 3)) = f ((a : ℝ) * x) := by
  rcases ha with ⟨q, rfl⟩
  have hEq : ((3 * q : ℕ) : ℝ) * (x + (j : ℝ) / 3) = ((3 * q : ℕ) : ℝ) * x + ((q * j : ℕ) : ℤ) := by
    push_cast; ring
  rw [hEq, f_add_int]

/-- Lemma 2 (Shakan 2022): Averaging `fA A` over `x, x+1/3, x+2/3` yields `fA A1 x`. -/
private lemma fA_third_sum (A : Finset ℕ) (x : ℝ) :
    fA A x + fA A (x + 1 / 3) + fA A (x + 2 / 3) =
      3 * fA (A.filter (fun a => 3 ∣ a)) x := by
  have hsplit : ∀ y, fA A y =
      fA (A.filter (fun a => 3 ∣ a)) y + fA (A.filter (fun a => ¬ 3 ∣ a)) y := by
    intro y
    simp only [fA]
    exact (Finset.sum_filter_add_sum_filter_not A (fun a => 3 ∣ a) _).symm
  rw [hsplit x, hsplit (x + 1 / 3), hsplit (x + 2 / 3)]
  have h1 : fA (A.filter (fun a => 3 ∣ a)) (x + 1 / 3) = fA (A.filter (fun a => 3 ∣ a)) x := by
    apply Finset.sum_congr rfl
    intro a ha
    have h3 : 3 ∣ a := (Finset.mem_filter.mp ha).2
    simpa using f_mul_third_eq h3 x 1
  have h2 : fA (A.filter (fun a => 3 ∣ a)) (x + 2 / 3) = fA (A.filter (fun a => 3 ∣ a)) x := by
    apply Finset.sum_congr rfl
    intro a ha
    have h3 : 3 ∣ a := (Finset.mem_filter.mp ha).2
    simpa using f_mul_third_eq h3 x 2
  have h0 : fA (A.filter (fun a => ¬ 3 ∣ a)) x +
      fA (A.filter (fun a => ¬ 3 ∣ a)) (x + 1 / 3) +
      fA (A.filter (fun a => ¬ 3 ∣ a)) (x + 2 / 3) = 0 := by
    simp only [fA, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun a ha => f_mul_third_sum (Finset.mem_filter.mp ha).2 x
  linarith

/-- Lemma 1 (Shakan 2022): Pigeonhole on residues mod 3 of `A0`. -/
private lemma lemma1_pigeonhole (A : Finset ℕ) :
    ∃ x : ℝ, ((A.filter (fun a => ¬ 3 ∣ a)).card : ℝ) / 6 -
      ((A.filter (fun a => 3 ∣ a)).card : ℝ) / 3 ≤ fA A x := by
  set A0 := A.filter (fun a => ¬ 3 ∣ a)
  set A1 := A.filter (fun a => 3 ∣ a)
  set B1 := A0.filter (fun a => a % 3 = 1)
  set B2 := A0.filter (fun a => a % 3 = 2)
  have hB : B1.card + B2.card = A0.card := by
    have hdisj : Disjoint B1 B2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext a
    simp only [Finset.mem_union, B1, B2, A0, Finset.mem_filter, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro (⟨⟨ha, h0⟩, _⟩ | ⟨⟨ha, h0⟩, _⟩) <;> exact ⟨ha, h0⟩
    · rintro ⟨ha, h0⟩
      have : a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases this with h | h
      · exact Or.inl ⟨⟨ha, h0⟩, h⟩
      · exact Or.inr ⟨⟨ha, h0⟩, h⟩
  have hA : A0.card + A1.card = A.card := by
    simpa [A0, A1, add_comm] using Finset.card_filter_add_card_filter_not (s := A) (p := fun a => 3 ∣ a)
  by_cases h12 : B2.card ≤ B1.card
  · refine ⟨1 / 3, ?_⟩
    rw [fA_eq]
    have hsub : B1 ⊆ slice A (1 / 3) := by
      intro a ha
      simp only [B1, A0, Finset.mem_filter] at ha
      simp only [slice, Finset.mem_filter]
      refine ⟨ha.1.1, ?_⟩
      have hq : a = 3 * (a / 3) + 1 := by omega
      have hEq : (a : ℝ) * (1 / 3) = (1 / 3 : ℝ) + ((a / 3 : ℕ) : ℤ) := by
        have : (a : ℝ) = 3 * (a / 3 : ℕ) + 1 := by exact_mod_cast hq
        rw [Int.cast_natCast, this]; ring
      rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
      constructor <;> norm_num
    have hcard : B1.card ≤ (slice A (1 / 3)).card := Finset.card_le_card hsub
    have hcardR : (B1.card : ℝ) ≤ ((slice A (1 / 3)).card : ℝ) := by exact_mod_cast hcard
    have hB_R : (B1.card : ℝ) + (B2.card : ℝ) = (A0.card : ℝ) := by exact_mod_cast hB
    have h12_R : (B2.card : ℝ) ≤ (B1.card : ℝ) := by exact_mod_cast h12
    have hA_R : (A0.card : ℝ) + (A1.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hA
    linarith
  · refine ⟨2 / 3, ?_⟩
    rw [fA_eq]
    have hsub : B2 ⊆ slice A (2 / 3) := by
      intro a ha
      simp only [B2, A0, Finset.mem_filter] at ha
      simp only [slice, Finset.mem_filter]
      refine ⟨ha.1.1, ?_⟩
      have hq : a = 3 * (a / 3) + 2 := by omega
      have hEq : (a : ℝ) * (2 / 3) = (1 / 3 : ℝ) + ((2 * (a / 3) + 1 : ℕ) : ℤ) := by
        have : (a : ℝ) = 3 * (a / 3 : ℕ) + 2 := by exact_mod_cast hq
        rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, this]; ring
      rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
      constructor <;> norm_num
    have hcard : B2.card ≤ (slice A (2 / 3)).card := Finset.card_le_card hsub
    have hcardR : (B2.card : ℝ) ≤ ((slice A (2 / 3)).card : ℝ) := by exact_mod_cast hcard
    have hB_R : (B1.card : ℝ) + (B2.card : ℝ) = (A0.card : ℝ) := by exact_mod_cast hB
    have h12_R : (B1.card : ℝ) ≤ (B2.card : ℝ) := by exact_mod_cast (le_of_not_ge h12)
    have hA_R : (A0.card : ℝ) + (A1.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hA
    linarith

/-- Elementary 2-element lemma: for coprime `0 < a < b` with `(a, b) ≠ (1, 2)`,
there exists `x` with both `{ax}, {bx} ∈ [1/3, 2/3)`. -/
private lemma two_elem_both_in_slice {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hne : ¬ (a = 1 ∧ b = 2)) :
    ∃ x : ℝ, (1 / 3 ≤ Int.fract ((a : ℝ) * x) ∧ Int.fract ((a : ℝ) * x) < 2 / 3) ∧
      (1 / 3 ≤ Int.fract ((b : ℝ) * x) ∧ Int.fract ((b : ℝ) * x) < 2 / 3) := by
  -- Helper: if `u` is odd and `v ≥ 4` is even with `Coprime u v`, find `x`
  have odd_even_ge4 : ∀ u v : ℕ, u % 2 = 1 → v % 2 = 0 → 4 ≤ v → Nat.Coprime u v →
      ∃ x : ℝ, (1 / 3 ≤ Int.fract ((u : ℝ) * x) ∧ Int.fract ((u : ℝ) * x) < 2 / 3) ∧
        (1 / 3 ≤ Int.fract ((v : ℝ) * x) ∧ Int.fract ((v : ℝ) * x) < 2 / 3) := by
    intro u v hu hv hv4 hcop_uv
    -- Pick an odd integer r with 2*v ≤ 3*r < 4*v
    have hr_ex : ∃ r : ℕ, r % 2 = 1 ∧ 2 * v ≤ 3 * r ∧ 3 * r < 4 * v := by
      set r0 := (2 * v + 2) / 3
      by_cases hodd : r0 % 2 = 1
      · exact ⟨r0, hodd, by omega, by omega⟩
      · exact ⟨r0 + 1, by omega, by omega, by omega⟩
    rcases hr_ex with ⟨r, hr_odd, hr1, hr2⟩
    have hcop_2v : Nat.Coprime u (2 * v) := by
      have : Nat.Coprime u 2 := by
        rw [Nat.coprime_comm]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      exact hcop_uv.mul_right this |>.symm |> fun h => by
        rw [mul_comm] at h; exact h.symm
    -- Solve u * t ≡ r (mod 2*v)
    let t : ℕ := (Nat.gcdA u (2 * v) * (r : ℤ) % (2 * v : ℤ)).toNat
    have h2v_pos : (0 : ℤ) < 2 * v := by omega
    have ht_eq : (u : ℤ) * (t : ℤ) % (2 * v : ℤ) = (r : ℤ) % (2 * v : ℤ) := by
      have hbez : (u : ℤ) * Nat.gcdA u (2 * v) + (2 * v : ℤ) * Nat.gcdB u (2 * v) = 1 := by
        have := Nat.gcd_eq_gcd_ab u (2 * v)
        rw [hcop_2v.gcd_eq_one] at this
        push_cast at this
        linarith
      have ht_nonneg : 0 ≤ Nat.gcdA u (2 * v) * (r : ℤ) % (2 * v : ℤ) :=
        Int.emod_nonneg _ (ne_of_gt h2v_pos)
      have ht_cast : (t : ℤ) = Nat.gcdA u (2 * v) * (r : ℤ) % (2 * v : ℤ) :=
        Int.toNat_of_nonneg ht_nonneg
      rw [ht_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have hkey : (u : ℤ) * (Nat.gcdA u (2 * v) * (r : ℤ)) =
          (r : ℤ) + (2 * v : ℤ) * (-(Nat.gcdB u (2 * v) * (r : ℤ))) := by
        linear_combination (r : ℤ) * hbez
      rw [hkey, Int.add_mul_emod_self_left]
    have hr_lt : r < 2 * v := by omega
    have hr_mod : (r : ℤ) % (2 * v : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr_lt)
    rw [hr_mod] at ht_eq
    have ht_odd : t % 2 = 1 := by
      have h2dvd : (2 : ℤ) ∣ (u : ℤ) * (t : ℤ) - (r : ℤ) := by
        have hdv : (2 * v : ℤ) ∣ (u : ℤ) * (t : ℤ) - (r : ℤ) := by
          rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, ht_eq, hr_mod, sub_self, Int.zero_emod]
        exact dvd_trans ⟨(v : ℤ), by ring⟩ hdv
      rcases h2dvd with ⟨k, hk⟩
      have hut : ((u * t : ℕ) : ℤ) = (r : ℤ) + 2 * k := by push_cast; linarith
      have hmod2 : (u * t) % 2 = 1 := by
        have h1 : ((u * t : ℕ) : ℤ) % 2 = 1 := by omega
        exact_mod_cast h1
      have : (u % 2) * (t % 2) % 2 = 1 := by rwa [← Nat.mul_mod]
      rw [hu, one_mul] at this
      omega
    refine ⟨(t : ℝ) / (2 * (v : ℝ)), ?_, ?_⟩
    · -- {u * t / (2v)} = r / (2v) ∈ [1/3, 2/3)
      have hdiv : ((u : ℤ) * (t : ℤ)) = (2 * v : ℤ) * ((u : ℤ) * (t : ℤ) / (2 * v : ℤ)) + (r : ℤ) := by
        have := Int.mul_ediv_add_emod ((u : ℤ) * (t : ℤ)) (2 * v : ℤ)
        linarith
      have hv_ne : (2 * (v : ℝ)) ≠ 0 := by positivity
      have hux : (u : ℝ) * ((t : ℝ) / (2 * (v : ℝ))) =
          (r : ℝ) / (2 * (v : ℝ)) + (((u : ℤ) * (t : ℤ) / (2 * v : ℤ)) : ℤ) := by
        have hdivR : (u : ℝ) * (t : ℝ) =
            (2 * (v : ℝ)) * (((u : ℤ) * (t : ℤ) / (2 * v : ℤ) : ℤ) : ℝ) + (r : ℝ) := by
          exact_mod_cast hdiv
        field_simp [hv_ne]
        linarith
      rw [hux, Int.fract_add_intCast, Int.fract_eq_self.mpr]
      · constructor
        · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have : (2 * v : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hr1
          linarith
        · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have : 3 * (r : ℝ) < 4 * (v : ℝ) := by exact_mod_cast hr2
          linarith
      · constructor
        · positivity
        · rw [div_lt_one (by positivity)]
          exact_mod_cast hr_lt
    · -- {v * t / (2v)} = {t / 2} = 1/2
      have hq : t = 2 * (t / 2) + 1 := by omega
      have hv_ne : (v : ℝ) ≠ 0 := by positivity
      have hvx : (v : ℝ) * ((t : ℝ) / (2 * (v : ℝ))) = (1 / 2 : ℝ) + ((t / 2 : ℕ) : ℤ) := by
        have htR : (t : ℝ) = 2 * (t / 2 : ℕ) + 1 := by exact_mod_cast hq
        rw [Int.cast_natCast]
        field_simp [hv_ne]
        linarith
      rw [hvx, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
      constructor <;> norm_num
  -- Now split on parities of a and b
  by_cases ha_odd : a % 2 = 1
  · by_cases hb_odd : b % 2 = 1
    · -- Both odd: x = 1/2
      refine ⟨1 / 2, ?_, ?_⟩
      · have hq : a = 2 * (a / 2) + 1 := by omega
        have hEq : (a : ℝ) * (1 / 2) = (1 / 2 : ℝ) + ((a / 2 : ℕ) : ℤ) := by
          have : (a : ℝ) = 2 * (a / 2 : ℕ) + 1 := by exact_mod_cast hq
          rw [Int.cast_natCast, this]; ring
        rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
        constructor <;> norm_num
      · have hq : b = 2 * (b / 2) + 1 := by omega
        have hEq : (b : ℝ) * (1 / 2) = (1 / 2 : ℝ) + ((b / 2 : ℕ) : ℤ) := by
          have : (b : ℝ) = 2 * (b / 2 : ℕ) + 1 := by exact_mod_cast hq
          rw [Int.cast_natCast, this]; ring
        rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
        constructor <;> norm_num
    · -- a odd, b even; since a < b and (a,b) ≠ (1,2), we must have b ≥ 4
      have hb_even : b % 2 = 0 := by omega
      have hb4 : 4 ≤ b := by omega
      exact odd_even_ge4 a b ha_odd hb_even hb4 hcop
  · -- a even, so b must be odd (since coprime)
    have ha_even : a % 2 = 0 := by omega
    have hb_odd : b % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (by omega) (by omega)
      rw [hcop.gcd_eq_one] at h2
      omega
    by_cases ha4 : 4 ≤ a
    · obtain ⟨x, hx1, hx2⟩ := odd_even_ge4 b a hb_odd ha_even ha4 hcop.symm
      exact ⟨x, hx2, hx1⟩
    · -- a = 2, b ≥ 3 odd
      have ha2 : a = 2 := by omega
      subst ha2
      by_cases hb3 : b = 3
      · subst hb3
        refine ⟨1 / 6, ?_, ?_⟩
        · have hEq : ((2 : ℕ) : ℝ) * (1 / 6) = 1 / 3 := by norm_num
          rw [hEq, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
          constructor <;> norm_num
        · have hEq : ((3 : ℕ) : ℝ) * (1 / 6) = 1 / 2 := by norm_num
          rw [hEq, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
          constructor <;> norm_num
      · -- a = 2, b ≥ 5 odd: pick k = (b + 3) / 6 (or floor(b/6) + 1), set x = (k + 1/2) / b
        -- Check: we want 1/6 ≤ (k + 1/2)/b < 1/3, i.e., b ≤ 6k + 3 < 2b
        have hb5 : 5 ≤ b := by omega
        set k : ℕ := (b + 2) / 6
        have hk1 : b ≤ 6 * k + 3 := by omega
        have hk2 : 6 * k + 3 < 2 * b := by omega
        refine ⟨((k : ℝ) + 1 / 2) / (b : ℝ), ?_, ?_⟩
        · have h2x : ((2 : ℕ) : ℝ) * (((k : ℝ) + 1 / 2) / (b : ℝ)) = (2 * (k : ℝ) + 1) / (b : ℝ) := by
            push_cast; ring
          rw [h2x, Int.fract_eq_self.mpr]
          · constructor
            · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
              have : (b : ℝ) ≤ 6 * (k : ℝ) + 3 := by exact_mod_cast hk1
              linarith
            · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
              have : 6 * (k : ℝ) + 3 < 2 * (b : ℝ) := by exact_mod_cast hk2
              linarith
          · constructor
            · positivity
            · rw [div_lt_one (by positivity)]
              have : 6 * (k : ℝ) + 3 < 2 * (b : ℝ) := by exact_mod_cast hk2
              linarith
        · have hb_ne : (b : ℝ) ≠ 0 := by positivity
          have hbx : (b : ℝ) * (((k : ℝ) + 1 / 2) / (b : ℝ)) = (1 / 2 : ℝ) + (k : ℤ) := by
            field_simp [hb_ne]; push_cast; ring
          rw [hbx, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
          constructor <;> norm_num

/-! ### Elementary Trigonometric Integrals -/

private lemma sin_four_pi_div_three_sub_two_pi_div_three (n : ℕ) :
    Real.sin (4 * Real.pi * (n : ℝ) / 3) - Real.sin (2 * Real.pi * (n : ℝ) / 3) =
      -Real.sqrt 3 * chi n := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hq : n = 3 * (n / 3) := by omega
    have hnR : (n : ℝ) = 3 * (n / 3 : ℕ) := by exact_mod_cast hq
    have hA : 4 * Real.pi * (n : ℝ) / 3 = ((4 * (n / 3) : ℕ) : ℝ) * Real.pi := by
      rw [hnR]; push_cast; ring
    have hB : 2 * Real.pi * (n : ℝ) / 3 = ((2 * (n / 3) : ℕ) : ℝ) * Real.pi := by
      rw [hnR]; push_cast; ring
    rw [hA, hB, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
    simp [chi, h0]
  · have hq : n = 3 * (n / 3) + 1 := by omega
    have hnR : (n : ℝ) = 3 * (n / 3 : ℕ) + 1 := by exact_mod_cast hq
    have hA : 4 * Real.pi * (n : ℝ) / 3 = 4 * Real.pi / 3 + ((2 * (n / 3) : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hnR]; push_cast; ring
    have hB : 2 * Real.pi * (n : ℝ) / 3 = 2 * Real.pi / 3 + ((n / 3 : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hnR]; ring
    rw [hA, hB, Real.sin_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    have hs1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hs2 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_three]
    rw [hs1, hs2]
    simp only [chi, h1, ↓reduceIte]
    ring
  · have hq : n = 3 * (n / 3) + 2 := by omega
    have hnR : (n : ℝ) = 3 * (n / 3 : ℕ) + 2 := by exact_mod_cast hq
    have hA : 4 * Real.pi * (n : ℝ) / 3 = 2 * Real.pi / 3 + ((2 * (n / 3) + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hnR]; push_cast; ring
    have hB : 2 * Real.pi * (n : ℝ) / 3 = 4 * Real.pi / 3 + ((n / 3 : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hnR]; ring
    rw [hA, hB, Real.sin_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    have hs1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hs2 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_three]
    rw [hs1, hs2]
    simp only [chi, h2, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
    ring

private lemma ae_ne_point (c : ℝ) : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ≠ c := by
  rw [MeasureTheory.ae_iff]
  simp

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      simpa [Finset.sum_fn] using IntervalIntegrable.sum s fun j hj =>
        hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hfs, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma f_mul_eq_on_Ioo (a k : ℕ) (ha : 0 < a) :
    (∀ x ∈ Set.Ioo ((k : ℝ) / a) (((k : ℝ) + 1 / 3) / a), f ((a : ℝ) * x) = -1 / 3) ∧
    (∀ x ∈ Set.Ioo (((k : ℝ) + 1 / 3) / a) (((k : ℝ) + 2 / 3) / a), f ((a : ℝ) * x) = 2 / 3) ∧
    (∀ x ∈ Set.Ioo (((k : ℝ) + 2 / 3) / a) (((k : ℝ) + 1) / a), f ((a : ℝ) * x) = -1 / 3) := by
  have haR : (0 : ℝ) < a := by positivity
  have hfract : ∀ x, (k : ℝ) / a < x → x < ((k : ℝ) + 1) / a →
      Int.fract ((a : ℝ) * x) = (a : ℝ) * x - k := by
    intro x hx1 hx2
    have h1 : (k : ℝ) < (a : ℝ) * x := by
      have := (div_lt_iff₀ haR).mp hx1; linarith
    have h2 : (a : ℝ) * x < (k : ℝ) + 1 := by
      have := (lt_div_iff₀ haR).mp hx2; linarith
    have hEq : (a : ℝ) * x = ((a : ℝ) * x - k) + ((k : ℤ) : ℝ) := by simp
    conv_lhs => rw [hEq]
    rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  refine ⟨?_, ?_, ?_⟩
  · intro x ⟨hx1, hx2⟩
    have hf := hfract x hx1 (lt_trans hx2 (by rw [div_lt_div_iff_of_pos_right haR]; linarith))
    have hlt : (a : ℝ) * x < (k : ℝ) + 1 / 3 := by
      have := (lt_div_iff₀ haR).mp hx2; linarith
    exact f_eq_neg_third (Or.inl (by rw [hf]; linarith))
  · intro x ⟨hx1, hx2⟩
    have hf := hfract x (lt_trans (by rw [div_lt_div_iff_of_pos_right haR]; linarith) hx1)
      (lt_trans hx2 (by rw [div_lt_div_iff_of_pos_right haR]; linarith))
    have hge : (k : ℝ) + 1 / 3 < (a : ℝ) * x := by
      have := (div_lt_iff₀ haR).mp hx1; linarith
    have hlt : (a : ℝ) * x < (k : ℝ) + 2 / 3 := by
      have := (lt_div_iff₀ haR).mp hx2; linarith
    exact f_eq_two_thirds (by rw [hf]; linarith) (by rw [hf]; linarith)
  · intro x ⟨hx1, hx2⟩
    have hf := hfract x (lt_trans (by rw [div_lt_div_iff_of_pos_right haR]; linarith) hx1) hx2
    have hge : (k : ℝ) + 2 / 3 < (a : ℝ) * x := by
      have := (div_lt_iff₀ haR).mp hx1; linarith
    exact f_eq_neg_third (Or.inr (by rw [hf]; linarith))

private lemma intervalIntegrable_f_mul_cont {a : ℕ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : Continuous g) :
    IntervalIntegrable (fun x => g x * f ((a : ℝ) * x)) volume 0 1 := by
  have haR : (0 : ℝ) < a := by positivity
  have hsub : ∀ k : ℕ, IntervalIntegrable (fun x => g x * f ((a : ℝ) * x)) volume
      ((k : ℝ) / a) (((k + 1 : ℕ) : ℝ) / a) := by
    intro k
    have h123 := f_mul_eq_on_Ioo a k ha
    have hI1 : IntervalIntegrable (fun x => g x * f ((a : ℝ) * x)) volume
        ((k : ℝ) / a) (((k : ℝ) + 1 / 3) / a) := by
      refine (hg.mul (continuous_const (y := (-1 / 3 : ℝ)))).intervalIntegrable _ _ |>.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc,
        MeasureTheory.ae_restrict_of_ae (ae_ne_point (((k : ℝ) + 1 / 3) / a))] with x hx hne
      have hle : (k : ℝ) / a ≤ ((k : ℝ) + 1 / 3) / a := by
        rw [div_le_div_iff_of_pos_right haR]; linarith
      rw [Set.uIoc_of_le hle] at hx
      have hlt : x < ((k : ℝ) + 1 / 3) / a := lt_of_le_of_ne hx.2 hne
      simp only [Pi.mul_apply, h123.1 x ⟨hx.1, hlt⟩]
    have hI2 : IntervalIntegrable (fun x => g x * f ((a : ℝ) * x)) volume
        (((k : ℝ) + 1 / 3) / a) (((k : ℝ) + 2 / 3) / a) := by
      refine (hg.mul (continuous_const (y := (2 / 3 : ℝ)))).intervalIntegrable _ _ |>.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc,
        MeasureTheory.ae_restrict_of_ae (ae_ne_point (((k : ℝ) + 2 / 3) / a))] with x hx hne
      have hle : ((k : ℝ) + 1 / 3) / a ≤ ((k : ℝ) + 2 / 3) / a := by
        rw [div_le_div_iff_of_pos_right haR]; linarith
      rw [Set.uIoc_of_le hle] at hx
      have hlt : x < ((k : ℝ) + 2 / 3) / a := lt_of_le_of_ne hx.2 hne
      simp only [Pi.mul_apply, h123.2.1 x ⟨hx.1, hlt⟩]
    have hI3 : IntervalIntegrable (fun x => g x * f ((a : ℝ) * x)) volume
        (((k : ℝ) + 2 / 3) / a) (((k + 1 : ℕ) : ℝ) / a) := by
      refine (hg.mul (continuous_const (y := (-1 / 3 : ℝ)))).intervalIntegrable _ _ |>.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc,
        MeasureTheory.ae_restrict_of_ae (ae_ne_point (((k + 1 : ℕ) : ℝ) / a))] with x hx hne
      have hle : ((k : ℝ) + 2 / 3) / a ≤ ((k + 1 : ℕ) : ℝ) / a := by
        rw [div_le_div_iff_of_pos_right haR]; push_cast; linarith
      rw [Set.uIoc_of_le hle] at hx
      have hlt : x < ((k : ℝ) + 1) / a := by
        have := lt_of_le_of_ne hx.2 hne; push_cast at this; exact this
      simp only [Pi.mul_apply, h123.2.2 x ⟨hx.1, hlt⟩]
    exact (hI1.trans hI2).trans hI3
  have hind : ∀ m : ℕ, IntervalIntegrable (fun x => g x * f ((a : ℝ) * x)) volume 0 ((m : ℝ) / a) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => exact ih.trans (hsub m)
  simpa [div_self (ne_of_gt haR)] using hind a

private lemma integral_f_mul_cont {a : ℕ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x in (0 : ℝ)..1, g x * f ((a : ℝ) * x) =
      (∑ k ∈ Finset.range a, ∫ x in (((k : ℝ) + 1 / 3) / a)..(((k : ℝ) + 2 / 3) / a), g x) -
        (1 / 3 : ℝ) * ∫ x in (0 : ℝ)..1, g x := by
  have haR : (0 : ℝ) < a := by positivity
  have hsplit_k : ∀ k : ℕ,
      ∫ x in ((k : ℝ) / a)..(((k + 1 : ℕ) : ℝ) / a), g x * f ((a : ℝ) * x) =
        (∫ x in (((k : ℝ) + 1 / 3) / a)..(((k : ℝ) + 2 / 3) / a), g x) -
          (1 / 3 : ℝ) * ∫ x in ((k : ℝ) / a)..(((k + 1 : ℕ) : ℝ) / a), g x := by
    intro k
    have h123 := f_mul_eq_on_Ioo a k ha
    have hI1 : ∫ x in ((k : ℝ) / a)..(((k : ℝ) + 1 / 3) / a), g x * f ((a : ℝ) * x) =
        ∫ x in ((k : ℝ) / a)..(((k : ℝ) + 1 / 3) / a), g x * (-1 / 3) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_ne_point (((k : ℝ) + 1 / 3) / a)] with x hne hx
      have hle : (k : ℝ) / a ≤ ((k : ℝ) + 1 / 3) / a := by
        rw [div_le_div_iff_of_pos_right haR]; linarith
      rw [Set.uIoc_of_le hle] at hx
      rw [h123.1 x ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩]
    have hI2 : ∫ x in (((k : ℝ) + 1 / 3) / a)..(((k : ℝ) + 2 / 3) / a), g x * f ((a : ℝ) * x) =
        ∫ x in (((k : ℝ) + 1 / 3) / a)..(((k : ℝ) + 2 / 3) / a), g x * (2 / 3) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_ne_point (((k : ℝ) + 2 / 3) / a)] with x hne hx
      have hle : ((k : ℝ) + 1 / 3) / a ≤ ((k : ℝ) + 2 / 3) / a := by
        rw [div_le_div_iff_of_pos_right haR]; linarith
      rw [Set.uIoc_of_le hle] at hx
      rw [h123.2.1 x ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩]
    have hI3 : ∫ x in (((k : ℝ) + 2 / 3) / a)..(((k + 1 : ℕ) : ℝ) / a), g x * f ((a : ℝ) * x) =
        ∫ x in (((k : ℝ) + 2 / 3) / a)..(((k + 1 : ℕ) : ℝ) / a), g x * (-1 / 3) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_ne_point (((k + 1 : ℕ) : ℝ) / a)] with x hne hx
      have hle : ((k : ℝ) + 2 / 3) / a ≤ ((k + 1 : ℕ) : ℝ) / a := by
        rw [div_le_div_iff_of_pos_right haR]; push_cast; linarith
      rw [Set.uIoc_of_le hle] at hx
      have hlt : x < ((k : ℝ) + 1) / a := by
        have := lt_of_le_of_ne hx.2 hne; push_cast at this; exact this
      rw [h123.2.2 x ⟨hx.1, hlt⟩]
    have hint1 : IntervalIntegrable (fun x => g x * f ((a : ℝ) * x)) volume
        ((k : ℝ) / a) (((k : ℝ) + 1 / 3) / a) := by
      refine ((hg.mul (continuous_const (y := (-1 / 3 : ℝ)))).intervalIntegrable _ _).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc,
        MeasureTheory.ae_restrict_of_ae (ae_ne_point (((k : ℝ) + 1 / 3) / a))] with x hx hne
      have hle : (k : ℝ) / a ≤ ((k : ℝ) + 1 / 3) / a := by rw [div_le_div_iff_of_pos_right haR]; linarith
      rw [Set.uIoc_of_le hle] at hx
      simp only [Pi.mul_apply, h123.1 x ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩]
    have hint2 : IntervalIntegrable (fun x => g x * f ((a : ℝ) * x)) volume
        (((k : ℝ) + 1 / 3) / a) (((k : ℝ) + 2 / 3) / a) := by
      refine ((hg.mul (continuous_const (y := (2 / 3 : ℝ)))).intervalIntegrable _ _).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc,
        MeasureTheory.ae_restrict_of_ae (ae_ne_point (((k : ℝ) + 2 / 3) / a))] with x hx hne
      have hle : ((k : ℝ) + 1 / 3) / a ≤ ((k : ℝ) + 2 / 3) / a := by rw [div_le_div_iff_of_pos_right haR]; linarith
      rw [Set.uIoc_of_le hle] at hx
      simp only [Pi.mul_apply, h123.2.1 x ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩]
    have hint3 : IntervalIntegrable (fun x => g x * f ((a : ℝ) * x)) volume
        (((k : ℝ) + 2 / 3) / a) (((k + 1 : ℕ) : ℝ) / a) := by
      refine ((hg.mul (continuous_const (y := (-1 / 3 : ℝ)))).intervalIntegrable _ _).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc,
        MeasureTheory.ae_restrict_of_ae (ae_ne_point (((k + 1 : ℕ) : ℝ) / a))] with x hx hne
      have hle : ((k : ℝ) + 2 / 3) / a ≤ ((k + 1 : ℕ) : ℝ) / a := by
        rw [div_le_div_iff_of_pos_right haR]; push_cast; linarith
      rw [Set.uIoc_of_le hle] at hx
      have hlt : x < ((k : ℝ) + 1) / a := by
        have := lt_of_le_of_ne hx.2 hne; push_cast at this; exact this
      simp only [Pi.mul_apply, h123.2.2 x ⟨hx.1, hlt⟩]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      hI1, hI2, hI3,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const]
    have hg1 := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) ((k : ℝ) / a) (((k : ℝ) + 1 / 3) / a))
      (hg.intervalIntegrable (μ := volume) (((k : ℝ) + 1 / 3) / a) (((k : ℝ) + 2 / 3) / a))
    have hg2 := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) ((k : ℝ) / a) (((k : ℝ) + 2 / 3) / a))
      (hg.intervalIntegrable (μ := volume) (((k : ℝ) + 2 / 3) / a) (((k + 1 : ℕ) : ℝ) / a))
    linarith
  have hsum_f := intervalIntegral.sum_integral_adjacent_intervals (f := fun x => g x * f ((a : ℝ) * x))
    (a := fun k : ℕ => (k : ℝ) / a) (n := a) (fun k _ => by
      have h123 := f_mul_eq_on_Ioo a k ha
      exact (intervalIntegrable_f_mul_cont ha hg).mono_set (by
        rw [Set.uIcc_of_le (by rw [div_le_div_iff_of_pos_right haR]; push_cast; linarith),
          Set.uIcc_of_le (by norm_num)]
        intro x ⟨hx1, hx2⟩
        refine ⟨le_trans (by positivity) hx1, le_trans hx2 ?_⟩
        rw [div_le_one haR]; exact_mod_cast (by omega : k + 1 ≤ a)))
  have hsum_g := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
    (a := fun k : ℕ => (k : ℝ) / a) (n := a) (fun k _ => hg.intervalIntegrable (μ := volume) _ _)
  simp only [Nat.cast_zero, zero_div, div_self (ne_of_gt haR)] at hsum_f hsum_g
  rw [← hsum_f, ← hsum_g, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => hsplit_k k

private lemma integral_f_mul_one {a : ℕ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..1, f ((a : ℝ) * x) = 0 := by
  have haR : (0 : ℝ) < a := by positivity
  have h := integral_f_mul_cont ha (g := fun _ => (1 : ℝ)) continuous_const
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
  rw [h]
  have hsum : ∑ k ∈ Finset.range a, (((k : ℝ) + 2 / 3) / a - ((k : ℝ) + 1 / 3) / a) = 1 / 3 := by
    have hterm : ∀ k ∈ Finset.range a,
        (((k : ℝ) + 2 / 3) / a - ((k : ℝ) + 1 / 3) / a) = 1 / (3 * (a : ℝ)) := by
      intro k _; field_simp [ne_of_gt haR]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [ne_of_gt haR]
  linarith

private lemma integral_cos_two_pi_mul (m : ℕ) (hm : 0 < m) (u v : ℝ) :
    ∫ x in u..v, Real.cos (2 * Real.pi * (m : ℝ) * x) =
      (Real.sin (2 * Real.pi * (m : ℝ) * v) - Real.sin (2 * Real.pi * (m : ℝ) * u)) /
        (2 * Real.pi * (m : ℝ)) := by
  have hc : (2 * Real.pi * (m : ℝ)) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t => Real.sin (2 * Real.pi * (m : ℝ) * t) / (2 * Real.pi * (m : ℝ)))
        (Real.cos (2 * Real.pi * (m : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => 2 * Real.pi * (m : ℝ) * t) (2 * Real.pi * (m : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (m : ℝ))
    have h2 := (Real.hasDerivAt_sin (2 * Real.pi * (m : ℝ) * x)).comp x h1
    simpa [mul_div_cancel_right₀ _ hc] using h2.div_const (2 * Real.pi * (m : ℝ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable u v)]
  ring

private lemma integral_cos_two_pi_zero_one (m : ℕ) (hm : 0 < m) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * x) = 0 := by
  rw [integral_cos_two_pi_mul m hm 0 1]
  have h1 : 2 * Real.pi * (m : ℝ) * 1 = ((2 * m : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [h1, Real.sin_nat_mul_pi]
  simp

/-- Master integral formula: `∫₀¹ cos(2πmx) f(ax) dx = -(√3 / 2π) · coeff a m`. -/
private lemma integral_cos_mul_f {a m : ℕ} (ha : 0 < a) (hm : 0 < m) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * x) * f ((a : ℝ) * x) =
      -(Real.sqrt 3 / (2 * Real.pi)) * coeff a m := by
  have haR : (0 : ℝ) < a := by positivity
  have hmR : (0 : ℝ) < m := by positivity
  have hcont : Continuous (fun x => Real.cos (2 * Real.pi * (m : ℝ) * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [integral_f_mul_cont ha hcont, integral_cos_two_pi_zero_one m hm, mul_zero, sub_zero]
  have hterm : ∀ k ∈ Finset.range a,
      ∫ x in (((k : ℝ) + 1 / 3) / a)..(((k : ℝ) + 2 / 3) / a), Real.cos (2 * Real.pi * (m : ℝ) * x) =
        (Real.sin (2 * Real.pi * (m : ℝ) * (((k : ℝ) + 2 / 3) / a)) -
          Real.sin (2 * Real.pi * (m : ℝ) * (((k : ℝ) + 1 / 3) / a))) /
          (2 * Real.pi * (m : ℝ)) :=
    fun k _ => integral_cos_two_pi_mul m hm _ _
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  by_cases hdvd : a ∣ m
  · rcases hdvd with ⟨n, rfl⟩
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    have hdiv : a * n / a = n := Nat.mul_div_cancel_left n ha
    have hsum : ∀ k ∈ Finset.range a,
        Real.sin (2 * Real.pi * ((a * n : ℕ) : ℝ) * (((k : ℝ) + 2 / 3) / a)) -
        Real.sin (2 * Real.pi * ((a * n : ℕ) : ℝ) * (((k : ℝ) + 1 / 3) / a)) =
        -Real.sqrt 3 * chi n := by
      intro k _
      have hA : 2 * Real.pi * ((a * n : ℕ) : ℝ) * (((k : ℝ) + 2 / 3) / a) =
          4 * Real.pi * (n : ℝ) / 3 + ((n * k : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [ne_of_gt haR]; ring
      have hB : 2 * Real.pi * ((a * n : ℕ) : ℝ) * (((k : ℝ) + 1 / 3) / a) =
          2 * Real.pi * (n : ℝ) / 3 + ((n * k : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [ne_of_gt haR]; ring
      rw [hA, hB, Real.sin_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
      exact sin_four_pi_div_three_sub_two_pi_div_three n
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [coeff, dvd_mul_right, ↓reduceIte, hdiv]
    push_cast
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hnR : (n : ℝ) ≠ 0 := by positivity
    field_simp [ne_of_gt haR, hpi, hnR]
  · -- a ∤ m: geometric sum of roots of unity vanishes
    simp only [coeff, hdvd, ↓reduceIte, mul_zero]
    suffices h0 : ∑ k ∈ Finset.range a,
        (Real.sin (2 * Real.pi * (m : ℝ) * (((k : ℝ) + 2 / 3) / a)) -
         Real.sin (2 * Real.pi * (m : ℝ) * (((k : ℝ) + 1 / 3) / a))) = 0 by
      rw [h0, zero_div]
    -- Express each term as Complex.im (ζ^k * w) where ζ = exp(2πi m / a) ≠ 1, ζ^a = 1
    let ζ : ℂ := Complex.exp (2 * Real.pi * (m : ℝ) / (a : ℝ) * Complex.I)
    let w : ℂ := Complex.exp (4 * Real.pi * (m : ℝ) / (3 * (a : ℝ)) * Complex.I) -
      Complex.exp (2 * Real.pi * (m : ℝ) / (3 * (a : ℝ)) * Complex.I)
    have htermC : ∀ k : ℕ,
        Real.sin (2 * Real.pi * (m : ℝ) * (((k : ℝ) + 2 / 3) / a)) -
        Real.sin (2 * Real.pi * (m : ℝ) * (((k : ℝ) + 1 / 3) / a)) =
        (ζ ^ k * w).im := by
      intro k
      have hpow : ζ ^ k = Complex.exp ((2 * Real.pi * (m : ℝ) * (k : ℝ) / (a : ℝ)) * Complex.I) := by
        simp only [ζ, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hpow, mul_sub, ← Complex.exp_add, ← Complex.exp_add, Complex.sub_im]
      have h1 : (2 * Real.pi * (m : ℝ) * (k : ℝ) / (a : ℝ)) * Complex.I +
          4 * Real.pi * (m : ℝ) / (3 * (a : ℝ)) * Complex.I =
          ((2 * Real.pi * (m : ℝ) * (((k : ℝ) + 2 / 3) / a) : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [ne_of_gt haR]; ring
      have h2 : (2 * Real.pi * (m : ℝ) * (k : ℝ) / (a : ℝ)) * Complex.I +
          2 * Real.pi * (m : ℝ) / (3 * (a : ℝ)) * Complex.I =
          ((2 * Real.pi * (m : ℝ) * (((k : ℝ) + 1 / 3) / a) : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [ne_of_gt haR]
      rw [h1, h2, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
    simp_rw [htermC]
    rw [← Complex.im_sum, ← Finset.sum_mul]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hEq : (m : ℝ) / (a : ℝ) = (n : ℝ) := by
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
          exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
        have : ((m : ℝ) / (a : ℝ) : ℂ) = (n : ℂ) := by
          apply mul_right_cancel₀ hI
          apply mul_left_cancel₀ hpi
          have : (2 * Real.pi : ℂ) * (((m : ℝ) / (a : ℝ) : ℂ) * Complex.I) =
              2 * Real.pi * (m : ℝ) / (a : ℝ) * Complex.I := by ring
          rw [this, hn]; ring
        exact_mod_cast this
      have hn_nonneg : 0 ≤ n := by
        have : (0 : ℝ) ≤ (n : ℝ) := by rw [← hEq]; positivity
        exact_mod_cast this
      have hm_eq : m = a * n.toNat := by
        have h1 : (m : ℝ) = (a : ℝ) * (n : ℝ) := by
          rw [← hEq]; field_simp [ne_of_gt haR]
        have h2 : (n : ℝ) = (n.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hn_nonneg).symm
        rw [h2] at h1
        exact_mod_cast h1
      exact hdvd ⟨n.toNat, hm_eq⟩
    have hζ_pow : ζ ^ a = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      have : (a : ℂ) * (2 * Real.pi * (m : ℝ) / (a : ℝ) * Complex.I) = (m : ℤ) * (2 * Real.pi * Complex.I) := by
        have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt haR
        push_cast; field_simp [haC]
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, zero_mul, Complex.zero_im]

private lemma exists_gt_of_integral_gt {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hφ_int : ∫ x in (0 : ℝ)..1, φ x = 1) {c : ℝ}
    (hgt : c < ∫ x in (0 : ℝ)..1, φ x * fA A x) :
    ∃ x : ℝ, c < fA A x := by
  by_contra hle
  push Not at hle
  have hint_lhs : IntervalIntegrable (fun x => φ x * fA A x) volume 0 1 := by
    have : (fun x => φ x * fA A x) = fun x => ∑ a ∈ A, φ x * f ((a : ℝ) * x) := by
      ext x; simp [fA, Finset.mul_sum]
    rw [this]
    simpa [Finset.sum_fn] using IntervalIntegrable.sum A fun a ha => intervalIntegrable_f_mul_cont (hA a ha) hφ_cont
  have hint_rhs : IntervalIntegrable (fun x => c * φ x) volume 0 1 :=
    (continuous_const.mul hφ_cont).intervalIntegrable 0 1
  have hmono : ∫ x in (0 : ℝ)..1, φ x * fA A x ≤ ∫ x in (0 : ℝ)..1, c * φ x := by
    apply intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs
    intro x _
    nlinarith [hφ_nonneg x, hle x]
  rw [intervalIntegral.integral_const_mul, hφ_int, mul_one] at hmono
  linarith

private lemma exists_fA_gt_zero {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a) (hne : A.Nonempty) :
    ∃ x : ℝ, 0 < fA A x := by
  have hint_zero : ∫ x in (0 : ℝ)..1, fA A x = 0 := by
    simp only [fA]
    rw [intervalIntegral_finset_sum A (fun a x => f ((a : ℝ) * x)) 0 1 fun a ha => by
      simpa using intervalIntegrable_f_mul_cont (hA a ha) (g := fun _ => (1 : ℝ)) continuous_const]
    exact Finset.sum_eq_zero fun a ha => integral_f_mul_one (hA a ha)
  by_contra hle
  push Not at hle
  set M := A.max' hne
  have hM : 0 < M := hA M (Finset.max'_mem A hne)
  set ε : ℝ := 1 / (3 * (M : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hf_neg : ∀ x ∈ Set.Ioo (0 : ℝ) ε, fA A x = -(A.card : ℝ) / 3 := by
    intro x ⟨hx0, hxε⟩
    simp only [fA]
    have hterm : ∀ a ∈ A, f ((a : ℝ) * x) = -1 / 3 := by
      intro a ha
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast hA a ha
      have ha_le : (a : ℝ) ≤ M := by exact_mod_cast Finset.le_max' A a ha
      have hax0 : 0 < (a : ℝ) * x := mul_pos ha_pos hx0
      have hax1 : (a : ℝ) * x < 1 / 3 := by
        calc (a : ℝ) * x ≤ (M : ℝ) * x := by nlinarith
          _ < (M : ℝ) * ε := by nlinarith
          _ = 1 / 3 := by simp [ε]; field_simp [ne_of_gt (show (0 : ℝ) < M by positivity)]
      simp only [f, Int.fract_eq_self.mpr ⟨le_of_lt hax0, by linarith⟩]
      split_ifs <;> linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
  have hint_full : IntervalIntegrable (fA A) volume 0 1 := by
    have : fA A = fun x => ∑ a ∈ A, f ((a : ℝ) * x) := rfl
    rw [this]
    simpa [Finset.sum_fn] using IntervalIntegrable.sum A fun a ha => by
      simpa using intervalIntegrable_f_mul_cont (hA a ha) (g := fun _ => (1 : ℝ)) continuous_const
  have hint1 : IntervalIntegrable (fA A) volume 0 ε :=
    hint_full.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨le_of_lt hε_pos, hε_le⟩))
  have hint2 : IntervalIntegrable (fA A) volume ε 1 :=
    hint_full.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨le_of_lt hε_pos, hε_le⟩) Set.right_mem_uIcc)
  have hI1 : ∫ x in (0 : ℝ)..ε, fA A x = ε * (-(A.card : ℝ) / 3) := by
    have hcongr : ∫ x in (0 : ℝ)..ε, fA A x = ∫ _ in (0 : ℝ)..ε, (-(A.card : ℝ) / 3) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_ne_point ε] with x hne_ε hx
      rw [Set.uIoc_of_le (le_of_lt hε_pos)] at hx
      exact hf_neg x ⟨hx.1, lt_of_le_of_ne hx.2 hne_ε⟩
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hI2 : ∫ x in ε..1, fA A x ≤ 0 := by
    have := intervalIntegral.integral_mono_on hε_le hint2
      (continuous_const.intervalIntegrable ε 1) (fun x _ => hle x)
    simpa using this
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  rw [hint_zero, hI1] at hsplit
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hne.card_pos
  have hneg : ε * (-(A.card : ℝ) / 3) < 0 := by nlinarith
  linarith

private lemma sqrt3_div_two_pi_mul_five_fourths_gt_third :
    (1 / 3 : ℝ) < Real.sqrt 3 / (2 * Real.pi) * (5 / 4) := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [show Real.sqrt 3 / (2 * Real.pi) * (5 / 4) = 5 * Real.sqrt 3 / (8 * Real.pi) by ring]
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  have hsq : (8 * Real.pi) ^ 2 < (15 * Real.sqrt 3) ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [Real.sqrt_nonneg 3]

private lemma integral_fA_cos_kernel_prod {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a)
    {u v : ℕ} (hu : 0 < u) (huv : u < v) :
    ∫ x in (0 : ℝ)..1,
        ((1 - Real.cos (2 * Real.pi * (u : ℝ) * x)) * (1 - Real.cos (2 * Real.pi * (v : ℝ) * x))) *
          fA A x =
      Real.sqrt 3 / (2 * Real.pi) *
        ∑ a ∈ A, (coeff a u + coeff a v - coeff a (v - u) / 2 - coeff a (v + u) / 2) := by
  have hv : 0 < v := lt_trans hu huv
  have hvu : 0 < v - u := Nat.sub_pos_of_lt huv
  have hvu' : 0 < v + u := by omega
  have hexpand : ∀ x : ℝ,
      (1 - Real.cos (2 * Real.pi * (u : ℝ) * x)) * (1 - Real.cos (2 * Real.pi * (v : ℝ) * x)) =
        1 - Real.cos (2 * Real.pi * (u : ℝ) * x) - Real.cos (2 * Real.pi * (v : ℝ) * x) +
          (1 / 2) * Real.cos (2 * Real.pi * ((v - u : ℕ) : ℝ) * x) +
          (1 / 2) * Real.cos (2 * Real.pi * ((v + u : ℕ) : ℝ) * x) := by
    intro x
    have hsub : 2 * Real.pi * ((v - u : ℕ) : ℝ) * x =
        2 * Real.pi * (v : ℝ) * x - 2 * Real.pi * (u : ℝ) * x := by
      rw [Nat.cast_sub (le_of_lt huv)]; ring
    have hadd : 2 * Real.pi * ((v + u : ℕ) : ℝ) * x =
        2 * Real.pi * (v : ℝ) * x + 2 * Real.pi * (u : ℝ) * x := by
      push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hexpand]
  have hcont_c : ∀ m : ℕ, Continuous (fun x => Real.cos (2 * Real.pi * (m : ℝ) * x)) := fun m =>
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have h_sum_fn : ∀ x,
      (1 - Real.cos (2 * Real.pi * (u : ℝ) * x) - Real.cos (2 * Real.pi * (v : ℝ) * x) +
        1 / 2 * Real.cos (2 * Real.pi * ((v - u : ℕ) : ℝ) * x) +
        1 / 2 * Real.cos (2 * Real.pi * ((v + u : ℕ) : ℝ) * x)) * fA A x =
      ∑ a ∈ A, (1 - Real.cos (2 * Real.pi * (u : ℝ) * x) - Real.cos (2 * Real.pi * (v : ℝ) * x) +
        1 / 2 * Real.cos (2 * Real.pi * ((v - u : ℕ) : ℝ) * x) +
        1 / 2 * Real.cos (2 * Real.pi * ((v + u : ℕ) : ℝ) * x)) * f ((a : ℝ) * x) := by
    intro x; simp [fA, Finset.mul_sum]
  simp_rw [h_sum_fn]
  have hcont_phi : Continuous (fun x =>
      1 - Real.cos (2 * Real.pi * (u : ℝ) * x) - Real.cos (2 * Real.pi * (v : ℝ) * x) +
        1 / 2 * Real.cos (2 * Real.pi * ((v - u : ℕ) : ℝ) * x) +
        1 / 2 * Real.cos (2 * Real.pi * ((v + u : ℕ) : ℝ) * x)) := by
    continuity
  rw [intervalIntegral_finset_sum A _ 0 1 fun a ha => intervalIntegrable_f_mul_cont (hA a ha) hcont_phi]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have ha0 := hA a ha
  have hI0 := intervalIntegrable_f_mul_cont ha0 continuous_const (g := fun _ => (1 : ℝ))
  have hIu := intervalIntegrable_f_mul_cont ha0 (hcont_c u)
  have hIv := intervalIntegrable_f_mul_cont ha0 (hcont_c v)
  have hIvu := intervalIntegrable_f_mul_cont ha0 (hcont_c (v - u))
  have hIvu' := intervalIntegrable_f_mul_cont ha0 (hcont_c (v + u))
  have hrewrite : (fun x =>
      (1 - Real.cos (2 * Real.pi * (u : ℝ) * x) - Real.cos (2 * Real.pi * (v : ℝ) * x) +
        1 / 2 * Real.cos (2 * Real.pi * ((v - u : ℕ) : ℝ) * x) +
        1 / 2 * Real.cos (2 * Real.pi * ((v + u : ℕ) : ℝ) * x)) * f ((a : ℝ) * x)) =
      fun x => (1 * f ((a : ℝ) * x) - Real.cos (2 * Real.pi * (u : ℝ) * x) * f ((a : ℝ) * x) -
        Real.cos (2 * Real.pi * (v : ℝ) * x) * f ((a : ℝ) * x)) +
        (1 / 2) * (Real.cos (2 * Real.pi * ((v - u : ℕ) : ℝ) * x) * f ((a : ℝ) * x)) +
        (1 / 2) * (Real.cos (2 * Real.pi * ((v + u : ℕ) : ℝ) * x) * f ((a : ℝ) * x)) := by
    ext x; ring
  rw [hrewrite,
    intervalIntegral.integral_add (((hI0.sub hIu).sub hIv).add (hIvu.const_mul (1 / 2))) (hIvu'.const_mul (1 / 2)),
    intervalIntegral.integral_add ((hI0.sub hIu).sub hIv) (hIvu.const_mul (1 / 2)),
    intervalIntegral.integral_sub (hI0.sub hIu) hIv,
    intervalIntegral.integral_sub hI0 hIu]
  simp only [one_mul, intervalIntegral.integral_const_mul, integral_f_mul_one ha0,
    integral_cos_mul_f ha0 hu, integral_cos_mul_f ha0 hv, integral_cos_mul_f ha0 hvu,
    integral_cos_mul_f ha0 hvu']
  ring

private lemma integral_fA_sq_kernel {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a) {u : ℕ} (hu : 0 < u) :
    ∫ x in (0 : ℝ)..1,
        (1 - (4 / 3 : ℝ) * Real.cos (2 * Real.pi * (u : ℝ) * x) +
          (2 / 3 : ℝ) * Real.cos (2 * Real.pi * ((2 * u : ℕ) : ℝ) * x)) * fA A x =
      Real.sqrt 3 / (2 * Real.pi) *
        ∑ a ∈ A, ((4 / 3 : ℝ) * coeff a u - (2 / 3 : ℝ) * coeff a (2 * u)) := by
  have h2u : 0 < 2 * u := by omega
  have hcont_c : ∀ m : ℕ, Continuous (fun x => Real.cos (2 * Real.pi * (m : ℝ) * x)) := fun m =>
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hcont_phi : Continuous (fun x =>
      1 - (4 / 3 : ℝ) * Real.cos (2 * Real.pi * (u : ℝ) * x) +
        (2 / 3 : ℝ) * Real.cos (2 * Real.pi * ((2 * u : ℕ) : ℝ) * x)) := by
    continuity
  have h_sum_fn : ∀ x,
      (1 - (4 / 3 : ℝ) * Real.cos (2 * Real.pi * (u : ℝ) * x) +
        (2 / 3 : ℝ) * Real.cos (2 * Real.pi * ((2 * u : ℕ) : ℝ) * x)) * fA A x =
      ∑ a ∈ A, (1 - (4 / 3 : ℝ) * Real.cos (2 * Real.pi * (u : ℝ) * x) +
        (2 / 3 : ℝ) * Real.cos (2 * Real.pi * ((2 * u : ℕ) : ℝ) * x)) * f ((a : ℝ) * x) := by
    intro x; simp [fA, Finset.mul_sum]
  simp_rw [h_sum_fn]
  rw [intervalIntegral_finset_sum A _ 0 1 fun a ha => intervalIntegrable_f_mul_cont (hA a ha) hcont_phi]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have ha0 := hA a ha
  have hI0 := intervalIntegrable_f_mul_cont ha0 continuous_const (g := fun _ => (1 : ℝ))
  have hIu := intervalIntegrable_f_mul_cont ha0 (hcont_c u)
  have hI2u := intervalIntegrable_f_mul_cont ha0 (hcont_c (2 * u))
  have hrewrite : (fun x =>
      (1 - (4 / 3 : ℝ) * Real.cos (2 * Real.pi * (u : ℝ) * x) +
        (2 / 3 : ℝ) * Real.cos (2 * Real.pi * ((2 * u : ℕ) : ℝ) * x)) * f ((a : ℝ) * x)) =
      fun x => 1 * f ((a : ℝ) * x) -
        (4 / 3 : ℝ) * (Real.cos (2 * Real.pi * (u : ℝ) * x) * f ((a : ℝ) * x)) +
        (2 / 3 : ℝ) * (Real.cos (2 * Real.pi * ((2 * u : ℕ) : ℝ) * x) * f ((a : ℝ) * x)) := by
    ext x; ring
  rw [hrewrite,
    intervalIntegral.integral_add (hI0.sub (hIu.const_mul (4 / 3))) (hI2u.const_mul (2 / 3)),
    intervalIntegral.integral_sub hI0 (hIu.const_mul (4 / 3))]
  simp only [one_mul, intervalIntegral.integral_const_mul, integral_f_mul_one ha0,
    integral_cos_mul_f ha0 hu, integral_cos_mul_f ha0 h2u]
  ring

private lemma sq_kernel_nonneg (u : ℕ) (x : ℝ) :
    0 ≤ 1 - (4 / 3 : ℝ) * Real.cos (2 * Real.pi * (u : ℝ) * x) +
      (2 / 3 : ℝ) * Real.cos (2 * Real.pi * ((2 * u : ℕ) : ℝ) * x) := by
  have h2 : 2 * Real.pi * ((2 * u : ℕ) : ℝ) * x = 2 * (2 * Real.pi * (u : ℝ) * x) := by
    push_cast; ring
  rw [h2, Real.cos_two_mul]
  have : 1 - (4 / 3 : ℝ) * Real.cos (2 * Real.pi * (u : ℝ) * x) +
      (2 / 3 : ℝ) * (2 * Real.cos (2 * Real.pi * (u : ℝ) * x) ^ 2 - 1) =
      (1 / 3 : ℝ) * (2 * Real.cos (2 * Real.pi * (u : ℝ) * x) - 1) ^ 2 := by ring
  rw [this]
  positivity

private lemma sq_kernel_integral {u : ℕ} (hu : 0 < u) :
    ∫ x in (0 : ℝ)..1,
      (1 - (4 / 3 : ℝ) * Real.cos (2 * Real.pi * (u : ℝ) * x) +
        (2 / 3 : ℝ) * Real.cos (2 * Real.pi * ((2 * u : ℕ) : ℝ) * x)) = 1 := by
  have h2u : 0 < 2 * u := by omega
  have hcont_c : ∀ m : ℕ, Continuous (fun x => Real.cos (2 * Real.pi * (m : ℝ) * x)) := fun m =>
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_add
      ((continuous_const.intervalIntegrable 0 1).sub ((hcont_c u).intervalIntegrable 0 1 |>.const_mul (4 / 3)))
      ((hcont_c (2 * u)).intervalIntegrable 0 1 |>.const_mul (2 / 3)),
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      ((hcont_c u).intervalIntegrable 0 1 |>.const_mul (4 / 3)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_two_pi_zero_one u hu, integral_cos_two_pi_zero_one (2 * u) h2u]
  simp

private lemma prod_kernel_integral {u v : ℕ} (hu : 0 < u) (huv : u < v) :
    ∫ x in (0 : ℝ)..1,
      (1 - Real.cos (2 * Real.pi * (u : ℝ) * x)) * (1 - Real.cos (2 * Real.pi * (v : ℝ) * x)) = 1 := by
  have hv : 0 < v := lt_trans hu huv
  have hvu : 0 < v - u := Nat.sub_pos_of_lt huv
  have hvu' : 0 < v + u := by omega
  have hexpand : ∀ x : ℝ,
      (1 - Real.cos (2 * Real.pi * (u : ℝ) * x)) * (1 - Real.cos (2 * Real.pi * (v : ℝ) * x)) =
        1 - Real.cos (2 * Real.pi * (u : ℝ) * x) - Real.cos (2 * Real.pi * (v : ℝ) * x) +
          (1 / 2) * Real.cos (2 * Real.pi * ((v - u : ℕ) : ℝ) * x) +
          (1 / 2) * Real.cos (2 * Real.pi * ((v + u : ℕ) : ℝ) * x) := by
    intro x
    have hsub : 2 * Real.pi * ((v - u : ℕ) : ℝ) * x =
        2 * Real.pi * (v : ℝ) * x - 2 * Real.pi * (u : ℝ) * x := by
      rw [Nat.cast_sub (le_of_lt huv)]; ring
    have hadd : 2 * Real.pi * ((v + u : ℕ) : ℝ) * x =
        2 * Real.pi * (v : ℝ) * x + 2 * Real.pi * (u : ℝ) * x := by
      push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hexpand]
  have hcont_c : ∀ m : ℕ, Continuous (fun x => Real.cos (2 * Real.pi * (m : ℝ) * x)) := fun m =>
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hI0 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := continuous_const.intervalIntegrable 0 1
  have hIu : IntervalIntegrable (fun x => Real.cos (2 * Real.pi * (u : ℝ) * x)) volume 0 1 := (hcont_c u).intervalIntegrable 0 1
  have hIv : IntervalIntegrable (fun x => Real.cos (2 * Real.pi * (v : ℝ) * x)) volume 0 1 := (hcont_c v).intervalIntegrable 0 1
  have hIvu : IntervalIntegrable (fun x => Real.cos (2 * Real.pi * ((v - u : ℕ) : ℝ) * x)) volume 0 1 := (hcont_c (v - u)).intervalIntegrable 0 1
  have hIvu' : IntervalIntegrable (fun x => Real.cos (2 * Real.pi * ((v + u : ℕ) : ℝ) * x)) volume 0 1 := (hcont_c (v + u)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (((hI0.sub hIu).sub hIv).add (hIvu.const_mul (1 / 2))) (hIvu'.const_mul (1 / 2)),
    intervalIntegral.integral_add ((hI0.sub hIu).sub hIv) (hIvu.const_mul (1 / 2)),
    intervalIntegral.integral_sub (hI0.sub hIu) hIv,
    intervalIntegral.integral_sub hI0 hIu,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_two_pi_zero_one u hu, integral_cos_two_pi_zero_one v hv,
    integral_cos_two_pi_zero_one (v - u) hvu, integral_cos_two_pi_zero_one (v + u) hvu']
  simp

private lemma coeff_self {a : ℕ} (ha : 0 < a) : coeff a a = 1 := by
  simp [coeff, Nat.div_self ha, chi]

private lemma coeff_two_mul {a : ℕ} (ha : 0 < a) : coeff a (2 * a) = -1 / 2 := by
  have hdiv : 2 * a / a = 2 := Nat.mul_div_cancel 2 ha
  simp [coeff, dvd_mul_left, hdiv, chi]

private lemma coeff_zero_of_not_dvd {a m : ℕ} (h : ¬ a ∣ m) : coeff a m = 0 := by
  simp [coeff, h]

private lemma chi_two_mul (n : ℕ) : chi (2 * n) = -chi n := by
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [chi, Nat.mul_mod, h]

private lemma chi_abs_le_one (n : ℕ) : |chi n| ≤ 1 := by
  simp only [chi]; split_ifs <;> norm_num

/-- Lemma 3 (Bourgain / Shakan): If `gcd(A) = 1` and `1 ∉ A`, then `∃ x, 1/3 < fA A x`. -/
private lemma lemma3_one_not_mem {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a)
    (hne : A.Nonempty) (hgcd : A.gcd id = 1) (h1 : 1 ∉ A) :
    ∃ x : ℝ, 1 / 3 < fA A x := by
  set u := A.min' hne
  have hu_mem : u ∈ A := Finset.min'_mem A hne
  have hu_pos : 0 < u := hA u hu_mem
  have hu_ge2 : 2 ≤ u := by
    have : u ≠ 1 := fun h => h1 (h ▸ hu_mem)
    omega
  set S := A.filter (fun a => ¬ u ∣ a)
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdvd_all : ∀ a ∈ A, u ∣ id a := by
      intro a ha
      by_contra hndvd
      have : a ∈ S := Finset.mem_filter.mpr ⟨ha, hndvd⟩
      rw [hempty] at this; exact Finset.notMem_empty a this
    have hu_dvd_gcd : u ∣ A.gcd id := Finset.dvd_gcd hdvd_all
    rw [hgcd] at hu_dvd_gcd
    have := Nat.le_of_dvd (by decide) hu_dvd_gcd
    omega
  set v := S.min' hS_ne
  have hv_S : v ∈ S := Finset.min'_mem S hS_ne
  have hv_mem : v ∈ A := (Finset.mem_filter.mp hv_S).1
  have huv_ndvd : ¬ u ∣ v := (Finset.mem_filter.mp hv_S).2
  have huv : u < v := by
    have hle : u ≤ v := Finset.min'_le A v hv_mem
    have hne_uv : u ≠ v := fun h => huv_ndvd (h ▸ dvd_refl u)
    omega
  have hmin_v : ∀ a ∈ A, a < v → u ∣ a := by
    intro a ha hav
    by_contra hndvd
    have : v ≤ a := Finset.min'_le S a (Finset.mem_filter.mpr ⟨ha, hndvd⟩)
    omega
  apply exists_gt_of_integral_gt hA (φ := fun x =>
      (1 - Real.cos (2 * Real.pi * (u : ℝ) * x)) * (1 - Real.cos (2 * Real.pi * (v : ℝ) * x)))
    (by continuity)
    (fun x => mul_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * (u : ℝ) * x)])
      (by linarith [Real.cos_le_one (2 * Real.pi * (v : ℝ) * x)]))
    (prod_kernel_integral hu_pos huv)
  rw [integral_fA_cos_kernel_prod hA hu_pos huv]
  -- Evaluate each sum over A
  have hsum_u : ∑ a ∈ A, coeff a u = 1 := by
    rw [Finset.sum_eq_single u]
    · exact coeff_self hu_pos
    · intro a ha hau
      apply coeff_zero_of_not_dvd
      intro hdvd
      have hle : a ≤ u := Nat.le_of_dvd hu_pos hdvd
      have hge : u ≤ a := Finset.min'_le A a ha
      exact hau (le_antisymm hle hge)
    · intro h; exact (h hu_mem).elim
  have hsum_v : ∑ a ∈ A, coeff a v = 1 := by
    rw [Finset.sum_eq_single v]
    · exact coeff_self (lt_trans hu_pos huv)
    · intro a ha hav
      apply coeff_zero_of_not_dvd
      intro hdvd
      have hle : a ≤ v := Nat.le_of_dvd (lt_trans hu_pos huv) hdvd
      exact huv_ndvd (dvd_trans (hmin_v a ha (lt_of_le_of_ne hle hav)) hdvd)
    · intro h; exact (h hv_mem).elim
  have hsum_vu : ∑ a ∈ A, coeff a (v - u) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    apply coeff_zero_of_not_dvd
    intro hdvd
    have hle : a ≤ v - u := Nat.le_of_dvd (Nat.sub_pos_of_lt huv) hdvd
    have hu_a : u ∣ a := hmin_v a ha (by omega)
    have hu_vu : u ∣ v - u := dvd_trans hu_a hdvd
    have : u ∣ (v - u) + u := dvd_add hu_vu (dvd_refl u)
    rw [Nat.sub_add_cancel (le_of_lt huv)] at this
    exact huv_ndvd this
  have hsum_add : ∑ a ∈ A, coeff a (v + u) ≤ 1 := by
    have hother : ∀ a ∈ A, a ≠ v + u → coeff a (v + u) = 0 := by
      intro a ha hane
      apply coeff_zero_of_not_dvd
      intro hdvd
      rcases hdvd with ⟨k, hk⟩
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · omega
        · simp at hk; exact (hane hk.symm).elim
        · omega
      have hav : a < v := by nlinarith
      have hu_a : u ∣ a := hmin_v a ha hav
      have hu_add : u ∣ v + u := dvd_trans hu_a ⟨k, hk⟩
      have : u ∣ v := (Nat.dvd_add_left (dvd_refl u)).mp hu_add
      exact huv_ndvd this
    by_cases hmem : v + u ∈ A
    · rw [Finset.sum_eq_single (v + u) hother (fun h => (h hmem).elim),
        coeff_self (by omega)]
    · rw [Finset.sum_eq_zero fun a ha => hother a ha (fun h => hmem (h ▸ ha))]
      norm_num
  have htot : (5 / 4 : ℝ) ≤ ∑ a ∈ A, (coeff a u + coeff a v - coeff a (v - u) / 2 - coeff a (v + u) / 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
    linarith
  have hpos : (0 : ℝ) < Real.sqrt 3 / (2 * Real.pi) := by positivity
  calc (1 / 3 : ℝ) < Real.sqrt 3 / (2 * Real.pi) * (5 / 4) := sqrt3_div_two_pi_mul_five_fourths_gt_third
    _ ≤ Real.sqrt 3 / (2 * Real.pi) * _ := by nlinarith

/-- If `1 ∈ A` and `2 ∉ A`, then `∃ x, 1/3 < fA A x`. -/
private lemma lemma_two_not_mem {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a)
    (h1 : 1 ∈ A) (h2 : 2 ∉ A) :
    ∃ x : ℝ, 1 / 3 < fA A x := by
  apply exists_gt_of_integral_gt hA (φ := fun x =>
      1 - (4 / 3 : ℝ) * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * x) +
        (2 / 3 : ℝ) * Real.cos (2 * Real.pi * ((2 * 1 : ℕ) : ℝ) * x))
    (by continuity) (sq_kernel_nonneg 1) (sq_kernel_integral (by decide))
  rw [integral_fA_sq_kernel hA (by decide)]
  have hsum : ∑ a ∈ A, ((4 / 3 : ℝ) * coeff a 1 - (2 / 3 : ℝ) * coeff a 2) = 5 / 3 := by
    rw [Finset.sum_eq_single 1]
    · have h11 : coeff 1 1 = 1 := coeff_self (by decide)
      have h12 : coeff 1 2 = -1 / 2 := by simpa using coeff_two_mul (a := 1) (by decide)
      rw [h11, h12]; ring
    · intro a ha ha1
      have ha_pos := hA a ha
      have ha_ge3 : 3 ≤ a := by
        have : a ≠ 2 := fun h => h2 (h ▸ ha)
        omega
      rw [coeff_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),
        coeff_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))]
      ring
    · intro h; exact (h h1).elim
  rw [show 2 * 1 = 2 by rfl, hsum]
  have hpos : (0 : ℝ) < Real.sqrt 3 / (2 * Real.pi) := by positivity
  calc (1 / 3 : ℝ) < Real.sqrt 3 / (2 * Real.pi) * (5 / 4) := sqrt3_div_two_pi_mul_five_fourths_gt_third
    _ ≤ Real.sqrt 3 / (2 * Real.pi) * (5 / 3) := by nlinarith

/-- Unified Lemma 4 / Step 5a: If `1, 2, u ∈ A`, `3 ∤ u`, `u` is minimal among `A \ {1, 2}`
coprime to `3`, and `2*u ∉ A`, then `∃ x, 1/3 < fA A x`. -/
private lemma lemma_two_u_not_mem {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a)
    (h1 : 1 ∈ A) (h2 : 2 ∈ A) {u : ℕ} (hu_mem : u ∈ A) (hu3 : ¬ 3 ∣ u)
    (hu_ge4 : 4 ≤ u) (hu_min : ∀ a ∈ A, ¬ 3 ∣ a → a ≠ 1 → a ≠ 2 → u ≤ a)
    (h2u : 2 * u ∉ A) :
    ∃ x : ℝ, 1 / 3 < fA A x := by
  have hu_pos : 0 < u := by omega
  apply exists_gt_of_integral_gt hA (φ := fun x =>
      1 - (4 / 3 : ℝ) * Real.cos (2 * Real.pi * (u : ℝ) * x) +
        (2 / 3 : ℝ) * Real.cos (2 * Real.pi * ((2 * u : ℕ) : ℝ) * x))
    (by continuity) (sq_kernel_nonneg u) (sq_kernel_integral hu_pos)
  rw [integral_fA_sq_kernel hA hu_pos]
  -- Only a ∈ {1, 2, u} can contribute
  have hsub : ({1, 2, u} : Finset ℕ) ⊆ A := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hsum_eq : ∑ a ∈ A, ((4 / 3 : ℝ) * coeff a u - (2 / 3 : ℝ) * coeff a (2 * u)) =
      ∑ a ∈ ({1, 2, u} : Finset ℕ), ((4 / 3 : ℝ) * coeff a u - (2 / 3 : ℝ) * coeff a (2 * u)) := by
    symm
    apply Finset.sum_subset hsub
    intro a ha hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hnd1 : ¬ a ∣ u := by
      intro hdvd
      by_cases h3 : 3 ∣ a
      · exact hu3 (dvd_trans h3 hdvd)
      · have := hu_min a ha h3 hnot.1 hnot.2.1
        have := Nat.le_of_dvd hu_pos hdvd
        exact hnot.2.2 (le_antisymm ‹a ≤ u› ‹u ≤ a›)
    have hnd2 : ¬ a ∣ 2 * u := by
      intro hdvd
      by_cases h3 : 3 ∣ a
      · have h3_2u : 3 ∣ 2 * u := dvd_trans h3 hdvd
        exact hu3 ((Nat.Prime.dvd_mul Nat.prime_three).mp h3_2u |>.resolve_left (by decide))
      · have hge : u ≤ a := hu_min a ha h3 hnot.1 hnot.2.1
        have hgt : u < a := lt_of_le_of_ne hge (Ne.symm hnot.2.2)
        rcases hdvd with ⟨k, hk⟩
        rcases k with _ | _ | k
        · omega
        · simp at hk; exact h2u (hk ▸ ha)
        · nlinarith
    rw [coeff_zero_of_not_dvd hnd1, coeff_zero_of_not_dvd hnd2]; ring
  rw [hsum_eq]
  have h12 : (1 : ℕ) ∉ ({2, u} : Finset ℕ) := by simp; omega
  have h2u' : (2 : ℕ) ∉ ({u} : Finset ℕ) := by simp; omega
  rw [Finset.sum_insert h12, Finset.sum_insert h2u', Finset.sum_singleton]
  have hcu : (4 / 3 : ℝ) * coeff u u - (2 / 3 : ℝ) * coeff u (2 * u) = 5 / 3 := by
    rw [coeff_self hu_pos, coeff_two_mul hu_pos]; ring
  have hc1 : (4 / 3 : ℝ) * coeff 1 u - (2 / 3 : ℝ) * coeff 1 (2 * u) = 5 / 3 * (chi u / (u : ℝ)) := by
    simp only [coeff, one_dvd, ↓reduceIte, Nat.div_one, chi_two_mul]
    push_cast; field_simp [show (u : ℝ) ≠ 0 by positivity]; ring
  have hge54 : (5 / 4 : ℝ) ≤
      ((4 / 3 : ℝ) * coeff 1 u - (2 / 3 : ℝ) * coeff 1 (2 * u)) +
      (((4 / 3 : ℝ) * coeff 2 u - (2 / 3 : ℝ) * coeff 2 (2 * u)) +
       ((4 / 3 : ℝ) * coeff u u - (2 / 3 : ℝ) * coeff u (2 * u))) := by
    rw [hcu, hc1]
    by_cases heven : 2 ∣ u
    · rcases heven with ⟨q, rfl⟩
      have hq : 2 ≤ q := by omega
      have h2u_div : 2 * (2 * q) / 2 = 2 * q := by omega
      have hu_div : 2 * q / 2 = q := by omega
      have hc2 : (4 / 3 : ℝ) * coeff 2 (2 * q) - (2 / 3 : ℝ) * coeff 2 (2 * (2 * q)) =
          -(10 / 3 : ℝ) * (chi (2 * q) / ((2 * q : ℕ) : ℝ)) := by
        simp only [coeff, dvd_mul_right, ↓reduceIte, hu_div, h2u_div, chi_two_mul]
        push_cast; field_simp [show (q : ℝ) ≠ 0 by positivity]; ring
      rw [hc2]
      have hqR : (4 : ℝ) ≤ ((2 * q : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * q)
      have hchi : chi (2 * q) ≤ 1 := (abs_le.mp (chi_abs_le_one (2 * q))).2
      have hdiv : chi (2 * q) / ((2 * q : ℕ) : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    · have hc2 : (4 / 3 : ℝ) * coeff 2 u - (2 / 3 : ℝ) * coeff 2 (2 * u) =
          -(2 / 3 : ℝ) * (chi u / (u : ℝ)) := by
        have h2u_div : 2 * u / 2 = u := by omega
        simp only [coeff, heven, dvd_mul_right, ↓reduceIte, h2u_div]
        ring
      rw [hc2]
      have huR : (4 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge4
      have hchi : -1 ≤ chi u := (abs_le.mp (chi_abs_le_one u)).1
      have hdiv : (-1 : ℝ) / 4 ≤ chi u / (u : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      linarith
  have hpos : (0 : ℝ) < Real.sqrt 3 / (2 * Real.pi) := by positivity
  calc (1 / 3 : ℝ) < Real.sqrt 3 / (2 * Real.pi) * (5 / 4) := sqrt3_div_two_pi_mul_five_fourths_gt_third
    _ ≤ Real.sqrt 3 / (2 * Real.pi) * _ := by nlinarith

/-- Lemma 5 (Shakan 2022): Case `|A| = 8`, `A1 = {v, 2v}`, `1, 2, u, 2u ∈ A0`. -/
private lemma lemma5_card_eight {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a)
    (hcard : A.card = 8) {v : ℕ} (hv3 : 3 ∣ v) (hv_pos : 0 < v)
    (hA1 : A.filter (fun a => 3 ∣ a) = {v, 2 * v})
    (h1 : 1 ∈ A) (h2 : 2 ∈ A) {u : ℕ} (hu_mem : u ∈ A) (h2u_mem : 2 * u ∈ A)
    (hu3 : ¬ 3 ∣ u) (hu_ge4 : 4 ≤ u)
    (hu_min : ∀ a ∈ A, ¬ 3 ∣ a → a ≠ 1 → a ≠ 2 → u ≤ a) :
    ∃ x : ℝ, 1 / 3 < fA A x := by
  by_contra hle_all
  push Not at hle_all
  have hv_ge3 : 3 ≤ v := by omega
  have hv_mem : v ∈ A := by
    have : v ∈ A.filter (fun a => 3 ∣ a) := by rw [hA1]; simp
    exact (Finset.mem_filter.mp this).1
  have h2v_mem : 2 * v ∈ A := by
    have : 2 * v ∈ A.filter (fun a => 3 ∣ a) := by rw [hA1]; simp
    exact (Finset.mem_filter.mp this).1
  have h1v : (1 : ℕ) < v := by omega
  -- If u < v, then the remaining 2 elements of A0 are > 2*v (via x0 = 1/(6v))
  have hrest_gt : u < v → ∀ a ∈ A, ¬ 3 ∣ a → a ≠ 1 → a ≠ 2 → a ≠ u → a ≠ 2 * u → 2 * v < a := by
    intro huv a ha ha3 ha1 ha2 hau ha2u
    set x0 : ℝ := 1 / (6 * (v : ℝ))
    have hfA1_x0 : fA (A.filter (fun a => 3 ∣ a)) x0 = 1 / 3 := by
      rw [hA1, fA, Finset.sum_pair (by omega : v ≠ 2 * v)]
      have hvx : (v : ℝ) * x0 = 1 / 6 := by simp [x0]; field_simp [show (v : ℝ) ≠ 0 by positivity]
      have h2vx : ((2 * v : ℕ) : ℝ) * x0 = 1 / 3 := by
        simp [x0]; field_simp [show (v : ℝ) ≠ 0 by positivity]; ring
      have hf16 : Int.fract (1 / 6 : ℝ) = 1 / 6 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
      have hf13 : Int.fract (1 / 3 : ℝ) = 1 / 3 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
      rw [hvx, h2vx, f_eq_neg_third (Or.inl (by rw [hf16]; norm_num)),
        f_eq_two_thirds (by rw [hf13]) (by rw [hf13]; norm_num)]
      ring
    have hsum3 := fA_third_sum A x0
    rw [hfA1_x0] at hsum3
    have hfA_x0 : fA A x0 = 1 / 3 := by
      linarith [hle_all x0, hle_all (x0 + 1 / 3), hle_all (x0 + 2 / 3)]
    set A0 := A.filter (fun a => ¬ 3 ∣ a)
    have hsplit : fA A x0 = fA (A.filter (fun a => 3 ∣ a)) x0 + fA A0 x0 := by
      simp only [fA, A0]
      exact (Finset.sum_filter_add_sum_filter_not A (fun a => 3 ∣ a) _).symm
    have hfA0_x0 : fA A0 x0 = 0 := by linarith
    have hA1_card : (A.filter (fun a => 3 ∣ a)).card = 2 := by
      rw [hA1, Finset.card_pair (by omega)]
    have hA0_card : A0.card = 6 := by
      have := Finset.card_filter_add_card_filter_not (s := A) (p := fun a => 3 ∣ a)
      change (A.filter (fun a => 3 ∣ a)).card + A0.card = A.card at this
      omega
    have hslice_card : (slice A0 x0).card = 2 := by
      rw [fA_eq, hA0_card] at hfA0_x0
      have : ((slice A0 x0).card : ℝ) = 2 := by linarith
      exact_mod_cast this
    -- {1, 2, u, 2u} ⊆ A0 \ slice A0 x0 because each is < 2v
    have hnot_in_slice : ∀ b ∈ A0, b < 2 * v → b ∉ slice A0 x0 := by
      intro b hb hlt hmem
      simp only [slice, Finset.mem_filter] at hmem
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast hA b (Finset.mem_filter.mp hb).1
      have hbx0 : 0 < (b : ℝ) * x0 := by simp [x0]; positivity
      have hbx1 : (b : ℝ) * x0 < 1 / 3 := by
        simp only [x0]
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : (b : ℝ) < 2 * (v : ℝ) := by exact_mod_cast hlt
        linarith
      rw [Int.fract_eq_self.mpr ⟨le_of_lt hbx0, by linarith⟩] at hmem
      linarith [hmem.2.1]
    set S4 : Finset ℕ := {1, 2, u, 2 * u}
    have hS4_sub : S4 ⊆ A0 := by
      intro b hb
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hb
      simp only [A0, Finset.mem_filter]
      rcases hb with rfl | rfl | rfl | rfl
      · exact ⟨h1, by decide⟩
      · exact ⟨h2, by decide⟩
      · exact ⟨hu_mem, hu3⟩
      · exact ⟨h2u_mem, fun h => hu3 ((Nat.Prime.dvd_mul Nat.prime_three).mp h |>.resolve_left (by decide))⟩
    have hS4_card : S4.card = 4 := by
      simp only [S4]
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_singleton]
    have hdisj : Disjoint (slice A0 x0) S4 := by
      rw [Finset.disjoint_right]
      intro b hb
      apply hnot_in_slice b (hS4_sub hb)
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> omega
    have hunion : slice A0 x0 ∪ S4 = A0 := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.union_subset (slice_subset A0 x0) hS4_sub
      · rw [Finset.card_union_of_disjoint hdisj, hslice_card, hS4_card, hA0_card]
    have ha_A0 : a ∈ A0 := Finset.mem_filter.mpr ⟨ha, ha3⟩
    have ha_not_S4 : a ∉ S4 := by simp [S4, ha1, ha2, hau, ha2u]
    have ha_slice : a ∈ slice A0 x0 := by
      rw [← hunion, Finset.mem_union] at ha_A0
      exact ha_A0.resolve_right ha_not_S4
    have hge : 2 * v ≤ a := by
      by_contra hlt
      exact hnot_in_slice a (Finset.mem_filter.mpr ⟨ha, ha3⟩) (by omega) ha_slice
    have hne_2v : a ≠ 2 * v := fun h => ha3 (h ▸ dvd_mul_of_dvd_right hv3 2)
    omega
  -- Now evaluate ∫ φ(x) fA(x) dx for φ(x) = (1 - cos(2πx))(1 - cos(2πvx))
  have hint_gt : ∃ x : ℝ, 1 / 3 < fA A x := by
    apply exists_gt_of_integral_gt hA (φ := fun x =>
        (1 - Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * x)) *
        (1 - Real.cos (2 * Real.pi * (v : ℝ) * x)))
      (by continuity)
      (fun x => mul_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * ((1 : ℕ) : ℝ) * x)])
        (by linarith [Real.cos_le_one (2 * Real.pi * (v : ℝ) * x)]))
      (prod_kernel_integral (by decide) h1v)
    rw [integral_fA_cos_kernel_prod hA (by decide) h1v]
    -- Compute ∑ a ∈ A, coeff a 1 = 1
    have hsum1 : ∑ a ∈ A, coeff a 1 = 1 := by
      rw [Finset.sum_eq_single 1]
      · exact coeff_self (by decide)
      · intro a ha ha1
        have := hA a ha
        exact coeff_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      · intro h; exact (h h1).elim
    -- Compute ∑ a ∈ A, coeff a v = 1
    have hsumv : ∑ a ∈ A, coeff a v = 1 := by
      rw [Finset.sum_eq_single v]
      · exact coeff_self hv_pos
      · intro a ha hav
        by_cases hdvd : a ∣ v
        · by_cases ha3 : 3 ∣ a
          · have : a ∈ A.filter (fun a => 3 ∣ a) := Finset.mem_filter.mpr ⟨ha, ha3⟩
            rw [hA1] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact (hav rfl).elim
            · have := Nat.le_of_dvd hv_pos hdvd; omega
          · -- 3 ∣ v and ¬ 3 ∣ a and a ∣ v implies 3 ∣ (v / a), so chi (v / a) = 0!
            have h3q : 3 ∣ v / a := by
              have hmul : a * (v / a) = v := Nat.mul_div_cancel' hdvd
              have h3mul : 3 ∣ a * (v / a) := by rwa [hmul]
              exact (Nat.Prime.dvd_mul Nat.prime_three).mp h3mul |>.resolve_left ha3
            simp [coeff, hdvd, chi, Nat.dvd_iff_mod_eq_zero.mp h3q]
        · exact coeff_zero_of_not_dvd hdvd
      · intro h; exact (h hv_mem).elim
    -- Contribution of a = 1 and a = 2 to -(coeff a (v-1) + coeff a (v+1))/2
    have hc12 : -(coeff 1 (v - 1) + coeff 1 (v + 1)) / 2 -
        (coeff 2 (v - 1) + coeff 2 (v + 1)) / 2 ≥ -1 / 8 := by
      have hv_mod : v % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hv3
      have hchi_m : chi (v - 1) = -1 := by
        have : (v - 1) % 3 = 2 := by omega
        simp [chi, this]
      have hchi_p : chi (v + 1) = 1 := by
        have : (v + 1) % 3 = 1 := by omega
        simp [chi, this]
      have hc1 : coeff 1 (v - 1) + coeff 1 (v + 1) =
          -(1 : ℝ) / ((v - 1 : ℕ) : ℝ) + 1 / ((v + 1 : ℕ) : ℝ) := by
        simp only [coeff, one_dvd, ↓reduceIte, Nat.div_one, hchi_m, hchi_p]
      have hvm_pos : (0 : ℝ) < ((v - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v - 1)
      have hvp_pos : (0 : ℝ) < ((v + 1 : ℕ) : ℝ) := by positivity
      have hv_cast : ((v - 1 : ℕ) : ℝ) = (v : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ v)
      have hv_cast' : ((v + 1 : ℕ) : ℝ) = (v : ℝ) + 1 := by push_cast; rfl
      have hvR : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge3
      by_cases heven : 2 ∣ v
      · have hnd1 : ¬ 2 ∣ v - 1 := by omega
        have hnd2 : ¬ 2 ∣ v + 1 := by omega
        rw [coeff_zero_of_not_dvd hnd1, coeff_zero_of_not_dvd hnd2, hc1, hv_cast, hv_cast']
        have hpos1 : (0 : ℝ) < (v : ℝ) - 1 := by linarith
        have hpos2 : (0 : ℝ) < (v : ℝ) + 1 := by linarith
        have hident : -(-(1 : ℝ) / ((v : ℝ) - 1) + 1 / ((v : ℝ) + 1)) / 2 =
            1 / (((v : ℝ) - 1) * ((v : ℝ) + 1)) := by field_simp; ring
        rw [hident]; linarith [div_pos (by norm_num : (0 : ℝ) < 1) (mul_pos hpos1 hpos2)]
      · have hd1 : 2 ∣ v - 1 := by omega
        have hd2 : 2 ∣ v + 1 := by omega
        have hq1 : 2 * ((v - 1) / 2) = v - 1 := Nat.mul_div_cancel' hd1
        have hq2 : 2 * ((v + 1) / 2) = v + 1 := Nat.mul_div_cancel' hd2
        have hchi1 : chi ((v - 1) / 2) = 1 := by
          have := chi_two_mul ((v - 1) / 2); rw [hq1, hchi_m] at this; linarith
        have hchi2 : chi ((v + 1) / 2) = -1 := by
          have := chi_two_mul ((v + 1) / 2); rw [hq2, hchi_p] at this; linarith
        have hc2 : coeff 2 (v - 1) + coeff 2 (v + 1) =
            2 / ((v : ℝ) - 1) - 2 / ((v : ℝ) + 1) := by
          simp only [coeff, hd1, hd2, ↓reduceIte, hchi1, hchi2]
          have h1R : (((v - 1) / 2 : ℕ) : ℝ) = ((v : ℝ) - 1) / 2 := by
            have : (2 : ℝ) * (((v - 1) / 2 : ℕ) : ℝ) = (v : ℝ) - 1 := by
              rw [← hv_cast]; exact_mod_cast hq1
            linarith
          have h2R : (((v + 1) / 2 : ℕ) : ℝ) = ((v : ℝ) + 1) / 2 := by
            have : (2 : ℝ) * (((v + 1) / 2 : ℕ) : ℝ) = (v : ℝ) + 1 := by
              rw [← hv_cast']; exact_mod_cast hq2
            linarith
          rw [h1R, h2R]; field_simp [show (v : ℝ) - 1 ≠ 0 by linarith, show (v : ℝ) + 1 ≠ 0 by linarith]; ring
        rw [hc1, hc2, hv_cast, hv_cast']
        have hpos1 : (0 : ℝ) < (v : ℝ) - 1 := by linarith
        have hpos2 : (0 : ℝ) < (v : ℝ) + 1 := by linarith
        have hident : -(-(1 : ℝ) / ((v : ℝ) - 1) + 1 / ((v : ℝ) + 1)) / 2 -
            (2 / ((v : ℝ) - 1) - 2 / ((v : ℝ) + 1)) / 2 =
            -(1 / (((v : ℝ) - 1) * ((v : ℝ) + 1))) := by field_simp; ring
        rw [hident]
        have h8 : (8 : ℝ) ≤ ((v : ℝ) - 1) * ((v : ℝ) + 1) := by nlinarith
        have hle8 : 1 / (((v : ℝ) - 1) * ((v : ℝ) + 1)) ≤ 1 / 8 :=
          one_div_le_one_div_of_le (by norm_num) h8
        linarith
    -- Bound the remaining elements a ∈ A \ {1, 2} for coeff a (v-1) + coeff a (v+1)
    have hrem : ∑ a ∈ (A.erase 1).erase 2, (coeff a (v - 1) + coeff a (v + 1)) ≤ 1 := by
      -- v and 2v do not divide v-1 or v+1
      have hnd_v : ∀ m, (m = v - 1 ∨ m = v + 1) → ¬ v ∣ m ∧ ¬ (2 * v) ∣ m := by
        intro m hm
        rcases hm with rfl | rfl
        · exact ⟨Nat.not_dvd_of_pos_of_lt (by omega) (by omega),
            Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
        · exact ⟨fun h => by
              have : v ∣ 1 := (Nat.dvd_add_right (dvd_refl v)).mp h
              have := Nat.le_of_dvd (by decide) this; omega,
            Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
      by_cases huv : u < v
      · -- Only u and 2*u can divide v-1 or v+1 (since all other A0 elements are > 2v > v+1)
        have hother : ∀ a ∈ (A.erase 1).erase 2, a ≠ u → a ≠ 2 * u →
            coeff a (v - 1) + coeff a (v + 1) = 0 := by
          intro a ha hau ha2u
          have ha_A : a ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
          have ha2 : a ≠ 2 := Finset.ne_of_mem_erase ha
          have ha1 : a ≠ 1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
          by_cases ha3 : 3 ∣ a
          · have : a ∈ A.filter (fun a => 3 ∣ a) := Finset.mem_filter.mpr ⟨ha_A, ha3⟩
            rw [hA1] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with ha_eq | ha_eq
            · rw [ha_eq, coeff_zero_of_not_dvd (hnd_v (v - 1) (Or.inl rfl)).1,
                coeff_zero_of_not_dvd (hnd_v (v + 1) (Or.inr rfl)).1, add_zero]
            · rw [ha_eq, coeff_zero_of_not_dvd (hnd_v (v - 1) (Or.inl rfl)).2,
                coeff_zero_of_not_dvd (hnd_v (v + 1) (Or.inr rfl)).2, add_zero]
          · have hgt := hrest_gt huv a ha_A ha3 ha1 ha2 hau ha2u
            rw [coeff_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),
              coeff_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)), add_zero]
        have hu_in : u ∈ (A.erase 1).erase 2 :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hu_mem⟩⟩
        have h2u_in : 2 * u ∈ (A.erase 1).erase 2 :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, h2u_mem⟩⟩
        have hpair_sub : ({u, 2 * u} : Finset ℕ) ⊆ (A.erase 1).erase 2 := by
          intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        have hsum_pair : ∑ a ∈ (A.erase 1).erase 2, (coeff a (v - 1) + coeff a (v + 1)) =
            (coeff u (v - 1) + coeff (2 * u) (v - 1)) + (coeff u (v + 1) + coeff (2 * u) (v + 1)) := by
          rw [← Finset.sum_subset hpair_sub (fun a ha hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hother a ha hnot.1 hnot.2), Finset.sum_pair (by omega : u ≠ 2 * u)]
          ring
        rw [hsum_pair]
        -- Helper: for any m > 0, coeff u m + coeff (2*u) m ≤ 1
        have hbound_m : ∀ m : ℕ, 0 < m → coeff u m + coeff (2 * u) m ≤ 1 := by
          intro m hm
          by_cases hdu : u ∣ m
          · rcases hdu with ⟨k, rfl⟩
            have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
            have hdiv1 : u * k / u = k := Nat.mul_div_cancel_left k (by omega)
            by_cases hk2 : 2 ∣ k
            · rcases hk2 with ⟨j, rfl⟩
              have hj : 0 < j := by omega
              have hd2u : 2 * u ∣ u * (2 * j) := ⟨j, by ring⟩
              have hdiv2 : u * (2 * j) / (2 * u) = j := by
                rw [show u * (2 * j) = (2 * u) * j by ring]
                exact Nat.mul_div_cancel_left j (by omega)
              simp only [coeff, dvd_mul_right, hd2u, ↓reduceIte, hdiv1, hdiv2, chi_two_mul]
              have hEq : -chi j / ((2 * j : ℕ) : ℝ) + chi j / (j : ℝ) = chi j / (2 * (j : ℝ)) := by
                push_cast; field_simp [show (j : ℝ) ≠ 0 by positivity]; ring
              rw [hEq]
              have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
              have hchi : chi j ≤ 1 := (abs_le.mp (chi_abs_le_one j)).2
              rw [div_le_one (by positivity)]; linarith
            · have hnd2u : ¬ 2 * u ∣ u * k := by
                rintro ⟨j, hj⟩
                have : k = 2 * j := by nlinarith
                exact hk2 ⟨j, this⟩
              simp only [coeff, dvd_mul_right, hnd2u, ↓reduceIte, hdiv1, add_zero]
              have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              have hchi : chi k ≤ 1 := (abs_le.mp (chi_abs_le_one k)).2
              rw [div_le_one (by positivity)]; linarith
          · have hnd2u : ¬ 2 * u ∣ m := fun h => hdu (dvd_trans (dvd_mul_left u 2) h)
            rw [coeff_zero_of_not_dvd hdu, coeff_zero_of_not_dvd hnd2u]; norm_num
        -- Since u ≥ 4, u cannot divide both v-1 and v+1
        by_cases hd_m : u ∣ v - 1
        · have hnd_p : ¬ u ∣ v + 1 := by
            intro hd_p
            have : u ∣ (v + 1) - (v - 1) := Nat.dvd_sub hd_p hd_m
            have h2 : (v + 1) - (v - 1) = 2 := by omega
            rw [h2] at this
            have := Nat.le_of_dvd (by decide) this; omega
          have hnd_2p : ¬ 2 * u ∣ v + 1 := fun h => hnd_p (dvd_trans (dvd_mul_left u 2) h)
          rw [coeff_zero_of_not_dvd hnd_p, coeff_zero_of_not_dvd hnd_2p, add_zero, add_zero]
          exact hbound_m (v - 1) (by omega)
        · have hnd_2m : ¬ 2 * u ∣ v - 1 := fun h => hd_m (dvd_trans (dvd_mul_left u 2) h)
          rw [coeff_zero_of_not_dvd hd_m, coeff_zero_of_not_dvd hnd_2m, add_zero, zero_add]
          exact hbound_m (v + 1) (by omega)
      · -- u > v (since u ≠ v because 3 ∣ v and ¬ 3 ∣ u)
        have hvu : v < u := by
          have : u ≠ v := fun h => hu3 (h ▸ hv3)
          omega
        -- Every a ∈ (A \ {1, 2}) with ¬ 3 ∣ a satisfies a ≥ u > v, so a ∤ v - 1, and a ∣ v + 1 only if a = v + 1
        have hother : ∀ a ∈ (A.erase 1).erase 2, a ≠ v + 1 →
            coeff a (v - 1) + coeff a (v + 1) = 0 := by
          intro a ha havp
          have ha_A : a ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
          have ha2 : a ≠ 2 := Finset.ne_of_mem_erase ha
          have ha1 : a ≠ 1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
          by_cases ha3 : 3 ∣ a
          · have : a ∈ A.filter (fun a => 3 ∣ a) := Finset.mem_filter.mpr ⟨ha_A, ha3⟩
            rw [hA1] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with ha_eq | ha_eq
            · rw [ha_eq, coeff_zero_of_not_dvd (hnd_v (v - 1) (Or.inl rfl)).1,
                coeff_zero_of_not_dvd (hnd_v (v + 1) (Or.inr rfl)).1, add_zero]
            · rw [ha_eq, coeff_zero_of_not_dvd (hnd_v (v - 1) (Or.inl rfl)).2,
                coeff_zero_of_not_dvd (hnd_v (v + 1) (Or.inr rfl)).2, add_zero]
          · have hge : u ≤ a := hu_min a ha_A ha3 ha1 ha2
            have hnd1 : ¬ a ∣ v - 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
            have hnd2 : ¬ a ∣ v + 1 := by
              intro hdvd
              have hle : a ≤ v + 1 := Nat.le_of_dvd (by omega) hdvd
              omega
            rw [coeff_zero_of_not_dvd hnd1, coeff_zero_of_not_dvd hnd2, add_zero]
        by_cases hmem : v + 1 ∈ (A.erase 1).erase 2
        · rw [Finset.sum_eq_single (v + 1) hother (fun h => (h hmem).elim),
            coeff_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),
            coeff_self (by omega), zero_add]
        · rw [Finset.sum_eq_zero fun a ha => hother a ha (fun h => hmem (h ▸ ha))]
          norm_num
    -- Combine hsum1, hsumv, hc12, hrem
    have hsplit_12 : ∑ a ∈ A, (coeff a (v - 1) + coeff a (v + 1)) =
        (coeff 1 (v - 1) + coeff 1 (v + 1)) + (coeff 2 (v - 1) + coeff 2 (v + 1)) +
        ∑ a ∈ (A.erase 1).erase 2, (coeff a (v - 1) + coeff a (v + 1)) := by
      have h2_in : 2 ∈ A.erase 1 := Finset.mem_erase.mpr ⟨by decide, h2⟩
      rw [← Finset.add_sum_erase A _ h1, ← Finset.add_sum_erase (A.erase 1) _ h2_in]
      ring
    have htot : (5 / 4 : ℝ) ≤
        ∑ a ∈ A, (coeff a 1 + coeff a v - coeff a (v - 1) / 2 - coeff a (v + 1) / 2) := by
      have hrew : ∑ a ∈ A, (coeff a 1 + coeff a v - coeff a (v - 1) / 2 - coeff a (v + 1) / 2) =
          (∑ a ∈ A, coeff a 1) + (∑ a ∈ A, coeff a v) -
          (∑ a ∈ A, (coeff a (v - 1) + coeff a (v + 1))) / 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
        ring
      rw [hrew, hsum1, hsumv, hsplit_12]
      linarith
    have hpos : (0 : ℝ) < Real.sqrt 3 / (2 * Real.pi) := by positivity
    calc (1 / 3 : ℝ) < Real.sqrt 3 / (2 * Real.pi) * (5 / 4) := sqrt3_div_two_pi_mul_five_fourths_gt_third
      _ ≤ Real.sqrt 3 / (2 * Real.pi) * _ := by nlinarith
  rcases hint_gt with ⟨x, hx⟩
  linarith [hle_all x]

/-- Strong induction: every finite set `A ⊆ ℕ` of size `≥ 3` of positive integers admits `x` with `fA A x ≥ 2/3`. -/
private lemma exists_fA_ge_two_thirds :
    ∀ n : ℕ, 3 ≤ n → ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 0 < a) →
      ∃ x : ℝ, 2 / 3 ≤ fA A x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn A hcard hA
    -- First reduce to coprime A via dividing by d = A.gcd id
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    set d := A.gcd id
    have hd_pos : 0 < d := by
      rcases hne with ⟨a, ha⟩
      exact Nat.pos_of_ne_zero fun h0 => by
        have : a = 0 := by
          have hdvd : d ∣ a := Finset.gcd_dvd ha
          rw [h0, zero_dvd_iff] at hdvd; exact hdvd
        linarith [hA a ha]
    set A' := A.image (fun a => a / d)
    have hA'_inj : Set.InjOn (fun a => a / d) (A : Set ℕ) := by
      intro a ha b hb hab
      have hda : d ∣ a := Finset.gcd_dvd ha
      have hdb : d ∣ b := Finset.gcd_dvd hb
      dsimp only at hab
      calc a = d * (a / d) := (Nat.mul_div_cancel' hda).symm
        _ = d * (b / d) := by rw [hab]
        _ = b := Nat.mul_div_cancel' hdb
    have hA'_card : A'.card = n := by rw [Finset.card_image_of_injOn hA'_inj, hcard]
    have hA'_pos : ∀ b ∈ A', 0 < b := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      have hda : d ∣ a := Finset.gcd_dvd ha
      have := hA a ha
      exact Nat.div_pos (Nat.le_of_dvd this hda) hd_pos
    have hA'_gcd : A'.gcd id = 1 := by
      have hdvd_d : d * A'.gcd id ∣ d := by
        apply Finset.dvd_gcd
        intro a ha
        have hda : d ∣ a := Finset.gcd_dvd ha
        have hq : A'.gcd id ∣ a / d := Finset.gcd_dvd (Finset.mem_image_of_mem _ ha)
        rcases hq with ⟨k, hk⟩
        exact ⟨k, by dsimp [id]; rw [← Nat.mul_div_cancel' hda, hk]; ring⟩
      have hle : d * A'.gcd id ≤ d := Nat.le_of_dvd hd_pos hdvd_d
      have hpos : 0 < A'.gcd id := by
        rcases Finset.card_pos.mp (by omega : 0 < A'.card) with ⟨b, hb⟩
        exact Nat.pos_of_ne_zero fun h0 => by
          have hdvd : A'.gcd id ∣ b := Finset.gcd_dvd hb
          rw [h0, zero_dvd_iff] at hdvd
          linarith [hA'_pos b hb]
      nlinarith
    -- Suffices to find x for A', then use x / d for A
    suffices h' : ∃ x : ℝ, 2 / 3 ≤ fA A' x by
      rcases h' with ⟨x, hx⟩
      refine ⟨x / (d : ℝ), ?_⟩
      have hEq : fA A (x / (d : ℝ)) = fA A' x := by
        simp only [fA, A']
        rw [Finset.sum_image hA'_inj]
        apply Finset.sum_congr rfl
        intro a ha
        have hda : d ∣ a := Finset.gcd_dvd ha
        have ha_eq : (a : ℝ) * (x / (d : ℝ)) = ((a / d : ℕ) : ℝ) * x := by
          have h1 : (a : ℝ) = (d : ℝ) * ((a / d : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hda).symm
          rw [h1]; field_simp [show (d : ℝ) ≠ 0 by positivity]
        rw [ha_eq]
      linarith
    -- Now work with A' (coprime, card = n ≥ 3)
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · -- n ≡ 0 (mod 3): fA A' x > 0 implies fA A' x ≥ 1 ≥ 2/3
      obtain ⟨x, hx⟩ := exists_fA_gt_zero hA'_pos (Finset.card_pos.mp (by omega))
      refine ⟨x, ?_⟩
      rw [fA_eq, hA'_card] at hx ⊢
      have hnat : n < 3 * (slice A' x).card := by
        have : (n : ℝ) < 3 * ((slice A' x).card : ℝ) := by linarith
        exact_mod_cast this
      have hnat' : n + 3 ≤ 3 * (slice A' x).card := by omega
      have hR : (n : ℝ) + 3 ≤ 3 * ((slice A' x).card : ℝ) := by exact_mod_cast hnat'
      linarith
    · -- n ≡ 1 (mod 3): fA A' x > 0 implies fA A' x ≥ 2/3
      obtain ⟨x, hx⟩ := exists_fA_gt_zero hA'_pos (Finset.card_pos.mp (by omega))
      refine ⟨x, ?_⟩
      rw [fA_eq, hA'_card] at hx ⊢
      have hnat : n < 3 * (slice A' x).card := by
        have : (n : ℝ) < 3 * ((slice A' x).card : ℝ) := by linarith
        exact_mod_cast this
      have hnat' : n + 2 ≤ 3 * (slice A' x).card := by omega
      have hR : (n : ℝ) + 2 ≤ 3 * ((slice A' x).card : ℝ) := by exact_mod_cast hnat'
      linarith
    · -- n ≡ 2 (mod 3), so n ≥ 5; it suffices to show ∃ x, 1/3 < fA A' x
      suffices hgt : ∃ x : ℝ, 1 / 3 < fA A' x by
        rcases hgt with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        rw [fA_eq, hA'_card] at hx ⊢
        have hnat : n + 1 < 3 * (slice A' x).card := by
          have : (n : ℝ) + 1 < 3 * ((slice A' x).card : ℝ) := by linarith
          exact_mod_cast this
        have hnat' : n + 4 ≤ 3 * (slice A' x).card := by omega
        have hR : (n : ℝ) + 4 ≤ 3 * ((slice A' x).card : ℝ) := by exact_mod_cast hnat'
        linarith
      -- Split A' into A0 (3 ∤ a) and A1 (3 ∣ a)
      set A0 := A'.filter (fun a => ¬ 3 ∣ a)
      set A1 := A'.filter (fun a => 3 ∣ a)
      have hA0_ne : A0.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h3_all : ∀ a ∈ A', 3 ∣ id a := by
          intro a ha
          by_contra h3
          have : a ∈ A0 := Finset.mem_filter.mpr ⟨ha, h3⟩
          rw [hempty] at this; exact Finset.notMem_empty a this
        have : 3 ∣ A'.gcd id := Finset.dvd_gcd h3_all
        rw [hA'_gcd] at this
        have := Nat.le_of_dvd (by decide) this; omega
      have hsum_card : A0.card + A1.card = n := by
        have := Finset.card_filter_add_card_filter_not (s := A') (p := fun a => 3 ∣ a)
        change A1.card + A0.card = A'.card at this
        omega
      have hA1_lt : A1.card < n := by
        have := hA0_ne.card_pos; omega
      -- Case A: 3 * A1.card ≤ n - 3 → Lemma 1 gives fA A' x ≥ 1/2 > 1/3
      by_cases hA1_small : 3 * A1.card + 3 ≤ n
      · obtain ⟨x, hx⟩ := lemma1_pigeonhole A'
        refine ⟨x, ?_⟩
        have h1 : (A0.card : ℝ) + (A1.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
        have h2 : 3 * (A1.card : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hA1_small
        linarith
      -- Case B: A1.card ≥ 3 → strong induction + Lemma 2
      by_cases hA1_ge3 : 3 ≤ A1.card
      · obtain ⟨x, hx⟩ := ih A1.card hA1_lt hA1_ge3 A1 rfl
          (fun a ha => hA'_pos a (Finset.mem_filter.mp ha).1)
        have h3 := fA_third_sum A' x
        by_contra hle
        push Not at hle
        linarith [hle x, hle (x + 1 / 3), hle (x + 2 / 3)]
      -- Case C: A1.card = 1 → fA A1 x = 2/3 + Lemma 2
      by_cases hA1_eq1 : A1.card = 1
      · rcases Finset.card_eq_one.mp hA1_eq1 with ⟨v, hv⟩
        have hv_A1 : v ∈ A1 := by rw [hv]; simp
        have hv_pos : 0 < v := hA'_pos v (Finset.mem_filter.mp hv_A1).1
        set x : ℝ := 1 / (3 * (v : ℝ))
        have hfx : fA A1 x = 2 / 3 := by
          rw [hv, fA, Finset.sum_singleton]
          have hvx : (v : ℝ) * x = 1 / 3 := by simp [x]; field_simp [show (v : ℝ) ≠ 0 by positivity]
          have hf13 : Int.fract (1 / 3 : ℝ) = 1 / 3 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
          rw [hvx, f_eq_two_thirds (by rw [hf13]) (by rw [hf13]; norm_num)]
        have h3 := fA_third_sum A' x
        by_contra hle
        push Not at hle
        linarith [hle x, hle (x + 1 / 3), hle (x + 2 / 3)]
      -- Now A1.card = 2, and n ∈ {5, 8}
      have hA1_eq2 : A1.card = 2 := by omega
      have hn_58 : n = 5 ∨ n = 8 := by omega
      rcases Finset.card_eq_two.mp hA1_eq2 with ⟨v1, v2, hv12, hA1_pair⟩
      -- WLOG v1 < v2
      wlog hv_lt : v1 < v2 generalizing v1 v2
      · exact this v2 v1 hv12.symm (by rw [hA1_pair, Finset.pair_comm]) (by omega)
      have hv1_mem : v1 ∈ A1 := by rw [hA1_pair]; simp
      have hv2_mem : v2 ∈ A1 := by rw [hA1_pair]; simp
      have hv1_pos : 0 < v1 := hA'_pos v1 (Finset.mem_filter.mp hv1_mem).1
      have hv2_pos : 0 < v2 := hA'_pos v2 (Finset.mem_filter.mp hv2_mem).1
      have hv1_3 : 3 ∣ v1 := (Finset.mem_filter.mp hv1_mem).2
      -- If v2 ≠ 2 * v1, then two_elem_both_in_slice gives fA A1 x = 4/3 > 1/3, done by Lemma 2!
      by_cases hv2_eq : v2 = 2 * v1
      · subst hv2_eq
        -- Now A1 = {v1, 2 * v1}, n ∈ {5, 8}
        by_cases h1 : 1 ∈ A'
        · by_cases h2 : 2 ∈ A'
          · -- 1 ∈ A' and 2 ∈ A'; pick u = min (A0 \ {1, 2})
            set R := (A0.erase 1).erase 2
            have h1_A0 : 1 ∈ A0 := Finset.mem_filter.mpr ⟨h1, by decide⟩
            have h2_A0 : 2 ∈ A0 := Finset.mem_filter.mpr ⟨h2, by decide⟩
            have hR_card : R.card = A0.card - 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, h2_A0⟩),
                Finset.card_erase_of_mem h1_A0]
              omega
            have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
            set u := R.min' hR_ne
            have hu_R : u ∈ R := Finset.min'_mem R hR_ne
            have hu_A0 : u ∈ A0 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu_R)
            have hu_mem : u ∈ A' := (Finset.mem_filter.mp hu_A0).1
            have hu3 : ¬ 3 ∣ u := (Finset.mem_filter.mp hu_A0).2
            have hu1 : u ≠ 1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu_R)
            have hu2 : u ≠ 2 := Finset.ne_of_mem_erase hu_R
            have hu_pos := hA'_pos u hu_mem
            have hu_ge4 : 4 ≤ u := by omega
            have hu_min : ∀ a ∈ A', ¬ 3 ∣ a → a ≠ 1 → a ≠ 2 → u ≤ a := by
              intro a ha ha3 ha1 ha2
              exact Finset.min'_le R a (Finset.mem_erase.mpr ⟨ha2, Finset.mem_erase.mpr ⟨ha1, Finset.mem_filter.mpr ⟨ha, ha3⟩⟩⟩)
            by_cases h2u : 2 * u ∈ A'
            · -- Since 2*u ∈ A0 \ {1, 2, u}, A0 has ≥ 4 elements, so n ≠ 5, hence n = 8!
              have h2u_A0 : 2 * u ∈ A0 := Finset.mem_filter.mpr ⟨h2u,
                fun h => hu3 ((Nat.Prime.dvd_mul Nat.prime_three).mp h |>.resolve_left (by decide))⟩
              have h2u_R : 2 * u ∈ R := Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, h2u_A0⟩⟩
              have hR_ge2 : 2 ≤ R.card := by
                have hsub : ({u, 2 * u} : Finset ℕ) ⊆ R := by
                  intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl <;> assumption
                have := Finset.card_le_card hsub
                rw [Finset.card_pair (by omega)] at this
                exact this
              have hn8 : n = 8 := by omega
              exact lemma5_card_eight hA'_pos (hA'_card.trans hn8) hv1_3 hv1_pos hA1_pair h1 h2
                hu_mem h2u hu3 hu_ge4 hu_min
            · exact lemma_two_u_not_mem hA'_pos h1 h2 hu_mem hu3 hu_ge4 hu_min h2u
          · exact lemma_two_not_mem hA'_pos h1 h2
        · exact lemma3_one_not_mem hA'_pos (Finset.card_pos.mp (by omega)) hA'_gcd h1
      · -- v2 ≠ 2 * v1: divide by g = gcd(v1, v2) and apply two_elem_both_in_slice
        set g := Nat.gcd v1 v2
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v2 hv1_pos
        set a1 := v1 / g
        set a2 := v2 / g
        have ha1_pos : 0 < a1 := Nat.div_pos (Nat.le_of_dvd hv1_pos (Nat.gcd_dvd_left v1 v2)) hg_pos
        have ha12_lt : a1 < a2 := by
          have h1 : g * a1 = v1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left v1 v2)
          have h2 : g * a2 = v2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right v1 v2)
          nlinarith
        have ha_cop : Nat.Coprime a1 a2 := Nat.coprime_div_gcd_div_gcd hg_pos
        have ha_ne12 : ¬ (a1 = 1 ∧ a2 = 2) := by
          rintro ⟨h1, h2⟩
          have hv1g : v1 = g := by
            have := Nat.mul_div_cancel' (Nat.gcd_dvd_left v1 v2)
            rw [show v1 / g = a1 from rfl, h1, mul_one] at this; exact this.symm
          have hv2g : v2 = 2 * g := by
            have := Nat.mul_div_cancel' (Nat.gcd_dvd_right v1 v2)
            rw [show v2 / g = a2 from rfl, h2] at this; linarith
          exact hv2_eq (by omega)
        obtain ⟨y, hy1, hy2⟩ := two_elem_both_in_slice ha1_pos ha12_lt ha_cop ha_ne12
        set x : ℝ := y / (g : ℝ)
        have hfx : fA A1 x = 4 / 3 := by
          rw [hA1_pair, fA, Finset.sum_pair hv12]
          have h1 : (v1 : ℝ) * x = (a1 : ℝ) * y := by
            have : (v1 : ℝ) = (g : ℝ) * (a1 : ℝ) := by
              exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left v1 v2)).symm
            simp only [x]; rw [this]; field_simp [show (g : ℝ) ≠ 0 by positivity]
          have h2 : (v2 : ℝ) * x = (a2 : ℝ) * y := by
            have : (v2 : ℝ) = (g : ℝ) * (a2 : ℝ) := by
              exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right v1 v2)).symm
            simp only [x]; rw [this]; field_simp [show (g : ℝ) ≠ 0 by positivity]
          rw [h1, h2, f, f, ite_eq_left hy1, ite_eq_left hy2]; ring
        have h3 := fA_third_sum A' x
        by_contra hle
        push Not at hle
        linarith [hle x, hle (x + 1 / 3), hle (x + 2 / 3)]

end BourgainProof

/--
Bourgain [Bo97, Proposition 1.3] further improved the lower bound to $(n+2)/3$
for sets of $n \geq 3$ positive integers. The size restriction appears in the proof on p. 76;
the set $\{1,2\}$ shows why it cannot be omitted.
-/
theorem erdos_792.variants.bourgain (A : Finset ℤ)
    (h_positive : ∀ a ∈ A, 0 < a) (h_card : 3 ≤ A.card) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card + 2 ≤ 3 * B.card := by
  set AN : Finset ℕ := A.image Int.toNat
  have hinj : Set.InjOn Int.toNat (A : Set ℤ) := by
    intro a ha b hb hab
    have ha0 := h_positive a ha
    have hb0 := h_positive b hb
    omega
  have hAN_card : AN.card = A.card := Finset.card_image_of_injOn hinj
  have hAN_pos : ∀ a ∈ AN, 0 < a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨z, hz, rfl⟩
    have := h_positive z hz; omega
  obtain ⟨x, hx⟩ := exists_fA_ge_two_thirds A.card h_card AN hAN_card hAN_pos
  set BN := slice AN x
  set B : Finset ℤ := BN.image (fun a : ℕ => (a : ℤ))
  refine ⟨B, ?_, isSumFree_slice_int AN x, ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    have ha_AN : a ∈ AN := slice_subset AN x ha
    rcases Finset.mem_image.mp ha_AN with ⟨w, hw, rfl⟩
    have hw0 := h_positive w hw
    have : (w.toNat : ℤ) = w := Int.toNat_of_nonneg (le_of_lt hw0)
    rwa [this]
  · have hB_card : B.card = BN.card := Finset.card_image_of_injective _ Nat.cast_injective
    rw [hB_card]
    rw [fA_eq, hAN_card] at hx
    have : (A.card : ℝ) + 2 ≤ 3 * (BN.card : ℝ) := by linarith
    exact_mod_cast this

end Erdos792
