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

/--
Bourgain [Bo97, Proposition 1.3] further improved the lower bound to $(n+2)/3$
for sets of $n \geq 3$ positive integers. The size restriction appears in the proof on p. 76;
the set $\{1,2\}$ shows why it cannot be omitted.
-/
theorem erdos_792.variants.bourgain (A : Finset ℤ)
    (h_positive : ∀ a ∈ A, 0 < a) (h_card : 3 ≤ A.card) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card + 2 ≤ 3 * B.card := by
  sorry

end Erdos792
