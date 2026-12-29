# Erdős Problem #792: Bourgain's (n+2)/3 Sum-Free Subset Lower Bound

## Overview & Original Problem
A subset $B \subseteq \mathbb{Z}$ is *sum-free* if $(B + B) \cap B = \emptyset$, i.e., there are no $a, b, c \in B$ with $a + b = c$. Erdős (1965) proved by an averaging argument that every finite set $A$ of $n$ non-zero integers contains a sum-free subset of size at least $n / 3$, and Alon and Kleitman (1990) improved this to $(n + 1) / 3$.

Jean Bourgain (1997, Proposition 1.3) proved that every set $A$ of $n \ge 3$ positive integers contains a sum-free subset $B \subseteq A$ with $|B| \ge (n + 2) / 3$ (the condition $n \ge 3$ is necessary since $\{1, 2\}$ has largest sum-free subset of size $1 < 4 / 3$). In 2022, George Shakan gave a short, elementary proof using a mod-3 reduction and explicit non-negative trigonometric kernels.

## Formalized Statement(s)
Target declaration adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/33c6437a25dacc7d4afd14e57c161ad1a862b030/FormalConjectures/ErdosProblems/792.lean) (commit `33c6437a25dacc7d4afd14e57c161ad1a862b030`):
- `Erdos792.erdos_792.variants.bourgain`

- **Scope**: Full unconditional proof of `Erdos792.erdos_792.variants.bourgain` (0 `sorry` in `Solution.lean`; `Challenge.lean` intentionally retains the `sorry` placeholder for Palomar Comparator statement verification).
- **Conditionality**: Unconditional; uses only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Sources & Existing Formalizations
- **Original Theorem**: Jean Bourgain, *Estimates related to sumfree subsets of sets of integers*, Israel Journal of Mathematics **97** (1997), 71–92, Proposition 1.3 (DOI: `10.1007/BF02774026`).
- **Proof Followed**: George Shakan, *On the largest sum-free subset problem in the integers*, arXiv:2207.14210 (2022), https://arxiv.org/abs/2207.14210 (Sections 2 and 4).
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/792.lean` (commit `33c6437a25dacc7d4afd14e57c161ad1a862b030`).
- **Existing Lean Formalizations**: No prior Lean formalization of `Erdos792.erdos_792.variants.bourgain` is known at upstream commit `33c6437a25dacc7d4afd14e57c161ad1a862b030` (note that the weaker $(n+1)/3$ bound `erdos_792.variants.alon_kleitman` has an existing formalization in Palomar Registry `PALOMAR-2026-12-07-000051`).

## Proof Strategy
The formalization in `Solution.lean` implements Shakan's elementary proof by strong induction on $|A| = n \ge 3$ using the slice function $f_A(x) = \sum_{a \in A} (\mathbf{1}_{[1/3, 2/3)}(\{ax\}) - 1/3)$:
1. **Sum-freeness of slices**: For every $x \in \mathbb{R}$, $\{a \in A : \{ax\} \in [1/3, 2/3)\}$ is sum-free.
2. **GCD normalization & mod-3 cases**: Dividing by $\gcd(A)$ gives $\gcd(A') = 1$. For $n \equiv 0, 1 \pmod 3$, $\int_0^1 f_{A'}(x)\,dx = 0$ and negativity on $(0, 1/(3\max A'))$ yield $f_{A'}(x) > 0$, immediately giving $3|B| \ge n + 2$.
3. **Mod-3 reduction for $n \equiv 2 \pmod 3$**: Partitioning $A' = A_0 \sqcup A_1$ by $3 \nmid a$ vs. $3 \mid a$, pigeonhole on $A_0 \pmod 3$ (Lemma 1), the 3-point averaging identity $f_{A'}(x) + f_{A'}(x + 1/3) + f_{A'}(x + 2/3) = 3 f_{A_1}(x)$ (Lemma 2), strong induction on $A_1$, and an elementary Bézout two-element lemma reduce all cases to $n \in \{5, 8\}$ with $A_1 = \{v, 2v\}$.
4. **Elementary trigonometric kernels (no Fourier series)**: Direct interval integration computes $\int_0^1 \cos(2\pi m x) f(ax)\,dx = -\frac{\sqrt{3}}{2\pi} \operatorname{coeff}(a, m)$ via finite geometric sums of roots of unity. Testing $f_{A'}$ against the non-negative kernels $1 - \frac{4}{3}\cos(2\pi u x) + \frac{2}{3}\cos(4\pi u x)$ and $(1 - \cos(2\pi u x))(1 - \cos(2\pi v x))$ (together with the point $x_0 = 1/(6v)$ when $n = 8, u < v$) proves $\sup_x f_{A'}(x) > 1/3$, yielding $3|B| \ge n + 4 > n + 2$.

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao (@dumbjack) directed the project, established the research selection criteria and maintains the repository. Gemini Neon generated and refined the Lean formalization. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.

## License
Apache-2.0 (see `LICENSE`).
