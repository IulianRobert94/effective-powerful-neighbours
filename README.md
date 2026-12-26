# Effective bounds for powerful neighbours and primitive sums of full integers


**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)


[Research note (PDF)](paper/effective-powerful-neighbours.pdf) · [LaTeX](paper/effective-powerful-neighbours.tex) · [Lean audit](FixedGap.lean) · [Checked output](verification/Lean.txt)

A positive integer is $k$-full if every prime dividing it occurs at least $k$ times. We include $1$. Write $A$ for a cube-full integer and $B$ for a powerful integer. Let $K=|A-B|>0$ and $G=\gcd(A,B)$.

**Main gap bound, checked in Lean 4**

$$
A G^{14}<2^{509} K^{55}.
$$

In fact at least one of the following bounds holds, where $\operatorname{rad}(K)$ multiplies the distinct primes dividing $K$.

$$
A < 2^{509} G\operatorname{rad}(K)^{55}
\quad\text{or}\quad
A^6 < 2^{1260} G K^5\operatorname{rad}(K)^{55}.
$$

For [Erdős problem 366](https://www.erdosproblems.com/366), this proves $n+1<2^{509}$ if $n>0$ is powerful and $n+1$ is cube-full. The same cutoff on the cube-full entry holds in the reverse orientation. **The existence question remains undecided by this proof.** The finite interval is much larger than the search reported by [Jain](https://doi.org/10.5281/zenodo.25139770). No external search enters the formal results.

## Primitive sums of full integers

Let $X+Y=Z$ with nonzero signed integers and $\gcd(|X|,|Z|)=1$. If $|X|$ is 3-full, $|Y|$ is 2-full and $|Z|$ is $r$-full, then $\max(|X|,|Y|,|Z|)<2^N$.

| Minimum $r$ | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|---:|
| $N$ | 6174 | 2481 | 1798 | 1448 | 1235 | 1142 |

These indices allow arbitrary prime orders above the indicated thresholds. The argument combines a quartic estimate controlling one summand with a second estimate controlling the gap. A prime of order at least 18 in the primitive gap has zero charge in the quartic estimate. See [the formula for the local cost](FixedGap/Points.lean) and [the two-point comparison](FixedGap/DualHeight.lean).

## What to check

| Statement | File |
|---|---|
| Equivalence with the finite version of the catalogue question, with an explicit check of the definition of fullness | [Catalogue.lean](FixedGap/Catalogue.lean) |
| The constant 509 and both unit-gap orientations | [Bounds.lean](FixedGap/Bounds.lean) |
| Common divisors, signed estimates and the gap radical | [Gap.lean](FixedGap/Gap.lean) |
| Six unconditional primitive signatures | [Profiles.lean](FixedGap/Profiles.lean) |
| Local estimates, including shallow prime orders | [Points.lean](FixedGap/Points.lean) |
| Quartic height inequality | [Height.lean](FixedGap/Height.lean) |

## Verification

The compiler and package revisions are pinned. With elan installed, run the following in a fresh checkout.

```sh
lake exe cache get
lake build
lake env lean FixedGap.lean
```

The cache step is optional. The local build completed with warnings treated as errors for the project. Each of the 20 audited declarations lists only `propext`, `Classical.choice` and `Quot.sound`. The proof uses no admitted steps, custom axioms, native decision procedures or external numerical hypotheses. The [Lean output](verification/Lean.txt) includes the statement of the finite reduction.

The proof imports the cyclic theorem in [OpenAI's Beal formalization](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md) through [Mingze Gao's Project 04](https://github.com/JonahGao786/consecutive-higher-powerful-integers/tree/4043c44cd9357a55945f36d2ea1b0632eda022e5). Gao's code supplies local and global tools. Several modules adapt his quartic proofs. See [NOTICE](NOTICE) and [the bibliography](PRIORITY.md) for precise credits and a comparison with lower numerical cutoffs in the literature. Historical priority is unconfirmed.


[GitHub Actions](https://github.com/IulianRobert94/effective-powerful-neighbours/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/effective-powerful-neighbours) · [Bibliographic record](PRIORITY.md)

OpenAI Codex was used as a research, proof development, verification and writing tool.
