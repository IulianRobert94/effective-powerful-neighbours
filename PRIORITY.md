# Provenance and comparison with earlier work


**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)


This record concerns a complete Lean proof of explicit inequalities. It makes no claim to a first solution of [Erdős 366](https://www.erdosproblems.com/366). The finite existence question is a separate task.

## Statement check

The [Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/ErdosProblems/366.lean) asks for $n>0$ with $n$ 2-full and $n+1$ 3-full. The one-line [definition of Nat.Full](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjecturesForMathlib/Data/Nat/Full.lean) is reproduced in a local namespace in [Catalogue.lean](FixedGap/Catalogue.lean). The file proves equivalence to the divisibility predicate and then equivalence of the existence proposition to its restriction $n+1<2^{509}$. Only the restriction is established.

## Results used

- [OpenAI's Lean project and its scope](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md) provide the proved cyclic input and local tests. The dependency is the specific Lean theorem, independent of stronger spectral comparisons in the surrounding manuscripts.
- [Mingze Gao, Project 04](https://github.com/JonahGao786/consecutive-higher-powerful-integers/tree/4043c44cd9357a55945f36d2ea1b0632eda022e5) supplies the interface, arithmetic lemmas, quartic flags and the basis of several files adapted here. See [NOTICE](NOTICE). Its [Palomar record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000028) concerns Gao's work. Its $2^{205}$ bound assumes **both** neighbours are 3-full. It also proves nonexistence for consecutive positive orders $a,b\ge 3$ with $a+b\ge 8$.
- The quartic geometry has precedents in [Hotta, §§8–9](https://hexagonmath.org/2612.02415v1) and [Pineda Montoya, §3](https://hexagonmath.org/pdf/2612.06748v1). The contribution examined here is the signed lift, paired local inequalities including denominators and small prime orders, their combination with a quadratic comparison, and the formal deduction of the displayed bounds.

## Earlier bounds and announcements

| Source | Distinction |
|---|---|
| [DeLise](https://hexagonmath.org/2612.03010v1) | Gives a smaller conditional bound. His abstract Lean model keeps the analytic input as hypotheses. |
| [justin](https://hexagonmath.org/pdf/2612.02830v1), [An](https://github.com/dawncx0825/JSP000302-Erdos366), [Pineda Montoya](https://hexagonmath.org/pdf/2612.06748v1) | These manuscripts report cutoffs below the one here, using other spectral inputs. Their smaller unit-gap estimates are intended to meet enumerations. |
| [Jain](https://doi.org/10.5281/zenodo.25139770), [Cameron](https://github.com/CameronBenT93/erdos-366) | Independent search records. They are outside this proof. |
| [theofilxeff](https://github.com/theofilxeff/erdos_366) | A different formal bound assuming Baker's explicit abc inequality. |
| [TauCeti suggested statements](https://github.com/TauCetiProject/TauCetiRoadmapJobs/blob/3e214c08f9340081f0eef814cd22f26b293a06f3/packages/ExplicitConsequencesOfAbcPartII/Suggested.lean) | Includes a neighbouring-pair bound conditional on a stated abc estimate. |

## Literature search

On 26 December 2026 the search considered public manuscripts, the [ProofXiv summary](https://proofxiv.org/problems/erdos-problem-366-erdos-366), the catalogue, GitHub code and Palomar records. Terms included “powerful neighbours”, “cube-full”, “Erdos366”, “IsKFull 2”, “primitive sums”, “13-full”, “(2,3,13)”, “spectral height” and “Lean”. No earlier complete Lean derivation was identified for this particular combination of general $(2,3)$ estimates and the six quantitative full-integer signatures. Finiteness of primitive signatures in this range is also a consequence of abc. This search cannot establish that no equivalent proof or sharper bound exists. No peer review is implied.

[Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/effective-powerful-neighbours) · A Zenodo DOI has not been assigned to this version. OpenAI Codex assisted as a research and verification tool.

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/effective-powerful-neighbours/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/effective-powerful-neighbours/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.
