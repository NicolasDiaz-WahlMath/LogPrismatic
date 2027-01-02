# LogPrismatic

A Lean 4 library on log prisms and logarithmic prismatic crystals. It is built on [Mathlib](https://github.com/leanprover-community/mathlib4) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti), and uses Tau Ceti's δ-rings, prisms and prelog prisms. If all log structures are trivial, the theory is the one without log structures.

The statements and proofs are written out in [`proofs.md`](proofs.md), with the name of the Lean theorem for each of them. The mathematics follows Koshikawa, Bhatt–Scholze and Du–Liu–Moon–Shimizu; precise references are given there.

## What is proved in Lean

There is no `sorry`, and only the three standard axioms of Lean are used.

| Section of `proofs.md` | Content | Main names |
|---|---|---|
| 1, 2 | log rings, the associated log ring, δ_log on it; the category of prelog prisms, strict maps, flat base change | `IsLogRing`, `DeltaLogStructure.existsUnique_logification`, `PrelogPrismCat`, `PrelogPrism.flatBaseChange` |
| 5 | the flat topology on any category with a functor to bounded prisms; prismatic crystals, vector bundles and F-crystals, and their description by descent data | `flatTopology`, `PrismaticCrystal`, `PrismaticFCrystal`, `PrismaticFCrystal.cech` |
| 5.1 | over a bounded prism, a (p, I)-adically complete module that is flat modulo every power of (p, I) is completely flat | `Prism.IsBounded.isCompletelyFlatModule_iff` |
| 6 | log prisms over a chart P → R; independence of the chart | `ChartedLogPrism`, `ChartedLogPrism.isEquivalence_restrict` |
| 7 | adjoining elements with prescribed δ to a bounded prism is free modulo every power of (p, I), with a basis; crystals on the log site over a chart are modules with descent data, for example over the Breuil–Kisin prism | `BoundedPrismCat.exists_isUniversalSolution`, `ChartedLogPrism.IsFramed.fCrystalEquivalence`, `Prism.isFramed_breuilKisin_log` |
| 8 | log structures as sheaves on the étale site of Spf A, and the comparison with charts | `SheafLogPrism.toCharted` |
| 9 | the log site of a ring with any log structure; étale descent for crystals; no global chart is needed | `LogPrismOver`, `LogPrismOver.isEquivalence_fCrystalToDatum` |
| 10 | cohomology of prismatic and log prismatic crystals: no higher cohomology on the objects of the site, and an explicit Čech complex for the whole site; a class over the log point that comes from the log structure; the same over a base log prism, with flat base change | `IsCoverAcyclic.subsingleton_ext`, `IsCechObject.cohomologyEquiv`, `ChartedLogPrism.IsFramed.cohomologyEquiv`, `RelativeLogPrism.IsFramed.exists_isBaseChangeMap_cohomology` |
| 11.1 to 11.10 | the log site of a formal scheme with a log structure, affine or not; crystals and F-crystals on it are crystals on the members of an open cover with descent data on the intersections | `LogPrismOverFunctor`, `FormalScheme.points`, `LogPrismOverFunctor.isEquivalence_fCrystalToDatum_openCover` |
| 11.11 to 11.14 | the étale site of a p-adic formal scheme, which has the same sheaves as that of its special fibre; log structures on it; the strict site of Du–Liu–Moon–Shimizu, and that it has the same crystals and F-crystals as the log site above | `FormalScheme.etaleSheafEquiv`, `FormalScheme.isEquivalence_toEtaleLog`, `FormalScheme.isEquivalence_strictSiteFunctor`, `FormalScheme.isEquivalence_restrict_fCrystal_strictSite` |
| 7.9, 9.12 and 11.15 | the semistable case: étale algebras over W(k)[T_1, …, T_d]/E(T_1⋯T_m) have prisms that are framed objects of the log site; F-crystals on the strict site of a semistable formal scheme are modules with Frobenius over these prisms, with descent data | `isFramedChart_semistable`, `FormalScheme.IsSemistable`, `FormalScheme.IsSemistable.exists_fCrystal_strictSite_equivalence` |

Each definition has a test that would fail if the definition were wrong (folder `LogPrismatic/Examples`).

## What is only on paper

- That every étale scheme over the special fibre of a p-adic formal scheme X lifts to X (a part of 11.11(b)). In Lean it is proved only for affine X. For general X it is proved that the étale sites have the same sheaves.
- That the log structure 𝒪 ∩ 𝒪[1/p]^× of a semistable formal scheme has the usual charts. In Lean these charts are the definition of a semistable log structure.
- Some tests and remarks. Each section on Lean files ends with a list of what is not formalized, and of the differences between Lean and the text.

Not contained at all: comparisons with étale, crystalline and de Rham cohomology, and log structures on X that the maps Spf(A/I) → X respect only up to a map that is not strict.

## How it was made

The Lean code and `proofs.md` were written by Claude, an AI model of Anthropic, in work directed by Nicolas Diaz-Wahl. Lean checks the proofs, but not that the definitions are the intended ones. This is what the tests and the references are for. Corrections are welcome.

## Relation to Tau Ceti

This is not a repository of the Tau Ceti project, and that project has not reviewed it. The library uses Tau Ceti's namespace `TauCeti`, its names and its layout of folders, so that parts of it can be offered there without rewriting. The tables in `proofs.md` name the item of Tau Ceti's roadmaps that each file belongs to. Where Tau Ceti has a definition or theorem, it is used and not repeated.

## Build

Lean is installed with [elan](https://github.com/leanprover/elan).

```sh
lake exe cache get                                   # compiled Mathlib
lake cache get --package=TauCeti --mappings-only     # compiled Tau Ceti
lake build --wfail                                   # warnings are errors
lake env lean scripts/Axioms.lean                    # checks the axioms
```

The versions of Lean, Mathlib and Tau Ceti are fixed in `lean-toolchain` and `lakefile.toml`.

## License

Apache 2.0, see [`LICENSE`](LICENSE). It is the license of Mathlib and Tau Ceti.
