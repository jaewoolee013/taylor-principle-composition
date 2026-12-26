# Policy composition and the generalized Taylor principle

**Jaewoo Lee · Lean 4 research note · 26 December 2026**

Two policies in the same economy can have identical long-run feedback and different determinacy properties. This note studies the contemporaneous inflation and output rule in [Bhattarai, Lee and Park, Dallas Fed Working Paper 152, §3.2.4](https://www.dallasfed.org/-/media/documents/research/international/wpapers/2013/0152.pdf). See also the [2014 article](https://doi.org/10.1016/j.jedc.2014.09.022). The model specification follows the working paper. The formal results refer to that specification.

## An exact example

Let p and y denote the weights on inflation and output. The total response is G = p + (1−g)(1−b)y / [k(v+1)]. The definitions and admissibility constraints are in [Defs](BLP/Defs.lean) and [Mix](BLP/Mix.lean). Hold habit h = 99/100, indexation g = 199/200, smoothing r = 249/250, discount b = 9/10, slope k = 109/4851000 and inverse Frisch elasticity v = 6 fixed.

| Policy | p | y | G | Roots inside, on and outside the unit circle |
| --- | ---: | ---: | ---: | --- |
| A | 2141/2180 | 1/10 | 13/10 | 1, 0, 4 |
| B | 362/545 | 1/5 | 13/10 | 3, 0, 2 |

[Pair](BLP/Pair.lean) proves both root counts. Only B has the strict split. The distinction is important when interpreting a result that rules out multiple stable solutions. Such a result alone leaves existence open.

## Which changes preserve determinacy?

[Weights](BLP/Weights.lean) proves that starting from a rule with the strict split, raising or maintaining both G and the output weight preserves that split, with the rest of the economy fixed. The direct inflation weight can fall. [Determinacy](BLP/Determinacy.lean) specifies the connection between the strict condition and the model's determinacy criterion.

[AllRules](BLP/AllRules.lean) tests an entire class of rules. All nonnegative policies with G greater than one satisfy the strict condition exactly when hgr ≤ b or the polynomial J for the base rule (1,0) is nonnegative at the specified pivot. The base rule is a test point on the boundary. [CircleDefs](BLP/CircleDefs.lean) gives the polynomial. [Band](BLP/Band.lean) studies variation in the slope.

This edition covers the formal model and its exact example. It omits grid counts, empirical applications, figures and the journal manuscript. No causal conclusion about actual central bank policy follows from this model comparison.


## Reproduction

This source snapshot contains a short account and the Lean formalization. Use a clean copy with Git and elan, the Lean toolchain specified in `lean-toolchain` and the Mathlib revision pinned in `lake-manifest.json`. The first run needs network access and sufficient memory and disk for Mathlib. From this directory, run each step in order and stop on error.

```sh
shasum -a 256 -c SHA256SUMS.txt
lean --version
lake exe cache get
LEAN_NUM_THREADS=2 lake build BLP
lake env lean ProofCheck.lean
```

Linux users can replace `shasum -a 256` with `sha256sum`. The cache step is optional. The last command prints the axioms of selected results. Check each line against the allowed set `propext`, `Classical.choice`, `Quot.sound`. The individual theorem statements and definitions specify the scope of the formal results. A build cannot establish the match to a reference paper, empirical validity or originality.

## Provenance

GPT developed the analysis, formalization and this source note under project direction by Jaewoo Lee. The snapshot contains research materials released for inspection. It makes no claim of peer review, journal acceptance or priority.
