# Policy composition and the generalized Taylor principle

**Jaewoo Lee · 27 December 2026 · v0.2.0**

[Read the three-page research note](Taylor-Note.pdf) · [Main theorem](BLP/Main.lean) · [Exact policy pair](BLP/Pair.lean) · [Repeated root](Double.lean)

Two monetary policy rules can give the same long-run response to inflation and have very different implications for equilibrium. In the example below, each rule admits at most one stable solution. Only one gives a bounded path for every initial history.

The question comes from [Bhattarai, Lee and Park, Dallas Fed Working Paper 152 (2013), §3.2.4](https://www.dallasfed.org/-/media/documents/research/international/wpapers/2013/0152.pdf#page=10). See also the [2014 journal article](https://doi.org/10.1016/j.jedc.2014.09.022). The equations here follow the working paper's contemporaneous inflation and output rule. The stability criterion below specifies the interpretation used in this study.

## What is unique?

Write the responses to inflation and output as $p$ and $y$. Define

$$
G = p + \frac{(1-b)(1-g)}{k(1+v)}y.
$$

In the [parameter domain](BLP/Defs.lean), habit $h$, indexation $g$, interest-rate smoothing $r$ and discount $b$ lie strictly between zero and one. The slope $k$ and inverse Frisch elasticity $v$ are positive. Both policy coefficients are nonnegative.

**If $G>1$, there is at most one stable solution.** Fix the probability space, information flow, initial output, inflation and interest-rate lags, and all three input processes. Solutions must be adapted and have uniformly bounded first absolute moments. Under these assumptions, solutions agree almost surely at all dates. See [the equations and moment bound](BLP/Real.lean) and [`no_indeterminacy`](BLP/Main.lean). The conclusion leaves existence open.

For the shockless perfect-foresight model, [strict determinacy](BLP/Determinacy.lean) means that every initial history admits a unique bounded path and each such path converges to zero. [Three root configurations](BLP/Results.lean) are possible when $G>1$. Roots are counted with multiplicity.

| Inside, on, outside the unit circle | Bounded paths in the shockless model | Strict determinacy |
| --- | --- | --- |
| 3, 0, 2 | Each initial history admits one path, which decays to zero. | Yes |
| 1, 2, 2 | Each initial history admits one path. Some paths oscillate indefinitely. | No |
| 1, 0, 4 | Only histories in a one-dimensional subspace admit a path. | No |

The [boundary proof](BLP/Boundary.lean) and [exact example](BLP/Frontier.lean) treat the unit pair separately. At a repeated exterior root, the second restriction on the current choices comes from a derivative. [The new example](Double.lean) has a double root at 2. Copying a row gives a zero determinant, while using its derivative gives $-25/12$. The [general determinant argument](BLP/Jump.lean) uses [divided differences](BLP/Rows.lean) and a [rank certificate](BLP/Rank.lean).

## Two rules with the same long-run response

Fix $h=99/100$, $g=199/200$, $r=249/250$, $b=9/10$, $k=109/4851000$ and $v=6$.

| Rule | Inflation weight $p$ | Output weight $y$ | $G$ | Inside, on, outside |
| --- | ---: | ---: | ---: | --- |
| A | 2141/2180 | 1/10 | 13/10 | 1, 0, 4 |
| B | 362/545 | 1/5 | 13/10 | 3, 0, 2 |

[The policy pair](BLP/Pair.lean) illustrates [the ordering theorem](BLP/Weights.lean). Starting with a strictly determinate rule, weakly increasing both $G$ and $y$ preserves strict determinacy when the other six parameters stay fixed. The direct inflation weight may fall. [AllRules](BLP/AllRules.lean) gives a test covering every admissible rule with $G>1$ in one economy. [Band](BLP/Band.lean) studies how the answer varies with the slope.

## Reproduce the checks

Use Git, elan and Python 3.9 or newer. The first run needs network access to fetch Lean 4.37.0 and the Mathlib dependencies pinned in [lake-manifest.json](lake-manifest.json). Run from a clean copy of the repository root. On Linux, `sha256sum -c SHA256SUMS.txt` also works for the first command.

```sh
shasum -a 256 -c SHA256SUMS.txt
lean --version
lake exe cache get
lake env python3 -B verify.py
```

[The verifier](verify.py) compiles all 61 project modules in a fresh temporary directory using the cached external dependencies. It checks [theorem signatures](Signatures.lean), inspects [116 axiom lists](ProofCheck.lean), [audits every project declaration](Audit.lean) and replays the modules through the Lean kernel. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The direct compilation route avoids repeated dependency warnings on large builds.

For a quick check of the numerical examples alone, run `python3 check_examples.py`. This [standard-library script](check_examples.py) derives the transition matrix, computes its characteristic polynomial with rational arithmetic and counts roots using the Cayley transform and a Routh table. It also checks the derivative minor. The note uses $u=1/3800$ and the Lean proof uses $u=13/50000$ for the policy pair. The script verifies the signs at both points.

## Scope and authorship

This edition retains the original Lean library from v0.1.0 and adds the research note, a repeated-root example and verification tools. The note condenses the argument. The Lean statements specify exactly what has been formalized. Grid experiments and the longer manuscript are outside this release. The examples establish possibilities in the model and support no empirical or welfare ranking.

Jaewoo Lee directed the project. OpenAI GPT developed the derivations, formalization, checks and text. The materials are available for inspection. Peer review, originality and correspondence with the authors' intended interpretation are separate questions from formal verification.
