# Smooth cofactors in Erdős problem 700(i)

[![Lean verification](https://github.com/jrusakie/erdos-700/actions/workflows/lean.yml/badge.svg)](https://github.com/jrusakie/erdos-700/actions/workflows/lean.yml)

**Juan Rusakiewicz Serna** · 23 December 2026 · Research note

[Read the paper](cofactors.pdf) · [LaTeX source](cofactors.tex) · [Lean proofs](lean/Cofactors.lean) · [Problem statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/700.lean)

For composite $n$, let $P(n)$ be its largest prime factor and put

$$
f(n)=\min_{1<k\le n/2}\gcd\left(n,\binom{n}{k}\right).
$$

## Result

There is a single set of primes $p$ of relative density one for which $f(mp)=m$ holds simultaneously for all integers $m\ge 2$ satisfying

$$
\log m \cdot \log P(m) \le \frac{\log p}{64}.
$$

In particular, for a fixed bound $y\ge 2$ on the prime factors of $m$, the cofactor can grow as large as $p^{1/(64\log y)}$. The paper also bounds the first failure among powers of two. A full characterization of equality remains open.

[Yi Yu](https://doi.org/10.5281/zenodo.24733426) proved a simultaneous range up to $\exp(\sqrt{\log p}/20)$. [Jonathan Agustin](https://doi.org/10.5281/zenodo.25105217) treated a particular cofactor and gave sufficient progressions for fixed cofactors. This note uses concentration of the digit sums of individual multiples to make the range depend on the largest prime factor of the cofactor.

## Verification

Run the following command at the repository root with Python 3.10 or later and Lean's Elan toolchain manager available.

```sh
bash verify.sh
```

The script checks exact binomial coefficient examples, builds the Lean project, inspects the axiom lists and replays the local Lean module. Lean and Mathlib are pinned to 4.34.1. The optional flag `--fresh` requests a transitive replay.

* `Cofactors.divisibility` deduces divisibility of the scaled binomial coefficients from the digit-sum hypotheses.
* `Cofactors.equality` reduces the original minimum to that divisibility condition when the scaling factor is a prime larger than the cofactor.
* `Cofactors.balanced_equality` combines these two steps.

The concentration argument, exceptional count and binary obstruction are proved in the paper. The numerical examples in [check.py](check.py) test the arithmetic reductions. To rebuild the PDF, run `tectonic cofactors.tex`.

## Attribution

OpenAI Codex (GPT-6) developed and wrote the argument, formalization and tests under the author's direction. This AI-assisted draft awaits independent mathematical review. Please identify the revision when citing the note.
