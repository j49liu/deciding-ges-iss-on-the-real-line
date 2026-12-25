# Deciding global exponential stability and input-to-state stability on the real line

Lean 4 formalization of Jun Liu’s paper
[Hexagon 2612.07905v1](https://hexagonmath.org/abs/2612.07905) (December 2026).
The public record may be unavailable during review.

The [theorem guide](THEOREMS.md) maps the paper’s results to Lean statements
and explains where the proofs differ. The paper cites
[revision `fea79c1`](https://github.com/j49liu/deciding-ges-iss-on-the-real-line/tree/fea79c1c98982fb87045b1710254c336fe715753).

## Main results

For $\dot x=f(x)$, write $E(K,c)$ if every solution exists for all $t\ge 0$
and satisfies $|x(t)|\le K e^{-ct}|x(0)|$. Global exponential stability
(GES) means that some $K\ge 1$ and $c>0$ give this estimate.

Suppose $E(K,1)$ holds. Can we decide whether $\dot x=f(x)+u$ is
input-to-state stable (ISS) for measurable, essentially bounded inputs?
For $K=1$, the answer is always yes, with gain $\gamma(s)=s$.
For every fixed rational $K>1$, no algorithm can always decide ISS.

The input is a finite integer polynomial in $x$, $\sin(x^j)$ and
$\sin(x\sin(x^j))$ for positive integers $j$, with $f(0)=0$.
All five problems below are undecidable. Each is complete for the
indicated class under computable many-one reductions.

| Question | What is guaranteed | Class | Lean theorem |
|---|---|---|---|
| Does $E(K,1)$ hold? | Rate one is attainable with some prefactor | Π⁰₁ | [`verify_complete`](Rates/ClassifyRate.lean#L133) |
| Does GES hold? | Global asymptotic stability | Σ⁰₂ | [`ges_complete`](Rates/ClassifyRate.lean#L54) |
| Does ISS hold? | $E(K,1)$ | Π⁰₃ | [`iss_complete`](Rates/ClassifyForcing.lean#L115) |
| Does a linear ISS gain exist? | $E(K,1)$ and an ISS estimate with gain $2s+4s^2$ | Σ⁰₂ | [`linear_complete`](Rates/ClassifyForcing.lean#L122) |
| Does a computable ISS gain exist? | $E(K,1)$ and ISS | Σ⁰₃ | [`computable_gain_complete`](Rates/ClassifyGains.lean#L9) |

The first row fixes a rational $K\ge 1$. The last three fix any rational
$K>1$. For each row, a single formula with one integer parameter suffices
for the hardness proof.

[Degree.lean](Rates/Degree.lean) proves that every computably enumerable
Turing degree occurs as the least oracle degree needed to compute a gain.
[Extract.lean](Rates/Extract.lean) characterizes the oracles that can
find exponential constants uniformly on the GES promise.

## Verification

The [audit](verification.txt) checked 2,883 declarations across 119 local
modules. All 86 named checks passed. OpenAI Codex assisted in developing
and checking the formalization.

Install [Elan](https://github.com/leanprover/elan) and use Python 3.
From the repository root run

```sh
bash fetch-proofs.sh
lake exe cache get
python3 verify.py
```

The fetch script checks out the single-fold proof under `.lake/proofs`.
Lake builds the imported modules from the pinned sources. For a checkout
with dependencies already installed, `python3 verify.py` suffices. The
script builds [Rates.lean](Rates.lean), runs [Audit.lean](Audit.lean)
and checks the coverage of the audit. Lean inspects the transitive axiom
dependencies of every declaration in the local `Rates` and `Scalar`
modules, including private lemmas. Only `propext`, `Classical.choice`
and `Quot.sound` are allowed. See the [verification output](verification.txt).

The project uses Lean 4.34.1, [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)
and the [polynomial single-fold representation theorem](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/SingleFold).
The arithmetic construction imports `OAI.NumberTheory.SingleFold.Main`.
The proof has no dependence on Schanuel’s conjecture.

The [Scalar](Scalar) directory contains the required modules from
[Deciding stability on the real line](https://github.com/j49liu/deciding-stability-on-the-real-line/tree/ebde3107725667a48bfe18400d2dfa66edb49d19).
The new files in [Rates](Rates) include the scalar dynamics, the arithmetic
encoding, the reductions and the oracle algorithms. The formalization
proves statements about algorithms, their termination on the promised
domains, and their correctness. It supplies no general-purpose numerical
stability solver.

## Citation

```bibtex
@misc{Liu2026DecidingGESISS,
  author = {Liu, Jun},
  title = {Deciding global exponential stability and input-to-state stability on the real line},
  year = {2026},
  howpublished = {Hexagon 2612.07905v1},
  url = {https://hexagonmath.org/abs/2612.07905}
}
```
