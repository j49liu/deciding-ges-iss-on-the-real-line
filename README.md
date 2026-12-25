# Deciding global exponential stability and input-to-state stability on the real line

Lean 4 companion to Jun Liu’s paper. The [theorem guide](THEOREMS.md)
maps the paper to Lean statements and explains the proofs that take a
different route.

For a scalar drift `f`, the estimate `E(K,c)` requires global forward
existence and the bound $|x(t)| \le K e^{-ct}|x(0)|$. For the forced
equation $\dot x=f(x)+u$, the input is measurable and essentially
bounded on the nonnegative half-line.

| Question | Class | Lean theorem |
|---|---|---|
| Does the specified estimate hold at rate one? | Π⁰₁ | [`verify_complete`](Rates/ClassifyRate.lean) |
| Does some global exponential estimate hold? | Σ⁰₂ | [`ges_complete`](Rates/ClassifyRate.lean) |
| Does an ISS gain exist? | Π⁰₃ | [`iss_complete`](Rates/ClassifyForcing.lean) |
| Does a linear ISS gain exist? | Σ⁰₂ | [`linear_complete`](Rates/ClassifyForcing.lean) |
| Does a computable ISS gain exist? | Σ⁰₃ | [`computable_gain_complete`](Rates/ClassifyGains.lean) |

The first question fixes a rational $K\ge 1$. In the last three rows,
hardness persists with $E(K,1)$ promised for any fixed rational $K>1$.
The linear-gain question also supplies a quadratic gain and transient.
The computable-gain question promises ISS. All five reductions use a
fixed formula with one integer parameter in each row.

[Degree.lean](Rates/Degree.lean) proves that every computably enumerable
Turing degree occurs as the least oracle degree needed to compute a gain.
[Extract.lean](Rates/Extract.lean) characterizes the oracles that can
find exponential constants uniformly on the GES promise.

## Verification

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
