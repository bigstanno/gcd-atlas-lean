# GCD Atlas I: A crossing law for GCD-weighted triangle sums

Lean 4 proofs and manuscript. [Read the paper (PDF)](manuscript/GCDAtlas.pdf) · [LaTeX source](manuscript/GCDAtlas.tex)

The repository also holds the second paper, **GCD Atlas II: A high-exponent dichotomy for GCD-weighted triangle sums**: [PDF](manuscript/GCDAtlasII.pdf) · [LaTeX source](manuscript/GCDAtlasII.tex). See [the section below](#gcd-atlas-ii).

GCD Atlas is unrelated to Meta's ATLAS Lean project ([facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean)).

## The question

Give each pair of positive integers the weight `W(i,j) = gcd(i,j)² / (ij)`. For an integer `n` and an exponent `a > 0`, let `S_n(a)` be the sum of `(W(i,j) W(i,n) W(j,n))^a` over ordered pairs `i ≠ j` below `n`. Let `D_n(a)` be the mean of that sum when the weights opposite `n` are randomly permuted. The score is `A_a(n) = S_n(a) / D_n(a)`. For which `a` is the score exactly one?

## Results

Throughout, `n = 2pq` with primes `3 ≤ p ≤ q`.

- **Location of the crossing.** Fix `p`. For every sufficiently large prime `q`, with an explicit threshold, there is exactly one positive `a` with score one. It lies just below `log(8pq) / log p`, and the gap tends to zero as `q` grows. The first two correction terms are identified, with a bound on the remainder.
- **Uniqueness.** There is exactly one positive crossing in each of these ranges: `n ≤ 182`; `n ≥ 5,000,000`; `n ≥ 500,000` with `q ≥ 1582`; and `p = 3` with `q ≥ 25,000`. The score is above one before the crossing, below one after it, and strictly decreasing from the crossing onwards.
- **Where the weight sits.** The share of `S_n(a)` carried by pairs of multiples of `q` tends to 0 for `a < 1/3` and to 1 for `a > 1/3`. At `a = 1/3` and `p = 3` the limiting share is computed exactly.

**What is open.** Uniqueness for every `2pq` is not proved. It is equivalent to explicit score inequalities for 56,721 remaining graphs, the smallest at `n = 186`. The equivalence is proved in Lean. The total 56,721 is an external integer count (`scripts/AWCensus.py`). The paper makes no claim of priority.

## Where to look in the Lean sources

[`lean/CrossingDefs.lean`](lean/CrossingDefs.lean) defines the score directly from `Nat.gcd`, finite sums and real powers. [`lean/CrossingSolution.lean`](lean/CrossingSolution.lean) proves that this agrees with the internal definition and restates the main theorems in those terms, so these two files are the best place to start.

| Result | Theorem in `CrossingSolution.lean` | Main file |
|---|---|---|
| Crossing law with two corrections | `spec_avsSharp` | `AVSSharp.lean` |
| The constant 8 is forced | `spec_auIdentify` | `AUConstant.lean` |
| Uniqueness for `n ≥ 5,000,000` | `spec_atUnique` | `ATMain.lean` |
| Uniqueness for `n ≥ 500,000`, `q ≥ 1582` | `spec_awUnique` | `AWMain.lean` |
| Uniqueness for `p = 3`, `q ≥ 25,000` | `spec_avUnique` | `AVMain.lean` |
| Uniqueness for `n ≤ 182` | `spec_aucUpTo` | `AUCMain.lean` |
| Mass transition at `a = 1/3` | `spec_auBelow`, `spec_auShare` | `AUPhase.lean` |
| Exact limiting share | `spec_avbCoexistence` | `AVBExact.lean` |
| Finite equivalence | `awGlobalIff` | `AWCoverage.lean` |

`lean/` holds these files and everything they import. The namespaces and short module names, including `PrimeAtlas.Spec`, are the working names from the project in which the proofs were developed.

## GCD Atlas II

The second paper studies the same score `A_a(n)` for every `n ≥ 4` as the exponent `a` grows.

- **Dichotomy.** As `a → ∞`, `A_a(n)` tends to `n − 1` for even `n` and `n − 2` for odd `n` when `n` is *persistent*, and to 0 otherwise. Here `n` is persistent when `4 | n` and `3 ∤ n`, or when `n` is odd and has no prime factor strictly between its least prime factor `ℓ` and `2ℓ`.
- **Sharp lower bound.** For persistent `n` the limit is at least 3, with equality only at `n = 4, 5`.
- **Uniform endpoint.** For every persistent `n ≥ 4`, `A_a(n) > 1` for all `a ≥ 2`. For `n = 4, 5, 7, 8, 9, 11, 13` and `n = 21`, `A_a(n) > 1` for all `a > 0`.
- **A later tie.** When the limit is 0 and `A_1(n) > 1`, the score equals one at some `a > 1`. With Study 03 this covers every non-persistent `n` except `n = 2p` with `p ≥ 11` prime. That step uses Study 03's `native_decide` certificates.

The exact decay rate in the non-persistent case, the twice-a-prime section and the numerical sweeps are paper-only, and the paper labels them so.

| Result | Lean name | Main file |
|---|---|---|
| Dichotomy | `Dichotomy.axDichotomy`, `axPersistent`, `axDecay`, `axZeroIff` | `Dichotomy.lean` |
| Sharp bound | `Dichotomy.axSharp` | `Dichotomy.lean` |
| Uniform endpoint `a ≥ 2` | `Dichotomy.Two.persistentTwo` | `AYTwo.lean` |
| All `a > 0`, `n ≤ 13` | `Dichotomy.through13` | `AYSmall.lean` |
| All `a > 0`, `n = 21` | `AX.all21` | `AXAll.lean` |
| Later tie | `Dichotomy.axLaterTie` | `Later.lean` |

All names are in the namespace `Pairing.Work.Growth`. `Spec.lean` states the persistence predicate. The paper's Appendix A lists every declaration it cites. To check the axioms after `lake build`:

```sh
lake env lean scripts/CheckAxiomsII.lean
```

Every line lists only the three standard axioms, except the last one, `Study03.permutationCriterion`, which also lists one axiom for each of its two `native_decide` certificates, `Study03.early_cert` and `Study03.midCert`. The files `replay/ReplayLimits.json`, `replay/ReplayTwo.json` and `replay/ReplaySmall.json` record independent replays of these modules by three proof checkers.

## Build

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.37.0 and Mathlib `b19a33db3379`.

```sh
lake exe cache get
lake build
lake env lean scripts/CheckAxioms.lean
```

The build is long. Four older finite tables (`Finite0` to `Finite3`) each need more than 20 GB of memory, counting swap. On a smaller machine, add swap and build them one at a time first, for example with `lake build Finite0`.

Two optional Python checks need only the standard library:

```sh
python scripts/CheckTables.py   # exact rational recheck of the tables in Appendices B and C
python scripts/AWCensus.py      # recount of the remaining graphs
```

To rebuild the PDF, run `xelatex GCDAtlas.tex` three times in `manuscript/`.

## Axioms

Every result named in a LEAN line of the paper depends on no axioms beyond the three standard ones: `propext`, `Classical.choice` and `Quot.sound`. `scripts/CheckAxioms.lean` prints the list, along with the axioms of the restated theorems in `CrossingSolution.lean`.

Four imported files (`Early03`, `Range03`, `HalfEarly`, `HalfRange`) contain auxiliary finite checks that use `native_decide`, which trusts the Lean compiler. None of the results named in the paper depends on those checks.

## Status

This is a referee copy dated 29 December 2026, awaiting human expert review. AI assistance was used in developing the work.

## License

- **Code** (the Lean sources, the scripts and the build files): [Apache License 2.0](LICENSE).
- **Paper** (the files in `manuscript/`): [Creative Commons Attribution 4.0 International (CC BY 4.0)](manuscript/LICENSE).
