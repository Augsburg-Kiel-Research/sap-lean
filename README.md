# Uniform storage allocation in Lean

Klaus Jansen and Tobias Mömke · [Citation](CITATION.cff)

We prove two results for the uniform storage allocation problem (SAP)
in Lean 4.37.0. A deterministic polynomial-time algorithm achieves an
approximation factor strictly below $3/2$ at the given capacity.
Approximating within $168/167$ is NP-hard even for polynomially bounded
integer data.

| Theorem | Result | Import |
| --- | --- | --- |
| [`SAP.approximation`](SAPKB/Machine.lean) | Deterministic polynomial-time $(3/2-2^{-128})$-approximation at the original capacity | `SAP` |
| [`SAP.Lower.np_hard`](SAPUG.lean) | NP-hardness within every fixed $1 \leq \rho < 1107412/1100819$, including $168/167$ | `SAPUG` |
| [`SAP.inapproximability`](SAPUG.lean) | A polynomial-time approximation in this hardness range implies P = NP | `SAPUG` |

[The model](SAP/Basic.lean) adds profits and a uniform capacity to an
instance of [dynamic storage allocation (DSA)](https://github.com/Augsburg-Kiel-Research/dsa-lean).
Labels distinguish tasks with identical data.
A solution assigns a fixed address interval to each selected label.
The approximation inequality compares its profit to **every feasible
packing at real addresses**. Returned addresses are rational.

## Machine model

[The specification](SAP/Guarantee.lean) uses one deterministic multitape
machine for all inputs. It reads a capacity and a list of quadruples
$(s_i,t_i,h_i,p_i)$ giving the start, stop, height and profit. All five
quantities use CSLib's binary rational encoding. The output has a
selection bit and a rational address for each record, in the same order.
The polynomial bound is in the length of the encoded input. There is no
bound on the number of height scales or on the magnitude of the data.

[`SAP.solve_time`](SAPKB/Machine.lean) connects this machine to the
[mathematical algorithm](SAP/Algorithm.lean). It uses the input order to
supply the finite identifiers required by
[`Quantitative.Cutoff.solve_approx`](SAPKB/Approximation.lean). This proof
compares all trials at all cutoffs. The width used for the dissection is
an absolute constant supplied by an existence theorem. The running-time
theorem establishes existence of a polynomial-time machine and leaves
the degree unspecified. The executable reference search is exponential.

The [hardness reduction](SAP/LowerSourceSize.lean) produces instances with
$n$ tasks, at most $7n$ slots, positive integer heights and capacity at
most $2030000n^6$, and positive integer profits at most $11200000n$.
[The reduction](SAP/LowerTapeApprox.lean) only needs the selection bits
from an approximation algorithm. The lower bound allows arbitrary real
addresses.

## Palomar statements

[Challenge.lean](Challenge.lean) states all four results selected by
[comparator.json](comparator.json). It imports only Mathlib and CSLib.
[Solution.lean](Solution.lean) proves the same statements from the SAP
libraries. The files are separate compilation targets. Only the Challenge
contains the four deliberate proof placeholders. The Solution and its
dependencies never import it.

| Declaration under `SAP.Palomar` | Claim checked by Comparator |
| --- | --- |
| `approximation` | One polynomial-time machine achieves the stated factor for all finite inputs, including the empty input and tasks of zero profit. |
| `np_hard` | For each real $1 \leq \rho < 1107412/1100819$, every language in NP reduces in polynomial time to the gap problem on the restricted integer instances. |
| `np_hard_168` | The same hardness result holds at $168/167$. |
| `inapproximability` | In the full hardness range, a polynomial-time algorithm that returns just the bits of a feasible approximate selection on these integer instances implies P = NP. |

For a rational threshold $q$, a yes-instance has a feasible packing of
profit strictly greater than $\rho q$. Every feasible packing of a
no-instance has profit at most $q$. The proof establishes that the two
promises are disjoint. Both use real addresses. For example, an interval
of slots from $a$ through $b-1$ is represented by the half-open lifetime
$[a,b)$. The selection bits preserve the order of the input records even
when several records are identical. In particular, a PTAS evaluated at
the fixed accuracy $1/167$ would give the forbidden factor $168/167$
unless P = NP.

[The metadata](formalization.yaml) identifies the mathematical sources,
adapted formalizations, authors, automation and review status.

## Build and check

Use the pinned Lean 4.37.0 toolchain. With Elan installed, run

```sh
lake exe cache get
bash verify.sh
```

The cache step is optional. [The manifest](lake-manifest.json) pins
Mathlib, CSLib and CSLib Frontier. [The verification script](verify.sh)
builds the libraries and Solution, runs [executable tests](Tests.lean)
and checks axiom dependencies. It includes private declarations in the
[SAP audit](Audit.lean) and [Unique Games audit](AuditGames.lean).
It also checks the four Solution theorems and rejects any import of
Challenge by Solution. The allowed axioms are `propext`, `Quot.sound`
and `Classical.choice`.

For the standalone comparison on Linux with bubblewrap installed,
use a fresh checkout and run

```sh
lake comparator --config comparator.json --json
```

The [Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission)
also compiles the Challenge against canonical dependencies, checks the
source and metadata, and independently replays the Solution export with
con-ron and, on this toolchain, NanoDa.

## Proof map

| Component | Checked result | Scope |
| --- | --- | --- |
| [Exact optimization](SAP/Exact.lean) | `Instance.exactSolve_optimal` | Arbitrary inputs, exponential reference search |
| [Large tasks](SAP/Large.lean) | `Explicit.large_optimal` and `large_trials` | Exact for $q h_i \geq C$. [Polynomial-time machine](SAP/RuntimeLarge.lean) for fixed $q$ |
| [Small tasks in cells](SAP/CellsFixedPath.lean) | `Cells.Fixed.fixed_path` | Integral packing and profit against all permitted fractional assignments for fixed cells |
| [Three comparisons](SAP/Classes.lean) | `Classes.rows` and `rows_bound` | Decomposition and implication of three score bounds |
| [First comparison](SAP/CellsFirst.lean) | `Quantitative.Cutoff.first_score` | An algorithm with a checked score on all retained comparisons and bounds on its states and outputs |
| [Second comparison](SAP/CellsSecond.lean) | `Quantitative.Cutoff.second_score` | Recursive algorithm for both sides, including full-height tasks and central gaps |
| [Contact lists](SAP/ContactRound.lean) | `Contact.round` | Finite positions preserving the vertical order on overlaps given a bound on increasing contact chains |
| [Third comparison](SAP/ThirdAlgorithm.lean) | `Quantitative.Cutoff.third_covered` | The [contact deletion](SAPKB/ContactTrim.lean) and [dissection](SAPKB/Dissection.lean) apply to all inputs |
| [Third comparison on tape](SAP/RuntimeThird.lean) | `Runtime.third_time` | Polynomial-time construction of the third answer on binary rational inputs |
| [Three basic algorithms](SAPKB/Threshold.lean) | `Quantitative.Cutoff.threshold_approx` | Unconditional $3/2+2^{-134}$ value and feasibility guarantee |
| [Quantitative analysis](SAP/QuantitativeTrials.lean) | `Quantitative.approx_of_comparisons` | Finite trial selection gives the stated factor assuming the comparison bounds |
| [Mixed comparison](SAPKB/MixedProfit.lean) | `Quantitative.Cutoff.mixed_upper` | Either an algorithm exceeds the target or the small profit is at most the tall profit plus $100b$ |
| [Price trials](SAP/PriceAlgorithm.lean) | `Quantitative.Price.valid` and `offer_score` | Two-band recursion with a finite [index bound](SAP/PriceList.lean) from the rational residuals |
| [Transport](SAP/PriceFlows.lean) | `Quantitative.Price.reach_fine` and `reach_coarse` | Both bounds on omitted endpoint profits whenever the price trials and full-height comparison have low scores |
| [Extended dissection](SAP/PaneRecover.lean) | `Contact.Drawing.Pane.recover` | A second rectangular window per candidate for the extra-task comparisons |
| [Pair slacks](SAPKB/JointScore.lean) | `Quantitative.Cutoff.joint_score` | Recovery when a task has little room between its two obstructions |
| [Small tall-task profit](SAP/QuantitativeLowComplete.lean) | `Quantitative.Cutoff.low_complete` | Strict gain for the near case with $H\le 2^{-32}$ |
| [Final averaging](SAP/OwnerFinish.lean) | `Quantitative.Owner.Data.finish` | Contradiction from the easy and owner packing bounds |
| [All comparisons](SAPKB/Approximation.lean) | `Quantitative.Cutoff.solve_approx` | Unconditional $3/2-2^{-128}$ value and feasibility guarantee at the input capacity |
| [Machine implementation](SAP/CostAlgorithm.lean) | `Runtime.HasInput.algorithm` | All comparisons and the final maximization over all cutoffs |
| [Policy evaluation](SAP/CostWitness.lean) | `Runtime.Policy.Available.output` | Polynomial-time recovery of a witness from the encoded state and action tables |
| [Storage gadget](SAP/LowerReduction.lean) | `Lower.Tests.storage_gap` and `reduction_168` | Transfers four-query list promises to a scaled storage instance |
| [Game gap](SAP/LowerGVerified.lean) | `Lower.Game.gap` and `gap_168` | Separation for finite games, including the analytic estimates |
| [Multitape reduction](SAP/LowerUGBridge.lean) | `Lower.Tape.lower_bound` and `lower_bound_168` | Polynomial reduction from the binary Unique Games theorem for the full range of real factors |
| [NP-hardness](SAPUG.lean) | `Lower.np_hard`, `Lower.np_hard_168` and `Lower.P_eq_NP_of_approx` | Unconditional [promise-problem hardness](SAP/LowerUGProblem.lean) and the consequence of a polynomial-time algorithm returning a selection |

See the [proof guide](STATUS.md) for how these results fit together.

## Source reuse and license

[The transfer proof](SAPKB/Ranked.lean) connects the geometric hypothesis
to the grid dissection theorem of [Kisfaludi-Bak](https://hexagonmath.org/2612.07260v1).
It embeds rational endpoints in disjoint grid intervals and transfers
the resulting tree back to SAP. [The application](SAPKB/Dissection.lean)
uses the ported grid dissection and regularity theorems to prove
`Quantitative.Cutoff.uniform_cuts` for every instance. The [source notices](NOTICE) give
the exact upstream revisions of the adapted Lean definitions and proofs.

[The Unique Games proof](OAI/README.md) contains the 472 modules needed
from OpenAI's math repository. [SAPUG](SAPUG.lean) applies its theorem
directly. Import `SAPUG` to use the final hardness results.

The 72 modules in [DSA](DSA) are identical to the corresponding files in
[Augsburg-Kiel-Research/dsa-lean at `c280169`](https://github.com/Augsburg-Kiel-Research/dsa-lean/tree/c280169a32f0ffd0b678c55d20e3fd4636997c6f/DSA).
They provide rational packing, load bounds, the sweep framework and a
multitape implementation of the [small-request packing algorithm](https://hexagonmath.org/2612.11505v1)
by Klaus Jansen and Tobias Mömke. The build uses the included copies.
See [NOTICE](NOTICE) and the [Apache 2.0 license](LICENSE).
