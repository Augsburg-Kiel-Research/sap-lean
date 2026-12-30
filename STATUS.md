# Proof guide

The names below refer to declarations under the namespace `SAP`.
Import [SAP](SAP.lean) for the approximation theorem and [SAPUG](SAPUG.lean)
for NP-hardness. The [machine specification](SAP/Guarantee.lean) is shared
by `approximation` and `inapproximability`.

## From test lists to SAP

[The reduction](SAP/LowerReduction.lean) constructs a storage instance
from a test list satisfying the replication conditions. The Yes case
constructs [an actual packing](SAP/LowerCompleteness.lean). The No case
bounds the value of [arbitrary feasible selections](SAP/LowerSoundness.lean).
The list promises remain explicit. [The constants](SAP/Lower.lean) include
a fixed separation for $168/167$ and a choice of slack below the stronger
ratio. [Padding](SAP/LowerPadding.lean) proves identities for repeated lists.

[The game gap](SAP/LowerGVerified.lean) is proved for every rational
factor in $[1,1107412/1100819)$, including $168/167$. This includes
[the influence estimate](SAP/LowerInfluence.lean), the [four-query
comparison](SAP/LowerFourCompare.lean), [numerical bounds](SAP/LowerVerified.lean)
and the [Gaussian analysis](SAP/LowerGVerified.lean). The conclusion
separates high-value from low-value games by a threshold on the value
of any approximate storage solution. The [encoded reduction](SAP/LowerTapeReduction.lean)
now includes a polynomial running-time theorem in the multitape model.
The [NP-hardness transfer](SAP/LowerTapeHardness.lean) covers the entire real
factor range, including irrational factors. The [source transfer](SAP/LowerUGBridge.lean) uses Cook–Levin, a
[binary formula encoding](SAP/LowerUGFormulaTime.lean) and conversion of
the output graph. [The final proof](SAPUG.lean) instantiates
[`Lower.Tape.BinaryGapTheorem`](SAP/LowerUGContract.lean) with
`OAI.UniqueGamesTheorem.theorem11` from the [ported source](OAI/README.md).
The [promise problem](SAP/LowerUGProblem.lean) allows real addresses in
both cases. The resulting `Lower.np_hard` and `Lower.np_hard_168` have
no complexity assumptions. Theorem `Lower.P_eq_NP_of_approx` shows that
a polynomial-time algorithm returning a qualifying selection implies
P = NP.

## From a comparison packing to an algorithm

* [The weighted sweep](SAP/Sweep.lean) optimizes choices on a frontier.
  [Rounding](SAP/Positions.lean) and [finite grids](SAP/GridSweep.lean)
  turn real positions into a finite search. For fixed $q$ the large-task
  sweep tests at most $n(1+nP)^qP$ placements with $P=(n+1)^q+1$.
* [The fixed-cell algorithm](SAP/CellsFixedPath.lean) compares to fractional
  assignments, including profit guesses and reconstruction. The [DSA
  placement step](SAP/Boxing.lean) has a multitape bound. [Joint
  search](SAP/CellsJointOutput.lean) combines explicit placements and
  cell assignments. [The first score](SAP/CellsFirst.lean) holds for the
  resulting algorithm with at most one more output than input labels.
* [The second comparison](SAP/Second.lean) uses a common division of
  residual space and an actual [gap solver](SAP/GapSolve.lean). The
  [dyadic construction](SAP/TinyCells.lean) splits a source band into
  equal intervals and reserves the final cell in the contracted target
  band for low addresses. [One assignment per task](SAP/TinyLoad.lean)
  suffices. [The group benchmark](SAP/TinyBenchmark.lean) works in
  every subinterval with the same tall-task positions. [The recursion](SAP/CellsTinyFinish.lean)
  finds a path through these groups and [the second score](SAP/CellsSecond.lean)
  follows for its computed answers. Full-height marks are handled
  separately because they have zero residual space.
* [The dissection program](SAP/CutScore.lean) is safe for any menu of disks.
  [Enumerating the proposals](SAP/CutMenu.lean) has a polynomial count for
  fixed degree and list capacity. [Four payments](SAP/Charges.lean) and
  [the loss estimate](SAP/Payments.lean) control deletion. The [vertical
  cut bound](SAP/CutCount.lean) uses comparability of surviving heights.
  [The drawing](SAP/Shape.lean) preserves all forbidden pairs.
  [The paid segments](SAP/Disjoint.lean) are pairwise disjoint.
  [Contact rounding](SAP/ContactRound.lean) uses arithmetic progressions
  tied to the input heights. [Threshold traces](SAP/Traces.lean)
  enumerate how walls meet bodies and bars, including equality at an
  endpoint. [The disk list](SAP/Regions.lean) contains every region
  represented by the specified number of windows and boundary walls.
  Its size is polynomial for fixed bounds. [The third solver](SAP/ThirdAlgorithm.lean)
  is unconditionally feasible. [The dissection theorem](SAPKB/Dissection.lean)
  now supplies the required cuts with fixed bounds. The [deletion theorem](SAPKB/ContactTrim.lean)
  supplies the contact-chain bound.
* [The coloring theorem](SAP/Color.lean) deletes at most $k/m$ of
  the profit for an elimination order of width $k$. A [centered
  coloring](SAP/Centered.lean) with $m^k$ colors bounds the length of
  every simple path. [Ordering the bags](SAP/Layering.lean) gives width
  at most $3m$ in each strip of $m$ layers. [The grid drawing](SAPKB/ContactRows.lean)
  labels each column by the live tasks in height order. A permanent
  bottom row handles empty columns. Every contact gives a grid edge.
* [The three scores together](SAPKB/Threshold.lean) give
  $3/2+2^{-134}$ for a single deterministic program. The guarantee
  holds for every feasible comparison, including real addresses,
  with the input capacity unchanged. The strict improvement uses the additional
  comparisons below.
* [The finite score argument](SAP/QuantitativeTrials.lean) gives the
  explicit improvement assuming the geometric comparisons. The
  [common cut](SAP/QuantitativeCommonCut.lean), [flush row search](SAP/QuantitativeRowSearch.lean)
  and [block scores](SAP/QuantitativeBlockScore.lean) are components of
  those comparisons. The [route search](SAP/QuantitativeRouteMenu.lean)
  recovers the stack and a fraction of the profit from large profile
  jobs. [High-task scores](SAP/CellsHigh.lean) and [slot assignment](SAP/CellsSlot.lean)
  address complementary cases. The [row search](SAP/QuantitativeUnknownStrong.lean)
  also handles unknown rows under the spread estimate.
* [The one-sided comparison](SAPKB/Exceptional.lean) retains the third
  score and gains the exceptional profit. The [mixed comparison](SAPKB/MixedProfit.lean)
  combines this estimate with the [solver](SAP/CellsMixed.lean) to show
  $S \le H+100b$ whenever no initial score exceeds $2+b$. [Transport](SAP/PriceEndpoints.lean)
  uses only endpoints. On each side the price inequality for the set
  of all eligible tall tasks charges split tasks. For the ones with a
  unique side it suffices to apply the inequality to all of them and to
  the subset without a neighbor. This controls the omitted profits
  without constructing a matching. [The resulting geometry](SAP/PriceRoom.lean)
  holds for every retained incidence. The [window count](SAP/PriceWindows.lean)
  and [averaging argument](SAP/PriceAverage.lean) reduce the price
  inequalities to packing scores at individual shifts. [The price solver](SAP/PriceAlgorithm.lean)
  supplies these scores. It [enumerates](SAP/PriceList.lean) a finite range of
  powers from the rational residuals and [tabulates](SAP/PriceRun.lean)
  intervals in order of decreasing scale. The [fine and coarse bounds](SAP/PriceFlows.lean)
  follow under the low-score conditions. The [generalized dissection](SAP/PaneRecover.lean)
  and [copy test](SAP/OuterIdent.lean) allow different private segments for
  ordinary and additional tasks. The [preliminary comparison](SAPKB/OuterScore.lean)
  recovers an eighth of the preliminary profit, before the two independent
  rounding losses. A single additional level in the [address grid](SAP/ContactRound.lean)
  protects the lower clearance. In the absence of a winning score, the
  preliminary deletion costs at most $96b$, below $2^{-120}$.
  The [pair comparison](SAPKB/JointScore.lean) uses two types of
  private segments to prevent conflicting copies. [The low case](SAP/QuantitativeLowComplete.lean)
  supplies a winning score for $H\le 2^{-32}$. Thus [preparation](SAPKB/Prepare.lean)
  leaves only instances with significant tall profit and small total
  losses. The [owner argument](SAP/OwnerWeights.lean) marks each owner
  with probability $1/50$. A ceiling request needs distinct owners and
  one of two time directions. [Averaging](SAP/OwnerFinish.lean) proves
  the required contradiction given the packing inequalities.
  The [saturation sweep](SAP/CellsSweepSide.lean) proves both side
  estimates by enumerating shifts and directions. The [owner trials](SAP/QuantitativeOwnerComplete.lean)
  use the same sweep with two displacement parameters. Together
  these inequalities exclude low scores on all trials. [The resulting
  theorem](SAPKB/Approximation.lean) proves the stated factor and
  feasibility without any conditional geometric estimates.

## Binary running times

The [input](SAP/RuntimeInput.lean) consists of the capacity and a list
of rational quadruples. The [large-task algorithm](SAP/RuntimeLarge.lean)
and the [third comparison](SAP/RuntimeThird.lean) have deterministic
polynomial-time implementations on multitape machines. The [price
indices](SAP/CostPrices.lean) and [pair residual ranks](SAP/CostScalars.lean)
are computed from binary rationals. [Backward induction](SAP/CostBackward.lean)
bounds the binary lengths of all continuation values using a common
denominator. [The forward pass](SAP/CostForward.lean) retains only the
chosen history, recomputing the two moment penalties from that history.
The [first comparison](SAP/CellsTimeFirst.lean), [second comparison](SAP/CellsTimeSecond.lean),
[position tests](SAP/CellsTimeTests.lean), [outer](SAP/RuntimeOuter.lean)
and [pair-slack](SAP/RuntimeJointProgram.lean) comparisons and both [price
trials](SAP/CostPriceTime.lean) have binary polynomial running-time proofs.
The [saturation and owner sweeps](SAP/CostSweep.lean) share the same
[table solver](SAP/RuntimeSceneProgram.lean). The [mixed solver](SAP/CellsTimeMixed.lean)
computes its dissection and expiry tables for the two witnesses.
For the remaining branch the [wide-slab program](SAP/CostBroadSolve.lean)
retains one maximizing record for each boundary pair and charge.
[Each stock](SAP/CellsTimeStock.lean) uses two grid coordinates per task.
[Greedy placement](SAP/CostBroadSum.lean) produces addresses that are
sums of at most one additional rational per iteration. Thus the bit
lengths stay polynomial. The [tile menu](SAP/QuantitativeTimeTrimMenu.lean)
combines both slab solvers with the near-origin trials. Together with
the [other four trials](SAP/CostUnknown.lean) this proves the running
time in the [low tall-profit case](SAP/CostLow.lean).

[The complete algorithm](SAP/CostAlgorithm.lean) forms all these lists
and maximizes profit over the cutoffs. The number of cutoffs and the
width used in the dissection are absolute constants. [The final
theorem](SAPKB/Machine.lean) supplies a single machine for all instances,
and proves feasibility and the approximation guarantee for its output.
Neither the algorithm nor its proof uses the exponential reference solver
to find the comparison packing.
