# Correspondence with the manuscript

The paper uses the same angle normalization (one turn), time T = 2t,
and rate convention (rate times variance is bounded by energy)
as the Lean model. Names below are in `MaxwellNetwork.Roots`.
[ArcPinned.lean](ArcPinned.lean#L13) is the combined theorem.
Use the TSV indexes for line-level navigation. The project also includes
useful intermediate results outside the dependency closure of the final theorem.

## Model and geometry, Sections 1 and 2

[RootFields.lean](RootFields.lean) gives the rotating directions and their brackets.
[RootMinimum.lean](RootMinimum.lean) computes the least action.
[RootTorus.lean](RootTorus.lean#L92) proves `exactly_n` for the projected
minimizing histories. [RootContacts.lean](RootContacts.lean) computes the
nearest displacements of distinct midpoint classes.
[MassRoad.lean](MassRoad.lean) uses the path joining a pair of centres.
The geometric argument in Proposition 2.2 of the paper describes the
communication height directly by sublevel sets.

## Conditional law, Section 4

The angular process is obtained by subtracting the coordinate mean
from independent Wiener samples. See [DiffTensor.lean](DiffTensor.lean#L32).
Conditional on the angular noise, the independent spatial drivers give
the block Gaussian law `cloud_law` in [DiffCloud.lean](DiffCloud.lean#L57).
The likelihood is periodized in [DiffPeriod.lean](DiffPeriod.lean).
[DiffPinning.lean](DiffPinning.lean#L71) proves `maxwell_pinning` from
positive tube probabilities and continuity of the endpoint posterior.
[DiffSymmetry.lean](DiffSymmetry.lean#L45) proves `maxwell_invariant`.
The variational definition and the best smooth rate are related by
`physical_poincare` in [DiffPoincare.lean](DiffPoincare.lean#L67).

The determinant and posterior estimates are `pulse_moment` in
[PulseMoment.lean](PulseMoment.lean#L31) and `pulse_posterior_scaled` in
[PulseScaleCost.lean](PulseScaleCost.lean#L62). The winding comparison
uses [WindShorten.lean](WindShorten.lean) and [WindSandwich.lean](WindSandwich.lean).

## Opposite variations and the exterior estimate, Sections 5 and 6

[ArcLeg.lean](ArcLeg.lean#L34) implements the two coupled endpoint changes
`arc_paths`. [ArcBlock.lean](ArcBlock.lean) and [ArcAverage.lean](ArcAverage.lean)
compare block likelihoods and pass to the average. The integrated comparison
`arc_law` is in [ArcLaw.lean](ArcLaw.lean#L26). Its difference quotient gives
`arc_weak` in [ArcWeak.lean](ArcWeak.lean#L47). Testing by derivatives and
passing to the graph closure gives `maxwell_closable` in
[ArcClosed.lean](ArcClosed.lean#L29).

The commutator in [ArcBracket.lean](ArcBracket.lean) yields the dilation
upper bound `arc_euler` in [ArcSum.lean](ArcSum.lean#L76).
[PulseEuler.lean](PulseEuler.lean#L45) gives `pulse_radial_lower` by spatial
dilation. Absorption yields `arc_exterior` in [ArcSpectrum.lean](ArcSpectrum.lean#L27)
with cost proportional to the inverse fifth power of t. No upper bound
on the support radius of a test appears in the time threshold.

## Spectral implication, Sections 3 and 7

The manuscript uses a small spatial box, a comparison of the angular
marginal with wrapped Gaussians and the spectral theorem. The Lean
proof carries out the concrete implication by a separate variational route.

1. [MassSlow.lean](MassSlow.lean#L63) gives `slow_exponential` using angular
   tests. [MassPassage.lean](MassPassage.lean#L51) proves `trace_exponential`
   by integrating over a family of paths between wells.
2. [PulsePolynomial.lean](PulsePolynomial.lean#L41) gives the interior
   comparison `pulse_polynomial`. The proof combines radial comparison,
   estimates in angular wells and the exterior bound to localize the low modes.
3. [MassMultiplicity.lean](MassMultiplicity.lean#L46) gives
   `localized_multiplicity`. The symmetric action forces equal low
   positive levels. [PulseDirichlet.lean](PulseDirichlet.lean#L32) gives
   `dirichlet_to_spectrum`. Its exterior hypothesis is supplied in
   [ArcSpectrum.lean](ArcSpectrum.lean#L60), proving `maxwell_continuous_spectrum`.
4. [ArcConclusion.lean](ArcConclusion.lean) proves `maxwell_two_sided` and
   `maxwell_isolated`. [ArcClosed.lean](ArcClosed.lean) identifies the
   graph closure. [ArcPinned.lean](ArcPinned.lean) combines the conditioning
   and the full integral inequalities with these spectral results.

The abstract reduction as formulated in Theorem 3.1 and the correlation
limit of Section 8 are proved analytically in the article. No separate
formal verification of these two statements is claimed.
