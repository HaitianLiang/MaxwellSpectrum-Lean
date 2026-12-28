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
marginal with wrapped Gaussians and angular averaging. The Lean
proof of Theorem 1.1 carries out the concrete implication by a separate variational route.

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

## Abstract reduction, Theorem 3.1

The entry point is [Angular.angular_reduction](AngularTheorem.lean#L82).
The inputs are a flat covering in coordinates, at least two centres at
positive common distance, the complete graph domains and inclusions for
a family of forms, a subexponential comparison factor and the averaging
hypotheses for sufficiently small times. Domain and physical Hilbert
spaces can vary with time.

1. [FlatAngular](FlatAngular.lean) gives the coordinate description.
   The tests are smooth periodic lifts. Each component samples the
   lift at a centre plus a standard Gaussian scaled by the square root
   of one quarter of the duration. Squared gradients are sums over
   coordinate directions. The unnormalized sum of the component integrals
   changes the comparison constant by at most the fixed factor n.
2. [NormalLaw](NormalLaw.lean), [NormalCrossing](NormalCrossing.lean) and
   [AngularPairs](AngularPairs.lean#L69) rotate two independent standard
   Gaussian samples and compare shifted densities. The diagonal estimate
   controls variance, while the off-diagonal cost has the exponent
   given by one half the squared centre distance divided by duration.
3. [AngularBumps](AngularBumps.lean#L67) obtains smooth plateau functions by
   separation of disjoint closed sets. [AngularTail](AngularTail.lean)
   proves the exponential moment bound and the n-dimensional trial estimates.
4. [CoreAverage](CoreAverage.lean#L20) states the form assumptions.
   The physical measure enters via the graph inclusion, the unit constant
   and the two marginal norm comparisons on angular lifts. For an isometry
   of the flat torus the orthogonal part of a lift transports the Gaussian
   samples. The core action only needs the resulting measure-preserving
   transport. [CoreReduction](CoreReduction.lean#L47) proves the estimates
   on the domain by continuity. No eigenvalue or spectral projection is
   part of these inputs.
5. [Observation](Observation.lean) proves attainment by the parallelogram
   identity and compactness of finite-dimensional balls.
   [TwoTransitive](TwoTransitive.lean) proves the constant-diagonal and
   constant-off-diagonal assertion in the observed coordinates.
   [ObservedBand](ObservedBand.lean) counts the entire weak eigenspace.
   [AngularLimit](AngularLimit.lean) takes the small-time limit.
   [AngularTheorem](AngularTheorem.lean) identifies zero energy with
   constants. Its `FullBand` statement describes the spectral subspace
   through an orthonormal family of weak eigenvectors, exhaustion of
   weak modes below the threshold, and the strict Rayleigh inequality
   on their entire orthogonal complement in the form domain. It uses
   this variational characterization throughout.

## Directional response, Corollary 8.1

The entry point is [maxwell_directional_correlations](SignalHeat.lean#L69).
The time in the heat operator is divided by the actual midpoint gap.
The supremum is over the subtype of all nonnegative real numbers.

1. [Channel](Channel.lean) defines the cosine response and proves the
   centre values and convergence to well indicators in the physical
   L² space. [Signal](Signal.lean) normalizes the indicators and computes
   the exact pairing of the resulting step functions.
2. [SignalModes](SignalModes.lean) removes the stationary mode.
   [SignalFit](SignalFit.lean) uses surjectivity of the well coordinates
   on the low space and the localization inequality to recover a vector
   in the gap eigenspace. Its error tends to zero.
3. [SignalHeat](SignalHeat.lean) uses the implicit Euler limit of
   [Heat](Heat.lean) for positive time and the identity for zero time.
   Contraction and the exact exponential action on the gap eigenspace
   give a uniform bound. Only the second coefficient vector must sum to zero.

