# Prime-sum cut estimate

The estimate is adapted from [Prime Factor Oscillations](https://github.com/kimihiro64/prime-factor-oscillations/tree/5aa03e03423b7f9cee75f31798e9d68dde8c5dbf), with material from [Prime Factor Unimodality](https://github.com/kimihiro64/erdos-690-prime-factor-unimodality/tree/ef3c9311d42b61db59f81d99741b5819d1986436) where used. See the accompanying notices and source headers.

This Lean 4.36 port uses a polylogarithmic denominator cutoff and Siegel–Walfisz estimates for the major arcs. The original preliminary imports have been reduced to the parts needed for prime cuts. The following modules were added or changed.

- PrimeFactorOscillations.Helpers.HamiltonianCountPowerDecay
- PrimeFactorOscillations.Helpers.HamiltonianPrimeCutoffSelection
- PrimeFactorOscillations.Helpers.HamiltonianPrimeDegrees
- PrimeFactorOscillations.Helpers.HamiltonianPrimeMajorArc
- PrimeFactorOscillations.Helpers.HamiltonianPrimeMajorSW
- PrimeFactorOscillations.Helpers.HamiltonianPrimeOperatorAsymptotic
- PrimeFactorOscillations.Helpers.HamiltonianPrimeOperatorComparison
- PrimeFactorOscillations.Helpers.HamiltonianPrimeOperatorFourier
- PrimeFactorOscillations.Helpers.HamiltonianPrimePrefixMinor
- PrimeFactorOscillations.Helpers.HamiltonianPrimeSupportNorm
- PrimeFactorOscillations.Helpers.HamiltonianRetainedOperatorBounds
- PrimeFactorOscillations.Helpers.HamiltonianSchurBudget
- PrimeFactorOscillations.Helpers.HamiltonianSpectralCuts
- PrimeFactorOscillations.Helpers.LPFCyclicKernel
- PrimeFactorOscillations.Helpers.LPFDivisorMoment
- PrimeFactorOscillations.Helpers.LPFGridPhaseBase
- PrimeFactorOscillations.Helpers.LPFIntervalGeometric
- PrimeFactorOscillations.Helpers.LPFMajorArcCore
- PrimeFactorOscillations.Helpers.LPFMinorDyadic
- PrimeFactorOscillations.Helpers.LPFPhaseCore
- PrimeFactorOscillations.Helpers.LPFRamanujan
