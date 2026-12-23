/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

-- Layer 1
public import ConstructiveContinuum.Core.PrimeVec
public import ConstructiveContinuum.Core.WordMetric
public import ConstructiveContinuum.Core.SharedBudget
public import ConstructiveContinuum.Core.SternBrocot
public import ConstructiveContinuum.Core.HomogeneousKirchhoff
public import ConstructiveContinuum.Core.CubicalComplex
public import ConstructiveContinuum.Core.CubicalBochner

-- Layer 2
public import ConstructiveContinuum.Torus.SymplecticJ
public import ConstructiveContinuum.Torus.OddModular
public import ConstructiveContinuum.Torus.MobiusSpin

-- Layer 3
public import ConstructiveContinuum.Valuation.Shoelace
public import ConstructiveContinuum.Valuation.TwinConstants
public import ConstructiveContinuum.Valuation.HarmonicLog
public import ConstructiveContinuum.Valuation.LogCalibration
public import ConstructiveContinuum.Valuation.ChebyshevPole
public import ConstructiveContinuum.Valuation.DiscreteLog
public import ConstructiveContinuum.Valuation.PreLimitField
public import ConstructiveContinuum.Valuation.HarmonicCocycle
public import ConstructiveContinuum.Valuation.JustIntonationOctave
public import ConstructiveContinuum.Valuation.CocycleLattice
public import ConstructiveContinuum.Valuation.DiscreteCR
public import ConstructiveContinuum.Valuation.CayleyHolomorphicGate
public import ConstructiveContinuum.Valuation.CocycleCurvature


-- Layer Expr
public import ConstructiveContinuum.Expr.QPoly
public import ConstructiveContinuum.Expr.QRatFunc
public import ConstructiveContinuum.Expr.LaurentOrbit
public import ConstructiveContinuum.Expr.WavefrontFingerprints
public import ConstructiveContinuum.Expr.DiffElimination
public import ConstructiveContinuum.Expr.VerifiedTelescoper

-- Layer Holant
public import ConstructiveContinuum.Holant.BipartiteNet
public import ConstructiveContinuum.Holant.OpenSchurHolant
public import ConstructiveContinuum.Holant.BarrierBreakCert

-- Layer 4
public import ConstructiveContinuum.Horizon.Dedekind2D
public import ConstructiveContinuum.Horizon.TelescopingKernel
public import ConstructiveContinuum.Horizon.ZetaLadder
public import ConstructiveContinuum.Horizon.DiscreteGamma

public import ConstructiveContinuum.Horizon.ExteriorFlux
public import ConstructiveContinuum.Horizon.HorizonTrichotomy

public import ConstructiveContinuum.Horizon.Log2Wavefront
public import ConstructiveContinuum.Horizon.ExpWavefront

public import ConstructiveContinuum.Horizon.DualRegisterMachine
public import ConstructiveContinuum.Horizon.CatalanSpinorWavefront
public import ConstructiveContinuum.Horizon.PrimePoleUnwinding
public import ConstructiveContinuum.Horizon.BernoulliFaulhaber
public import ConstructiveContinuum.Horizon.BernoulliCayleyLock
public import ConstructiveContinuum.Horizon.ChiralDenominator

-- Barriers
public import ConstructiveContinuum.Horizon.GaugeRankBarrier
public import ConstructiveContinuum.Horizon.BesselStokesBarrier
public import ConstructiveContinuum.Horizon.HomomorphismBoundary

-- Layer Clifford
public import ConstructiveContinuum.Clifford.CayleyRotor
public import ConstructiveContinuum.Clifford.GeometricProduct
public import ConstructiveContinuum.Clifford.SchurInverse
public import ConstructiveContinuum.Clifford.ExactUnitary

-- Layer Physics
public import ConstructiveContinuum.Physics.BornBudget
public import ConstructiveContinuum.Physics.CliffordOscillator
public import ConstructiveContinuum.Physics.DiracSpinor
public import ConstructiveContinuum.Physics.FiniteLoopRG

-- Layer Elliptic
public import ConstructiveContinuum.Elliptic.WeierstrassModel
public import ConstructiveContinuum.Elliptic.WavefrontHeight
public import ConstructiveContinuum.Elliptic.RatInterval
public import ConstructiveContinuum.Elliptic.RationalAGM
public import ConstructiveContinuum.Elliptic.RealPeriod
public import ConstructiveContinuum.Elliptic.PeriodCerts
public import ConstructiveContinuum.Elliptic.LocalFrobenius
public import ConstructiveContinuum.Elliptic.PreLimitLSeries
public import ConstructiveContinuum.Elliptic.HigherWeightKernels
public import ConstructiveContinuum.Elliptic.ModularSymbols
public import ConstructiveContinuum.Elliptic.MazurTateMoments
public import ConstructiveContinuum.Elliptic.Sym2Tomography

/-!
# Constructive Continuum

Root module re-exporting the constructive wavefront arithmetic, discrete Clifford torus,
rational valuations, and exact unitary physics engine.
-/
