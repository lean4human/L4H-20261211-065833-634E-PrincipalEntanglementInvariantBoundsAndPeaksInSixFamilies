import Dot2223t20Matrices
import Dot20Rows2

namespace PrincipalNullity.FiniteChecks

theorem rowData20_12 : invRows20 12 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (12 : Fin 17)) := by
  decide +kernel

theorem colData20_12 : minorCols20 12 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 12) := by
  decide +kernel

theorem dotRow20_12 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 12) (minorCols20 j)).sum) % 101 =
      if (12 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_12 : ∀ j : Fin 17,
    minor20 12 j = QuotientModel.residueTable entries20 12 j := by
  decide +kernel

theorem rowData20_13 : invRows20 13 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (13 : Fin 17)) := by
  decide +kernel

theorem colData20_13 : minorCols20 13 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 13) := by
  decide +kernel

theorem dotRow20_13 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 13) (minorCols20 j)).sum) % 101 =
      if (13 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_13 : ∀ j : Fin 17,
    minor20 13 j = QuotientModel.residueTable entries20 13 j := by
  decide +kernel

theorem rowData20_14 : invRows20 14 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (14 : Fin 17)) := by
  decide +kernel

theorem colData20_14 : minorCols20 14 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 14) := by
  decide +kernel

theorem dotRow20_14 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 14) (minorCols20 j)).sum) % 101 =
      if (14 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_14 : ∀ j : Fin 17,
    minor20 14 j = QuotientModel.residueTable entries20 14 j := by
  decide +kernel

theorem rowData20_15 : invRows20 15 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (15 : Fin 17)) := by
  decide +kernel

theorem colData20_15 : minorCols20 15 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 15) := by
  decide +kernel

theorem dotRow20_15 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 15) (minorCols20 j)).sum) % 101 =
      if (15 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_15 : ∀ j : Fin 17,
    minor20 15 j = QuotientModel.residueTable entries20 15 j := by
  decide +kernel

theorem rowData20_16 : invRows20 16 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (16 : Fin 17)) := by
  decide +kernel

theorem colData20_16 : minorCols20 16 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 16) := by
  decide +kernel

theorem dotRow20_16 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 16) (minorCols20 j)).sum) % 101 =
      if (16 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_16 : ∀ j : Fin 17,
    minor20 16 j = QuotientModel.residueTable entries20 16 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

