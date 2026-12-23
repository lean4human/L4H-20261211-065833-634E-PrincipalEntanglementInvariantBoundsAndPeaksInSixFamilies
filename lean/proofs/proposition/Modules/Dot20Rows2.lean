import Dot2223t20Matrices
import Dot20Rows1

namespace PrincipalNullity.FiniteChecks

theorem rowData20_6 : invRows20 6 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (6 : Fin 17)) := by
  decide +kernel

theorem colData20_6 : minorCols20 6 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 6) := by
  decide +kernel

theorem dotRow20_6 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 6) (minorCols20 j)).sum) % 101 =
      if (6 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_6 : ∀ j : Fin 17,
    minor20 6 j = QuotientModel.residueTable entries20 6 j := by
  decide +kernel

theorem rowData20_7 : invRows20 7 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (7 : Fin 17)) := by
  decide +kernel

theorem colData20_7 : minorCols20 7 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 7) := by
  decide +kernel

theorem dotRow20_7 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 7) (minorCols20 j)).sum) % 101 =
      if (7 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_7 : ∀ j : Fin 17,
    minor20 7 j = QuotientModel.residueTable entries20 7 j := by
  decide +kernel

theorem rowData20_8 : invRows20 8 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (8 : Fin 17)) := by
  decide +kernel

theorem colData20_8 : minorCols20 8 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 8) := by
  decide +kernel

theorem dotRow20_8 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 8) (minorCols20 j)).sum) % 101 =
      if (8 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_8 : ∀ j : Fin 17,
    minor20 8 j = QuotientModel.residueTable entries20 8 j := by
  decide +kernel

theorem rowData20_9 : invRows20 9 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (9 : Fin 17)) := by
  decide +kernel

theorem colData20_9 : minorCols20 9 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 9) := by
  decide +kernel

theorem dotRow20_9 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 9) (minorCols20 j)).sum) % 101 =
      if (9 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_9 : ∀ j : Fin 17,
    minor20 9 j = QuotientModel.residueTable entries20 9 j := by
  decide +kernel

theorem rowData20_10 : invRows20 10 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (10 : Fin 17)) := by
  decide +kernel

theorem colData20_10 : minorCols20 10 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 10) := by
  decide +kernel

theorem dotRow20_10 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 10) (minorCols20 j)).sum) % 101 =
      if (10 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_10 : ∀ j : Fin 17,
    minor20 10 j = QuotientModel.residueTable entries20 10 j := by
  decide +kernel

theorem rowData20_11 : invRows20 11 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (11 : Fin 17)) := by
  decide +kernel

theorem colData20_11 : minorCols20 11 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 11) := by
  decide +kernel

theorem dotRow20_11 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 11) (minorCols20 j)).sum) % 101 =
      if (11 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_11 : ∀ j : Fin 17,
    minor20 11 j = QuotientModel.residueTable entries20 11 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

