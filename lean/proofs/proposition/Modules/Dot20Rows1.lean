import Dot2223t20Matrices
import Dot19Rows3

namespace PrincipalNullity.FiniteChecks

theorem rowData20_0 : invRows20 0 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (0 : Fin 17)) := by
  decide +kernel

theorem colData20_0 : minorCols20 0 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 0) := by
  decide +kernel

theorem dotRow20_0 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 0) (minorCols20 j)).sum) % 101 =
      if (0 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_0 : ∀ j : Fin 17,
    minor20 0 j = QuotientModel.residueTable entries20 0 j := by
  decide +kernel

theorem rowData20_1 : invRows20 1 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (1 : Fin 17)) := by
  decide +kernel

theorem colData20_1 : minorCols20 1 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 1) := by
  decide +kernel

theorem dotRow20_1 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 1) (minorCols20 j)).sum) % 101 =
      if (1 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_1 : ∀ j : Fin 17,
    minor20 1 j = QuotientModel.residueTable entries20 1 j := by
  decide +kernel

theorem rowData20_2 : invRows20 2 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (2 : Fin 17)) := by
  decide +kernel

theorem colData20_2 : minorCols20 2 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 2) := by
  decide +kernel

theorem dotRow20_2 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 2) (minorCols20 j)).sum) % 101 =
      if (2 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_2 : ∀ j : Fin 17,
    minor20 2 j = QuotientModel.residueTable entries20 2 j := by
  decide +kernel

theorem rowData20_3 : invRows20 3 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (3 : Fin 17)) := by
  decide +kernel

theorem colData20_3 : minorCols20 3 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 3) := by
  decide +kernel

theorem dotRow20_3 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 3) (minorCols20 j)).sum) % 101 =
      if (3 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_3 : ∀ j : Fin 17,
    minor20 3 j = QuotientModel.residueTable entries20 3 j := by
  decide +kernel

theorem rowData20_4 : invRows20 4 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (4 : Fin 17)) := by
  decide +kernel

theorem colData20_4 : minorCols20 4 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 4) := by
  decide +kernel

theorem dotRow20_4 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 4) (minorCols20 j)).sum) % 101 =
      if (4 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_4 : ∀ j : Fin 17,
    minor20 4 j = QuotientModel.residueTable entries20 4 j := by
  decide +kernel

theorem rowData20_5 : invRows20 5 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t20.inverseEntries (5 : Fin 17)) := by
  decide +kernel

theorem colData20_5 : minorCols20 5 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries20 k 5) := by
  decide +kernel

theorem dotRow20_5 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows20 5) (minorCols20 j)).sum) % 101 =
      if (5 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow20_5 : ∀ j : Fin 17,
    minor20 5 j = QuotientModel.residueTable entries20 5 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

