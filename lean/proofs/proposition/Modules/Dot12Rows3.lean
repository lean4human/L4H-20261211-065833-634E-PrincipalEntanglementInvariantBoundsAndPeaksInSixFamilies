import Dot2223t12Matrices
import Dot12Rows2

namespace PrincipalNullity.FiniteChecks

theorem rowData12_12 : invRows12 12 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (12 : Fin 17)) := by
  decide +kernel

theorem colData12_12 : minorCols12 12 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 12) := by
  decide +kernel

theorem dotRow12_12 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 12) (minorCols12 j)).sum) % 101 =
      if (12 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_12 : ∀ j : Fin 17,
    minor12 12 j = QuotientModel.residueTable entries12 12 j := by
  decide +kernel

theorem rowData12_13 : invRows12 13 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (13 : Fin 17)) := by
  decide +kernel

theorem colData12_13 : minorCols12 13 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 13) := by
  decide +kernel

theorem dotRow12_13 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 13) (minorCols12 j)).sum) % 101 =
      if (13 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_13 : ∀ j : Fin 17,
    minor12 13 j = QuotientModel.residueTable entries12 13 j := by
  decide +kernel

theorem rowData12_14 : invRows12 14 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (14 : Fin 17)) := by
  decide +kernel

theorem colData12_14 : minorCols12 14 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 14) := by
  decide +kernel

theorem dotRow12_14 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 14) (minorCols12 j)).sum) % 101 =
      if (14 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_14 : ∀ j : Fin 17,
    minor12 14 j = QuotientModel.residueTable entries12 14 j := by
  decide +kernel

theorem rowData12_15 : invRows12 15 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (15 : Fin 17)) := by
  decide +kernel

theorem colData12_15 : minorCols12 15 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 15) := by
  decide +kernel

theorem dotRow12_15 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 15) (minorCols12 j)).sum) % 101 =
      if (15 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_15 : ∀ j : Fin 17,
    minor12 15 j = QuotientModel.residueTable entries12 15 j := by
  decide +kernel

theorem rowData12_16 : invRows12 16 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (16 : Fin 17)) := by
  decide +kernel

theorem colData12_16 : minorCols12 16 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 16) := by
  decide +kernel

theorem dotRow12_16 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 16) (minorCols12 j)).sum) % 101 =
      if (16 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_16 : ∀ j : Fin 17,
    minor12 16 j = QuotientModel.residueTable entries12 16 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

