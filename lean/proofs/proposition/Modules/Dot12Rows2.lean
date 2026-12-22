import Dot2223t12Matrices
import Dot12Rows1

namespace PrincipalNullity.FiniteChecks

theorem rowData12_6 : invRows12 6 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (6 : Fin 17)) := by
  decide +kernel

theorem colData12_6 : minorCols12 6 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 6) := by
  decide +kernel

theorem dotRow12_6 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 6) (minorCols12 j)).sum) % 101 =
      if (6 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_6 : ∀ j : Fin 17,
    minor12 6 j = QuotientModel.residueTable entries12 6 j := by
  decide +kernel

theorem rowData12_7 : invRows12 7 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (7 : Fin 17)) := by
  decide +kernel

theorem colData12_7 : minorCols12 7 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 7) := by
  decide +kernel

theorem dotRow12_7 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 7) (minorCols12 j)).sum) % 101 =
      if (7 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_7 : ∀ j : Fin 17,
    minor12 7 j = QuotientModel.residueTable entries12 7 j := by
  decide +kernel

theorem rowData12_8 : invRows12 8 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (8 : Fin 17)) := by
  decide +kernel

theorem colData12_8 : minorCols12 8 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 8) := by
  decide +kernel

theorem dotRow12_8 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 8) (minorCols12 j)).sum) % 101 =
      if (8 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_8 : ∀ j : Fin 17,
    minor12 8 j = QuotientModel.residueTable entries12 8 j := by
  decide +kernel

theorem rowData12_9 : invRows12 9 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (9 : Fin 17)) := by
  decide +kernel

theorem colData12_9 : minorCols12 9 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 9) := by
  decide +kernel

theorem dotRow12_9 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 9) (minorCols12 j)).sum) % 101 =
      if (9 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_9 : ∀ j : Fin 17,
    minor12 9 j = QuotientModel.residueTable entries12 9 j := by
  decide +kernel

theorem rowData12_10 : invRows12 10 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (10 : Fin 17)) := by
  decide +kernel

theorem colData12_10 : minorCols12 10 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 10) := by
  decide +kernel

theorem dotRow12_10 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 10) (minorCols12 j)).sum) % 101 =
      if (10 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_10 : ∀ j : Fin 17,
    minor12 10 j = QuotientModel.residueTable entries12 10 j := by
  decide +kernel

theorem rowData12_11 : invRows12 11 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (11 : Fin 17)) := by
  decide +kernel

theorem colData12_11 : minorCols12 11 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 11) := by
  decide +kernel

theorem dotRow12_11 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 11) (minorCols12 j)).sum) % 101 =
      if (11 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_11 : ∀ j : Fin 17,
    minor12 11 j = QuotientModel.residueTable entries12 11 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

