import Dot2223t12Matrices
import Dot11Rows3

namespace PrincipalNullity.FiniteChecks

theorem rowData12_0 : invRows12 0 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (0 : Fin 17)) := by
  decide +kernel

theorem colData12_0 : minorCols12 0 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 0) := by
  decide +kernel

theorem dotRow12_0 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 0) (minorCols12 j)).sum) % 101 =
      if (0 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_0 : ∀ j : Fin 17,
    minor12 0 j = QuotientModel.residueTable entries12 0 j := by
  decide +kernel

theorem rowData12_1 : invRows12 1 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (1 : Fin 17)) := by
  decide +kernel

theorem colData12_1 : minorCols12 1 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 1) := by
  decide +kernel

theorem dotRow12_1 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 1) (minorCols12 j)).sum) % 101 =
      if (1 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_1 : ∀ j : Fin 17,
    minor12 1 j = QuotientModel.residueTable entries12 1 j := by
  decide +kernel

theorem rowData12_2 : invRows12 2 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (2 : Fin 17)) := by
  decide +kernel

theorem colData12_2 : minorCols12 2 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 2) := by
  decide +kernel

theorem dotRow12_2 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 2) (minorCols12 j)).sum) % 101 =
      if (2 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_2 : ∀ j : Fin 17,
    minor12 2 j = QuotientModel.residueTable entries12 2 j := by
  decide +kernel

theorem rowData12_3 : invRows12 3 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (3 : Fin 17)) := by
  decide +kernel

theorem colData12_3 : minorCols12 3 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 3) := by
  decide +kernel

theorem dotRow12_3 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 3) (minorCols12 j)).sum) % 101 =
      if (3 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_3 : ∀ j : Fin 17,
    minor12 3 j = QuotientModel.residueTable entries12 3 j := by
  decide +kernel

theorem rowData12_4 : invRows12 4 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (4 : Fin 17)) := by
  decide +kernel

theorem colData12_4 : minorCols12 4 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 4) := by
  decide +kernel

theorem dotRow12_4 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 4) (minorCols12 j)).sum) % 101 =
      if (4 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_4 : ∀ j : Fin 17,
    minor12 4 j = QuotientModel.residueTable entries12 4 j := by
  decide +kernel

theorem rowData12_5 : invRows12 5 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t12.inverseEntries (5 : Fin 17)) := by
  decide +kernel

theorem colData12_5 : minorCols12 5 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries12 k 5) := by
  decide +kernel

theorem dotRow12_5 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows12 5) (minorCols12 j)).sum) % 101 =
      if (5 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow12_5 : ∀ j : Fin 17,
    minor12 5 j = QuotientModel.residueTable entries12 5 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

