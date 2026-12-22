import Dot2223t21Matrices
import Dot20Rows3

namespace PrincipalNullity.FiniteChecks

theorem rowData21_0 : invRows21 0 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (0 : Fin 17)) := by
  decide +kernel

theorem colData21_0 : minorCols21 0 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 0) := by
  decide +kernel

theorem dotRow21_0 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 0) (minorCols21 j)).sum) % 101 =
      if (0 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_0 : ∀ j : Fin 17,
    minor21 0 j = QuotientModel.residueTable entries21 0 j := by
  decide +kernel

theorem rowData21_1 : invRows21 1 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (1 : Fin 17)) := by
  decide +kernel

theorem colData21_1 : minorCols21 1 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 1) := by
  decide +kernel

theorem dotRow21_1 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 1) (minorCols21 j)).sum) % 101 =
      if (1 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_1 : ∀ j : Fin 17,
    minor21 1 j = QuotientModel.residueTable entries21 1 j := by
  decide +kernel

theorem rowData21_2 : invRows21 2 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (2 : Fin 17)) := by
  decide +kernel

theorem colData21_2 : minorCols21 2 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 2) := by
  decide +kernel

theorem dotRow21_2 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 2) (minorCols21 j)).sum) % 101 =
      if (2 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_2 : ∀ j : Fin 17,
    minor21 2 j = QuotientModel.residueTable entries21 2 j := by
  decide +kernel

theorem rowData21_3 : invRows21 3 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (3 : Fin 17)) := by
  decide +kernel

theorem colData21_3 : minorCols21 3 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 3) := by
  decide +kernel

theorem dotRow21_3 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 3) (minorCols21 j)).sum) % 101 =
      if (3 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_3 : ∀ j : Fin 17,
    minor21 3 j = QuotientModel.residueTable entries21 3 j := by
  decide +kernel

theorem rowData21_4 : invRows21 4 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (4 : Fin 17)) := by
  decide +kernel

theorem colData21_4 : minorCols21 4 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 4) := by
  decide +kernel

theorem dotRow21_4 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 4) (minorCols21 j)).sum) % 101 =
      if (4 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_4 : ∀ j : Fin 17,
    minor21 4 j = QuotientModel.residueTable entries21 4 j := by
  decide +kernel

theorem rowData21_5 : invRows21 5 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (5 : Fin 17)) := by
  decide +kernel

theorem colData21_5 : minorCols21 5 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 5) := by
  decide +kernel

theorem dotRow21_5 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 5) (minorCols21 j)).sum) % 101 =
      if (5 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_5 : ∀ j : Fin 17,
    minor21 5 j = QuotientModel.residueTable entries21 5 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

