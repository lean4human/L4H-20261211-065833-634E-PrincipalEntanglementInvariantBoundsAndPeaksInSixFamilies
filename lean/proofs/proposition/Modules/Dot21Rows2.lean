import Dot2223t21Matrices
import Dot21Rows1

namespace PrincipalNullity.FiniteChecks

theorem rowData21_6 : invRows21 6 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (6 : Fin 17)) := by
  decide +kernel

theorem colData21_6 : minorCols21 6 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 6) := by
  decide +kernel

theorem dotRow21_6 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 6) (minorCols21 j)).sum) % 101 =
      if (6 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_6 : ∀ j : Fin 17,
    minor21 6 j = QuotientModel.residueTable entries21 6 j := by
  decide +kernel

theorem rowData21_7 : invRows21 7 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (7 : Fin 17)) := by
  decide +kernel

theorem colData21_7 : minorCols21 7 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 7) := by
  decide +kernel

theorem dotRow21_7 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 7) (minorCols21 j)).sum) % 101 =
      if (7 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_7 : ∀ j : Fin 17,
    minor21 7 j = QuotientModel.residueTable entries21 7 j := by
  decide +kernel

theorem rowData21_8 : invRows21 8 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (8 : Fin 17)) := by
  decide +kernel

theorem colData21_8 : minorCols21 8 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 8) := by
  decide +kernel

theorem dotRow21_8 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 8) (minorCols21 j)).sum) % 101 =
      if (8 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_8 : ∀ j : Fin 17,
    minor21 8 j = QuotientModel.residueTable entries21 8 j := by
  decide +kernel

theorem rowData21_9 : invRows21 9 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (9 : Fin 17)) := by
  decide +kernel

theorem colData21_9 : minorCols21 9 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 9) := by
  decide +kernel

theorem dotRow21_9 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 9) (minorCols21 j)).sum) % 101 =
      if (9 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_9 : ∀ j : Fin 17,
    minor21 9 j = QuotientModel.residueTable entries21 9 j := by
  decide +kernel

theorem rowData21_10 : invRows21 10 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (10 : Fin 17)) := by
  decide +kernel

theorem colData21_10 : minorCols21 10 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 10) := by
  decide +kernel

theorem dotRow21_10 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 10) (minorCols21 j)).sum) % 101 =
      if (10 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_10 : ∀ j : Fin 17,
    minor21 10 j = QuotientModel.residueTable entries21 10 j := by
  decide +kernel

theorem rowData21_11 : invRows21 11 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (11 : Fin 17)) := by
  decide +kernel

theorem colData21_11 : minorCols21 11 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 11) := by
  decide +kernel

theorem dotRow21_11 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 11) (minorCols21 j)).sum) % 101 =
      if (11 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_11 : ∀ j : Fin 17,
    minor21 11 j = QuotientModel.residueTable entries21 11 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

