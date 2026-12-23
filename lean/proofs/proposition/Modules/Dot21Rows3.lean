import Dot2223t21Matrices
import Dot21Rows2

namespace PrincipalNullity.FiniteChecks

theorem rowData21_12 : invRows21 12 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (12 : Fin 17)) := by
  decide +kernel

theorem colData21_12 : minorCols21 12 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 12) := by
  decide +kernel

theorem dotRow21_12 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 12) (minorCols21 j)).sum) % 101 =
      if (12 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_12 : ∀ j : Fin 17,
    minor21 12 j = QuotientModel.residueTable entries21 12 j := by
  decide +kernel

theorem rowData21_13 : invRows21 13 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (13 : Fin 17)) := by
  decide +kernel

theorem colData21_13 : minorCols21 13 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 13) := by
  decide +kernel

theorem dotRow21_13 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 13) (minorCols21 j)).sum) % 101 =
      if (13 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_13 : ∀ j : Fin 17,
    minor21 13 j = QuotientModel.residueTable entries21 13 j := by
  decide +kernel

theorem rowData21_14 : invRows21 14 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (14 : Fin 17)) := by
  decide +kernel

theorem colData21_14 : minorCols21 14 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 14) := by
  decide +kernel

theorem dotRow21_14 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 14) (minorCols21 j)).sum) % 101 =
      if (14 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_14 : ∀ j : Fin 17,
    minor21 14 j = QuotientModel.residueTable entries21 14 j := by
  decide +kernel

theorem rowData21_15 : invRows21 15 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (15 : Fin 17)) := by
  decide +kernel

theorem colData21_15 : minorCols21 15 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 15) := by
  decide +kernel

theorem dotRow21_15 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 15) (minorCols21 j)).sum) % 101 =
      if (15 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_15 : ∀ j : Fin 17,
    minor21 15 j = QuotientModel.residueTable entries21 15 j := by
  decide +kernel

theorem rowData21_16 : invRows21 16 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t21.inverseEntries (16 : Fin 17)) := by
  decide +kernel

theorem colData21_16 : minorCols21 16 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries21 k 16) := by
  decide +kernel

theorem dotRow21_16 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows21 16) (minorCols21 j)).sum) % 101 =
      if (16 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow21_16 : ∀ j : Fin 17,
    minor21 16 j = QuotientModel.residueTable entries21 16 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

