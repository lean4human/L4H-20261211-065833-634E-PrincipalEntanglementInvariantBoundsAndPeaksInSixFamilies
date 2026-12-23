import Dot2223t11Matrices
import Dot11Rows1

namespace PrincipalNullity.FiniteChecks

theorem rowData11_6 : invRows11 6 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (6 : Fin 17)) := by
  decide +kernel

theorem colData11_6 : minorCols11 6 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 6) := by
  decide +kernel

theorem dotRow11_6 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 6) (minorCols11 j)).sum) % 101 =
      if (6 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_6 : ∀ j : Fin 17,
    minor11 6 j = QuotientModel.residueTable entries11 6 j := by
  decide +kernel

theorem rowData11_7 : invRows11 7 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (7 : Fin 17)) := by
  decide +kernel

theorem colData11_7 : minorCols11 7 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 7) := by
  decide +kernel

theorem dotRow11_7 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 7) (minorCols11 j)).sum) % 101 =
      if (7 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_7 : ∀ j : Fin 17,
    minor11 7 j = QuotientModel.residueTable entries11 7 j := by
  decide +kernel

theorem rowData11_8 : invRows11 8 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (8 : Fin 17)) := by
  decide +kernel

theorem colData11_8 : minorCols11 8 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 8) := by
  decide +kernel

theorem dotRow11_8 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 8) (minorCols11 j)).sum) % 101 =
      if (8 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_8 : ∀ j : Fin 17,
    minor11 8 j = QuotientModel.residueTable entries11 8 j := by
  decide +kernel

theorem rowData11_9 : invRows11 9 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (9 : Fin 17)) := by
  decide +kernel

theorem colData11_9 : minorCols11 9 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 9) := by
  decide +kernel

theorem dotRow11_9 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 9) (minorCols11 j)).sum) % 101 =
      if (9 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_9 : ∀ j : Fin 17,
    minor11 9 j = QuotientModel.residueTable entries11 9 j := by
  decide +kernel

theorem rowData11_10 : invRows11 10 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (10 : Fin 17)) := by
  decide +kernel

theorem colData11_10 : minorCols11 10 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 10) := by
  decide +kernel

theorem dotRow11_10 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 10) (minorCols11 j)).sum) % 101 =
      if (10 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_10 : ∀ j : Fin 17,
    minor11 10 j = QuotientModel.residueTable entries11 10 j := by
  decide +kernel

theorem rowData11_11 : invRows11 11 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (11 : Fin 17)) := by
  decide +kernel

theorem colData11_11 : minorCols11 11 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 11) := by
  decide +kernel

theorem dotRow11_11 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 11) (minorCols11 j)).sum) % 101 =
      if (11 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_11 : ∀ j : Fin 17,
    minor11 11 j = QuotientModel.residueTable entries11 11 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

