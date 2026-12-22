import Dot2223t11Matrices
import Dot10Rows6

namespace PrincipalNullity.FiniteChecks

theorem rowData11_0 : invRows11 0 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (0 : Fin 17)) := by
  decide +kernel

theorem colData11_0 : minorCols11 0 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 0) := by
  decide +kernel

theorem dotRow11_0 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 0) (minorCols11 j)).sum) % 101 =
      if (0 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_0 : ∀ j : Fin 17,
    minor11 0 j = QuotientModel.residueTable entries11 0 j := by
  decide +kernel

theorem rowData11_1 : invRows11 1 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (1 : Fin 17)) := by
  decide +kernel

theorem colData11_1 : minorCols11 1 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 1) := by
  decide +kernel

theorem dotRow11_1 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 1) (minorCols11 j)).sum) % 101 =
      if (1 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_1 : ∀ j : Fin 17,
    minor11 1 j = QuotientModel.residueTable entries11 1 j := by
  decide +kernel

theorem rowData11_2 : invRows11 2 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (2 : Fin 17)) := by
  decide +kernel

theorem colData11_2 : minorCols11 2 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 2) := by
  decide +kernel

theorem dotRow11_2 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 2) (minorCols11 j)).sum) % 101 =
      if (2 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_2 : ∀ j : Fin 17,
    minor11 2 j = QuotientModel.residueTable entries11 2 j := by
  decide +kernel

theorem rowData11_3 : invRows11 3 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (3 : Fin 17)) := by
  decide +kernel

theorem colData11_3 : minorCols11 3 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 3) := by
  decide +kernel

theorem dotRow11_3 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 3) (minorCols11 j)).sum) % 101 =
      if (3 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_3 : ∀ j : Fin 17,
    minor11 3 j = QuotientModel.residueTable entries11 3 j := by
  decide +kernel

theorem rowData11_4 : invRows11 4 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (4 : Fin 17)) := by
  decide +kernel

theorem colData11_4 : minorCols11 4 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 4) := by
  decide +kernel

theorem dotRow11_4 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 4) (minorCols11 j)).sum) % 101 =
      if (4 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_4 : ∀ j : Fin 17,
    minor11 4 j = QuotientModel.residueTable entries11 4 j := by
  decide +kernel

theorem rowData11_5 : invRows11 5 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (5 : Fin 17)) := by
  decide +kernel

theorem colData11_5 : minorCols11 5 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 5) := by
  decide +kernel

theorem dotRow11_5 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 5) (minorCols11 j)).sum) % 101 =
      if (5 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_5 : ∀ j : Fin 17,
    minor11 5 j = QuotientModel.residueTable entries11 5 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

