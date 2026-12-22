import Dot2223t16Matrices
import Dot15Rows3

namespace PrincipalNullity.FiniteChecks

theorem rowData16_0 : invRows16 0 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (0 : Fin 17)) := by
  decide +kernel

theorem colData16_0 : minorCols16 0 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 0) := by
  decide +kernel

theorem dotRow16_0 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 0) (minorCols16 j)).sum) % 101 =
      if (0 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_0 : ∀ j : Fin 17,
    minor16 0 j = QuotientModel.residueTable entries16 0 j := by
  decide +kernel

theorem rowData16_1 : invRows16 1 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (1 : Fin 17)) := by
  decide +kernel

theorem colData16_1 : minorCols16 1 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 1) := by
  decide +kernel

theorem dotRow16_1 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 1) (minorCols16 j)).sum) % 101 =
      if (1 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_1 : ∀ j : Fin 17,
    minor16 1 j = QuotientModel.residueTable entries16 1 j := by
  decide +kernel

theorem rowData16_2 : invRows16 2 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (2 : Fin 17)) := by
  decide +kernel

theorem colData16_2 : minorCols16 2 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 2) := by
  decide +kernel

theorem dotRow16_2 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 2) (minorCols16 j)).sum) % 101 =
      if (2 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_2 : ∀ j : Fin 17,
    minor16 2 j = QuotientModel.residueTable entries16 2 j := by
  decide +kernel

theorem rowData16_3 : invRows16 3 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (3 : Fin 17)) := by
  decide +kernel

theorem colData16_3 : minorCols16 3 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 3) := by
  decide +kernel

theorem dotRow16_3 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 3) (minorCols16 j)).sum) % 101 =
      if (3 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_3 : ∀ j : Fin 17,
    minor16 3 j = QuotientModel.residueTable entries16 3 j := by
  decide +kernel

theorem rowData16_4 : invRows16 4 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (4 : Fin 17)) := by
  decide +kernel

theorem colData16_4 : minorCols16 4 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 4) := by
  decide +kernel

theorem dotRow16_4 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 4) (minorCols16 j)).sum) % 101 =
      if (4 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_4 : ∀ j : Fin 17,
    minor16 4 j = QuotientModel.residueTable entries16 4 j := by
  decide +kernel

theorem rowData16_5 : invRows16 5 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (5 : Fin 17)) := by
  decide +kernel

theorem colData16_5 : minorCols16 5 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 5) := by
  decide +kernel

theorem dotRow16_5 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 5) (minorCols16 j)).sum) % 101 =
      if (5 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_5 : ∀ j : Fin 17,
    minor16 5 j = QuotientModel.residueTable entries16 5 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

