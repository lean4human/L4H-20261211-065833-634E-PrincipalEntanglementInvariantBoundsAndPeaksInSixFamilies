import Dot2223t16Matrices
import Dot16Rows1

namespace PrincipalNullity.FiniteChecks

theorem rowData16_6 : invRows16 6 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (6 : Fin 17)) := by
  decide +kernel

theorem colData16_6 : minorCols16 6 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 6) := by
  decide +kernel

theorem dotRow16_6 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 6) (minorCols16 j)).sum) % 101 =
      if (6 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_6 : ∀ j : Fin 17,
    minor16 6 j = QuotientModel.residueTable entries16 6 j := by
  decide +kernel

theorem rowData16_7 : invRows16 7 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (7 : Fin 17)) := by
  decide +kernel

theorem colData16_7 : minorCols16 7 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 7) := by
  decide +kernel

theorem dotRow16_7 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 7) (minorCols16 j)).sum) % 101 =
      if (7 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_7 : ∀ j : Fin 17,
    minor16 7 j = QuotientModel.residueTable entries16 7 j := by
  decide +kernel

theorem rowData16_8 : invRows16 8 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (8 : Fin 17)) := by
  decide +kernel

theorem colData16_8 : minorCols16 8 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 8) := by
  decide +kernel

theorem dotRow16_8 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 8) (minorCols16 j)).sum) % 101 =
      if (8 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_8 : ∀ j : Fin 17,
    minor16 8 j = QuotientModel.residueTable entries16 8 j := by
  decide +kernel

theorem rowData16_9 : invRows16 9 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (9 : Fin 17)) := by
  decide +kernel

theorem colData16_9 : minorCols16 9 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 9) := by
  decide +kernel

theorem dotRow16_9 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 9) (minorCols16 j)).sum) % 101 =
      if (9 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_9 : ∀ j : Fin 17,
    minor16 9 j = QuotientModel.residueTable entries16 9 j := by
  decide +kernel

theorem rowData16_10 : invRows16 10 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (10 : Fin 17)) := by
  decide +kernel

theorem colData16_10 : minorCols16 10 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 10) := by
  decide +kernel

theorem dotRow16_10 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 10) (minorCols16 j)).sum) % 101 =
      if (10 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_10 : ∀ j : Fin 17,
    minor16 10 j = QuotientModel.residueTable entries16 10 j := by
  decide +kernel

theorem rowData16_11 : invRows16 11 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (11 : Fin 17)) := by
  decide +kernel

theorem colData16_11 : minorCols16 11 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 11) := by
  decide +kernel

theorem dotRow16_11 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 11) (minorCols16 j)).sum) % 101 =
      if (11 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_11 : ∀ j : Fin 17,
    minor16 11 j = QuotientModel.residueTable entries16 11 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

