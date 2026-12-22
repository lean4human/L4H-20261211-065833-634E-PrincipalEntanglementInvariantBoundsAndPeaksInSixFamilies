import Dot2223t16Matrices
import Dot16Rows2

namespace PrincipalNullity.FiniteChecks

theorem rowData16_12 : invRows16 12 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (12 : Fin 17)) := by
  decide +kernel

theorem colData16_12 : minorCols16 12 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 12) := by
  decide +kernel

theorem dotRow16_12 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 12) (minorCols16 j)).sum) % 101 =
      if (12 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_12 : ∀ j : Fin 17,
    minor16 12 j = QuotientModel.residueTable entries16 12 j := by
  decide +kernel

theorem rowData16_13 : invRows16 13 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (13 : Fin 17)) := by
  decide +kernel

theorem colData16_13 : minorCols16 13 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 13) := by
  decide +kernel

theorem dotRow16_13 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 13) (minorCols16 j)).sum) % 101 =
      if (13 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_13 : ∀ j : Fin 17,
    minor16 13 j = QuotientModel.residueTable entries16 13 j := by
  decide +kernel

theorem rowData16_14 : invRows16 14 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (14 : Fin 17)) := by
  decide +kernel

theorem colData16_14 : minorCols16 14 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 14) := by
  decide +kernel

theorem dotRow16_14 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 14) (minorCols16 j)).sum) % 101 =
      if (14 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_14 : ∀ j : Fin 17,
    minor16 14 j = QuotientModel.residueTable entries16 14 j := by
  decide +kernel

theorem rowData16_15 : invRows16 15 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (15 : Fin 17)) := by
  decide +kernel

theorem colData16_15 : minorCols16 15 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 15) := by
  decide +kernel

theorem dotRow16_15 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 15) (minorCols16 j)).sum) % 101 =
      if (15 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_15 : ∀ j : Fin 17,
    minor16 15 j = QuotientModel.residueTable entries16 15 j := by
  decide +kernel

theorem rowData16_16 : invRows16 16 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t16.inverseEntries (16 : Fin 17)) := by
  decide +kernel

theorem colData16_16 : minorCols16 16 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries16 k 16) := by
  decide +kernel

theorem dotRow16_16 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows16 16) (minorCols16 j)).sum) % 101 =
      if (16 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow16_16 : ∀ j : Fin 17,
    minor16 16 j = QuotientModel.residueTable entries16 16 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

