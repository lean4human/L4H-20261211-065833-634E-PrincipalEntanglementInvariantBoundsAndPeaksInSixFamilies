import Dot2223t11Matrices
import Dot11Rows2

namespace PrincipalNullity.FiniteChecks

theorem rowData11_12 : invRows11 12 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (12 : Fin 17)) := by
  decide +kernel

theorem colData11_12 : minorCols11 12 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 12) := by
  decide +kernel

theorem dotRow11_12 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 12) (minorCols11 j)).sum) % 101 =
      if (12 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_12 : ∀ j : Fin 17,
    minor11 12 j = QuotientModel.residueTable entries11 12 j := by
  decide +kernel

theorem rowData11_13 : invRows11 13 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (13 : Fin 17)) := by
  decide +kernel

theorem colData11_13 : minorCols11 13 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 13) := by
  decide +kernel

theorem dotRow11_13 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 13) (minorCols11 j)).sum) % 101 =
      if (13 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_13 : ∀ j : Fin 17,
    minor11 13 j = QuotientModel.residueTable entries11 13 j := by
  decide +kernel

theorem rowData11_14 : invRows11 14 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (14 : Fin 17)) := by
  decide +kernel

theorem colData11_14 : minorCols11 14 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 14) := by
  decide +kernel

theorem dotRow11_14 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 14) (minorCols11 j)).sum) % 101 =
      if (14 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_14 : ∀ j : Fin 17,
    minor11 14 j = QuotientModel.residueTable entries11 14 j := by
  decide +kernel

theorem rowData11_15 : invRows11 15 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (15 : Fin 17)) := by
  decide +kernel

theorem colData11_15 : minorCols11 15 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 15) := by
  decide +kernel

theorem dotRow11_15 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 15) (minorCols11 j)).sum) % 101 =
      if (15 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_15 : ∀ j : Fin 17,
    minor11 15 j = QuotientModel.residueTable entries11 15 j := by
  decide +kernel

theorem rowData11_16 : invRows11 16 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t11.inverseEntries (16 : Fin 17)) := by
  decide +kernel

theorem colData11_16 : minorCols11 16 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries11 k 16) := by
  decide +kernel

theorem dotRow11_16 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows11 16) (minorCols11 j)).sum) % 101 =
      if (16 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow11_16 : ∀ j : Fin 17,
    minor11 16 j = QuotientModel.residueTable entries11 16 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

