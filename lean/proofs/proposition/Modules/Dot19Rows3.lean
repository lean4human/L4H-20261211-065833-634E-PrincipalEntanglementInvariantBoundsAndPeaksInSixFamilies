import Dot2223t19Matrices
import Dot19Rows2

namespace PrincipalNullity.FiniteChecks

theorem rowData19_12 : invRows19 12 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (12 : Fin 17)) := by
  decide +kernel

theorem colData19_12 : minorCols19 12 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 12) := by
  decide +kernel

theorem dotRow19_12 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 12) (minorCols19 j)).sum) % 101 =
      if (12 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_12 : ∀ j : Fin 17,
    minor19 12 j = QuotientModel.residueTable entries19 12 j := by
  decide +kernel

theorem rowData19_13 : invRows19 13 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (13 : Fin 17)) := by
  decide +kernel

theorem colData19_13 : minorCols19 13 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 13) := by
  decide +kernel

theorem dotRow19_13 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 13) (minorCols19 j)).sum) % 101 =
      if (13 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_13 : ∀ j : Fin 17,
    minor19 13 j = QuotientModel.residueTable entries19 13 j := by
  decide +kernel

theorem rowData19_14 : invRows19 14 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (14 : Fin 17)) := by
  decide +kernel

theorem colData19_14 : minorCols19 14 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 14) := by
  decide +kernel

theorem dotRow19_14 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 14) (minorCols19 j)).sum) % 101 =
      if (14 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_14 : ∀ j : Fin 17,
    minor19 14 j = QuotientModel.residueTable entries19 14 j := by
  decide +kernel

theorem rowData19_15 : invRows19 15 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (15 : Fin 17)) := by
  decide +kernel

theorem colData19_15 : minorCols19 15 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 15) := by
  decide +kernel

theorem dotRow19_15 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 15) (minorCols19 j)).sum) % 101 =
      if (15 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_15 : ∀ j : Fin 17,
    minor19 15 j = QuotientModel.residueTable entries19 15 j := by
  decide +kernel

theorem rowData19_16 : invRows19 16 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (16 : Fin 17)) := by
  decide +kernel

theorem colData19_16 : minorCols19 16 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 16) := by
  decide +kernel

theorem dotRow19_16 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 16) (minorCols19 j)).sum) % 101 =
      if (16 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_16 : ∀ j : Fin 17,
    minor19 16 j = QuotientModel.residueTable entries19 16 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

