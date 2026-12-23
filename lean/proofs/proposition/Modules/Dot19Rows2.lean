import Dot2223t19Matrices
import Dot19Rows1

namespace PrincipalNullity.FiniteChecks

theorem rowData19_6 : invRows19 6 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (6 : Fin 17)) := by
  decide +kernel

theorem colData19_6 : minorCols19 6 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 6) := by
  decide +kernel

theorem dotRow19_6 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 6) (minorCols19 j)).sum) % 101 =
      if (6 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_6 : ∀ j : Fin 17,
    minor19 6 j = QuotientModel.residueTable entries19 6 j := by
  decide +kernel

theorem rowData19_7 : invRows19 7 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (7 : Fin 17)) := by
  decide +kernel

theorem colData19_7 : minorCols19 7 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 7) := by
  decide +kernel

theorem dotRow19_7 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 7) (minorCols19 j)).sum) % 101 =
      if (7 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_7 : ∀ j : Fin 17,
    minor19 7 j = QuotientModel.residueTable entries19 7 j := by
  decide +kernel

theorem rowData19_8 : invRows19 8 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (8 : Fin 17)) := by
  decide +kernel

theorem colData19_8 : minorCols19 8 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 8) := by
  decide +kernel

theorem dotRow19_8 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 8) (minorCols19 j)).sum) % 101 =
      if (8 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_8 : ∀ j : Fin 17,
    minor19 8 j = QuotientModel.residueTable entries19 8 j := by
  decide +kernel

theorem rowData19_9 : invRows19 9 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (9 : Fin 17)) := by
  decide +kernel

theorem colData19_9 : minorCols19 9 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 9) := by
  decide +kernel

theorem dotRow19_9 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 9) (minorCols19 j)).sum) % 101 =
      if (9 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_9 : ∀ j : Fin 17,
    minor19 9 j = QuotientModel.residueTable entries19 9 j := by
  decide +kernel

theorem rowData19_10 : invRows19 10 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (10 : Fin 17)) := by
  decide +kernel

theorem colData19_10 : minorCols19 10 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 10) := by
  decide +kernel

theorem dotRow19_10 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 10) (minorCols19 j)).sum) % 101 =
      if (10 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_10 : ∀ j : Fin 17,
    minor19 10 j = QuotientModel.residueTable entries19 10 j := by
  decide +kernel

theorem rowData19_11 : invRows19 11 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (11 : Fin 17)) := by
  decide +kernel

theorem colData19_11 : minorCols19 11 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 11) := by
  decide +kernel

theorem dotRow19_11 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 11) (minorCols19 j)).sum) % 101 =
      if (11 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_11 : ∀ j : Fin 17,
    minor19 11 j = QuotientModel.residueTable entries19 11 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

