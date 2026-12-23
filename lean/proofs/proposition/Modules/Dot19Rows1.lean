import Dot2223t19Matrices
import Dot18Rows3

namespace PrincipalNullity.FiniteChecks

theorem rowData19_0 : invRows19 0 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (0 : Fin 17)) := by
  decide +kernel

theorem colData19_0 : minorCols19 0 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 0) := by
  decide +kernel

theorem dotRow19_0 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 0) (minorCols19 j)).sum) % 101 =
      if (0 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_0 : ∀ j : Fin 17,
    minor19 0 j = QuotientModel.residueTable entries19 0 j := by
  decide +kernel

theorem rowData19_1 : invRows19 1 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (1 : Fin 17)) := by
  decide +kernel

theorem colData19_1 : minorCols19 1 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 1) := by
  decide +kernel

theorem dotRow19_1 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 1) (minorCols19 j)).sum) % 101 =
      if (1 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_1 : ∀ j : Fin 17,
    minor19 1 j = QuotientModel.residueTable entries19 1 j := by
  decide +kernel

theorem rowData19_2 : invRows19 2 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (2 : Fin 17)) := by
  decide +kernel

theorem colData19_2 : minorCols19 2 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 2) := by
  decide +kernel

theorem dotRow19_2 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 2) (minorCols19 j)).sum) % 101 =
      if (2 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_2 : ∀ j : Fin 17,
    minor19 2 j = QuotientModel.residueTable entries19 2 j := by
  decide +kernel

theorem rowData19_3 : invRows19 3 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (3 : Fin 17)) := by
  decide +kernel

theorem colData19_3 : minorCols19 3 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 3) := by
  decide +kernel

theorem dotRow19_3 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 3) (minorCols19 j)).sum) % 101 =
      if (3 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_3 : ∀ j : Fin 17,
    minor19 3 j = QuotientModel.residueTable entries19 3 j := by
  decide +kernel

theorem rowData19_4 : invRows19 4 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (4 : Fin 17)) := by
  decide +kernel

theorem colData19_4 : minorCols19 4 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 4) := by
  decide +kernel

theorem dotRow19_4 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 4) (minorCols19 j)).sum) % 101 =
      if (4 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_4 : ∀ j : Fin 17,
    minor19 4 j = QuotientModel.residueTable entries19 4 j := by
  decide +kernel

theorem rowData19_5 : invRows19 5 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t19.inverseEntries (5 : Fin 17)) := by
  decide +kernel

theorem colData19_5 : minorCols19 5 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries19 k 5) := by
  decide +kernel

theorem dotRow19_5 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows19 5) (minorCols19 j)).sum) % 101 =
      if (5 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow19_5 : ∀ j : Fin 17,
    minor19 5 j = QuotientModel.residueTable entries19 5 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

