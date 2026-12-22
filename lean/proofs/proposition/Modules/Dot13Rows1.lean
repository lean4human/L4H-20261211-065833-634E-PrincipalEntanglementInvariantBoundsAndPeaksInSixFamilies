import Dot2223t13Matrices
import Dot12Rows3

namespace PrincipalNullity.FiniteChecks

theorem rowData13_0 : invRows13 0 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (0 : Fin 17)) := by
  decide +kernel

theorem colData13_0 : minorCols13 0 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 0) := by
  decide +kernel

theorem dotRow13_0 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 0) (minorCols13 j)).sum) % 101 =
      if (0 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_0 : ∀ j : Fin 17,
    minor13 0 j = QuotientModel.residueTable entries13 0 j := by
  decide +kernel

theorem rowData13_1 : invRows13 1 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (1 : Fin 17)) := by
  decide +kernel

theorem colData13_1 : minorCols13 1 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 1) := by
  decide +kernel

theorem dotRow13_1 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 1) (minorCols13 j)).sum) % 101 =
      if (1 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_1 : ∀ j : Fin 17,
    minor13 1 j = QuotientModel.residueTable entries13 1 j := by
  decide +kernel

theorem rowData13_2 : invRows13 2 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (2 : Fin 17)) := by
  decide +kernel

theorem colData13_2 : minorCols13 2 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 2) := by
  decide +kernel

theorem dotRow13_2 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 2) (minorCols13 j)).sum) % 101 =
      if (2 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_2 : ∀ j : Fin 17,
    minor13 2 j = QuotientModel.residueTable entries13 2 j := by
  decide +kernel

theorem rowData13_3 : invRows13 3 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (3 : Fin 17)) := by
  decide +kernel

theorem colData13_3 : minorCols13 3 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 3) := by
  decide +kernel

theorem dotRow13_3 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 3) (minorCols13 j)).sum) % 101 =
      if (3 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_3 : ∀ j : Fin 17,
    minor13 3 j = QuotientModel.residueTable entries13 3 j := by
  decide +kernel

theorem rowData13_4 : invRows13 4 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (4 : Fin 17)) := by
  decide +kernel

theorem colData13_4 : minorCols13 4 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 4) := by
  decide +kernel

theorem dotRow13_4 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 4) (minorCols13 j)).sum) % 101 =
      if (4 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_4 : ∀ j : Fin 17,
    minor13 4 j = QuotientModel.residueTable entries13 4 j := by
  decide +kernel

theorem rowData13_5 : invRows13 5 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (5 : Fin 17)) := by
  decide +kernel

theorem colData13_5 : minorCols13 5 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 5) := by
  decide +kernel

theorem dotRow13_5 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 5) (minorCols13 j)).sum) % 101 =
      if (5 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_5 : ∀ j : Fin 17,
    minor13 5 j = QuotientModel.residueTable entries13 5 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

