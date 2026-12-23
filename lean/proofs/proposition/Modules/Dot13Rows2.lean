import Dot2223t13Matrices
import Dot13Rows1

namespace PrincipalNullity.FiniteChecks

theorem rowData13_6 : invRows13 6 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (6 : Fin 17)) := by
  decide +kernel

theorem colData13_6 : minorCols13 6 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 6) := by
  decide +kernel

theorem dotRow13_6 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 6) (minorCols13 j)).sum) % 101 =
      if (6 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_6 : ∀ j : Fin 17,
    minor13 6 j = QuotientModel.residueTable entries13 6 j := by
  decide +kernel

theorem rowData13_7 : invRows13 7 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (7 : Fin 17)) := by
  decide +kernel

theorem colData13_7 : minorCols13 7 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 7) := by
  decide +kernel

theorem dotRow13_7 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 7) (minorCols13 j)).sum) % 101 =
      if (7 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_7 : ∀ j : Fin 17,
    minor13 7 j = QuotientModel.residueTable entries13 7 j := by
  decide +kernel

theorem rowData13_8 : invRows13 8 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (8 : Fin 17)) := by
  decide +kernel

theorem colData13_8 : minorCols13 8 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 8) := by
  decide +kernel

theorem dotRow13_8 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 8) (minorCols13 j)).sum) % 101 =
      if (8 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_8 : ∀ j : Fin 17,
    minor13 8 j = QuotientModel.residueTable entries13 8 j := by
  decide +kernel

theorem rowData13_9 : invRows13 9 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (9 : Fin 17)) := by
  decide +kernel

theorem colData13_9 : minorCols13 9 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 9) := by
  decide +kernel

theorem dotRow13_9 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 9) (minorCols13 j)).sum) % 101 =
      if (9 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_9 : ∀ j : Fin 17,
    minor13 9 j = QuotientModel.residueTable entries13 9 j := by
  decide +kernel

theorem rowData13_10 : invRows13 10 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (10 : Fin 17)) := by
  decide +kernel

theorem colData13_10 : minorCols13 10 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 10) := by
  decide +kernel

theorem dotRow13_10 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 10) (minorCols13 j)).sum) % 101 =
      if (10 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_10 : ∀ j : Fin 17,
    minor13 10 j = QuotientModel.residueTable entries13 10 j := by
  decide +kernel

theorem rowData13_11 : invRows13 11 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (11 : Fin 17)) := by
  decide +kernel

theorem colData13_11 : minorCols13 11 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 11) := by
  decide +kernel

theorem dotRow13_11 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 11) (minorCols13 j)).sum) % 101 =
      if (11 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_11 : ∀ j : Fin 17,
    minor13 11 j = QuotientModel.residueTable entries13 11 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

