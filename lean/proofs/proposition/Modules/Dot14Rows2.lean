import Dot2223t14Matrices
import Dot14Rows1

namespace PrincipalNullity.FiniteChecks

theorem rowData14_6 : invRows14 6 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (6 : Fin 17)) := by
  decide +kernel

theorem colData14_6 : minorCols14 6 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 6) := by
  decide +kernel

theorem dotRow14_6 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 6) (minorCols14 j)).sum) % 101 =
      if (6 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_6 : ∀ j : Fin 17,
    minor14 6 j = QuotientModel.residueTable entries14 6 j := by
  decide +kernel

theorem rowData14_7 : invRows14 7 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (7 : Fin 17)) := by
  decide +kernel

theorem colData14_7 : minorCols14 7 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 7) := by
  decide +kernel

theorem dotRow14_7 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 7) (minorCols14 j)).sum) % 101 =
      if (7 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_7 : ∀ j : Fin 17,
    minor14 7 j = QuotientModel.residueTable entries14 7 j := by
  decide +kernel

theorem rowData14_8 : invRows14 8 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (8 : Fin 17)) := by
  decide +kernel

theorem colData14_8 : minorCols14 8 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 8) := by
  decide +kernel

theorem dotRow14_8 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 8) (minorCols14 j)).sum) % 101 =
      if (8 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_8 : ∀ j : Fin 17,
    minor14 8 j = QuotientModel.residueTable entries14 8 j := by
  decide +kernel

theorem rowData14_9 : invRows14 9 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (9 : Fin 17)) := by
  decide +kernel

theorem colData14_9 : minorCols14 9 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 9) := by
  decide +kernel

theorem dotRow14_9 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 9) (minorCols14 j)).sum) % 101 =
      if (9 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_9 : ∀ j : Fin 17,
    minor14 9 j = QuotientModel.residueTable entries14 9 j := by
  decide +kernel

theorem rowData14_10 : invRows14 10 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (10 : Fin 17)) := by
  decide +kernel

theorem colData14_10 : minorCols14 10 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 10) := by
  decide +kernel

theorem dotRow14_10 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 10) (minorCols14 j)).sum) % 101 =
      if (10 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_10 : ∀ j : Fin 17,
    minor14 10 j = QuotientModel.residueTable entries14 10 j := by
  decide +kernel

theorem rowData14_11 : invRows14 11 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (11 : Fin 17)) := by
  decide +kernel

theorem colData14_11 : minorCols14 11 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 11) := by
  decide +kernel

theorem dotRow14_11 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 11) (minorCols14 j)).sum) % 101 =
      if (11 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_11 : ∀ j : Fin 17,
    minor14 11 j = QuotientModel.residueTable entries14 11 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

