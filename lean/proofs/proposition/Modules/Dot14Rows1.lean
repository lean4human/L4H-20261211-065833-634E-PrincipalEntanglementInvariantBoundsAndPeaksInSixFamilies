import Dot2223t14Matrices
import Dot13Rows3

namespace PrincipalNullity.FiniteChecks

theorem rowData14_0 : invRows14 0 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (0 : Fin 17)) := by
  decide +kernel

theorem colData14_0 : minorCols14 0 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 0) := by
  decide +kernel

theorem dotRow14_0 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 0) (minorCols14 j)).sum) % 101 =
      if (0 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_0 : ∀ j : Fin 17,
    minor14 0 j = QuotientModel.residueTable entries14 0 j := by
  decide +kernel

theorem rowData14_1 : invRows14 1 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (1 : Fin 17)) := by
  decide +kernel

theorem colData14_1 : minorCols14 1 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 1) := by
  decide +kernel

theorem dotRow14_1 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 1) (minorCols14 j)).sum) % 101 =
      if (1 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_1 : ∀ j : Fin 17,
    minor14 1 j = QuotientModel.residueTable entries14 1 j := by
  decide +kernel

theorem rowData14_2 : invRows14 2 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (2 : Fin 17)) := by
  decide +kernel

theorem colData14_2 : minorCols14 2 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 2) := by
  decide +kernel

theorem dotRow14_2 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 2) (minorCols14 j)).sum) % 101 =
      if (2 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_2 : ∀ j : Fin 17,
    minor14 2 j = QuotientModel.residueTable entries14 2 j := by
  decide +kernel

theorem rowData14_3 : invRows14 3 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (3 : Fin 17)) := by
  decide +kernel

theorem colData14_3 : minorCols14 3 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 3) := by
  decide +kernel

theorem dotRow14_3 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 3) (minorCols14 j)).sum) % 101 =
      if (3 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_3 : ∀ j : Fin 17,
    minor14 3 j = QuotientModel.residueTable entries14 3 j := by
  decide +kernel

theorem rowData14_4 : invRows14 4 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (4 : Fin 17)) := by
  decide +kernel

theorem colData14_4 : minorCols14 4 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 4) := by
  decide +kernel

theorem dotRow14_4 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 4) (minorCols14 j)).sum) % 101 =
      if (4 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_4 : ∀ j : Fin 17,
    minor14 4 j = QuotientModel.residueTable entries14 4 j := by
  decide +kernel

theorem rowData14_5 : invRows14 5 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (5 : Fin 17)) := by
  decide +kernel

theorem colData14_5 : minorCols14 5 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 5) := by
  decide +kernel

theorem dotRow14_5 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 5) (minorCols14 j)).sum) % 101 =
      if (5 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_5 : ∀ j : Fin 17,
    minor14 5 j = QuotientModel.residueTable entries14 5 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

