import Dot2223t14Matrices
import Dot14Rows2

namespace PrincipalNullity.FiniteChecks

theorem rowData14_12 : invRows14 12 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (12 : Fin 17)) := by
  decide +kernel

theorem colData14_12 : minorCols14 12 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 12) := by
  decide +kernel

theorem dotRow14_12 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 12) (minorCols14 j)).sum) % 101 =
      if (12 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_12 : ∀ j : Fin 17,
    minor14 12 j = QuotientModel.residueTable entries14 12 j := by
  decide +kernel

theorem rowData14_13 : invRows14 13 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (13 : Fin 17)) := by
  decide +kernel

theorem colData14_13 : minorCols14 13 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 13) := by
  decide +kernel

theorem dotRow14_13 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 13) (minorCols14 j)).sum) % 101 =
      if (13 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_13 : ∀ j : Fin 17,
    minor14 13 j = QuotientModel.residueTable entries14 13 j := by
  decide +kernel

theorem rowData14_14 : invRows14 14 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (14 : Fin 17)) := by
  decide +kernel

theorem colData14_14 : minorCols14 14 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 14) := by
  decide +kernel

theorem dotRow14_14 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 14) (minorCols14 j)).sum) % 101 =
      if (14 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_14 : ∀ j : Fin 17,
    minor14 14 j = QuotientModel.residueTable entries14 14 j := by
  decide +kernel

theorem rowData14_15 : invRows14 15 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (15 : Fin 17)) := by
  decide +kernel

theorem colData14_15 : minorCols14 15 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 15) := by
  decide +kernel

theorem dotRow14_15 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 15) (minorCols14 j)).sum) % 101 =
      if (15 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_15 : ∀ j : Fin 17,
    minor14 15 j = QuotientModel.residueTable entries14 15 j := by
  decide +kernel

theorem rowData14_16 : invRows14 16 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t14.inverseEntries (16 : Fin 17)) := by
  decide +kernel

theorem colData14_16 : minorCols14 16 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries14 k 16) := by
  decide +kernel

theorem dotRow14_16 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows14 16) (minorCols14 j)).sum) % 101 =
      if (16 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow14_16 : ∀ j : Fin 17,
    minor14 16 j = QuotientModel.residueTable entries14 16 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

