import Dot2223t22Matrices
import Dot22Rows1

namespace PrincipalNullity.FiniteChecks

theorem rowData22_6 : invRows22 6 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (6 : Fin 17)) := by
  decide +kernel

theorem colData22_6 : minorCols22 6 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 6) := by
  decide +kernel

theorem dotRow22_6 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 6) (minorCols22 j)).sum) % 101 =
      if (6 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_6 : ∀ j : Fin 17,
    minor22 6 j = QuotientModel.residueTable entries22 6 j := by
  decide +kernel

theorem rowData22_7 : invRows22 7 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (7 : Fin 17)) := by
  decide +kernel

theorem colData22_7 : minorCols22 7 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 7) := by
  decide +kernel

theorem dotRow22_7 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 7) (minorCols22 j)).sum) % 101 =
      if (7 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_7 : ∀ j : Fin 17,
    minor22 7 j = QuotientModel.residueTable entries22 7 j := by
  decide +kernel

theorem rowData22_8 : invRows22 8 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (8 : Fin 17)) := by
  decide +kernel

theorem colData22_8 : minorCols22 8 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 8) := by
  decide +kernel

theorem dotRow22_8 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 8) (minorCols22 j)).sum) % 101 =
      if (8 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_8 : ∀ j : Fin 17,
    minor22 8 j = QuotientModel.residueTable entries22 8 j := by
  decide +kernel

theorem rowData22_9 : invRows22 9 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (9 : Fin 17)) := by
  decide +kernel

theorem colData22_9 : minorCols22 9 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 9) := by
  decide +kernel

theorem dotRow22_9 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 9) (minorCols22 j)).sum) % 101 =
      if (9 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_9 : ∀ j : Fin 17,
    minor22 9 j = QuotientModel.residueTable entries22 9 j := by
  decide +kernel

theorem rowData22_10 : invRows22 10 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (10 : Fin 17)) := by
  decide +kernel

theorem colData22_10 : minorCols22 10 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 10) := by
  decide +kernel

theorem dotRow22_10 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 10) (minorCols22 j)).sum) % 101 =
      if (10 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_10 : ∀ j : Fin 17,
    minor22 10 j = QuotientModel.residueTable entries22 10 j := by
  decide +kernel

theorem rowData22_11 : invRows22 11 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (11 : Fin 17)) := by
  decide +kernel

theorem colData22_11 : minorCols22 11 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 11) := by
  decide +kernel

theorem dotRow22_11 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 11) (minorCols22 j)).sum) % 101 =
      if (11 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_11 : ∀ j : Fin 17,
    minor22 11 j = QuotientModel.residueTable entries22 11 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

