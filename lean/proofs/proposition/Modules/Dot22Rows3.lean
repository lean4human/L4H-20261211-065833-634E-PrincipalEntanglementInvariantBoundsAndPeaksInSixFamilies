import Dot2223t22Matrices
import Dot22Rows2

namespace PrincipalNullity.FiniteChecks

theorem rowData22_12 : invRows22 12 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (12 : Fin 17)) := by
  decide +kernel

theorem colData22_12 : minorCols22 12 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 12) := by
  decide +kernel

theorem dotRow22_12 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 12) (minorCols22 j)).sum) % 101 =
      if (12 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_12 : ∀ j : Fin 17,
    minor22 12 j = QuotientModel.residueTable entries22 12 j := by
  decide +kernel

theorem rowData22_13 : invRows22 13 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (13 : Fin 17)) := by
  decide +kernel

theorem colData22_13 : minorCols22 13 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 13) := by
  decide +kernel

theorem dotRow22_13 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 13) (minorCols22 j)).sum) % 101 =
      if (13 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_13 : ∀ j : Fin 17,
    minor22 13 j = QuotientModel.residueTable entries22 13 j := by
  decide +kernel

theorem rowData22_14 : invRows22 14 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (14 : Fin 17)) := by
  decide +kernel

theorem colData22_14 : minorCols22 14 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 14) := by
  decide +kernel

theorem dotRow22_14 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 14) (minorCols22 j)).sum) % 101 =
      if (14 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_14 : ∀ j : Fin 17,
    minor22 14 j = QuotientModel.residueTable entries22 14 j := by
  decide +kernel

theorem rowData22_15 : invRows22 15 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (15 : Fin 17)) := by
  decide +kernel

theorem colData22_15 : minorCols22 15 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 15) := by
  decide +kernel

theorem dotRow22_15 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 15) (minorCols22 j)).sum) % 101 =
      if (15 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_15 : ∀ j : Fin 17,
    minor22 15 j = QuotientModel.residueTable entries22 15 j := by
  decide +kernel

theorem rowData22_16 : invRows22 16 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (16 : Fin 17)) := by
  decide +kernel

theorem colData22_16 : minorCols22 16 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 16) := by
  decide +kernel

theorem dotRow22_16 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 16) (minorCols22 j)).sum) % 101 =
      if (16 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_16 : ∀ j : Fin 17,
    minor22 16 j = QuotientModel.residueTable entries22 16 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

