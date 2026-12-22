import Dot2223t22Matrices
import Dot21Rows3

namespace PrincipalNullity.FiniteChecks

theorem rowData22_0 : invRows22 0 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (0 : Fin 17)) := by
  decide +kernel

theorem colData22_0 : minorCols22 0 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 0) := by
  decide +kernel

theorem dotRow22_0 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 0) (minorCols22 j)).sum) % 101 =
      if (0 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_0 : ∀ j : Fin 17,
    minor22 0 j = QuotientModel.residueTable entries22 0 j := by
  decide +kernel

theorem rowData22_1 : invRows22 1 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (1 : Fin 17)) := by
  decide +kernel

theorem colData22_1 : minorCols22 1 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 1) := by
  decide +kernel

theorem dotRow22_1 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 1) (minorCols22 j)).sum) % 101 =
      if (1 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_1 : ∀ j : Fin 17,
    minor22 1 j = QuotientModel.residueTable entries22 1 j := by
  decide +kernel

theorem rowData22_2 : invRows22 2 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (2 : Fin 17)) := by
  decide +kernel

theorem colData22_2 : minorCols22 2 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 2) := by
  decide +kernel

theorem dotRow22_2 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 2) (minorCols22 j)).sum) % 101 =
      if (2 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_2 : ∀ j : Fin 17,
    minor22 2 j = QuotientModel.residueTable entries22 2 j := by
  decide +kernel

theorem rowData22_3 : invRows22 3 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (3 : Fin 17)) := by
  decide +kernel

theorem colData22_3 : minorCols22 3 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 3) := by
  decide +kernel

theorem dotRow22_3 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 3) (minorCols22 j)).sum) % 101 =
      if (3 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_3 : ∀ j : Fin 17,
    minor22 3 j = QuotientModel.residueTable entries22 3 j := by
  decide +kernel

theorem rowData22_4 : invRows22 4 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (4 : Fin 17)) := by
  decide +kernel

theorem colData22_4 : minorCols22 4 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 4) := by
  decide +kernel

theorem dotRow22_4 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 4) (minorCols22 j)).sum) % 101 =
      if (4 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_4 : ∀ j : Fin 17,
    minor22 4 j = QuotientModel.residueTable entries22 4 j := by
  decide +kernel

theorem rowData22_5 : invRows22 5 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t22.inverseEntries (5 : Fin 17)) := by
  decide +kernel

theorem colData22_5 : minorCols22 5 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries22 k 5) := by
  decide +kernel

theorem dotRow22_5 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows22 5) (minorCols22 j)).sum) % 101 =
      if (5 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow22_5 : ∀ j : Fin 17,
    minor22 5 j = QuotientModel.residueTable entries22 5 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

