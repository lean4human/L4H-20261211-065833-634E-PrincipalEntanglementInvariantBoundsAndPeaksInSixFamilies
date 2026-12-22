import Dot2223t18Matrices
import Dot17Rows3

namespace PrincipalNullity.FiniteChecks

theorem rowData18_0 : invRows18 0 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (0 : Fin 17)) := by
  decide +kernel

theorem colData18_0 : minorCols18 0 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 0) := by
  decide +kernel

theorem dotRow18_0 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 0) (minorCols18 j)).sum) % 101 =
      if (0 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_0 : ∀ j : Fin 17,
    minor18 0 j = QuotientModel.residueTable entries18 0 j := by
  decide +kernel

theorem rowData18_1 : invRows18 1 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (1 : Fin 17)) := by
  decide +kernel

theorem colData18_1 : minorCols18 1 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 1) := by
  decide +kernel

theorem dotRow18_1 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 1) (minorCols18 j)).sum) % 101 =
      if (1 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_1 : ∀ j : Fin 17,
    minor18 1 j = QuotientModel.residueTable entries18 1 j := by
  decide +kernel

theorem rowData18_2 : invRows18 2 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (2 : Fin 17)) := by
  decide +kernel

theorem colData18_2 : minorCols18 2 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 2) := by
  decide +kernel

theorem dotRow18_2 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 2) (minorCols18 j)).sum) % 101 =
      if (2 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_2 : ∀ j : Fin 17,
    minor18 2 j = QuotientModel.residueTable entries18 2 j := by
  decide +kernel

theorem rowData18_3 : invRows18 3 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (3 : Fin 17)) := by
  decide +kernel

theorem colData18_3 : minorCols18 3 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 3) := by
  decide +kernel

theorem dotRow18_3 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 3) (minorCols18 j)).sum) % 101 =
      if (3 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_3 : ∀ j : Fin 17,
    minor18 3 j = QuotientModel.residueTable entries18 3 j := by
  decide +kernel

theorem rowData18_4 : invRows18 4 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (4 : Fin 17)) := by
  decide +kernel

theorem colData18_4 : minorCols18 4 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 4) := by
  decide +kernel

theorem dotRow18_4 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 4) (minorCols18 j)).sum) % 101 =
      if (4 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_4 : ∀ j : Fin 17,
    minor18 4 j = QuotientModel.residueTable entries18 4 j := by
  decide +kernel

theorem rowData18_5 : invRows18 5 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (5 : Fin 17)) := by
  decide +kernel

theorem colData18_5 : minorCols18 5 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 5) := by
  decide +kernel

theorem dotRow18_5 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 5) (minorCols18 j)).sum) % 101 =
      if (5 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_5 : ∀ j : Fin 17,
    minor18 5 j = QuotientModel.residueTable entries18 5 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

