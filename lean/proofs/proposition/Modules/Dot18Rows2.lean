import Dot2223t18Matrices
import Dot18Rows1

namespace PrincipalNullity.FiniteChecks

theorem rowData18_6 : invRows18 6 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (6 : Fin 17)) := by
  decide +kernel

theorem colData18_6 : minorCols18 6 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 6) := by
  decide +kernel

theorem dotRow18_6 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 6) (minorCols18 j)).sum) % 101 =
      if (6 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_6 : ∀ j : Fin 17,
    minor18 6 j = QuotientModel.residueTable entries18 6 j := by
  decide +kernel

theorem rowData18_7 : invRows18 7 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (7 : Fin 17)) := by
  decide +kernel

theorem colData18_7 : minorCols18 7 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 7) := by
  decide +kernel

theorem dotRow18_7 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 7) (minorCols18 j)).sum) % 101 =
      if (7 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_7 : ∀ j : Fin 17,
    minor18 7 j = QuotientModel.residueTable entries18 7 j := by
  decide +kernel

theorem rowData18_8 : invRows18 8 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (8 : Fin 17)) := by
  decide +kernel

theorem colData18_8 : minorCols18 8 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 8) := by
  decide +kernel

theorem dotRow18_8 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 8) (minorCols18 j)).sum) % 101 =
      if (8 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_8 : ∀ j : Fin 17,
    minor18 8 j = QuotientModel.residueTable entries18 8 j := by
  decide +kernel

theorem rowData18_9 : invRows18 9 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (9 : Fin 17)) := by
  decide +kernel

theorem colData18_9 : minorCols18 9 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 9) := by
  decide +kernel

theorem dotRow18_9 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 9) (minorCols18 j)).sum) % 101 =
      if (9 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_9 : ∀ j : Fin 17,
    minor18 9 j = QuotientModel.residueTable entries18 9 j := by
  decide +kernel

theorem rowData18_10 : invRows18 10 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (10 : Fin 17)) := by
  decide +kernel

theorem colData18_10 : minorCols18 10 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 10) := by
  decide +kernel

theorem dotRow18_10 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 10) (minorCols18 j)).sum) % 101 =
      if (10 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_10 : ∀ j : Fin 17,
    minor18 10 j = QuotientModel.residueTable entries18 10 j := by
  decide +kernel

theorem rowData18_11 : invRows18 11 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (11 : Fin 17)) := by
  decide +kernel

theorem colData18_11 : minorCols18 11 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 11) := by
  decide +kernel

theorem dotRow18_11 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 11) (minorCols18 j)).sum) % 101 =
      if (11 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_11 : ∀ j : Fin 17,
    minor18 11 j = QuotientModel.residueTable entries18 11 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

