import Dot2223t18Matrices
import Dot18Rows2

namespace PrincipalNullity.FiniteChecks

theorem rowData18_12 : invRows18 12 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (12 : Fin 17)) := by
  decide +kernel

theorem colData18_12 : minorCols18 12 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 12) := by
  decide +kernel

theorem dotRow18_12 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 12) (minorCols18 j)).sum) % 101 =
      if (12 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_12 : ∀ j : Fin 17,
    minor18 12 j = QuotientModel.residueTable entries18 12 j := by
  decide +kernel

theorem rowData18_13 : invRows18 13 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (13 : Fin 17)) := by
  decide +kernel

theorem colData18_13 : minorCols18 13 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 13) := by
  decide +kernel

theorem dotRow18_13 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 13) (minorCols18 j)).sum) % 101 =
      if (13 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_13 : ∀ j : Fin 17,
    minor18 13 j = QuotientModel.residueTable entries18 13 j := by
  decide +kernel

theorem rowData18_14 : invRows18 14 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (14 : Fin 17)) := by
  decide +kernel

theorem colData18_14 : minorCols18 14 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 14) := by
  decide +kernel

theorem dotRow18_14 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 14) (minorCols18 j)).sum) % 101 =
      if (14 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_14 : ∀ j : Fin 17,
    minor18 14 j = QuotientModel.residueTable entries18 14 j := by
  decide +kernel

theorem rowData18_15 : invRows18 15 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (15 : Fin 17)) := by
  decide +kernel

theorem colData18_15 : minorCols18 15 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 15) := by
  decide +kernel

theorem dotRow18_15 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 15) (minorCols18 j)).sum) % 101 =
      if (15 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_15 : ∀ j : Fin 17,
    minor18 15 j = QuotientModel.residueTable entries18 15 j := by
  decide +kernel

theorem rowData18_16 : invRows18 16 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t18.inverseEntries (16 : Fin 17)) := by
  decide +kernel

theorem colData18_16 : minorCols18 16 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries18 k 16) := by
  decide +kernel

theorem dotRow18_16 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows18 16) (minorCols18 j)).sum) % 101 =
      if (16 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow18_16 : ∀ j : Fin 17,
    minor18 16 j = QuotientModel.residueTable entries18 16 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

