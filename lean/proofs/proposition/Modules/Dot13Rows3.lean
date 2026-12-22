import Dot2223t13Matrices
import Dot13Rows2

namespace PrincipalNullity.FiniteChecks

theorem rowData13_12 : invRows13 12 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (12 : Fin 17)) := by
  decide +kernel

theorem colData13_12 : minorCols13 12 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 12) := by
  decide +kernel

theorem dotRow13_12 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 12) (minorCols13 j)).sum) % 101 =
      if (12 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_12 : ∀ j : Fin 17,
    minor13 12 j = QuotientModel.residueTable entries13 12 j := by
  decide +kernel

theorem rowData13_13 : invRows13 13 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (13 : Fin 17)) := by
  decide +kernel

theorem colData13_13 : minorCols13 13 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 13) := by
  decide +kernel

theorem dotRow13_13 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 13) (minorCols13 j)).sum) % 101 =
      if (13 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_13 : ∀ j : Fin 17,
    minor13 13 j = QuotientModel.residueTable entries13 13 j := by
  decide +kernel

theorem rowData13_14 : invRows13 14 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (14 : Fin 17)) := by
  decide +kernel

theorem colData13_14 : minorCols13 14 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 14) := by
  decide +kernel

theorem dotRow13_14 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 14) (minorCols13 j)).sum) % 101 =
      if (14 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_14 : ∀ j : Fin 17,
    minor13 14 j = QuotientModel.residueTable entries13 14 j := by
  decide +kernel

theorem rowData13_15 : invRows13 15 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (15 : Fin 17)) := by
  decide +kernel

theorem colData13_15 : minorCols13 15 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 15) := by
  decide +kernel

theorem dotRow13_15 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 15) (minorCols13 j)).sum) % 101 =
      if (15 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_15 : ∀ j : Fin 17,
    minor13 15 j = QuotientModel.residueTable entries13 15 j := by
  decide +kernel

theorem rowData13_16 : invRows13 16 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t13.inverseEntries (16 : Fin 17)) := by
  decide +kernel

theorem colData13_16 : minorCols13 16 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries13 k 16) := by
  decide +kernel

theorem dotRow13_16 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows13 16) (minorCols13 j)).sum) % 101 =
      if (16 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow13_16 : ∀ j : Fin 17,
    minor13 16 j = QuotientModel.residueTable entries13 16 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

