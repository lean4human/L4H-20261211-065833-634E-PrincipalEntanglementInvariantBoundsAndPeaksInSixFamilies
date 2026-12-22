import Dot2223t23Matrices
import Dot23Rows2

namespace PrincipalNullity.FiniteChecks

theorem rowData23_12 : invRows23 12 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (12 : Fin 17)) := by
  decide +kernel

theorem colData23_12 : minorCols23 12 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 12) := by
  decide +kernel

theorem dotRow23_12 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 12) (minorCols23 j)).sum) % 101 =
      if (12 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_12 : ∀ j : Fin 17,
    minor23 12 j = QuotientModel.residueTable entries23 12 j := by
  decide +kernel

theorem rowData23_13 : invRows23 13 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (13 : Fin 17)) := by
  decide +kernel

theorem colData23_13 : minorCols23 13 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 13) := by
  decide +kernel

theorem dotRow23_13 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 13) (minorCols23 j)).sum) % 101 =
      if (13 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_13 : ∀ j : Fin 17,
    minor23 13 j = QuotientModel.residueTable entries23 13 j := by
  decide +kernel

theorem rowData23_14 : invRows23 14 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (14 : Fin 17)) := by
  decide +kernel

theorem colData23_14 : minorCols23 14 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 14) := by
  decide +kernel

theorem dotRow23_14 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 14) (minorCols23 j)).sum) % 101 =
      if (14 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_14 : ∀ j : Fin 17,
    minor23 14 j = QuotientModel.residueTable entries23 14 j := by
  decide +kernel

theorem rowData23_15 : invRows23 15 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (15 : Fin 17)) := by
  decide +kernel

theorem colData23_15 : minorCols23 15 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 15) := by
  decide +kernel

theorem dotRow23_15 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 15) (minorCols23 j)).sum) % 101 =
      if (15 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_15 : ∀ j : Fin 17,
    minor23 15 j = QuotientModel.residueTable entries23 15 j := by
  decide +kernel

theorem rowData23_16 : invRows23 16 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (16 : Fin 17)) := by
  decide +kernel

theorem colData23_16 : minorCols23 16 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 16) := by
  decide +kernel

theorem dotRow23_16 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 16) (minorCols23 j)).sum) % 101 =
      if (16 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_16 : ∀ j : Fin 17,
    minor23 16 j = QuotientModel.residueTable entries23 16 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

