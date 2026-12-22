import Dot2223t23Matrices
import Dot23Rows1

namespace PrincipalNullity.FiniteChecks

theorem rowData23_6 : invRows23 6 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (6 : Fin 17)) := by
  decide +kernel

theorem colData23_6 : minorCols23 6 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 6) := by
  decide +kernel

theorem dotRow23_6 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 6) (minorCols23 j)).sum) % 101 =
      if (6 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_6 : ∀ j : Fin 17,
    minor23 6 j = QuotientModel.residueTable entries23 6 j := by
  decide +kernel

theorem rowData23_7 : invRows23 7 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (7 : Fin 17)) := by
  decide +kernel

theorem colData23_7 : minorCols23 7 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 7) := by
  decide +kernel

theorem dotRow23_7 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 7) (minorCols23 j)).sum) % 101 =
      if (7 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_7 : ∀ j : Fin 17,
    minor23 7 j = QuotientModel.residueTable entries23 7 j := by
  decide +kernel

theorem rowData23_8 : invRows23 8 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (8 : Fin 17)) := by
  decide +kernel

theorem colData23_8 : minorCols23 8 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 8) := by
  decide +kernel

theorem dotRow23_8 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 8) (minorCols23 j)).sum) % 101 =
      if (8 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_8 : ∀ j : Fin 17,
    minor23 8 j = QuotientModel.residueTable entries23 8 j := by
  decide +kernel

theorem rowData23_9 : invRows23 9 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (9 : Fin 17)) := by
  decide +kernel

theorem colData23_9 : minorCols23 9 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 9) := by
  decide +kernel

theorem dotRow23_9 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 9) (minorCols23 j)).sum) % 101 =
      if (9 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_9 : ∀ j : Fin 17,
    minor23 9 j = QuotientModel.residueTable entries23 9 j := by
  decide +kernel

theorem rowData23_10 : invRows23 10 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (10 : Fin 17)) := by
  decide +kernel

theorem colData23_10 : minorCols23 10 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 10) := by
  decide +kernel

theorem dotRow23_10 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 10) (minorCols23 j)).sum) % 101 =
      if (10 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_10 : ∀ j : Fin 17,
    minor23 10 j = QuotientModel.residueTable entries23 10 j := by
  decide +kernel

theorem rowData23_11 : invRows23 11 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (11 : Fin 17)) := by
  decide +kernel

theorem colData23_11 : minorCols23 11 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 11) := by
  decide +kernel

theorem dotRow23_11 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 11) (minorCols23 j)).sum) % 101 =
      if (11 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_11 : ∀ j : Fin 17,
    minor23 11 j = QuotientModel.residueTable entries23 11 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

