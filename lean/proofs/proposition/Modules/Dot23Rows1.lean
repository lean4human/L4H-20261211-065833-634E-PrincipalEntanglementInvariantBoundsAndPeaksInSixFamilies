import Dot2223t23Matrices
import Dot22Rows3

namespace PrincipalNullity.FiniteChecks

theorem rowData23_0 : invRows23 0 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (0 : Fin 17)) := by
  decide +kernel

theorem colData23_0 : minorCols23 0 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 0) := by
  decide +kernel

theorem dotRow23_0 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 0) (minorCols23 j)).sum) % 101 =
      if (0 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_0 : ∀ j : Fin 17,
    minor23 0 j = QuotientModel.residueTable entries23 0 j := by
  decide +kernel

theorem rowData23_1 : invRows23 1 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (1 : Fin 17)) := by
  decide +kernel

theorem colData23_1 : minorCols23 1 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 1) := by
  decide +kernel

theorem dotRow23_1 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 1) (minorCols23 j)).sum) % 101 =
      if (1 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_1 : ∀ j : Fin 17,
    minor23 1 j = QuotientModel.residueTable entries23 1 j := by
  decide +kernel

theorem rowData23_2 : invRows23 2 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (2 : Fin 17)) := by
  decide +kernel

theorem colData23_2 : minorCols23 2 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 2) := by
  decide +kernel

theorem dotRow23_2 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 2) (minorCols23 j)).sum) % 101 =
      if (2 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_2 : ∀ j : Fin 17,
    minor23 2 j = QuotientModel.residueTable entries23 2 j := by
  decide +kernel

theorem rowData23_3 : invRows23 3 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (3 : Fin 17)) := by
  decide +kernel

theorem colData23_3 : minorCols23 3 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 3) := by
  decide +kernel

theorem dotRow23_3 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 3) (minorCols23 j)).sum) % 101 =
      if (3 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_3 : ∀ j : Fin 17,
    minor23 3 j = QuotientModel.residueTable entries23 3 j := by
  decide +kernel

theorem rowData23_4 : invRows23 4 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (4 : Fin 17)) := by
  decide +kernel

theorem colData23_4 : minorCols23 4 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 4) := by
  decide +kernel

theorem dotRow23_4 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 4) (minorCols23 j)).sum) % 101 =
      if (4 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_4 : ∀ j : Fin 17,
    minor23 4 j = QuotientModel.residueTable entries23 4 j := by
  decide +kernel

theorem rowData23_5 : invRows23 5 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t23.inverseEntries (5 : Fin 17)) := by
  decide +kernel

theorem colData23_5 : minorCols23 5 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries23 k 5) := by
  decide +kernel

theorem dotRow23_5 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows23 5) (minorCols23 j)).sum) % 101 =
      if (5 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow23_5 : ∀ j : Fin 17,
    minor23 5 j = QuotientModel.residueTable entries23 5 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

